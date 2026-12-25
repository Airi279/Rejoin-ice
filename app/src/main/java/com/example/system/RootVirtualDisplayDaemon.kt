package com.example.system

import android.graphics.Bitmap
import android.graphics.PixelFormat
import android.hardware.display.VirtualDisplay
import android.media.Image
import android.media.ImageReader
import android.os.Build
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.os.SystemClock
import android.system.Os
import android.view.InputDevice
import android.view.KeyEvent
import android.view.MotionEvent
import android.view.Surface
import java.io.BufferedInputStream
import java.io.BufferedOutputStream
import java.io.ByteArrayOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.lang.reflect.Method
import java.net.InetAddress
import java.net.ServerSocket
import java.net.Socket
import java.nio.charset.StandardCharsets
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executor
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import java.util.concurrent.ThreadFactory
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicReference

/**
 * Root-privileged Virtual Display daemon invoked via `app_process`.
 * Uses pure reflection against standard Android framework services so it compiles
 * against the public Android SDK while creating public/trusted virtual displays
 * accessible to `am start --display <id>` and `input -d <id>`.
 *
 * Binds strictly to 127.0.0.1 (loopback only).
 */
object RootVirtualDisplayDaemon {

    const val DEFAULT_PORT = 18082
    const val PROTOCOL_VERSION = "v10"
    private const val SYSTEM_UID = 1000
    private const val SHELL_UID = 2000
    private val uidLock = Any()
    private const val VIRTUAL_DISPLAY_FLAG_PUBLIC = 1
    private const val VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY = 8
    private const val VIRTUAL_DISPLAY_FLAG_SUPPORTS_TOUCH = 64
    private const val VIRTUAL_DISPLAY_FLAG_TRUSTED = 1024
    private const val INJECT_INPUT_EVENT_MODE_ASYNC = 0

    @Volatile
    private var authToken: String = ""

    private val running = AtomicBoolean(true)
    private val sessions = ConcurrentHashMap<String, DisplaySession>()
    // Lock order when nested: always createLock -> uidLock
    private val createLock = Any()
    private val workerIdx = AtomicInteger(1)
    private val clientPool: ExecutorService = Executors.newFixedThreadPool(
        8,
        ThreadFactory { r ->
            Thread(r, "ice_vdisp_cli_${workerIdx.getAndIncrement()}").apply { isDaemon = true }
        }
    )
    private val handlerThread = HandlerThread("ice_vdisp_frames").apply { start() }
    private val imageHandler = Handler(handlerThread.looper)
    private val directExecutor = Executor { cmd -> imageHandler.post(cmd) }

    private class DisplaySession(
        val key: String,
        val displayId: Int,
        val width: Int,
        val height: Int,
        val dpi: Int,
        val imageReader: ImageReader,
        val virtualDisplay: VirtualDisplay?,
        val releaseFn: () -> Unit
    ) {
        val lastJpeg = AtomicReference<ByteArray?>(null)
        val lastFrameMs = AtomicReference(0L)
        private val captureLock = Any()

        fun isAlive(): Boolean {
            return try {
                val vdDisplay = virtualDisplay?.display
                if (vdDisplay != null) {
                    if (!vdDisplay.isValid) return false
                }
                val dmgCls = Class.forName("android.hardware.display.DisplayManagerGlobal")
                val dmg = dmgCls.getMethod("getInstance").invoke(null) ?: return (vdDisplay?.isValid == true)
                val realDisp = dmgCls.getMethod("getRealDisplay", Int::class.javaPrimitiveType)
                    .invoke(dmg, displayId) as? android.view.Display
                realDisp != null && realDisp.isValid
            } catch (_: Throwable) {
                virtualDisplay?.display?.isValid == true
            }
        }

        fun captureLatestJpeg(quality: Int = 65): ByteArray? = synchronized(captureLock) {
            var img: Image? = null
            try {
                // On-demand capture only: avoids compressing 30-60 unused frames/sec per display
                img = imageReader.acquireLatestImage()
                if (img != null) {
                    val plane = img.planes.firstOrNull() ?: return@synchronized lastJpeg.get()
                    val buffer = plane.buffer
                    buffer.rewind()
                    val imgW = img.width.coerceAtLeast(1)
                    val imgH = img.height.coerceAtLeast(1)
                    val pixelStride = plane.pixelStride
                    val rowStride = plane.rowStride
                    if (pixelStride <= 0 || rowStride <= 0) {
                        return@synchronized lastJpeg.get()
                    }
                    val minRequired = rowStride * (imgH - 1) + pixelStride * imgW
                    val finalBmp = if (pixelStride == 4 && buffer.remaining() >= rowStride * imgH) {
                        val rowPadding = (rowStride - pixelStride * imgW).coerceAtLeast(0)
                        val paddedWidth = imgW + (rowPadding / pixelStride)
                        val rawBmp = Bitmap.createBitmap(paddedWidth, imgH, Bitmap.Config.ARGB_8888)
                        rawBmp.copyPixelsFromBuffer(buffer)
                        if (paddedWidth != imgW) {
                            val cropped = Bitmap.createBitmap(rawBmp, 0, 0, imgW, imgH)
                            rawBmp.recycle()
                            cropped
                        } else {
                            rawBmp
                        }
                    } else if (pixelStride == 4 && buffer.remaining() >= minRequired) {
                        // Safe row-by-row copy when last row has no trailing padding (common on Android 10 GPUs)
                        val bmp = Bitmap.createBitmap(imgW, imgH, Bitmap.Config.ARGB_8888)
                        val pixels = IntArray(imgW * imgH)
                        val rowBytes = ByteArray(imgW * 4)
                        for (y in 0 until imgH) {
                            buffer.position(y * rowStride)
                            buffer.get(rowBytes, 0, imgW * 4)
                            val rowOffset = y * imgW
                            var i = 0
                            var x = 0
                            while (x < imgW) {
                                val r = rowBytes[i].toInt() and 0xFF
                                val g = rowBytes[i + 1].toInt() and 0xFF
                                val b = rowBytes[i + 2].toInt() and 0xFF
                                val a = rowBytes[i + 3].toInt() and 0xFF
                                pixels[rowOffset + x] = (a shl 24) or (r shl 16) or (g shl 8) or b
                                i += 4
                                x++
                            }
                        }
                        bmp.setPixels(pixels, 0, imgW, 0, 0, imgW, imgH)
                        bmp
                    } else {
                        return@synchronized lastJpeg.get()
                    }
                    val baos = ByteArrayOutputStream(32 * 1024)
                    finalBmp.compress(Bitmap.CompressFormat.JPEG, quality.coerceIn(30, 90), baos)
                    finalBmp.recycle()
                    val bytes = baos.toByteArray()
                    lastJpeg.set(bytes)
                    lastFrameMs.set(System.currentTimeMillis())
                    return bytes
                }
            } catch (_: Throwable) {
                // Fall back to last cached frame below
            } finally {
                try {
                    img?.close()
                } catch (_: Throwable) {
                }
            }
            return@synchronized lastJpeg.get()
        }

        fun close() {
            lastJpeg.set(null)
            lastFrameMs.set(0L)
            try {
                releaseFn()
            } catch (_: Throwable) {
            }
            try {
                virtualDisplay?.release()
            } catch (_: Throwable) {
            }
            try {
                imageReader.close()
            } catch (_: Throwable) {
            }
        }
    }

    @JvmStatic
    fun main(args: Array<String>) {
        if (Looper.getMainLooper() == null) {
            Looper.prepareMainLooper()
        }
        // Must initialize ActivityThread system context on the main thread (with Looper prepared)
        // to avoid RuntimeException: Can't create handler inside thread that has not called Looper.prepare().
        initSystemContextOnCurrentThread()
        val preferredPort = args.firstOrNull()?.toIntOrNull()?.takeIf { it in 1024..65535 } ?: DEFAULT_PORT
        authToken = System.getenv("ICE_VDISP_TOKEN")?.trim()?.takeIf { it.isNotEmpty() }
            ?: args.getOrNull(1)?.trim().orEmpty()
        var server: ServerSocket? = null
        var boundPort = -1
        var lastBindErr: Throwable? = null
        val loopbackIpv4 = InetAddress.getByAddress("127.0.0.1", byteArrayOf(127, 0, 0, 1))
        val candidatePorts = (listOf(preferredPort) + (DEFAULT_PORT..(DEFAULT_PORT + 17))).distinct()
        try {
            for (candidate in candidatePorts) {
                try {
                    val s = ServerSocket()
                    s.reuseAddress = true
                    s.bind(java.net.InetSocketAddress(loopbackIpv4, candidate), 64)
                    server = s
                    boundPort = candidate
                    break
                } catch (be: java.net.BindException) {
                    lastBindErr = be
                }
            }
            if (server == null || boundPort <= 0) {
                throw lastBindErr ?: IllegalStateException("No free loopback port in $DEFAULT_PORT..${DEFAULT_PORT + 17}")
            }
            println("READY $PROTOCOL_VERSION $boundPort host=${loopbackIpv4.hostAddress} uid=${Os.getuid()} euid=${Os.geteuid()} sdk=${Build.VERSION.SDK_INT} ctx=${cachedSystemContext != null}")
            System.out.flush()
            while (running.get()) {
                val client = try {
                    server.accept()
                } catch (_: Throwable) {
                    if (!running.get()) break
                    continue
                }
                try {
                    clientPool.execute { handleClient(client) }
                } catch (_: Throwable) {
                    runCatching { client.close() }
                }
            }
        } catch (t: Throwable) {
            System.err.println("FATAL ${t.javaClass.simpleName}: ${t.message}")
            System.err.flush()
        } finally {
            sessions.values.forEach { it.close() }
            sessions.clear()
            try {
                clientPool.shutdownNow()
            } catch (_: Throwable) {
            }
            try {
                server?.close()
            } catch (_: Throwable) {
            }
            try {
                handlerThread.quitSafely()
            } catch (_: Throwable) {
            }
        }
    }

    private fun handleClient(socket: Socket) {
        socket.use { sock ->
            sock.soTimeout = 10_000
            val input = DataInputStream(BufferedInputStream(sock.getInputStream()))
            val output = DataOutputStream(BufferedOutputStream(sock.getOutputStream()))
            var rawLine = readLineAscii(input) ?: return

            // Optional per-daemon loopback auth token prefix: "AUTH <token> <CMD> ..."
            var suppliedToken = ""
            if (rawLine.startsWith("AUTH ")) {
                val tokParts = rawLine.split(' ', limit = 3)
                suppliedToken = tokParts.getOrNull(1).orEmpty()
                rawLine = tokParts.getOrNull(2).orEmpty()
            }

            val parts = rawLine.trim().split(' ')
            if (parts.isEmpty() || parts[0].isBlank()) return
            val cmd = parts[0].uppercase()

            if (cmd == "PING") {
                val authState = if (authToken.isEmpty() || suppliedToken == authToken) "AUTH_OK" else "AUTH_FAIL"
                writeLine(output, "PONG $PROTOCOL_VERSION ${sessions.size} $authState")
                return
            }

            if (authToken.isNotEmpty() && suppliedToken != authToken) {
                writeLine(output, "ERR unauthorized")
                return
            }

            when (cmd) {
                "LIST" -> {
                    val body = sessions.entries.joinToString(",") { "${it.key}=${it.value.displayId}" }
                    writeLine(output, "OK $body")
                }

                "CREATE" -> {
                    val key = parts.getOrNull(1)?.takeIf { it.isNotBlank() }
                    val w = parts.getOrNull(2)?.toIntOrNull()?.coerceIn(320, 1920) ?: 640
                    val h = parts.getOrNull(3)?.toIntOrNull()?.coerceIn(180, 1080) ?: 360
                    val dpi = parts.getOrNull(4)?.toIntOrNull()?.coerceIn(100, 480) ?: 160
                    if (key == null) {
                        writeLine(output, "ERR missing key")
                        return
                    }
                    val res = synchronized(createLock) {
                        val existing = sessions[key]
                        if (existing != null && existing.displayId > 0) {
                            if (existing.isAlive() && existing.width == w && existing.height == h && existing.dpi == dpi) {
                                return@synchronized "OK ${existing.displayId}"
                            }
                            // Clean up invalidated or resized display before recreating
                            sessions.remove(key)?.close()
                        }
                        createSession(key, w, h, dpi)
                    }
                    writeLine(output, res)
                }

                "DESTROY" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val removed = sessions.remove(key)
                    removed?.close()
                    writeLine(output, "OK")
                }

                "DESTROY_ALL" -> {
                    sessions.values.forEach { it.close() }
                    sessions.clear()
                    writeLine(output, "OK")
                }

                "FRAME" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val quality = parts.getOrNull(2)?.toIntOrNull() ?: 65
                    val session = sessions[key]
                    if (session == null) {
                        writeLine(output, "ERR no_session")
                        return
                    }
                    val jpeg = session.captureLatestJpeg(quality)
                    if (jpeg == null || jpeg.isEmpty()) {
                        writeLine(output, "EMPTY")
                        return
                    }
                    writeLine(output, "FRAME ${jpeg.size}")
                    output.write(jpeg)
                    output.flush()
                }

                "TOUCH" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val action = parts.getOrNull(2)?.toIntOrNull() ?: MotionEvent.ACTION_UP
                    val x = parts.getOrNull(3)?.toFloatOrNull() ?: 0f
                    val y = parts.getOrNull(4)?.toFloatOrNull() ?: 0f
                    val downTime = parts.getOrNull(5)?.toLongOrNull() ?: SystemClock.uptimeMillis()
                    val session = sessions[key]
                    if (session == null) {
                        writeLine(output, "ERR no_session")
                        return
                    }
                    val ok = injectMotionEvent(session.displayId, action, x, y, downTime)
                    if (!ok && action == MotionEvent.ACTION_UP) {
                        execInput(
                            "-d", session.displayId.toString(),
                            "tap", x.toInt().toString(), y.toInt().toString()
                        )
                    }
                    writeLine(output, if (ok) "OK" else "FALLBACK")
                }

                "SWIPE" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val x1 = parts.getOrNull(2)?.toIntOrNull() ?: 0
                    val y1 = parts.getOrNull(3)?.toIntOrNull() ?: 0
                    val x2 = parts.getOrNull(4)?.toIntOrNull() ?: 0
                    val y2 = parts.getOrNull(5)?.toIntOrNull() ?: 0
                    val dur = (parts.getOrNull(6)?.toIntOrNull() ?: 220).coerceIn(40, 2000)
                    val session = sessions[key]
                    if (session == null) {
                        writeLine(output, "ERR no_session")
                        return
                    }
                    execInput(
                        "-d", session.displayId.toString(),
                        "swipe", x1.toString(), y1.toString(), x2.toString(), y2.toString(), dur.toString()
                    )
                    writeLine(output, "OK")
                }

                "KEY" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val keyCode = parts.getOrNull(2)?.toIntOrNull() ?: KeyEvent.KEYCODE_BACK
                    val session = sessions[key]
                    if (session == null) {
                        writeLine(output, "ERR no_session")
                        return
                    }
                    val ok = injectKeyEvent(session.displayId, keyCode)
                    if (ok) {
                        writeLine(output, "OK")
                    } else {
                        val fbOk = execInput("-d", session.displayId.toString(), "keyevent", keyCode.toString())
                        writeLine(output, if (fbOk) "FALLBACK" else "ERR key_failed")
                    }
                }

                "TEXT" -> {
                    val key = parts.getOrNull(1).orEmpty()
                    val text = rawLine.split(' ', limit = 3).getOrNull(2).orEmpty()
                    val session = sessions[key]
                    if (session == null) {
                        writeLine(output, "ERR no_session")
                        return
                    }
                    if (text.isNotEmpty()) {
                        val encoded = text.replace(" ", "%s")
                        execInput("-d", session.displayId.toString(), "text", encoded)
                    }
                    writeLine(output, "OK")
                }

                "SHUTDOWN" -> {
                    writeLine(output, "OK")
                    sessions.values.forEach { it.close() }
                    sessions.clear()
                    running.set(false)
                }

                else -> writeLine(output, "ERR unknown_cmd")
            }
        }
    }

    private fun createSession(key: String, width: Int, height: Int, dpi: Int): String {
        val reader = ImageReader.newInstance(width, height, PixelFormat.RGBA_8888, 2)
        val surface = reader.surface
        val name = "IceCream_$key"

        val flagCandidates = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            intArrayOf(
                VIRTUAL_DISPLAY_FLAG_PUBLIC or VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY or
                    VIRTUAL_DISPLAY_FLAG_SUPPORTS_TOUCH or VIRTUAL_DISPLAY_FLAG_TRUSTED,
                VIRTUAL_DISPLAY_FLAG_PUBLIC or VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY or
                    VIRTUAL_DISPLAY_FLAG_SUPPORTS_TOUCH,
                VIRTUAL_DISPLAY_FLAG_PUBLIC or VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY
            )
        } else {
            // Android 10 (API 29) and below do not define VIRTUAL_DISPLAY_FLAG_TRUSTED
            intArrayOf(
                VIRTUAL_DISPLAY_FLAG_PUBLIC or VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY or
                    VIRTUAL_DISPLAY_FLAG_SUPPORTS_TOUCH,
                VIRTUAL_DISPLAY_FLAG_PUBLIC or VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY,
                VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY or VIRTUAL_DISPLAY_FLAG_SUPPORTS_TOUCH
            )
        }

        fun registerSession(vd: VirtualDisplay): String {
            val session = DisplaySession(
                key = key,
                displayId = vd.display.displayId,
                width = width,
                height = height,
                dpi = dpi,
                imageReader = reader,
                virtualDisplay = vd,
                releaseFn = {}
            )
            // No eager onImageAvailableListener: frames are pulled on-demand via FRAME to avoid 30-60 FPS JPEG churn
            sessions[key] = session
            return "OK ${session.displayId}"
        }

        var lastErr = "unsupported"
        val attempts = mutableListOf<String>()
        val realUid = runCatching { Os.getuid() }.getOrDefault(-1)

        fun fmtErr(tag: String, t: Throwable): String {
            val root = if (t is java.lang.reflect.InvocationTargetException && t.targetException != null) {
                t.targetException
            } else {
                t.cause ?: t
            }
            return "$tag:${root.javaClass.simpleName}:${root.message}"
        }

        // Binder captures calling UID when /dev/binder is first opened, so launching the daemon as
        // uid 1000 (system -> "android") or uid 2000 (shell -> "com.android.shell") is required on Android 10.
        for (flags in flagCandidates) {
            if (realUid == SYSTEM_UID || realUid == 0) {
                val sysResult = withEffectiveUid(SYSTEM_UID) {
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                        try {
                            val vd = tryCreateViaVirtualDisplayConfig(name, width, height, dpi, surface, flags)
                            if (vd != null && vd.display != null && vd.display.displayId > 0) {
                                return@withEffectiveUid registerSession(vd)
                            }
                        } catch (t: Throwable) {
                            lastErr = fmtErr("vdc@1000", t)
                            attempts.add(lastErr)
                        }
                    }

                    try {
                        val vd = tryCreateViaDisplayManagerPublic(name, width, height, dpi, surface, flags)
                        if (vd != null && vd.display != null && vd.display.displayId > 0) {
                            return@withEffectiveUid registerSession(vd)
                        }
                    } catch (t: Throwable) {
                        lastErr = fmtErr("dm@1000", t)
                        attempts.add(lastErr)
                    }

                    try {
                        val vd = tryCreateViaDisplayManagerGlobalLegacy(name, width, height, dpi, surface, flags)
                        if (vd != null && vd.display != null && vd.display.displayId > 0) {
                            return@withEffectiveUid registerSession(vd)
                        }
                    } catch (t: Throwable) {
                        lastErr = fmtErr("dmg@1000", t)
                        attempts.add(lastErr)
                    }

                    try {
                        val direct = tryCreateViaIDisplayManagerBinder(
                            key, name, width, height, dpi, reader, surface, flags, callingPkg = "android"
                        )
                        if (direct != null && direct.displayId > 0) {
                            sessions[key] = direct
                            return@withEffectiveUid "OK ${direct.displayId}"
                        }
                    } catch (t: Throwable) {
                        lastErr = fmtErr("idm@1000", t)
                        attempts.add(lastErr)
                    }
                    null
                }
                if (sysResult != null) return sysResult
            }

            if (realUid == SHELL_UID || realUid == 0) {
                val shellResult = withEffectiveUid(SHELL_UID) {
                    try {
                        val direct = tryCreateViaIDisplayManagerBinder(
                            key, name, width, height, dpi, reader, surface, flags, callingPkg = "com.android.shell"
                        )
                        if (direct != null && direct.displayId > 0) {
                            sessions[key] = direct
                            return@withEffectiveUid "OK ${direct.displayId}"
                        }
                    } catch (t: Throwable) {
                        lastErr = fmtErr("idm@2000", t)
                        attempts.add(lastErr)
                    }
                    null
                }
                if (shellResult != null) return shellResult
            }
        }

        try {
            reader.close()
        } catch (_: Throwable) {
        }
        val ctxHint = if (cachedSystemContext == null) {
            "ctx=null(${systemContextError.ifBlank { "unknown" }})"
        } else {
            "ctx=ok"
        }
        val summary = attempts.distinct().takeLast(3).joinToString(" | ").ifBlank { lastErr }
        return "ERR sdk=${Build.VERSION.SDK_INT} uid=$realUid $ctxHint $summary"
    }

    private fun tryCreateViaDisplayManagerPublic(
        name: String,
        width: Int,
        height: Int,
        dpi: Int,
        surface: Surface,
        flags: Int
    ): VirtualDisplay? {
        val sysCtx = getSystemContext() ?: return null
        val ctxCls = Class.forName("android.content.Context")
        val dm = ctxCls.getMethod("getSystemService", String::class.java).invoke(sysCtx, "display") ?: return null
        val dmCls = dm.javaClass
        val method = dmCls.getMethod(
            "createVirtualDisplay",
            String::class.java,
            Int::class.javaPrimitiveType,
            Int::class.javaPrimitiveType,
            Int::class.javaPrimitiveType,
            Surface::class.java,
            Int::class.javaPrimitiveType
        )
        return method.invoke(dm, name, width, height, dpi, surface, flags) as? VirtualDisplay
    }

    @Volatile
    private var cachedSystemContext: Any? = null
    @Volatile
    private var systemContextError: String = ""

    private fun initSystemContextOnCurrentThread(): Any? {
        cachedSystemContext?.let { return it }
        return try {
            val atCls = Class.forName("android.app.ActivityThread")
            val currentAt = runCatching { atCls.getMethod("currentActivityThread").invoke(null) }.getOrNull()
                ?: atCls.getMethod("systemMain").invoke(null)
            val ctx = atCls.getMethod("getSystemContext").invoke(currentAt)
            if (ctx != null) {
                cachedSystemContext = ctx
                systemContextError = ""
            } else {
                systemContextError = "getSystemContext_null"
            }
            ctx
        } catch (t: Throwable) {
            systemContextError = "${t.javaClass.simpleName}:${t.cause?.message ?: t.message}".take(80)
            null
        }
    }

    private fun getSystemContext(): Any? {
        cachedSystemContext?.let { return it }
        // If called from a worker thread without Looper, prepare one safely before attempting fallback
        if (Looper.myLooper() == null) {
            runCatching { Looper.prepare() }
        }
        return initSystemContextOnCurrentThread()
    }

    private fun <T> withEffectiveUid(targetUid: Int, block: () -> T): T = synchronized(uidLock) {
        val canSwitch = runCatching { Os.geteuid() == 0 }.getOrDefault(false)
        if (!canSwitch || targetUid == 0) {
            return block()
        }
        var switchedGid = false
        var switchedUid = false
        try {
            // Drop egid first, then euid (root saved-uid stays 0 so we can restore immediately)
            runCatching {
                Os.setegid(targetUid)
                switchedGid = true
            }
            Os.seteuid(targetUid)
            switchedUid = true
            return block()
        } finally {
            // Restore euid first, then egid
            if (switchedUid) {
                runCatching { Os.seteuid(0) }
            }
            if (switchedGid) {
                runCatching { Os.setegid(0) }
            }
        }
    }

    /**
     * Fallback calling IDisplayManager.createVirtualDisplay directly via ServiceManager("display")
     * with a matching callingPkg ("android" for uid 1000, "com.android.shell" for uid 2000).
     */
    private fun tryCreateViaIDisplayManagerBinder(
        key: String,
        name: String,
        width: Int,
        height: Int,
        dpi: Int,
        reader: ImageReader,
        surface: Surface,
        flags: Int,
        callingPkg: String = "android"
    ): DisplaySession? {
        val smCls = Class.forName("android.os.ServiceManager")
        val binder = smCls.getMethod("getService", String::class.java).invoke(null, "display") as? android.os.IBinder
            ?: return null
        val stubCls = Class.forName("android.hardware.display.IDisplayManager\$Stub")
        val idm = stubCls.getMethod("asInterface", android.os.IBinder::class.java).invoke(null, binder) ?: return null
        val cbStubCls = Class.forName("android.hardware.display.IVirtualDisplayCallback\$Stub")
        val cbInterfaceCls = Class.forName("android.hardware.display.IVirtualDisplayCallback")
        val callbackBinder = android.os.Binder()
        val cbProxy = java.lang.reflect.Proxy.newProxyInstance(
            cbStubCls.classLoader,
            arrayOf(cbInterfaceCls)
        ) { _, method, _ ->
            when (method.name) {
                "asBinder" -> callbackBinder
                "toString" -> "IceCreamVDCallback($key)"
                "hashCode" -> key.hashCode()
                else -> null
            }
        }
        // Prefer real DisplayManagerGlobal.VirtualDisplayCallback (extends IVirtualDisplayCallback.Stub) when available
        val dmgCb = runCatching {
            val cbCls = Class.forName("android.hardware.display.DisplayManagerGlobal\$VirtualDisplayCallback")
            val ctor = cbCls.declaredConstructors.firstOrNull { it.parameterTypes.size == 2 }
            ctor?.isAccessible = true
            ctor?.newInstance(null, imageHandler)
        }.getOrNull() ?: cbProxy

        val methods = idm.javaClass.methods.filter { it.name == "createVirtualDisplay" }
        var createdDisplayId = -1
        for (m in methods) {
            val pt = m.parameterTypes
            val res = when {
                // Android 9-10 (10 params): (IVirtualDisplayCallback, IMediaProjection, String pkg, String name, int w, int h, int dpi, Surface, int flags, String uniqueId)
                pt.size == 10 && pt[2] == String::class.java && pt[3] == String::class.java ->
                    m.invoke(idm, dmgCb, null, callingPkg, name, width, height, dpi, surface, flags, "ice_$key")
                // Android 8 (9 params): (IVirtualDisplayCallback, IMediaProjection, String pkg, String name, int w, int h, int dpi, Surface, int flags)
                pt.size == 9 && pt[2] == String::class.java && pt[3] == String::class.java ->
                    m.invoke(idm, dmgCb, null, callingPkg, name, width, height, dpi, surface, flags)
                else -> continue
            }
            if (res is Int && res > 0) {
                createdDisplayId = res
                break
            }
        }
        if (createdDisplayId <= 0) return null

        val releaseFn = {
            runCatching {
                val rel = idm.javaClass.methods.firstOrNull {
                    it.name == "releaseVirtualDisplay" && it.parameterTypes.size == 1
                }
                rel?.invoke(idm, dmgCb)
            }
            Unit
        }
        return DisplaySession(
            key = key,
            displayId = createdDisplayId,
            width = width,
            height = height,
            dpi = dpi,
            imageReader = reader,
            virtualDisplay = null,
            releaseFn = releaseFn
        )
    }

    private fun tryCreateViaVirtualDisplayConfig(
        name: String,
        width: Int,
        height: Int,
        dpi: Int,
        surface: Surface,
        flags: Int
    ): VirtualDisplay? {
        val sysCtx = getSystemContext()
        val builderCls = Class.forName("android.hardware.display.VirtualDisplayConfig\$Builder")
        val builder = builderCls.getConstructor(
            String::class.java,
            Int::class.javaPrimitiveType,
            Int::class.javaPrimitiveType,
            Int::class.javaPrimitiveType
        ).newInstance(name, width, height, dpi)
        builderCls.getMethod("setSurface", Surface::class.java).invoke(builder, surface)
        builderCls.getMethod("setFlags", Int::class.javaPrimitiveType).invoke(builder, flags)
        val config = builderCls.getMethod("build").invoke(builder) ?: return null

        // A) Preferred on Android 14+: DisplayManager.createVirtualDisplay(VirtualDisplayConfig)
        if (sysCtx != null) {
            try {
                val ctxCls = Class.forName("android.content.Context")
                val dm = ctxCls.getMethod("getSystemService", String::class.java).invoke(sysCtx, "display")
                if (dm != null) {
                    val m = dm.javaClass.methods.firstOrNull {
                        it.name == "createVirtualDisplay" &&
                            it.parameterTypes.size == 1 &&
                            it.parameterTypes[0].name.endsWith("VirtualDisplayConfig")
                    }
                    val res = m?.invoke(dm, config)
                    if (res is VirtualDisplay) return res
                }
            } catch (_: Throwable) {
                // Fall through to DisplayManagerGlobal
            }
        }

        // B) DisplayManagerGlobal.createVirtualDisplay with real system Context (Android 11-15)
        val dmgCls = Class.forName("android.hardware.display.DisplayManagerGlobal")
        val dmg = dmgCls.getMethod("getInstance").invoke(null) ?: return null
        val methods = dmgCls.methods.filter { it.name == "createVirtualDisplay" }
        for (m in methods) {
            val pt = m.parameterTypes
            if (pt.size == 5 && pt[2].name.endsWith("VirtualDisplayConfig")) {
                val res = m.invoke(dmg, sysCtx, null, config, null, directExecutor)
                if (res is VirtualDisplay) return res
            } else if (pt.size == 4 && pt[1].name.endsWith("VirtualDisplayConfig")) {
                val res = m.invoke(dmg, sysCtx, config, null, directExecutor)
                if (res is VirtualDisplay) return res
            }
        }
        return null
    }

    private fun tryCreateViaDisplayManagerGlobalLegacy(
        name: String,
        width: Int,
        height: Int,
        dpi: Int,
        surface: Surface,
        flags: Int
    ): VirtualDisplay? {
        val sysCtx = getSystemContext()
        val dmgCls = Class.forName("android.hardware.display.DisplayManagerGlobal")
        val dmg = dmgCls.getMethod("getInstance").invoke(null) ?: return null
        val methods = dmgCls.methods.filter { it.name == "createVirtualDisplay" }
        for (m in methods) {
            val pt = m.parameterTypes
            val res = when {
                // 11-param (Android 10 API 29): (Context, MediaProjection, String, int, int, int, Surface, int, Callback, Handler, String)
                pt.size == 11 && pt[2] == String::class.java ->
                    m.invoke(dmg, sysCtx, null, name, width, height, dpi, surface, flags, null, imageHandler, null)
                // 10-param (Android 9/10): (Context, MediaProjection, String, int, int, int, Surface, int, Callback, Handler)
                pt.size == 10 && pt[2] == String::class.java ->
                    m.invoke(dmg, sysCtx, null, name, width, height, dpi, surface, flags, null, imageHandler)
                // 9-param: (Context, MediaProjection, String, int, int, int, Surface, int, Callback)
                pt.size == 9 && pt[2] == String::class.java ->
                    m.invoke(dmg, sysCtx, null, name, width, height, dpi, surface, flags, null)
                // 8-param: (Context, String, int, int, int, Surface, int, Callback) or (Context, MediaProjection, String, ...)
                pt.size == 8 && pt[1] == String::class.java ->
                    m.invoke(dmg, sysCtx, name, width, height, dpi, surface, flags, null)
                // 7-param: (Context, String, int, int, int, Surface, int)
                pt.size == 7 &&
                    pt[1] == String::class.java &&
                    pt[2] == Int::class.javaPrimitiveType &&
                    pt[3] == Int::class.javaPrimitiveType &&
                    pt[4] == Int::class.javaPrimitiveType ->
                    m.invoke(dmg, sysCtx, name, width, height, dpi, surface, flags)
                else -> null
            }
            if (res is VirtualDisplay) return res
        }
        return null
    }

    @Volatile
    private var cachedInjectMethod: Method? = null
    @Volatile
    private var cachedInputManager: Any? = null
    @Volatile
    private var cachedSetDisplayIdMethod: Method? = null
    @Volatile
    private var cachedKeySetDisplayIdMethod: Method? = null

    private fun resolveInputManagerAndInject(): Pair<Any, Method>? {
        val im = cachedInputManager ?: run {
            val candidates = listOf(
                "android.hardware.input.InputManager",
                "android.hardware.input.InputManagerGlobal"
            )
            var resolved: Any? = null
            for (clsName in candidates) {
                try {
                    val cls = Class.forName(clsName)
                    val inst = cls.getMethod("getInstance").invoke(null)
                    if (inst != null) {
                        resolved = inst
                        break
                    }
                } catch (_: Throwable) {
                }
            }
            resolved?.also { cachedInputManager = it }
        } ?: return null
        val inject = cachedInjectMethod ?: im.javaClass
            .getMethod("injectInputEvent", android.view.InputEvent::class.java, Int::class.javaPrimitiveType)
            .also { cachedInjectMethod = it }
        return im to inject
    }

    private fun injectKeyEvent(displayId: Int, keyCode: Int): Boolean = try {
        val (im, inject) = resolveInputManagerAndInject() ?: return false
        val setDisp = cachedKeySetDisplayIdMethod ?: KeyEvent::class.java
            .getMethod("setDisplayId", Int::class.javaPrimitiveType)
            .also { cachedKeySetDisplayIdMethod = it }
        val now = SystemClock.uptimeMillis()
        val down = KeyEvent(
            now,
            now,
            KeyEvent.ACTION_DOWN,
            keyCode,
            0,
            0,
            android.view.KeyCharacterMap.VIRTUAL_KEYBOARD,
            0,
            0,
            InputDevice.SOURCE_KEYBOARD
        )
        setDisp.invoke(down, displayId)
        val okDown = inject.invoke(im, down, INJECT_INPUT_EVENT_MODE_ASYNC) == true
        SystemClock.sleep(16L)
        val up = KeyEvent(
            now,
            SystemClock.uptimeMillis(),
            KeyEvent.ACTION_UP,
            keyCode,
            0,
            0,
            android.view.KeyCharacterMap.VIRTUAL_KEYBOARD,
            0,
            0,
            InputDevice.SOURCE_KEYBOARD
        )
        setDisp.invoke(up, displayId)
        val okUp = inject.invoke(im, up, INJECT_INPUT_EVENT_MODE_ASYNC) == true
        okDown && okUp
    } catch (_: Throwable) {
        false
    }

    private fun injectMotionEvent(
        displayId: Int,
        action: Int,
        x: Float,
        y: Float,
        downTimeMs: Long
    ): Boolean = try {
        val now = SystemClock.uptimeMillis()
        val ev = MotionEvent.obtain(downTimeMs, now, action, x, y, 0)
        try {
            ev.source = InputDevice.SOURCE_TOUCHSCREEN
            val setDisp = cachedSetDisplayIdMethod ?: MotionEvent::class.java
                .getMethod("setDisplayId", Int::class.javaPrimitiveType)
                .also { cachedSetDisplayIdMethod = it }
            setDisp.invoke(ev, displayId)

            val (im, inject) = resolveInputManagerAndInject() ?: return false
            val res = inject.invoke(im, ev, INJECT_INPUT_EVENT_MODE_ASYNC)
            res == true
        } finally {
            ev.recycle()
        }
    } catch (_: Throwable) {
        false
    }

    private fun execInput(vararg args: String): Boolean {
        val bin = if (java.io.File("/system/bin/input").exists()) "/system/bin/input" else "input"
        return try {
            val cmd = arrayOf(bin) + args
            val proc = Runtime.getRuntime().exec(cmd)
            proc.waitFor() == 0
        } catch (_: Throwable) {
            false
        }
    }

    private fun readLineAscii(input: DataInputStream): String? {
        val baos = ByteArrayOutputStream(128)
        while (true) {
            val b = input.read()
            if (b == -1) return if (baos.size() == 0) null else baos.toString("UTF-8")
            if (b == '\n'.code) break
            if (b != '\r'.code) baos.write(b)
            if (baos.size() > 4096) break
        }
        return baos.toString("UTF-8")
    }

    private fun writeLine(output: DataOutputStream, text: String) {
        output.write((text + "\n").toByteArray(StandardCharsets.UTF_8))
        output.flush()
    }
}
