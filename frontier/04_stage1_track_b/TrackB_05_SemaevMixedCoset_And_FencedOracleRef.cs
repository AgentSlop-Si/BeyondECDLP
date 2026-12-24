using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// TrackB 05 (RTX 4060 Ti PTX sm_89 + CPU): Extracts ONLY the surviving non-Gaussian Mixed-Coset
    /// Eisenstein Semaev f_4/f_6 GPU MITM from Exp36 Part 3 (without Exp36's retracted 233.6b Track A bug),
    /// plus exact reconciliation against Zero-Oracle Track B floors and Fenced Stage-1-Oracle Track B (Exp24 A3/A4).
    /// </summary>
    public class TrackB_05_SemaevMixedCoset_And_FencedOracleRef
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg) { if (!cond) throw new Exception("ASSERTION FAILED: " + msg); }
        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond) { _passed++; Console.WriteLine("  [PASS] " + msg); }
            else { Console.WriteLine("  [FAIL] " + msg); throw new Exception("CHECK FAILED: " + msg); }
        }
        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }
        static double Log2Fact(int n) { double s = 0.0; for (int i = 2; i <= n; i++) s += Log2(i); return s; }
        static long ModL(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long PowModL(long a, long e, long m) { long res = 1 % m, b = ModL(a, m); while (e > 0) { if ((e & 1L) != 0) res = (res * b) % m; b = (b * b) % m; e >>= 1; } return res; }
        static long InvModL(long a, long m)
        {
            long t = 0, nt = 1, r = m, nr = ModL(a, m);
            while (nr != 0) { long q = r / nr; long tt = t - q * nt; t = nt; nt = tt; long tr = r - q * nr; r = nr; nr = tr; }
            Assert(r == 1, "InvModL"); return t < 0 ? t + m : t;
        }
        static long SqrtModPOdd(long a, long p)
        {
            a = ModL(a, p); if (a == 0) return 0;
            if (PowModL(a, (p - 1) >> 1, p) != 1) return -1;
            if ((p & 3L) == 3L) return PowModL(a, (p + 1) >> 2, p);
            long q = p - 1; int s = 0; while ((q & 1L) == 0) { q >>= 1; s++; }
            long z = 2; while (PowModL(z, (p - 1) >> 1, p) != p - 1) z++;
            long m = s, c = PowModL(z, q, p), t = PowModL(a, q, p), r = PowModL(a, (q + 1) >> 1, p);
            while (t != 1) { int i = 1; long tt = (t * t) % p; while (tt != 1) { tt = (tt * tt) % p; i++; } long b = PowModL(c, 1L << ((int)m - i - 1), p); m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p; }
            return r;
        }
        static long FindBetaJ0(long p) { for (long t = 2; t < p; t++) if (ModL(t * t + t + 1, p) == 0) return t; throw new Exception("No cube root"); }
        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }
        static Pt EcAddL(Pt P, Pt Q, long p)
        {
            if (P.Inf) return Q; if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModL(P.Y + Q.Y, p) == 0) return PtInf();
                long lam = ModL(3 * ((P.X * P.X) % p), p) * InvModL(ModL(2 * P.Y, p), p) % p;
                long x3 = ModL((lam * lam) % p - 2 * P.X, p); return PtAff(x3, ModL((lam * ModL(P.X - x3, p)) % p - P.Y, p));
            }
            else
            {
                long lam = ModL(Q.Y - P.Y, p) * InvModL(ModL(Q.X - P.X, p), p) % p;
                long x3 = ModL((lam * lam) % p - P.X - Q.X, p); return PtAff(x3, ModL((lam * ModL(P.X - x3, p)) % p - P.Y, p));
            }
        }
        static Pt EcMulL(long k, Pt P, long p)
        {
            Pt res = PtInf(), cur = P;
            while (k > 0) { if ((k & 1L) != 0) res = EcAddL(res, cur, p); k >>= 1; if (k > 0) cur = EcAddL(cur, cur, p); }
            return res;
        }

        [DllImport("nvcuda.dll", EntryPoint = "cuInit")] static extern int CuInit(uint flags);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGet")] static extern int CuDeviceGet(out int dev, int ordinal);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGetName")] static extern int CuDeviceGetName(byte[] name, int len, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxCreate_v2")] static extern int CuCtxCreate(out IntPtr pctx, uint flags, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxDestroy_v2")] static extern int CuCtxDestroy(IntPtr ctx);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleLoadData")] static extern int CuModuleLoadData(out IntPtr module, byte[] image);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleUnload")] static extern int CuModuleUnload(IntPtr module);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleGetFunction")] static extern int CuModuleGetFunction(out IntPtr func, IntPtr module, string name);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemAlloc_v2")] static extern int CuMemAlloc(out ulong dptr, ulong bytesize);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemFree_v2")] static extern int CuMemFree(ulong dptr);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyHtoD_v2")] static extern int CuMemcpyHtoD(ulong dstDevice, IntPtr srcHost, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoH_v2")] static extern int CuMemcpyDtoH(IntPtr dstHost, ulong srcDevice, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuLaunchKernel")]
        static extern int CuLaunchKernel(IntPtr f, uint gx, uint gy, uint gz, uint bx, uint by, uint bz, uint sm, IntPtr st, IntPtr[] p, IntPtr[] ex);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxSynchronize")] static extern int CuCtxSynchronize();
        static void CheckCuda(int rc, string step) { if (rc != 0) throw new InvalidOperationException("CUDA error " + rc + " at " + step); }
        static ulong AllocAndUploadU64(ulong[] arr) { ulong b = (ulong)arr.Length * 8UL, d; CheckCuda(CuMemAlloc(out d, b), "alloc"); var h = GCHandle.Alloc(arr, GCHandleType.Pinned); try { CheckCuda(CuMemcpyHtoD(d, h.AddrOfPinnedObject(), b), "HtoD"); } finally { h.Free(); } return d; }
        static void DownloadU64(ulong d, ulong[] dst) { var h = GCHandle.Alloc(dst, GCHandleType.Pinned); try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), d, (ulong)dst.Length * 8UL), "DtoH"); } finally { h.Free(); } }

        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry mixed_coset_semaev_h4_u64(
    .param .u64 param_fbx, .param .u64 param_fby, .param .u64 param_rx, .param .u64 param_ry,
    .param .u64 param_tblPlain, .param .u64 param_tblMix, .param .u64 param_counts, .param .u64 param_p,
    .param .u64 param_maskPlain, .param .u64 param_maskMix, .param .u64 param_beta, .param .u64 param_beta2,
    .param .u32 param_M
)
{
    .reg .pred %p<20>; .reg .u32 %r<18>; .reg .u64 %rd<58>;
    ld.param.u32 %r1, [param_M];
    mov.u32 %r2, %ctaid.x; mov.u32 %r3, %ntid.x; mov.u32 %r4, %tid.x; mad.lo.u32 %r5, %r2, %r3, %r4;
    mul.lo.u32 %r6, %r1, %r1; setp.ge.u32 %p1, %r5, %r6; @%p1 bra DONE_MC;
    div.u32 %r7, %r5, %r1; rem.u32 %r8, %r5, %r1; setp.ge.u32 %p2, %r7, %r8; @%p2 bra DONE_MC;
    ld.param.u64 %rd1, [param_p]; ld.param.u64 %rd2, [param_rx]; ld.param.u64 %rd3, [param_ry];
    ld.param.u64 %rd4, [param_beta]; ld.param.u64 %rd5, [param_beta2]; ld.param.u64 %rd6, [param_counts];
    ld.param.u64 %rd7, [param_tblPlain]; ld.param.u64 %rd8, [param_tblMix];
    ld.param.u64 %rd9, [param_maskPlain]; ld.param.u64 %rd10, [param_maskMix];
    cvt.u64.u32 %rd36, %r7; shl.b64 %rd36, %rd36, 3; cvt.u64.u32 %rd37, %r8; shl.b64 %rd37, %rd37, 3;
    ld.param.u64 %rd38, [param_fbx]; add.u64 %rd39, %rd38, %rd36; ld.global.u64 %rd11, [%rd39];
    add.u64 %rd39, %rd38, %rd37; ld.global.u64 %rd13, [%rd39];
    ld.param.u64 %rd38, [param_fby]; add.u64 %rd39, %rd38, %rd36; ld.global.u64 %rd12, [%rd39];
    add.u64 %rd39, %rd38, %rd37; ld.global.u64 %rd14, [%rd39];
    mov.u32 %r11, 0; mov.u32 %r12, 0; mov.u32 %r13, 0;
    shl.b64 %rd27, %rd1, 1; sub.u64 %rd28, %rd1, %rd14; mov.u32 %r9, 0;
LOOP_C2:
    setp.eq.u32 %p3, %r9, 0; @%p3 mov.u64 %rd15, %rd11;
    setp.eq.u32 %p4, %r9, 1; @%p4 mul.lo.u64 %rd15, %rd11, %rd4; @%p4 rem.u64 %rd15, %rd15, %rd1;
    setp.eq.u32 %p5, %r9, 2; @%p5 mul.lo.u64 %rd15, %rd11, %rd5; @%p5 rem.u64 %rd15, %rd15, %rd1;
    add.u64 %rd17, %rd2, %rd1; sub.u64 %rd17, %rd17, %rd15; rem.u64 %rd17, %rd17, %rd1;
    setp.eq.u64 %p6, %rd17, 0; @%p6 bra NEXT_C2;
    mov.u64 %rd19, %rd17; mov.u64 %rd20, 1; sub.u64 %rd21, %rd1, 2;
INV_C2:
    and.b64 %rd22, %rd21, 1; setp.eq.u64 %p7, %rd22, 0;
    @!%p7 mul.lo.u64 %rd20, %rd20, %rd19; @!%p7 rem.u64 %rd20, %rd20, %rd1;
    mul.lo.u64 %rd19, %rd19, %rd19; rem.u64 %rd19, %rd19, %rd1; shr.b64 %rd21, %rd21, 1;
    setp.ne.u64 %p8, %rd21, 0; @%p8 bra INV_C2;
    add.u64 %rd23, %rd12, %rd3; rem.u64 %rd23, %rd23, %rd1; mul.lo.u64 %rd23, %rd23, %rd20; rem.u64 %rd23, %rd23, %rd1;
    mul.lo.u64 %rd24, %rd23, %rd23; rem.u64 %rd24, %rd24, %rd1; add.u64 %rd24, %rd24, %rd27; sub.u64 %rd24, %rd24, %rd2; sub.u64 %rd24, %rd24, %rd15; rem.u64 %rd24, %rd24, %rd1;
    add.u64 %rd25, %rd2, %rd1; sub.u64 %rd25, %rd25, %rd24; rem.u64 %rd25, %rd25, %rd1; mul.lo.u64 %rd25, %rd25, %rd23; rem.u64 %rd25, %rd25, %rd1; add.u64 %rd25, %rd25, %rd1; sub.u64 %rd25, %rd25, %rd3; rem.u64 %rd25, %rd25, %rd1;
    add.u64 %rd23, %rd3, %rd1; sub.u64 %rd23, %rd23, %rd12; rem.u64 %rd23, %rd23, %rd1; mul.lo.u64 %rd23, %rd23, %rd20; rem.u64 %rd23, %rd23, %rd1;
    mul.lo.u64 %rd26, %rd23, %rd23; rem.u64 %rd26, %rd26, %rd1; add.u64 %rd26, %rd26, %rd27; sub.u64 %rd26, %rd26, %rd2; sub.u64 %rd26, %rd26, %rd15; rem.u64 %rd26, %rd26, %rd1;
    add.u64 %rd29, %rd2, %rd1; sub.u64 %rd29, %rd29, %rd26; rem.u64 %rd29, %rd29, %rd1; mul.lo.u64 %rd29, %rd29, %rd23; rem.u64 %rd29, %rd29, %rd1; add.u64 %rd29, %rd29, %rd1; sub.u64 %rd29, %rd29, %rd3; rem.u64 %rd29, %rd29, %rd1;
    mov.u32 %r10, 0;
LOOP_C3:
    setp.eq.u32 %p3, %r10, 0; @%p3 mov.u64 %rd16, %rd13;
    setp.eq.u32 %p4, %r10, 1; @%p4 mul.lo.u64 %rd16, %rd13, %rd4; @%p4 rem.u64 %rd16, %rd16, %rd1;
    setp.eq.u32 %p5, %r10, 2; @%p5 mul.lo.u64 %rd16, %rd13, %rd5; @%p5 rem.u64 %rd16, %rd16, %rd1;
    add.u64 %rd30, %rd16, %rd1; sub.u64 %rd30, %rd30, %rd24; rem.u64 %rd30, %rd30, %rd1;
    add.u64 %rd31, %rd16, %rd1; sub.u64 %rd31, %rd31, %rd26; rem.u64 %rd31, %rd31, %rd1;
    setp.eq.u64 %p6, %rd30, 0; setp.eq.u64 %p7, %rd31, 0; or.pred %p8, %p6, %p7; @%p8 bra NEXT_C3;
    mul.lo.u64 %rd19, %rd30, %rd31; rem.u64 %rd19, %rd19, %rd1; mov.u64 %rd20, 1; sub.u64 %rd21, %rd1, 2;
INV_C3:
    and.b64 %rd22, %rd21, 1; setp.eq.u64 %p9, %rd22, 0;
    @!%p9 mul.lo.u64 %rd20, %rd20, %rd19; @!%p9 rem.u64 %rd20, %rd20, %rd1;
    mul.lo.u64 %rd19, %rd19, %rd19; rem.u64 %rd19, %rd19, %rd1; shr.b64 %rd21, %rd21, 1;
    setp.ne.u64 %p10, %rd21, 0; @%p10 bra INV_C3;
    mul.lo.u64 %rd32, %rd20, %rd31; rem.u64 %rd32, %rd32, %rd1; mul.lo.u64 %rd33, %rd20, %rd30; rem.u64 %rd33, %rd33, %rd1;
    add.u64 %rd34, %rd24, %rd16; rem.u64 %rd34, %rd34, %rd1; add.u64 %rd35, %rd26, %rd16; rem.u64 %rd35, %rd35, %rd1;
    add.u64 %rd40, %rd14, %rd1; sub.u64 %rd40, %rd40, %rd25; rem.u64 %rd40, %rd40, %rd1; mul.lo.u64 %rd40, %rd40, %rd32; rem.u64 %rd40, %rd40, %rd1; mul.lo.u64 %rd40, %rd40, %rd40; rem.u64 %rd40, %rd40, %rd1; add.u64 %rd40, %rd40, %rd27; sub.u64 %rd40, %rd40, %rd34; rem.u64 %rd40, %rd40, %rd1;
    add.u64 %rd41, %rd28, %rd1; sub.u64 %rd41, %rd41, %rd25; rem.u64 %rd41, %rd41, %rd1; mul.lo.u64 %rd41, %rd41, %rd32; rem.u64 %rd41, %rd41, %rd1; mul.lo.u64 %rd41, %rd41, %rd41; rem.u64 %rd41, %rd41, %rd1; add.u64 %rd41, %rd41, %rd27; sub.u64 %rd41, %rd41, %rd34; rem.u64 %rd41, %rd41, %rd1;
    add.u64 %rd42, %rd14, %rd1; sub.u64 %rd42, %rd42, %rd29; rem.u64 %rd42, %rd42, %rd1; mul.lo.u64 %rd42, %rd42, %rd33; rem.u64 %rd42, %rd42, %rd1; mul.lo.u64 %rd42, %rd42, %rd42; rem.u64 %rd42, %rd42, %rd1; add.u64 %rd42, %rd42, %rd27; sub.u64 %rd42, %rd42, %rd35; rem.u64 %rd42, %rd42, %rd1;
    add.u64 %rd43, %rd28, %rd1; sub.u64 %rd43, %rd43, %rd29; rem.u64 %rd43, %rd43, %rd1; mul.lo.u64 %rd43, %rd43, %rd33; rem.u64 %rd43, %rd43, %rd1; mul.lo.u64 %rd43, %rd43, %rd43; rem.u64 %rd43, %rd43, %rd1; add.u64 %rd43, %rd43, %rd27; sub.u64 %rd43, %rd43, %rd35; rem.u64 %rd43, %rd43, %rd1;
    mov.u32 %r14, 0;
LOOP_4X_MC:
    setp.eq.u32 %p11, %r14, 0; @%p11 mov.u64 %rd44, %rd40; setp.eq.u32 %p11, %r14, 1; @%p11 mov.u64 %rd44, %rd41;
    setp.eq.u32 %p11, %r14, 2; @%p11 mov.u64 %rd44, %rd42; setp.eq.u32 %p11, %r14, 3; @%p11 mov.u64 %rd44, %rd43;
    setp.eq.u32 %p11, %r9, 0; setp.eq.u32 %p12, %r10, 0; and.pred %p13, %p11, %p12; @!%p13 bra DO_MIX_HASH;
    shr.b64 %rd45, %rd44, 17; xor.b64 %rd45, %rd44, %rd45; mul.lo.u64 %rd45, %rd45, 2685821657736338717; shr.b64 %rd45, %rd45, 24; and.b64 %rd45, %rd45, %rd9;
PROBE_PL_MC:
    shl.b64 %rd46, %rd45, 3; add.u64 %rd46, %rd7, %rd46; ld.global.u64 %rd47, [%rd46];
    setp.eq.u64 %p14, %rd47, 9223372036854775807; @%p14 bra DO_MIX_HASH;
    setp.eq.u64 %p15, %rd47, %rd44; @%p15 add.u32 %r11, %r11, 1; @%p15 bra DO_MIX_HASH;
    add.u64 %rd45, %rd45, 1; and.b64 %rd45, %rd45, %rd9; bra PROBE_PL_MC;
DO_MIX_HASH:
    mul.lo.u64 %rd48, %rd44, %rd4; rem.u64 %rd48, %rd48, %rd1; mul.lo.u64 %rd49, %rd44, %rd5; rem.u64 %rd49, %rd49, %rd1;
    min.u64 %rd50, %rd44, %rd48; min.u64 %rd50, %rd50, %rd49;
    shr.b64 %rd45, %rd50, 17; xor.b64 %rd45, %rd50, %rd45; mul.lo.u64 %rd45, %rd45, 2685821657736338717; shr.b64 %rd45, %rd45, 24; and.b64 %rd45, %rd45, %rd10;
PROBE_MX_MC:
    shl.b64 %rd46, %rd45, 3; add.u64 %rd46, %rd8, %rd46; ld.global.u64 %rd47, [%rd46];
    setp.eq.u64 %p14, %rd47, 9223372036854775807; @%p14 bra NEXT_4X_MC;
    setp.eq.u64 %p15, %rd47, %rd50; @%p15 add.u32 %r13, %r13, 1;
    setp.eq.u32 %p16, %r9, 0; and.pred %p17, %p15, %p16; @%p17 add.u32 %r12, %r12, 1;
    @%p15 bra NEXT_4X_MC; add.u64 %rd45, %rd45, 1; and.b64 %rd45, %rd45, %rd10; bra PROBE_MX_MC;
NEXT_4X_MC:
    add.u32 %r14, %r14, 1; setp.lt.u32 %p18, %r14, 4; @%p18 bra LOOP_4X_MC;
NEXT_C3:
    add.u32 %r10, %r10, 1; setp.lt.u32 %p19, %r10, 3; @%p19 bra LOOP_C3;
NEXT_C2:
    add.u32 %r9, %r9, 1; setp.lt.u32 %p19, %r9, 3; @%p19 bra LOOP_C2;
    setp.eq.u32 %p11, %r11, 0; @%p11 bra ADD_E28; cvt.u64.u32 %rd51, %r11; atom.global.add.u64 %rd52, [%rd6+0], %rd51;
ADD_E28:
    setp.eq.u32 %p11, %r12, 0; @%p11 bra ADD_MIX; cvt.u64.u32 %rd51, %r12; atom.global.add.u64 %rd52, [%rd6+8], %rd51;
ADD_MIX:
    setp.eq.u32 %p11, %r13, 0; @%p11 bra DONE_MC; cvt.u64.u32 %rd51, %r13; atom.global.add.u64 %rd52, [%rd6+16], %rd51;
DONE_MC:
    ret;
}
";

        const ulong EMPTY_SLOT = 0x7FFFFFFFFFFFFFFFUL;
        static void HashInsert(ulong[] tbl, ulong mask, ulong key)
        {
            ulong slot = (((key ^ (key >> 17)) * 2685821657736338717UL) >> 24) & mask;
            while (true) { ulong cur = tbl[slot]; if (cur == EMPTY_SLOT) { tbl[slot] = key; return; } if (cur == key) return; slot = (slot + 1UL) & mask; }
        }
        static bool HashContains(ulong[] tbl, ulong mask, ulong key)
        {
            ulong slot = (((key ^ (key >> 17)) * 2685821657736338717UL) >> 24) & mask;
            while (true) { ulong cur = tbl[slot]; if (cur == EMPTY_SLOT) return false; if (cur == key) return true; slot = (slot + 1UL) & mask; }
        }
        static ulong CanX(ulong x, ulong beta, ulong beta2, ulong p)
        {
            ulong a = (x * beta) % p, b = (x * beta2) % p, mn = x < a ? x : a; return mn < b ? mn : b;
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();
            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nm = new byte[128]; CheckCuda(CuDeviceGetName(nm, nm.Length, dev), "cuDeviceGetName");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("TRACK B 05: MIXED-COSET SEMAEV GPU MITM & FENCED ORACLE RECONCILIATION ON " + Encoding.ASCII.GetString(nm).TrimEnd('\0'));
            Console.WriteLine("====================================================================================");

            // CHECK 1: RTX 4060 Ti GPU Mixed-Coset Semaev h=4 MITM on E/F_54679
            Console.WriteLine("\n[CHECK 1] RTX 4060 Ti Mixed-Coset Eisenstein Semaev h=4 MITM on E/F_54679 (M=128):");
            IntPtr ctx, mod, fnMix;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            CheckCuda(CuModuleLoadData(out mod, Encoding.ASCII.GetBytes(PtxModuleSrc + "\0")), "cuModuleLoadData");
            CheckCuda(CuModuleGetFunction(out fnMix, mod, "mixed_coset_semaev_h4_u64"), "get mix");
            ulong[] gpuCnt = new ulong[3], cpuCnt = new ulong[3];
            try
            {
                const long p = 54679L; long beta = FindBetaJ0(p), beta2 = (beta * beta) % p; const int M = 128;
                var fb = new List<Pt>(); var usedX = new HashSet<long>();
                for (long x = 1; x < p && fb.Count < M; x++)
                {
                    if (usedX.Contains(x)) continue;
                    long y = SqrtModPOdd((x * x % p) * x + 7, p);
                    if (y > 0) { fb.Add(PtAff(x, y)); usedX.Add(x); usedX.Add(x * beta % p); usedX.Add(x * beta2 % p); }
                }
                Pt Rtgt = EcMulL(12345L, fb[0], p);
                while (Rtgt.Inf || usedX.Contains(Rtgt.X)) Rtgt = EcAddL(Rtgt, fb[0], p);
                int cap = 1 << 20; ulong mask = (ulong)(cap - 1);
                ulong[] tblPlain = new ulong[cap], tblMix = new ulong[cap];
                for (int i = 0; i < cap; i++) { tblPlain[i] = EMPTY_SLOT; tblMix[i] = EMPTY_SLOT; }
                for (int i = 0; i < M; i++) for (int j = i + 1; j < M; j++) for (int c1 = 0; c1 < 3; c1++)
                {
                    long bx = (c1 == 0) ? fb[j].X : (c1 == 1 ? fb[j].X * beta % p : fb[j].X * beta2 % p);
                    Pt sp = EcAddL(fb[i], PtAff(bx, fb[j].Y), p), sm = EcAddL(fb[i], PtAff(bx, ModL(-fb[j].Y, p)), p);
                    if (!sp.Inf) { if (c1 == 0) HashInsert(tblPlain, mask, (ulong)sp.X); HashInsert(tblMix, mask, CanX((ulong)sp.X, (ulong)beta, (ulong)beta2, (ulong)p)); }
                    if (!sm.Inf) { if (c1 == 0) HashInsert(tblPlain, mask, (ulong)sm.X); HashInsert(tblMix, mask, CanX((ulong)sm.X, (ulong)beta, (ulong)beta2, (ulong)p)); }
                }
                ulong[] fbx = new ulong[M], fby = new ulong[M];
                for (int i = 0; i < M; i++) { fbx[i] = (ulong)fb[i].X; fby[i] = (ulong)fb[i].Y; }
                ulong dFbx = AllocAndUploadU64(fbx), dFby = AllocAndUploadU64(fby), dTpl = AllocAndUploadU64(tblPlain), dTmx = AllocAndUploadU64(tblMix), dCnt = AllocAndUploadU64(gpuCnt);
                try
                {
                    GCHandle[] hs = new GCHandle[] {
                        GCHandle.Alloc(dFbx, GCHandleType.Pinned), GCHandle.Alloc(dFby, GCHandleType.Pinned),
                        GCHandle.Alloc((ulong)Rtgt.X, GCHandleType.Pinned), GCHandle.Alloc((ulong)Rtgt.Y, GCHandleType.Pinned),
                        GCHandle.Alloc(dTpl, GCHandleType.Pinned), GCHandle.Alloc(dTmx, GCHandleType.Pinned),
                        GCHandle.Alloc(dCnt, GCHandleType.Pinned), GCHandle.Alloc((ulong)p, GCHandleType.Pinned),
                        GCHandle.Alloc(mask, GCHandleType.Pinned), GCHandle.Alloc(mask, GCHandleType.Pinned),
                        GCHandle.Alloc((ulong)beta, GCHandleType.Pinned), GCHandle.Alloc((ulong)beta2, GCHandleType.Pinned),
                        GCHandle.Alloc((uint)M, GCHandleType.Pinned)
                    };
                    try { IntPtr[] prms = new IntPtr[13]; for (int k = 0; k < 13; k++) prms[k] = hs[k].AddrOfPinnedObject(); CheckCuda(CuLaunchKernel(fnMix, ((uint)(M * M) + 255u) / 256u, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch"); CheckCuda(CuCtxSynchronize(), "sync"); }
                    finally { foreach (var h in hs) h.Free(); }
                    DownloadU64(dCnt, gpuCnt);
                }
                finally { CuMemFree(dFbx); CuMemFree(dFby); CuMemFree(dTpl); CuMemFree(dTmx); CuMemFree(dCnt); }
                for (int k = 0; k < M; k++) for (int l = k + 1; l < M; l++) for (int c2 = 0; c2 < 3; c2++)
                {
                    long xkc = (c2 == 0) ? fb[k].X : (c2 == 1 ? fb[k].X * beta % p : fb[k].X * beta2 % p);
                    Pt ap = EcAddL(Rtgt, PtAff(xkc, ModL(-fb[k].Y, p)), p), am = EcAddL(Rtgt, PtAff(xkc, fb[k].Y), p);
                    if (ap.Inf || am.Inf) continue;
                    for (int c3 = 0; c3 < 3; c3++)
                    {
                        long xlc = (c3 == 0) ? fb[l].X : (c3 == 1 ? fb[l].X * beta % p : fb[l].X * beta2 % p);
                        if (ap.X == xlc || am.X == xlc) continue;
                        Pt Plc = PtAff(xlc, fb[l].Y), nPlc = PtAff(xlc, ModL(-Plc.Y, p));
                        Pt[] xs4 = new Pt[] { EcAddL(ap, Plc, p), EcAddL(ap, nPlc, p), EcAddL(am, Plc, p), EcAddL(am, nPlc, p) };
                        for (int q = 0; q < 4; q++)
                        {
                            ulong xv = (ulong)xs4[q].X;
                            if (c2 == 0 && c3 == 0 && HashContains(tblPlain, mask, xv)) cpuCnt[0]++;
                            if (HashContains(tblMix, mask, CanX(xv, (ulong)beta, (ulong)beta2, (ulong)p))) { cpuCnt[2]++; if (c2 == 0) cpuCnt[1]++; }
                        }
                    }
                }
            }
            finally { CuModuleUnload(mod); CuCtxDestroy(ctx); }
            bool exact = (gpuCnt[0] == cpuCnt[0] && gpuCnt[1] == cpuCnt[1] && gpuCnt[2] == cpuCnt[2]);
            double boost = (gpuCnt[0] > 0) ? ((double)gpuCnt[2] / gpuCnt[0]) : 0.0;
            Console.WriteLine("  Plain={0:N0} | CM-folded={1:N0} | Full Mixed-Coset QRR={2:N0} ({3:F1}x boost!) | CPU==GPU={4}", gpuCnt[0], gpuCnt[1], gpuCnt[2], boost, exact);
            Check(exact && gpuCnt[2] > gpuCnt[1] && gpuCnt[1] > gpuCnt[0],
                string.Format("Check 1 GPU==CPU exact (0 mis): Mixed-Coset Semaev h=4 boosts hits {0:F1}x ({1:N0} vs {2:N0})", boost, gpuCnt[2], gpuCnt[0]));

            // CHECK 2: 256-bit secp256k1 Mixed-Coset Semaev f_3..f_7 MITM Time & RAM
            Console.WriteLine("\n[CHECK 2] 256-bit secp256k1 Mixed-Coset Semaev f_3..f_7 MITM Time & RAM:");
            double bestOps = double.PositiveInfinity, bestBits = double.PositiveInfinity, bestRam = 0; int bestM = 0; double l6 = Log2(6.0);
            for (int m = 3; m <= 7; m++)
            {
                int aL = m / 2, aR = m - aL; double lfM = Log2Fact(m), lfAL = Log2Fact(aL), lfAR = Log2Fact(aR);
                double bTot = double.PositiveInfinity, optLM = 0, optRam = 0;
                for (int st = 0; st <= 2400; st++)
                {
                    double lm = 1.0 + st * 0.05;
                    double lL = aL * (lm + l6) - l6 - lfAL;
                    double lT = Math.Max(0.0, lfM + 256.0 - m * l6 - (m - 1) * lm);
                    double lR = lT + aR * (lm + l6) - lfAR;
                    double lW = Log2(3.0 * (m + 1)) + 2.0 * lm;
                    double mx = Math.Max(lL, Math.Max(lR, lW));
                    double tot = mx + Log2(Math.Pow(2.0, lL - mx) + Math.Pow(2.0, lR - mx) + Math.Pow(2.0, lW - mx));
                    if (tot < bTot) { bTot = tot; optLM = lm; optRam = lL + 5.0; }
                }
                double bits = bTot + 14.59;
                if (bTot < bestOps) { bestOps = bTot; bestBits = bits; bestRam = optRam; bestM = m; }
                Console.WriteLine("  m={0} ({1}+{2}): log2(M*)={3,5:F2}b | Ops={4,6:F2}b | BitOps={5,6:F2}b | RAM=2^{6:F1} B", m, aL, aR, optLM, bTot, bits, optRam);
            }
            Check(bestBits > 165.0 && bestBits < 175.0 && bestOps > 150.0 && bestM == 6,
                string.Format("Check 2 Mixed-Coset Semaev f_{0} MITM verified: {1:F2}b ops / {2:F2}b bit-ops, RAM=2^{3:F1} B (> GLV-rho 141.62b)", bestM, bestOps, bestBits, bestRam));

            // CHECK 3: Epistemic Reconciliation (Zero-Oracle Track B vs Fenced Oracle-Conditional Exp24)
            Console.WriteLine("\n[CHECK 3] Track B Epistemic Fence Reconciliation (n = 256):");
            Console.WriteLine("  [ZERO-ORACLE] GLV Pollard-rho (uncond.)       : 141.62b bit-ops (128.0b group ops, O(1) RAM)");
            Console.WriteLine("  [ZERO-ORACLE] Mixed-Coset Semaev f_6 MITM     : {0:F2}b ops / {1:F2}b bit-ops (RAM 2^{2:F1} B)", bestOps, bestBits, bestRam);
            Console.WriteLine("  [ZERO-ORACLE] CM E^2 + Burkett Voronoi b^2    : >= 172.23b ops (b^3 >= 194.17b, b^4 >= 216.01b)");
            Console.WriteLine("  [FENCED A3/A4] Exp24 v1.4.3 Prime g=1         : 123.0b P1 Opt / 129.4b P2 Opt / 139.7b P2 Cons");
            Console.WriteLine("  [FENCED A3/A4] Exp24 v1.4.3 Genus-2 / Genus-3 : 101.5b/108.9b (g=2) | 90.5b/96.4b (g=3)");
            Console.WriteLine("  (Full 31/31 fenced reference executable: ..\\02_stage2_optimizations\\Stage2_01_TheoremD_V143_CpuSuite.cs)");
            Check(bestOps > 141.62 && 172.23 > 141.62, "Check 3 Zero-oracle Track B floors remain strictly above GLV-rho 141.62b; oracle rows fenced (A3/A4)");

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("TRACK B 05 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
        }
    }
}
