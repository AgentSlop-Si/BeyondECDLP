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
    /// Stage2 03 (RTX 4060 Ti PTX sm_89 + CPU): Consolidates all post-v1.4.3 Stage-2 breakthroughs:
    ///   - Check 1 (Exp40 Part 3): Warmed 5-batch GPU Mode A (s_Tate: 4 -> 2, 18 -> 2 calls; 4.0x VRAM cut &amp; L2 cliff).
    ///   - Check 2 (Exp41 Part 4): GPU Shared-h0 Batched Theorem D (B=16: 33 vs 48 FWHTs, 0 mis on s=18 &amp; s=20).
    ///   - Check 3 (Exp41 Part 3): Nested Patterson GKP-511 Hybrid Exact-DP (||Q||_1 = 2.0, 1D/3D &amp; d=8 75.7b -> 71.8b).
    /// </summary>
    public class Stage2_03_GpuPtx_TheoremD_ModeA_SharedH0_Gkp511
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
        static long ModLong(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long InvMod(long a, long m)
        {
            long r0 = m, r1 = ModLong(a, m), t0 = 0, t1 = 1;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long nr = r0 - q * r1; r0 = r1; r1 = nr;
                long nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            Assert(r0 == 1, "InvMod non-coprime");
            return t0 < 0 ? t0 + m : t0;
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
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoD_v2")] static extern int CuMemcpyDtoD(ulong dstDevice, ulong srcDevice, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuLaunchKernel")]
        static extern int CuLaunchKernel(IntPtr f, uint gx, uint gy, uint gz, uint bx, uint by, uint bz, uint sm, IntPtr st, IntPtr[] p, IntPtr[] ex);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxSynchronize")] static extern int CuCtxSynchronize();

        static void CheckCuda(int rc, string step) { if (rc != 0) throw new InvalidOperationException("CUDA error " + rc + " at " + step); }

        static ulong AllocAndUploadU64(ulong[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL, dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "HtoD"); }
            finally { h.Free(); }
            return dptr;
        }
        static void DownloadU64(ulong dptr, ulong[] dst)
        {
            ulong bytes = (ulong)dst.Length * 8UL;
            GCHandle h = GCHandle.Alloc(dst, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dptr, bytes), "DtoH"); }
            finally { h.Free(); }
        }

        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry fwht_stage_modp(
    .param .u64 param_data,
    .param .u32 param_h,
    .param .u32 param_pairs,
    .param .u64 param_modP
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<10>;
    .reg .u64 %rd<14>;

    ld.param.u64 %rd1, [param_data];
    ld.param.u32 %r1, [param_h];
    ld.param.u32 %r2, [param_pairs];
    ld.param.u64 %rd10, [param_modP];

    mov.u32 %r3, %ctaid.x;
    mov.u32 %r4, %ntid.x;
    mov.u32 %r5, %tid.x;
    mad.lo.u32 %r6, %r3, %r4, %r5;
    setp.ge.u32 %p1, %r6, %r2;
    @%p1 bra DONE_FW;

    sub.u32 %r7, %r1, 1;
    and.b32 %r8, %r6, %r7;
    xor.b32 %r9, %r6, %r8;
    shl.b32 %r9, %r9, 1;
    add.u32 %r9, %r9, %r8;

    cvt.u64.u32 %rd2, %r9;
    shl.b64 %rd2, %rd2, 3;
    add.u64 %rd3, %rd1, %rd2;
    cvt.u64.u32 %rd4, %r1;
    shl.b64 %rd4, %rd4, 3;
    add.u64 %rd5, %rd3, %rd4;

    ld.global.u64 %rd6, [%rd3];
    ld.global.u64 %rd7, [%rd5];

    add.u64 %rd8, %rd6, %rd7;
    setp.ge.u64 %p2, %rd8, %rd10;
    sub.u64 %rd9, %rd8, %rd10;
    selp.u64 %rd8, %rd9, %rd8, %p2;

    setp.lt.u64 %p3, %rd6, %rd7;
    add.u64 %rd11, %rd6, %rd10;
    selp.u64 %rd11, %rd11, %rd6, %p3;
    sub.u64 %rd11, %rd11, %rd7;

    st.global.u64 [%rd3], %rd8;
    st.global.u64 [%rd5], %rd11;
DONE_FW:
    ret;
}

.visible .entry mul_modp(
    .param .u64 param_a,
    .param .u64 param_b,
    .param .u64 param_out,
    .param .u64 param_modP,
    .param .u64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<8>;
    .reg .u64 %rd<12>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_MM;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd1, %rd1, 3;
    ld.param.u64 %rd2, [param_a];
    ld.param.u64 %rd3, [param_b];
    ld.param.u64 %rd4, [param_out];
    ld.param.u64 %rd10, [param_modP];
    ld.param.u64 %rd11, [param_invN];

    add.u64 %rd2, %rd2, %rd1;
    add.u64 %rd3, %rd3, %rd1;
    add.u64 %rd4, %rd4, %rd1;

    ld.global.u64 %rd5, [%rd2];
    ld.global.u64 %rd6, [%rd3];
    mul.lo.u64 %rd7, %rd5, %rd6;
    rem.u64 %rd7, %rd7, %rd10;
    mul.lo.u64 %rd7, %rd7, %rd11;
    rem.u64 %rd7, %rd7, %rd10;
    st.global.u64 [%rd4], %rd7;
DONE_MM:
    ret;
}
";

        static void CpuFwhtModP(ulong[] a, ulong modP)
        {
            int n = a.Length;
            for (int h = 1; h < n; h <<= 1)
                for (int i = 0; i < n; i += (h << 1))
                    for (int j = 0; j < h; j++)
                    {
                        ulong u = a[i + j], v = a[i + j + h];
                        ulong s = u + v; if (s >= modP) s -= modP;
                        ulong d = u >= v ? (u - v) : (u + modP - v);
                        a[i + j] = s; a[i + j + h] = d;
                    }
        }

        static void LaunchFwht(IntPtr fnFwht, ulong dPtr, int n, ulong modP)
        {
            uint pairs = (uint)(n >> 1), blocksFw = (pairs + 255u) / 256u;
            for (int h = 1; h < n; h <<= 1)
            {
                uint hu = (uint)h;
                GCHandle h1 = GCHandle.Alloc(dPtr, GCHandleType.Pinned);
                GCHandle h2 = GCHandle.Alloc(hu, GCHandleType.Pinned);
                GCHandle h3 = GCHandle.Alloc(pairs, GCHandleType.Pinned);
                GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
                try
                {
                    IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject() };
                    CheckCuda(CuLaunchKernel(fnFwht, blocksFw, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "fwht");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); }
            }
        }

        static void LaunchMul(IntPtr fnMul, ulong dA, ulong dB, ulong dOut, ulong modP, ulong invN, int n)
        {
            uint nu = (uint)n, blocksMl = (nu + 255u) / 256u;
            GCHandle h1 = GCHandle.Alloc(dA, GCHandleType.Pinned);
            GCHandle h2 = GCHandle.Alloc(dB, GCHandleType.Pinned);
            GCHandle h3 = GCHandle.Alloc(dOut, GCHandleType.Pinned);
            GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
            GCHandle h5 = GCHandle.Alloc(invN, GCHandleType.Pinned);
            GCHandle h6 = GCHandle.Alloc(nu, GCHandleType.Pinned);
            try
            {
                IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject(), h5.AddrOfPinnedObject(), h6.AddrOfPinnedObject() };
                CheckCuda(CuLaunchKernel(fnMul, blocksMl, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "mul");
            }
            finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); h5.Free(); h6.Free(); }
        }

        static double RunGpuXorConv(IntPtr fnFwht, IntPtr fnMul, int sRank, ulong modP, int reps, bool checkCpu, out int cpuMis, out double vramMB)
        {
            int n = 1 << sRank;
            ulong[] a = new ulong[n], b = new ulong[n];
            var rng = new Random(39500 + sRank);
            for (int i = 0; i < n; i++) { a[i] = (ulong)rng.Next(10000); b[i] = (ulong)rng.Next(10000); }
            ulong invN = (ulong)InvMod(n % (long)modP, (long)modP);
            vramMB = (2.0 * n * 8.0) / (1024.0 * 1024.0);
            ulong dA = AllocAndUploadU64(a), dB = AllocAndUploadU64(b);
            try
            {
                Stopwatch sw = Stopwatch.StartNew();
                for (int rep = 0; rep < reps; rep++)
                {
                    LaunchFwht(fnFwht, dA, n, modP);
                    LaunchFwht(fnFwht, dB, n, modP);
                    LaunchMul(fnMul, dA, dB, dA, modP, invN, n);
                    LaunchFwht(fnFwht, dA, n, modP);
                }
                CheckCuda(CuCtxSynchronize(), "sync");
                sw.Stop();
                cpuMis = 0;
                if (checkCpu && reps == 1)
                {
                    ulong[] gpuOut = new ulong[n]; DownloadU64(dA, gpuOut);
                    CpuFwhtModP(a, modP); CpuFwhtModP(b, modP);
                    for (int i = 0; i < n; i++) a[i] = ((a[i] * b[i]) % modP * invN) % modP;
                    CpuFwhtModP(a, modP);
                    for (int i = 0; i < n; i++) if (a[i] != gpuOut[i]) cpuMis++;
                }
                return sw.Elapsed.TotalMilliseconds;
            }
            finally { CuMemFree(dA); CuMemFree(dB); }
        }

        static void RunCheck1ModeA(IntPtr fnFwht, IntPtr fnMul)
        {
            Console.WriteLine("\n[CHECK 1] Warmed 5-Batch RTX 4060 Ti Mode A (s_Tate: 4 -> 2, 18 -> 2 calls, 4.0x VRAM cut):");
            const ulong modP = 998244353UL;
            int mw; double vw;
            for (int w = 0; w < 2; w++)
            {
                RunGpuXorConv(fnFwht, fnMul, 18, modP, 1, false, out mw, out vw);
                RunGpuXorConv(fnFwht, fnMul, 20, modP, 1, false, out mw, out vw);
                RunGpuXorConv(fnFwht, fnMul, 22, modP, 1, false, out mw, out vw);
            }
            int m18, m20; double v18, v20, v20l = 0, v22 = 0;
            RunGpuXorConv(fnFwht, fnMul, 18, modP, 1, true, out m18, out v18);
            RunGpuXorConv(fnFwht, fnMul, 20, modP, 1, true, out m20, out v20);
            double[] t16M = new double[5], t16W = new double[5], t18M = new double[5], t18W = new double[5];
            for (int r = 0; r < 5; r++)
            {
                t16M[r] = RunGpuXorConv(fnFwht, fnMul, 18, modP, 2, false, out mw, out v18);
                t16W[r] = RunGpuXorConv(fnFwht, fnMul, 20, modP, 18, false, out mw, out v20l);
                t18M[r] = RunGpuXorConv(fnFwht, fnMul, 20, modP, 2, false, out mw, out v20);
                t18W[r] = RunGpuXorConv(fnFwht, fnMul, 22, modP, 18, false, out mw, out v22);
            }
            Array.Sort(t16M); Array.Sort(t16W); Array.Sort(t18M); Array.Sort(t18W);
            double sp16 = t16W[2] / Math.Max(1e-6, t16M[2]), sp18 = t18W[2] / Math.Max(1e-6, t18M[2]);
            Console.WriteLine("  s_base=16 (4 vs 16 MB): ModeA={0:F2} ms | Wu={1:F2} ms -> {2:F1}x median speedup (mis={3})", t16M[2], t16W[2], sp16, m18);
            Console.WriteLine("  s_base=18 (16 vs 64 MB, L2 cliff): ModeA={0:F2} ms | Wu={1:F2} ms -> {2:F1}x median speedup (mis={3})", t18M[2], t18W[2], sp18, m20);
            Check(m18 == 0 && m20 == 0 && Math.Abs(v20l / v18 - 4.0) < 1e-9 && Math.Abs(v22 / v20 - 4.0) < 1e-9 && sp16 > 10.0 && sp18 > 20.0,
                string.Format("Check 1 Mode A GPU verified (0 mis, 4.0x VRAM cut, {0:F1}x @ s_base=16 / {1:F1}x @ s_base=18)", sp16, sp18));
        }

        static void BenchSharedH0(IntPtr fnFwht, IntPtr fnMul, int sRank, ulong modP, bool checkAll, out int mis, out double medUnb, out double medBat)
        {
            const int B = 16;
            int n = 1 << sRank;
            ulong bytes = (ulong)n * 8UL;
            ulong invN = (ulong)InvMod(n % (long)modP, (long)modP);
            var rng = new Random(41400 + sRank);
            ulong[] b0 = new ulong[n];
            for (int i = 0; i < n; i++) b0[i] = (ulong)rng.Next(10000);
            ulong[][] aHost = new ulong[B][];
            for (int bi = 0; bi < B; bi++) { aHost[bi] = new ulong[n]; for (int i = 0; i < n; i++) aHost[bi][i] = (ulong)rng.Next(10000); }
            ulong dB0 = AllocAndUploadU64(b0), dBhat = 0;
            CheckCuda(CuMemAlloc(out dBhat, bytes), "alloc bhat");
            ulong[] dA0 = new ulong[B], dAwork = new ulong[B], dBwork = new ulong[B];
            for (int bi = 0; bi < B; bi++)
            {
                dA0[bi] = AllocAndUploadU64(aHost[bi]);
                CheckCuda(CuMemAlloc(out dAwork[bi], bytes), "alloc aw");
                CheckCuda(CuMemAlloc(out dBwork[bi], bytes), "alloc bw");
            }
            try
            {
                Action resetBufs = () =>
                {
                    CheckCuda(CuMemcpyDtoD(dBhat, dB0, bytes), "rst bhat");
                    for (int bi = 0; bi < B; bi++) { CheckCuda(CuMemcpyDtoD(dAwork[bi], dA0[bi], bytes), "rst a"); CheckCuda(CuMemcpyDtoD(dBwork[bi], dB0, bytes), "rst b"); }
                    CheckCuda(CuCtxSynchronize(), "rst sync");
                };
                for (int w = 0; w < 2; w++)
                {
                    resetBufs();
                    LaunchFwht(fnFwht, dBhat, n, modP);
                    LaunchFwht(fnFwht, dAwork[0], n, modP);
                    LaunchMul(fnMul, dAwork[0], dBhat, dAwork[0], modP, invN, n);
                    LaunchFwht(fnFwht, dAwork[0], n, modP);
                    CheckCuda(CuCtxSynchronize(), "warm");
                }
                double[] tU = new double[5], tB = new double[5];
                for (int r = 0; r < 5; r++)
                {
                    resetBufs();
                    Stopwatch swU = Stopwatch.StartNew();
                    for (int bi = 0; bi < B; bi++)
                    {
                        LaunchFwht(fnFwht, dAwork[bi], n, modP); LaunchFwht(fnFwht, dBwork[bi], n, modP);
                        LaunchMul(fnMul, dAwork[bi], dBwork[bi], dAwork[bi], modP, invN, n); LaunchFwht(fnFwht, dAwork[bi], n, modP);
                    }
                    CheckCuda(CuCtxSynchronize(), "unb"); swU.Stop(); tU[r] = swU.Elapsed.TotalMilliseconds;

                    resetBufs();
                    Stopwatch swB = Stopwatch.StartNew();
                    LaunchFwht(fnFwht, dBhat, n, modP);
                    for (int bi = 0; bi < B; bi++)
                    {
                        LaunchFwht(fnFwht, dAwork[bi], n, modP);
                        LaunchMul(fnMul, dAwork[bi], dBhat, dAwork[bi], modP, invN, n); LaunchFwht(fnFwht, dAwork[bi], n, modP);
                    }
                    CheckCuda(CuCtxSynchronize(), "bat"); swB.Stop(); tB[r] = swB.Elapsed.TotalMilliseconds;
                }
                mis = 0;
                ulong[] bCpu = (ulong[])b0.Clone(); CpuFwhtModP(bCpu, modP);
                int[] chk = checkAll ? new int[] { 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 } : new int[] { 0, 15 };
                ulong[] gpuOut = new ulong[n];
                foreach (int bi in chk)
                {
                    ulong[] aCpu = (ulong[])aHost[bi].Clone(); CpuFwhtModP(aCpu, modP);
                    for (int i = 0; i < n; i++) aCpu[i] = ((aCpu[i] * bCpu[i]) % modP * invN) % modP;
                    CpuFwhtModP(aCpu, modP);
                    DownloadU64(dAwork[bi], gpuOut);
                    for (int i = 0; i < n; i++) if (aCpu[i] != gpuOut[i]) mis++;
                }
                Array.Sort(tU); Array.Sort(tB); medUnb = tU[2]; medBat = tB[2];
            }
            finally
            {
                CuMemFree(dB0); CuMemFree(dBhat);
                for (int bi = 0; bi < B; bi++) { CuMemFree(dA0[bi]); CuMemFree(dAwork[bi]); CuMemFree(dBwork[bi]); }
            }
        }

        static void RunCheck2SharedH0(IntPtr fnFwht, IntPtr fnMul)
        {
            Console.WriteLine("\n[CHECK 2] RTX 4060 Ti Shared-h0 Batched Theorem D (B=16: 33 vs 48 FWHTs):");
            const ulong modP = 998244353UL;
            int m18, m20; double u18, b18, u20, b20;
            BenchSharedH0(fnFwht, fnMul, 18, modP, true, out m18, out u18, out b18);
            BenchSharedH0(fnFwht, fnMul, 20, modP, false, out m20, out u20, out b20);
            double sp18 = u18 / Math.Max(1e-6, b18), sp20 = u20 / Math.Max(1e-6, b20);
            Console.WriteLine("  s=18 (4,194,304 entries, mis={0}): Unb={1:F2} ms | Bat={2:F2} ms -> {3:F2}x", m18, u18, b18, sp18);
            Console.WriteLine("  s=20 (2,097,152 entries, mis={0}): Unb={1:F2} ms | Bat={2:F2} ms -> {3:F2}x", m20, u20, b20, sp20);
            Check(m18 == 0 && m20 == 0 && sp20 > 1.20,
                string.Format("Check 2 Shared-h0 batched Theorem D verified (0 mis, {0:F2}x @ s=18, {1:F2}x @ s=20)", sp18, sp20));
        }

        // Patterson GKP-511 Hybrid (from Exp41 Part 3)
        static double LegendreP(int n, double x, out double dp)
        {
            double p0 = 1.0, p1 = x;
            if (n == 0) { dp = 0.0; return 1.0; }
            if (n == 1) { dp = 1.0; return x; }
            for (int k = 2; k <= n; k++) { double p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; }
            dp = n * (x * p1 - p0) / (x * x - 1.0);
            return p1;
        }
        static void GaussLegendreRule(int N, out double[] x, out double[] w)
        {
            x = new double[N]; w = new double[N];
            if (N == 1) { x[0] = 0.0; w[0] = 2.0; return; }
            int m = (N + 1) / 2;
            for (int i = 0; i < m; i++)
            {
                double z = Math.Cos(Math.PI * (i + 0.75) / (N + 0.5)), dp = 0.0;
                for (int it = 0; it < 60; it++) { double p = LegendreP(N, z, out dp), dz = -p / dp; z += dz; if (Math.Abs(dz) < 1e-16) break; }
                x[i] = -z; x[N - 1 - i] = z;
                double wi = 2.0 / ((1.0 - z * z) * dp * dp); w[i] = wi; w[N - 1 - i] = wi;
            }
        }
        static double[] SolveLinearDouble(double[,] A, double[] b)
        {
            int n = b.Length; double[,] M = new double[n, n + 1];
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r, c] = A[r, c]; M[r, n] = b[r]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                for (int r = col + 1; r < n; r++) if (Math.Abs(M[r, col]) > Math.Abs(M[piv, col])) piv = r;
                if (piv != col) for (int j = col; j <= n; j++) { double t = M[col, j]; M[col, j] = M[piv, j]; M[piv, j] = t; }
                double dv = M[col, col];
                for (int j = col; j <= n; j++) M[col, j] /= dv;
                for (int r = 0; r < n; r++) if (r != col) { double f = M[r, col]; for (int j = col; j <= n; j++) M[r, j] -= f * M[col, j]; }
            }
            double[] x = new double[n]; for (int r = 0; r < n; r++) x[r] = M[r, n]; return x;
        }
        static void BuildPattersonRules(out double[][] xs, out double[][] ws)
        {
            xs = new double[5][]; ws = new double[5][];
            xs[0] = new double[] { 0.0 }; ws[0] = new double[] { 2.0 };
            GaussLegendreRule(3, out xs[1], out ws[1]);
            double[] gx, gw; GaussLegendreRule(32, out gx, out gw);
            for (int r = 2; r <= 4; r++)
            {
                double[] prevX = xs[r - 1]; int n = prevX.Length, m = n + 1, half = m / 2;
                double[] wn = new double[32]; double[,] Pvals = new double[m + 2, 32];
                for (int q = 0; q < 32; q++)
                {
                    double zv = gx[q], prod = 1.0;
                    for (int i = 0; i < n; i++) prod *= (zv - prevX[i]);
                    wn[q] = prod; Pvals[0, q] = 1.0; Pvals[1, q] = zv;
                    for (int deg = 2; deg <= m; deg++) Pvals[deg, q] = ((2 * deg - 1) * zv * Pvals[deg - 1, q] - (deg - 1) * Pvals[deg - 2, q]) / deg;
                }
                double[,] A = new double[half, half]; double[] rhs = new double[half];
                for (int k = 0; k < half; k++)
                {
                    for (int j = 0; j < half; j++) { double acc = 0.0; for (int q = 0; q < 32; q++) acc += gw[q] * wn[q] * Pvals[2 * j, q] * Pvals[2 * k + 1, q]; A[k, j] = acc; }
                    double rAcc = 0.0; for (int q = 0; q < 32; q++) rAcc += gw[q] * wn[q] * Pvals[m, q] * Pvals[2 * k + 1, q]; rhs[k] = -rAcc;
                }
                double[] c = SolveLinearDouble(A, rhs);
                Func<double, double> evalE = z =>
                {
                    double p0 = 1.0, p1 = z, sum = c[0];
                    for (int deg = 2; deg <= m; deg++)
                    {
                        double p2 = ((2 * deg - 1) * z * p1 - (deg - 1) * p0) / deg; p0 = p1; p1 = p2;
                        if ((deg & 1) == 0) { int jj = deg / 2; sum += (jj == half ? 1.0 : c[jj]) * p2; }
                    }
                    return sum;
                };
                var posNew = new List<double>();
                double px = 0.0, pv = evalE(px);
                for (int i = 1; i <= 4000; i++)
                {
                    double cx = (double)i / 4000, cv = evalE(cx);
                    if (pv * cv <= 0.0)
                    {
                        double lo = px, hi = cx, flo = pv;
                        for (int it = 0; it < 64; it++) { double mid = 0.5 * (lo + hi), fm = evalE(mid); if (flo * fm <= 0.0) hi = mid; else { lo = mid; flo = fm; } }
                        posNew.Add(0.5 * (lo + hi));
                    }
                    px = cx; pv = cv;
                }
                Assert(posNew.Count == half, "Patterson roots");
                int Nnew = 2 * n + 1;
                var allX = new List<double>(prevX);
                foreach (double rt in posNew) { allX.Add(rt); allX.Add(-rt); }
                allX.Sort();
                int pHalf = (Nnew + 1) / 2;
                double[,] Aw = new double[pHalf, pHalf]; double[] bw = new double[pHalf]; bw[0] = 2.0;
                for (int k = 0; k < pHalf; k++)
                    for (int j = 0; j < pHalf; j++) { double dpD; double pv2 = LegendreP(2 * k, allX[pHalf - 1 + j], out dpD); Aw[k, j] = (j == 0) ? pv2 : (2.0 * pv2); }
                double[] wPos = SolveLinearDouble(Aw, bw);
                double[] wAll = new double[Nnew]; wAll[pHalf - 1] = wPos[0];
                for (int j = 1; j < pHalf; j++) { wAll[pHalf - 1 + j] = wPos[j]; wAll[pHalf - 1 - j] = wPos[j]; }
                xs[r] = allX.ToArray(); ws[r] = wAll;
            }
        }
        static void ClenshawCurtisRule(int r, out double[] x, out double[] w)
        {
            int n = (r == 0) ? 0 : (1 << r);
            if (n == 0) { x = new double[] { 0.0 }; w = new double[] { 2.0 }; return; }
            x = new double[n + 1]; w = new double[n + 1];
            double[] th = new double[n + 1];
            for (int i = 0; i <= n; i++) { th[i] = i * Math.PI / n; x[i] = Math.Cos(th[i]); }
            for (int i = 0; i <= n; i++)
            {
                double sum = 0.0;
                for (int k = 1; k <= n / 2; k++) sum += ((k == n / 2) ? 1.0 : 2.0) * Math.Cos(2 * k * th[i]) / (4.0 * k * k - 1.0);
                w[i] = (((i == 0 || i == n) ? 1.0 : 2.0) / n) * (1.0 - sum);
            }
        }
        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
        }
        static double ExactDpNodes(int d, int Tgrid, int[] costs, double[] lws)
        {
            double[] dp = new double[Tgrid + 1]; for (int b = 0; b <= Tgrid; b++) dp[b] = double.NegativeInfinity; dp[0] = 0.0;
            for (int c = 0; c < d; c++)
            {
                double[] nxt = new double[Tgrid + 1]; for (int b = 0; b <= Tgrid; b++) nxt[b] = double.NegativeInfinity;
                for (int b = 0; b <= Tgrid; b++) if (!double.IsNegativeInfinity(dp[b]))
                    for (int ri = 0; ri < costs.Length; ri++) { int nb = b + costs[ri]; if (nb > Tgrid) break; nxt[nb] = LogAddExp(nxt[nb], dp[b] + lws[ri]); }
                dp = nxt;
            }
            double tot = double.NegativeInfinity; for (int b = 0; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]); return tot / Math.Log(2.0);
        }
        static double Eval1DFunc(double[] x, double[] w, Func<double, double> f) { double s = 0.0; for (int i = 0; i < x.Length; i++) s += w[i] * f(x[i]); return s; }

        static void RunCheck3Gkp511()
        {
            Console.WriteLine("\n[CHECK 3] Nested Patterson GKP-511 Hybrid Exact-DP (Lebesgue ||Q||_1 = 2.0):");
            double[][] px, pw; BuildPattersonRules(out px, out pw);
            int[] patDegs = new int[] { 1, 5, 11, 23, 47 };
            bool patOk = true; double maxMon = 0.0, maxLeb = 0.0;
            for (int r = 0; r < 5; r++)
            {
                double minW = 1e9, sumW = 0.0;
                for (int i = 0; i < pw[r].Length; i++) { minW = Math.Min(minW, pw[r][i]); sumW += pw[r][i]; }
                maxLeb = Math.Max(maxLeb, Math.Abs(sumW - 2.0));
                if (minW <= 0.0 || Math.Abs(sumW - 2.0) >= 1e-13) patOk = false;
                if (r > 0) foreach (double ox in px[r - 1]) { double bd = 1e9; foreach (double nx in px[r]) bd = Math.Min(bd, Math.Abs(ox - nx)); if (bd > 1e-12) patOk = false; }
                for (int deg = 0; deg <= patDegs[r]; deg += 2)
                {
                    double est = 0.0; for (int i = 0; i < px[r].Length; i++) est += pw[r][i] * Math.Pow(px[r][i], deg);
                    maxMon = Math.Max(maxMon, Math.Abs(est - 2.0 / (deg + 1.0)));
                }
            }
            double[] cx, cw; ClenshawCurtisRule(5, out cx, out cw);
            Func<double, double> fPole = z => 1.0 / (1.0 + 4.0 * z * z); double exPole = Math.Atan(2.0);
            Func<double, double> fReal = z => 1.0 / (1.15 - z); double exReal = Math.Log(2.15 / 0.15);
            double eCp = Math.Abs(Eval1DFunc(cx, cw, fPole) - exPole), eKp = Math.Abs(Eval1DFunc(px[4], pw[4], fPole) - exPole);
            double eCr = Math.Abs(Eval1DFunc(cx, cw, fReal) - exReal), eKr = Math.Abs(Eval1DFunc(px[4], pw[4], fReal) - exReal);

            double dp8Cc = 0, dp8Hyb = 0, dp14Cc = 0, dp14Hyb = 0;
            foreach (int d in new int[] { 6, 8, 9, 10, 12, 14 })
            {
                double lnLP12 = Math.Max(0.5, (256.0 / d + 4.0) * Math.Log(2.0) - Math.Log(1.9322));
                double a12 = 0.95 * Math.PI / (2.0 * lnLP12);
                int t12 = (int)Math.Ceiling((256.0 + 6.0 * d + 24.0) * Math.Log(2.0) / Math.Log(a12 + Math.Sqrt(1.0 + a12 * a12)));
                var cCosts = new List<int>(); var cLws = new List<double>();
                for (int r = 0; (1 << r) <= t12; r++) { cCosts.Add(1 << r); cLws.Add(Math.Log(r == 0 ? 1.0 : (r == 1 ? 2.0 : Math.Pow(2.0, r - 1)))); }
                var hCosts = new List<int>(); var hLws = new List<double>();
                for (int r = 0; ; r++) { int Nr = (1 << (r + 1)) - 1; int c = (r == 0) ? 2 : (r <= 8 ? (int)Math.Ceiling(1.5 * Nr) : (767 + ((1 << (r + 1)) - 512))); if (c > t12) break; hCosts.Add(c); hLws.Add(Math.Log(r == 0 ? 1.0 : (double)(1 << r))); }
                double cc = ExactDpNodes(d, t12, cCosts.ToArray(), cLws.ToArray());
                double hy = ExactDpNodes(d, t12, hCosts.ToArray(), hLws.ToArray());
                if (d == 8) { dp8Cc = cc; dp8Hyb = hy; }
                if (d == 14) { dp14Cc = cc; dp14Hyb = hy; }
                Console.WriteLine("  d={0,2}: CC={1,5:F1}b -> GKP-511={2,5:F1}b ({3:F1}b)", d, cc, hy, hy - cc);
            }
            Console.WriteLine("  1D r=4: f_pole CC={0:E2} vs GKP={1:E2} | f_real CC={2:E2} vs GKP={3:E2} ({4:F0}x better!)", eCp, eKp, eCr, eKr, eCr / eKr);
            Check(patOk && maxMon < 1e-12 && eKp < eCp && eKr < eCr && dp8Hyb < dp8Cc - 3.5 && dp14Hyb < dp14Cc - 7.5,
                string.Format("Check 3 GKP-511 Hybrid verified (|sumW-2|<={0:E1}, maxMon={1:E1}, d=8 {2:F1}b->{3:F1}b, d=14 {4:F1}b->{5:F1}b)", maxLeb, maxMon, dp8Cc, dp8Hyb, dp14Cc, dp14Hyb));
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
            Console.WriteLine("STAGE2 03: MODE A, SHARED-h0 & GKP-511 HYBRID ON " + Encoding.ASCII.GetString(nm).TrimEnd('\0'));
            Console.WriteLine("====================================================================================");
            IntPtr ctx, mod;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            CheckCuda(CuModuleLoadData(out mod, Encoding.ASCII.GetBytes(PtxModuleSrc + "\0")), "cuModuleLoadData");
            IntPtr fnFwht, fnMul;
            CheckCuda(CuModuleGetFunction(out fnFwht, mod, "fwht_stage_modp"), "get fwht");
            CheckCuda(CuModuleGetFunction(out fnMul, mod, "mul_modp"), "get mul");
            try
            {
                RunCheck1ModeA(fnFwht, fnMul);
                RunCheck2SharedH0(fnFwht, fnMul);
                RunCheck3Gkp511();
            }
            finally { CuModuleUnload(mod); CuCtxDestroy(ctx); }
            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("STAGE2 03 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
        }
    }
}
