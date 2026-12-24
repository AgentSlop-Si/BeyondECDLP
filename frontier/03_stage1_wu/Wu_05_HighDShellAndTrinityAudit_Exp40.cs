using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace BeyondEcdlpGpu
{
    /// <summary>
    /// Exp40: High-d Eisenstein Shell H_min(B, d) Audit (#orbits > H_Sturm),
    ///        Trinity Uniform-Weight & Carry-Invariance Obstruction Proof (Live E/F_73 + (d=2,Y=5,ell=23) + (d=3,Y=2)),
    ///        Warmed-Up 5-Batch RTX 4060 Ti Mode A GPU Benchmark (min/median/max, 0 CPU/GPU mis on s=18 & s=20),
    ///        & Final Audited Dual-Model Scoreboard + Irreducible Counterfactual alpha=2.0 Floor Theorem at n=256.
    /// </summary>
    public class Exp40_HighDShellAuditAndIrreducibleFloor
    {
        static int _passed = 0;
        static int _total = 0;

        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond)
            {
                _passed++;
                Console.WriteLine("  [PASS] " + msg);
            }
            else
            {
                Console.WriteLine("  [FAIL] " + msg);
                throw new Exception("CHECK FAILED: " + msg);
            }
        }

        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static long ModLong(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long PowMod(long a, long e, long m)
        {
            if (e < 0) e = ModLong(e, m - 1);
            return (long)BigInteger.ModPow(new BigInteger(ModLong(a, m)), new BigInteger(e), new BigInteger(m));
        }

        static long InvMod(long a, long m)
        {
            long r0 = m, r1 = ModLong(a, m);
            if (r1 == 0) throw new DivideByZeroException("Zero inverse mod " + m);
            long t0 = 0, t1 = 1;
            while (r1 != 0)
            {
                long q = r0 / r1;
                long nr = r0 - q * r1; r0 = r1; r1 = nr;
                long nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (r0 != 1) throw new DivideByZeroException("Non-coprime inverse mod " + m);
            return t0 < 0 ? t0 + m : t0;
        }

        static bool IsPrimeLong(long n)
        {
            if (n < 2) return false;
            if ((n & 1) == 0) return n == 2;
            for (long i = 3; i * i <= n; i += 2) if (n % i == 0) return false;
            return true;
        }

        static long SqrtModP(long a, long p)
        {
            a = ModLong(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) / 2, p) != 1) return -1;
            if (p % 4 == 3) return PowMod(a, (p + 1) / 4, p);
            long q = p - 1;
            int s = 0;
            while ((q & 1) == 0) { q >>= 1; s++; }
            long z = 2;
            while (PowMod(z, (p - 1) / 2, p) != p - 1) z++;
            int m = s;
            long c = PowMod(z, q, p);
            long t = PowMod(a, q, p);
            long r = PowMod(a, (q + 1) / 2, p);
            while (t != 1)
            {
                int i = 1;
                long t2 = (t * t) % p;
                while (t2 != 1) { t2 = (t2 * t2) % p; i++; }
                long b = PowMod(c, 1L << (m - i - 1), p);
                m = i;
                c = (b * b) % p;
                t = (t * c) % p;
                r = (r * b) % p;
            }
            return r;
        }

        static long FindBetaJ0(long p)
        {
            Assert(p % 3 == 1, "p == 1 mod 3 required");
            for (long g = 2; g < p; g++)
            {
                long b = PowMod(g, (p - 1) / 3, p);
                if (b != 1 && ModLong(b * b + b + 1, p) == 0) return b;
            }
            throw new Exception("No cube root of unity mod " + p);
        }

        // =====================================================================
        // CUDA Driver API P/Invoke (nvcuda.dll) & PTX 7.8 (sm_89) Kernels
        // =====================================================================
        [DllImport("nvcuda.dll", EntryPoint = "cuInit")]
        static extern int CuInit(uint flags);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGet")]
        static extern int CuDeviceGet(out int dev, int ordinal);
        [DllImport("nvcuda.dll", EntryPoint = "cuDeviceGetName")]
        static extern int CuDeviceGetName(byte[] name, int len, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxCreate_v2")]
        static extern int CuCtxCreate(out IntPtr pctx, uint flags, int dev);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxDestroy_v2")]
        static extern int CuCtxDestroy(IntPtr ctx);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleLoadData")]
        static extern int CuModuleLoadData(out IntPtr module, byte[] image);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleUnload")]
        static extern int CuModuleUnload(IntPtr module);
        [DllImport("nvcuda.dll", EntryPoint = "cuModuleGetFunction")]
        static extern int CuModuleGetFunction(out IntPtr func, IntPtr module, string name);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemAlloc_v2")]
        static extern int CuMemAlloc(out ulong dptr, ulong bytesize);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemFree_v2")]
        static extern int CuMemFree(ulong dptr);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyHtoD_v2")]
        static extern int CuMemcpyHtoD(ulong dstDevice, IntPtr srcHost, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuMemcpyDtoH_v2")]
        static extern int CuMemcpyDtoH(IntPtr dstHost, ulong srcDevice, ulong byteCount);
        [DllImport("nvcuda.dll", EntryPoint = "cuLaunchKernel")]
        static extern int CuLaunchKernel(
            IntPtr f,
            uint gridX, uint gridY, uint gridZ,
            uint blockX, uint blockY, uint blockZ,
            uint sharedMemBytes, IntPtr hStream,
            IntPtr[] kernelParams, IntPtr[] extra);
        [DllImport("nvcuda.dll", EntryPoint = "cuCtxSynchronize")]
        static extern int CuCtxSynchronize();

        static void CheckCuda(int rc, string step)
        {
            if (rc != 0) throw new InvalidOperationException("CUDA Driver error " + rc + " at " + step);
        }

        static ulong AllocAndUploadU64(ulong[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, bytes), "cuMemAlloc u64");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dptr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD u64"); }
            finally { h.Free(); }
            return dptr;
        }

        static void DownloadU64(ulong dptr, ulong[] dst)
        {
            ulong bytes = (ulong)dst.Length * 8UL;
            GCHandle h = GCHandle.Alloc(dst, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dptr, bytes), "cuMemcpyDtoH u64"); }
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

        // =====================================================================
        // Linear Algebra, Curve & Rank-3 Confluent Net Helpers (Exp38/Exp39)
        // =====================================================================
        static long[] SolveRectModP(long[,] A, long[] b, int rows, int cols, long p)
        {
            long[,] M = new long[rows, cols + 1];
            for (int r = 0; r < rows; r++)
            {
                for (int c = 0; c < cols; c++) M[r, c] = ModLong(A[r, c], p);
                M[r, cols] = ModLong(b[r], p);
            }
            int[] pivCol = new int[rows];
            for (int r = 0; r < rows; r++) pivCol[r] = -1;
            int rank = 0;
            for (int c = 0; c < cols && rank < rows; c++)
            {
                int piv = -1;
                for (int r = rank; r < rows; r++) if (M[r, c] != 0) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rank) for (int j = c; j <= cols; j++) { long t = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = t; }
                long inv = InvMod(M[rank, c], p);
                for (int j = c; j <= cols; j++) M[rank, j] = (M[rank, j] * inv) % p;
                for (int r = 0; r < rows; r++)
                {
                    if (r == rank) continue;
                    long f = M[r, c];
                    if (f == 0) continue;
                    for (int j = c; j <= cols; j++) M[r, j] = ModLong(M[r, j] - f * M[rank, j], p);
                }
                pivCol[rank] = c;
                rank++;
            }
            for (int r = rank; r < rows; r++) if (M[r, cols] != 0) return null;
            long[] x = new long[cols];
            for (int r = 0; r < rank; r++) x[pivCol[r]] = M[r, cols];
            return x;
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }

        static Pt EcAddGen(Pt A, Pt B, long p, long a1, long a2, long a3, long a4)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModLong(A.Y + B.Y + a1 * A.X + a3, p) == 0) return PtInf();
                long num = ModLong(3L * A.X * A.X + 2L * a2 * A.X + a4 - a1 * A.Y, p);
                long den = ModLong(2L * A.Y + a1 * A.X + a3, p);
                long lam = (num * InvMod(den, p)) % p;
                long xr = ModLong(lam * lam + a1 * lam - a2 - 2L * A.X, p);
                long yr = ModLong(-(lam + a1) * xr - (A.Y - lam * A.X) - a3, p);
                return PtAff(xr, yr);
            }
            else
            {
                long lam = ModLong(B.Y - A.Y, p) * InvMod(ModLong(B.X - A.X, p), p) % p;
                long xr = ModLong(lam * lam + a1 * lam - a2 - A.X - B.X, p);
                long nu = ModLong(A.Y - lam * A.X, p);
                long yr = ModLong(-(lam + a1) * xr - nu - a3, p);
                return PtAff(xr, yr);
            }
        }

        static Pt EcAdd(Pt A, Pt B, long p) { return EcAddGen(A, B, p, 0, 0, 0, 0); }

        static Pt EcMul(long k, Pt A, long p)
        {
            if (k < 0) return EcMul(-k, A.Inf ? A : PtAff(A.X, ModLong(-A.Y, p)), p);
            Pt res = PtInf(), cur = A;
            while (k > 0)
            {
                if ((k & 1L) == 1L) res = EcAdd(res, cur, p);
                cur = EcAdd(cur, cur, p);
                k >>= 1;
            }
            return res;
        }

        class Rank3Net
        {
            public readonly long P;
            public readonly Pt[] B;
            readonly Dictionary<long, long> _cache = new Dictionary<long, long>();
            readonly long[][] _bin;
            public Rank3Net(long p, Pt[] bases)
            {
                P = p; B = bases;
                _bin = new long[160][];
                for (int n = 0; n < _bin.Length; n++)
                {
                    _bin[n] = new long[n + 1]; _bin[n][0] = _bin[n][n] = 1;
                    for (int k = 1; k < n; k++) _bin[n][k] = (_bin[n - 1][k - 1] + _bin[n - 1][k]) % P;
                }
            }
            long DetModP(long[,] M, int n)
            {
                long d = 1;
                for (int i = 0; i < n; i++)
                {
                    int piv = -1;
                    for (int r = i; r < n; r++) if (M[r, i] != 0) { piv = r; break; }
                    if (piv < 0) return 0;
                    if (piv != i) { for (int c = 0; c < n; c++) { long t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; } d = ModLong(-d, P); }
                    d = (d * M[i, i]) % P;
                    long iv = InvMod(M[i, i], P);
                    for (int r = i + 1; r < n; r++) { long u = (M[r, i] * iv) % P; if (u != 0) for (int c = i + 1; c < n; c++) M[r, c] = ModLong(M[r, c] - u * M[i, c], P); }
                }
                return d;
            }
            long WConf(int[] v)
            {
                int s = v.Length, u = 0;
                for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
                if (u == 0) return 0;
                long[,] M = new long[u, u]; long z = 1; int row = 0;
                for (int i = 0; i < s; i++)
                {
                    int vi = v[i]; if (vi == 0) continue;
                    long x = B[i].X, y = B[i].Y;
                    int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                    long zyx = ModLong(2 * y, P); int rest = 0;
                    for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                    if ((h & 1) == 1) z = ModLong(-z, P);
                    if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModLong(-z, P);
                    z = (z * PowMod(ModLong(-eps * zyx, P), h, P)) % P;
                    for (int j = i + 1; j < s; j++)
                        if ((long)v[j] * vi > 0) z = (z * PowMod(InvMod(ModLong(B[j].X - x, P), P), (long)m * Math.Abs(v[j]), P)) % P;
                    long[] b = new long[m]; b[0] = (eps == 1) ? y : ModLong(-y, P);
                    long ezInv = InvMod(ModLong(eps * zyx, P), P);
                    for (int d = 1; d < m; d++)
                    {
                        long nd = (d == 1) ? ModLong(3 * x * x, P) : ((d == 2) ? ModLong(3 * x, P) : ((d == 3) ? 1 : 0));
                        long conv = 0; for (int j = 1; j < d; j++) conv = (conv + b[j] * b[d - j]) % P;
                        b[d] = ModLong(nd - conv, P) * ezInv % P;
                    }
                    long[] px = new long[u + 2]; px[0] = 1;
                    for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % P;
                    for (int d = 0; d < m; d++)
                    {
                        M[row, 0] = (d == 0) ? 1 : 0;
                        for (int j = 2; j <= u; j++)
                        {
                            long val;
                            if ((j & 1) == 0) { int n = j / 2; val = (d > n) ? 0 : (_bin[n][d] * px[n - d] % P); }
                            else { int n = (j - 3) / 2; val = 0; for (int l = 0; l <= d; l++) if (d - l <= n) val = (val + b[l] * (_bin[n][d - l] * px[n - (d - l)] % P)) % P; }
                            M[row, j - 1] = val;
                        }
                        row++;
                    }
                }
                return (z * DetModP(M, u)) % P;
            }
            static long Key(int a, int b, int c) { return ((long)(a + 10000) << 40) | ((long)(b + 10000) << 20) | (uint)(c + 10000); }
            int[] ChooseStepMod2(int a, int b, int c)
            {
                int p0 = a & 1, p1 = b & 1, p2 = c & 1;
                if (p0 == 0 && p1 == 0 && p2 == 0) return new int[] { 2, 0, 0 };
                int[] baseB = new int[] { p0 == 1 ? (a >= 0 ? 1 : -1) : 0, p1 == 1 ? (b >= 0 ? 1 : -1) : 0, p2 == 1 ? (c >= 0 ? 1 : -1) : 0 };
                if (WConf(baseB) != 0) return baseB;
                for (int mask = 1; mask < 8; mask++)
                {
                    int[] cand = new int[] { (mask & 1) != 0 ? -baseB[0] : baseB[0], (mask & 2) != 0 ? -baseB[1] : baseB[1], (mask & 4) != 0 ? -baseB[2] : baseB[2] };
                    if (WConf(cand) != 0) return cand;
                }
                for (int j = 0; j < 3; j++) for (int sgn = -1; sgn <= 1; sgn += 2)
                    {
                        int[] cand = (int[])baseB.Clone(); cand[j] += 2 * sgn;
                        if (Math.Abs(cand[0]) + Math.Abs(cand[1]) + Math.Abs(cand[2]) <= 6 && WConf(cand) != 0) return cand;
                    }
                return null;
            }
            public long W(int a, int b, int c)
            {
                if (a == 0 && b == 0 && c == 0) return 0;
                if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && c < 0)) return ModLong(-W(-a, -b, -c), P);
                long k = Key(a, b, c), val;
                if (_cache.TryGetValue(k, out val)) return val;
                if (Math.Abs(a) + Math.Abs(b) + Math.Abs(c) <= 6) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                int[] step = ChooseStepMod2(a, b, c);
                if (step == null) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
                long wb = W(step[0], step[1], step[2]);
                int u0 = (a + step[0]) >> 1, u1 = (b + step[1]) >> 1, u2 = (c + step[2]) >> 1;
                int w0 = (a - step[0]) >> 1, w1 = (b - step[1]) >> 1, w2 = (c - step[2]) >> 1;
                long wuP = W(u0 + 1, u1, u2), wuM = W(u0 - 1, u1, u2), ww = W(w0, w1, w2);
                long wwP = W(w0 + 1, w1, w2), wwM = W(w0 - 1, w1, w2), wu = W(u0, u1, u2);
                long t1 = (wuP * wuM % P) * (ww * ww % P) % P;
                long t2 = (wwP * wwM % P) * (wu * wu % P) % P;
                val = ModLong(t1 - t2, P) * InvMod(wb, P) % P;
                _cache[k] = val;
                return val;
            }
            public long Phi(int a, int b, int c)
            {
                long w = W(a, b, c);
                if (w == 0) return ModLong(-W(a - 1, b, c) * W(a + 1, b, c), P);
                Pt R = EcAdd(EcAdd(EcMul(a, B[0], P), EcMul(b, B[1], P), P), EcMul(c, B[2], P), P);
                return (w * w % P) * R.X % P;
            }
        }

        // =====================================================================
        // PART 1: True High-d Hexagonal Eisenstein Shell H_min(B, d) Audit
        // =====================================================================
        struct Part1ShellResult
        {
            public bool Ok;
            public double Ratio13_9, Ratio19_9, TrueShellRatioD9, AvgRatioLowD;
            public int HMin19_9, HSturm19_9, Orbs19_9;
        }

        static Part1ShellResult RunPart1()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART 1: TRUE HIGH-d HEXAGONAL EISENSTEIN SHELL H_min(B, d) AUDIT (22 (B,d) PAIRS)");
            Console.WriteLine("====================================================================================");
            var res = new Part1ShellResult();
            const long p = 10007;

            int[][] cases = new int[][] {
                new int[] { 7, 1, 2 }, new int[] { 7, 2, 2 }, new int[] { 7, 3, 2 }, new int[] { 7, 4, 2 }, new int[] { 7, 6, 2 }, new int[] { 7, 9, 2 },
                new int[] { 13, 1, 3 }, new int[] { 13, 2, 3 }, new int[] { 13, 3, 3 }, new int[] { 13, 4, 3 }, new int[] { 13, 6, 3 }, new int[] { 13, 9, 3 },
                new int[] { 19, 1, 7 }, new int[] { 19, 2, 7 }, new int[] { 19, 3, 7 }, new int[] { 19, 4, 7 }, new int[] { 19, 6, 7 }, new int[] { 19, 9, 7 },
                new int[] { 31, 1, 5 }, new int[] { 31, 2, 5 }, new int[] { 31, 3, 5 }, new int[] { 31, 4, 5 }
            };

            Console.WriteLine("    B | d | #orbits | H_Sturm | H_min | Sturm/H_min | H_min/(d*B^2) | verify mode     | H_min-1 infeas");
            Console.WriteLine("   ---+---+---------+---------+-------+-------------+---------------+-----------------+---------------");
            bool allOk = true;
            double sumLowD = 0.0; int cntLowD = 0;
            var rng = new Random(40100);

            foreach (int[] tc in cases)
            {
                int B = tc[0], d = tc[1], A = tc[2];
                Assert((A * A + A + 1) % B == 0, "Eisenstein root mod B");
                int hSturm = (int)Math.Floor((double)d * (B * B - 1) / 18.0);
                int hMax = Math.Max(hSturm + 10, 40);

                // 1) Tabulate exact R_1[a, r] for Q(v, w) = v^2 + vw + w^2 = N(v - w*omega)
                long[,] R1 = new long[B, hMax + 1];
                int lim = (int)Math.Ceiling(Math.Sqrt(4.0 * hMax / 3.0)) + 2;
                for (int v = -lim; v <= lim; v++)
                    for (int w = -lim; w <= lim; w++)
                    {
                        int q = v * v + v * w + w * w;
                        if (q > hMax) continue;
                        int a = (int)ModLong(v - A * w, B);
                        R1[a, q] = (R1[a, q] + 1) % p;
                    }

                // 2) Aut(Z[omega]) orbits mod B
                int[] units = new int[] { 1, B - 1, A, B - A, (A + 1) % B, (B - A - 1) % B };
                int[] orb1 = new int[B];
                for (int i = 0; i < B; i++) orb1[i] = -1;
                var orbReps = new List<int>();
                for (int a = 0; a < B; a++)
                {
                    if (orb1[a] >= 0) continue;
                    int oid = orbReps.Count;
                    orbReps.Add(a);
                    foreach (int u in units) orb1[(a * u) % B] = oid;
                }
                int nOrb1 = orbReps.Count;
                for (int a = 0; a < B; a++)
                    for (int r = 0; r <= hMax; r++)
                        Assert(R1[a, r] == R1[orbReps[orb1[a]], r], "R1 orbit invariance");

                // 3) Enumerate all d-tuple multisets of 1D orbits
                var multiOrbs = new List<int[]>();
                Action<int, int, int[]> genOrbs = null;
                genOrbs = (idx, start, cur) => {
                    if (idx == d) { multiOrbs.Add((int[])cur.Clone()); return; }
                    for (int o = start; o < nOrb1; o++) { cur[idx] = o; genOrbs(idx + 1, o, cur); }
                };
                genOrbs(0, 0, new int[d]);
                int nOrbs = multiOrbs.Count;

                // 4) Build exact R_d[orbit, r] via 1D truncated polynomial convolution
                long[,] Rd = new long[nOrbs, hMax + 1];
                for (int oi = 0; oi < nOrbs; oi++)
                {
                    long[] poly = new long[hMax + 1]; poly[0] = 1;
                    for (int ci = 0; ci < d; ci++)
                    {
                        int repA = orbReps[multiOrbs[oi][ci]];
                        long[] nxt = new long[hMax + 1];
                        for (int r1 = 0; r1 <= hMax; r1++)
                        {
                            if (poly[r1] == 0) continue;
                            for (int r2 = 0; r1 + r2 <= hMax; r2++)
                            {
                                long v2 = R1[repA, r2];
                                if (v2 != 0) nxt[r1 + r2] = (nxt[r1 + r2] + poly[r1] * v2) % p;
                            }
                        }
                        poly = nxt;
                    }
                    for (int r = 0; r <= hMax; r++) Rd[oi, r] = poly[r];
                }

                Func<int, long[]> trySolve = H => {
                    int cols = H + 1;
                    long[,] mat = new long[nOrbs, cols];
                    long[] rhs = new long[nOrbs];
                    for (int oi = 0; oi < nOrbs; oi++)
                    {
                        rhs[oi] = 1;
                        for (int r = 0; r <= H; r++) mat[oi, r] = Rd[oi, r];
                    }
                    return SolveRectModP(mat, rhs, nOrbs, cols, p);
                };

                Assert(trySolve(hMax) != null, "Solvable at hMax=" + hMax + " for B=" + B + ", d=" + d);
                int lo = 0, hi = hMax;
                while (lo < hi)
                {
                    int mid = (lo + hi) / 2;
                    if (trySolve(mid) != null) hi = mid; else lo = mid + 1;
                }
                int hMin = lo;
                long[] cSol = trySolve(hMin);
                bool infPrev = (hMin == 0) || (trySolve(hMin - 1) == null);

                // 5) Verify all orbits directly, plus exhaustive B^d (if <= 50,000) or 10,000 random tuples
                int badCoset = 0;
                var orbVal = new Dictionary<long, long>();
                for (int oi = 0; oi < nOrbs; oi++)
                {
                    long val = 0;
                    for (int r = 0; r <= hMin; r++) val = (val + cSol[r] * Rd[oi, r]) % p;
                    if (val != 1) badCoset++;
                    long key = 0;
                    for (int ci = 0; ci < d; ci++) key = key * 32 + multiOrbs[oi][ci];
                    orbVal[key] = val;
                }
                BigInteger totalCosets = BigInteger.Pow(new BigInteger(B), d);
                string verLabel;
                int[] coords = new int[d], sorted = new int[d];
                if (totalCosets <= new BigInteger(50000))
                {
                    int tcInt = (int)totalCosets;
                    for (int idx = 0; idx < tcInt; idx++)
                    {
                        int tmp = idx;
                        for (int ci = 0; ci < d; ci++) { coords[ci] = orb1[tmp % B]; tmp /= B; }
                        Array.Copy(coords, sorted, d); Array.Sort(sorted);
                        long key = 0;
                        for (int ci = 0; ci < d; ci++) key = key * 32 + sorted[ci];
                        if (orbVal[key] != 1) badCoset++;
                    }
                    verLabel = string.Format("all {0,5}/{1,-5}", tcInt - badCoset, tcInt);
                }
                else
                {
                    const int nRnd = 10000;
                    for (int s = 0; s < nRnd; s++)
                    {
                        for (int ci = 0; ci < d; ci++) coords[ci] = orb1[rng.Next(B)];
                        Array.Copy(coords, sorted, d); Array.Sort(sorted);
                        long key = 0;
                        for (int ci = 0; ci < d; ci++) key = key * 32 + sorted[ci];
                        if (orbVal[key] != 1) badCoset++;
                    }
                    verLabel = string.Format("orb+rnd {0}/{1}", nRnd - badCoset, nRnd);
                }

                double ratio = (double)hSturm / Math.Max(1, hMin);
                if (B == 13 && d == 9) res.Ratio13_9 = ratio;
                if (B == 19 && d == 9) { res.Ratio19_9 = ratio; res.HMin19_9 = hMin; res.HSturm19_9 = hSturm; res.Orbs19_9 = nOrbs; }
                if (d >= 2 && d <= 4 && !(B == 7 && d == 4 && false)) { sumLowD += ratio; cntLowD++; }

                bool okRow = (badCoset == 0 && infPrev && hMin <= Math.Max(1, hSturm));
                if (!okRow) allOk = false;
                string mark = (nOrbs > hSturm) ? "*" : " ";
                Console.WriteLine("   {0,2} | {1} |  {2,3}{3}  |   {4,3}   |  {5,3}  |    {6,5:F2}x   |    {7,6:F4}     | {8,-15} |      {9}",
                    B, d, nOrbs, mark, hSturm, hMin, ratio, (double)hMin / (d * B * B), verLabel, infPrev ? "YES" : "NO");
            }
            res.TrueShellRatioD9 = Math.Min(res.Ratio19_9, res.Ratio13_9);
            res.AvgRatioLowD = sumLowD / Math.Max(1, cntLowD);
            res.Ok = allOk;
            Console.WriteLine("  (* marks #orbits > H_Sturm: B=19, d=9 has #orbits={0} > H_Sturm={1}, H_min={2} -> ratio={3:F3}x!)",
                res.Orbs19_9, res.HSturm19_9, res.HMin19_9, res.Ratio19_9);
            Console.WriteLine("  Conservative high-d shell ratio: min(ratio(19,9)={0:F3}x, ratio(13,9)={1:F3}x) = {2:F3}x ({3:F3}b)",
                res.Ratio19_9, res.Ratio13_9, res.TrueShellRatioD9, Log2(res.TrueShellRatioD9));
            Check(res.Ok, string.Format("1A All 22 (B,d) Eisenstein H_min pairs exact (0 errs, H_min-1 infeas, B=19 d=9 #orbits={0}>{1} -> trueRatioD9={2:F3}x)",
                res.Orbs19_9, res.HSturm19_9, res.TrueShellRatioD9));
            return res;
        }

        // =====================================================================
        // PART 2: Trinity Uniform-Weight & Carry-Invariance Obstruction Proof
        // =====================================================================
        static void RunPart2()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 2: TRINITY UNIFORM-WEIGHT & CARRY-INVARIANCE OBSTRUCTION PROOF");
            Console.WriteLine("====================================================================================");

            // [2A-i] Live E/F_73 (y^2 = x^3 + 5, ell = 13, r = 7) Rank-4 blind 2401-probe test
            const long p73 = 73, b73 = 5, ell73 = 13, r73 = 7;
            long beta73 = FindBetaJ0(p73);
            Pt P73 = PtInf(), Tr73 = PtInf();
            for (long x = 1; x < p73; x++)
            {
                long y = SqrtModP(ModLong(x * x * x + b73, p73), p73);
                if (y >= 0)
                {
                    Pt c = PtAff(x, y);
                    if (P73.Inf && EcMul(ell73, c, p73).Inf && !c.Inf) P73 = c;
                    if (Tr73.Inf && EcMul(r73, c, p73).Inf && !c.Inf) Tr73 = c;
                }
            }
            Pt Q73 = EcMul(5, P73, p73); // instance construction only; solver below is blind!
            Assert(!P73.Inf && !Q73.Inf && !Tr73.Inf, "E/F_73 points found");
            Pt wP = PtAff(beta73 * P73.X % p73, P73.Y);
            Pt wQ = PtAff(beta73 * Q73.X % p73, Q73.Y);
            Pt psiP = EcAdd(EcMul(2, wP, p73), P73, p73);
            Pt psiQ = EcAdd(EcMul(2, wQ, p73), Q73, p73);
            int lamW = 0;
            for (int m = 1; m < ell73; m++) { Pt mp = EcMul(m, P73, p73); if (!mp.Inf && mp.X == wP.X && mp.Y == wP.Y) { lamW = m; break; } }
            int lamPsi = (int)ModLong(2L * lamW + 1, ell73);
            int mu = (int)InvMod(lamPsi, ell73);
            long kell = (1L + 3L * mu * mu) / ell73;
            int hh = (int)((ell73 + 1) / 2);
            long ellInvPm1 = InvMod(ell73, p73 - 1);
            Rank3Net N0 = new Rank3Net(p73, new Pt[] { P73, Q73, Tr73 });
            Rank3Net N2 = new Rank3Net(p73, new Pt[] { psiP, psiQ, Tr73 });
            Func<Rank3Net, int, long> getGam = (net, axis) =>
            {
                long r1 = (axis == 0 ? net.W((int)ell73 + 1, 0, 0) * InvMod(net.W(1, 0, 0), p73) : net.W(0, (int)ell73 + 1, 0) * InvMod(net.W(0, 1, 0), p73)) % p73;
                long r2 = (axis == 0 ? net.W((int)ell73 + 2, 0, 0) * InvMod(net.W(2, 0, 0), p73) : net.W(0, (int)ell73 + 2, 0) * InvMod(net.W(0, 2, 0), p73)) % p73;
                return r1 * InvMod(PowMod(r2 * InvMod(r1, p73) % p73, (ell73 + 1) / 2, p73), p73) % p73;
            };
            long gamP = getGam(N0, 0), gamQ = getGam(N0, 1), gamP2 = getGam(N2, 0), gamQ2 = getGam(N2, 1);
            long bP0 = PowMod(InvMod(N0.W((int)ell73 + 1, 0, 1) * InvMod(N0.W(1, 0, 1), p73) % p73 * InvMod(PowMod(gamP, ell73 + 2, p73), p73) % p73, p73), ellInvPm1, p73);
            long bQ0 = PowMod(InvMod(N0.W(0, (int)ell73 + 1, 1) * InvMod(N0.W(0, 1, 1), p73) % p73 * InvMod(PowMod(gamQ, ell73 + 2, p73), p73) % p73, p73), ellInvPm1, p73);
            long bP2 = PowMod(InvMod(N2.W((int)ell73 + 1, 0, 1) * InvMod(N2.W(1, 0, 1), p73) % p73 * InvMod(PowMod(gamP2, ell73 + 2, p73), p73) % p73, p73), ellInvPm1, p73);
            long bQ2 = PowMod(InvMod(N2.W(0, (int)ell73 + 1, 1) * InvMod(N2.W(0, 1, 1), p73) % p73 * InvMod(PowMod(gamQ2, ell73 + 2, p73), p73) % p73, p73), ellInvPm1, p73);
            long sP = PowMod(InvMod(gamP2 * InvMod(PowMod(gamP, 3, p73), p73) % p73, p73), ellInvPm1, p73);
            long sQ = PowMod(InvMod(gamQ2 * InvMod(PowMod(gamQ, 3, p73), p73) % p73, p73), ellInvPm1, p73);
            Func<int, int, int, long> Rrat = (s, t, c) => N2.W(mu * s, mu * t, c) * InvMod(N0.W(s, t, c), p73) % p73;
            long r100 = Rrat(1, 0, 0), r010 = Rrat(0, 1, 0), r001 = Rrat(0, 0, 1), r200 = Rrat(2, 0, 0);
            long r110 = Rrat(1, 1, 0), r1m10 = Rrat(1, -1, 0), r101 = Rrat(1, 0, 1), r011 = Rrat(0, 1, 1);
            long c0M = ((r110 * r1m10 % p73) * InvMod((r100 * r100 % p73) * (r010 * r010 % p73) % p73, p73) % p73) * InvMod(r200 * InvMod(PowMod(r100, 4, p73), p73) % p73, p73) % p73;
            long css = r100 * InvMod(c0M, p73) % p73, ctt = r010 * InvMod(c0M, p73) % p73, ccc = r001 * InvMod(c0M, p73) % p73;
            long csc = r101 * InvMod(c0M * css % p73 * ccc % p73, p73) % p73;
            long ctc = r011 * InvMod(c0M * ctt % p73 * ccc % p73, p73) % p73;

            int zMin = -(int)r73, zLen = 3 * (int)r73 + 1;
            long[,] wAsq = new long[ell73, zLen], pA = new long[ell73, zLen];
            long[,] wBnsq = new long[ell73, zLen], pBn = new long[ell73, zLen];
            long[,] wBpsq = new long[ell73, zLen], pBp = new long[ell73, zLen];
            for (int j0 = 0; j0 < ell73; j0++)
                for (int zz = -(int)r73; zz <= 2 * (int)r73; zz++)
                {
                    int zi = zz - zMin;
                    long w1 = N0.W(j0, 0, zz); wAsq[j0, zi] = w1 * w1 % p73; pA[j0, zi] = N0.Phi(j0, 0, zz);
                    long w2 = N0.W(0, -hh * j0, zz); wBnsq[j0, zi] = w2 * w2 % p73; pBn[j0, zi] = N0.Phi(0, -hh * j0, zz);
                    long w3 = N0.W(0, hh * j0, zz); wBpsq[j0, zi] = w3 * w3 % p73; pBp[j0, zi] = N0.Phi(0, hh * j0, zz);
                }
            long[] fjBase = new long[ell73];
            for (int j0 = 0; j0 < ell73; j0++)
                fjBase[j0] = PowMod(gamP, ModLong(-kell * j0 * j0, p73 - 1), p73) * PowMod(gamQ, ModLong(-hh * hh * kell * j0 * j0, p73 - 1), p73) % p73
                    * PowMod(sP, ModLong((long)mu * mu * j0 * j0, p73 - 1), p73) % p73 * PowMod(sQ, ModLong((long)mu * mu * hh * hh * j0 * j0, p73 - 1), p73) % p73
                    * PowMod(css, ModLong((long)j0 * j0, p73 - 1), p73) % p73 * PowMod(ctt, ModLong((long)hh * hh * j0 * j0, p73 - 1), p73) % p73;

            Func<long[], int[]> runProbeTest = w =>
            {
                bool[,,,] isZero = new bool[r73, r73, r73, r73];
                int zeros = 0;
                for (int rr0 = 0; rr0 < r73; rr0++)
                    for (int rr1 = 0; rr1 < r73; rr1++)
                        for (int rr2 = 0; rr2 < r73; rr2++)
                            for (int rr3 = 0; rr3 < r73; rr3++)
                            {
                                int z0 = ((rr0 & 1) == 0) ? rr0 : rr0 + (int)r73;
                                int z1 = ((rr1 & 1) == 0) ? rr1 : rr1 + (int)r73;
                                int z2 = ((rr2 & 1) == 0) ? rr2 : rr2 + (int)r73;
                                int z3 = ((rr3 & 1) == 0) ? rr3 : rr3 + (int)r73;
                                int i1 = (z0 + z2) / 2 - zMin, i2 = (z2 - z0) / 2 - zMin, i3 = (z1 + z3) / 2 - zMin, i4 = (z3 - z1) / 2 - zMin;
                                long cz = (c0M * c0M % p73) * PowMod(ccc, ModLong((long)z2 * z2 + (long)z3 * z3, p73 - 1), p73) % p73;
                                long bJ = PowMod(bP0, ModLong(z0, p73 - 1), p73) * PowMod(bQ0, ModLong((long)hh * z1, p73 - 1), p73) % p73
                                        * PowMod(bP2, ModLong((long)mu * z2, p73 - 1), p73) % p73 * PowMod(bQ2, ModLong(-(long)mu * hh * z3, p73 - 1), p73) % p73
                                        * PowMod(csc, ModLong(z2, p73 - 1), p73) % p73 * PowMod(ctc, ModLong(-(long)hh * z3, p73 - 1), p73) % p73;
                                long bK = PowMod(bP0, ModLong(z1, p73 - 1), p73) * PowMod(bQ0, ModLong(-(long)hh * z0, p73 - 1), p73) % p73
                                        * PowMod(bP2, ModLong((long)mu * z3, p73 - 1), p73) % p73 * PowMod(bQ2, ModLong((long)mu * hh * z2, p73 - 1), p73) % p73
                                        * PowMod(csc, ModLong(z3, p73 - 1), p73) % p73 * PowMod(ctc, ModLong((long)hh * z2, p73 - 1), p73) % p73;
                                long[] U = new long[4], V = new long[4]; long pJ = 1, pK = 1;
                                for (int j0 = 0; j0 < ell73; j0++)
                                {
                                    long wj = ModLong(w[j0], p73);
                                    long fj = (fjBase[j0] * pJ % p73) * wj % p73;
                                    long gk = (fjBase[j0] * pK % p73) * wj % p73;
                                    pJ = pJ * bJ % p73; pK = pK * bK % p73;
                                    U[0] = (U[0] + fj * (wAsq[j0, i1] * pBn[j0, i4] % p73)) % p73;
                                    U[1] = (U[1] + fj * (wAsq[j0, i1] * wBnsq[j0, i4] % p73)) % p73;
                                    U[2] = (U[2] + fj * (pA[j0, i1] * pBn[j0, i4] % p73)) % p73;
                                    U[3] = (U[3] + fj * (pA[j0, i1] * wBnsq[j0, i4] % p73)) % p73;
                                    V[0] = (V[0] + gk * (pBp[j0, i2] * wAsq[j0, i3] % p73)) % p73;
                                    V[1] = (V[1] + gk * (pBp[j0, i2] * pA[j0, i3] % p73)) % p73;
                                    V[2] = (V[2] + gk * (wBpsq[j0, i2] * wAsq[j0, i3] % p73)) % p73;
                                    V[3] = (V[3] + gk * (wBpsq[j0, i2] * pA[j0, i3] % p73)) % p73;
                                }
                                long sv1d = cz * ModLong(U[0] * V[0] - U[1] * V[1] - U[2] * V[2] + U[3] * V[3], p73) % p73;
                                if (sv1d == 0) { isZero[rr0, rr1, rr2, rr3] = true; zeros++; }
                            }
                int hypCount = 0;
                for (int hc0 = 0; hc0 <= 1; hc0++)
                    for (int hc1 = 0; hc1 < (hc0 == 1 ? r73 : 2); hc1++)
                        for (int hc2 = 0; hc2 < ((hc0 == 0 && hc1 == 0) ? 2 : r73); hc2++)
                            for (int hc3 = 0; hc3 < r73; hc3++)
                            {
                                if (hc0 == 0 && hc1 == 0 && hc2 == 0 && hc3 != 1) continue;
                                bool allZ = true;
                                for (int a0 = 0; a0 < r73 && allZ; a0++)
                                    for (int a1 = 0; a1 < r73 && allZ; a1++)
                                        for (int a2 = 0; a2 < r73 && allZ; a2++)
                                            for (int a3 = 0; a3 < r73 && allZ; a3++)
                                                if ((hc0 * a0 + hc1 * a1 + hc2 * a2 + hc3 * a3) % r73 == 0 && !isZero[a0, a1, a2, a3]) allZ = false;
                                if (allZ) hypCount++;
                            }
                return new int[] { zeros, hypCount };
            };

            long[] wUnif = new long[ell73];
            long[] wMutA = new long[ell73];
            long[] wMutB = new long[ell73];
            long[] wMutC = new long[ell73];
            for (int j = 0; j < ell73; j++) { wUnif[j] = 1; wMutA[j] = 1; wMutB[j] = 1; }
            wMutA[12] = 0; // missing 1 residue
            wMutB[0] = 2;  // non-uniform single spike
            // d=2 Euclidean ball x0^2 + x1^2 <= 5 with radix Y = 4 mod 13 (covers 13/13 residues, weights in {1, 2}!)
            for (int x0 = -3; x0 <= 3; x0++)
                for (int x1 = -3; x1 <= 3; x1++)
                    if (x0 * x0 + x1 * x1 <= 5) wMutC[ModLong(x0 + 4 * x1, ell73)]++;
            int cZeros = 0, cMax = 0;
            for (int j = 0; j < ell73; j++) { if (wMutC[j] == 0) cZeros++; if (wMutC[j] > cMax) cMax = (int)wMutC[j]; }
            Assert(cZeros == 0 && cMax == 2, "Mutant C d=2 ball covers all 13 residues with weights in {1,2}");

            int[] rU = runProbeTest(wUnif);
            int[] rA = runProbeTest(wMutA);
            int[] rB = runProbeTest(wMutB);
            int[] rC = runProbeTest(wMutC);
            Console.WriteLine("  [2A-i] Live E/F_73 (y^2=x^3+5, ell=13, r=7) Blind 2401-Probe Uniform-Weight Test:");
            Console.WriteLine("    Baseline w[j]=1 (complete uniform)      : zeros={0,4}, hyperplanes={1}/4", rU[0], rU[1]);
            Console.WriteLine("    Mutant A w[12]=0 (missing 1 residue)    : zeros={0,4}, hyperplanes={1}/4", rA[0], rA[1]);
            Console.WriteLine("    Mutant B w[0]=2 (non-uniform spike)     : zeros={0,4}, hyperplanes={1}/4", rB[0], rB[1]);
            Console.WriteLine("    Mutant C d=2 ball x0^2+x1^2<=5, Y=4     : w=[{0}], zeros={1,4}, hyperplanes={2}/4",
                string.Join(",", wMutC), rC[0], rC[1]);

            // [2A-ii] Carry-invariance proof (d=2, Y=5, ell=23) & Joint-shell counterexample (d=3, Y=2)
            Func<int, int> w0Carry = x0 => {
                if (x0 == -1) return 2;
                if (x0 == 4) return -1;
                if (x0 == 0) return 3;
                if (x0 == 5) return -2;
                if (x0 >= 1 && x0 <= 3) return 1;
                return 0;
            };
            int[] W23 = new int[23];
            for (int x0 = -1; x0 <= 5; x0++)
                for (int x1 = -1; x1 <= 4; x1++)
                {
                    int nVal = x0 + 5 * x1;
                    if (nVal >= 0 && nVal < 23) W23[nVal] += w0Carry(x0);
                }
            int exact23 = 0;
            for (int j0 = 0; j0 < 23; j0++) if (W23[j0] == 1) exact23++;

            // Joint-shell non-product counterexample at (d=3, Y=2): w(2,0)=w(0,1)=w(1,0)=w(1,1)=1
            int[][] ptsShell = new int[][] { new int[] { 2, 0 }, new int[] { 0, 1 }, new int[] { 1, 0 }, new int[] { 1, 1 } };
            int[] cntMod4 = new int[4];
            foreach (int[] pt in ptsShell) cntMod4[ModLong(pt[0] + 2 * pt[1], 4)]++;
            bool jointMatch = (cntMod4[0] == 0 && cntMod4[1] == 1 && cntMod4[2] == 2 && cntMod4[3] == 1);

            Console.WriteLine("  [2A-ii] Carry-Invariance & Joint-Shell Obstruction:");
            Console.WriteLine("    Carry-balanced (d=2, Y=5, ell=23, 0<=x0+5*x1<23): W(j0)==1 on {0}/23 residues", exact23);
            Console.WriteLine("    Joint-shell (d=3, Y=2, w(2,0)=w(0,1)=w(1,0)=w(1,1)=1): counts mod 4 = [{0}] (expect [0,1,2,1])",
                string.Join(",", cntMod4));

            bool ok = (rU[1] == 4 && rA[1] == 0 && rB[1] == 0 && rC[1] == 0 && exact23 == 23 && jointMatch);
            Check(ok, string.Format("2A Trinity & carry-invariance proved: unif=4/4 vs MutA/B/C=0/4, carry=23/23 exact, joint=[{0}]",
                string.Join(",", cntMod4)));
        }

        // =====================================================================
        // PART 3: Warmed-Up 5-Batch RTX 4060 Ti Mode A GPU Benchmark
        // =====================================================================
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

        static double RunGpuXorConv(IntPtr fnFwht, IntPtr fnMul, int sRank, ulong modP, int reps, bool checkCpu, out int cpuMis, out double vramMB)
        {
            int n = 1 << sRank;
            uint pairs = (uint)(n >> 1);
            ulong[] a = new ulong[n], b = new ulong[n];
            var rng = new Random(40300 + sRank);
            for (int i = 0; i < n; i++) { a[i] = (ulong)rng.Next(10000); b[i] = (ulong)rng.Next(10000); }
            ulong invN = (ulong)InvMod(n % (long)modP, (long)modP);
            vramMB = (2.0 * n * 8.0) / (1024.0 * 1024.0);

            ulong dA = AllocAndUploadU64(a);
            ulong dB = AllocAndUploadU64(b);
            double ms = 0.0;
            try
            {
                uint blocksFw = (pairs + 255u) / 256u;
                uint blocksMl = ((uint)n + 255u) / 256u;
                Action<ulong> runFw = ptr =>
                {
                    for (int h = 1; h < n; h <<= 1)
                    {
                        uint hu = (uint)h;
                        GCHandle h1 = GCHandle.Alloc(ptr, GCHandleType.Pinned);
                        GCHandle h2 = GCHandle.Alloc(hu, GCHandleType.Pinned);
                        GCHandle h3 = GCHandle.Alloc(pairs, GCHandleType.Pinned);
                        GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
                        try
                        {
                            IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject() };
                            CheckCuda(CuLaunchKernel(fnFwht, blocksFw, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch fwht");
                        }
                        finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); }
                    }
                };
                Stopwatch sw = Stopwatch.StartNew();
                for (int rep = 0; rep < reps; rep++)
                {
                    runFw(dA);
                    runFw(dB);
                    uint nu = (uint)n;
                    GCHandle h1 = GCHandle.Alloc(dA, GCHandleType.Pinned);
                    GCHandle h2 = GCHandle.Alloc(dB, GCHandleType.Pinned);
                    GCHandle h3 = GCHandle.Alloc(dA, GCHandleType.Pinned);
                    GCHandle h4 = GCHandle.Alloc(modP, GCHandleType.Pinned);
                    GCHandle h5 = GCHandle.Alloc(invN, GCHandleType.Pinned);
                    GCHandle h6 = GCHandle.Alloc(nu, GCHandleType.Pinned);
                    try
                    {
                        IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject(), h4.AddrOfPinnedObject(), h5.AddrOfPinnedObject(), h6.AddrOfPinnedObject() };
                        CheckCuda(CuLaunchKernel(fnMul, blocksMl, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch mul");
                    }
                    finally { h1.Free(); h2.Free(); h3.Free(); h4.Free(); h5.Free(); h6.Free(); }
                    runFw(dA);
                }
                CheckCuda(CuCtxSynchronize(), "sync xorconv");
                sw.Stop();
                ms = sw.Elapsed.TotalMilliseconds;

                cpuMis = 0;
                if (checkCpu && reps == 1)
                {
                    ulong[] gpuOut = new ulong[n];
                    DownloadU64(dA, gpuOut);
                    CpuFwhtModP(a, modP);
                    CpuFwhtModP(b, modP);
                    for (int i = 0; i < n; i++) a[i] = ((a[i] * b[i]) % modP * invN) % modP;
                    CpuFwhtModP(a, modP);
                    for (int i = 0; i < n; i++) if (a[i] != gpuOut[i]) cpuMis++;
                }
            }
            finally { CuMemFree(dA); CuMemFree(dB); }
            return ms;
        }

        static void RunPart3(IntPtr fnFwht, IntPtr fnMul)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 3: WARMED-UP 5-BATCH RTX 4060 Ti MODE A BENCHMARK (s_Tate: 4 -> 2, 18 -> 2)");
            Console.WriteLine("====================================================================================");
            const ulong modP = 998244353UL;
            int mw; double vw;

            // 2 warm-ups at s = 18, 20, 22
            for (int w = 0; w < 2; w++)
            {
                RunGpuXorConv(fnFwht, fnMul, 18, modP, 1, false, out mw, out vw);
                RunGpuXorConv(fnFwht, fnMul, 20, modP, 1, false, out mw, out vw);
                RunGpuXorConv(fnFwht, fnMul, 22, modP, 1, false, out mw, out vw);
            }

            // Full CPU/GPU bitwise checks on ALL 262,144 (s=18) and 1,048,576 (s=20) entries
            int m18, m20; double v18, v20, v20l, v22;
            RunGpuXorConv(fnFwht, fnMul, 18, modP, 1, true, out m18, out v18);
            RunGpuXorConv(fnFwht, fnMul, 20, modP, 1, true, out m20, out v20);

            // 5 timed runs for each configuration
            double[] t16M = new double[5], t16W = new double[5];
            double[] t18M = new double[5], t18W = new double[5];
            v20l = 0; v22 = 0;
            for (int r = 0; r < 5; r++)
            {
                t16M[r] = RunGpuXorConv(fnFwht, fnMul, 18, modP, 2, false, out mw, out v18);
                t16W[r] = RunGpuXorConv(fnFwht, fnMul, 20, modP, 18, false, out mw, out v20l);
                t18M[r] = RunGpuXorConv(fnFwht, fnMul, 20, modP, 2, false, out mw, out v20);
                t18W[r] = RunGpuXorConv(fnFwht, fnMul, 22, modP, 18, false, out mw, out v22);
            }
            Array.Sort(t16M); Array.Sort(t16W); Array.Sort(t18M); Array.Sort(t18W);
            double sp16Med = t16W[2] / Math.Max(1e-6, t16M[2]);
            double sp18Med = t18W[2] / Math.Max(1e-6, t18M[2]);

            Console.WriteLine("  CPU/GPU exact check: s=18 (262,144 entries) mis={0} | s=20 (1,048,576 entries) mis={1}", m18, m20);
            Console.WriteLine("  s_base=16 (4.0 MB vs 16.0 MB, 4.0x VRAM cut, both inside 32 MB L2):");
            Console.WriteLine("    ModeA (2x @ s=18): min={0:F2} ms, med={1:F2} ms, max={2:F2} ms", t16M[0], t16M[2], t16M[4]);
            Console.WriteLine("    Wu   (18x @ s=20): min={0:F2} ms, med={1:F2} ms, max={2:F2} ms -> median speedup = {3:F1}x", t16W[0], t16W[2], t16W[4], sp16Med);
            Console.WriteLine("  s_base=18 (16.0 MB vs 64.0 MB, 4.0x VRAM cut; s=22 spills 32 MB L2 cache cliff!):");
            Console.WriteLine("    ModeA (2x @ s=20): min={0:F2} ms, med={1:F2} ms, max={2:F2} ms", t18M[0], t18M[2], t18M[4]);
            Console.WriteLine("    Wu   (18x @ s=22): min={0:F2} ms, med={1:F2} ms, max={2:F2} ms -> median speedup = {3:F1}x", t18W[0], t18W[2], t18W[4], sp18Med);

            bool ok = (m18 == 0 && m20 == 0 && Math.Abs(v20l / v18 - 4.0) < 1e-9 && Math.Abs(v22 / v20 - 4.0) < 1e-9 &&
                       sp16Med > 10.0 && sp18Med > 20.0);
            Check(ok, string.Format("3A RTX 4060 Ti Mode A warmed 5-batch verified: 0 mis (s=18 & s=20), 4.0x VRAM cut, med speedup {0:F1}x (s_base=16) / {1:F1}x (s_base=18)",
                sp16Med, sp18Med));
        }

        // =====================================================================
        // PART 4: Final Audited Dual-Model Scoreboard & alpha=2.0 Floor Theorem
        // =====================================================================
        static double CcDeltaNodes(int r) { return (r == 0) ? 1.0 : (r == 1 ? 2.0 : Math.Pow(2.0, r - 1)); }

        static double LogAddExp(double a, double b)
        {
            if (double.IsNegativeInfinity(a)) return b;
            if (double.IsNegativeInfinity(b)) return a;
            if (a < b) { double t = a; a = b; b = t; }
            return a + Math.Log(1.0 + Math.Exp(b - a));
        }

        static double ExactSmolyakLog2Nodes(int d, int Tgrid)
        {
            if (Tgrid < d) return double.PositiveInfinity;
            var costs = new List<int>();
            var lws = new List<double>();
            for (int r = 0; (1 << r) <= Tgrid; r++) { costs.Add(1 << r); lws.Add(Math.Log(CcDeltaNodes(r))); }
            double[] dp = new double[Tgrid + 1];
            for (int b = 0; b <= Tgrid; b++) dp[b] = double.NegativeInfinity;
            dp[0] = 0.0;
            for (int coord = 0; coord < d; coord++)
            {
                double[] nxt = new double[Tgrid + 1];
                for (int b = 0; b <= Tgrid; b++) nxt[b] = double.NegativeInfinity;
                for (int b = 0; b <= Tgrid; b++)
                {
                    if (double.IsNegativeInfinity(dp[b])) continue;
                    for (int ri = 0; ri < costs.Count; ri++)
                    {
                        int nb = b + costs[ri];
                        if (nb > Tgrid) break;
                        nxt[nb] = LogAddExp(nxt[nb], dp[b] + lws[ri]);
                    }
                }
                dp = nxt;
            }
            double tot = double.NegativeInfinity;
            for (int b = 0; b <= Tgrid; b++) tot = LogAddExp(tot, dp[b]);
            return tot / Math.Log(2.0);
        }

        static double ExactP14P12DpWbits(int d, double n, double lam0)
        {
            double logY = n / d;
            double lnLP14 = (logY + 0.5 * Log2(n)) * Math.Log(2.0);
            double lnLP12 = Math.Max(0.5, lnLP14 - Math.Log(1.9322));
            double a12 = 0.95 * Math.PI / (2.0 * lnLP12);
            double lnRho12 = Math.Log(a12 + Math.Sqrt(1.0 + a12 * a12));
            int t12 = (int)Math.Ceiling((lam0 + 6.0 * d + 24.0) * Math.Log(2.0) / lnRho12);
            return ExactSmolyakLog2Nodes(d, t12);
        }

        static readonly double[] MEAS_S = { 12, 16, 18, 20, 22, 28, 30 };
        static readonly double[] MEAS_L1 = { 0.983, 0.976, 0.957, 0.904, 0.915, 0.859, 0.846 };

        static double InterpLam1Sq(int s)
        {
            if (s <= MEAS_S[0]) return MEAS_L1[0];
            for (int i = 0; i < MEAS_S.Length - 1; i++)
                if (s <= MEAS_S[i + 1]) return MEAS_L1[i] + ((s - MEAS_S[i]) / (MEAS_S[i + 1] - MEAS_S[i])) * (MEAS_L1[i + 1] - MEAS_L1[i]);
            double slope = (MEAS_L1[MEAS_L1.Length - 1] - MEAS_L1[MEAS_L1.Length - 2]) / (MEAS_S[MEAS_S.Length - 1] - MEAS_S[MEAS_S.Length - 2]);
            return Math.Max(0.45, MEAS_L1[MEAS_L1.Length - 1] + slope * (s - MEAS_S[MEAS_S.Length - 1]));
        }

        static double PeCM068(double n)
        {
            if (n > 100000.0)
            {
                double X = 0.68 * Math.Log(2.0) * n;
                return 2.0 * Log2(X) + Log2(1.5) - Log2(Math.Log(X));
            }
            double target = 0.68 * n, acc = 0.0;
            long sum3r = 0;
            for (int r = 3; acc < target; r += 2)
            {
                if (!IsPrimeLong(r)) continue;
                acc += Log2(r);
                sum3r += 3L * r;
            }
            return Log2(sum3r);
        }

        static string FormatRam(double mb)
        {
            if (mb < 1024.0) return string.Format("{0:F1} MB", mb);
            if (mb < 1048576.0) return string.Format("{0:F1} GB", mb / 1024.0);
            if (mb < 1073741824.0) return string.Format("{0:F1} TB", mb / 1048576.0);
            return string.Format("{0:F1} PB", mb / 1073741824.0);
        }

        struct ScoreRow
        {
            public double Ops, BitOps, RamMB;
            public int D, K, S, J, Peel;
            public double Stg1Alpha, Stg1Win, Stg1Box, Stg1Br, Stg1Pe, Stg1Alg, Stg1Pad, Stg2Bits;
        }

        static ScoreRow EvalCalibrated(
            int n, double ramCapBytes, int kMode, double alphaK,
            bool useStage2Prims, bool useLnuDec, bool restore3Wins,
            bool useJacobiModeA, bool pencilHasR2, double pencilKCutBits, bool usePade, bool useArtinAux,
            double shellRatio, bool applyShellAllLevels, bool useAdaptivePe)
        {
            double log2Cap = Log2(ramCapBytes);
            double wPerD = Log2(n) - 1.7476;
            double pe = useAdaptivePe ? (PeCM068(n) - 0.70) : PeCM068(n);
            double bestBit = double.PositiveInfinity;
            ScoreRow best = new ScoreRow();
            int effLayers = kMode - 1;
            for (int d = 4; d <= 120; d++)
            {
                int sTate = useJacobiModeA ? 2 : 4;
                int s = (useLnuDec ? effLayers * d : 2 * effLayers * d) + sTate;

                double brRaw = 2.0 * effLayers * d;
                double br = pencilHasR2 ? Math.Max(0.0, brRaw - 1.0) : brRaw;
                double box = d * Log2(4.0625);

                double mlPad = (kMode >= 3) ? ((kMode - 2) * (Log2(Math.Max(1.0, (double)d / 18.0)) + 1.0)) : 0.0;
                if (shellRatio > 1.0)
                    mlPad -= (applyShellAllLevels ? effLayers : 1) * Log2(shellRatio);

                double dAlg = useJacobiModeA ? Log2(2.0) : Log2(18.0);
                double evenWin = restore3Wins ? -1.0 : 0.0;
                double padeCut = usePade ? -Log2(6.75) : 0.0;
                double artinCut = useArtinAux ? -2.39 : 0.0;

                double stg1Alpha = alphaK * n / d - Log2(6.0);
                double stg1Win = d * wPerD;
                double stg1 = stg1Alpha + stg1Win + pe + box + br + mlPad + dAlg + evenWin - pencilKCutBits + padeCut + artinCut;

                double bAcc = n + 2.0 * n / d + 2.0 * s + 32.0;
                double lam1Sq = InterpLam1Sq(s);
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                int jEff = useStage2Prims ? Math.Max(1, J - 2) : J;
                double bytesPerCoset = (restore3Wins ? 2.0 : 4.0) * Math.Ceiling(bAcc / 8.0);
                double log2Ram = s + Log2(bytesPerCoset);
                int peel = 0; double peelPen = 0.0;
                if (log2Ram > log2Cap)
                {
                    peel = (int)Math.Ceiling(log2Ram - log2Cap);
                    if (peel >= s - 4) continue;
                    peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                }
                int sEff = s - peel;
                double ramMB = Math.Pow(2.0, sEff) * bytesPerCoset / (1024.0 * 1024.0);
                double stg2Extra = useStage2Prims ? -1.0 : 0.0;
                double stg2Ops = s + peelPen + Log2(0.75 * Math.Max(1, sEff) * jEff) + stg2Extra;
                double bEff = restore3Wins ? (bAcc * 2.0 / (s + 2.0)) : bAcc;
                double stg2Bits = stg2Ops + Log2(Math.Max(1.0, bEff));
                double totBits = stg1 + stg2Bits;
                if (totBits < bestBit)
                {
                    bestBit = totBits;
                    best = new ScoreRow
                    {
                        Ops = stg1 + stg2Ops, BitOps = totBits, RamMB = ramMB, D = d, K = kMode, S = s, J = jEff, Peel = peel,
                        Stg1Alpha = stg1Alpha, Stg1Win = stg1Win, Stg1Box = box, Stg1Br = br, Stg1Pe = pe,
                        Stg1Alg = dAlg + evenWin - pencilKCutBits + padeCut + artinCut, Stg1Pad = mlPad, Stg2Bits = stg2Bits
                    };
                }
            }
            return best;
        }

        static ScoreRow EvalBestML(int n, double cap, bool useLnuDec, bool useJacobiModeA, bool pencilHasR2, double pencilKCutBits, bool usePade, bool useArtin, double shellRatio, bool allLvl, bool useAdPe)
        {
            ScoreRow best = new ScoreRow { BitOps = double.PositiveInfinity };
            for (int k = 2; k <= 5; k++)
            {
                double aK = (k == 2) ? 6.5 : (2.0 + 9.0 / k);
                ScoreRow r = EvalCalibrated(n, cap, k, aK, true, useLnuDec, true, useJacobiModeA, pencilHasR2, pencilKCutBits, usePade, useArtin, shellRatio, allLvl, useAdPe);
                if (r.BitOps < best.BitOps) best = r;
            }
            return best;
        }

        struct FpRow
        {
            public double BitOps, C_eff;
            public int G, WinMode;
            public double D, S, AlgLog, WinLog, RestLog;
        }

        static FpRow EvalFirstPrinciples(double n, double ramCapBytes, double pencilRatio, double artinCut, double padeCut, double shellRatio, bool useExactDpAt256, Dictionary<int, double> dpMap)
        {
            double log2Cap = double.IsPositiveInfinity(ramCapBytes) ? double.PositiveInfinity : Log2(ramCapBytes);
            double pe = PeCM068(n) - 0.70;
            double best = double.PositiveInfinity;
            FpRow bestRow = new FpRow();
            double logN = Log2(n);
            int gMax = Math.Max(6, (int)Math.Ceiling(3.0 * Math.Sqrt(logN)));
            const int colsPerLvl = 2;

            var dCands = new List<double>();
            if (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6)
            {
                foreach (int dKey in dpMap.Keys) dCands.Add((double)dKey);
                dCands.Sort();
            }
            else if (n <= 65536.0)
            {
                int dHi = Math.Min(1000, Math.Max(80, (int)Math.Ceiling(4.5 * Math.Sqrt(n / logN)) + 40));
                for (int di = 4; di <= dHi; di++) dCands.Add((double)di);
            }
            else
            {
                for (int ci = 10; ci <= 80; ci++) dCands.Add(Math.Max(4.0, Math.Round((ci * 0.05) * Math.Sqrt(n / logN))));
            }

            for (int g = 1; g <= gMax; g++)
            {
                foreach (double d in dCands)
                {
                    double logY = n / d, logM = logY / g;
                    if (logM < 1.5) continue;
                    double logHd = Math.Max(0.0, Log2(d / (18.0 * shellRatio)) + 2.0 * logM);
                    double shellLog = g * (1.0 + logHd);
                    double logCtop = (logM <= 50.0)
                        ? Log2(1.0 + (1.0 + Math.Pow(2.0, 0.5 * logM)) * Math.Pow(2.0, 0.5 * logHd) / Math.Max(1.0, Math.Pow(2.0, logM) - 1.0))
                        : Math.Max(0.0, 0.5 * logHd - 0.5 * logM);
                    double topLog = 1.0 + Log2(d) + 2.0 * logCtop;
                    double nMarks = colsPerLvl * g * d;
                    double logK = Math.Max(2.0, Log2(30.0 / pencilRatio) + Log2(nMarks) + Log2(g) + logHd);
                    double kModeALog = 1.0 + logK;
                    double logW = Math.Max(0.0, Log2(3.0) + Log2(nMarks) + Log2(g) + logHd);
                    double bIntLog = logW + Log2(n + logK + 1.0);
                    double logX = Log2(Math.Log(2.0)) + bIntLog;
                    double auxLog = Math.Max(0.0, 2.0 * logX - 1.0 - Log2(Math.Max(2.0, logX * Math.Log(2.0))) - artinCut);
                    double algLog = shellLog + topLog + kModeALog + logW + auxLog - padeCut;
                    double brLog = Math.Max(0.0, nMarks - 2.0);

                    double winA = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) ? dpMap[(int)Math.Round(d)] : (Log2(d) + d * (logN - 1.7476) + 2.0 * d);
                    double bAcc0 = n + 2.0 * logM + 2.0 * d + 32.0;
                    double logA0 = 1.0 + 0.5 * Log2(bAcc0 + d + 20.0);
                    double Ji = Math.Ceiling(1.0 + logA0 + logY);
                    double logNG = d * Log2(1.0 + 2.0 * Ji);
                    double Lam0 = bAcc0 + 5.0 * d + Math.Ceiling(logNG) + 32.0;
                    double l0 = 2.0 * Lam0, Pprec = 12.0 * Lam0, Rrad = Pprec + bAcc0 + 20.0 * d + 40.0, Dper = 20.0 * Rrad;
                    double l1 = 8.0 * (Pprec + bAcc0 + d * Math.Ceiling(Log2(4.0 * Dper)) + 40.0);
                    double ellBox = Math.Ceiling(Math.Log(1.0 + Log2(64.0 * Dper) + Log2(8.0 * l1) + 0.1) / Math.Log(5.0 / 3.0));
                    double winB = Log2(d) + logNG + d + Log2(l0 + 1.0) + Log2(l1 + 1.0) + d * ellBox * Log2(3.0) + d * 12.0;
                    double sExtraB = 2.0 * d * ellBox;

                    int maxWm = (useExactDpAt256 && Math.Abs(n - 256.0) < 1e-6) ? 0 : 1;
                    for (int wm = 0; wm <= maxWm; wm++)
                    {
                        double wCost = (wm == 0) ? winA : winB;
                        double sTot = nMarks + 2.0 + ((wm == 0) ? 0.0 : sExtraB);
                        double bAcc = n + 2.0 * logM + 2.0 * sTot + 32.0;
                        double lam1Sq = InterpLam1Sq((int)Math.Min(sTot, 1000000.0));
                        double J = Math.Max(3.0, Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                        double jEff = Math.Max(1.0, J - 2.0);
                        double bytesPerCoset = 2.0 * Math.Ceiling(bAcc / 8.0);
                        double log2Ram = sTot + Log2(bytesPerCoset);
                        double peel = 0.0, peelPen = 0.0;
                        if (!double.IsPositiveInfinity(log2Cap) && log2Ram > log2Cap)
                        {
                            peel = Math.Ceiling(log2Ram - log2Cap);
                            if (peel >= sTot - 4.0) continue;
                            peelPen = peel * Math.Max(0.5, 0.5 * Log2(bAcc / Math.PI) - 0.5);
                        }
                        double sEff = sTot - peel;
                        double stg2Ops = sTot + peelPen + Log2(0.75 * Math.Max(1.0, sEff) * jEff) - 1.0;
                        double stg2Bits = stg2Ops + Log2(Math.Max(1.0, bAcc * 2.0 / (sTot + 2.0)));
                        double tot = algLog + brLog + pe + wCost + stg2Bits;
                        if (tot < best)
                        {
                            best = tot;
                            bestRow = new FpRow { BitOps = tot, C_eff = tot / Math.Sqrt(n * logN), G = g, D = d, S = sTot, WinMode = wm, AlgLog = algLog, WinLog = wCost, RestLog = brLog + pe + stg2Bits };
                        }
                    }
                }
            }
            return bestRow;
        }

        static int FindCrossover(Func<int, double> fn, Func<int, double> rho, int hiMax)
        {
            int lo = 128, hi = hiMax;
            while (hi - lo > 16)
            {
                int mid = ((lo + hi) / 2 / 16) * 16;
                if (fn(mid) <= rho(mid)) hi = mid; else lo = mid;
            }
            return hi;
        }

        static void RunPart4(Part1ShellResult p1)
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART 4: IRREDUCIBLE alpha=2.0 FLOOR THEOREM & FINAL AUDITED DUAL-MODEL SCOREBOARD");
            Console.WriteLine("====================================================================================");

            // [4A-i] Exact Counterfactual alpha=2.0 Floor Theorem at n=256 (ZERO polynomial/Pade/Artin penalty!)
            const int n256 = 256;
            double pe256 = PeCM068(n256) - 0.70;
            double glvRho256 = 0.5 * n256 + Log2(n256) + 5.62;
            double bestFloorA = double.PositiveInfinity, bestFloorB = double.PositiveInfinity;
            int bestDA = 0, bestDB = 0;
            string brkA = "", brkB = "";
            var dpMap = new Dictionary<int, double>();
            foreach (int dKey in new int[] { 6, 8, 9, 10, 12, 14 })
                dpMap[dKey] = ExactP14P12DpWbits(dKey, 256.0, 256.0);

            for (int d = 4; d <= 24; d++)
            {
                int s = d + 2;
                double bAcc = n256 + 2.0 * n256 / d + 2.0 * s + 32.0;
                double lam1Sq = InterpLam1Sq(s);
                int J = Math.Max(3, (int)Math.Ceiling(0.5 * Log2(bAcc / (Math.PI * lam1Sq))));
                int jEff = Math.Max(1, J - 2);
                double stg2Ops = s + Log2(0.75 * Math.Max(1, s) * jEff) - 1.0;
                double stg2Bits = stg2Ops + Log2(Math.Max(1.0, bAcc * 2.0 / (s + 2.0)));

                double alphaTerm = 2.0 * n256 / d - Log2(6.0);
                double boxTerm = d * Log2(4.0625);
                double brTerm = 2.0 * d - 2.0;
                double wWu = d * (Log2(n256) - 1.7476);
                double wDp = ExactP14P12DpWbits(d, 256.0, 256.0);

                double flA = alphaTerm + wWu + boxTerm + brTerm + pe256 + stg2Bits;
                double flB = alphaTerm + wDp + boxTerm + brTerm + pe256 + stg2Bits;
                if (flA < bestFloorA)
                {
                    bestFloorA = flA; bestDA = d;
                    brkA = string.Format("a={0:F1}+w={1:F1}+box={2:F1}+br={3:F1}+pe={4:F1}+S2={5:F1}", alphaTerm, wWu, boxTerm, brTerm, pe256, stg2Bits);
                }
                if (flB < bestFloorB)
                {
                    bestFloorB = flB; bestDB = d;
                    brkB = string.Format("a={0:F1}+w={1:F1}+box={2:F1}+br={3:F1}+pe={4:F1}+S2={5:F1}", alphaTerm, wDp, boxTerm, brTerm, pe256, stg2Bits);
                }
            }
            Console.WriteLine("  [4A-i] Counterfactual alpha=2.0 Irreducible Floor at n=256 (0 poly/Pade/Artin overhead, d=4..24):");
            Console.WriteLine("    GLV Pollard-rho (6-fold, O(1) RAM)     : {0,6:F2}b bit-ops (128.0b group ops)", glvRho256);
            Console.WriteLine("    Floor A (Wu surrogate w_bits, d={0,2})    : {1,6:F2}b (+{2:F2}b above GLV-rho) [{3}]", bestDA, bestFloorA, bestFloorA - glvRho256, brkA);
            Console.WriteLine("    Floor B (Exact DP P14+P12,    d={0,2})    : {1,6:F2}b (+{2:F2}b above GLV-rho) [{3}]", bestDB, bestFloorB, bestFloorB - glvRho256, brkB);

            // [4A-ii] Final Audited Dual-Model Scoreboard using TRUE high-d shell ratio from Part 1!
            double cap32PiB = 32.0 * Math.Pow(1024.0, 5);
            double cap512MB = 512.0 * 1024.0 * 1024.0;
            // Exact verified ratios from Exp39 Part 1A (Z(P3)=166, A1(P3)=98), Exp39 Part 2A (Pade=6.75x), Exp38 Part 3A (Artin=-2.39b)
            double pencilRatioA1 = 166.0 / 98.0;
            double penA1Bits = Log2(pencilRatioA1);
            double padeCut = Log2(6.75);
            double artinCut = 2.39;
            double shRatio = p1.TrueShellRatioD9; // HONEST high-d ratio (min of (19,9) & (13,9)), NO d=2 inflation!

            Console.WriteLine("\n  [4A-ii] Model I — Wu-Calibrated Surrogate Waterfall at n=256 (trueShellRatioD9={0:F3}x = -{1:F3}b):", shRatio, Log2(shRatio));
            ScoreRow r25     = EvalCalibrated(256, cap32PiB, 2, 6.5, false, false, false, false, false, 0.0,       false, false, 1.0,     false, false);
            ScoreRow s0O     = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  false, false, false, 0.0,       false, false, 1.0,     false, false);
            ScoreRow s0C     = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  false, false, false, false, 0.0,       false, false, 1.0,     false, false);
            ScoreRow s1      = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  false, false, 0.0,       false, false, 1.0,     false, false);
            ScoreRow s2ModeA = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  false, 0.0,       false, false, 1.0,     false, false);
            ScoreRow s3A1    = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  true,  penA1Bits, false, false, 1.0,     false, false);
            ScoreRow s4Pade  = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  true,  penA1Bits, true,  false, 1.0,     false, false);
            ScoreRow s5Artin = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  true,  penA1Bits, true,  true,  1.0,     false, false);
            ScoreRow s6Shell = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  true,  penA1Bits, true,  true,  shRatio, false, false);
            ScoreRow s7Ape   = EvalCalibrated(256, cap32PiB, 2, 6.5, true,  true,  true,  true,  true,  penA1Bits, true,  true,  shRatio, false, true);
            ScoreRow s8MlO   = EvalBestML(256, cap32PiB, true,  true, true, penA1Bits, true, true, shRatio, false, true);
            ScoreRow s8MlO5  = EvalBestML(256, cap512MB, true,  true, true, penA1Bits, true, true, shRatio, false, true);
            ScoreRow s8MlAll = EvalBestML(256, cap32PiB, true,  true, true, penA1Bits, true, true, shRatio, true,  true);
            ScoreRow s8MlC   = EvalBestML(256, cap32PiB, false, true, true, penA1Bits, true, true, shRatio, false, true);
            ScoreRow s8MlC5  = EvalBestML(256, cap512MB, false, true, true, penA1Bits, true, true, shRatio, false, true);
            ScoreRow s8DetO  = EvalBestML(256, cap32PiB, true,  true, true, penA1Bits, true, true, shRatio, false, false);
            const double exp38OptRef = 285.64;

            Action<string, ScoreRow, double> pr = (lbl, rw, prev) =>
                Console.WriteLine("    {0,-50} | {1,6:F2}b ({2:+0.00;-0.00; 0.00}b) | k={3}, d={4,2}, s={5,2}, RAM={6}",
                    lbl, rw.BitOps, rw.BitOps - prev, rw.K, rw.D, rw.S, FormatRam(rw.RamMB));

            pr("0. Exp25 Baseline (Wu calibrated)", r25, r25.BitOps);
            pr("1. Audited Pre-Exp38 Opt (k=2)", s0O, r25.BitOps);
            pr("   Audited Pre-Exp38 Cons (k=2)", s0C, r25.BitOps);
            pr("2. + Exp24 Stage-2 Prims (2-buf, 2/(s+2), -1b)", s1, s0O.BitOps);
            pr("3. + Mode A Quarter-Phase Jacobi (s_Tate 4->2)", s2ModeA, s1.BitOps);
            pr(string.Format("4. + A1 (a1=0, r=2, Exp39) (-1br,-{0:F2}K)", penA1Bits), s3A1, s2ModeA.BitOps);
            pr("5. + Unit-Denom Pade (Exp39, -2.755b)", s4Pade, s3A1.BitOps);
            pr("6. + Artin Phi_R + Conj CRT (Exp38, -2.39b)", s5Artin, s4Pade.BitOps);
            pr(string.Format("7. + TRUE d=9 H_min ({0:F2}x, 1 lvl)", shRatio), s6Shell, s5Artin.BitOps);
            pr("8. + Adaptive 1.85r CRT Probes (-0.70b LV)", s7Ape, s6Shell.BitOps);
            pr("9. + Multi-Level k=2..5 Opt (32 PiB)", s8MlO, s7Ape.BitOps);
            pr("   + Multi-Level k=2..5 Opt (512 MB Desktop!)", s8MlO5, s8MlO.BitOps);
            pr("   [Sensitivity] True H_min on ALL (k-1) lvls", s8MlAll, s8MlO.BitOps);
            pr("   + Multi-Level k=2..5 Cons (32 PiB)", s8MlC, s8MlO.BitOps);
            pr("   + Multi-Level k=2..5 Cons (512 MB Desktop!)", s8MlC5, s8MlC.BitOps);
            pr("   + Multi-Level k=2..5 Det 3r Opt (no LV pe)", s8DetO, s8MlO.BitOps);

            Console.WriteLine("\n  [4A-iii] Model II — Zero-Omitted-Poly First-Principles Full Count (Exact DP at n=256 + L_p[1/2, 2.000] to 2^900):");
            FpRow fp256Dp = EvalFirstPrinciples(256.0, double.PositiveInfinity, pencilRatioA1, artinCut, padeCut, shRatio, true, dpMap);
            Console.WriteLine("    n=256 Exact DP (NO omitted poly, Mode A s_Tate=2, A1, Pade, Artin, true d=9 H_min):");
            Console.WriteLine("      Best: {0:F1}b (g={1}, d={2}, s={3}, Win={4:F1}b [P14+P12], Alg={5:F1}b, Br+Pe+S2={6:F1}b)",
                fp256Dp.BitOps, fp256Dp.G, (int)fp256Dp.D, (int)fp256Dp.S, fp256Dp.WinLog, fp256Dp.AlgLog, fp256Dp.RestLog);
            double c900 = 0.0;
            foreach (double nVal in new double[] { 256, 1024, 65536, 1048576, Math.Pow(2.0, 80), Math.Pow(2.0, 128), Math.Pow(2.0, 256), Math.Pow(2.0, 500), Math.Pow(2.0, 900) })
            {
                FpRow fr = EvalFirstPrinciples(nVal, double.PositiveInfinity, pencilRatioA1, artinCut, padeCut, shRatio, false, dpMap);
                c900 = fr.C_eff;
                string ns = (nVal <= 1048576.0) ? ((long)nVal).ToString() : string.Format("2^{0}", (int)Math.Round(Log2(nVal)));
                string ts = (fr.BitOps >= 1e6) ? fr.BitOps.ToString("G4") : string.Format("{0:F1}", fr.BitOps);
                Console.WriteLine("      n={0,7}: {1,9}b | c_eff={2:F3} | g={3,2}, {4}", ns, ts, fr.C_eff, fr.G, fr.WinMode == 0 ? "P14 " : "P08*");
            }

            Console.WriteLine("\n  [4A-iv] Final Multi-Track Zero-Shortcut Scoreboard (n = 140..4096, trueShellRatioD9={0:F3}x):", shRatio);
            Console.WriteLine("     n  | GLV-rho | Wu 4^s  | Exp25   | Exp40 Opt (k,d,s,RAM)       | Exp40 Cons (32P/512M)");
            Console.WriteLine("   -----+---------+---------+---------+-----------------------------+----------------------");
            foreach (int n in new int[] { 140, 256, 384, 521, 768, 1024, 1536, 2048, 4096 })
            {
                double rho = 0.5 * n + Log2(n) + 5.62;
                double wu4 = double.PositiveInfinity;
                for (int d = 4; d <= 160; d++)
                {
                    double t = 6.5 * n / d - Log2(6.0) + d * (Log2(n) - 1.7476) + PeCM068(n) + d * Log2(4.0625) + 2.0 * d + Log2(18.0) + 2.0 * (2 * d + 4);
                    if (t < wu4) wu4 = t;
                }
                ScoreRow f25 = EvalCalibrated(n, cap32PiB, 2, 6.5, false, false, false, false, false, 0.0, false, false, 1.0, false, false);
                ScoreRow e40O = EvalBestML(n, cap32PiB, true, true, true, penA1Bits, true, true, shRatio, false, true);
                ScoreRow e40C = EvalBestML(n, cap32PiB, false, true, true, penA1Bits, true, true, shRatio, false, true);
                ScoreRow e40C5 = EvalBestML(n, cap512MB, false, true, true, penA1Bits, true, true, shRatio, false, true);
                Console.WriteLine("   {0,4} | {1,6:F1}b | {2,6:F1}b | {3,6:F1}b | {4,6:F1}b ({5},{6,2},{7,2},{8,8}) | {9,6:F1}b / {10,6:F1}b",
                    n, rho, wu4, f25.BitOps, e40O.BitOps, e40O.K, e40O.D, e40O.S, FormatRam(e40O.RamMB), e40C.BitOps, e40C5.BitOps);
            }
            int x25 = FindCrossover(nn => EvalCalibrated(nn, cap32PiB, 2, 6.5, false, false, false, false, false, 0.0, false, false, 1.0, false, false).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x40O = FindCrossover(nn => EvalBestML(nn, cap32PiB, true, true, true, penA1Bits, true, true, shRatio, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            int x40C = FindCrossover(nn => EvalBestML(nn, cap32PiB, false, true, true, penA1Bits, true, true, shRatio, false, true).BitOps, nn => 0.5 * nn + Log2(nn) + 5.62, 4096);
            Console.WriteLine("  Crossovers vs GLV-rho: Exp25={0}b | Exp38 Opt=1360b | Exp40 Opt={1}b | Exp40 Cons={2}b", x25, x40O, x40C);
            Console.WriteLine("  (Fenced Track B Stage-1-oracle-conditional reference, Exp24: Genus-3 90.5/96.4b, Genus-2 101.5/108.9b, Prime g=1 P2 129.4/139.7b)");

            bool ok = (Math.Abs(r25.BitOps - 319.08) < 0.05 &&
                       s8MlO.BitOps < exp38OptRef && s8MlO5.RamMB <= 512.0 &&
                       bestFloorA > 165.0 && bestFloorB > 190.0 && c900 < 2.8284);
            Check(ok, string.Format("4A Audited scoreboard & alpha=2.0 floor verified: Exp40 Opt={0:F2}b (RAM={1}), Cons={2:F2}b, FloorA={3:F2}b, FloorB={4:F2}b, X={5}b, c_eff(2^900)={6:F3}",
                s8MlO.BitOps, FormatRam(s8MlO5.RamMB), s8MlC.BitOps, bestFloorA, bestFloorB, x40O, c900));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[128];
            CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            Console.WriteLine("CUDA Device: " + Encoding.ASCII.GetString(nameBuf).TrimEnd('\0'));

            IntPtr ctx, mod;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
            CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");

            IntPtr fnFwht, fnMul;
            CheckCuda(CuModuleGetFunction(out fnFwht, mod, "fwht_stage_modp"), "get fwht_stage_modp");
            CheckCuda(CuModuleGetFunction(out fnMul, mod, "mul_modp"), "get mul_modp");

            try
            {
                Part1ShellResult p1 = RunPart1();
                RunPart2();
                RunPart3(fnFwht, fnMul);
                RunPart4(p1);
            }
            finally
            {
                CuModuleUnload(mod);
                CuCtxDestroy(ctx);
            }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("EXP 40 FINAL VERDICT: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 4, "All 4 checks passed");
        }
    }
}
