using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

namespace Frontier
{
    /// <summary>
    /// Stage2 06 (GPU PTX sm_89): Extracted cleanly from Exp26 Part 3 (zero-black-box big-bit stress test).
    ///   - 3A: Batched 2D-grid multi-prime RNS Theorem D XOR-convolution on RTX 4060 Ti
    ///         for s = 18, 20, 22, (24 if VRAM > 3.75 GB) across 12..88 top-30-bit primes (~360b..2,640b exact CRT).
    ///         Verified with global sum-of-products check across all primes + exact BigInteger CRT spot checks.
    ///   - 3B: 350-bit fixed-point general 4x4 Siegel matrix Theorem D doubling, gradient &amp; exact 1.00x DC-split
    ///         (s = 4, J = 2 -&gt; 0, verified to &lt; 2^-320 relative error).
    /// </summary>
    public class Stage2_06_GpuPtx_BigBitRns2640_s24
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
        [DllImport("nvcuda.dll", EntryPoint = "cuMemGetInfo_v2")]
        static extern int CuMemGetInfo(out ulong freeBytes, out ulong totalBytes);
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

        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry fwht_stage_rns_batch(
    .param .u64 param_data,
    .param .u64 param_primes,
    .param .u32 param_h,
    .param .u32 param_pairs,
    .param .u32 param_n
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<12>;
    .reg .u64 %rd<22>;

    ld.param.u32 %r1, [param_h];
    ld.param.u32 %r2, [param_pairs];
    mov.u32 %r3, %ctaid.x;
    mov.u32 %r4, %ntid.x;
    mov.u32 %r5, %tid.x;
    mad.lo.u32 %r6, %r3, %r4, %r5;
    setp.ge.u32 %p1, %r6, %r2;
    @%p1 bra DONE;

    ld.param.u64 %rd1, [param_data];
    ld.param.u64 %rd2, [param_primes];
    ld.param.u32 %r10, [param_n];
    mov.u32 %r11, %ctaid.y;

    cvt.u64.u32 %rd3, %r11;
    shl.b64 %rd4, %rd3, 3;
    add.u64 %rd5, %rd2, %rd4;
    ld.global.u64 %rd10, [%rd5];

    cvt.u64.u32 %rd6, %r10;
    mul.lo.u64 %rd6, %rd6, %rd3;
    shl.b64 %rd6, %rd6, 3;
    add.u64 %rd11, %rd1, %rd6;

    sub.u32 %r7, %r1, 1;
    and.b32 %r8, %r6, %r7;
    xor.b32 %r9, %r6, %r8;
    shl.b32 %r9, %r9, 1;
    add.u32 %r9, %r9, %r8;

    cvt.u64.u32 %rd12, %r9;
    shl.b64 %rd12, %rd12, 3;
    add.u64 %rd13, %rd11, %rd12;
    cvt.u64.u32 %rd14, %r1;
    shl.b64 %rd14, %rd14, 3;
    add.u64 %rd15, %rd13, %rd14;

    ld.global.u64 %rd16, [%rd13];
    ld.global.u64 %rd17, [%rd15];

    add.u64 %rd18, %rd16, %rd17;
    setp.ge.u64 %p2, %rd18, %rd10;
    sub.u64 %rd19, %rd18, %rd10;
    selp.u64 %rd18, %rd19, %rd18, %p2;

    setp.lt.u64 %p3, %rd16, %rd17;
    add.u64 %rd20, %rd16, %rd10;
    selp.u64 %rd20, %rd20, %rd16, %p3;
    sub.u64 %rd20, %rd20, %rd17;

    st.global.u64 [%rd13], %rd18;
    st.global.u64 [%rd15], %rd20;
DONE:
    ret;
}

.visible .entry mul_rns_batch(
    .param .u64 param_a,
    .param .u64 param_b,
    .param .u64 param_out,
    .param .u64 param_primes,
    .param .u64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<8>;
    .reg .u64 %rd<18>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    mov.u32 %r6, %ctaid.y;
    cvt.u64.u32 %rd1, %r6;
    shl.b64 %rd2, %rd1, 3;

    ld.param.u64 %rd3, [param_primes];
    ld.param.u64 %rd4, [param_invN];
    add.u64 %rd5, %rd3, %rd2;
    ld.global.u64 %rd10, [%rd5];
    add.u64 %rd6, %rd4, %rd2;
    ld.global.u64 %rd11, [%rd6];

    cvt.u64.u32 %rd7, %r1;
    mul.lo.u64 %rd7, %rd7, %rd1;
    cvt.u64.u32 %rd8, %r5;
    add.u64 %rd7, %rd7, %rd8;
    shl.b64 %rd7, %rd7, 3;

    ld.param.u64 %rd12, [param_a];
    ld.param.u64 %rd13, [param_b];
    ld.param.u64 %rd14, [param_out];
    add.u64 %rd12, %rd12, %rd7;
    add.u64 %rd13, %rd13, %rd7;
    add.u64 %rd14, %rd14, %rd7;

    ld.global.u64 %rd15, [%rd12];
    ld.global.u64 %rd16, [%rd13];
    mul.lo.u64 %rd17, %rd15, %rd16;
    rem.u64 %rd17, %rd17, %rd10;
    mul.lo.u64 %rd17, %rd17, %rd11;
    rem.u64 %rd17, %rd17, %rd10;
    st.global.u64 [%rd14], %rd17;
DONE:
    ret;
}
";

        static long ModLong(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }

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
            if (n == 2 || n == 3) return true;
            if ((n & 1) == 0 || n % 3 == 0) return false;
            for (long i = 5; i * i <= n; i += 6)
                if (n % i == 0 || n % (i + 2) == 0) return false;
            return true;
        }

        static BigInteger ModBig(BigInteger x, BigInteger p)
        {
            BigInteger r = x % p;
            return r.Sign < 0 ? r + p : r;
        }

        static BigInteger InvModBig(BigInteger a, BigInteger m)
        {
            BigInteger r0 = m, r1 = ModBig(a, m);
            if (r1.IsZero) throw new DivideByZeroException("Zero BigInteger inverse");
            BigInteger t0 = 0, t1 = 1;
            while (!r1.IsZero)
            {
                BigInteger rem;
                BigInteger q = BigInteger.DivRem(r0, r1, out rem);
                r0 = r1; r1 = rem;
                BigInteger nt = t0 - q * t1; t0 = t1; t1 = nt;
            }
            if (r0 != BigInteger.One) throw new DivideByZeroException("Non-coprime BigInteger inverse");
            return t0.Sign < 0 ? t0 + m : t0;
        }

        static ulong[] GenerateTop30BitPrimes(int count)
        {
            ulong[] primes = new ulong[count];
            int idx = 0;
            for (long p = (1L << 30) - 3; idx < count; p -= 2)
                if (IsPrimeLong(p)) primes[idx++] = (ulong)p;
            return primes;
        }

        static ulong AllocAndUploadU64(ulong[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dPtr;
            CheckCuda(CuMemAlloc(out dPtr, bytes), "cuMemAlloc_v2(u64)");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dPtr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD_v2(u64)"); }
            finally { h.Free(); }
            return dPtr;
        }

        static void LaunchFwhtRnsBatch(IntPtr fn, ulong dData, ulong dPrimes, int n, int numPrimes)
        {
            uint pairs = (uint)(n >> 1);
            uint block = 256;
            uint gridX = (pairs + block - 1) / block;
            uint gridY = (uint)numPrimes;
            IntPtr pData = Marshal.AllocHGlobal(8), pPrimes = Marshal.AllocHGlobal(8);
            IntPtr pH = Marshal.AllocHGlobal(4), pPairs = Marshal.AllocHGlobal(4), pN = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(pData, (long)dData);
                Marshal.WriteInt64(pPrimes, (long)dPrimes);
                Marshal.WriteInt32(pPairs, (int)pairs);
                Marshal.WriteInt32(pN, n);
                IntPtr[] kParams = new IntPtr[] { pData, pPrimes, pH, pPairs, pN };
                for (int h = 1; h < n; h <<= 1)
                {
                    Marshal.WriteInt32(pH, h);
                    CheckCuda(CuLaunchKernel(fn, gridX, gridY, 1, block, 1, 1, 0, IntPtr.Zero, kParams, null), "fwht_stage_rns_batch");
                }
            }
            finally { Marshal.FreeHGlobal(pData); Marshal.FreeHGlobal(pPrimes); Marshal.FreeHGlobal(pH); Marshal.FreeHGlobal(pPairs); Marshal.FreeHGlobal(pN); }
        }

        static void LaunchMulRnsBatch(IntPtr fn, ulong dA, ulong dB, ulong dOut, ulong dPrimes, ulong dInvN, int n, int numPrimes)
        {
            uint block = 256;
            uint gridX = ((uint)n + block - 1) / block;
            uint gridY = (uint)numPrimes;
            IntPtr[] p = new IntPtr[6];
            for (int i = 0; i < 5; i++) p[i] = Marshal.AllocHGlobal(8);
            p[5] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(p[0], (long)dA);
                Marshal.WriteInt64(p[1], (long)dB);
                Marshal.WriteInt64(p[2], (long)dOut);
                Marshal.WriteInt64(p[3], (long)dPrimes);
                Marshal.WriteInt64(p[4], (long)dInvN);
                Marshal.WriteInt32(p[5], n);
                CheckCuda(CuLaunchKernel(fn, gridX, gridY, 1, block, 1, 1, 0, IntPtr.Zero, p, null), "mul_rns_batch");
            }
            finally { for (int i = 0; i < 6; i++) Marshal.FreeHGlobal(p[i]); }
        }

        static ulong HashU64(ulong x)
        {
            x += 0x9E3779B97F4A7C15UL;
            x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9UL;
            x = (x ^ (x >> 27)) * 0x94D049BB133111EBUL;
            return (x ^ (x >> 31)) & ((1UL << 62) - 1UL);
        }

        static BigInteger ReconstructCrt(ulong[] residues, ulong[] primes, BigInteger[] basisWeights, BigInteger prodM)
        {
            BigInteger acc = BigInteger.Zero;
            for (int k = 0; k < primes.Length; k++)
                acc += new BigInteger(residues[k]) * basisWeights[k];
            BigInteger res = acc % prodM;
            return res.Sign < 0 ? res + prodM : res;
        }

        static void RunBigBitRnsTier(IntPtr fnFwhtBatch, IntPtr fnMulBatch, ulong[] allPrimes, int s, int numPrimes, bool checkAllSpotsCpu)
        {
            int n = 1 << s;
            int inBits = (29 * numPrimes - s - 12) / 2;
            inBits = Math.Max(64, inBits);
            int scaleBits = Math.Max(0, inBits - 64);

            BigInteger M1 = BigInteger.One << scaleBits;
            BigInteger M2 = BigInteger.One << scaleBits;
            var rng = new Random(1000 * s + numPrimes);
            byte[] buf1 = new byte[(scaleBits / 8) + 2];
            byte[] buf2 = new byte[(scaleBits / 8) + 2];
            rng.NextBytes(buf1); rng.NextBytes(buf2);
            buf1[buf1.Length - 1] &= 0x3F; buf2[buf2.Length - 1] &= 0x3F;
            if (scaleBits >= 16)
            {
                M1 = (BigInteger.One << scaleBits) + new BigInteger(buf1);
                M2 = (BigInteger.One << scaleBits) + new BigInteger(buf2);
            }
            else { M1 = 1; M2 = 0; }

            ulong[] primes = new ulong[numPrimes];
            ulong[] invN = new ulong[numPrimes];
            ulong[] m1Mod = new ulong[numPrimes];
            ulong[] m2Mod = new ulong[numPrimes];
            BigInteger prodM = BigInteger.One;
            for (int k = 0; k < numPrimes; k++)
            {
                primes[k] = allPrimes[k];
                invN[k] = (ulong)InvMod(n, (long)primes[k]);
                m1Mod[k] = (ulong)(M1 % new BigInteger(primes[k]));
                m2Mod[k] = (ulong)(M2 % new BigInteger(primes[k]));
                prodM *= new BigInteger(primes[k]);
            }
            BigInteger[] basisWeights = new BigInteger[numPrimes];
            for (int k = 0; k < numPrimes; k++)
            {
                BigInteger pk = new BigInteger(primes[k]);
                BigInteger mk = prodM / pk;
                basisWeights[k] = mk * InvModBig(mk, pk);
            }

            long totalElems = (long)numPrimes * n;
            ulong[] hA = new ulong[totalElems];
            ulong[] hB = new ulong[totalElems];
            Parallel.For(0, n, i =>
            {
                ulong a0 = HashU64((ulong)i * 2UL + 11UL);
                ulong a1 = HashU64((ulong)i * 2UL + 9999991UL);
                ulong b0 = HashU64((ulong)i * 3UL + 777UL);
                ulong b1 = HashU64((ulong)i * 3UL + 8888881UL);
                for (int k = 0; k < numPrimes; k++)
                {
                    ulong pk = primes[k];
                    long off = (long)k * n + i;
                    hA[off] = ((a0 % pk) * m1Mod[k] + (a1 % pk) * m2Mod[k]) % pk;
                    hB[off] = ((b0 % pk) * m1Mod[k] + (b1 % pk) * m2Mod[k]) % pk;
                }
            });

            ulong freeBefore, totVram;
            CheckCuda(CuMemGetInfo(out freeBefore, out totVram), "cuMemGetInfo");
            ulong needBytes = 2UL * (ulong)totalElems * 8UL + 2UL * (ulong)numPrimes * 8UL;
            Assert(needBytes + (256UL << 20) < freeBefore, "Enough GPU VRAM for RNS tier");

            ulong dA = AllocAndUploadU64(hA);
            ulong dB = AllocAndUploadU64(hB);
            ulong dPrimes = AllocAndUploadU64(primes);
            ulong dInvN = AllocAndUploadU64(invN);

            try
            {
                if (s == 18 && numPrimes == 12)
                {
                    LaunchFwhtRnsBatch(fnFwhtBatch, dA, dPrimes, n, numPrimes);
                    LaunchFwhtRnsBatch(fnFwhtBatch, dA, dPrimes, n, numPrimes);
                    CheckCuda(CuCtxSynchronize(), "rns warmup");
                    CuMemFree(dA);
                    dA = AllocAndUploadU64(hA);
                }

                Stopwatch swGpu = Stopwatch.StartNew();
                LaunchFwhtRnsBatch(fnFwhtBatch, dA, dPrimes, n, numPrimes);
                LaunchFwhtRnsBatch(fnFwhtBatch, dB, dPrimes, n, numPrimes);
                LaunchMulRnsBatch(fnMulBatch, dA, dB, dB, dPrimes, dInvN, n, numPrimes);
                LaunchFwhtRnsBatch(fnFwhtBatch, dB, dPrimes, n, numPrimes);
                CheckCuda(CuCtxSynchronize(), "rns conv sync");
                swGpu.Stop();

                ulong[] hOut = new ulong[totalElems];
                GCHandle hPin = GCHandle.Alloc(hOut, GCHandleType.Pinned);
                try { CheckCuda(CuMemcpyDtoH(hPin.AddrOfPinnedObject(), dB, (ulong)totalElems * 8UL), "DtoH rns out"); }
                finally { hPin.Free(); }

                int globalSumMis = 0;
                for (int k = 0; k < numPrimes; k++)
                {
                    ulong pk = primes[k];
                    ulong sA = 0, sB = 0, sO = 0;
                    long baseOff = (long)k * n;
                    for (int i = 0; i < n; i++)
                    {
                        sA += hA[baseOff + i]; if (sA >= pk) sA %= pk;
                        sB += hB[baseOff + i]; if (sB >= pk) sB %= pk;
                        sO += hOut[baseOff + i]; if (sO >= pk) sO %= pk;
                    }
                    if ((sA * sB) % pk != sO) globalSumMis++;
                }

                int[] spotIdxs = checkAllSpotsCpu
                    ? new int[] { 0, 1, 7, 1023, n / 2, n - 1 }
                    : new int[] { 0, 1023, n - 1 };
                int crtMis = 0;
                for (int si = 0; si < spotIdxs.Length; si++)
                {
                    int idx = spotIdxs[si];
                    ulong[] limbs = new ulong[numPrimes];
                    for (int k = 0; k < numPrimes; k++) limbs[k] = hOut[(long)k * n + idx];
                    BigInteger gpuVal = ReconstructCrt(limbs, primes, basisWeights, prodM);

                    BigInteger cpuVal = BigInteger.Zero;
                    object lk = new object();
                    Parallel.For(0, Environment.ProcessorCount * 2, worker =>
                    {
                        int chunk = (n + Environment.ProcessorCount * 2 - 1) / (Environment.ProcessorCount * 2);
                        int lo = worker * chunk, hi = Math.Min(n, lo + chunk);
                        BigInteger loc = BigInteger.Zero;
                        for (int c = lo; c < hi; c++)
                        {
                            int j = idx ^ c;
                            BigInteger Av = new BigInteger(HashU64((ulong)j * 2UL + 11UL)) * M1
                                          + new BigInteger(HashU64((ulong)j * 2UL + 9999991UL)) * M2;
                            BigInteger Bv = new BigInteger(HashU64((ulong)c * 3UL + 777UL)) * M1
                                          + new BigInteger(HashU64((ulong)c * 3UL + 8888881UL)) * M2;
                            loc += Av * Bv;
                        }
                        lock (lk) { cpuVal += loc; }
                    });
                    if (gpuVal != cpuVal) crtMis++;
                }

                double vramMB = (2.0 * totalElems * 8.0) / (1024.0 * 1024.0);
                double totBfly = 3.0 * numPrimes * s * (n / 2.0);
                double gops = (totBfly / 1e9) / (swGpu.Elapsed.TotalMilliseconds / 1e3);
                Console.WriteLine("    s={0,-2} (N={1,8}), {2,2} primes (~{3,4}b RNS): GPU={4,7:F2} ms | VRAM={5,6:F1} MB | {6,5:F1} GBfly/s | sumMis={7}/{2} crtMis={8}/{9}",
                    s, n, numPrimes, numPrimes * 30, swGpu.Elapsed.TotalMilliseconds, vramMB, gops, globalSumMis, crtMis, spotIdxs.Length);

                Check(globalSumMis == 0 && crtMis == 0,
                    string.Format("GPU-RNS s={0} @ {1}-bit precision ({2} primes, {3} cosets): 0 bit errors vs exact BigInteger CRT!",
                        s, numPrimes * 30, numPrimes, n));
            }
            finally
            {
                CuMemFree(dA); CuMemFree(dB); CuMemFree(dPrimes); CuMemFree(dInvN);
            }
        }

        struct CpxBig
        {
            public BigInteger Re, Im;
            public CpxBig(BigInteger r, BigInteger i) { Re = r; Im = i; }
        }
        static readonly int FP_BITS = 350;
        static readonly BigInteger FP_ONE = BigInteger.One << FP_BITS;

        static CpxBig CpxMulFp(CpxBig a, CpxBig b)
        {
            BigInteger re = (a.Re * b.Re - a.Im * b.Im) >> FP_BITS;
            BigInteger im = (a.Re * b.Im + a.Im * b.Re) >> FP_BITS;
            return new CpxBig(re, im);
        }
        static CpxBig CpxAdd(CpxBig a, CpxBig b) { return new CpxBig(a.Re + b.Re, a.Im + b.Im); }
        static CpxBig CpxSub(CpxBig a, CpxBig b) { return new CpxBig(a.Re - b.Re, a.Im - b.Im); }

        static BigInteger PiFp()
        {
            int guard = FP_BITS + 40;
            Func<int, BigInteger> atanInv = q =>
            {
                BigInteger q2 = (BigInteger)q * q;
                BigInteger term = (BigInteger.One << guard) / q;
                BigInteger sum = term;
                for (int k = 1; ; k++)
                {
                    term /= q2;
                    if (term.IsZero) break;
                    BigInteger add = term / (2 * k + 1);
                    sum += ((k & 1) == 1) ? -add : add;
                }
                return sum;
            };
            BigInteger piG = 16 * atanInv(5) - 4 * atanInv(239);
            return piG >> 40;
        }

        static CpxBig ExpPureImagFp(BigInteger xFp, BigInteger pi2Fp)
        {
            BigInteger half = pi2Fp >> 1;
            BigInteger r = xFp % pi2Fp;
            if (r > half) r -= pi2Fp;
            if (r < -half) r += pi2Fp;
            int guard = FP_BITS + 48;
            BigInteger rg = r << 48;
            BigInteger oneG = BigInteger.One << guard;
            BigInteger re = oneG, im = BigInteger.Zero;
            BigInteger powRe = oneG, powIm = BigInteger.Zero;
            for (int k = 1; k <= 140; k++)
            {
                BigInteger nRe = -((powIm * rg) >> guard) / k;
                BigInteger nIm = ((powRe * rg) >> guard) / k;
                powRe = nRe; powIm = nIm;
                re += powRe; im += powIm;
                if (BigInteger.Abs(powRe) < 4 && BigInteger.Abs(powIm) < 4) break;
            }
            return new CpxBig(re >> 48, im >> 48);
        }

        static BigInteger ExpRealNegFp(BigInteger magNegFp)
        {
            if (magNegFp > (BigInteger.One << (FP_BITS + 9))) return BigInteger.Zero;
            int halves = 0;
            BigInteger x = magNegFp;
            while (x > (FP_ONE >> 2)) { x >>= 1; halves++; }
            int guard = FP_BITS + 48;
            BigInteger xg = x << 48;
            BigInteger term = BigInteger.One << guard;
            BigInteger sum = term;
            for (int k = 1; k <= 120; k++)
            {
                term = -((term * xg) >> guard) / k;
                sum += term;
                if (BigInteger.Abs(term) < 4) break;
            }
            BigInteger res = sum >> 48;
            for (int h = 0; h < halves; h++) res = (res * res) >> FP_BITS;
            return res;
        }

        static CpxBig ExpIpiQuadExactFp(long reNum, long imNum, BigInteger piFp)
        {
            BigInteger angFp = (piFp * reNum) >> 9;
            BigInteger dampFp = (piFp * imNum) >> 9;
            CpxBig ph = ExpPureImagFp(angFp, 2 * piFp);
            BigInteger d = ExpRealNegFp(dampFp);
            return new CpxBig((ph.Re * d) >> FP_BITS, (ph.Im * d) >> FP_BITS);
        }

        static void FwhtCpxBig(CpxBig[] a)
        {
            int n = a.Length;
            for (int h = 1; h < n; h <<= 1)
            {
                int step = h << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = i; j < i + h; j++)
                    {
                        CpxBig u = a[j], v = a[j + h];
                        a[j] = CpxAdd(u, v);
                        a[j + h] = CpxSub(u, v);
                    }
            }
        }

        static void RunFixedPoint350BitStage2Test()
        {
            Console.WriteLine("\n  [3B] 350-Bit Fixed-Point Theorem D Doubling + Gradient + Exact 1.00x DC-Split (s=4, J=2->0):");
            Stopwatch sw = Stopwatch.StartNew();
            BigInteger piFp = PiFp();
            int N = 16;
            long[,] Xnum = new long[4, 4] {
                {  27, -14,   9, -6 },
                { -14,  40, -12,  5 },
                {   9, -12,  35, -8 },
                {  -6,   5,  -8, 24 }
            };
            long[,] Ynum = new long[4, 4] {
                { 134,  10, -5,   4 },
                {  10, 143,  6,  -3 },
                {  -5,   6, 138,  8 },
                {   4,  -3,   8, 147 }
            };

            Func<int, int, int, CpxBig[]> evalDirect = (scalePow, msk, R) =>
            {
                long sc = 1L << scalePow;
                int a0 = (msk & 1), a1 = ((msk >> 1) & 1), a2 = ((msk >> 2) & 1), a3 = ((msk >> 3) & 1);
                CpxBig th = new CpxBig(0, 0), gr0 = new CpxBig(0, 0);
                for (int n0 = -R; n0 <= R; n0++)
                    for (int n1 = -R; n1 <= R; n1++)
                        for (int n2 = -R; n2 <= R; n2++)
                            for (int n3 = -R; n3 <= R; n3++)
                            {
                                long[] v2 = new long[] { 2 * n0 + a0, 2 * n1 + a1, 2 * n2 + a2, 2 * n3 + a3 };
                                long qRe = 0, qIm = 0;
                                for (int r = 0; r < 4; r++)
                                    for (int c = 0; c < 4; c++)
                                    {
                                        long prod = v2[r] * v2[c];
                                        qRe += prod * Xnum[r, c];
                                        qIm += prod * Ynum[r, c];
                                    }
                                qRe *= sc; qIm *= sc;
                                if (qIm > 43520L) continue;
                                CpxBig w = ExpIpiQuadExactFp(qRe, qIm, piFp);
                                th = CpxAdd(th, w);
                                long mval4 = v2[0] * v2[0] - v2[1] * v2[1];
                                gr0 = CpxAdd(gr0, new CpxBig((w.Re * mval4) >> 2, (w.Im * mval4) >> 2));
                            }
                return new CpxBig[] { th, gr0 };
            };

            CpxBig[] th1 = new CpxBig[N], th2 = new CpxBig[N], gr1 = new CpxBig[N], gr2 = new CpxBig[N];
            Parallel.For(0, N, msk =>
            {
                var r1 = evalDirect(0, msk, 10);
                var r2 = evalDirect(1, msk, 8);
                th1[msk] = r1[0]; gr1[msk] = r1[1];
                th2[msk] = r2[0]; gr2[msk] = r2[1];
            });

            CpxBig[] fT2 = (CpxBig[])th2.Clone(), fG2 = (CpxBig[])gr2.Clone();
            FwhtCpxBig(fT2); FwhtCpxBig(fG2);
            CpxBig[] sq2 = new CpxBig[N], pg2 = new CpxBig[N];
            for (int i = 0; i < N; i++)
            {
                CpxBig s2 = CpxMulFp(fT2[i], fT2[i]);
                CpxBig p2 = CpxMulFp(fG2[i], fT2[i]);
                sq2[i] = new CpxBig(s2.Re / N, s2.Im / N);
                pg2[i] = new CpxBig((2 * p2.Re) / N, (2 * p2.Im) / N);
            }
            FwhtCpxBig(sq2); FwhtCpxBig(pg2);

            CpxBig[] hiT = new CpxBig[N], loT = new CpxBig[N];
            int halfShift = 170;
            for (int i = 0; i < N; i++)
            {
                BigInteger rHi = th2[i].Re >> halfShift, rLo = th2[i].Re - (rHi << halfShift);
                BigInteger iHi = th2[i].Im >> halfShift, iLo = th2[i].Im - (iHi << halfShift);
                hiT[i] = new CpxBig(rHi << halfShift, iHi << halfShift);
                loT[i] = new CpxBig(rLo, iLo);
            }
            FwhtCpxBig(hiT); FwhtCpxBig(loT);
            CpxBig[] dcSq = new CpxBig[N];
            for (int i = 0; i < N; i++)
            {
                CpxBig pHH = CpxMulFp(hiT[i], hiT[i]);
                CpxBig pHL = CpxMulFp(hiT[i], loT[i]);
                CpxBig pLL = CpxMulFp(loT[i], loT[i]);
                dcSq[i] = new CpxBig((pHH.Re + 2 * pHL.Re + pLL.Re) / N, (pHH.Im + 2 * pHL.Im + pLL.Im) / N);
            }
            FwhtCpxBig(dcSq);

            BigInteger maxErrGrad = 0, maxErrDc = 0, refMag = BigInteger.Abs(th1[0].Re);
            for (int a = 0; a < N; a++)
            {
                CpxBig lhsT = CpxMulFp(th1[a], th1[a]);
                CpxBig lhsG = CpxMulFp(th1[a], gr1[a]);
                BigInteger eDc = BigInteger.Abs(lhsT.Re - dcSq[a].Re) + BigInteger.Abs(lhsT.Im - dcSq[a].Im);
                BigInteger eGr = BigInteger.Abs(lhsG.Re - pg2[a].Re) + BigInteger.Abs(lhsG.Im - pg2[a].Im);
                if (eDc > maxErrDc) maxErrDc = eDc;
                if (eGr > maxErrGrad) maxErrGrad = eGr;
            }
            double log2ErrDc = maxErrDc.IsZero ? -350.0 : (BigInteger.Log(maxErrDc, 2.0) - BigInteger.Log(refMag, 2.0));
            double log2ErrGr = maxErrGrad.IsZero ? -350.0 : (BigInteger.Log(maxErrGrad, 2.0) - BigInteger.Log(refMag, 2.0));
            sw.Stop();
            Console.WriteLine("        s=4 general 4x4 Siegel (350b fixed-point, {0:F2} s): DC-Split relErr = 2^{1:F1} | 2*A*G=P Grad relErr = 2^{2:F1}",
                sw.Elapsed.TotalSeconds, log2ErrDc, log2ErrGr);
            Check(log2ErrDc < -320.0 && log2ErrGr < -320.0,
                string.Format("3B 350-bit Theorem D doubling, gradient & exact 1.00x DC-split accurate to < 2^-320 (measured 2^{0:F1} / 2^{1:F1})", log2ErrDc, log2ErrGr));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[128]; CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            string gpuName = Encoding.ASCII.GetString(nameBuf).TrimEnd('\0');

            Console.WriteLine("====================================================================================");
            Console.WriteLine("STAGE2 06 (EXP26 PART 3): BATCHED RNS THEOREM D (UP TO 2,640b, s=24) ON {0}", gpuName);
            Console.WriteLine("====================================================================================");

            IntPtr ctx;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate_v2");
            try
            {
                byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
                IntPtr mod;
                CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");
                try
                {
                    IntPtr fnFwhtBatch, fnMulBatch;
                    CheckCuda(CuModuleGetFunction(out fnFwhtBatch, mod, "fwht_stage_rns_batch"), "get fwht_stage_rns_batch");
                    CheckCuda(CuModuleGetFunction(out fnMulBatch, mod, "mul_rns_batch"), "get mul_rns_batch");

                    ulong[] primes = GenerateTop30BitPrimes(88);
                    Console.WriteLine("  [3A] Generated {0} primes in (2^29, 2^30): P_0={1}, P_87={2} (~2,640b exact CRT product)",
                        primes.Length, primes[0], primes[primes.Length - 1]);

                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 18, 12, true);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 18, 44, true);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 18, 88, true);

                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 20, 12, true);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 20, 24, true);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 20, 44, true);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 20, 88, true);

                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 22, 12, false);
                    RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 22, 24, false);

                    ulong freeBytes, totBytes;
                    CheckCuda(CuMemGetInfo(out freeBytes, out totBytes), "cuMemGetInfo");
                    Console.WriteLine("  GPU Free VRAM: {0:F2} GB / {1:F2} GB total", freeBytes / (1024.0 * 1024.0 * 1024.0), totBytes / (1024.0 * 1024.0 * 1024.0));
                    if (freeBytes > 3750UL * 1024UL * 1024UL)
                    {
                        RunBigBitRnsTier(fnFwhtBatch, fnMulBatch, primes, 24, 12, false);
                    }

                    RunFixedPoint350BitStage2Test();
                }
                finally { CuModuleUnload(mod); }
            }
            finally { CuCtxDestroy(ctx); }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("STAGE2 06 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
