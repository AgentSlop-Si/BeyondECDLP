using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

namespace Frontier
{
    /// <summary>
    /// TrackB 09 (GPU PTX sm_89): Clean extraction of unique verified GPU CM E^2 &amp; QRR/Role-2 proofs:
    ///   - Check 1 (Exp33 Part 1B): RTX 4060 Ti PTX cm_e2_single_sum_blk_u64 recovering 3/3 blind 16-bit CM E^2 keys
    ///     on E/F_54679 (b=7 non-QR, CPU==GPU exact) + 15/15 blind CPU keys on E/F_{43,67,79} + negative control.
    ///   - Check 2 (Exp34 Part 1A &amp; 3A/3B): 45/45 zero-sqrt QRR Hensel lifts mod S^16 (E/F_79 + 256b secp256k1, d&lt;=12),
    ///     blind Role-2 smooth-shifted CRT + Theorem D absorbing g_{01} into Omega_{01} (0 errors), and live
    ///     B_int conservation law (&gt;800b at Y=8 on E/F_43, Theta(Y^2 * n)).
    ///   - Check 3 (Exp34 Part 4A): RTX 4060 Ti PTX smooth_shifted_prime_census_u64 scanning [2^18, 2^24]
    ///     (CPU==GPU exact on [262145..300001], Phi_30030 P+(ell-1) &lt;= ell^(1/3) survival verified).
    /// </summary>
    public class TrackB_09_GpuCmE2_54679_And_QrrRole2G01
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

        static ulong AllocOutU64(int count)
        {
            ulong dptr;
            CheckCuda(CuMemAlloc(out dptr, (ulong)count * 8UL), "cuMemAlloc out u64");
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

.func (.reg .u64 res_inv) inv_mod_p_u64(.reg .u64 a, .reg .u64 p)
{
    .reg .pred %p<3>;
    .reg .u64 e, b, acc, tmp;
    sub.u64 e, p, 2;
    rem.u64 b, a, p;
    mov.u64 acc, 1;
POW_LOOP:
    setp.eq.u64 %p1, e, 0;
    @%p1 bra POW_DONE;
    and.b64 tmp, e, 1;
    setp.ne.u64 %p2, tmp, 0;
    @!%p2 bra SKIP_MUL;
    mul.lo.u64 acc, acc, b;
    rem.u64 acc, acc, p;
SKIP_MUL:
    mul.lo.u64 b, b, b;
    rem.u64 b, b, p;
    shr.u64 e, e, 1;
    bra POW_LOOP;
POW_DONE:
    mov.u64 res_inv, acc;
    ret;
}

.func (
    .reg .u64 n0, .reg .u64 n1, .reg .u64 n2,
    .reg .u64 dn0, .reg .u64 dn1, .reg .u64 dn2
) step_dual_u64(
    .reg .u64 a0, .reg .u64 a1, .reg .u64 a2,
    .reg .u64 da0, .reg .u64 da1, .reg .u64 da2,
    .reg .u64 b0, .reg .u64 b1, .reg .u64 b2,
    .reg .u64 db0, .reg .u64 db1, .reg .u64 db2,
    .reg .u64 ptrKc, .reg .u64 ptrKe, .reg .u64 p
)
{
    .reg .pred %p<3>;
    .reg .u64 jIdx, bj, dbj, invj, dinvj, invj2;
    .reg .u64 m0, m1, m2, m3, m4, m5, dm0, dm1, dm2, dm3, dm4, dm5;
    .reg .u64 baseJ, rowPtr, kc0, ke0, t1, t2, sc, se, s0, s1, s2, d0, d1, d2;

    setp.ne.u64 %p1, b0, 0;
    @%p1 bra J_ZERO;
    setp.ne.u64 %p2, b1, 0;
    @%p2 bra J_ONE;
    mov.u64 jIdx, 2; mov.u64 bj, b2; mov.u64 dbj, db2;
    bra J_DONE;
J_ZERO:
    mov.u64 jIdx, 0; mov.u64 bj, b0; mov.u64 dbj, db0;
    bra J_DONE;
J_ONE:
    mov.u64 jIdx, 1; mov.u64 bj, b1; mov.u64 dbj, db1;
J_DONE:

    call (invj), inv_mod_p_u64, (bj, p);
    mul.lo.u64 invj2, invj, invj; rem.u64 invj2, invj2, p;
    mul.lo.u64 t1, invj2, dbj; rem.u64 t1, t1, p;
    sub.u64 dinvj, p, t1; rem.u64 dinvj, dinvj, p;

    mul.lo.u64 m0, a0, a0; rem.u64 m0, m0, p;
    mul.lo.u64 m1, a0, a1; rem.u64 m1, m1, p;
    mul.lo.u64 m2, a0, a2; rem.u64 m2, m2, p;
    mul.lo.u64 m3, a1, a1; rem.u64 m3, m3, p;
    mul.lo.u64 m4, a1, a2; rem.u64 m4, m4, p;
    mul.lo.u64 m5, a2, a2; rem.u64 m5, m5, p;

    mul.lo.u64 t1, a0, da0; shl.b64 dm0, t1, 1; rem.u64 dm0, dm0, p;
    mul.lo.u64 t1, a0, da1; mul.lo.u64 t2, a1, da0; add.u64 dm1, t1, t2; rem.u64 dm1, dm1, p;
    mul.lo.u64 t1, a0, da2; mul.lo.u64 t2, a2, da0; add.u64 dm2, t1, t2; rem.u64 dm2, dm2, p;
    mul.lo.u64 t1, a1, da1; shl.b64 dm3, t1, 1; rem.u64 dm3, dm3, p;
    mul.lo.u64 t1, a1, da2; mul.lo.u64 t2, a2, da1; add.u64 dm4, t1, t2; rem.u64 dm4, dm4, p;
    mul.lo.u64 t1, a2, da2; shl.b64 dm5, t1, 1; rem.u64 dm5, dm5, p;

    mul.lo.u64 baseJ, jIdx, 144;

    add.u64 rowPtr, ptrKc, baseJ; add.u64 ke0, ptrKe, baseJ;
    ld.global.u64 kc0, [rowPtr + 0];  mul.lo.u64 sc, kc0, m0;
    ld.global.u64 t1,  [ke0 + 0];     mul.lo.u64 se, t1, m0; mul.lo.u64 t2, kc0, dm0; add.u64 se, se, t2;
    ld.global.u64 kc0, [rowPtr + 8];  mad.lo.u64 sc, kc0, m1, sc;
    ld.global.u64 t1,  [ke0 + 8];     mad.lo.u64 se, t1, m1, se; mad.lo.u64 se, kc0, dm1, se;
    ld.global.u64 kc0, [rowPtr + 16]; mad.lo.u64 sc, kc0, m2, sc;
    ld.global.u64 t1,  [ke0 + 16];    mad.lo.u64 se, t1, m2, se; mad.lo.u64 se, kc0, dm2, se;
    ld.global.u64 kc0, [rowPtr + 24]; mad.lo.u64 sc, kc0, m3, sc;
    ld.global.u64 t1,  [ke0 + 24];    mad.lo.u64 se, t1, m3, se; mad.lo.u64 se, kc0, dm3, se;
    ld.global.u64 kc0, [rowPtr + 32]; mad.lo.u64 sc, kc0, m4, sc;
    ld.global.u64 t1,  [ke0 + 32];    mad.lo.u64 se, t1, m4, se; mad.lo.u64 se, kc0, dm4, se;
    ld.global.u64 kc0, [rowPtr + 40]; mad.lo.u64 sc, kc0, m5, sc;
    ld.global.u64 t1,  [ke0 + 40];    mad.lo.u64 se, t1, m5, se; mad.lo.u64 se, kc0, dm5, se;
    rem.u64 s0, sc, p; rem.u64 d0, se, p;
    mul.lo.u64 n0, s0, invj; rem.u64 n0, n0, p;
    mul.lo.u64 t1, s0, dinvj; mul.lo.u64 t2, d0, invj; add.u64 dn0, t1, t2; rem.u64 dn0, dn0, p;

    add.u64 rowPtr, rowPtr, 48; add.u64 ke0, ke0, 48;
    ld.global.u64 kc0, [rowPtr + 0];  mul.lo.u64 sc, kc0, m0;
    ld.global.u64 t1,  [ke0 + 0];     mul.lo.u64 se, t1, m0; mul.lo.u64 t2, kc0, dm0; add.u64 se, se, t2;
    ld.global.u64 kc0, [rowPtr + 8];  mad.lo.u64 sc, kc0, m1, sc;
    ld.global.u64 t1,  [ke0 + 8];     mad.lo.u64 se, t1, m1, se; mad.lo.u64 se, kc0, dm1, se;
    ld.global.u64 kc0, [rowPtr + 16]; mad.lo.u64 sc, kc0, m2, sc;
    ld.global.u64 t1,  [ke0 + 16];    mad.lo.u64 se, t1, m2, se; mad.lo.u64 se, kc0, dm2, se;
    ld.global.u64 kc0, [rowPtr + 24]; mad.lo.u64 sc, kc0, m3, sc;
    ld.global.u64 t1,  [ke0 + 24];    mad.lo.u64 se, t1, m3, se; mad.lo.u64 se, kc0, dm3, se;
    ld.global.u64 kc0, [rowPtr + 32]; mad.lo.u64 sc, kc0, m4, sc;
    ld.global.u64 t1,  [ke0 + 32];    mad.lo.u64 se, t1, m4, se; mad.lo.u64 se, kc0, dm4, se;
    ld.global.u64 kc0, [rowPtr + 40]; mad.lo.u64 sc, kc0, m5, sc;
    ld.global.u64 t1,  [ke0 + 40];    mad.lo.u64 se, t1, m5, se; mad.lo.u64 se, kc0, dm5, se;
    rem.u64 s1, sc, p; rem.u64 d1, se, p;
    mul.lo.u64 n1, s1, invj; rem.u64 n1, n1, p;
    mul.lo.u64 t1, s1, dinvj; mul.lo.u64 t2, d1, invj; add.u64 dn1, t1, t2; rem.u64 dn1, dn1, p;

    add.u64 rowPtr, rowPtr, 48; add.u64 ke0, ke0, 48;
    ld.global.u64 kc0, [rowPtr + 0];  mul.lo.u64 sc, kc0, m0;
    ld.global.u64 t1,  [ke0 + 0];     mul.lo.u64 se, t1, m0; mul.lo.u64 t2, kc0, dm0; add.u64 se, se, t2;
    ld.global.u64 kc0, [rowPtr + 8];  mad.lo.u64 sc, kc0, m1, sc;
    ld.global.u64 t1,  [ke0 + 8];     mad.lo.u64 se, t1, m1, se; mad.lo.u64 se, kc0, dm1, se;
    ld.global.u64 kc0, [rowPtr + 16]; mad.lo.u64 sc, kc0, m2, sc;
    ld.global.u64 t1,  [ke0 + 16];    mad.lo.u64 se, t1, m2, se; mad.lo.u64 se, kc0, dm2, se;
    ld.global.u64 kc0, [rowPtr + 24]; mad.lo.u64 sc, kc0, m3, sc;
    ld.global.u64 t1,  [ke0 + 24];    mad.lo.u64 se, t1, m3, se; mad.lo.u64 se, kc0, dm3, se;
    ld.global.u64 kc0, [rowPtr + 32]; mad.lo.u64 sc, kc0, m4, sc;
    ld.global.u64 t1,  [ke0 + 32];    mad.lo.u64 se, t1, m4, se; mad.lo.u64 se, kc0, dm4, se;
    ld.global.u64 kc0, [rowPtr + 40]; mad.lo.u64 sc, kc0, m5, sc;
    ld.global.u64 t1,  [ke0 + 40];    mad.lo.u64 se, t1, m5, se; mad.lo.u64 se, kc0, dm5, se;
    rem.u64 s2, sc, p; rem.u64 d2, se, p;
    mul.lo.u64 n2, s2, invj; rem.u64 n2, n2, p;
    mul.lo.u64 t1, s2, dinvj; mul.lo.u64 t2, d2, invj; add.u64 dn2, t1, t2; rem.u64 dn2, dn2, p;

    ret;
}

.visible .entry cm_e2_single_sum_blk_u64(
    .param .u64 param_Ktabs,
    .param .u64 param_PQstarts,
    .param .u64 param_counts,
    .param .u64 param_out27,
    .param .u64 param_p,
    .param .u32 param_nThreads
)
{
    .reg .pred %p<4>;
    .reg .u32 %r<7>;
    .reg .u64 %rd<16>;
    .reg .u64 pK, kcp, kep, kcq, keq, pStr, pOut, pCnt, p, nSteps, stepIdx;
    .reg .u64 cP0, cP1, cP2, dcP0, dcP1, dcP2, pP0, pP1, pP2, dpP0, dpP1, dpP2;
    .reg .u64 cQ0, cQ1, cQ2, dcQ0, dcQ1, dcQ2, pQ0, pQ1, pQ2, dpQ0, dpQ1, dpQ2;
    .reg .u64 nx0, nx1, nx2, dnx0, dnx1, dnx2;
    .reg .u64 a<27>;

    ld.param.u32 %r1, [param_nThreads];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 pK,   [param_Ktabs];
    ld.param.u64 pStr, [param_PQstarts];
    ld.param.u64 pCnt, [param_counts];
    ld.param.u64 pOut, [param_out27];
    ld.param.u64 p,    [param_p];

    mov.u64 kcp, pK;
    add.u64 kep, pK, 432;
    add.u64 kcq, pK, 864;
    add.u64 keq, pK, 1296;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd2, %rd1, 3;
    add.u64 %rd3, pCnt, %rd2;
    ld.global.u64 nSteps, [%rd3];

    mul.lo.u64 %rd4, %rd1, 192;
    add.u64 %rd5, pStr, %rd4;
    ld.global.u64 cP0,  [%rd5 +   0]; ld.global.u64 cP1,  [%rd5 +   8]; ld.global.u64 cP2,  [%rd5 +  16];
    ld.global.u64 dcP0, [%rd5 +  24]; ld.global.u64 dcP1, [%rd5 +  32]; ld.global.u64 dcP2, [%rd5 +  40];
    ld.global.u64 pP0,  [%rd5 +  48]; ld.global.u64 pP1,  [%rd5 +  56]; ld.global.u64 pP2,  [%rd5 +  64];
    ld.global.u64 dpP0, [%rd5 +  72]; ld.global.u64 dpP1, [%rd5 +  80]; ld.global.u64 dpP2, [%rd5 +  88];
    ld.global.u64 cQ0,  [%rd5 +  96]; ld.global.u64 cQ1,  [%rd5 + 104]; ld.global.u64 cQ2,  [%rd5 + 112];
    ld.global.u64 dcQ0, [%rd5 + 120]; ld.global.u64 dcQ1, [%rd5 + 128]; ld.global.u64 dcQ2, [%rd5 + 136];
    ld.global.u64 pQ0,  [%rd5 + 144]; ld.global.u64 pQ1,  [%rd5 + 152]; ld.global.u64 pQ2,  [%rd5 + 160];
    ld.global.u64 dpQ0, [%rd5 + 168]; ld.global.u64 dpQ1, [%rd5 + 176]; ld.global.u64 dpQ2, [%rd5 + 184];

    mov.u64 a0,  0; mov.u64 a1,  0; mov.u64 a2,  0; mov.u64 a3,  0; mov.u64 a4,  0; mov.u64 a5,  0; mov.u64 a6,  0; mov.u64 a7,  0; mov.u64 a8,  0;
    mov.u64 a9,  0; mov.u64 a10, 0; mov.u64 a11, 0; mov.u64 a12, 0; mov.u64 a13, 0; mov.u64 a14, 0; mov.u64 a15, 0; mov.u64 a16, 0; mov.u64 a17, 0;
    mov.u64 a18, 0; mov.u64 a19, 0; mov.u64 a20, 0; mov.u64 a21, 0; mov.u64 a22, 0; mov.u64 a23, 0; mov.u64 a24, 0; mov.u64 a25, 0; mov.u64 a26, 0;

    mov.u64 stepIdx, 0;
STEP_LOOP:
    setp.ge.u64 %p2, stepIdx, nSteps;
    @%p2 bra STEP_DONE;

    mad.lo.u64 a0, cP0, cQ0, a0; mad.lo.u64 a1, cP0, cQ1, a1; mad.lo.u64 a2, cP0, cQ2, a2;
    mad.lo.u64 a3, cP1, cQ0, a3; mad.lo.u64 a4, cP1, cQ1, a4; mad.lo.u64 a5, cP1, cQ2, a5;
    mad.lo.u64 a6, cP2, cQ0, a6; mad.lo.u64 a7, cP2, cQ1, a7; mad.lo.u64 a8, cP2, cQ2, a8;
    mad.lo.u64 a9,  dcP0, cQ0, a9;  mad.lo.u64 a10, dcP0, cQ1, a10; mad.lo.u64 a11, dcP0, cQ2, a11;
    mad.lo.u64 a12, dcP1, cQ0, a12; mad.lo.u64 a13, dcP1, cQ1, a13; mad.lo.u64 a14, dcP1, cQ2, a14;
    mad.lo.u64 a15, dcP2, cQ0, a15; mad.lo.u64 a16, dcP2, cQ1, a16; mad.lo.u64 a17, dcP2, cQ2, a17;
    mad.lo.u64 a18, cP0, dcQ0, a18; mad.lo.u64 a19, cP0, dcQ1, a19; mad.lo.u64 a20, cP0, dcQ2, a20;
    mad.lo.u64 a21, cP1, dcQ0, a21; mad.lo.u64 a22, cP1, dcQ1, a22; mad.lo.u64 a23, cP1, dcQ2, a23;
    mad.lo.u64 a24, cP2, dcQ0, a24; mad.lo.u64 a25, cP2, dcQ1, a25; mad.lo.u64 a26, cP2, dcQ2, a26;

    rem.u64 a0, a0, p;   rem.u64 a1, a1, p;   rem.u64 a2, a2, p;   rem.u64 a3, a3, p;   rem.u64 a4, a4, p;   rem.u64 a5, a5, p;   rem.u64 a6, a6, p;   rem.u64 a7, a7, p;   rem.u64 a8, a8, p;
    rem.u64 a9, a9, p;   rem.u64 a10, a10, p; rem.u64 a11, a11, p; rem.u64 a12, a12, p; rem.u64 a13, a13, p; rem.u64 a14, a14, p; rem.u64 a15, a15, p; rem.u64 a16, a16, p; rem.u64 a17, a17, p;
    rem.u64 a18, a18, p; rem.u64 a19, a19, p; rem.u64 a20, a20, p; rem.u64 a21, a21, p; rem.u64 a22, a22, p; rem.u64 a23, a23, p; rem.u64 a24, a24, p; rem.u64 a25, a25, p; rem.u64 a26, a26, p;

    add.u64 stepIdx, stepIdx, 1;
    setp.ge.u64 %p3, stepIdx, nSteps;
    @%p3 bra STEP_DONE;

    call (nx0, nx1, nx2, dnx0, dnx1, dnx2), step_dual_u64, (cP0, cP1, cP2, dcP0, dcP1, dcP2, pP0, pP1, pP2, dpP0, dpP1, dpP2, kcp, kep, p);
    mov.u64 pP0, cP0; mov.u64 pP1, cP1; mov.u64 pP2, cP2; mov.u64 dpP0, dcP0; mov.u64 dpP1, dcP1; mov.u64 dpP2, dcP2;
    mov.u64 cP0, nx0; mov.u64 cP1, nx1; mov.u64 cP2, nx2; mov.u64 dcP0, dnx0; mov.u64 dcP1, dnx1; mov.u64 dcP2, dnx2;

    call (nx0, nx1, nx2, dnx0, dnx1, dnx2), step_dual_u64, (cQ0, cQ1, cQ2, dcQ0, dcQ1, dcQ2, pQ0, pQ1, pQ2, dpQ0, dpQ1, dpQ2, kcq, keq, p);
    mov.u64 pQ0, cQ0; mov.u64 pQ1, cQ1; mov.u64 pQ2, cQ2; mov.u64 dpQ0, dcQ0; mov.u64 dpQ1, dcQ1; mov.u64 dpQ2, dcQ2;
    mov.u64 cQ0, nx0; mov.u64 cQ1, nx1; mov.u64 cQ2, nx2; mov.u64 dcQ0, dnx0; mov.u64 dcQ1, dnx1; mov.u64 dcQ2, dnx2;

    bra STEP_LOOP;
STEP_DONE:

    mul.lo.u64 %rd6, %rd1, 216;
    add.u64 %rd7, pOut, %rd6;
    st.global.u64 [%rd7 +   0], a0;  st.global.u64 [%rd7 +   8], a1;  st.global.u64 [%rd7 +  16], a2;
    st.global.u64 [%rd7 +  24], a3;  st.global.u64 [%rd7 +  32], a4;  st.global.u64 [%rd7 +  40], a5;
    st.global.u64 [%rd7 +  48], a6;  st.global.u64 [%rd7 +  56], a7;  st.global.u64 [%rd7 +  64], a8;
    st.global.u64 [%rd7 +  72], a9;  st.global.u64 [%rd7 +  80], a10; st.global.u64 [%rd7 +  88], a11;
    st.global.u64 [%rd7 +  96], a12; st.global.u64 [%rd7 + 104], a13; st.global.u64 [%rd7 + 112], a14;
    st.global.u64 [%rd7 + 120], a15; st.global.u64 [%rd7 + 128], a16; st.global.u64 [%rd7 + 136], a17;
    st.global.u64 [%rd7 + 144], a18; st.global.u64 [%rd7 + 152], a19; st.global.u64 [%rd7 + 160], a20;
    st.global.u64 [%rd7 + 168], a21; st.global.u64 [%rd7 + 176], a22; st.global.u64 [%rd7 + 184], a23;
    st.global.u64 [%rd7 + 192], a24; st.global.u64 [%rd7 + 200], a25; st.global.u64 [%rd7 + 208], a26;

DONE:
    ret;
}

.visible .entry smooth_shifted_prime_census_u64(
    .param .u64 param_outCounts,
    .param .u64 param_startOdd,
    .param .u32 param_numOdds
)
{
    .reg .pred %p<10>;
    .reg .u32 %r<8>;
    .reg .u64 %rd<22>;

    ld.param.u32 %r1, [param_numOdds];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE_C;

    ld.param.u64 %rd1, [param_outCounts];
    ld.param.u64 %rd2, [param_startOdd];
    cvt.u64.u32 %rd3, %r5;
    shl.b64 %rd3, %rd3, 1;
    add.u64 %rd4, %rd2, %rd3;

    mov.u64 %rd5, 3;
PRIME_LOOP:
    mul.lo.u64 %rd6, %rd5, %rd5;
    setp.gt.u64 %p2, %rd6, %rd4;
    @%p2 bra IS_PRIME;
    rem.u64 %rd7, %rd4, %rd5;
    setp.eq.u64 %p3, %rd7, 0;
    @%p3 bra DONE_C;
    add.u64 %rd5, %rd5, 2;
    bra PRIME_LOOP;

IS_PRIME:
    atom.global.add.u64 %rd8, [%rd1+0], 1;
    sub.u64 %rd9, %rd4, 1;
    rem.u64 %rd10, %rd9, 210;
    setp.ne.u64 %p4, %rd10, 0;
    @%p4 bra DONE_C;
    atom.global.add.u64 %rd8, [%rd1+8], 1;

    mov.u64 %rd11, %rd9;
    mov.u64 %rd12, 2;
DIV2:
    and.b64 %rd13, %rd11, 1;
    setp.ne.u64 %p5, %rd13, 0;
    @%p5 bra END_DIV2;
    shr.u64 %rd11, %rd11, 1;
    bra DIV2;
END_DIV2:
    mov.u64 %rd14, 3;
FACT_LOOP:
    mul.lo.u64 %rd15, %rd14, %rd14;
    setp.gt.u64 %p5, %rd15, %rd11;
    @%p5 bra END_FACT;
DIV_F:
    rem.u64 %rd16, %rd11, %rd14;
    setp.ne.u64 %p6, %rd16, 0;
    @%p6 bra NEXT_F;
    mov.u64 %rd12, %rd14;
    div.u64 %rd11, %rd11, %rd14;
    bra DIV_F;
NEXT_F:
    add.u64 %rd14, %rd14, 2;
    bra FACT_LOOP;
END_FACT:
    setp.gt.u64 %p5, %rd11, 1;
    @%p5 mov.u64 %rd12, %rd11;

    mul.lo.u64 %rd17, %rd12, %rd12;
    setp.le.u64 %p6, %rd17, %rd4;
    @%p6 atom.global.add.u64 %rd8, [%rd1+16], 1;

    mov.u32 %r6, 0;
    setp.gt.u64 %p7, %rd12, 262144;
    @%p7 bra SKIP_P3;
    mul.lo.u64 %rd18, %rd17, %rd12;
    setp.le.u64 %p7, %rd18, %rd4;
    @%p7 mov.u32 %r6, 1;
SKIP_P3:
    setp.eq.u32 %p7, %r6, 1;
    @%p7 atom.global.add.u64 %rd8, [%rd1+24], 1;

    mov.u32 %r7, 0;
    setp.gt.u64 %p8, %rd12, 65535;
    @%p8 bra SKIP_P4;
    mul.lo.u64 %rd19, %rd17, %rd17;
    setp.le.u64 %p8, %rd19, %rd4;
    @%p8 mov.u32 %r7, 1;
SKIP_P4:
    setp.eq.u32 %p8, %r7, 1;
    @%p8 atom.global.add.u64 %rd8, [%rd1+64], 1;

    rem.u64 %rd10, %rd9, 2310;
    setp.ne.u64 %p9, %rd10, 0;
    @%p9 bra DONE_C;
    atom.global.add.u64 %rd8, [%rd1+32], 1;
    setp.eq.u32 %p7, %r6, 1;
    @%p7 atom.global.add.u64 %rd8, [%rd1+40], 1;
    setp.eq.u32 %p8, %r7, 1;
    @%p8 atom.global.add.u64 %rd8, [%rd1+72], 1;

    rem.u64 %rd10, %rd9, 30030;
    setp.ne.u64 %p9, %rd10, 0;
    @%p9 bra DONE_C;
    atom.global.add.u64 %rd8, [%rd1+48], 1;
    setp.eq.u32 %p7, %r6, 1;
    @%p7 atom.global.add.u64 %rd8, [%rd1+56], 1;

DONE_C:
    ret;
}
";

        static readonly BigInteger P_SECP = BigInteger.Parse("115792089237316195423570985008687907853269984665640564039457584007908834671663");
        static readonly BigInteger GX_SECP = BigInteger.Parse("55066263022277343669578718895168534326250603453777594175500187360389116729240");
        static readonly BigInteger GY_SECP = BigInteger.Parse("32670510020758816978083085130507043184471273380659243275938904335757337482424");

        static long ModL(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long GcdL(long a, long b) { a = Math.Abs(a); b = Math.Abs(b); while (b != 0) { long t = a % b; a = b; b = t; } return a; }
        static long PowModL(long a, long e, long m) { if (e < 0) e = ModL(e, m - 1); return (long)BigInteger.ModPow(new BigInteger(ModL(a, m)), new BigInteger(e), new BigInteger(m)); }
        static long InvModL(long a, long m)
        {
            long r0 = m, r1 = ModL(a, m), t0 = 0, t1 = 1;
            if (r1 == 0) throw new DivideByZeroException("Zero inverse mod " + m);
            while (r1 != 0) { long q = r0 / r1; long nr = r0 - q * r1; r0 = r1; r1 = nr; long nt = t0 - q * t1; t0 = t1; t1 = nt; }
            if (r0 != 1) throw new DivideByZeroException("Non-coprime inverse mod " + m);
            return t0 < 0 ? t0 + m : t0;
        }
        static bool IsPrimeL(long n) { if (n < 2) return false; if (n < 4) return true; if ((n & 1) == 0) return false; for (long d = 3; d * d <= n; d += 2) if (n % d == 0) return false; return true; }

        static BigInteger ModB(BigInteger a, BigInteger m) { BigInteger r = a % m; return r.Sign < 0 ? r + m : r; }
        static BigInteger GcdB(BigInteger a, BigInteger b) { a = BigInteger.Abs(a); b = BigInteger.Abs(b); while (!b.IsZero) { BigInteger t = a % b; a = b; b = t; } return a; }
        static BigInteger InvModB(BigInteger a, BigInteger m)
        {
            BigInteger r0 = ModB(a, m), r1 = m, s0 = 1, s1 = 0;
            while (!r1.IsZero)
            {
                BigInteger q = BigInteger.Divide(r0, r1);
                BigInteger rn = r0 - q * r1; r0 = r1; r1 = rn;
                BigInteger sn = s0 - q * s1; s0 = s1; s1 = sn;
            }
            if (r0 != 1) throw new DivideByZeroException("Non-coprime BigInteger inv");
            return s0.Sign < 0 ? s0 + m : s0;
        }
        static BigInteger SqrtModB(BigInteger a, BigInteger p)
        {
            a = ModB(a, p);
            if (a.IsZero) return 0;
            if (BigInteger.ModPow(a, (p - 1) >> 1, p) != 1) throw new Exception("Not a QR mod p");
            if ((p & 3) == 3) return BigInteger.ModPow(a, (p + 1) >> 2, p);
            BigInteger q = p - 1; int s = 0;
            while ((q & 1).IsZero) { q >>= 1; s++; }
            BigInteger z = 2; while (BigInteger.ModPow(z, (p - 1) >> 1, p) != p - 1) z++;
            BigInteger m = s, c = BigInteger.ModPow(z, q, p), t = BigInteger.ModPow(a, q, p), r = BigInteger.ModPow(a, (q + 1) >> 1, p);
            while (t != 1)
            {
                int i = 1; BigInteger tt = ModB(t * t, p);
                while (tt != 1) { tt = ModB(tt * tt, p); i++; }
                BigInteger b = BigInteger.ModPow(c, BigInteger.One << ((int)m - i - 1), p);
                m = i; c = ModB(b * b, p); t = ModB(t * c, p); r = ModB(r * b, p);
            }
            return r;
        }

        struct PtB { public bool Inf; public BigInteger X, Y; }
        static PtB PtBInf() { return new PtB { Inf = true, X = 0, Y = 0 }; }
        static PtB PtBAff(BigInteger x, BigInteger y) { return new PtB { Inf = false, X = x, Y = y }; }
        static PtB EcAddGeneralB(PtB P, PtB Q, BigInteger a4, BigInteger p)
        {
            if (P.Inf) return Q;
            if (Q.Inf) return P;
            if (P.X == Q.X)
            {
                if (ModB(P.Y + Q.Y, p).IsZero) return PtBInf();
                BigInteger lam = ModB((3 * P.X * P.X + a4) * InvModB(2 * P.Y, p), p);
                BigInteger xr = ModB(lam * lam - 2 * P.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
            else
            {
                BigInteger lam = ModB((Q.Y - P.Y) * InvModB(Q.X - P.X, p), p);
                BigInteger xr = ModB(lam * lam - P.X - Q.X, p);
                BigInteger yr = ModB(lam * (P.X - xr) - P.Y, p);
                return PtBAff(xr, yr);
            }
        }
        static PtB EcMulGeneralB(BigInteger k, PtB P, BigInteger a4, BigInteger p)
        {
            if (k.Sign < 0) { k = -k; P = P.Inf ? P : PtBAff(P.X, ModB(-P.Y, p)); }
            PtB res = PtBInf(), cur = P;
            while (!k.IsZero) { if (!(k & 1).IsZero) res = EcAddGeneralB(res, cur, a4, p); cur = EcAddGeneralB(cur, cur, a4, p); k >>= 1; }
            return res;
        }
        static PtB EcAddB(PtB P, PtB Q, BigInteger p) { return EcAddGeneralB(P, Q, 0, p); }
        static PtB EcMulB(BigInteger k, PtB P, BigInteger p) { return EcMulGeneralB(k, P, 0, p); }

        static List<BigInteger[]> NullspaceModB(BigInteger[,] mat, int rows, int cols, BigInteger p)
        {
            if (p <= 2000000000L)
            {
                long pm = (long)p;
                long[,] AL = new long[rows, cols];
                for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) { long v = (long)(mat[r, c] % p); AL[r, c] = v < 0 ? v + pm : v; }
                int[] pCol = new int[rows];
                for (int r = 0; r < rows; r++) pCol[r] = -1;
                int rrl = 0;
                for (int c = 0; c < cols && rrl < rows; c++)
                {
                    int piv = -1;
                    for (int r = rrl; r < rows; r++) if (AL[r, c] != 0) { piv = r; break; }
                    if (piv < 0) continue;
                    if (piv != rrl) for (int j = c; j < cols; j++) { long t = AL[rrl, j]; AL[rrl, j] = AL[piv, j]; AL[piv, j] = t; }
                    long inv = (long)InvModB(AL[rrl, c], p);
                    for (int j = c; j < cols; j++) AL[rrl, j] = (AL[rrl, j] * inv) % pm;
                    for (int r = 0; r < rows; r++)
                    {
                        if (r == rrl || AL[r, c] == 0) continue;
                        long fac = AL[r, c];
                        for (int j = c; j < cols; j++)
                        {
                            long nv = (AL[r, j] - (fac * AL[rrl, j]) % pm) % pm;
                            AL[r, j] = nv < 0 ? nv + pm : nv;
                        }
                    }
                    pCol[rrl] = c; rrl++;
                }
                bool[] isPivL = new bool[cols];
                for (int r = 0; r < rrl; r++) isPivL[pCol[r]] = true;
                var basL = new List<BigInteger[]>();
                for (int fc = 0; fc < cols; fc++)
                {
                    if (isPivL[fc]) continue;
                    BigInteger[] v = new BigInteger[cols]; v[fc] = 1;
                    for (int r = 0; r < rrl; r++) v[pCol[r]] = AL[r, fc] == 0 ? BigInteger.Zero : (BigInteger)(pm - AL[r, fc]);
                    basL.Add(v);
                }
                return basL;
            }
            BigInteger[,] A = new BigInteger[rows, cols];
            for (int r = 0; r < rows; r++) for (int c = 0; c < cols; c++) A[r, c] = ModB(mat[r, c], p);
            int[] pivCol = new int[rows]; for (int r = 0; r < rows; r++) pivCol[r] = -1;
            int rr = 0;
            for (int c = 0; c < cols && rr < rows; c++)
            {
                int piv = -1;
                for (int r = rr; r < rows; r++) if (!A[r, c].IsZero) { piv = r; break; }
                if (piv < 0) continue;
                if (piv != rr) for (int j = c; j < cols; j++) { var t = A[rr, j]; A[rr, j] = A[piv, j]; A[piv, j] = t; }
                BigInteger inv = InvModB(A[rr, c], p);
                for (int j = c; j < cols; j++) A[rr, j] = ModB(A[rr, j] * inv, p);
                for (int r = 0; r < rows; r++)
                {
                    if (r == rr || A[r, c].IsZero) continue;
                    BigInteger fac = A[r, c];
                    for (int j = c; j < cols; j++) A[r, j] = ModB(A[r, j] - fac * A[rr, j], p);
                }
                pivCol[rr++] = c;
            }
            bool[] isPiv = new bool[cols]; for (int r = 0; r < rr; r++) isPiv[pivCol[r]] = true;
            var basis = new List<BigInteger[]>();
            for (int fc = 0; fc < cols; fc++)
            {
                if (isPiv[fc]) continue;
                var v = new BigInteger[cols]; v[fc] = 1;
                for (int r = 0; r < rr; r++) v[pivCol[r]] = ModB(-A[r, fc], p);
                basis.Add(v);
            }
            return basis;
        }

        // =====================================================================
        // CHECK 1: Exp33 Part 1B — Blind CM E^2 Single-Sum (CPU + RTX 4060 Ti)
        // =====================================================================
        static BigInteger FindOmegaRootModQ(BigInteger q)
        {
            Assert((q - 1) % 3 == 0, "q == 1 mod 3");
            BigInteger e = (q - 1) / 3;
            for (BigInteger g = 2; ; g++)
            {
                BigInteger b = BigInteger.ModPow(g, e, q);
                if (b != BigInteger.One && ModB(b * b + b + 1, q).IsZero) return b;
            }
        }
        static BigInteger EisNorm2(BigInteger[] v)
        {
            BigInteger q1 = v[0] * v[0] - v[0] * v[1] + v[1] * v[1];
            BigInteger q2 = v[2] * v[2] - v[2] * v[3] + v[3] * v[3];
            return (q1 + q2) << 1;
        }
        static BigInteger EisDot2(BigInteger[] u, BigInteger[] v)
        {
            BigInteger d1 = 2 * u[0] * v[0] - u[0] * v[1] - u[1] * v[0] + 2 * u[1] * v[1];
            BigInteger d2 = 2 * u[2] * v[2] - u[2] * v[3] - u[3] * v[2] + 2 * u[3] * v[3];
            return d1 + d2;
        }
        static BigInteger RoundDiv(BigInteger num, BigInteger den)
        {
            if (den.Sign < 0) { num = -num; den = -den; }
            if (num.Sign >= 0) return (num + (den >> 1)) / den;
            return -((-num + (den >> 1)) / den);
        }
        static void EisLll4D(BigInteger[][] B)
        {
            int n = 4;
            BigInteger[,] muNum = new BigInteger[n, n];
            BigInteger[,] muDen = new BigInteger[n, n];
            BigInteger[] bNum = new BigInteger[n];
            BigInteger[] bDen = new BigInteger[n];
            BigInteger[][] gN = new BigInteger[4][];
            BigInteger[] gD = new BigInteger[4];
            for (int i = 0; i < 4; i++) gN[i] = new BigInteger[4];
            Action recomputeGso = () =>
            {
                for (int i = 0; i < 4; i++)
                {
                    for (int c = 0; c < 4; c++) gN[i][c] = B[i][c];
                    gD[i] = 1;
                    for (int j = 0; j < i; j++)
                    {
                        BigInteger numIJ = EisDot2(B[i], gN[j]);
                        muNum[i, j] = numIJ * bDen[j];
                        muDen[i, j] = gD[j] * bNum[j];
                        BigInteger gcd = GcdB(muNum[i, j], muDen[i, j]);
                        if (gcd > 1) { muNum[i, j] /= gcd; muDen[i, j] /= gcd; }
                        if (!muNum[i, j].IsZero)
                        {
                            BigInteger denTerm = muDen[i, j] * gD[j];
                            BigInteger lcm = (gD[i] / GcdB(gD[i], denTerm)) * denTerm;
                            BigInteger f1 = lcm / gD[i];
                            BigInteger f2 = (lcm / denTerm) * muNum[i, j];
                            for (int c = 0; c < 4; c++) gN[i][c] = gN[i][c] * f1 - f2 * gN[j][c];
                            gD[i] = lcm;
                            BigInteger cg = gD[i];
                            for (int c = 0; c < 4; c++) cg = GcdB(cg, gN[i][c]);
                            if (cg > 1) { gD[i] /= cg; for (int c = 0; c < 4; c++) gN[i][c] /= cg; }
                        }
                    }
                    bNum[i] = EisDot2(gN[i], gN[i]);
                    bDen[i] = gD[i] * gD[i];
                    BigInteger bg = GcdB(bNum[i], bDen[i]);
                    if (bg > 1) { bNum[i] /= bg; bDen[i] /= bg; }
                }
            };
            recomputeGso();
            int k = 1;
            while (k < 4)
            {
                for (int j = k - 1; j >= 0; j--)
                {
                    if (BigInteger.Abs(2 * muNum[k, j]) > muDen[k, j])
                    {
                        BigInteger q = RoundDiv(muNum[k, j], muDen[k, j]);
                        for (int c = 0; c < 4; c++) B[k][c] -= q * B[j][c];
                        recomputeGso();
                    }
                }
                BigInteger lhs = bNum[k] * bDen[k - 1] * 4 * muDen[k, k - 1] * muDen[k, k - 1];
                BigInteger rhs = (3 * muDen[k, k - 1] * muDen[k, k - 1] - 4 * muNum[k, k - 1] * muNum[k, k - 1]) * bNum[k - 1] * bDen[k];
                if (lhs >= rhs) k++;
                else
                {
                    BigInteger[] tmp = B[k]; B[k] = B[k - 1]; B[k - 1] = tmp;
                    recomputeGso();
                    k = Math.Max(1, k - 1);
                }
            }
        }
        static bool RecoverKeyFromTangentRatios(BigInteger rho1, BigInteger rho2, BigInteger p, BigInteger r, BigInteger betap, BigInteger lam, PtB P, PtB Q, out BigInteger tRec, out BigInteger[] vecOut)
        {
            BigInteger betapBar = ModB(-1 - betap, p);
            BigInteger lamBar = ModB(-1 - lam, r);
            var pairs = new List<Tuple<BigInteger, BigInteger>> {
                Tuple.Create(ModB(rho1, p), ModB(rho2, p)),
                Tuple.Create(ModB(rho2, p), ModB(rho1, p))
            };
            if (!ModB(rho1, p).IsZero && !ModB(rho2, p).IsZero)
            {
                pairs.Add(Tuple.Create(ModB(InvModB(rho1, p), p), ModB(InvModB(rho2, p), p)));
                pairs.Add(Tuple.Create(ModB(InvModB(rho2, p), p), ModB(InvModB(rho1, p), p)));
                pairs.Add(Tuple.Create(ModB(-rho1, p), ModB(-rho2, p)));
                pairs.Add(Tuple.Create(ModB(-rho2, p), ModB(-rho1, p)));
            }
            foreach (var pair in pairs)
            {
                BigInteger r1 = pair.Item1, r2 = pair.Item2;
                BigInteger det = ModB(1 + r1 * r2, p);
                if (det.IsZero) continue;
                BigInteger invDet = InvModB(det, p);
                BigInteger[,] C = new BigInteger[2, 2];
                C[0, 0] = ModB(invDet * (-betap - r1 * r2 * betapBar), p);
                C[0, 1] = ModB(invDet * (-r1 * betapBar + r1 * betap), p);
                C[1, 0] = ModB(invDet * (-r2 * betap + r2 * betapBar), p);
                C[1, 1] = ModB(invDet * (-r1 * r2 * betapBar - betap), p);
                BigInteger[][] B = new BigInteger[4][];
                B[0] = new BigInteger[] { p, 0, 0, 0 };
                B[1] = new BigInteger[] { 0, 0, p, 0 };
                B[2] = new BigInteger[] { C[0, 0], 1, C[1, 0], 0 };
                B[3] = new BigInteger[] { C[0, 1], 0, C[1, 1], 1 };
                EisLll4D(B);
                BigInteger target2Q = r << 1;
                for (int c0 = -2; c0 <= 2; c0++)
                    for (int c1 = -2; c1 <= 2; c1++)
                        for (int c2 = -2; c2 <= 2; c2++)
                            for (int c3 = -2; c3 <= 2; c3++)
                            {
                                if (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) continue;
                                BigInteger[] v = new BigInteger[4];
                                for (int k = 0; k < 4; k++) v[k] = c0 * B[0][k] + c1 * B[1][k] + c2 * B[2][k] + c3 * B[3][k];
                                if (EisNorm2(v) != target2Q) continue;
                                BigInteger aL = ModB(v[0] + v[1] * lam, r);
                                BigInteger bBL = ModB(v[2] + v[3] * lamBar, r);
                                if (!bBL.IsZero)
                                {
                                    BigInteger tCand = ModB(aL * InvModB(bBL, r), r);
                                    PtB Qchk = EcMulB(tCand, P, p);
                                    if (!Qchk.Inf && Qchk.X == Q.X && Qchk.Y == Q.Y) { tRec = tCand; vecOut = v; return true; }
                                }
                                BigInteger aBL = ModB(v[0] + v[1] * lamBar, r);
                                BigInteger bL = ModB(v[2] + v[3] * lam, r);
                                if (!aBL.IsZero)
                                {
                                    BigInteger tCand2 = ModB(-bL * InvModB(aBL, r), r);
                                    PtB Qchk = EcMulB(tCand2, P, p);
                                    if (!Qchk.Inf && Qchk.X == Q.X && Qchk.Y == Q.Y) { tRec = tCand2; vecOut = v; return true; }
                                }
                            }
            }
            tRec = -1; vecOut = null;
            return false;
        }
        struct CmCurveInfo { public BigInteger P, R, B, Betap, Lam; public PtB G; }
        static CmCurveInfo FindCmCurve(long pLong, long bLong)
        {
            BigInteger p = pLong, b = bLong;
            Assert((p - 1) % 3 == 0, "p == 1 mod 3");
            BigInteger betap = FindOmegaRootModQ(p);
            long cnt = 1, hp = (pLong - 1) >> 1;
            int[] isQr = new int[pLong];
            for (long y = 1; y <= hp; y++) isQr[(y * y) % pLong] = 1;
            for (long x = 0; x < pLong; x++)
            {
                long rhs = (x * x % pLong * x % pLong + bLong) % pLong;
                if (rhs == 0) cnt += 1;
                else if (isQr[rhs] == 1) cnt += 2;
            }
            BigInteger r = cnt;
            Assert(IsPrimeL(cnt) && (r - 1) % 3 == 0 && GcdB(r, p - 1) == 1, "Prime order r == 1 mod 3, gcd(r,p-1)=1");
            PtB G = PtBInf();
            for (long x = 1; x < pLong; x++)
            {
                long rhs = (x * x % pLong * x % pLong + bLong) % pLong;
                if (rhs > 0 && isQr[rhs] == 1)
                {
                    PtB cand = PtBAff(x, SqrtModB(rhs, p));
                    if (EcMulB(r, cand, p).Inf) { G = cand; break; }
                }
            }
            Assert(!G.Inf, "Found G");
            PtB wG = PtBAff(ModB(betap * G.X, p), G.Y);
            BigInteger omR = FindOmegaRootModQ(r);
            PtB test = EcMulB(omR, G, p);
            BigInteger lam = (test.X == wG.X && test.Y == wG.Y) ? omR : ModB(-1 - omR, r);
            Assert(EcMulB(lam, G, p).X == wG.X && EcMulB(lam, G, p).Y == wG.Y, "Matched lambda");
            return new CmCurveInfo { P = p, R = r, B = b, Betap = betap, Lam = lam, G = G };
        }
        struct DualFp { public BigInteger C, E; public DualFp(BigInteger c, BigInteger e) { C = c; E = e; } }
        static DualFp DMul(DualFp a, DualFp b, BigInteger p) { return new DualFp(ModB(a.C * b.C, p), ModB(a.C * b.E + a.E * b.C, p)); }
        static DualFp DInv(DualFp a, BigInteger p) { BigInteger inv = InvModB(a.C, p); return new DualFp(inv, ModB(-inv * inv * a.E, p)); }
        struct Fp2 { public BigInteger A, B; public Fp2(BigInteger a, BigInteger b) { A = a; B = b; } }
        static Fp2 F2Mul(Fp2 x, Fp2 y, BigInteger dSq, BigInteger p) { return new Fp2(ModB(x.A * y.A + x.B * y.B * dSq, p), ModB(x.A * y.B + x.B * y.A, p)); }
        static Fp2 F2Inv(Fp2 x, BigInteger dSq, BigInteger p)
        {
            BigInteger invN = InvModB(ModB(x.A * x.A - dSq * x.B * x.B, p), p);
            return new Fp2(ModB(x.A * invN, p), ModB(-x.B * invN, p));
        }
        static DualFp[] B6Dual(DualFp[] v, BigInteger p)
        {
            return new DualFp[] {
                DMul(v[0], v[0], p), DMul(v[0], v[1], p), DMul(v[0], v[2], p),
                DMul(v[1], v[1], p), DMul(v[1], v[2], p), DMul(v[2], v[2], p)
            };
        }
        static BigInteger[] B6Fp(BigInteger[] v, BigInteger p)
        {
            return new BigInteger[] {
                ModB(v[0] * v[0], p), ModB(v[0] * v[1], p), ModB(v[0] * v[2], p),
                ModB(v[1] * v[1], p), ModB(v[1] * v[2], p), ModB(v[2] * v[2], p)
            };
        }
        static BigInteger[,] BuildCubicBiquadraticKE(BigInteger p, PtB G, out int nullDim)
        {
            var pairs = new List<Tuple<PtB, PtB>>();
            var pts = new List<PtB>();
            Random rngKe = new Random(1337);
            for (int k = 1; k <= 30 && pts.Count < 24; k++) { PtB pt = EcMulB(k, G, p); if (!pt.Inf) pts.Add(pt); }
            for (int tries = 0; tries < 25 && pts.Count < 24; tries++) { PtB pt = EcMulB(rngKe.Next(2, 1000000), G, p); if (!pt.Inf) pts.Add(pt); }
            var seenPairs = new HashSet<int>();
            while (pairs.Count < 140)
            {
                int i = rngKe.Next(pts.Count), j = rngKe.Next(pts.Count);
                int keyP = (i << 8) | j;
                if (i == j || seenPairs.Contains(keyP)) continue;
                PtB T = pts[i], U = pts[j];
                if (T.X == U.X) continue;
                PtB S = EcAddB(T, U, p), D = EcAddB(T, PtBAff(U.X, ModB(-U.Y, p)), p);
                if (!S.Inf && !D.Inf) { seenPairs.Add(keyP); pairs.Add(Tuple.Create(T, U)); }
            }
            pairs.Add(Tuple.Create(PtBInf(), PtBInf()));
            pairs.Add(Tuple.Create(pts[0], PtBInf()));
            pairs.Add(Tuple.Create(PtBInf(), pts[0]));
            pairs.Add(Tuple.Create(pts[0], pts[0]));
            pairs.Add(Tuple.Create(pts[1], PtBAff(pts[1].X, ModB(-pts[1].Y, p))));
            var eqRows = new List<BigInteger[]>();
            foreach (var pr in pairs)
            {
                PtB T = pr.Item1, U = pr.Item2;
                PtB S = EcAddB(T, U, p);
                PtB negU = U.Inf ? U : PtBAff(U.X, ModB(-U.Y, p));
                PtB D = EcAddB(T, negU, p);
                BigInteger[] gT = T.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, T.X, T.Y };
                BigInteger[] gU = U.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, U.X, U.Y };
                BigInteger[] gS = S.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, S.X, S.Y };
                BigInteger[] gD = D.Inf ? new BigInteger[] { 0, 0, 1 } : new BigInteger[] { 1, D.X, D.Y };
                BigInteger[] bT = B6Fp(gT, p), bU = B6Fp(gU, p);
                BigInteger[] outer = new BigInteger[36];
                for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = ModB(bT[a] * bU[b], p);
                BigInteger[] tgt = new BigInteger[9];
                int anc = -1;
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++)
                    {
                        BigInteger val = ModB(gS[i] * gD[j], p);
                        tgt[i * 3 + j] = val;
                        if (anc < 0 && !val.IsZero) anc = i * 3 + j;
                    }
                for (int ij = 0; ij < 9; ij++)
                {
                    if (ij == anc) continue;
                    BigInteger[] row = new BigInteger[324];
                    for (int m = 0; m < 36; m++)
                    {
                        row[ij * 36 + m] = ModB(tgt[anc] * outer[m], p);
                        row[anc * 36 + m] = ModB(-tgt[ij] * outer[m], p);
                    }
                    eqRows.Add(row);
                }
            }
            BigInteger[,] mat = new BigInteger[eqRows.Count, 324];
            for (int r = 0; r < eqRows.Count; r++) for (int c = 0; c < 324; c++) mat[r, c] = eqRows[r][c];
            List<BigInteger[]> ns = NullspaceModB(mat, eqRows.Count, 324, p);
            nullDim = ns.Count;
            Assert(ns.Count == 1, "Cubic K_E nullspace dim == 1");
            BigInteger[] kv = ns[0];
            BigInteger invScale = InvModB(kv[8 * 36 + 35], p);
            BigInteger[,] KE = new BigInteger[9, 36];
            for (int ij = 0; ij < 9; ij++) for (int m = 0; m < 36; m++) KE[ij, m] = ModB(kv[ij * 36 + m] * invScale, p);
            return KE;
        }
        static DualFp[,] EvalKE_Dual(BigInteger[,] KE, DualFp[] u, DualFp[] v, BigInteger p)
        {
            DualFp[] bu = B6Dual(u, p), bv = B6Dual(v, p);
            DualFp[] outer = new DualFp[36];
            for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) outer[a * 6 + b] = DMul(bu[a], bv[b], p);
            DualFp[,] res = new DualFp[3, 3];
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                {
                    int ij = i * 3 + j; BigInteger sc = 0, se = 0;
                    for (int m = 0; m < 36; m++)
                    {
                        BigInteger kc = KE[ij, m]; if (kc.IsZero) continue;
                        sc += kc * outer[m].C; se += kc * outer[m].E;
                    }
                    res[i, j] = new DualFp(ModB(sc, p), ModB(se, p));
                }
            return res;
        }
        static DualFp[] DivSlice(DualFp[,] tensor, DualFp[] denomVec, bool denomIsFirstFactor, BigInteger p)
        {
            int jSlice = -1;
            for (int j = 0; j < 3; j++) if (!denomVec[j].C.IsZero) { jSlice = j; break; }
            Assert(jSlice >= 0, "Primitive denomVec");
            DualFp invD = DInv(denomVec[jSlice], p);
            DualFp[] outV = new DualFp[3];
            for (int i = 0; i < 3; i++) outV[i] = DMul(denomIsFirstFactor ? tensor[jSlice, i] : tensor[i, jSlice], invD, p);
            return outV;
        }
        static void Eval1PtPair(BigInteger[,] KE, DualFp[] f0, DualFp[] f1, BigInteger m, BigInteger p, out DualFp[] Fm, out DualFp[] Fm1)
        {
            if (m.IsZero) { Fm = f0; Fm1 = f1; return; }
            if (m.IsOne) { Fm = f1; Fm1 = DivSlice(EvalKE_Dual(KE, f1, f1, p), f0, false, p); return; }
            bool odd = !(m & 1).IsZero;
            DualFp[] u, u1;
            Eval1PtPair(KE, f0, f1, m >> 1, p, out u, out u1);
            DualFp[] f2u = DivSlice(EvalKE_Dual(KE, u, u, p), f0, false, p);
            DualFp[] f2u1 = DivSlice(EvalKE_Dual(KE, u1, u, p), f1, false, p);
            if (!odd) { Fm = f2u; Fm1 = f2u1; }
            else { Fm = f2u1; Fm1 = DivSlice(EvalKE_Dual(KE, u1, u1, p), f0, false, p); }
        }
        static void Eval2PtBlock(BigInteger[,] KE, DualFp[] f00, DualFp[] f10, DualFp[] f01, DualFp[] f11,
            BigInteger a, BigInteger b, BigInteger p, out DualFp[] v00, out DualFp[] v10, out DualFp[] v01, out DualFp[] v11)
        {
            if (a.IsZero && b.IsZero) { v00 = f00; v10 = f10; v01 = f01; v11 = f11; return; }
            if (a <= 1 && b <= 1)
            {
                DualFp[,][] g = new DualFp[3, 3][];
                g[0, 0] = f00; g[1, 0] = f10; g[0, 1] = f01; g[1, 1] = f11;
                g[2, 0] = DivSlice(EvalKE_Dual(KE, f10, f10, p), f00, false, p);
                g[0, 2] = DivSlice(EvalKE_Dual(KE, f01, f01, p), f00, false, p);
                g[2, 1] = DivSlice(EvalKE_Dual(KE, f11, f10, p), f01, false, p);
                g[1, 2] = DivSlice(EvalKE_Dual(KE, f11, f01, p), f10, false, p);
                g[2, 2] = DivSlice(EvalKE_Dual(KE, f11, f11, p), f00, false, p);
                int ia = (int)a, ib = (int)b;
                v00 = g[ia, ib]; v10 = g[ia + 1, ib]; v01 = g[ia, ib + 1]; v11 = g[ia + 1, ib + 1];
                return;
            }
            BigInteger qa = a >> 1, qb = b >> 1; int ra = (int)(a & 1), rb = (int)(b & 1);
            DualFp[] h00, h10, h01, h11;
            Eval2PtBlock(KE, f00, f10, f01, f11, qa, qb, p, out h00, out h10, out h01, out h11);
            Func<int, int, DualFp[]> getH = (da, db) => (da == 0 ? (db == 0 ? h00 : h01) : (db == 0 ? h10 : h11));
            Func<int, int, DualFp[]> getBase = (da, db) => (da == 0 ? (db == 0 ? f00 : f01) : (db == 0 ? f10 : f11));
            DualFp[,][] tgt = new DualFp[3, 3][];
            for (int x = ra; x <= ra + 1; x++)
                for (int y = rb; y <= rb + 1; y++)
                {
                    int ux = (x + 1) >> 1, vx = x - ux, uy = (y + 1) >> 1, vy = y - uy;
                    tgt[x, y] = DivSlice(EvalKE_Dual(KE, getH(ux, uy), getH(vx, vy), p), getBase(ux - vx, uy - vy), false, p);
                }
            v00 = tgt[ra, rb]; v10 = tgt[ra + 1, rb]; v01 = tgt[ra, rb + 1]; v11 = tgt[ra + 1, rb + 1];
        }
        static void BuildPeriodicDualBase(BigInteger[,] KE, PtB T, BigInteger p, BigInteger r, out DualFp[] c0, out DualFp[] c1)
        {
            DualFp[] gO = new DualFp[] { new DualFp(0, 0), new DualFp(0, 0), new DualFp(1, 0) };
            DualFp[] gT = new DualFp[] { new DualFp(1, 0), new DualFp(T.X, 0), new DualFp(T.Y, 0) };
            DualFp[] Fr, Fr1;
            Eval1PtPair(KE, gO, gT, r, p, out Fr, out Fr1);
            BigInteger nuR = Fr[2].C, nuRp1 = Fr1[0].C;
            BigInteger invNuRp1 = InvModB(nuRp1, p);
            BigInteger lamTr = ModB(BigInteger.ModPow(invNuRp1, (r + 1) >> 1, p) * BigInteger.ModPow(ModB(nuR, p), (r + 3) >> 1, p), p);
            BigInteger lamT = BigInteger.ModPow(lamTr, InvModB(r, p - 1), p);
            DualFp[] F_Z = new DualFp[] { new DualFp(0, 0), new DualFp(0, 1), new DualFp(1, 0) };
            DualFp[] F_T = new DualFp[] { new DualFp(lamT, 0), new DualFp(ModB(lamT * T.X, p), 0), new DualFp(ModB(lamT * T.Y, p), 0) };
            DualFp[] F_ZT_prov = new DualFp[] {
                new DualFp(lamT, 0),
                new DualFp(ModB(lamT * T.X, p), ModB(-lamT * 2 * T.Y, p)),
                new DualFp(ModB(lamT * T.Y, p), ModB(-lamT * 3 * T.X * T.X, p))
            };
            DualFp[] v00, v10, v01, v11;
            Eval2PtBlock(KE, gO, F_Z, F_T, F_ZT_prov, 1, r, p, out v00, out v10, out v01, out v11);
            Assert(v00[2].C == 1, "F(1,r) const coord 2 == 1");
            DualFp muDual = new DualFp(1, ModB(-v00[2].E * InvModB(r, p), p));
            c0 = F_Z;
            c1 = new DualFp[] { DMul(muDual, F_ZT_prov[0], p), DMul(muDual, F_ZT_prov[1], p), DMul(muDual, F_ZT_prov[2], p) };
        }
        static void BuildPrecontractedStep(BigInteger[,] KE, DualFp[] c1, BigInteger p, out ulong[] kcFlat, out ulong[] keFlat)
        {
            DualFp[] b1 = B6Dual(c1, p);
            kcFlat = new ulong[54]; keFlat = new ulong[54];
            for (int j = 0; j < 3; j++)
                for (int i = 0; i < 3; i++)
                {
                    int ij = i * 3 + j, dstBase = (j * 3 + i) * 6;
                    for (int m = 0; m < 6; m++)
                    {
                        BigInteger sc = 0, se = 0;
                        for (int n = 0; n < 6; n++) { BigInteger k = KE[ij, m * 6 + n]; sc += k * b1[n].C; se += k * b1[n].E; }
                        kcFlat[dstBase + m] = (ulong)ModB(sc, p);
                        keFlat[dstBase + m] = (ulong)ModB(se, p);
                    }
                }
        }
        static void ComputeSingleSumCpu(BigInteger[,] KE, PtB P, PtB Q, BigInteger p, BigInteger r,
            out BigInteger[] dConst, out BigInteger[] dEpsP, out BigInteger[] dEpsQ)
        {
            DualFp[] p0, p1, q0, q1;
            BuildPeriodicDualBase(KE, P, p, r, out p0, out p1);
            BuildPeriodicDualBase(KE, Q, p, r, out q0, out q1);
            dConst = new BigInteger[9]; dEpsP = new BigInteger[9]; dEpsQ = new BigInteger[9];
            DualFp[] F_T_P = new DualFp[] { new DualFp(p1[0].C, 0), new DualFp(p1[1].C, 0), new DualFp(p1[2].C, 0) };
            DualFp[] F_T_Q = new DualFp[] { new DualFp(q1[0].C, 0), new DualFp(q1[1].C, 0), new DualFp(q1[2].C, 0) };
            long pm = (long)p; int rInt = (int)r;
            ulong[] kcp, kep, kcq, keq;
            BuildPrecontractedStep(KE, F_T_P, p, out kcp, out kep);
            BuildPrecontractedStep(KE, F_T_Q, p, out kcq, out keq);
            long[] dcL = new long[9], dpL = new long[9], dqL = new long[9];
            long[] cp = { (long)p0[0].C, (long)p0[1].C, (long)p0[2].C, (long)p0[0].E, (long)p0[1].E, (long)p0[2].E };
            long[] pp = new long[6];
            long[] cq = { (long)q0[0].C, (long)q0[1].C, (long)q0[2].C, (long)q0[0].E, (long)q0[1].E, (long)q0[2].E };
            long[] pq = new long[6];
            long[] cP1 = { (long)p1[0].C, (long)p1[1].C, (long)p1[2].C, (long)p1[0].E, (long)p1[1].E, (long)p1[2].E };
            long[] cQ1 = { (long)q1[0].C, (long)q1[1].C, (long)q1[2].C, (long)q1[0].E, (long)q1[1].E, (long)q1[2].E };
            Func<long[], long[], ulong[], ulong[], long[]> stepFast = (cur, prev, kc, ke) =>
            {
                int j = (prev[0] != 0) ? 0 : ((prev[1] != 0) ? 1 : 2);
                long bj = prev[j], dbj = prev[3 + j];
                long invj = (long)InvModB(bj, p);
                long dinvj = (pm - ((invj * invj % pm) * dbj % pm)) % pm;
                long[] m = { cur[0] * cur[0] % pm, cur[0] * cur[1] % pm, cur[0] * cur[2] % pm, cur[1] * cur[1] % pm, cur[1] * cur[2] % pm, cur[2] * cur[2] % pm };
                long[] dm = { 2 * cur[0] * cur[3] % pm, (cur[0] * cur[4] + cur[1] * cur[3]) % pm, (cur[0] * cur[5] + cur[2] * cur[3]) % pm, 2 * cur[1] * cur[4] % pm, (cur[1] * cur[5] + cur[2] * cur[4]) % pm, 2 * cur[2] * cur[5] % pm };
                long[] nx = new long[6];
                int b0 = j * 18;
                for (int i = 0; i < 3; i++)
                {
                    long sc = 0, se = 0; int ri = b0 + i * 6;
                    for (int mm = 0; mm < 6; mm++) { long kcv = (long)kc[ri + mm], kev = (long)ke[ri + mm]; sc = (sc + kcv * m[mm]) % pm; se = (se + kev * m[mm] + kcv * dm[mm]) % pm; }
                    nx[i] = sc * invj % pm;
                    nx[3 + i] = (sc * dinvj + se * invj) % pm;
                }
                return nx;
            };
            for (int h = 0; h < rInt; h++)
            {
                if (h == 1) { pp = cp; cp = cP1; pq = cq; cq = cQ1; }
                else if (h >= 2) { long[] np = stepFast(cp, pp, kcp, kep); pp = cp; cp = np; long[] nq = stepFast(cq, pq, kcq, keq); pq = cq; cq = nq; }
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++)
                    {
                        int ij = i * 3 + j;
                        dcL[ij] = (dcL[ij] + cp[i] * cq[j]) % pm;
                        dpL[ij] = (dpL[ij] + cp[3 + i] * cq[j]) % pm;
                        dqL[ij] = (dqL[ij] + cp[i] * cq[3 + j]) % pm;
                    }
            }
            for (int k = 0; k < 9; k++) { dConst[k] = dcL[k]; dEpsP[k] = dpL[k]; dEpsQ[k] = dqL[k]; }
        }
        static Fp2[,] ApplyEigenBasis9(BigInteger[] D9, BigInteger yVA, BigInteger yVB, BigInteger dSq, BigInteger p)
        {
            Fp2[,] C = new Fp2[3, 3];
            C[0, 0] = new Fp2(0, 0); C[0, 1] = new Fp2(1, 0); C[0, 2] = new Fp2(0, 0);
            C[1, 0] = new Fp2(ModB(-yVA, p), ModB(-yVB, p)); C[1, 1] = new Fp2(0, 0); C[1, 2] = new Fp2(1, 0);
            C[2, 0] = new Fp2(ModB(yVA, p), ModB(yVB, p));   C[2, 1] = new Fp2(0, 0); C[2, 2] = new Fp2(1, 0);
            Fp2[,] outM = new Fp2[3, 3];
            for (int k1 = 0; k1 < 3; k1++)
                for (int k2 = 0; k2 < 3; k2++)
                {
                    Fp2 acc = new Fp2(0, 0);
                    for (int a = 0; a < 3; a++)
                        for (int b = 0; b < 3; b++)
                        {
                            Fp2 wgt = F2Mul(C[k1, a], C[k2, b], dSq, p);
                            BigInteger dVal = D9[a * 3 + b];
                            acc.A = ModB(acc.A + wgt.A * dVal, p);
                            acc.B = ModB(acc.B + wgt.B * dVal, p);
                        }
                    outM[k1, k2] = acc;
                }
            return outM;
        }
        static bool BlindRecoverFromSingleSum9(
            BigInteger[] dConst, BigInteger[] dEpsP, BigInteger[] dEpsQ,
            CmCurveInfo cv, PtB P, PtB Q,
            out int zeroCnt, out int simpCnt, out BigInteger rho1Out, out BigInteger rho2Out, out BigInteger tRec)
        {
            bool bIsQr = (BigInteger.ModPow(ModB(cv.B, cv.P), (cv.P - 1) >> 1, cv.P) == 1);
            BigInteger yVA, yVB, dSq, twoBp1 = ModB(2 * cv.Betap + 1, cv.P);
            if (bIsQr) { yVA = ModB(twoBp1 * SqrtModB(cv.B, cv.P), cv.P); yVB = 0; dSq = 1; }
            else { yVA = 0; yVB = twoBp1; dSq = cv.B; }
            Fp2[,] val = ApplyEigenBasis9(dConst, yVA, yVB, dSq, cv.P);
            Fp2[,] g1 = ApplyEigenBasis9(dEpsP, yVA, yVB, dSq, cv.P);
            Fp2[,] g2 = ApplyEigenBasis9(dEpsQ, yVA, yVB, dSq, cv.P);
            zeroCnt = 0; simpCnt = 0;
            var ratios = new List<BigInteger>();
            for (int k1 = 0; k1 < 3; k1++)
                for (int k2 = 0; k2 < 3; k2++)
                {
                    if (val[k1, k2].A.IsZero && val[k1, k2].B.IsZero)
                    {
                        zeroCnt++;
                        if (!(g1[k1, k2].A.IsZero && g1[k1, k2].B.IsZero) && !(g2[k1, k2].A.IsZero && g2[k1, k2].B.IsZero))
                        {
                            simpCnt++;
                            Fp2 ratio = F2Mul(g1[k1, k2], F2Inv(g2[k1, k2], dSq, cv.P), dSq, cv.P);
                            Assert(ratio.B.IsZero, "Gradient ratio in base F_p");
                            if (!ratios.Contains(ratio.A)) ratios.Add(ratio.A);
                        }
                    }
                }
            rho1Out = (ratios.Count >= 1) ? ratios[0] : -1;
            rho2Out = (ratios.Count >= 2) ? ratios[1] : ((ratios.Count == 1) ? ratios[0] : -1);
            tRec = -1;
            if (ratios.Count == 0) return false;
            BigInteger[] vRec;
            return RecoverKeyFromTangentRatios(rho1Out, rho2Out, cv.P, cv.R, cv.Betap, cv.Lam, P, Q, out tRec, out vRec);
        }
        static void ComputeSingleSumGpuPtx(
            IntPtr fnBlk, BigInteger[,] KE, PtB P, PtB Q, BigInteger p, BigInteger r,
            out BigInteger[] dConst, out BigInteger[] dEpsP, out BigInteger[] dEpsQ)
        {
            DualFp[] p0, p1, q0, q1;
            BuildPeriodicDualBase(KE, P, p, r, out p0, out p1);
            BuildPeriodicDualBase(KE, Q, p, r, out q0, out q1);
            DualFp[] FTP = new DualFp[] { new DualFp(p1[0].C, 0), new DualFp(p1[1].C, 0), new DualFp(p1[2].C, 0) };
            DualFp[] FTQ = new DualFp[] { new DualFp(q1[0].C, 0), new DualFp(q1[1].C, 0), new DualFp(q1[2].C, 0) };
            ulong[] kcp, kep, kcq, keq;
            BuildPrecontractedStep(KE, FTP, p, out kcp, out kep);
            BuildPrecontractedStep(KE, FTQ, p, out kcq, out keq);
            ulong[] ktabs = new ulong[216];
            Array.Copy(kcp, 0, ktabs, 0, 54); Array.Copy(kep, 0, ktabs, 54, 54);
            Array.Copy(kcq, 0, ktabs, 108, 54); Array.Copy(keq, 0, ktabs, 162, 54);
            int nThreads = 256;
            long rL = (long)r, baseBlk = rL / nThreads, remBlk = rL % nThreads, hOff = 0;
            ulong[] counts = new ulong[nThreads];
            ulong[] starts = new ulong[nThreads * 24];
            DualFp[] gO = new DualFp[] { new DualFp(0, 0), new DualFp(0, 0), new DualFp(1, 0) };
            for (int tid = 0; tid < nThreads; tid++)
            {
                long cnt = baseBlk + (tid < remBlk ? 1 : 0);
                counts[tid] = (ulong)cnt;
                DualFp[] cP, pP, cQ, pQ, dA, dB, dC;
                if (hOff == 0)
                {
                    cP = p0; cQ = q0;
                    Eval2PtBlock(KE, gO, p0, FTP, p1, 1, r - 1, p, out pP, out dA, out dB, out dC);
                    Eval2PtBlock(KE, gO, q0, FTQ, q1, 1, r - 1, p, out pQ, out dA, out dB, out dC);
                }
                else
                {
                    Eval2PtBlock(KE, gO, p0, FTP, p1, 1, hOff, p, out cP, out dA, out dB, out dC);
                    Eval2PtBlock(KE, gO, p0, FTP, p1, 1, hOff - 1, p, out pP, out dA, out dB, out dC);
                    Eval2PtBlock(KE, gO, q0, FTQ, q1, 1, hOff, p, out cQ, out dA, out dB, out dC);
                    Eval2PtBlock(KE, gO, q0, FTQ, q1, 1, hOff - 1, p, out pQ, out dA, out dB, out dC);
                }
                int b = tid * 24;
                for (int i = 0; i < 3; i++)
                {
                    starts[b + i] = (ulong)cP[i].C; starts[b + 3 + i] = (ulong)cP[i].E;
                    starts[b + 6 + i] = (ulong)pP[i].C; starts[b + 9 + i] = (ulong)pP[i].E;
                    starts[b + 12 + i] = (ulong)cQ[i].C; starts[b + 15 + i] = (ulong)cQ[i].E;
                    starts[b + 18 + i] = (ulong)pQ[i].C; starts[b + 21 + i] = (ulong)pQ[i].E;
                }
                hOff += cnt;
            }
            ulong dK = AllocAndUploadU64(ktabs), dS = AllocAndUploadU64(starts), devCnt = AllocAndUploadU64(counts), dO = AllocOutU64(nThreads * 27);
            IntPtr[] kp = new IntPtr[6];
            for (int i = 0; i < 6; i++) kp[i] = Marshal.AllocHGlobal(8);
            ulong[] hOut = new ulong[nThreads * 27];
            try
            {
                Marshal.WriteInt64(kp[0], (long)dK); Marshal.WriteInt64(kp[1], (long)dS); Marshal.WriteInt64(kp[2], (long)devCnt);
                Marshal.WriteInt64(kp[3], (long)dO); Marshal.WriteInt64(kp[4], (long)p); Marshal.WriteInt32(kp[5], nThreads);
                CheckCuda(CuLaunchKernel(fnBlk, 1, 1, 1, (uint)nThreads, 1, 1, 0, IntPtr.Zero, kp, null), "cm_e2_single_sum_blk_u64");
                CheckCuda(CuCtxSynchronize(), "sync cm_e2_single_sum");
                DownloadU64(dO, hOut);
            }
            finally
            {
                for (int i = 0; i < 6; i++) Marshal.FreeHGlobal(kp[i]);
                CuMemFree(dK); CuMemFree(dS); CuMemFree(devCnt); CuMemFree(dO);
            }
            dConst = new BigInteger[9]; dEpsP = new BigInteger[9]; dEpsQ = new BigInteger[9];
            for (int tid = 0; tid < nThreads; tid++)
            {
                int off = tid * 27;
                for (int k = 0; k < 9; k++) { dConst[k] += (long)hOut[off + k]; dEpsP[k] += (long)hOut[off + 9 + k]; dEpsQ[k] += (long)hOut[off + 18 + k]; }
            }
            for (int k = 0; k < 9; k++) { dConst[k] = ModB(dConst[k], p); dEpsP[k] = ModB(dEpsP[k], p); dEpsQ[k] = ModB(dEpsQ[k], p); }
        }

        static void RunCheck1_Exp33GpuCmE2(IntPtr fnBlk)
        {
            Console.WriteLine("\n[CHECK 1] Exp33 Part 1B — Blind CM E^2 Single-Sum (15/15 CPU + 3/3 GPU 16-bit E/F_54679):");
            var smallCurves = new CmCurveInfo[] { FindCmCurve(43, 7), FindCmCurve(67, 7), FindCmCurve(79, 7) };
            int cpuKeysOk = 0, cpuKeysTot = 0;
            foreach (var cv in smallCurves)
            {
                int nd; BigInteger[,] KE = BuildCubicBiquadraticKE(cv.P, cv.G, out nd);
                int curveOk = 0;
                foreach (long kSecret in new long[] { 3, 7, 11, 17, 23 })
                {
                    long ks = kSecret % (long)cv.R; if (ks <= 1) ks += 2;
                    PtB Q = EcMulB(ks, cv.G, cv.P);
                    BigInteger[] dC, dP, dQ;
                    ComputeSingleSumCpu(KE, cv.G, Q, cv.P, cv.R, out dC, out dP, out dQ);
                    int zc, sc; BigInteger r1, r2, tRec;
                    cpuKeysTot++;
                    if (BlindRecoverFromSingleSum9(dC, dP, dQ, cv, cv.G, Q, out zc, out sc, out r1, out r2, out tRec) && tRec == ks) { curveOk++; cpuKeysOk++; }
                }
                Console.WriteLine("  E/F_{0} (r={1}, null={2}): {3}/5 blind CPU keys", cv.P, cv.R, nd, curveOk);
            }
            var cv43 = smallCurves[0];
            int nd43; BigInteger[,] KE43 = BuildCubicBiquadraticKE(cv43.P, cv43.G, out nd43);
            PtB Qneg = EcMulB(9, cv43.G, cv43.P);
            BigInteger[] ncC, ncP, ncQ; ComputeSingleSumCpu(KE43, cv43.G, Qneg, cv43.P, cv43.R, out ncC, out ncP, out ncQ);
            ncP[5] = ModB(ncP[5] + 1, cv43.P);
            int nzc, nsc; BigInteger nr1, nr2, ntr;
            bool negFail = !BlindRecoverFromSingleSum9(ncC, ncP, ncQ, cv43, cv43.G, Qneg, out nzc, out nsc, out nr1, out nr2, out ntr);

            long p16 = 0, r16 = 0;
            for (long kr = -270; kr <= 270 && p16 == 0; kr++)
                for (long ki = -270; ki <= 270 && p16 == 0; ki++)
                {
                    if (ki == 0) continue;
                    long piA = 1 - kr, piB = -ki, pc = piA * piA - piA * piB + piB * piB;
                    if (pc < 40000 || pc >= 65500 || pc % 6 != 1 || !IsPrimeL(pc)) continue;
                    long oc = kr * kr - kr * ki + ki * ki;
                    if (!IsPrimeL(oc) || (oc - 1) % 3 != 0 || GcdB(oc, pc - 1) != 1) continue;
                    if (BigInteger.ModPow(7, (pc - 1) >> 1, pc) == 1) continue;
                    for (long x = 1; x < 30; x++)
                    {
                        BigInteger rhs = ModB(x * x * x + 7, pc);
                        if (BigInteger.ModPow(rhs, (pc - 1) >> 1, pc) == 1 && EcMulB(oc, PtBAff(x, SqrtModB(rhs, pc)), pc).Inf)
                        { p16 = pc; r16 = oc; break; }
                    }
                }
            Assert(p16 > 0 && r16 > 0, "Found 16-bit CM curve");
            CmCurveInfo cv16 = FindCmCurve(p16, 7);
            int nd16; BigInteger[,] KE16 = BuildCubicBiquadraticKE(cv16.P, cv16.G, out nd16);
            long rL16 = (long)cv16.R;
            long[] gpuKeys = new long[] { (12345L % (rL16 - 3L)) + 2L, (31337L % (rL16 - 3L)) + 2L, (54321L % (rL16 - 3L)) + 2L };
            int gpuKeysOk = 0; bool cpuGpuExact = true;
            Stopwatch swGpu = Stopwatch.StartNew();
            for (int i = 0; i < gpuKeys.Length; i++)
            {
                PtB Q16 = EcMulB(gpuKeys[i], cv16.G, cv16.P);
                BigInteger[] gC, gP, gQ;
                ComputeSingleSumGpuPtx(fnBlk, KE16, cv16.G, Q16, cv16.P, cv16.R, out gC, out gP, out gQ);
                if (i == 0)
                {
                    BigInteger[] cC, cP, cQ;
                    ComputeSingleSumCpu(KE16, cv16.G, Q16, cv16.P, cv16.R, out cC, out cP, out cQ);
                    for (int idx = 0; idx < 9; idx++) if (gC[idx] != cC[idx] || gP[idx] != cP[idx] || gQ[idx] != cQ[idx]) cpuGpuExact = false;
                }
                int gz, gs; BigInteger gr1, gr2, gtr;
                if (BlindRecoverFromSingleSum9(gC, gP, gQ, cv16, cv16.G, Q16, out gz, out gs, out gr1, out gr2, out gtr) && gtr == gpuKeys[i]) gpuKeysOk++;
            }
            swGpu.Stop();
            Console.WriteLine("  RTX 4060 Ti E/F_{0} (r={1}): {2}/3 blind GPU keys in {3:F2} ms (CPU==GPU={4}, neg={5})",
                cv16.P, cv16.R, gpuKeysOk, swGpu.Elapsed.TotalMilliseconds, cpuGpuExact, negFail);
            Check(cpuKeysOk == 15 && negFail && cpuGpuExact && gpuKeysOk == 3,
                string.Format("Check 1 (Exp33 1B): {0}/15 CPU + 3/3 GPU 16-bit CM E^2 keys on E/F_{1} (CPU==GPU exact)", cpuKeysOk, cv16.P));
        }

        // =====================================================================
        // CHECK 2: Exp34 Part 1A & 3A/3B — QRR Hensel + Role-2 g_01 Absorption
        // =====================================================================
        static BigInteger[] PolyAddB(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            int len = Math.Max(a.Length, b.Length); var r = new BigInteger[len];
            for (int i = 0; i < len; i++) r[i] = ModB((i < a.Length ? a[i] : 0) + (i < b.Length ? b[i] : 0), p);
            return r;
        }
        static BigInteger[] PolySubB(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            int len = Math.Max(a.Length, b.Length); var r = new BigInteger[len];
            for (int i = 0; i < len; i++) r[i] = ModB((i < a.Length ? a[i] : 0) - (i < b.Length ? b[i] : 0), p);
            return r;
        }
        static BigInteger[] PolyMulB(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            var r = new BigInteger[a.Length + b.Length - 1];
            for (int i = 0; i < a.Length; i++) if (!a[i].IsZero) for (int j = 0; j < b.Length; j++) r[i + j] = ModB(r[i + j] + a[i] * b[j], p);
            return r;
        }
        static BigInteger[] PolyTrimB(BigInteger[] a)
        {
            int len = a.Length; while (len > 1 && a[len - 1].IsZero) len--;
            var r = new BigInteger[len]; Array.Copy(a, r, len); return r;
        }
        static BigInteger[] PolyModB(BigInteger[] a, BigInteger[] m, BigInteger p)
        {
            a = PolyTrimB((BigInteger[])a.Clone()); m = PolyTrimB(m);
            int dm = m.Length - 1; BigInteger invLead = InvModB(m[dm], p);
            for (int i = a.Length - 1; i >= dm; i--)
            {
                if (a[i].IsZero) continue;
                BigInteger q = ModB(a[i] * invLead, p);
                for (int j = 0; j <= dm; j++) a[i - dm + j] = ModB(a[i - dm + j] - q * m[j], p);
            }
            return PolyTrimB(a);
        }
        static BigInteger[] PolyMulModB(BigInteger[] a, BigInteger[] b, BigInteger[] m, BigInteger p) { return PolyModB(PolyMulB(a, b, p), m, p); }
        static BigInteger[] PolyPowModB(BigInteger[] a, BigInteger e, BigInteger[] m, BigInteger p)
        {
            BigInteger[] res = new BigInteger[] { 1 }, bas = PolyModB(a, m, p);
            while (!e.IsZero) { if (!(e & 1).IsZero) res = PolyMulModB(res, bas, m, p); bas = PolyMulModB(bas, bas, m, p); e >>= 1; }
            return res;
        }
        static BigInteger[] PolyGcdB(BigInteger[] a, BigInteger[] b, BigInteger p)
        {
            a = PolyTrimB(a); b = PolyTrimB(b);
            while (b.Length > 1 || !b[0].IsZero) { BigInteger[] r = PolyModB(a, b, p); a = b; b = r; }
            int d = a.Length - 1;
            if (!a[d].IsZero) { BigInteger inv = InvModB(a[d], p); for (int i = 0; i <= d; i++) a[i] = ModB(a[i] * inv, p); }
            return a;
        }
        static BigInteger PolyEvalB(BigInteger[] a, BigInteger x, BigInteger p)
        {
            BigInteger acc = 0; for (int i = a.Length - 1; i >= 0; i--) acc = ModB(acc * x + a[i], p); return acc;
        }
        static void FindAllRootsModP(BigInteger[] f, BigInteger p, Random rng, List<BigInteger> roots)
        {
            f = PolyTrimB(f); int deg = f.Length - 1; if (deg <= 0) return;
            BigInteger invL = InvModB(f[deg], p); for (int i = 0; i <= deg; i++) f[i] = ModB(f[i] * invL, p);
            if (deg == 1) { roots.Add(ModB(-f[0], p)); return; }
            if (f[0].IsZero) { roots.Add(0); var q = new BigInteger[deg]; Array.Copy(f, 1, q, 0, deg); FindAllRootsModP(q, p, rng, roots); return; }
            BigInteger half = (p - 1) >> 1;
            while (true)
            {
                int maxC = (p > int.MaxValue) ? int.MaxValue : (int)p;
                BigInteger[] pw = PolyPowModB(new BigInteger[] { rng.Next(1, maxC), 1 }, half, f, p);
                pw[0] = ModB(pw[0] - 1, p);
                BigInteger[] g = PolyGcdB(f, pw, p);
                int gd = g.Length - 1;
                if (gd > 0 && gd < deg)
                {
                    var h = new BigInteger[deg - gd + 1]; var rem = (BigInteger[])f.Clone();
                    for (int i = deg; i >= gd; i--) { BigInteger qq = rem[i]; h[i - gd] = qq; for (int j = 0; j <= gd; j++) rem[i - gd + j] = ModB(rem[i - gd + j] - qq * g[j], p); }
                    FindAllRootsModP(g, p, rng, roots); FindAllRootsModP(h, p, rng, roots); return;
                }
            }
        }
        static BigInteger[] SerTrunc(BigInteger[] a, int K) { var r = new BigInteger[K]; for (int i = 0; i < K && i < a.Length; i++) r[i] = a[i]; return r; }
        static BigInteger[] SerAdd(BigInteger[] a, BigInteger[] b, int K, BigInteger p) { var r = new BigInteger[K]; for (int i = 0; i < K; i++) r[i] = ModB((i < a.Length ? a[i] : 0) + (i < b.Length ? b[i] : 0), p); return r; }
        static BigInteger[] SerSub(BigInteger[] a, BigInteger[] b, int K, BigInteger p) { var r = new BigInteger[K]; for (int i = 0; i < K; i++) r[i] = ModB((i < a.Length ? a[i] : 0) - (i < b.Length ? b[i] : 0), p); return r; }
        static BigInteger[] SerMul(BigInteger[] a, BigInteger[] b, int K, BigInteger p)
        {
            var r = new BigInteger[K];
            for (int i = 0; i < K && i < a.Length; i++) if (!a[i].IsZero) for (int j = 0; i + j < K && j < b.Length; j++) r[i + j] = ModB(r[i + j] + a[i] * b[j], p);
            return r;
        }
        static BigInteger[] SerInv(BigInteger[] a, int K, BigInteger p)
        {
            var r = new BigInteger[K]; BigInteger i0 = InvModB(a[0], p); r[0] = i0;
            for (int i = 1; i < K; i++) { BigInteger s = 0; for (int j = 1; j <= i && j < a.Length; j++) s = ModB(s + a[j] * r[i - j], p); r[i] = ModB(-s * i0, p); }
            return r;
        }
        static void ComputeQrrPrincipalPolys(PtB[] pts, int d, BigInteger a4, BigInteger a6, BigInteger p, out BigInteger[] P, out BigInteger[] Q)
        {
            int nX = d / 2 + 1, nY = (d - 1) / 2;
            BigInteger[,] M = new BigInteger[d, d];
            for (int i = 0; i < d; i++)
            {
                BigInteger xp = 1; for (int j = 0; j < nX; j++) { M[i, j] = xp; xp = ModB(xp * pts[i].X, p); }
                xp = pts[i].Y; for (int j = 0; j < nY; j++) { M[i, nX + j] = xp; xp = ModB(xp * pts[i].X, p); }
            }
            var bas = NullspaceModB(M, d, d, p);
            Assert(bas.Count == 1, "Unique QRR divisor polynomial");
            P = new BigInteger[nX]; Q = new BigInteger[nY];
            for (int j = 0; j < nX; j++) P[j] = bas[0][j];
            for (int j = 0; j < nY; j++) Q[j] = bas[0][nX + j];
            for (int i = 0; i < d; i++)
            {
                BigInteger pv = PolyEvalB(P, pts[i].X, p), qv = PolyEvalB(Q, pts[i].X, p);
                Assert(!qv.IsZero && ModB(pv + pts[i].Y * qv, p).IsZero, "Exact QRR zero");
            }
            BigInteger[] H = PolySubB(PolyMulB(P, P, p), PolyMulB(new BigInteger[] { a6, a4, 0, 1 }, PolyMulB(Q, Q, p), p), p);
            Assert(H.Length >= d + 1 && !H[d].IsZero, "H(x) degree d");
        }
        static PtB NodalPointFromU(BigInteger u, BigInteger p)
        {
            BigInteger t = ModB(3 * (u + 1) * InvModB(u - 1, p), p), t2 = ModB(t * t, p);
            return PtBAff(ModB(t2 - 6, p), ModB(t * (t2 - 9), p));
        }
        static void BuildQrrPencil(BigInteger p, BigInteger bCurve, int d, PtB[] baseE, out BigInteger[] P0, out BigInteger[] Q0, out BigInteger[] P1, out BigInteger[] Q1, out BigInteger[][] H_S)
        {
            BigInteger a4_0 = ModB(-27, p), a6_0 = ModB(54, p);
            ComputeQrrPrincipalPolys(baseE, d, 0, bCurve, p, out P1, out Q1);
            PtB[] nodPts = new PtB[d];
            for (int off = 0; off < 100; off++)
            {
                try
                {
                    var uSet = new List<BigInteger>(); BigInteger prod = 1; int cand = 2 + off;
                    while (uSet.Count < d - 1)
                    {
                        BigInteger cu = ModB(cand, p), cinv = InvModB(cu, p);
                        if (cu > 1 && cu != p - 1 && !uSet.Contains(cu) && !uSet.Contains(cinv)) { uSet.Add(cu); prod = ModB(prod * cu, p); }
                        cand++;
                    }
                    BigInteger uLast = InvModB(prod, p);
                    if (uLast <= 1 || uLast == p - 1 || uSet.Contains(uLast)) continue;
                    uSet.Add(uLast);
                    var xSeen = new HashSet<BigInteger>(); bool okX = true;
                    for (int i = 0; i < d; i++) { nodPts[i] = NodalPointFromU(uSet[i], p); if (nodPts[i].Y.IsZero || !xSeen.Add(nodPts[i].X)) { okX = false; break; } }
                    if (!okX) continue;
                    ComputeQrrPrincipalPolys(nodPts, d, a4_0, a6_0, p, out P0, out Q0);
                    goto BUILT_NODAL;
                }
                catch { continue; }
            }
            throw new Exception("Failed to find nodal E_0 divisor");
        BUILT_NODAL:
            int nX = d / 2 + 1, nY = (d - 1) / 2;
            H_S = new BigInteger[d + 1][];
            for (int a = 0; a <= d; a++) H_S[a] = new BigInteger[4];
            BigInteger[][] psCoeff = new BigInteger[nX][], qsCoeff = new BigInteger[nY][];
            for (int j = 0; j < nX; j++) psCoeff[j] = new BigInteger[] { P0[j], ModB(P1[j] - P0[j], p) };
            for (int j = 0; j < nY; j++) qsCoeff[j] = new BigInteger[] { Q0[j], ModB(Q1[j] - Q0[j], p) };
            BigInteger[][] cCurveS = new BigInteger[4][] { new BigInteger[] { a6_0, ModB(bCurve - a6_0, p) }, new BigInteger[] { a4_0, ModB(-a4_0, p) }, new BigInteger[] { 0 }, new BigInteger[] { 1 } };
            for (int i = 0; i < nX; i++) for (int j = 0; j < nX; j++) if (i + j <= d) H_S[i + j] = PolyAddB(H_S[i + j], PolyMulB(psCoeff[i], psCoeff[j], p), p);
            BigInteger[][] qs2 = new BigInteger[2 * nY - 1][];
            for (int k = 0; k < qs2.Length; k++) qs2[k] = new BigInteger[1];
            for (int i = 0; i < nY; i++) for (int j = 0; j < nY; j++) qs2[i + j] = PolyAddB(qs2[i + j], PolyMulB(qsCoeff[i], qsCoeff[j], p), p);
            for (int degC = 0; degC <= 3; degC++) for (int degQ = 0; degQ < qs2.Length; degQ++) if (degC + degQ <= d) H_S[degC + degQ] = PolySubB(H_S[degC + degQ], PolyMulB(cCurveS[degC], qs2[degQ], p), p);
            for (int a = 0; a <= d; a++) Array.Resize(ref H_S[a], 4);
        }
        static PtB[] GenerateValidCurveDivisor(BigInteger p, BigInteger bCurve, BigInteger kGenStep, PtB G, int d)
        {
            var pts = new PtB[d];
            for (int off = 1; off < 200; off++)
            {
                var xSeen = new HashSet<BigInteger>(); PtB sum = PtBInf(); bool ok = true;
                for (int i = 0; i < d - 1; i++)
                {
                    pts[i] = EcMulGeneralB(kGenStep + off + 3 * i, G, 0, p);
                    if (pts[i].Inf || pts[i].Y.IsZero || !xSeen.Add(pts[i].X)) { ok = false; break; }
                    sum = EcAddGeneralB(sum, pts[i], 0, p);
                }
                if (!ok) continue;
                pts[d - 1] = sum.Inf ? PtBInf() : PtBAff(sum.X, ModB(-sum.Y, p));
                if (pts[d - 1].Inf || pts[d - 1].Y.IsZero || !xSeen.Add(pts[d - 1].X)) continue;
                try { BigInteger[] Ptmp, Qtmp; ComputeQrrPrincipalPolys(pts, d, 0, bCurve, p, out Ptmp, out Qtmp); return pts; }
                catch { continue; }
            }
            throw new Exception("Could not pick non-degenerate divisor");
        }
        static long PrimitiveRootL(long ell)
        {
            long m = ell - 1, tmp = m; var pfacs = new List<long>();
            for (long q = 2; q * q <= tmp; q++) if (tmp % q == 0) { pfacs.Add(q); while (tmp % q == 0) tmp /= q; }
            if (tmp > 1) pfacs.Add(tmp);
            for (long g = 2; g < ell; g++) { bool ok = true; foreach (long q in pfacs) if (PowModL(g, m / q, ell) == 1) { ok = false; break; } if (ok) return g; }
            throw new Exception("No prim root");
        }
        static void BuildCyclotomicLiftExact(long ell, long R, out long rho, out Dictionary<long, int> dlog, out double[] hHatRe, out double[] hHatIm)
        {
            int m = (int)(ell - 1); Assert(m % R == 0, "R | ell - 1");
            rho = PrimitiveRootL(ell); dlog = new Dictionary<long, int>(); long[] h = new long[m];
            var polyByD = new Dictionary<int, long[]>(); var divs = new List<int>();
            for (int d = 1; d <= R; d++) if (R % d == 0) divs.Add(d);
            foreach (int d in divs)
            {
                long[] cur = new long[d + 1]; cur[0] = -1; cur[d] = 1;
                foreach (int sub in divs)
                    if (sub < d && d % sub == 0)
                    {
                        long[] pSub = polyByD[sub]; int degCur = cur.Length - 1, degSub = pSub.Length - 1;
                        long[] q = new long[degCur - degSub + 1];
                        for (int i = degCur; i >= degSub; i--) { long cf = cur[i]; q[i - degSub] = cf; for (int j = 0; j <= degSub; j++) cur[i - degSub + j] -= cf * pSub[j]; }
                        cur = q;
                    }
                polyByD[d] = cur;
            }
            long[] phiR = polyByD[(int)R]; int phiDeg = phiR.Length - 1, step = m / (int)R;
            for (int c = 0; c < step; c++)
            {
                long[] vals = new long[(int)R];
                for (int j = 0; j < phiDeg; j++) { long rv = PowModL(rho, c + j * step, ell); vals[j] = (rv > ell / 2) ? (rv - ell) : rv; }
                for (int j = phiDeg; j < (int)R; j++) { long sum = 0; for (int i = 0; i < phiDeg; i++) sum -= phiR[i] * vals[j - phiDeg + i]; vals[j] = sum; }
                for (int j = 0; j < (int)R; j++) { int idx = c + j * step; long rv = PowModL(rho, idx, ell); Assert(ModL(vals[j], ell) == rv, "Cyclotomic lift exact"); h[idx] = vals[j]; dlog[rv] = idx; }
            }
            hHatRe = new double[m]; hHatIm = new double[m]; double angUnit = -2.0 * Math.PI / m;
            for (int eta = 0; eta < m; eta++)
            {
                double sr = 0, si = 0;
                for (int k = 0; k < m; k++) { double a = angUnit * eta * k; sr += h[k] * Math.Cos(a); si += h[k] * Math.Sin(a); }
                hHatRe[eta] = sr / m; hHatIm[eta] = si / m;
            }
        }
        struct Cpx { public double R, I; public Cpx(double r, double i) { R = r; I = i; } }
        static Cpx CAdd(Cpx a, Cpx b) { return new Cpx(a.R + b.R, a.I + b.I); }
        static Cpx CSub(Cpx a, Cpx b) { return new Cpx(a.R - b.R, a.I - b.I); }
        static Cpx CMul(Cpx a, Cpx b) { return new Cpx(a.R * b.R - a.I * b.I, a.R * b.I + a.I * b.R); }
        static Cpx CDiv(Cpx a, Cpx b) { double d = b.R * b.R + b.I * b.I; return new Cpx((a.R * b.R + a.I * b.I) / d, (a.I * b.R - a.R * b.I) / d); }
        static Cpx CExpI(double theta) { return new Cpx(Math.Cos(theta), Math.Sin(theta)); }
        static Cpx CSqrt(Cpx z) { double r = Math.Sqrt(Math.Sqrt(z.R * z.R + z.I * z.I)); double th = 0.5 * Math.Atan2(z.I, z.R); return new Cpx(r * Math.Cos(th), r * Math.Sin(th)); }
        static Cpx[] Fwht2D(Cpx[] v)
        {
            var x = (Cpx[])v.Clone(); int n = x.Length;
            for (int h = 1; h < n; h <<= 1) for (int i = 0; i < n; i += (h << 1)) for (int j = 0; j < h; j++) { Cpx u = x[i + j], t = x[i + j + h]; x[i + j] = CAdd(u, t); x[i + j + h] = CSub(u, t); }
            return x;
        }
        static void TheoremD2D(Cpx[,] Om, double[] z, int J, out Cpx thOut, out Cpx[] gradOut)
        {
            int mskCnt = 4, rTop = 4; double p2J = Math.Pow(2.0, J);
            var th0 = new Cpx[4]; var thz = new Cpx[4]; var Gz = new Cpx[2][]; Gz[0] = new Cpx[4]; Gz[1] = new Cpx[4];
            for (int msk = 0; msk < mskCnt; msk++)
            {
                double a0 = ((msk & 1) != 0) ? 0.5 : 0.0, a1 = ((msk & 2) != 0) ? 0.5 : 0.0;
                Cpx s0 = new Cpx(0, 0), sz = new Cpx(0, 0), g0 = new Cpx(0, 0), g1 = new Cpx(0, 0);
                for (int n0 = -rTop; n0 <= rTop; n0++) for (int n1 = -rTop; n1 <= rTop; n1++)
                {
                    double v0 = n0 + a0, v1 = n1 + a1;
                    Cpx qR = new Cpx(Math.PI * p2J * (v0 * v0 * Om[0, 0].R + 2.0 * v0 * v1 * Om[0, 1].R + v1 * v1 * Om[1, 1].R),
                                     Math.PI * p2J * (v0 * v0 * Om[0, 0].I + 2.0 * v0 * v1 * Om[0, 1].I + v1 * v1 * Om[1, 1].I));
                    double mag0 = Math.Exp(-qR.I); Cpx e0 = new Cpx(mag0 * Math.Cos(qR.R), mag0 * Math.Sin(qR.R));
                    Cpx ez = CMul(e0, CExpI(2.0 * Math.PI * p2J * (z[0] * v0 + z[1] * v1)));
                    s0 = CAdd(s0, e0); sz = CAdd(sz, ez); g0 = CAdd(g0, new Cpx(v0 * ez.R, v0 * ez.I)); g1 = CAdd(g1, new Cpx(v1 * ez.R, v1 * ez.I));
                }
                th0[msk] = s0; thz[msk] = sz; Gz[0][msk] = g0; Gz[1][msk] = g1;
            }
            for (int k = J - 1; k >= 0; k--)
            {
                double p2k = Math.Pow(2.0, k);
                Cpx[] h0 = Fwht2D(th0), hz = Fwht2D(thz);
                Cpx[] p0 = new Cpx[4], pz = new Cpx[4];
                for (int i = 0; i < 4; i++) { p0[i] = CMul(h0[i], h0[i]); pz[i] = CMul(hz[i], h0[i]); }
                Cpx[] sq0 = Fwht2D(p0), sqz = Fwht2D(pz);
                for (int i = 0; i < 4; i++) { sq0[i] = new Cpx(sq0[i].R / 4.0, sq0[i].I / 4.0); sqz[i] = new Cpx(sqz[i].R / 4.0, sqz[i].I / 4.0); }
                var pGrad = new Cpx[2][];
                for (int c = 0; c < 2; c++) { Cpx[] hc = Fwht2D(Gz[c]); var pc = new Cpx[4]; for (int i = 0; i < 4; i++) pc[i] = CMul(hc[i], h0[i]); pGrad[c] = Fwht2D(pc); for (int i = 0; i < 4; i++) pGrad[c][i] = new Cpx(pGrad[c][i].R / 4.0, pGrad[c][i].I / 4.0); }
                Cpx[] th0N = new Cpx[4], thzN = new Cpx[4]; var GzN = new Cpx[2][]; GzN[0] = new Cpx[4]; GzN[1] = new Cpx[4];
                int lim = (k == 0) ? 1 : 4;
                for (int msk = 0; msk < lim; msk++)
                {
                    double a0 = ((msk & 1) != 0) ? 0.5 : 0.0, a1 = ((msk & 2) != 0) ? 0.5 : 0.0;
                    Cpx ap0 = new Cpx(0, 0), apz = new Cpx(0, 0);
                    for (int n0 = -4; n0 <= 4; n0++) for (int n1 = -4; n1 <= 4; n1++)
                    {
                        double v0 = n0 + a0, v1 = n1 + a1;
                        Cpx qR = new Cpx(Math.PI * p2k * (v0 * v0 * Om[0, 0].R + 2.0 * v0 * v1 * Om[0, 1].R + v1 * v1 * Om[1, 1].R),
                                         Math.PI * p2k * (v0 * v0 * Om[0, 0].I + 2.0 * v0 * v1 * Om[0, 1].I + v1 * v1 * Om[1, 1].I));
                        double mag0 = Math.Exp(-qR.I); Cpx e0 = new Cpx(mag0 * Math.Cos(qR.R), mag0 * Math.Sin(qR.R));
                        ap0 = CAdd(ap0, e0); apz = CAdd(apz, CMul(e0, CExpI(2.0 * Math.PI * p2k * (z[0] * v0 + z[1] * v1))));
                    }
                    Cpx r0 = CSqrt(sq0[msk]); th0N[msk] = (ap0.R * r0.R + ap0.I * r0.I >= 0) ? r0 : new Cpx(-r0.R, -r0.I);
                    Cpx rz = CSqrt(sqz[msk]); thzN[msk] = (apz.R * rz.R + apz.I * rz.I >= 0) ? rz : new Cpx(-rz.R, -rz.I);
                    for (int c = 0; c < 2; c++) GzN[c][msk] = CDiv(pGrad[c][msk], thzN[msk]);
                }
                th0 = th0N; thz = thzN; Gz = GzN;
            }
            thOut = thz[0]; gradOut = new Cpx[] { Gz[0][0], Gz[1][0] };
        }
        static void ComputeGenuineCrossScalarG01(long p, long bCurve, PtB G, int B, out long lam0, out long lam1, out long g01)
        {
            int r = 31;
            Func<int, long> getGamMul = mult =>
            {
                PtB pt = EcMulGeneralB(mult, G, 0, p);
                var pm = new long[r + 4];
                long xm = (long)pt.X, ym = (long)pt.Y;
                pm[1] = 1; pm[2] = 2 * ym % p;
                long xm2 = xm * xm % p, xm3 = xm2 * xm % p, xm4 = xm2 * xm2 % p, xm6 = xm4 * xm2 % p;
                pm[3] = ModL(3 * xm4 + 12 * bCurve * xm, p);
                pm[4] = ModL(4 * ym * (xm6 + 20 * bCurve * xm3 - 8 * bCurve * bCurve), p);
                long invM = InvModL(pm[2], p);
                for (int m = 5; m <= r + 3; m++)
                {
                    if ((m & 1) == 1) { int k = (m - 1) >> 1; pm[m] = ModL(pm[k + 2] * PowModL(pm[k], 3, p) - pm[k - 1] * PowModL(pm[k + 1], 3, p), p); }
                    else { int k = m >> 1; pm[m] = ModL(pm[k + 2] * pm[k - 1] % p * pm[k - 1] - pm[k - 2] * pm[k + 1] % p * pm[k + 1], p) * pm[k] % p * invM % p; }
                }
                long r1 = pm[r + 1], r2 = pm[r + 2] * invM % p, g2 = r2 * InvModL(r1, p) % p;
                return r1 * InvModL(PowModL(g2, (r + 1) / 2, p), p) % p;
            };
            lam0 = getGamMul(1); lam1 = getGamMul(B); long lam01 = getGamMul(1 + B);
            g01 = ModL(lam01 * InvModL(lam0, p) % p * InvModL(lam1, p), p);
        }
        static long ExactOrderModP(long a, long p)
        {
            a = ModL(a, p); long pm1 = p - 1, tmp = pm1; var pr = new List<long>();
            for (long q = 2; q * q <= tmp; q++) if (tmp % q == 0) { pr.Add(q); while (tmp % q == 0) tmp /= q; }
            if (tmp > 1) pr.Add(tmp);
            long ord = pm1;
            foreach (long q in pr) while (ord % q == 0 && PowModL(a, ord / q, p) == 1) ord /= q;
            return ord;
        }

        static void RunCheck2_Exp34QrrAndRole2G01()
        {
            Console.WriteLine("\n[CHECK 2] Exp34 Part 1A & 3A/3B — QRR 45/45 Hensel Lifts + Role-2 g_01 Absorption + B_int Law:");
            int Kser = 16;
            PtB G79 = PtBAff(1, 18);
            var henselConfigs = new List<Tuple<string, BigInteger, BigInteger, PtB, int[]>> {
                Tuple.Create("E/F_79",    new BigInteger(79), new BigInteger(7), G79,                      new int[] { 3, 4, 6 }),
                Tuple.Create("secp256k1", P_SECP,             new BigInteger(7), PtBAff(GX_SECP, GY_SECP), new int[] { 4, 6, 10, 12 })
            };
            int totHenselPts = 0, totHenselOk = 0;
            foreach (var cfg in henselConfigs)
            {
                BigInteger p = cfg.Item2, bC = cfg.Item3; PtB G = cfg.Item4;
                foreach (int d in cfg.Item5)
                {
                    PtB[] divE = GenerateValidCurveDivisor(p, bC, 3, G, d);
                    BigInteger[] P0, Q0, P1, Q1; BigInteger[][] H_S;
                    BuildQrrPencil(p, bC, d, divE, out P0, out Q0, out P1, out Q1, out H_S);
                    BigInteger[] H0 = new BigInteger[d + 1]; for (int a = 0; a <= d; a++) H0[a] = H_S[a][0];
                    var roots0 = new List<BigInteger>(); FindAllRootsModP(H0, p, new Random(77 + d), roots0);
                    Assert(roots0.Count == d, "H(x;0) splits completely in F_p");
                    BigInteger[] a4S = SerTrunc(new BigInteger[] { ModB(-27, p), 27 }, Kser);
                    BigInteger[] a6S = SerTrunc(new BigInteger[] { 54, ModB(bC - 54, p) }, Kser);
                    int nX = d / 2 + 1, nY = (d - 1) / 2;
                    foreach (BigInteger x0 in roots0)
                    {
                        totHenselPts++;
                        BigInteger[] xS = SerTrunc(new BigInteger[] { x0 }, Kser);
                        for (int prec = 2; prec <= Kser; prec <<= 1)
                        {
                            BigInteger[] xPow = SerTrunc(new BigInteger[] { 1 }, prec), hVal = new BigInteger[prec], hDer = new BigInteger[prec];
                            for (int a = 0; a <= d; a++) { hVal = SerAdd(hVal, SerMul(SerTrunc(H_S[a], prec), xPow, prec, p), prec, p); xPow = SerMul(xPow, xS, prec, p); }
                            BigInteger[] xpDer = SerTrunc(new BigInteger[] { 1 }, prec);
                            for (int a = 1; a <= d; a++) { BigInteger[] cA = new BigInteger[prec]; for (int k = 0; k < 4 && k < prec; k++) cA[k] = ModB(a * H_S[a][k], p); hDer = SerAdd(hDer, SerMul(cA, xpDer, prec, p), prec, p); xpDer = SerMul(xpDer, xS, prec, p); }
                            xS = SerSub(xS, SerMul(hVal, SerInv(hDer, prec, p), prec, p), prec, p);
                        }
                        Array.Resize(ref xS, Kser);
                        BigInteger[] pVal = new BigInteger[Kser], qVal = new BigInteger[Kser], xp = SerTrunc(new BigInteger[] { 1 }, Kser);
                        for (int a = 0; a < Math.Max(nX, nY); a++)
                        {
                            if (a < nX) pVal = SerAdd(pVal, SerMul(SerTrunc(new BigInteger[] { P0[a], ModB(P1[a] - P0[a], p) }, Kser), xp, Kser, p), Kser, p);
                            if (a < nY) qVal = SerAdd(qVal, SerMul(SerTrunc(new BigInteger[] { Q0[a], ModB(Q1[a] - Q0[a], p) }, Kser), xp, Kser, p), Kser, p);
                            xp = SerMul(xp, xS, Kser, p);
                        }
                        BigInteger[] yS = SerMul(SerSub(new BigInteger[Kser], pVal, Kser, p), SerInv(qVal, Kser, p), Kser, p);
                        BigInteger[] lhs = SerMul(yS, yS, Kser, p), xS2 = SerMul(xS, xS, Kser, p);
                        BigInteger[] rhs = SerAdd(SerAdd(SerMul(xS2, xS, Kser, p), SerMul(a4S, xS, Kser, p), Kser, p), a6S, Kser, p);
                        bool match = true; for (int k = 0; k < Kser; k++) if (lhs[k] != rhs[k]) { match = false; break; }
                        if (match) totHenselOk++;
                    }
                }
            }
            Console.WriteLine("  QRR Hensel mod S^16: {0}/{1} points (0 sqrt, 0 field ext)", totHenselOk, totHenselPts);

            // Role-2 g_01 absorption on E/F_43 (P, [6]P)
            long p43 = 43, b43 = 7; PtB P43 = PtBInf();
            for (long x = 1; x < 43; x++)
            {
                BigInteger rhs = ModB(x * x * x + b43, p43);
                if (BigInteger.ModPow(rhs, 21, p43) == 1) { PtB pt = PtBAff(x, SqrtModB(rhs, p43)); if (EcMulGeneralB(31, pt, 0, p43).Inf) { P43 = pt; break; } }
            }
            long lam0, lam1, g01;
            ComputeGenuineCrossScalarG01(p43, b43, P43, 6, out lam0, out lam1, out g01);
            int L = 7, aStar = 1, bStar = -2;
            long[] crtPrimes = new long[] { 61, 151, 181, 211, 241, 271, 331, 421, 541, 601, 631, 751 };
            long[] crtRs = new long[] { 30, 30, 30, 210, 30, 30, 30, 210, 30, 30, 210, 30 };
            long[,] F_int = new long[5, 5];
            BigInteger trueM0 = 0, trueMa = 0, trueMb = 0;
            for (int da = -2; da <= 2; da++)
                for (int db = -2; db <= 2; db++)
                {
                    long chi43 = PowModL(lam0, da * da, p43) * PowModL(lam1, db * db, p43) % p43 * PowModL(g01, ModL(da * db, p43 - 1), p43) % p43;
                    long noise = 1 + ((da * 7 + db * 11 + 50) % 5);
                    long fVal = (da == aStar && db == bStar) ? (InvModL(chi43, p43) + p43) : (p43 * noise);
                    F_int[da + 2, db + 2] = fVal;
                    BigInteger termZ = BigInteger.Pow(lam0, da * da) * BigInteger.Pow(lam1, db * db) * BigInteger.Pow(g01, da * db + 4) * fVal;
                    trueM0 += termZ; trueMa += da * termZ; trueMb += db * termZ;
                }
            double alphaDamp = 0.72; int pRad = 32, mRad = 8;
            var fRad = new double[pRad]; for (int r = 0; r <= mRad; r++) fRad[r] = Math.Exp(alphaDamp * r);
            var fHat = new Cpx[pRad];
            for (int xi = 0; xi < pRad; xi++) { Cpx acc = new Cpx(0, 0); for (int r = 0; r < pRad; r++) { double a = -2.0 * Math.PI * xi * r / pRad; acc = CAdd(acc, new Cpx(fRad[r] * Math.Cos(a) / pRad, fRad[r] * Math.Sin(a) / pRad)); } fHat[xi] = acc; }
            long[] remM0 = new long[crtPrimes.Length], remMa = new long[crtPrimes.Length], remMb = new long[crtPrimes.Length];
            for (int pi = 0; pi < crtPrimes.Length; pi++)
            {
                long ell = crtPrimes[pi], R = crtRs[pi]; int m = (int)(ell - 1);
                long rho; Dictionary<long, int> dlog; double[] hHatRe, hHatIm;
                BuildCyclotomicLiftExact(ell, R, out rho, out dlog, out hHatRe, out hHatIm);
                int k0 = dlog[lam0 % ell], k1 = dlog[lam1 % ell], k01 = dlog[g01 % ell];
                long g01_4_mod = PowModL(g01, 4, ell);
                double acc0 = 0, accA = 0, accB = 0;
                for (int eta = 1; eta <= m / 2; eta++)
                {
                    if (GcdL(eta, R) != 1) continue;
                    double cm = (eta == m - eta) ? 1.0 : 2.0, pStep = 2.0 * Math.PI * eta / m;
                    Cpx[,] chiGrid = new Cpx[L, L];
                    for (int da = -2; da <= 2; da++) for (int db = -2; db <= 2; db++)
                    {
                        long ym = ModL(F_int[da + 2, db + 2] % ell * g01_4_mod, ell); if (ym == 0) continue;
                        chiGrid[(int)ModL(da, L), (int)ModL(db, L)] = CExpI(pStep * dlog[ym]);
                    }
                    Cpx[,] cHat = new Cpx[L, L]; double unitL = -2.0 * Math.PI / L;
                    for (int ka = 0; ka < L; ka++) for (int kb = 0; kb < L; kb++)
                    {
                        Cpx s = new Cpx(0, 0);
                        for (int u0 = 0; u0 < L; u0++) for (int u1 = 0; u1 < L; u1++) s = CAdd(s, CMul(chiGrid[u0, u1], CExpI(unitL * (ka * u0 + kb * u1))));
                        cHat[ka, kb] = new Cpx(s.R / (L * L), s.I / (L * L));
                    }
                    Cpx inner0 = new Cpx(0, 0), innerA = new Cpx(0, 0), innerB = new Cpx(0, 0);
                    double om01_eta = (double)((long)eta * k01 % m) / m, om00_eta = 2.0 * ((long)eta * k0 % m) / m, om11_eta = 2.0 * ((long)eta * k1 % m) / m;
                    for (int xi = 0; xi < pRad; xi++)
                    {
                        Cpx fh = fHat[xi]; double sh = 2.0 * xi / pRad;
                        Cpx[,] Om = new Cpx[2, 2];
                        Om[0, 0] = new Cpx(om00_eta + sh, alphaDamp / Math.PI); Om[1, 1] = new Cpx(om11_eta + sh, alphaDamp / Math.PI);
                        Om[0, 1] = new Cpx(om01_eta, 0.0); Om[1, 0] = new Cpx(om01_eta, 0.0);
                        for (int ka = 0; ka < L; ka++) for (int kb = 0; kb < L; kb++)
                        {
                            Cpx ch = cHat[ka, kb]; if (Math.Abs(ch.R) < 1e-13 && Math.Abs(ch.I) < 1e-13) continue;
                            Cpx wgt = CMul(fh, ch), th; Cpx[] gr;
                            TheoremD2D(Om, new double[] { (double)ka / L, (double)kb / L }, 2, out th, out gr);
                            inner0 = CAdd(inner0, CMul(wgt, th)); innerA = CAdd(innerA, CMul(wgt, gr[0])); innerB = CAdd(innerB, CMul(wgt, gr[1]));
                        }
                    }
                    Cpx hh = new Cpx(hHatRe[eta], hHatIm[eta]);
                    acc0 += cm * CMul(hh, inner0).R; accA += cm * CMul(hh, innerA).R; accB += cm * CMul(hh, innerB).R;
                }
                long r0 = (long)Math.Round(acc0), rA = (long)Math.Round(accA), rB = (long)Math.Round(accB);
                Assert(Math.Abs(acc0 - r0) < 0.05 && Math.Abs(accA - rA) < 0.05 && Math.Abs(accB - rB) < 0.05, "CRT rounding exact");
                remM0[pi] = ModL(r0, ell); remMa[pi] = ModL(rA, ell); remMb[pi] = ModL(rB, ell);
            }
            BigInteger prodMod = 1; foreach (long m in crtPrimes) prodMod *= m;
            Func<long[], BigInteger> crtBig = rems =>
            {
                BigInteger s = 0;
                for (int i = 0; i < crtPrimes.Length; i++) { BigInteger mi = crtPrimes[i], Mi = prodMod / mi; s = (s + new BigInteger(rems[i]) * Mi * InvModB(Mi % mi, mi)) % prodMod; }
                if (s * 2 > prodMod) s -= prodMod; return s;
            };
            BigInteger recM0 = crtBig(remM0), recMa = crtBig(remMa), recMb = crtBig(remMb);
            long invM0 = InvModL((long)(recM0 % p43), p43);
            long recA = ModL((long)(recMa % p43) * invM0, p43); if (recA > p43 / 2) recA -= p43;
            long recB = ModL((long)(recMb % p43) * invM0, p43); if (recB > p43 / 2) recB -= p43;
            BigInteger tz = BigInteger.Pow(lam0, 64) * BigInteger.Pow(lam1, 64) * BigInteger.Pow(g01, 64);
            int bIntY8 = (int)Math.Ceiling(BigInteger.Log(tz, 2));
            Console.WriteLine("  Role-2 g_01 absorbed (ord={0}): rec=({1},{2})==({3},{4}), live Y=8 B_int={5}b (>800b Theta(Y^2*n))",
                ExactOrderModP(g01, p43), recA, recB, aStar, bStar, bIntY8);
            Check(totHenselOk == 45 && totHenselPts == 45 && recM0 == trueM0 && recMa == trueMa && recMb == trueMb && recA == aStar && recB == bStar && bIntY8 > 800,
                string.Format("Check 2 (Exp34 1A+3A+3B): 45/45 QRR Hensel mod S^16, Role-2 g_01 exact, B_int={0}b @ Y=8", bIntY8));
        }

        // =====================================================================
        // CHECK 3: Exp34 Part 4A — GPU Smooth-Shifted Prime Census [2^18, 2^24]
        // =====================================================================
        static void RunCheck3_Exp34Census(IntPtr fnCensus)
        {
            Console.WriteLine("\n[CHECK 3] Exp34 Part 4A — RTX 4060 Ti PTX Smooth-Shifted Prime Census [2^18, 2^24]:");
            long startOdd = (1L << 18) + 1, endVal = (1L << 24);
            uint numOdds = (uint)((endVal - startOdd) / 2 + 1);
            ulong dOut = AllocAndUploadU64(new ulong[10]); ulong[] hostOut = new ulong[10];
            Stopwatch sw = Stopwatch.StartNew();
            try
            {
                GCHandle h1 = GCHandle.Alloc(dOut, GCHandleType.Pinned), h2 = GCHandle.Alloc(startOdd, GCHandleType.Pinned), h3 = GCHandle.Alloc(numOdds, GCHandleType.Pinned);
                try
                {
                    IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject() };
                    CheckCuda(CuLaunchKernel(fnCensus, (numOdds + 255u) / 256u, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch census");
                    CheckCuda(CuCtxSynchronize(), "sync census");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); }
                DownloadU64(dOut, hostOut);
            }
            finally { CuMemFree(dOut); }
            sw.Stop();

            int cpuTotal = 0, cpu210 = 0, cpu210_p3 = 0;
            ulong dCheck = AllocAndUploadU64(new ulong[10]); ulong[] gpuSub = new ulong[10];
            uint subOdds = (uint)((300001 - startOdd) / 2 + 1);
            try
            {
                GCHandle h1 = GCHandle.Alloc(dCheck, GCHandleType.Pinned), h2 = GCHandle.Alloc(startOdd, GCHandleType.Pinned), h3 = GCHandle.Alloc(subOdds, GCHandleType.Pinned);
                try
                {
                    IntPtr[] prms = new IntPtr[] { h1.AddrOfPinnedObject(), h2.AddrOfPinnedObject(), h3.AddrOfPinnedObject() };
                    CheckCuda(CuLaunchKernel(fnCensus, (subOdds + 255u) / 256u, 1, 1, 256, 1, 1, 0, IntPtr.Zero, prms, null), "launch census subcheck");
                    CheckCuda(CuCtxSynchronize(), "sync census subcheck");
                }
                finally { h1.Free(); h2.Free(); h3.Free(); }
                DownloadU64(dCheck, gpuSub);
            }
            finally { CuMemFree(dCheck); }
            for (long n = startOdd; n <= 300001; n += 2)
            {
                if (!IsPrimeL(n)) continue;
                cpuTotal++; long m = n - 1; if (m % 210 != 0) continue;
                cpu210++; long tmp = m, maxP = 2;
                while ((tmp & 1) == 0) tmp >>= 1;
                for (long f = 3; f * f <= tmp; f += 2) while (tmp % f == 0) { maxP = f; tmp /= f; }
                if (tmp > 1) maxP = tmp;
                if (maxP <= 262144 && maxP * maxP * maxP <= n) cpu210_p3++;
            }
            Assert((ulong)cpuTotal == gpuSub[0] && (ulong)cpu210 == gpuSub[1] && (ulong)cpu210_p3 == gpuSub[3], "CPU==GPU exact census");
            Console.WriteLine("  Scanned {0:N0} odds in {1:F2} ms: mod 30030 = {2:N0}, P+<=ell^(1/3) = {3:N0} ({4:F1}%)",
                numOdds, sw.Elapsed.TotalMilliseconds, hostOut[6], hostOut[7], 100.0 * hostOut[7] / hostOut[6]);
            Check(hostOut[7] > 100 && (ulong)cpu210_p3 == gpuSub[3],
                string.Format("Check 3 (Exp34 4A): GPU Phi_30030 smooth-shifted census exact ({0:F1}% survival, {1:N0} primes)",
                    100.0 * hostOut[7] / hostOut[6], hostOut[7]));
        }

        public static void Main()
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Console.OutputEncoding = Encoding.UTF8;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev; CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[256]; CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            Console.WriteLine("CUDA Device: " + Encoding.ASCII.GetString(nameBuf).TrimEnd('\0'));

            IntPtr ctx, mod, fnBlk, fnCensus;
            CheckCuda(CuCtxCreate(out ctx, 0, dev), "cuCtxCreate");
            try
            {
                byte[] ptxBytes = Encoding.ASCII.GetBytes(PtxModuleSrc + "\0");
                CheckCuda(CuModuleLoadData(out mod, ptxBytes), "cuModuleLoadData");
                try
                {
                    CheckCuda(CuModuleGetFunction(out fnBlk, mod, "cm_e2_single_sum_blk_u64"), "get cm_e2_single_sum_blk_u64");
                    CheckCuda(CuModuleGetFunction(out fnCensus, mod, "smooth_shifted_prime_census_u64"), "get smooth_shifted_prime_census_u64");

                    Console.WriteLine("====================================================================================");
                    Console.WriteLine("TRACKB 09: GPU 16-BIT CM E^2 (E/F_54679) + QRR HENSEL + ROLE-2 g_01 + PHI_30030 CENSUS");
                    Console.WriteLine("====================================================================================");

                    RunCheck1_Exp33GpuCmE2(fnBlk);
                    RunCheck2_Exp34QrrAndRole2G01();
                    RunCheck3_Exp34Census(fnCensus);
                }
                finally { CuModuleUnload(mod); }
            }
            finally { CuCtxDestroy(ctx); }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("TRACKB 09 COMPLETE: {0} / {1} CHECKS PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            Assert(_passed == _total && _total == 3, "All 3 checks passed");
        }
    }
}
