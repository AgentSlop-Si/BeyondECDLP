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
    /// Exp25 GPU PTX Verification (NVIDIA GeForce RTX 4060 Ti via nvcuda.dll Driver API):
    ///   Test 1: Theorem D Complex f64 XOR-Convolution &amp; Gradient Product at s = 18, 20, 22 (N up to 2^22 = 4,194,304)
    ///   Test 2: Theorem D Exact 64-bit RNS-Mod-P FWHT XOR-Convolution at P_rns = 1073741789, s = 18, 20, 22
    ///   Test 3: Massive Exhaustive Wu (2612.03842v1) Rank-4 1D E_S Stage-1 Probe Grids &amp; Blind 2-Prime CRT Key Recovery
    ///           - (3a) E/F_1693 (ell=19, r=13): all 28,561 probes GPU vs CPU (0 mismatches)
    ///           - (3b) Large-prime CM y^2=x^3+7 (ell=61, r1=13, r2=31): all 923,521 probes on GPU + 5/5 blind CRT keys + neg control
    /// </summary>
    public class Exp25_GpuPtxVerify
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

        // =====================================================================
        // CUDA Driver API P/Invoke (nvcuda.dll)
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

        // =====================================================================
        // Raw PTX 7.8 / sm_89 Kernels (ADA Lovelace RTX 4060 Ti)
        // =====================================================================
        const string PtxModuleSrc = @"
.version 7.8
.target sm_89
.address_size 64

.visible .entry fwht_stage_c128(
    .param .u64 param_re,
    .param .u64 param_im,
    .param .u32 param_h,
    .param .u32 param_pairs
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<10>;
    .reg .u64 %rd<10>;
    .reg .f64 %fd<10>;

    ld.param.u64 %rd1, [param_re];
    ld.param.u64 %rd2, [param_im];
    ld.param.u32 %r1, [param_h];
    ld.param.u32 %r2, [param_pairs];

    mov.u32 %r3, %ctaid.x;
    mov.u32 %r4, %ntid.x;
    mov.u32 %r5, %tid.x;
    mad.lo.u32 %r6, %r3, %r4, %r5;
    setp.ge.u32 %p1, %r6, %r2;
    @%p1 bra DONE;

    sub.u32 %r7, %r1, 1;
    and.b32 %r8, %r6, %r7;
    xor.b32 %r9, %r6, %r8;
    shl.b32 %r9, %r9, 1;
    add.u32 %r9, %r9, %r8;

    cvt.u64.u32 %rd3, %r9;
    shl.b64 %rd3, %rd3, 3;
    cvt.u64.u32 %rd4, %r1;
    shl.b64 %rd4, %rd4, 3;

    add.u64 %rd5, %rd1, %rd3;
    add.u64 %rd6, %rd5, %rd4;
    ld.global.f64 %fd1, [%rd5];
    ld.global.f64 %fd2, [%rd6];
    add.f64 %fd3, %fd1, %fd2;
    sub.f64 %fd4, %fd1, %fd2;
    st.global.f64 [%rd5], %fd3;
    st.global.f64 [%rd6], %fd4;

    add.u64 %rd7, %rd2, %rd3;
    add.u64 %rd8, %rd7, %rd4;
    ld.global.f64 %fd5, [%rd7];
    ld.global.f64 %fd6, [%rd8];
    add.f64 %fd7, %fd5, %fd6;
    sub.f64 %fd8, %fd5, %fd6;
    st.global.f64 [%rd7], %fd7;
    st.global.f64 [%rd8], %fd8;
DONE:
    ret;
}

.visible .entry c128_mul_scale(
    .param .u64 param_aRe,
    .param .u64 param_aIm,
    .param .u64 param_bRe,
    .param .u64 param_bIm,
    .param .u64 param_outRe,
    .param .u64 param_outIm,
    .param .f64 param_invN,
    .param .u32 param_n
)
{
    .reg .pred %p<2>;
    .reg .u32 %r<8>;
    .reg .u64 %rd<10>;
    .reg .f64 %fd<12>;

    ld.param.u32 %r1, [param_n];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    cvt.u64.u32 %rd1, %r5;
    shl.b64 %rd1, %rd1, 3;

    ld.param.u64 %rd2, [param_aRe];
    ld.param.u64 %rd3, [param_aIm];
    ld.param.u64 %rd4, [param_bRe];
    ld.param.u64 %rd5, [param_bIm];
    ld.param.u64 %rd6, [param_outRe];
    ld.param.u64 %rd7, [param_outIm];
    ld.param.f64 %fd0, [param_invN];

    add.u64 %rd2, %rd2, %rd1;
    add.u64 %rd3, %rd3, %rd1;
    add.u64 %rd4, %rd4, %rd1;
    add.u64 %rd5, %rd5, %rd1;
    add.u64 %rd6, %rd6, %rd1;
    add.u64 %rd7, %rd7, %rd1;

    ld.global.f64 %fd1, [%rd2];
    ld.global.f64 %fd2, [%rd3];
    ld.global.f64 %fd3, [%rd4];
    ld.global.f64 %fd4, [%rd5];

    mul.f64 %fd5, %fd1, %fd3;
    mul.f64 %fd6, %fd2, %fd4;
    sub.f64 %fd7, %fd5, %fd6;
    mul.f64 %fd7, %fd7, %fd0;

    mul.f64 %fd8, %fd1, %fd4;
    mul.f64 %fd9, %fd2, %fd3;
    add.f64 %fd10, %fd8, %fd9;
    mul.f64 %fd10, %fd10, %fd0;

    st.global.f64 [%rd6], %fd7;
    st.global.f64 [%rd7], %fd10;
DONE:
    ret;
}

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
    @%p1 bra DONE;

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
DONE:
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
    @%p1 bra DONE;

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
DONE:
    ret;
}

.visible .entry wu_eval1d_grid_u64(
    .param .u64 param_ptrs,
    .param .u64 param_outSv,
    .param .u64 param_p,
    .param .u64 param_c0Sq,
    .param .u32 param_ell,
    .param .u32 param_r,
    .param .u32 param_zLen,
    .param .u32 param_total
)
{
    .reg .pred %p<12>;
    .reg .u32 %r<32>;
    .reg .s32 %s<14>;
    .reg .u64 %rd<56>;

    ld.param.u32 %r1, [param_total];
    mov.u32 %r2, %ctaid.x;
    mov.u32 %r3, %ntid.x;
    mov.u32 %r4, %tid.x;
    mad.lo.u32 %r5, %r2, %r3, %r4;
    setp.ge.u32 %p1, %r5, %r1;
    @%p1 bra DONE;

    ld.param.u64 %rd0, [param_ptrs];
    ld.param.u64 %rd1, [param_outSv];
    ld.param.u64 %rd2, [param_p];
    ld.param.u64 %rd3, [param_c0Sq];
    ld.param.u32 %r6, [param_ell];
    ld.param.u32 %r7, [param_r];
    ld.param.u32 %r8, [param_zLen];

    // Decode tid -> (rr0, rr1, rr2, rr3) in base r
    rem.u32 %r10, %r5, %r7;
    div.u32 %r11, %r5, %r7;
    rem.u32 %r12, %r11, %r7;
    div.u32 %r11, %r11, %r7;
    rem.u32 %r13, %r11, %r7;
    div.u32 %r14, %r11, %r7;

    // Parity lift: z_i = ((rr_i & 1) == 0) ? rr_i : rr_i + r
    and.b32 %r15, %r10, 1; setp.ne.u32 %p2, %r15, 0; add.u32 %r16, %r10, %r7; selp.u32 %r10, %r16, %r10, %p2;
    and.b32 %r15, %r12, 1; setp.ne.u32 %p3, %r15, 0; add.u32 %r16, %r12, %r7; selp.u32 %r12, %r16, %r12, %p3;
    and.b32 %r15, %r13, 1; setp.ne.u32 %p4, %r15, 0; add.u32 %r16, %r13, %r7; selp.u32 %r13, %r16, %r13, %p4;
    and.b32 %r15, %r14, 1; setp.ne.u32 %p5, %r15, 0; add.u32 %r16, %r14, %r7; selp.u32 %r14, %r16, %r14, %p5;

    // Signed indices: i1=(z0+z2)/2+r, i2=(z2-z0)/2+r, i3=(z1+z3)/2+r, i4=(z3-z1)/2+r
    add.s32 %s1, %r10, %r13; shr.s32 %s1, %s1, 1; add.s32 %s1, %s1, %r7;
    sub.s32 %s2, %r13, %r10; shr.s32 %s2, %s2, 1; add.s32 %s2, %s2, %r7;
    add.s32 %s3, %r12, %r14; shr.s32 %s3, %s3, 1; add.s32 %s3, %s3, %r7;
    sub.s32 %s4, %r14, %r12; shr.s32 %s4, %s4, 1; add.s32 %s4, %s4, %r7;

    // Load pointer slots from ptrs[0..15]
    ld.global.u64 %rd10, [%rd0+0];   // fjBase
    ld.global.u64 %rd11, [%rd0+8];   // wAsq
    ld.global.u64 %rd12, [%rd0+16];  // pA
    ld.global.u64 %rd13, [%rd0+24];  // wBnsq
    ld.global.u64 %rd14, [%rd0+32];  // pBn
    ld.global.u64 %rd15, [%rd0+40];  // wBpsq
    ld.global.u64 %rd16, [%rd0+48];  // pBp
    ld.global.u64 %rd17, [%rd0+56];  // jT0
    ld.global.u64 %rd18, [%rd0+64];  // jT1
    ld.global.u64 %rd19, [%rd0+72];  // jT2
    ld.global.u64 %rd20, [%rd0+80];  // jT3
    ld.global.u64 %rd21, [%rd0+88];  // kT0
    ld.global.u64 %rd22, [%rd0+96];  // kT1
    ld.global.u64 %rd23, [%rd0+104]; // kT2
    ld.global.u64 %rd24, [%rd0+112]; // kT3
    ld.global.u64 %rd25, [%rd0+120]; // czT

    // Compute bJ, bK, cz via 1D z-tables
    cvt.u64.u32 %rd4, %r10; shl.b64 %rd4, %rd4, 3;
    cvt.u64.u32 %rd5, %r12; shl.b64 %rd5, %rd5, 3;
    cvt.u64.u32 %rd6, %r13; shl.b64 %rd6, %rd6, 3;
    cvt.u64.u32 %rd7, %r14; shl.b64 %rd7, %rd7, 3;

    add.u64 %rd8, %rd17, %rd4; ld.global.u64 %rd26, [%rd8];
    add.u64 %rd8, %rd18, %rd5; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2;
    add.u64 %rd8, %rd19, %rd6; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2;
    add.u64 %rd8, %rd20, %rd7; ld.global.u64 %rd27, [%rd8];
    mul.lo.u64 %rd26, %rd26, %rd27; rem.u64 %rd26, %rd26, %rd2; // rd26 = bJ

    add.u64 %rd8, %rd21, %rd4; ld.global.u64 %rd27, [%rd8];
    add.u64 %rd8, %rd22, %rd5; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2;
    add.u64 %rd8, %rd23, %rd6; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2;
    add.u64 %rd8, %rd24, %rd7; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd27, %rd27, %rd28; rem.u64 %rd27, %rd27, %rd2; // rd27 = bK

    add.u64 %rd8, %rd25, %rd6; ld.global.u64 %rd28, [%rd8];
    mul.lo.u64 %rd28, %rd3, %rd28; rem.u64 %rd28, %rd28, %rd2;
    add.u64 %rd8, %rd25, %rd7; ld.global.u64 %rd29, [%rd8];
    mul.lo.u64 %rd28, %rd28, %rd29; rem.u64 %rd28, %rd28, %rd2; // rd28 = cz

    // Accumulators U0..U3 = rd30..rd33, V0..V3 = rd34..rd37, pJ = rd38, pK = rd39
    mov.u64 %rd30, 0; mov.u64 %rd31, 0; mov.u64 %rd32, 0; mov.u64 %rd33, 0;
    mov.u64 %rd34, 0; mov.u64 %rd35, 0; mov.u64 %rd36, 0; mov.u64 %rd37, 0;
    mov.u64 %rd38, 1; mov.u64 %rd39, 1;

    cvt.u64.u32 %rd40, %r8; shl.b64 %rd40, %rd40, 3; // strideBytes = zLen * 8
    cvt.u64.s32 %rd41, %s1; shl.b64 %rd41, %rd41, 3; // off1
    cvt.u64.s32 %rd42, %s2; shl.b64 %rd42, %rd42, 3; // off2
    cvt.u64.s32 %rd43, %s3; shl.b64 %rd43, %rd43, 3; // off3
    cvt.u64.s32 %rd44, %s4; shl.b64 %rd44, %rd44, 3; // off4

    mov.u32 %r20, 0;
LOOP_J:
    setp.ge.u32 %p6, %r20, %r6;
    @%p6 bra END_LOOP;

    // Load fjBase[j0]
    cvt.u64.u32 %rd45, %r20; shl.b64 %rd45, %rd45, 3;
    add.u64 %rd8, %rd10, %rd45;
    ld.global.u64 %rd46, [%rd8];
    mul.lo.u64 %rd47, %rd46, %rd38; rem.u64 %rd47, %rd47, %rd2; // fj
    mul.lo.u64 %rd48, %rd46, %rd39; rem.u64 %rd48, %rd48, %rd2; // gk
    mul.lo.u64 %rd38, %rd38, %rd26; rem.u64 %rd38, %rd38, %rd2; // pJ *= bJ
    mul.lo.u64 %rd39, %rd39, %rd27; rem.u64 %rd39, %rd39, %rd2; // pK *= bK

    // Base row offset = j0 * strideBytes
    cvt.u64.u32 %rd45, %r20;
    mul.lo.u64 %rd45, %rd45, %rd40;

    // wA2, phA at (j0, i1), wBt2, phBt at (j0, i4)
    add.u64 %rd8, %rd45, %rd41;
    add.u64 %rd9, %rd11, %rd8; ld.global.u64 %rd49, [%rd9]; // wA2
    add.u64 %rd9, %rd12, %rd8; ld.global.u64 %rd50, [%rd9]; // phA
    add.u64 %rd8, %rd45, %rd44;
    add.u64 %rd9, %rd13, %rd8; ld.global.u64 %rd51, [%rd9]; // wBt2
    add.u64 %rd9, %rd14, %rd8; ld.global.u64 %rd52, [%rd9]; // phBt

    mul.lo.u64 %rd53, %rd49, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd30, %rd30, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd31, %rd31, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd32, %rd32, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd47; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd33, %rd33, %rd53;

    // wB2, phB at (j0, i2), wAt2, phAt at (j0, i3)
    add.u64 %rd8, %rd45, %rd42;
    add.u64 %rd9, %rd15, %rd8; ld.global.u64 %rd49, [%rd9]; // wB2
    add.u64 %rd9, %rd16, %rd8; ld.global.u64 %rd50, [%rd9]; // phB
    add.u64 %rd8, %rd45, %rd43;
    add.u64 %rd9, %rd11, %rd8; ld.global.u64 %rd51, [%rd9]; // wAt2
    add.u64 %rd9, %rd12, %rd8; ld.global.u64 %rd52, [%rd9]; // phAt

    mul.lo.u64 %rd53, %rd50, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd34, %rd34, %rd53;
    mul.lo.u64 %rd53, %rd50, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd35, %rd35, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd51; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd36, %rd36, %rd53;
    mul.lo.u64 %rd53, %rd49, %rd52; rem.u64 %rd53, %rd53, %rd2; mul.lo.u64 %rd53, %rd53, %rd48; rem.u64 %rd53, %rd53, %rd2; add.u64 %rd37, %rd37, %rd53;

    add.u32 %r20, %r20, 1;
    bra LOOP_J;

END_LOOP:
    rem.u64 %rd30, %rd30, %rd2; rem.u64 %rd31, %rd31, %rd2; rem.u64 %rd32, %rd32, %rd2; rem.u64 %rd33, %rd33, %rd2;
    rem.u64 %rd34, %rd34, %rd2; rem.u64 %rd35, %rd35, %rd2; rem.u64 %rd36, %rd36, %rd2; rem.u64 %rd37, %rd37, %rd2;

    mul.lo.u64 %rd49, %rd30, %rd34; rem.u64 %rd49, %rd49, %rd2; // t0 = U0*V0%p
    mul.lo.u64 %rd50, %rd31, %rd35; rem.u64 %rd50, %rd50, %rd2; // t1 = U1*V1%p
    mul.lo.u64 %rd51, %rd32, %rd36; rem.u64 %rd51, %rd51, %rd2; // t2 = U2*V2%p
    mul.lo.u64 %rd52, %rd33, %rd37; rem.u64 %rd52, %rd52, %rd2; // t3 = U3*V3%p

    shl.b64 %rd53, %rd2, 1; // 2*p
    add.u64 %rd53, %rd53, %rd49;
    add.u64 %rd53, %rd53, %rd52;
    sub.u64 %rd53, %rd53, %rd50;
    sub.u64 %rd53, %rd53, %rd51;
    rem.u64 %rd53, %rd53, %rd2;
    mul.lo.u64 %rd53, %rd28, %rd53;
    rem.u64 %rd53, %rd53, %rd2;

    cvt.u64.u32 %rd4, %r5;
    shl.b64 %rd4, %rd4, 3;
    add.u64 %rd4, %rd1, %rd4;
    st.global.u64 [%rd4], %rd53;
DONE:
    ret;
}
";

        // =====================================================================
        // CPU Arithmetic, Stange Net & Wu Stage-1 Reference Helpers
        // =====================================================================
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
            for (long i = 2; i * i <= n; i++) if (n % i == 0) return false;
            return true;
        }

        struct Pt { public bool Inf; public long X, Y; }
        static Pt PtInf() { return new Pt { Inf = true }; }
        static Pt PtAff(long x, long y) { return new Pt { Inf = false, X = x, Y = y }; }

        static Pt EcAdd(Pt A, Pt B, long p)
        {
            if (A.Inf) return B;
            if (B.Inf) return A;
            if (A.X == B.X)
            {
                if (ModLong(A.Y + B.Y, p) == 0) return PtInf();
                long lam = ModLong(3 * (A.X * A.X % p), p) * InvMod(2 * A.Y, p) % p;
                long xr = ModLong(lam * lam - 2 * A.X, p);
                long yr = ModLong(lam * (A.X - xr) - A.Y, p);
                return PtAff(xr, yr);
            }
            else
            {
                long lam = ModLong(B.Y - A.Y, p) * InvMod(ModLong(B.X - A.X, p), p) % p;
                long xr = ModLong(lam * lam - A.X - B.X, p);
                long yr = ModLong(lam * (A.X - xr) - A.Y, p);
                return PtAff(xr, yr);
            }
        }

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

        static long FindBetaJ0(long p)
        {
            for (long t = 2; t < p; t++) if (ModLong(t * t + t + 1, p) == 0) return t;
            throw new Exception("No cube root of unity mod " + p);
        }

        static long SqrtModP3Mod4(long a, long p)
        {
            long y = PowMod(a, (p + 1) / 4, p);
            if (y * y % p != ModLong(a, p)) return -1;
            return y;
        }

        static Pt FindPointOfOrderExact(long p, long bCurve, long order, int cofactor)
        {
            for (long x = 1; x < p; x++)
            {
                long rhs = ModLong((x * x % p) * x + bCurve, p);
                long y = -1;
                if (rhs == 0) y = 0;
                else if (p % 4 == 3) { long r = PowMod(rhs, (p - 1) / 2, p); if (r == 1) y = PowMod(rhs, (p + 1) / 4, p); }
                else
                {
                    for (long yy = 1; yy <= p / 2; yy++) if (yy * yy % p == rhs) { y = yy; break; }
                }
                if (y < 0) continue;
                Pt cand = EcMul(cofactor, PtAff(x, y), p);
                if (!cand.Inf && EcMul(order, cand, p).Inf) return cand;
            }
            throw new Exception("No point of order " + order);
        }

        static Pt FindPointOfOrderSmall(long p, long bCurve, int ord)
        {
            for (long x = 1; x < p; x++)
            {
                long rhs = ModLong((x * x % p) * x + bCurve, p);
                for (long y = 1; y < p; y++)
                    if (ModLong(y * y, p) == rhs)
                    {
                        Pt cand = PtAff(x, y);
                        if (EcMul(ord, cand, p).Inf) return cand;
                    }
            }
            throw new Exception("No point of order " + ord);
        }

        class Rank3Net
        {
            struct TriKey : IEquatable<TriKey>
            {
                public int A, B, C;
                public TriKey(int a, int b, int c) { A = a; B = b; C = c; }
                public bool Equals(TriKey o) { return A == o.A && B == o.B && C == o.C; }
                public override bool Equals(object o) { return o is TriKey && Equals((TriKey)o); }
                public override int GetHashCode() { unchecked { return ((A * 397) ^ B) * 397 ^ C; } }
            }
            public readonly long P;
            public readonly Pt[] B;
            readonly Dictionary<TriKey, long> _cache = new Dictionary<TriKey, long>();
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
                    if (piv != i)
                    {
                        for (int c = 0; c < n; c++) { long t = M[i, c]; M[i, c] = M[piv, c]; M[piv, c] = t; }
                        d = ModLong(-d, P);
                    }
                    d = (d * M[i, i]) % P;
                    long iv = InvMod(M[i, i], P);
                    for (int r = i + 1; r < n; r++)
                    {
                        long u = (M[r, i] * iv) % P;
                        if (u != 0) for (int c = i + 1; c < n; c++) M[r, c] = ModLong(M[r, c] - u * M[i, c], P);
                    }
                }
                return d;
            }

            long WConf(int[] v)
            {
                int s = v.Length, u = 0;
                for (int i = 0; i < s; i++) u += Math.Abs(v[i]);
                if (u == 0) return 0;
                long[,] M = new long[u, u];
                long z = 1;
                int row = 0;
                for (int i = 0; i < s; i++)
                {
                    int vi = v[i];
                    if (vi == 0) continue;
                    long x = B[i].X, y = B[i].Y;
                    int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                    long zyx = ModLong(2 * y, P);
                    int rest = 0;
                    for (int j = i + 1; j < s; j++) rest += Math.Abs(v[j]);
                    if ((h & 1) == 1) z = ModLong(-z, P);
                    if (eps == -1 && ((m * u + m * rest) & 1) == 1) z = ModLong(-z, P);
                    z = (z * PowMod(ModLong(-eps * zyx, P), h, P)) % P;
                    for (int j = i + 1; j < s; j++)
                        if ((long)v[j] * vi > 0)
                            z = (z * PowMod(InvMod(ModLong(B[j].X - x, P), P), (long)m * Math.Abs(v[j]), P)) % P;

                    long[] b = new long[m];
                    b[0] = (eps == 1) ? y : ModLong(-y, P);
                    long ezInv = InvMod(ModLong(eps * zyx, P), P);
                    for (int d = 1; d < m; d++)
                    {
                        long nd = (d == 1) ? ModLong(3 * (x * x % P), P) : ((d == 2) ? ModLong(3 * x, P) : ((d == 3) ? 1 : 0));
                        long conv = 0;
                        for (int j = 1; j < d; j++) conv = (conv + b[j] * b[d - j]) % P;
                        b[d] = ModLong(nd - conv, P) * ezInv % P;
                    }
                    long[] px = new long[u + 2];
                    px[0] = 1;
                    for (int k = 1; k < px.Length; k++) px[k] = (px[k - 1] * x) % P;
                    for (int d = 0; d < m; d++)
                    {
                        M[row, 0] = (d == 0) ? 1 : 0;
                        for (int j = 2; j <= u; j++)
                        {
                            long val;
                            if ((j & 1) == 0) { int n = j / 2; val = (d > n) ? 0 : (_bin[n][d] * px[n - d] % P); }
                            else
                            {
                                int n = (j - 3) / 2; val = 0;
                                for (int l = 0; l <= d; l++)
                                    if (d - l <= n) val = (val + b[l] * (_bin[n][d - l] * px[n - (d - l)] % P)) % P;
                            }
                            M[row, j - 1] = val;
                        }
                        row++;
                    }
                }
                return (z * DetModP(M, u)) % P;
            }

            static TriKey Key(int a, int b, int c) { return new TriKey(a, b, c); }

            int[] ChooseStepMod2(int a, int b, int c)
            {
                int p0 = a & 1, p1 = b & 1, p2 = c & 1;
                if (p0 == 0 && p1 == 0 && p2 == 0) return new int[] { 2, 0, 0 };
                int[] baseB = new int[] {
                    p0 == 1 ? (a >= 0 ? 1 : -1) : 0,
                    p1 == 1 ? (b >= 0 ? 1 : -1) : 0,
                    p2 == 1 ? (c >= 0 ? 1 : -1) : 0
                };
                if (WConf(baseB) != 0) return baseB;
                for (int mask = 1; mask < 8; mask++)
                {
                    int[] cand = new int[] {
                        (mask & 1) != 0 ? -baseB[0] : baseB[0],
                        (mask & 2) != 0 ? -baseB[1] : baseB[1],
                        (mask & 4) != 0 ? -baseB[2] : baseB[2]
                    };
                    if (WConf(cand) != 0) return cand;
                }
                for (int j = 0; j < 3; j++)
                    for (int sgn = -1; sgn <= 1; sgn += 2)
                    {
                        int[] cand = (int[])baseB.Clone();
                        cand[j] += 2 * sgn;
                        if (Math.Abs(cand[0]) + Math.Abs(cand[1]) + Math.Abs(cand[2]) <= 6 && WConf(cand) != 0) return cand;
                    }
                return null;
            }

            public long W(int a, int b, int c)
            {
                if (a == 0 && b == 0 && c == 0) return 0;
                if (a < 0 || (a == 0 && b < 0) || (a == 0 && b == 0 && c < 0)) return ModLong(-W(-a, -b, -c), P);
                TriKey k = Key(a, b, c);
                long val;
                if (_cache.TryGetValue(k, out val)) return val;
                int uNorm = Math.Abs(a) + Math.Abs(b) + Math.Abs(c);
                if (uNorm <= 6) { val = WConf(new int[] { a, b, c }); _cache[k] = val; return val; }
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

        class WuContext
        {
            public long P, Beta, Kell, EllInvPm1;
            public int Ell, R, LamW, LamPsi, Mu, H, LamPsiR, ZLen, ZMin;
            public Pt BP, BQ, Tr, PsiP, PsiQ;
            public Rank3Net N0, N2;
            public long GamP, GamQ, GamP2, GamQ2;
            public long BetaP0, BetaQ0, BetaP2, BetaQ2, SP, SQ;
            public long C0, Css, Ctt, Ccc, Cst, Csc, Ctc;
            public ulong[] FjBase, WAsq, PA, WBnsq, PBn, WBpsq, PBp;
            public ulong[] JT0, JT1, JT2, JT3, KT0, KT1, KT2, KT3, CzT;
            public ulong C0Sq;

            public static WuContext BuildBlind(long p, long beta, Pt ptP, Pt ptQ, int ell, Pt tr, int r)
            {
                var ctx = new WuContext();
                ctx.P = p; ctx.Beta = beta; ctx.BP = ptP; ctx.BQ = ptQ; ctx.Ell = ell; ctx.Tr = tr; ctx.R = r;
                Pt wP = PtAff(beta * ptP.X % p, ptP.Y);
                Pt wQ = PtAff(beta * ptQ.X % p, ptQ.Y);
                ctx.PsiP = EcAdd(EcMul(2, wP, p), ptP, p);
                ctx.PsiQ = EcAdd(EcMul(2, wQ, p), ptQ, p);
                int lw = 0;
                for (int m = 1; m < ell; m++)
                {
                    Pt mP = EcMul(m, ptP, p);
                    if (!mP.Inf && mP.X == wP.X && mP.Y == wP.Y) { lw = m; break; }
                }
                Assert(lw > 0, "Found omega eigenvalue mod ell");
                ctx.LamW = lw;
                ctx.LamPsi = (int)ModLong(2L * lw + 1, ell);
                ctx.Mu = (int)InvMod(ctx.LamPsi, ell);
                Assert((1L + 3L * ctx.Mu * ctx.Mu) % ell == 0, "1 + 3*mu^2 == 0 mod ell");
                ctx.Kell = (1L + 3L * ctx.Mu * ctx.Mu) / ell;
                ctx.H = (ell + 1) / 2;
                ctx.EllInvPm1 = InvMod(ell, p - 1);

                Pt wTr = PtAff(beta * tr.X % p, tr.Y);
                Pt psiTr = EcAdd(EcMul(2, wTr, p), tr, p);
                for (int m = 1; m < r; m++)
                {
                    Pt mT = EcMul(m, tr, p);
                    if (!mT.Inf && mT.X == psiTr.X && mT.Y == psiTr.Y) { ctx.LamPsiR = m; break; }
                }
                Assert(ctx.LamPsiR > 0, "Found psi eigenvalue mod r");

                ctx.N0 = new Rank3Net(p, new Pt[] { ptP, ptQ, tr });
                ctx.N2 = new Rank3Net(p, new Pt[] { ctx.PsiP, ctx.PsiQ, tr });

                Func<Rank3Net, int, long> getGam = (net, axis) =>
                {
                    long r1 = (axis == 0 ? net.W(ell + 1, 0, 0) * InvMod(net.W(1, 0, 0), p) : net.W(0, ell + 1, 0) * InvMod(net.W(0, 1, 0), p)) % p;
                    long r2 = (axis == 0 ? net.W(ell + 2, 0, 0) * InvMod(net.W(2, 0, 0), p) : net.W(0, ell + 2, 0) * InvMod(net.W(0, 2, 0), p)) % p;
                    long g2 = r2 * InvMod(r1, p) % p;
                    return r1 * InvMod(PowMod(g2, (ell + 1) / 2, p), p) % p;
                };
                ctx.GamP = getGam(ctx.N0, 0); ctx.GamQ = getGam(ctx.N0, 1);
                ctx.GamP2 = getGam(ctx.N2, 0); ctx.GamQ2 = getGam(ctx.N2, 1);

                long aP0 = ctx.N0.W(ell + 1, 0, 1) * InvMod(ctx.N0.W(1, 0, 1), p) % p * InvMod(PowMod(ctx.GamP, ell + 2, p), p) % p;
                long aQ0 = ctx.N0.W(0, ell + 1, 1) * InvMod(ctx.N0.W(0, 1, 1), p) % p * InvMod(PowMod(ctx.GamQ, ell + 2, p), p) % p;
                long aP2 = ctx.N2.W(ell + 1, 0, 1) * InvMod(ctx.N2.W(1, 0, 1), p) % p * InvMod(PowMod(ctx.GamP2, ell + 2, p), p) % p;
                long aQ2 = ctx.N2.W(0, ell + 1, 1) * InvMod(ctx.N2.W(0, 1, 1), p) % p * InvMod(PowMod(ctx.GamQ2, ell + 2, p), p) % p;

                ctx.BetaP0 = PowMod(InvMod(aP0, p), ctx.EllInvPm1, p);
                ctx.BetaQ0 = PowMod(InvMod(aQ0, p), ctx.EllInvPm1, p);
                ctx.BetaP2 = PowMod(InvMod(aP2, p), ctx.EllInvPm1, p);
                ctx.BetaQ2 = PowMod(InvMod(aQ2, p), ctx.EllInvPm1, p);
                ctx.SP = PowMod(InvMod(ctx.GamP2 * InvMod(PowMod(ctx.GamP, 3, p), p) % p, p), ctx.EllInvPm1, p);
                ctx.SQ = PowMod(InvMod(ctx.GamQ2 * InvMod(PowMod(ctx.GamQ, 3, p), p) % p, p), ctx.EllInvPm1, p);

                Func<int, int, int, long> Rrat = (s, t, c) =>
                    ctx.N2.W(ctx.Mu * s, ctx.Mu * t, c) * InvMod(ctx.N0.W(s, t, c), p) % p;
                long r100 = Rrat(1, 0, 0), r010 = Rrat(0, 1, 0), r001 = Rrat(0, 0, 1), r200 = Rrat(2, 0, 0);
                long r110 = Rrat(1, 1, 0), r1m10 = Rrat(1, -1, 0), r101 = Rrat(1, 0, 1), r011 = Rrat(0, 1, 1);
                long c0_m2 = (r110 * r1m10 % p) * InvMod((r100 * r100 % p) * (r010 * r010 % p) % p, p) % p;
                long c0_m3 = r200 * InvMod(PowMod(r100, 4, p), p) % p;
                ctx.C0 = c0_m2 * InvMod(c0_m3, p) % p;
                ctx.C0Sq = (ulong)(ctx.C0 * ctx.C0 % p);
                ctx.Css = r100 * InvMod(ctx.C0, p) % p;
                ctx.Ctt = r010 * InvMod(ctx.C0, p) % p;
                ctx.Ccc = r001 * InvMod(ctx.C0, p) % p;
                ctx.Cst = r110 * InvMod(ctx.C0 * ctx.Css % p * ctx.Ctt % p, p) % p;
                ctx.Csc = r101 * InvMod(ctx.C0 * ctx.Css % p * ctx.Ccc % p, p) % p;
                ctx.Ctc = r011 * InvMod(ctx.C0 * ctx.Ctt % p * ctx.Ccc % p, p) % p;

                ctx.ZMin = -r;
                ctx.ZLen = 3 * r + 1;
                int nFlat = ell * ctx.ZLen;
                ctx.WAsq = new ulong[nFlat]; ctx.PA = new ulong[nFlat];
                ctx.WBnsq = new ulong[nFlat]; ctx.PBn = new ulong[nFlat];
                ctx.WBpsq = new ulong[nFlat]; ctx.PBp = new ulong[nFlat];
                for (int j0 = 0; j0 < ell; j0++)
                {
                    for (int zz = -r; zz <= 2 * r; zz++)
                    {
                        int zi = zz - ctx.ZMin;
                        int idx = j0 * ctx.ZLen + zi;
                        long w1 = ctx.N0.W(j0, 0, zz);
                        ctx.WAsq[idx] = (ulong)(w1 * w1 % p); ctx.PA[idx] = (ulong)ctx.N0.Phi(j0, 0, zz);
                        long w2 = ctx.N0.W(0, -ctx.H * j0, zz);
                        ctx.WBnsq[idx] = (ulong)(w2 * w2 % p); ctx.PBn[idx] = (ulong)ctx.N0.Phi(0, -ctx.H * j0, zz);
                        long w3 = ctx.N0.W(0, ctx.H * j0, zz);
                        ctx.WBpsq[idx] = (ulong)(w3 * w3 % p); ctx.PBp[idx] = (ulong)ctx.N0.Phi(0, ctx.H * j0, zz);
                    }
                }
                ctx.FjBase = new ulong[ell];
                for (int j0 = 0; j0 < ell; j0++)
                {
                    long j2 = (long)j0 * j0;
                    ctx.FjBase[j0] = (ulong)(
                        PowMod(ctx.GamP, ModLong(-ctx.Kell * j2, p - 1), p)
                        * PowMod(ctx.GamQ, ModLong(-ctx.H * ctx.H * ctx.Kell * j2, p - 1), p) % p
                        * PowMod(ctx.SP, ModLong((long)ctx.Mu * ctx.Mu * j2, p - 1), p) % p
                        * PowMod(ctx.SQ, ModLong((long)ctx.Mu * ctx.Mu * ctx.H * ctx.H * j2, p - 1), p) % p
                        * PowMod(ctx.Css, ModLong(j2, p - 1), p) % p
                        * PowMod(ctx.Ctt, ModLong((long)ctx.H * ctx.H * j2, p - 1), p) % p);
                }

                int zTableLen = 2 * r;
                ctx.JT0 = new ulong[zTableLen]; ctx.JT1 = new ulong[zTableLen];
                ctx.JT2 = new ulong[zTableLen]; ctx.JT3 = new ulong[zTableLen];
                ctx.KT0 = new ulong[zTableLen]; ctx.KT1 = new ulong[zTableLen];
                ctx.KT2 = new ulong[zTableLen]; ctx.KT3 = new ulong[zTableLen];
                ctx.CzT = new ulong[zTableLen];
                for (int z = 0; z < zTableLen; z++)
                {
                    ctx.JT0[z] = (ulong)PowMod(ctx.BetaP0, z, p);
                    ctx.JT1[z] = (ulong)PowMod(ctx.BetaQ0, (long)ctx.H * z, p);
                    ctx.JT2[z] = (ulong)(PowMod(ctx.BetaP2, (long)ctx.Mu * z, p) * PowMod(ctx.Csc, z, p) % p);
                    ctx.JT3[z] = (ulong)(PowMod(ctx.BetaQ2, -(long)ctx.Mu * ctx.H * z, p) * PowMod(ctx.Ctc, -(long)ctx.H * z, p) % p);

                    ctx.KT0[z] = (ulong)PowMod(ctx.BetaQ0, -(long)ctx.H * z, p);
                    ctx.KT1[z] = (ulong)PowMod(ctx.BetaP0, z, p);
                    ctx.KT2[z] = (ulong)(PowMod(ctx.BetaQ2, (long)ctx.Mu * ctx.H * z, p) * PowMod(ctx.Ctc, (long)ctx.H * z, p) % p);
                    ctx.KT3[z] = (ulong)(PowMod(ctx.BetaP2, (long)ctx.Mu * z, p) * PowMod(ctx.Csc, z, p) % p);

                    ctx.CzT[z] = (ulong)PowMod(ctx.Ccc, (long)z * z, p);
                }
                return ctx;
            }

            public long EvalDirect2D(int rr0, int rr1, int rr2, int rr3)
            {
                int z0 = ((rr0 & 1) == 0) ? rr0 : rr0 + R;
                int z1 = ((rr1 & 1) == 0) ? rr1 : rr1 + R;
                int z2 = ((rr2 & 1) == 0) ? rr2 : rr2 + R;
                int z3 = ((rr3 & 1) == 0) ? rr3 : rr3 + R;
                long sum = 0;
                for (int j = 0; j < Ell; j++)
                {
                    for (int k = 0; k < Ell; k++)
                    {
                        long a0 = j, a1 = k, a2 = (long)Mu * j, a3 = (long)Mu * k;
                        long b0 = -(long)H * k, b1 = (long)H * j, b2 = (long)Mu * H * k, b3 = -(long)Mu * H * j;
                        long aNorm = (a0 * a0 + a1 * a1 + 3 * (a2 * a2 + a3 * a3)) / Ell;
                        long bNorm = (b0 * b0 + b1 * b1 + 3 * (b2 * b2 + b3 * b3)) / Ell;
                        long muPref = PowMod(GamP, ModLong(-aNorm, P - 1), P) * PowMod(GamQ, ModLong(-bNorm, P - 1), P) % P;
                        long w0 = N0.W((int)a0, (int)b0, z0) * PowMod(BetaP0, ModLong(a0 * z0, P - 1), P) % P * PowMod(BetaQ0, ModLong(b0 * z0, P - 1), P) % P;
                        long w1 = N0.W((int)a1, (int)b1, z1) * PowMod(BetaP0, ModLong(a1 * z1, P - 1), P) % P * PowMod(BetaQ0, ModLong(b1 * z1, P - 1), P) % P;
                        long w2 = N2.W((int)a2, (int)b2, z2) * PowMod(SP, ModLong(a2 * a2, P - 1), P) % P * PowMod(SQ, ModLong(b2 * b2, P - 1), P) % P
                                  * PowMod(BetaP2, ModLong(a2 * z2, P - 1), P) % P * PowMod(BetaQ2, ModLong(b2 * z2, P - 1), P) % P;
                        long w3 = N2.W((int)a3, (int)b3, z3) * PowMod(SP, ModLong(a3 * a3, P - 1), P) % P * PowMod(SQ, ModLong(b3 * b3, P - 1), P) % P
                                  * PowMod(BetaP2, ModLong(a3 * z3, P - 1), P) % P * PowMod(BetaQ2, ModLong(b3 * z3, P - 1), P) % P;
                        sum = (sum + (((muPref * w0 % P) * w1 % P) * w2 % P) * w3 % P) % P;
                    }
                }
                return sum;
            }

            public long Eval1DCpu(int rr0, int rr1, int rr2, int rr3)
            {
                int z0 = ((rr0 & 1) == 0) ? rr0 : rr0 + R;
                int z1 = ((rr1 & 1) == 0) ? rr1 : rr1 + R;
                int z2 = ((rr2 & 1) == 0) ? rr2 : rr2 + R;
                int z3 = ((rr3 & 1) == 0) ? rr3 : rr3 + R;
                int i1 = (z0 + z2) / 2 - ZMin, i2 = (z2 - z0) / 2 - ZMin;
                int i3 = (z1 + z3) / 2 - ZMin, i4 = (z3 - z1) / 2 - ZMin;
                long cz = ((long)C0Sq * (long)CzT[z2] % P) * (long)CzT[z3] % P;
                long bJ = ((long)JT0[z0] * (long)JT1[z1] % P) * ((long)JT2[z2] * (long)JT3[z3] % P) % P;
                long bK = ((long)KT0[z0] * (long)KT1[z1] % P) * ((long)KT2[z2] * (long)KT3[z3] % P) % P;
                long U0 = 0, U1 = 0, U2 = 0, U3 = 0, V0 = 0, V1 = 0, V2 = 0, V3 = 0;
                long pJ = 1, pK = 1;
                for (int j0 = 0; j0 < Ell; j0++)
                {
                    long fBase = (long)FjBase[j0];
                    long fj = fBase * pJ % P, gk = fBase * pK % P;
                    pJ = pJ * bJ % P; pK = pK * bK % P;
                    int idx1 = j0 * ZLen + i1, idx2 = j0 * ZLen + i2, idx3 = j0 * ZLen + i3, idx4 = j0 * ZLen + i4;
                    long wA2 = (long)WAsq[idx1], phA = (long)PA[idx1], wBt2 = (long)WBnsq[idx4], phBt = (long)PBn[idx4];
                    U0 = (U0 + fj * (wA2 * phBt % P)) % P;
                    U1 = (U1 + fj * (wA2 * wBt2 % P)) % P;
                    U2 = (U2 + fj * (phA * phBt % P)) % P;
                    U3 = (U3 + fj * (phA * wBt2 % P)) % P;

                    long wB2 = (long)WBpsq[idx2], phB = (long)PBp[idx2], wAt2 = (long)WAsq[idx3], phAt = (long)PA[idx3];
                    V0 = (V0 + gk * (phB * wAt2 % P)) % P;
                    V1 = (V1 + gk * (phB * phAt % P)) % P;
                    V2 = (V2 + gk * (wB2 * wAt2 % P)) % P;
                    V3 = (V3 + gk * (wB2 * phAt % P)) % P;
                }
                long num = ModLong((U0 * V0 % P) - (U1 * V1 % P) - (U2 * V2 % P) + (U3 * V3 % P), P);
                return cz * num % P;
            }
        }

        // Blind Bezout & Projective Sphere Solver (using GPU precomputed grid!)
        static List<int[]> ExtractHyperplanesFromGrid(ulong[] svGrid, int r, int numLines, int seed)
        {
            var rng = new Random(seed);
            var zeroPts = new List<int[]>();
            for (int line = 0; line < numLines; line++)
            {
                int[] z0 = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                int[] dz = new int[] { rng.Next(r), rng.Next(r), rng.Next(r), rng.Next(r) };
                if (dz[0] == 0 && dz[1] == 0 && dz[2] == 0 && dz[3] == 0) dz[0] = 1;
                for (int t = 0; t < r; t++)
                {
                    int p0 = (z0[0] + t * dz[0]) % r, p1 = (z0[1] + t * dz[1]) % r;
                    int p2 = (z0[2] + t * dz[2]) % r, p3 = (z0[3] + t * dz[3]) % r;
                    if (p0 == 0 && p1 == 0 && p2 == 0 && p3 == 0) continue;
                    int idx = p0 + r * (p1 + r * (p2 + r * p3));
                    if (svGrid[idx] == 0UL) zeroPts.Add(new int[] { p0, p1, p2, p3 });
                }
            }
            var found = new Dictionary<string, int[]>();
            if (zeroPts.Count < 3) return new List<int[]>();
            for (int tries = 0; tries < 4000 && found.Count < 4; tries++)
            {
                int[] p1 = zeroPts[rng.Next(zeroPts.Count)];
                int[] p2 = zeroPts[rng.Next(zeroPts.Count)];
                int[] p3 = zeroPts[rng.Next(zeroPts.Count)];
                long[,] M = new long[3, 4];
                for (int c = 0; c < 4; c++) { M[0, c] = p1[c]; M[1, c] = p2[c]; M[2, c] = p3[c]; }
                int[] pivCol = new int[3];
                int row = 0;
                for (int col = 0; col < 4 && row < 3; col++)
                {
                    int piv = -1;
                    for (int rw = row; rw < 3; rw++) if (M[rw, col] != 0) { piv = rw; break; }
                    if (piv < 0) continue;
                    for (int c = col; c < 4; c++) { long t = M[row, c]; M[row, c] = M[piv, c]; M[piv, c] = t; }
                    long iv = InvMod(M[row, col], r);
                    for (int c = col; c < 4; c++) M[row, c] = M[row, c] * iv % r;
                    for (int rw = 0; rw < 3; rw++) if (rw != row && M[rw, col] != 0)
                    {
                        long fac = M[rw, col];
                        for (int c = col; c < 4; c++) M[rw, c] = ModLong(M[rw, c] - fac * M[row, c], r);
                    }
                    pivCol[row++] = col;
                }
                if (row != 3) continue;
                int freeCol = 6 - pivCol[0] - pivCol[1] - pivCol[2];
                int[] nv = new int[4];
                nv[freeCol] = 1;
                for (int rw = 0; rw < 3; rw++) nv[pivCol[rw]] = (int)ModLong(-M[rw, freeCol], r);
                int f = nv[0] != 0 ? nv[0] : (nv[1] != 0 ? nv[1] : (nv[2] != 0 ? nv[2] : nv[3]));
                long fiv = InvMod(f, r);
                for (int c = 0; c < 4; c++) nv[c] = (int)(nv[c] * fiv % r);
                string key = string.Format("{0},{1},{2},{3}", nv[0], nv[1], nv[2], nv[3]);
                if (found.ContainsKey(key)) continue;
                int piv0 = nv[0] != 0 ? 0 : (nv[1] != 0 ? 1 : (nv[2] != 0 ? 2 : 3));
                bool ok = true;
                for (int t = 0; t < 20 && ok; t++)
                {
                    int[] z = new int[4];
                    int sm = 0;
                    for (int c = 0; c < 4; c++) if (c != piv0) { z[c] = rng.Next(r); sm += nv[c] * z[c]; }
                    z[piv0] = (int)ModLong(-sm, r);
                    if (svGrid[z[0] + r * (z[1] + r * (z[2] + r * z[3]))] != 0UL) ok = false;
                }
                if (ok) found[key] = nv;
            }
            return new List<int[]>(found.Values);
        }

        static int[] HyperplanesToProjectiveSphere(List<int[]> hyps, int lamPsiR, int r)
        {
            if (hyps.Count != 4) return null;
            long negInvLP = ModLong(-InvMod(lamPsiR, r), r);
            var ws = new List<long[]>();
            foreach (var hv in hyps) ws.Add(new long[] { hv[0], hv[1], hv[2] * negInvLP % r, hv[3] * negInvLP % r });
            for (int i = 0; i < 4; i++)
                for (int j = i + 1; j < 4; j++)
                {
                    long[] u = ws[i], v = ws[j];
                    long dp = ModLong(u[0] * v[0] + u[1] * v[1] + 3 * u[2] * v[2] + 3 * u[3] * v[3], r);
                    if (dp != 0) continue;
                    long p01 = ModLong(u[0] * v[1] - u[1] * v[0], r);
                    long p02 = ModLong(u[0] * v[2] - u[2] * v[0], r);
                    long p03 = ModLong(u[0] * v[3] - u[3] * v[0], r);
                    long p12 = ModLong(u[1] * v[2] - u[2] * v[1], r);
                    long p13 = ModLong(u[1] * v[3] - u[3] * v[1], r);
                    long p23 = ModLong(u[2] * v[3] - u[3] * v[2], r);
                    if (p02 == p13 && ModLong(p03 + p12, r) == 0)
                    {
                        long s = ModLong(p01 - 3 * p23, r), a = p02, b = p03;
                        if (s == 0 && a == 0 && b == 0) continue;
                        long f = s != 0 ? s : (a != 0 ? a : b);
                        long iv = InvMod(f, r);
                        return new int[] { (int)(s * iv % r), (int)(a * iv % r), (int)(b * iv % r) };
                    }
                }
            return null;
        }

        // =====================================================================
        // Device Memory Helpers
        // =====================================================================
        static ulong AllocAndUpload(double[] arr)
        {
            ulong bytes = (ulong)arr.Length * 8UL;
            ulong dPtr;
            CheckCuda(CuMemAlloc(out dPtr, bytes), "cuMemAlloc_v2(f64)");
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyHtoD(dPtr, h.AddrOfPinnedObject(), bytes), "cuMemcpyHtoD_v2(f64)"); }
            finally { h.Free(); }
            return dPtr;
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

        static double[] DownloadF64(ulong dPtr, int len)
        {
            double[] arr = new double[len];
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dPtr, (ulong)len * 8UL), "cuMemcpyDtoH_v2(f64)"); }
            finally { h.Free(); }
            return arr;
        }

        static ulong[] DownloadU64(ulong dPtr, int len)
        {
            ulong[] arr = new ulong[len];
            GCHandle h = GCHandle.Alloc(arr, GCHandleType.Pinned);
            try { CheckCuda(CuMemcpyDtoH(h.AddrOfPinnedObject(), dPtr, (ulong)len * 8UL), "cuMemcpyDtoH_v2(u64)"); }
            finally { h.Free(); }
            return arr;
        }

        static void LaunchFwhtC128(IntPtr fn, ulong dRe, ulong dIm, int n)
        {
            uint pairs = (uint)(n >> 1);
            uint block = 256;
            uint grid = (pairs + block - 1) / block;
            IntPtr pRe = Marshal.AllocHGlobal(8), pIm = Marshal.AllocHGlobal(8);
            IntPtr pH = Marshal.AllocHGlobal(4), pPairs = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(pRe, (long)dRe);
                Marshal.WriteInt64(pIm, (long)dIm);
                Marshal.WriteInt32(pPairs, (int)pairs);
                IntPtr[] kParams = new IntPtr[] { pRe, pIm, pH, pPairs };
                for (int h = 1; h < n; h <<= 1)
                {
                    Marshal.WriteInt32(pH, h);
                    CheckCuda(CuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kParams, null), "fwht_stage_c128");
                }
            }
            finally { Marshal.FreeHGlobal(pRe); Marshal.FreeHGlobal(pIm); Marshal.FreeHGlobal(pH); Marshal.FreeHGlobal(pPairs); }
        }

        static void LaunchC128MulScale(IntPtr fn, ulong dARe, ulong dAIm, ulong dBRe, ulong dBIm, ulong dORe, ulong dOIm, double invN, int n)
        {
            uint block = 256;
            uint grid = ((uint)n + block - 1) / block;
            IntPtr[] p = new IntPtr[8];
            for (int i = 0; i < 6; i++) p[i] = Marshal.AllocHGlobal(8);
            p[6] = Marshal.AllocHGlobal(8); p[7] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(p[0], (long)dARe); Marshal.WriteInt64(p[1], (long)dAIm);
                Marshal.WriteInt64(p[2], (long)dBRe); Marshal.WriteInt64(p[3], (long)dBIm);
                Marshal.WriteInt64(p[4], (long)dORe); Marshal.WriteInt64(p[5], (long)dOIm);
                Marshal.WriteInt64(p[6], BitConverter.DoubleToInt64Bits(invN));
                Marshal.WriteInt32(p[7], n);
                CheckCuda(CuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, p, null), "c128_mul_scale");
            }
            finally { for (int i = 0; i < 8; i++) Marshal.FreeHGlobal(p[i]); }
        }

        static void LaunchFwhtModP(IntPtr fn, ulong dData, ulong modP, int n)
        {
            uint pairs = (uint)(n >> 1);
            uint block = 256;
            uint grid = (pairs + block - 1) / block;
            IntPtr pData = Marshal.AllocHGlobal(8), pH = Marshal.AllocHGlobal(4), pPairs = Marshal.AllocHGlobal(4), pMod = Marshal.AllocHGlobal(8);
            try
            {
                Marshal.WriteInt64(pData, (long)dData);
                Marshal.WriteInt32(pPairs, (int)pairs);
                Marshal.WriteInt64(pMod, (long)modP);
                IntPtr[] kParams = new IntPtr[] { pData, pH, pPairs, pMod };
                for (int h = 1; h < n; h <<= 1)
                {
                    Marshal.WriteInt32(pH, h);
                    CheckCuda(CuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kParams, null), "fwht_stage_modp");
                }
            }
            finally { Marshal.FreeHGlobal(pData); Marshal.FreeHGlobal(pH); Marshal.FreeHGlobal(pPairs); Marshal.FreeHGlobal(pMod); }
        }

        static void LaunchMulModP(IntPtr fn, ulong dA, ulong dB, ulong dOut, ulong modP, ulong invN, int n)
        {
            uint block = 256;
            uint grid = ((uint)n + block - 1) / block;
            IntPtr[] p = new IntPtr[6];
            for (int i = 0; i < 5; i++) p[i] = Marshal.AllocHGlobal(8);
            p[5] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(p[0], (long)dA); Marshal.WriteInt64(p[1], (long)dB);
                Marshal.WriteInt64(p[2], (long)dOut); Marshal.WriteInt64(p[3], (long)modP);
                Marshal.WriteInt64(p[4], (long)invN); Marshal.WriteInt32(p[5], n);
                CheckCuda(CuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, p, null), "mul_modp");
            }
            finally { for (int i = 0; i < 6; i++) Marshal.FreeHGlobal(p[i]); }
        }

        static void CpuFwhtC128(double[] re, double[] im)
        {
            int n = re.Length;
            for (int h = 1; h < n; h <<= 1)
            {
                int step = h << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = i; j < i + h; j++)
                    {
                        double ur = re[j], vr = re[j + h], ui = im[j], vi = im[j + h];
                        re[j] = ur + vr; re[j + h] = ur - vr;
                        im[j] = ui + vi; im[j + h] = ui - vi;
                    }
            }
        }

        static void CpuFwhtModP(ulong[] a, ulong modP)
        {
            int n = a.Length;
            for (int h = 1; h < n; h <<= 1)
            {
                int step = h << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = i; j < i + h; j++)
                    {
                        ulong u = a[j], v = a[j + h];
                        ulong s = u + v; if (s >= modP) s -= modP;
                        ulong d = (u >= v) ? (u - v) : (u + modP - v);
                        a[j] = s; a[j + h] = d;
                    }
            }
        }

        // =====================================================================
        // GPU Test 1: Theorem D Complex f64 XOR-Convolution & Gradient (s=18..22)
        // =====================================================================
        static void RunGpuTest1(IntPtr fnFwhtC128, IntPtr fnMulC128)
        {
            Console.WriteLine("\n  [GPU TEST 1] Theorem D Complex f64 XOR-Conv & Gradient Product (H0*H0 & HG*H0, s = 18, 20, 22):");
            foreach (int s in new int[] { 18, 20, 22 })
            {
                int n = 1 << s;
                double[] thRe = new double[n], thIm = new double[n];
                double[] gRe = new double[n], gIm = new double[n];
                for (int i = 0; i < n; i++)
                {
                    double w = Math.Exp(-0.0005 * (i % 1024));
                    thRe[i] = w * Math.Cos(0.13 * (i & 255));
                    thIm[i] = w * Math.Sin(0.17 * (i & 255));
                    gRe[i] = 0.5 * w * Math.Sin(0.11 * (i & 255));
                    gIm[i] = -0.5 * w * Math.Cos(0.19 * (i & 255));
                }

                ulong dThRe = AllocAndUpload(thRe), dThIm = AllocAndUpload(thIm);
                ulong dGRe = AllocAndUpload(gRe), dGIm = AllocAndUpload(gIm);
                ulong dSqRe, dSqIm, dPgRe, dPgIm;
                CheckCuda(CuMemAlloc(out dSqRe, (ulong)n * 8UL), "alloc sqRe");
                CheckCuda(CuMemAlloc(out dSqIm, (ulong)n * 8UL), "alloc sqIm");
                CheckCuda(CuMemAlloc(out dPgRe, (ulong)n * 8UL), "alloc pgRe");
                CheckCuda(CuMemAlloc(out dPgIm, (ulong)n * 8UL), "alloc pgIm");

                // Warmup once on s=18
                if (s == 18)
                {
                    LaunchFwhtC128(fnFwhtC128, dThRe, dThIm, n);
                    LaunchFwhtC128(fnFwhtC128, dThRe, dThIm, n);
                    CheckCuda(CuCtxSynchronize(), "warmup");
                    // re-upload exact initial data
                    CuMemFree(dThRe); CuMemFree(dThIm);
                    dThRe = AllocAndUpload(thRe); dThIm = AllocAndUpload(thIm);
                }

                Stopwatch swGpu = Stopwatch.StartNew();
                LaunchFwhtC128(fnFwhtC128, dThRe, dThIm, n);
                LaunchFwhtC128(fnFwhtC128, dGRe, dGIm, n);
                LaunchC128MulScale(fnMulC128, dThRe, dThIm, dThRe, dThIm, dSqRe, dSqIm, 1.0 / n, n);
                LaunchC128MulScale(fnMulC128, dGRe, dGIm, dThRe, dThIm, dPgRe, dPgIm, 1.0 / n, n);
                LaunchFwhtC128(fnFwhtC128, dSqRe, dSqIm, n);
                LaunchFwhtC128(fnFwhtC128, dPgRe, dPgIm, n);
                CheckCuda(CuCtxSynchronize(), "test1 sync");
                swGpu.Stop();

                double[] gpuSqRe = DownloadF64(dSqRe, n), gpuSqIm = DownloadF64(dSqIm, n);
                double[] gpuPgRe = DownloadF64(dPgRe, n), gpuPgIm = DownloadF64(dPgIm, n);
                CuMemFree(dThRe); CuMemFree(dThIm); CuMemFree(dGRe); CuMemFree(dGIm);
                CuMemFree(dSqRe); CuMemFree(dSqIm); CuMemFree(dPgRe); CuMemFree(dPgIm);

                double[] cThRe = (double[])thRe.Clone(), cThIm = (double[])thIm.Clone();
                double[] cGRe = (double[])gRe.Clone(), cGIm = (double[])gIm.Clone();
                double[] cSqRe = new double[n], cSqIm = new double[n], cPgRe = new double[n], cPgIm = new double[n];
                Stopwatch swCpu = Stopwatch.StartNew();
                CpuFwhtC128(cThRe, cThIm);
                CpuFwhtC128(cGRe, cGIm);
                double invN = 1.0 / n;
                for (int i = 0; i < n; i++)
                {
                    cSqRe[i] = (cThRe[i] * cThRe[i] - cThIm[i] * cThIm[i]) * invN;
                    cSqIm[i] = (cThRe[i] * cThIm[i] + cThIm[i] * cThRe[i]) * invN;
                    cPgRe[i] = (cGRe[i] * cThRe[i] - cGIm[i] * cThIm[i]) * invN;
                    cPgIm[i] = (cGRe[i] * cThIm[i] + cGIm[i] * cThRe[i]) * invN;
                }
                CpuFwhtC128(cSqRe, cSqIm);
                CpuFwhtC128(cPgRe, cPgIm);
                swCpu.Stop();

                double maxErr = 0.0, maxMag = 1.0;
                for (int i = 0; i < n; i++)
                {
                    double e1 = Math.Abs(gpuSqRe[i] - cSqRe[i]) + Math.Abs(gpuSqIm[i] - cSqIm[i]);
                    double e2 = Math.Abs(gpuPgRe[i] - cPgRe[i]) + Math.Abs(gpuPgIm[i] - cPgIm[i]);
                    double m1 = Math.Abs(cSqRe[i]) + Math.Abs(cSqIm[i]);
                    double m2 = Math.Abs(cPgRe[i]) + Math.Abs(cPgIm[i]);
                    if (e1 > maxErr) maxErr = e1;
                    if (e2 > maxErr) maxErr = e2;
                    if (m1 > maxMag) maxMag = m1;
                    if (m2 > maxMag) maxMag = m2;
                }
                double maxRelErr = maxErr / maxMag;
                double spd = swCpu.Elapsed.TotalMilliseconds / swGpu.Elapsed.TotalMilliseconds;
                Console.WriteLine("        s={0} (N={1,7}{2}): GPU={3,6:F2} ms vs CPU={4,7:F2} ms ({5,5:F2}x) | maxRelErr={6:E2}",
                    s, n, (s == 22 ? ", n=140 dim!" : ""), swGpu.Elapsed.TotalMilliseconds, swCpu.Elapsed.TotalMilliseconds, spd, maxRelErr);
                Check(maxRelErr < 1e-14, string.Format("GPU-1.{0} Theorem D c128 (H0^2 & HG*H0) s={0} ({1} cosets) exact match vs CPU (relErr={2:E2})", s, n, maxRelErr));
            }
        }

        // =====================================================================
        // GPU Test 2: Theorem D Exact 64-bit RNS-Mod-P FWHT (s=18, 20, 22)
        // =====================================================================
        static void RunGpuTest2(IntPtr fnFwhtModP, IntPtr fnMulModP)
        {
            const ulong modP = 1073741789UL; // prime < 2^30 (so a*b < 2^60 fits u64)
            Console.WriteLine("\n  [GPU TEST 2] Theorem D Exact 64-bit RNS-Mod-P (P={0}) XOR-Conv (s = 18, 20, 22):", modP);
            foreach (int s in new int[] { 18, 20, 22 })
            {
                int n = 1 << s;
                ulong invN = (ulong)InvMod(n, (long)modP);
                ulong[] a = new ulong[n], b = new ulong[n];
                for (int i = 0; i < n; i++)
                {
                    a[i] = (ulong)(((long)i * 65537L + 12345L) % (long)modP);
                    b[i] = (ulong)(((long)i * 131071L + 54321L) % (long)modP);
                }

                ulong dA = AllocAndUploadU64(a), dB = AllocAndUploadU64(b), dOut;
                CheckCuda(CuMemAlloc(out dOut, (ulong)n * 8UL), "alloc outModP");

                Stopwatch swGpu = Stopwatch.StartNew();
                LaunchFwhtModP(fnFwhtModP, dA, modP, n);
                LaunchFwhtModP(fnFwhtModP, dB, modP, n);
                LaunchMulModP(fnMulModP, dA, dB, dOut, modP, invN, n);
                LaunchFwhtModP(fnFwhtModP, dOut, modP, n);
                CheckCuda(CuCtxSynchronize(), "test2 sync");
                swGpu.Stop();

                ulong[] gpuOut = DownloadU64(dOut, n);
                CuMemFree(dA); CuMemFree(dB); CuMemFree(dOut);

                if (s <= 20)
                {
                    ulong[] ca = (ulong[])a.Clone(), cb = (ulong[])b.Clone(), co = new ulong[n];
                    Stopwatch swCpu = Stopwatch.StartNew();
                    CpuFwhtModP(ca, modP);
                    CpuFwhtModP(cb, modP);
                    for (int i = 0; i < n; i++) co[i] = ((ca[i] * cb[i]) % modP) * invN % modP;
                    CpuFwhtModP(co, modP);
                    swCpu.Stop();

                    int mis = 0;
                    for (int i = 0; i < n; i++) if (gpuOut[i] != co[i]) mis++;
                    double spd = swCpu.Elapsed.TotalMilliseconds / swGpu.Elapsed.TotalMilliseconds;
                    Console.WriteLine("        s={0} (N={1,7}): GPU={2,6:F2} ms vs CPU={3,7:F2} ms ({4,5:F2}x) | mismatches={5}/{1}",
                        s, n, swGpu.Elapsed.TotalMilliseconds, swCpu.Elapsed.TotalMilliseconds, spd, mis);
                    Check(mis == 0, string.Format("GPU-2.{0} RNS-Mod-P FWHT XOR-conv s={0} EXACT 0/{1} mismatches", s, n));
                }
                else
                {
                    ulong sumA = 0, sumB = 0, sumOut = 0;
                    for (int i = 0; i < n; i++) { sumA = (sumA + a[i]) % modP; sumB = (sumB + b[i]) % modP; sumOut = (sumOut + gpuOut[i]) % modP; }
                    ulong expSum = (sumA * sumB) % modP;
                    int spotMis = 0;
                    foreach (int idx in new int[] { 0, 1, 7, 1023, n / 2, n - 1 })
                    {
                        ulong exact = 0;
                        for (int c = 0; c < n; c++) exact = (exact + (a[idx ^ c] * b[c]) % modP) % modP;
                        if (gpuOut[idx] != exact) spotMis++;
                    }
                    Console.WriteLine("        s=22 (N={0,7}): GPU={1,6:F2} ms | Sum-Square={2}=={3} | 6 direct spot-checks mismatches={4}/6",
                        n, swGpu.Elapsed.TotalMilliseconds, sumOut, expSum, spotMis);
                    Check(sumOut == expSum && spotMis == 0, "GPU-2.22 RNS-Mod-P FWHT s=22 EXACT Sum-Square + 6/6 direct XOR-conv checks");
                }
            }
        }

        // =====================================================================
        // GPU Test 3: Massive Wu Rank-4 1D E_S Probe Grids & Blind 2-Prime CRT Recovery
        // =====================================================================
        static ulong[] EvalWuGridOnGpu(IntPtr fnWuGrid, WuContext ctx, out double gpuMs)
        {
            int r = ctx.R;
            int total = r * r * r * r;
            ulong[] devTables = new ulong[16];
            devTables[0] = AllocAndUploadU64(ctx.FjBase);
            devTables[1] = AllocAndUploadU64(ctx.WAsq);
            devTables[2] = AllocAndUploadU64(ctx.PA);
            devTables[3] = AllocAndUploadU64(ctx.WBnsq);
            devTables[4] = AllocAndUploadU64(ctx.PBn);
            devTables[5] = AllocAndUploadU64(ctx.WBpsq);
            devTables[6] = AllocAndUploadU64(ctx.PBp);
            devTables[7] = AllocAndUploadU64(ctx.JT0);
            devTables[8] = AllocAndUploadU64(ctx.JT1);
            devTables[9] = AllocAndUploadU64(ctx.JT2);
            devTables[10] = AllocAndUploadU64(ctx.JT3);
            devTables[11] = AllocAndUploadU64(ctx.KT0);
            devTables[12] = AllocAndUploadU64(ctx.KT1);
            devTables[13] = AllocAndUploadU64(ctx.KT2);
            devTables[14] = AllocAndUploadU64(ctx.KT3);
            devTables[15] = AllocAndUploadU64(ctx.CzT);

            ulong dPtrs = AllocAndUploadU64(devTables);
            ulong dOut;
            CheckCuda(CuMemAlloc(out dOut, (ulong)total * 8UL), "alloc outSv");

            uint block = 256;
            uint grid = ((uint)total + block - 1) / block;
            IntPtr[] kParams = new IntPtr[8];
            for (int i = 0; i < 4; i++) kParams[i] = Marshal.AllocHGlobal(8);
            for (int i = 4; i < 8; i++) kParams[i] = Marshal.AllocHGlobal(4);
            try
            {
                Marshal.WriteInt64(kParams[0], (long)dPtrs);
                Marshal.WriteInt64(kParams[1], (long)dOut);
                Marshal.WriteInt64(kParams[2], ctx.P);
                Marshal.WriteInt64(kParams[3], (long)ctx.C0Sq);
                Marshal.WriteInt32(kParams[4], ctx.Ell);
                Marshal.WriteInt32(kParams[5], ctx.R);
                Marshal.WriteInt32(kParams[6], ctx.ZLen);
                Marshal.WriteInt32(kParams[7], total);

                Stopwatch sw = Stopwatch.StartNew();
                CheckCuda(CuLaunchKernel(fnWuGrid, grid, 1, 1, block, 1, 1, 0, IntPtr.Zero, kParams, null), "wu_eval1d_grid_u64");
                CheckCuda(CuCtxSynchronize(), "wu_eval1d sync");
                sw.Stop();
                gpuMs = sw.Elapsed.TotalMilliseconds;
            }
            finally { for (int i = 0; i < 8; i++) Marshal.FreeHGlobal(kParams[i]); }

            ulong[] outArr = DownloadU64(dOut, total);
            CuMemFree(dOut);
            CuMemFree(dPtrs);
            for (int i = 0; i < 16; i++) CuMemFree(devTables[i]);
            return outArr;
        }

        static void RunGpuTest3(IntPtr fnWuGrid)
        {
            Console.WriteLine("\n  [GPU TEST 3] Massive Wu Rank-4 1D E_S Probe Grids & Blind 2-Prime CRT Key Recovery:");

            // (3a) E/F_1693 (ell=19, r=13): ALL 28,561 probes GPU vs CPU!
            long pSmall = 1693, bSmall = 7; int ellSmall = 19, rSmall = 13;
            long betaSmall = FindBetaJ0(pSmall);
            Pt P_sm = FindPointOfOrderSmall(pSmall, bSmall, ellSmall);
            Pt T_sm = FindPointOfOrderSmall(pSmall, bSmall, rSmall);
            Pt Q_sm = EcMul(11, P_sm, pSmall);
            WuContext ctxSm = WuContext.BuildBlind(pSmall, betaSmall, P_sm, Q_sm, ellSmall, T_sm, rSmall);

            double gpuSmMs;
            ulong[] gpuSm = EvalWuGridOnGpu(fnWuGrid, ctxSm, out gpuSmMs);
            int totalSm = rSmall * rSmall * rSmall * rSmall;
            ulong[] cpuSm = new ulong[totalSm];
            Stopwatch swCpuSm = Stopwatch.StartNew();
            for (int rr3 = 0; rr3 < rSmall; rr3++)
                for (int rr2 = 0; rr2 < rSmall; rr2++)
                    for (int rr1 = 0; rr1 < rSmall; rr1++)
                        for (int rr0 = 0; rr0 < rSmall; rr0++)
                        {
                            int idx = rr0 + rSmall * (rr1 + rSmall * (rr2 + rSmall * rr3));
                            cpuSm[idx] = (ulong)ctxSm.Eval1DCpu(rr0, rr1, rr2, rr3);
                        }
            swCpuSm.Stop();
            int misSm = 0, zerosSm = 0;
            for (int i = 0; i < totalSm; i++)
            {
                if (gpuSm[i] != cpuSm[i]) misSm++;
                if (gpuSm[i] == 0UL) zerosSm++;
            }
            Console.WriteLine("    [3a] E/F_1693 (ell=19, r=13, 28,561 probes): GPU={0:F2} ms vs CPU={1:F2} ms ({2:F2}x) | mismatches={3}/{4}, zeros={5}",
                gpuSmMs, swCpuSm.Elapsed.TotalMilliseconds, swCpuSm.Elapsed.TotalMilliseconds / gpuSmMs, misSm, totalSm, zerosSm);
            Check(misSm == 0 && zerosSm > 0, "GPU-3a E/F_1693 ALL 28,561 probes exact match vs CPU (0 mismatches)");

            // (3b) Find smallest prime CM curve E/F_p: y^2=x^3+7 with ell=61, r1=13, r2=31
            // Using Eisenstein product g0 = (4+w)*(6+w)*(9+4w) where N(4+w)=13, N(6+w)=31, N(9+4w)=61!
            // Multiplication in Z[omega] where w^2 + w + 1 = 0:
            // (4+w)*(6+w) = 24 + 10w + w^2 = 23 + 9w;
            // (23+9w)*(9+4w) = 207 + (92+81)w + 36w^2 = 171 + 137w. Verify norm: 171^2 - 171*137 + 137^2 = 24583!
            long gA = 171, gB = 137;
            Assert(gA * gA - gA * gB + gB * gB == 13L * 31L * 61L, "Norm(g0) == 13*31*61");
            long pBig = 0, nBig = 0;
            int cofBig = 0;
            for (int kLim = 1; kLim <= 25 && pBig == 0; kLim++)
            {
                for (int u = -kLim; u <= kLim && pBig == 0; u++)
                {
                    for (int v = -kLim; v <= kLim && pBig == 0; v++)
                    {
                        if (Math.Abs(u) != kLim && Math.Abs(v) != kLim) continue;
                        // alpha = (u + v*w)*(gA + gB*w) = (u*gA - v*gB) + (u*gB + v*gA - v*gB)*w
                        long aU = u * gA - v * gB;
                        long bU = u * gB + v * gA - v * gB;
                        long piA = 1 - aU, piB = -bU;
                        long pCand = piA * piA - piA * piB + piB * piB;
                        if (pCand < 50000 || pCand >= (1L << 24) || pCand % 3 != 1 || pCand % 61 == 1 || pCand % 13 == 1 || pCand % 31 == 1) continue;
                        if (!IsPrimeLong(pCand)) continue;
                        long nCand = 24583L * (u * u - u * v + v * v);
                        // Test 3 points on y^2 = x^3 + 7 mod pCand for [nCand]R == Inf
                        bool okPts = true; int tested = 0;
                        for (long x = 1; x < 200 && tested < 3; x++)
                        {
                            long rhs = ModLong((x * x % pCand) * x + 7, pCand);
                            long y = -1;
                            if (pCand % 4 == 3) { if (PowMod(rhs, (pCand - 1) / 2, pCand) == 1) y = PowMod(rhs, (pCand + 1) / 4, pCand); }
                            else
                            {
                                // Tonelli not needed unless pCand % 4 == 1; check quick Legendre or only accept pCand % 4 == 3!
                                okPts = false; break;
                            }
                            if (y > 0)
                            {
                                tested++;
                                if (!EcMul(nCand, PtAff(x, y), pCand).Inf) { okPts = false; break; }
                            }
                        }
                        if (okPts && tested == 3)
                        {
                            int cf = u * u - u * v + v * v;
                            if (cf % 13 != 0 && cf % 31 != 0 && cf % 61 != 0)
                            {
                                pBig = pCand; nBig = nCand; cofBig = cf;
                            }
                        }
                    }
                }
            }
            Assert(pBig > 0, "Found prime CM curve y^2 = x^3 + 7 with 13*31*61 | #E and gcd(61, p-1)=1");
            long betaBig = FindBetaJ0(pBig);
            Pt P_big = FindPointOfOrderExact(pBig, 7, 61, cofBig * 13 * 31);
            Pt T_bigA = FindPointOfOrderExact(pBig, 7, 13, cofBig * 31 * 61);
            Pt T_bigB = FindPointOfOrderExact(pBig, 7, 31, cofBig * 13 * 61);

            Console.WriteLine("    [3b] Live CM curve E/F_{0}: y^2 = x^3 + 7 (#E = {1} = {2} * 13 * 31 * 61, ell=61):",
                pBig, nBig, cofBig);

            // Blind 5-key CRT recovery using FULL 31^4 = 923,521 + 13^4 = 28,561 probes on RTX 4060 Ti!
            int crtKeysOk = 0;
            double totGpu31Ms = 0.0;
            int mis1kTotal = 0, mis2dTotal = 0;
            long zeros31Key0 = 0;
            int[] testKeys = new int[] { 5, 17, 29, 43, 55 };
            for (int ki = 0; ki < testKeys.Length; ki++)
            {
                int xSecret = testKeys[ki];
                Pt Q_pub = EcMul(xSecret, P_big, pBig); // Solver NEVER sees xSecret!
                WuContext cBigA = WuContext.BuildBlind(pBig, betaBig, P_big, Q_pub, 61, T_bigA, 13);
                WuContext cBigB = WuContext.BuildBlind(pBig, betaBig, P_big, Q_pub, 61, T_bigB, 31);

                double msA, msB;
                ulong[] gA_grid = EvalWuGridOnGpu(fnWuGrid, cBigA, out msA);
                ulong[] gB_grid = EvalWuGridOnGpu(fnWuGrid, cBigB, out msB);
                totGpu31Ms += msB;

                if (ki == 0)
                {
                    for (int i = 0; i < gB_grid.Length; i++) if (gB_grid[i] == 0UL) zeros31Key0++;
                    var rngChk = new Random(6131);
                    for (int t = 0; t < 1000; t++)
                    {
                        int rr0 = rngChk.Next(31), rr1 = rngChk.Next(31), rr2 = rngChk.Next(31), rr3 = rngChk.Next(31);
                        int idx = rr0 + 31 * (rr1 + 31 * (rr2 + 31 * rr3));
                        if (gB_grid[idx] != (ulong)cBigB.Eval1DCpu(rr0, rr1, rr2, rr3)) mis1kTotal++;
                    }
                    for (int t = 0; t < 8; t++)
                    {
                        int rr0 = rngChk.Next(31), rr1 = rngChk.Next(31), rr2 = rngChk.Next(31), rr3 = rngChk.Next(31);
                        int idx = rr0 + 31 * (rr1 + 31 * (rr2 + 31 * rr3));
                        if (gB_grid[idx] != (ulong)cBigB.EvalDirect2D(rr0, rr1, rr2, rr3)) mis2dTotal++;
                    }
                    // Also benchmark 1000 CPU Eval1D calls on ell=61 to report real speedup on 923,521 probes!
                    Stopwatch swCpu1k = Stopwatch.StartNew();
                    long dummy = 0;
                    for (int t = 0; t < 1000; t++) dummy ^= cBigB.Eval1DCpu(t % 31, (t * 3) % 31, (t * 7) % 31, (t * 11) % 31);
                    swCpu1k.Stop();
                    double cpuEst923kMs = swCpu1k.Elapsed.TotalMilliseconds * (gB_grid.Length / 1000.0);
                    Console.WriteLine("         All 31^4 = 923,521 probes on GPU: {0:F2} ms (vs ~{1:F0} ms CPU = {2:F1}x!) | zeros={3}",
                        msB, cpuEst923kMs, cpuEst923kMs / msB, zeros31Key0);
                    Console.WriteLine("         Verification: 1000 random 1D checks={0}/1000 mismatch | 8 direct 2D Kiltz (61^2 terms) checks={1}/8 mismatch",
                        mis1kTotal, mis2dTotal);
                }

                var hA = ExtractHyperplanesFromGrid(gA_grid, 13, 180, 100 + xSecret);
                var hB = ExtractHyperplanesFromGrid(gB_grid, 31, 420, 200 + xSecret);
                int[] spA = HyperplanesToProjectiveSphere(hA, cBigA.LamPsiR, 13);
                int[] spB = HyperplanesToProjectiveSphere(hB, cBigB.LamPsiR, 31);
                var rec = new List<int>();
                if (spA != null && spB != null)
                {
                    for (int s = 0; s <= 61; s++)
                        for (int a = -61; a <= 61; a++)
                            for (int b = -61; b <= 61; b++)
                            {
                                if (s * s + 12 * (a * a + b * b) != 61 * 61) continue;
                                if (ModLong(s * spA[1] - a * spA[0], 13) != 0 || ModLong(s * spA[2] - b * spA[0], 13) != 0 || ModLong(a * spA[2] - b * spA[1], 13) != 0) continue;
                                if (ModLong(s * spB[1] - a * spB[0], 31) != 0 || ModLong(s * spB[2] - b * spB[0], 31) != 0 || ModLong(a * spB[2] - b * spB[1], 31) != 0) continue;
                                long den = ModLong((long)cBigA.Mu * s + 2L * b, 61);
                                if (den == 0) continue;
                                long alpha = ModLong(2L * a, 61) * InvMod(den, 61) % 61;
                                int xRec = (int)ModLong(2L * alpha, 61);
                                if (!rec.Contains(xRec)) rec.Add(xRec);
                            }
                }
                if (rec.Count == 1 && rec[0] == xSecret) crtKeysOk++;

                // Negative control on key 17 (wrong psi(T_r) sign +Inv instead of -Inv breaks sphere CRT -> rejects true key x*=17)
                if (xSecret == 17)
                {
                    int[] badSpA = HyperplanesToProjectiveSphere(hA, (int)ModLong(-cBigA.LamPsiR, 13), 13);
                    bool negFoundTrue = false;
                    if (badSpA != null && spB != null)
                    {
                        for (int s = 0; s <= 61; s++)
                            for (int a = -61; a <= 61; a++)
                                for (int b = -61; b <= 61; b++)
                                {
                                    if (s * s + 12 * (a * a + b * b) != 61 * 61) continue;
                                    if (ModLong(s * badSpA[1] - a * badSpA[0], 13) != 0 || ModLong(s * badSpA[2] - b * badSpA[0], 13) != 0 || ModLong(a * badSpA[2] - b * badSpA[1], 13) != 0) continue;
                                    if (ModLong(s * spB[1] - a * spB[0], 31) != 0 || ModLong(s * spB[2] - b * spB[0], 31) != 0 || ModLong(a * spB[2] - b * spB[1], 31) != 0) continue;
                                    long den = ModLong((long)cBigA.Mu * s + 2L * b, 61);
                                    if (den == 0) continue;
                                    long alpha = ModLong(2L * a, 61) * InvMod(den, 61) % 61;
                                    if ((int)ModLong(2L * alpha, 61) == 17) negFoundTrue = true;
                                }
                    }
                    Check(!negFoundTrue, "GPU-3c Negative control on E/F_" + pBig + " (wrong psi(T_r) sign breaks sphere CRT -> rejects x*=17)");
                }
            }
            Check(mis1kTotal == 0 && mis2dTotal == 0 && zeros31Key0 > 10000,
                string.Format("GPU-3b Large-prime E/F_{0} (ell=61, r2=31, 923,521 GPU probes) 0/1000 1D & 0/8 2D Kiltz mismatches", pBig));
            Check(crtKeysOk == 5,
                string.Format("GPU-3d Blind 2-prime CRT recovery purely from GPU zero-locus grids on E/F_{0}: {1}/5 unique EXACT keys (avg 923k grid = {2:F2} ms)", pBig, crtKeysOk, totGpu31Ms / testKeys.Length));
        }

        public static void Main(string[] args)
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Stopwatch sw = Stopwatch.StartNew();

            CheckCuda(CuInit(0), "cuInit");
            int dev;
            CheckCuda(CuDeviceGet(out dev, 0), "cuDeviceGet");
            byte[] nameBuf = new byte[128];
            CheckCuda(CuDeviceGetName(nameBuf, nameBuf.Length, dev), "cuDeviceGetName");
            string gpuName = Encoding.ASCII.GetString(nameBuf).TrimEnd('\0');

            Console.WriteLine("====================================================================================");
            Console.WriteLine("Exp25 GPU PTX Verification on {0} (nvcuda.dll Driver API, sm_89)", gpuName);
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
                    IntPtr fnFwhtC128, fnMulC128, fnFwhtModP, fnMulModP, fnWuGrid;
                    CheckCuda(CuModuleGetFunction(out fnFwhtC128, mod, "fwht_stage_c128"), "get fwht_stage_c128");
                    CheckCuda(CuModuleGetFunction(out fnMulC128, mod, "c128_mul_scale"), "get c128_mul_scale");
                    CheckCuda(CuModuleGetFunction(out fnFwhtModP, mod, "fwht_stage_modp"), "get fwht_stage_modp");
                    CheckCuda(CuModuleGetFunction(out fnMulModP, mod, "mul_modp"), "get mul_modp");
                    CheckCuda(CuModuleGetFunction(out fnWuGrid, mod, "wu_eval1d_grid_u64"), "get wu_eval1d_grid_u64");

                    RunGpuTest1(fnFwhtC128, fnMulC128);
                    RunGpuTest2(fnFwhtModP, fnMulModP);
                    RunGpuTest3(fnWuGrid);
                }
                finally { CuModuleUnload(mod); }
            }
            finally { CuCtxDestroy(ctx); }

            sw.Stop();
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("GPU SUMMARY ({0}): {1}/{2} checks PASSED in {3:F2} s", gpuName, _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("====================================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
