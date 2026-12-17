// Exp11_RadialWeilAndAmortizedC.cs
// Self-contained verification harness for cross-research breakthroughs across RNS/Fourier,
// GlvNetFwht, and HypercubePolarization:
//   Part A: 1D Radial Damped-Fourier Sphere & Ball Isolation (collapsing windows.tex's
//           (log2 L)^d corner barrier to P = O(d*M) diagonal-absorbed theta calls).
//   Part B: Unconditional Degree-(p-1) Weil-Restriction Obstruction & Norm-Clearing
//           Zero-Support Proof for 4D GLS Frobenius (p in {5,7,11,13} and {13,19,31}).
//   Part C: Theorem C+ Pure-Cross gamma_j = 1 Half-Table Polarization, cutting Theorem C
//           from (2s+1)*4^s to (s+1)*4^s and beating 8^s starting at s = 2.
//
// Compile (C# 5, isolated):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize /r:System.Numerics.dll /out:research\glv_net_fwht\Exp11.exe research\glv_net_fwht\Exp11_RadialWeilAndAmortizedC.cs

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;

namespace GlvNetFwhtResearch
{
    static class Program
    {
        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        // =====================================================================
        // Shared Linear Algebra & Ellipsoid Helpers
        // =====================================================================

        static double[,] CholeskyLower(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                for (int j = 0; j <= i; j++)
                {
                    double sum = M[i, j];
                    for (int k = 0; k < j; k++) sum -= L[i, k] * L[j, k];
                    if (i == j)
                    {
                        if (sum <= 1e-14) throw new Exception("Matrix not PD in CholeskyLower");
                        L[i, j] = Math.Sqrt(sum);
                    }
                    else L[i, j] = sum / L[j, j];
                }
            }
            return L;
        }

        static double[,] InvertMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                inv[i, i] = 1.0;
                for (int j = 0; j < n; j++) a[i, j] = M[i, j];
            }
            det = 1.0;
            for (int col = 0; col < n; col++)
            {
                int piv = col;
                double best = Math.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++)
                {
                    double val = Math.Abs(a[r, col]);
                    if (val > best) { best = val; piv = r; }
                }
                if (best < 1e-15) throw new Exception("Singular matrix");
                if (piv != col)
                {
                    det = -det;
                    for (int c = 0; c < n; c++)
                    {
                        double t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1;
                        double t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                }
                double diag = a[col, col];
                det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    double f = a[r, col];
                    if (Math.Abs(f) > 0.0)
                        for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length;
            int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }

        static void EnumEllipsoidRec(
            double[,] L, double[] shift, double radSq, int idx, double accEnergy, int[] m, Action<int[], double> callback)
        {
            int s = shift.Length;
            double lin = 0.0;
            for (int r = idx + 1; r < s; r++) lin += L[r, idx] * (m[r] + shift[r]);
            double diag = L[idx, idx];
            double rem = radSq - accEnergy;
            if (rem < -1e-12) return;
            if (rem < 0.0) rem = 0.0;
            double halfSpan = Math.Sqrt(rem) / diag;
            double center = -shift[idx] - lin / diag;
            int lo = (int)Math.Ceiling(center - halfSpan - 1e-12);
            int hi = (int)Math.Floor(center + halfSpan + 1e-12);
            for (int val = lo; val <= hi; val++)
            {
                m[idx] = val;
                double diff = diag * (val + shift[idx]) + lin;
                double nextEnergy = accEnergy + diff * diff;
                if (nextEnergy <= radSq + 1e-12)
                {
                    if (idx == 0) callback(m, nextEnergy);
                    else EnumEllipsoidRec(L, shift, radSq, idx - 1, nextEnergy, m, callback);
                }
            }
        }

        static void FwhtDouble(double[] x)
        {
            int n = x.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                {
                    for (int j = 0; j < len; j++)
                    {
                        double u = x[i + j];
                        double v = x[i + j + len];
                        x[i + j] = u + v;
                        x[i + j + len] = u - v;
                    }
                }
            }
        }

        // =====================================================================
        // PART A: 1D Radial Damped-Fourier Sphere & Ball Isolation
        // =====================================================================

        static Complex[] BuildRadialSphereWeights(int P, int M, double alpha)
        {
            Complex[] w = new Complex[P];
            double scale = Math.Exp(alpha * M) / P;
            for (int k = 0; k < P; k++)
            {
                double ang = -2.0 * Math.PI * k * M / P;
                w[k] = new Complex(scale * Math.Cos(ang), scale * Math.Sin(ang));
            }
            return w;
        }

        static Complex[] BuildRadialBallWeights(int P, int M, double alpha)
        {
            Complex[] w = new Complex[P];
            for (int k = 0; k < P; k++)
            {
                double ang = -2.0 * Math.PI * k / P;
                Complex z = new Complex(Math.Exp(alpha) * Math.Cos(ang), Math.Exp(alpha) * Math.Sin(ang));
                w[k] = (Complex.Pow(z, M + 1) - Complex.One) / ((z - Complex.One) * P);
            }
            return w;
        }

        static Complex EvalRadialKernel(Complex[] w, double alpha, int Q)
        {
            int P = w.Length;
            Complex acc = Complex.Zero;
            for (int k = 0; k < P; k++)
            {
                double ang = 2.0 * Math.PI * k * Q / P;
                double damp = Math.Exp(-alpha * Q);
                acc += w[k] * new Complex(damp * Math.Cos(ang), damp * Math.Sin(ang));
            }
            return acc;
        }

        static Complex EvalLatticeTheta(int d, double[,] A, double[,] C, double[] Lvec)
        {
            double[,] Qmat = new double[d, d];
            for (int i = 0; i < d; i++)
                for (int j = 0; j < d; j++)
                    Qmat[i, j] = Math.PI * A[i, j];
            double[,] Lchol = CholeskyLower(Qmat);
            double[] zeroShift = new double[d];
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Lchol, zeroShift, 52.0, delegate(int[] v, double energy)
            {
                double ph = 0.0;
                for (int i = 0; i < d; i++)
                {
                    ph += Lvec[i] * v[i];
                    for (int j = 0; j < d; j++) ph += v[i] * C[i, j] * v[j];
                }
                double ang = 2.0 * Math.PI * ph;
                double amp = Math.Exp(-energy);
                re += amp * Math.Cos(ang);
                im += amp * Math.Sin(ang);
            });
            return new Complex(re, im);
        }

        static void VerifyLatticeRadialIsolation(int d, int M, int P, double alpha, double baseGaussA)
        {
            double[,] A0 = new double[d, d];
            double[,] C0 = new double[d, d];
            double[] Lvec = new double[d];
            for (int i = 0; i < d; i++)
            {
                A0[i, i] = baseGaussA + 0.004 * i;
                C0[i, i] = 0.13 + 0.07 * i;
                Lvec[i] = -0.19 + 0.11 * i;
                for (int j = i + 1; j < d; j++)
                {
                    A0[i, j] = A0[j, i] = 0.003 / (1 + j - i);
                    C0[i, j] = C0[j, i] = (((i + j) % 2 == 0) ? 1.0 : -1.0) * 0.09 / (1 + j - i);
                }
            }

            // Brute-force exact lattice sums on sphere ||v||^2 == M and ball ||v||^2 <= M
            double[,] Qb = new double[d, d];
            for (int i = 0; i < d; i++) Qb[i, i] = 1.0;
            double[,] Lb = CholeskyLower(Qb);
            Complex bruteSphere = Complex.Zero;
            Complex bruteBall = Complex.Zero;
            EnumEllipsoid(Lb, new double[d], M + 0.5, delegate(int[] v, double sqNorm)
            {
                int qInt = 0;
                for (int i = 0; i < d; i++) qInt += v[i] * v[i];
                if (qInt > M) return;
                double qEnergy = 0.0;
                double ph = 0.0;
                for (int i = 0; i < d; i++)
                {
                    ph += Lvec[i] * v[i];
                    for (int j = 0; j < d; j++)
                    {
                        qEnergy += v[i] * A0[i, j] * v[j];
                        ph += v[i] * C0[i, j] * v[j];
                    }
                }
                Complex term = Math.Exp(-Math.PI * qEnergy) * new Complex(Math.Cos(2.0 * Math.PI * ph), Math.Sin(2.0 * Math.PI * ph));
                bruteBall += term;
                if (qInt == M) bruteSphere += term;
            });

            Complex[] wSph = BuildRadialSphereWeights(P, M, alpha);
            Complex[] wBall = BuildRadialBallWeights(P, M, alpha);
            Complex radialSphere = Complex.Zero;
            Complex radialBall = Complex.Zero;
            double[,] Ak = new double[d, d];
            double[,] Ck = new double[d, d];
            for (int k = 0; k < P; k++)
            {
                for (int i = 0; i < d; i++)
                    for (int j = 0; j < d; j++)
                    {
                        Ak[i, j] = A0[i, j] + (i == j ? alpha / Math.PI : 0.0);
                        Ck[i, j] = C0[i, j] + (i == j ? (double)k / P : 0.0);
                    }
                Complex tk = EvalLatticeTheta(d, Ak, Ck, Lvec);
                radialSphere += wSph[k] * tk;
                radialBall += wBall[k] * tk;
            }

            double errSph = Complex.Abs(radialSphere - bruteSphere) / Math.Max(1.0, Complex.Abs(bruteSphere));
            double errBall = Complex.Abs(radialBall - bruteBall) / Math.Max(1.0, Complex.Abs(bruteBall));
            Assert(errSph < 1e-11, string.Format(CultureInfo.InvariantCulture, "d={0} sphere mismatch: {1:E3}", d, errSph));
            Assert(errBall < 1e-11, string.Format(CultureInfo.InvariantCulture, "d={0} ball mismatch: {1:E3}", d, errBall));
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "  Lattice d={0}, M={1,2}, P={2,3}, alpha={3:F3}: |sph-brute|={4:E3} | |ball-brute|={5:E3} -> PASS",
                d, M, P, alpha, errSph, errBall));
        }

        static void RunPartA()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART A: 1D RADIAL DAMPED-FOURIER SPHERE & BALL ISOLATION (windows.tex CORNER COLLAPSE)");
            Console.WriteLine("====================================================================================");

            // 1. Exact integer isolation across Q in [0..P-1]
            int P0 = 128, M0 = 16;
            double a0 = 0.05;
            Complex[] wS = BuildRadialSphereWeights(P0, M0, a0);
            Complex[] wB = BuildRadialBallWeights(P0, M0, a0);
            double errTargetSph = Complex.Abs(EvalRadialKernel(wS, a0, M0) - 1.0);
            double maxOffSph = 0.0, maxInBall = 0.0, maxOutBall = 0.0;
            for (int Q = 0; Q < P0; Q++)
            {
                double eS = Complex.Abs(EvalRadialKernel(wS, a0, Q) - (Q == M0 ? 1.0 : 0.0));
                if (Q != M0) maxOffSph = Math.Max(maxOffSph, eS);
                double eB = Complex.Abs(EvalRadialKernel(wB, a0, Q) - (Q <= M0 ? 1.0 : 0.0));
                if (Q <= M0) maxInBall = Math.Max(maxInBall, eB);
                else maxOutBall = Math.Max(maxOutBall, eB);
            }
            Assert(errTargetSph < 1e-13 && maxOffSph < 1e-13, "Sphere exact isolation failed");
            Assert(maxInBall < 1e-13 && maxOutBall < 1e-13, "Ball exact isolation failed");
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "[PASS] Exact Q in [0,{0}] isolation (M={1}, alpha={2}): |F_sph(M)-1|={3:E2}, off={4:E2}, ball(in/out)={5:E2}/{6:E2}",
                P0 - 1, M0, a0, errTargetSph, maxOffSph, maxInBall, maxOutBall));

            // 2. End-to-end diagonal-absorbed theta sums vs brute-force integer spheres & balls
            VerifyLatticeRadialIsolation(2, 16, 192, 0.05, 0.04);
            VerifyLatticeRadialIsolation(4, 10, 192, 0.06, 0.05);

            // 3. High-dimensional tail & conditioning table (M = 256, L = 256, K = log2 L = 8, P = 24*M = 6144)
            int Mhi = 256, Lhi = 256, Khi = 8, Phi = 24 * Mhi;
            double ahi = 0.03;
            Complex[] wShi = BuildRadialSphereWeights(Phi, Mhi, ahi);
            Complex[] wBhi = BuildRadialBallWeights(Phi, Mhi, ahi);
            double l1Sph = 0.0, l1Ball = 0.0;
            for (int k = 0; k < Phi; k++) { l1Sph += Complex.Abs(wShi[k]); l1Ball += Complex.Abs(wBhi[k]); }
            double theta3 = 1.0;
            for (int n = 1; n <= 60; n++) theta3 += 2.0 * Math.Exp(-0.5 * ahi * n * n);

            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nScaling at M={0}, L={1} (8^{{d}} box corners vs P={2} radial terms, alpha={3}, e^(alpha*M)={4:F1}, L1_sph={5:F1}, L1_ball={6:F1}):",
                Mhi, Lhi, Phi, ahi, Math.Exp(ahi * Mhi), l1Sph, l1Ball));
            Console.WriteLine("   d | Radial P | Box (log2 L)^d | Ratio (Box/P) | Inf-lattice Z^d tail bound exp(aM - aP/2)*theta3^d");
            Console.WriteLine("-----+----------+----------------+---------------+----------------------------------------------------");
            int[] ds = new int[] { 2, 4, 8, 14 };
            foreach (int dv in ds)
            {
                double box = Math.Pow(Khi, dv);
                double tailLog = ahi * Mhi - 0.5 * ahi * Phi + dv * Math.Log(theta3);
                double tail = Math.Exp(tailLog);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,8} | {2,14:E2} | {3,12:E2}x | {4:E3} (log_e = {5:F2})",
                    dv, Phi, box, box / Phi, tail, tailLog));
            }
            Console.WriteLine("[NOTE] Scope: Applies to radial L2-sphere/ball isolation (+ O(log L) sequential 1D search), not simultaneous sharp d-cubes.");
        }

        // =====================================================================
        // PART B: 4D GLS Weil-Restriction Degree-(p-1) & Norm-Clearing Obstruction
        // =====================================================================

        static long PowModLong(long b, long e, long mod)
        {
            b %= mod; if (b < 0) b += mod;
            long res = 1;
            while (e > 0)
            {
                if ((e & 1) == 1) res = (res * b) % mod;
                b = (b * b) % mod;
                e >>= 1;
            }
            return res;
        }

        public struct Fp2
        {
            public readonly long A, B, P, NonRes;
            public Fp2(long a, long b, long p, long nr)
            {
                P = p; NonRes = nr;
                a %= p; if (a < 0) a += p;
                b %= p; if (b < 0) b += p;
                A = a; B = b;
            }
            public static Fp2 Zero(long p, long nr) { return new Fp2(0, 0, p, nr); }
            public static Fp2 One(long p, long nr) { return new Fp2(1, 0, p, nr); }
            public static Fp2 FromLong(long v, long p, long nr) { return new Fp2(v, 0, p, nr); }
            public Fp2 Neg() { return new Fp2(-A, -B, P, NonRes); }
            public static Fp2 Add(Fp2 x, Fp2 y) { return new Fp2(x.A + y.A, x.B + y.B, x.P, x.NonRes); }
            public static Fp2 Sub(Fp2 x, Fp2 y) { return new Fp2(x.A - y.A, x.B - y.B, x.P, x.NonRes); }
            public static Fp2 Mul(Fp2 x, Fp2 y)
            {
                long a = (x.A * y.A + (x.B * y.B % x.P) * x.NonRes) % x.P;
                long b = (x.A * y.B + x.B * y.A) % x.P;
                return new Fp2(a, b, x.P, x.NonRes);
            }
            public static Fp2 Scale(long s, Fp2 x) { s %= x.P; return new Fp2(s * x.A, s * x.B, x.P, x.NonRes); }
            public Fp2 Frob() { return new Fp2(A, -B, P, NonRes); }
            public long WeilNorm()
            {
                long n = (A * A - (B * B % P) * NonRes) % P;
                return n < 0 ? n + P : n;
            }
            public bool IsZero() { return A == 0 && B == 0; }
            public bool Eq(Fp2 o) { return A == o.A && B == o.B; }
            public static Fp2 PowInt(Fp2 x, long e)
            {
                long ord = x.P * x.P - 1;
                long ee = ((e % ord) + ord) % ord;
                if (ee == 0) return x.IsZero() ? Zero(x.P, x.NonRes) : One(x.P, x.NonRes);
                Fp2 res = One(x.P, x.NonRes), cur = x;
                while (ee > 0)
                {
                    if ((ee & 1) == 1) res = Mul(res, cur);
                    cur = Mul(cur, cur);
                    ee >>= 1;
                }
                return res;
            }
            public Fp2 Inv()
            {
                long norm = WeilNorm();
                if (norm == 0) throw new DivideByZeroException("Fp2 inverse of 0");
                long invNorm = PowModLong(norm, P - 2, P);
                return new Fp2(A * invNorm, -B * invNorm, P, NonRes);
            }
        }

        public struct Pt2
        {
            public bool Inf;
            public Fp2 X, Y;
            public static Pt2 Infinity(long p, long nr) { Pt2 t = new Pt2(); t.Inf = true; t.X = Fp2.Zero(p, nr); t.Y = t.X; return t; }
            public static Pt2 Aff(Fp2 x, Fp2 y) { Pt2 t = new Pt2(); t.Inf = false; t.X = x; t.Y = y; return t; }
            public bool Eq(Pt2 o) { if (Inf && o.Inf) return true; if (Inf != o.Inf) return false; return X.Eq(o.X) && Y.Eq(o.Y); }
        }

        public class CurveFp2
        {
            public readonly long P, NonRes;
            public readonly Fp2 A6, B6;
            public CurveFp2(long p, long nr, Fp2 a6) { P = p; NonRes = nr; A6 = a6; B6 = Fp2.Scale(4, a6); }
            public Pt2 Neg(Pt2 pt) { return pt.Inf ? pt : Pt2.Aff(pt.X, pt.Y.Neg()); }
            public Pt2 Add(Pt2 P1, Pt2 P2)
            {
                if (P1.Inf) return P2; if (P2.Inf) return P1;
                if (P1.X.Eq(P2.X))
                {
                    if (!P1.Y.Eq(P2.Y) || P1.Y.IsZero()) return Pt2.Infinity(P, NonRes);
                    Fp2 lam = Fp2.Mul(Fp2.Scale(3, Fp2.Mul(P1.X, P1.X)), Fp2.Scale(2, P1.Y).Inv());
                    Fp2 x3 = Fp2.Sub(Fp2.Mul(lam, lam), Fp2.Scale(2, P1.X));
                    Fp2 y3 = Fp2.Sub(Fp2.Mul(lam, Fp2.Sub(P1.X, x3)), P1.Y);
                    return Pt2.Aff(x3, y3);
                }
                Fp2 lam2 = Fp2.Mul(Fp2.Sub(P2.Y, P1.Y), Fp2.Sub(P2.X, P1.X).Inv());
                Fp2 x3b = Fp2.Sub(Fp2.Sub(Fp2.Mul(lam2, lam2), P1.X), P2.X);
                Fp2 y3b = Fp2.Sub(Fp2.Mul(lam2, Fp2.Sub(P1.X, x3b)), P1.Y);
                return Pt2.Aff(x3b, y3b);
            }
            public Pt2 Mul(long k, Pt2 pt)
            {
                if (k < 0) { pt = Neg(pt); k = -k; }
                Pt2 acc = Pt2.Infinity(P, NonRes), cur = pt;
                while (k > 0) { if ((k & 1) == 1) acc = Add(acc, cur); cur = Add(cur, cur); k >>= 1; }
                return acc;
            }
        }

        public struct VecKey : IEquatable<VecKey>
        {
            public readonly int[] V;
            private readonly int _hash;
            public VecKey(int[] v)
            {
                V = (int[])v.Clone();
                unchecked { int h = 17; for (int i = 0; i < V.Length; i++) h = h * 31 + V[i]; _hash = h; }
            }
            public bool Equals(VecKey o)
            {
                if (V.Length != o.V.Length) return false;
                for (int i = 0; i < V.Length; i++) if (V[i] != o.V[i]) return false;
                return true;
            }
            public override bool Equals(object o) { return o is VecKey && Equals((VecKey)o); }
            public override int GetHashCode() { return _hash; }
        }

        public class NetFp2
        {
            public readonly CurveFp2 E;
            public readonly Pt2[] Bases;
            public readonly int S;
            private readonly Dictionary<VecKey, Fp2> _wCache = new Dictionary<VecKey, Fp2>();
            private readonly Dictionary<VecKey, Fp2> _wConfCache = new Dictionary<VecKey, Fp2>();
            private readonly long[][] _binom;

            public NetFp2(CurveFp2 e, Pt2[] bases)
            {
                E = e; Bases = bases; S = bases.Length;
                _binom = new long[64][];
                for (int n = 0; n < 64; n++)
                {
                    _binom[n] = new long[n + 1]; _binom[n][0] = 1; _binom[n][n] = 1;
                    for (int k = 1; k < n; k++) _binom[n][k] = (_binom[n - 1][k - 1] + _binom[n - 1][k]) % e.P;
                }
            }

            private Fp2 Det(Fp2[,] mat, int n)
            {
                Fp2 d = Fp2.One(E.P, E.NonRes);
                for (int i = 0; i < n; i++)
                {
                    int piv = -1;
                    for (int j = i; j < n; j++) if (!mat[j, i].IsZero()) { piv = j; break; }
                    if (piv < 0) return Fp2.Zero(E.P, E.NonRes);
                    if (piv != i) { for (int c = 0; c < n; c++) { Fp2 tmp = mat[i, c]; mat[i, c] = mat[piv, c]; mat[piv, c] = tmp; } d = d.Neg(); }
                    d = Fp2.Mul(d, mat[i, i]);
                    Fp2 inv = mat[i, i].Inv();
                    for (int j = i + 1; j < n; j++)
                    {
                        if (mat[j, i].IsZero()) continue;
                        Fp2 u = Fp2.Mul(mat[j, i], inv);
                        for (int c = i + 1; c < n; c++) mat[j, c] = Fp2.Sub(mat[j, c], Fp2.Mul(u, mat[i, c]));
                    }
                }
                return d;
            }

            public Fp2 WConfluent(int[] v)
            {
                VecKey key = new VecKey(v); Fp2 cached;
                if (_wConfCache.TryGetValue(key, out cached)) return cached;
                int u = 0; for (int i = 0; i < S; i++) u += Math.Abs(v[i]);
                if (u == 0) { _wConfCache[key] = Fp2.Zero(E.P, E.NonRes); return Fp2.Zero(E.P, E.NonRes); }
                Fp2[,] M = new Fp2[u, u];
                for (int r = 0; r < u; r++) for (int c = 0; c < u; c++) M[r, c] = Fp2.Zero(E.P, E.NonRes);
                Fp2 z = Fp2.One(E.P, E.NonRes);
                int rowIdx = 0;
                for (int i = 0; i < S; i++)
                {
                    int vi = v[i]; if (vi == 0) continue;
                    Fp2 x = Bases[i].X, y = Bases[i].Y;
                    int m = Math.Abs(vi), eps = vi > 0 ? 1 : -1, h = m * (m - 1) / 2;
                    Fp2 zyx = Fp2.Scale(2, y);
                    int restAbs = 0; for (int j = i + 1; j < S; j++) restAbs += Math.Abs(v[j]);
                    if ((h & 1) == 1) z = z.Neg();
                    if (eps == -1 && ((m * u + m * restAbs) & 1) == 1) z = z.Neg();
                    z = Fp2.Mul(z, Fp2.PowInt(Fp2.Scale(-eps, zyx), h));
                    for (int j = i + 1; j < S; j++)
                        if ((long)v[j] * vi > 0) z = Fp2.Mul(z, Fp2.PowInt(Fp2.Sub(Bases[j].X, x).Inv(), (long)m * Math.Abs(v[j])));
                    Fp2[] b = new Fp2[m]; b[0] = (eps == 1) ? y : y.Neg();
                    Fp2 epsZInv = Fp2.Scale(eps, zyx).Inv();
                    for (int d = 1; d < m; d++)
                    {
                        Fp2 nd = Fp2.Zero(E.P, E.NonRes);
                        if (d == 1) nd = Fp2.Scale(3, Fp2.Mul(x, x));
                        else if (d == 2) nd = Fp2.Scale(3, x);
                        else if (d == 3) nd = Fp2.One(E.P, E.NonRes);
                        Fp2 conv = Fp2.Zero(E.P, E.NonRes);
                        for (int j = 1; j < d; j++) conv = Fp2.Add(conv, Fp2.Mul(b[j], b[d - j]));
                        b[d] = Fp2.Mul(Fp2.Sub(nd, conv), epsZInv);
                    }
                    Fp2[] xPow = new Fp2[u + 2]; xPow[0] = Fp2.One(E.P, E.NonRes);
                    for (int k = 1; k < xPow.Length; k++) xPow[k] = Fp2.Mul(xPow[k - 1], x);
                    for (int d = 0; d < m; d++)
                    {
                        M[rowIdx, 0] = (d == 0) ? Fp2.One(E.P, E.NonRes) : Fp2.Zero(E.P, E.NonRes);
                        for (int j = 2; j <= u; j++)
                        {
                            Fp2 val = Fp2.Zero(E.P, E.NonRes);
                            if ((j & 1) == 0) { int n = j / 2; if (d <= n) val = Fp2.Scale(_binom[n][d], xPow[n - d]); }
                            else
                            {
                                int n = (j - 3) / 2;
                                for (int l = 0; l <= d; l++)
                                    if (d - l <= n) val = Fp2.Add(val, Fp2.Mul(b[l], Fp2.Scale(_binom[n][d - l], xPow[n - (d - l)])));
                            }
                            M[rowIdx, j - 1] = val;
                        }
                        rowIdx++;
                    }
                }
                Fp2 ans = Fp2.Mul(Det(M, u), z); _wConfCache[key] = ans; return ans;
            }

            private static int[] AddV(int[] a, int[] b) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] + b[i]; return c; }
            private static int[] SubV(int[] a, int[] b) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] - b[i]; return c; }
            private static int[] Div2(int[] a) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] / 2; return c; }
            private static int L1(int[] a) { int s = 0; for (int i = 0; i < a.Length; i++) s += Math.Abs(a[i]); return s; }

            private int[] ChooseStepMod2(int[] v, int norm)
            {
                int[] parity = new int[S]; bool allEven = true;
                for (int i = 0; i < S; i++) { parity[i] = (v[i] & 1) != 0 ? 1 : 0; if (parity[i] != 0) allEven = false; }
                if (allEven) { int[] b = new int[S]; b[0] = 2; return (4 < norm) ? b : null; }
                int[] baseB = new int[S]; List<int> oddIdx = new List<int>();
                for (int i = 0; i < S; i++) if (parity[i] == 1) { baseB[i] = v[i] >= 0 ? 1 : -1; oddIdx.Add(i); }
                if (L1(baseB) + 2 < norm && !WConfluent(baseB).IsZero()) return baseB;
                int numMasks = 1 << oddIdx.Count;
                for (int mask = 1; mask < numMasks; mask++)
                {
                    int[] cand = (int[])baseB.Clone();
                    for (int bit = 0; bit < oddIdx.Count; bit++) if ((mask & (1 << bit)) != 0) cand[oddIdx[bit]] = -cand[oddIdx[bit]];
                    if (L1(cand) + 2 < norm && L1(cand) <= 12 && !WConfluent(cand).IsZero()) return cand;
                }
                return null;
            }

            public Fp2 W(int[] v)
            {
                VecKey key = new VecKey(v); Fp2 cached;
                if (_wCache.TryGetValue(key, out cached)) return cached;
                int uNorm = L1(v);
                if (uNorm == 0) { _wCache[key] = Fp2.Zero(E.P, E.NonRes); return Fp2.Zero(E.P, E.NonRes); }
                if (uNorm <= Math.Max(8, S + 4)) { Fp2 d = WConfluent(v); _wCache[key] = d; return d; }
                int[] b = ChooseStepMod2(v, uNorm);
                if (b == null || L1(b) + 2 >= uNorm) { Fp2 d = WConfluent(v); _wCache[key] = d; return d; }
                Fp2 Wb = W(b);
                int[] u = Div2(AddV(v, b)), w = Div2(SubV(v, b)), e = new int[S]; e[0] = 1;
                Fp2 t1 = Fp2.Mul(Fp2.Mul(W(AddV(u, e)), W(SubV(u, e))), Fp2.Mul(W(w), W(w)));
                Fp2 t2 = Fp2.Mul(Fp2.Mul(W(AddV(w, e)), W(SubV(w, e))), Fp2.Mul(W(u), W(u)));
                Fp2 ans = Fp2.Mul(Fp2.Sub(t1, t2), Wb.Inv()); _wCache[key] = ans; return ans;
            }

            public Fp2 Xval(int[] v)
            {
                int[] e = new int[S]; e[0] = 1; Fp2 Wv = W(v);
                return Fp2.Sub(Fp2.Mul(Bases[0].X, Fp2.Mul(Wv, Wv)), Fp2.Mul(W(AddV(v, e)), W(SubV(v, e))));
            }

            public Fp2 Cval(long b, int[] v)
            {
                Fp2 X = Xval(v), Wv = W(v), L = Fp2.Mul(Wv, Wv);
                Dictionary<int, Fp2> cache = new Dictionary<int, Fp2>();
                Fp2 F = Fp2.Add(Fp2.Scale(4, Fp2.Mul(X, Fp2.Mul(X, X))), Fp2.Mul(E.B6, Fp2.Mul(L, Fp2.Mul(L, L))));
                return EvalP((int)b, X, L, Fp2.Mul(F, F), cache);
            }

            private Fp2 EvalP(int m, Fp2 X, Fp2 L, Fp2 F2, Dictionary<int, Fp2> cache)
            {
                Fp2 val; if (cache.TryGetValue(m, out val)) return val;
                Fp2 res, X2 = Fp2.Mul(X, X), L2 = Fp2.Mul(L, L);
                if (m == 1 || m == 2) res = Fp2.One(E.P, E.NonRes);
                else if (m == 3) res = Fp2.Add(Fp2.Scale(3, Fp2.Mul(X2, X2)), Fp2.Scale(3, Fp2.Mul(E.B6, Fp2.Mul(X, Fp2.Mul(L2, L)))));
                else if (m == 4)
                {
                    Fp2 X3 = Fp2.Mul(X2, X), X6 = Fp2.Mul(X3, X3), L3 = Fp2.Mul(L2, L), L6 = Fp2.Mul(L3, L3);
                    res = Fp2.Sub(Fp2.Add(Fp2.Scale(2, X6), Fp2.Scale(10, Fp2.Mul(E.B6, Fp2.Mul(X3, L3)))), Fp2.Mul(Fp2.Mul(E.B6, E.B6), L6));
                }
                else if ((m & 1) == 1)
                {
                    int k = (m - 1) / 2; Fp2 pk = EvalP(k, X, L, F2, cache), pkp1 = EvalP(k + 1, X, L, F2, cache);
                    Fp2 tA = Fp2.Mul(EvalP(k + 2, X, L, F2, cache), Fp2.Mul(pk, Fp2.Mul(pk, pk)));
                    Fp2 tB = Fp2.Mul(EvalP(k - 1, X, L, F2, cache), Fp2.Mul(pkp1, Fp2.Mul(pkp1, pkp1)));
                    res = ((k & 1) == 0) ? Fp2.Sub(Fp2.Mul(F2, tA), tB) : Fp2.Sub(tA, Fp2.Mul(F2, tB));
                }
                else
                {
                    int k = m / 2;
                    Fp2 tA = Fp2.Mul(EvalP(k + 2, X, L, F2, cache), Fp2.Mul(EvalP(k - 1, X, L, F2, cache), EvalP(k - 1, X, L, F2, cache)));
                    Fp2 tB = Fp2.Mul(EvalP(k - 2, X, L, F2, cache), Fp2.Mul(EvalP(k + 1, X, L, F2, cache), EvalP(k + 1, X, L, F2, cache)));
                    res = Fp2.Mul(EvalP(k, X, L, F2, cache), Fp2.Sub(tA, tB));
                }
                cache[m] = res; return res;
            }
        }

        static int[] BuildOddChain(long targetAbs, int maxStep)
        {
            List<int> A = new List<int>(); A.Add(0); int cur = 0;
            while (cur < targetAbs)
            {
                long rem = targetAbs - cur; int step;
                if (rem <= maxStep && (rem & 1) == 1) step = (int)rem;
                else if ((rem & 1) == 0) { step = (int)Math.Min(maxStep, rem - 1); if ((step & 1) == 0) step--; }
                else { step = (int)Math.Min(maxStep, rem - 2); if ((step & 1) == 0) step--; if (step < 1) step = 1; }
                cur += step; A.Add(cur);
            }
            return A.ToArray();
        }
        static int[] AddVecInt(int[] a, int[] b) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] + b[i]; return c; }
        static int[] ScaleVecInt(int k, int[] a) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = k * a[i]; return c; }
        static long ComputeDv(int[] v)
        {
            long s2 = 0, cr = 0;
            for (int i = 0; i < v.Length; i++) { s2 += (long)v[i] * v[i]; for (int j = i + 1; j < v.Length; j++) cr += (long)v[i] * v[j]; }
            return s2 - cr;
        }

        static bool SolveVandermondeDegree(long p, long nr, int maxDeg, out int rankOut, out int nColsOut)
        {
            List<int[]> exps = new List<int[]>();
            for (int i = 0; i <= maxDeg; i++)
                for (int j = 0; j <= maxDeg - i; j++)
                    exps.Add(new int[] { i, j });
            nColsOut = exps.Count;
            int nRows = (int)(p * p - 1);
            Fp2[,] aug = new Fp2[nRows, nColsOut + 1];

            int row = 0;
            for (long w0 = 0; w0 < p; w0++)
                for (long w1 = 0; w1 < p; w1++)
                {
                    if (w0 == 0 && w1 == 0) continue;
                    Fp2 z = new Fp2(w0, w1, p, nr);
                    Fp2 rhs = Fp2.Mul(z.Frob(), z.Inv()); // (w0 - w1 u)/(w0 + w1 u)
                    long[] p0 = new long[maxDeg + 1]; p0[0] = 1;
                    long[] p1 = new long[maxDeg + 1]; p1[0] = 1;
                    for (int e = 1; e <= maxDeg; e++) { p0[e] = (p0[e - 1] * w0) % p; p1[e] = (p1[e - 1] * w1) % p; }
                    for (int c = 0; c < nColsOut; c++)
                    {
                        long mon = (p0[exps[c][0]] * p1[exps[c][1]]) % p;
                        aug[row, c] = Fp2.FromLong(mon, p, nr);
                    }
                    aug[row, nColsOut] = rhs;
                    row++;
                }

            int r = 0;
            int[] pivCol = new int[nRows];
            for (int i = 0; i < nRows; i++) pivCol[i] = -1;
            for (int c = 0; c < nColsOut && r < nRows; c++)
            {
                int piv = -1;
                for (int rr = r; rr < nRows; rr++) if (!aug[rr, c].IsZero()) { piv = rr; break; }
                if (piv < 0) continue;
                if (piv != r)
                {
                    for (int cc = 0; cc <= nColsOut; cc++) { Fp2 tmp = aug[r, cc]; aug[r, cc] = aug[piv, cc]; aug[piv, cc] = tmp; }
                }
                Fp2 inv = aug[r, c].Inv();
                for (int cc = c; cc <= nColsOut; cc++) aug[r, cc] = Fp2.Mul(aug[r, cc], inv);
                for (int rr = 0; rr < nRows; rr++)
                {
                    if (rr == r || aug[rr, c].IsZero()) continue;
                    Fp2 f = aug[rr, c];
                    for (int cc = c; cc <= nColsOut; cc++) aug[rr, cc] = Fp2.Sub(aug[rr, cc], Fp2.Mul(f, aug[r, cc]));
                }
                pivCol[r] = c;
                r++;
            }
            rankOut = r;
            for (int rr = r; rr < nRows; rr++)
            {
                if (!aug[rr, nColsOut].IsZero()) return false; // INCONSISTENT
            }
            // Verify extracted polynomial on all nRows points
            Fp2[] coeffs = new Fp2[nColsOut];
            for (int c = 0; c < nColsOut; c++) coeffs[c] = Fp2.Zero(p, nr);
            for (int rr = 0; rr < r; rr++) coeffs[pivCol[rr]] = aug[rr, nColsOut];
            for (long w0 = 0; w0 < p; w0++)
                for (long w1 = 0; w1 < p; w1++)
                {
                    if (w0 == 0 && w1 == 0) continue;
                    Fp2 z = new Fp2(w0, w1, p, nr);
                    Fp2 target = Fp2.Mul(z.Frob(), z.Inv());
                    Fp2 val = Fp2.Zero(p, nr);
                    long[] p0 = new long[maxDeg + 1]; p0[0] = 1;
                    long[] p1 = new long[maxDeg + 1]; p1[0] = 1;
                    for (int e = 1; e <= maxDeg; e++) { p0[e] = (p0[e - 1] * w0) % p; p1[e] = (p1[e - 1] * w1) % p; }
                    for (int c = 0; c < nColsOut; c++)
                    {
                        long mon = (p0[exps[c][0]] * p1[exps[c][1]]) % p;
                        val = Fp2.Add(val, Fp2.Scale(mon, coeffs[c]));
                    }
                    if (!val.Eq(target)) return false;
                }
            return true;
        }

        static void RunPartB()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART B: UNCONDITIONAL DEGREE-(p-1) WEIL-RESTRICTION & NORM-CLEARING OBSTRUCTION");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  B1. Clearing W_u or N(W_u) on 4D GLS curves (kills 100% of Omega_GLS relations):");
            Console.WriteLine("   p |    r | a=(a1,a2,a3,a4)    | Omega_GLS hits (k=1..r) | N(W_u)*Omega_GLS hits | status");
            Console.WriteLine("-----+------+--------------------+-------------------------+-----------------------+-------");

            long[] glsPs = new long[] { 13, 19, 31 };
            foreach (long p in glsPs)
            {
                long nr = 2; while (PowModLong(nr, (p - 1) / 2, p) == 1) nr++;
                Fp2 mu = Fp2.Zero(p, nr);
                for (long a0 = 1; a0 < p; a0++)
                {
                    Fp2 cand = new Fp2(a0, 1, p, nr);
                    if (!Fp2.PowInt(cand, (p * p - 1) / 2).Eq(Fp2.One(p, nr))) { mu = cand; break; }
                }
                CurveFp2 E = new CurveFp2(p, nr, Fp2.Scale(7, Fp2.Mul(mu, Fp2.Mul(mu, mu))));
                long beta = 2; while ((beta * beta + beta + 1) % p != 0) beta++;
                Fp2 beta2 = Fp2.FromLong(beta, p, nr);
                Fp2 cx = Fp2.PowInt(mu, 1 - p), cy = Fp2.PowInt(mu, 3 * (1 - p) / 2), alphaPsi = Fp2.PowInt(mu, (1 - p) / 2);

                Dictionary<long, List<Fp2>> sq = new Dictionary<long, List<Fp2>>();
                for (long x0 = 0; x0 < p; x0++) for (long x1 = 0; x1 < p; x1++)
                {
                    Fp2 y = new Fp2(x0, x1, p, nr); Fp2 y2 = Fp2.Mul(y, y);
                    long key = y2.A * p + y2.B; if (!sq.ContainsKey(key)) sq[key] = new List<Fp2>(); sq[key].Add(y);
                }
                List<Pt2> pts = new List<Pt2>();
                for (long x0 = 0; x0 < p; x0++) for (long x1 = 0; x1 < p; x1++)
                {
                    Fp2 x = new Fp2(x0, x1, p, nr); Fp2 rhs = Fp2.Add(Fp2.Mul(x, Fp2.Mul(x, x)), E.A6);
                    List<Fp2> ys; if (sq.TryGetValue(rhs.A * p + rhs.B, out ys)) foreach (Fp2 y in ys) pts.Add(Pt2.Aff(x, y));
                }
                long N2 = pts.Count + 1, r = (p == 19) ? 97 : N2, cof = N2 / r;
                Pt2 G = Pt2.Infinity(p, nr);
                foreach (Pt2 pt in pts) { Pt2 c = E.Mul(cof, pt); if (!c.Inf && !c.X.IsZero()) { G = c; break; } }

                Pt2 phiG = Pt2.Aff(Fp2.Mul(beta2, G.X), G.Y);
                Pt2 psiG = Pt2.Aff(Fp2.Mul(cx, G.X.Frob()), Fp2.Mul(cy, G.Y.Frob()));
                Pt2 phiPsiG = Pt2.Aff(Fp2.Mul(beta2, psiG.X), psiG.Y);

                long lamPhi = -1, lamPsi = -1; Pt2 cur = Pt2.Infinity(p, nr);
                for (long k = 0; k < r; k++) { if (cur.Eq(phiG)) lamPhi = k; if (cur.Eq(psiG)) lamPsi = k; cur = E.Add(cur, G); }
                int[] bestA = null; int bestL1 = 99999;
                for (int a1 = 1; a1 <= 9; a1 += 2) for (int a2 = -9; a2 <= 9; a2 += 2)
                for (int a3 = -9; a3 <= 9; a3 += 2) for (int a4 = -9; a4 <= 9; a4 += 2)
                {
                    if ((a1 + a2 * lamPhi + a3 * lamPsi + a4 * ((lamPhi * lamPsi) % r)) % r == 0)
                    {
                        int l1 = Math.Abs(a1) + Math.Abs(a2) + Math.Abs(a3) + Math.Abs(a4);
                        if (l1 < bestL1) { bestL1 = l1; bestA = new int[] { a1, a2, a3, a4 }; }
                    }
                }
                int[][] chains = new int[4][];
                for (int m = 0; m < 4; m++) chains[m] = BuildOddChain(Math.Abs(bestA[m]), 5);
                NetFp2 glsNet = new NetFp2(E, new Pt2[] { G, phiG, psiG, phiPsiG });

                int omHits = 0, clearedHits = 0;
                for (int k = 1; k <= r; k++)
                {
                    int T = 0; for (int m = 0; m < 4; m++) T += chains[m].Length - 1;
                    int[][] dir = new int[4][];
                    for (int m = 0; m < 4; m++) { dir[m] = new int[4]; dir[m][m] = k; }
                    int[] e1 = new int[] { 1, 0, 0, 0 };
                    int[][] Ps = new int[T + 1][]; int[] Qacc = new int[4]; int pos = 0;
                    for (int m = 0; m < 4; m++)
                    {
                        int sig = bestA[m] >= 0 ? 1 : -1, tm = chains[m].Length - 1, st = (m == 0) ? 0 : 1;
                        for (int idx = st; idx <= tm; idx++) Ps[pos++] = AddVecInt(AddVecInt(Qacc, ScaleVecInt(sig * chains[m][idx], dir[m])), e1);
                        Qacc = AddVecInt(Qacc, ScaleVecInt(bestA[m], dir[m]));
                    }
                    Fp2[] pVals = new Fp2[T + 1];
                    for (int h = 0; h <= T; h++) { Fp2 w = glsNet.W(Ps[h]); pVals[h] = Fp2.Mul(w, w); }
                    long Dv = ComputeDv(new int[] { k });
                    Fp2 phiHom = Fp2.PowInt(beta2, (int)(((1 - Dv) % 3 + 3) % 3));
                    Fp2 alphaHom = Fp2.PowInt(alphaPsi, Dv - 1);
                    Fp2 Wu = glsNet.W(dir[0]);
                    Fp2 frobPow = Fp2.PowInt(Wu, p - 1);
                    Fp2 total = Fp2.Zero(p, nr); int baseIdx = 0;
                    for (int m = 0; m < 4; m++)
                    {
                        int sig = bestA[m] >= 0 ? 1 : -1, tm = chains[m].Length - 1;
                        Fp2 seg = Fp2.Zero(p, nr);
                        for (int idx = 0; idx < tm; idx++)
                        {
                            int pi = baseIdx + idx; long ck = chains[m][idx + 1] - chains[m][idx];
                            Fp2 term = Fp2.Mul(glsNet.Cval(ck, dir[m]), glsNet.W(AddVecInt(Ps[pi + 1], Ps[pi])));
                            for (int h = 0; h <= T; h++) if (h != pi && h != pi + 1) term = Fp2.Mul(term, pVals[h]);
                            seg = Fp2.Add(seg, term);
                        }
                        Fp2 mult = Fp2.FromLong(sig, p, nr);
                        if (m == 1 || m == 3) mult = Fp2.Mul(mult, phiHom);
                        if (m == 2 || m == 3) mult = Fp2.Mul(mult, Fp2.Mul(alphaHom, frobPow));
                        total = Fp2.Add(total, Fp2.Mul(mult, seg)); baseIdx += tm;
                    }
                    if (!total.IsZero()) omHits++;
                    Fp2 cleared = Fp2.Scale(Wu.WeilNorm(), total);
                    if (!cleared.IsZero()) clearedHits++;
                }
                Assert(omHits == 1 && clearedHits == 0, "Expected norm clearing to kill 100% of relation hits");
                string aStr = string.Format("({0},{1},{2},{3})", bestA[0], bestA[1], bestA[2], bestA[3]);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,4} | {2,-18} |               {3,3} / {4,4} |             {5,3} / {4,4} | KILLED (PASS)",
                    p, r, aStr, omHits, r, clearedHits));
            }

            Console.WriteLine("\n  B2. Exact bivariate Vandermonde polynomial interpolation of conj(z)/z over F_p^2\\{0}:");
            Console.WriteLine("   p | pts (p^2-1) | D = p-2 cols | D = p-2 status | D = p-1 cols | D = p-1 status (verified all pts)");
            Console.WriteLine("-----+-------------+--------------+--------------+--------------+-----------------------------------");
            long[] vandPs = new long[] { 5, 7, 11, 13 };
            foreach (long p in vandPs)
            {
                long nr = 2; while (PowModLong(nr, (p - 1) / 2, p) == 1) nr++;
                int rk1, cols1, rk2, cols2;
                bool okLow = SolveVandermondeDegree(p, nr, (int)(p - 2), out rk1, out cols1);
                bool okExact = SolveVandermondeDegree(p, nr, (int)(p - 1), out rk2, out cols2);
                Assert(!okLow, "Expected D = p - 2 to be strictly INCONSISTENT");
                Assert(okExact, "Expected D = p - 1 to be EXACT on all p^2 - 1 points");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} |         {1,3} |          {2,3} | INCONSISTENT |          {3,3} | EXACT (rank {4}, 0 err)",
                    p, p * p - 1, cols1, cols2, rk2));
            }
        }

        // =====================================================================
        // PART C: Theorem C+ Pure-Cross gamma_j = 1 Half-Table Polarization
        // =====================================================================

        static Complex EvalDirectChild(
            int s, double[,] A, double[] a, double[,] C, double[] L, double c, int epsMask, double tau)
        {
            double[,] Q = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    Q[i, j] = 4.0 * Math.PI * tau * A[i, j];
            double[,] Lchol = CholeskyLower(Q);
            double[] shift = new double[s];
            int[] eps = new int[s];
            for (int i = 0; i < s; i++) { eps[i] = (epsMask >> i) & 1; shift[i] = 0.5 * (eps[i] + a[i]); }
            double reSum = 0.0, imSum = 0.0;
            double[] x = new double[s];
            EnumEllipsoid(Lchol, shift, 46.0, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double qPhase = 0.0, lPhase = 0.0;
                for (int i = 0; i < s; i++)
                {
                    lPhase += L[i] * x[i];
                    for (int j = 0; j < s; j++) qPhase += x[i] * C[i, j] * x[j];
                }
                double ang = 2.0 * Math.PI * tau * (qPhase + lPhase + c);
                double w = Math.Exp(-energy);
                reSum += w * Math.Cos(ang);
                imSum += w * Math.Sin(ang);
            });
            return new Complex(reSum, imSum);
        }

        static double[] EvalTheoremADiagFull(
            int s, double[,] A, double[] a, double[,] C, double[] L, double tau, out long tableEntries)
        {
            int[] dAll2 = new int[s];
            for (int i = 0; i < s; i++) dAll2[i] = 2;
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = -a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++)
                {
                    B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dAll2[i] * B[i, j] * dAll2[j];
                }
            }
            double detBtilde;
            double[,] BtildeInv = InvertMatrix(Btilde, out detBtilde);
            double normFactor = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(detBtilde));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * BtildeInv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);
            int numMasks = 1 << s;
            double[] U = new double[numMasks * numMasks];
            tableEntries = (long)numMasks * numMasks; // 4^s

            double[] shiftU = new double[s], shiftK = new double[s], uVec = new double[s], omegaTilde = new double[s];
            for (int gamMask = 0; gamMask < numMasks; gamMask++)
            {
                for (int i = 0; i < s; i++) shiftU[i] = 0.5 * ((gamMask >> i) & 1) - 0.5 * cStar1[i];
                EnumEllipsoid(Lu, shiftU, 46.0, delegate(int[] m1, double eu)
                {
                    for (int i = 0; i < s; i++) uVec[i] = 2.0 * (m1[i] + 0.5 * ((gamMask >> i) & 1));
                    for (int i = 0; i < s; i++)
                    {
                        double du = -cStar2[i];
                        for (int j = 0; j < s; j++) du += Dmat[i, j] * uVec[j];
                        omegaTilde[i] = tau * 2.0 * du;
                    }
                    double remRad = 46.0 - eu; if (remRad < 0.0) return;
                    for (int kbarMask = 0; kbarMask < numMasks; kbarMask++)
                    {
                        for (int i = 0; i < s; i++) shiftK[i] = 0.5 * (((kbarMask >> i) & 1) - omegaTilde[i]);
                        double sumK = 0.0;
                        EnumEllipsoid(Lk, shiftK, remRad, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                        U[gamMask * numMasks + kbarMask] += normFactor * Math.Exp(-eu) * sumK;
                    }
                });
            }
            double[] W = new double[numMasks];
            for (int kbarMask = 0; kbarMask < numMasks; kbarMask++)
            {
                double acc = 0.0;
                for (int gamMask = 0; gamMask < numMasks; gamMask++)
                {
                    int par = 0, x = gamMask & kbarMask;
                    while (x != 0) { par ^= (x & 1); x >>= 1; }
                    acc += ((par == 0) ? 1.0 : -1.0) * U[gamMask * numMasks + kbarMask];
                }
                W[kbarMask] = acc;
            }
            FwhtDouble(W);
            return W;
        }

        // Theorem C+ Core: Pure-Cross gamma_bit = 1 half-table evaluation with shared u-ellipsoid
        // between real (C) and imaginary (C_{bit,bit} += 1/(4*tau)) polarization branches!
        // Computes 2*Re(A_{eps0} conj A_{eps1}) and 2*Im(A_{eps0} conj A_{eps1}) directly via
        // half-width (s-1)-dim WHT (table size = 4^s across both branches combined).
        static void EvalEdgePureCrossHalfTable(
            int s,
            int bit,
            double[,] A,
            double[] a,
            double[,] C,
            double[] L,
            double tau,
            out double[] crossRe,
            out double[] crossIm,
            out long tableEntries)
        {
            int[] dEdge = new int[s];
            for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = -a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++)
                { B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dEdge[i] * B[i, j] * dEdge[j]; }
            }
            double detBtilde;
            double[,] BtildeInv = InvertMatrix(Btilde, out detBtilde);
            double normFactor = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(detBtilde));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * BtildeInv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);

            int halfMasks = 1 << (s - 1);
            int bitMask = 1 << bit;
            // Compact collapsed U tables: ΔU(gamma', kbar') = U(gamma'|_bit=1, kbar'|_bit=0) - U(gamma'|_bit=1, kbar'|_bit=1).
            // Storing the two kbar_bit parities per branch takes 2 * halfMasks * halfMasks * 2 = 4^s total entries!
            tableEntries = 4L * halfMasks * halfMasks; // equals 4^s
            double[] dURe = new double[halfMasks * halfMasks];
            double[] dUIm = new double[halfMasks * halfMasks];

            // Build mapping from (s-1)-bit index -> s-bit mask with bit fixed to 0
            int[] otherBits = new int[s - 1];
            int ob = 0;
            for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;

            double[] shiftU = new double[s], shiftK = new double[s], uVec = new double[s], omegaTilde = new double[s];
            int numFull = 1 << s;

            for (int gp = 0; gp < halfMasks; gp++)
            {
                int gamMask = bitMask; // force gamma_bit == 1!
                for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) gamMask |= (1 << otherBits[r]);

                for (int i = 0; i < s; i++)
                    shiftU[i] = 0.5 * ((gamMask >> i) & 1) - cStar1[i] / dEdge[i];

                EnumEllipsoid(Lu, shiftU, 46.0, delegate(int[] m1, double eu)
                {
                    for (int i = 0; i < s; i++) uVec[i] = dEdge[i] * (m1[i] + 0.5 * ((gamMask >> i) & 1));
                    for (int i = 0; i < s; i++)
                    {
                        double du = -cStar2[i];
                        for (int j = 0; j < s; j++) du += Dmat[i, j] * uVec[j];
                        omegaTilde[i] = tau * dEdge[i] * du;
                    }
                    double remRad = 46.0 - eu; if (remRad < 0.0) return;
                    double wBase = normFactor * Math.Exp(-eu);

                    // Real polarization branch: C (kbar runs over all 2^s; sign (-1)^kbar_bit)
                    for (int kbarMask = 0; kbarMask < numFull; kbarMask++)
                    {
                        int kbBit = (kbarMask >> bit) & 1;
                        int kp = 0;
                        for (int r = 0; r < s - 1; r++) if (((kbarMask >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                        for (int i = 0; i < s; i++) shiftK[i] = 0.5 * (((kbarMask >> i) & 1) - omegaTilde[i]);
                        double sumK = 0.0;
                        EnumEllipsoid(Lk, shiftK, remRad, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                        dURe[gp * halfMasks + kp] += ((kbBit == 0) ? 1.0 : -1.0) * wBase * sumK;
                    }

                    // Imaginary polarization branch shares IDENTICAL u-ellipsoid; only omegaTilde[bit] shifts by + uVec[bit]!
                    double origW = omegaTilde[bit];
                    omegaTilde[bit] = origW + uVec[bit];
                    for (int kbarMask = 0; kbarMask < numFull; kbarMask++)
                    {
                        int kbBit = (kbarMask >> bit) & 1;
                        int kp = 0;
                        for (int r = 0; r < s - 1; r++) if (((kbarMask >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                        for (int i = 0; i < s; i++) shiftK[i] = 0.5 * (((kbarMask >> i) & 1) - omegaTilde[i]);
                        double sumK = 0.0;
                        EnumEllipsoid(Lk, shiftK, remRad, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                        dUIm[gp * halfMasks + kp] += ((kbBit == 0) ? 1.0 : -1.0) * wBase * sumK;
                    }
                });
            }

            crossRe = new double[halfMasks];
            crossIm = new double[halfMasks];
            for (int kp = 0; kp < halfMasks; kp++)
            {
                double accRe = 0.0, accIm = 0.0;
                for (int gp = 0; gp < halfMasks; gp++)
                {
                    int par = 0, x = gp & kp;
                    while (x != 0) { par ^= (x & 1); x >>= 1; }
                    double sgn = (par == 0) ? 1.0 : -1.0;
                    accRe += sgn * dURe[gp * halfMasks + kp];
                    accIm += sgn * dUIm[gp * halfMasks + kp];
                }
                crossRe[kp] = accRe;
                crossIm[kp] = accIm;
            }
            FwhtDouble(crossRe);
            FwhtDouble(crossIm);
        }

        static Complex[] ReconstructViaTheoremCPlus(
            int s, double[,] A, double[] a, double[,] C, double[] L, double tau,
            out int anchorIdx, out long totalTableEntries)
        {
            int nVerts = 1 << s;
            long diagEntries;
            double[] Q = EvalTheoremADiagFull(s, A, a, C, L, tau, out diagEntries);
            totalTableEntries = diagEntries;

            Complex[,] edgeCorr = new Complex[nVerts, s];
            for (int bit = 0; bit < s; bit++)
            {
                double[] crossRe, crossIm;
                long edgeEntries;
                EvalEdgePureCrossHalfTable(s, bit, A, a, C, L, tau, out crossRe, out crossIm, out edgeEntries);
                totalTableEntries += edgeEntries;

                int[] otherBits = new int[s - 1];
                int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                int bitMask = 1 << bit;
                for (int ep = 0; ep < (1 << (s - 1)); ep++)
                {
                    int eps0 = 0;
                    for (int r = 0; r < s - 1; r++) if (((ep >> r) & 1) != 0) eps0 |= (1 << otherBits[r]);
                    int eps1 = eps0 | bitMask;
                    // Pure cross directly gives 2*Re(A_{eps0} conj A_{eps1}) and 2*Im(...) with ZERO Q subtraction!
                    Complex c01 = new Complex(0.5 * crossRe[ep], 0.5 * crossIm[ep]);
                    edgeCorr[eps0, bit] = c01;
                    edgeCorr[eps1, bit] = Complex.Conjugate(c01);
                }
            }

            anchorIdx = 0;
            for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchorIdx]) anchorIdx = v;
            Complex[] recon = new Complex[nVerts];
            if (Q[anchorIdx] <= 1e-30) return recon;

            bool[] visited = new bool[nVerts];
            double[] bestParentQ = new double[nVerts];
            int[] bestParent = new int[nVerts], bestBit = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestParentQ[v] = -1.0; bestParent[v] = -1; bestBit[v] = -1; }

            visited[anchorIdx] = true;
            recon[anchorIdx] = new Complex(Math.Sqrt(Q[anchorIdx]), 0.0);
            for (int bit = 0; bit < s; bit++)
            { int nb = anchorIdx ^ (1 << bit); bestParentQ[nb] = Q[anchorIdx]; bestParent[nb] = anchorIdx; bestBit[nb] = bit; }

            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestScore = -1.0;
                for (int v = 0; v < nVerts; v++)
                    if (!visited[v] && bestParent[v] >= 0 && bestParentQ[v] > bestScore) { bestScore = bestParentQ[v]; nextV = v; }
                if (nextV < 0) break;
                int u = bestParent[nextV], b = bestBit[nextV];
                visited[nextV] = true;
                recon[nextV] = (Q[u] > 1e-28) ? (Complex.Conjugate(edgeCorr[u, b]) * recon[u] / Q[u]) : Complex.Zero;
                for (int bit = 0; bit < s; bit++)
                {
                    int nb = nextV ^ (1 << bit);
                    if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestParentQ[nb])
                    { bestParentQ[nb] = Q[nextV]; bestParent[nb] = nextV; bestBit[nb] = bit; }
                }
            }
            return recon;
        }

        // Legacy Theorem C v1 (2s+1 full tables) purely for s=4 wall-clock timing comparison in Part C
        static double[] EvalThmAV1(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau)
        {
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = -a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++) { B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dStep[i] * B[i, j] * dStep[j]; }
            }
            double det; double[,] Binv = InvertMatrix(Btilde, out det);
            double normF = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(det));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * Binv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);
            int num = 1 << s; double[] U = new double[num * num];
            double[] sU = new double[s], sK = new double[s], uV = new double[s], om = new double[s];
            for (int g = 0; g < num; g++)
            {
                for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                EnumEllipsoid(Lu, sU, 46.0, delegate(int[] m1, double eu)
                {
                    for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                    for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                    double rem = 46.0 - eu; if (rem < 0.0) return;
                    for (int kb = 0; kb < num; kb++)
                    {
                        for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                        double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                        U[g * num + kb] += normF * Math.Exp(-eu) * sumK;
                    }
                });
            }
            double[] W = new double[num];
            for (int kb = 0; kb < num; kb++)
            {
                double acc = 0.0;
                for (int g = 0; g < num; g++) { int p = 0, x = g & kb; while (x != 0) { p ^= (x & 1); x >>= 1; } acc += ((p == 0) ? 1.0 : -1.0) * U[g * num + kb]; }
                W[kb] = acc;
            }
            FwhtDouble(W); return W;
        }

        static double ComparePhaseAligned(Complex[] recon, Complex[] exact, int anchorIdx)
        {
            Complex phase = Complex.Conjugate(exact[anchorIdx]) / Complex.Abs(exact[anchorIdx]);
            double maxErr = 0.0, maxMag = 0.0;
            for (int i = 0; i < recon.Length; i++)
            {
                double m = Complex.Abs(exact[i]); if (m > maxMag) maxMag = m;
                double diff = Complex.Abs(recon[i] - exact[i] * phase); if (diff > maxErr) maxErr = diff;
            }
            return maxMag > 0.0 ? maxErr / maxMag : maxErr;
        }

        static void BuildDenseInstance(
            int s, int modDenom, out double[,] A, out double[] a, out double[,] C, out double[] L, out double c)
        {
            A = new double[s, s]; C = new double[s, s]; a = new double[s]; L = new double[s]; c = 0.137;
            for (int i = 0; i < s; i++)
            {
                A[i, i] = 0.92 + 0.09 * i; a[i] = -0.37 + 0.23 * i;
                L[i] = (modDenom > 0) ? (double)(((11L * i + 3L) % modDenom) - modDenom / 2) / (2.0 * modDenom) : (-0.29 + 0.19 * i);
                C[i, i] = (modDenom > 0) ? (double)((17L * (i + 1) + 5L) % modDenom) / modDenom : (0.17 * (i + 1) / (s + 2.0));
                for (int j = i + 1; j < s; j++)
                {
                    A[i, j] = A[j, i] = 0.09 / (1.0 + (j - i));
                    double offC = (modDenom > 0) ? (double)((29L * (i + 1) + 13L * (j + 2)) % modDenom) / (2.0 * modDenom)
                                                 : ((((i + j) % 2 == 0) ? 1.0 : -1.0) * (0.14 / (1.0 + j - i)));
                    C[i, j] = C[j, i] = offC;
                }
            }
        }

        static void RunPartC()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART C: THEOREM C+ PURE-CROSS (gamma_j=1) HALF-TABLE POLARIZATION ((s+1)*4^s)");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  s | instance                 | Table entries ((s+1)*4^s) | max rel err  | status");
            Console.WriteLine("----+--------------------------+---------------------------+--------------+-------");

            for (int s = 1; s <= 4; s++)
            {
                double[,] A, C; double[] a, L; double c;
                BuildDenseInstance(s, 0, out A, out a, out C, out L, out c);
                int nVerts = 1 << s;
                Complex[] exact = new Complex[nVerts];
                for (int eps = 0; eps < nVerts; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, c, eps, 1.0);
                int anchor; long entries;
                Complex[] recon = ReconstructViaTheoremCPlus(s, A, a, C, L, 1.0, out anchor, out entries);
                double err = ComparePhaseAligned(recon, exact, anchor);
                long expectedEntries = (long)(s + 1) * (1L << (2 * s));
                Assert(entries == expectedEntries, "Theorem C+ table entry count mismatch");
                Assert(err < 1e-11, string.Format(CultureInfo.InvariantCulture, "Thm C+ err too large at s={0}: {1:E3}", s, err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0} | dense non-diag (tau=1)   | {1,25} | {2,12:E3} | PASS", s, entries, err));
            }

            foreach (int modM in new int[] { 97, 1009 })
            {
                int s = 3;
                double[,] A, C; double[] a, L; double c;
                BuildDenseInstance(s, modM, out A, out a, out C, out L, out c);
                Complex[] exact = new Complex[8];
                for (int eps = 0; eps < 8; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, c, eps, 1.15);
                int anchor; long entries;
                Complex[] recon = ReconstructViaTheoremCPlus(s, A, a, C, L, 1.15, out anchor, out entries);
                double err = ComparePhaseAligned(recon, exact, anchor);
                Assert(err < 1e-11, "Large modulus Thm C+ failed");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  3 | dense coset m={0,-10} | {1,25} | {2,12:E3} | PASS", modM, entries, err));
            }

            // s = 3 exact-zero routing test (A[000] = A[110] = 0)
            {
                int s = 3;
                double[,] A = new double[,] { { 0.96, 0.00, 0.00 }, { 0.00, 1.03, 0.08 }, { 0.00, 0.08, 1.11 } };
                double[] a = new double[] { 1.0, -0.31, 0.27 };
                double[,] C = new double[,] { { 0.25, 0.125, 0.125 }, { 0.125, 0.17, -0.11 }, { 0.125, -0.11, 0.23 } };
                double[] L = new double[] { 0.25, -0.13, 0.19 };
                Complex[] exact = new Complex[8];
                for (int eps = 0; eps < 8; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, 0.05, eps, 1.0);
                Assert(Complex.Abs(exact[0]) < 1e-13 && Complex.Abs(exact[6]) < 1e-13, "Expected zeros at 0 and 6");
                int anchor; long entries;
                Complex[] recon = ReconstructViaTheoremCPlus(s, A, a, C, L, 1.0, out anchor, out entries);
                double err = ComparePhaseAligned(recon, exact, anchor);
                Assert(err < 1e-11, "Zero routing failed under Thm C+");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  3 | zero-route A[000]=A[110]=0| {0,25} | {1,12:E3} | PASS", entries, err));
            }

            // Measured wall-clock speedup at s = 4: Theorem C+ vs Theorem C v1 (3 iterations)
            {
                int s = 4;
                double[,] A, C; double[] a, L; double c;
                BuildDenseInstance(s, 0, out A, out a, out C, out L, out c);
                // Warmup both
                int anc; long ent;
                ReconstructViaTheoremCPlus(s, A, a, C, L, 1.0, out anc, out ent);
                int[] d2 = new int[] { 2, 2, 2, 2 }; EvalThmAV1(s, d2, A, a, C, L, 1.0);

                Stopwatch swC = Stopwatch.StartNew();
                for (int rep = 0; rep < 2; rep++)
                {
                    EvalThmAV1(s, d2, A, a, C, L, 1.0);
                    double[,] Cim = (double[,])C.Clone();
                    for (int bit = 0; bit < s; bit++)
                    {
                        int[] de = new int[] { 2, 2, 2, 2 }; de[bit] = 1;
                        EvalThmAV1(s, de, A, a, C, L, 1.0);
                        Cim[bit, bit] = C[bit, bit] + 0.25;
                        EvalThmAV1(s, de, A, a, Cim, L, 1.0);
                        Cim[bit, bit] = C[bit, bit];
                    }
                }
                swC.Stop();

                Stopwatch swCp = Stopwatch.StartNew();
                for (int rep = 0; rep < 2; rep++)
                    ReconstructViaTheoremCPlus(s, A, a, C, L, 1.0, out anc, out ent);
                swCp.Stop();

                double msC = swC.Elapsed.TotalMilliseconds / 2.0;
                double msCp = swCp.Elapsed.TotalMilliseconds / 2.0;
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "\n[TIMING] s=4 dense call average: Thm C v1 = {0:F2} ms vs Thm C+ = {1:F2} ms (measured speedup = {2:F2}x)",
                    msC, msCp, msC / msCp));
            }

            Console.WriteLine("\nAsymptotic Work Table (Theorem C+ cuts table size by (2s+1)/(s+1) and beats 8^s for ALL s >= 2):");
            Console.WriteLine("   s | kzoacn 2^(6s+1) | Thm B (8^s) | Thm C (2s+1)*4^s | Thm C+ (s+1)*4^s | Gain vs 8^s | Gain vs C | Gain vs 2^(6s+1)");
            Console.WriteLine("-----+---------------+-------------+------------------+------------------+-------------+-----------+-----------------");
            foreach (int sv in new int[] { 1, 2, 3, 4, 6, 8, 12, 16 })
            {
                double kzo = Math.Pow(2.0, 6 * sv + 1);
                double thB = Math.Pow(8.0, sv);
                double thC = (2.0 * sv + 1.0) * Math.Pow(4.0, sv);
                double thCp = (sv + 1.0) * Math.Pow(4.0, sv);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,13:E2} | {2,11:E2} | {3,16:E2} | {4,16:E2} | {5,10:F2}x | {6,8:F2}x | {7,15:E2}x",
                    sv, kzo, thB, thC, thCp, thB / thCp, thC / thCp, kzo / thCp));
            }
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            RunPartC();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP11 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
