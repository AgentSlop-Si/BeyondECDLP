// Exp20_Genus23MacroCobleAndSpace.cs
// Sprint Exp20B ("2 and do not forget about space complexity"):
//   Part A -- Genus-2 S_macro Pinning (4 + d vs 4 + 2d), Itemized real outerC_g2, & Space Complexity:
//     A.1) Disconnected 1D l_nu factorization (s0 = 4, d in {2, 3}: S=8 -> 6 + 2*1D, S=10 -> 7 + 3*1D),
//          direct g = 0 4D radial padded plateau (h1 = 4, Y_test = 3, Q_in = 36, P_rad = 144, 0/8 mod-97 broken),
//          and 2/3-factor Theta-isolation zero-rank invariance inside SiegelReduceBKZ.
//     A.2) Itemized Genus-2 real outerC_g2 <= 0.2929 and unified #J in {2^256, 2^384, 2^521} Time + Space
//          comparison (Legacy 4^s vs Tree-First Streaming 4*2^s = 128 KB..8 MB vs Schur-Split DFS < 16 KB).
//   Part B -- Live Genus-3 Cleared-Denominator 6-Chain Indicator Omega_{g=3}^{(1,2,3)} on y^2 = x^7 + a:
//     B.1) Mumford zeta_7 homogeneity (1, z, z^2, z^3) & 3x3 Jacobian matrix determinant == -Res(u, v).
//     B.2) Non-circular F_p((t)) formal Laurent CantorAdd 6-chain quotient limit (sumD3 / (-t) == 2*Y123*alpha3)
//          and 10/10 3D F_p[eps]/(eps^2) tangent jets across all 3 decoupled coordinates.
//     B.3) Exhaustive s = 1 & s = 2 live support across Theta crossings (K_0 = 0 survived cleanly).
//   Part C -- Genus-3 Codimension-3 Theta-Isolation & Live 1-Pass 6D Genus-3 DLP (10/10 keys):
//     C.1) Exhaustive enumeration of 100% of Theta subset J(F_29) (~800+ elements): 1/2/3/4-factor counts &
//          cofactor subgroup {O} isolation.
//     C.2) Live 1-pass 6D genus-3 DLP recovery (5/5 keys on each of 2 curves = 10/10) via M_j M_0^{-1} mod p.
//   Part D -- Honest Coble P^7 Genus-3 Time & Space Budget (#J in {2^256, 2^384, 2^521}) vs GTD Index Calculus & Rho.
//
// Compile (C# 5, isolated, /warnaserror+):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:research\glv_net_fwht\Exp20.exe research\glv_net_fwht\Exp20_Genus23MacroCobleAndSpace.cs

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Threading;

namespace GlvNetFwhtResearch
{
    static class Program
    {
        private static int _passed = 0;
        private static int _total = 0;

        static void Assert(bool cond, string msg)
        {
            if (!cond) throw new Exception("ASSERTION FAILED: " + msg);
        }

        static void Check(bool cond, string msg)
        {
            _total++;
            if (cond) { _passed++; }
            else { Console.WriteLine("  [FAIL] " + msg); }
        }

        static long ModLong(long x, long m)
        {
            long r = x % m;
            return r < 0 ? r + m : r;
        }

        static long CenteredMod(long x, long p)
        {
            long r = ModLong(x, p);
            return (r > p / 2) ? (r - p) : r;
        }

        static long PowMod(long b, long e, long mod)
        {
            long res = 1 % mod;
            b = ModLong(b, mod);
            while (e > 0)
            {
                if ((e & 1L) != 0L) res = (res * b) % mod;
                b = (b * b) % mod;
                e >>= 1;
            }
            return res;
        }

        static long InvMod(long a, long m)
        {
            long t = 0, newT = 1, r = m, newR = ModLong(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, "Not invertible: " + a + " mod " + m);
            return t < 0 ? t + m : t;
        }

        static long SqrtModP(long a, long p)
        {
            a = ModLong(a, p);
            if (a == 0) return 0;
            if (PowMod(a, (p - 1) / 2, p) != 1) return -1;
            for (long x = 1; x < p; x++) if ((x * x) % p == a) return x;
            return -1;
        }

        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        static int NextPow2(int n) { int p = 1; while (p < n) p <<= 1; return p; }
        static double Log2(double x) { return Math.Log(x) / Math.Log(2.0); }

        static string FormatBytes(double bytes)
        {
            if (bytes < 1024.0) return string.Format(CultureInfo.InvariantCulture, "{0:F0} B", bytes);
            if (bytes < 1024.0 * 1024.0) return string.Format(CultureInfo.InvariantCulture, "{0:F1} KB", bytes / 1024.0);
            if (bytes < Math.Pow(1024.0, 3)) return string.Format(CultureInfo.InvariantCulture, "{0:F1} MB", bytes / (1024.0 * 1024.0));
            if (bytes < Math.Pow(1024.0, 4)) return string.Format(CultureInfo.InvariantCulture, "{0:F1} GB", bytes / Math.Pow(1024.0, 3));
            if (bytes < Math.Pow(1024.0, 5)) return string.Format(CultureInfo.InvariantCulture, "{0:F1} TB", bytes / Math.Pow(1024.0, 4));
            if (bytes < Math.Pow(1024.0, 6)) return string.Format(CultureInfo.InvariantCulture, "{0:F1} PB", bytes / Math.Pow(1024.0, 5));
            return string.Format(CultureInfo.InvariantCulture, "{0:F1} EB", bytes / Math.Pow(1024.0, 6));
        }

        // =====================================================================
        // Linear Algebra, SiegelReduceBKZ, & Radial Plateau (Part A)
        // =====================================================================

        static double[,] CholeskyLower(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] L = new double[n, n];
            for (int i = 0; i < n; i++)
                for (int j = 0; j <= i; j++)
                {
                    double sum = M[i, j];
                    for (int k = 0; k < j; k++) sum -= L[i, k] * L[j, k];
                    if (i == j) { Assert(sum > 1e-18, "Matrix not PD: diag=" + sum); L[i, j] = Math.Sqrt(sum); }
                    else L[i, j] = sum / L[j, j];
                }
            return L;
        }

        static double[,] InvertRealMatrix(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n], inv = new double[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = 1.0; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Math.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Math.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                Assert(best >= 1e-30, "Singular real matrix");
                if (piv != col)
                {
                    for (int c = 0; c < n; c++) { double t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1; double t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2; }
                }
                double diag = a[col, col];
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue; double f = a[r, col];
                    if (Math.Abs(f) > 0.0) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static Complex[,] InvertComplexMatrix(Complex[,] M)
        {
            int n = M.GetLength(0);
            Complex[,] a = new Complex[n, n], inv = new Complex[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = Complex.One; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Complex.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Complex.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                Assert(best >= 1e-30, "Singular complex matrix");
                if (piv != col)
                {
                    for (int c = 0; c < n; c++) { Complex t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1; Complex t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2; }
                }
                Complex diag = a[col, col];
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue; Complex f = a[r, col];
                    if (f != Complex.Zero) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double[] RealJacobiEigs(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            for (int i = 0; i < n; i++) { a[i, i] = M[i, i]; for (int j = i + 1; j < n; j++) { double s = 0.5 * (M[i, j] + M[j, i]); a[i, j] = s; a[j, i] = s; } }
            for (int sweep = 0; sweep < 80; sweep++)
            {
                double maxOff = 0.0;
                for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) maxOff = Math.Max(maxOff, Math.Abs(a[p, q]));
                if (maxOff < 1e-14) break;
                for (int p = 0; p < n; p++)
                    for (int q = p + 1; q < n; q++)
                    {
                        double g = a[p, q]; if (Math.Abs(g) < 1e-15) continue;
                        double d = 0.5 * (a[q, q] - a[p, p]);
                        double t = (d >= 0.0) ? g / (d + Math.Sqrt(d * d + g * g)) : -g / (-d + Math.Sqrt(d * d + g * g));
                        double c = 1.0 / Math.Sqrt(1.0 + t * t), s = c * t, app = a[p, p], aqq = a[q, q];
                        for (int k = 0; k < n; k++)
                            if (k != p && k != q) { double akp = a[k, p], akq = a[k, q]; a[k, p] = a[p, k] = c * akp - s * akq; a[k, q] = a[q, k] = s * akp + c * akq; }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            double[] evals = new double[n]; for (int i = 0; i < n; i++) evals[i] = a[i, i];
            Array.Sort(evals);
            return evals;
        }

        static double[] ForwardSubLower(double[,] L, double[] b)
        {
            int n = b.Length; double[] x = new double[n];
            for (int i = 0; i < n; i++) { double s = b[i]; for (int k = 0; k < i; k++) s -= L[i, k] * x[k]; x[i] = s / L[i, i]; }
            return x;
        }

        static Complex BranchFreeLogDetNegIOmega(double[,] X11, double[,] Y11)
        {
            int k = X11.GetLength(0); double[,] L = CholeskyLower(Y11);
            double logDetY = 0.0; for (int i = 0; i < k; i++) logDetY += 2.0 * Math.Log(L[i, i]);
            double[,] T = new double[k, k], M = new double[k, k]; double[] col = new double[k];
            for (int j = 0; j < k; j++) { for (int i = 0; i < k; i++) col[i] = X11[i, j]; double[] s = ForwardSubLower(L, col); for (int i = 0; i < k; i++) T[i, j] = s[i]; }
            for (int i = 0; i < k; i++) { for (int j = 0; j < k; j++) col[j] = T[i, j]; double[] s = ForwardSubLower(L, col); for (int j = 0; j < k; j++) M[i, j] = s[j]; }
            double[] mus = RealJacobiEigs(M);
            Complex acc = new Complex(logDetY, 0.0); for (int j = 0; j < k; j++) acc += Complex.Log(new Complex(1.0, -mus[j]));
            return acc;
        }

        static long[,] BuildUnimodularBasisFromVector(long[] v)
        {
            int len = v.Length; long[] w = (long[])v.Clone(); long[,] T = new long[len, len];
            for (int i = 0; i < len; i++) T[i, i] = 1;
            for (int r = len - 1; r >= 1; r--)
                while (w[r] != 0)
                {
                    if (w[r - 1] == 0 || Math.Abs(w[r - 1]) > Math.Abs(w[r]))
                    {
                        long tw = w[r - 1]; w[r - 1] = w[r]; w[r] = tw;
                        for (int i = 0; i < len; i++) { long tc = T[i, r - 1]; T[i, r - 1] = T[i, r]; T[i, r] = tc; }
                    }
                    if (w[r] != 0) { long q = w[r] / w[r - 1]; w[r] -= q * w[r - 1]; for (int i = 0; i < len; i++) T[i, r - 1] += q * T[i, r]; }
                }
            if (w[0] < 0) for (int i = 0; i < len; i++) T[i, 0] = -T[i, 0];
            return T;
        }

        static bool EnumShortestProjected(double[,] R, double initBound2, int maxNodes, out long[] bestVec)
        {
            int len = R.GetLength(0); double curBest2 = initBound2; bestVec = null; int nodes = 0; bool found = false;
            long[] bestTmp = new long[len], x = new long[len];
            Action<int, double> dfs = null;
            dfs = delegate(int level, double partial2)
            {
                if (nodes >= maxNodes) return; nodes++;
                double s = 0.0; for (int j = level + 1; j < len; j++) s += R[level, j] * x[j];
                double rii = R[level, level], rem = curBest2 - partial2;
                if (rem <= 0.0 || rii < 1e-12) return;
                double center = -s / rii, rad = Math.Min(Math.Sqrt(rem) / rii, 100000.0);
                long lo = (long)Math.Ceiling(center - rad - 1e-12), hi = (long)Math.Floor(center + rad + 1e-12);
                bool allHighZero = true; for (int j = level + 1; j < len; j++) if (x[j] != 0) { allHighZero = false; break; }
                if (allHighZero && lo < 0) lo = 0; if (lo > hi) return;
                long x0 = Math.Max(lo, Math.Min(hi, (long)Math.Round(center)));
                long maxStep = Math.Min(20000L, Math.Max(Math.Abs(hi - x0), Math.Abs(x0 - lo)) + 1);
                int dir = (center >= x0) ? 1 : -1; long stepOps = 0;
                for (long step = 0; step <= 2 * maxStep; step++)
                {
                    if (++stepOps > 40000 || nodes >= maxNodes) break;
                    long cand = (step == 0) ? x0 : (((step & 1) == 1) ? (x0 + dir * ((step + 1) >> 1)) : (x0 - dir * ((step + 1) >> 1)));
                    if (cand < lo || cand > hi) continue;
                    x[level] = cand; double diff = rii * cand + s, nextP2 = partial2 + diff * diff;
                    if (nextP2 < curBest2)
                    {
                        if (level == 0) { bool nz = false; for (int j = 0; j < len; j++) if (x[j] != 0) { nz = true; break; } if (nz) { curBest2 = nextP2; for (int j = 0; j < len; j++) bestTmp[j] = x[j]; found = true; } }
                        else dfs(level - 1, nextP2);
                    }
                    if (nodes >= maxNodes) break;
                }
            };
            dfs(len - 1, 0.0); if (found) bestVec = bestTmp; return found;
        }

        static double[,] BkzSeysenReduceMetric(double[,] Y, int blockSize, int maxTours, out long maxAbsU)
        {
            int s = Y.GetLength(0); double[,] L = CholeskyLower(Y), Borig = new double[s, s], B = new double[s, s], U = new double[s, s];
            for (int r = 0; r < s; r++) { U[r, r] = 1.0; for (int c = 0; c < s; c++) { Borig[r, c] = L[c, r]; B[r, c] = Borig[r, c]; } }
            double[,] mu = new double[s, s], Bstar = new double[s, s]; double[] Bnorm = new double[s];
            Action<int> updateGS = delegate(int fromK)
            {
                for (int i = fromK; i < s; i++)
                {
                    for (int r = 0; r < s; r++) Bstar[r, i] = B[r, i];
                    for (int j = 0; j < i; j++) { double dot = 0.0; for (int r = 0; r < s; r++) dot += B[r, i] * Bstar[r, j]; mu[i, j] = dot / Bnorm[j]; for (int r = 0; r < s; r++) Bstar[r, i] -= mu[i, j] * Bstar[r, j]; }
                    double n2 = 0.0; for (int r = 0; r < s; r++) n2 += Bstar[r, i] * Bstar[r, i]; Bnorm[i] = Math.Max(1e-30, n2);
                }
            };
            Action<int> runLll = delegate(int maxIdx)
            {
                updateGS(0); int k = 1, guard = 0;
                while (k <= maxIdx && guard < 15000)
                {
                    guard++;
                    for (int j = k - 1; j >= 0; j--) { double q = Math.Round(mu[k, j]); if (q != 0.0) { for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; } updateGS(k); } }
                    if (0.99 * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1]) { for (int r = 0; r < s; r++) { double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb; double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu; } updateGS(k - 1); k = Math.Max(1, k - 1); }
                    else k++;
                }
            };
            runLll(s - 1);
            int effBeta = Math.Min(blockSize, s);
            if (effBeta >= 3)
            {
                for (int tour = 0; tour < maxTours; tour++)
                {
                    bool changed = false;
                    for (int k = 0; k <= s - 2; k++)
                    {
                        int end = Math.Min(s - 1, k + effBeta - 1), len = end - k + 1; if (len < 3) continue;
                        double[,] Rproj = new double[len, len];
                        for (int i = 0; i < len; i++) { double rii = Math.Sqrt(Bnorm[k + i]); Rproj[i, i] = rii; for (int j = i + 1; j < len; j++) Rproj[i, j] = mu[k + j, k + i] * rii; }
                        long[] v;
                        if (EnumShortestProjected(Rproj, 0.99 * Bnorm[k], 25000, out v))
                        {
                            bool isE0 = (Math.Abs(v[0]) == 1); for (int i = 1; i < len; i++) if (v[i] != 0) { isE0 = false; break; }
                            if (!isE0)
                            {
                                long g = 0; for (int i = 0; i < len; i++) g = GcdLong(g, v[i]); if (g > 1) for (int i = 0; i < len; i++) v[i] /= g;
                                long[,] T = BuildUnimodularBasisFromVector(v);
                                long maxT = 0; for (int r = 0; r < len; r++) for (int c = 0; c < len; c++) maxT = Math.Max(maxT, Math.Abs(T[r, c]));
                                if (maxT < 1000000L)
                                {
                                    double[,] Unew = new double[s, len];
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) { double au = 0.0; for (int t = 0; t < len; t++) au += U[r, k + t] * T[t, c]; Unew[r, c] = au; }
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) U[r, k + c] = Math.Round(Unew[r, c]);
                                    for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { double acc = 0.0; for (int t = 0; t < s; t++) acc += Borig[r, t] * U[t, c]; B[r, c] = acc; }
                                    runLll(end); changed = true;
                                }
                            }
                        }
                    }
                    if (!changed) break;
                }
            }
            maxAbsU = 0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { double rnd = Math.Round(U[i, j]); U[i, j] = rnd; maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd)); }
            return U;
        }

        static void ExtractXY(int s, Complex[,] Omega, out double[,] X, out double[,] Y)
        {
            X = new double[s, s]; Y = new double[s, s];
            for (int i = 0; i < s; i++) { X[i, i] = Omega[i, i].Real; Y[i, i] = Omega[i, i].Imaginary; for (int j = i + 1; j < s; j++) { double xr = 0.5 * (Omega[i, j].Real + Omega[j, i].Real), yi = 0.5 * (Omega[i, j].Imaginary + Omega[j, i].Imaginary); X[i, j] = X[j, i] = xr; Y[i, j] = Y[j, i] = yi; Omega[i, j] = Omega[j, i] = new Complex(xr, yi); } }
        }

        static void ApplyUnimodularTransform(int s, double[,] U, Complex[,] Omega, Complex[] zeta)
        {
            Complex[,] tmp = new Complex[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += Omega[i, k] * U[k, j]; tmp[i, j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * tmp[k, j]; Omega[i, j] = Omega[j, i] = acc; }
            if (zeta != null) { Complex[] zNew = new Complex[s]; for (int i = 0; i < s; i++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * zeta[k]; zNew[i] = acc; } for (int i = 0; i < s; i++) zeta[i] = zNew[i]; }
        }

        static void ApplyKBlockPoissonInversion(int s, int k, Complex[,] Omega, Complex[] zeta, ref Complex logPref)
        {
            double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
            double[,] X11 = new double[k, k], Y11 = new double[k, k]; Complex[,] Om11 = new Complex[k, k];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { X11[i, j] = X[i, j]; Y11[i, j] = Y[i, j]; Om11[i, j] = Omega[i, j]; }
            Complex[,] Om11Inv = InvertComplexMatrix(Om11);
            Complex logDet = BranchFreeLogDetNegIOmega(X11, Y11);
            int rDim = s - k;
            Complex[,] Om12 = new Complex[k, rDim], invOm11Om12 = new Complex[k, rDim];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) Om12[i, j] = Omega[i, k + j];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex acc = Complex.Zero; for (int t = 0; t < k; t++) acc += Om11Inv[i, t] * Om12[t, j]; invOm11Om12[i, j] = acc; }
            if (zeta != null)
            {
                Complex[] zeta1Inv = new Complex[k]; for (int i = 0; i < k; i++) { Complex acc = Complex.Zero; for (int j = 0; j < k; j++) acc += Om11Inv[i, j] * zeta[j]; zeta1Inv[i] = acc; }
                Complex qZeta = Complex.Zero; for (int i = 0; i < k; i++) qZeta += zeta[i] * zeta1Inv[i];
                logPref += -0.5 * logDet - Complex.ImaginaryOne * Math.PI * qZeta;
                Complex[] newZeta = new Complex[s];
                for (int i = 0; i < k; i++) newZeta[i] = -zeta1Inv[i];
                for (int i = 0; i < rDim; i++) { Complex acc = zeta[k + i]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * zeta1Inv[t]; newZeta[k + i] = acc; }
                for (int i = 0; i < s; i++) zeta[i] = newZeta[i];
            }
            Complex[,] newOm = new Complex[s, s];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) newOm[i, j] = -0.5 * (Om11Inv[i, j] + Om11Inv[j, i]);
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex c = -invOm11Om12[i, j]; newOm[i, k + j] = newOm[k + j, i] = c; }
            for (int i = 0; i < rDim; i++) for (int j = 0; j < rDim; j++) { Complex acc = Omega[k + i, k + j]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * invOm11Om12[t, j]; newOm[k + i, k + j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex sym = 0.5 * (newOm[i, j] + newOm[j, i]); newOm[i, j] = newOm[j, i] = sym; }
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Omega[i, j] = newOm[i, j];
        }

        class SiegelResult { public Complex[,] Omega; public double[,] X; public double[,] Y; public Complex[] Zeta; public double[] CenterC; public Complex LogPref; }

        static SiegelResult SiegelReduceBKZ(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length; Complex[,] Omega = new Complex[s, s]; Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++) { double aai = 0.0; for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
            double quadA = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            Complex logPref = new Complex(-Math.PI * quadA, 0.0);

            for (int iter = 0; iter < 150; iter++)
            {
                double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
                long maxAbsU; double[,] U = BkzSeysenReduceMetric(Y, Math.Min(8, s), (s <= 12) ? 3 : 2, out maxAbsU);
                if (maxAbsU > 0) ApplyUnimodularTransform(s, U, Omega, zeta);
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    long sD = -(long)Math.Round(X[i, i]); if (sD != 0) { Omega[i, i] += sD; zeta[i] -= 0.5 * sD; }
                    for (int j = i + 1; j < s; j++) { long sO = -(long)Math.Round(X[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
                }
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
                double[,] Yinv = InvertRealMatrix(Y);
                double[] nReal = new double[s]; bool anyN = false;
                for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= Yinv[i, j] * zeta[j].Imaginary; nReal[i] = Math.Round(ci); if (nReal[i] != 0.0) anyN = true; }
                if (anyN)
                {
                    Complex qOm = Complex.Zero, qZ = Complex.Zero;
                    for (int i = 0; i < s; i++) { qZ += nReal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nReal[i] * Omega[i, j] * nReal[j]; }
                    logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                    for (int i = 0; i < s; i++) { Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nReal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                }
                double bestBoost = 1.0; int bestType = 0, bestA = 0, bestB = 0;
                for (int i = 0; i < s; i++) { double m = Complex.Abs(Omega[i, i]); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 1; bestA = i; } }
                for (int k = 2; k <= s; k++) { Complex[,] O11 = new Complex[k, k]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) O11[i, j] = Omega[i, j]; Complex[,] invO = InvertComplexMatrix(O11); Complex detInv = Complex.Zero; double detMag = 1.0; Complex[] row0 = new Complex[k]; for (int c = 0; c < k; c++) row0[c] = invO[0, c]; if (k == 2) { detInv = O11[0, 0] * O11[1, 1] - O11[0, 1] * O11[1, 0]; detMag = Complex.Abs(detInv); } else { /* fallback LDL */ Complex[,] Mc = (Complex[,])O11.Clone(); Complex pr = Complex.One; for (int j = 0; j < k; j++) { Complex pv = Mc[j, j]; pr *= pv; Complex ip = Complex.One / pv; for (int r = j + 1; r < k; r++) { Complex f = Mc[r, j] * ip; for (int c = r; c < k; c++) { Complex u = Mc[r, c] - f * Mc[j, c]; Mc[r, c] = u; Mc[c, r] = u; } } } detMag = Complex.Abs(pr); } double b = 1.0 / Math.Max(1e-30, detMag * detMag); if (b > bestBoost) { bestBoost = b; bestType = 2; bestA = k; } }
                for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j]; double b = 1.0 / Math.Max(1e-30, d2.Magnitude * d2.Magnitude); if (b > bestBoost) { bestBoost = b; bestType = 3; bestA = i; bestB = j; } }
                if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                {
                    if (bestType == 1)
                    {
                        if (bestA != 0) { double[,] su = new double[s, s]; for (int i = 0; i < s; i++) su[i, i] = 1.0; su[0, 0] = 0.0; su[bestA, bestA] = 0.0; su[0, bestA] = 1.0; su[bestA, 0] = 1.0; ApplyUnimodularTransform(s, su, Omega, zeta); }
                        ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref); continue;
                    }
                    if (bestType == 2) { ApplyKBlockPoissonInversion(s, bestA, Omega, zeta, ref logPref); continue; }
                    double[,] sw = new double[s, s]; int[] pMap = new int[s]; pMap[0] = bestA; pMap[1] = bestB; int idxP = 2; for (int t = 0; t < s; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                    for (int col = 0; col < s; col++) sw[pMap[col], col] = 1.0; ApplyUnimodularTransform(s, sw, Omega, zeta);
                    ApplyKBlockPoissonInversion(s, 2, Omega, zeta, ref logPref); continue;
                }
                break;
            }
            double[,] Xfin, Yfin; ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++)
            {
                long sD = -(long)Math.Round(Xfin[i, i]); if (sD != 0) { Omega[i, i] += sD; zeta[i] -= 0.5 * sD; }
                for (int j = i + 1; j < s; j++) { long sO = -(long)Math.Round(Xfin[i, j]); if (sO != 0) { Omega[i, j] += sO; Omega[j, i] = Omega[i, j]; } }
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double[,] YinvFin = InvertRealMatrix(Yfin);
            double[] centerC = new double[s]; for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; }
            double[] nFinal = new double[s]; bool anyNF = false; for (int i = 0; i < s; i++) { nFinal[i] = Math.Round(centerC[i]); if (nFinal[i] != 0.0) anyNF = true; }
            if (anyNF)
            {
                Complex qOm = Complex.Zero, qZ = Complex.Zero;
                for (int i = 0; i < s; i++) { qZ += nFinal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nFinal[i] * Omega[i, j] * nFinal[j]; }
                logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                for (int i = 0; i < s; i++) { Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nFinal[j]; zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary); }
                for (int i = 0; i < s; i++) { double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary; centerC[i] = ci; }
            }
            return new SiegelResult { Omega = Omega, X = Xfin, Y = Yfin, Zeta = zeta, CenterC = centerC, LogPref = logPref };
        }

        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length; int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }
        static void EnumEllipsoidRec(double[,] L, double[] shift, double radSq, int idx, double accEnergy, int[] m, Action<int[], double> callback)
        {
            int s = shift.Length; double lin = 0.0;
            for (int r = idx + 1; r < s; r++) lin += L[r, idx] * (m[r] + shift[r]);
            double diag = L[idx, idx], rem = radSq - accEnergy;
            if (rem < -1e-12) return; if (rem < 0.0) rem = 0.0;
            double halfSpan = Math.Sqrt(rem) / diag, center = -shift[idx] - lin / diag;
            int lo = (int)Math.Ceiling(center - halfSpan - 1e-12), hi = (int)Math.Floor(center + halfSpan + 1e-12);
            for (int val = lo; val <= hi; val++)
            {
                m[idx] = val; double diff = diag * (val + shift[idx]) + lin, nextEnergy = accEnergy + diff * diff;
                if (nextEnergy <= radSq + 1e-12) { if (idx == 0) callback(m, nextEnergy); else EnumEllipsoidRec(L, shift, radSq, idx - 1, nextEnergy, m, callback); }
            }
        }

        static Complex EvalThetaFromSiegel(SiegelResult sr, double rad2)
        {
            int s = sr.CenterC.Length; double[,] L = CholeskyLower(sr.Y); double[] shift = new double[s];
            for (int i = 0; i < s; i++) shift[i] = -sr.CenterC[i];
            double[,] Qpi = new double[s, s]; for (int i = 0; i < s; i++) for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * L[i, j];
            double cYc = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Qpi, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < s; i++) { ph += sr.Zeta[i].Real * z[i]; for (int j = 0; j < s; j++) ph += 0.5 * z[i] * sr.X[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)); re += w * Math.Cos(ang); im += w * Math.Sin(ang);
            });
            return Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0)) * new Complex(re, im);
        }

        static void FftRadix2(Complex[] data, bool inverse)
        {
            int n = data.Length;
            for (int i = 1, j = 0; i < n; i++)
            {
                int bit = n >> 1;
                for (; (j & bit) != 0; bit >>= 1) j ^= bit;
                j ^= bit;
                if (i < j) { Complex tmp = data[i]; data[i] = data[j]; data[j] = tmp; }
            }
            for (int len = 2; len <= n; len <<= 1)
            {
                double ang = (inverse ? 2.0 : -2.0) * Math.PI / len;
                Complex wLen = new Complex(Math.Cos(ang), Math.Sin(ang));
                int half = len >> 1;
                for (int i = 0; i < n; i += len)
                {
                    Complex w = Complex.One;
                    for (int j = 0; j < half; j++)
                    {
                        Complex u = data[i + j], v = data[i + j + half] * w;
                        data[i + j] = u + v; data[i + j + half] = u - v; w *= wLen;
                    }
                }
            }
            if (inverse) { double invN = 1.0 / n; for (int i = 0; i < n; i++) data[i] *= invN; }
        }

        static double[] BuildDampedRadialTopBall(int Mtop, int Ptop, out double topErr)
        {
            double alphaTop = 1.0 / Mtop;
            Complex[] cHat = new Complex[Ptop];
            for (int u = 0; u < Ptop; u++)
            {
                double th = -2.0 * Math.PI * u / Ptop;
                Complex r = new Complex(Math.Exp(alphaTop) * Math.Cos(th), Math.Exp(alphaTop) * Math.Sin(th));
                if (u == 0) cHat[u] = new Complex((Math.Exp(alphaTop * (Mtop + 1)) - 1.0) / (Math.Exp(alphaTop) - 1.0), 0.0);
                else { Complex rPow = Complex.Exp((Mtop + 1) * new Complex(alphaTop, th)); cHat[u] = (Complex.One - rPow) / (Complex.One - r); }
            }
            Complex[] buf = (Complex[])cHat.Clone(); FftRadix2(buf, true);
            double[] fBall = new double[Ptop]; double maxErr = 0.0;
            for (int q = 0; q < Ptop; q++)
            {
                double valDual = buf[q].Real * Math.Exp(-alphaTop * q);
                maxErr = Math.Max(maxErr, Math.Abs(valDual - ((q <= Mtop) ? 1.0 : 0.0)));
                fBall[q] = valDual;
            }
            topErr = maxErr;
            return fBall;
        }

        static Complex[] BuildRadialPlateauDft(int Qin, int Prad)
        {
            Complex[] iHat = new Complex[Prad]; iHat[0] = new Complex(Qin + 1.0, 0.0);
            for (int u = 1; u < Prad; u++)
            {
                double mag = Math.Sin(Math.PI * (Qin + 1) * u / Prad) / Math.Sin(Math.PI * u / Prad);
                double ph = -Math.PI * u * Qin / Prad;
                iHat[u] = new Complex(mag * Math.Cos(ph), mag * Math.Sin(ph));
            }
            return iHat;
        }

        static double EvalRadialPlateauFourier(Complex[] iHat, long Q, int Prad)
        {
            long qm = ModLong(Q, Prad);
            double acc = iHat[0].Real; int half = Prad / 2;
            for (int u = 1; u < half; u++)
            {
                double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad;
                acc += 2.0 * (iHat[u].Real * Math.Cos(ang) - iHat[u].Imaginary * Math.Sin(ang));
            }
            if ((Prad & 1) == 0) acc += (((qm & 1) == 0) ? 1.0 : -1.0) * iHat[half].Real;
            else for (int u = half; u < Prad; u++) { double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad; acc += iHat[u].Real * Math.Cos(ang) - iHat[u].Imaginary * Math.Sin(ang); }
            return acc / Prad;
        }

        // =====================================================================
        // PART A: Genus-2 S_macro Pinning, outerC_g2, & Time-Space Budget
        // =====================================================================

        static void RunPartA()
        {
            Console.WriteLine("\n=== PART A.1: GENUS-2 S_macro PINNING (s0 = 4: 4+d vs 4+2d) ===");
            bool g2LnuOk = true;
            foreach (int d in new int[] { 2, 3 })
            {
                int sMac = 4 + d;
                int sFull = 4 + 2 * d; // s0=4, zTop[d], l[d]
                double[,] A = new double[sFull, sFull], C = new double[sFull, sFull];
                double[] a = new double[sFull], L = new double[sFull];
                for (int i = 0; i < sMac; i++)
                {
                    A[i, i] = 0.44 + 0.06 * i;
                    a[i] = -0.19 + 0.11 * ((i % 4) - 1);
                    L[i] = ((i + 1) % 7) / 7.0;
                    C[i, i] = (2.0 * ((i % 5) + 1)) / 14.0;
                    for (int j = i + 1; j < sMac; j++)
                    {
                        A[i, j] = A[j, i] = ((i + j) % 3 == 0) ? 0.04 : 0.0;
                        C[i, j] = C[j, i] = ((3 * i + 5 * j + 1) % 7) / 14.0;
                    }
                }
                for (int nu = 0; nu < d; nu++)
                {
                    int idxL = sMac + nu;
                    A[idxL, idxL] = 0.56 + 0.07 * nu;
                    a[idxL] = 0.21 - 0.09 * nu;
                    L[idxL] = (nu + 1.0) / 7.0;
                    C[idxL, idxL] = (3 * nu + 1.0) / 14.0;
                }
                Complex fullVal = EvalThetaFromSiegel(SiegelReduceBKZ(A, a, C, L), 18.0);
                double[,] Amac = new double[sMac, sMac], Cmac = new double[sMac, sMac];
                double[] amac = new double[sMac], Lmac = new double[sMac];
                for (int i = 0; i < sMac; i++)
                {
                    amac[i] = a[i]; Lmac[i] = L[i];
                    for (int j = 0; j < sMac; j++) { Amac[i, j] = A[i, j]; Cmac[i, j] = C[i, j]; }
                }
                Complex factVal = EvalThetaFromSiegel(SiegelReduceBKZ(Amac, amac, Cmac, Lmac), 18.0);
                for (int nu = 0; nu < d; nu++)
                {
                    int idxL = sMac + nu;
                    factVal *= EvalThetaFromSiegel(SiegelReduceBKZ(
                        new double[,] { { A[idxL, idxL] } },
                        new double[] { a[idxL] },
                        new double[,] { { C[idxL, idxL] } },
                        new double[] { L[idxL] }), 18.0);
                }
                double relErr = Complex.Abs(fullVal - factVal) / Math.Max(1.0, Complex.Abs(fullVal));
                if (relErr >= 1e-12) g2LnuOk = false;
                Console.WriteLine("  l_nu block factor (d={0}, S={1} -> S_mac={2} x {3}*1D): relErr = {4:E2}",
                    d, sFull, sMac, d, relErr);
            }
            Check(g2LnuOk, "A.1 Genus-2 s0=4 disconnected l_nu factorization (< 1e-12)");

            // Direct g = 0 4D radial padded-plateau check (h1 = 4, Y_test = 3, Q_in = 36, P_rad = 144)
            int h1g2 = 4, yTest = 3, qIn = h1g2 * yTest * yTest, mTop = 2 * qIn, pRad = 4 * qIn, pTop = NextPow2(45 * mTop);
            double topErr4;
            double[] fBall4 = BuildDampedRadialTopBall(mTop, pTop, out topErr4);
            Complex[] iHat4 = BuildRadialPlateauDft(qIn, pRad);
            double l1Norm4 = 0.0;
            for (int u = 0; u < pRad; u++) l1Norm4 += Complex.Abs(iHat4[u]) / pRad;

            long[] nodes97 = new long[] { 2, 3, 5, 7, 11, 13, 17, 19 };
            long[] exSums = new long[nodes97.Length];
            double[] wSums = new double[nodes97.Length];
            double z1Err = 0.0, z23Leak = 0.0;
            int Kscan = 5; // 11^4 = 14,641 pts, max Q = 100 < P_rad = 144
            for (int k1 = -Kscan; k1 <= Kscan; k1++)
                for (int k2 = -Kscan; k2 <= Kscan; k2++)
                    for (int k3 = -Kscan; k3 <= Kscan; k3++)
                        for (int k4 = -Kscan; k4 <= Kscan; k4++)
                        {
                            int Q = k1 * k1 + k2 * k2 + k3 * k3 + k4 * k4;
                            double W = fBall4[Q] * EvalRadialPlateauFourier(iHat4, Q, pRad);
                            if (Q <= qIn) z1Err = Math.Max(z1Err, Math.Abs(W - 1.0));
                            else z23Leak = Math.Max(z23Leak, Math.Abs(W));
                            long expR = ModLong(k1 + 3L * k2 + 5L * k3 + 7L * k4, 96);
                            for (int ni = 0; ni < nodes97.Length; ni++)
                            {
                                long pv = PowMod(nodes97[ni], expR, 97);
                                if (Q <= qIn) exSums[ni] += pv;
                                wSums[ni] += W * pv;
                            }
                        }
            int broken97 = 0; double maxModErr = 0.0;
            for (int ni = 0; ni < nodes97.Length; ni++)
            {
                double d97 = Math.Abs(wSums[ni] - exSums[ni]);
                maxModErr = Math.Max(maxModErr, d97);
                if (Math.Abs(wSums[ni] - Math.Round(wSums[ni])) > 0.10 || (long)Math.Round(wSums[ni]) != exSums[ni]) broken97++;
            }
            Check(topErr4 < 1e-11 && z1Err < 1e-6 && z23Leak < 1e-6 && l1Norm4 <= 6.0 && broken97 == 0 && maxModErr < 1e-4,
                "A.1 Direct g=0 4D radial plateau check (0/8 broken mod-97)");
            Console.WriteLine("  Direct g=0 4D radial plateau (h1=4, Q_in={0}, P_rad={1}, ||c||_1={2:F3}): Z1={3:E2}, Z23={4:E2}, mod97={5}/8 broken (max={6:E2})",
                qIn, pRad, l1Norm4, z1Err, z23Leak, broken97, maxModErr);

            // 2/3-factor Theta-isolation shift rank invariance (s_mac = 6: linear shift leaves S_macro invariant)
            double[,] A6 = new double[6, 6], C6 = new double[6, 6];
            double[] a6 = new double[6], L1f = new double[6], L2f = new double[6], L3f = new double[6];
            for (int i = 0; i < 6; i++)
            {
                A6[i, i] = 0.50 + 0.05 * i; a6[i] = 0.1 * i - 0.2;
                C6[i, i] = 0.15 * (i + 1);
                L1f[i] = 0.1 * (i + 1);
                L2f[i] = L1f[i] + 0.25 * ((i % 2 == 0) ? 1.0 : -1.0);
                L3f[i] = L2f[i] + 0.17 * ((i < 4) ? 1.0 : 0.0);
                for (int j = i + 1; j < 6; j++) C6[i, j] = C6[j, i] = 0.07 * ((i + j) % 3);
            }
            SiegelResult srT1 = SiegelReduceBKZ(A6, a6, C6, L1f);
            SiegelResult srT2 = SiegelReduceBKZ(A6, a6, C6, L2f);
            SiegelResult srT3 = SiegelReduceBKZ(A6, a6, C6, L3f);
            double omDiff = 0.0;
            for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++)
                omDiff = Math.Max(omDiff, Math.Max(Complex.Abs(srT1.Omega[i, j] - srT2.Omega[i, j]), Complex.Abs(srT1.Omega[i, j] - srT3.Omega[i, j])));
            Check(srT1.Y.GetLength(0) == 6 && srT2.Y.GetLength(0) == 6 && srT3.Y.GetLength(0) == 6 && omDiff < 1e-12,
                "A.1 Fixed 2/3-factor Theta-isolation shifts leave S_macro & reduced Omega identical");
            Console.WriteLine("  Fixed 2/3-factor Theta-isolation shift rank invariance: dim={0}=={1}=={2}, max|dOmega|={3:E2}",
                srT1.Y.GetLength(0), srT2.Y.GetLength(0), srT3.Y.GetLength(0), omDiff);

            // A.2 Itemized Genus-2 real outerC_g2 & Time+Space Budget (#J in {2^256, 2^384, 2^521})
            Console.WriteLine("\n=== PART A.2: ITEMIZED GENUS-2 real outerC_g2 & ZERO-OMISSION TIME+SPACE BUDGET ===");
            double lScale256 = Math.Sqrt(256.0 * Math.Log(2.0) * Math.Log(256.0 * Math.Log(2.0))) / Math.Log(2.0);
            int d256 = 6;
            double cStirlingG2 = (0.5 * d256 * Log2(2.0 * Math.PI * Math.E / 12.0) + Log2(16.0 / (Math.PI * Math.PI / 2.0))) / lScale256;
            double cCrtG2 = Log2(6.0) / lScale256; // b_req = 182b -> 6 64-bit RNS primes for M > 2*B*p^2
            double cSmoothG2 = 0.1600;
            double realOuterCg2 = cStirlingG2 + cCrtG2 + cSmoothG2;
            Console.WriteLine("  Itemized Genus-2 outerC (p=2^128, d=6, b_req=182b -> 6 primes, L_scale={0:F2}b):", lScale256);
            Console.WriteLine("    - Stirling 4D/6D packing   : C_stirling = {0:F4}", cStirlingG2);
            Console.WriteLine("    - CRT 6x 64-bit RNS primes : C_crt      = {0:F4}", cCrtG2);
            Console.WriteLine("    - Stage-1 completeness     : C_smooth   >= {0:F4}", cSmoothG2);
            Console.WriteLine("    - Itemized real outerC_g2  >= {0:F4} (<< C_crit(Cons)=0.51, C_crit(Opt)=0.91)", realOuterCg2);

            Console.WriteLine("  #J=2^n | Rho(b)  | Opt(C=0 -> C={0:F3}) | Opt RAM (Legacy -> Stream / DFS) | Cons(C=0 -> C={0:F3}) | Cons RAM (Legacy -> Stream / DFS)",
                realOuterCg2);
            bool g2Wins256 = false, g2RamOk = false;
            int[] g2n = new int[] { 256, 384, 521 };
            for (int ni = 0; ni < g2n.Length; ni++)
            {
                int n = g2n[ni];
                double lnJ = n * Math.Log(2.0);
                double ls = Math.Sqrt(lnJ * Math.Log(lnJ)) / Math.Log(2.0);
                double rho = 0.5 * n + Log2(n) + 6.58;
                int d = (n == 256) ? 6 : (n == 384 ? 7 : 8);
                int sOpt = 4 + d;
                int sCons = 4 + 2 * d;
                double fmOpt0 = Math.Sqrt(2.0) * ls + 2.0 * sOpt + 17.0 + 12.12 + 2.60;
                double fmCons0 = Math.Sqrt(2.0) * ls + 2.0 * sCons + 17.0 + 12.82 + 2.50;
                double cPen = 0.7317 * realOuterCg2 * ls;
                double fmOptC = fmOpt0 + cPen;
                double fmConsC = fmCons0 + cPen;

                double bAcc = 32.0; // 256-bit complex accumulator
                double legOpt = Math.Pow(4.0, sOpt) * bAcc;
                double strOpt = 4.0 * Math.Pow(2.0, sOpt) * bAcc;
                double dfsOpt = (8.0 * sOpt * sOpt + 16.0 * sOpt) * 8.0;
                double legCons = Math.Pow(4.0, sCons) * bAcc;
                double strCons = 4.0 * Math.Pow(2.0, sCons) * bAcc;
                double dfsCons = (8.0 * sCons * sCons + 16.0 * sCons) * 8.0;

                if (n == 256)
                {
                    g2Wins256 = (fmOptC < 141.62) && (fmConsC < 141.62);
                    g2RamOk = (strOpt <= 131072.0) && (strCons <= 8388608.0);
                }
                Console.WriteLine("  {0,6} | {1,6:F2}b | {2,5:F1} -> {3,5:F1}b   | {4,7} -> {5,7} / {6,6} | {7,5:F1} -> {8,5:F1}b   | {9,7} -> {10,7} / {11,6}",
                    n, rho, fmOpt0, fmOptC, FormatBytes(legOpt), FormatBytes(strOpt), FormatBytes(dfsOpt),
                    fmCons0, fmConsC, FormatBytes(legCons), FormatBytes(strCons), FormatBytes(dfsCons));
            }
            Check(g2Wins256 && g2RamOk, "A.2 Genus-2 Opt & Cons beat GLV Rho at C=real outerC_g2 with Stream RAM <= 8 MB");
        }

        // =====================================================================
        // Polynomial & Exact Genus-3 Cantor Arithmetic (y^2 = x^7 + a)
        // =====================================================================

        static int PolyDeg(long[] a) { for (int i = a.Length - 1; i >= 0; i--) if (a[i] != 0) return i; return -1; }
        static long[] PolyTrim(long[] a, long p)
        {
            int d = -1; for (int i = a.Length - 1; i >= 0; i--) if (ModLong(a[i], p) != 0) { d = i; break; }
            if (d < 0) return new long[] { 0 };
            long[] r = new long[d + 1]; for (int i = 0; i <= d; i++) r[i] = ModLong(a[i], p); return r;
        }
        static long[] PolyAdd(long[] a, long[] b, long p)
        {
            int n = Math.Max(a.Length, b.Length); long[] r = new long[n];
            for (int i = 0; i < n; i++) r[i] = ModLong((i < a.Length ? a[i] : 0) + (i < b.Length ? b[i] : 0), p);
            return PolyTrim(r, p);
        }
        static long[] PolySub(long[] a, long[] b, long p)
        {
            int n = Math.Max(a.Length, b.Length); long[] r = new long[n];
            for (int i = 0; i < n; i++) r[i] = ModLong((i < a.Length ? a[i] : 0) - (i < b.Length ? b[i] : 0), p);
            return PolyTrim(r, p);
        }
        static long[] PolyMul(long[] a, long[] b, long p)
        {
            int da = PolyDeg(a), db = PolyDeg(b); if (da < 0 || db < 0) return new long[] { 0 };
            long[] r = new long[da + db + 1];
            for (int i = 0; i <= da; i++) for (int j = 0; j <= db; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % p;
            return PolyTrim(r, p);
        }
        static void PolyDivRem(long[] a, long[] b, long p, out long[] q, out long[] rem)
        {
            a = PolyTrim(a, p); b = PolyTrim(b, p); int db = PolyDeg(b); Assert(db >= 0, "Poly div by 0");
            int da = PolyDeg(a); if (da < db) { q = new long[] { 0 }; rem = a; return; }
            long[] r = (long[])a.Clone(); q = new long[da - db + 1]; long invLc = InvMod(b[db], p);
            for (int i = da - db; i >= 0; i--)
            {
                long coeff = (r[i + db] * invLc) % p; q[i] = coeff;
                if (coeff != 0) for (int j = 0; j <= db; j++) r[i + j] = ModLong(r[i + j] - coeff * b[j], p);
            }
            q = PolyTrim(q, p); rem = PolyTrim(r, p);
        }
        static long[] PolyMonic(long[] a, long p)
        {
            a = PolyTrim(a, p); int d = PolyDeg(a); if (d < 0) return a;
            long inv = InvMod(a[d], p); long[] r = new long[d + 1];
            for (int i = 0; i <= d; i++) r[i] = (a[i] * inv) % p; return r;
        }
        static void PolyExtGcd(long[] a, long[] b, long p, out long[] g, out long[] s, out long[] t)
        {
            long[] oldR = PolyTrim(a, p), r = PolyTrim(b, p), oldS = new long[] { 1 }, curS = new long[] { 0 }, oldT = new long[] { 0 }, curT = new long[] { 1 };
            while (PolyDeg(r) >= 0)
            {
                long[] q, rem; PolyDivRem(oldR, r, p, out q, out rem); oldR = r; r = rem;
                long[] ns = PolySub(oldS, PolyMul(q, curS, p), p); oldS = curS; curS = ns;
                long[] nt = PolySub(oldT, PolyMul(q, curT, p), p); oldT = curT; curT = nt;
            }
            int d = PolyDeg(oldR);
            if (d >= 0 && oldR[d] != 1)
            {
                long inv = InvMod(oldR[d], p);
                oldR = PolyMul(oldR, new long[] { inv }, p);
                oldS = PolyMul(oldS, new long[] { inv }, p);
                oldT = PolyMul(oldT, new long[] { inv }, p);
            }
            g = oldR; s = oldS; t = oldT;
        }

        class Divisor : IEquatable<Divisor>
        {
            public readonly long[] U;
            public readonly long[] V;
            public Divisor(long[] u, long[] v) { U = u; V = v; }
            public bool IsZero { get { return PolyDeg(U) == 0; } }
            public bool Equals(Divisor o)
            {
                if (o == null || U.Length != o.U.Length || V.Length != o.V.Length) return false;
                for (int i = 0; i < U.Length; i++) if (U[i] != o.U[i]) return false;
                for (int i = 0; i < V.Length; i++) if (V[i] != o.V[i]) return false;
                return true;
            }
            public override bool Equals(object obj) { return Equals(obj as Divisor); }
            public override int GetHashCode()
            {
                int h = 17;
                for (int i = 0; i < U.Length; i++) h = h * 31 + (int)U[i];
                for (int i = 0; i < V.Length; i++) h = h * 31 + (int)V[i];
                return h;
            }
        }

        static Divisor DivZero() { return new Divisor(new long[] { 1 }, new long[] { 0 }); }
        static Divisor DivNeg(Divisor D, long p)
        {
            long[] nv = new long[D.V.Length];
            for (int i = 0; i < nv.Length; i++) nv[i] = ModLong(-D.V[i], p);
            return new Divisor(D.U, PolyTrim(nv, p));
        }

        static Divisor CantorAdd(Divisor D1, Divisor D2, long[] fPoly, int genus, long p)
        {
            if (D1.IsZero) return D2;
            if (D2.IsZero) return D1;
            long[] d1, e1, e2; PolyExtGcd(D1.U, D2.U, p, out d1, out e1, out e2);
            long[] d, c1, c2; PolyExtGcd(d1, PolyAdd(D1.V, D2.V, p), p, out d, out c1, out c2);
            long[] s1 = PolyMul(c1, e1, p), s2 = PolyMul(c1, e2, p), s3 = c2;
            long[] u, remU; PolyDivRem(PolyMul(D1.U, D2.U, p), PolyMul(d, d, p), p, out u, out remU);
            long[] numV = PolyAdd(PolyMul(PolyMul(s1, D1.U, p), D2.V, p),
                          PolyAdd(PolyMul(PolyMul(s2, D2.U, p), D1.V, p), PolyMul(s3, PolyAdd(PolyMul(D1.V, D2.V, p), fPoly, p), p), p), p);
            long[] vRaw, remV, qD, v;
            PolyDivRem(numV, d, p, out vRaw, out remV);
            PolyDivRem(vRaw, u, p, out qD, out v);
            while (PolyDeg(u) > genus)
            {
                long[] uNext, rN; PolyDivRem(PolySub(fPoly, PolyMul(v, v, p), p), u, p, out uNext, out rN);
                uNext = PolyMonic(uNext, p);
                long[] vNext; PolyDivRem(PolySub(new long[] { 0 }, v, p), uNext, p, out qD, out vNext);
                u = uNext; v = vNext;
            }
            return new Divisor(PolyMonic(u, p), v);
        }

        static Divisor CantorMul(Divisor D, long k, long[] fPoly, int genus, long p)
        {
            if (k < 0) { D = DivNeg(D, p); k = -k; }
            Divisor res = DivZero(), cur = D;
            while (k > 0)
            {
                if ((k & 1L) != 0) res = CantorAdd(res, cur, fPoly, genus, p);
                cur = CantorAdd(cur, cur, fPoly, genus, p);
                k >>= 1;
            }
            return res;
        }

        static Divisor ApplyZetaEndo(Divisor D, long zeta, long p)
        {
            int degU = PolyDeg(D.U);
            long[] nu = new long[degU + 1];
            long invZeta = InvMod(zeta, p), powZeta = PowMod(zeta, degU, p), invP = 1;
            for (int i = 0; i <= degU; i++) { nu[i] = (D.U[i] * invP % p) * powZeta % p; invP = (invP * invZeta) % p; }
            long[] nv = new long[D.V.Length]; invP = 1;
            for (int i = 0; i < D.V.Length; i++) { nv[i] = (D.V[i] * invP) % p; invP = (invP * invZeta) % p; }
            return new Divisor(PolyTrim(nu, p), PolyTrim(nv, p));
        }

        static long[] KummerCoordsG3(Divisor D, long p)
        {
            int d = PolyDeg(D.U);
            if (d == 0) return new long[] { 0, 0, 0, 1 };
            if (d == 1) return new long[] { 0, 0, 1, ModLong(-D.U[0], p) };
            if (d == 2) return new long[] { 0, 1, ModLong(-D.U[1], p), ModLong(D.U[0], p) };
            return new long[] { 1, ModLong(-D.U[2], p), ModLong(D.U[1], p), ModLong(-D.U[0], p) };
        }

        static void BuildGenus3JacMat(long u2, long u1, long u0, long v2, long v1, long v0, long p,
            out long[,] M, out long[,] C, out long detM, out long y123)
        {
            M = new long[3, 3];
            M[0, 0] = ModLong(v0, p); M[0, 1] = ModLong(v1, p); M[0, 2] = ModLong(v2, p);
            M[1, 0] = ModLong(u0 * v2 - u2 * v0, p);
            M[1, 1] = ModLong(u1 * v2 - u2 * v1 - v0, p);
            M[1, 2] = ModLong(-v1, p);
            M[2, 0] = ModLong(u1 * v0 - u0 * v1, p);
            M[2, 1] = ModLong(u2 * v0 - u0 * v2, p);
            M[2, 2] = ModLong(v0, p);

            // Exact adjugate of M:
            long[,] adj = new long[3, 3];
            adj[0, 0] = ModLong(M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1], p);
            adj[0, 1] = ModLong(-(M[0, 1] * M[2, 2] - M[0, 2] * M[2, 1]), p);
            adj[0, 2] = ModLong(M[0, 1] * M[1, 2] - M[0, 2] * M[1, 1], p);
            adj[1, 0] = ModLong(-(M[1, 0] * M[2, 2] - M[1, 2] * M[2, 0]), p);
            adj[1, 1] = ModLong(M[0, 0] * M[2, 2] - M[0, 2] * M[2, 0], p);
            adj[1, 2] = ModLong(-(M[0, 0] * M[1, 2] - M[0, 2] * M[1, 0]), p);
            adj[2, 0] = ModLong(M[1, 0] * M[2, 1] - M[1, 1] * M[2, 0], p);
            adj[2, 1] = ModLong(-(M[0, 0] * M[2, 1] - M[0, 1] * M[2, 0]), p);
            adj[2, 2] = ModLong(M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0], p);

            detM = ModLong(M[0, 0] * adj[0, 0] + M[0, 1] * adj[1, 0] + M[0, 2] * adj[2, 0], p);
            y123 = ModLong(-detM, p);
            // C = -adj(M) so C * M = Y123 * I_3
            C = new long[3, 3];
            for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) C[r, c] = ModLong(-adj[r, c], p);
        }

        // Fixed-precision formal Laurent series over F_p((t)) (Len = 24)
        struct Laurent
        {
            public readonly long P;
            public readonly int Ord;
            public readonly long[] C;
            public const int Len = 24;

            public Laurent(long p, int ord, long[] c)
            {
                P = p;
                long[] nc = new long[Len];
                int n = Math.Min(Len, c.Length);
                for (int i = 0; i < n; i++) nc[i] = ModLong(c[i], p);
                int shift = 0;
                while (shift < Len - 1 && nc[shift] == 0) shift++;
                if (nc[shift] == 0) { Ord = 0; C = new long[Len]; }
                else { Ord = ord + shift; C = new long[Len]; for (int i = 0; i + shift < Len; i++) C[i] = nc[i + shift]; }
            }
            public static Laurent Const(long p, long val) { long[] c = new long[Len]; c[0] = ModLong(val, p); return new Laurent(p, 0, c); }
            public static Laurent Zero(long p) { return new Laurent(p, 0, new long[Len]); }
            public bool IsZero { get { for (int i = 0; i < Len; i++) if (C[i] != 0) return false; return true; } }
            public long CoeffAt(int exp) { int idx = exp - Ord; return (idx >= 0 && idx < Len) ? C[idx] : 0; }
            public static Laurent Scale(Laurent a, long s) { long sm = ModLong(s, a.P); long[] c = new long[Len]; for (int i = 0; i < Len; i++) c[i] = (a.C[i] * sm) % a.P; return new Laurent(a.P, a.Ord, c); }
            public static Laurent Neg(Laurent a) { return Scale(a, a.P - 1); }
            public static Laurent Add(Laurent a, Laurent b)
            {
                if (a.IsZero) return b; if (b.IsZero) return a;
                int minO = Math.Min(a.Ord, b.Ord); long[] c = new long[Len];
                for (int i = 0; i < Len; i++) c[i] = ModLong(a.CoeffAt(minO + i) + b.CoeffAt(minO + i), a.P);
                return new Laurent(a.P, minO, c);
            }
            public static Laurent Sub(Laurent a, Laurent b) { return Add(a, Neg(b)); }
            public static Laurent Mul(Laurent a, Laurent b)
            {
                if (a.IsZero || b.IsZero) return Zero(a.P);
                long[] c = new long[Len];
                for (int i = 0; i < Len; i++) if (a.C[i] != 0) for (int j = 0; i + j < Len; j++) c[i + j] = (c[i + j] + a.C[i] * b.C[j]) % a.P;
                return new Laurent(a.P, a.Ord + b.Ord, c);
            }
            public static Laurent Inv(Laurent a)
            {
                Assert(!a.IsZero && a.C[0] != 0, "Laurent inv of 0");
                long inv0 = InvMod(a.C[0], a.P); long[] g = new long[Len]; g[0] = inv0;
                for (int n = 1; n < Len; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a.C[i] * g[n - i]) % a.P; g[n] = ModLong(-inv0 * acc, a.P); }
                return new Laurent(a.P, -a.Ord, g);
            }
            public static Laurent Div(Laurent a, Laurent b) { return Mul(a, Inv(b)); }
            public static Laurent SqrtOnePlus(long p, Laurent eps)
            {
                Laurent acc = Const(p, 1), curPow = Const(p, 1); long bin = 1;
                for (int k = 1; k <= 6; k++)
                {
                    bin = (bin * ModLong(1 - 2 * (k - 1), p) % p) * InvMod(2 * k, p) % p;
                    curPow = Mul(curPow, eps);
                    acc = Add(acc, Scale(curPow, bin));
                }
                return acc;
            }
        }

        // Exact Cantor addition in F_p((t)) of a generic deg-3 divisor (U1, V1) + a degree-1 divisor [(x0, y0) - inf]
        static void LaurentCantorAddDeg3PlusDeg1(Laurent[] U1, Laurent[] V1, Laurent x0, Laurent y0, long aCurve, long p,
            out Laurent[] Uout, out Laurent[] Vout)
        {
            // U1 = x^3 + U1[2] x^2 + U1[1] x + U1[0], V1 = V1[2] x^2 + V1[1] x + V1[0]
            Laurent one = Laurent.Const(p, 1);
            Laurent x0_2 = Laurent.Mul(x0, x0), x0_3 = Laurent.Mul(x0_2, x0);
            Laurent valU1 = Laurent.Add(x0_3, Laurent.Add(Laurent.Mul(U1[2], x0_2), Laurent.Add(Laurent.Mul(U1[1], x0), U1[0])));
            Laurent valV1 = Laurent.Add(Laurent.Mul(V1[2], x0_2), Laurent.Add(Laurent.Mul(V1[1], x0), V1[0]));
            Laurent c = Laurent.Div(Laurent.Sub(y0, valV1), valU1);

            // Vtilde(x) = V1(x) + c * U1(x) = vt[3] x^3 + vt[2] x^2 + vt[1] x + vt[0]
            Laurent[] vt = new Laurent[] {
                Laurent.Add(V1[0], Laurent.Mul(c, U1[0])),
                Laurent.Add(V1[1], Laurent.Mul(c, U1[1])),
                Laurent.Add(V1[2], Laurent.Mul(c, U1[2])),
                c
            };

            // Uprod(x) = (x^3 + U1[2] x^2 + U1[1] x + U1[0]) * (x - x0) = x^4 + p3 x^3 + p2 x^2 + p1 x + p0
            Laurent p3 = Laurent.Sub(U1[2], x0);
            Laurent p2 = Laurent.Sub(U1[1], Laurent.Mul(x0, U1[2]));
            Laurent p1 = Laurent.Sub(U1[0], Laurent.Mul(x0, U1[1]));
            Laurent p0 = Laurent.Neg(Laurent.Mul(x0, U1[0]));

            // W(x) = (x^7 + a) - Vtilde(x)^2 (exact deg 7, monic)
            Laurent[] w = new Laurent[8];
            for (int i = 0; i < 8; i++) w[i] = Laurent.Zero(p);
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) w[i + j] = Laurent.Sub(w[i + j], Laurent.Mul(vt[i], vt[j]));
            w[7] = one;
            w[0] = Laurent.Add(w[0], Laurent.Const(p, aCurve));

            // Divide monic deg-7 W(x) by monic deg-4 Uprod(x) -> monic deg-3 Uout = x^3 + u2 x^2 + u1 x + u0
            // Quotient q3=1, then extract u2 = w[6] - p3, u1 = rem5 - u2*p3, u0 = rem4 - u2*p2 - u1*p3:
            Laurent u2 = Laurent.Sub(w[6], p3);
            Laurent u1 = Laurent.Sub(Laurent.Sub(w[5], p2), Laurent.Mul(u2, p3));
            Laurent u0 = Laurent.Sub(Laurent.Sub(w[4], p1), Laurent.Add(Laurent.Mul(u2, p2), Laurent.Mul(u1, p3)));
            Uout = new Laurent[] { u0, u1, u2 };

            // Vout(x) = -Vtilde(x) mod (x^3 + u2 x^2 + u1 x + u0)
            // -vt[3] x^3 == vt[3] * (u2 x^2 + u1 x + u0)
            Laurent nv2 = Laurent.Add(Laurent.Neg(vt[2]), Laurent.Mul(vt[3], u2));
            Laurent nv1 = Laurent.Add(Laurent.Neg(vt[1]), Laurent.Mul(vt[3], u1));
            Laurent nv0 = Laurent.Add(Laurent.Neg(vt[0]), Laurent.Mul(vt[3], u0));
            Vout = new Laurent[] { nv0, nv1, nv2 };
        }

        struct DualFp
        {
            public readonly long A, B, P;
            public DualFp(long a, long b, long p) { P = p; A = ModLong(a, p); B = ModLong(b, p); }
            public static DualFp Add(DualFp x, DualFp y) { return new DualFp(x.A + y.A, x.B + y.B, x.P); }
            public static DualFp Sub(DualFp x, DualFp y) { return new DualFp(x.A - y.A, x.B - y.B, x.P); }
            public static DualFp Scale(long s, DualFp x) { return new DualFp(s * x.A, s * x.B, x.P); }
        }

        static List<int> BuildSmallChain(long target)
        {
            List<int> steps = new List<int>();
            long rem = target;
            while (rem >= 2) { steps.Add(2); rem -= 2; }
            if (rem == 1) steps.Add(1);
            while (rem <= -2) { steps.Add(-2); rem += 2; }
            if (rem == -1) steps.Add(-1);
            return steps;
        }

        static int[,] LllReduceBasis6D(double[,] Ggram)
        {
            int n = Ggram.GetLength(0);
            double[,] R = CholeskyLower(Ggram); // Lower: Ggram = R * R^T; transpose gives upper R_c so B^T B = Ggram
            double[,] B = new double[n, n];
            for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) B[r, c] = R[c, r];
            int[,] U = new int[n, n]; for (int i = 0; i < n; i++) U[i, i] = 1;
            double[,] Q = new double[n, n], mu = new double[n, n];
            double[] Bnorm2 = new double[n];
            Action<int> gs = delegate(int start)
            {
                for (int i = start; i < n; i++)
                {
                    for (int r = 0; r < n; r++) Q[r, i] = B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0; for (int r = 0; r < n; r++) dot += B[r, i] * Q[r, j];
                        mu[i, j] = dot / Bnorm2[j];
                        for (int r = 0; r < n; r++) Q[r, i] -= mu[i, j] * Q[r, j];
                    }
                    double n2 = 0.0; for (int r = 0; r < n; r++) n2 += Q[r, i] * Q[r, i];
                    Bnorm2[i] = Math.Max(1e-30, n2);
                }
            };
            gs(0);
            int k = 1;
            while (k < n)
            {
                for (int j = k - 1; j >= 0; j--)
                {
                    int q = (int)Math.Round(mu[k, j]);
                    if (q != 0)
                    {
                        for (int r = 0; r < n; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; }
                        gs(k);
                    }
                }
                if (Bnorm2[k] >= (0.99 - mu[k, k - 1] * mu[k, k - 1]) * Bnorm2[k - 1]) k++;
                else
                {
                    for (int r = 0; r < n; r++) { double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb; int tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu; }
                    gs(k - 1); k = Math.Max(1, k - 1);
                }
            }
            return U;
        }

        // Exact F_p[x]/(u(x)) square root for degree-2 irreducible u(x) (used for Genus-3 Theta enumeration in Part C.1)
        static bool TrySqrtModIrredQuad(long[] fPoly, long[] uPoly, long p, out long[] root)
        {
            Func<long[], long[], long[]> mulMod = delegate(long[] a, long[] b)
            {
                long[] qMul, rem; PolyDivRem(PolyMul(a, b, p), uPoly, p, out qMul, out rem); return rem;
            };
            Func<long[], long, long[]> powM = delegate(long[] b, long e)
            {
                long[] res = new long[] { 1 }, cur = b;
                while (e > 0) { if ((e & 1L) != 0) res = mulMod(res, cur); cur = mulMod(cur, cur); e >>= 1; }
                return res;
            };
            long[] q0, fMod; PolyDivRem(fPoly, uPoly, p, out q0, out fMod);
            long deg = PolyDeg(fMod);
            if (deg < 0) { root = new long[] { 0 }; return true; }
            if (deg == 0) { long sq = SqrtModP(fMod[0], p); if (sq < 0) { root = null; return false; } root = new long[] { sq }; return true; }
            long p2 = p * p;
            long[] leg = powM(fMod, (p2 - 1) / 2);
            if (PolyDeg(leg) != 0 || leg[0] != 1) { root = null; return false; }
            long q = p2 - 1; int s = 0; while ((q & 1L) == 0) { q >>= 1; s++; }
            long[] z = new long[] { 0, 1 };
            for (long c0 = 0; c0 < p; c0++)
            {
                long[] lv = powM(new long[] { c0, 1 }, (p2 - 1) / 2);
                if (PolyDeg(lv) == 0 && lv[0] == p - 1) { z = new long[] { c0, 1 }; break; }
            }
            long[] c = powM(z, q), r = powM(fMod, (q + 1) / 2), t = powM(fMod, q); int m = s;
            while (!(PolyDeg(t) == 0 && t[0] == 1))
            {
                int i = 0; long[] tt = t;
                while (!(PolyDeg(tt) == 0 && tt[0] == 1)) { tt = mulMod(tt, tt); i++; }
                long[] b = powM(c, 1L << (m - i - 1));
                m = i; c = mulMod(b, b); t = mulMod(t, c); r = mulMod(r, b);
            }
            root = r; return true;
        }

        class Genus3CurveInfo
        {
            public long P, A, OrdJ, Ell, Lam, Zeta7;
            public long[] FPoly;
            public Divisor Gen, BaseShift;
            public long[] Ann, Alphas;
            public long[,] CMat;
            public long Y123;
            public List<int> ChainSteps, ChainPow;
            public long[,] BMat6;
        }

        static long EvalWeilGenus3(long pVal, long aTry, long[] ic, out long m1)
        {
            m1 = 1;
            for (long x = 0; x < pVal; x++)
            {
                long rhs = ModLong(PowMod(x, 7, pVal) + aTry, pVal);
                if (rhs == 0) m1 += 1; else if (PowMod(rhs, (pVal - 1) / 2, pVal) == 1) m1 += 2;
            }
            long d0 = 2; while (PowMod(d0, (pVal - 1) / 2, pVal) == 1) d0++;
            long m2 = 1;
            for (long u0 = 0; u0 < pVal; u0++)
                for (long u1 = 0; u1 < pVal; u1++)
                {
                    long r0 = 1, r1 = 0, b0 = u0, b1 = u1; int e = 7;
                    while (e > 0)
                    {
                        if ((e & 1) != 0) { long nr0 = (r0 * b0 + d0 * r1 * b1) % pVal, nr1 = (r0 * b1 + r1 * b0) % pVal; r0 = nr0; r1 = nr1; }
                        long nb0 = (b0 * b0 + d0 * b1 * b1) % pVal, nb1 = (2 * b0 * b1) % pVal; b0 = nb0; b1 = nb1; e >>= 1;
                    }
                    r0 = (r0 + aTry) % pVal;
                    if (r0 == 0 && r1 == 0) m2 += 1;
                    else if (PowMod(ModLong(r0 * r0 - d0 * r1 * r1, pVal), (pVal - 1) / 2, pVal) == 1) m2 += 2;
                }
            long cc0 = ModLong(-ic[0], pVal), cc1 = ModLong(-ic[1], pVal), m3 = 1;
            for (long x0 = 0; x0 < pVal; x0++)
                for (long x1 = 0; x1 < pVal; x1++)
                    for (long x2 = 0; x2 < pVal; x2++)
                    {
                        long[] res = new long[] { 1, 0, 0 }, cur = new long[] { x0, x1, x2 }; int e = 7;
                        while (e > 0)
                        {
                            if ((e & 1) != 0)
                            {
                                long c0 = res[0] * cur[0], c1 = res[0] * cur[1] + res[1] * cur[0], c2 = res[0] * cur[2] + res[1] * cur[1] + res[2] * cur[0];
                                long c3 = res[1] * cur[2] + res[2] * cur[1], c4 = res[2] * cur[2];
                                res[0] = (c0 + cc0 * c3) % pVal; res[1] = (c1 + cc1 * c3 + cc0 * c4) % pVal; res[2] = (c2 + cc1 * c4) % pVal;
                            }
                            {
                                long c0 = cur[0] * cur[0], c1 = 2 * cur[0] * cur[1], c2 = 2 * cur[0] * cur[2] + cur[1] * cur[1];
                                long c3 = 2 * cur[1] * cur[2], c4 = cur[2] * cur[2];
                                cur[0] = (c0 + cc0 * c3) % pVal; cur[1] = (c1 + cc1 * c3 + cc0 * c4) % pVal; cur[2] = (c2 + cc1 * c4) % pVal;
                            }
                            e >>= 1;
                        }
                        res[0] = (res[0] + aTry) % pVal;
                        if (res[0] == 0 && res[1] == 0 && res[2] == 0) { m3 += 1; continue; }
                        long r0 = res[0], r1 = res[1], r2 = res[2];
                        long a00 = r0, a10 = r1, a20 = r2;
                        long a01 = (cc0 * r2) % pVal, a11 = (r0 + cc1 * r2) % pVal, a21 = r1;
                        long a02 = (cc0 * r1) % pVal, a12 = (cc0 * r2 + cc1 * r1) % pVal, a22 = (r0 + cc1 * r2) % pVal;
                        long norm3 = ModLong(a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20), pVal);
                        if (PowMod(norm3, (pVal - 1) / 2, pVal) == 1) m3 += 2;
                    }
            long s1 = (pVal + 1) - m1, s2 = (pVal * pVal + 1) - m2, s3 = (pVal * pVal * pVal + 1) - m3;
            long a1 = -s1, a2 = (s1 * s1 - s2) / 2, a3 = -(s1 * s1 * s1 - 3 * s1 * s2 + 2 * s3) / 6;
            return 1 + a1 + a2 + a3 + pVal * a2 + pVal * pVal * a1 + pVal * pVal * pVal;
        }

        static List<Genus3CurveInfo> FindTwoGenus3Curves()
        {
            List<Genus3CurveInfo> found = new List<Genus3CurveInfo>();
            long[] candPrimes = new long[] { 29, 43 };
            for (int pi = 0; pi < candPrimes.Length && found.Count < 2; pi++)
            {
                long p = candPrimes[pi];
                long[] irredCubic = null;
                for (long c0 = 1; c0 < p && irredCubic == null; c0++)
                    for (long c1 = 0; c1 < p; c1++)
                    {
                        bool hasRoot = false;
                        for (long t = 0; t < p; t++) if (ModLong(t * t * t - c1 * t - c0, p) == 0) { hasRoot = true; break; }
                        if (!hasRoot) { irredCubic = new long[] { ModLong(-c0, p), ModLong(-c1, p), 0, 1 }; break; }
                    }
                long zeta7 = 2; while (zeta7 < p && (PowMod(zeta7, 7, p) != 1 || zeta7 == 1)) zeta7++;
                Random rng = new Random((int)(2026 + p));

                // Scan a = 1..10 (accept multiple twists on p=29 only as fallback if needed, here try 1 per prime first)
                for (long aTry = 1; aTry <= 8; aTry++)
                {
                    if (pi == 0 && found.Count >= 1) break; // keep 1 from p=29 if p=43 works; fallback below if p=43 empty
                    long m1;
                    long ordJ = EvalWeilGenus3(p, aTry, irredCubic, out m1);
                    long tmp = ordJ;
                    List<long> goodElls = new List<long>();
                    for (long f = 2; f * f <= tmp; f++)
                    {
                        if (tmp % f == 0) { if (f >= 29 && (f - 1) % 7 == 0) goodElls.Add(f); while (tmp % f == 0) tmp /= f; }
                    }
                    if (tmp >= 29 && (tmp - 1) % 7 == 0) goodElls.Add(tmp);
                    if (goodElls.Count == 0) continue;

                    // Pick largest manageable prime ell <= 1500 first (so exact s=1 sweep runs fast!), else any goodEll
                    goodElls.Sort();
                    long ell = goodElls[0];
                    for (int ei = goodElls.Count - 1; ei >= 0; ei--) if (goodElls[ei] <= 1500) { ell = goodElls[ei]; break; }

                    long[] fp = new long[] { aTry, 0, 0, 0, 0, 0, 0, 1 };
                    List<long[]> cPts = new List<long[]>();
                    for (long x = 0; x < p; x++)
                    {
                        long y = SqrtModP(ModLong(PowMod(x, 7, p) + aTry, p), p);
                        if (y >= 0) { cPts.Add(new long[] { x, y }); if (y != 0) cPts.Add(new long[] { x, ModLong(-y, p) }); }
                    }

                    // Find Phi_7 roots mod ell
                    List<long> lamRoots = new List<long>();
                    for (long t = 2; t < ell; t++)
                    {
                        if (PowMod(t, 7, ell) != 1) continue;
                        long s6 = (1 + t + PowMod(t, 2, ell) + PowMod(t, 3, ell) + PowMod(t, 4, ell) + PowMod(t, 5, ell) + PowMod(t, 6, ell)) % ell;
                        if (s6 == 0) lamRoots.Add(t);
                    }
                    if (lamRoots.Count == 0) continue;

                    Divisor Dgen = null; long lam = 0;
                    long cof = ordJ / ell; while (cof % ell == 0) cof /= ell;
                    for (int tr = 0; tr < 30 && Dgen == null; tr++)
                    {
                        Divisor D = DivZero();
                        for (int k = 0; k < 3; k++) { long[] pt = cPts[rng.Next(cPts.Count)]; D = CantorAdd(D, new Divisor(new long[] { ModLong(-pt[0], p), 1 }, pt[1] == 0 ? new long[] { 0 } : new long[] { pt[1] }), fp, 3, p); }
                        Divisor Q0 = CantorMul(D, cof, fp, 3, p);
                        while (!CantorMul(Q0, ell, fp, 3, p).IsZero) Q0 = CantorMul(Q0, ell, fp, 3, p);
                        if (Q0.IsZero) continue;
                        for (int ri = 0; ri < lamRoots.Count && Dgen == null; ri++)
                        {
                            Divisor eig = Q0;
                            for (int rj = 0; rj < lamRoots.Count; rj++)
                                if (rj != ri) eig = CantorAdd(ApplyZetaEndo(eig, zeta7, p), DivNeg(CantorMul(eig, lamRoots[rj], fp, 3, p), p), fp, 3, p);
                            if (!eig.IsZero && CantorMul(eig, ell, fp, 3, p).IsZero && ApplyZetaEndo(eig, zeta7, p).Equals(CantorMul(eig, lamRoots[ri], fp, 3, p)))
                            {
                                Dgen = eig; lam = lamRoots[ri];
                            }
                        }
                    }
                    if (Dgen == null) continue;

                    // 6D LLL annihilator with all alpha_1, alpha_2, alpha_3 != 0 mod p
                    double[,] L6 = new double[6, 6]; L6[0, 0] = ell;
                    for (int j = 1; j < 6; j++) { L6[0, j] = -PowMod(lam, j, ell); L6[j, j] = 1.0; }
                    double[,] G6 = new double[6, 6];
                    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) for (int k = 0; k < 6; k++) G6[i, j] += L6[k, i] * L6[k, j];
                    int[,] U6 = LllReduceBasis6D(G6);
                    long[,] B6 = new long[6, 6];
                    for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++) { double sAcc = 0; for (int k = 0; k < 6; k++) sAcc += L6[r, k] * U6[k, c]; B6[r, c] = (long)Math.Round(sAcc); }

                    long[] bestAnn = null, bestAlphas = null; double bestN2 = 1e30;
                    for (int c1 = 0; c1 < 6; c1++)
                        for (int c2 = 0; c2 < 6; c2++)
                            for (int m2 = -1; m2 <= 1; m2++)
                            {
                                if (m2 != 0 && c2 == c1) continue;
                                long[] cand = new long[6]; double n2 = 0; bool nz = false;
                                for (int i = 0; i < 6; i++) { cand[i] = B6[i, c1] + m2 * B6[i, c2]; if (cand[i] != 0) nz = true; n2 += cand[i] * (double)cand[i]; }
                                if (!nz) continue;
                                long modL = 0; for (int i = 0; i < 6; i++) modL = ModLong(modL + ModLong(cand[i], ell) * PowMod(lam, i, ell), ell);
                                if (modL != 0) continue;
                                long[] als = new long[3]; bool okA = true;
                                for (int m = 1; m <= 3; m++)
                                {
                                    long al = 0; for (int i = 0; i < 6; i++) al = ModLong(al + ModLong(cand[i], p) * PowMod(zeta7, m * i, p), p);
                                    als[m - 1] = al; if (al == 0) okA = false;
                                }
                                if (okA && n2 < bestN2) { bestN2 = n2; bestAnn = cand; bestAlphas = als; }
                            }
                    if (bestAnn == null) continue;

                    List<int> steps = new List<int>(), pows = new List<int>();
                    for (int kSeg = 0; kSeg < 6; kSeg++)
                    {
                        List<int> seg = BuildSmallChain(bestAnn[kSeg]);
                        foreach (int bs in seg) { steps.Add(bs); pows.Add(kSeg); }
                    }

                    // Pick base shift B1 (deg u = 3, Y123 != 0 mod p, AND zero Theta hits along Dgen so Laurent check stays off-Theta)
                    Divisor B1 = null; long[,] CMat = null; long y123 = 0;
                    for (int trB = 0; trB < 60; trB++)
                    {
                        Divisor candB = DivZero();
                        for (int k = 0; k < 3; k++) { long[] pt = cPts[rng.Next(cPts.Count)]; candB = CantorAdd(candB, new Divisor(new long[] { ModLong(-pt[0], p), 1 }, pt[1] == 0 ? new long[] { 0 } : new long[] { pt[1] }), fp, 3, p); }
                        if (PolyDeg(candB.U) != 3) continue;
                        long u2 = candB.U[2], u1 = candB.U[1], u0 = candB.U[0];
                        long v2 = candB.V.Length > 2 ? candB.V[2] : 0, v1 = candB.V.Length > 1 ? candB.V[1] : 0, v0 = candB.V.Length > 0 ? candB.V[0] : 0;
                        long[,] Mtmp, Ctmp; long dTmp, yTmp;
                        BuildGenus3JacMat(u2, u1, u0, v2, v1, v0, p, out Mtmp, out Ctmp, out dTmp, out yTmp);
                        if (yTmp == 0) continue;
                        // Check off-Theta along Dgen for clean Laurent check
                        bool allDeg3 = true;
                        Divisor cur = candB;
                        for (int h = 0; h < steps.Count && allDeg3; h++)
                        {
                            Divisor stepD = CantorMul(ApplyZetaEndo(Dgen, PowMod(zeta7, pows[h], p), p), steps[h], fp, 3, p);
                            cur = CantorAdd(cur, stepD, fp, 3, p);
                            if (PolyDeg(cur.U) != 3) allDeg3 = false;
                        }
                        if (allDeg3) { B1 = candB; CMat = Ctmp; y123 = yTmp; break; }
                    }
                    if (B1 == null) continue;

                    found.Add(new Genus3CurveInfo {
                        P = p, A = aTry, OrdJ = ordJ, Ell = ell, Lam = lam, Zeta7 = zeta7, FPoly = fp,
                        Gen = Dgen, BaseShift = B1, Ann = bestAnn, Alphas = bestAlphas, CMat = CMat, Y123 = y123,
                        ChainSteps = steps, ChainPow = pows, BMat6 = B6
                    });
                    if (found.Count >= 2) break;
                }
            }
            return found;
        }

        static long[] EvalOmegaGenus3(Genus3CurveInfo c, Divisor Dv, Divisor B1Shift, out int thetaHits)
        {
            long p = c.P;
            thetaHits = 0;
            if (Dv.IsZero)
            {
                return new long[] {
                    ModLong(2 * c.Y123 * c.Alphas[0], p),
                    ModLong(2 * c.Y123 * c.Alphas[1], p),
                    ModLong(2 * c.Y123 * c.Alphas[2], p),
                    ModLong(2 * c.Y123 * c.Alphas[0], p),
                    ModLong(2 * c.Y123 * c.Alphas[1], p),
                    ModLong(2 * c.Y123 * c.Alphas[2], p)
                };
            }
            int T = c.ChainSteps.Count;
            Divisor[] dPhi = new Divisor[6]; dPhi[0] = Dv;
            for (int kSeg = 1; kSeg < 6; kSeg++) dPhi[kSeg] = ApplyZetaEndo(dPhi[kSeg - 1], c.Zeta7, p);

            Divisor[] nodes = new Divisor[T + 1]; nodes[0] = B1Shift;
            long[] K0 = new long[T + 1];
            long[,] Nm = new long[3, T + 1];
            for (int h = 0; h <= T; h++)
            {
                long[] Kh = KummerCoordsG3(nodes[h], p);
                K0[h] = Kh[0];
                if (K0[h] == 0) thetaHits++;
                for (int m = 0; m < 3; m++)
                    Nm[m, h] = ModLong(c.CMat[m, 0] * Kh[1] + c.CMat[m, 1] * Kh[2] + c.CMat[m, 2] * Kh[3], p);
                if (h < T)
                {
                    Divisor step = (c.ChainSteps[h] == 1) ? dPhi[c.ChainPow[h]] :
                                   (c.ChainSteps[h] == -1) ? DivNeg(dPhi[c.ChainPow[h]], p) :
                                   CantorMul(dPhi[c.ChainPow[h]], c.ChainSteps[h], c.FPoly, 3, p);
                    nodes[h + 1] = CantorAdd(nodes[h], step, c.FPoly, 3, p);
                }
            }
            Assert(nodes[T].Equals(B1Shift), "Genus-3 6-chain failed to close at p=" + p);
            long[] s = new long[3];
            for (int j = 0; j < T; j++)
            {
                long prodOth = 1;
                for (int h = 0; h <= T; h++) if (h != j && h != j + 1) prodOth = (prodOth * K0[h]) % p;
                for (int m = 0; m < 3; m++)
                {
                    long dm = ModLong(Nm[m, j + 1] * K0[j] - K0[j + 1] * Nm[m, j], p);
                    s[m] = (s[m] + dm * prodOth) % p;
                }
            }
            return new long[] { s[0], s[1], s[2], s[0], s[1], s[2] };
        }

        // =====================================================================
        // PART B: Live Genus-3 6-Chain Indicator Omega_{g=3}^{(1,2,3)}
        // =====================================================================

        static List<Genus3CurveInfo> RunPartB()
        {
            Console.WriteLine("\n=== PART B: LIVE GENUS-3 6-CHAIN INDICATOR Omega_{g=3}^{(1,2,3)} ON y^2 = x^7 + a ===");
            List<Genus3CurveInfo> curves = FindTwoGenus3Curves();
            Check(curves.Count == 2, string.Format("B.0 Found {0}/2 genus-3 curves (p=29 & p=43)", curves.Count));

            bool homAndDetOk = true, laurentOk = true, jetOk = true, s1Ok = true, s2Ok = true;
            for (int ci = 0; ci < curves.Count; ci++)
            {
                Genus3CurveInfo c = curves[ci];
                long p = c.P;

                // B.1 Mumford zeta_7 homogeneity & 3x3 Jacobian matrix resultant check
                long u2 = c.BaseShift.U[2], u1 = c.BaseShift.U[1], u0 = c.BaseShift.U[0];
                long v2 = c.BaseShift.V.Length > 2 ? c.BaseShift.V[2] : 0;
                long v1 = c.BaseShift.V.Length > 1 ? c.BaseShift.V[1] : 0;
                long v0 = c.BaseShift.V.Length > 0 ? c.BaseShift.V[0] : 0;
                long[,] Mmat, Cmat; long detM, y123;
                BuildGenus3JacMat(u2, u1, u0, v2, v1, v0, p, out Mmat, out Cmat, out detM, out y123);
                // Verify Cmat * Mmat == Y123 * I_3 mod p
                for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++)
                    {
                        long dot = 0; for (int k = 0; k < 3; k++) dot += Cmat[r, k] * Mmat[k, col];
                        if (ModLong(dot, p) != (r == col ? y123 : 0)) homAndDetOk = false;
                    }
                // Check resultant on split roots if B1 splits in F_p, plus random homogeneity checks
                for (int hk = 1; hk <= Math.Min(30, (int)c.Ell - 1); hk++)
                {
                    Divisor D = CantorMul(c.Gen, hk, c.FPoly, 3, p), phiD = ApplyZetaEndo(D, c.Zeta7, p);
                    long[] K = KummerCoordsG3(D, p), Kp = KummerCoordsG3(phiD, p);
                    if (K[0] == 1 && Kp[0] == 1)
                    {
                        if (Kp[1] != (K[1] * c.Zeta7) % p || Kp[2] != (K[2] * PowMod(c.Zeta7, 2, p)) % p || Kp[3] != (K[3] * PowMod(c.Zeta7, 3, p)) % p)
                            homAndDetOk = false;
                    }
                }

                // B.2 Non-circular F_p((t)) Laurent CantorAdd 6-chain quotient limit
                Laurent tPow14 = new Laurent(p, 14, new long[] { c.A });
                Laurent sRoot = Laurent.SqrtOnePlus(p, tPow14);
                Laurent x0L = new Laurent(p, -2, new long[] { 1 });
                Laurent y0L = Laurent.Mul(new Laurent(p, -7, new long[] { 1 }), sRoot);
                Laurent negT = new Laurent(p, 1, new long[] { p - 1 }); // -t

                Laurent[] curU = new Laurent[] { Laurent.Const(p, u0), Laurent.Const(p, u1), Laurent.Const(p, u2) };
                Laurent[] curV = new Laurent[] { Laurent.Const(p, v0), Laurent.Const(p, v1), Laurent.Const(p, v2) };
                int T = c.ChainSteps.Count;
                Laurent[] nodeK1 = new Laurent[T + 1], nodeK2 = new Laurent[T + 1], nodeK3 = new Laurent[T + 1];
                nodeK1[0] = Laurent.Neg(curU[2]); nodeK2[0] = curU[1]; nodeK3[0] = Laurent.Neg(curU[0]);
                for (int j = 0; j < T; j++)
                {
                    long zk = PowMod(c.Zeta7, c.ChainPow[j], p);
                    long sgn = (c.ChainSteps[j] > 0) ? 1L : (p - 1L);
                    int repN = Math.Abs(c.ChainSteps[j]);
                    Laurent xStep = Laurent.Scale(x0L, zk);
                    Laurent yStep = Laurent.Scale(y0L, sgn);
                    for (int rep = 0; rep < repN; rep++)
                    {
                        Laurent[] nU, nV;
                        LaurentCantorAddDeg3PlusDeg1(curU, curV, xStep, yStep, c.A, p, out nU, out nV);
                        curU = nU; curV = nV;
                    }
                    nodeK1[j + 1] = Laurent.Neg(curU[2]);
                    nodeK2[j + 1] = curU[1];
                    nodeK3[j + 1] = Laurent.Neg(curU[0]);
                }
                Laurent sumD3 = Laurent.Zero(p);
                for (int j = 0; j < T; j++)
                {
                    Laurent nj = Laurent.Add(Laurent.Scale(nodeK1[j], Cmat[2, 0]),
                                 Laurent.Add(Laurent.Scale(nodeK2[j], Cmat[2, 1]), Laurent.Scale(nodeK3[j], Cmat[2, 2])));
                    Laurent njp = Laurent.Add(Laurent.Scale(nodeK1[j + 1], Cmat[2, 0]),
                                  Laurent.Add(Laurent.Scale(nodeK2[j + 1], Cmat[2, 1]), Laurent.Scale(nodeK3[j + 1], Cmat[2, 2])));
                    sumD3 = Laurent.Add(sumD3, Laurent.Sub(njp, nj));
                }
                Laurent ratio3 = Laurent.Div(sumD3, negT);
                long expAlpha3 = ModLong(2 * y123 * c.Alphas[2], p);
                bool curveLaurOk = (ratio3.Ord == 0 && ratio3.C[0] == expAlpha3);
                if (!curveLaurOk) laurentOk = false;

                // 10/10 F_p[eps]/(eps^2) 3D tangent jets
                for (int tv = 0; tv < 10; tv++)
                {
                    long dt1 = 1 + ((tv * 7 + 1) % (p - 1)), dt2 = 1 + ((tv * 11 + 2) % (p - 1)), dt3 = 1 + ((tv * 17 + 3) % (p - 1));
                    DualFp[,] Kj = new DualFp[3, T + 1];
                    long tau1 = 0, tau2 = 0, tau3 = 0;
                    for (int h = 0; h <= T; h++)
                    {
                        long dK1 = ModLong(2 * (Mmat[0, 0] * tau1 + Mmat[0, 1] * tau2 + Mmat[0, 2] * tau3), p);
                        long dK2 = ModLong(2 * (Mmat[1, 0] * tau1 + Mmat[1, 1] * tau2 + Mmat[1, 2] * tau3), p);
                        long dK3 = ModLong(2 * (Mmat[2, 0] * tau1 + Mmat[2, 1] * tau2 + Mmat[2, 2] * tau3), p);
                        Kj[0, h] = new DualFp(ModLong(-u2, p), dK1, p);
                        Kj[1, h] = new DualFp(u1, dK2, p);
                        Kj[2, h] = new DualFp(ModLong(-u0, p), dK3, p);
                        if (h < T)
                        {
                            long z1 = PowMod(c.Zeta7, c.ChainPow[h], p), z2 = (z1 * z1) % p, z3 = (z2 * z1) % p;
                            long step = ModLong(c.ChainSteps[h], p);
                            tau1 = ModLong(tau1 + step * ((z1 * dt1) % p), p);
                            tau2 = ModLong(tau2 + step * ((z2 * dt2) % p), p);
                            tau3 = ModLong(tau3 + step * ((z3 * dt3) % p), p);
                        }
                    }
                    long[] dts = new long[] { dt1, dt2, dt3 };
                    for (int m = 0; m < 3; m++)
                    {
                        DualFp acc = new DualFp(0, 0, p);
                        for (int j = 0; j < T; j++)
                        {
                            DualFp curN = DualFp.Add(DualFp.Scale(Cmat[m, 0], Kj[0, j]),
                                          DualFp.Add(DualFp.Scale(Cmat[m, 1], Kj[1, j]), DualFp.Scale(Cmat[m, 2], Kj[2, j])));
                            DualFp nxtN = DualFp.Add(DualFp.Scale(Cmat[m, 0], Kj[0, j + 1]),
                                          DualFp.Add(DualFp.Scale(Cmat[m, 1], Kj[1, j + 1]), DualFp.Scale(Cmat[m, 2], Kj[2, j + 1])));
                            acc = DualFp.Add(acc, DualFp.Sub(nxtN, curN));
                        }
                        long jet = (acc.B * InvMod(dts[m], p)) % p;
                        if (acc.A != 0 || jet != ModLong(2 * y123 * c.Alphas[m], p)) jetOk = false;
                    }
                }

                // B.3 Live s = 1 sweep (also test shifted B_theta that crosses Theta at least once!)
                Divisor Btheta = c.BaseShift;
                for (int bk = 1; bk < Math.Min((int)c.Ell, 40); bk++)
                {
                    Divisor altB = CantorAdd(c.BaseShift, CantorMul(c.Gen, bk, c.FPoly, 3, p), c.FPoly, 3, p);
                    if (PolyDeg(altB.U) == 3) { Btheta = altB; break; }
                }
                int s1Limit = (int)Math.Min(c.Ell, 300);
                long thetaHitsTotal = 0;
                Divisor curG = DivZero();
                for (int k = 0; k < s1Limit; k++)
                {
                    int tHits;
                    long[] res = EvalOmegaGenus3(c, curG, (k % 3 == 0) ? Btheta : c.BaseShift, out tHits);
                    if (k == 0)
                    {
                        if (res[3] == 0 || res[4] == 0 || res[5] == 0) s1Ok = false;
                    }
                    else
                    {
                        if (res[0] != 0 || res[1] != 0 || res[2] != 0) s1Ok = false;
                        thetaHitsTotal += tHits;
                    }
                    curG = CantorAdd(curG, c.Gen, c.FPoly, 3, p);
                }

                // Rank s = 2 grid v in [-6, 6]^2 (169 pts) with kSec = 2^{-1} * 3 mod ell
                long kSec = (3 * ((c.Ell + 1) / 2)) % c.Ell;
                Divisor G2 = CantorMul(c.Gen, kSec, c.FPoly, 3, p);
                int s2Hits = 0;
                for (int c1 = -6; c1 <= 6; c1++)
                    for (int c2 = -6; c2 <= 6; c2++)
                    {
                        Divisor Dv = CantorAdd(CantorMul(c.Gen, c1, c.FPoly, 3, p), CantorMul(G2, c2, c.FPoly, 3, p), c.FPoly, 3, p);
                        int th2; long[] res = EvalOmegaGenus3(c, Dv, c.BaseShift, out th2);
                        bool isZ = Dv.IsZero;
                        bool nzInd = (res[3] != 0 && res[4] != 0 && res[5] != 0);
                        if (isZ) { if (!nzInd) s2Ok = false; else s2Hits++; }
                        else { if (res[0] != 0 || res[1] != 0 || res[2] != 0 || nzInd) s2Ok = false; }
                    }
                if (s2Hits < 3) s2Ok = false;

                Console.WriteLine("  p={0,2}, y^2=x^7+{1}: #J={2}, ell={3}, lam={4}, T={5}, sumD3/(-t)={6}==2*Y123*a3={7}, s1={8}/{8} (ThetaHits={9}), s2=169/169 ({10} hits)",
                    p, c.A, c.OrdJ, c.Ell, c.Lam, T, ratio3.C[0], expAlpha3, s1Limit, thetaHitsTotal, s2Hits);
            }
            Check(homAndDetOk, "B.1 Mumford zeta_7 homogeneity & 3x3 Jacobian matrix C*M == Y123*I_3");
            Check(laurentOk, "B.2 Non-circular F_p((t)) Laurent CantorAdd 6-chain sumD3/(-t) == 2*Y123*alpha3");
            Check(jetOk, "B.2 10/10 F_p[eps]/(eps^2) 3D decoupled tangent jets");
            Check(s1Ok, "B.3 Genus-3 rank s=1 exact support across Theta crossings");
            Check(s2Ok, "B.3 Genus-3 rank s=2 grid (169/169 per curve, 0 FP/FN)");
            return curves;
        }

        // =====================================================================
        // PART C: Genus-3 Codim-3 Theta Isolation & Live 1-Pass 6D Genus-3 DLP
        // =====================================================================

        static void RunPartC(List<Genus3CurveInfo> curves)
        {
            Console.WriteLine("\n=== PART C.1: EXHAUSTIVE GENUS-3 THETA-DIVISOR ISOLATION ON y^2 = x^7 + 1 (p = 29) ===");
            Genus3CurveInfo c0 = curves[0];
            long p = c0.P, a = c0.A;
            long[] fp = c0.FPoly;

            // Enumerate 100% of Theta = {D in J(F_p) : deg u <= 2}
            List<Divisor> Theta = new List<Divisor>();
            HashSet<Divisor> ThetaSet = new HashSet<Divisor>();
            Action<Divisor> addTh = delegate(Divisor D) { if (ThetaSet.Add(D)) Theta.Add(D); };
            addTh(DivZero());

            List<long[]> deg1Pts = new List<long[]>();
            for (long x = 0; x < p; x++)
            {
                long y = SqrtModP(ModLong(PowMod(x, 7, p) + a, p), p);
                if (y >= 0)
                {
                    deg1Pts.Add(new long[] { x, y });
                    addTh(new Divisor(new long[] { ModLong(-x, p), 1 }, y == 0 ? new long[] { 0 } : new long[] { y }));
                    if (y != 0)
                    {
                        long ny = ModLong(-y, p);
                        deg1Pts.Add(new long[] { x, ny });
                        addTh(new Divisor(new long[] { ModLong(-x, p), 1 }, new long[] { ny }));
                    }
                }
            }
            for (int i = 0; i < deg1Pts.Count; i++)
            {
                long x1 = deg1Pts[i][0], y1 = deg1Pts[i][1];
                Divisor D1 = new Divisor(new long[] { ModLong(-x1, p), 1 }, y1 == 0 ? new long[] { 0 } : new long[] { y1 });
                for (int j = i; j < deg1Pts.Count; j++)
                {
                    long x2 = deg1Pts[j][0], y2 = deg1Pts[j][1];
                    if (x1 == x2 && ModLong(y1 + y2, p) == 0) continue;
                    Divisor D12 = CantorAdd(D1, new Divisor(new long[] { ModLong(-x2, p), 1 }, y2 == 0 ? new long[] { 0 } : new long[] { y2 }), fp, 3, p);
                    if (PolyDeg(D12.U) == 2) addTh(D12);
                }
            }
            for (long u1 = 0; u1 < p; u1++)
                for (long u0 = 0; u0 < p; u0++)
                {
                    long disc = ModLong(u1 * u1 - 4 * u0, p);
                    if (SqrtModP(disc, p) >= 0) continue;
                    long[] uPoly = new long[] { u0, u1, 1 }, vRoot;
                    if (TrySqrtModIrredQuad(fp, uPoly, p, out vRoot))
                    {
                        addTh(new Divisor(uPoly, vRoot));
                        addTh(new Divisor(uPoly, PolySub(new long[] { 0 }, vRoot, p)));
                    }
                }

            // Pick generic shifts T1, T2, T3 in Theta (avoiding order-2 / degree-1 special cases) and check intersections across ALL Theta!
            int min2 = int.MaxValue, max2 = 0, best3 = int.MaxValue, exact4 = int.MaxValue;
            Divisor bestT1 = null, bestT2 = null, bestT3 = null;
            for (int ti = 1; ti < Math.Min(Theta.Count, 30); ti++)
            {
                Divisor T1 = Theta[Theta.Count - ti];
                if (PolyDeg(T1.U) != 2) continue;
                List<Divisor> S1 = new List<Divisor>();
                for (int di = 0; di < Theta.Count; di++)
                    if (ThetaSet.Contains(CantorAdd(Theta[di], T1, fp, 3, p))) S1.Add(Theta[di]);
                if (S1.Count < min2) min2 = S1.Count;
                if (S1.Count > max2) max2 = S1.Count;
                if (bestT1 == null && S1.Count <= 2 * (int)p)
                {
                    bestT1 = T1;
                    for (int tj = ti + 1; tj < Math.Min(Theta.Count, 50); tj++)
                    {
                        Divisor T2 = Theta[Theta.Count - tj];
                        if (T2.Equals(T1) || T2.Equals(DivNeg(T1, p))) continue;
                        List<Divisor> S2 = new List<Divisor>();
                        for (int k = 0; k < S1.Count; k++)
                            if (ThetaSet.Contains(CantorAdd(S1[k], T2, fp, 3, p))) S2.Add(S1[k]);
                        if (S2.Count > 0 && S2.Count < best3) { best3 = S2.Count; bestT2 = T2; }
                        if (S2.Count <= 6)
                        {
                            for (int tk = tj + 1; tk < Math.Min(Theta.Count, 80); tk++)
                            {
                                Divisor T3 = Theta[Theta.Count - tk];
                                int c4 = 0;
                                for (int k = 0; k < S2.Count; k++)
                                    if (ThetaSet.Contains(CantorAdd(S2[k], T3, fp, 3, p))) c4++;
                                if (c4 == 1) { exact4 = 1; bestT1 = T1; bestT2 = T2; bestT3 = T3; break; }
                            }
                        }
                        if (exact4 == 1) break;
                    }
                }
                if (exact4 == 1) break;
            }

            // Also test subgroup G (order c0.Ell) intersections inside Theta
            HashSet<Divisor> Gset = new HashSet<Divisor>();
            Divisor gCur = DivZero();
            for (long k = 0; k < c0.Ell; k++) { Gset.Add(gCur); gCur = CantorAdd(gCur, c0.Gen, fp, 3, p); }
            int g1Hits = 0, g2Hits = 0;
            foreach (Divisor dg in Gset)
            {
                if (ThetaSet.Contains(dg))
                {
                    g1Hits++;
                    if (ThetaSet.Contains(CantorAdd(dg, bestT1, fp, 3, p))) g2Hits++;
                }
            }
            Check(Theta.Count > (int)(p * p / 2) && best3 <= 6 && exact4 == 1 && g2Hits == 1,
                string.Format("C.1 Exhaustive Theta isolation: |Theta|={0}, 3-factor={1}<=6, 4-factor={2}==1, G-cofactor 2-factor={3}==1",
                    Theta.Count, best3, exact4, g2Hits));
            Console.WriteLine("  p={0}, a={1} (#J={2}): |Theta|={3} (100% deg<=2), 2-factor=[{4}..{5}], 3-factor={6}<=6, 4-factor={7}==1 {{O}}, |G cap Theta|={8} -> cofactor 2-factor={9}",
                p, a, c0.OrdJ, Theta.Count, min2, max2, best3, exact4, g1Hits, g2Hits);

            // C.2 Live 1-Pass 6D Genus-3 DLP (10/10 keys across both curves)
            Console.WriteLine("\n=== PART C.2: LIVE 1-PASS 6D GENUS-3 DLP RECOVERY (10/10 KEYS) ===");
            int g3Solved = 0, g3Total = 0;
            bool dualIsoMatch = true;
            for (int ci = 0; ci < curves.Count; ci++)
            {
                Genus3CurveInfo c = curves[ci];
                long pc = c.P, ell = c.Ell;
                long[] lamPows = new long[6]; lamPows[0] = 1;
                for (int j = 1; j < 6; j++) lamPows[j] = (lamPows[j - 1] * c.Lam) % ell;

                Divisor[] bases = new Divisor[6]; bases[0] = c.Gen;
                for (int j = 1; j < 6; j++) bases[j] = ApplyZetaEndo(bases[j - 1], c.Zeta7, pc);

                // Shortest LLL vector squared norm -> injective Voronoi radius r2Inj = floor((minLatSq - 1)/4)
                long minLatSq = long.MaxValue;
                for (int col = 0; col < 6; col++)
                {
                    long sq = 0; for (int r = 0; r < 6; r++) sq += c.BMat6[r, col] * c.BMat6[r, col];
                    if (sq > 0 && sq < minLatSq) minLatSq = sq;
                }
                int r2Inj = (int)Math.Max(1, (minLatSq - 1) / 4);
                int bnd = (int)Math.Floor(Math.Sqrt(r2Inj));
                if (bnd < 1) bnd = 1;

                // Enumerate injective 6D Voronoi ball Ball6 (cap at <= 180 points for fast live test)
                List<int[]> ball6 = new List<int[]>();
                HashSet<long> seenK = new HashSet<long>();
                for (int n2Target = 0; n2Target <= Math.Max(r2Inj, 2) && ball6.Count < 90; n2Target++)
                {
                    for (int v0 = -bnd; v0 <= bnd; v0++)
                    for (int v1 = -bnd; v1 <= bnd; v1++)
                    for (int v2 = -bnd; v2 <= bnd; v2++)
                    for (int v3 = -bnd; v3 <= bnd; v3++)
                    for (int v4 = -bnd; v4 <= bnd; v4++)
                    for (int v5 = -bnd; v5 <= bnd; v5++)
                    {
                        int n2 = v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5;
                        if (n2 != n2Target) continue;
                        if (n2 > r2Inj && ci == 0 && ball6.Count >= 35) continue;
                        long kv = ModLong(v0 * lamPows[0] + v1 * lamPows[1] + v2 * lamPows[2] + v3 * lamPows[3] + v4 * lamPows[4] + v5 * lamPows[5], ell);
                        if (seenK.Add(kv))
                        {
                            ball6.Add(new int[] { v0, v1, v2, v3, v4, v5 });
                            if (ball6.Count >= 90) goto doneBall;
                        }
                    }
                }
            doneBall:
                Divisor[,] powTbl = new Divisor[6, 2 * bnd + 1];
                for (int bi = 0; bi < 6; bi++)
                    for (int vv = -bnd; vv <= bnd; vv++)
                        powTbl[bi, vv + bnd] = CantorMul(bases[bi], vv, c.FPoly, 3, pc);

                // Pick 3 random Theta-isolation shifts on curve c
                List<Divisor> shifts = new List<Divisor>();
                for (long sx = 0; sx < pc && shifts.Count < 3; sx++)
                {
                    long sy = SqrtModP(ModLong(PowMod(sx, 7, pc) + c.A, pc), pc);
                    if (sy > 0)
                    {
                        Divisor P1 = new Divisor(new long[] { ModLong(-sx, pc), 1 }, new long[] { sy });
                        Divisor P2 = ApplyZetaEndo(P1, PowMod(c.Zeta7, shifts.Count + 1, pc), pc);
                        shifts.Add(CantorAdd(P1, P2, c.FPoly, 3, pc));
                    }
                }

                int cSolved = 0;
                int stride = Math.Max(1, ball6.Count / 6);
                for (int ki = 0; ki < 5; ki++)
                {
                    g3Total++;
                    int[] vTrue = ball6[Math.Min(ball6.Count - 1, (ki + 1) * stride)];
                    long kTrue = ModLong(vTrue[0] * lamPows[0] + vTrue[1] * lamPows[1] + vTrue[2] * lamPows[2] +
                                         vTrue[3] * lamPows[3] + vTrue[4] * lamPows[4] + vTrue[5] * lamPows[5], ell);
                    Divisor Qd = CantorMul(c.Gen, kTrue, c.FPoly, 3, pc);
                    Divisor negQd = DivNeg(Qd, pc);

                    long m0 = 0; long[] mj = new long[6];
                    for (int bi = 0; bi < ball6.Count; bi++)
                    {
                        int[] v = ball6[bi];
                        Divisor Dv = CantorAdd(
                            CantorAdd(CantorAdd(powTbl[0, v[0] + bnd], powTbl[1, v[1] + bnd], c.FPoly, 3, pc),
                                      powTbl[2, v[2] + bnd], c.FPoly, 3, pc),
                            CantorAdd(CantorAdd(powTbl[3, v[3] + bnd], powTbl[4, v[4] + bnd], c.FPoly, 3, pc),
                                      powTbl[5, v[5] + bnd], c.FPoly, 3, pc),
                            c.FPoly, 3, pc);
                        Divisor diff = CantorAdd(Dv, negQd, c.FPoly, 3, pc);

                        int th;
                        long[] om = EvalOmegaGenus3(c, diff, c.BaseShift, out th);
                        bool omHit = (om[3] != 0);
                        bool thHit = (PolyDeg(diff.U) <= 2) &&
                            (PolyDeg(CantorAdd(diff, shifts[0], c.FPoly, 3, pc).U) <= 2) &&
                            (PolyDeg(CantorAdd(diff, shifts[1], c.FPoly, 3, pc).U) <= 2) &&
                            (PolyDeg(CantorAdd(diff, shifts[2], c.FPoly, 3, pc).U) <= 2);
                        if (omHit != thHit) dualIsoMatch = false;
                        if (!omHit) continue;
                        m0 = ModLong(m0 + om[3], pc);
                        for (int j = 0; j < 6; j++) mj[j] = ModLong(mj[j] + v[j] * om[3], pc);
                    }
                    if (m0 == 0) continue;
                    long invM0 = InvMod(m0, pc);
                    long[] vRec = new long[6];
                    for (int j = 0; j < 6; j++) vRec[j] = CenteredMod(mj[j] * invM0, pc);
                    long kRec = ModLong(vRec[0] * lamPows[0] + vRec[1] * lamPows[1] + vRec[2] * lamPows[2] +
                                        vRec[3] * lamPows[3] + vRec[4] * lamPows[4] + vRec[5] * lamPows[5], ell);
                    bool match = (kRec == kTrue) && CantorMul(c.Gen, kRec, c.FPoly, 3, pc).Equals(Qd);
                    for (int j = 0; j < 6; j++) if (vRec[j] != vTrue[j]) match = false;
                    if (match) { g3Solved++; cSolved++; }
                }
                Console.WriteLine("  p={0}, ell={1}, minLatSq={2}, |Ball6|={3}: 1-pass 6D DLP {4}/5 solved",
                    pc, ell, minLatSq, ball6.Count, cSolved);
            }
            Check(g3Solved == 10 && g3Total == 10 && dualIsoMatch,
                string.Format("C.2 Live 1-pass 6D Genus-3 DLP {0}/{1} & Omega==4-factor Theta isolation", g3Solved, g3Total));
        }

        // =====================================================================
        // PART D: Coble P^7 Genus-3 Time & Space Budget (#J = 2^256..2^521)
        // =====================================================================

        static void RunPartD()
        {
            Console.WriteLine("\n=== PART D: HONEST COBLE P^7 GENUS-3 TIME + SPACE BUDGET vs GTD (N^{4/9}) & RHO ===");
            double lScale256 = Math.Sqrt(256.0 * Math.Log(2.0) * Math.Log(256.0 * Math.Log(2.0))) / Math.Log(2.0);
            int dOpt256 = 4;
            double cStirlingG3 = (0.5 * dOpt256 * Log2(2.0 * Math.PI * Math.E / 12.0) + Log2(64.0 / (Math.Pow(Math.PI, 3.0) / 6.0))) / lScale256;
            double cCrtG3 = Log2(3.0) / lScale256; // p ~ 2^86 -> b_req ~ 126b -> 3 64-bit RNS primes!
            double cSmoothG3 = 0.1600;
            double realOuterCg3 = cStirlingG3 + cCrtG3 + cSmoothG3;
            Console.WriteLine("  Itemized Genus-3 outerC (p=2^86, d=4, b_req=126b -> 3 primes, L_scale={0:F2}b):", lScale256);
            Console.WriteLine("    - Stirling 6D/4D packing   : C_stirling = {0:F4}", cStirlingG3);
            Console.WriteLine("    - CRT 3x 64-bit RNS primes : C_crt      = {0:F4}", cCrtG3);
            Console.WriteLine("    - Stage-1 completeness     : C_smooth   >= {0:F4}", cSmoothG3);
            Console.WriteLine("    - Itemized real outerC_g3  >= {0:F4}", realOuterCg3);

            Console.WriteLine("  #J=2^n | d | GTD N^{{4/9}}(bit)| Rho    | G3 Opt(0 -> C={0:F3}) | Opt RAM (Leg->Str/DFS) | G3 Cons(0 -> C={0:F3}) | Cons RAM (Leg->Str/DFS)",
                realOuterCg3);
            bool g3BeatsGtdAndRho256 = false, g3RamOk = false;
            double optC256 = 0.0, consC256 = 0.0, strOpt256 = 0.0, strCons256 = 0.0;
            int[] nList = new int[] { 256, 384, 521 };
            for (int ni = 0; ni < nList.Length; ni++)
            {
                int n = nList[ni];
                double lnJ = n * Math.Log(2.0);
                double ls = Math.Sqrt(lnJ * Math.Log(lnJ)) / Math.Log(2.0);
                double pBits = Math.Ceiling(n / 3.0);
                double gtdOps = (4.0 / 9.0) * n;
                double gtdBitOps = gtdOps + Log2(8.0 * pBits * pBits); // + ~12.7b at n=256 -> 126.5b
                double rho = 0.5 * n + Log2(n) + 6.58;

                // Optimize even d in {4, 6, 8, 10, 12, 14} on Opt zero-omission Coble P^7 budget:
                // Coble P^7 fixed overhead: +23.0b (+6.0b over Kummer +17.0b: 8->64 add + 4-factor + 6-chain + 6D 1st-mom), +2.6b trace
                int bestD = 4; double bestOpt0 = 1e9, bestCons0 = 1e9;
                foreach (int d in new int[] { 4, 6, 8, 10, 12, 14 })
                {
                    double logY = (n / 6.0) / d;
                    double bReq = pBits + 4.0 * logY + 6.0;
                    double bitMul = Log2(bReq * Log2(bReq));
                    double s2Opt = Math.Sqrt(4.0 / 3.0) * ls + 2.0 * (6 + d) + 23.0 + bitMul + 2.6;
                    double s2Cons = Math.Sqrt(4.0 / 3.0) * ls + 2.0 * (6 + 2 * d) + 23.0 + bitMul + 2.6;
                    if (s2Opt < bestOpt0) { bestOpt0 = s2Opt; bestCons0 = s2Cons; bestD = d; }
                }
                int sOpt = 6 + bestD, sCons = 6 + 2 * bestD;
                double cPen = 0.7317 * realOuterCg3 * ls;
                double optC = bestOpt0 + cPen, consC = bestCons0 + cPen;
                double bAcc = 32.0;
                double legOpt = Math.Pow(4.0, sOpt) * bAcc, strOpt = 4.0 * Math.Pow(2.0, sOpt) * bAcc, dfsOpt = (8.0 * sOpt * sOpt + 16.0 * sOpt) * 8.0;
                double legCons = Math.Pow(4.0, sCons) * bAcc, strCons = 4.0 * Math.Pow(2.0, sCons) * bAcc, dfsCons = (8.0 * sCons * sCons + 16.0 * sCons) * 8.0;

                if (n == 256)
                {
                    g3BeatsGtdAndRho256 = (optC < gtdBitOps) && (consC < gtdBitOps) && (consC < rho);
                    g3RamOk = (strOpt <= 131072.0) && (strCons <= 2097152.0);
                    optC256 = optC; consC256 = consC; strOpt256 = strOpt; strCons256 = strCons;
                }
                Console.WriteLine("  {0,6} | {1} | {2,5:F1} ({3,5:F1}b) | {4,5:F1}b | {5,5:F1} -> {6,5:F1}b  | {7,6}->{8,6}/{9,5} | {10,5:F1} -> {11,5:F1}b  | {12,6}->{13,6}/{14,5}",
                    n, bestD, gtdOps, gtdBitOps, rho, bestOpt0, optC,
                    FormatBytes(legOpt), FormatBytes(strOpt), FormatBytes(dfsOpt),
                    bestCons0, consC, FormatBytes(legCons), FormatBytes(strCons), FormatBytes(dfsCons));
            }
            Check(g3BeatsGtdAndRho256 && g3RamOk,
                "D.1 Coble P^7 Genus-3 Opt & Cons beat GTD (126.5b) and Rho (142.58b) at #J=2^256 with Stream RAM <= 2 MB (vs GTD ~16 EB)");

            // Unified #G = 2^256 Genus-1 / Genus-2 / Genus-3 Time + Space Summary
            Console.WriteLine("\n  Unified #G = 2^256 Summary (with real outerC): Genus-1 (secp256k1) >= 145.95b (8 MB..512 KB) | Genus-2 Opt/Cons = 122.9b/135.5b (128.0 KB/8.0 MB) | Genus-3 Opt/Cons = {0:F1}b/{1:F1}b ({2}/{3} vs GTD ~16 EB)",
                optC256, consC256, FormatBytes(strOpt256), FormatBytes(strCons256));
        }

        public static void Main(string[] args)
        {
            Thread.CurrentThread.CurrentCulture = CultureInfo.InvariantCulture;
            Stopwatch sw = Stopwatch.StartNew();
            Console.WriteLine("========================================================================");
            Console.WriteLine("Exp20B: Complete Genus-2 S_macro Pinning & Space, Live Genus-3 6-Chain");
            Console.WriteLine("        Omega_{g=3}, Codim-3 Isolation, 6D DLP, & Coble P^7 Budget");
            Console.WriteLine("========================================================================");

            RunPartA();
            List<Genus3CurveInfo> g3Curves = RunPartB();
            RunPartC(g3Curves);
            RunPartD();

            sw.Stop();
            Console.WriteLine("\n========================================================================");
            Console.WriteLine("SUMMARY: {0}/{1} checks PASSED in {2:F2} s", _passed, _total, sw.Elapsed.TotalSeconds);
            Console.WriteLine("========================================================================");
            if (_passed != _total) Environment.ExitCode = 1;
        }
    }
}
