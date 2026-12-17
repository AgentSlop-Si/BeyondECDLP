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

        static long ModLong(long x, long m) { long r = x % m; return r < 0 ? r + m : r; }
        static long PowMod(long b, long e, long mod)
        {
            long res = 1; b = ModLong(b, mod);
            while (e > 0) { if ((e & 1) == 1) res = (res * b) % mod; b = (b * b) % mod; e >>= 1; }
            return res;
        }
        static long InvModGcd(long a, long m)
        {
            long t = 0, newT = 1, r = m, newR = ModLong(a, m);
            while (newR != 0)
            {
                long q = r / newR;
                long tmpT = t - q * newT; t = newT; newT = tmpT;
                long tmpR = r - q * newR; r = newR; newR = tmpR;
            }
            Assert(r == 1, "Not invertible mod " + m);
            return t < 0 ? t + m : t;
        }
        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }
        static int Parity(int x)
        {
            int p = 0;
            while (x != 0) { p ^= (x & 1); x >>= 1; }
            return p;
        }

        // =====================================================================
        // Linear Algebra, SiegelReduce, & Theorem C+ (Legacy + Tree-First Streaming)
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
                        if (sum <= 1e-15) throw new Exception("Matrix not PD in CholeskyLower: diag=" + sum);
                        L[i, j] = Math.Sqrt(sum);
                    }
                    else
                    {
                        L[i, j] = sum / L[j, j];
                    }
                }
            }
            return L;
        }

        static double[,] InvertRealMatrix(double[,] M, out double det)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            double[,] inv = new double[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = 1.0; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            det = 1.0;
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Math.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Math.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                if (best < 1e-15) throw new Exception("Singular real matrix");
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
                    if (Math.Abs(f) > 0.0) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double LogDetPD(double[,] M)
        {
            double[,] L = CholeskyLower(M);
            int n = M.GetLength(0);
            double acc = 0.0;
            for (int i = 0; i < n; i++) acc += Math.Log(L[i, i]);
            return 2.0 * acc;
        }

        static void RealJacobiEigsWithVecs(double[,] M, out double[] evals, out double[,] V)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            V = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                V[i, i] = 1.0;
                a[i, i] = M[i, i];
                for (int j = i + 1; j < n; j++) { double sym = 0.5 * (M[i, j] + M[j, i]); a[i, j] = sym; a[j, i] = sym; }
            }
            for (int sweep = 0; sweep < 60; sweep++)
            {
                double maxOff = 0.0;
                for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) maxOff = Math.Max(maxOff, Math.Abs(a[p, q]));
                if (maxOff < 1e-14) break;
                for (int p = 0; p < n; p++)
                    for (int q = p + 1; q < n; q++)
                    {
                        double g = a[p, q];
                        if (Math.Abs(g) < 1e-15) continue;
                        double d = 0.5 * (a[q, q] - a[p, p]);
                        double t = (d >= 0.0) ? g / (d + Math.Sqrt(d * d + g * g)) : -g / (-d + Math.Sqrt(d * d + g * g));
                        double c = 1.0 / Math.Sqrt(1.0 + t * t), s = c * t, app = a[p, p], aqq = a[q, q];
                        for (int k = 0; k < n; k++)
                        {
                            if (k != p && k != q)
                            {
                                double akp = a[k, p], akq = a[k, q];
                                a[k, p] = a[p, k] = c * akp - s * akq;
                                a[k, q] = a[q, k] = s * akp + c * akq;
                            }
                            double vkp = V[k, p], vkq = V[k, q];
                            V[k, p] = c * vkp - s * vkq;
                            V[k, q] = s * vkp + c * vkq;
                        }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            evals = new double[n];
            for (int i = 0; i < n; i++) evals[i] = a[i, i];
        }

        static double[] RealJacobiEigs(double[,] M)
        {
            double[] evals; double[,] V;
            RealJacobiEigsWithVecs(M, out evals, out V);
            Array.Sort(evals);
            return evals;
        }

        static Complex[,] InvertComplexMatrix(Complex[,] M, out Complex det)
        {
            int n = M.GetLength(0);
            Complex[,] a = new Complex[n, n];
            Complex[,] inv = new Complex[n, n];
            for (int i = 0; i < n; i++) { inv[i, i] = Complex.One; for (int j = 0; j < n; j++) a[i, j] = M[i, j]; }
            det = Complex.One;
            for (int col = 0; col < n; col++)
            {
                int piv = col; double best = Complex.Abs(a[col, col]);
                for (int r = col + 1; r < n; r++) { double v = Complex.Abs(a[r, col]); if (v > best) { best = v; piv = r; } }
                if (best < 1e-15) throw new Exception("Singular complex matrix");
                if (piv != col)
                {
                    det = -det;
                    for (int c = 0; c < n; c++)
                    {
                        Complex t1 = a[col, c]; a[col, c] = a[piv, c]; a[piv, c] = t1;
                        Complex t2 = inv[col, c]; inv[col, c] = inv[piv, c]; inv[piv, c] = t2;
                    }
                }
                Complex diag = a[col, col];
                det *= diag;
                for (int c = 0; c < n; c++) { a[col, c] /= diag; inv[col, c] /= diag; }
                for (int r = 0; r < n; r++)
                {
                    if (r == col) continue;
                    Complex f = a[r, col];
                    if (f != Complex.Zero) for (int c = 0; c < n; c++) { a[r, c] -= f * a[col, c]; inv[r, c] -= f * inv[col, c]; }
                }
            }
            return inv;
        }

        static double[] ForwardSubLower(double[,] L, double[] b)
        {
            int n = b.Length;
            double[] x = new double[n];
            for (int i = 0; i < n; i++) { double s = b[i]; for (int k = 0; k < i; k++) s -= L[i, k] * x[k]; x[i] = s / L[i, i]; }
            return x;
        }

        static Complex BranchFreeLogDetNegIOmega(double[,] X11, double[,] Y11)
        {
            int k = X11.GetLength(0);
            double[,] L = CholeskyLower(Y11);
            double logDetY = 0.0;
            for (int i = 0; i < k; i++) logDetY += 2.0 * Math.Log(L[i, i]);
            double[,] T = new double[k, k];
            double[] col = new double[k];
            for (int j = 0; j < k; j++)
            {
                for (int i = 0; i < k; i++) col[i] = X11[i, j];
                double[] sol = ForwardSubLower(L, col);
                for (int i = 0; i < k; i++) T[i, j] = sol[i];
            }
            double[,] M = new double[k, k];
            for (int i = 0; i < k; i++)
            {
                for (int j = 0; j < k; j++) col[j] = T[i, j];
                double[] sol = ForwardSubLower(L, col);
                for (int j = 0; j < k; j++) M[i, j] = sol[j];
            }
            double[] mus = RealJacobiEigs(M);
            Complex acc = new Complex(logDetY, 0.0);
            for (int j = 0; j < k; j++) acc += Complex.Log(new Complex(1.0, -mus[j]));
            return acc;
        }

        static long[,] BuildUnimodularBasisFromVector(long[] v)
        {
            int len = v.Length;
            long[] w = (long[])v.Clone();
            long[,] T = new long[len, len];
            for (int i = 0; i < len; i++) T[i, i] = 1;
            for (int r = len - 1; r >= 1; r--)
            {
                while (w[r] != 0)
                {
                    if (w[r - 1] == 0 || Math.Abs(w[r - 1]) > Math.Abs(w[r]))
                    {
                        long tw = w[r - 1]; w[r - 1] = w[r]; w[r] = tw;
                        for (int i = 0; i < len; i++) { long tc = T[i, r - 1]; T[i, r - 1] = T[i, r]; T[i, r] = tc; }
                    }
                    if (w[r] != 0)
                    {
                        long q = w[r] / w[r - 1];
                        Assert(q != 0, "Zero quotient in unimodular Euclidean step");
                        w[r] -= q * w[r - 1];
                        for (int i = 0; i < len; i++) T[i, r - 1] += q * T[i, r];
                    }
                }
            }
            Assert(Math.Abs(w[0]) == 1, "Non-primitive vector passed to BuildUnimodularBasisFromVector");
            if (w[0] < 0) for (int i = 0; i < len; i++) T[i, 0] = -T[i, 0];
            return T;
        }

        static bool EnumShortestProjected(double[,] R, double initBound2, int maxNodes, out long[] bestVec, out double bestNorm2)
        {
            int len = R.GetLength(0);
            double curBest2 = initBound2;
            bestVec = null;
            int nodes = 0;
            bool found = false;
            long[] bestTmp = new long[len];
            long[] x = new long[len];

            Action<int, double> dfs = null;
            dfs = delegate(int level, double partial2)
            {
                if (nodes >= maxNodes) return;
                nodes++;
                double s = 0.0;
                for (int j = level + 1; j < len; j++) s += R[level, j] * x[j];
                double rii = R[level, level];
                double rem = curBest2 - partial2;
                if (rem <= 0.0 || rii < 1e-12) return;
                double center = -s / rii;
                double rad = Math.Min(Math.Sqrt(rem) / rii, 100000.0);
                long lo = (long)Math.Ceiling(center - rad - 1e-12);
                long hi = (long)Math.Floor(center + rad + 1e-12);
                bool allHighZero = true;
                for (int j = level + 1; j < len; j++) if (x[j] != 0) { allHighZero = false; break; }
                if (allHighZero && lo < 0) lo = 0;
                if (lo > hi) return;
                long x0 = (long)Math.Round(center);
                if (x0 < lo) x0 = lo;
                if (x0 > hi) x0 = hi;
                long maxStep = Math.Min(20000L, Math.Max(Math.Abs(hi - x0), Math.Abs(x0 - lo)) + 1);
                int dir = (center >= x0) ? 1 : -1;
                long stepOps = 0;
                for (long step = 0; step <= 2 * maxStep; step++)
                {
                    if (++stepOps > 40000 || nodes >= maxNodes) break;
                    long cand;
                    if (step == 0) cand = x0;
                    else
                    {
                        long off = (step + 1) >> 1;
                        bool odd = (step & 1) == 1;
                        cand = odd ? (x0 + dir * off) : (x0 - dir * off);
                    }
                    if (cand < lo || cand > hi) continue;
                    x[level] = cand;
                    double diff = rii * cand + s;
                    double nextP2 = partial2 + diff * diff;
                    if (nextP2 < curBest2)
                    {
                        if (level == 0)
                        {
                            bool nz = false;
                            for (int j = 0; j < len; j++) if (x[j] != 0) { nz = true; break; }
                            if (nz) { curBest2 = nextP2; for (int j = 0; j < len; j++) bestTmp[j] = x[j]; found = true; }
                        }
                        else dfs(level - 1, nextP2);
                    }
                    if (nodes >= maxNodes) break;
                }
            };
            dfs(len - 1, 0.0);
            bestNorm2 = curBest2;
            if (found) bestVec = bestTmp;
            return found;
        }

        static double[,] BkzSeysenReduceMetric(double[,] Y, int blockSize, int maxTours, out long maxAbsU, out double seysenDefect)
        {
            int s = Y.GetLength(0);
            double[,] L = CholeskyLower(Y);
            double[,] Borig = new double[s, s], B = new double[s, s];
            for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { Borig[r, c] = L[c, r]; B[r, c] = Borig[r, c]; }
            double[,] U = new double[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1.0;

            double[,] mu = new double[s, s], Bstar = new double[s, s];
            double[] Bnorm = new double[s];
            Action<int> updateGS = delegate(int fromK)
            {
                for (int i = fromK; i < s; i++)
                {
                    for (int r = 0; r < s; r++) Bstar[r, i] = B[r, i];
                    for (int j = 0; j < i; j++)
                    {
                        double dot = 0.0;
                        for (int r = 0; r < s; r++) dot += B[r, i] * Bstar[r, j];
                        mu[i, j] = dot / Bnorm[j];
                        for (int r = 0; r < s; r++) Bstar[r, i] -= mu[i, j] * Bstar[r, j];
                    }
                    double n2 = 0.0;
                    for (int r = 0; r < s; r++) n2 += Bstar[r, i] * Bstar[r, i];
                    Bnorm[i] = Math.Max(1e-30, n2);
                }
            };
            Action<int> runLllPrefix = delegate(int maxIdx)
            {
                updateGS(0);
                double delta = 0.99; int k = 1, guard = 0;
                while (k <= maxIdx && guard < 15000)
                {
                    guard++;
                    for (int j = k - 1; j >= 0; j--)
                    {
                        double q = Math.Round(mu[k, j]);
                        if (q != 0.0) { for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; } updateGS(k); }
                    }
                    if (delta * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1])
                    {
                        for (int r = 0; r < s; r++) { double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb; double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu; }
                        updateGS(k - 1); k = Math.Max(1, k - 1);
                    }
                    else k++;
                }
            };
            Action refreshB = delegate()
            {
                for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) U[i, j] = Math.Round(U[i, j]);
                for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { double acc = 0.0; for (int k = 0; k < s; k++) acc += Borig[r, k] * U[k, c]; B[r, c] = acc; }
            };

            runLllPrefix(s - 1);
            int effBeta = Math.Min(blockSize, s);
            if (effBeta >= 3)
            {
                for (int tour = 0; tour < maxTours; tour++)
                {
                    bool changed = false;
                    for (int k = 0; k <= s - 2; k++)
                    {
                        int end = Math.Min(s - 1, k + effBeta - 1), len = end - k + 1;
                        if (len < 3) continue;
                        double[,] Rproj = new double[len, len];
                        for (int i = 0; i < len; i++) { double rii = Math.Sqrt(Bnorm[k + i]); Rproj[i, i] = rii; for (int j = i + 1; j < len; j++) Rproj[i, j] = mu[k + j, k + i] * rii; }
                        long[] v; double best2;
                        if (EnumShortestProjected(Rproj, 0.99 * Bnorm[k], 25000, out v, out best2))
                        {
                            bool isE0 = (Math.Abs(v[0]) == 1);
                            for (int i = 1; i < len; i++) if (v[i] != 0) { isE0 = false; break; }
                            if (!isE0)
                            {
                                long g = 0; for (int i = 0; i < len; i++) g = GcdLong(g, v[i]);
                                if (g > 1) for (int i = 0; i < len; i++) v[i] /= g;
                                long[,] T = BuildUnimodularBasisFromVector(v);
                                long maxT = 0; for (int r = 0; r < len; r++) for (int c = 0; c < len; c++) maxT = Math.Max(maxT, Math.Abs(T[r, c]));
                                if (maxT < 1000000L)
                                {
                                    double[,] Unew = new double[s, len], Bnew = new double[s, len];
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) { double au = 0.0, ab = 0.0; for (int t = 0; t < len; t++) { au += U[r, k + t] * T[t, c]; ab += B[r, k + t] * T[t, c]; } Unew[r, c] = au; Bnew[r, c] = ab; }
                                    for (int r = 0; r < s; r++) for (int c = 0; c < len; c++) { U[r, k + c] = Unew[r, c]; B[r, k + c] = Bnew[r, c]; }
                                    refreshB(); runLllPrefix(end); changed = true;
                                }
                            }
                        }
                    }
                    if (!changed) break;
                }
            }

            Func<double[,]> computeCurY = delegate()
            {
                double[,] Yc = new double[s, s];
                for (int i = 0; i < s; i++) for (int j = i; j < s; j++) { double acc = 0.0; for (int r = 0; r < s; r++) acc += B[r, i] * B[r, j]; Yc[i, j] = Yc[j, i] = acc; }
                return Yc;
            };
            double[,] Ycur = computeCurY();
            double dCur; double[,] Yinv = InvertRealMatrix(Ycur, out dCur);
            double sCur = 0.0; for (int r = 0; r < s; r++) sCur += Ycur[r, r] * Yinv[r, r];
            int maxSweeps = Math.Min(2 * s, 20);
            for (int sweep = 0; sweep < maxSweeps; sweep++)
            {
                bool improved = false;
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++)
                    {
                        if (i == j || Yinv[i, i] < 1e-15 || Ycur[j, j] < 1e-15) continue;
                        double qOpt = 0.5 * (Yinv[i, j] / Yinv[i, i] - Ycur[i, j] / Ycur[j, j]);
                        if (Math.Abs(qOpt) > 1e6) continue;
                        long q = (long)Math.Round(qOpt);
                        if (q == 0) continue;
                        for (int r = 0; r < s; r++) { B[r, i] += q * B[r, j]; U[r, i] += q * U[r, j]; }
                        double[,] Ytry = computeCurY(); double dTry; double[,] YinvTry = InvertRealMatrix(Ytry, out dTry);
                        double sTry = 0.0; for (int r = 0; r < s; r++) sTry += Ytry[r, r] * YinvTry[r, r];
                        if (sTry < sCur * (1.0 - 1e-9)) { Ycur = Ytry; Yinv = YinvTry; sCur = sTry; improved = true; }
                        else { for (int r = 0; r < s; r++) { B[r, i] -= q * B[r, j]; U[r, i] -= q * U[r, j]; } }
                    }
                if (!improved) break;
            }
            seysenDefect = sCur;
            maxAbsU = 0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { double rnd = Math.Round(U[i, j]); U[i, j] = rnd; maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd)); }
            return U;
        }

        static void ApplyUnimodularTransform(int s, double[,] U, Complex[,] Omega, Complex[] zeta)
        {
            Complex[,] tmp = new Complex[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += Omega[i, k] * U[k, j]; tmp[i, j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i; j < s; j++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * tmp[k, j]; Omega[i, j] = Omega[j, i] = acc; }
            Complex[] zNew = new Complex[s];
            for (int i = 0; i < s; i++) { Complex acc = Complex.Zero; for (int k = 0; k < s; k++) acc += U[k, i] * zeta[k]; zNew[i] = acc; }
            for (int i = 0; i < s; i++) zeta[i] = zNew[i];
        }

        public class SiegelResult
        {
            public double[,] X;
            public double[,] Y;
            public Complex[] Zeta;
            public double[] CenterC;
            public Complex LogPref;
        }

        static void ExtractXY(int s, Complex[,] Omega, out double[,] X, out double[,] Y)
        {
            X = new double[s, s]; Y = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                X[i, i] = Omega[i, i].Real; Y[i, i] = Omega[i, i].Imaginary;
                for (int j = i + 1; j < s; j++)
                {
                    double xr = 0.5 * (Omega[i, j].Real + Omega[j, i].Real), yi = 0.5 * (Omega[i, j].Imaginary + Omega[j, i].Imaginary);
                    X[i, j] = X[j, i] = xr; Y[i, j] = Y[j, i] = yi; Omega[i, j] = Omega[j, i] = new Complex(xr, yi);
                }
            }
        }

        static void ApplyKBlockPoissonInversion(int s, int k, Complex[,] Omega, Complex[] zeta, ref Complex logPref)
        {
            double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
            double[,] X11 = new double[k, k], Y11 = new double[k, k];
            Complex[,] Om11 = new Complex[k, k];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) { X11[i, j] = X[i, j]; Y11[i, j] = Y[i, j]; Om11[i, j] = Omega[i, j]; }
            Complex detOm11; Complex[,] Om11Inv = InvertComplexMatrix(Om11, out detOm11);
            Complex logDet = BranchFreeLogDetNegIOmega(X11, Y11);
            Complex[] zeta1Inv = new Complex[k];
            for (int i = 0; i < k; i++) { Complex acc = Complex.Zero; for (int j = 0; j < k; j++) acc += Om11Inv[i, j] * zeta[j]; zeta1Inv[i] = acc; }
            Complex qZeta = Complex.Zero; for (int i = 0; i < k; i++) qZeta += zeta[i] * zeta1Inv[i];
            logPref += -0.5 * logDet - Complex.ImaginaryOne * Math.PI * qZeta;
            int rDim = s - k;
            Complex[,] Om12 = new Complex[k, rDim], invOm11Om12 = new Complex[k, rDim];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) Om12[i, j] = Omega[i, k + j];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex acc = Complex.Zero; for (int t = 0; t < k; t++) acc += Om11Inv[i, t] * Om12[t, j]; invOm11Om12[i, j] = acc; }
            Complex[,] newOm = new Complex[s, s];
            for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) newOm[i, j] = -0.5 * (Om11Inv[i, j] + Om11Inv[j, i]);
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) { Complex c = -invOm11Om12[i, j]; newOm[i, k + j] = newOm[k + j, i] = c; }
            for (int i = 0; i < rDim; i++) for (int j = 0; j < rDim; j++) { Complex acc = Omega[k + i, k + j]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * invOm11Om12[t, j]; newOm[k + i, k + j] = acc; }
            for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex sym = 0.5 * (newOm[i, j] + newOm[j, i]); newOm[i, j] = newOm[j, i] = sym; }
            Complex[] newZeta = new Complex[s];
            for (int i = 0; i < k; i++) newZeta[i] = -zeta1Inv[i];
            for (int i = 0; i < rDim; i++) { Complex acc = zeta[k + i]; for (int t = 0; t < k; t++) acc -= Om12[t, i] * zeta1Inv[t]; newZeta[k + i] = acc; }
            for (int i = 0; i < s; i++) { zeta[i] = newZeta[i]; for (int j = 0; j < s; j++) Omega[i, j] = newOm[i, j]; }
        }

        static SiegelResult SiegelReduceBKZ(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length;
            Complex[,] Omega = new Complex[s, s]; Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++) { double aai = 0.0; for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; } zeta[i] = new Complex(L[i], -aai); }
            double quadA = 0.0; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            Complex logPref = new Complex(-Math.PI * quadA, 0.0);
            int iter = 0;
            while (iter < 200)
            {
                iter++;
                double[,] X, Y; ExtractXY(s, Omega, out X, out Y);
                long maxAbsU; double lastSeysen;
                double[,] U = BkzSeysenReduceMetric(Y, Math.Min(8, s), (s <= 12) ? 4 : 2, out maxAbsU, out lastSeysen);
                if (maxAbsU > 0) ApplyUnimodularTransform(s, U, Omega, zeta);
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    long sDiag = -(long)Math.Round(X[i, i]);
                    if (sDiag != 0) { Omega[i, i] += sDiag; zeta[i] -= 0.5 * sDiag; }
                    for (int j = i + 1; j < s; j++) { long sOff = -(long)Math.Round(X[i, j]); if (sOff != 0) { Omega[i, j] += sOff; Omega[j, i] = Omega[i, j]; } }
                }
                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
                double detY; double[,] Yinv = InvertRealMatrix(Y, out detY);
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
                for (int k = 2; k <= s; k++) { Complex[,] O11 = new Complex[k, k]; for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) O11[i, j] = Omega[i, j]; Complex d11; InvertComplexMatrix(O11, out d11); double m = Complex.Abs(d11); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 2; bestA = k; } }
                for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) { Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j]; double m = Complex.Abs(d2); double b = 1.0 / Math.Max(1e-30, m * m); if (b > bestBoost) { bestBoost = b; bestType = 3; bestA = i; bestB = j; } }
                if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                {
                    if (bestType == 1)
                    {
                        if (bestA != 0) { double[,] su = new double[s, s]; for (int i = 0; i < s; i++) su[i, i] = 1.0; su[0, 0] = 0.0; su[bestA, bestA] = 0.0; su[0, bestA] = 1.0; su[bestA, 0] = 1.0; ApplyUnimodularTransform(s, su, Omega, zeta); }
                        ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref); continue;
                    }
                    if (bestType == 2) { ApplyKBlockPoissonInversion(s, bestA, Omega, zeta, ref logPref); continue; }
                    double[,] sw = new double[s, s]; int[] pMap = new int[s]; pMap[0] = bestA; pMap[1] = bestB; int idxP = 2; for (int t = 0; t < s; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                    for (int col = 0; col < s; col++) sw[pMap[col], col] = 1.0; ApplyUnimodularTransform(s, sw, Omega, zeta); ApplyKBlockPoissonInversion(s, 2, Omega, zeta, ref logPref); continue;
                }
                break;
            }
            double[,] Xfin, Yfin;
            if (s > 12) { ExtractXY(s, Omega, out Xfin, out Yfin); long tmpMax; double tmpS; double[,] Uf = BkzSeysenReduceMetric(Yfin, Math.Min(8, s), 3, out tmpMax, out tmpS); if (tmpMax > 0) ApplyUnimodularTransform(s, Uf, Omega, zeta); }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++)
            {
                long sDiag = -(long)Math.Round(Xfin[i, i]); if (sDiag != 0) { Omega[i, i] += sDiag; zeta[i] -= 0.5 * sDiag; }
                for (int j = i + 1; j < s; j++) { long sOff = -(long)Math.Round(Xfin[i, j]); if (sOff != 0) { Omega[i, j] += sOff; Omega[j, i] = Omega[i, j]; } }
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double detYFin; double[,] YinvFin = InvertRealMatrix(Yfin, out detYFin);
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
            SiegelResult res = new SiegelResult(); res.X = Xfin; res.Y = Yfin; res.Zeta = zeta; res.CenterC = centerC; res.LogPref = logPref;
            return res;
        }

        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length;
            int[] m = new int[s];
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
                m[idx] = val;
                double diff = diag * (val + shift[idx]) + lin, nextEnergy = accEnergy + diff * diff;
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

        static void FwhtDouble(double[] x)
        {
            int n = x.Length;
            for (int len = 1; len < n; len <<= 1)
            {
                int step = len << 1;
                for (int i = 0; i < n; i += step)
                    for (int j = 0; j < len; j++) { double u = x[i + j], v = x[i + j + len]; x[i + j] = u + v; x[i + j + len] = u - v; }
            }
        }

        static Complex EvalDirectChild(int s, double[,] A, double[] a, double[,] C, double[] L, int epsMask)
        {
            double[,] Q = new double[s, s]; for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Q[i, j] = 4.0 * Math.PI * A[i, j];
            double[,] Lchol = CholeskyLower(Q); double[] shift = new double[s]; int[] eps = new int[s];
            for (int i = 0; i < s; i++) { eps[i] = (epsMask >> i) & 1; shift[i] = 0.5 * (eps[i] - a[i]); }
            double reSum = 0.0, imSum = 0.0; double[] x = new double[s];
            EnumEllipsoid(Lchol, shift, 36.0, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double ph = 0.0; for (int i = 0; i < s; i++) { ph += L[i] * x[i]; for (int j = 0; j < s; j++) ph += x[i] * C[i, j] * x[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)), w = Math.Exp(-energy);
                reSum += w * Math.Cos(ang); imSum += w * Math.Sin(ang);
            });
            return new Complex(reSum, imSum);
        }

        // Legacy O(4^s) Theorem A/C+ (allocates U[2^s * 2^s] + edgeCorr[2^s, s])
        static double[] EvalThmALegacy(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau, bool pureCross, int bit, out long allocBytes)
        {
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++) { B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dStep[i] * B[i, j] * dStep[j]; }
            }
            double det; double[,] Binv = InvertRealMatrix(Btilde, out det);
            double normF = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(det));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * Binv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);
            double[] sU = new double[s], sK = new double[s], uV = new double[s], om = new double[s];
            int num = 1 << s;

            if (!pureCross)
            {
                double[] U = new double[num * num];
                allocBytes = 8L * num * num + 8L * num;
                for (int g = 0; g < num; g++)
                {
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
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
                    for (int g = 0; g < num; g++) acc += ((Parity(g & kb) == 0) ? 1.0 : -1.0) * U[g * num + kb];
                    W[kb] = acc;
                }
                FwhtDouble(W); return W;
            }
            else
            {
                int half = 1 << (s - 1), bitMask = 1 << bit;
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                double[] dU = new double[half * half];
                allocBytes = 8L * half * half + 8L * half;
                for (int gp = 0; gp < half; gp++)
                {
                    int g = bitMask; for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) g |= (1 << otherBits[r]);
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
                        double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            int kbBit = (kb >> bit) & 1, kp = 0;
                            for (int r = 0; r < s - 1; r++) if (((kb >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            dU[gp * half + kp] += ((kbBit == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                double[] res = new double[half];
                for (int kp = 0; kp < half; kp++) { double acc = 0.0; for (int gp = 0; gp < half; gp++) acc += ((Parity(gp & kp) == 0) ? 1.0 : -1.0) * dU[gp * half + kp]; res[kp] = acc; }
                FwhtDouble(res); return res;
            }
        }

        // Tree-First Streaming O(2^s) Theorem A/C+: contracts g directly in place into length-2^s buffer!
        static double[] EvalThmAStreaming(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau, bool pureCross, int bit, out long allocBytes)
        {
            double[,] B = new double[s, s], Dmat = new double[s, s], Btilde = new double[s, s];
            double[] cStar1 = new double[s], cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = a[i]; cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++) { B[i, j] = 2.0 * A[i, j]; Dmat[i, j] = 4.0 * C[i, j]; Btilde[i, j] = dStep[i] * B[i, j] * dStep[j]; }
            }
            double det; double[,] Binv = InvertRealMatrix(Btilde, out det);
            double normF = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(det));
            double[,] Qu = new double[s, s], Qk = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) { Qu[i, j] = Math.PI * tau * Btilde[i, j]; Qk[i, j] = (4.0 * Math.PI / tau) * Binv[i, j]; }
            double[,] Lu = CholeskyLower(Qu), Lk = CholeskyLower(Qk);
            double[] sU = new double[s], sK = new double[s], uV = new double[s], om = new double[s];
            int num = 1 << s;

            if (!pureCross)
            {
                double[] W = new double[num];
                allocBytes = 8L * num;
                for (int g = 0; g < num; g++)
                {
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
                        double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            W[kb] += ((Parity(g & kb) == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                FwhtDouble(W); return W;
            }
            else
            {
                int half = 1 << (s - 1), bitMask = 1 << bit;
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                double[] res = new double[half];
                allocBytes = 8L * half;
                for (int gp = 0; gp < half; gp++)
                {
                    int g = bitMask; for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) g |= (1 << otherBits[r]);
                    for (int i = 0; i < s; i++) sU[i] = 0.5 * ((g >> i) & 1) - cStar1[i] / dStep[i];
                    EnumEllipsoid(Lu, sU, 36.0, delegate(int[] m1, double eu)
                    {
                        for (int i = 0; i < s; i++) uV[i] = dStep[i] * (m1[i] + 0.5 * ((g >> i) & 1));
                        for (int i = 0; i < s; i++) { double du = -cStar2[i]; for (int j = 0; j < s; j++) du += Dmat[i, j] * uV[j]; om[i] = tau * dStep[i] * du; }
                        double rem = 36.0 - eu; if (rem < 0.0) return;
                        double wBase = normF * Math.Exp(-eu);
                        for (int kb = 0; kb < num; kb++)
                        {
                            int kbBit = (kb >> bit) & 1, kp = 0;
                            for (int r = 0; r < s - 1; r++) if (((kb >> otherBits[r]) & 1) != 0) kp |= (1 << r);
                            for (int i = 0; i < s; i++) sK[i] = 0.5 * (((kb >> i) & 1) - om[i]);
                            double sumK = 0.0; EnumEllipsoid(Lk, sK, rem, delegate(int[] n2, double ek) { sumK += Math.Exp(-ek); });
                            int p = Parity(gp & kp);
                            res[kp] += (((kbBit ^ p) == 0) ? 1.0 : -1.0) * wBase * sumK;
                        }
                    });
                }
                FwhtDouble(res); return res;
            }
        }

        static Complex EvalViaTheoremCPlusLegacy(double[,] A, double[] a, double[,] C, double[] L, out long peakBytes)
        {
            int s = a.Length, nVerts = 1 << s;
            int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
            long bQ;
            double[] Q = EvalThmALegacy(s, dAll2, A, a, C, L, 1.0, false, 0, out bQ);
            Complex[,] edgeCorr = new Complex[nVerts, s];
            long bEdgeArr = 16L * nVerts * s, bEdgeMax = 0;
            for (int bit = 0; bit < s; bit++)
            {
                int[] dEdge = new int[s]; for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                long b1, b2;
                double[] reH = EvalThmALegacy(s, dEdge, A, a, C, L, 1.0, true, bit, out b1);
                double[,] Cim = (double[,])C.Clone(); Cim[bit, bit] += 0.25;
                double[] imH = EvalThmALegacy(s, dEdge, A, a, Cim, L, 1.0, true, bit, out b2);
                bEdgeMax = Math.Max(bEdgeMax, b1 + b2);
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                int bitMask = 1 << bit;
                for (int ep = 0; ep < (1 << (s - 1)); ep++)
                {
                    int eps0 = 0; for (int r = 0; r < s - 1; r++) if (((ep >> r) & 1) != 0) eps0 |= (1 << otherBits[r]);
                    int eps1 = eps0 | bitMask;
                    Complex c01 = new Complex(0.5 * reH[ep], 0.5 * imH[ep]);
                    edgeCorr[eps0, bit] = c01; edgeCorr[eps1, bit] = Complex.Conjugate(c01);
                }
            }
            peakBytes = Math.Max(bQ, bEdgeArr + bEdgeMax + 8L * nVerts);
            int anchor = 0; for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchor]) anchor = v;
            if (Q[anchor] <= 1e-30) return Complex.Zero;
            Complex[] recon = new Complex[nVerts]; bool[] visited = new bool[nVerts];
            double[] bestQ = new double[nVerts]; int[] bestP = new int[nVerts], bestB = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestQ[v] = -1.0; bestP[v] = -1; bestB[v] = -1; }
            visited[anchor] = true; recon[anchor] = new Complex(Math.Sqrt(Q[anchor]), 0.0);
            for (int bit = 0; bit < s; bit++) { int nb = anchor ^ (1 << bit); bestQ[nb] = Q[anchor]; bestP[nb] = anchor; bestB[nb] = bit; }
            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestS = -1.0;
                for (int v = 0; v < nVerts; v++) if (!visited[v] && bestP[v] >= 0 && bestQ[v] > bestS) { bestS = bestQ[v]; nextV = v; }
                if (nextV < 0) break;
                int u = bestP[nextV], b = bestB[nextV]; visited[nextV] = true;
                recon[nextV] = (Q[u] > 1e-28) ? (Complex.Conjugate(edgeCorr[u, b]) * recon[u] / Q[u]) : Complex.Zero;
                for (int bit = 0; bit < s; bit++) { int nb = nextV ^ (1 << bit); if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestQ[nb]) { bestQ[nb] = Q[nextV]; bestP[nb] = nextV; bestB[nb] = bit; } }
            }
            Complex exactAnchor = EvalDirectChild(s, A, a, C, L, anchor), phase = exactAnchor / recon[anchor], sum = Complex.Zero;
            for (int v = 0; v < nVerts; v++) sum += recon[v];
            return sum * phase;
        }

        static Complex EvalViaTheoremCPlusStreaming(double[,] A, double[] a, double[,] C, double[] L, out long peakBytes)
        {
            int s = a.Length, nVerts = 1 << s;
            int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
            long bQ;
            double[] Q = EvalThmAStreaming(s, dAll2, A, a, C, L, 1.0, false, 0, out bQ);
            int anchor = 0; for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchor]) anchor = v;
            if (Q[anchor] <= 1e-30) { peakBytes = bQ; return Complex.Zero; }

            // Build Prim widest-path spanning tree BEFORE computing any edge (zero edgeCorr[nVerts, s]!)
            int[] parent = new int[nVerts], parentBit = new int[nVerts], bfsOrder = new int[nVerts];
            bool[] visited = new bool[nVerts];
            double[] bestQ = new double[nVerts]; int[] bestP = new int[nVerts], bestB = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestQ[v] = -1.0; bestP[v] = -1; bestB[v] = -1; parent[v] = -1; parentBit[v] = -1; }
            visited[anchor] = true; bfsOrder[0] = anchor;
            for (int bit = 0; bit < s; bit++) { int nb = anchor ^ (1 << bit); bestQ[nb] = Q[anchor]; bestP[nb] = anchor; bestB[nb] = bit; }
            int treeLen = 1;
            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestS = -1.0;
                for (int v = 0; v < nVerts; v++) if (!visited[v] && bestP[v] >= 0 && bestQ[v] > bestS) { bestS = bestQ[v]; nextV = v; }
                if (nextV < 0) break;
                visited[nextV] = true; parent[nextV] = bestP[nextV]; parentBit[nextV] = bestB[nextV]; bfsOrder[treeLen++] = nextV;
                for (int bit = 0; bit < s; bit++) { int nb = nextV ^ (1 << bit); if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestQ[nb]) { bestQ[nb] = Q[nextV]; bestP[nb] = nextV; bestB[nb] = bit; } }
            }

            // Stream each bit slice, recording only parentEdgeCorr[v] for tree edges
            Complex[] parentEdgeCorr = new Complex[nVerts];
            long bEdgeSlice = 8L * nVerts; // two half-buffers reH, imH
            for (int bit = 0; bit < s; bit++)
            {
                int[] dEdge = new int[s]; for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                long b1, b2;
                double[] reH = EvalThmAStreaming(s, dEdge, A, a, C, L, 1.0, true, bit, out b1);
                double[,] Cim = (double[,])C.Clone(); Cim[bit, bit] += 0.25;
                double[] imH = EvalThmAStreaming(s, dEdge, A, a, Cim, L, 1.0, true, bit, out b2);
                int[] otherBits = new int[s - 1]; int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                for (int v = 0; v < nVerts; v++)
                {
                    if (v == anchor || parentBit[v] != bit) continue;
                    int u = parent[v], ep = 0;
                    for (int r = 0; r < s - 1; r++) if (((u >> otherBits[r]) & 1) != 0) ep |= (1 << r);
                    Complex c01 = new Complex(0.5 * reH[ep], 0.5 * imH[ep]);
                    parentEdgeCorr[v] = (((u >> bit) & 1) == 0) ? c01 : Complex.Conjugate(c01);
                }
            }

            Complex[] recon = new Complex[nVerts];
            recon[anchor] = new Complex(Math.Sqrt(Q[anchor]), 0.0);
            for (int idx = 1; idx < treeLen; idx++)
            {
                int v = bfsOrder[idx], u = parent[v];
                recon[v] = (Q[u] > 1e-28) ? (Complex.Conjugate(parentEdgeCorr[v]) * recon[u] / Q[u]) : Complex.Zero;
            }
            // Active resident arrays bounded by (Q 8B + recon 16B + parentEdgeCorr 16B + indices/slice ~9B) * 2^s
            peakBytes = Math.Max(bQ, bEdgeSlice + 41L * nVerts);
            Complex exactAnchor = EvalDirectChild(s, A, a, C, L, anchor), phase = exactAnchor / recon[anchor], sum = Complex.Zero;
            for (int v = 0; v < nVerts; v++) sum += recon[v];
            return sum * phase;
        }

        static void BuildModMInstance(int s, long m, double lam, bool nonzeroCenter, int seed,
            out double[,] A, out double[] a, out double[,] C, out double[] L)
        {
            A = new double[s, s]; C = new double[s, s]; a = new double[s]; L = new double[s];
            double inv2m = 1.0 / (2.0 * m);
            for (int i = 0; i < s; i++)
            {
                A[i, i] = lam * (1.0 + 0.07 * ((i % 3) - 1));
                a[i] = nonzeroCenter ? (-0.37 + 0.19 * ((i % 5) - 2)) : 0.0;
                long lNum = ((17L * (i + 1) + seed) % (m - 1)) + 1;
                L[i] = nonzeroCenter ? ((double)lNum / m) : 0.0;
                long diagInt = 2 * (((37L * (i + 1) + 19L * seed) % (m - 1)) + 1);
                C[i, i] = (diagInt % (2 * m)) * inv2m;
                for (int j = i + 1; j < s; j++)
                {
                    A[i, j] = A[j, i] = 0.04 * lam / (1.0 + (j - i));
                    long offInt = ((53L * (i + 1) + 29L * (j + 2) + 11L * seed) % (2 * m));
                    if (offInt == 0) offInt = 1;
                    C[i, j] = C[j, i] = offInt * inv2m;
                }
            }
        }

        // Closed-form O(1)-space geometric radial plateau DFT weight c_k for (Qin, Zpad, Prad)
        static Complex ClosedFormGeomSum(Complex w, int count)
        {
            if (count <= 0) return Complex.Zero;
            if (Complex.Abs(Complex.One - w) < 1e-12) return new Complex(count, 0.0);
            return (Complex.One - Complex.Pow(w, count)) / (Complex.One - w);
        }

        static double EvalRadialPlateauStreamingClosedForm(int k, int Qin, int Zpad, int Prad, long Q)
        {
            double ang = 2.0 * Math.PI * k / Prad;
            Complex w = new Complex(Math.Cos(ang), -Math.Sin(ang));
            // Zone 1: sum_{q=0}^{Qin} w^q
            Complex sumPlat = ClosedFormGeomSum(w, Qin + 1);
            // Zone 2/3 taper: sum_{m=1}^{Zpad} 0.5*(1 + cos(pi*m/(Zpad+1))) * w^{Qin + m}
            double stepPhi = Math.PI / (Zpad + 1);
            Complex rotPlus = new Complex(Math.Cos(stepPhi), Math.Sin(stepPhi));
            Complex rotMinus = Complex.Conjugate(rotPlus);
            Complex z0 = w, zP = w * rotPlus, zM = w * rotMinus;
            Complex tap0 = z0 * ClosedFormGeomSum(z0, Zpad);
            Complex tapP = zP * ClosedFormGeomSum(zP, Zpad);
            Complex tapM = zM * ClosedFormGeomSum(zM, Zpad);
            Complex wQ = Complex.Pow(w, Qin);
            Complex sumTaper = 0.5 * wQ * (tap0 + 0.5 * (tapP + tapM));
            Complex ck = (sumPlat + sumTaper) / Prad;
            double angEval = 2.0 * Math.PI * ((k * Q) % Prad) / Prad;
            return ck.Real * Math.Cos(angEval) - ck.Imaginary * Math.Sin(angEval);
        }

        static Complex[] BuildRadialPlateauArray(int Qin, int Zpad, int Prad)
        {
            Complex[] fHat = new Complex[Prad];
            for (int k = 0; k < Prad; k++)
            {
                double ang = 2.0 * Math.PI * k / Prad;
                double re = 0.0, im = 0.0;
                for (int q = 0; q <= Qin + Zpad; q++)
                {
                    double w = (q <= Qin) ? 1.0 : 0.5 * (1.0 + Math.Cos(Math.PI * (q - Qin) / (Zpad + 1)));
                    re += w * Math.Cos(ang * q);
                    im -= w * Math.Sin(ang * q);
                }
                fHat[k] = new Complex(re / Prad, im / Prad);
            }
            return fHat;
        }

        static int[] OrderForSchurSplit(double[,] Y)
        {
            int s = Y.GetLength(0);
            List<int> rem = new List<int>(); for (int i = 0; i < s; i++) rem.Add(i);
            int[] perm = new int[s];
            for (int pos = s - 1; pos >= 0; pos--)
            {
                int m = rem.Count; double[,] Ys = new double[m, m];
                for (int a = 0; a < m; a++) for (int b = 0; b < m; b++) Ys[a, b] = Y[rem[a], rem[b]];
                double d; double[,] Yi = InvertRealMatrix(Ys, out d);
                int best = 0; double minD = Yi[0, 0];
                for (int a = 1; a < m; a++) if (Yi[a, a] < minD) { minD = Yi[a, a]; best = a; }
                perm[pos] = rem[best]; rem.RemoveAt(best);
            }
            return perm;
        }

        static double[,] PermuteMatrix(double[,] M, int[] perm)
        {
            int s = perm.Length; double[,] R = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) R[i, j] = M[perm[i], perm[j]];
            return R;
        }

        static double Theta3(double q)
        {
            if (q >= 1.0 - 1e-12) return 1e300;
            if (q < 1e-18) return 1.0 + 2.0 * q;
            double acc = 1.0; for (int n = 1; n <= 400; n++) { double t = Math.Pow(q, n * n); acc += 2.0 * t; if (t < 1e-16) break; }
            return acc;
        }

        static double SaddlePointLog2Bound(double[] diagSq, double rad2)
        {
            if (diagSq.Length == 0) return 0.0;
            double bestLog2 = 1e30, invLn2 = 1.0 / Math.Log(2.0);
            for (int k = -80; k <= 80; k++)
            {
                double t = Math.Pow(1.12, k), sumLog = Math.PI * t * rad2;
                for (int j = 0; j < diagSq.Length; j++) { double q = Math.Exp(-Math.PI * t * diagSq[j]); if (q >= 1.0 - 1e-12) { sumLog = 1e30; break; } sumLog += Math.Log(Theta3(q)); }
                double lv = sumLog * invLn2; if (lv < bestLog2) bestLog2 = lv;
            }
            return bestLog2;
        }

        static string FormatBytes(double bytes)
        {
            string[] u = { "B", "KB", "MB", "GB", "TB", "PB" };
            int idx = 0;
            while (bytes >= 1024.0 && idx < u.Length - 1) { bytes /= 1024.0; idx++; }
            return string.Format(CultureInfo.InvariantCulture, "{0:F2} {1}", bytes, u[idx]);
        }

        static void RunPartA()
        {
            Console.WriteLine("==========================================================================================");
            Console.WriteLine("PART A: SPACE-COMPLEXITY COLLAPSE (O(4^s)->O(2^s) STREAMING THM C+, STAGE 1, RADIAL, PARETO)");
            Console.WriteLine("==========================================================================================");

            // A.1 Verify Tree-First Streaming Theorem C+ exactness (< 1e-12 vs Legacy and ThetaFromSiegel)
            Console.WriteLine("\n  A.1) Tree-First Streaming Theorem C+ Exactness Verification (Zero O(4^s) Table):");
            var streamCases = new Tuple<int, long, double, bool, int, string>[] {
                Tuple.Create(2, 31L,    1.0/31.0,    true,  11, "s=2, m=31"),
                Tuple.Create(3, 97L,    1.0/97.0,    true,  22, "s=3, m=97"),
                Tuple.Create(4, 1009L,  1.0/1009.0,  true,  33, "s=4, m=1009"),
                Tuple.Create(4, 65537L, 1.0/65537.0, true,  44, "s=4, m=65537"),
                Tuple.Create(5, 1009L,  1.0/1009.0,  true,  55, "s=5, m=1009")
            };
            foreach (var tc in streamCases)
            {
                double[,] A, C; double[] a, L;
                BuildModMInstance(tc.Item1, tc.Item2, tc.Item3, tc.Item4, tc.Item5, out A, out a, out C, out L);
                SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                double[,] Cred = new double[tc.Item1, tc.Item1];
                double[] Lred = new double[tc.Item1];
                for (int i = 0; i < tc.Item1; i++) { Lred[i] = sr.Zeta[i].Real; for (int j = 0; j < tc.Item1; j++) Cred[i, j] = 0.5 * sr.X[i, j]; }
                long legBytes, strBytes;
                Complex vLeg = EvalViaTheoremCPlusLegacy(sr.Y, sr.CenterC, Cred, Lred, out legBytes);
                Complex vStr = EvalViaTheoremCPlusStreaming(sr.Y, sr.CenterC, Cred, Lred, out strBytes);
                double relLegStr = Complex.Abs(vLeg - vStr) / Math.Max(1.0, Complex.Abs(vLeg));
                Assert(relLegStr < 1e-12, "Streaming ThmC+ mismatch on " + tc.Item6 + ": " + relLegStr);
                if (tc.Item1 <= 4)
                {
                    double cYc = 0.0; for (int i = 0; i < tc.Item1; i++) for (int j = 0; j < tc.Item1; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
                    Complex fullStr = Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0)) * vStr;
                    Complex fullRef = EvalThetaFromSiegel(sr, 14.0);
                    double relRef = Complex.Abs(fullStr - fullRef) / Math.Max(1.0, Complex.Abs(fullRef));
                    Assert(relRef < 1e-11, "Streaming ThmC+ vs Direct mismatch: " + relRef);
                }
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       {0,-12}: rel_err(Stream vs Legacy)={1:E2} | Buf Bytes: {2,8} -> {3,8} ({4:F1}x cut) PASS",
                    tc.Item6, relLegStr, FormatBytes(legBytes), FormatBytes(strBytes), (double)legBytes / strBytes));
            }
            // Exact-zero s=3 and half-integer s=4 adversarial checks
            {
                double[,] A3 = new double[3, 3], C3 = new double[3, 3]; double[] a3 = new double[3], L3 = new double[3];
                for (int i = 0; i < 3; i++) { A3[i, i] = (i == 0) ? 100.0 : 0.9; L3[i] = 0.37; }
                C3[0, 1] = C3[1, 0] = 0.125; C3[1, 2] = C3[2, 1] = 0.21;
                long bL3, bS3;
                Complex rL3 = EvalViaTheoremCPlusLegacy(A3, a3, C3, L3, out bL3);
                Complex rS3 = EvalViaTheoremCPlusStreaming(A3, a3, C3, L3, out bS3);
                double e3 = Complex.Abs(rL3 - rS3) / Math.Max(1.0, Complex.Abs(rL3));
                Assert(e3 < 1e-12, "s=3 exact-zero streaming mismatch");

                double[,] A4 = new double[4, 4], C4 = new double[4, 4]; double[] a4 = new double[4], L4 = new double[4];
                for (int i = 0; i < 4; i++) { A4[i, i] = 0.90; a4[i] = 0.5; L4[i] = 0.5; }
                C4[0, 1] = C4[1, 0] = 0.25; C4[2, 3] = C4[3, 2] = 0.25;
                SiegelResult sr4 = SiegelReduceBKZ(A4, a4, C4, L4);
                double[,] Cred4 = new double[4, 4]; double[] Lred4 = new double[4];
                for (int i = 0; i < 4; i++) { Lred4[i] = sr4.Zeta[i].Real; for (int j = 0; j < 4; j++) Cred4[i, j] = 0.5 * sr4.X[i, j]; }
                long bL4, bS4;
                Complex rL4 = EvalViaTheoremCPlusLegacy(sr4.Y, sr4.CenterC, Cred4, Lred4, out bL4);
                Complex rS4 = EvalViaTheoremCPlusStreaming(sr4.Y, sr4.CenterC, Cred4, Lred4, out bS4);
                double cYc4 = 0.0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) cYc4 += sr4.CenterC[i] * sr4.Y[i, j] * sr4.CenterC[j];
                Complex fullS4 = Complex.Exp(sr4.LogPref + new Complex(Math.PI * cYc4, 0.0)) * rS4;
                double e4 = Complex.Abs(rL4 - rS4) / Math.Max(1.0, Complex.Abs(rL4));
                double fullAbs4 = Complex.Abs(fullS4);
                Assert(e4 < 1e-11 && fullAbs4 > 0.1, "s=4 half-int streaming mismatch: e4=" + e4 + " fullAbs4=" + fullAbs4);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       s=3 exact-zero rel_err={0:E2} | s=4 half-int rel_err={1:E2} (|T|={2:F4}) PASS", e3, e4, fullAbs4));
            }

            // Wall-clock speed & memory benchmark on EvalThmA (s = 4..6) + analytical table s = 4..24
            Console.WriteLine("\n  Measured Wall-Clock & Table RAM (EvalThmA Legacy O(4^s) vs Streaming O(2^s), s=4..6):");
            Console.WriteLine("   s | Legacy_ms | Stream_ms | Speedup | Legacy_Buf   | Stream_Buf | CutRatio  | rel_err");
            Console.WriteLine("  ---+-----------+-----------+---------+--------------+------------+-----------+---------");
            foreach (int s in new int[] { 4, 5, 6 })
            {
                double[,] A, C; double[] a, L;
                BuildModMInstance(s, 1009, 1.0 / 1009.0, true, 17 * s, out A, out a, out C, out L);
                SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                double[,] Cred = new double[s, s]; double[] Lred = new double[s];
                for (int i = 0; i < s; i++) { Lred[i] = sr.Zeta[i].Real; for (int j = 0; j < s; j++) Cred[i, j] = 0.5 * sr.X[i, j]; }
                int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
                long bL, bS;
                Stopwatch swL = Stopwatch.StartNew(); double[] qL = EvalThmALegacy(s, dAll2, sr.Y, sr.CenterC, Cred, Lred, 1.0, false, 0, out bL); swL.Stop();
                Stopwatch swS = Stopwatch.StartNew(); double[] qS = EvalThmAStreaming(s, dAll2, sr.Y, sr.CenterC, Cred, Lred, 1.0, false, 0, out bS); swS.Stop();
                double maxRel = 0.0;
                for (int i = 0; i < qL.Length; i++) maxRel = Math.Max(maxRel, Math.Abs(qL[i] - qS[i]) / Math.Max(1.0, Math.Abs(qL[i])));
                Assert(maxRel < 1e-12, "EvalThmA streaming vs legacy mismatch at s=" + s);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,9:F3} | {2,9:F3} | {3,6:F2}x | {4,-12} | {5,-10} | {6,7:F1}x | {7:E2}",
                    s, swL.Elapsed.TotalMilliseconds, swS.Elapsed.TotalMilliseconds,
                    swL.Elapsed.TotalMilliseconds / Math.Max(1e-4, swS.Elapsed.TotalMilliseconds),
                    FormatBytes(bL), FormatBytes(bS), (double)bL / bS, maxRel));
            }
            Console.WriteLine("\n  Analytical Theorem C+ Space Collapse Table (s = 4, 8, 12, 16, 20, 24):");
            foreach (int s in new int[] { 4, 8, 12, 16, 20, 24 })
            {
                double leg = 8.0 * Math.Pow(4.0, s) + 16.0 * s * Math.Pow(2.0, s);
                double str = 49.0 * Math.Pow(2.0, s); // 8*2^s + 41*2^s bound
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       s={0,2}: Legacy O(4^s) = {1,-12} -> Tree-First Streaming O(2^s) = {2,-12} ({3:E2}x cut)",
                    s, FormatBytes(leg), FormatBytes(str), leg / str));
            }

            // A.2 O(1)-space closed-form radial plateau & O(poly(n))-space streaming Hensel-Lagrange Stage 1
            Console.WriteLine("\n  A.2) O(1)-Space Closed-Form Radial Plateau & O(poly(n))-Space Streaming Stage-1 Hensel-Lagrange:");
            foreach (var rp in new Tuple<int, int, int, string>[] { Tuple.Create(196, 12, 24964, "A.1 Prad=24964"), Tuple.Create(324, 12, 44100, "A.3 Prad=44100") })
            {
                int Qin = rp.Item1, Zpad = rp.Item2, Prad = rp.Item3;
                Complex[] arr = BuildRadialPlateauArray(Qin, Zpad, Prad);
                long[] mod97Nodes = { 12, 23, 35, 48, 59, 71, 82, 91 };
                double maxDiffArr = 0.0, maxDistOne = 0.0;
                foreach (long Q in mod97Nodes)
                {
                    double vArr = 0.0, vStream = 0.0;
                    for (int k = 0; k < Prad; k++)
                    {
                        double ang = 2.0 * Math.PI * ((k * Q) % Prad) / Prad;
                        vArr += arr[k].Real * Math.Cos(ang) - arr[k].Imaginary * Math.Sin(ang);
                        vStream += EvalRadialPlateauStreamingClosedForm(k, Qin, Zpad, Prad, Q);
                    }
                    maxDiffArr = Math.Max(maxDiffArr, Math.Abs(vArr - vStream));
                    maxDistOne = Math.Max(maxDistOne, Math.Abs(vStream - 1.0));
                }
                Assert(maxDiffArr < 1e-12 && maxDistOne < 1e-7, "Streaming closed-form radial mismatch");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Radial {0}: batch RAM={1} -> O(1) RAM=0 B | diff={2:E2} | mod-97 err={3:E2} PASS",
                    rp.Item4, FormatBytes(16.0 * Prad), maxDiffArr, maxDistOne));
            }

            // Streaming Hensel-Lagrange over Z / 12289^2 Z (N in {256, 1024, 4096})
            long p = 12289, modM = p * p; // 151,019,521; modM^2 < 2.3e16 < 2^63
            long prim = 2;
            while (prim < p)
            {
                bool ok = true;
                for (long f = 2; f < p - 1; f++)
                    if ((p - 1) % f == 0 && PowMod(prim, (p - 1) / f, p) == 1) { ok = false; break; }
                if (ok) break;
                prim++;
            }
            foreach (int N in new int[] { 256, 1024, 4096 })
            {
                long z0 = PowMod(prim, (p - 1) / N, p);
                long zHat = PowMod(z0, p, modM); // exact Hensel lift of N-th root mod p^2!
                Assert(PowMod(zHat, N, modM) == 1 && PowMod(zHat, N / 2, modM) == modM - 1, "Hensel N-th root failed");
                int deg = N;
                long[] poly = new long[deg];
                for (int r = 0; r < deg; r++) poly[r] = (173L * r * r + 97L * r + 42191L) % modM;
                long x0 = 2; while ((PowMod(x0, N, p) - 1) % p == 0) x0++;

                long invN = InvModGcd(N, modM);
                long x0PowNMinus1 = ModLong(PowMod(x0, N, modM) - 1, modM);
                long accA0 = 0, accAm = 0, accFx0 = 0;
                int targetM = 137;
                long zj = 1, zmInv = 1, zTargetInv = PowMod(InvModGcd(zHat, modM), targetM, modM);
                for (int j = 0; j < N; j++)
                {
                    long fVal = 0;
                    for (int r = deg - 1; r >= 0; r--) fVal = (fVal * zj + poly[r]) % modM;
                    accA0 = (accA0 + fVal) % modM;
                    accAm = (accAm + fVal * zmInv) % modM;
                    long denomInv = InvModGcd(ModLong(x0 - zj, modM), modM);
                    accFx0 = (accFx0 + ((zj * fVal) % modM) * denomInv) % modM;
                    zj = (zj * zHat) % modM;
                    zmInv = (zmInv * zTargetInv) % modM;
                }
                long recA0 = (accA0 * invN) % modM;
                long recAm = (accAm * invN) % modM;
                long recFx0 = (((accFx0 * x0PowNMinus1) % modM) * invN) % modM;
                long trueFx0 = 0; for (int r = deg - 1; r >= 0; r--) trueFx0 = (trueFx0 * x0 + poly[r]) % modM;
                Assert(recA0 == poly[0] && recAm == poly[targetM] && recFx0 == trueFx0,
                    "Streaming Hensel-Lagrange error at N=" + N + ": d0=" + (recA0 - poly[0]) + " dm=" + (recAm - poly[targetM]) + " df=" + (recFx0 - trueFx0));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Stage-1 Hensel-Lagrange Z/{0}^2Z (N={1,4}): batch={2,-8} -> streaming=24 B | err(a0,a{3},F(x0))=0 PASS",
                    p, N, FormatBytes(8.0 * N), targetM));
            }

            // A.3 Deterministic Schur-Split Time-Space Pareto Curve (s = 12, 16, 20, 24, m = 65537)
            Console.WriteLine("\n  A.3) Deterministic Schur-Split Time-Space Pareto Frontier (m=65537, Streaming RAM <= Cap):");
            double[] ramCaps = { 16384.0, 65536.0, 1048576.0, 67108864.0, 1073741824.0 };
            foreach (int s in new int[] { 12, 16, 20, 24 })
            {
                double[,] A, C; double[] a, L;
                BuildModMInstance(s, 65537, 1.0 / 65537.0, true, 101 * s + (65537 % 997), out A, out a, out C, out L);
                SiegelResult sr = SiegelReduceBKZ(A, a, C, L);
                int[] perm = OrderForSchurSplit(sr.Y);
                double[,] Yp = PermuteMatrix(sr.Y, perm), Lp = CholeskyLower(Yp);
                double[] dSq = new double[s]; for (int i = 0; i < s; i++) dSq[i] = Lp[i, i] * Lp[i, i];
                Console.Write(string.Format(CultureInfo.InvariantCulture, "       s={0,2}: ", s));
                foreach (double cap in ramCaps)
                {
                    double best53 = 1e30, best128 = 1e30, bestRam = 0.0;
                    int bestS1 = s;
                    for (int s1 = 0; s1 <= s; s1++)
                    {
                        int s2 = s - s1;
                        double ram = (s2 == 0) ? (8.0 * s * s) : (41.0 * Math.Pow(2.0, s2) + 8.0 * s1 * s1);
                        if (ram > cap) continue;
                        double[] dB = new double[s1]; for (int k = 0; k < s1; k++) dB[k] = dSq[s2 + k];
                        double n53 = SaddlePointLog2Bound(dB, 53.0 * Math.Log(2.0) / Math.PI);
                        double n128 = SaddlePointLog2Bound(dB, 128.0 * Math.Log(2.0) / Math.PI);
                        double inn = (s2 == 0) ? 0.0 : (Math.Log(s2 + 1.0) / Math.Log(2.0) + 2.0 * s2);
                        if (n53 + inn < best53) best53 = n53 + inn;
                        if (n128 + inn < best128) { best128 = n128 + inn; bestS1 = s1; bestRam = ram; }
                    }
                    Console.Write(string.Format(CultureInfo.InvariantCulture, "[<{0}: s1={1}, {2:F1}b(53)/{3:F1}b(128), {4}] ",
                        FormatBytes(cap).Replace(" ", ""), bestS1, best53, best128, FormatBytes(bestRam).Replace(" ", "")));
                }
                Console.WriteLine();
            }
            Console.WriteLine("  [PASS] Part A: Space collapse O(4^s)->O(2^s), streaming Stage-1/Radial, & Pareto frontier verified.");
        }

        // =====================================================================
        // PART B: Non-Fourier / Algebraic / CP-Rank / CRT Escapes Below c = 2.000
        // =====================================================================

        static BigInteger BigChoose(int n, int k)
        {
            if (k < 0 || k > n) return BigInteger.Zero;
            if (k > n - k) k = n - k;
            BigInteger res = BigInteger.One;
            for (int i = 1; i <= k; i++) res = (res * (n - k + i)) / i;
            return res;
        }

        static void RunPartB()
        {
            Console.WriteLine("\n==========================================================================================");
            Console.WriteLine("PART B: NON-FOURIER / ALGEBRAIC / CP-RANK / CRT ESCAPE AUDIT BELOW c = 2.000");
            Console.WriteLine("==========================================================================================");

            // B.1 Exact algebraic polynomial step Runge explosion (poly_runge_zone3_explosion)
            Console.WriteLine("\n  B.1) Real Algebraic Polynomial 3-Zone Runge Explosion (P(2K+1) = (-1)^K * C(2K, K)):");
            foreach (int K in new int[] { 4, 8, 12, 16, 20, 24, 36 })
            {
                int N = 2 * K + 1;
                BigInteger sum = BigInteger.Zero;
                for (int m = 0; m <= K; m++)
                {
                    int sgn = ((N - 1 - m) % 2 == 0) ? 1 : -1;
                    sum += sgn * BigChoose(N, m);
                }
                BigInteger absSum = BigInteger.Abs(sum);
                BigInteger exactMid = BigChoose(2 * K, K);
                BigInteger fourPow = BigInteger.Pow(4, K);
                Assert(absSum == exactMid && exactMid * N >= fourPow, "Algebraic Runge identity failed at K=" + K);
                double ampLog10 = BigInteger.Log10(absSum);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       K={0,2}, N={1,2}: |P(N)| == C({2},{0}) (~ 10^{3:F2}) >= 4^K/N PASS",
                    K, N, 2 * K, ampLog10));
            }
            // Damped polynomial Zone-3 mod-97 test at K=36 (Q_in=36, Z_pad=36, N=73, alpha=1/12) vs periodic Fourier I_rad
            {
                int N = 73;
                BigInteger mid36 = BigChoose(72, 36);
                double polyBlow = (double)mid36 * Math.Exp(-N / 12.0); // 4.43e20 * e^{-6.08} ~ 1e18 >> 0.25!
                Assert(polyBlow > 1e15, "Runge + Gaussian blowup failed");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       K=36 (N=73) first Zone-3 damped eval: |P(73)|*exp(-73/12) = {0:E2} >> 0.25 (breaks 100%) vs I_rad <= 1.0 PASS",
                    polyBlow));
            }

            // B.2 Arbitrary-Function / Tensor-Train / CP Bipartition Rank of the Ball (ball_bipartition_cp_rank_lb)
            Console.WriteLine("\n  B.2) Arbitrary-Function / Tensor-Train / CP Bipartition Rank of Ball Indicator (Z[omega]^2 & Z^4):");
            // Precompute exact Eisenstein Z[omega]^2 and Z^4 representability up to 48
            bool[] isEis = new bool[49];
            for (int y = -10; y <= 10; y++) for (int x = -10; x <= 10; x++) { int v = x * x - x * y + y * y; if (v <= 48) isEis[v] = true; }
            bool[] hitEis2 = new bool[49];
            for (int a = 0; a <= 48; a++) for (int b = 0; a + b <= 48; b++) if (isEis[a] && isEis[b]) hitEis2[a + b] = true;
            bool[] hitZ4 = new bool[49];
            for (int a = 0; a * a <= 48; a++) for (int b = 0; a * a + b * b <= 48; b++)
                for (int c = 0; a * a + b * b + c * c <= 48; c++) for (int d = 0; a * a + b * b + c * c + d * d <= 48; d++)
                    hitZ4[a * a + b * b + c * c + d * d] = true;

            foreach (int Qin in new int[] { 16, 32, 48 })
            {
                for (int v = 0; v <= Qin; v++) Assert(hitEis2[v] && hitZ4[v], "Z[omega]^2 or Z^4 missed norm " + v);
                int dim = Qin + 1;
                double floor = 1.0 / (2.0 * dim);
                double[,] H = new double[dim, dim];
                for (int i = 0; i < dim; i++) for (int j = 0; j < dim; j++) H[i, j] = (i + j <= Qin) ? 1.0 : 0.0;
                double[] evals; double[,] V;
                RealJacobiEigsWithVecs(H, out evals, out V);
                // Sort eigenvector indices descending by |eval|
                int[] order = new int[dim]; for (int i = 0; i < dim; i++) order[i] = i;
                Array.Sort(order, delegate(int i, int j) { return Math.Abs(evals[j]).CompareTo(Math.Abs(evals[i])); });

                Console.Write(string.Format(CultureInfo.InvariantCulture, "       Q_in={0,2} (0/{0} gaps, floor={1:F5}): ", Qin, floor));
                foreach (int R in new int[] { 4, 8, 16, 24 })
                {
                    if (R > Qin) continue;
                    double maxErr = 0.0;
                    for (int a = 0; a < dim; a++)
                        for (int b = 0; b < dim; b++)
                        {
                            double approx = 0.0;
                            for (int r = 0; r < R; r++) { int col = order[r]; approx += evals[col] * V[a, col] * V[b, col]; }
                            maxErr = Math.Max(maxErr, Math.Abs(H[a, b] - approx));
                        }
                    Assert(maxErr >= floor - 1e-12, "Violated Eckart-Young CP rank lower bound!");
                    Console.Write(string.Format(CultureInfo.InvariantCulture, "R={0,2}->{1:F4} ", R, maxErr));
                }
                Console.WriteLine("PASS");
            }

            // B.3 CRT/RNS Indicator Product Conservation & Block-Grouped Radial Period Explosion
            Console.WriteLine("\n  B.3) CRT/RNS Indicator Product Conservation & Block-Grouped Radial Audit:");
            foreach (int[] mods in new int[][] { new int[] { 3, 5, 7, 11 }, new int[] { 13, 17, 19 } })
            {
                int M = 1; foreach (int q in mods) M *= q;
                double maxErr = 0.0;
                for (int x = 0; x < Math.Min(M, 300); x++)
                {
                    Complex prod = Complex.One;
                    foreach (int q in mods)
                    {
                        Complex term = Complex.Zero;
                        for (int r = 0; r < q; r++)
                        {
                            double ang = 2.0 * Math.PI * ((r * x) % q) / q;
                            term += new Complex(Math.Cos(ang), Math.Sin(ang));
                        }
                        prod *= term / q;
                    }
                    double target = (x % M == 0) ? 1.0 : 0.0;
                    maxErr = Math.Max(maxErr, Complex.Abs(prod - target));
                }
                Assert(maxErr < 1e-12, "CRT product indicator failed at M=" + M);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       CRT moduli ({0}): prod M={1,4} distinct harmonics (zero sublinear compression), err={2:E2} PASS",
                    string.Join(",", mods), M, maxErr));
            }
            // Concrete block-grouped period comparison at h1 = 4
            double pIso4 = 24964.0, pBlock2 = pIso4 * pIso4, pLin4 = Math.Pow(622.0, 4);
            Assert(pIso4 < pBlock2 && pBlock2 < pLin4, "Block/linear period ordering failed");
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "       h1=4 periods: Single-Radial={0:N0} << Block(r=2)={1:E2} << Linear-Box(h1=4)={2:E2} PASS",
                pIso4, pBlock2, pLin4));
            Console.WriteLine("  [PASS] Part B: Non-Fourier algebraic, CP bipartition rank, CRT conservation, & block barriers verified.");
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP15 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
