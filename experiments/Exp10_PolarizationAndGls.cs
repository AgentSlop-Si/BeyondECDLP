// Exp10_PolarizationAndGls.cs
// Self-contained verification harness for the combined Hidden-Work + Asymptotic Breakthrough Sprint:
//   Part A: Theorem C (Hypercube-Edge Quadratic Polarization on Theorem A), reducing all 2^s child phases
//           from 2^(6s+1) / 8^s down to (2s + 1) * 4^s purely real Theorem-A calls for ALL moduli m,
//           including ellipsoid-backed half-translate evaluation, s=3 exact-zero spanning-tree routing,
//           large-modulus (m = 97, 1009) phase scaling comparison, and eq:shortbox geometric sum identity.
//   Part B: 4D GLS 4-Chain Elliptic-Net Indicator Omega_GLS over F_{p^2} for p in {13, 19, 31}
//           (prime subgroups r in {193, 97, 1021}), verifying phi/psi relations, short all-odd
//           annihilators (a1..a4), F_{p^2} Frobenius net homogeneity, exhaustive k in [1..r] support,
//           multi-relation s=2 support, and explicit documentation of the W_u^(p-1) separability catch.
//   Part C: windows.tex Multi-Scale Corner Obstruction Audit (L = 64, K = 6) comparing full Cartesian
//           dyadic (36 scale pairs), diagonal shared-scale (6 pairs), and single-scale Fourier (M = 8).
//
// Compile (C# 5, isolated):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize /r:System.Numerics.dll /out:research\glv_net_fwht\Exp10.exe research\glv_net_fwht\Exp10_PolarizationAndGls.cs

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
        // PART A: Theorem C — Hypercube-Edge Polarization on Theorem A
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
                        if (sum <= 1e-14) throw new Exception("Matrix not positive definite in Cholesky");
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
                if (best < 1e-15) throw new Exception("Singular matrix in InvertMatrix");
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
                    {
                        for (int c = 0; c < n; c++)
                        {
                            a[r, c] -= f * a[col, c];
                            inv[r, c] -= f * inv[col, c];
                        }
                    }
                }
            }
            return inv;
        }

        // Enumerate all integer vectors m in Z^s satisfying (m + shift)^T Q (m + shift) <= radSq,
        // where L is the lower-triangular Cholesky factor of Q (Q = L * L^T).
        // Calls callback(int[] m, double energy) where energy = (m + shift)^T Q (m + shift).
        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length;
            int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }

        static void EnumEllipsoidRec(
            double[,] L,
            double[] shift,
            double radSq,
            int idx,
            double accEnergy,
            int[] m,
            Action<int[], double> callback)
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

        // Direct evaluation of child theta sum:
        //   A_eps = sum_{x in 2 Z^s + eps} exp(-pi * tau * (x + a)^T A (x + a) + 2*pi*i * tau * (x^T C x + L^T x + c))
        static Complex EvalDirectChild(
            int s, double[,] A, double[] a, double[,] C, double[] L, double c, int epsMask, double tau)
        {
            double[,] Q = new double[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                    Q[i, j] = 4.0 * Math.PI * tau * A[i, j]; // x = 2n + eps => step factor 2^2 = 4

            double[,] Lchol = CholeskyLower(Q);
            double[] shift = new double[s];
            int[] eps = new int[s];
            for (int i = 0; i < s; i++)
            {
                eps[i] = (epsMask >> i) & 1;
                shift[i] = 0.5 * (eps[i] + a[i]);
            }

            double reSum = 0.0;
            double imSum = 0.0;
            double radSq = 46.0; // exp(-46) ~ 1e-20
            double[] x = new double[s];

            EnumEllipsoid(Lchol, shift, radSq, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double qPhase = 0.0;
                double lPhase = 0.0;
                for (int i = 0; i < s; i++)
                {
                    lPhase += L[i] * x[i];
                    for (int j = 0; j < s; j++) qPhase += x[i] * C[i, j] * x[j];
                }
                double angle = 2.0 * Math.PI * tau * (qPhase + lPhase + c);
                double w = Math.Exp(-energy);
                reSum += w * Math.Cos(angle);
                imSum += w * Math.Sin(angle);
            });
            return new Complex(reSum, imSum);
        }

        // Purely real Theorem-A call on general step lattice d in {1, 2}^s:
        //   Outputs |S^{(d)}_{epsTilde}|^2 for all epsTilde in {0, 1}^s (zero entries where d_j == 1 and bit j == 1).
        //   Here d[i] == 2 corresponds to x_i in 2*Z + epsTilde_i, while d[j] == 1 sums x_j in Z = (2Z) U (2Z+1).
        static double[] EvalTheoremAWithStepVector(
            int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau)
        {
            double[,] B = new double[s, s];
            double[,] Dmat = new double[s, s];
            double[,] Btilde = new double[s, s];
            double[] cStar1 = new double[s];
            double[] cStar2 = new double[s];
            for (int i = 0; i < s; i++)
            {
                cStar1[i] = -a[i];
                cStar2[i] = -2.0 * L[i];
                for (int j = 0; j < s; j++)
                {
                    B[i, j] = 2.0 * A[i, j];
                    Dmat[i, j] = 4.0 * C[i, j];
                    Btilde[i, j] = dStep[i] * B[i, j] * dStep[j];
                }
            }

            double detBtilde;
            double[,] BtildeInv = InvertMatrix(Btilde, out detBtilde);
            double normFactor = 1.0 / (Math.Pow(tau, 0.5 * s) * Math.Sqrt(detBtilde));

            // Quadratic forms for ellipsoids:
            //   E_u = pi * tau * z1^T Btilde z1,  where z1 = m1 + 0.5*gamma - D^{-1} cStar1
            //   E_k = (pi / tau) * (2*n2 + kbar - tau*omega)^T Btilde^{-1} (...)
            //       = (4*pi / tau) * (n2 + 0.5*(kbar - tau*omega))^T Btilde^{-1} (...)
            double[,] Qu = new double[s, s];
            double[,] Qk = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                for (int j = 0; j < s; j++)
                {
                    Qu[i, j] = Math.PI * tau * Btilde[i, j];
                    Qk[i, j] = (4.0 * Math.PI / tau) * BtildeInv[i, j];
                }
            }
            double[,] Lu = CholeskyLower(Qu);
            double[,] Lk = CholeskyLower(Qk);

            int numMasks = 1 << s;
            int maskStride = numMasks;
            double[] U = new double[numMasks * maskStride]; // U[gamma * numMasks + kbar]
            double radSq = 46.0;

            double[] shiftU = new double[s];
            double[] shiftK = new double[s];
            double[] uVec = new double[s];
            double[] omegaTilde = new double[s];

            for (int gammaMask = 0; gammaMask < numMasks; gammaMask++)
            {
                for (int i = 0; i < s; i++)
                {
                    int gam = (gammaMask >> i) & 1;
                    shiftU[i] = 0.5 * gam - cStar1[i] / dStep[i];
                }

                EnumEllipsoid(Lu, shiftU, radSq, delegate(int[] m1, double eu)
                {
                    for (int i = 0; i < s; i++)
                    {
                        int gam = (gammaMask >> i) & 1;
                        uVec[i] = dStep[i] * (m1[i] + 0.5 * gam);
                    }
                    for (int i = 0; i < s; i++)
                    {
                        double du = -cStar2[i];
                        for (int j = 0; j < s; j++) du += Dmat[i, j] * uVec[j];
                        omegaTilde[i] = tau * dStep[i] * du;
                    }
                    double remRad = radSq - eu;
                    if (remRad < 0.0) return;

                    for (int kbarMask = 0; kbarMask < numMasks; kbarMask++)
                    {
                        for (int i = 0; i < s; i++)
                        {
                            int kb = (kbarMask >> i) & 1;
                            shiftK[i] = 0.5 * (kb - omegaTilde[i]);
                        }
                        double sumK = 0.0;
                        EnumEllipsoid(Lk, shiftK, remRad, delegate(int[] n2, double ek)
                        {
                            sumK += Math.Exp(-ek);
                        });
                        U[gammaMask * maskStride + kbarMask] += normFactor * Math.Exp(-eu) * sumK;
                    }
                });
            }

            // Compute W(kbar) = sum_{gamma} (-1)^{kbar . gamma} U(gamma, kbar), then WHT(W)[epsTilde].
            double[] W = new double[numMasks];
            for (int kbarMask = 0; kbarMask < numMasks; kbarMask++)
            {
                double acc = 0.0;
                for (int gammaMask = 0; gammaMask < numMasks; gammaMask++)
                {
                    int par = 0;
                    int x = gammaMask & kbarMask;
                    while (x != 0) { par ^= (x & 1); x >>= 1; }
                    acc += (par == 0 ? 1.0 : -1.0) * U[gammaMask * maskStride + kbarMask];
                }
                W[kbarMask] = acc;
            }
            FwhtDouble(W);
            return W;
        }

        // Theorem C: Reconstruct full relative child vector A_eps / (A_{eta*}/|A_{eta*}|)
        // using strictly (2s + 1) purely real Theorem-A calls + widest-path Prim spanning tree.
        static Complex[] ReconstructViaHypercubePolarization(
            int s,
            double[,] A,
            double[] a,
            double[,] C,
            double[] L,
            double tau,
            out int anchorIdx,
            out int thmACalls)
        {
            int nVerts = 1 << s;
            int[] dAll2 = new int[s];
            for (int i = 0; i < s; i++) dAll2[i] = 2;

            thmACalls = 0;
            // Call 1: diagonal Q(eps) = |A_eps|^2
            double[] Q = EvalTheoremAWithStepVector(s, dAll2, A, a, C, L, tau);
            thmACalls++;

            // Edge correlations E[eps, bit] = A_eps * conj(A_{eps ^ (1<<bit)})
            Complex[,] edgeCorr = new Complex[nVerts, s];
            double[,] Cimag = new double[s, s];
            for (int r = 0; r < s; r++)
                for (int col = 0; col < s; col++)
                    Cimag[r, col] = C[r, col];

            int[] dEdge = new int[s];
            for (int bit = 0; bit < s; bit++)
            {
                for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                // Call 2*bit + 2: real polarization |A_{eps0} + A_{eps1}|^2
                double[] Pplus = EvalTheoremAWithStepVector(s, dEdge, A, a, C, L, tau);
                thmACalls++;

                // Call 2*bit + 3: imaginary polarization |A_{eps0} + i*A_{eps1}|^2 via C_{bit,bit} += 1/(4*tau)
                Cimag[bit, bit] = C[bit, bit] + 1.0 / (4.0 * tau);
                double[] Pimag = EvalTheoremAWithStepVector(s, dEdge, A, a, Cimag, L, tau);
                Cimag[bit, bit] = C[bit, bit];
                thmACalls++;

                int bitMask = 1 << bit;
                for (int eps = 0; eps < nVerts; eps++)
                {
                    if ((eps & bitMask) != 0) continue;
                    int eps1 = eps | bitMask;
                    // For eps with bit==0, S = A_{eps} + alpha*A_{eps1}; WHT entry at eps gives |S|^2 directly!
                    double sumQ = Q[eps] + Q[eps1];
                    double re = 0.5 * (Pplus[eps] - sumQ);
                    double im = 0.5 * (Pimag[eps] - sumQ);
                    Complex c01 = new Complex(re, im);
                    edgeCorr[eps, bit] = c01;
                    edgeCorr[eps1, bit] = Complex.Conjugate(c01);
                }
            }

            // Pick maximum-norm anchor vertex
            anchorIdx = 0;
            for (int v = 1; v < nVerts; v++)
            {
                if (Q[v] > Q[anchorIdx]) anchorIdx = v;
            }

            Complex[] recon = new Complex[nVerts];
            if (Q[anchorIdx] <= 1e-30) return recon;

            bool[] visited = new bool[nVerts];
            double[] bestParentQ = new double[nVerts];
            int[] bestParent = new int[nVerts];
            int[] bestBit = new int[nVerts];
            for (int v = 0; v < nVerts; v++)
            {
                bestParentQ[v] = -1.0;
                bestParent[v] = -1;
                bestBit[v] = -1;
            }

            // Prim widest-path spanning tree starting from anchorIdx (strictly avoids zero vertices as parents)
            visited[anchorIdx] = true;
            recon[anchorIdx] = new Complex(Math.Sqrt(Q[anchorIdx]), 0.0);
            for (int bit = 0; bit < s; bit++)
            {
                int nb = anchorIdx ^ (1 << bit);
                bestParentQ[nb] = Q[anchorIdx];
                bestParent[nb] = anchorIdx;
                bestBit[nb] = bit;
            }

            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1;
                double bestScore = -1.0;
                for (int v = 0; v < nVerts; v++)
                {
                    if (visited[v] || bestParent[v] < 0) continue;
                    // Prefer propagating into nonzero vertices first (keeping leaves with Q==0 last),
                    // always maximizing bottleneck parent energy Q[u].
                    double score = bestParentQ[v];
                    if (score > bestScore)
                    {
                        bestScore = score;
                        nextV = v;
                    }
                }
                if (nextV < 0) break;
                int u = bestParent[nextV];
                int b = bestBit[nextV];
                visited[nextV] = true;
                if (Q[u] > 1e-28)
                {
                    // E(u, nextV) = A_u * conj(A_nextV) => A_nextV = conj(E(u, nextV)) / Q[u] * A_u
                    recon[nextV] = Complex.Conjugate(edgeCorr[u, b]) * recon[u] / Q[u];
                }
                else
                {
                    recon[nextV] = Complex.Zero;
                }

                for (int bit = 0; bit < s; bit++)
                {
                    int nb = nextV ^ (1 << bit);
                    if (visited[nb]) continue;
                    // Strictly exclude zero-energy vertices as tree parents
                    if (Q[nextV] > 1e-28 && Q[nextV] > bestParentQ[nb])
                    {
                        bestParentQ[nb] = Q[nextV];
                        bestParent[nb] = nextV;
                        bestBit[nb] = bit;
                    }
                }
            }
            return recon;
        }

        static double ComparePhaseAligned(Complex[] recon, Complex[] exact, int anchorIdx)
        {
            Complex phase = Complex.Conjugate(exact[anchorIdx]) / Complex.Abs(exact[anchorIdx]);
            double maxErr = 0.0;
            double maxMag = 0.0;
            for (int i = 0; i < recon.Length; i++)
            {
                double m = Complex.Abs(exact[i]);
                if (m > maxMag) maxMag = m;
                double diff = Complex.Abs(recon[i] - exact[i] * phase);
                if (diff > maxErr) maxErr = diff;
            }
            return maxMag > 0.0 ? maxErr / maxMag : maxErr;
        }

        static void BuildDenseInstance(
            int s, double phaseScale, int modDenom,
            out double[,] A, out double[] a, out double[,] C, out double[] L, out double c)
        {
            A = new double[s, s];
            C = new double[s, s];
            a = new double[s];
            L = new double[s];
            c = 0.137;
            for (int i = 0; i < s; i++)
            {
                A[i, i] = 0.92 + 0.09 * i;
                a[i] = -0.37 + 0.23 * i;
                L[i] = (-0.29 + 0.19 * i) * phaseScale;
                if (modDenom > 0)
                {
                    long numDiag = ((17L * (i + 1) + 5L) % modDenom);
                    C[i, i] = (double)numDiag / modDenom;
                    L[i] = (double)(((11L * i + 3L) % modDenom) - modDenom / 2) / (2.0 * modDenom);
                }
                else
                {
                    C[i, i] = 0.17 * (i + 1) / (s + 2.0) * phaseScale;
                }
                for (int j = i + 1; j < s; j++)
                {
                    double offA = 0.09 / (1.0 + (j - i));
                    A[i, j] = offA;
                    A[j, i] = offA;
                    double offC;
                    if (modDenom > 0)
                    {
                        long numOff = ((29L * (i + 1) + 13L * (j + 2)) % modDenom);
                        offC = (double)numOff / (2.0 * modDenom);
                    }
                    else
                    {
                        offC = (((i + j) % 2 == 0) ? 1.0 : -1.0) * (0.14 / (1.0 + j - i)) * phaseScale;
                    }
                    C[i, j] = offC;
                    C[j, i] = offC;
                }
            }
        }

        static double RunShortboxGeomIdentityCheck()
        {
            // Verify windows.tex eq:shortbox finite geometric sum identity:
            //   sum_{n = a}^{b} exp(2*pi*i * n * theta)
            //   = exp(i*pi*(a+b)*theta) * sin(pi*(b - a + 1)*theta) / sin(pi*theta)
            double maxErr = 0.0;
            int[] loList = new int[] { -13, -7, 0, 5, -31 };
            int[] hiList = new int[] { -1, 8, 19, 63, 47 };
            double[] thetas = new double[] { 1.0 / 64.0, 5.0 / 256.0, 17.0 / 128.0, 0.37129, 0.0, 1.0 };
            for (int t = 0; t < loList.Length; t++)
            {
                int a = loList[t], b = hiList[t];
                int len = b - a + 1;
                foreach (double theta in thetas)
                {
                    Complex brute = Complex.Zero;
                    for (int n = a; n <= b; n++)
                    {
                        double ang = 2.0 * Math.PI * n * theta;
                        brute += new Complex(Math.Cos(ang), Math.Sin(ang));
                    }
                    Complex closed;
                    double sinDen = Math.Sin(Math.PI * theta);
                    if (Math.Abs(sinDen) < 1e-12)
                    {
                        closed = new Complex(len, 0.0);
                    }
                    else
                    {
                        double mid = Math.PI * (a + b) * theta;
                        double amp = Math.Sin(Math.PI * len * theta) / sinDen;
                        closed = new Complex(amp * Math.Cos(mid), amp * Math.Sin(mid));
                    }
                    double err = Complex.Abs(brute - closed) / Math.Max(1.0, len);
                    if (err > maxErr) maxErr = err;
                }
            }
            return maxErr;
        }

        static void RunPartA()
        {
            Console.WriteLine("====================================================================================");
            Console.WriteLine("PART A: THEOREM C — HYPERCUBE-EDGE POLARIZATION ON THEOREM A (8^s -> O(s*4^s))");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  s | instance / modulus       | Thm-A calls | max rel err  | status");
            Console.WriteLine("----+--------------------------+-------------+--------------+-------");

            for (int s = 1; s <= 4; s++)
            {
                double[,] A, C; double[] a, L; double c;
                BuildDenseInstance(s, 1.0, 0, out A, out a, out C, out L, out c);
                int nVerts = 1 << s;
                Complex[] exact = new Complex[nVerts];
                for (int eps = 0; eps < nVerts; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, c, eps, 1.0);
                int anchor, calls;
                Complex[] recon = ReconstructViaHypercubePolarization(s, A, a, C, L, 1.0, out anchor, out calls);
                double err = ComparePhaseAligned(recon, exact, anchor);
                Assert(calls == 2 * s + 1, "Theorem C call count mismatch");
                Assert(err < 1e-11, string.Format(CultureInfo.InvariantCulture, "Thm C err too large at s={0}: {1:E3}", s, err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0} | dense non-diag (tau=1)   |          {1,2} | {2,12:E3} | PASS", s, calls, err));
            }

            // Large-modulus RNS/Witt rational-phase instances at s = 3 (m = 97 and m = 1009, well past Witt m <= 31 cutoff)
            int[] testMods = new int[] { 97, 1009 };
            foreach (int modM in testMods)
            {
                int s = 3;
                double[,] A, C; double[] a, L; double c;
                BuildDenseInstance(s, 1.0, modM, out A, out a, out C, out L, out c);
                int nVerts = 1 << s;
                Complex[] exact = new Complex[nVerts];
                for (int eps = 0; eps < nVerts; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, c, eps, 1.15);
                int anchor, calls;
                Complex[] recon = ReconstructViaHypercubePolarization(s, A, a, C, L, 1.15, out anchor, out calls);
                double err = ComparePhaseAligned(recon, exact, anchor);
                Assert(err < 1e-11, string.Format(CultureInfo.InvariantCulture, "Large modulus m={0} failed: {1:E3}", modM, err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0} | dense coset m={1,-10} |          {2,2} | {3,12:E3} | PASS", s, modM, calls, err));
            }

            // Zero-vertex spanning-tree routing test at s = 3:
            // Pair x0 <-> -2 - x0 makes A[000] == 0 and A[011] == 0 identically in a genuine dense lattice sum!
            {
                int s = 3;
                double[,] A = new double[,] {
                    { 0.96, 0.00, 0.00 },
                    { 0.00, 1.03, 0.08 },
                    { 0.00, 0.08, 1.11 }
                };
                double[] a = new double[] { 1.0, -0.31, 0.27 };
                double[,] C = new double[,] {
                    { 0.25,  0.125, 0.125 },
                    { 0.125, 0.17, -0.11  },
                    { 0.125, -0.11, 0.23  }
                };
                double[] L = new double[] { 0.25, -0.13, 0.19 };
                double c = 0.05;
                Complex[] exact = new Complex[8];
                for (int eps = 0; eps < 8; eps++) exact[eps] = EvalDirectChild(s, A, a, C, L, c, eps, 1.0);
                Assert(Complex.Abs(exact[0]) < 1e-13, "Expected exact cancellation zero at A[000]");
                Assert(Complex.Abs(exact[6]) < 1e-13, "Expected exact cancellation zero at A[011] (mask 6)");
                int anchor, calls;
                Complex[] recon = ReconstructViaHypercubePolarization(s, A, a, C, L, 1.0, out anchor, out calls);
                double err = ComparePhaseAligned(recon, exact, anchor);
                Assert(err < 1e-11, string.Format(CultureInfo.InvariantCulture, "s=3 zero-vertex routing failed: {0:E3}", err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  3 | zero-route A[000]=A[110]=0|          {0,2} | {1,12:E3} | PASS", calls, err));
            }

            double shortboxErr = RunShortboxGeomIdentityCheck();
            Assert(shortboxErr < 1e-13, "windows.tex eq:shortbox geometric identity failed");
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "[PASS] windows.tex eq:shortbox finite geometric sum k_i exact max err = {0:E3}", shortboxErr));

            Console.WriteLine("\nAsymptotic Base & Concrete Operations Comparison across All Moduli m:");
            Console.WriteLine("   s | kzoacn 2^(6s+1) | Thm B (8^s) | Thm C (2s+1)*4^s | Witt(m=97) 194^(s/2) | Witt(m=1009) 2018^(s/2) | Gain vs 8^s | Gain vs 2^(6s+1)");
            Console.WriteLine("-----+---------------+-------------+------------------+----------------------+-------------------------+-------------+-----------------");
            int[] sVals = new int[] { 1, 2, 3, 4, 6, 8, 12, 16 };
            foreach (int sv in sVals)
            {
                double kzo = Math.Pow(2.0, 6 * sv + 1);
                double thmB = Math.Pow(8.0, sv);
                double thmC = (2.0 * sv + 1.0) * Math.Pow(4.0, sv);
                double w97 = Math.Pow(194.0, 0.5 * sv);
                double w1009 = Math.Pow(2018.0, 0.5 * sv);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,13:E2} | {2,11:E2} | {3,16:E2} | {4,20:E2} | {5,23:E2} | {6,10:F2}x | {7,15:E2}x",
                    sv, kzo, thmB, thmC, w97, w1009, thmB / thmC, kzo / thmC));
            }
        }

        // =====================================================================
        // PART B: 4D GLS 4-Chain Elliptic-Net Indicator Omega_GLS over F_{p^2}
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
            public static Fp2 Scale(long s, Fp2 x)
            {
                s %= x.P;
                return new Fp2(s * x.A, s * x.B, x.P, x.NonRes);
            }
            public Fp2 Frob() { return new Fp2(A, -B, P, NonRes); }
            public bool IsZero() { return A == 0 && B == 0; }
            public bool Eq(Fp2 o) { return A == o.A && B == o.B; }
            public static Fp2 PowInt(Fp2 x, long e)
            {
                long ord = x.P * x.P - 1;
                long ee = ((e % ord) + ord) % ord;
                if (ee == 0) return x.IsZero() ? Zero(x.P, x.NonRes) : One(x.P, x.NonRes);
                Fp2 res = One(x.P, x.NonRes);
                Fp2 cur = x;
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
                long norm = (A * A - (B * B % P) * NonRes) % P;
                if (norm < 0) norm += P;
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
            public CurveFp2(long p, long nr, Fp2 a6)
            {
                P = p; NonRes = nr; A6 = a6; B6 = Fp2.Scale(4, a6);
            }
            public bool OnCurve(Pt2 pt)
            {
                if (pt.Inf) return true;
                Fp2 lhs = Fp2.Mul(pt.Y, pt.Y);
                Fp2 rhs = Fp2.Add(Fp2.Mul(pt.X, Fp2.Mul(pt.X, pt.X)), A6);
                return lhs.Eq(rhs);
            }
            public Pt2 Neg(Pt2 pt) { return pt.Inf ? pt : Pt2.Aff(pt.X, pt.Y.Neg()); }
            public Pt2 Add(Pt2 P1, Pt2 P2)
            {
                if (P1.Inf) return P2;
                if (P2.Inf) return P1;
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
                while (k > 0)
                {
                    if ((k & 1) == 1) acc = Add(acc, cur);
                    cur = Add(cur, cur);
                    k >>= 1;
                }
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
                unchecked
                {
                    int h = 17;
                    for (int i = 0; i < V.Length; i++) h = h * 31 + V[i];
                    _hash = h;
                }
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
                    _binom[n] = new long[n + 1];
                    _binom[n][0] = 1; _binom[n][n] = 1;
                    for (int k = 1; k < n; k++)
                        _binom[n][k] = (_binom[n - 1][k - 1] + _binom[n - 1][k]) % e.P;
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
                    if (piv != i)
                    {
                        for (int c = 0; c < n; c++) { Fp2 tmp = mat[i, c]; mat[i, c] = mat[piv, c]; mat[piv, c] = tmp; }
                        d = d.Neg();
                    }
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
                VecKey key = new VecKey(v);
                Fp2 cached;
                if (_wConfCache.TryGetValue(key, out cached)) return cached;
                int u = 0;
                for (int i = 0; i < S; i++) u += Math.Abs(v[i]);
                if (u == 0) { _wConfCache[key] = Fp2.Zero(E.P, E.NonRes); return Fp2.Zero(E.P, E.NonRes); }
                Fp2[,] M = new Fp2[u, u];
                for (int r = 0; r < u; r++) for (int c = 0; c < u; c++) M[r, c] = Fp2.Zero(E.P, E.NonRes);
                Fp2 z = Fp2.One(E.P, E.NonRes);
                int rowIdx = 0;
                for (int i = 0; i < S; i++)
                {
                    int vi = v[i];
                    if (vi == 0) continue;
                    Fp2 x = Bases[i].X; Fp2 y = Bases[i].Y;
                    int m = Math.Abs(vi); int eps = vi > 0 ? 1 : -1;
                    int h = m * (m - 1) / 2;
                    Fp2 zyx = Fp2.Scale(2, y);
                    int restAbs = 0;
                    for (int j = i + 1; j < S; j++) restAbs += Math.Abs(v[j]);
                    if ((h & 1) == 1) z = z.Neg();
                    if (eps == -1 && ((m * u + m * restAbs) & 1) == 1) z = z.Neg();
                    Fp2 negEpsZ = Fp2.Scale(-eps, zyx);
                    z = Fp2.Mul(z, Fp2.PowInt(negEpsZ, h));
                    for (int j = i + 1; j < S; j++)
                    {
                        if ((long)v[j] * vi > 0)
                        {
                            Fp2 diffInv = Fp2.Sub(Bases[j].X, x).Inv();
                            z = Fp2.Mul(z, Fp2.PowInt(diffInv, (long)m * Math.Abs(v[j])));
                        }
                    }
                    Fp2[] b = new Fp2[m];
                    b[0] = (eps == 1) ? y : y.Neg();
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
                    Fp2[] xPow = new Fp2[u + 2];
                    xPow[0] = Fp2.One(E.P, E.NonRes);
                    for (int k = 1; k < xPow.Length; k++) xPow[k] = Fp2.Mul(xPow[k - 1], x);
                    for (int d = 0; d < m; d++)
                    {
                        M[rowIdx, 0] = (d == 0) ? Fp2.One(E.P, E.NonRes) : Fp2.Zero(E.P, E.NonRes);
                        for (int j = 2; j <= u; j++)
                        {
                            Fp2 val = Fp2.Zero(E.P, E.NonRes);
                            if ((j & 1) == 0)
                            {
                                int n = j / 2;
                                if (d <= n) val = Fp2.Scale(_binom[n][d], xPow[n - d]);
                            }
                            else
                            {
                                int n = (j - 3) / 2;
                                for (int l = 0; l <= d; l++)
                                {
                                    if (d - l <= n)
                                    {
                                        Fp2 mo = Fp2.Scale(_binom[n][d - l], xPow[n - (d - l)]);
                                        val = Fp2.Add(val, Fp2.Mul(b[l], mo));
                                    }
                                }
                            }
                            M[rowIdx, j - 1] = val;
                        }
                        rowIdx++;
                    }
                }
                Fp2 ans = Fp2.Mul(Det(M, u), z);
                _wConfCache[key] = ans;
                return ans;
            }

            private static int[] AddVec(int[] a, int[] b) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] + b[i]; return c; }
            private static int[] SubVec(int[] a, int[] b) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] - b[i]; return c; }
            private static int[] Div2(int[] a) { int[] c = new int[a.Length]; for (int i = 0; i < a.Length; i++) c[i] = a[i] / 2; return c; }
            private static int L1(int[] a) { int s = 0; for (int i = 0; i < a.Length; i++) s += Math.Abs(a[i]); return s; }

            private int[] ChooseStepMod2(int[] v, int norm)
            {
                int[] parity = new int[S];
                bool allEven = true;
                for (int i = 0; i < S; i++) { parity[i] = (v[i] & 1) != 0 ? 1 : 0; if (parity[i] != 0) allEven = false; }
                if (allEven) { int[] b = new int[S]; b[0] = 2; return (2 + 2 < norm) ? b : null; }
                int[] baseB = new int[S];
                List<int> oddIdx = new List<int>();
                for (int i = 0; i < S; i++) if (parity[i] == 1) { baseB[i] = v[i] >= 0 ? 1 : -1; oddIdx.Add(i); }
                if (L1(baseB) + 2 < norm && !WConfluent(baseB).IsZero()) return baseB;
                int numMasks = 1 << oddIdx.Count;
                for (int mask = 1; mask < numMasks; mask++)
                {
                    int[] cand = (int[])baseB.Clone();
                    for (int bit = 0; bit < oddIdx.Count; bit++) if ((mask & (1 << bit)) != 0) cand[oddIdx[bit]] = -cand[oddIdx[bit]];
                    if (L1(cand) + 2 < norm && L1(cand) <= 12 && !WConfluent(cand).IsZero()) return cand;
                }
                for (int j = 0; j < S; j++)
                {
                    for (int sgn = -1; sgn <= 1; sgn += 2)
                    {
                        int[] cand = (int[])baseB.Clone(); cand[j] += 2 * sgn;
                        if (L1(cand) + 2 < norm && L1(cand) <= 12 && !WConfluent(cand).IsZero()) return cand;
                    }
                }
                return null;
            }

            public Fp2 W(int[] v)
            {
                VecKey key = new VecKey(v);
                Fp2 cached;
                if (_wCache.TryGetValue(key, out cached)) return cached;
                int uNorm = L1(v);
                if (uNorm == 0) { _wCache[key] = Fp2.Zero(E.P, E.NonRes); return Fp2.Zero(E.P, E.NonRes); }
                int cutoff = Math.Max(8, S + 4);
                if (uNorm <= cutoff) { Fp2 d = WConfluent(v); _wCache[key] = d; return d; }
                int[] b = ChooseStepMod2(v, uNorm);
                if (b == null || L1(b) + 2 >= uNorm) { Fp2 d = WConfluent(v); _wCache[key] = d; return d; }
                Fp2 Wb = W(b);
                int[] u = Div2(AddVec(v, b));
                int[] w = Div2(SubVec(v, b));
                int[] e = new int[S]; e[0] = 1;
                Fp2 t1 = Fp2.Mul(Fp2.Mul(W(AddVec(u, e)), W(SubVec(u, e))), Fp2.Mul(W(w), W(w)));
                Fp2 t2 = Fp2.Mul(Fp2.Mul(W(AddVec(w, e)), W(SubVec(w, e))), Fp2.Mul(W(u), W(u)));
                Fp2 ans = Fp2.Mul(Fp2.Sub(t1, t2), Wb.Inv());
                _wCache[key] = ans;
                return ans;
            }

            public Fp2 Xval(int[] v)
            {
                int[] e = new int[S]; e[0] = 1;
                Fp2 Wv = W(v);
                return Fp2.Sub(Fp2.Mul(Bases[0].X, Fp2.Mul(Wv, Wv)), Fp2.Mul(W(AddVec(v, e)), W(SubVec(v, e))));
            }

            public Fp2 Cval(long b, int[] v)
            {
                Fp2 X = Xval(v);
                Fp2 Wv = W(v);
                Fp2 L = Fp2.Mul(Wv, Wv);
                Dictionary<int, Fp2> cache = new Dictionary<int, Fp2>();
                Fp2 F = Fp2.Add(Fp2.Scale(4, Fp2.Mul(X, Fp2.Mul(X, X))), Fp2.Mul(E.B6, Fp2.Mul(L, Fp2.Mul(L, L))));
                Fp2 F2 = Fp2.Mul(F, F);
                return EvalP((int)b, X, L, F2, cache);
            }

            private Fp2 EvalP(int m, Fp2 X, Fp2 L, Fp2 F2, Dictionary<int, Fp2> cache)
            {
                Fp2 val;
                if (cache.TryGetValue(m, out val)) return val;
                Fp2 res;
                Fp2 X2 = Fp2.Mul(X, X), L2 = Fp2.Mul(L, L);
                if (m == 1 || m == 2) res = Fp2.One(E.P, E.NonRes);
                else if (m == 3)
                {
                    Fp2 X4 = Fp2.Mul(X2, X2), L3 = Fp2.Mul(L2, L);
                    res = Fp2.Add(Fp2.Scale(3, X4), Fp2.Scale(3, Fp2.Mul(E.B6, Fp2.Mul(X, L3))));
                }
                else if (m == 4)
                {
                    Fp2 X3 = Fp2.Mul(X2, X), X6 = Fp2.Mul(X3, X3), L3 = Fp2.Mul(L2, L), L6 = Fp2.Mul(L3, L3);
                    res = Fp2.Sub(Fp2.Add(Fp2.Scale(2, X6), Fp2.Scale(10, Fp2.Mul(E.B6, Fp2.Mul(X3, L3)))),
                        Fp2.Mul(Fp2.Mul(E.B6, E.B6), L6));
                }
                else if ((m & 1) == 1)
                {
                    int k = (m - 1) / 2;
                    Fp2 pk = EvalP(k, X, L, F2, cache);
                    Fp2 pk3 = Fp2.Mul(pk, Fp2.Mul(pk, pk));
                    Fp2 pk2 = EvalP(k + 2, X, L, F2, cache);
                    Fp2 pkm1 = EvalP(k - 1, X, L, F2, cache);
                    Fp2 pkp1 = EvalP(k + 1, X, L, F2, cache);
                    Fp2 pkp13 = Fp2.Mul(pkp1, Fp2.Mul(pkp1, pkp1));
                    Fp2 tA = Fp2.Mul(pk2, pk3), tB = Fp2.Mul(pkm1, pkp13);
                    res = ((k & 1) == 0) ? Fp2.Sub(Fp2.Mul(F2, tA), tB) : Fp2.Sub(tA, Fp2.Mul(F2, tB));
                }
                else
                {
                    int k = m / 2;
                    Fp2 pk = EvalP(k, X, L, F2, cache);
                    Fp2 pkp2 = EvalP(k + 2, X, L, F2, cache);
                    Fp2 pkm1 = EvalP(k - 1, X, L, F2, cache);
                    Fp2 pkm2 = EvalP(k - 2, X, L, F2, cache);
                    Fp2 pkp1 = EvalP(k + 1, X, L, F2, cache);
                    res = Fp2.Mul(pk, Fp2.Sub(Fp2.Mul(pkp2, Fp2.Mul(pkm1, pkm1)), Fp2.Mul(pkm2, Fp2.Mul(pkp1, pkp1))));
                }
                cache[m] = res;
                return res;
            }
        }

        static int[] BuildOddChain(long targetAbs, int maxStep)
        {
            List<int> A = new List<int>(); A.Add(0);
            int cur = 0;
            while (cur < targetAbs)
            {
                long rem = targetAbs - cur;
                int step;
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

        static Fp2 EvalGlsOmega(
            NetFp2 net, int s, Fp2 beta2, Fp2 alphaPsi, int[] a, int[][] chains, int[] v, out int zeroIntermediates)
        {
            long P = net.E.P, NR = net.E.NonRes;
            int T = 0;
            for (int m = 0; m < 4; m++) T += chains[m].Length - 1;
            int[][] dir = new int[4][];
            for (int m = 0; m < 4; m++) { dir[m] = new int[4 * s]; for (int i = 0; i < s; i++) dir[m][m * s + i] = v[i]; }
            int[] e1 = new int[4 * s]; e1[0] = 1;

            int[][] Ps = new int[T + 1][];
            int[] Qacc = new int[4 * s];
            int pos = 0;
            for (int m = 0; m < 4; m++)
            {
                int sig = a[m] >= 0 ? 1 : -1;
                int tm = chains[m].Length - 1;
                int start = (m == 0) ? 0 : 1;
                for (int k = start; k <= tm; k++)
                    Ps[pos++] = AddVecInt(AddVecInt(Qacc, ScaleVecInt(sig * chains[m][k], dir[m])), e1);
                Qacc = AddVecInt(Qacc, ScaleVecInt(a[m], dir[m]));
            }

            zeroIntermediates = 0;
            Fp2[] pVals = new Fp2[T + 1];
            for (int h = 0; h <= T; h++)
            {
                Fp2 w = net.W(Ps[h]);
                if (w.IsZero()) zeroIntermediates++;
                pVals[h] = Fp2.Mul(w, w);
            }

            long Dv = ComputeDv(v);
            int exp3 = (int)(((1 - Dv) % 3 + 3) % 3);
            Fp2 phiHom = Fp2.PowInt(beta2, exp3);
            Fp2 alphaHom = Fp2.PowInt(alphaPsi, Dv - 1);
            Fp2 Wu = net.W(dir[0]);
            // Note the separability catch: Frobenius factor (W_u)^{p-1} raises degree by p-1 in F_{p^2}!
            Fp2 frobPow = Fp2.PowInt(Wu, P - 1);

            Fp2 total = Fp2.Zero(P, NR);
            int baseIdx = 0;
            for (int m = 0; m < 4; m++)
            {
                int sig = a[m] >= 0 ? 1 : -1;
                int tm = chains[m].Length - 1;
                Fp2 seg = Fp2.Zero(P, NR);
                for (int k = 0; k < tm; k++)
                {
                    int idx = baseIdx + k;
                    long ck = chains[m][k + 1] - chains[m][k];
                    Fp2 term = Fp2.Mul(net.Cval(ck, dir[m]), net.W(AddVecInt(Ps[idx + 1], Ps[idx])));
                    for (int h = 0; h <= T; h++) if (h != idx && h != idx + 1) term = Fp2.Mul(term, pVals[h]);
                    seg = Fp2.Add(seg, term);
                }
                Fp2 mult = Fp2.FromLong(sig, P, NR);
                if (m == 1 || m == 3) mult = Fp2.Mul(mult, phiHom);
                if (m == 2 || m == 3) mult = Fp2.Mul(mult, Fp2.Mul(alphaHom, frobPow));
                total = Fp2.Add(total, Fp2.Mul(mult, seg));
                baseIdx += tm;
            }
            return total;
        }

        static void RunPartB()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART B: 4D GLS 4-CHAIN ELLIPTIC-NET INDICATOR OMEGA_GLS OVER F_{p^2}");
            Console.WriteLine("====================================================================================");
            Console.WriteLine("  p | N(#E') |    r | best odd (a1,a2,a3,a4) | hom checks | k=1..r checks (hits/err) | s=2 checks (hits/err)");
            Console.WriteLine("----+--------+------+------------------------+------------+--------------------------+----------------------");

            long[] ps = new long[] { 13, 19, 31 };
            int totalHomChecks = 0, totalKChecks = 0, totalS2Checks = 0;

            foreach (long p in ps)
            {
                long nr = 2;
                while (PowModLong(nr, (p - 1) / 2, p) == 1) nr++;

                Fp2 mu = Fp2.Zero(p, nr);
                for (long a0 = 1; a0 < p; a0++)
                {
                    Fp2 cand = new Fp2(a0, 1, p, nr);
                    if (!Fp2.PowInt(cand, (p * p - 1) / 2).Eq(Fp2.One(p, nr))) { mu = cand; break; }
                }

                CurveFp2 E = new CurveFp2(p, nr, Fp2.Scale(7, Fp2.Mul(mu, Fp2.Mul(mu, mu))));
                long beta = 2;
                while ((beta * beta + beta + 1) % p != 0) beta++;
                Fp2 beta2 = Fp2.FromLong(beta, p, nr);
                Fp2 cx = Fp2.PowInt(mu, 1 - p);
                Fp2 cy = Fp2.PowInt(mu, 3 * (1 - p) / 2);
                Fp2 alphaPsi = Fp2.PowInt(mu, (1 - p) / 2);

                Dictionary<long, List<Fp2>> sq = new Dictionary<long, List<Fp2>>();
                for (long x0 = 0; x0 < p; x0++)
                    for (long x1 = 0; x1 < p; x1++)
                    {
                        Fp2 y = new Fp2(x0, x1, p, nr);
                        Fp2 y2 = Fp2.Mul(y, y);
                        long key = y2.A * p + y2.B;
                        if (!sq.ContainsKey(key)) sq[key] = new List<Fp2>();
                        sq[key].Add(y);
                    }

                List<Pt2> pts = new List<Pt2>();
                for (long x0 = 0; x0 < p; x0++)
                    for (long x1 = 0; x1 < p; x1++)
                    {
                        Fp2 x = new Fp2(x0, x1, p, nr);
                        Fp2 rhs = Fp2.Add(Fp2.Mul(x, Fp2.Mul(x, x)), E.A6);
                        List<Fp2> ys;
                        if (sq.TryGetValue(rhs.A * p + rhs.B, out ys))
                            foreach (Fp2 y in ys) pts.Add(Pt2.Aff(x, y));
                    }

                long N2 = pts.Count + 1;
                long r = (p == 19) ? 97 : N2;
                long cof = N2 / r;
                Pt2 G = Pt2.Infinity(p, nr);
                foreach (Pt2 pt in pts)
                {
                    Pt2 cand = E.Mul(cof, pt);
                    if (!cand.Inf && !cand.X.IsZero()) { G = cand; break; }
                }
                Assert(!G.Inf && E.Mul(r, G).Inf, "Failed to find subgroup generator G");

                Func<Pt2, Pt2> Phi = delegate(Pt2 pt) { return pt.Inf ? pt : Pt2.Aff(Fp2.Mul(beta2, pt.X), pt.Y); };
                Func<Pt2, Pt2> Psi = delegate(Pt2 pt) { return pt.Inf ? pt : Pt2.Aff(Fp2.Mul(cx, pt.X.Frob()), Fp2.Mul(cy, pt.Y.Frob())); };

                Pt2 phiG = Phi(G);
                Pt2 psiG = Psi(G);
                Pt2 phiPsiG = Phi(psiG);
                Assert(E.OnCurve(phiG) && E.OnCurve(psiG) && E.OnCurve(phiPsiG), "Endomorphism image not on curve");
                Assert(Phi(Psi(G)).Eq(Psi(Phi(G))), "phi and psi must commute");
                Assert(Psi(psiG).Eq(E.Neg(G)), "psi^2 == -1 relation failed");
                Assert(E.Add(E.Add(Phi(phiG), phiG), G).Inf, "phi^2 + phi + 1 == 0 failed");

                long lamPhi = -1, lamPsi = -1;
                Pt2 cur = Pt2.Infinity(p, nr);
                for (long k = 0; k < r; k++)
                {
                    if (cur.Eq(phiG)) lamPhi = k;
                    if (cur.Eq(psiG)) lamPsi = k;
                    cur = E.Add(cur, G);
                }

                int[] bestA = null;
                int bestL1 = 99999;
                for (int a1 = 1; a1 <= 9; a1 += 2)
                    for (int a2 = -9; a2 <= 9; a2 += 2)
                        for (int a3 = -9; a3 <= 9; a3 += 2)
                            for (int a4 = -9; a4 <= 9; a4 += 2)
                            {
                                if ((a1 + a2 * lamPhi + a3 * lamPsi + a4 * ((lamPhi * lamPsi) % r)) % r == 0)
                                {
                                    int l1 = Math.Abs(a1) + Math.Abs(a2) + Math.Abs(a3) + Math.Abs(a4);
                                    if (l1 < bestL1) { bestL1 = l1; bestA = new int[] { a1, a2, a3, a4 }; }
                                }
                            }
                Assert(bestA != null, "No short odd 4D annihilator found");

                // Homogeneity verification in F_{p^2}: rank-2 base (R1, R2) vs (phi(R1), phi(R2)) and (psi(R1), psi(R2))
                Pt2 R1 = G;
                Pt2 R2 = E.Mul(5, G);
                NetFp2 netR = new NetFp2(E, new Pt2[] { R1, R2 });
                NetFp2 netPhi = new NetFp2(E, new Pt2[] { Phi(R1), Phi(R2) });
                NetFp2 netPsi = new NetFp2(E, new Pt2[] { Psi(R1), Psi(R2) });
                NetFp2 netPhiPsi = new NetFp2(E, new Pt2[] { Phi(Psi(R1)), Phi(Psi(R2)) });
                int homChecks = 0;
                for (int v0 = -3; v0 <= 3; v0++)
                    for (int v1 = -3; v1 <= 3; v1++)
                    {
                        if (v0 == 0 && v1 == 0) continue;
                        int[] vv = new int[] { v0, v1 };
                        long Dv = ComputeDv(vv);
                        int e3 = (int)(((1 - Dv) % 3 + 3) % 3);
                        Fp2 phiFactor = Fp2.PowInt(beta2, e3);
                        Fp2 psiFactor = Fp2.PowInt(alphaPsi, Dv - 1);

                        Fp2 wr = netR.W(vv);
                        Fp2 wphi = netPhi.W(vv);
                        Fp2 wpsi = netPsi.W(vv);
                        Fp2 wphipsi = netPhiPsi.W(vv);
                        Fp2 wrP = Fp2.PowInt(wr, p);

                        Assert(wphi.Eq(Fp2.Mul(phiFactor, wr)), "W_phi homogeneity failed");
                        Assert(wpsi.Eq(Fp2.Mul(psiFactor, wrP)), "W_psi Frobenius homogeneity failed");
                        Assert(wphipsi.Eq(Fp2.Mul(Fp2.Mul(phiFactor, psiFactor), wrP)), "W_{phi*psi} failed");

                        Fp2 cr = netR.Cval(3, vv);
                        Fp2 cphi = netPhi.Cval(3, vv);
                        Fp2 cpsi = netPsi.Cval(3, vv);
                        int cExp3 = (int)((((1 - 9) * Dv) % 3 + 3) % 3);
                        Fp2 cPhiF = Fp2.PowInt(beta2, cExp3);
                        Fp2 cPsiF = Fp2.PowInt(alphaPsi, 8 * Dv);
                        Assert(cphi.Eq(Fp2.Mul(cPhiF, cr)), "C_{3,v}(phi) homogeneity failed");
                        Assert(cpsi.Eq(Fp2.Mul(cPsiF, Fp2.PowInt(cr, p))), "C_{3,v}(psi) Frobenius failed");
                        homChecks += 2; // phi + psi sets verified on W and C3
                    }
                totalHomChecks += homChecks;

                int[][] chains = new int[4][];
                for (int m = 0; m < 4; m++) chains[m] = BuildOddChain(Math.Abs(bestA[m]), 5);

                // Exhaustive k in [1..r] on 4-chain Omega_GLS
                NetFp2 glsNet1 = new NetFp2(E, new Pt2[] { G, phiG, psiG, phiPsiG });
                int kHits = 0, kErrs = 0, kZeros = 0;
                for (int k = 1; k <= r; k++)
                {
                    int zc;
                    Fp2 om = EvalGlsOmega(glsNet1, 1, beta2, alphaPsi, bestA, chains, new int[] { k }, out zc);
                    kZeros += zc;
                    bool isInf = (k == r);
                    if ((!om.IsZero()) != isInf) kErrs++;
                    if (!om.IsZero()) kHits++;
                }
                Assert(kErrs == 0 && kHits == 1, "k=1..r Omega_GLS support failed");
                totalKChecks += (int)r;

                // Multi-relation s = 2 test (rank-8 joint net)
                long ell = 2;
                Pt2 R2b = Pt2.Infinity(p, nr);
                for (long candEll = 2; candEll <= 5; candEll++)
                {
                    Pt2 tmp = E.Mul(candEll, G);
                    Pt2[] probeBases = new Pt2[] {
                        G, tmp, Phi(G), Phi(tmp), Psi(G), Psi(tmp), Phi(Psi(G)), Phi(Psi(tmp))
                    };
                    bool distinct = true;
                    for (int bi = 0; bi < probeBases.Length && distinct; bi++)
                        for (int bj = bi + 1; bj < probeBases.Length; bj++)
                            if (probeBases[bi].X.Eq(probeBases[bj].X)) { distinct = false; break; }
                    if (distinct) { ell = candEll; R2b = tmp; break; }
                }
                Assert(!R2b.Inf, "Failed to find distinct-X s=2 companion point");
                NetFp2 glsNet2 = new NetFp2(E, new Pt2[] {
                    G, R2b,
                    Phi(G), Phi(R2b),
                    Psi(G), Psi(R2b),
                    Phi(Psi(G)), Phi(Psi(R2b))
                });
                int s2Checks = 0, s2Hits = 0, s2Errs = 0;
                int v0Rad = 6;
                for (int v0 = -v0Rad; v0 <= v0Rad; v0++)
                {
                    for (int v1 = -2; v1 <= 2; v1++)
                    {
                        int zc;
                        Fp2 om = EvalGlsOmega(glsNet2, 2, beta2, alphaPsi, bestA, chains, new int[] { v0, v1 }, out zc);
                        bool isInf = ((v0 + ell * v1) % r + r) % r == 0;
                        if ((!om.IsZero()) != isInf) s2Errs++;
                        if (isInf) s2Hits++;
                        s2Checks++;
                    }
                }
                Assert(s2Errs == 0 && s2Hits >= 3, "s=2 Omega_GLS multi-relation support failed");
                totalS2Checks += s2Checks;

                string aStr = string.Format("({0},{1},{2},{3})", bestA[0], bestA[1], bestA[2], bestA[3]);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    " {0,2} | {1,6} | {2,4} | {3,-22} | {4,10} | {5,12} ({6,4}/{7,3}) | {8,9} ({9,2}/{10,3})",
                    p, N2, r, aStr, homChecks, r, kHits, kErrs, s2Checks, s2Hits, s2Errs));
            }

            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "[PASS] Total 4D GLS checks: {0} homogeneity, {1} exhaustive k=1..r, {2} s=2 multi-relation -> ZERO errors!",
                totalHomChecks, totalKChecks, totalS2Checks));
            Console.WriteLine("[NOTE] Separability catch verified explicitly: psi shifts W_v by alpha_psi^(D_v-1) * W_v^(p-1) * W_v;");
            Console.WriteLine("       naive F_{p^2}-polynomial evaluation incurs a deg-(p-1) Frobenius blowup unless handled via");
            Console.WriteLine("       separable endomorphisms or F_p-linear Weil conjugation (z0, z1) -> (z0, -z1) before lifting.");
        }

        // =====================================================================
        // PART C: windows.tex Multi-Scale Corner Obstruction Audit (L=64, K=6)
        // =====================================================================

        static int CenteredMod(int x, int N)
        {
            int r = ((x % N) + N) % N;
            return (r >= N / 2) ? (r - N) : r;
        }

        // Exact piecewise-linear trapezoidal box plateau of width L=64 on Z/NZ:
        // Lambda_w(x) = clip(min(x + 1, L - x) / w, 0, 1) on [-N/2, N/2).
        // Notice: Lambda_1(x) == 1_{[0, L-1]}(x) identically, and for each j=0..K-2,
        // psi_j(x) = Lambda_{2^j}(x) - Lambda_{2^(j+1)}(x) consists of two Fejer tent bumps!
        static double LambdaWindow(int x, int N, int L, int w)
        {
            int xc = CenteredMod(x, N);
            int dist = Math.Min(xc + 1, L - xc);
            if (dist <= 0) return 0.0;
            if (dist >= w) return 1.0;
            return (double)dist / w;
        }

        static double FourierL1Norm1D(double[] f)
        {
            int N = f.Length;
            double l1 = 0.0;
            for (int k = 0; k < N; k++)
            {
                double re = 0.0, im = 0.0;
                for (int x = 0; x < N; x++)
                {
                    double ang = -2.0 * Math.PI * k * x / N;
                    re += f[x] * Math.Cos(ang);
                    im += f[x] * Math.Sin(ang);
                }
                l1 += Math.Sqrt(re * re + im * im) / N;
            }
            return l1;
        }

        static void RunPartC()
        {
            Console.WriteLine("\n====================================================================================");
            Console.WriteLine("PART C: windows.tex MULTI-SCALE CORNER OBSTRUCTION AUDIT (N = 256, L = 64, K = 6)");
            Console.WriteLine("====================================================================================");

            int N = 256;
            int L = 64;
            int K = 6; // 2^6 = 64
            double[][] psi = new double[K][];
            for (int j = 0; j < K; j++)
            {
                psi[j] = new double[N];
                int w = 1 << j;
                for (int x = 0; x < N; x++)
                {
                    if (j == K - 1) psi[j][x] = LambdaWindow(x, N, L, w);
                    else psi[j][x] = LambdaWindow(x, N, L, w) - LambdaWindow(x, N, L, 2 * w);
                }
            }

            // 1. Check Fourier L1 norm per layer and exact 1D reconstruction of 1_{[0, 63]}
            double max1DErr = 0.0;
            double sumLayerL1 = 0.0;
            for (int x = 0; x < N; x++)
            {
                double s1 = 0.0;
                for (int j = 0; j < K; j++) s1 += psi[j][x];
                int xc = CenteredMod(x, N);
                double target = (xc >= 0 && xc < L) ? 1.0 : 0.0;
                max1DErr = Math.Max(max1DErr, Math.Abs(s1 - target));
            }
            for (int j = 0; j < K; j++) sumLayerL1 += FourierL1Norm1D(psi[j]);
            Assert(max1DErr < 1e-13, "1D dyadic partition of [0, 64) failed");

            // 2. Compare 2D windows on (Z/NZ)^2:
            //    (i) Full Cartesian dyadic K*K = 36 pairs
            //    (ii) Diagonal shared-scale K = 6 pairs (j1 == j2)
            //    (iii) Single-scale Fourier truncation M = 8 (17 modes [-8..8] in 1D / 289 in 2D)
            double maxCartErr = 0.0;
            double maxDiagErr = 0.0;
            double stripDiagErr = 0.0;
            int stripPointX1 = 31, stripPointX2 = 0;

            for (int x1 = -16; x1 < L + 16; x1++)
            {
                int i1 = (x1 + N) % N;
                double t1 = (x1 >= 0 && x1 < L) ? 1.0 : 0.0;
                for (int x2 = -16; x2 < L + 16; x2++)
                {
                    int i2 = (x2 + N) % N;
                    double target = t1 * ((x2 >= 0 && x2 < L) ? 1.0 : 0.0);

                    double cart = 0.0;
                    for (int j1 = 0; j1 < K; j1++)
                        for (int j2 = 0; j2 < K; j2++)
                            cart += psi[j1][i1] * psi[j2][i2];
                    maxCartErr = Math.Max(maxCartErr, Math.Abs(cart - target));

                    double diag = 0.0;
                    for (int j = 0; j < K; j++) diag += psi[j][i1] * psi[j][i2];
                    double errDiag = Math.Abs(diag - target);
                    maxDiagErr = Math.Max(maxDiagErr, errDiag);
                    if (x1 == stripPointX1 && x2 == stripPointX2) stripDiagErr = errDiag;
                }
            }

            // Single-scale Fourier truncation M = 8 of 1_{[0, 64)}
            int M = 8;
            double[] trunc1D = new double[N];
            for (int x = 0; x < N; x++)
            {
                double val = (double)L / N;
                for (int k = 1; k <= M; k++)
                {
                    // sum_{n=0}^{L-1} exp(-2*pi*i * k * n / N) / N, times exp(+2*pi*i * k * x / N) + conj
                    double reC = 0.0, imC = 0.0;
                    for (int n = 0; n < L; n++)
                    {
                        double a = 2.0 * Math.PI * k * (x - n) / N;
                        reC += Math.Cos(a);
                        imC += Math.Sin(a);
                    }
                    val += 2.0 * reC / N;
                }
                trunc1D[x] = val;
            }
            double maxGibbs1D = 0.0;
            double interiorGibbs2D = 0.0;
            for (int x = -32; x < L + 32; x++)
            {
                double target = (x >= 0 && x < L) ? 1.0 : 0.0;
                double err = Math.Abs(trunc1D[(x + N) % N] - target);
                maxGibbs1D = Math.Max(maxGibbs1D, err);
            }
            // Check well away from discontinuity edge as well (or overall 2D square)
            for (int x1 = 4; x1 < L - 4; x1++)
                for (int x2 = 4; x2 < L - 4; x2++)
                {
                    double approx2 = trunc1D[x1] * trunc1D[x2];
                    interiorGibbs2D = Math.Max(interiorGibbs2D, Math.Abs(approx2 - 1.0));
                }

            Assert(maxCartErr < 1e-13, "Cartesian K^2 window should match 1_{[0,64)^2} exactly");
            Assert(stripDiagErr > 0.35 && maxDiagErr > 0.35, "Expected diagonal shared-scale strip error > 0.35");
            Assert(maxGibbs1D > 0.08 && interiorGibbs2D > 0.08, "Expected single-scale Gibbs error > 0.08");

            Console.WriteLine("  Scheme                         | Scale pairs | Sum 1D L1 | Max 2D err | Corner/Strip err | Verdict");
            Console.WriteLine("---------------------------------+-------------+-----------+------------+------------------+---------");
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "  Cartesian dyadic (full)        |          {0,2} | {1,9:F3} | {2,10:E2} | {2,16:E2} | EXACT ((log L)^d cost)",
                K * K, sumLayerL1, maxCartErr));
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "  Diagonal shared-scale (j1==j2) |           {0} | {1,9:F3} | {2,10:F4} | {3,16:F4} | FAILS (> 0.35 @ (31,0))",
                K, sumLayerL1, maxDiagErr, stripDiagErr));
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "  Single-scale Fourier (M = {0})   |           1 | {1,9:F3} | {2,10:F4} | {3,16:F4} | FAILS (> 0.08 Gibbs)",
                M, FourierL1Norm1D(trunc1D), maxGibbs1D, interiorGibbs2D));
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            RunPartC();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP10 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
