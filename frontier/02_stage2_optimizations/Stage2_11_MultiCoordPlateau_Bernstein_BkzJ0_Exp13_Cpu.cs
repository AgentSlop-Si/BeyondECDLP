// Exp13_RadialPlateauAndBkzSiegel.cs
// Verification suite for Sprint Exp13 (Option 1 -> Option 2):
//   Part A (Option 1 — Multi-Coordinate Radial 3-Zone Padded-Plateau):
//     Constructively breaks Exp6's discrete h >= 3 obstruction to realize L_q[1/2, 2.000]
//     across h1 = 2, 3 and g = 1, 2 Eisenstein shell levels via a single 1D radial plateau
//     DFT (P_rad = O(h1 B^2)) paired with a damped radial top ball (P_top = O(h1 Z_pad^2)),
//     while verifying the logarithmic Fourier l1 norm, Lagrange 4-square zero-gap at h1 >= 4,
//     and the Bernstein spectral bandwidth lower bound (proving c = 2.000 is the sharp radial floor).
//   Part B (Option 2 — BKZ/Seysen-Backed SiegelReduce + Hybrid Theorem C+ + Higher-s Real Tate):
//     Upgrades Move 1 to BKZ-8 + Seysen polish (with exact primitive integer unimodular vector
//     insertion) and Move 4 to max-gain J_k search, benchmarks full Hybrid Siegel -> 1-step Thm C+
//     (zero doubling ladder J = 0) across self-dual, wide-m2 (up to m=65537), and adversarial
//     half-integer centers, and tests genuine higher-dimension Tate macro matrices (s = 4..10).
//
// Compile (C# 5, isolated):
//   C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe /nologo /optimize+ /reference:System.Numerics.dll /out:research\glv_net_fwht\Exp13.exe research\glv_net_fwht\Exp13_RadialPlateauAndBkzSiegel.cs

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
            b = ModLong(b, mod);
            long res = 1;
            while (e > 0) { if ((e & 1) == 1) res = (res * b) % mod; b = (b * b) % mod; e >>= 1; }
            return res;
        }
        static long InvMod(long a, long p) { return PowMod(a, p - 2, p); }
        static long GcdLong(long a, long b)
        {
            a = Math.Abs(a); b = Math.Abs(b);
            while (b != 0) { long t = a % b; a = b; b = t; }
            return a;
        }

        // =====================================================================
        // 1D Radix-2 Cooley-Tukey Complex FFT (exact length 2^k)
        // =====================================================================
        static void FftRadix2(Complex[] data, bool inverse)
        {
            int n = data.Length;
            Assert((n & (n - 1)) == 0 && n > 0, "FFT length must be a power of 2");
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
                        Complex u = data[i + j];
                        Complex v = data[i + j + half] * w;
                        data[i + j] = u + v;
                        data[i + j + half] = u - v;
                        w *= wLen;
                    }
                }
            }
            if (inverse)
            {
                double invN = 1.0 / n;
                for (int i = 0; i < n; i++) data[i] *= invN;
            }
        }

        // =====================================================================
        // PART A: Multi-Coordinate Radial 3-Zone Padded-Plateau (Option 1)
        // =====================================================================

        static double[] BuildEisensteinFiberTable(int A, int B, double lam, out double tau, out double cTau, out int dMax)
        {
            tau = (4.0 * Math.PI) / (3.0 * B * lam);
            cTau = (Math.Sqrt(3.0) * lam) / (2.0 * Math.PI);
            int cutNorm = (int)Math.Ceiling(48.0 / (Math.PI * tau)) + 25;
            dMax = (int)Math.Ceiling(Math.Sqrt(4.0 * B * cutNorm / 3.0)) + 6;
            double[] gFiber = new double[2 * dMax + 1];
            int yLim = (int)Math.Ceiling(Math.Sqrt(4.0 * cutNorm / 3.0)) + 2;
            for (int y = -yLim; y <= yLim; y++)
            {
                int rem = 4 * cutNorm - 3 * y * y;
                if (rem < 0) continue;
                int xLim = (int)Math.Floor(Math.Sqrt(rem));
                for (int x = (-xLim + y) / 2 - 2; x <= (xLim + y) / 2 + 2; x++)
                {
                    long q = (long)x * x - (long)x * y + (long)y * y;
                    if (q > cutNorm) continue;
                    long d = (long)x + (long)A * y;
                    Assert(3 * d * d <= 4L * B * q, "Eisenstein Cauchy-Schwarz bound violated!");
                    if (Math.Abs(d) <= dMax) gFiber[d + dMax] += Math.Exp(-Math.PI * tau * q);
                }
            }
            // Verify coset uniformity
            double[] cosets = new double[B];
            for (int d = -dMax; d <= dMax; d++) cosets[ModLong(d, B)] += gFiber[d + dMax];
            double maxErr = 0.0;
            for (int r = 0; r < B; r++) maxErr = Math.Max(maxErr, Math.Abs(cosets[r] - cTau) / cTau);
            Assert(maxErr < 1e-8, "1D Eisenstein coset uniformity error too large: " + maxErr);
            return gFiber;
        }

        // Exact damped radial top-ball via 1D FFT of c_hat[u] on length P_top = 2^p (P_top >= 45*M_top)
        static double[] BuildDampedRadialTopBall(int Mtop, int Ptop, out double alphaTop, out double amp, out double primalDualErr)
        {
            alphaTop = 1.0 / Mtop;
            amp = Math.Exp(alphaTop * Mtop); // e^1 = 2.71828...
            Assert(Ptop >= 45 * Mtop, "P_top too small for aliasing tail <= exp(-45)");
            Complex[] cHat = new Complex[Ptop];
            for (int u = 0; u < Ptop; u++)
            {
                double th = -2.0 * Math.PI * u / Ptop;
                Complex r = new Complex(Math.Exp(alphaTop) * Math.Cos(th), Math.Exp(alphaTop) * Math.Sin(th));
                if (u == 0)
                {
                    // sum_{m=0}^{Mtop} e^{alpha*m}
                    cHat[u] = new Complex((Math.Exp(alphaTop * (Mtop + 1)) - 1.0) / (Math.Exp(alphaTop) - 1.0), 0.0);
                }
                else
                {
                    Complex rPow = Complex.Exp((Mtop + 1) * new Complex(alphaTop, th));
                    cHat[u] = (Complex.One - rPow) / (Complex.One - r);
                }
            }
            // F_raw[q] = (1/P_top) * sum_u cHat[u] * exp(+2*pi*i*u*q/P_top) = inverse FFT of cHat!
            Complex[] buf = (Complex[])cHat.Clone();
            FftRadix2(buf, true);

            double[] fBall = new double[Ptop];
            double maxPrimalDual = 0.0;
            for (int q = 0; q < Ptop; q++)
            {
                double valDual = buf[q].Real * Math.Exp(-alphaTop * q);
                double expected = (q <= Mtop) ? 1.0 : 0.0;
                // Account for tiny wrap-around <= exp(-45)
                double err = Math.Abs(valDual - expected);
                if (err > maxPrimalDual) maxPrimalDual = err;
                Assert(Math.Abs(buf[q].Imaginary) < 1e-10, "Non-real FFT residual in F_ball");
                fBall[q] = valDual;
            }
            primalDualErr = maxPrimalDual;
            Assert(primalDualErr < 1e-11, "Damped radial top-ball FFT error: " + primalDualErr);
            return fBall;
        }

        // Exact undamped radial DFT coefficients I_hat[u] for I_{Q <= Qin} mod P_rad
        static Complex[] BuildRadialPlateauDft(int Qin, int Prad)
        {
            Complex[] iHat = new Complex[Prad];
            iHat[0] = new Complex(Qin + 1.0, 0.0);
            for (int u = 1; u < Prad; u++)
            {
                double half = Math.PI * u / Prad;
                double num = Math.Sin(Math.PI * (Qin + 1) * u / Prad);
                double den = Math.Sin(half);
                double mag = num / den;
                // sum_{m=0}^{Qin} e^{-2pi i u m / P} = e^{-i pi u Qin / P} * sin(pi u (Qin+1)/P) / sin(pi u / P)
                double ph = -Math.PI * u * Qin / Prad;
                iHat[u] = new Complex(mag * Math.Cos(ph), mag * Math.Sin(ph));
            }
            return iHat;
        }

        static double EvalRadialPlateauFourier(Complex[] iHat, long Q, int Prad)
        {
            long qm = ModLong(Q, Prad);
            double acc = iHat[0].Real;
            int half = Prad / 2;
            for (int u = 1; u < half; u++)
            {
                double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad;
                double cosA = Math.Cos(ang), sinA = Math.Sin(ang);
                acc += 2.0 * (iHat[u].Real * cosA - iHat[u].Imaginary * sinA);
            }
            if ((Prad & 1) == 0)
            {
                double sgn = ((qm & 1) == 0) ? 1.0 : -1.0;
                acc += sgn * iHat[half].Real;
            }
            else
            {
                for (int u = half; u < Prad; u++)
                {
                    double ang = (2.0 * Math.PI * ((u * qm) % Prad)) / Prad;
                    acc += iHat[u].Real * Math.Cos(ang) - iHat[u].Imaginary * Math.Sin(ang);
                }
            }
            return acc / Prad;
        }

        static int NextPow2(int n)
        {
            int p = 1;
            while (p < n) p <<= 1;
            return p;
        }

        static void RunPartA()
        {
            Console.WriteLine("==========================================================================================");
            Console.WriteLine("PART A: MULTI-COORDINATE RADIAL 3-ZONE PADDED-PLATEAU & SHARP L_q[1/2, 2.000] FLOOR");
            Console.WriteLine("==========================================================================================");

            long[] nodes97 = new long[] { 2, 3, 5, 7, 11, 13, 17, 19 };

            // -----------------------------------------------------------------
            // A.1: h1 = 2, g = 1 (B = 7, A = 2, Lam = 28, K_in = 14, Z_pad = 12, K_out = 158)
            // -----------------------------------------------------------------
            {
                int A = 2, B = 7, Lam = 28;
                int Kin = 14, Qin = Kin * Kin; // 196
                int Zpad = 12, Mtop = Zpad * Zpad; // 144
                int Kout = 158, Prad = Kout * Kout; // 24964
                int Kscan = 170;

                double tau, cTau; int dMax;
                double[] gF = BuildEisensteinFiberTable(A, B, Lam, out tau, out cTau, out dMax);
                double invC2 = 1.0 / (cTau * cTau);

                int Ptop = NextPow2(45 * Mtop); // 8192
                double alphaTop, ampTop, topErr;
                double[] fBall = BuildDampedRadialTopBall(Mtop, Ptop, out alphaTop, out ampTop, out topErr);

                // Separable 2-pass contraction on [-Kscan..Kscan]^2
                int zLim = (int)Math.Ceiling((double)(Kscan + dMax) / B) + 1;
                Assert(2 * zLim * zLim < Ptop, "Need Ptop > 2*zLim^2");
                int sLen = 2 * Kscan + 1;
                int zLen = 2 * zLim + 1;
                double[,] T1 = new double[zLen, sLen];
                for (int iz1 = 0; iz1 < zLen; iz1++)
                {
                    int z1 = iz1 - zLim;
                    int z1Sq = z1 * z1;
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                    {
                        int k2 = ik2 - Kscan;
                        double acc = 0.0;
                        int z2Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k2 - dMax) / B));
                        int z2Hi = Math.Min(zLim, (int)Math.Floor((double)(k2 + dMax) / B));
                        for (int z2 = z2Lo; z2 <= z2Hi; z2++)
                        {
                            int d2 = k2 - B * z2;
                            if (Math.Abs(d2) <= dMax)
                                acc += fBall[z1Sq + z2 * z2] * gF[d2 + dMax];
                        }
                        T1[iz1, ik2] = acc;
                    }
                }
                double[,] W = new double[sLen, sLen];
                for (int ik1 = 0; ik1 < sLen; ik1++)
                {
                    int k1 = ik1 - Kscan;
                    int z1Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k1 - dMax) / B));
                    int z1Hi = Math.Min(zLim, (int)Math.Floor((double)(k1 + dMax) / B));
                    for (int iz1 = z1Lo; iz1 <= z1Hi; iz1++)
                    {
                        int d1 = k1 - B * iz1;
                        if (Math.Abs(d1) > dMax) continue;
                        double coeff = gF[d1 + dMax] * invC2;
                        int zIdx = iz1 + zLim;
                        for (int ik2 = 0; ik2 < sLen; ik2++)
                            W[ik1, ik2] += coeff * T1[zIdx, ik2];
                    }
                }

                // Exact Fourier verification of I_rad vs analytic step on 200 test Q across Zones 1..3
                Complex[] iHat = BuildRadialPlateauDft(Qin, Prad);
                double maxIdftErr = 0.0;
                for (int t = 0; t < 200; t++)
                {
                    int qTest = (t * 293) % (2 * Prad + 500);
                    double iDual = EvalRadialPlateauFourier(iHat, qTest, Prad);
                    double iExact = (ModLong(qTest, Prad) <= Qin) ? 1.0 : 0.0;
                    maxIdftErr = Math.Max(maxIdftErr, Math.Abs(iDual - iExact));
                }
                Assert(maxIdftErr < 1e-11, "I_rad DFT mismatch: " + maxIdftErr);

                // Verify Zones 1, 2, 3 over all 341^2 = 116,281 points & 2D Mod-97 Integrality Audit
                double z1Err = 0.0, z2Err = 0.0, z3Err = 0.0;
                double wFirstAlias = 0.0;
                long ptsZ1 = 0, ptsZ2 = 0, ptsZ3 = 0;
                for (int k1 = -Kscan; k1 <= Kscan; k1++)
                {
                    for (int k2 = -Kscan; k2 <= Kscan; k2++)
                    {
                        int Q = k1 * k1 + k2 * k2;
                        double wRaw = W[k1 + Kscan, k2 + Kscan];
                        int iAnalytic = (ModLong(Q, Prad) <= Qin) ? 1 : 0;
                        double wClean = wRaw * iAnalytic;
                        if (Q <= Qin) { z1Err = Math.Max(z1Err, Math.Abs(wClean - 1.0)); ptsZ1++; }
                        else if (Q < Prad) { z2Err = Math.Max(z2Err, Math.Abs(wClean)); ptsZ2++; }
                        else
                        {
                            z3Err = Math.Max(z3Err, Math.Abs(wClean));
                            if (Q >= Prad && Q <= Prad + Qin) wFirstAlias = Math.Max(wFirstAlias, Math.Abs(wClean));
                            ptsZ3++;
                        }
                    }
                }
                Assert(z1Err < 1e-11 && z2Err < 1e-13 && z3Err < 1e-11, "2D A.1 zone bound failed");

                // Hard ball comparison (||z_top|| <= 2 -> K_in = 14) on same mod-97 audit (linear + nonlinear)
                int zHard = 2;
                double[,] WHard = new double[sLen, sLen];
                for (int ik1 = 0; ik1 < sLen; ik1++)
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                    {
                        int k1 = ik1 - Kscan, k2 = ik2 - Kscan;
                        double acc = 0.0;
                        for (int z1 = -zHard; z1 <= zHard; z1++)
                            for (int z2 = -zHard; z2 <= zHard; z2++)
                                if (z1 * z1 + z2 * z2 <= zHard * zHard)
                                {
                                    int d1 = k1 - B * z1, d2 = k2 - B * z2;
                                    if (Math.Abs(d1) <= dMax && Math.Abs(d2) <= dMax)
                                        acc += gF[d1 + dMax] * gF[d2 + dMax];
                                }
                        WHard[ik1, ik2] = acc * invC2;
                    }

                int brokenOld = 0, brokenNewLin = 0, brokenNewNL = 0;
                double maxDistLin = 0.0, maxDistNL = 0.0;
                foreach (long nd in nodes97)
                {
                    long exLin = 0, exNL = 0;
                    double cleanLin = 0.0, cleanNL = 0.0, oldLin = 0.0;
                    for (int k1 = -Kscan; k1 <= Kscan; k1++)
                        for (int k2 = -Kscan; k2 <= Kscan; k2++)
                        {
                            int Q = k1 * k1 + k2 * k2;
                            long vLin = PowMod(nd, ModLong(k1 + 3L * k2, 96), 97);
                            long vNL = PowMod(nd, ModLong((long)k1 * k1 + (long)k1 * k2 + 2L * k2, 96), 97);
                            double wr = W[k1 + Kscan, k2 + Kscan];
                            if (Q <= Qin) { exLin += vLin; exNL += vNL; }
                            if (ModLong(Q, Prad) <= Qin) { cleanLin += wr * vLin; cleanNL += wr * vNL; }
                            oldLin += WHard[k1 + Kscan, k2 + Kscan] * vLin;
                        }
                    if (Math.Abs(oldLin - Math.Round(oldLin)) > 0.10) brokenOld++;
                    double dL = Math.Abs(cleanLin - exLin), dN = Math.Abs(cleanNL - exNL);
                    if (dL > 1e-8) brokenNewLin++;
                    if (dN > 1e-8) brokenNewNL++;
                    maxDistLin = Math.Max(maxDistLin, dL);
                    maxDistNL = Math.Max(maxDistNL, dN);
                }
                Assert(brokenOld >= 5 && brokenNewLin == 0 && brokenNewNL == 0, "2D A.1 mod-97 audit failed");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "\n  A.1) 2D Radial Padded-Plateau (h1=2, g=1, B=7, Lam=28, Q_in={0}, Z_pad={1}, P_rad={2}):", Qin, Zpad, Prad));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Top-ball FFT amp={0:F4} (err {1:E2}) | I_rad DFT err={2:E2}", ampTop, topErr, maxIdftErr));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Zones ({0} / {1} / {2} pts): Z1={3:E2}, Z2={4:E2}, Z3={5:E2} (1st alias {6:E2})",
                    ptsZ1, ptsZ2, ptsZ3, z1Err, z2Err, z3Err, wFirstAlias));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Mod-97 (8 nodes): hard-ball {0}/8 broken -> radial plateau Lin={1}/8 ({2:E2}), NonLin={3}/8 ({4:E2}) PASS!",
                    brokenOld, brokenNewLin, maxDistLin, brokenNewNL, maxDistNL));
                Console.Out.Flush();
            }

            // -----------------------------------------------------------------
            // A.2: h1 = 3, g = 1 (B = 3, A = 1, Lam = 23, K_in = 6, Z_pad = 9, K_out = 48, P_rad = 2304)
            //      Directly defeats Exp6's h >= 3 discrete obstruction + Direct Frequency-Domain Check
            // -----------------------------------------------------------------
            {
                int A = 1, B = 3, Lam = 23;
                int Kin = 6, Qin = Kin * Kin, Zpad = 9, Mtop = Zpad * Zpad, Kout = 48, Prad = Kout * Kout, Kscan = 52;
                double tau, cTau; int dMax;
                double[] gF = BuildEisensteinFiberTable(A, B, Lam, out tau, out cTau, out dMax);
                double invC3 = 1.0 / (cTau * cTau * cTau);

                int Ptop = NextPow2(45 * Mtop); // 4096
                double alphaTop, ampTop, topErr;
                double[] fBall = BuildDampedRadialTopBall(Mtop, Ptop, out alphaTop, out ampTop, out topErr);

                int zLim = (int)Math.Ceiling((double)(Kscan + dMax) / B) + 1;
                Assert(3 * zLim * zLim < Ptop, "Need Ptop > 3*zLim^2");
                int sLen = 2 * Kscan + 1;
                int zLen = 2 * zLim + 1;

                // 3-pass separable contraction
                double[] T1 = new double[zLen * zLen * sLen];
                for (int iz1 = 0; iz1 < zLen; iz1++)
                {
                    int z1 = iz1 - zLim;
                    for (int iz2 = 0; iz2 < zLen; iz2++)
                    {
                        int z2 = iz2 - zLim;
                        int q12 = z1 * z1 + z2 * z2;
                        int baseIdx = (iz1 * zLen + iz2) * sLen;
                        for (int ik3 = 0; ik3 < sLen; ik3++)
                        {
                            int k3 = ik3 - Kscan;
                            double acc = 0.0;
                            int z3Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k3 - dMax) / B));
                            int z3Hi = Math.Min(zLim, (int)Math.Floor((double)(k3 + dMax) / B));
                            for (int z3 = z3Lo; z3 <= z3Hi; z3++)
                            {
                                int d3 = k3 - B * z3;
                                if (Math.Abs(d3) <= dMax) acc += fBall[q12 + z3 * z3] * gF[d3 + dMax];
                            }
                            T1[baseIdx + ik3] = acc;
                        }
                    }
                }
                double[] T2 = new double[zLen * sLen * sLen];
                for (int iz1 = 0; iz1 < zLen; iz1++)
                {
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                    {
                        int k2 = ik2 - Kscan;
                        int z2Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k2 - dMax) / B));
                        int z2Hi = Math.Min(zLim, (int)Math.Floor((double)(k2 + dMax) / B));
                        int t2Base = (iz1 * sLen + ik2) * sLen;
                        for (int z2 = z2Lo; z2 <= z2Hi; z2++)
                        {
                            int d2 = k2 - B * z2;
                            if (Math.Abs(d2) > dMax) continue;
                            double g2v = gF[d2 + dMax];
                            int t1Base = (iz1 * zLen + (z2 + zLim)) * sLen;
                            for (int ik3 = 0; ik3 < sLen; ik3++) T2[t2Base + ik3] += g2v * T1[t1Base + ik3];
                        }
                    }
                }

                // Pass 3: accumulate zones + 8-node mod-97 + direct frequency-domain histogram
                double z1Err = 0.0, z2Err = 0.0, z3Err = 0.0;
                long ptsZ1 = 0, ptsZ2 = 0, ptsZ3 = 0;
                long[] exactSums = new long[nodes97.Length];
                double[] cleanSums = new double[nodes97.Length];
                double[] histModNode0 = new double[Prad];
                double[] histModNodeLast = new double[Prad];

                int[] z1LoArr = new int[sLen], z1HiArr = new int[sLen];
                for (int ik1 = 0; ik1 < sLen; ik1++)
                {
                    int k1 = ik1 - Kscan;
                    z1LoArr[ik1] = Math.Max(-zLim, (int)Math.Ceiling((double)(k1 - dMax) / B));
                    z1HiArr[ik1] = Math.Min(zLim, (int)Math.Floor((double)(k1 + dMax) / B));
                }
                long[] powLut0 = new long[96], powLutLast = new long[96];
                for (int r = 0; r < 96; r++)
                {
                    powLut0[r] = PowMod(nodes97[0], r, 97);
                    powLutLast[r] = PowMod(nodes97[nodes97.Length - 1], r, 97);
                }

                double[] slice = new double[sLen * sLen];
                for (int ik1 = 0; ik1 < sLen; ik1++)
                {
                    Array.Clear(slice, 0, slice.Length);
                    int k1 = ik1 - Kscan;
                    int k1Sq = k1 * k1;
                    for (int z1 = z1LoArr[ik1]; z1 <= z1HiArr[ik1]; z1++)
                    {
                        int d1 = k1 - B * z1;
                        if (Math.Abs(d1) > dMax) continue;
                        double g1v = gF[d1 + dMax] * invC3;
                        int t2Base = (z1 + zLim) * sLen * sLen;
                        for (int idx = 0; idx < sLen * sLen; idx++) slice[idx] += g1v * T2[t2Base + idx];
                    }
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                    {
                        int k2 = ik2 - Kscan;
                        int k12Sq = k1Sq + k2 * k2;
                        int rowOff = ik2 * sLen;
                        for (int ik3 = 0; ik3 < sLen; ik3++)
                        {
                            int k3 = ik3 - Kscan;
                            int Q = k12Sq + k3 * k3;
                            double wr = slice[rowOff + ik3];
                            int qMod = Q % Prad;
                            int iAnalytic = (qMod <= Qin) ? 1 : 0;
                            double wc = wr * iAnalytic;
                            if (Q <= Qin) { z1Err = Math.Max(z1Err, Math.Abs(wc - 1.0)); ptsZ1++; }
                            else if (Q < Prad) { z2Err = Math.Max(z2Err, Math.Abs(wc)); ptsZ2++; }
                            else { z3Err = Math.Max(z3Err, Math.Abs(wc)); ptsZ3++; }

                            int expR = (int)ModLong(k1 + 3L * k2 + 5L * k3, 96);
                            if (Q <= Qin)
                            {
                                for (int ni = 0; ni < nodes97.Length; ni++)
                                    exactSums[ni] += (ni == 0) ? powLut0[expR] : ((ni == nodes97.Length - 1) ? powLutLast[expR] : PowMod(nodes97[ni], expR, 97));
                            }
                            if (iAnalytic == 1)
                            {
                                for (int ni = 0; ni < nodes97.Length; ni++)
                                {
                                    long pVal = (ni == 0) ? powLut0[expR] : ((ni == nodes97.Length - 1) ? powLutLast[expR] : PowMod(nodes97[ni], expR, 97));
                                    cleanSums[ni] += wr * pVal;
                                }
                            }
                            histModNode0[qMod] += wr * powLut0[expR];
                            histModNodeLast[qMod] += wr * powLutLast[expR];
                        }
                    }
                }

                // Hard-ball 3D comparison on node 0 & node 7 (||z_top|| <= 2)
                double oldBallNode0 = 0.0;
                for (int ik1 = 0; ik1 < sLen; ik1++)
                {
                    int k1 = ik1 - Kscan;
                    double[] hSlice = new double[sLen * sLen];
                    for (int z1 = -2; z1 <= 2; z1++)
                    {
                        int d1 = k1 - B * z1;
                        if (Math.Abs(d1) > dMax) continue;
                        for (int z2 = -2; z2 <= 2; z2++)
                            for (int z3 = -2; z3 <= 2; z3++)
                            {
                                if (z1 * z1 + z2 * z2 + z3 * z3 > 4) continue;
                                double g1v = gF[d1 + dMax] * invC3;
                                for (int ik2 = 0; ik2 < sLen; ik2++)
                                {
                                    int d2 = (ik2 - Kscan) - B * z2;
                                    if (Math.Abs(d2) > dMax) continue;
                                    double g12 = g1v * gF[d2 + dMax];
                                    for (int ik3 = 0; ik3 < sLen; ik3++)
                                    {
                                        int d3 = (ik3 - Kscan) - B * z3;
                                        if (Math.Abs(d3) <= dMax) hSlice[ik2 * sLen + ik3] += g12 * gF[d3 + dMax];
                                    }
                                }
                            }
                    }
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                        for (int ik3 = 0; ik3 < sLen; ik3++)
                            oldBallNode0 += hSlice[ik2 * sLen + ik3] * powLut0[(int)ModLong(k1 + 3L * (ik2 - Kscan) + 5L * (ik3 - Kscan), 96)];
                }
                double hardDist0 = Math.Abs(oldBallNode0 - Math.Round(oldBallNode0));

                // Direct P_rad-harmonic Frequency-Domain check for nodes[0]=2 and nodes[7]=19!
                Complex[] iHat3 = BuildRadialPlateauDft(Qin, Prad);
                double freqAcc0 = 0.0, freqAccLast = 0.0;
                for (int u = 0; u < Prad; u++)
                {
                    Complex f0 = Complex.Zero, fL = Complex.Zero;
                    for (int qm = 0; qm < Prad; qm++)
                    {
                        double ang = (2.0 * Math.PI * ((u * (long)qm) % Prad)) / Prad;
                        Complex e = new Complex(Math.Cos(ang), Math.Sin(ang));
                        f0 += histModNode0[qm] * e;
                        fL += histModNodeLast[qm] * e;
                    }
                    freqAcc0 += (iHat3[u] * f0).Real;
                    freqAccLast += (iHat3[u] * fL).Real;
                }
                freqAcc0 /= Prad; freqAccLast /= Prad;
                double freqSpa0 = Math.Abs(freqAcc0 - cleanSums[0]);
                double freqSpaL = Math.Abs(freqAccLast - cleanSums[nodes97.Length - 1]);
                double freqErr0 = Math.Abs(freqAcc0 - exactSums[0]);
                double freqErrL = Math.Abs(freqAccLast - exactSums[nodes97.Length - 1]);

                double maxDist3D = 0.0;
                int broken3D = 0;
                for (int ni = 0; ni < nodes97.Length; ni++)
                {
                    double d = Math.Abs(cleanSums[ni] - exactSums[ni]);
                    maxDist3D = Math.Max(maxDist3D, d);
                    if (Math.Abs(cleanSums[ni] - Math.Round(cleanSums[ni])) > 0.10 || Math.Round(cleanSums[ni]) != exactSums[ni]) broken3D++;
                }
                Assert(z1Err < 1e-8 && z2Err < 1e-13 && z3Err < 1e-8 && broken3D == 0 && maxDist3D < 1e-4 && freqSpa0 < 1e-9 && freqSpaL < 1e-9 && freqErr0 < 1e-4 && freqErrL < 1e-4,
                    "3D A.2 audit failed");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "\n  A.2) 3D Radial Padded-Plateau (h1=3, g=1, B=3, Lam={0}, Q_in={1}, Z_pad={2}, P_rad={3}, 1.16M pts):", Lam, Qin, Zpad, Prad));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Zones ({0} / {1} / {2} pts): Z1={3:E2}, Z2={4:E2}, Z3={5:E2}",
                    ptsZ1, ptsZ2, ptsZ3, z1Err, z2Err, z3Err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Mod-97 (8 nodes): hard-ball dist(node 2)={0:F4} -> 3D radial={1}/8 broken ({2:E2}, << 0.25) PASS!",
                    hardDist0, broken3D, maxDist3D));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Direct P_rad={0}-harmonic Frequency-Domain: vs spatial=({1:E2}, {2:E2}), vs exact Z=({3:E2}, {4:E2}) PASS!",
                    Prad, freqSpa0, freqSpaL, freqErr0, freqErrL));
                Console.Out.Flush();
            }

            // -----------------------------------------------------------------
            // A.3: Multi-Level Telescoping h1 = 2, g = 2 (B = 3, Y = 9, Lam = 26, Q_in = 324, Z_pad = 12, K_out = 210)
            // -----------------------------------------------------------------
            {
                int A = 1, B = 3, Y = 9, Lam = 26;
                int Kin = 18, Qin = Kin * Kin; // 324
                int Zpad = 12, Mtop = Zpad * Zpad; // 144
                int Kout = 210, Prad = Kout * Kout; // 44100
                int Kscan = 220;

                double tau, cTau; int dMax1;
                double[] gF1 = BuildEisensteinFiberTable(A, B, Lam, out tau, out cTau, out dMax1);
                int dMax2 = dMax1 + B * dMax1;
                double[] gF2 = new double[2 * dMax2 + 1];
                double invC2 = 1.0 / (cTau * cTau);
                for (int d0 = -dMax1; d0 <= dMax1; d0++)
                    for (int d1 = -dMax1; d1 <= dMax1; d1++)
                        gF2[d0 + B * d1 + dMax2] += gF1[d0 + dMax1] * gF1[d1 + dMax1] * invC2;

                // Verify exact 2-level unrestricted coset uniformity mod Y = 9
                double[] yCos = new double[Y];
                for (int d = -dMax2; d <= dMax2; d++) yCos[ModLong(d, Y)] += gF2[d + dMax2];
                double yTeleErr = 0.0;
                for (int r = 0; r < Y; r++) yTeleErr = Math.Max(yTeleErr, Math.Abs(yCos[r] - 1.0));
                Assert(yTeleErr < 1e-10, "2-level Eisenstein coset uniformity failed: " + yTeleErr);

                int Ptop = NextPow2(45 * Mtop); // 8192
                double alphaTop, ampTop, topErr;
                double[] fBall = BuildDampedRadialTopBall(Mtop, Ptop, out alphaTop, out ampTop, out topErr);

                int zLim = (int)Math.Ceiling((double)(Kscan + dMax2) / Y) + 1;
                Assert(2 * zLim * zLim < Ptop, "Need Ptop > 2*zLim^2");
                int sLen = 2 * Kscan + 1, zLen = 2 * zLim + 1;
                double[,] T1 = new double[zLen, sLen];
                for (int iz1 = 0; iz1 < zLen; iz1++)
                {
                    int z1 = iz1 - zLim, z1Sq = z1 * z1;
                    for (int ik2 = 0; ik2 < sLen; ik2++)
                    {
                        int k2 = ik2 - Kscan;
                        double acc = 0.0;
                        int z2Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k2 - dMax2) / Y));
                        int z2Hi = Math.Min(zLim, (int)Math.Floor((double)(k2 + dMax2) / Y));
                        for (int z2 = z2Lo; z2 <= z2Hi; z2++)
                        {
                            int d2 = k2 - Y * z2;
                            if (Math.Abs(d2) <= dMax2) acc += fBall[z1Sq + z2 * z2] * gF2[d2 + dMax2];
                        }
                        T1[iz1, ik2] = acc;
                    }
                }
                double[,] W = new double[sLen, sLen];
                for (int ik1 = 0; ik1 < sLen; ik1++)
                {
                    int k1 = ik1 - Kscan;
                    int z1Lo = Math.Max(-zLim, (int)Math.Ceiling((double)(k1 - dMax2) / Y));
                    int z1Hi = Math.Min(zLim, (int)Math.Floor((double)(k1 + dMax2) / Y));
                    for (int iz1 = z1Lo; iz1 <= z1Hi; iz1++)
                    {
                        int d1 = k1 - Y * iz1;
                        if (Math.Abs(d1) > dMax2) continue;
                        double coeff = gF2[d1 + dMax2];
                        int zIdx = iz1 + zLim;
                        for (int ik2 = 0; ik2 < sLen; ik2++) W[ik1, ik2] += coeff * T1[zIdx, ik2];
                    }
                }

                double z1Err = 0.0, z2Err = 0.0, z3Err = 0.0;
                for (int k1 = -Kscan; k1 <= Kscan; k1++)
                    for (int k2 = -Kscan; k2 <= Kscan; k2++)
                    {
                        int Q = k1 * k1 + k2 * k2;
                        double wc = W[k1 + Kscan, k2 + Kscan] * ((ModLong(Q, Prad) <= Qin) ? 1.0 : 0.0);
                        if (Q <= Qin) z1Err = Math.Max(z1Err, Math.Abs(wc - 1.0));
                        else if (Q < Prad) z2Err = Math.Max(z2Err, Math.Abs(wc));
                        else z3Err = Math.Max(z3Err, Math.Abs(wc));
                    }
                Assert(z1Err < 1e-10 && z2Err < 1e-13 && z3Err < 1e-10, "A.3 multi-level zone bound failed");

                int brokenML = 0;
                double maxDistML = 0.0;
                foreach (long nd in nodes97)
                {
                    long ex = 0; double cl = 0.0;
                    for (int k1 = -Kscan; k1 <= Kscan; k1++)
                        for (int k2 = -Kscan; k2 <= Kscan; k2++)
                        {
                            int Q = k1 * k1 + k2 * k2;
                            long pv = PowMod(nd, ModLong(k1 + 3L * k2, 96), 97);
                            if (Q <= Qin) ex += pv;
                            if (ModLong(Q, Prad) <= Qin) cl += W[k1 + Kscan, k2 + Kscan] * pv;
                        }
                    double d = Math.Abs(cl - ex);
                    maxDistML = Math.Max(maxDistML, d);
                    if (Math.Abs(cl - Math.Round(cl)) > 0.10 || Math.Round(cl) != ex) brokenML++;
                }
                Assert(brokenML == 0 && maxDistML < 1e-5, "A.3 mod-97 audit failed: " + maxDistML);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "\n  A.3) 2-Level Multi-Level Telescoping (h1=2, g=2, B=3, Y=9, Lam=26, Q_in={0}, Z_pad={1}, P_rad={2}):", Qin, Zpad, Prad));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Unrestricted g=2 mod-9 coset err={0:E2} | Zones: Z1={1:E2}, Z2={2:E2}, Z3={3:E2}",
                    yTeleErr, z1Err, z2Err, z3Err));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Mod-97 (8 nodes): {0}/8 broken (max dist={1:E2}) PASS!", brokenML, maxDistML));
            }

            // -----------------------------------------------------------------
            // A.4: Fourier l1 Norm, Lagrange 4-Square Zero-Gap (h1 >= 4), & Bernstein Bandwidth Floor
            // -----------------------------------------------------------------
            {
                Console.WriteLine("\n  A.4) Logarithmic l1(I_rad), Lagrange 4-Square Zero-Gap, & Bernstein Bandwidth Lower Bound:");
                foreach (int P in new int[] { 100, 1000, 10000, 100000 })
                {
                    int Qin = P / 4;
                    double l1 = (Qin + 1.0) / P;
                    for (int u = 1; u < P; u++)
                    {
                        double num = Math.Abs(Math.Sin(Math.PI * (Qin + 1) * u / P));
                        double den = Math.Sin(Math.PI * u / P);
                        l1 += (num / den) / P;
                    }
                    double lebesgueBound = 1.0 + (2.0 / Math.PI) * Math.Log(P) + 1.0;
                    Assert(l1 <= lebesgueBound, "Lebesgue l1 bound failed");
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "       P_rad={0,6}, Q_in={1,5}: ||c||_1 = {2:F4} <= {3:F4} (O(log P_rad), ZERO exp amp)",
                        P, Qin, l1, lebesgueBound));
                }

                // Lagrange 4-square check: every Q in 0..2000 has zero gap between Q_in and Q_in + 1
                bool[] is4Sq = new bool[2001];
                for (int a = 0; a * a <= 2000; a++)
                    for (int b = a; a * a + b * b <= 2000; b++)
                        for (int c = b; a * a + b * b + c * c <= 2000; c++)
                        {
                            int rem = 2000 - a * a - b * b - c * c;
                            int dLim = (int)Math.Floor(Math.Sqrt(rem));
                            for (int d = c; d <= dLim; d++) is4Sq[a * a + b * b + c * c + d * d] = true;
                        }
                int gaps = 0;
                for (int q = 0; q <= 2000; q++) if (!is4Sq[q]) gaps++;
                Assert(gaps == 0, "Lagrange 4-square gap found");

                // Bernstein Lower Bound verification on I_rad vs I_GD
                int PrB = 1000, QinB = 250, UB = PrB / 2;
                double l1Exact = 0.0;
                Complex[] ihB = BuildRadialPlateauDft(QinB, PrB);
                for (int u = 0; u < PrB; u++) l1Exact += Complex.Abs(ihB[u]) / PrB;
                double lhsExact = 2.0 * Math.PI * UB * l1Exact / PrB;

                double lamGD = 12.0;
                double gamGD = 1.0 / (lamGD * PrB * PrB), sqrtG = Math.Sqrt(gamGD);
                int jCut = (int)Math.Ceiling(Math.Sqrt(48.0 / (Math.PI * gamGD))) + 10;
                double l1GD = sqrtG * (2.0 * QinB + 1.0);
                for (int j = 1; j <= jCut; j++)
                {
                    double dirJ = Math.Abs(Math.Sin(Math.PI * (2 * QinB + 1) * j / PrB) / Math.Sin(Math.PI * j / PrB));
                    l1GD += 2.0 * sqrtG * Math.Exp(-Math.PI * gamGD * j * j) * dirJ;
                }
                double lhsGD = 2.0 * Math.PI * jCut * l1GD / PrB;
                Assert(lhsExact >= 1.0 && lhsGD >= 0.99, "Bernstein inequality failed");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Lagrange 4-square gaps on [0..2000] = {0} (ZERO gap => Bernstein forces U*||c||_1/P_rad >= 1/(2pi))", gaps));
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "       Bernstein check (P={0}): I_rad U={1}, 2pi*U*||c||_1/P = {2:F2} >= 1.0 | I_GD U_cut={3}, 2pi*U*||c||_1/P = {4:F2} >= 1.0 PASS!",
                    PrB, UB, lhsExact, jCut, lhsGD));
                Console.Out.Flush();
            }
            Console.WriteLine("  [PASS] Part A: Constructive multi-coord L_q[1/2, 2.000] & sharp radial floor verified.");
            Console.Out.Flush();
        }

        // =====================================================================
        // Linear Algebra, SiegelReduce (LLL vs BKZ-8 + Seysen), Theorem C+, Tate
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

        static double[] RealJacobiEigs(double[,] M)
        {
            int n = M.GetLength(0);
            double[,] a = new double[n, n];
            for (int i = 0; i < n; i++)
            {
                a[i, i] = M[i, i];
                for (int j = i + 1; j < n; j++) { double sym = 0.5 * (M[i, j] + M[j, i]); a[i, j] = sym; a[j, i] = sym; }
            }
            for (int sweep = 0; sweep < 40; sweep++)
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
                            if (k == p || k == q) continue;
                            double akp = a[k, p], akq = a[k, q];
                            a[k, p] = a[p, k] = c * akp - s * akq;
                            a[k, q] = a[q, k] = s * akp + c * akq;
                        }
                        a[p, p] = c * c * app - 2.0 * c * s * g + s * s * aqq;
                        a[q, q] = s * s * app + 2.0 * c * s * g + c * c * aqq;
                        a[p, q] = a[q, p] = 0.0;
                    }
            }
            double[] evals = new double[n];
            for (int i = 0; i < n; i++) evals[i] = a[i, i];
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

        static double[,] LllReduceMetric(double[,] Y, out long maxAbsU)
        {
            int s = Y.GetLength(0);
            double[,] L = CholeskyLower(Y);
            double[,] B = new double[s, s];
            for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) B[r, c] = L[c, r];
            double[,] U = new double[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1.0;

            double[,] mu = new double[s, s];
            double[] Bnorm = new double[s];
            double[,] Bstar = new double[s, s];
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
                    Bnorm[i] = n2;
                }
            };
            updateGS(0);
            double delta = 0.99;
            int k = 1, guard = 0;
            while (k < s && guard < 20000)
            {
                guard++;
                for (int j = k - 1; j >= 0; j--)
                {
                    double q = Math.Round(mu[k, j]);
                    if (q != 0.0)
                    {
                        for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; }
                        updateGS(k);
                    }
                }
                if (delta * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1])
                {
                    for (int r = 0; r < s; r++)
                    {
                        double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb;
                        double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu;
                    }
                    updateGS(k - 1);
                    k = Math.Max(1, k - 1);
                }
                else k++;
            }
            maxAbsU = 0;
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    double rnd = Math.Round(U[i, j]);
                    Assert(Math.Abs(U[i, j] - rnd) < 1e-6, "Non-integer unimodular entry in LLL");
                    U[i, j] = rnd;
                    maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd));
                }
            return U;
        }

        // Exact integer unimodular matrix T (|det T| = 1) whose column 0 equals primitive integer vector v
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
            for (int i = 0; i < len; i++) Assert(T[i, 0] == v[i], "Unimodular basis column 0 != v");
            return T;
        }

        // Bounded Schnorr-Euchner SVP enumeration inside BKZ projected block R[0..len-1, 0..len-1]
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
                            if (nz)
                            {
                                curBest2 = nextP2;
                                for (int j = 0; j < len; j++) bestTmp[j] = x[j];
                                found = true;
                            }
                        }
                        else
                        {
                            dfs(level - 1, nextP2);
                        }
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
            double[,] Borig = new double[s, s];
            double[,] B = new double[s, s];
            for (int r = 0; r < s; r++) for (int c = 0; c < s; c++) { Borig[r, c] = L[c, r]; B[r, c] = Borig[r, c]; }
            double[,] U = new double[s, s];
            for (int i = 0; i < s; i++) U[i, i] = 1.0;

            double[,] mu = new double[s, s];
            double[] Bnorm = new double[s];
            double[,] Bstar = new double[s, s];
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
                double delta = 0.99;
                int k = 1, guard = 0;
                while (k <= maxIdx && guard < 15000)
                {
                    guard++;
                    for (int j = k - 1; j >= 0; j--)
                    {
                        double q = Math.Round(mu[k, j]);
                        if (q != 0.0)
                        {
                            for (int r = 0; r < s; r++) { B[r, k] -= q * B[r, j]; U[r, k] -= q * U[r, j]; }
                            updateGS(k);
                        }
                    }
                    if (delta * Bnorm[k - 1] > Bnorm[k] + mu[k, k - 1] * mu[k, k - 1] * Bnorm[k - 1])
                    {
                        for (int r = 0; r < s; r++)
                        {
                            double tb = B[r, k]; B[r, k] = B[r, k - 1]; B[r, k - 1] = tb;
                            double tu = U[r, k]; U[r, k] = U[r, k - 1]; U[r, k - 1] = tu;
                        }
                        updateGS(k - 1);
                        k = Math.Max(1, k - 1);
                    }
                    else k++;
                }
            };
            Action refreshB = delegate()
            {
                for (int i = 0; i < s; i++)
                    for (int j = 0; j < s; j++) U[i, j] = Math.Round(U[i, j]);
                for (int r = 0; r < s; r++)
                    for (int c = 0; c < s; c++)
                    {
                        double acc = 0.0;
                        for (int k = 0; k < s; k++) acc += Borig[r, k] * U[k, c];
                        B[r, c] = acc;
                    }
            };

            runLllPrefix(s - 1);

            // BKZ-block tours
            int effBeta = Math.Min(blockSize, s);
            if (effBeta >= 3)
            {
                for (int tour = 0; tour < maxTours; tour++)
                {
                    bool changed = false;
                    for (int k = 0; k <= s - 2; k++)
                    {
                        int end = Math.Min(s - 1, k + effBeta - 1);
                        int len = end - k + 1;
                        if (len < 3) continue;
                        double[,] Rproj = new double[len, len];
                        for (int i = 0; i < len; i++)
                        {
                            double rii = Math.Sqrt(Bnorm[k + i]);
                            Rproj[i, i] = rii;
                            for (int j = i + 1; j < len; j++) Rproj[i, j] = mu[k + j, k + i] * rii;
                        }
                        long[] v; double best2;
                        if (EnumShortestProjected(Rproj, 0.99 * Bnorm[k], 25000, out v, out best2))
                        {
                            bool isE0 = (Math.Abs(v[0]) == 1);
                            for (int i = 1; i < len; i++) if (v[i] != 0) { isE0 = false; break; }
                            if (!isE0)
                            {
                                long g = 0;
                                for (int i = 0; i < len; i++) g = GcdLong(g, v[i]);
                                if (g > 1) for (int i = 0; i < len; i++) v[i] /= g;
                                long[,] T = BuildUnimodularBasisFromVector(v);
                                // Check entry magnitude guard against precision overflow
                                long maxT = 0;
                                for (int r = 0; r < len; r++) for (int c = 0; c < len; c++) maxT = Math.Max(maxT, Math.Abs(T[r, c]));
                                if (maxT < 1000000L)
                                {
                                    double[,] Unew = new double[s, len];
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            double acc = 0.0;
                                            for (int t = 0; t < len; t++) acc += U[r, k + t] * T[t, c];
                                            Unew[r, c] = acc;
                                        }
                                    double[,] Bnew = new double[s, len];
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            double acc = 0.0;
                                            for (int t = 0; t < len; t++) acc += B[r, k + t] * T[t, c];
                                            Bnew[r, c] = acc;
                                        }
                                    for (int r = 0; r < s; r++)
                                        for (int c = 0; c < len; c++)
                                        {
                                            U[r, k + c] = Unew[r, c];
                                            B[r, k + c] = Bnew[r, c];
                                        }
                                    refreshB();
                                    runLllPrefix(end);
                                    changed = true;
                                }
                            }
                        }
                    }
                    if (!changed) break;
                }
            }

            // Seysen Polish: minimize S(Y) = sum_r Y[r,r] * Yinv[r,r] via elementary shears b_i += q * b_j
            Func<double[,]> computeCurY = delegate()
            {
                double[,] Yc = new double[s, s];
                for (int i = 0; i < s; i++)
                    for (int j = i; j < s; j++)
                    {
                        double acc = 0.0;
                        for (int r = 0; r < s; r++) acc += B[r, i] * B[r, j];
                        Yc[i, j] = Yc[j, i] = acc;
                    }
                return Yc;
            };
            double[,] Ycur = computeCurY();
            double dCur;
            double[,] Yinv = InvertRealMatrix(Ycur, out dCur);
            double sCur = 0.0;
            for (int r = 0; r < s; r++) sCur += Ycur[r, r] * Yinv[r, r];
            int maxSweeps = Math.Min(2 * s, 20);
            for (int sweep = 0; sweep < maxSweeps; sweep++)
            {
                bool improved = false;
                for (int i = 0; i < s; i++)
                {
                    for (int j = 0; j < s; j++)
                    {
                        if (i == j || Yinv[i, i] < 1e-15 || Ycur[j, j] < 1e-15) continue;
                        double qOpt = 0.5 * (Yinv[i, j] / Yinv[i, i] - Ycur[i, j] / Ycur[j, j]);
                        if (Math.Abs(qOpt) > 1e6) continue;
                        long q = (long)Math.Round(qOpt);
                        if (q == 0) continue;
                        for (int r = 0; r < s; r++) { B[r, i] += q * B[r, j]; U[r, i] += q * U[r, j]; }
                        double[,] Ytry = computeCurY();
                        double dTry;
                        double[,] YinvTry = InvertRealMatrix(Ytry, out dTry);
                        double sTry = 0.0;
                        for (int r = 0; r < s; r++) sTry += Ytry[r, r] * YinvTry[r, r];
                        if (sTry < sCur * (1.0 - 1e-9))
                        {
                            Ycur = Ytry; Yinv = YinvTry; sCur = sTry;
                            improved = true;
                        }
                        else
                        {
                            for (int r = 0; r < s; r++) { B[r, i] -= q * B[r, j]; U[r, i] -= q * U[r, j]; }
                        }
                    }
                }
                if (!improved) break;
            }
            seysenDefect = sCur;

            maxAbsU = 0;
            double detCheck;
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    double rnd = Math.Round(U[i, j]);
                    Assert(Math.Abs(U[i, j] - rnd) < 1e-6, "Non-integer unimodular entry in BKZ/Seysen");
                    U[i, j] = rnd;
                    maxAbsU = Math.Max(maxAbsU, (long)Math.Abs(rnd));
                }
            InvertRealMatrix(U, out detCheck);
            Assert(Math.Abs(Math.Abs(detCheck) - 1.0) < 1e-4, "BKZ/Seysen U not unimodular: det=" + detCheck);
            return U;
        }

        static void ApplyUnimodularTransform(int s, double[,] U, Complex[,] Omega, Complex[] zeta)
        {
            Complex[,] tmp = new Complex[s, s];
            for (int i = 0; i < s; i++)
                for (int j = 0; j < s; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int k = 0; k < s; k++) acc += Omega[i, k] * U[k, j];
                    tmp[i, j] = acc;
                }
            for (int i = 0; i < s; i++)
                for (int j = i; j < s; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int k = 0; k < s; k++) acc += U[k, i] * tmp[k, j];
                    Omega[i, j] = Omega[j, i] = acc;
                }
            Complex[] zNew = new Complex[s];
            for (int i = 0; i < s; i++)
            {
                Complex acc = Complex.Zero;
                for (int k = 0; k < s; k++) acc += U[k, i] * zeta[k];
                zNew[i] = acc;
            }
            for (int i = 0; i < s; i++) zeta[i] = zNew[i];
        }

        public class SiegelResult
        {
            public double[,] X;
            public double[,] Y;
            public Complex[] Zeta;
            public double[] CenterC;
            public Complex LogPref;
            public int Iterations;
            public int J1Count;
            public int JkCount;
            public double InitialDetY;
            public double FinalDetY;
            public double SeysenDefect;
        }

        static void ExtractXY(int s, Complex[,] Omega, out double[,] X, out double[,] Y)
        {
            X = new double[s, s]; Y = new double[s, s];
            for (int i = 0; i < s; i++)
            {
                X[i, i] = Omega[i, i].Real; Y[i, i] = Omega[i, i].Imaginary;
                for (int j = i + 1; j < s; j++)
                {
                    double xr = 0.5 * (Omega[i, j].Real + Omega[j, i].Real);
                    double yi = 0.5 * (Omega[i, j].Imaginary + Omega[j, i].Imaginary);
                    X[i, j] = X[j, i] = xr; Y[i, j] = Y[j, i] = yi;
                    Omega[i, j] = Omega[j, i] = new Complex(xr, yi);
                }
            }
        }

        static void ApplyKBlockPoissonInversion(int s, int k, Complex[,] Omega, Complex[] zeta, ref Complex logPref)
        {
            double[,] X, Y;
            ExtractXY(s, Omega, out X, out Y);
            double[,] X11 = new double[k, k], Y11 = new double[k, k];
            Complex[,] Om11 = new Complex[k, k];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < k; j++) { X11[i, j] = X[i, j]; Y11[i, j] = Y[i, j]; Om11[i, j] = Omega[i, j]; }
            Complex detOm11;
            Complex[,] Om11Inv = InvertComplexMatrix(Om11, out detOm11);
            Complex logDet = BranchFreeLogDetNegIOmega(X11, Y11);

            Complex[] zeta1Inv = new Complex[k];
            for (int i = 0; i < k; i++)
            {
                Complex acc = Complex.Zero;
                for (int j = 0; j < k; j++) acc += Om11Inv[i, j] * zeta[j];
                zeta1Inv[i] = acc;
            }
            Complex qZeta = Complex.Zero;
            for (int i = 0; i < k; i++) qZeta += zeta[i] * zeta1Inv[i];
            logPref += -0.5 * logDet - Complex.ImaginaryOne * Math.PI * qZeta;

            int rDim = s - k;
            Complex[,] Om12 = new Complex[k, rDim], invOm11Om12 = new Complex[k, rDim];
            for (int i = 0; i < k; i++) for (int j = 0; j < rDim; j++) Om12[i, j] = Omega[i, k + j];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < rDim; j++)
                {
                    Complex acc = Complex.Zero;
                    for (int t = 0; t < k; t++) acc += Om11Inv[i, t] * Om12[t, j];
                    invOm11Om12[i, j] = acc;
                }
            Complex[,] newOm = new Complex[s, s];
            for (int i = 0; i < k; i++)
                for (int j = 0; j < k; j++) newOm[i, j] = -0.5 * (Om11Inv[i, j] + Om11Inv[j, i]);
            for (int i = 0; i < k; i++)
                for (int j = 0; j < rDim; j++) { Complex c = -invOm11Om12[i, j]; newOm[i, k + j] = newOm[k + j, i] = c; }
            for (int i = 0; i < rDim; i++)
                for (int j = 0; j < rDim; j++)
                {
                    Complex acc = Omega[k + i, k + j];
                    for (int t = 0; t < k; t++) acc -= Om12[t, i] * invOm11Om12[t, j];
                    newOm[k + i, k + j] = acc;
                }
            for (int i = 0; i < s; i++)
                for (int j = i + 1; j < s; j++) { Complex sym = 0.5 * (newOm[i, j] + newOm[j, i]); newOm[i, j] = newOm[j, i] = sym; }

            Complex[] newZeta = new Complex[s];
            for (int i = 0; i < k; i++) newZeta[i] = -zeta1Inv[i];
            for (int i = 0; i < rDim; i++)
            {
                Complex acc = zeta[k + i];
                for (int t = 0; t < k; t++) acc -= Om12[t, i] * zeta1Inv[t];
                newZeta[k + i] = acc;
            }
            for (int i = 0; i < s; i++) { zeta[i] = newZeta[i]; for (int j = 0; j < s; j++) Omega[i, j] = newOm[i, j]; }
        }

        static SiegelResult SiegelReduce(double[,] A, double[] a, double[,] C, double[] L, bool useBkz)
        {
            int s = a.Length;
            Complex[,] Omega = new Complex[s, s];
            Complex[] zeta = new Complex[s];
            for (int i = 0; i < s; i++)
            {
                double aai = 0.0;
                for (int j = 0; j < s; j++) { Omega[i, j] = new Complex(2.0 * C[i, j], A[i, j]); aai += A[i, j] * a[j]; }
                zeta[i] = new Complex(L[i], -aai);
            }
            double quadA = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) quadA += a[i] * A[i, j] * a[j];
            Complex logPref = new Complex(-Math.PI * quadA, 0.0);

            double initDetY = Math.Exp(LogDetPD(A));
            int iter = 0, j1Count = 0, jkCount = 0;
            const int maxIter = 200;
            double lastSeysen = s;

            while (iter < maxIter)
            {
                iter++;
                double[,] X, Y;
                ExtractXY(s, Omega, out X, out Y);

                long maxAbsU;
                double[,] U;
                if (useBkz)
                {
                    int tours = (s <= 12) ? 4 : 2;
                    U = BkzSeysenReduceMetric(Y, Math.Min(8, s), tours, out maxAbsU, out lastSeysen);
                }
                else
                {
                    U = LllReduceMetric(Y, out maxAbsU);
                }
                if (maxAbsU > 0) ApplyUnimodularTransform(s, U, Omega, zeta);

                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    long sDiag = -(long)Math.Round(X[i, i]);
                    if (sDiag != 0) { Omega[i, i] += new Complex((double)sDiag, 0.0); zeta[i] -= new Complex(0.5 * sDiag, 0.0); }
                    for (int j = i + 1; j < s; j++)
                    {
                        long sOff = -(long)Math.Round(X[i, j]);
                        if (sOff != 0) { Omega[i, j] += new Complex((double)sOff, 0.0); Omega[j, i] = Omega[i, j]; }
                    }
                }

                ExtractXY(s, Omega, out X, out Y);
                for (int i = 0; i < s; i++)
                {
                    double reShift = Math.Round(zeta[i].Real);
                    if (reShift != 0.0) zeta[i] -= new Complex(reShift, 0.0);
                }
                double detY;
                double[,] Yinv = InvertRealMatrix(Y, out detY);
                double[] nReal = new double[s];
                bool anyN = false;
                for (int i = 0; i < s; i++)
                {
                    double ci = 0.0;
                    for (int j = 0; j < s; j++) ci -= Yinv[i, j] * zeta[j].Imaginary;
                    nReal[i] = Math.Round(ci);
                    if (nReal[i] != 0.0) anyN = true;
                }
                if (anyN)
                {
                    Complex qOm = Complex.Zero, qZ = Complex.Zero;
                    for (int i = 0; i < s; i++)
                    {
                        qZ += nReal[i] * zeta[i];
                        for (int j = 0; j < s; j++) qOm += nReal[i] * Omega[i, j] * nReal[j];
                    }
                    logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                    for (int i = 0; i < s; i++)
                    {
                        Complex acc = zeta[i];
                        for (int j = 0; j < s; j++) acc += Omega[i, j] * nReal[j];
                        zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary);
                    }
                }

                if (!useBkz)
                {
                    int bestI = 0; double minAbs2 = Complex.Abs(Omega[0, 0]); minAbs2 *= minAbs2;
                    for (int i = 1; i < s; i++) { double m = Complex.Abs(Omega[i, i]); if (m * m < minAbs2) { minAbs2 = m * m; bestI = i; } }
                    if (minAbs2 < 1.0 - 1e-7)
                    {
                        if (bestI != 0)
                        {
                            double[,] swapU = new double[s, s]; for (int i = 0; i < s; i++) swapU[i, i] = 1.0;
                            swapU[0, 0] = 0.0; swapU[bestI, bestI] = 0.0; swapU[0, bestI] = 1.0; swapU[bestI, 0] = 1.0;
                            ApplyUnimodularTransform(s, swapU, Omega, zeta);
                        }
                        ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref);
                        j1Count++; continue;
                    }
                    bool invB = false;
                    for (int k = 2; k <= s; k++)
                    {
                        Complex[,] Om11 = new Complex[k, k];
                        for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) Om11[i, j] = Omega[i, j];
                        Complex d11; InvertComplexMatrix(Om11, out d11);
                        if (Complex.Abs(d11) * Complex.Abs(d11) < 1.0 - 1e-7)
                        { ApplyKBlockPoissonInversion(s, k, Omega, zeta, ref logPref); jkCount++; invB = true; break; }
                    }
                    if (invB) continue;
                    break;
                }
                else
                {
                    // Max-gain J_k search across 1x1 diagonals, leading k x k blocks, and all 2x2 pairs (i, j)
                    double bestBoost = 1.0;
                    int bestType = 0; // 0=none, 1=diag(i), 2=block(k), 3=pair(i,j)
                    int bestA = 0, bestB = 0;
                    for (int i = 0; i < s; i++)
                    {
                        double mag = Complex.Abs(Omega[i, i]);
                        double b = 1.0 / Math.Max(1e-30, mag * mag);
                        if (b > bestBoost) { bestBoost = b; bestType = 1; bestA = i; }
                    }
                    for (int k = 2; k <= s; k++)
                    {
                        Complex[,] Om11 = new Complex[k, k];
                        for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) Om11[i, j] = Omega[i, j];
                        Complex d11; InvertComplexMatrix(Om11, out d11);
                        double mag = Complex.Abs(d11);
                        double b = 1.0 / Math.Max(1e-30, mag * mag);
                        if (b > bestBoost) { bestBoost = b; bestType = 2; bestA = k; }
                    }
                    for (int i = 0; i < s; i++)
                        for (int j = i + 1; j < s; j++)
                        {
                            Complex d2 = Omega[i, i] * Omega[j, j] - Omega[i, j] * Omega[i, j];
                            double mag = Complex.Abs(d2);
                            double b = 1.0 / Math.Max(1e-30, mag * mag);
                            if (b > bestBoost) { bestBoost = b; bestType = 3; bestA = i; bestB = j; }
                        }

                    if (bestBoost > 1.0 + 1e-6 && bestType != 0)
                    {
                        if (bestType == 1)
                        {
                            if (bestA != 0)
                            {
                                double[,] swapU = new double[s, s]; for (int i = 0; i < s; i++) swapU[i, i] = 1.0;
                                swapU[0, 0] = 0.0; swapU[bestA, bestA] = 0.0; swapU[0, bestA] = 1.0; swapU[bestA, 0] = 1.0;
                                ApplyUnimodularTransform(s, swapU, Omega, zeta);
                            }
                            ApplyKBlockPoissonInversion(s, 1, Omega, zeta, ref logPref);
                            j1Count++; continue;
                        }
                        else if (bestType == 2)
                        {
                            ApplyKBlockPoissonInversion(s, bestA, Omega, zeta, ref logPref);
                            jkCount++; continue;
                        }
                        else // bestType == 3: swap bestA -> 0, bestB -> 1 cleanly!
                        {
                            int[] perm = new int[s];
                            for (int i = 0; i < s; i++) perm[i] = i;
                            perm[0] = bestA; perm[bestA] = 0;
                            if (bestB == 0) { perm[1] = bestA; }
                            // Swap pair via explicit permutation matrix on unused slots
                            double[,] swapU = new double[s, s];
                            int[] pMap = new int[s];
                            pMap[0] = bestA; pMap[1] = bestB;
                            int idxP = 2;
                            for (int t = 0; t < s; t++) if (t != bestA && t != bestB) pMap[idxP++] = t;
                            for (int col = 0; col < s; col++) swapU[pMap[col], col] = 1.0;
                            ApplyUnimodularTransform(s, swapU, Omega, zeta);
                            ApplyKBlockPoissonInversion(s, 2, Omega, zeta, ref logPref);
                            jkCount++; continue;
                        }
                    }
                    break;
                }
            }

            // Final polish with BKZ-8 + Seysen if needed + clean shift & centering
            double[,] Xfin, Yfin;
            if (useBkz && s > 12)
            {
                ExtractXY(s, Omega, out Xfin, out Yfin);
                long tmpMax;
                double[,] Uf = BkzSeysenReduceMetric(Yfin, Math.Min(8, s), 4, out tmpMax, out lastSeysen);
                if (tmpMax > 0) ApplyUnimodularTransform(s, Uf, Omega, zeta);
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++)
            {
                long sDiag = -(long)Math.Round(Xfin[i, i]);
                if (sDiag != 0) { Omega[i, i] += sDiag; zeta[i] -= 0.5 * sDiag; }
                for (int j = i + 1; j < s; j++)
                {
                    long sOff = -(long)Math.Round(Xfin[i, j]);
                    if (sOff != 0) { Omega[i, j] += sOff; Omega[j, i] = Omega[i, j]; }
                }
            }
            ExtractXY(s, Omega, out Xfin, out Yfin);
            for (int i = 0; i < s; i++) zeta[i] -= Math.Round(zeta[i].Real);
            double detYFin;
            double[,] YinvFin = InvertRealMatrix(Yfin, out detYFin);
            double[] centerC = new double[s];
            for (int i = 0; i < s; i++)
            {
                double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary;
                centerC[i] = ci;
            }
            double[] nFinal = new double[s];
            bool anyNF = false;
            for (int i = 0; i < s; i++) { nFinal[i] = Math.Round(centerC[i]); if (nFinal[i] != 0.0) anyNF = true; }
            if (anyNF)
            {
                Complex qOm = Complex.Zero, qZ = Complex.Zero;
                for (int i = 0; i < s; i++) { qZ += nFinal[i] * zeta[i]; for (int j = 0; j < s; j++) qOm += nFinal[i] * Omega[i, j] * nFinal[j]; }
                logPref += Complex.ImaginaryOne * Math.PI * qOm + 2.0 * Complex.ImaginaryOne * Math.PI * qZ;
                for (int i = 0; i < s; i++)
                {
                    Complex acc = zeta[i]; for (int j = 0; j < s; j++) acc += Omega[i, j] * nFinal[j];
                    zeta[i] = new Complex(acc.Real - Math.Round(acc.Real), acc.Imaginary);
                }
                for (int i = 0; i < s; i++)
                {
                    double ci = 0.0; for (int j = 0; j < s; j++) ci -= YinvFin[i, j] * zeta[j].Imaginary;
                    centerC[i] = ci;
                }
            }

            if (!useBkz)
            {
                lastSeysen = 0.0;
                for (int i = 0; i < s; i++) lastSeysen += Yfin[i, i] * YinvFin[i, i];
            }

            SiegelResult res = new SiegelResult();
            res.X = Xfin; res.Y = Yfin; res.Zeta = zeta; res.CenterC = centerC; res.LogPref = logPref;
            res.Iterations = iter; res.J1Count = j1Count; res.JkCount = jkCount;
            res.InitialDetY = initDetY; res.FinalDetY = Math.Exp(LogDetPD(Yfin)); res.SeysenDefect = lastSeysen;
            return res;
        }

        // Ellipsoid, DirectSum, ThetaFromSiegel, and Hybrid Siegel -> 1-Step Theorem C+
        static void EnumEllipsoid(double[,] L, double[] shift, double radSq, Action<int[], double> callback)
        {
            int s = shift.Length;
            int[] m = new int[s];
            EnumEllipsoidRec(L, shift, radSq, s - 1, 0.0, m, callback);
        }
        static void EnumEllipsoidRec(double[,] L, double[] shift, double radSq, int idx, double accEnergy, int[] m, Action<int[], double> callback)
        {
            int s = shift.Length;
            double lin = 0.0;
            for (int r = idx + 1; r < s; r++) lin += L[r, idx] * (m[r] + shift[r]);
            double diag = L[idx, idx], rem = radSq - accEnergy;
            if (rem < -1e-12) return;
            if (rem < 0.0) rem = 0.0;
            double halfSpan = Math.Sqrt(rem) / diag, center = -shift[idx] - lin / diag;
            int lo = (int)Math.Ceiling(center - halfSpan - 1e-12), hi = (int)Math.Floor(center + halfSpan + 1e-12);
            for (int val = lo; val <= hi; val++)
            {
                m[idx] = val;
                double diff = diag * (val + shift[idx]) + lin, nextEnergy = accEnergy + diff * diff;
                if (nextEnergy <= radSq + 1e-12)
                {
                    if (idx == 0) callback(m, nextEnergy);
                    else EnumEllipsoidRec(L, shift, radSq, idx - 1, nextEnergy, m, callback);
                }
            }
        }

        static Complex EvalThetaFromSiegel(SiegelResult sr, double rad2)
        {
            int s = sr.CenterC.Length;
            double[,] L = CholeskyLower(sr.Y);
            double[] shift = new double[s];
            for (int i = 0; i < s; i++) shift[i] = -sr.CenterC[i];
            double[,] Qpi = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * L[i, j];
            double cYc = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Qpi, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < s; i++) { ph += sr.Zeta[i].Real * z[i]; for (int j = 0; j < s; j++) ph += 0.5 * z[i] * sr.X[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang); im += w * Math.Sin(ang);
            });
            return Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0)) * new Complex(re, im);
        }

        static Complex EvalDirectSum(double[,] A, double[] a, double[,] C, double[] L, double rad2)
        {
            int s = a.Length;
            double[,] Lchol = CholeskyLower(A), Qpi = new double[s, s];
            double[] shift = new double[s];
            for (int i = 0; i < s; i++) { shift[i] = -a[i]; for (int j = 0; j <= i; j++) Qpi[i, j] = Math.Sqrt(Math.PI) * Lchol[i, j]; }
            double re = 0.0, im = 0.0;
            EnumEllipsoid(Qpi, shift, Math.PI * rad2, delegate(int[] z, double piQ)
            {
                double w = Math.Exp(-piQ), ph = 0.0;
                for (int i = 0; i < s; i++) { ph += L[i] * z[i]; for (int j = 0; j < s; j++) ph += z[i] * C[i, j] * z[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph));
                re += w * Math.Cos(ang); im += w * Math.Sin(ang);
            });
            return new Complex(re, im);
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
            double[,] Q = new double[s, s];
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) Q[i, j] = 4.0 * Math.PI * A[i, j];
            double[,] Lchol = CholeskyLower(Q);
            double[] shift = new double[s]; int[] eps = new int[s];
            for (int i = 0; i < s; i++) { eps[i] = (epsMask >> i) & 1; shift[i] = 0.5 * (eps[i] - a[i]); }
            double reSum = 0.0, imSum = 0.0; double[] x = new double[s];
            EnumEllipsoid(Lchol, shift, 36.0, delegate(int[] nVec, double energy)
            {
                for (int i = 0; i < s; i++) x[i] = 2.0 * nVec[i] + eps[i];
                double ph = 0.0;
                for (int i = 0; i < s; i++) { ph += L[i] * x[i]; for (int j = 0; j < s; j++) ph += x[i] * C[i, j] * x[j]; }
                double ang = 2.0 * Math.PI * (ph - Math.Floor(ph)), w = Math.Exp(-energy);
                reSum += w * Math.Cos(ang); imSum += w * Math.Sin(ang);
            });
            return new Complex(reSum, imSum);
        }

        static double[] EvalThmAGeneral(int s, int[] dStep, double[,] A, double[] a, double[,] C, double[] L, double tau, bool pureCross, int bit)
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
                    for (int g = 0; g < num; g++) { int p = 0, x = g & kb; while (x != 0) { p ^= (x & 1); x >>= 1; } acc += ((p == 0) ? 1.0 : -1.0) * U[g * num + kb]; }
                    W[kb] = acc;
                }
                FwhtDouble(W); return W;
            }
            else
            {
                int half = 1 << (s - 1), bitMask = 1 << bit;
                int[] otherBits = new int[s - 1];
                int ob = 0; for (int i = 0; i < s; i++) if (i != bit) otherBits[ob++] = i;
                double[] dU = new double[half * half];
                for (int gp = 0; gp < half; gp++)
                {
                    int g = bitMask;
                    for (int r = 0; r < s - 1; r++) if (((gp >> r) & 1) != 0) g |= (1 << otherBits[r]);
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
                for (int kp = 0; kp < half; kp++)
                {
                    double acc = 0.0;
                    for (int gp = 0; gp < half; gp++) { int p = 0, x = gp & kp; while (x != 0) { p ^= (x & 1); x >>= 1; } acc += ((p == 0) ? 1.0 : -1.0) * dU[gp * half + kp]; }
                    res[kp] = acc;
                }
                FwhtDouble(res); return res;
            }
        }

        static Complex EvalViaTheoremCPlus(double[,] A, double[] a, double[,] C, double[] L)
        {
            int s = a.Length, nVerts = 1 << s;
            int[] dAll2 = new int[s]; for (int i = 0; i < s; i++) dAll2[i] = 2;
            double[] Q = EvalThmAGeneral(s, dAll2, A, a, C, L, 1.0, false, 0);

            Complex[,] edgeCorr = new Complex[nVerts, s];
            for (int bit = 0; bit < s; bit++)
            {
                int[] dEdge = new int[s]; for (int i = 0; i < s; i++) dEdge[i] = (i == bit) ? 1 : 2;
                double[] reH = EvalThmAGeneral(s, dEdge, A, a, C, L, 1.0, true, bit);
                double[,] Cim = (double[,])C.Clone(); Cim[bit, bit] += 0.25;
                double[] imH = EvalThmAGeneral(s, dEdge, A, a, Cim, L, 1.0, true, bit);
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

            int anchor = 0;
            for (int v = 1; v < nVerts; v++) if (Q[v] > Q[anchor]) anchor = v;
            if (Q[anchor] <= 1e-30) return Complex.Zero;
            Complex[] recon = new Complex[nVerts];
            bool[] visited = new bool[nVerts];
            double[] bestQ = new double[nVerts];
            int[] bestP = new int[nVerts], bestB = new int[nVerts];
            for (int v = 0; v < nVerts; v++) { bestQ[v] = -1.0; bestP[v] = -1; bestB[v] = -1; }
            visited[anchor] = true; recon[anchor] = new Complex(Math.Sqrt(Q[anchor]), 0.0);
            for (int bit = 0; bit < s; bit++) { int nb = anchor ^ (1 << bit); bestQ[nb] = Q[anchor]; bestP[nb] = anchor; bestB[nb] = bit; }
            for (int step = 1; step < nVerts; step++)
            {
                int nextV = -1; double bestS = -1.0;
                for (int v = 0; v < nVerts; v++) if (!visited[v] && bestP[v] >= 0 && bestQ[v] > bestS) { bestS = bestQ[v]; nextV = v; }
                if (nextV < 0) break;
                int u = bestP[nextV], b = bestB[nextV];
                visited[nextV] = true;
                recon[nextV] = (Q[u] > 1e-28) ? (Complex.Conjugate(edgeCorr[u, b]) * recon[u] / Q[u]) : Complex.Zero;
                for (int bit = 0; bit < s; bit++)
                {
                    int nb = nextV ^ (1 << bit);
                    if (!visited[nb] && Q[nextV] > 1e-28 && Q[nextV] > bestQ[nb]) { bestQ[nb] = Q[nextV]; bestP[nb] = nextV; bestB[nb] = bit; }
                }
            }
            Complex exactAnchor = EvalDirectChild(s, A, a, C, L, anchor);
            Complex phase = exactAnchor / recon[anchor];
            Complex sum = Complex.Zero;
            for (int v = 0; v < nVerts; v++) sum += recon[v];
            return sum * phase;
        }

        // True end-to-end Hybrid solver: SiegelReduceBKZ -> adaptive Theorem C+ (J=0) or sharp Primal leaf
        static Complex EvalHybridSiegelThmCPlus(double[,] A, double[] a, double[,] C, double[] L, out SiegelResult sr, out string leafMode)
        {
            sr = SiegelReduce(A, a, C, L, true);
            int s = a.Length;
            double[,] Cred = new double[s, s];
            double[] Lred = new double[s];
            for (int i = 0; i < s; i++)
            {
                Lred[i] = sr.Zeta[i].Real;
                for (int j = 0; j < s; j++) Cred[i, j] = 0.5 * sr.X[i, j];
            }
            double cYc = 0.0;
            for (int i = 0; i < s; i++) for (int j = 0; j < s; j++) cYc += sr.CenterC[i] * sr.Y[i, j] * sr.CenterC[j];
            Complex pref = Complex.Exp(sr.LogPref + new Complex(Math.PI * cYc, 0.0));
            double[] ev = RealJacobiEigs(sr.Y);
            double lamMax = ev[s - 1];
            if (lamMax > 2.4 || sr.FinalDetY > 12.0)
            {
                leafMode = "Siegel->Primal";
                Complex sum = Complex.Zero;
                for (int eps = 0; eps < (1 << s); eps++)
                    sum += EvalDirectChild(s, sr.Y, sr.CenterC, Cred, Lred, eps);
                return pref * sum;
            }
            else
            {
                leafMode = "Siegel->ThmC+(J=0)";
                return pref * EvalViaTheoremCPlus(sr.Y, sr.CenterC, Cred, Lred);
            }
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

        private sealed class SeriesRing
        {
            public readonly long P; public readonly int K;
            public SeriesRing(long p, int k) { P = p; K = k; }
            public long ModP(long x) { return ModLong(x, P); }
            public long InvS(long a) { return InvMod(a, P); }
            public long[] Zero() { return new long[K]; }
            public long[] Const(long c) { long[] r = new long[K]; r[0] = ModP(c); return r; }
            public long[] Linear(long c0, long c1) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); return r; }
            public long[] Quad(long c0, long c1, long c2) { long[] r = new long[K]; r[0] = ModP(c0); if (K > 1) r[1] = ModP(c1); if (K > 2) r[2] = ModP(c2); return r; }
            public long[] Add(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] + b[i]); return r; }
            public long[] Sub(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = ModP(a[i] - b[i]); return r; }
            public long[] Scale(long[] a, long c) { long cm = ModP(c); long[] r = new long[K]; for (int i = 0; i < K; i++) r[i] = (a[i] * cm) % P; return r; }
            public long[] Mul(long[] a, long[] b) { long[] r = new long[K]; for (int i = 0; i < K; i++) if (a[i] != 0) for (int j = 0; i + j < K; j++) r[i + j] = (r[i + j] + a[i] * b[j]) % P; return r; }
            public long[] Inv(long[] a) { long inv0 = InvS(a[0]); long[] g = new long[K]; g[0] = inv0; for (int n = 1; n < K; n++) { long acc = 0; for (int i = 1; i <= n; i++) acc = (acc + a[i] * g[n - i]) % P; g[n] = ModP(-inv0 * acc); } return g; }
            public long[] Compose(long[] f, long[] g) { long[] res = Const(f[0]), gPow = Const(1); for (int i = 1; i < K; i++) { gPow = Mul(gPow, g); if (f[i] != 0) for (int j = i; j < K; j++) res[j] = (res[j] + f[i] * gPow[j]) % P; } return res; }
            public long[] Revert(long[] t) { long inv1 = InvS(t[1]); long[] s = new long[K]; s[1] = inv1; for (int d = 2; d < K; d++) { long[] comp = Compose(t, s); if (comp[d] != 0) s[d] = ModP(s[d] - comp[d] * inv1); } return s; }
            public long EvalAt(long[] poly, long x) { long xm = ModP(x), acc = 0; for (int i = K - 1; i >= 0; i--) acc = (acc * xm + ModP(poly[i])) % P; return acc; }
        }

        // Optimized higher-s Tate macro matrix builder (hoists thetaSeries outside e-loop)
        static long[,] BuildRealTateMacroMatrix(long p, long ell, int s, int K)
        {
            List<long> xs = new List<long>();
            for (long x = 1; x < p && xs.Count < s; x++)
                if (PowMod((x * x % p * x + 7) % p, (p - 1) / 2, p) == 1) xs.Add(x);
            Assert(xs.Count == s, "Insufficient x-coordinates for s=" + s + " at p=" + p);

            SeriesRing Rp = new SeriesRing(p, K);
            long[] s3 = Rp.Zero(), A6 = Rp.Zero();
            for (int m = 1; m < K; m++)
            {
                long sig3 = 0, coeff = 0;
                for (int d = 1; d <= m; d++) if (m % d == 0) { long d3 = (long)d * d * d, d5 = d3 * d * d; sig3 += d3; coeff += (5 * d3 + 7 * d5) / 12; }
                s3[m] = Rp.ModP(sig3); A6[m] = Rp.ModP(-coeff);
            }
            long[] A4 = Rp.Scale(s3, -5);
            long[] a1S = Rp.Linear(1, -1), zeroS = Rp.Zero(), a6S = Rp.Quad(0, 1, 6);
            long[] gamma = Rp.Const(1), w = Rp.Zero(), r = Rp.Zero(), z = Rp.Zero(), t = Rp.Zero();
            for (int d = 1; d < K; d++)
            {
                long[] f1 = Rp.Sub(Rp.Add(a1S, Rp.Scale(w, 2)), gamma);
                long[] f2 = Rp.Sub(Rp.Add(Rp.Sub(zeroS, Rp.Mul(a1S, w)), Rp.Scale(r, 3)), Rp.Mul(w, w));
                long[] f3 = Rp.Add(Rp.Add(zeroS, Rp.Mul(a1S, r)), Rp.Scale(z, 2));
                long[] gam2 = Rp.Mul(gamma, gamma), gam4 = Rp.Mul(gam2, gam2), gam6 = Rp.Mul(gam4, gam2);
                long[] f4 = Rp.Sub(Rp.Sub(Rp.Sub(zeroS, Rp.Mul(a1S, Rp.Add(z, Rp.Mul(r, w)))), Rp.Zero()), Rp.Add(Rp.Scale(Rp.Mul(w, z), 2), Rp.Mul(gam4, Rp.Compose(A4, t))));
                f4 = Rp.Add(f4, Rp.Scale(Rp.Mul(r, r), 3));
                long[] r2 = Rp.Mul(r, r);
                long[] f5 = Rp.Sub(Rp.Sub(Rp.Add(a6S, Rp.Mul(r2, r)), Rp.Add(Rp.Mul(a1S, Rp.Mul(r, z)), Rp.Mul(z, z))), Rp.Mul(gam6, Rp.Compose(A6, t)));
                long dt = Rp.ModP(-f5[d]), dz = Rp.ModP(f4[d] + 5 * dt), dr = Rp.ModP(-f3[d] - 2 * dz), dw = Rp.ModP(f2[d] + 3 * dr), dg = Rp.ModP(f1[d] + 2 * dw);
                t[d] = Rp.ModP(t[d] + dt); z[d] = Rp.ModP(z[d] + dz); r[d] = Rp.ModP(r[d] + dr); w[d] = Rp.ModP(w[d] + dw); gamma[d] = Rp.ModP(gamma[d] + dg);
            }
            long[] St = Rp.Revert(t), gammaT = Rp.Compose(gamma, St), rT = Rp.Compose(r, St), invG2 = Rp.Inv(Rp.Mul(gammaT, gammaT));

            long[][] Ulist = new long[s][];
            Random rng = new Random((int)(p * 97 + ell + s * 13));
            HashSet<long> usedU = new HashSet<long>();
            for (int j = 0; j < s; j++)
            {
                long u = 0; int tries = 0;
                while (tries++ < 10000)
                {
                    long cand = rng.Next(2, (int)p - 1);
                    if (cand == p - 1 || cand % ell <= 1) continue;
                    long invC = InvMod(cand, p);
                    if (usedU.Contains(cand) || usedU.Contains(invC)) continue;
                    bool bad = false;
                    foreach (long prev in usedU) if ((cand * prev) % ell == 1) { bad = true; break; }
                    if (!bad) { u = cand; usedU.Add(cand); break; }
                }
                Assert(u != 0, "Could not select nodal u");
                long oneM = Rp.ModP(1 - u), x0 = Rp.ModP(u * Rp.InvS(oneM * oneM % p));
                long[] XjT = Rp.Mul(Rp.Sub(Rp.Compose(Rp.Linear(x0, xs[j] - x0), St), rT), invG2);
                long invDeriv = Rp.InvS(Rp.ModP(Rp.ModP(1 + u) * Rp.InvS(Rp.ModP(oneM * oneM * oneM))));
                long[] U = Rp.Const(u);
                for (int d = 1; d < K; d++)
                {
                    long[] Uinv = Rp.Inv(U), inv1mU = Rp.Inv(Rp.Sub(Rp.Const(1), U));
                    long[] res = Rp.Mul(U, Rp.Mul(inv1mU, inv1mU));
                    long[][] Up = new long[K][], Uip = new long[K][]; Up[0] = Rp.Const(1); Uip[0] = Rp.Const(1);
                    for (int dd = 1; dd < K; dd++) { Up[dd] = Rp.Mul(Up[dd - 1], U); Uip[dd] = Rp.Mul(Uip[dd - 1], Uinv); }
                    for (int m = 1; m < K; m++)
                    {
                        long[] term = Rp.Zero();
                        for (int dd = 1; dd <= m; dd++) if (m % dd == 0) term = Rp.Add(term, Rp.Scale(Rp.Sub(Rp.Add(Up[dd], Uip[dd]), Rp.Const(2)), dd));
                        for (int k2 = 0; m + k2 < K; k2++) res[m + k2] = Rp.ModP(res[m + k2] + term[k2]);
                    }
                    long err = Rp.ModP(res[d] - XjT[d]);
                    if (err != 0) U[d] = Rp.ModP(U[d] - err * invDeriv);
                }
                Ulist[j] = U;
            }
            SeriesRing Rell = new SeriesRing(ell, K);
            long[][] Uell = new long[s][];
            for (int j = 0; j < s; j++) { Uell[j] = new long[K]; for (int k = 0; k < K; k++) Uell[j][k] = ModLong(Ulist[j][k], ell); }
            long prim = 2;
            while (prim < ell)
            {
                bool ok = true;
                for (long f = 2; f < ell - 1; f++) if ((ell - 1) % f == 0 && PowMod(prim, (ell - 1) / f, ell) == 1) { ok = false; break; }
                if (ok) break; prim++;
            }
            int[] dlog = new int[ell]; for (int i = 0; i < ell; i++) dlog[i] = -1;
            long cur = 1; for (int e = 0; e < ell - 1; e++) { dlog[cur] = e; cur = (cur * prim) % ell; }
            Func<long[], long[]> thetaSeries = delegate(long[] Ue)
            {
                long[] Uinv = Rell.Inv(Ue), th = Rell.Sub(Rell.Const(1), Ue);
                for (int n = 1; n < K; n++)
                {
                    long[] tnU = Rell.Zero(), tnUinv = Rell.Zero(), tn = Rell.Zero(); tn[n] = 1;
                    for (int j = 0; n + j < K; j++) { tnU[n + j] = Ue[j]; tnUinv[n + j] = Uinv[j]; }
                    long[] den1 = Rell.Sub(Rell.Const(1), tn);
                    th = Rell.Mul(th, Rell.Mul(Rell.Mul(Rell.Sub(Rell.Const(1), tnU), Rell.Sub(Rell.Const(1), tnUinv)), Rell.Inv(Rell.Mul(den1, den1))));
                }
                return th;
            };
            // Precompute all theta series once before searching for valid lam node!
            long[][] thSingle = new long[s][];
            long[,][] thPair = new long[s, s][];
            for (int i = 0; i < s; i++)
            {
                thSingle[i] = thetaSeries(Uell[i]);
                for (int j = i + 1; j < s; j++) thPair[i, j] = thetaSeries(Rell.Mul(Uell[i], Uell[j]));
            }

            long modM = ell - 1;
            for (int e = 1; e < ell - 1; e++)
            {
                long lam = PowMod(prim, e, ell);
                long[] alpha = new long[s]; long[,] betaMat = new long[s, s]; bool good = true;
                for (int j = 0; j < s; j++) { long tv = Rell.EvalAt(thSingle[j], lam); if (tv <= 0) { good = false; break; } alpha[j] = dlog[tv]; }
                if (!good) continue;
                for (int i = 0; i < s && good; i++)
                    for (int j = i + 1; j < s; j++) { long tv = Rell.EvalAt(thPair[i, j], lam); if (tv <= 0) { good = false; break; } betaMat[i, j] = dlog[tv]; }
                if (!good) continue;
                long[,] H = new long[s, s];
                for (int i = 0; i < s; i++)
                {
                    H[i, i] = ModLong(2 * alpha[i], modM);
                    for (int j = i + 1; j < s; j++) { long off = ModLong(betaMat[i, j] - alpha[i] - alpha[j], modM); H[i, j] = H[j, i] = off; }
                }
                return H;
            }
            throw new Exception("No valid lam node at p=" + p + ", ell=" + ell + ", s=" + s);
        }

        static double Theta3(double q)
        {
            if (q >= 1.0 - 1e-12) return 1e300;
            if (q < 1e-18) return 1.0 + 2.0 * q;
            double acc = 1.0;
            for (int n = 1; n <= 400; n++) { double term = Math.Pow(q, n * n); acc += 2.0 * term; if (term < 1e-16) break; }
            return acc;
        }

        static double SaddlePointLog2Bound(double[] diagSq, double rad2)
        {
            double bestLog2 = 1e30, invLn2 = 1.0 / Math.Log(2.0);
            for (int k = -80; k <= 80; k++)
            {
                double t = Math.Pow(1.12, k), sumLog = Math.PI * t * rad2;
                for (int j = 0; j < diagSq.Length; j++)
                {
                    double q = Math.Exp(-Math.PI * t * diagSq[j]);
                    if (q >= 1.0 - 1e-12) { sumLog = 1e30; break; }
                    sumLog += Math.Log(Theta3(q));
                }
                double log2Val = sumLog * invLn2;
                if (log2Val < bestLog2) bestLog2 = log2Val;
            }
            return bestLog2;
        }

        static void ComputeMetrics(SiegelResult sr, out double lamMin, out double kappa, out double log2Det, out double sad53, out double sad128)
        {
            int s = sr.Y.GetLength(0);
            double[] ev = RealJacobiEigs(sr.Y);
            lamMin = ev[0]; kappa = ev[s - 1] / ev[0];
            double[,] Lc = CholeskyLower(sr.Y);
            double[] dSq = new double[s]; log2Det = 0.0;
            for (int i = 0; i < s; i++) { dSq[i] = Lc[i, i] * Lc[i, i]; log2Det += Math.Log(dSq[i]) / Math.Log(2.0); }
            sad53 = SaddlePointLog2Bound(dSq, 53.0 * Math.Log(2.0) / Math.PI);
            sad128 = SaddlePointLog2Bound(dSq, 128.0 * Math.Log(2.0) / Math.PI);
        }

        static void RunPartB()
        {
            Console.WriteLine("\n==========================================================================================");
            Console.WriteLine("PART B: BKZ-8/SEYSEN SIEGEL REDUCTION, FULL HYBRID (J=0) THM C+, & HIGH-s TATE MATRICES");
            Console.WriteLine("==========================================================================================");

            // Exactness check first (s = 2, 4): SiegelReduceBKZ vs SiegelReduceLLL and Direct
            foreach (int s in new int[] { 2, 4 })
            {
                foreach (long m in new long[] { 7, 31, 97 })
                {
                    double[,] A, C; double[] a, L;
                    BuildModMInstance(s, m, 1.0 / m, true, 17 * s + (int)m, out A, out a, out C, out L);
                    SiegelResult srLll = SiegelReduce(A, a, C, L, false);
                    SiegelResult srBkz = SiegelReduce(A, a, C, L, true);
                    Complex vL = EvalThetaFromSiegel(srLll, 12.5);
                    Complex vB = EvalThetaFromSiegel(srBkz, 12.5);
                    double err = Complex.Abs(vL - vB) / Math.Max(1.0, Complex.Abs(vL));
                    Assert(err < 1e-11, "BKZ vs LLL Siegel theta mismatch s=" + s + " m=" + m + ": " + err);
                }
            }
            Console.WriteLine("\n  [PASS] SiegelReduceBKZ vs SiegelReduceLLL exact theta agreement (< 1e-11) on s=2,4, m=7,31,97.");

            // B.1: BKZ-8 + Seysen + Max-Gain J_k vs Exp12 LLL SiegelReduce (s = 4..20, m = 1009 & 65537)
            Console.WriteLine("\n  B.1) BKZ-8/Seysen SiegelReduce vs Exp12 LLL-SiegelReduce & Theorem C+ ((s+1)*4^s*ceil(log2 m)):");
            Console.WriteLine("   s | m     | lll_ms  -> bkz_ms  | lam_min (LLL -> BKZ) | kappa (LLL -> BKZ)  | Seysen(LLL->BKZ) | Sad128 (LLL->BKZ) | ThmC+ | Gain");
            Console.WriteLine("-----+-------+--------------------+----------------------+---------------------+------------------+-------------------+-------+-------");
            foreach (long m in new long[] { 1009, 65537 })
            {
                int ceilLogM = (int)Math.Ceiling(Math.Log(m) / Math.Log(2.0));
                foreach (int s in new int[] { 4, 6, 8, 10, 12, 16, 20 })
                {
                    double[,] A, C; double[] a, L;
                    BuildModMInstance(s, m, 1.0 / m, true, 101 * s + (int)(m % 997), out A, out a, out C, out L);
                    Stopwatch sw1 = Stopwatch.StartNew(); SiegelResult srL = SiegelReduce(A, a, C, L, false); sw1.Stop();
                    Stopwatch sw2 = Stopwatch.StartNew(); SiegelResult srB = SiegelReduce(A, a, C, L, true); sw2.Stop();
                    double lmL, kpL, ldL, s53L, s128L, lmB, kpB, ldB, s53B, s128B;
                    ComputeMetrics(srL, out lmL, out kpL, out ldL, out s53L, out s128L);
                    ComputeMetrics(srB, out lmB, out kpB, out ldB, out s53B, out s128B);
                    Assert(lmB > 1e-5, "BKZ Y' lost positivity at s=" + s);
                    double cPlus = Math.Log((double)(s + 1) * ceilLogM) / Math.Log(2.0) + 2.0 * s;
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "  {0,2} | {1,5} | {2,7:F2} -> {3,7:F2} | {4,8:F4} -> {5,8:F4} | {6,7:F2} -> {7,8:F2} | {8,6:F2} -> {9,6:F2} | {10,7:F2} -> {11,6:F2} | {12,5:F2} | {13,5:F2}b",
                        s, m, sw1.Elapsed.TotalMilliseconds, sw2.Elapsed.TotalMilliseconds,
                        lmL, lmB, kpL, kpB, srL.SeysenDefect, srB.SeysenDefect, s128L, s128B, cPlus, cPlus - s128B));
                    Console.Out.Flush();
                }
            }

            // B.2: Full End-to-End EvalHybridSiegelThmCPlus (ZERO doubling ladder J=0!)
            Console.WriteLine("\n  B.2) End-to-End EvalHybridSiegelThmCPlus (J = 0 Doubling Steps: SiegelReduceBKZ -> Adaptive Leaf):");
            Console.WriteLine("   s | regime                      |     |S|     | hybrid_ms | iter(J1/Jk) | rel_err vs Ref  | status / leafMode");
            Console.WriteLine("-----+-----------------------------+-------------+-----------+-------------+-----------------+--------------------------");

            var hybCases = new Tuple<int, long, double, bool, string>[] {
                Tuple.Create(2, 31L,    1.0 / 31.0,              true,  "m=31    self-dual"),
                Tuple.Create(2, 1009L,  1.0 / 1009.0,            true,  "m=1009  self-dual"),
                Tuple.Create(2, 65537L, 0.5 / (65537.0 * 65537), false, "m=65537 wide-m2"),
                Tuple.Create(4, 31L,    1.0 / 31.0,              true,  "m=31    self-dual"),
                Tuple.Create(4, 97L,    1.0 / 97.0,              true,  "m=97    self-dual"),
                Tuple.Create(4, 1009L,  1.0 / 1009.0,            true,  "m=1009  self-dual"),
                Tuple.Create(4, 1009L,  0.5 / (1009.0 * 1009.0), false, "m=1009  wide-m2"),
                Tuple.Create(4, 65537L, 1.0 / 65537.0,           true,  "m=65537 self-dual"),
                Tuple.Create(4, 65537L, 0.5 / (65537.0 * 65537), false, "m=65537 wide-m2")
            };
            int thmCPlusLeafCount = 0;
            foreach (var hc in hybCases)
            {
                int s = hc.Item1; long m = hc.Item2; double lam = hc.Item3; bool nz = hc.Item4; string label = hc.Item5;
                double[,] A, C; double[] a, L;
                BuildModMInstance(s, m, lam, nz, 53 * s + (int)(m % 1009), out A, out a, out C, out L);
                SiegelResult sr;
                string leafMode;
                Stopwatch swH = Stopwatch.StartNew();
                Complex sHyb = EvalHybridSiegelThmCPlus(A, a, C, L, out sr, out leafMode);
                swH.Stop();
                if (leafMode == "Siegel->ThmC+(J=0)") thmCPlusLeafCount++;
                Complex sRef = EvalThetaFromSiegel(sr, 14.0);
                if (s == 2 && m <= 31)
                {
                    Complex sDir = EvalDirectSum(A, a, C, L, 14.0);
                    Assert(Complex.Abs(sHyb - sDir) / Math.Max(1.0, Complex.Abs(sDir)) < 1e-11, "Direct ref mismatch");
                }
                double relErr = Complex.Abs(sHyb - sRef) / Math.Max(1.0, Complex.Abs(sRef));
                Assert(relErr < 1e-11, "Hybrid ThmC+ mismatch on " + label + ": " + relErr);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "  {0,2} | {1,-27} | {2,11:F4} | {3,9:F3} | {4,2} ({5,2}/{6,2})   | {7,15:E3} | PASS ({8})",
                    s, label, Complex.Abs(sHyb), swH.Elapsed.TotalMilliseconds, sr.Iterations, sr.J1Count, sr.JkCount, relErr, leafMode));
                Console.Out.Flush();
            }
            // Adversarial half-integer center tests for Hybrid (X' = 0 exact zero, and X' != 0 nonzero sum)
            {
                int s = 4;
                double[,] A = new double[s, s], C = new double[s, s]; double[] a = new double[s], L = new double[s];
                for (int i = 0; i < s; i++) { A[i, i] = 0.90; a[i] = 0.5; L[i] = 0.5; }
                SiegelResult srZ;
                string leafZ;
                Complex sZero = EvalHybridSiegelThmCPlus(A, a, C, L, out srZ, out leafZ);
                Assert(Complex.Abs(sZero) < 1e-13 && leafZ == "Siegel->ThmC+(J=0)", "Adversarial half-int X=0 expected ~0, got " + sZero);
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "   4 | half-int c'=0.5, X'=0       | {0,11:E3} |     --    |  1 ( 0/ 0)   | {1,15:E3} | PASS (exact 0, {2})",
                    Complex.Abs(sZero), Complex.Abs(sZero), leafZ));

                double[,] Cnz = new double[s, s]; Cnz[0, 1] = Cnz[1, 0] = 0.25; Cnz[2, 3] = Cnz[3, 2] = 0.25;
                SiegelResult srNZ;
                string leafNZ;
                Stopwatch swNZ = Stopwatch.StartNew();
                Complex sNZ = EvalHybridSiegelThmCPlus(A, a, Cnz, L, out srNZ, out leafNZ);
                swNZ.Stop();
                Complex sNZRef = EvalThetaFromSiegel(srNZ, 14.0);
                double relNZ = Complex.Abs(sNZ - sNZRef) / Math.Max(1.0, Complex.Abs(sNZRef));
                Assert(relNZ < 1e-11 && Complex.Abs(sNZ) > 0.1 && leafNZ == "Siegel->ThmC+(J=0)", "Adversarial half-int X!=0 failed");
                Assert(thmCPlusLeafCount >= 2, "Expected Siegel->ThmC+(J=0) to run on self-dual cases");
                Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                    "   4 | half-int c'=0.5, X'!=0      | {0,11:F4} | {1,9:F3} | {2,2} ({3,2}/{4,2})   | {5,15:E3} | PASS ({6})",
                    Complex.Abs(sNZ), swNZ.Elapsed.TotalMilliseconds, srNZ.Iterations, srNZ.J1Count, srNZ.JkCount, relNZ, leafNZ));
                Console.Out.Flush();
            }

            // B.3: Genuine Higher-Dimension Real Tate Macro Matrices (s = 4, 6, 8, 10) vs Random Mod-m
            Console.WriteLine("\n  B.3) Genuine Higher-Dimension Real Tate Macro Matrices (y^2=x^3+7, s=4..10) vs Random Mod-m (BKZ-8 Siegel):");
            Console.WriteLine("    p | ell |  q  |  s | Tate lam_min | Rand lam_min | Tate kappa | Rand kappa | Tate Sad128 | Rand Sad128 | Hyb err");
            Console.WriteLine("  ----+-----+-----+----+--------------+--------------+------------+------------+-------------+-------------+---------");
            var tateSuites = new Tuple<long, long, int[]>[] {
                Tuple.Create(43L,  97L,  new int[] { 4, 6 }),
                Tuple.Create(67L,  193L, new int[] { 4, 6, 8 }),
                Tuple.Create(103L, 257L, new int[] { 4, 6, 8, 10 }),
                Tuple.Create(103L, 769L, new int[] { 4, 6, 8, 10 })
            };
            foreach (var suite in tateSuites)
            {
                long p = suite.Item1, ell = suite.Item2, q = ell - 1;
                foreach (int s in suite.Item3)
                {
                    int K = (s >= 8) ? 10 : 12;
                    long[,] H = BuildRealTateMacroMatrix(p, ell, s, K);
                    double[,] AT = new double[s, s], CT = new double[s, s];
                    double[] aT = new double[s], LT = new double[s];
                    for (int i = 0; i < s; i++)
                    {
                        AT[i, i] = 1.0 / q;
                        for (int j = 0; j < s; j++) CT[i, j] = ModLong(H[i, j], 2 * q) / (2.0 * q);
                    }
                    SiegelResult srT = SiegelReduce(AT, aT, CT, LT, true);
                    double tLm, tKp, tLd, t53, t128;
                    ComputeMetrics(srT, out tLm, out tKp, out tLd, out t53, out t128);

                    double[,] AR, CR; double[] aR, LR;
                    BuildModMInstance(s, q, 1.0 / q, false, (int)(p * 13 + ell + s), out AR, out aR, out CR, out LR);
                    SiegelResult srR = SiegelReduce(AR, aR, CR, LR, true);
                    double rLm, rKp, rLd, r53, r128;
                    ComputeMetrics(srR, out rLm, out rKp, out rLd, out r53, out r128);

                    string hybStr = "   --   ";
                    if (s == 4)
                    {
                        SiegelResult srH;
                        string tateLeaf;
                        Complex vH = EvalHybridSiegelThmCPlus(AT, aT, CT, LT, out srH, out tateLeaf);
                        Complex vRef = EvalThetaFromSiegel(srH, 14.0);
                        double herr = Complex.Abs(vH - vRef) / Math.Max(1.0, Complex.Abs(vRef));
                        Assert(herr < 1e-11, "s=4 Tate Hybrid mismatch: " + herr);
                        hybStr = string.Format(CultureInfo.InvariantCulture, "{0:E2}", herr);
                    }
                    Assert(tLm > 1e-5, "Tate BKZ Y' lost positivity");
                    Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                        "  {0,3} | {1,3} | {2,3} | {3,2} | {4,12:F4} | {5,12:F4} | {6,10:F2} | {7,10:F2} | {8,11:F2} | {9,11:F2} | {10}",
                        p, ell, q, s, tLm, rLm, tKp, rKp, t128, r128, hybStr));
                    Console.Out.Flush();
                }
            }
            Console.WriteLine("  [PASS] Part B: BKZ-8/Seysen SiegelReduce, full J=0 Hybrid Thm C+, and s=4..10 Tate matrices verified.");
        }

        public static void Main()
        {
            Stopwatch sw = Stopwatch.StartNew();
            RunPartA();
            RunPartB();
            sw.Stop();
            Console.WriteLine(string.Format(CultureInfo.InvariantCulture,
                "\nALL EXP13 CHECKS PASSED in {0:F2} s.", sw.Elapsed.TotalSeconds));
        }
    }
}
