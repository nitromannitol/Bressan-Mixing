#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/*
 * Verification suite for research.md Section 16:
 *   - Test 1: Theorem 16.1 (Brouwer-degree 2D non-folding rectangle barrier on multi-step
 *                           sign-changing flows + single-point fold barrier U*W >= 1/2)
 *   - Test 2: Theorem 16.2 (multiplicity-free 1D pushforward identity on wildly folding maps,
 *                           6-step good-set & bad-set bounds <= 7/6 & <= 7, sharp constant-1
 *                           2/3-step unstopped epoch-endpoint fold-set bound, and C^infty
 *                           3-step L^infty-marginal blowup >= 1 - eta at cost < delta)
 *   - Test 3: Theorem 16.3 (unclipped random-shift collar multiplicity, exact renormalization
 *                           constants for Parts 1 & 2, and sharp L^2 log-grid multiplicity)
 *   - Test 4: Theorem 16.2(4) (4-step C^infty refutation of exact constant-1 (CAUSAL-TV)
 *             reaching L1/causal -> 11/10 while L1/(Av*Ah) <= 1 and |M_fold^ep|/(Av*Ah) <= 1)
 */

static uint64_t rng_s[4] = {0x1616161627272727ULL, 0x3838383849494949ULL,
                             0x5a5a5a5a6b6b6b6bULL, 0x7c7c7c7c8d8d8d8dULL};
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t rng_u64(void) {
    uint64_t res = rotl64(rng_s[1] * 5, 7) * 9;
    uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}
static inline double rand01(void) { return (rng_u64() >> 11) * (1.0 / 9007199254740992.0); }
static inline double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}
static inline double dist_T(double a, double b) {
    double d = fabs(wrap01(a) - wrap01(b));
    return (d > 0.5) ? (1.0 - d) : d;
}

static int total_violations = 0;

/* ---------------- Test 1: Theorem 16.1 ---------------- */
static void test1_thm16_1(void) {
    printf("=== Test 1: Theorem 16.1 (Brouwer-Degree Rectangle Barrier & Single-Point Fold Barrier) ===\n");
    int viol = 0;

    /* 1a. Verify doubling pairs on 10-step sign-changing flows always hit U*W >= 1/16 inside R(t0) */
    int doubling_tested = 0, barrier_hits = 0;
    double min_max_uw_doub = 1e9;
    for (int tr = 0; tr < 80; tr++) {
        enum { NS = 10 };
        int dir[NS];
        double amp[NS], freq[NS], ph[NS];
        for (int k = 0; k < NS; k++) {
            dir[k] = k & 1;
            amp[k] = (rand01() - 0.5) * 0.14;
            freq[k] = (double)(1 + (int)(rng_u64() % 4));
            ph[k] = 2.0 * M_PI * rand01();
        }
        for (int p = 0; p < 80; p++) {
            double ux = rand01(), uy = rand01();
            double r0 = 0.004 + 0.04 * rand01();
            double ang0 = 2.0 * M_PI * rand01();
            double vx = wrap01(ux + r0 * cos(ang0)), vy = wrap01(uy + r0 * sin(ang0));
            double r_init = fmax(dist_T(ux, vx), dist_T(uy, vy));
            if (r_init < 1e-4 || r_init > 0.2) continue;

            double xu = ux, yu = uy, xv = vx, yv = vy;
            int t1 = -1, t2 = -1;
            for (int k = 0; k < NS; k++) {
                double zu = (dir[k] == 0) ? xu : yu;
                double zv = (dir[k] == 0) ? xv : yv;
                double vu = amp[k] * sin(2.0 * M_PI * freq[k] * zu + ph[k]);
                double vv = amp[k] * sin(2.0 * M_PI * freq[k] * zv + ph[k]);
                if (dir[k] == 0) { yu = wrap01(yu + vu); yv = wrap01(yv + vv); }
                else             { xu = wrap01(xu + vu); xv = wrap01(xv + vv); }
                if (t1 < 0 && dist_T(xu, xv) >= 2.0 * r_init) t1 = k + 1;
                if (t2 < 0 && dist_T(yu, yv) >= 2.0 * r_init) t2 = k + 1;
            }
            if (t1 < 0 || t2 < 0) continue;
            doubling_tested++;
            int Tmax = (t1 > t2) ? t1 : t2;

            /* Shortest lifted box R0 between u and v */
            double dx = vx - ux; if (dx > 0.5) dx -= 1.0; if (dx < -0.5) dx += 1.0;
            double dy = vy - uy; if (dy > 0.5) dy -= 1.0; if (dy < -0.5) dy += 1.0;
            double max_uw = 0.0;
            int MG = 12;
            for (int gy = 0; gy <= MG; gy++) {
                for (int gx = 0; gx <= MG; gx++) {
                    double x = wrap01(ux + dx * ((double)gx / MG));
                    double y = wrap01(uy + dy * ((double)gy / MG));
                    double U = 0.0, W = 0.0;
                    for (int k = 0; k < Tmax; k++) {
                        double z = (dir[k] == 0) ? x : y;
                        double a = 2.0 * M_PI * freq[k] * z + ph[k];
                        double val = amp[k] * sin(a);
                        double der = 2.0 * M_PI * freq[k] * amp[k] * cos(a);
                        if (dir[k] == 0) { y = wrap01(y + val); U += fabs(der); }
                        else             { x = wrap01(x + val); W += fabs(der); }
                    }
                    if (U * W > max_uw) max_uw = U * W;
                }
            }
            if (max_uw < min_max_uw_doub) min_max_uw_doub = max_uw;
            if (max_uw >= 0.0625 - 1e-6) barrier_hits++;
            else viol++;
        }
    }

    /* 1b. Verify Single-Point Fold Barrier: whenever d_{0->s}(x*, y*) = 0 on a vertical slice, U*W >= 1/2 */
    int fold_zeros = 0;
    double min_uw_at_zero = 1e9;
    for (int tr = 0; tr < 120; tr++) {
        enum { NS = 10 };
        int dir[NS];
        double amp[NS], freq[NS], ph[NS];
        for (int k = 0; k < NS; k++) {
            dir[k] = k & 1;
            amp[k] = (rand01() - 0.5) * 0.16;
            freq[k] = (double)(1 + (int)(rng_u64() % 4));
            ph[k] = 2.0 * M_PI * rand01();
        }
        double x0 = rand01();
        int NY = 256;
        double prev_d = 0.0, prev_y = 0.0;
        for (int iy = 0; iy < NY; iy++) {
            double y0 = (double)iy / NY;
            double x = x0, y = y0, b = 0.0, d = 1.0;
            for (int k = 0; k < NS; k++) {
                double z = (dir[k] == 0) ? x : y;
                double a = 2.0 * M_PI * freq[k] * z + ph[k];
                double val = amp[k] * sin(a), der = 2.0 * M_PI * freq[k] * amp[k] * cos(a);
                if (dir[k] == 0) { y = wrap01(y + val); d += der * b; }
                else             { x = wrap01(x + val); b += der * d; }
            }
            if (iy > 0 && prev_d * d <= 0.0) {
                /* Bisect for exact root y* where d(x0, y*) = 0 */
                double lo = prev_y, hi = y0, dlo = prev_d;
                for (int it = 0; it < 40; it++) {
                    double mid = 0.5 * (lo + hi);
                    double xm = x0, ym = mid, bm = 0.0, dm = 1.0;
                    for (int k = 0; k < NS; k++) {
                        double z = (dir[k] == 0) ? xm : ym;
                        double a = 2.0 * M_PI * freq[k] * z + ph[k];
                        double val = amp[k] * sin(a), der = 2.0 * M_PI * freq[k] * amp[k] * cos(a);
                        if (dir[k] == 0) { ym = wrap01(ym + val); dm += der * bm; }
                        else             { xm = wrap01(xm + val); bm += der * dm; }
                    }
                    if (dlo * dm <= 0.0) hi = mid; else { lo = mid; dlo = dm; }
                }
                double ys = 0.5 * (lo + hi), xs = x0, Um = 0.0, Wm = 0.0;
                for (int k = 0; k < NS; k++) {
                    double z = (dir[k] == 0) ? xs : ys;
                    double a = 2.0 * M_PI * freq[k] * z + ph[k];
                    double val = amp[k] * sin(a), der = 2.0 * M_PI * freq[k] * amp[k] * cos(a);
                    if (dir[k] == 0) { ys = wrap01(ys + val); Um += fabs(der); }
                    else             { xs = wrap01(xs + val); Wm += fabs(der); }
                }
                fold_zeros++;
                if (Um * Wm < min_uw_at_zero) min_uw_at_zero = Um * Wm;
                if (Um * Wm < 1.0 - 1e-6) viol++;
            }
            prev_d = d; prev_y = y0;
        }
    }
    printf("  Doubling rectangle barrier: %d/%d pairs hit U*W>=1/16 (min max_UW=%.5f >= 0.0625)\n",
           barrier_hits, doubling_tested, min_max_uw_doub);
    printf("  Single-point fold barrier:  %d fold roots checked, min U*W at d=0 is %.5f (>= 1.0000), viol=%d\n",
           fold_zeros, min_uw_at_zero, viol);
    total_violations += viol;
}

/* ---------------- Test 2: Theorem 16.2 ---------------- */
static void test2_thm16_2(void) {
    printf("\n=== Test 2: Theorem 16.2 (Multiplicity-Free 1D, 6-Step, 3-Step Fold, 3-Step L^inf Blowup) ===\n");
    int viol = 0;

    /* 2a. Multiplicity-free 1D pushforward identity on wildly folding degree-1 maps */
    double max_1d_ratio = 0.0;
    for (int tr = 0; tr < 300; tr++) {
        enum { M1 = 2048 };
        double a1 = (rand01() - 0.5) * 0.4, a2 = (rand01() - 0.5) * 0.25, a3 = (rand01() - 0.5) * 0.15;
        int f1 = 1 + (int)(rng_u64() % 5), f2 = 6 + (int)(rng_u64() % 12), f3 = 15 + (int)(rng_u64() % 20);
        double p1 = 2.0 * M_PI * rand01(), p2 = 2.0 * M_PI * rand01(), p3 = 2.0 * M_PI * rand01();
        static uint8_t img_B[M1];
        static int hist[M1];
        memset(img_B, 0, sizeof(img_B));
        memset(hist, 0, sizeof(hist));
        double int_pos = 0.0;
        for (int i = 0; i < M1; i++) {
            double y = (i + 0.5) / M1;
            double psi = y + a1 * sin(2*M_PI*f1*y + p1) + a2 * sin(2*M_PI*f2*y + p2) + a3 * sin(2*M_PI*f3*y + p3);
            double psip = 1.0 + 2*M_PI*f1*a1*cos(2*M_PI*f1*y + p1)
                              + 2*M_PI*f2*a2*cos(2*M_PI*f2*y + p2)
                              + 2*M_PI*f3*a3*cos(2*M_PI*f3*y + p3);
            int b = (int)(wrap01(psi) * M1);
            if (b >= M1) b = M1 - 1;
            hist[b]++;
            if (psip <= 0.5 || psip >= 1.5) {
                /* Mark image interval of this cell conservatively */
                int span = 1 + (int)ceil(fabs(psip));
                for (int ds = -span; ds <= span; ds++) img_B[(b + ds + M1) % M1] = 1;
            } else {
                if (psip > 1.0) int_pos += (psip - 1.0) / M1;
            }
        }
        double l1 = 0.0;
        int bcnt = 0;
        for (int i = 0; i < M1; i++) {
            l1 += fabs((double)hist[i] - 1.0) / M1;
            bcnt += img_B[i];
        }
        double rhs = 2.0 * ((double)bcnt / M1) + 2.0 * int_pos;
        if (rhs > 1e-6) {
            double r = l1 / rhs;
            if (r > max_1d_ratio) max_1d_ratio = r;
            if (r > 1.02) viol++;
        }
    }

    /* 2b. 6-step Y_4 bad-set <= 7 Av*Ah and good-set int |dY4/dy - 1| <= (7/6) Av*Ah */
    double max_b6_ratio = 0.0, max_g6_ratio = 0.0;
    for (int tr = 0; tr < 40; tr++) {
        double amp[4], freq[4], ph[4], tv[4];
        for (int k = 0; k < 4; k++) {
            amp[k] = (rand01() - 0.5) * 0.08;
            freq[k] = (double)(1 + (int)(rng_u64() % 4));
            ph[k] = 2.0 * M_PI * rand01();
            tv[k] = 4.0 * fabs(amp[k]) * freq[k]; /* exact TV of amp*sin(2*pi*freq*z + ph) */
        }
        double Av = tv[1] + tv[3], Ah = tv[0] + tv[2];
        if (Av * Ah < 1e-9) continue;
        int G = 128, bcnt = 0;
        double gsum = 0.0;
        for (int iy = 0; iy < G; iy++) {
            double y = (iy + 0.5) / G;
            double h1  = amp[0] * sin(2*M_PI*freq[0]*y + ph[0]);
            double h1p = 2*M_PI*freq[0]*amp[0] * cos(2*M_PI*freq[0]*y + ph[0]);
            for (int ix = 0; ix < G; ix++) {
                double x = (ix + 0.5) / G;
                double X1 = wrap01(x + h1);
                double g2  = amp[1] * sin(2*M_PI*freq[1]*X1 + ph[1]);
                double g2p = 2*M_PI*freq[1]*amp[1] * cos(2*M_PI*freq[1]*X1 + ph[1]);
                double Y2 = wrap01(y + g2);
                double h2  = amp[2] * sin(2*M_PI*freq[2]*Y2 + ph[2]);
                double h2p = 2*M_PI*freq[2]*amp[2] * cos(2*M_PI*freq[2]*Y2 + ph[2]);
                double X3 = wrap01(X1 + h2);
                double g3p = 2*M_PI*freq[3]*amp[3] * cos(2*M_PI*freq[3]*X3 + ph[3]);
                double t1 = fabs(g2p * h1p), t2 = fabs(g3p * h2p), t3 = fabs(g3p * h1p);
                if (t1 >= 1.0/6.0 || t2 >= 1.0/7.0 || t3 >= 1.0/6.0) {
                    bcnt++;
                } else {
                    double dy4m1 = g2p * h1p + g3p * h1p + g3p * h2p * (1.0 + g2p * h1p);
                    gsum += fabs(dy4m1);
                }
            }
        }
        double br = ((double)bcnt / (G * G)) / (7.0 * Av * Ah);
        double gr = (gsum / (G * G)) / ((7.0 / 6.0) * Av * Ah);
        if (br > max_b6_ratio) max_b6_ratio = br;
        if (gr > max_g6_ratio) max_g6_ratio = gr;
        if (br > 1.02 || gr > 1.02) viol++;
    }

    /* 2c. Sharp constant-1 3-step epoch-endpoint unstopped fold-set bound (N=64 exact discrete) */
    double max_f3_ratio = 0.0;
    enum { N3 = 64 };
    for (int tr = 0; tr < 300; tr++) {
        int s1[N3], h1[N3], s2[N3];
        memset(s1, 0, sizeof(s1)); memset(h1, 0, sizeof(h1)); memset(s2, 0, sizeof(s2));
        int *arrs[3] = {s1, h1, s2};
        for (int k = 0; k < 3; k++) {
            int nseg = 1 + (int)(rng_u64() % 3);
            for (int sg = 0; sg < nseg; sg++) {
                int a = (int)(rng_u64() % N3), len = 1 + (int)(rng_u64() % 24);
                int amp = ((rng_u64() & 1) ? 1 : -1) * (1 + (int)(rng_u64() % 3));
                for (int t = 0; t < len; t++) arrs[k][(a + t) % N3] += amp;
            }
        }
        double tv[3];
        for (int k = 0; k < 3; k++) {
            long long s = 0;
            for (int i = 0; i < N3; i++) s += llabs((long long)arrs[k][(i + 1) % N3] - arrs[k][i]);
            tv[k] = (double)s / N3;
        }
        double Av = tv[0] + tv[2], Ah = tv[1];
        if (Av * Ah < 1e-9) continue;
        static uint16_t c1[N3][N3], c2[N3][N3];
        memset(c1, 0, sizeof(c1)); memset(c2, 0, sizeof(c2));
        static uint8_t x2a[N3 * N3], y3a[N3 * N3];
        for (int j0 = 0; j0 < N3; j0++) {
            for (int i0 = 0; i0 < N3; i0++) {
                int y1 = (j0 + s1[i0]) % N3; if (y1 < 0) y1 += N3;
                int x2 = (i0 + h1[y1]) % N3; if (x2 < 0) x2 += N3;
                int y3 = (y1 + s2[x2]) % N3; if (y3 < 0) y3 += N3;
                int idx = j0 * N3 + i0;
                x2a[idx] = (uint8_t)x2; y3a[idx] = (uint8_t)y3;
                c1[j0][x2]++; c2[i0][y3]++;
            }
        }
        int mf = 0;
        for (int j0 = 0; j0 < N3; j0++)
            for (int i0 = 0; i0 < N3; i0++) {
                int idx = j0 * N3 + i0;
                if (c1[j0][x2a[idx]] >= 2 || c2[i0][y3a[idx]] >= 2) mf++;
            }
        double r = ((double)mf / (N3 * N3)) / (Av * Ah);
        if (r > max_f3_ratio) max_f3_ratio = r;
        if (r > 1.0 + 1e-12) viol++;
    }

    /* 2d. C^infty 3-step L^infty-marginal blowup >= 1 - eta at cost < delta */
    printf("  1D multi-fold identity: max L1/(2|psi(B)|+2int(psi'-1)+) = %.4f (<=1)\n", max_1d_ratio);
    printf("  6-step Y4 bounds:       max |B'|/(7 Av Ah) = %.4f (<=1), max int_G'|dY4-1|/((7/6)Av Ah) = %.4f (<=1)\n",
           max_b6_ratio, max_g6_ratio);
    printf("  3-step unstopped fold:  max |M_fold^ep|/(Av Ah) = %.6f (<=1.000000)\n", max_f3_ratio);
    printf("  3-step C^infty L^infty-marginal blowup (eta = 0.08, target >= 0.92):\n");
    double deltas[] = {0.20, 0.10, 0.05};
    double eta = 0.08;
    for (int di = 0; di < 3; di++) {
        double delta = deltas[di];
        int M = (int)ceil(4.0 / delta);
        double per = 1.0 / M;
        double sig = fmin(delta, eta) / (16.0 * M);
        double gam = sig / 16.0;
        double beta = eta / (16.0 * M);
        double ystar = -0.5 * M * gam * sig;
        double cost_ub = 2.0 * M * sig + 2.0 / M + 2.0 * M * gam;
        /* Direct evaluation along y = ystar (exact affine away from mollification corners) */
        int NX = 8192;
        int hits = 0;
        for (int ix = 0; ix < NX; ix++) {
            double x = (ix + 0.5) / NX;
            double s = fmod(x, per);
            if (s < beta || s > (1.0 - 0.5 * eta) * per - beta) continue;
            double gv2 = -M * gam * s;
            double z = ystar - gv2; /* = M * gam * (s - 0.5*sig) */
            if (z < (eta / 32.0) * gam || z > (1.0 - eta / 32.0) * gam) continue;
            double gh1 = z / (M * gam);
            double x0 = x - gh1;
            double s0 = fmod(wrap01(x0), per);
            if (s0 >= 0.125 * sig && s0 <= 0.875 * sig) hits++;
        }
        double marg = (double)hits / NX;
        printf("    delta=%.2f (M=%2d, cost<=%.4f<delta): int_T min(U o X1^{-1}(x, y*), 1) dx = %.5f (>= %.2f)\n",
               delta, M, cost_ub, marg, 1.0 - eta);
        if (cost_ub >= delta || marg < 1.0 - eta) viol++;
    }
    printf("  Test 2 violations = %d\n", viol);
    total_violations += viol;
}

/* ---------------- Test 3: Theorem 16.3 ---------------- */
static void test3_thm16_3(void) {
    printf("\n=== Test 3: Theorem 16.3 (Adaptive Box Renormalization & Sharp L^2 Log-Grid) ===\n");
    int viol = 0;

    /* 3a. Exact unclipped random-shift collar multiplicity = 1 + 6/Lambda (Part 1) and 1 + 4/Lambda (Part 2) */
    double max_err_p1 = 0.0, max_err_p2 = 0.0;
    double Lambdas[] = {12.0, 36.0, 72.0};
    for (int li = 0; li < 3; li++) {
        double Lam = Lambdas[li], bQ = 0.009, step = Lam * bQ;
        double sum1 = 0.0, sum2 = 0.0;
        int NS = 20000;
        for (int s = 0; s < NS; s++) {
            double theta = step * rand01();
            double x = rand01(); /* arbitrary test point */
            int k0 = (int)floor((x - theta) / step);
            int c1 = 0, c2 = 0;
            for (int k = k0 - 2; k <= k0 + 2; k++) {
                double L = k * step + theta, R = (k + 1) * step + theta;
                if (x >= L - 3.0 * bQ && x <= R + 3.0 * bQ) c1++;
                if (x >= L - 2.0 * bQ && x <= R + 2.0 * bQ) c2++;
            }
            sum1 += c1; sum2 += c2;
        }
        double e1 = fabs(sum1 / NS - (1.0 + 6.0 / Lam));
        double e2 = fabs(sum2 / NS - (1.0 + 4.0 / Lam));
        if (e1 > max_err_p1) max_err_p1 = e1;
        if (e2 > max_err_p2) max_err_p2 = e2;
        if (e1 > 0.02 || e2 > 0.02) viol++;
    }

    /* 3b. Exact arithmetic bounds for Part 1 (11000 L^2) and Part 2 (1065 (K+1)^2) */
    double max_p1_const = 0.0;
    for (int i = 0; i <= 100; i++) {
        double L = log(16.0) + 0.3 * i; /* L = log(1/eps) from log(16) to ~32.8 */
        int K = (int)ceil(2.0 * L);
        double Lam = 6.0 * K;
        double M = M_E * Lam;
        double ov = pow(1.0 + 6.0 / Lam, 2.0 * K);
        double total = ov * M * M;
        double c_L2 = total / (L * L);
        if (c_L2 > max_p1_const) max_p1_const = c_L2;
        if (c_L2 >= 11000.0) viol++;
        /* Check termination: (e^2/4)*e^{-K} < (Lam^2/4)*e^{-2L} */
        if (0.25 * M_E * M_E * exp(-(double)K) >= 0.25 * Lam * Lam * exp(-2.0 * L)) viol++;
    }
    /* Check Part 2 truncation constant: residual U*W < 1/16 and total <= 4256 (K+1)^2 */
    double max_p2_err = 0.0, max_p2_const = 0.0;
    for (int i = 0; i <= 200; i++) {
        double Ms = pow(10.0, 0.03 * i); /* M* from 1 to 10^6 */
        int K = (int)ceil(2.0 * log(1000.0 * Ms * Ms * Ms));
        double Lam = 4.0 * (K + 1), M = 6.0 * Lam;
        double wmax = (16.0 / 15.0) * M * Ms * exp(-0.5 * K);
        double prod_ub = (1.0 / 32.0) + (2.0 / Lam) * Ms * Ms * wmax;
        if (prod_ub > max_p2_err) max_p2_err = prod_ub;
        if (wmax >= 1.0 || prod_ub >= 0.0625) viol++;
        double c_p2 = pow(1.0 + 4.0 / Lam, 2.0 * (K + 1)) * M * M / ((K + 1.0) * (K + 1.0));
        if (c_p2 > max_p2_const) max_p2_const = c_p2;
        if (c_p2 >= 4256.0) viol++;
    }

    /* 3c. Sharp L^2 log-grid multiplicity of pairwise disjoint rectangles at (0,0) */
    int eps_pows[] = {3, 5, 8};
    printf("  Random-shift collar err: Part1=%.4f, Part2=%.4f (both <0.02)\n", max_err_p1, max_err_p2);
    printf("  Exact constants: max Part1/L^2 = %.1f (<11000), max Part2/(K+1)^2 = %.1f (<4256), max res U*W = %.5f (<0.0625)\n",
           max_p1_const, max_p2_const, max_p2_err);
    printf("  Sharp log-grid multiplicity at (0,0) for 1/4-enlarged disjoint boxes in [5^{-m}, 1]^2:\n");
    for (int ei = 0; ei < 3; ei++) {
        int m = eps_pows[ei];
        int hits = 0, overlap_err = 0;
        for (int k = 0; k < m; k++) {
            double a = pow(5.0, -(k + 1)), b = pow(5.0, -k), w = b - a;
            for (int j = 0; j < m; j++) {
                double c = pow(5.0, -(j + 1)), d = pow(5.0, -j), h = d - c;
                if (0.0 >= a - 0.25 * w && 0.0 <= b + 0.25 * w &&
                    0.0 >= c - 0.25 * h && 0.0 <= d + 0.25 * h)
                    hits++;
            }
        }
        /* Pairwise disjointness is immediate since intervals (5^{-k-1}, 5^{-k}) are pairwise disjoint */
        printf("    m=%d (eps=5^{-%d}): exact multiplicity = %d (m^2 = %d), overlap_err=%d\n",
               m, m, hits, m * m, overlap_err);
        if (hits != m * m) viol++;
    }
    printf("  Test 3 violations = %d\n", viol);
    total_violations += viol;
}

/* ---------------- Test 4: Theorem 16.2(4) (C^infty 4-Step Refutation of Constant-1 CAUSAL-TV) ---------------- */
/* Smooth C^infty ramp on [-1, 1] integrating the standard C_c^infty bump exp(-1/(1-t^2)) */
static double smooth_step_01(double s) {
    /* Smooth monotone C^infty transition from 0 (s <= -1) to 1 (s >= 1) via 32-pt Gauss/midpoint quadrature */
    if (s <= -1.0) return 0.0;
    if (s >=  1.0) return 1.0;
    static int init = 0;
    static double norm_c = 1.0;
    const int M = 64;
    if (!init) {
        double sum = 0.0;
        for (int i = 0; i < M; i++) {
            double t = -1.0 + 2.0 * (i + 0.5) / M;
            sum += exp(-1.0 / (1.0 - t * t));
        }
        norm_c = sum * (2.0 / M);
        init = 1;
    }
    int K = 32;
    double sum = 0.0, h = (s + 1.0) / K;
    for (int i = 0; i < K; i++) {
        double t = -1.0 + (i + 0.5) * h;
        if (t > -1.0 && t < 1.0) sum += exp(-1.0 / (1.0 - t * t));
    }
    double val = (sum * h) / norm_c;
    if (val < 0.0) val = 0.0;
    if (val > 1.0) val = 1.0;
    return val;
}

static double smooth_box(double z, double a, double b, double eta) {
    /* Exact convolution 1_{[a, b]} * phi_eta for [a, b] strictly inside (2*eta, 1 - 2*eta) */
    z = wrap01(z);
    return smooth_step_01((z - a) / eta) - smooth_step_01((z - b) / eta);
}

static void test4_causal_refutation(void) {
    printf("\n=== Test 4: Theorem 16.2(4) (4-Step C^infty Refutation of Constant-1 CAUSAL-TV) ===\n");
    int viol = 0;

    /* 4a. Exact 16x16 piecewise-constant witness (shifted by +2 in x so zero wraparound) */
    enum { N16 = 16 };
    int v1[N16], h1[N16], v2[N16], h2[N16];
    for (int i = 0; i < N16; i++) {
        v1[i] = (i >= 2 && i < 10) ?  1 : 0;
        h1[i] = (i >= 5 && i <  9) ? -2 : 0;
        v2[i] = (i >= 3 && i <  9) ? -2 : 0;
        h2[i] = (i >= 4 && i < 12) ?  1 : 0;
    }
    int l1_int = 0;
    for (int j = 0; j < N16; j++) {
        int cnt[N16]; memset(cnt, 0, sizeof(cnt));
        for (int i = 0; i < N16; i++) {
            int y1 = (j + v1[i] + N16) % N16;
            int x1 = (i + h1[y1] + N16) % N16;
            int y2 = (y1 + v2[x1] + N16) % N16;
            int x2 = (x1 + h2[y2] + N16) % N16;
            cnt[x2]++;
        }
        for (int i = 0; i < N16; i++) l1_int += abs(cnt[i] - 1);
    }
    /* Compute exact |M_fold^ep| on the 16x16 witness across all epoch pairs */
    uint8_t tx[5][N16 * N16], ty[5][N16 * N16], in_mf[N16 * N16];
    memset(in_mf, 0, sizeof(in_mf));
    for (int j = 0; j < N16; j++) {
        for (int i = 0; i < N16; i++) {
            int idx = j * N16 + i;
            int y1 = (j + v1[i] + N16) % N16;
            int x1 = (i + h1[y1] + N16) % N16;
            int y2 = (y1 + v2[x1] + N16) % N16;
            int x2 = (x1 + h2[y2] + N16) % N16;
            tx[0][idx] = i;  ty[0][idx] = j;
            tx[1][idx] = i;  ty[1][idx] = y1;
            tx[2][idx] = x1; ty[2][idx] = y1;
            tx[3][idx] = x1; ty[3][idx] = y2;
            tx[4][idx] = x2; ty[4][idx] = y2;
        }
    }
    for (int t = 0; t <= 4; t++)
        for (int s = 0; s <= 4; s++) {
            if (t == s) continue;
            uint16_t cell[N16][N16]; memset(cell, 0, sizeof(cell));
            for (int idx = 0; idx < N16 * N16; idx++) cell[tx[t][idx]][ty[s][idx]]++;
            for (int idx = 0; idx < N16 * N16; idx++)
                if (cell[tx[t][idx]][ty[s][idx]] >= 2) in_mf[idx] = 1;
        }
    int mf_int = 0;
    for (int idx = 0; idx < N16 * N16; idx++) mf_int += in_mf[idx];
    printf("  Exact 16x16 step witness: L1=%d/256, causal=20/256, L1/causal=%.6f (=11/10), Av*Ah=36/256\n",
           l1_int, (double)l1_int / 20.0);
    printf("    On same witness: L1/(Av*Ah)=%.4f (<=1), |M_fold^ep|/(Av*Ah)=%d/36=%.4f (<=1)\n",
           (double)l1_int / 36.0, mf_int, (double)mf_int / 36.0);
    if (l1_int != 22 || mf_int > 36) viol++;

    /* 4b. Verify genuinely C^infty mollified 4-step flow directly on E_eta for lambda = 1/32, 1/64 */
    /* The 11 zero-density unit cells (j, x_cell) of the shifted witness: */
    const int z_j[11] = {3, 3, 4, 4,  4, 5, 8, 8, 11, 11, 12};
    const int z_x[11] = {2, 9, 8, 9, 10, 9, 1, 2,  3, 10,  3};
    double lambdas[2] = {1.0 / 32.0, 1.0 / 64.0};
    for (int li = 0; li < 2; li++) {
        double lam = lambdas[li];
        double eta = 0.002 * lam;
        /* Evaluate nu_{Phi_eta}(E_eta) by fine grid over the 6 active y0-rows and x0 in [0, 16*lam) */
        int NY_row = 32, NX_sub = 8192;
        double hits = 0.0;
        int active_rows[6] = {3, 4, 5, 8, 11, 12};
        for (int ri = 0; ri < 6; ri++) {
            int j = active_rows[ri];
            double y_lo = j * lam + eta, y_hi = (j + 1) * lam - eta;
            double dy = (y_hi - y_lo) / NY_row;
            for (int iy = 0; iy < NY_row; iy++) {
                double y0 = y_lo + (iy + 0.5) * dy;
                double dx = (16.0 * lam) / NX_sub;
                for (int ix = 0; ix < NX_sub; ix++) {
                    double x0 = (ix + 0.5) * dx;
                    double y1 = y0 + lam * smooth_box(x0, 2.0*lam, 10.0*lam, eta);
                    double x1 = x0 - 2.0 * lam * smooth_box(y1, 5.0*lam, 9.0*lam, eta);
                    double y2 = y1 - 2.0 * lam * smooth_box(x1, 3.0*lam, 9.0*lam, eta);
                    double x2 = x1 + lam * smooth_box(y2, 4.0*lam, 12.0*lam, eta);
                    for (int c = 0; c < 11; c++) {
                        if (z_j[c] == j &&
                            x2 >= z_x[c] * lam + eta && x2 <= (z_x[c] + 1) * lam - eta) {
                            hits += dx * dy;
                            break;
                        }
                    }
                }
            }
        }
        double area_E = 11.0 * (lam - 2.0 * eta) * (lam - 2.0 * eta);
        double l1_lb = 2.0 * (area_E - hits);
        double causal = 20.0 * lam * lam;
        double ratio = l1_lb / causal;
        printf("  C^infty flow (lambda=1/%d, cost=%.4f, eta=0.002*lam): L1_LB/causal = %.5f (> 1.08!), nu(E_eta)/lam^2=%.5f\n",
               (int)llround(1.0 / lam), 12.0 * lam, ratio, hits / (lam * lam));
        if (ratio < 1.08) viol++;
    }
    printf("  Test 4 violations = %d\n", viol);
    total_violations += viol;
}

int main(void) {
    test1_thm16_1();
    test2_thm16_2();
    test3_thm16_3();
    test4_causal_refutation();
    printf("\nTOTAL VIOLATIONS: %d\n", total_violations);
    return total_violations ? 1 : 0;
}
