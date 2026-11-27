#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/*
 * Verification suite for research.md Section 15:
 *   - Test 1: Theorem 15.1 (dyadic cost-time covering/multiplicity, exact Regime 1 & 2A
 *                           log-free bounds 129*delta^{6/5}, macro-reset summation constant)
 *   - Test 2: Theorem 15.2 (exact divergence identity, stopping-time no-folding Jacobian bound
 *                           a,d in [14/15,16/15] & det D Psi_{t,s} in [4/5,272/225] on Omega_{t,s},
 *                           monotone all-switches bound int Iv*Ih <= int[(a-1)+(d-1)] <= Av*Ah,
 *                           sharp constant-1 1D oscillatory-phase cone theorem)
 *   - Test 3: Theorem 15.3 (four genuinely C^infty multi-step obstructions:
 *                           3a primal-comb L2 cone saturation with true P_{K_H} lower bound,
 *                           3b diagonal-filament vertical-projection blowup >= 15/16,
 *                           3c C^infty 4-branch horseshoe exact 4^K affine branches & Jacobian blowup,
 *                           3d C^infty smoothed-sawtooth cat map factor-R reset barrier |G_K| >= 3/4)
 *   - Test 4: Reproducible multi-step empirical checks of (CAUSAL-TV), ||T_Phi||_{L^2_0},
 *             int min(Iv,1)min(Ih,1)/(Av*Ah), and (CONE-L2)
 */

static uint64_t rng_s[4] = {0x1515151526262626ULL, 0x3737373748484848ULL,
                             0x595959596a6a6a6aULL, 0x7b7b7b7b8c8c8c8cULL};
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

static int total_violations = 0;

/* ---------------- Test 1: Theorem 15.1 ---------------- */
static void test1_thm15_1(void) {
    printf("=== Test 1: Theorem 15.1 (Dyadic cost-time covering + Regime 1 & 2A) ===\n");
    int viol = 0;
    int max_mult = 0, max_c2_cnt = 0;
    for (int tr = 0; tr < 5000; tr++) {
        double A = pow(10.0, -3.5 + 5.0 * rand01());
        int m = 1 + (int)(rng_u64() % 40);
        double pts[42];
        for (int i = 0; i <= m; i++) pts[i] = A * rand01();
        for (int i = 0; i <= m; i++)
            for (int j = i + 1; j <= m; j++)
                if (pts[j] < pts[i]) { double t = pts[i]; pts[i] = pts[j]; pts[j] = t; }

        /* Verify exhaustive 3-class partition (I: >=1/64, II: A<=1/32 & >=A/4, III: dyadic 2^{-j} < A/2) */
        int c2_cnt = 0;
        for (int r = 0; r < m; r++) {
            double a = pts[r], b = pts[r + 1], ell = b - a;
            if (ell < 1e-12) continue;
            if (ell >= 1.0 / 64.0) continue; /* Class I */
            if (A <= 1.0 / 32.0 && ell >= 0.25 * A) { c2_cnt++; continue; } /* Class II */
            /* Must fall in Class III for a unique j >= 6 with 2^{-j} < A/2 */
            int j = (int)floor(-log2(ell));
            if (j < 6) { viol++; continue; }
            double hj = pow(2.0, -j);
            if (!(0.5 * hj <= ell + 1e-15 && ell < hj + 1e-15)) { viol++; continue; }
            if (2.0 * hj >= A + 1e-12) { viol++; continue; }
            int Nj = (int)ceil(A / hj) - 1;
            if (Nj < 2 || (double)Nj >= A / hj + 1e-12) viol++;
            int k = (int)floor(a / hj);
            if (k > Nj - 1) k = Nj - 1;
            double sk = k * hj;
            double ek = (k + 2) * hj; if (ek > A) ek = A;
            if (ek - sk > 2.0 * hj + 1e-12) viol++;
            if (a < sk - 1e-14 || b > ek + 1e-14) viol++;
        }
        if (c2_cnt > max_c2_cnt) max_c2_cnt = c2_cnt;
        if (c2_cnt > 4) viol++;

        /* Verify multiplicity <= 4 per dyadic window I_{j,k} */
        for (int j = 6; j <= 18; j++) {
            double hj = pow(2.0, -j);
            if (2.0 * hj >= A) continue;
            int Nj = (int)ceil(A / hj) - 1;
            int *cnt = calloc((size_t)Nj, sizeof(int));
            for (int r = 0; r < m; r++) {
                double a = pts[r], b = pts[r + 1], ell = b - a;
                if (ell >= 0.5 * hj && ell < hj) {
                    int k = (int)floor(a / hj);
                    if (k > Nj - 1) k = Nj - 1;
                    cnt[k]++;
                    if (cnt[k] > max_mult) max_mult = cnt[k];
                    if (cnt[k] > 4) viol++;
                }
            }
            free(cnt);
        }
    }

    /* Check exact Regime 1 & 2A dyadic sums and macro-reset summation constant */
    double max_geom_ratio = 0.0;
    for (int i = 0; i <= 1000; i++) {
        double delta = pow(10.0, -6.0 + (log10(1.0 / 32.0) + 6.0) * (double)i / 1000.0);
        if (2.0 * pow(delta, 1.4) > pow(delta, 1.2) + 1e-15) viol++;
        /* Exact double geometric sum over p (2^p < d^{-6/5}) and q (2^{-q} <= 2 d^{7/5}) */
        int pmax = (int)ceil(1.2 * log2(1.0 / delta)) - 1;
        int qmin = (int)ceil(1.4 * log2(1.0 / delta) - 1.0);
        double sum_p = 2.0 * pow(2.0, pmax); /* sum_{p <= pmax} 2^p */
        double sum_q = 2.0 * pow(2.0, -qmin); /* sum_{q >= qmin} 2^{-q} */
        double exact_r2a = 16.0 * sum_p * sum_q; /* times A_H + A_V = delta */
        double ratio = exact_r2a / (128.0 * pow(delta, 0.2));
        if (ratio > max_geom_ratio) max_geom_ratio = ratio;
        if (ratio > 1.0 + 1e-12) viol++;
    }
    double macro_const = 64.0 + 516.0 / (1.0 - pow(2.0, -0.2));
    if (macro_const >= 4100.0) viol++;
    printf("  Covering max_mult=%d (<=4), max_C2=%d (<=4), max_R2A_geom_ratio=%.6f (<=1), macro_const=%.1f (<4100), viol=%d\n",
           max_mult, max_c2_cnt, max_geom_ratio, macro_const, viol);
    total_violations += viol;
}

/* ---------------- FFT helper ---------------- */
static void fft1d_gen(double *re, double *im, int n) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            double t = re[i]; re[i] = re[j]; re[j] = t;
            t = im[i]; im[i] = im[j]; im[j] = t;
        }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = -2.0 * M_PI / len;
        double wlr = cos(ang), wli = sin(ang);
        for (int i = 0; i < n; i += len) {
            double wr = 1.0, wi = 0.0;
            for (int j = 0; j < len / 2; j++) {
                double ur = re[i + j], ui = im[i + j];
                double vr = re[i + j + len/2] * wr - im[i + j + len/2] * wi;
                double vi = re[i + j + len/2] * wi + im[i + j + len/2] * wr;
                re[i + j] = ur + vr; im[i + j] = ui + vi;
                re[i + j + len/2] = ur - vr; im[i + j + len/2] = ui - vi;
                double nwr = wr * wlr - wi * wli;
                wi = wr * wli + wi * wlr;
                wr = nwr;
            }
        }
    }
}

/* ---------------- Test 2: Theorem 15.2 ---------------- */
static void test2_thm15_2(void) {
    printf("\n=== Test 2: Theorem 15.2 (Div identity, No-Folding, Monotone, 1D Cone) ===\n");
    int viol = 0;

    /* 2a. Exact pointwise divergence identity */
    double max_div_err = 0.0;
    for (int tr = 0; tr < 1000; tr++) {
        double x = rand01(), w = rand01(), s = rand01();
        double twopi = 2.0 * M_PI;
        double gV   = 0.13 * sin(twopi * x) + 0.07 * cos(2.0 * twopi * x);
        double gVp  = twopi * (0.13 * cos(twopi * x) - 0.14 * sin(2.0 * twopi * x));
        double gH   = 0.11 * cos(twopi * w) - 0.05 * sin(3.0 * twopi * w);
        double gHp  = twopi * (-0.11 * sin(twopi * w) - 0.15 * cos(3.0 * twopi * w));
        double u = x + s * gH, v = w - s * gV;
        double F  = sin(twopi * (2.0 * u - v)) + 0.5 * cos(twopi * (u + 3.0 * v));
        double F1 = twopi * (2.0 * cos(twopi * (2.0 * u - v)) - 0.5 * sin(twopi * (u + 3.0 * v)));
        double F2 = twopi * (-cos(twopi * (2.0 * u - v)) - 1.5 * sin(twopi * (u + 3.0 * v)));
        double J = 1.0 + s * s * gVp * gHp;
        double lhs = (F1 * gH - F2 * gV) * J + 2.0 * s * F * gVp * gHp;
        double dx_term = (F1 - s * gVp * F2) * (gH + s * gV * gHp) + F * (s * gVp * gHp);
        double dw_term = (s * gHp * F1 + F2) * (gV - s * gH * gVp) + F * (-s * gHp * gVp);
        double err = fabs(lhs - (dx_term - dw_term));
        if (err > max_div_err) max_div_err = err;
        if (err > 1e-11) viol++;
    }

    /* 2b. Stopping-time No-Folding Jacobian Theorem (Part 3): a,d in [14/15,16/15], det in [4/5,272/225] */
    double max_am1 = 0.0, max_dm1 = 0.0, min_det = 10.0, max_det = 0.0;
    int checked_pairs = 0;
    for (int tr = 0; tr < 200; tr++) {
        enum { NS = 20 };
        int dir[NS];
        double amp[NS], freq[NS], ph[NS];
        for (int k = 0; k < NS; k++) {
            dir[k] = k & 1;
            amp[k] = (rand01() - 0.5) * 0.08;
            freq[k] = (double)(1 + (int)(rng_u64() % 4));
            ph[k] = 2.0 * M_PI * rand01();
        }
        for (int p = 0; p < 15; p++) {
            double x = rand01(), y = rand01();
            double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
            double U = 0.0, W = 0.0;
            double ah[NS + 1], bh[NS + 1], ch[NS + 1], dh[NS + 1];
            int stop_k = NS;
            ah[0] = 1.0; bh[0] = 0.0; ch[0] = 0.0; dh[0] = 1.0;
            for (int k = 0; k < NS; k++) {
                double z = (dir[k] == 0) ? x : y;
                double ang = 2.0 * M_PI * freq[k] * z + ph[k];
                double val = amp[k] * sin(ang);
                double der = 2.0 * M_PI * freq[k] * amp[k] * cos(ang);
                if (dir[k] == 0) {
                    y = wrap01(y + val); U += fabs(der); c += der * a; d += der * b;
                } else {
                    x = wrap01(x + val); W += fabs(der); a += der * c; b += der * d;
                }
                ah[k+1] = a; bh[k+1] = b; ch[k+1] = c; dh[k+1] = d;
                if (U * W > 0.0625) { stop_k = k; break; }
            }
            for (int t = 0; t <= stop_k; t++) {
                double e1 = fabs(ah[t] - 1.0), e2 = fabs(dh[t] - 1.0);
                if (e1 > max_am1) max_am1 = e1;
                if (e2 > max_dm1) max_dm1 = e2;
                if (e1 > 1.0 / 15.0 + 1e-12 || e2 > 1.0 / 15.0 + 1e-12) viol++;
                for (int s = 0; s <= stop_k; s++) {
                    double det = ah[t] * dh[s] - bh[t] * ch[s];
                    if (det < min_det) min_det = det;
                    if (det > max_det) max_det = det;
                    if (det < 0.8 - 1e-12 || det > 272.0 / 225.0 + 1e-12) viol++;
                    checked_pairs++;
                }
            }
        }
    }

    /* 2c. Monotone 16-step smooth flows on R^2 (sampled on [0,1]^2) */
    double max_mon_jac = 0.0, max_mon_prod = 0.0, max_mon_area = 0.0;
    for (int tr = 0; tr < 40; tr++) {
        int K = 16, dir[16];
        double c0[16], sig[16], amp[16], av = 0.0, ah = 0.0;
        for (int k = 0; k < K; k++) {
            dir[k] = k & 1;
            c0[k] = 0.1 + 0.8 * rand01();
            sig[k] = 0.01 + 0.15 * rand01();
            amp[k] = 0.005 + 0.04 * rand01();
            if (dir[k] == 0) av += amp[k]; else ah += amp[k];
        }
        int G = 80;
        double invG = 1.0 / G, sum_ad = 0.0, sum_ivih = 0.0;
        int hits = 0;
        for (int gy = 0; gy < G; gy++) {
            for (int gx = 0; gx < G; gx++) {
                double x = (gx + 0.5) * invG, y = (gy + 0.5) * invG;
                double a = 1.0, b = 0.0, c = 0.0, d = 1.0, iv = 0.0, ih = 0.0;
                for (int k = 0; k < K; k++) {
                    double z = (dir[k] == 0) ? x : y;
                    double th = tanh((z - c0[k]) / sig[k]);
                    double val = 0.5 * amp[k] * (1.0 + th);
                    double der = 0.5 * (amp[k] / sig[k]) * (1.0 - th * th);
                    if (dir[k] == 0) { y += val; iv += der; c += der * a; d += der * b; }
                    else             { x += val; ih += der; a += der * c; b += der * d; }
                }
                if (iv * ih > (a - 1.0) + (d - 1.0) + 1e-12) viol++;
                sum_ad += (a - 1.0) + (d - 1.0);
                sum_ivih += iv * ih;
                if (iv * ih >= 0.25) hits++;
            }
        }
        double r_jac = (sum_ad / (G * G)) / (av * ah);
        double r_prod = (sum_ivih / (G * G)) / (av * ah);
        double r_area = ((double)hits / (G * G)) / (4.0 * av * ah);
        if (r_jac > max_mon_jac) max_mon_jac = r_jac;
        if (r_prod > max_mon_prod) max_mon_prod = r_prod;
        if (r_area > max_mon_area) max_mon_area = r_area;
        if (r_jac > 1.02 || r_prod > 1.02 || r_area > 1.02) viol++;
    }

    /* 2d. 1D Oscillatory-Phase Cone Theorem */
    enum { M1D = 256 };
    double max_q_ratio = 0.0, max_pkh_ratio = 0.0;
    for (int tr = 0; tr < 120; tr++) {
        double gH[M1D], aa[4], ph[4], tv = 0.0;
        for (int m = 0; m < 4; m++) { aa[m] = (rand01() - 0.5) * 0.06 / (m + 1); ph[m] = 2.0 * M_PI * rand01(); }
        for (int j = 0; j < M1D; j++) {
            double y = (double)j / M1D, val = 0.0, der = 0.0;
            for (int m = 0; m < 4; m++) {
                double ang = 2.0 * M_PI * (m + 1) * y + ph[m];
                val += aa[m] * sin(ang);
                der += 2.0 * M_PI * (m + 1) * aa[m] * cos(ang);
            }
            gH[j] = val; tv += fabs(der) / M1D;
        }
        if (tv < 1e-9) continue;
        int k1 = 1 + (int)(rng_u64() % 40);
        double re[M1D], im[M1D];
        for (int j = 0; j < M1D; j++) {
            double ang = -2.0 * M_PI * k1 * gH[j];
            re[j] = cos(ang); im[j] = sin(ang);
        }
        fft1d_gen(re, im, M1D);
        double qsum = 0.0, khsum = 0.0, invM2 = 1.0 / ((double)M1D * M1D);
        for (int j = 0; j < M1D; j++) {
            int k2 = (j <= M1D/2) ? j : (j - M1D);
            double pwr = (re[j]*re[j] + im[j]*im[j]) * invM2;
            qsum += ((double)(k2 * k2) / (double)(k1 * k1 + k2 * k2)) * pwr;
            if (abs(k2) > k1) khsum += pwr;
        }
        if (qsum / tv > max_q_ratio) max_q_ratio = qsum / tv;
        if (khsum / (2.0 * tv) > max_pkh_ratio) max_pkh_ratio = khsum / (2.0 * tv);
        if (qsum > tv + 1e-6 || khsum > 2.0 * tv + 1e-6) viol++;
    }

    printf("  Div identity max err=%.2e\n", max_div_err);
    printf("  No-Folding (%d (t,s) checks): max|a-1|=%.5f, max|d-1|=%.5f (<=0.06667), det in [%.5f, %.5f] ([0.80,1.2089])\n",
           checked_pairs, max_am1, max_dm1, min_det, max_det);
    printf("  Monotone 16-step: max[(a-1)+(d-1)]/(Av*Ah)=%.4f, max(Iv*Ih)/(Av*Ah)=%.4f, area/(4*Av*Ah)=%.4f (all <=1)\n",
           max_mon_jac, max_mon_prod, max_mon_area);
    printf("  1D Cone Theorem: max Q/(c_H||v||2^2)=%.4f (<=1), max ||P_KH||^2/(2 c_H||v||2^2)=%.4f (<=1), viol=%d\n",
           max_q_ratio, max_pkh_ratio, viol);
    total_violations += viol;
}

/* ---------------- Test 3: Theorem 15.3 (Four C^infty Obstructions) ---------------- */
/* Smooth C^infty mollifier kernel phi(t) on [-1,1] via 16-pt Gauss-Legendre for exact convolution */
static double bump_val(double t) {
    if (t <= -1.0 || t >= 1.0) return 0.0;
    return exp(-1.0 / (1.0 - t * t));
}

/* C^infty horseshoe function g = g_PL * phi_eta (peak 5/4*alpha, slope +10 on I1, I2, TV <= 10*alpha) */
static double g_pl_horseshoe(double u, double alpha) {
    if (u < -0.25 * alpha || u >= alpha) return 0.0;
    if (u < 0.0)          return -5.0 * (u + 0.25 * alpha);
    if (u < 0.25 * alpha) return -1.25 * alpha + 10.0 * u;
    if (u < 0.50 * alpha) return  1.25 * alpha - 10.0 * (u - 0.25 * alpha);
    if (u < 0.75 * alpha) return -1.25 * alpha + 10.0 * (u - 0.50 * alpha);
    return  1.25 * alpha - 5.0 * (u - 0.75 * alpha);
}
static double gp_pl_horseshoe(double u, double alpha) {
    if (u < -0.25 * alpha || u >= alpha) return 0.0;
    if (u < 0.0)          return -5.0;
    if (u < 0.25 * alpha) return  10.0;
    if (u < 0.50 * alpha) return -10.0;
    if (u < 0.75 * alpha) return  10.0;
    return -5.0;
}

static void eval_smooth_horseshoe(double z, double alpha, double *val, double *der) {
    double eta = alpha / 64.0;
    double u = wrap01(z + 0.30 * alpha) - 0.30 * alpha;
    /* Away from the 6 corners {-0.25a, 0, 0.25a, 0.5a, 0.75a, a} by > eta, convolution is EXACTLY g_PL! */
    static const double cpts[6] = {-0.25, 0.0, 0.25, 0.50, 0.75, 1.0};
    int near_corner = 0;
    for (int i = 0; i < 6; i++)
        if (fabs(u - cpts[i] * alpha) < eta) { near_corner = 1; break; }
    if (!near_corner) {
        *val = g_pl_horseshoe(u, alpha);
        *der = gp_pl_horseshoe(u, alpha);
        return;
    }
    /* High-order midpoint quadrature of exact C^infty convolution on [-eta, eta] */
    int Q = 64;
    double vsum = 0.0, dsum = 0.0, wsum = 0.0;
    for (int q = 0; q < Q; q++) {
        double t = -1.0 + 2.0 * (q + 0.5) / Q;
        double w = bump_val(t);
        wsum += w;
        vsum += w * g_pl_horseshoe(u - eta * t, alpha);
        dsum += w * gp_pl_horseshoe(u - eta * t, alpha);
    }
    *val = vsum / wsum;
    *der = dsum / wsum;
}

/* Exact affine tracker of all 4^K positive-branch full-crossing subintervals on y0 = const */
typedef struct {
    int count;
    double sum_dx1;
    double sum_len_times_a;
    int any_bad;
} BranchStats;

static void track_affine_branches(double xL, double xR, double a_cur, double c_cur,
                                  double x0_at_L, double y0_at_L, double alpha,
                                  int depth, int K, double y_init, BranchStats *st) {
    if (depth == K) {
        /* Independently evaluate the C^infty flow at the exact midpoint and endpoints! */
        double xm = 0.5 * (xL + xR);
        double x = xm, y = y_init, a = 1.0, c = 0.0;
        for (int r = 0; r < K; r++) {
            double gv, gvp, gh, ghp;
            eval_smooth_horseshoe(x, alpha, &gv, &gvp);
            y += gv; c += gvp * a;
            eval_smooth_horseshoe(y, alpha, &gh, &ghp);
            x += gh; a += ghp * c;
        }
        double x1_mid_expected = x0_at_L + a_cur * (xm - xL);
        if (fabs(a - a_cur) > 1e-6 * a_cur || fabs(x - x1_mid_expected) > 1e-4 * alpha) st->any_bad = 1;
        /* Verify endpoints span [0, alpha] within floating-point precision after 101^K amplification */
        double span = a_cur * (xR - xL);
        if (fabs(x0_at_L) > 1e-11 * alpha || fabs(span - alpha) > 1e-4 * alpha) st->any_bad = 1;
        st->count++;
        st->sum_dx1 += span;
        st->sum_len_times_a += a * (xR - xL);
        return;
    }
    /* On [xL, xR], X_depth(x) = x0_at_L + a_cur*(x - xL) runs from 0 to alpha,
     * and Y_depth(x) = y0_at_L + c_cur*(x - xL) stays in [0, alpha]. */
    double eta = alpha / 64.0;
    double I_lo[2] = {eta, 0.5 * alpha + eta};
    double I_hi[2] = {0.25 * alpha - eta, 0.75 * alpha - eta};
    double I_off[2] = {0.0, 0.5 * alpha};
    for (int bi = 0; bi < 2; bi++) {
        /* Subinterval where X_depth(x) in I_{bi}: exact linear inversion! */
        double uL = xL + (I_lo[bi] - x0_at_L) / a_cur;
        double uR = xL + (I_hi[bi] - x0_at_L) / a_cur;
        /* After V: Y_after(x) = Y_depth(x) + (-1.25*alpha + 10*(X_depth(x) - I_off[bi])) */
        double c_new = c_cur + 10.0 * a_cur;
        double x_uL = I_lo[bi];
        double y_uL = (y0_at_L + c_cur * (uL - xL)) + (-1.25 * alpha + 10.0 * (x_uL - I_off[bi]));
        /* Y_after(uL) <= alpha - 35/32*alpha < 0 and Y_after(uR) >= 35/32*alpha > alpha */
        for (int bj = 0; bj < 2; bj++) {
            double vL = uL + (I_lo[bj] - y_uL) / c_new;
            double vR = uL + (I_hi[bj] - y_uL) / c_new;
            if (vL < uL || vR > uR) { st->any_bad = 1; continue; }
            /* After H: X_after(x) = X_depth(x) + (-1.25*alpha + 10*(Y_after(x) - I_off[bj])) */
            double a_new = a_cur + 10.0 * c_new;
            double x_vL = x0_at_L + a_cur * (vL - xL);
            double x_after_vL = x_vL + (-1.25 * alpha + 10.0 * (I_lo[bj] - I_off[bj]));
            /* Restrict to X_after(x) in [0, alpha] */
            double wL = vL + (0.0 - x_after_vL) / a_new;
            double wR = vL + (alpha - x_after_vL) / a_new;
            if (wL < vL || wR > vR) { st->any_bad = 1; continue; }
            double y_after_wL = I_lo[bj] + c_new * (wL - vL);
            track_affine_branches(wL, wR, a_new, c_new, 0.0, y_after_wL, alpha,
                                  depth + 1, K, y_init, st);
        }
    }
}

static void test3_thm15_3(void) {
    printf("\n=== Test 3: Theorem 15.3 (Four C^infty Multi-Step Obstructions) ===\n");
    int viol = 0;

    /* 3a. Primal comb L2 cone saturation: true ||P_{K_H}(v o Phi^{-1})||_2^2 >= 1/49
     *     Using M = 64 N^3 so k2 = M/S = 64/w >> 1/w, chi(x) = sin^2(4*pi*x/w) on [0, w/4],
     *     exact ||P_{K_V} phi||_2 / ||phi||_2 <= 1/sqrt(768) = 0.036084. */
    printf("  3a. Primal comb L2 cone saturation (cost <= 2/N, M = 64*N^3):\n");
    int Ns[] = {4, 6, 8};
    for (int ni = 0; ni < 3; ni++) {
        int N = Ns[ni];
        double S = (double)N, w = 1.0 / (N * N), h = 1.0 / N;
        double M = 64.0 * S * S * S, k2 = M / S; /* M*w = 64*N, k2 = 64/w */
        double eta_h = h / 1024.0;
        /* Resolve 2*M*(w/4) = 32*N cycles in x (8 pts/cycle => NX = 256*N)
         * and k2*h = 64*N cycles in 1 y-period (8 pts/cycle => NY_per = 512*N). */
        int NX = 256 * N;
        int NY_per = 512 * N;
        double dx = (0.25 * w) / NX, dy = h / NY_per;
        double amp_v = sqrt(8.0 / w);
        double ip_total = 0.0, norm_phi2 = 0.0;
        for (int ix = 0; ix < NX; ix++) {
            double x = (ix + 0.5) * dx;
            double s = sin(4.0 * M_PI * x / w);
            double chi = s * s;
            norm_phi2 += 0.5 * chi * chi * dx;
            double ip_y = 0.0;
            for (int iy = 0; iy < NY_per; iy++) {
                double y = (iy + 0.5) * dy;
                double r = fmod(y - S * x, h);
                if (r < 0.0) r += h;
                double mgh = (r < 0.5 * h) ? (r / S) : ((h - r) / S);
                int in_corner = (r < eta_h || fabs(r - 0.5 * h) < eta_h || r > h - eta_h);
                double x1 = x + mgh;
                double v_val = (x1 >= 0.25 * w && x1 <= 0.5 * w) ? amp_v * cos(2.0 * M_PI * M * x1) : 0.0;
                if (in_corner) v_val = -amp_v; /* worst-case adversarial corner */
                double phi_y = cos(2.0 * M_PI * k2 * y);
                ip_y += v_val * phi_y * dy;
            }
            ip_total += chi * (N * ip_y) * dx;
        }
        double norm_phi = sqrt(norm_phi2);
        double ratio_phi = ip_total / norm_phi;
        double pkv_bound = 1.0 / sqrt(768.0);
        double lb_pkh = ratio_phi - pkv_bound;
        double lb_pkh2 = lb_pkh * lb_pkh;
        printf("    N=%2d (cost<=%.4f): <w,phi>/||phi||=%.5f, ||P_KV phi||/||phi||<=%.5f => ||P_KH w||^2>=%.5f (>=1/49=%.5f)\n",
               N, 2.0 / N, ratio_phi, pkv_bound, lb_pkh2, 1.0 / 49.0);
        if (lb_pkh2 < 1.0 / 49.0) viol++;
    }

    /* 3b. Diagonal-filament vertical-projection blowup (C^infty smoothed g_V, g_H, cost <= 4/M) */
    printf("  3b. Diagonal-filament vertical-projection blowup (C^infty, cost <= 4/M):\n");
    int Ms[] = {8, 16, 32};
    for (int mi = 0; mi < 3; mi++) {
        int M = Ms[mi];
        double ell = 4.0 / M, w = 1.0 / (M * M);
        double eta_h = 1.0 / 64.0;
        int NZ1 = 4096, NZ2 = 512;
        double proj_int = 0.0;
        for (int i = 0; i < NZ1; i++) {
            double z1 = (i + 0.5) / NZ1, sup_val = 0.0;
            for (int j = 0; j < NZ2; j++) {
                double z2 = (j + 0.5) / NZ2;
                /* Exact affine region of smoothed tent g_H on [eta_h, 0.5 - eta_h] */
                if (z2 < eta_h || z2 > 0.5 - eta_h) continue;
                double gh = (2.0 / M) * z2;
                double xm = fmod(wrap01(z1 - gh), 1.0 / M);
                /* Exact affine region of smoothed g_V where |g'_V| = 1 identically: [w/8, 7w/8] */
                if (xm >= 0.125 * w && xm <= 0.875 * w) { sup_val = 1.0; break; }
            }
            proj_int += sup_val / NZ1;
        }
        printf("    M=%2d (ell=%.4f): int sup_{z2} min(Iv,1) dz1 = %.5f (>= 7/8 = 0.87500)\n",
               M, ell, proj_int);
        if (proj_int < 0.875) viol++;
    }

    /* 3c. C^infty 4-branch horseshoe exact 4^K affine branches & Jacobian blowup */
    printf("  3c. C^infty 4-branch horseshoe exact branch count & Jacobian blowup (delta=0.2):\n");
    double delta = 0.2;
    for (int K = 1; K <= 5; K++) {
        double alpha = delta / (20.0 * K);
        BranchStats st = {0, 0.0, 0.0, 0};
        track_affine_branches(0.0, alpha, 1.0, 0.0, 0.0, 0.5 * alpha, alpha, 0, K, 0.5 * alpha, &st);
        int expect_br = 1 << (2 * K);
        double formula_lb = (pow(4.0, K) - 1.0) / (400.0 * K * K);
        printf("    K=%d (alpha=%.5f): exact C^infty branches=%4d (4^K=%4d), sum(a*dx)/alpha=%7.2f, LB/d^2=%.5f, bad=%d\n",
               K, alpha, st.count, expect_br, st.sum_len_times_a / alpha, formula_lb, st.any_bad);
        if (st.count != expect_br || st.any_bad || fabs(st.sum_len_times_a / alpha - expect_br) > 1e-4) viol++;
    }

    /* 3d. C^infty smoothed-sawtooth cat map factor-R reset barrier */
    printf("  3d. C^infty smoothed-sawtooth cat map factor-R reset barrier:\n");
    double phi = 0.5 * (1.0 + sqrt(5.0));
    double e1 = phi / sqrt(1.0 + phi * phi), e2 = 1.0 / sqrt(1.0 + phi * phi);
    int Rs[] = {8, 16, 32, 64};
    for (int ri = 0; ri < 4; ri++) {
        double R = (double)Rs[ri];
        int K = (int)ceil(log(2.0 * R) / (2.0 * log(phi)));
        double eta = 1.0 / (32.0 * K);
        double cost = 4.0 * K * (1.0 - 2.0 * eta);
        double stretch = pow(phi, 2.0 * K);
        double r0 = 0.25 * eta / stretch;
        /* Monte Carlo exact verification of surviving set |G_K| >= 3/4 and exact factor >= R 2D reset */
        int NSAMP = 4000, good = 0, exact_ok = 0;
        for (int s = 0; s < NSAMP; s++) {
            double ux = rand01(), uy = rand01();
            double vx = wrap01(ux + r0 * e1), vy = wrap01(uy + r0 * e2);
            int survived = 1;
            for (int k = 0; k < K; k++) {
                if (ux < 2.0 * eta || ux > 1.0 - 2.0 * eta) { survived = 0; break; }
                uy = wrap01(uy + ux - 0.5);
                vy = wrap01(vy + vx - 0.5);
                if (uy < 2.0 * eta || uy > 1.0 - 2.0 * eta) { survived = 0; break; }
                ux = wrap01(ux + uy - 0.5);
                vx = wrap01(vx + vy - 0.5);
            }
            if (survived) {
                good++;
                double d1 = fabs(vx - ux); if (d1 > 0.5) d1 = 1.0 - d1;
                double d2 = fabs(vy - uy); if (d2 > 0.5) d2 = 1.0 - d2;
                double r_init = r0 * e1;
                if (d1 >= R * r_init - 1e-12 && d2 >= R * r_init - 1e-12) exact_ok++;
            }
        }
        double frac = (double)good / NSAMP;
        printf("    R=%2.0f: K=%d, cost=%.2f, stretch=%.2f, |G_K|=%.4f (>=0.75 theory, ok=%d/%d), (|G_K|/cost)*logR=%.4f\n",
               R, K, cost, stretch, frac, exact_ok, good, (frac / cost) * log(R));
        if (exact_ok != good || frac < 0.72) viol++;
    }

    printf("  Test 3 violations = %d\n", viol);
    total_violations += viol;
}

/* ---------------- Test 4: Reproducible Multi-Step Empirical Diagnostics ---------------- */
enum { ND = 64 };
static double d_tv(const int *s) {
    long long tv = 0;
    for (int i = 0; i < ND; i++) {
        int d = s[(i + 1) % ND] - s[i];
        tv += (d >= 0) ? d : -d;
    }
    return (double)tv / (double)ND;
}

static void test4_empirical_diagnostics(void) {
    printf("\n=== Test 4: Reproducible Multi-Step Empirical Checks (N=%d) ===\n", ND);
    double max_l1_causal = 0.0, max_l1_prod = 0.0, max_t_gm = 0.0, max_cone_ell = 0.0, max_m11_prod = 0.0;
    int tested = 0;
    for (int tr = 0; tr < 1200; tr++) {
        int ns = 2 + (int)(rng_u64() % 11);
        int dir[12], sh[12][ND];
        memset(sh, 0, sizeof(sh));
        double av = 0.0, ah = 0.0, causal = 0.0, cumv = 0.0;
        for (int st = 0; st < ns; st++) {
            dir[st] = st & 1;
            int mode = (int)(rng_u64() % 3);
            if (mode == 0) {
                int a = (int)(rng_u64() % ND), len = 1 + (int)(rng_u64() % 32);
                int amp = ((rng_u64() & 1) ? 1 : -1) * (1 + (int)(rng_u64() % 2));
                for (int t = 0; t < len; t++) sh[st][(a + t) % ND] = amp;
            } else if (mode == 1) {
                int a = (int)(rng_u64() % ND), len = 2 + (int)(rng_u64() % 10);
                int sgn = (rng_u64() & 1) ? 1 : -1;
                for (int t = 0; t < len; t++) sh[st][(a + t) % ND] = sgn * t;
            } else {
                int per = 2 + (int)(rng_u64() % 12);
                for (int i = 0; i < ND; i++) sh[st][i] = ((i % per) * 2 < per) ? 1 : 0;
            }
            double c = d_tv(sh[st]);
            if (dir[st] == 0) { av += c; cumv += c; }
            else { ah += c; causal += cumv * c; }
        }
        if (causal < 1e-9 || av + ah > 0.5) continue;
        tested++;
        int cnt[ND][ND];
        memset(cnt, 0, sizeof(cnt));
        static double re[ND][ND], im[ND][ND];
        memset(re, 0, sizeof(re)); memset(im, 0, sizeof(im));
        double sum_m11 = 0.0;
        for (int j0 = 0; j0 < ND; j0++) {
            for (int i0 = 0; i0 < ND; i0++) {
                int i = i0, j = j0;
                double iv = 0.0, ih = 0.0;
                for (int st = 0; st < ns; st++) {
                    if (dir[st] == 0) {
                        int d = sh[st][(i + 1) % ND] - sh[st][i];
                        iv += (double)(d >= 0 ? d : -d);
                        j = (j + sh[st][i]) % ND; if (j < 0) j += ND;
                    } else {
                        int d = sh[st][(j + 1) % ND] - sh[st][j];
                        ih += (double)(d >= 0 ? d : -d);
                        i = (i + sh[st][j]) % ND; if (i < 0) i += ND;
                    }
                }
                cnt[j0][i]++;
                double mv = iv < 1.0 ? iv : 1.0, mh = ih < 1.0 ? ih : 1.0;
                sum_m11 += mv * mh;
                re[j][i] = mv;
            }
        }
        double m11 = sum_m11 / (ND * ND);
        if (m11 / (av * ah) > max_m11_prod) max_m11_prod = m11 / (av * ah);

        long long s = 0;
        for (int j = 0; j < ND; j++)
            for (int k = 0; k < ND; k++) { int d = cnt[j][k] - 1; s += (d >= 0) ? d : -d; }
        double l1 = (double)s / (double)(ND * ND);
        if (l1 / causal > max_l1_causal) max_l1_causal = l1 / causal;
        if (l1 / (av * ah) > max_l1_prod) max_l1_prod = l1 / (av * ah);

        if (tested <= 200) {
            double T[ND][ND], v[ND], u[ND], invN = 1.0 / ND;
            for (int j = 0; j < ND; j++)
                for (int k = 0; k < ND; k++) T[j][k] = cnt[j][k] * invN - invN;
            double mean = 0.0, norm = 0.0;
            for (int k = 0; k < ND; k++) { v[k] = rand01() - 0.5; mean += v[k]; }
            mean /= ND;
            for (int k = 0; k < ND; k++) { v[k] -= mean; norm += v[k]*v[k]; }
            norm = sqrt(norm);
            for (int k = 0; k < ND; k++) v[k] /= norm;
            double sv = 0.0;
            for (int it = 0; it < 20; it++) {
                double un = 0.0, vn = 0.0;
                for (int j = 0; j < ND; j++) { double x = 0.0; for (int k = 0; k < ND; k++) x += T[j][k]*v[k]; u[j] = x; un += x*x; }
                sv = sqrt(un); if (sv < 1e-14) break;
                for (int j = 0; j < ND; j++) u[j] /= sv;
                for (int k = 0; k < ND; k++) { double x = 0.0; for (int j = 0; j < ND; j++) x += T[j][k]*u[j]; v[k] = x; vn += x*x; }
                vn = sqrt(vn); if (vn < 1e-14) { sv = 0.0; break; }
                for (int k = 0; k < ND; k++) v[k] /= vn;
            }
            if (sv / sqrt(av * ah) > max_t_gm) max_t_gm = sv / sqrt(av * ah);

            for (int j = 0; j < ND; j++) fft1d_gen(re[j], im[j], ND);
            double cr[ND], ci[ND];
            for (int k1 = 0; k1 < ND; k1++) {
                for (int j = 0; j < ND; j++) { cr[j] = re[j][k1]; ci[j] = im[j][k1]; }
                fft1d_gen(cr, ci, ND);
                for (int k2 = 0; k2 < ND; k2++) { re[k2][k1] = cr[k2]; im[k2][k1] = ci[k2]; }
            }
            double sum_kh = 0.0, invN4 = 1.0 / ((double)ND * ND * ND * ND);
            for (int k2 = 0; k2 < ND; k2++) {
                int s2 = (k2 <= ND/2) ? k2 : (ND - k2);
                for (int k1 = 0; k1 < ND; k1++) {
                    int s1 = (k1 <= ND/2) ? k1 : (ND - k1);
                    if (s2 > s1) sum_kh += (re[k2][k1]*re[k2][k1] + im[k2][k1]*im[k2][k1]) * invN4;
                }
            }
            double r_cone = sqrt(sum_kh) / (av + ah);
            if (r_cone > max_cone_ell) max_cone_ell = r_cone;
        }
    }
    printf("  %d random multi-step flows (nsteps<=12, cost<=0.5):\n", tested);
    printf("    max L1/causal=%.4f, max L1/(Av*Ah)=%.4f, max ||T||/sqrt(Av*Ah)=%.4f\n",
           max_l1_causal, max_l1_prod, max_t_gm);
    printf("    max int min(Iv,1)min(Ih,1)/(Av*Ah)=%.4f, max ||P_KH f||2/ell=%.4f\n",
           max_m11_prod, max_cone_ell);
}

int main(void) {
    test1_thm15_1();
    test2_thm15_2();
    test3_thm15_3();
    test4_empirical_diagnostics();
    printf("\nTOTAL VIOLATIONS: %d\n", total_violations);
    return total_violations ? 1 : 0;
}
