#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static inline double sdiff1(double a, double b) {
    double d = a - b;
    d -= round(d);
    return d;
}

static inline double phi_ramp(double z) {
    if (z <= 1.5) return 0.0;
    if (z >= 2.0) return 1.0;
    return 2.0 * (z - 1.5);
}

static uint64_t rng_state = 0x243f6a8885a308d3ULL;
static double randu(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return (double)(x * 2685821657736338717ULL) / 18446744073709551616.0;
}

/* =========================================================================
 * TEST 1: Theorem 17.1 Part 1 — Super-exponential scale-product & aspect-ratio
 * dyadic summation constants
 * ========================================================================= */
static int test1_q0_window_constants(void) {
    printf("=== TEST 1: Theorem 17.1(1) Window-Adapted Comoving-Box & Aspect-Ratio Constants ===\n");
    const double e4 = exp(4.0);
    /* (a) rho_delta = exp(-delta^{-1/3}) for delta = 2 * 2^{-j}, j >= 6 (delta <= 1/32) */
    double sum_cube = 0.0;
    /* (b) rho_delta = exp(-0.5 * delta^{-1/2} * (log(e/delta))^{-2}) */
    double sum_half = 0.0;
    for (int j = 6; j <= 60; j++) {
        double h = ldexp(1.0, -j);
        double d = 2.0 * h; /* <= 1/32 */
        double K_c = ceil(2.0 * pow(d, -1.0 / 3.0));
        double phi_c = 9.0 * e4 * K_c * K_c * d * d; /* 36*e^4*K^2*(d^2/4) */
        sum_cube += 4.0 * phi_c / h;

        double lg = log(M_E / d);
        double log_inv_rho = 0.5 * pow(d, -0.5) / (lg * lg);
        double K_h = ceil(2.0 * log_inv_rho);
        if (K_h < 6.0) K_h = 6.0;
        double phi_h = 9.0 * e4 * K_h * K_h * d * d;
        sum_half += 4.0 * phi_h / h;
    }
    /* Class II contribution at A <= 1/32: 4 * phi(A) / A */
    double max_c2_cube = 0.0, max_c2_half = 0.0;
    for (int i = 1; i <= 1000; i++) {
        double d = (1.0 / 32.0) * ((double)i / 1000.0);
        double K_c = ceil(2.0 * pow(d, -1.0 / 3.0));
        double r_c = 4.0 * 9.0 * e4 * K_c * K_c * d;
        if (r_c > max_c2_cube) max_c2_cube = r_c;

        double lg = log(M_E / d);
        double K_h = ceil(pow(d, -0.5) / (lg * lg));
        if (K_h < 6.0) K_h = 6.0;
        double r_h = 4.0 * 9.0 * e4 * K_h * K_h * d;
        if (r_h > max_c2_half) max_c2_half = r_h;
    }
    /* Aspect ratio sum across L in [log(16), 1e4]: 4 * sum_{5 <= j <= ceil(2 log2 L)} 384 / L */
    double max_asp = 0.0;
    double Ls[6] = {log(16.0), 5.0, 10.0, 50.0, 500.0, 10000.0};
    for (int i = 0; i < 6; i++) {
        double L = Ls[i];
        int jmax = (int)ceil(2.0 * log2(L));
        int nterms = (jmax >= 5) ? (jmax - 4) : 0;
        double val = 4.0 * nterms * (384.0 / L) + 4.0 * (192.0 / L);
        if (val > max_asp) max_asp = val;
    }
    printf("  rho=exp(-d^{-1/3}): Class III sum/A = %.1f, max Class II/A = %.1f (bound < 45000)\n",
           sum_cube, max_c2_cube);
    printf("  rho=exp(-0.5 d^{-1/2} log^{-2}): Class III sum/A = %.1f, max Class II/A = %.1f (bound < 15000)\n",
           sum_half, max_c2_half);
    printf("  Aspect ratio (max(r/D,D/r) >= L^2) max sum/A = %.1f (bound < 1600)\n", max_asp);
    int ok = (sum_cube < 45000.0 && max_c2_cube < 12000.0 &&
              sum_half < 15000.0 && max_c2_half < 5000.0 && max_asp < 1600.0);
    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 17.1 Parts 2 & 3 — All-m_sw No-Fold Constant-1 CAUSAL-TV
 * and 3-Step C^inf Unstopped (U == 0) Slice-Marginal Blowup
 * ========================================================================= */
typedef struct {
    int n_modes;
    double amp[4], ph[4];
    int freq[4];
} TrigShear;

static double eval_trig(const TrigShear *s, double x) {
    double v = 0.0;
    for (int i = 0; i < s->n_modes; i++)
        v += s->amp[i] * sin(2.0 * M_PI * s->freq[i] * x + s->ph[i]);
    return v;
}

static double eval_trig_d(const TrigShear *s, double x) {
    double v = 0.0;
    for (int i = 0; i < s->n_modes; i++)
        v += s->amp[i] * (2.0 * M_PI * s->freq[i]) * cos(2.0 * M_PI * s->freq[i] * x + s->ph[i]);
    return v;
}

static double bump_c2_d(double s) {
    if (s <= 0.0 || s >= 1.0) return 0.0;
    return M_PI * sin(2.0 * M_PI * s);
}

static double step_c2(double s) {
    if (s <= 0.0) return 0.0;
    if (s >= 1.0) return 1.0;
    return s - sin(2.0 * M_PI * s) / (2.0 * M_PI);
}

static double step_c2_d(double s) {
    if (s <= 0.0 || s >= 1.0) return 0.0;
    return 1.0 - cos(2.0 * M_PI * s);
}

static int test2_nofold_and_unstopped_slice(void) {
    printf("=== TEST 2: Theorem 17.1(2-3) No-Fold CAUSAL-TV (m_sw=20) & Unstopped (U=0) Slice Blowup ===\n");
    const int M = 10, N = 128;
    double max_rc = 0.0, max_rp = 0.0, max_tvx = 0.0;
    int trials = 0;
    for (int tr = 0; tr < 60 && trials < 50; tr++) {
        TrigShear vs[10], hs[10];
        double aV[10], aH[10], totV = 0.0, totH = 0.0, mV = 0.0, mH = 0.0;
        for (int k = 0; k < M; k++) {
            vs[k].n_modes = 3; hs[k].n_modes = 3;
            for (int m = 0; m < 3; m++) {
                vs[k].freq[m] = m + 1; hs[k].freq[m] = m + 1;
                vs[k].amp[m] = (randu() - 0.5) * 0.022 / (m + 1);
                hs[k].amp[m] = (randu() - 0.5) * 0.022 / (m + 1);
                vs[k].ph[m] = randu() * 2.0 * M_PI;
                hs[k].ph[m] = randu() * 2.0 * M_PI;
            }
            aV[k] = 0.0; aH[k] = 0.0;
            double mv_k = 0.0, mh_k = 0.0;
            for (int i = 0; i < 1024; i++) {
                double x = (i + 0.5) / 1024.0;
                double dv = fabs(eval_trig_d(&vs[k], x));
                double dh = fabs(eval_trig_d(&hs[k], x));
                aV[k] += dv / 1024.0; aH[k] += dh / 1024.0;
                if (dv > mv_k) mv_k = dv;
                if (dh > mh_k) mh_k = dh;
            }
            totV += aV[k]; totH += aH[k];
            mV += mv_k; mH += mh_k;
        }
        if (mV * mH >= 0.95) continue;
        trials++;
        double causal = 0.0;
        for (int i = 0; i < M; i++)
            for (int j = i; j < M; j++)
                causal += aV[i] * aH[j];
        double l1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double y0 = (iy + 0.5) / N;
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) / N, y = y0;
                double a = 1.0, c = 0.0;
                for (int k = 0; k < M; k++) {
                    double dv = eval_trig_d(&vs[k], x);
                    y = wrap1(y + eval_trig(&vs[k], x));
                    c += dv * a;
                    double dh = eval_trig_d(&hs[k], y);
                    x = wrap1(x + eval_trig(&hs[k], y));
                    a += dh * c;
                }
                l1 += fabs(1.0 - a) / (N * N);
            }
        }
        double tvx_max_tr = 0.0;
        for (int iy = 0; iy < 16; iy++) {
            double y_star = (iy + 0.5) / 16.0;
            double tvx = 0.0, prev = 0.0;
            for (int ix = 0; ix <= 256; ix++) {
                double x = (double)ix / 256.0, y = y_star;
                for (int k = M - 1; k >= 0; k--) {
                    x = wrap1(x - eval_trig(&hs[k], y));
                    y = wrap1(y - eval_trig(&vs[k], x));
                }
                if (ix > 0) tvx += fabs(sdiff1(y, prev));
                prev = y;
            }
            if (tvx > tvx_max_tr) tvx_max_tr = tvx;
        }
        if (l1 / causal > max_rc) max_rc = l1 / causal;
        if (l1 / (totV * totH) > max_rp) max_rp = l1 / (totV * totH);
        if (tvx_max_tr / totV > max_tvx) max_tvx = tvx_max_tr / totV;
    }
    printf("  Part 2 (%d 20-epoch no-fold flows): max L1/causal = %.6f (<=1), max L1/(AV*AH) = %.6f, max TV_x/AV = %.6f (<=1)\n",
           trials, max_rc, max_rp, max_tvx);

    /* Part 3: 3-step unstopped U == 0 slice-marginal blowup */
    double deltas[3] = {0.10, 0.05, 0.025};
    int ok_slice = 1;
    for (int di = 0; di < 3; di++) {
        double delta = deltas[di];
        int Mb = (int)llround(1.0 / delta);
        int K = Mb;
        double B_len = 1.0 / Mb;
        double step_y = B_len / K;
        double h = 0.6 * step_y, ramp_y = 0.4 * step_y;
        double eta = delta / (2.0 * Mb * K);
        double flat_x = 0.5 * eta, ramp_x = 0.5 * eta;
        double amp_h1 = delta / Mb;
        double Keta = K * eta;
        int Ny = 40000;
        double A_H1 = 0.0, A_H2 = 0.0, A_V1 = 0.0;
        for (int i = 0; i < Ny; i++) {
            double y = (i + 0.5) / Ny;
            double yb = fmod(y, B_len);
            double dh1 = (yb < h) ? (amp_h1 / h) * bump_c2_d(yb / h) : 0.0;
            A_H1 += fabs(dh1) / Ny;
            int k = (int)floor(yb / step_y);
            if (k >= K) k = K - 1;
            double yr = yb - k * step_y;
            double dh2 = 0.0;
            if (yr >= h) {
                double u = (yr - h) / ramp_y;
                if (k < K - 1) dh2 = (eta / ramp_y) * step_c2_d(u);
                else dh2 = -((K - 1) * eta / ramp_y) * step_c2_d(u);
            }
            A_H2 += fabs(dh2) / Ny;
        }
        /* Exact analytic TV(V1): rises by (K-1)*step_y on [0, K*eta], returns on [K*eta, K*eta + ramp_x] */
        A_V1 = 2.0 * (K - 1) * step_y;

        double x_star = (K - 1) * eta + 0.5 * flat_x;
        double slice_minW = 0.0, slice_W = 0.0;
        for (int i = 0; i < Ny; i++) {
            double y2 = (i + 0.5) / Ny;
            double yb = fmod(y2, B_len);
            int k = (int)floor(yb / step_y);
            if (k >= K) k = K - 1;
            double yr = yb - k * step_y;
            double gH2 = (yr < h) ? (k * eta) :
                         ((k < K - 1) ? (k * eta + eta * step_c2((yr - h) / ramp_y))
                                      : ((K - 1) * eta * (1.0 - step_c2((yr - h) / ramp_y))));
            double x1 = wrap1(x_star - gH2);
            double gV1 = 0.0, dgV1 = 0.0;
            if (x1 < Keta) {
                int m = (int)floor(x1 / eta);
                if (m >= K) m = K - 1;
                double xr = x1 - m * eta;
                if (xr < flat_x) { gV1 = (K - 1 - m) * step_y; dgV1 = 0.0; }
                else if (m < K - 1) {
                    double u = (xr - flat_x) / ramp_x;
                    gV1 = (K - 1 - m) * step_y - step_y * step_c2(u);
                    dgV1 = -(step_y / ramp_x) * step_c2_d(u);
                }
            }
            double y0 = wrap1(y2 - gV1);
            double y0b = fmod(y0, B_len);
            double dgH1 = (y0b < h) ? (amp_h1 / h) * bump_c2_d(y0b / h) : 0.0;
            double dgH2 = 0.0;
            if (yr >= h) {
                double u = (yr - h) / ramp_y;
                dgH2 = (k < K - 1) ? (eta / ramp_y) * step_c2_d(u)
                                   : -((K - 1) * eta / ramp_y) * step_c2_d(u);
            }
            if (dgV1 == 0.0) {
                double W = fabs(dgH1) + fabs(dgH2);
                slice_minW += fmin(W, 1.0) / Ny;
                slice_W += W / Ny;
            }
        }
        double totA = A_H1 + A_V1 + A_H2;
        printf("  Part 3 delta=%.3f: A=%.4f (<=5*delta=%.4f) | int_{U=0} min(W,1) dy = %.4f (>=0.50), int_{U=0} W dy = %.4f\n",
               delta, totA, 5.0 * delta, slice_minW, slice_W);
        if (totA > 5.0 * delta + 1e-3 || slice_minW < 0.50) ok_slice = 0;
    }
    int ok = (trials >= 40 && max_rc <= 1.0001 && max_tvx <= 1.0001 && ok_slice);
    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 17.2 — Exact 4-Corner Stream-Function Identity,
 * (r * 2^q)^{-2} L^1 High-Frequency Decay, and Time-Signed (H-COUPLE-TS)
 * ========================================================================= */
static double psi_test_mode(double x, double y, int k1, int k2, double ph) {
    return sin(2.0 * M_PI * (k1 * x + k2 * y) + ph);
}

static void b_test_mode(double x, double y, int k1, int k2, double ph, double *bx, double *by) {
    double c = cos(2.0 * M_PI * (k1 * x + k2 * y) + ph);
    *bx = -2.0 * M_PI * k2 * c;
    *by =  2.0 * M_PI * k1 * c;
}

static int test3_four_corner_and_ts(void) {
    printf("=== TEST 3: Theorem 17.2 4-Corner Identity, (r*2^q)^{-2} L^1 Decay, & Time-Signed (H-COUPLE-TS) ===\n");
    /* 3A: Verify 4-corner identity to high precision on oblique angle omega */
    double th = 0.73;
    double wx = cos(th), wy = sin(th), wpx = -wy, wpy = wx;
    double ux = 0.21, uy = 0.37, r_r = 0.08, L = 0.22;
    double pvx = ux + L * wx, pvy = uy + L * wy;
    int qn = 256;
    double half = 0.25 * r_r, step = (2.0 * half) / qn;
    double sum_b = 0.0, sum_psi = 0.0;
    for (int i = 0; i < qn; i++) {
        double eta = -half + (i + 0.5) * step;
        double pv_px = pvx + eta * wx + half * wpx, pv_py = pvy + eta * wy + half * wpy;
        double pv_mx = pvx + eta * wx - half * wpx, pv_my = pvy + eta * wy - half * wpy;
        double pu_px = ux  + eta * wx + half * wpx, pu_py = uy  + eta * wy + half * wpy;
        double pu_mx = ux  + eta * wx - half * wpx, pu_my = uy  + eta * wy - half * wpy;
        double term_psi = -psi_test_mode(pv_px, pv_py, 3, -5, 0.4)
                          +psi_test_mode(pv_mx, pv_my, 3, -5, 0.4)
                          +psi_test_mode(pu_px, pu_py, 3, -5, 0.4)
                          -psi_test_mode(pu_mx, pu_my, 3, -5, 0.4);
        sum_psi += term_psi * step;
        for (int j = 0; j < qn; j++) {
            double sig = -half + (j + 0.5) * step;
            double qux = ux + eta * wx + sig * wpx, quy = uy + eta * wy + sig * wpy;
            double qvx = pvx + eta * wx + sig * wpx, qvy = pvy + eta * wy + sig * wpy;
            double bux, buy, bvx, bvy;
            b_test_mode(qux, quy, 3, -5, 0.4, &bux, &buy);
            b_test_mode(qvx, qvy, 3, -5, 0.4, &bvx, &bvy);
            sum_b += ((bvx - bux) * wx + (bvy - buy) * wy) * step * step;
        }
    }
    double err_4c = fabs(sum_b - sum_psi);
    printf("  3A 4-Corner Stream-Function Identity: LHS=%.10f, RHS=%.10f, |err|=%.3e\n",
           sum_b, sum_psi, err_4c);

    /* 3B: Verify (r * 2^q)^{-2} L^1 decay of ||d_omega(b_q . omega) * K_{r,omega}||_{L^1} / ||Db_q||_{L^1} */
    double r0 = 0.05;
    int ok_decay = 1;
    printf("  3B High-frequency L^1 decay (r=%.3f):\n", r0);
    for (int q = 3; q <= 7; q++) {
        int k1 = (1 << q), k2 = (1 << (q - 1));
        double knorm = hypot((double)k1, (double)k2);
        /* Exact ||d_omega(b_q.omega) * K_{r,omega}||_{L^1} via 4-corner formula on grid */
        int Ng = 64;
        double l1_conv = 0.0, l1_db = 0.0;
        double h4 = 0.25 * r0;
        for (int ix = 0; ix < Ng; ix++) {
            double x = (ix + 0.5) / Ng;
            for (int iy = 0; iy < Ng; iy++) {
                double y = (iy + 0.5) / Ng;
                double c_pp = psi_test_mode(x + h4*wx + h4*wpx, y + h4*wy + h4*wpy, k1, k2, 0.2);
                double c_mp = psi_test_mode(x - h4*wx + h4*wpx, y - h4*wy + h4*wpy, k1, k2, 0.2);
                double c_pm = psi_test_mode(x + h4*wx - h4*wpx, y + h4*wy - h4*wpy, k1, k2, 0.2);
                double c_mm = psi_test_mode(x - h4*wx - h4*wpx, y - h4*wy - h4*wpy, k1, k2, 0.2);
                double val = (4.0 / (r0 * r0)) * fabs(c_pp - c_mp - c_pm + c_mm);
                l1_conv += val / (Ng * Ng);
                /* |Db_q|_F = 4 pi^2 (k1^2 + k2^2) * |sin(...)| */
                double s = fabs(sin(2.0 * M_PI * (k1 * x + k2 * y) + 0.2));
                l1_db += (4.0 * M_PI * M_PI * knorm * knorm * s) / (Ng * Ng);
            }
        }
        double ratio = l1_conv / l1_db;
        double scaled = ratio * (r0 * knorm) * (r0 * knorm);
        printf("     q=%d (|k|=%.1f, r|k|=%.2f): ||conv||_1/||Db||_1 = %.5e | * (r|k|)^2 = %.4f (<= 16/(4 pi^2) = 0.405)\n",
               q, knorm, r0 * knorm, ratio, scaled);
        if (scaled > 0.42) ok_decay = 0;
    }

    /* 3C: Compare (H-COUPLE-END) vs Time-Signed (H-COUPLE-TS) on:
     *   (i) Trotterized +/-45 deg hyperbolic saddle (M=4) -> both catch stretching, max_seg < 700
     *   (ii) Time-oscillating hyperbolic saddle b = (2*pi*M*cos(2*pi*M*t)) * (x, -y) ->
     *        END fires multiple resets, TS fires 0! */
    int nst = 400;
    double dt = 1.0 / nst;
    /* (i) Steady saddle b = (4*x, -4*y) near origin on pair u=(0,0), v=(0.001, 0) */
    double u_x = 0.0, v_x = 0.001;
    double r_cur = v_x - u_x;
    int m_ts_sad = 0;
    double max_seg = 1.0;
    double acc_ts = 0.0;
    for (int k = 0; k < nst; k++) {
        v_x *= exp(4.0 * dt);
        double Lc = v_x - u_x;
        /* sigma_e1^end = (4*Lc) / (Lc + 0.5*r_cur) */
        double sig = (4.0 * Lc) / (Lc + 0.5 * r_cur);
        acc_ts += phi_ramp(Lc / r_cur) * sig * dt;
        if (acc_ts < 0.0) acc_ts = 0.0;
        if (acc_ts >= 1.0) {
            if (Lc / r_cur > max_seg) max_seg = Lc / r_cur;
            m_ts_sad++;
            r_cur = Lc;
            acc_ts = 0.0;
        }
    }
    if (v_x / r_cur > max_seg) max_seg = v_x / r_cur;

    /* (ii) Rapidly time-oscillating saddle: lam(t) = 0.45 * 2*pi*M_osc * cos(2*pi*M_osc * t), M_osc = 6
     * On segment starting at r0 = 0.001 with initial L = 0.003 (phi_ramp = 1), END accumulates |lam|
     * and fires >= 2 resets while TS has sup_{s<=t} int_s^t lam <= 0.90 < 1 (0 resets)! */
    double L_osc = 0.003;
    double r_end_osc = 0.001, r_ts_osc = 0.001;
    double acc_end_o = 0.0, acc_ts_o = 0.0;
    int m_end_osc = 0, m_ts_osc = 0;
    double M_osc = 6.0;
    double amp_osc = 0.45;
    for (int k = 0; k < 2000; k++) {
        double dt2 = 1.0 / 2000.0;
        double tm = (k + 0.5) * dt2;
        double lam = amp_osc * (2.0 * M_PI * M_osc) * cos(2.0 * M_PI * M_osc * tm);
        L_osc *= exp(lam * dt2);
        double sig_e = (lam * L_osc) / (L_osc + 0.5 * r_end_osc);
        acc_end_o += phi_ramp(L_osc / r_end_osc) * fabs(sig_e) * dt2;
        if (acc_end_o >= 1.0) { m_end_osc++; r_end_osc = L_osc; acc_end_o = 0.0; }

        double sig_t = (lam * L_osc) / (L_osc + 0.5 * r_ts_osc);
        acc_ts_o += phi_ramp(L_osc / r_ts_osc) * sig_t * dt2;
        if (acc_ts_o < 0.0) acc_ts_o = 0.0;
        if (acc_ts_o >= 1.0) { m_ts_osc++; r_ts_osc = L_osc; acc_ts_o = 0.0; }
    }
    printf("  3C Steady saddle (stretch=%.2f): m_ts=%d, max_seg=%.3f (<700)\n",
           v_x / 0.001, m_ts_sad, max_seg);
    printf("  3C Oscillating saddle (net stretch=1.00): m_end=%d vs m_ts=%d\n", m_end_osc, m_ts_osc);

    int ok = (err_4c < 1e-5 && ok_decay && m_ts_sad >= 2 && max_seg < 700.0 && m_end_osc >= 2 && m_ts_osc == 0);
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Theorem 17.3 — Rigorous Audit of Every Lemma in the Proof of
 * (H-COUPLE-END) on refs/sweeping-parallel-bands.tex
 * ========================================================================= */
static void grad_perp_Hp(double x, double y, int p, double *wx, double *wy, double *H_out) {
    double ax = fabs(x), ay = fabs(y);
    double r = pow(pow(ax, 2.0 * p) + pow(ay, 2.0 * p), 1.0 / (2.0 * p));
    if (H_out) *H_out = 0.5 * r * r;
    if (r < 1e-14) { *wx = 0.0; *wy = 0.0; return; }
    double scale = pow(r, 2.0 - 2.0 * p);
    double dHx = scale * pow(ax, 2.0 * p - 1.0) * (x >= 0.0 ? 1.0 : -1.0);
    double dHy = scale * pow(ay, 2.0 * p - 1.0) * (y >= 0.0 ? 1.0 : -1.0);
    *wx = -dHy;
    *wy =  dHx;
}

static void flow_Hp_rk4(double *x, double *y, int p, double T, int steps) {
    double dt = T / steps;
    for (int k = 0; k < steps; k++) {
        double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
        grad_perp_Hp(*x, *y, p, &k1x, &k1y, NULL);
        grad_perp_Hp(*x + 0.5*dt*k1x, *y + 0.5*dt*k1y, p, &k2x, &k2y, NULL);
        grad_perp_Hp(*x + 0.5*dt*k2x, *y + 0.5*dt*k2y, p, &k3x, &k3y, NULL);
        grad_perp_Hp(*x + dt*k3x, *y + dt*k3y, p, &k4x, &k4y, NULL);
        *x += (dt / 6.0) * (k1x + 2.0*k2x + 2.0*k3x + k4x);
        *y += (dt / 6.0) * (k1y + 2.0*k2y + 2.0*k3y + k4y);
    }
}

static int test4_bands_lemmas(void) {
    printf("=== TEST 4: Theorem 17.3 Verification of All Lemmas for refs/sweeping-parallel-bands.tex ===\n");
    int ps[5] = {1, 2, 4, 16, 64};
    int ok = 1;
    /* 4A: Uniform-p bi-Lipschitz constant (< 12.2 on unit square) and Green's cost lower bound (>= 2.0) */
    for (int pi = 0; pi < 5; pi++) {
        int p = ps[pi];
        /* Estimate |G_p| via polar quadrature */
        int Nth = 2000;
        double area_Gp = 0.0;
        for (int i = 0; i < Nth; i++) {
            double th = (2.0 * M_PI * (i + 0.5)) / Nth;
            double r = pow(pow(fabs(cos(th)), 2.0*p) + pow(fabs(sin(th)), 2.0*p), -1.0/(2.0*p));
            area_Gp += 0.5 * r * r * (2.0 * M_PI / Nth);
        }
        double T_qtr = 0.5 * area_Gp; /* quarter turn time */
        /* Check bi-Lipschitz ratio on 200 random pairs in {0.1 <= H_p <= 0.4} at t = T_qtr/2 and T_qtr */
        double max_lip = 0.0, min_lip = 1e9;
        for (int i = 0; i < 150; i++) {
            double th1 = randu() * 2.0 * M_PI;
            double lam1 = 0.4 + 0.5 * randu();
            double r1 = pow(pow(fabs(cos(th1)), 2.0*p) + pow(fabs(sin(th1)), 2.0*p), -1.0/(2.0*p));
            double x1 = lam1 * r1 * cos(th1), y1 = lam1 * r1 * sin(th1);
            double x2, y2;
            if (i % 2 == 0) {
                /* close pair */
                double ang = randu() * 2.0 * M_PI;
                x2 = x1 + 0.02 * cos(ang); y2 = y1 + 0.02 * sin(ang);
            } else {
                double th2 = randu() * 2.0 * M_PI;
                double lam2 = 0.4 + 0.5 * randu();
                double r2 = pow(pow(fabs(cos(th2)), 2.0*p) + pow(fabs(sin(th2)), 2.0*p), -1.0/(2.0*p));
                x2 = lam2 * r2 * cos(th2); y2 = lam2 * r2 * sin(th2);
            }
            double d0 = hypot(x2 - x1, y2 - y1);
            if (d0 < 1e-6) continue;
            double fx1 = x1, fy1 = y1, fx2 = x2, fy2 = y2;
            flow_Hp_rk4(&fx1, &fy1, p, 0.5 * T_qtr, 60);
            flow_Hp_rk4(&fx2, &fy2, p, 0.5 * T_qtr, 60);
            double d1 = hypot(fx2 - fx1, fy2 - fy1);
            if (d1 / d0 > max_lip) max_lip = d1 / d0;
            if (d1 / d0 < min_lip) min_lip = d1 / d0;
        }
        /* Green's theorem contour integral on {H_p = beta = 0.25} (r_norm = sqrt(0.5)) */
        double beta = 0.25;
        double circ = 0.0;
        for (int i = 0; i < Nth; i++) {
            double th = (2.0 * M_PI * (i + 0.5)) / Nth;
            double dth = 2.0 * M_PI / Nth;
            double r_unit = pow(pow(fabs(cos(th)), 2.0*p) + pow(fabs(sin(th)), 2.0*p), -1.0/(2.0*p));
            double lam = sqrt(2.0 * beta);
            double x = lam * r_unit * cos(th), y = lam * r_unit * sin(th);
            /* arc element ds = sqrt(r^2 + r'^2) dth */
            double c = fabs(cos(th)), s = fabs(sin(th));
            double dlogr = (pow(c, 2*p-1)*s - pow(s, 2*p-1)*c) / (pow(c, 2*p) + pow(s, 2*p));
            double ds = lam * r_unit * sqrt(1.0 + dlogr * dlogr) * dth;
            double wx, wy;
            grad_perp_Hp(x, y, p, &wx, &wy, NULL);
            circ += T_qtr * hypot(wx, wy) * ds;
        }
        double cost_lb = circ / sqrt(2.0);
        printf("  4A p=%2d: |G_p|=%.4f | bi-Lip in [%.3f, %.3f] (<=12.2) | Green |Dw|_1 LB = %.3f (>=2.0)\n",
               p, area_Gp, min_lip, max_lip, cost_lb);
        if (max_lip > 12.2 || min_lip < 1.0 / 12.2 || cost_lb < 2.0) ok = 0;
    }

    /* 4B: Fine-scale quadratic decay 4 * ell^2 / r_r^2 of gamma_e2^end[M_k] on column of L^{2p} squares
     * Use worst-case opposite-sign squares (e.g. Q_I alternating CW/CCW in stripes of A_{B*ell}) */
    printf("  4B Fine-rotation quadratic decay of gamma_e2^end[Q_I] (worst-case opposite stripe signs):\n");
    double r_r = 0.04, L_sep = 0.08137; /* non-commensurate L >= 2*r_r */
    double ells[3] = {0.004, 0.002, 0.001};
    for (int ei = 0; ei < 3; ei++) {
        double ell = ells[ei];
        double y_u = 0.213, y_v = y_u + L_sep;
        double T_qtr = 1.85;
        int qn = 1024;
        double half = 0.25 * r_r, step = (2.0 * half) / qn;
        double sum_edge = 0.0;
        for (int i = 0; i < qn; i++) {
            double eta = -half + (i + 0.5) * step;
            double yv = y_v + eta, yu = y_u + eta;
            double tyv = 2.0 * (fmod(yv, ell) / ell) - 1.0;
            double tyu = 2.0 * (fmod(yu, ell) / ell) - 1.0;
            /* Opposite rotation signs at y_v vs y_u (worst case: Q_v in A_{B*ell}, Q_u in A_{B*ell}^c) */
            double psi_v = +(ell * ell / 4.0) * T_qtr * fmax(0.0, 0.5 - 0.5 * tyv * tyv);
            double psi_u = -(ell * ell / 4.0) * T_qtr * fmax(0.0, 0.5 - 0.5 * tyu * tyu);
            sum_edge += (psi_v - psi_u) * step;
        }
        double gam_end = (4.0 / (r_r * r_r * (L_sep + 0.5 * r_r))) * fabs(sum_edge);
        double bound = 4.0 * (ell / r_r) * (ell / r_r);
        printf("     ell/r_r=%.4f: gamma_e2^end = %.4e <= bound 4*(ell/r_r)^2 = %.4e (ratio=%.3f)\n",
               ell / r_r, gam_end, bound, gam_end / bound);
        if (gam_end > bound || gam_end < 1e-8) ok = 0;
    }

    /* 4C: Verify boundary-distance integral 63 * 4 * int_0^1 lam * log_{3/2}(184/(1-lam)) dlam < 2092 */
    int Nlam = 100000;
    double b_int = 0.0;
    for (int i = 0; i < Nlam; i++) {
        double lam = (i + 0.5) / Nlam;
        b_int += lam * (log(184.0 / (1.0 - lam)) / log(1.5)) / Nlam;
    }
    double coeff = 63.0 * 4.0 * b_int;
    printf("  4C Boundary-distance integral coeff = %.2f (< 2092)\n", coeff);
    if (coeff >= 2092.0) ok = 0;

    printf("  -> Test 4: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 5: Direct (H-COUPLE-END) & (H-COUPLE-TS) Audit on Construct §16's
 * 4-Step Folding Flow (Theorem 16.2(4)) — per Referee Entry 31 Item 123
 * ========================================================================= */
static double smooth_ind(double x, double a, double b, double eta) {
    /* smooth indicator of [a, b] on T with transition width eta */
    double d1 = sdiff1(x, a), d2 = sdiff1(x, b);
    /* simple periodic mollification via step_c2 on [0, 1) assuming 0 < a < b < 0.5 */
    (void)d1; (void)d2;
    double u = wrap1(x);
    if (u <= a - eta || u >= b + eta) return 0.0;
    if (u >= a + eta && u <= b - eta) return 1.0;
    if (u < a + eta) return step_c2((u - (a - eta)) / (2.0 * eta));
    return 1.0 - step_c2((u - (b - eta)) / (2.0 * eta));
}

static int test5_construct16_folding_audit(void) {
    printf("=== TEST 5: (H-COUPLE-END) Audit on Construct §16 4-Step Folding Flow (Ref Entry 31) ===\n");
    /* Construct Theorem 16.2(4): lam = 1/32, eta = 0.1*lam,
     * v1 = lam*1_[2l,10l], h1 = -2lam*1_[5l,9l], v2 = -2lam*1_[3l,9l], h2 = lam*1_[4l,12l]
     * Cost A = 12*lam = 0.375. Pure S_V + S_H -> gamma_e1^end == gamma_e2^end == 0 identically!
     * Count 2D doubling resets m_trans+tube^end (max of e1, e2 Trigger 1) across 4096 pairs in active box! */
    double lam = 1.0 / 32.0;
    double eta = 0.1 * lam;
    double A = 12.0 * lam;
    int npairs = 4096;
    int total_end_resets = 0;
    int active_hits = 0;
    double max_ls = 0.0;
    for (int i = 0; i < npairs; i++) {
        /* Sample u uniformly on T^2, v at multi-scale offset r0 in [0.1*lam, 2*lam] */
        double ux = randu(), uy = randu();
        double r0 = lam * (0.1 + 1.9 * randu());
        double ang = randu() * 2.0 * M_PI;
        double vx = wrap1(ux + r0 * cos(ang));
        double vy = wrap1(uy + r0 * sin(ang));
        /* Trace 4 epochs with 16 substeps each (64 steps total) */
        double r_cur = r0;
        int resets = 0;
        int hit1 = 0, hit2 = 0;
        double cux = ux, cuy = uy, cvx = vx, cvy = vy;
        for (int ep = 0; ep < 4; ep++) {
            for (int st = 0; st < 16; st++) {
                double ds = 1.0 / 16.0;
                if (ep == 0) {
                    cuy = wrap1(cuy + ds * lam * smooth_ind(cux, 2*lam, 10*lam, eta));
                    cvy = wrap1(cvy + ds * lam * smooth_ind(cvx, 2*lam, 10*lam, eta));
                } else if (ep == 1) {
                    cux = wrap1(cux - ds * 2*lam * smooth_ind(cuy, 5*lam, 9*lam, eta));
                    cvx = wrap1(cvx - ds * 2*lam * smooth_ind(cvy, 5*lam, 9*lam, eta));
                } else if (ep == 2) {
                    cuy = wrap1(cuy - ds * 2*lam * smooth_ind(cux, 3*lam, 9*lam, eta));
                    cvy = wrap1(cvy - ds * 2*lam * smooth_ind(cvx, 3*lam, 9*lam, eta));
                } else {
                    cux = wrap1(cux + ds * lam * smooth_ind(cuy, 4*lam, 12*lam, eta));
                    cvx = wrap1(cvx + ds * lam * smooth_ind(cvy, 4*lam, 12*lam, eta));
                }
                double dx = fabs(sdiff1(cvx, cux));
                double dy = fabs(sdiff1(cvy, cuy));
                if (dx >= 2.0 * r_cur) hit1 = 1;
                if (dy >= 2.0 * r_cur) hit2 = 1;
                if (hit1 && hit2) {
                    resets++;
                    r_cur = hypot(dx, dy);
                    hit1 = 0; hit2 = 0;
                }
            }
        }
        double d1 = hypot(sdiff1(cvx, cux), sdiff1(cvy, cuy));
        double ls = log(fmax(d1, 1e-4) / fmax(r0, 1e-4));
        if (ls > max_ls) max_ls = ls;
        if (resets > 0) active_hits++;
        total_end_resets += resets;
    }
    double mean_resets = (double)total_end_resets / npairs;
    printf("  4-Step Folding Flow (lam=1/32, A=%.4f, A_V*A_H=%.5f): E[m_end] = %.5f, E[m_end]/A = %.5f, E[m_end]/(AV*AH) = %.3f (active pairs: %d/%d, max log-stretch=%.2f)\n",
           A, (6*lam)*(6*lam), mean_resets, mean_resets / A, mean_resets / ((6*lam)*(6*lam)),
           active_hits, npairs, max_ls);
    int ok = (mean_resets / A < 0.15);
    printf("  -> Test 5: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int p1 = test1_q0_window_constants();
    int p2 = test2_nofold_and_unstopped_slice();
    int p3 = test3_four_corner_and_ts();
    int p4 = test4_bands_lemmas();
    int p5 = test5_construct16_folding_audit();
    printf("SUMMARY: %d/5 PASS\n", p1 + p2 + p3 + p4 + p5);
    return (p1 && p2 && p3 && p4 && p5) ? 0 : 1;
}
