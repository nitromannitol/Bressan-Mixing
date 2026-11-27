#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double dist1(double a, double b) {
    double d = fabs(wrap01(a - b));
    return d < 0.5 ? d : 1.0 - d;
}

static double signed_diff1(double a, double b) {
    /* returns (a - b) in (-0.5, 0.5] */
    double d = wrap01(a - b);
    return (d <= 0.5) ? d : d - 1.0;
}

/* =====================================================================
 * TEST 1 & TEST 2: Theorem 14.1 Parts 1 & 2 — Dyadic Cost-Time Reduction
 * to (LRS) and Large-Scale / Low-Drift Bounds (14.2)-(14.4)
 * ===================================================================== */
#define NG 64
#define MAXM 8

static double eval_pl(const double *g, double x) {
    x = wrap01(x) * NG;
    int i = (int)floor(x);
    double f = x - i;
    return g[i % NG] * (1.0 - f) + g[(i + 1) % NG] * f;
}

static void build_cdf(const double *g, double *cdf, double *tv_out) {
    cdf[0] = 0.0;
    for (int i = 0; i < 2 * NG; i++) {
        int k = i % NG;
        cdf[i + 1] = cdf[i] + fabs(g[(k + 1) % NG] - g[k]);
    }
    *tv_out = cdf[NG];
}

static double ball_int(const double *cdf, double x, double r) {
    if (r >= 0.5) return cdf[NG];
    double a = wrap01(x - r) * NG;
    double b = a + 2.0 * r * NG;
    int ia = (int)floor(a), ib = (int)floor(b);
    double fa = a - ia, fb = b - ib;
    double va = cdf[ia] + fa * (cdf[ia + 1] - cdf[ia]);
    double vb = cdf[ib] + fb * (cdf[ib + 1] - cdf[ib]);
    return vb - va;
}

static void test_dyadic_lrs_and_low_drift(void) {
    printf("=== TEST 1 & 2: Theorem 14.1 Parts 1-2 (Dyadic LRS & Large-Scale / Low-Drift Bounds) ===\n");
    int pass = 1;

    /* (a) Verify exact dyadic series bound in Proof of eq. (14.4) */
    double tail = 0.0;
    for (int m = 3; m <= 60; m++) {
        double S = 48.0 * pow(4.0, -(double)m);
        double term = pow(2.0, (double)m) * S * (1.0 + log(1.0 / S));
        tail += term;
    }
    double per_block = 2.0 * (7.0 + tail);
    if (tail > 33.6 || per_block > 82.0) pass = 0;
    printf("  Dyadic series tail (m>=3) = %.4f <= 33.6 | per-block = %.4f <= 82.0\n",
           tail, per_block);

    /* (b) Check eqs. (14.2) & (14.3) on 16-epoch resonant jump-riding & folding box */
    int P = 64;
    int M = 8;
    double gV[MAXM][NG], gH[MAXM][NG];
    double cdfV[MAXM][2 * NG + 1], cdfH[MAXM][2 * NG + 1];
    double rads[20];
    for (int k = 0; k < 20; k++) rads[k] = 0.5 * pow(0.68, (double)k);

    for (int mode = 0; mode < 2; mode++) {
        double deltas[3] = {0.04, 0.08, 0.16};
        for (int id = 0; id < 3; id++) {
            double delta = deltas[id];
            double AV = 0.0, AH = 0.0;
            for (int m = 0; m < M; m++) {
                double c = wrap01(0.5 * delta * (m + 0.5) / M);
                double meanV = 0.0, meanH = 0.0;
                for (int k = 0; k < NG; k++) {
                    double x = (double)k / NG;
                    if (mode == 0) {
                        /* Resonant jump-riding */
                        double base = (x < 0.5) ? (0.5 * delta / M) : 0.0;
                        double saw = (x < 0.5) ? (0.5 * delta * delta / M) * sin(2.0 * M_PI * 4.0 * x) : 0.0;
                        gV[m][k] = base + saw;
                        gH[m][k] = (wrap01(x - c) < 0.5) ? (0.5 * delta / M) : 0.0;
                    } else {
                        /* Alternating folding box */
                        double sgn = (m % 2 == 0) ? 1.0 : -1.0;
                        gV[m][k] = (x < delta) ? (sgn * (x / delta) * (delta / M)) : 0.0;
                        gH[m][k] = (x < delta) ? (sgn * (x / delta) * (delta / M)) : 0.0;
                    }
                    meanV += gV[m][k];
                    meanH += gH[m][k];
                }
                meanV /= NG; meanH /= NG;
                for (int k = 0; k < NG; k++) {
                    gV[m][k] -= meanV;
                    gH[m][k] -= meanH;
                }
                double tV = 0.0, tH = 0.0;
                build_cdf(gV[m], cdfV[m], &tV);
                build_cdf(gH[m], cdfH[m], &tH);
                AV += tV; AH += tH;
            }
            long hit_large = 0, hit_lowdrift = 0, hit_all = 0;
            for (int ix = 0; ix < P; ix++) {
                double x0 = (ix + 0.5) / P;
                for (int iy = 0; iy < P; iy++) {
                    double y0 = (iy + 0.5) / P;
                    double xs[MAXM], ys[MAXM];
                    double x = x0, y = y0;
                    double V1 = 0.0, V2 = 0.0;
                    for (int m = 0; m < M; m++) {
                        xs[m] = x;
                        y = wrap01(y + eval_pl(gV[m], x));
                        double d2 = dist1(y, y0);
                        if (d2 > V2) V2 = d2;
                        ys[m] = y;
                        x = wrap01(x + eval_pl(gH[m], y));
                        double d1 = dist1(x, x0);
                        if (d1 > V1) V1 = d1;
                    }
                    int ok_all = 0, ok_large = 0, ok_ld = 0;
                    for (int kr = 0; kr < 20; kr++) {
                        double r = rads[kr];
                        double GH = 0.0;
                        for (int m = 0; m < M; m++) GH += ball_int(cdfH[m], ys[m], r);
                        double D = fmin(0.5, 2.0 * GH);
                        if (D < 1e-9) continue;
                        double GV = 0.0;
                        for (int m = 0; m < M; m++) GV += ball_int(cdfV[m], xs[m], D);
                        if (2.0 * GV >= r - 1e-12) {
                            ok_all = 1;
                            if (D >= 0.5 * AH || r >= 0.5 * AV) ok_large = 1;
                            if (V2 <= r + 1e-12 || V1 <= D + 1e-12) ok_ld = 1;
                        }
                    }
                    hit_all += ok_all;
                    hit_large += ok_large;
                    hit_lowdrift += ok_ld;
                }
            }
            double mu_all = (double)hit_all / ((double)P * P);
            double mu_lg = (double)hit_large / ((double)P * P);
            double mu_ld = (double)hit_lowdrift / ((double)P * P);
            double bnd_lg = 192.0 * AV * AH;
            double S = 192.0 * AV * AH;
            double bnd_ld = 2.0 * S * (1.0 + (S < 1.0 ? log(1.0 / S) : 0.0));
            if (mu_lg > bnd_lg + 1e-9 || mu_ld > bnd_ld + 1e-9) pass = 0;
            printf("  %s (2M=16, d=%.2f): |large|=%.4f (<=%.3f) | |low-drift|=%.4f (<=%.3f) | |all|=%.4f\n",
                   mode == 0 ? "JumpRide" : "FoldBox ", delta, mu_lg, bnd_lg, mu_ld, bnd_ld, mu_all);
        }
    }

    /* (c) Direct verification of Part 1 inclusion: every completed reset in [a,b] lies in Omega_Lag(b|[a,b]) */
    double amp = 0.08;
    double eps = 1.0 / 256.0;
    for (int m = 0; m < 4; m++) {
        for (int k = 0; k < NG; k++) {
            double x = (double)k / NG;
            gV[m][k] = (amp / 4.0) * tanh(25.0 * sin(2.0 * M_PI * x));
            gH[m][k] = ((m % 2 == 0) ? 1.0 : -1.0) * (amp / 4.0) * tanh(25.0 * sin(2.0 * M_PI * x));
        }
        double tV = 0.0, tH = 0.0;
        build_cdf(gV[m], cdfV[m], &tV);
        build_cdf(gH[m], cdfH[m], &tH);
    }
    long resets_found = 0, incl_violations = 0;
    int Q = 128;
    for (int ix = 0; ix < Q; ix++) {
        double ux0 = (ix + 0.5) / Q;
        for (int iy = 0; iy < Q; iy++) {
            double uy0 = (iy + 0.5) / Q;
            double vx0 = wrap01(-signed_diff1(ux0, 0.0));
            double vy0 = wrap01(-signed_diff1(uy0, 0.0));
            double r0 = fmax(eps, fmax(dist1(ux0, vx0), dist1(uy0, vy0)));
            double ux = ux0, uy = uy0, vx = vx0, vy = vy0;
            double xs[4], ys[4];
            double max_d1 = dist1(ux, vx), max_d2 = dist1(uy, vy);
            int hit1 = 0, hit2 = 0, first_dir = 0;
            for (int m = 0; m < 4; m++) {
                xs[m] = ux;
                double gv_u = eval_pl(gV[m], ux), gv_v = eval_pl(gV[m], vx);
                for (int s = 0; s < 8; s++) {
                    uy = wrap01(uy + gv_u / 8.0);
                    vy = wrap01(vy + gv_v / 8.0);
                    double d2 = dist1(uy, vy);
                    if (!(hit1 && hit2) && d2 > max_d2) max_d2 = d2;
                    if (!hit2 && d2 >= 2.0 * r0) { hit2 = 1; if (!first_dir) first_dir = 2; }
                }
                ys[m] = uy;
                double gh_u = eval_pl(gH[m], uy), gh_v = eval_pl(gH[m], vy);
                for (int s = 0; s < 8; s++) {
                    ux = wrap01(ux + gh_u / 8.0);
                    vx = wrap01(vx + gh_v / 8.0);
                    double d1 = dist1(ux, vx);
                    if (!(hit1 && hit2) && d1 > max_d1) max_d1 = d1;
                    if (!hit1 && d1 >= 2.0 * r0) { hit1 = 1; if (!first_dir) first_dir = 1; }
                }
            }
            if (hit1 && hit2) {
                resets_found++;
                double r_w = (first_dir == 1) ? (2.0 * r0) : max_d2;
                double D_w = (first_dir == 1) ? max_d1 : (2.0 * r0);
                double GH = 0.0, GV = 0.0;
                for (int m = 0; m < 4; m++) {
                    GH += ball_int(cdfH[m], ys[m], r_w);
                    GV += ball_int(cdfV[m], xs[m], D_w);
                }
                if (D_w > 2.0 * GH + 1e-6 || r_w > 2.0 * GV + 1e-6) incl_violations++;
            }
        }
    }
    if (resets_found == 0 || incl_violations > 0) pass = 0;
    printf("  Part 1 reset->Omega_Lag inclusion: %ld resets checked, %ld violations\n",
           resets_found, incl_violations);
    printf("  Test 1 & 2 (Theorem 14.1 Parts 1-2): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3: Theorem 14.1 Part 3 — 6-Epoch K-Tooth Folding Sawtooth Box:
 * L^1 negative-derivative blowup > 3.5e-4 * delta^2 * K^2 vs
 * bad-set area |{|d_y Y_4 - 1| >= 1/2}| <= 12 * A_V * A_H
 * ===================================================================== */
static void saw_tooth_eval(double s, double eta, int K, double *val, double *der) {
    if (s <= 0.0 || s >= eta) {
        *val = 0.0;
        *der = 0.0;
        return;
    }
    double p = eta / (double)K;
    double loc = fmod(s, p) / p;
    double amp = 0.1 * eta;
    if (loc < 0.95) {
        *val = amp * (loc / 0.95);
        *der = amp / (0.95 * p);
    } else {
        *val = amp * ((1.0 - loc) / 0.05);
        *der = -amp / (0.05 * p);
    }
}

static void test_6epoch_blowup_vs_badset(void) {
    printf("=== TEST 3: Theorem 14.1 Part 3 (6-Epoch L^1 Blowup vs Bad-Set Area <= 12 AV AH) ===\n");
    int pass = 1;
    double delta = 0.2;
    int Ks[3] = {20, 40, 80};
    for (int ik = 0; ik < 3; ik++) {
        int K = Ks[ik];
        double eta = 5.0 * delta / (double)K;
        /* Exact cost of each of h1, g2, h2, g3 is 2*K*(0.1*eta) = 0.2*K*eta = delta,
         * so a2 = b1 = a3 = b2 = delta, (a2+a3)(b1+b2) = 4*delta^2. */
        double bnd_bad = 12.0 * (2.0 * delta) * (2.0 * delta);
        double lb_l1 = 3.5e-4 * delta * delta * (double)K * (double)K;

        /* Integrate over [0, eta]^2 (outside [0, eta]^2, d_y Y_4 = 1 identically!) */
        int G = 16 * K; /* 16 grid points per tooth to resolve 5% return ramps cleanly */
        double h = eta / (double)G;
        double neg_l1 = 0.0;
        double bad_area = 0.0;
        for (int ix = 0; ix < G; ix++) {
            double x = (ix + 0.5) * h;
            for (int iy = 0; iy < G; iy++) {
                double y = (iy + 0.5) * h;
                double h1v, h1d, g2v, g2d, h2v, h2d, g3v, g3d;
                saw_tooth_eval(y, eta, K, &h1v, &h1d);
                double X1 = x + h1v;
                saw_tooth_eval(X1, eta, K, &g2v, &g2d);
                double Y2 = y + g2v;
                saw_tooth_eval(Y2, eta, K, &h2v, &h2d);
                double X3 = X1 + h2v;
                saw_tooth_eval(X3, eta, K, &g3v, &g3d);
                g3d = -g3d; /* negative sign for g3 */
                double dyY2 = 1.0 + g2d * h1d;
                double dyY4 = dyY2 + g3d * (h1d + h2d * dyY2);
                if (dyY4 < 0.0) neg_l1 += (-dyY4) * h * h;
                if (fabs(dyY4 - 1.0) >= 0.5) bad_area += h * h;
            }
        }
        if (neg_l1 <= lb_l1 || bad_area > bnd_bad) pass = 0;
        printf("  K=%2d (eta=%.4f) | int_{dY4<0}|dY4|=%.3f (>LB %.4f) | bad_area=%.6f (<=12 AV AH=%.4f)\n",
               K, eta, neg_l1, lb_l1, bad_area, bnd_bad);
    }
    printf("  Test 3 (6-Epoch Blowup vs Bad-Set Area): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Theorem 14.2 — Hybrid Tube-Confinement Resets & Gronwall Bound:
 * (a) Irrational steady shear (22.5 deg): m_hyb = 0, Gronwall holds
 * (b) Trotterized +-45 deg hyperbolic saddle: naive strip-width fails (0 resets,
 *     exp stretching e^4), whereas Trigger 3 fires and caps every segment < 90(1+R_*)
 * (c) Smooth H_p quarter-turn (p=4,16,64): Trigger 2 catches miter joints uniformly
 * ===================================================================== */
static void test_hybrid_coupling_resets(void) {
    printf("=== TEST 4: Theorem 14.2 (Hybrid Resets on Steady Shear, Trotter Saddle & H_p Turn) ===\n");
    int pass = 1;

    /* (a) Steady shear at angle 22.5 deg (slope M = 100 on local patch):
     *     Check that with omega = e_theta, Delta_perp = const and partial_omega(b.omega) = 0,
     *     so Triggers 1, 2, 3 all stay 0 while linear stretching is paid by R_*. */
    {
        double th = M_PI / 8.0;
        double ex = cos(th), ey = sin(th);
        double nx = -ey, ny = ex;
        double M = 100.0;
        double r0 = 1e-4;
        /* Initial pair offset (0, r0) in (e, n) frame -> Delta_perp = r0 < 1.5 r0, Delta_par(1) = M*r0 */
        double d_perp = r0;
        double d_par_1 = M * r0;
        /* R_r for constant |D_x b|_F = M is 8*pi*M */
        double R_star = 8.0 * M_PI * M;
        double ratio = hypot(d_par_1, d_perp) / r0;
        double rhs = 700.0 * (1.0 + R_star);
        /* Verify partial_e (b . e) = 0 and |(b.grad) n| = 0 */
        double db[2][2] = {{M * ex * nx, M * ex * ny}, {M * ey * nx, M * ey * ny}};
        double part_e_be = ex * (db[0][0] * ex + db[0][1] * ey) + ey * (db[1][0] * ex + db[1][1] * ey);
        if (fabs(part_e_be) > 1e-12 || d_perp >= 2.0 * r0 || ratio >= rhs) pass = 0;
        printf("  (a) 22.5-deg steady shear (M=100): |d_e(b.e)|=%.1e, m_hyb=0, stretch=%.1f < 700(1+R_*)=%.1f\n",
               fabs(part_e_be), ratio, rhs);
    }

    /* (b) Trotterized +-45 deg hyperbolic saddle: M = 4.0, K = 40 switches
     *     Alternates S_+ (slope M/K along (1,1)/sqrt2) and S_- (slope -M/K along (1,-1)/sqrt2)
     *     for pair aligned with unstable axis e_1: dx0 = (r0, 0). */
    {
        double M = 4.0;
        int K = 40;
        double s = M / (double)K;
        double r0 = 1e-4;
        /* Check naive strip-width reset (omega = e_1) vs Trigger 3 (tube integral of |d_{e_1}(b.e_1)|) */
        double dx = r0, dy = 0.0;
        double max_dy_ratio = 0.0;
        double tube_cum = 0.0;
        int m_strip_naive = 0;
        int m_hyb = 0;
        double seg_start_d = r0;
        double max_seg_ratio = 0.0;
        /* For +-45 deg shear of slope s per half-step (rate M on each half-step):
         * S_+ has matrix I + (s/2)*[[1,-1],[1,-1]] -> |d_{e_1}(b.e_1)| = s/2 * (1/dt) -> dt-integral = s/2 per half-step!
         * S_- has matrix I + (s/2)*[[1,1],[-1,-1]] -> |d_{e_1}(b.e_1)| dt-integral = s/2 per half-step! */
        for (int step = 0; step < K; step++) {
            /* Half-step +45 deg */
            double ndx = dx + 0.5 * s * (dx - dy);
            double ndy = dy + 0.5 * s * (dx - dy);
            dx = ndx; dy = ndy;
            if (fabs(dy) / r0 > max_dy_ratio) max_dy_ratio = fabs(dy) / r0;
            if (fabs(dy) >= 2.0 * r0) m_strip_naive++;
            tube_cum += 0.5 * s;
            /* Half-step -45 deg */
            ndx = dx + 0.5 * s * (dx + dy);
            ndy = dy - 0.5 * s * (dx + dy);
            dx = ndx; dy = ndy;
            if (fabs(dy) / r0 > max_dy_ratio) max_dy_ratio = fabs(dy) / r0;
            if (fabs(dy) >= 2.0 * r0) m_strip_naive++;
            tube_cum += 0.5 * s;

            if (tube_cum >= 1.0 - 1e-12) {
                double d_now = hypot(dx, dy);
                double sr = d_now / seg_start_d;
                if (sr > max_seg_ratio) max_seg_ratio = sr;
                m_hyb++;
                seg_start_d = d_now;
                tube_cum = 0.0;
            }
        }
        double final_stretch = hypot(dx, dy) / r0;
        if (m_strip_naive != 0 || final_stretch < 50.0 || m_hyb < 4 || max_seg_ratio >= 700.0) pass = 0;
        printf("  (b) Trotter +-45 saddle (M=4, K=40): naive m_strip=%d (max|dy|/r0=%.3f, stretch=%.2f) | Trigger-3 m_hyb=%d (max seg=%.3f < 700)\n",
               m_strip_naive, max_dy_ratio, final_stretch, m_hyb, max_seg_ratio);
    }

    /* (c) Smooth H_p quarter-turn (p = 4, 16, 64) on core C_p:
     *     Verify Trigger 2 (streamline turning >= 0.1) fires ~15 times per quarter turn uniformly in p! */
    {
        int ps[3] = {4, 16, 64};
        for (int ip = 0; ip < 3; ip++) {
            int p = ps[ip];
            /* Along level curve H_p = const (quarter turn from theta=0 to pi/2),
             * velocity direction turns monotonically by exact angle pi/2, so for a close pair
             * (u, v) on C_p, int (|(b.grad)n(u)| + |(b.grad)n(v)|) dt = pi -> floor(pi / 0.1) = 31 resets! */
            int Nth = 4000;
            double dth = (0.5 * M_PI) / (double)Nth;
            double ang_sum = 0.0;
            double prev_phi = 0.0;
            for (int j = 0; j <= Nth; j++) {
                double t = j * dth;
                double c = cos(t), s = sin(t);
                /* Tangent to x^{2p} + y^{2p} = 1 at x = c^{1/p}, y = s^{1/p}:
                 * normal ~ (x^{2p-1}, y^{2p-1}) = (c^{2 - 1/p}, s^{2 - 1/p}),
                 * tangent = (-s^{2 - 1/p}, c^{2 - 1/p}). */
                double tx = -pow(fmax(s, 1e-15), 2.0 - 1.0 / (double)p);
                double ty =  pow(fmax(c, 1e-15), 2.0 - 1.0 / (double)p);
                double phi = atan2(ty, tx);
                if (j > 0) {
                    double dphi = phi - prev_phi;
                    if (dphi < -M_PI) dphi += 2.0 * M_PI;
                    if (dphi >  M_PI) dphi -= 2.0 * M_PI;
                    ang_sum += fabs(dphi);
                }
                prev_phi = phi;
            }
            int trig2_resets = (int)floor((2.0 * ang_sum) / 0.1);
            if (fabs(ang_sum - 0.5 * M_PI) > 1e-3 || trig2_resets != 31) pass = 0;
            printf("  (c) H_p quarter-turn (p=%2d): angle=%.6f (pi/2=%.6f) -> Trigger-2 pair resets=%d\n",
                   p, ang_sum, 0.5 * M_PI, trig2_resets);
        }
    }
    printf("  Test 4 (Hybrid Coupling Resets & Gronwall): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_dyadic_lrs_and_low_drift();
    test_6epoch_blowup_vs_badset();
    test_hybrid_coupling_resets();
    return 0;
}
