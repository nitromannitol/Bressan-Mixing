#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define NG 128
#define MAXM 8

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double dist1(double a, double b) {
    double d = fabs(wrap01(a - b));
    return d < 0.5 ? d : 1.0 - d;
}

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
    return (cdf[ib] + fb * (cdf[ib + 1] - cdf[ib])) - (cdf[ia] + fa * (cdf[ia + 1] - cdf[ia]));
}

static double interval_int(const double *cdf, double lo, double hi) {
    double len = hi - lo;
    if (len >= 1.0) return cdf[NG];
    double a = wrap01(lo) * NG;
    double b = a + len * NG;
    int ia = (int)floor(a), ib = (int)floor(b);
    double fa = a - ia, fb = b - ib;
    return (cdf[ib] + fb * (cdf[ib + 1] - cdf[ib])) - (cdf[ia] + fa * (cdf[ia + 1] - cdf[ia]));
}

/* =====================================================================
 * TEST 1: Exact Dyadic Cost-Time Series Sums in Theorem 15.1 Parts 1-3
 * ===================================================================== */
static void test_analytic_constants(void) {
    printf("=== TEST 1: Theorem 15.1 Exact Dyadic Cost-Time Series Sums ===\n");
    int pass = 1;
    /* Part 1 (Scale-Invariant Comoving Tile Localization, a <= 1/8):
     *   2304 AV AH (1 + log^+(1/(1152 AV AH))), AV AH <= a^2 / 4; cap 1 for m = 0,1,2 */
    double sum_p1 = 0.0;
    for (int m = 0; m <= 100; m++) {
        double a = pow(2.0, -(double)m);
        double prod = 0.25 * a * a;
        double S = 1152.0 * prod;
        double bnd = (a > 0.125 + 1e-12) ? 1.0 : fmin(1.0, 2.0 * S * (1.0 + fmax(0.0, log(1.0 / S))));
        sum_p1 += pow(2.0, (double)m) * bnd;
    }
    /* Part 2 (Scale-Invariant Displacement-Ratio Corollary, max(r,D) >= A^{1/3} d_*):
     *   80 a^{7/6} (outside Part 1) for a <= 1/8; cap 1 for m = 0,1,2 */
    double sum_p2 = 0.0;
    for (int m = 0; m <= 250; m++) {
        double a = pow(2.0, -(double)m);
        double bnd = (a > 0.125 + 1e-12) ? 1.0 : fmin(1.0, 80.0 * pow(a, 7.0 / 6.0));
        sum_p2 += pow(2.0, (double)m) * bnd;
    }
    /* Part 3 (Synchronized / Block-Synchronized 2D Rising-Sun, c0 = (1/4) A^{1/4},
     * with (3/2)^2 circle-unrolling factor from Theorem 13.3(2b)): 576 a^{3/2} for all m >= 0 */
    double sum_p3 = 0.0;
    for (int m = 0; m <= 100; m++) {
        double a = pow(2.0, -(double)m);
        double bnd = fmin(1.0, 576.0 * pow(a, 1.5));
        sum_p3 += pow(2.0, (double)m) * bnd;
    }
    if (sum_p1 >= 164.0 || sum_p2 >= 430.0 || sum_p3 >= 301.0) pass = 0;
    printf("  Dyadic sums per unit-cost block: Part1=%.2f (<164) | Part2=%.2f (<430) | Part3=%.2f (<301)\n",
           sum_p1, sum_p2, sum_p3);
    printf("  Test 1 (Analytic Dyadic Sums): %s\n", pass ? "PASS" : "FAIL");
}

typedef struct {
    double AV, AH, A;
    double d1, d2;
    int Nx, Ny;
    double mu_all;
    double mu_pure2d;      /* outside global low-drift */
    double mu_tileld;      /* Part 1: tile-local low-drift (outside global ld) */
    double mu_scale13;     /* Part 2: max(r, D) >= A^{1/3} max(d1, d2) (outside Part 1) */
    double mu_blksync;     /* Part 3: block-sync overlap >= (1/4) A^{1/4} */
    double mu_residual;    /* fails ALL four: global ld, Part 1, Part 2, Part 3 */
} LrsStats;

static LrsStats eval_flow_lrs(int M, double gV[][NG], double gH[][NG], int P) {
    double cdfV[MAXM][2 * NG + 1], cdfH[MAXM][2 * NG + 1];
    double AV = 0.0, AH = 0.0;
    for (int m = 0; m < M; m++) {
        double mV = 0.0, mH = 0.0;
        for (int k = 0; k < NG; k++) { mV += gV[m][k]; mH += gH[m][k]; }
        mV /= NG; mH /= NG;
        for (int k = 0; k < NG; k++) { gV[m][k] -= mV; gH[m][k] -= mH; }
        double tV = 0.0, tH = 0.0;
        build_cdf(gV[m], cdfV[m], &tV);
        build_cdf(gH[m], cdfH[m], &tH);
        AV += tV; AH += tH;
    }
    double A = AV + AH;
    double c0 = 0.25 * pow(A, 0.25);

    double d1 = 0.0, d2 = 0.0;
    for (int ix = 0; ix < P; ix++) {
        double x0 = (ix + 0.5) / P;
        for (int iy = 0; iy < P; iy++) {
            double y0 = (iy + 0.5) / P;
            double x = x0, y = y0;
            for (int m = 0; m < M; m++) {
                y = wrap01(y + eval_pl(gV[m], x));
                double dv = dist1(y, y0); if (dv > d2) d2 = dv;
                x = wrap01(x + eval_pl(gH[m], y));
                double dh = dist1(x, x0); if (dh > d1) d1 = dh;
            }
        }
    }
    double dstar = fmax(d1, d2);
    double s_thresh = pow(A, 1.0 / 3.0) * dstar;

    int Nx = (d1 > 1e-12) ? (int)floor(1.0 / (4.0 * d1)) : 64;
    int Ny = (d2 > 1e-12) ? (int)floor(1.0 / (4.0 * d2)) : 64;
    if (Nx < 1) Nx = 1;
    if (Ny < 1) Ny = 1;
    if (Nx > 256) Nx = 256;
    if (Ny > 256) Ny = 256;
    double hx = 1.0 / Nx, hy = 1.0 / Ny;
    double aV_tile[256], aH_tile[256];
    for (int i = 0; i < Nx; i++) {
        double s = 0.0;
        for (int m = 0; m < M; m++) s += interval_int(cdfV[m], (i - 0.25) * hx, (i + 1.25) * hx);
        aV_tile[i] = s;
    }
    for (int j = 0; j < Ny; j++) {
        double s = 0.0;
        for (int m = 0; m < M; m++) s += interval_int(cdfH[m], (j - 0.25) * hy, (j + 1.25) * hy);
        aH_tile[j] = s;
    }

    double rads[32];
    for (int k = 0; k < 32; k++) rads[k] = 0.5 * pow(0.68, (double)k);

    long h_all = 0, h_p2d = 0, h_tld = 0, h_s13 = 0, h_sync = 0, h_res = 0;
    for (int ix = 0; ix < P; ix++) {
        double x0 = (ix + 0.5) / P;
        int ti = (int)floor(x0 * Nx); if (ti >= Nx) ti = Nx - 1;
        for (int iy = 0; iy < P; iy++) {
            double y0 = (iy + 0.5) / P;
            int tj = (int)floor(y0 * Ny); if (tj >= Ny) tj = Ny - 1;
            double xs[MAXM], ys[MAXM];
            double x = x0, y = y0;
            double V1 = 0.0, V2 = 0.0;
            for (int m = 0; m < M; m++) {
                xs[m] = x;
                y = wrap01(y + eval_pl(gV[m], x));
                double dv = dist1(y, y0); if (dv > V2) V2 = dv;
                ys[m] = y;
                x = wrap01(x + eval_pl(gH[m], y));
                double dh = dist1(x, x0); if (dh > V1) V1 = dh;
            }
            int ok_all = 0, ok_ld = 0, ok_tld = 0, ok_s13 = 0, ok_sync = 0;
            for (int kr = 0; kr < 32; kr++) {
                double r = rads[kr];
                double GH = 0.0, gh_m[MAXM];
                for (int m = 0; m < M; m++) {
                    gh_m[m] = ball_int(cdfH[m], ys[m], r);
                    GH += gh_m[m];
                }
                double D = fmin(0.5, 2.0 * GH);
                if (D < 1e-12) continue;
                double GV = 0.0, gv_m[MAXM];
                for (int m = 0; m < M; m++) {
                    gv_m[m] = ball_int(cdfV[m], xs[m], D);
                    GV += gv_m[m];
                }
                if (2.0 * GV >= r - 1e-12) {
                    ok_all = 1;
                    int is_ld = (V2 <= r + 1e-12 || V1 <= D + 1e-12);
                    int is_tld = (!is_ld) && (r >= aV_tile[ti] - 1e-12 || D >= aH_tile[tj] - 1e-12);
                    if (is_ld) ok_ld = 1;
                    if (is_tld) ok_tld = 1;
                    if (!is_ld && !is_tld && fmax(r, D) >= s_thresh - 1e-12) ok_s13 = 1;
                    double ov = 0.0;
                    for (int m = 0; m < M; m++) ov += fmin(gh_m[m] / D, gv_m[m] / r);
                    if (ov >= c0 - 1e-12) ok_sync = 1;
                }
            }
            if (ok_all) {
                h_all++;
                if (!ok_ld) h_p2d++;
                if (ok_tld) h_tld++;
                if (ok_s13) h_s13++;
                if (ok_sync) h_sync++;
                if (!ok_ld && !ok_tld && !ok_s13 && !ok_sync) h_res++;
            }
        }
    }
    LrsStats st;
    double inv = 1.0 / ((double)P * P);
    st.AV = AV; st.AH = AH; st.A = A;
    st.d1 = d1; st.d2 = d2; st.Nx = Nx; st.Ny = Ny;
    st.mu_all = h_all * inv;
    st.mu_pure2d = h_p2d * inv;
    st.mu_tileld = h_tld * inv;
    st.mu_scale13 = h_s13 * inv;
    st.mu_blksync = h_sync * inv;
    st.mu_residual = h_res * inv;
    return st;
}

static void check_and_print(const char *name, LrsStats s, int *pass) {
    double S = 1152.0 * s.AV * s.AH;
    double btld = (s.A > 0.125) ? 1.0 : fmin(1.0, 2.0 * S * (1.0 + fmax(0.0, log(1.0 / S))));
    double bs13 = (s.A > 0.125) ? 1.0 : fmin(1.0, 80.0 * pow(s.A, 7.0 / 6.0));
    double bsy = fmin(1.0, 576.0 * pow(s.A, 1.5));
    if (s.mu_tileld > btld + 1e-9 || s.mu_scale13 > bs13 + 1e-9 || s.mu_blksync > bsy + 1e-9) *pass = 0;
    printf("  %-16s A=%.4f (N=%3dx%3d): all=%.5f | p2d=%.5f | tld=%.5f | s13=%.5f | sync=%.5f | res=%.5f | all/(AV*AH)=%.2f\n",
           name, s.A, s.Nx, s.Ny, s.mu_all, s.mu_pure2d, s.mu_tileld, s.mu_scale13, s.mu_blksync, s.mu_residual,
           s.mu_all / (s.AV * s.AH + 1e-18));
}

static void test_subregime2d_flows(void) {
    printf("=== TEST 2 & 3: Theorem 15.1 Parts 1-3 on Sub-regime 2D & Tiled Flows (2M=16 epochs) ===\n");
    int pass = 1;
    int M = 8;
    int P = 96;
    double gV[MAXM][NG], gH[MAXM][NG];
    double deltas[2] = {0.02, 0.04};

    for (int id = 0; id < 2; id++) {
        double delta = deltas[id];

        /* (a) MultiSpeedRide */
        for (int m = 0; m < M; m++) {
            double spds[4] = {-0.2 * delta, -0.05 * delta, 0.05 * delta, 0.2 * delta};
            for (int k = 0; k < NG; k++) {
                double x = (double)k / NG;
                int q = (int)floor(4.0 * x); if (q > 3) q = 3;
                double val = spds[q] / M;
                for (int r = 0; r < 4; r++) {
                    double c = wrap01(0.25 * r + 0.12 + spds[r] * (m + 0.5) / M);
                    if (wrap01(x - c) < 0.03) val += (0.02 * delta) / M;
                }
                gV[m][k] = val; gH[m][k] = val;
            }
        }
        check_and_print("MultiSpeedRide", eval_flow_lrs(M, gV, gH, P), &pass);

        /* (b) HardTimeSepJumpRide */
        for (int m = 0; m < M; m++) {
            for (int k = 0; k < NG; k++) {
                double x = (double)k / NG;
                double plat = ((x < 0.5) ? -0.25 * delta : 0.25 * delta) / M;
                double v_val = plat, h_val = plat;
                if (m < M / 2) {
                    double sh = -0.25 * delta * (m + 0.5) / M;
                    for (int j = 0; j < 4; j++) {
                        double c = wrap01(0.08 + 0.09 * j + sh);
                        if (wrap01(x - c) < 0.025) h_val += (0.015 * delta) / (M / 2);
                    }
                } else {
                    double sh = -0.25 * delta * (m + 0.5) / M;
                    for (int j = 0; j < 4; j++) {
                        double c = wrap01(0.08 + 0.09 * j + sh);
                        if (wrap01(x - c) < 0.025) v_val += (0.015 * delta) / (M / 2);
                    }
                }
                gV[m][k] = v_val; gH[m][k] = h_val;
            }
        }
        check_and_print("HardTimeSepRide", eval_flow_lrs(M, gV, gH, P), &pass);

        /* (c) 4x4 Tiled HardTimeSepJumpRide */
        double gV4[MAXM][NG], gH4[MAXM][NG];
        for (int m = 0; m < M; m++) {
            for (int k = 0; k < NG; k++) {
                gV4[m][k] = 0.25 * gV[m][(4 * k) % NG];
                gH4[m][k] = 0.25 * gH[m][(4 * k) % NG];
            }
        }
        check_and_print("4x4TiledTimeSep", eval_flow_lrs(M, gV4, gH4, P), &pass);

        /* (d) TwoScaleNested */
        for (int m = 0; m < M; m++) {
            for (int k = 0; k < NG; k++) {
                double x = (double)k / NG;
                double big = ((x < 0.5) ? -0.15 * delta : 0.15 * delta) / M;
                gV4[m][k] = 0.5 * gV4[m][k] + big;
                gH4[m][k] = 0.5 * gH4[m][k] + big;
            }
        }
        check_and_print("TwoScaleNested", eval_flow_lrs(M, gV4, gH4, P), &pass);
    }
    printf("  Test 2 & 3 (Theorem 15.1 Parts 1-3 & Residual Audit): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_analytic_constants();
    test_subregime2d_flows();
    return 0;
}
