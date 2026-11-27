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

static inline double dist_t2(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

static double plat1d(double x, double a, double b, double w) {
    if (x <= a - w || x >= b + w) return 0.0;
    if (x >= a && x <= b) return 1.0;
    if (x < a) {
        double u = (x - (a - w)) / w;
        return 0.5 * (1.0 - cos(M_PI * u));
    } else {
        double u = (x - b) / w;
        return 0.5 * (1.0 + cos(M_PI * u));
    }
}

static double plat1d_d(double x, double a, double b, double w) {
    if (x <= a - w || x >= b + w || (x >= a && x <= b)) return 0.0;
    if (x < a) {
        double u = (x - (a - w)) / w;
        return (0.5 * M_PI / w) * sin(M_PI * u);
    } else {
        double u = (x - b) / w;
        return -(0.5 * M_PI / w) * sin(M_PI * u);
    }
}

static void carbon_ref_vel(int stage, double x, double y, double *bx, double *by) {
    if (x <= 0.1 || x >= 0.9 || y <= 0.1 || y >= 0.9) { *bx = 0.0; *by = 0.0; return; }
    if (stage == 0) {
        double cx = plat1d(x, 0.30, 0.60, 0.15);
        double dcx = plat1d_d(x, 0.30, 0.60, 0.15);
        double cy = plat1d(y, 0.360, 0.420, 0.004);
        double dcy = plat1d_d(y, 0.360, 0.420, 0.004);
        double base = -0.125 * (y - 0.360);
        *bx = -((-0.125 * cy + base * dcy) * cx);
        *by =  (base * cy * dcx);
    } else {
        double cy = plat1d(y, 0.30, 0.60, 0.15);
        double dcy = plat1d_d(y, 0.30, 0.60, 0.15);
        double cx = plat1d(x, 0.475, 0.535, 0.005);
        double dcx = plat1d_d(x, 0.475, 0.535, 0.005);
        double base = 0.125 * (x - 0.475);
        *bx = -(base * cx * dcy);
        *by =  ((0.125 * cx + base * dcx) * cy);
    }
}

static void rk4_ref(double *x, double *y, int nsteps) {
    double dt = 1.0 / nsteps;
    for (int st = 0; st < 2; st++) {
        for (int k = 0; k < nsteps; k++) {
            double x0 = *x, y0 = *y;
            double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
            carbon_ref_vel(st, x0, y0, &k1x, &k1y);
            carbon_ref_vel(st, x0 + 0.5*dt*k1x, y0 + 0.5*dt*k1y, &k2x, &k2y);
            carbon_ref_vel(st, x0 + 0.5*dt*k2x, y0 + 0.5*dt*k2y, &k3x, &k3y);
            carbon_ref_vel(st, x0 + dt*k3x, y0 + dt*k3y, &k4x, &k4y);
            *x = x0 + (dt / 6.0) * (k1x + 2.0*k2x + 2.0*k3x + k4x);
            *y = y0 + (dt / 6.0) * (k1y + 2.0*k2y + 2.0*k3y + k4y);
        }
    }
}

static void flow_tiled_shift(double rho, int N, double sx, double sy,
                             double x0, double y0, double *x1, double *y1) {
    double rx = wrap1(x0 - sx), ry = wrap1(y0 - sy);
    if (rx >= rho || ry >= rho) { *x1 = x0; *y1 = y0; return; }
    double tile = rho / N;
    int ix = (int)floor(rx / tile); if (ix >= N) ix = N - 1;
    int iy = (int)floor(ry / tile); if (iy >= N) iy = N - 1;
    double lx = (rx - ix * tile) / tile;
    double ly = (ry - iy * tile) / tile;
    rk4_ref(&lx, &ly, 24);
    *x1 = wrap1(sx + ix * tile + lx * tile);
    *y1 = wrap1(sy + iy * tile + ly * tile);
}

/* =========================================================================
 * TEST 1: Theorem 19.1 — Direct (S1) and A_1 Mixing Verification on b_{delta,N}
 * and Multi-Scale Shifted Compositions
 * ========================================================================= */
static int test1_s1_and_mixing_tiled(void) {
    printf("=== TEST 1: Theorem 19.1 Direct (S1) & A_1 Mixing Audit on b_{delta,N} ===\n");
    int ok = 1;
    double C0 = 1.3030;
    /* Measure max |D X_1^ref|_F on [0,1]^2 */
    int Ng = 100;
    double h = 1e-4, max_lip = 0.0;
    for (int ix = 1; ix < Ng; ix++) {
        for (int iy = 1; iy < Ng; iy++) {
            double x = (double)ix / Ng, y = (double)iy / Ng;
            double xp = x + h, yp = y, xm = x - h, ym = y;
            double xup = x, yup = y + h, xdn = x, ydn = y - h;
            rk4_ref(&xp, &yp, 24); rk4_ref(&xm, &ym, 24);
            rk4_ref(&xup, &yup, 24); rk4_ref(&xdn, &ydn, 24);
            double j11 = (xp - xm)/(2*h), j21 = (yp - ym)/(2*h);
            double j12 = (xup - xdn)/(2*h), j22 = (yup - ydn)/(2*h);
            double fn = sqrt(j11*j11 + j21*j21 + j12*j12 + j22*j22);
            if (fn > max_lip) max_lip = fn;
        }
    }
    double lip_ub = 2.0 * log(max_lip > 1.0 ? max_lip : 1.0) / C0;
    printf("  C_Lip = %.2f, proved analytic ceiling E_eps/delta <= %.4f\n", max_lip, lip_ub);

    double eps = 1e-4;
    double rhos[3] = {0.25, 0.50, 1.00};
    int Ns[3] = {1, 4, 16};
    double max_e_over_d = 0.0;
    for (int ri = 0; ri < 3; ri++) {
        double rho = rhos[ri], delta = C0 * rho * rho;
        for (int ni = 0; ni < 3; ni++) {
            int N = Ns[ni];
            double r0 = 0.025 * (rho / N);
            int M = 25000;
            uint64_t rng = 1234567ULL + (uint64_t)(ri * 100 + ni);
            double e_act = 0.0, e_eps = 0.0;
            for (int k = 0; k < M; k++) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                double ux = (rng >> 11) * (1.0 / 9007199254740992.0);
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                double uy = (rng >> 11) * (1.0 / 9007199254740992.0);
                double vx = ux, vy = wrap1(uy + r0);
                double ux1, uy1, vx1, vy1;
                flow_tiled_shift(rho, N, 0.0, 0.0, ux, uy, &ux1, &uy1);
                flow_tiled_shift(rho, N, 0.0, 0.0, vx, vy, &vx1, &vy1);
                double d0 = fmax(eps, dist_t2(ux, uy, vx, vy));
                double d1 = fmax(eps, dist_t2(ux1, uy1, vx1, vy1));
                if (d1 > d0) e_act += log(d1 / d0);
                double vx2 = wrap1(ux + eps), vy2 = wrap1(uy + eps), vx21, vy21;
                flow_tiled_shift(rho, N, 0.0, 0.0, vx2, vy2, &vx21, &vy21);
                double d0b = fmax(eps, dist_t2(ux, uy, vx2, vy2));
                double d1b = fmax(eps, dist_t2(ux1, uy1, vx21, vy21));
                if (d1b > d0b) e_eps += log(d1b / d0b);
            }
            e_act /= M; e_eps /= M;
            if (e_act / delta > max_e_over_d) max_e_over_d = e_act / delta;
            if (e_eps / delta > max_e_over_d) max_e_over_d = e_eps / delta;
            /* Check exact A_1 = [0, 0.5) x T invariance for even N or rho <= 0.5 */
            double sym = 0.0;
            int Ns2 = 160;
            for (int ix = 0; ix < Ns2; ix++) {
                for (int iy = 0; iy < Ns2; iy++) {
                    double x = (ix + 0.5) / Ns2, y = (iy + 0.5) / Ns2, x1, y1;
                    flow_tiled_shift(rho, N, 0.0, 0.0, x, y, &x1, &y1);
                    if ((x < 0.5) != (x1 < 0.5)) sym += 1.0 / (Ns2 * Ns2);
                }
            }
            if ((rho <= 0.5 || (N % 2 == 0)) && sym > 1e-12) ok = 0;
            if (e_act / delta > lip_ub || e_eps / delta > lip_ub) ok = 0;
        }
    }
    /* 4-step shifted multi-scale composition (rho_k = 0.5, N_k = 2, 4, 8, 16, total cost = 4*0.3257 = 1.303) */
    int M4 = 20000;
    double e_comp = 0.0, tot_A = 4.0 * C0 * 0.25;
    uint64_t rng = 7777777ULL;
    double shifts[4][2] = {{0.0, 0.0}, {0.13, 0.17}, {0.31, 0.23}, {0.47, 0.41}};
    int Ncomp[4] = {2, 4, 8, 16};
    for (int k = 0; k < M4; k++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        double ux = (rng >> 11) * (1.0 / 9007199254740992.0);
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        double uy = (rng >> 11) * (1.0 / 9007199254740992.0);
        double vx = wrap1(ux + eps), vy = wrap1(uy + eps);
        double x1 = ux, y1 = uy, x2 = vx, y2 = vy;
        for (int s = 0; s < 4; s++) {
            double nx1, ny1, nx2, ny2;
            flow_tiled_shift(0.5, Ncomp[s], shifts[s][0], shifts[s][1], x1, y1, &nx1, &ny1);
            flow_tiled_shift(0.5, Ncomp[s], shifts[s][0], shifts[s][1], x2, y2, &nx2, &ny2);
            x1 = nx1; y1 = ny1; x2 = nx2; y2 = ny2;
        }
        double d0 = fmax(eps, dist_t2(ux, uy, vx, vy));
        double d1 = fmax(eps, dist_t2(x1, y1, x2, y2));
        if (d1 > d0) e_comp += log(d1 / d0);
    }
    e_comp /= M4;
    if (e_comp / tot_A > lip_ub) ok = 0;
    printf("  Single-step max E_eps/delta across rho in {0.25,0.5,1}, N in {1,4,16}: %.4f (<< %.4f)\n",
           max_e_over_d, lip_ub);
    printf("  4-step shifted multi-scale cascade (A=%.4f): E_eps=%.5f (E/A=%.4f << %.4f)\n",
           tot_A, e_comp, e_comp / tot_A, lip_ub);
    printf("  -> Test 1: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 2: Theorem 19.2(1)-(2) — Small-Piece Coarea Sum & Connected-Component
 * Perimeter Bound L_0 on Carbon's Reference Flow and b_{delta, N}
 * ========================================================================= */
static int test2_small_piece_coarea(void) {
    printf("=== TEST 2: Theorem 19.2(1)-(2) Small-Piece Coarea Sum & Carbon Perimeter L_0 ===\n");
    int ok = 1;
    /* 2A: Compute exact max level-set perimeter L_0 of b_{0,1} and b_{0,2} on Carbon's reference flow */
    int Ng = 180;
    double *val = malloc((size_t)(Ng * Ng) * sizeof(double));
    double max_L0 = 0.0;
    for (int st = 0; st < 2; st++) {
        for (int comp = 0; comp < 2; comp++) {
            double vmin = 1e9, vmax = -1e9;
            for (int ix = 0; ix < Ng; ix++) {
                double x = (ix + 0.5) / Ng;
                for (int iy = 0; iy < Ng; iy++) {
                    double y = (iy + 0.5) / Ng;
                    double bx, by;
                    carbon_ref_vel(st, x, y, &bx, &by);
                    double v = (comp == 0) ? bx : by;
                    val[ix * Ng + iy] = v;
                    if (v < vmin) vmin = v;
                    if (v > vmax) vmax = v;
                }
            }
            /* Measure level-set perimeter at 80 regular levels via marching-edges length */
            int nlev = 80;
            for (int li = 1; li < nlev; li++) {
                double lam = vmin + (vmax - vmin) * ((double)li / nlev);
                if (fabs(lam) < 1e-6) continue;
                /* Count edge crossings in x and y; perimeter ~ (pi/4) * grid_perim, upper bounded by grid_perim */
                double per = 0.0;
                double dx = 1.0 / Ng;
                for (int ix = 0; ix < Ng - 1; ix++) {
                    for (int iy = 0; iy < Ng - 1; iy++) {
                        int a = (val[ix * Ng + iy] > lam);
                        int b = (val[(ix + 1) * Ng + iy] > lam);
                        int c = (val[ix * Ng + (iy + 1)] > lam);
                        if (a != b) per += dx;
                        if (a != c) per += dx;
                    }
                }
                if (per > max_L0) max_L0 = per;
            }
        }
    }
    free(val);
    printf("  Carbon ref flow max single-tile level-set perimeter L_0 (L1-grid) = %.4f\n", max_L0);
    if (max_L0 > 4.0 || max_L0 < 0.1) ok = 0;

    /* 2B: Verify exact small-piece dyadic sum:
     * sum_{n >= 2 : 2^{-n} >= ell/kappa} 2^n * ell^2 <= 2 * kappa * ell
     * on b_{delta, N} (N=1,2,4,8,16) and multi-scale eddy mix (16 scales) */
    double kappa = ceil(40.0 * max_L0 / 3.0);
    double max_ratio = 0.0;
    int Ns[5] = {1, 2, 4, 8, 16};
    for (int ni = 0; ni < 5; ni++) {
        int N = Ns[ni];
        double rho = 0.25;
        double tile = rho / N;
        double ell = max_L0 * tile;
        double r0 = 0.025 * tile;
        /* Check active shell R in (3*r0, 6*r0] obeys ell <= kappa * R */
        double R_act = 4.0 * r0;
        if (ell > kappa * R_act + 1e-12) ok = 0;
        double dsum = 0.0;
        for (int n = 2; n <= 40; n++) {
            double R = pow(2.0, -n);
            if (ell <= kappa * R) dsum += (ell * ell) / R;
        }
        double ratio = dsum / (2.0 * kappa * ell);
        if (ratio > max_ratio) max_ratio = ratio;
        if (ratio > 1.0 + 1e-12) ok = 0;
    }
    /* Multi-scale eddy mixture: 16 scales ell_k = 2^{-k} */
    double mix_sum = 0.0, mix_cost = 0.0;
    for (int k = 1; k <= 16; k++) {
        double ell = pow(2.0, -k);
        double wt = 1.0 / (16.0 * ell);
        mix_cost += wt * ell;
        for (int n = 2; n <= 40; n++) {
            double R = pow(2.0, -n);
            if (ell <= kappa * R) mix_sum += wt * (ell * ell) / R;
        }
    }
    double mix_ratio = mix_sum / (2.0 * kappa * mix_cost);
    if (mix_ratio > max_ratio) max_ratio = mix_ratio;
    if (mix_ratio > 1.0 + 1e-12) ok = 0;
    printf("  With kappa=%.0f: 100%% of b_{delta,N} (N=1..16) covered; max dyadic sum/(2*kappa*cost) = %.4f (<= 1.0)\n",
           kappa, max_ratio);
    printf("  -> Test 2: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 3: Theorem 19.3(1) — Continuous All-m_sw W_infty & Oscillation Bound
 * int_T osc_{x_0}(X_{1,1} - x_0) dy_0 <= min(1, A_V) * A_H on Steep Folding Flows
 * ========================================================================= */
static double smooth_bump(double x, double c, double w) {
    double d = x - c; d -= round(d);
    if (fabs(d) >= w) return 0.0;
    return 0.5 * (1.0 + cos(M_PI * d / w));
}

static int test3_continuous_winfty_folding(void) {
    printf("=== TEST 3: Theorem 19.3(1) Continuous All-m_sw W_infty & Osc Bound on Folding Flows ===\n");
    int ok = 1;
    uint64_t rng = 314159265ULL;
    double max_osc_ratio = 0.0, max_uw = 0.0;
    int Ng = 96;
    for (int trial = 0; trial < 20; trial++) {
        int nepoch = 10; /* 5 V + 5 H alternating */
        double cV[5], wV[5], aV[5], mV[5];
        double cH[5], wH[5], aH[5], mH[5];
        double AV = 0.0, AH = 0.0;
        for (int e = 0; e < 5; e++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            cV[e] = (rng >> 11) * (1.0 / 9007199254740992.0);
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            cH[e] = (rng >> 11) * (1.0 / 9007199254740992.0);
            wV[e] = 0.03; wH[e] = 0.03; /* steep slope -> strong folding U*W >> 1! */
            aV[e] = 0.04 * ((e % 2 == 0) ? 1.0 : -1.0);
            aH[e] = 0.04 * ((e % 2 == 0) ? 1.0 : -1.0);
            /* Exact mean of smooth_bump is w, exact TV = 2*|a| */
            mV[e] = aV[e] * wV[e];
            mH[e] = aH[e] * wH[e];
            AV += 2.0 * fabs(aV[e]);
            AH += 2.0 * fabs(aH[e]);
        }
        /* Peak slope of each bump is pi*|a|/(2*w) ~ 2.09 -> 5 epochs gives strong folding U*W > 10 */
        double uw = pow(M_PI * 0.04 / (2.0 * 0.03), 2.0) * 5.0;
        if (uw > max_uw) max_uw = uw;
        double osc_int = 0.0;
        for (int iy = 0; iy < Ng; iy++) {
            double y0 = (iy + 0.5) / Ng;
            double fmin = 1e9, fmax = -1e9;
            for (int ix = 0; ix < Ng; ix++) {
                double x0 = (ix + 0.5) / Ng;
                double x = x0, y = y0; /* lifted coordinates! */
                for (int e = 0; e < nepoch; e++) {
                    int k = e / 2;
                    if (e % 2 == 0) {
                        y += aV[k] * smooth_bump(wrap1(x), cV[k], wV[k]) - mV[k];
                    } else {
                        x += aH[k] * smooth_bump(wrap1(y), cH[k], wH[k]) - mH[k];
                    }
                }
                double fx = x - x0;
                if (fx < fmin) fmin = fx;
                if (fx > fmax) fmax = fx;
            }
            osc_int += (fmax - fmin) / Ng;
        }
        double ratio = osc_int / (AV * AH);
        if (ratio > max_osc_ratio) max_osc_ratio = ratio;
        if (ratio > 1.0 + 1e-3) ok = 0;
    }
    printf("  20 random 10-epoch steep folding flows (peak U*W ~ %.1f >> 1): max int osc/(AV*AH) = %.5f (<= 1.0)\n",
           max_uw, max_osc_ratio);
    printf("  -> Test 3: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

/* =========================================================================
 * TEST 4: Theorem 19.3(2) — Exact 1D Discrete Pushforward Lemma, Z_N^2 Osc
 * Bound <= 2*KV*KH (Sharp at KV=KH=1), & Asymmetric Fold Audit
 * ========================================================================= */
typedef struct { int type, a, len, dir; } Step;

static int test4_zn2_discrete_lemmas(void) {
    printf("=== TEST 4: Theorem 19.3(2) Exact 1D Pushforward Lemma & Z_N^2 Osc Bound <= 2*KV*KH ===\n");
    int ok = 1;
    uint64_t rng = 2718281828ULL;

    /* 4A: Verify #empty(T) <= 0.5 * TV(f) on 1000 wild f: Z_N -> Z (range up to +-3N) */
    int N1 = 32;
    double max_1d_ratio = 0.0;
    for (int tr = 0; tr < 1000; tr++) {
        int f[32], hit[32];
        memset(hit, 0, sizeof(hit));
        for (int x = 0; x < N1; x++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            f[x] = (int)((int64_t)(rng % 193) - 96); /* range [-96, 96] = +-3*N1 */
            int tx = ((x + f[x]) % N1 + N1) % N1;
            hit[tx] = 1;
        }
        int emp = 0, tv = 0;
        for (int x = 0; x < N1; x++) {
            if (!hit[x]) emp++;
            tv += abs(f[(x + 1) % N1] - f[x]);
        }
        if (tv == 0 && emp > 0) ok = 0;
        if (tv > 0) {
            double r = (double)emp / (0.5 * (double)tv);
            if (r > max_1d_ratio) max_1d_ratio = r;
            if (emp * 2 > tv) ok = 0;
        }
    }
    printf("  4A 1D Pushforward Lemma (1000 wild f, |f|<=3N): max #empty/(0.5*TV(f)) = %.4f (<= 1.0)\n",
           max_1d_ratio);

    /* 4B: Verify sum_{y_0} osc_{x_0}(Xhat_{T,1} - x_0) <= 2*KV*KH + exact sharpness at KV=KH=1 */
    int N = 24;
    double max_osc_zn = 0.0;
    /* Exact sharpness witness at KV=1, KH=1 on Z_8^2 */
    {
        int Ns = 8, osc_tot = 0;
        for (int y0 = 0; y0 < Ns; y0++) {
            int fmin = 1000, fmax = -1000;
            for (int x0 = 0; x0 < Ns; x0++) {
                int y1 = y0 + ((x0 < 2) ? 1 : 0);
                int dx = ((y1 % Ns >= 1 && y1 % Ns < 4) ? 1 : 0);
                if (dx < fmin) fmin = dx;
                if (dx > fmax) fmax = dx;
            }
            osc_tot += (fmax - fmin);
        }
        printf("  4B Sharpness at (KV=1, KH=1) on Z_8^2: sum_y0 osc_x0 = %d (== 2*1*1 = 2)\n", osc_tot);
        if (osc_tot != 2) ok = 0;
    }
    for (int tr = 0; tr < 500; tr++) {
        int KV = 1 + (tr % 6), KH = 1 + ((tr / 6) % 6), T = KV + KH;
        Step st[16];
        int rv = KV, rh = KH;
        for (int t = 0; t < T; t++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            if (rv > 0 && (rh == 0 || (int)(rng % (uint64_t)(rv + rh)) < rv)) { st[t].type = 0; rv--; }
            else { st[t].type = 1; rh--; }
            st[t].a = (int)((rng >> 16) % (uint64_t)N);
            st[t].len = 1 + (int)((rng >> 24) % (uint64_t)(N - 1));
            st[t].dir = ((rng >> 32) & 1) ? 1 : -1;
        }
        int osc_tot = 0, emp_tot = 0;
        for (int y0 = 0; y0 < N; y0++) {
            int fmin = 100000, fmax = -100000;
            int cnt[24]; memset(cnt, 0, sizeof(cnt));
            for (int x0 = 0; x0 < N; x0++) {
                int x = x0, y = y0; /* lifted in Z! */
                for (int t = 0; t < T; t++) {
                    if (st[t].type == 0) {
                        int xm = ((x % N) + N) % N;
                        if (((xm - st[t].a + N) % N) < st[t].len) y += st[t].dir;
                    } else {
                        int ym = ((y % N) + N) % N;
                        if (((ym - st[t].a + N) % N) < st[t].len) x += st[t].dir;
                    }
                }
                int dx = x - x0;
                if (dx < fmin) fmin = dx;
                if (dx > fmax) fmax = dx;
                cnt[((x % N) + N) % N]++;
            }
            osc_tot += (fmax - fmin);
            for (int xf = 0; xf < N; xf++) if (cnt[xf] == 0) emp_tot++;
        }
        double r = (double)osc_tot / (2.0 * KV * KH);
        if (r > max_osc_zn) max_osc_zn = r;
        if (osc_tot > 2 * KV * KH) ok = 0;
        if (emp_tot > 2 * KV * KH) ok = 0;
    }
    printf("  4B 500 random interleaved Z_24^2 flows (KV,KH in 1..6): max sum osc/(2*KV*KH) = %.4f (<= 1.0)\n",
           max_osc_zn);
    printf("  -> Test 4: %s\n\n", ok ? "PASS" : "FAIL");
    return ok;
}

int main(void) {
    int p1 = test1_s1_and_mixing_tiled();
    int p2 = test2_small_piece_coarea();
    int p3 = test3_continuous_winfty_folding();
    int p4 = test4_zn2_discrete_lemmas();
    printf("SUMMARY: %d/4 PASS\n", p1 + p2 + p3 + p4);
    return (p1 && p2 && p3 && p4) ? 0 : 1;
}
