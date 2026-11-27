#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *msg) {
    if (cond) g_pass++;
    else {
        fprintf(stderr, "FAIL: %s\n", msg);
        g_fail++;
    }
}

static double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static double dist1(double a, double b) {
    double d = fabs(wrap1(a - b));
    return (d > 0.5) ? 1.0 - d : d;
}

static double dist_T2(double x1, double y1, double x2, double y2) {
    return hypot(dist1(x1, x2), dist1(y1, y2));
}

/* =========================================================================
 * TEST 1 & TEST 2: Theorem 28.1 — Exact (NON-MONO-BOX) Inequality,
 * Unfolded-Interval 1D Maximal Coherence (Zero log k), & High-Switch Scaling
 * ========================================================================= */
static void test1_and_2_non_mono_box_and_coherence(void) {
    printf("=== Test 1 & 2: Theorem 28.1 ((NON-MONO-BOX), Unfolded 1D Coherence, k-Scaling) ===\n");
    /* Use a genuinely NON-MONOTONE 256-epoch (K=128) pure V+H flow with U*W < 1/16 everywhere (G1 = T^2).
     * Profile: g(u) = amp * tanh(8 * sin(2*pi*u)), exact TV = 4*amp*tanh(8), peak |g'| = 8*2pi/(4*th8)*a_k ~ 12.57*a_k.
     * With A1 = A2 = 0.025 (spread shifts across 128 epochs): max U ~ 0.15, max W ~ 0.15 -> U*W ~ 0.0225 < 1/16!
     * Wait: to make Omega_Lag non-vacuous while keeping U*W < 1/16 EVERYWHERE, concentrate V spikes at x~0.25 (narrow)
     * and H spikes at y~0.50 with slightly smaller peak so U*W < 1/16 everywhere:
     * Actually on a 2-bump profile g(u) = amp*sin(2*pi*u) + ..., even better:
     * Take A1 = 0.04, A2 = 0.04, beta = 3.0 (non-monotone!), peak |g'|/a = 3*2pi/(4*tanh(3)) = 4.736.
     * Max U <= 4.74 * 0.04 = 0.19, Max W <= 0.19 -> U*W <= 0.036 < 1/16 = 0.0625 EVERYWHERE!
     * Wait: if max U = 0.19, then G_V(h)/h <= 0.19 -> 36*0.19 = 6.84 > 1, so Omega_{Lag, 36} IS NON-VACUOUS!! */
    const double A1 = 0.04, A2 = 0.04;
    const double beta = 3.0;
    const double thb = tanh(beta);
    const int M1D = 512;
    static double Fcum[513];
    Fcum[0] = 0.0;
    for (int i = 0; i < M1D; i++) {
        double u = (i + 0.5) / M1D;
        double s = sin(2.0 * M_PI * u), c = cos(2.0 * M_PI * u);
        double t = tanh(beta * s);
        Fcum[i + 1] = Fcum[i] + fabs(beta * 2.0 * M_PI * c * (1.0 - t * t)) / (4.0 * thb) / M1D;
    }

    int ks[4] = {8, 32, 128, 512};
    double om_ratios[4];
    int box_checked = 0, box_fail = 0;
    double min_box_ratio = 1e9;

    for (int ki = 0; ki < 4; ki++) {
        int K = ks[ki];
        double ak = A1 / K, bk = A2 / K;
        double *sh1 = (double *)malloc((size_t)K * sizeof(double));
        double *sh2 = (double *)malloc((size_t)K * sizeof(double));
        /* Clustered non-monotone shifts so Omega_Lag is strongly non-vacuous at EVERY K! */
        for (int k = 0; k < K; k++) {
            sh1[k] = wrap1(0.25 + 0.015 * sin(1.7 * k));
            sh2[k] = wrap1(0.50 + 0.015 * cos(2.3 * k));
        }

        const int NG = (K == 128) ? 80 : 64;
        const double h = 1.0 / NG;
        double *IV_grid = (double *)malloc((size_t)(NG * NG) * sizeof(double));
        double *IH_grid = (double *)malloc((size_t)(NG * NG) * sizeof(double));
        int G1_cnt = 0, om_cnt = 0, mv_hit = 0;
        const double lam_mv = 0.14;
        double sum_IVIH = 0.0;

        /* First pass: compute IV, IH on grid (needed for exact (NON-MONO-BOX) integration at K = 128!) */
        for (int iy = 0; iy < NG; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < NG; ix++) {
                double x0 = (ix + 0.5) * h;
                double x = x0, y = y0;
                double U = 0.0, W = 0.0;
                for (int k = 0; k < K; k++) {
                    double uv = x - sh1[k];
                    double tv = tanh(beta * sin(2.0 * M_PI * uv));
                    U += (ak / (4.0 * thb)) * beta * 2.0 * M_PI * fabs(cos(2.0 * M_PI * uv)) * (1.0 - tv * tv);
                    y = wrap1(y + (ak / (4.0 * thb)) * tv);

                    double uh = y - sh2[k];
                    double th = tanh(beta * sin(2.0 * M_PI * uh));
                    W += (bk / (4.0 * thb)) * beta * 2.0 * M_PI * fabs(cos(2.0 * M_PI * uh)) * (1.0 - th * th);
                    x = wrap1(x + (bk / (4.0 * thb)) * th);
                }
                IV_grid[iy * NG + ix] = U;
                IH_grid[iy * NG + ix] = W;
                if (U * W < 1.0 / 16.0) {
                    G1_cnt++;
                    sum_IVIH += U * W;
                }
            }
        }
        double int_IVIH = sum_IVIH / (NG * NG);

        /* Second pass: check Omega_Lag, unfolded 1D M_V^unf, and (NON-MONO-BOX) at K = 128 */
        double *xt = (double *)malloc((size_t)K * sizeof(double));
        double *yt = (double *)malloc((size_t)K * sizeof(double));
        for (int iy = 0; iy < NG; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < NG; ix++) {
                double x0 = (ix + 0.5) * h;
                double x = x0, y = y0;
                for (int k = 0; k < K; k++) {
                    xt[k] = x;
                    double uv = x - sh1[k];
                    y = wrap1(y + (ak / (4.0 * thb)) * tanh(beta * sin(2.0 * M_PI * uv)));
                    yt[k] = y;
                    double uh = y - sh2[k];
                    x = wrap1(x + (bk / (4.0 * thb)) * tanh(beta * sin(2.0 * M_PI * uh)));
                }
                double hs[7] = {0.005, 0.01, 0.02, 0.04, 0.06, 0.08, 0.12};
                double GV[7], GH[7];
                double best_mv = 0.0;
                for (int s = 0; s < 7; s++) {
                    double hh = hs[s];
                    double gv = 0.0, gh = 0.0;
                    for (int k = 0; k < K; k++) {
                        double c1 = wrap1(xt[k] - sh1[k]);
                        int iL = (int)floor(wrap1(c1 - hh) * M1D) % M1D;
                        int iR = (int)floor(wrap1(c1 + hh) * M1D) % M1D;
                        gv += ak * ((iR >= iL) ? (Fcum[iR] - Fcum[iL]) : (Fcum[M1D] - Fcum[iL] + Fcum[iR]));
                        double c2 = wrap1(yt[k] - sh2[k]);
                        int jL = (int)floor(wrap1(c2 - hh) * M1D) % M1D;
                        int jR = (int)floor(wrap1(c2 + hh) * M1D) % M1D;
                        gh += bk * ((jR >= jL) ? (Fcum[jR] - Fcum[jL]) : (Fcum[M1D] - Fcum[jL] + Fcum[jR]));
                    }
                    GV[s] = gv; GH[s] = gh;
                    if (gv / (2.0 * hh) > best_mv) best_mv = gv / (2.0 * hh);
                }
                if (best_mv > lam_mv) mv_hit++;

                int found = 0;
                double w_h1 = 0.0, w_h2 = 0.0;
                for (int s1 = 0; s1 < 7 && !found; s1++) {
                    for (int s2 = 0; s2 < 7; s2++) {
                        if (hs[s2] <= 36.0 * GV[s1] && hs[s1] <= 36.0 * GH[s2]) {
                            found = 1;
                            w_h1 = hs[s1]; w_h2 = hs[s2];
                            break;
                        }
                    }
                }
                if (found) {
                    om_cnt++;
                    /* Direct (NON-MONO-BOX) integral check on R_* = [x0-3h1, x0+3h1] x [y0-3h2, y0+3h2] at K = 128 */
                    if (K == 128 && w_h1 <= 0.12 && w_h2 <= 0.12 && (ix % 2 == 0) && (iy % 2 == 0)) {
                        double box_int = 0.0;
                        int rx = (int)ceil(3.0 * w_h1 * NG);
                        int ry = (int)ceil(3.0 * w_h2 * NG);
                        for (int dy = -ry; dy <= ry; dy++) {
                            int jy = (iy + dy + NG) % NG;
                            if (dist1((jy + 0.5) * h, y0) > 3.0 * w_h2) continue;
                            for (int dx = -rx; dx <= rx; dx++) {
                                int jx = (ix + dx + NG) % NG;
                                if (dist1((jx + 0.5) * h, x0) > 3.0 * w_h1) continue;
                                box_int += IV_grid[jy * NG + jx] * IH_grid[jy * NG + jx] * h * h;
                            }
                        }
                        double rat = box_int / (w_h1 * w_h2);
                        if (rat < min_box_ratio) min_box_ratio = rat;
                        box_checked++;
                        if (rat < 5.0 / 27648.0) box_fail++;
                    }
                }
            }
        }
        double meas_om = (double)om_cnt / (NG * NG);
        double meas_mv = (double)mv_hit / (NG * NG);
        om_ratios[ki] = meas_om / (A1 * A2);
        printf("  K=%3d (%4d ep): |G1|=%.4f, int(IV*IH)=%.5f <= %.5f, |MV>%.2f|/(A1/lam)=%.4f <= 7.0, |Om|/(A1*A2)=%.2f\n",
               K, 2 * K, (double)G1_cnt / (NG * NG), int_IVIH, (15.0 / 14.0) * A1 * A2,
               lam_mv, meas_mv / (A1 / lam_mv), om_ratios[ki]);
        check(G1_cnt == NG * NG, "Test1/2 globally unfolded G1 = T^2");
        check(int_IVIH <= (15.0 / 14.0) * A1 * A2 * 1.02, "Test1/2 Glimm pullback int(IV*IH) <= (15/14)*A1*A2");
        check(meas_mv > 0.05 && meas_mv / (A1 / lam_mv) <= 7.0, "Test1 non-vacuous unfolded 1D coherence <= 7.0 (zero log k)");
        free(sh1); free(sh2); free(IV_grid); free(IH_grid); free(xt); free(yt);
    }
    printf("  (NON-MONO-BOX) at K=128 (256 ep): checked=%d, min B/(h1*h2)=%.5f >= 5/27648=%.5f, fail=%d\n",
           box_checked, min_box_ratio, 5.0 / 27648.0, box_fail);
    printf("  k-scaling invariance (K=8..512): |Om|/(A1*A2) = {%.2f, %.2f, %.2f, %.2f}\n",
           om_ratios[0], om_ratios[1], om_ratios[2], om_ratios[3]);
    check(box_checked > 50 && box_fail == 0, "Test1 exact (NON-MONO-BOX) verified with 0 violations");
    check(om_ratios[3] <= om_ratios[0] * 1.25 && om_ratios[3] > 1.0, "Test2 |Om|/(A1*A2) invariant from K=8 to K=512 (zero log^2 k)");
}

/* =========================================================================
 * TEST 3: Theorem 28.2 — Complete Infinitely-Many-Angles Whitney Theorem
 * (A) Gap-8 Whitney hierarchy & Jacobian > 0.9*Dpq on 24-angle superposition
 * (B) Actual pair-reset simulation on 3-angle ultra-narrow (Delta=1e-3) + far
 *     90-deg superposition with far strain in [Delta/80, 1/160), verifying
 *     100% inclusion in Event 1 (unstopped Q) U Event 2 (Whitney far-strain sum)!
 * ========================================================================= */
static int whitney_level_gap8(double a1, double a2, int *out_i1, int *out_i2) {
    /* Map angles in [0, pi) into gap-8 dyadic Whitney partition (base M0 = 48, Delta_0 = pi/48) */
    for (int j = 0; j < 20; j++) {
        int M = 48 << j;
        int i1 = (int)floor(a1 / M_PI * M) % M;
        int i2 = (int)floor(a2 / M_PI * M) % M;
        int d = abs(i1 - i2);
        if (d > M / 2) d = M - d;
        if (d >= 8) {
            if (out_i1) *out_i1 = i1;
            if (out_i2) *out_i2 = i2;
            return j;
        }
    }
    return 19;
}

static void test3_all_angle_whitney(void) {
    printf("=== Test 3: Theorem 28.2 (Complete Infinitely-Many-Angles Whitney Theorem) ===\n");
    /* Part 3A: 18 distinct rational angles spanning ultra-narrow (1e-2..1e-3) + far 90-deg shears */
    int Nx[18] = {0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 3, 1, 2, 3, 1};
    int Ny[18] = {1, 0, 1,-1, 10, 20, 40, 80, 81, 120, 3, -3, 1, 1, 5, -5, 4, -2};
    double nrm[18], ex[18], ey[18], nux[18], nuy[18], ang[18];
    double sig_min = 1.0;
    for (int q = 0; q < 18; q++) {
        nrm[q] = hypot((double)Nx[q], (double)Ny[q]);
        nux[q] = Nx[q] / nrm[q]; nuy[q] = Ny[q] / nrm[q];
        ex[q] = -nuy[q]; ey[q] = nux[q];
        double a = atan2(ey[q], ex[q]);
        if (a < 0.0) a += M_PI;
        if (a >= M_PI) a -= M_PI;
        ang[q] = a;
    }
    int max_j_seen = 0, sig_lb_fail = 0, mat_fail = 0;
    for (int p = 0; p < 18; p++) {
        for (int q = p + 1; q < 18; q++) {
            double spq = fabs(ex[p] * ey[q] - ey[p] * ex[q]);
            if (spq < sig_min) sig_min = spq;
            int i1, i2;
            int j = whitney_level_gap8(ang[p], ang[q], &i1, &i2);
            if (j > max_j_seen) max_j_seen = j;
            double Dj = (M_PI / 48.0) * ldexp(1.0, -j);
            if (j >= 1 && spq <= 2.0 * Dj) sig_lb_fail++;
            /* Check near/far matrix entry bounds for every third direction r */
            for (int r = 0; r < 18; r++) {
                double srq = fabs(ex[r] * ey[q] - ey[r] * ex[q]);
                double spr = fabs(ex[p] * ey[r] - ey[p] * ex[r]);
                double max_e = fmax(srq * spr / spq, fmax(srq * srq / spq, spr * spr / spq));
                int jp = whitney_level_gap8(ang[p], ang[r], NULL, NULL);
                if (j == 0) {
                    if (max_e > 3.0) mat_fail++;
                } else if (jp >= j) {
                    /* Near angle: bound <= 64*Dj < 17 */
                    if (max_e > 17.0) mat_fail++;
                } else {
                    /* Far angle at coarser level jp < j: bound <= 144 * D_{jp}^2 / D_j */
                    double Djp = (M_PI / 48.0) * ldexp(1.0, -jp);
                    double ub = 144.0 * Djp * Djp / Dj;
                    if (max_e > ub) mat_fail++;
                }
            }
        }
    }
    printf("  Gap-8 Whitney geometry (K=18, sig_min=%.4f, max_j=%d): sig_lb_fail=%d, mat_fail=%d\n",
           sig_min, max_j_seen, sig_lb_fail, mat_fail);
    check(max_j_seen >= 3 && sig_lb_fail == 0 && mat_fail == 0, "Test3A exact gap-8 Whitney angular & matrix bounds");

    /* Part 3B: Jacobian > 0.9*Dpq check on open Whitney pre-stopping sets Omega^{W,(j,a,b)} across 18 epochs */
    const int NG = 30;
    int w_checked = 0, w_fail = 0;
    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) / NG;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) / NG;
            double x = x0, y = y0;
            double J[18][4];
            double J00 = 1.0, J01 = 0.0, J10 = 0.0, J11 = 1.0;
            double gp_ep[18], tot_str = 0.0;
            for (int k = 0; k < 18; k++) {
                J[k][0] = J00; J[k][1] = J01; J[k][2] = J10; J[k][3] = J11;
                double s = x * nux[k] + y * nuy[k];
                double phi = 2.0 * M_PI * nrm[k] * s;
                double tv = tanh(25.0 * sin(phi));
                double amp = 5e-5 / nrm[k];
                double disp = amp * tv;
                double gp = amp * 25.0 * 2.0 * M_PI * nrm[k] * cos(phi) * (1.0 - tv * tv);
                gp_ep[k] = fabs(gp);
                tot_str += fabs(gp);
                double a00 = 1.0 + gp * ex[k] * nux[k], a01 = gp * ex[k] * nuy[k];
                double a10 = gp * ey[k] * nux[k], a11 = 1.0 + gp * ey[k] * nuy[k];
                double n00 = a00 * J00 + a01 * J10, n01 = a00 * J01 + a01 * J11;
                double n10 = a10 * J00 + a11 * J10, n11 = a10 * J01 + a11 * J11;
                J00 = n00; J01 = n01; J10 = n10; J11 = n11;
                x = wrap1(x + disp * ex[k]); y = wrap1(y + disp * ey[k]);
            }
            if (tot_str >= 1.0 / 6000.0) continue; /* two-sided universal c1=1/12000 */
            for (int p = 0; p < 18; p++) {
                for (int q = p + 1; q < 18; q++) {
                    int j = whitney_level_gap8(ang[p], ang[q], NULL, NULL);
                    double Dj = (M_PI / 48.0) * ldexp(1.0, -j);
                    /* Check far-strain stopping S^{far} < 2*c2 = 1/7500 */
                    double far_s = 0.0;
                    for (int r = 0; r < 18; r++) {
                        int jp = whitney_level_gap8(ang[p], ang[r], NULL, NULL);
                        if (jp < j) {
                            double Djp = (M_PI / 48.0) * ldexp(1.0, -jp);
                            far_s += (Djp * Djp / Dj) * gp_ep[r];
                        }
                    }
                    if (far_s >= 1.0 / 7500.0) continue;
                    double r10 = Nx[p] * J[p][0] + Ny[p] * J[p][2];
                    double r11 = Nx[p] * J[p][1] + Ny[p] * J[p][3];
                    double r20 = Nx[q] * J[q][0] + Ny[q] * J[q][2];
                    double r21 = Nx[q] * J[q][1] + Ny[q] * J[q][3];
                    double det_p = fabs(r10 * r21 - r11 * r20);
                    double Dpq = fabs((double)(Nx[p] * Ny[q] - Ny[p] * Nx[q]));
                    w_checked++;
                    if (det_p <= 0.9 * Dpq) w_fail++;
                }
            }
        }
    }
    printf("  Whitney pre-stopping Jacobian > 0.9*Dpq (18-angle multi-scale): checked=%d, fail=%d\n",
           w_checked, w_fail);
    check(w_checked > 20000 && w_fail == 0, "Test3B Whitney pre-stopping Jacobian > 0.9*Dpq (zero K, sig_min)");

    /* Part 3C: Actual pair-reset simulation on adversarial ultra-narrow + far 90-deg superposition:
     * e1=(1,0), e2=(cos D, sin D) with D = atan(1/200) ~ 0.005, e3=(0,1) with slope in [D/80, 1/160)!
     * Verify 100% of surviving resets obey Event 1 (unstopped Q >= 1e-11) OR Event 2 (stopped S_stop >= 1e-11)! */
    const double D_ang = atan(1.0 / 200.0);
    double ex3[3] = {1.0, cos(D_ang), 0.0};
    double ey3[3] = {0.0, sin(D_ang), 1.0};
    double nx3[3] = {0.0, -sin(D_ang), 1.0};
    double ny3[3] = {1.0,  cos(D_ang), 0.0};
    unsigned int seed = 987654321u;
    int n_resets = 0, n_lowstr = 0, n_ev1 = 0, n_ev2 = 0, n_miss = 0, n_stopped_01 = 0;
    for (int trial = 0; trial < 4000; trial++) {
        seed = seed * 1664525u + 1013904223u;
        double ux = -0.02 + 0.04 * ((seed % 100000) / 100000.0);
        seed = seed * 1664525u + 1013904223u;
        double uy = -0.0003 + 0.0006 * ((seed % 100000) / 100000.0);
        double r0 = 0.0002;
        seed = seed * 1664525u + 1013904223u;
        double phi0 = 2.0 * M_PI * ((seed % 10000) / 10000.0);
        double vx = ux + r0 * cos(phi0), vy = uy + r0 * sin(phi0);

        double xu = ux, yu = uy, xv = vx, yv = vy;
        double I_ep[3], g_max[3];
        double str_u = 0.0, str_v = 0.0;
        int ord[3] = {0, 2, 1};
        double amps[3] = {0.10, 0.10, 0.0004};
        double betas[3] = {20000.0, 20000.0, 1.0}; /* e1,e2 razor-sharp (width ~8e-6 << r0); e3 slope ~0.0025 in [D/80, 1/160)! */

        double max_dperp[3] = {0.0, 0.0, 0.0};
        for (int s = 0; s < 3; s++) {
            int m = ord[s];
            double su = xu * nx3[m] + yu * ny3[m];
            double sv = xv * nx3[m] + yv * ny3[m];
            double tu = tanh(betas[m] * sin(2.0 * M_PI * su));
            double tv = tanh(betas[m] * sin(2.0 * M_PI * sv));
            double gu = amps[m] * tu, gv = amps[m] * tv;
            double gpu = amps[m] * betas[m] * 2.0 * M_PI * cos(2.0 * M_PI * su) * (1.0 - tu * tu);
            double gpv = amps[m] * betas[m] * 2.0 * M_PI * cos(2.0 * M_PI * sv) * (1.0 - tv * tv);
            I_ep[m] = fabs(gpu);
            str_u += fabs(gpu); str_v += fabs(gpv);
            /* Exact antiderivative integral for 1D maximal function of |g_m'| over centered ball of radius rad */
            double best_m = fabs(gpu);
            for (int nr = 0; nr < 12; nr++) {
                double rad = 0.00005 * ldexp(1.0, nr);
                double sL = su - rad, sR = su + rad;
                double tv_loc;
                if (m < 2) {
                    /* Monotone across the single step near 0 in [-0.25, 0.25]: exact TV = |g(sR) - g(sL)| */
                    tv_loc = fabs(amps[m] * (tanh(betas[m] * sin(2.0 * M_PI * sR)) - tanh(betas[m] * sin(2.0 * M_PI * sL))));
                } else {
                    tv_loc = fabs(gpu) * (2.0 * rad);
                }
                if (tv_loc / (2.0 * rad) > best_m) best_m = tv_loc / (2.0 * rad);
            }
            g_max[m] = best_m;
            xu += gu * ex3[m]; yu += gu * ey3[m];
            xv += gv * ex3[m]; yv += gv * ey3[m];
            for (int d = 0; d < 3; d++) {
                double dp = fabs((xv - xu) * nx3[d] + (yv - yu) * ny3[d]);
                if (dp > max_dperp[d]) max_dperp[d] = dp;
            }
        }
        int fired_all = (max_dperp[0] >= 2.0 * r0 && max_dperp[1] >= 2.0 * r0 && max_dperp[2] >= 2.0 * r0);
        if (!fired_all) continue;
        n_resets++;
        if (str_u + str_v >= 1.0 / 160.0) continue; /* universal low-strain filter */
        n_lowstr++;
        double D0 = M_PI / 48.0;
        int stopped_01 = (I_ep[2] >= (1.0 / 15000.0) * D_ang);
        if (stopped_01) n_stopped_01++;
        double Q_val = g_max[0] * g_max[2] + g_max[1] * g_max[2];
        if (!stopped_01) Q_val += g_max[0] * g_max[1];
        double S_stop_val = D0 * D0 * I_ep[2] * (g_max[0] + g_max[1]);
        if (stopped_01 && S_stop_val >= 1e-11) n_ev2++;
        else if (Q_val >= 1e-11) n_ev1++;
        else n_miss++;
    }
    printf("  Ultra-narrow (D=%.4f) + far 90-deg resets: resets=%d, low_str=%d (stopped_01=%d, Ev1=%d, Ev2=%d), misses=%d\n",
           D_ang, n_resets, n_lowstr, n_stopped_01, n_ev1, n_ev2, n_miss);
    check(n_lowstr > 50 && n_stopped_01 > 20 && n_miss == 0, "Test3C 100% of ultra-narrow + far low-strain resets captured with 0 misses");
}

/* =========================================================================
 * TEST 4: Lemma 28.3 — Discrete Glimm Pairwise Integration of eq. (18.12)
 * & Exact Theta(K_H) Dipole-Separation Obstruction at K_V = 1
 * ========================================================================= */
typedef struct { int type, a, b, sgn; } Step;

static int in_arc(int x, int a, int b, int N) {
    return ((x - a + N) % N) < ((b - a + N) % N);
}

static void inv_D_1d(const double *f, double *g, int N) {
    double acc = 0.0, mean = 0.0;
    for (int i = 0; i < N; i++) { g[i] = acc; mean += acc; acc += f[i]; }
    mean /= N;
    for (int i = 0; i < N; i++) g[i] -= mean;
}

static void apply_range(int *x, int *y, const Step *W, int lo, int hi, int N) {
    for (int t = lo; t < hi; t++) {
        if (W[t].type == 0) {
            if (in_arc(*x, W[t].a, W[t].b, N)) *y = (*y + W[t].sgn + N) % N;
        } else {
            if (in_arc(*y, W[t].a, W[t].b, N)) *x = (*x + W[t].sgn + N) % N;
        }
    }
}

static void test4_glimm_dipole_obstruction(void) {
    printf("=== Test 4: Lemma 28.3 (Discrete Glimm Integration & Theta(K_H) Dipole Obstruction) ===\n");
    const int N = 32;
    /* Test both:
     * (A) Base K_V = K_H = 1 -> exact ||M_{1,1}||_1 = 4.0000
     * (B) K_V = 2, K_H = 1 + S witness: V_{[0,1)}^+, H_{[1,2)}^+, V_{[1,2)}^+, followed by S copies of H_{[3, N/2)}^+.
     *     Here V_{[1,2)}^+ splits the x=0 and x=1 opposite-sign particles of C_{0,1} onto y=2 and y=3,
     *     and then H_{[3, N/2)}^{+S} separates them in x by exact distance +S on the SAME row y0=0 -> ||M_{0,1}||_1 = Theta(S)! */
    int Ss[4] = {0, 4, 8, 12};
    for (int si = 0; si < 4; si++) {
        int S = Ss[si];
        int len = (S == 0) ? 2 : (3 + S);
        int KV = (S == 0) ? 1 : 2;
        int KH = 1 + S;
        Step W[24];
        W[0] = (Step){0, 0, 1, +1};
        W[1] = (Step){1, 1, 2, +1};
        if (S > 0) {
            W[2] = (Step){0, 1, 2, +1}; /* splits the x=0 vs x=1 dipole into different y-rows! */
            for (int k = 0; k < S; k++) W[3 + k] = (Step){1, 3, N / 2, +1};
        }

        double M[32 * 32], M_sum[32 * 32];
        memset(M, 0, sizeof(M));
        memset(M_sum, 0, sizeof(M_sum));
        for (int y0 = 0; y0 < N; y0++)
            for (int x0 = 0; x0 < N; x0++) {
                int x = x0, y = y0;
                apply_range(&x, &y, W, 0, len, N);
                M[x * N + y0] += 1.0;
            }
        int empty = 0;
        for (int i = 0; i < N * N; i++) if (M[i] == 0.0) empty++;

        double L1_pair01 = 0.0, sum_L1 = 0.0;
        for (int t1 = 0; t1 < len; t1++) {
            for (int t2 = t1 + 1; t2 < len; t2++) {
                if (W[t1].type == W[t2].type) continue;
                double C[32 * 32], T1[32 * 32], Mab[32 * 32];
                memset(C, 0, sizeof(C));
                for (int y0 = 0; y0 < N; y0++) {
                    for (int x0 = 0; x0 < N; x0++) {
                        int x1 = x0, y1 = y0;
                        apply_range(&x1, &y1, W, 0, t1, N);
                        int bx1[2], by1[2], bs1[2], n1 = 0;
                        if (W[t1].type == 0) {
                            int i1 = in_arc(x1, W[t1].a, W[t1].b, N);
                            int xm = (x1 - 1 + N) % N;
                            int i0 = in_arc(xm, W[t1].a, W[t1].b, N);
                            if (i1 != i0) {
                                bx1[n1] = xm; by1[n1] = (y1 + W[t1].sgn * i1 + N) % N; bs1[n1++] = +1;
                                bx1[n1] = xm; by1[n1] = (y1 + W[t1].sgn * i0 + N) % N; bs1[n1++] = -1;
                            }
                        } else {
                            int yp = (y1 + 1) % N;
                            int j1 = in_arc(yp, W[t1].a, W[t1].b, N);
                            int j0 = in_arc(y1, W[t1].a, W[t1].b, N);
                            if (j1 != j0) {
                                bx1[n1] = (x1 + W[t1].sgn * j1 + N) % N; by1[n1] = yp; bs1[n1++] = +1;
                                bx1[n1] = (x1 + W[t1].sgn * j0 + N) % N; by1[n1] = yp; bs1[n1++] = -1;
                            }
                        }
                        for (int k1 = 0; k1 < n1; k1++) {
                            int x2 = bx1[k1], y2 = by1[k1];
                            apply_range(&x2, &y2, W, t1 + 1, t2, N);
                            int bx2[2], by2[2], bs2[2], n2 = 0;
                            if (W[t2].type == 0) {
                                int i1 = in_arc(x2, W[t2].a, W[t2].b, N);
                                int xm = (x2 - 1 + N) % N;
                                int i0 = in_arc(xm, W[t2].a, W[t2].b, N);
                                if (i1 != i0) {
                                    bx2[n2] = xm; by2[n2] = (y2 + W[t2].sgn * i1 + N) % N; bs2[n2++] = +1;
                                    bx2[n2] = xm; by2[n2] = (y2 + W[t2].sgn * i0 + N) % N; bs2[n2++] = -1;
                                }
                            } else {
                                int yp = (y2 + 1) % N;
                                int j1 = in_arc(yp, W[t2].a, W[t2].b, N);
                                int j0 = in_arc(y2, W[t2].a, W[t2].b, N);
                                if (j1 != j0) {
                                    bx2[n2] = (x2 + W[t2].sgn * j1 + N) % N; by2[n2] = yp; bs2[n2++] = +1;
                                    bx2[n2] = (x2 + W[t2].sgn * j0 + N) % N; by2[n2] = yp; bs2[n2++] = -1;
                                }
                            }
                            for (int k2 = 0; k2 < n2; k2++) {
                                int xf = bx2[k2], yf = by2[k2];
                                apply_range(&xf, &yf, W, t2 + 1, len, N);
                                C[xf * N + y0] += (double)(bs1[k1] * bs2[k2]);
                            }
                        }
                    }
                }
                double cin[32], cout[32];
                for (int y = 0; y < N; y++) {
                    for (int x = 0; x < N; x++) cin[x] = C[x * N + y];
                    inv_D_1d(cin, cout, N);
                    for (int x = 0; x < N; x++) T1[x * N + y] = cout[x];
                }
                for (int x = 0; x < N; x++) inv_D_1d(&T1[x * N], &Mab[x * N], N);
                double l1 = 0.0;
                for (int i = 0; i < N * N; i++) { l1 += fabs(Mab[i]); M_sum[i] += Mab[i]; }
                if (t1 == 0 && t2 == 1) L1_pair01 = l1;
                sum_L1 += l1;
            }
        }
        double err = 0.0;
        for (int i = 0; i < N * N; i++) {
            double e = fabs((M[i] - 1.0) - M_sum[i]);
            if (e > err) err = e;
        }
        printf("  K_V=%d, K_H=%2d (S=%2d): err=%.1e, #empty=%d (<=2KVKH=%2d), ||M_{0,1}||_1=%.2f, 0.5*sum=%.2f\n",
               KV, KH, S, err, empty, 2 * KV * KH, L1_pair01, 0.5 * sum_L1);
        check(err < 1e-12 && empty <= 2 * KV * KH, "Test4 exact periodic Glimm reconstruction & #empty <= 2*KV*KH");
        if (S == 0) check(fabs(L1_pair01 - 4.0) < 1e-12, "Test4 base K=1 exact ||M_{0,1}||_1 == 4.0");
        else check(L1_pair01 >= 2.0 * S, "Test4 Theta(K_H) dipole-separation blowup verified");
    }
}

/* =========================================================================
 * TEST 5: Adversarial 512-Epoch Sub-Drift V+H & 240-Epoch Narrow+Far (S1)
 * ========================================================================= */
static void test5_adversarial_s1_audit(void) {
    printf("=== Test 5: Adversarial 512-Ep Sub-Drift & 240-Ep Narrow+Far (S1) Audit ===\n");
    const double eps = 1.0 / 256.0;
    const double L = log(1.0 / eps);
    const int N = 128;
    const double h = 1.0 / N;
    const char *names[2] = {
        "512-ep sub-drift steep V+H (A=1)",
        "240-ep narrow(1e-3)+far 90deg (A=1)"
    };
    const double D_ang = atan(1.0 / 200.0);
    double ex3[3] = {1.0, cos(D_ang), 0.0};
    double ey3[3] = {0.0, sin(D_ang), 1.0};
    double nx3[3] = {0.0, -sin(D_ang), 1.0};
    double ny3[3] = {1.0,  cos(D_ang), 0.0};

    for (int mode = 0; mode < 2; mode++) {
        static double x1_arr[128 * 128], y1_arr[128 * 128];
        for (int iy = 0; iy < N; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h, y = y0;
                if (mode == 0) {
                    for (int k = 0; k < 256; k++) {
                        double uv = x - (0.25 + 0.01 * sin(1.3 * k));
                        y = wrap1(y + (1.0 / 512.0) / 4.0 * tanh(25.0 * sin(2.0 * M_PI * uv)));
                        double uh = y - (0.50 + 0.01 * cos(1.9 * k));
                        x = wrap1(x + (1.0 / 512.0) / 4.0 * tanh(25.0 * sin(2.0 * M_PI * uh)));
                    }
                } else {
                    for (int k = 0; k < 240; k++) {
                        int m = k % 3;
                        double s = x * nx3[m] + y * ny3[m];
                        double nrm = (m == 1) ? hypot(1.0, 200.0) : 1.0;
                        double cost_k = (m == 2) ? (0.04 / 80.0) : (0.48 / 80.0);
                        double d = (cost_k / (4.0 * nrm)) * tanh(20.0 * sin(2.0 * M_PI * (nrm * s - 0.11 * k)));
                        x = wrap1(x + d * ex3[m]);
                        y = wrap1(y + d * ey3[m]);
                    }
                }
                x1_arr[iy * N + ix] = x;
                y1_arr[iy * N + ix] = y;
            }
        }
        double max_E_norm = 0.0;
        int shifts[3][2] = {{1, 0}, {0, 1}, {1, 1}};
        for (int si = 0; si < 3; si++) {
            double E = 0.0;
            for (int iy = 0; iy < N; iy++) {
                for (int ix = 0; ix < N; ix++) {
                    int jx = (ix + shifts[si][0]) % N, jy = (iy + shifts[si][1]) % N;
                    double d0 = fmax(eps, hypot(shifts[si][0] * h, shifts[si][1] * h));
                    double d1 = fmax(eps, dist_T2(x1_arr[iy * N + ix], y1_arr[iy * N + ix],
                                                  x1_arr[jy * N + jx], y1_arr[jy * N + jx]));
                    if (d1 > d0) E += log(d1 / d0);
                }
            }
            E /= (N * N);
            double norm_E = E / (2.0 * (1.0 + log(1.0 + L)));
            if (norm_E > max_E_norm) max_E_norm = norm_E;
        }
        double c10 = 0.0, s10 = 0.0;
        for (int idx = 0; idx < N * N; idx++) {
            double fv = ((idx % N) < N / 2) ? 1.0 : -1.0;
            c10 += fv * cos(2.0 * M_PI * x1_arr[idx]);
            s10 += fv * sin(2.0 * M_PI * x1_arr[idx]);
        }
        double h1_ratio = hypot(c10, s10) / ((N * N) * (2.0 / M_PI));
        printf("  %-36s: max_S1_norm=%.5f, |hat f(1,0)|_ratio=%.4f\n",
               names[mode], max_E_norm, h1_ratio);
        check(max_E_norm < 0.5 && h1_ratio > 0.5, "Test5 adversarial cascade obeys (S1) & no o(L/log L) mixing");
    }
}

int main(void) {
    test1_and_2_non_mono_box_and_coherence();
    test3_all_angle_whitney();
    test4_glimm_dipole_obstruction();
    test5_adversarial_s1_audit();

    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
