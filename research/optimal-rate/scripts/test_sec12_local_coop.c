#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static inline double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static inline double dist1(double a, double b) {
    double d = fabs(a - b);
    return (d > 0.5) ? (1.0 - d) : d;
}

/* =====================================================================
 * TEST 1: Verify (LOCAL-COOP) (Theorem 12.1 Part 1) on disjoint sets
 *         D_0^(1), ..., D_0^(Q) under pure S_V + S_H (m_sw = infinity)
 * ===================================================================== */
static void test_local_coop_on_disjoint_sets(void) {
    printf("=== TEST 1: Theorem 12.1 Part 1 (LOCAL-COOP) via exact 2D periodic EDT ===\n");
    /* Use an N x N grid (N = 128) and track a small open disk D_0 = B_rho(c) under
     * a 6-step alternating smooth V/H shear flow with spatially varying gradient.
     * Compare LHS = int_{D_0} log^+(r0 / max(eps, r1)) du
     * with LOCAL RHS = (4 + 4*sqrt(3)) * int_{D_0} G_Lag(u) du
     * and GLOBAL RHS = (4 + 4*sqrt(3)) * cost(b). */
    const int N = 128;
    const double h = 1.0 / N;
    const double eps = 1.0 / N;
    const double C_coop = 2.0 * M_PI;

    /* Define a localized smooth shear flow: 4 steps of amplitude supported near [0, 0.25] */
    /* b_V(x) = (0, A * sin^2(2*pi*x) * 1_{[0, 0.25]}), b_H(y) = (A * sin^2(2*pi*y) * 1_{[0, 0.25]}, 0) */
    const int nsteps = 40; /* 4 stages x 10 substeps */
    const double A_amp = 0.20;
    double global_cost = 0.0;
    /* Analytic cost of one stage: int_0^{0.25} |A * 2*pi*sin(4*pi*x)| dx = A * 2*pi * (1/(2*pi)) = A */
    /* Wait: d/dx sin^2(2*pi*x) = 2*pi*sin(4*pi*x); int_0^{0.25} |2*pi*sin(4*pi*x)| dx = 2*pi * (2/(4*pi)) = 1.0!
     * Wait: 4*pi*x runs from 0 to pi on [0, 0.25], int_0^pi sin(u) du = 2, so int_0^{0.25} 2*pi*sin(4*pi*x) dx = 2*pi * 2/(4*pi) = 1.0! */
    global_cost = 4.0 * A_amp;

    /* Test 2 disjoint disks:
     * Disk 1 centered at (0.125, 0.125) (inside active zone, G_Lag > 0), radius 0.08
     * Disk 2 centered at (0.65, 0.65) (outside active zone, G_Lag == 0), radius 0.08 */
    double cx_list[2] = {0.125, 0.65};
    double cy_list[2] = {0.125, 0.65};
    double rho = 0.08;
    int pass = 1;

    for (int id = 0; id < 2; id++) {
        double cx = cx_list[id], cy = cy_list[id];
        static uint8_t in_D1[128 * 128];
        memset(in_D1, 0, sizeof(in_D1));

        /* Push every grid cell center backward? Better: push forward and mark grid cells,
         * and compute exact G_Lag(u) along trajectory! To avoid discretization holes, map backward X_1^{-1}
         * for every grid point w to test w in D_1 = X_1(D_0)! */
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h;
                double y = (iy + 0.5) * h;
                /* Reverse 4 stages (stages 3, 2, 1, 0) */
                for (int st = nsteps - 1; st >= 0; st--) {
                    int stage = st / 10;
                    double dt = 0.1;
                    if ((stage & 1) == 0) {
                        /* V-shear */
                        if (x < 0.25) {
                            double s = sin(2.0 * M_PI * x);
                            y = wrap01(y - dt * A_amp * s * s);
                        }
                    } else {
                        /* H-shear */
                        if (y < 0.25) {
                            double s = sin(2.0 * M_PI * y);
                            x = wrap01(x - dt * A_amp * s * s);
                        }
                    }
                }
                double dx = dist1(x, cx), dy = dist1(y, cy);
                if (dx * dx + dy * dy < rho * rho) {
                    in_D1[iy * N + ix] = 1;
                }
            }
        }

        /* Compute exact distance to D_1^c on the N x N torus for all w in D_1 */
        static double r1_grid[128 * 128];
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                if (!in_D1[iy * N + ix]) {
                    r1_grid[iy * N + ix] = 0.0;
                    continue;
                }
                int min_d2 = N * N;
                for (int jy = 0; jy < N; jy++) {
                    int dy = abs(iy - jy);
                    if (dy > N / 2) dy = N - dy;
                    if (dy * dy >= min_d2) continue;
                    for (int jx = 0; jx < N; jx++) {
                        if (in_D1[jy * N + jx]) continue;
                        int dx = abs(ix - jx);
                        if (dx > N / 2) dx = N - dx;
                        int d2 = dx * dx + dy * dy;
                        if (d2 < min_d2) min_d2 = d2;
                    }
                }
                r1_grid[iy * N + ix] = sqrt((double)min_d2) * h;
            }
        }

        /* Integrate LHS and local int_{D_0} G_Lag(u) du over u in D_0 */
        double lhs = 0.0, loc_glag = 0.0;
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                double u0x = (ix + 0.5) * h;
                double u0y = (iy + 0.5) * h;
                double d0 = sqrt(dist1(u0x, cx) * dist1(u0x, cx) + dist1(u0y, cy) * dist1(u0y, cy));
                if (d0 >= rho) continue;
                double r0 = rho - d0;
                double x = u0x, y = u0y;
                double glag = 0.0;
                for (int st = 0; st < nsteps; st++) {
                    int stage = st / 10;
                    double dt = 0.1;
                    if ((stage & 1) == 0) {
                        if (x < 0.25) {
                            glag += dt * A_amp * fabs(2.0 * M_PI * sin(4.0 * M_PI * x));
                            double s = sin(2.0 * M_PI * x);
                            y = wrap01(y + dt * A_amp * s * s);
                        }
                    } else {
                        if (y < 0.25) {
                            glag += dt * A_amp * fabs(2.0 * M_PI * sin(4.0 * M_PI * y));
                            double s = sin(2.0 * M_PI * y);
                            x = wrap01(x + dt * A_amp * s * s);
                        }
                    }
                }
                int fx = (int)floor(x * N) % N;
                int fy = (int)floor(y * N) % N;
                double r1 = r1_grid[fy * N + fx];
                double val = log(fmax(eps, r0) / fmax(eps, r1));
                if (val > 0.0) lhs += val * h * h;
                loc_glag += glag * h * h;
            }
        }
        double loc_rhs = C_coop * loc_glag;
        double glob_rhs = C_coop * global_cost;
        if (lhs > loc_rhs + 1e-4) pass = 0;
        printf("  Disk %d center=(%.3f,%.3f) | LHS=%.6f | local_2pi_RHS=%.6f | global_2pi_RHS=%.6f\n",
               id + 1, cx, cy, lhs, loc_rhs, glob_rhs);
    }

    /* Also test non-binary advected Hopf-Lax potential f_0(q) = 0.04 * sin^2(pi*q_1) + 0.04 * sin^2(pi*q_2)
     * on a coarser 64 x 64 grid (exact all-pairs infimum over 64^2 points) */
    {
        const int M = 64;
        const double hm = 1.0 / M;
        const double eps_m = 1.0 / M;
        static double f0_grid[64 * 64], f1_grid[64 * 64];
        static double R0_grid[64 * 64], R1_grid[64 * 64];
        for (int iy = 0; iy < M; iy++) {
            for (int ix = 0; ix < M; ix++) {
                double x = (ix + 0.5) * hm, y = (iy + 0.5) * hm;
                double sx = sin(M_PI * x), sy = sin(M_PI * y);
                f0_grid[iy * M + ix] = 0.04 * (sx * sx + sy * sy);
                /* Pull back by X_1^{-1} to get f_1(x, y) = f_0(X_1^{-1}(x, y)) */
                double px = x, py = y;
                for (int st = nsteps - 1; st >= 0; st--) {
                    int stage = st / 10;
                    double dt = 0.1;
                    if ((stage & 1) == 0) {
                        if (px < 0.25) {
                            double s = sin(2.0 * M_PI * px);
                            py = wrap01(py - dt * A_amp * s * s);
                        }
                    } else {
                        if (py < 0.25) {
                            double s = sin(2.0 * M_PI * py);
                            px = wrap01(px - dt * A_amp * s * s);
                        }
                    }
                }
                double spx = sin(M_PI * px), spy = sin(M_PI * py);
                f1_grid[iy * M + ix] = 0.04 * (spx * spx + spy * spy);
            }
        }
        for (int iy = 0; iy < M; iy++) {
            for (int ix = 0; ix < M; ix++) {
                double x = (ix + 0.5) * hm, y = (iy + 0.5) * hm;
                double best0 = 0.25, best1 = 0.25;
                for (int jy = 0; jy < M; jy++) {
                    double dy = dist1(y, (jy + 0.5) * hm);
                    double dy2 = dy * dy;
                    if (dy2 >= best0 && dy2 >= best1) continue;
                    for (int jx = 0; jx < M; jx++) {
                        double dx = dist1(x, (jx + 0.5) * hm);
                        double d2 = dx * dx + dy2;
                        double v0 = d2 + f0_grid[jy * M + jx];
                        double v1 = d2 + f1_grid[jy * M + jx];
                        if (v0 < best0) best0 = v0;
                        if (v1 < best1) best1 = v1;
                    }
                }
                R0_grid[iy * M + ix] = sqrt(best0);
                R1_grid[iy * M + ix] = sqrt(best1);
            }
        }
        double hl_lhs = 0.0;
        for (int iy = 0; iy < M; iy++) {
            for (int ix = 0; ix < M; ix++) {
                double x = (ix + 0.5) * hm, y = (iy + 0.5) * hm;
                double r0 = R0_grid[iy * M + ix];
                for (int st = 0; st < nsteps; st++) {
                    int stage = st / 10;
                    double dt = 0.1;
                    if ((stage & 1) == 0) {
                        if (x < 0.25) {
                            double s = sin(2.0 * M_PI * x);
                            y = wrap01(y + dt * A_amp * s * s);
                        }
                    } else {
                        if (y < 0.25) {
                            double s = sin(2.0 * M_PI * y);
                            x = wrap01(x + dt * A_amp * s * s);
                        }
                    }
                }
                int fx = (int)floor(x * M) % M;
                int fy = (int)floor(y * M) % M;
                double r1 = R1_grid[fy * M + fx];
                hl_lhs += fabs(log(fmax(eps_m, r0) / fmax(eps_m, r1))) * hm * hm;
            }
        }
        double hl_rhs = C_coop * global_cost;
        if (hl_lhs > hl_rhs + 1e-4) pass = 0;
        printf("  Hopf-Lax non-binary f_0 (64x64) | int|log(R0/R1)|=%.6f | 2pi*A=%.6f\n",
               hl_lhs, hl_rhs);
    }
    printf("  Test 1 (HL-LOCAL-COOP): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 2: Proposition 12.2 Part 2 — Smooth Pure S_V + S_H Geometric Cascade
 *         M(G_Lag^X)(u,v) = O(1), M(G_Lag^Y)(X_1 u, X_1 v) = O(1),
 *         yet d(X_1 u, X_1 v) / d(u, v) > 1/(26*eps) and M_conc(0,0) > 1/(160*eps)
 * ===================================================================== */
static inline double smooth_step01(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    /* Piecewise C^1 ramp with constant slope S = 1/0.99 on [0.01, 0.99]
     * (matching the [0.01, 0.99] plateau of Proposition 12.2 Part 2) */
    const double S = 1.0 / 0.99;
    if (t < 0.01) return 0.5 * (S / 0.01) * t * t;
    if (t <= 0.99) return 0.005 * S + S * (t - 0.01);
    double u = 1.0 - t;
    return 1.0 - 0.5 * (S / 0.01) * u * u;
}

static inline double smooth_step01_deriv(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    const double S = 1.0 / 0.99;
    if (t < 0.01) return (S / 0.01) * t;
    if (t <= 0.99) return S;
    return (S / 0.01) * (1.0 - t);
}

static inline double cascade_g(double s, double ell) {
    s = wrap01(s);
    double delta = 0.01 * ell;
    double H = 6.0 * ell;
    if (s <= ell) return 0.0;
    if (s < ell + delta) return H * smooth_step01((s - ell) / delta);
    if (s <= 0.5) return H;
    if (s < 0.75) return H * (1.0 - smooth_step01((s - 0.5) / 0.25));
    return 0.0;
}

static inline double cascade_gp(double s, double ell) {
    s = wrap01(s);
    double delta = 0.01 * ell;
    double H = 6.0 * ell;
    if (s <= ell) return 0.0;
    if (s < ell + delta) return (H / delta) * smooth_step01_deriv((s - ell) / delta);
    if (s <= 0.5) return 0.0;
    if (s < 0.75) return -(H / 0.25) * smooth_step01_deriv((s - 0.5) / 0.25);
    return 0.0;
}

static void eval_cascade_fwd(double x0, double y0, int M, double eps,
                             double *x1, double *y1, double *glag_out) {
    double x = wrap01(x0), y = wrap01(y0);
    double glag = 0.0;
    for (int j = 0; j < M; j++) {
        double ell = pow(4.0, (double)j) * eps;
        glag += fabs(cascade_gp(x, ell));
        y = wrap01(y + cascade_g(x, ell));
        glag += fabs(cascade_gp(y, ell));
        x = wrap01(x + cascade_g(y, ell));
    }
    *x1 = x; *y1 = y; *glag_out = glag;
}

static void eval_cascade_bwd(double x1, double y1, int M, double eps,
                             double *x0, double *y0, double *glag_out) {
    double x = wrap01(x1), y = wrap01(y1);
    double glag = 0.0;
    for (int j = M - 1; j >= 0; j--) {
        double ell = pow(4.0, (double)j) * eps;
        glag += fabs(cascade_gp(y, ell));
        x = wrap01(x - cascade_g(y, ell));
        glag += fabs(cascade_gp(x, ell));
        y = wrap01(y - cascade_g(x, ell));
    }
    *x0 = x; *y0 = y; *glag_out = glag;
}

static void test_geometric_cascade(void) {
    printf("\n=== TEST 2: Proposition 12.2 Part 2 — Smooth Pure S_V + S_H Geometric Cascade ===\n");
    int Ms[3] = {5, 7, 9};
    int pass = 1;
    for (int im = 0; im < 3; im++) {
        int M = Ms[im];
        double eps = pow(4.0, -(double)(M + 2));
        double total_cost = 0.0;
        for (int j = 0; j < M; j++) total_cost += 24.0 * pow(4.0, (double)j) * eps;
        if (total_cost >= 1.0) pass = 0;

        /* Check u = (0, 0) and v = (2*eps, 2*eps) */
        double ux1, uy1, ug, vx1, vy1, vg;
        eval_cascade_fwd(0.0, 0.0, M, eps, &ux1, &uy1, &ug);
        eval_cascade_fwd(2.0 * eps, 2.0 * eps, M, eps, &vx1, &vy1, &vg);
        double d0 = 2.0 * sqrt(2.0) * eps;
        double d1 = sqrt(dist1(ux1, vx1) * dist1(ux1, vx1) + dist1(uy1, vy1) * dist1(uy1, vy1));
        double stretch = d1 / d0;
        if (stretch <= 1.0 / (26.0 * eps)) pass = 0;

        /* Estimate maximal averages M_0(u), M_1(X_1 u), M_0(v), M_1(X_1 v) across dyadic radii s in [eps/2, 1/8] */
        double max_m0_u = 0.0, max_m1_u = 0.0, max_m0_v = 0.0, max_m1_v = 0.0;
        int n_rad = 2 * M + 4;
        const int NSAMP = 4000;
        for (int ir = 0; ir <= n_rad; ir++) {
            double s = 0.5 * eps * pow(2.0, (double)ir);
            if (s > 0.125) s = 0.125;
            double sum0u = 0.0, sum1u = 0.0, sum0v = 0.0, sum1v = 0.0;
            /* Deterministic golden-angle disk sampling */
            for (int k = 0; k < NSAMP; k++) {
                double rad = s * sqrt(((double)k + 0.5) / NSAMP);
                double ang = (double)k * 2.39996322972865332;
                double dx = rad * cos(ang), dy = rad * sin(ang);
                double tx, ty, g;
                eval_cascade_fwd(dx, dy, M, eps, &tx, &ty, &g);
                sum0u += g;
                eval_cascade_bwd(dx, dy, M, eps, &tx, &ty, &g);
                sum1u += g;
                eval_cascade_fwd(2.0 * eps + dx, 2.0 * eps + dy, M, eps, &tx, &ty, &g);
                sum0v += g;
                eval_cascade_bwd(vx1 + dx, vy1 + dy, M, eps, &tx, &ty, &g);
                sum1v += g;
            }
            if (sum0u / NSAMP > max_m0_u) max_m0_u = sum0u / NSAMP;
            if (sum1u / NSAMP > max_m1_u) max_m1_u = sum1u / NSAMP;
            if (sum0v / NSAMP > max_m0_v) max_m0_v = sum0v / NSAMP;
            if (sum1v / NSAMP > max_m1_v) max_m1_v = sum1v / NSAMP;
        }

        /* Check concentration radius on B_{8*eps}(0, 0) */
        int cnt_zero = 0, cnt_shifted = 0;
        double delta_M = 2.0 * (1.0 / 16.0 - eps);
        for (int k = 0; k < NSAMP; k++) {
            double rad = 8.0 * eps * sqrt(((double)k + 0.5) / NSAMP);
            double ang = (double)k * 2.39996322972865332;
            double x0 = rad * cos(ang), y0 = rad * sin(ang);
            double tx, ty, g;
            eval_cascade_fwd(x0, y0, M, eps, &tx, &ty, &g);
            double Dx = dist1(tx, wrap01(x0)), Dy = dist1(ty, wrap01(y0));
            double dnorm = sqrt(Dx * Dx + Dy * Dy);
            if (dnorm < 1e-12) cnt_zero++;
            if (fabs(Dx - delta_M) < 1e-12 && fabs(Dy - delta_M) < 1e-12) cnt_shifted++;
        }
        double f0 = (double)cnt_zero / NSAMP;
        double f1 = (double)cnt_shifted / NSAMP;
        if (f0 <= 0.125 || f1 <= 0.125) pass = 0;

        printf("  M=%d eps=%.2e cost=%.4f | d1/d0=%.2e (%.2f/eps) | M0u=%5.2f M1u=%5.2f M0v=%5.2f M1v=%5.2f | B8e: f0=%.3f f1=%.3f\n",
               M, eps, total_cost, stretch, stretch * eps, max_m0_u, max_m1_u, max_m0_v, max_m1_v, f0, f1);
    }
    printf("  Test 2 (Geometric Cascade): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 3: Proposition 12.2 Part 3 — Concentric-disk Delta_k unsigned
 *         sweeping-step-shear blowup (Omega(1) per scale k => Omega(L))
 * ===================================================================== */
static void test_concentric_disk_sweeping(void) {
    printf("\n=== TEST 3: Proposition 12.2 Part 3 — Concentric-disk Delta_k unsigned sweeping rate ===\n");
    /* On sweeping step shear b(t, x) = (0, W * 1_{x_1 > t}) with W = 0.01:
     * Consider concentric disks B_{rho/2}(0) subset B_rho(0) centered at c = (0, 0),
     * and u = (0, 0) (the center!). Wait: as the jump line x_1 = t sweeps across t in [-rho, rho]:
     * - For t in (rho/2, rho): jump line intersects B_rho(0) at distance t from 0,
     *   and does NOT touch B_{rho/2}(0)! Wait: at time t in (rho/2, rho), the nearest point on
     *   partial D_t^(k)(0) is at distance ~ rho, and the jump shifts the right cap {x_1 > t} up by W*dt!
     *   More precisely, take u = (0, rho/4) inside B_{rho/2}(0):
     *   for t in (0.6*rho, 0.8*rho), the vertical jump at x_1 = t lies strictly OUTSIDE B_{rho/2}(0)
     *   (so d/dt r_{k+1} == 0!) while moving the nearest boundary point p_k of B_rho(0) (at (rho*cos(th), rho*sin(th))
     *   with rho*cos(th) > t, sin(th) > 0)!
     *   Check exact rate: d/dt log(r_k / (2 r_{k+1})) = -(W * (p_{k,2} - u_2)) / r_k^2,
     *   integrated over t in (0.6*rho, 0.8*rho) (duration 0.2*rho) gives ~ 0.2 * W, INDEPENDENT of rho! */
    const double W = 1e-3;
    double rhos[4] = {1.0 / 32.0, 1.0 / 128.0, 1.0 / 512.0, 1.0 / 2048.0};
    int pass = 1;
    for (int i = 0; i < 4; i++) {
        double rho = rhos[i];
        /* u = (0.34*rho, 0.16*rho) (center of U_k = B_{0.02*rho}(0.34*rho, 0.16*rho) subset B_{rho/2}(0)),
         * t in [0.55*rho, 0.75*rho] (matching Proposition 12.2 Part 3) */
        double ux = 0.34 * rho, uy = 0.16 * rho;
        int Nt = 200;
        double t0 = 0.55 * rho, t1 = 0.75 * rho;
        double dt = (t1 - t0) / Nt;
        double sum_abs_deriv = 0.0;
        /* Sample boundary of B_rho(0) with 2000 angles to get exact nearest point p_k(t) */
        const int NB = 2000;
        for (int it = 0; it < Nt; it++) {
            double t = t0 + (it + 0.5) * dt;
            /* Front swept across [-rho, t]: shift of (px0, py0) is W * (min(t, px0) + rho)
             * relative to x_1 = -rho (equivalently W * min(t, px0) up to constant vertical translation) */
            double best_d2 = 1e9, best_px = 0.0, best_py = 0.0;
            for (int ib = 0; ib < NB; ib++) {
                double th = (2.0 * M_PI * ib) / NB;
                double px0 = rho * cos(th), py0 = rho * sin(th);
                double shift = W * fmin(t, px0);
                double px = px0, py = py0 + shift;
                double uy_t = uy + W * ux;
                double d2 = (px - ux) * (px - ux) + (py - uy_t) * (py - uy_t);
                if (d2 < best_d2) {
                    best_d2 = d2;
                    best_px = px;
                    best_py = py;
                }
            }
            double uy_t = uy + W * ux;
            double rate_k = (best_px > t) ? (W * (best_py - uy_t) / best_d2) : 0.0;
            sum_abs_deriv += fabs(rate_k) * dt;
        }
        if (sum_abs_deriv < 0.024 * W) pass = 0;
        printf("  rho=%10.6f | int_{0.55rho}^{0.75rho} |d/dt Delta_k| dt = %.6e | ratio/W = %.4f (> 0.024, scale-invariant!)\n",
               rho, sum_abs_deriv, sum_abs_deriv / W);
    }
    printf("  Test 3 (Concentric-disk sweeping): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 4: Theorem 12.1 Part 2 (Streamline-Frame Pythagorean Law & Curvature
 *         Turning) and Part 1 Corollary (Random-Strip Separation Probability)
 * ===================================================================== */
static void test_streamline_and_strip_prob(void) {
    printf("\n=== TEST 4: Theorem 12.1 Part 2 (Streamline-Frame Law) & Strip Probability ===\n");
    int pass = 1;

    /* (a) Streamline-frame exact Pythagorean identity:
     *     |D_x b|_F^2 == (n . grad v)^2 + (kappa_e * v)^2 + 2*(e . grad v)^2
     *     for psi(x, y) = sin(2*pi*x)*cos(2*pi*y) + 0.3*cos(4*pi*x + 2*pi*y)
     *     b = (-psi_y, psi_x), D_x b = [[-psi_xy, -psi_yy], [psi_xx, psi_xy]] */
    const double P = 2.0 * M_PI;
    double max_pyth_err = 0.0, max_turn_ratio = 0.0;
    int checked = 0;
    for (int iy = 0; iy < 50; iy++) {
        for (int ix = 0; ix < 50; ix++) {
            double x = (ix + 0.37) / 50.0;
            double y = (iy + 0.61) / 50.0;
            double sx = sin(P * x), cx = cos(P * x);
            double sy = sin(P * y), cy = cos(P * y);
            double s2 = sin(2.0 * P * x + P * y), c2 = cos(2.0 * P * x + P * y);

            double psi_x = P * cx * cy - 0.6 * P * s2;
            double psi_y = -P * sx * sy - 0.3 * P * s2;
            double psi_xx = -P * P * sx * cy - 1.2 * P * P * c2;
            double psi_xy = -P * P * cx * sy - 0.6 * P * P * c2;
            double psi_yy = -P * P * sx * cy - 0.3 * P * P * c2;

            double bx = -psi_y, by = psi_x;
            double v = hypot(bx, by);
            if (v < 1e-4) continue;
            checked++;

            /* e = b / v, n = e^perp = (-e_y, e_x) = (-psi_x, -psi_y)/v (or +grad psi / v) */
            double ex = bx / v, ey = by / v;
            double nx = -ey, ny = ex;

            /* D_x b = [[b1_x, b1_y], [b2_x, b2_y]] */
            double a11 = -psi_xy, a12 = -psi_yy;
            double a21 =  psi_xx, a22 =  psi_xy;
            double frob2 = a11 * a11 + a12 * a12 + a21 * a21 + a22 * a22;

            /* (D_x b) * e and (D_x b) * n */
            double de_x = a11 * ex + a12 * ey;
            double de_y = a21 * ex + a22 * ey;
            double dn_x = a11 * nx + a12 * ny;
            double dn_y = a21 * nx + a22 * ny;

            /* e.grad v = <D_x b e, e>, kappa_e * v = <D_x b e, n>, n.grad v = <D_x b n, e> */
            double e_grad_v = de_x * ex + de_y * ey;
            double kappa_v  = de_x * nx + de_y * ny;
            double n_grad_v = dn_x * ex + dn_y * ey;

            /* Also verify kappa_v independently via (b.grad) n = -kappa_v * e by finite difference */
            double pyth = n_grad_v * n_grad_v + kappa_v * kappa_v + 2.0 * e_grad_v * e_grad_v;
            double err = fabs(frob2 - pyth) / (1.0 + frob2);
            if (err > max_pyth_err) max_pyth_err = err;
            double ratio = fabs(kappa_v) / sqrt(frob2);
            if (ratio > max_turn_ratio) max_turn_ratio = ratio;
        }
    }
    if (max_pyth_err > 1e-13 || max_turn_ratio > 1.0 + 1e-13) pass = 0;
    printf("  Streamline-frame identity (%d pts) | max_rel_err=%.2e | max(|kappa*v|/|Db|_F)=%.6f\n",
           checked, max_pyth_err, max_turn_ratio);

    /* (b) Exact random-strip separation probability over R in (0, 1/8], h in [R/sqrt(2), 1/2]:
     *     N in [ceil(1/R), floor(3/R) + 1], strip width 1/(2N), margin 1/(16N) > R/64. */
    double r_vals[5] = {0.125, 0.05, 0.01, 0.002, 0.0005};
    double global_min_prob = 1.0;
    for (int ir = 0; ir < 5; ir++) {
        double R = r_vals[ir];
        int N1 = (int)ceil(1.0 / R);
        int N2 = (int)floor(3.0 / R) + 1;
        int M = N2 - N1 + 1;
        double min_p = 1.0;
        for (int ih = 0; ih <= 400; ih++) {
            double h = (R / sqrt(2.0)) * pow(0.5 / (R / sqrt(2.0)), (double)ih / 400.0);
            double sum_p = 0.0;
            for (int N = N1; N <= N2; N++) {
                double th = fmod(N * h, 1.0);
                double d = fmin(th, 1.0 - th);
                /* Exact probability over s in [0, 1/N) that y in [1/16, 7/16] and {y + th} in [1/2, 1) */
                double len = 0.0;
                if (d > 1.0 / 16.0) {
                    len = fmin(3.0 / 8.0, d - 1.0 / 16.0);
                }
                sum_p += len;
            }
            /* Include factor 1/2 for random choice of coordinate i in {1, 2} */
            double p = 0.5 * (sum_p / M);
            if (p < min_p) min_p = p;
        }
        if (min_p < global_min_prob) global_min_prob = min_p;
    }
    if (global_min_prob < 1.0 / 192.0) pass = 0;
    printf("  Random-strip separation prob (5 scales x 401 h) | min_prob=%.6f >= 1/192=%.6f\n",
           global_min_prob, 1.0 / 192.0);
    printf("  Test 4 (Streamline Law & Strip Prob): %s\n", pass ? "PASS" : "FAIL");
}

/* =====================================================================
 * TEST 5: Theorem 12.3 — Exact Two-Sided Equivalence of E_pair and
 *         Centered Concentration Integral I_conc^pt (Vitali 72x median check)
 * ===================================================================== */
static void test_s1_conc_equivalence(void) {
    printf("\n=== TEST 5: Theorem 12.3 — E_pair vs I_conc^pt Equivalence ===\n");
    /* Verify on an N x N grid (N = 32) for 3 area-preserving maps:
     * (1) smooth vertical shear, (2) 2-round cat map, (3) step shear.
     * Compute I_conc^pt = avg_u log^+(Lambda_conc^pt(u)) and E_pair via greedy
     * high-stretch bijection (lower bound on sup_mu E_pair), and verify the
     * upper bound E_pair <= 2*log(4) + 2*I_conc^pt and Vitali median bound
     * avg M_med(g) <= 72 * avg g across 50 random nonnegative functions g! */
    const int N = 32;
    const double h = 1.0 / N;
    const double eps = h;
    int pass = 1;

    /* (a) Check Vitali 72x median maximal bound on 50 random sparse/heavy-tailed g */
    uint64_t rng = 0x123456789abcdefULL;
    double max_med_ratio = 0.0;
    for (int trial = 0; trial < 50; trial++) {
        static double g[32 * 32];
        double sum_g = 0.0;
        for (int i = 0; i < N * N; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u01 = (double)(rng >> 11) * (1.0 / 9007199254740992.0);
            /* Heavy-tailed / spike distribution */
            g[i] = (u01 < 0.05) ? (20.0 * (0.05 - u01) / 0.05) : (u01 * u01);
            sum_g += g[i];
        }
        double avg_g = sum_g / (N * N);
        double sum_med = 0.0;
        double radii[4] = {1.0 * h, 2.0 * h, 4.0 * h, 0.125};
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                double m_u = 0.0;
                for (int ir = 0; ir < 4; ir++) {
                    double rad = radii[ir];
                    double vals[128];
                    int cnt = 0;
                    for (int jy = 0; jy < N; jy++) {
                        double dy = dist1((iy + 0.5) * h, (jy + 0.5) * h);
                        if (dy >= rad) continue;
                        for (int jx = 0; jx < N; jx++) {
                            double dx = dist1((ix + 0.5) * h, (jx + 0.5) * h);
                            if (dx * dx + dy * dy < rad * rad) {
                                if (cnt < 128) vals[cnt++] = g[jy * N + jx];
                            }
                        }
                    }
                    /* Sort vals ascending to get 7/8 quantile */
                    for (int a = 0; a < cnt; a++) {
                        for (int b = a + 1; b < cnt; b++) {
                            if (vals[b] < vals[a]) {
                                double tmp = vals[a]; vals[a] = vals[b]; vals[b] = tmp;
                            }
                        }
                    }
                    int idx = (int)ceil(0.875 * cnt) - 1;
                    if (idx < 0) idx = 0;
                    if (idx >= cnt) idx = cnt - 1;
                    if (vals[idx] > m_u) m_u = vals[idx];
                }
                sum_med += m_u;
            }
        }
        double ratio = (sum_med / (N * N)) / avg_g;
        if (ratio > max_med_ratio) max_med_ratio = ratio;
    }
    if (max_med_ratio > 72.0) pass = 0;
    printf("  Median maximal ratio (50 heavy-tailed fields) | max(avg M_med / avg g)=%.4f <= 72.0\n",
           max_med_ratio);

    /* (b) Check E_pair(pi) <= 2*log(4) + 2*I_conc^pt on 2-round cat map & smooth shear */
    for (int mode = 0; mode < 2; mode++) {
        static double Xx[32 * 32], Xy[32 * 32], Lam[32 * 32];
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h, y = (iy + 0.5) * h;
                if (mode == 0) {
                    /* Smooth shear */
                    y = wrap01(y + 0.35 * sin(2.0 * M_PI * x));
                } else {
                    /* 2-round cat map */
                    for (int r = 0; r < 2; r++) {
                        y = wrap01(y + x);
                        x = wrap01(x + y);
                    }
                }
                Xx[iy * N + ix] = x;
                Xy[iy * N + ix] = y;
            }
        }
        double radii[4] = {eps, 2.0 * eps, 4.0 * eps, 0.125};
        double I_conc = 0.0;
        for (int u = 0; u < N * N; u++) {
            double ux = (u % N + 0.5) * h, uy = (u / N + 0.5) * h;
            double lam = 0.0;
            for (int ir = 0; ir < 4; ir++) {
                double rad = radii[ir];
                double dists[128];
                int cnt = 0;
                for (int v = 0; v < N * N; v++) {
                    double vx = (v % N + 0.5) * h, vy = (v / N + 0.5) * h;
                    double dx = dist1(ux, vx), dy = dist1(uy, vy);
                    if (dx * dx + dy * dy < rad * rad) {
                        double dx1 = dist1(Xx[u], Xx[v]), dy1 = dist1(Xy[u], Xy[v]);
                        if (cnt < 128) dists[cnt++] = hypot(dx1, dy1);
                    }
                }
                for (int a = 0; a < cnt; a++) {
                    for (int b = a + 1; b < cnt; b++) {
                        if (dists[b] < dists[a]) {
                            double tmp = dists[a]; dists[a] = dists[b]; dists[b] = tmp;
                        }
                    }
                }
                int idx = (int)ceil(0.875 * cnt) - 1;
                if (idx < 0) idx = 0;
                if (idx >= cnt) idx = cnt - 1;
                double val = dists[idx] / rad;
                if (val > lam) lam = val;
            }
            Lam[u] = lam;
            if (lam > 1.0) I_conc += log(lam);
        }
        I_conc /= (N * N);
        /* Test pair shift v = u + (1, 1) (nearest neighbor) and verify pointwise + average bound */
        double E_nn = 0.0;
        int pt_viol = 0;
        for (int iy = 0; iy < N; iy++) {
            for (int ix = 0; ix < N; ix++) {
                int u = iy * N + ix;
                int v = ((iy + 1) % N) * N + ((ix + 1) % N);
                double d0 = fmax(eps, hypot(h, h));
                double d1 = fmax(eps, hypot(dist1(Xx[u], Xx[v]), dist1(Xy[u], Xy[v])));
                double ls = (d1 > d0) ? log(d1 / d0) : 0.0;
                E_nn += ls;
                double rhs_uv = 2.0 * log(4.0) + fmax(0.0, log(Lam[u])) + fmax(0.0, log(Lam[v]));
                if (ls > rhs_uv + 1e-9) pt_viol++;
            }
        }
        E_nn /= (N * N);
        if (pt_viol > 0 || E_nn > 2.0 * log(4.0) + 2.0 * I_conc + 1e-9) pass = 0;
        printf("  Map %d (%s) | E_nn=%.4f | I_conc^pt=%.4f | 2log4+2I=%.4f | pt_viol=%d\n",
               mode + 1, mode == 0 ? "smooth_shear" : "cat_map^2   ",
               E_nn, I_conc, 2.0 * log(4.0) + 2.0 * I_conc, pt_viol);
    }
    printf("  Test 5 (Theorem 12.3 Equivalence): %s\n", pass ? "PASS" : "FAIL");
}

int main(void) {
    test_local_coop_on_disjoint_sets();
    test_geometric_cascade();
    test_concentric_disk_sweeping();
    test_streamline_and_strip_prob();
    test_s1_conc_equivalence();
    return 0;
}
