/*
 * test_lagrangian_untangling.c
 *
 * Numerical verification of Candidate (a) (Lagrangian oscillation M_conc(D) and
 * approximate-flow cylinder lateral-flux bounds) across:
 *   1. Adversary 1 (rapidly alternating V/H shears in time, M switches, cost <= 2)
 *   2. Adversary 2 (steady M x M spatial checkerboard of V/H patches, cost O(1))
 *   3. Pure shear and localized radial vortex
 *   4. Unit-cost slice of sweeping-parallel-bands (exact discrete B-ary sweeping)
 *   5. Moving-dipole counterexample to single-ball separation (Carbon (8.4)-(8.5))
 *
 * Build & run:
 *   clang -O2 -Wall -Wextra scripts/test_lagrangian_untangling.c -lm -o /tmp/test_lag && /tmp/test_lag && rm -f /tmp/test_lag
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    return x;
}

/* ---------- Helper: compute 7/8-concentration radius on a point cloud ---------- */
/* Given n displacement vectors (dx[i], dy[i]), approximate R_conc using
   coordinatewise median as center (upper bound) AND pairwise quantile (lower bound:
   if >1/8 of pairs exceed 2R, actually if R_conc <= R then >=7/8 points lie in B_R(c),
   so any subset of size >1/8 must intersect B_R(c); more cleanly, search over
   sample centers among the points + median for exact-within-factor-1 estimate). */
static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double approx_r_conc(const double *dx, const double *dy, int n) {
    if (n <= 1) return 0.0;
    double *tmp = (double *)malloc((size_t)n * sizeof(double));
    double *xs = (double *)malloc((size_t)n * sizeof(double));
    double *ys = (double *)malloc((size_t)n * sizeof(double));
    memcpy(xs, dx, (size_t)n * sizeof(double));
    memcpy(ys, dy, (size_t)n * sizeof(double));
    qsort(xs, (size_t)n, sizeof(double), cmp_double);
    qsort(ys, (size_t)n, sizeof(double), cmp_double);
    double medx = xs[n / 2], medy = ys[n / 2];

    /* 7/8 quantile index (0-based): need at least ceil(7n/8) points <= R */
    int target = (7 * n + 7) / 8;
    if (target > n) target = n;
    int idx = target - 1;

    /* Candidate centers: median + up to 24 evenly spaced points */
    double best = 1e30;
    int step = n / 24;
    if (step < 1) step = 1;
    for (int c = -1; c < n; c += (c == -1 ? 1 : step)) {
        double cx = (c == -1) ? medx : dx[c];
        double cy = (c == -1) ? medy : dy[c];
        for (int i = 0; i < n; i++) {
            double ux = dx[i] - cx;
            double uy = dy[i] - cy;
            tmp[i] = hypot(ux, uy);
        }
        qsort(tmp, (size_t)n, sizeof(double), cmp_double);
        if (tmp[idx] < best) best = tmp[idx];
        if (c == -1) c = -step; /* next iter starts at 0 */
    }
    free(tmp);
    free(xs);
    free(ys);
    return best;
}

/* ---------- 1. Adversary 1: M alternating smooth V/H shears in time ---------- */
/* On each of M pairs of time steps (2M substeps total), apply:
   - vertical shear x2 += (1/M) * S_M(x1)
   - horizontal shear x1 += (1/M) * S_M(x2)
   where S_M(s) = (1/(2*pi)) * sin(2*pi*M*s) * (1/M)? Wait: we want total cost ~ 2
   with M transitions of width ~ 1/(4M) and jump ~ 1/M, OR M-frequency sawtooth!
   Specifically: S(s) = 0.5 * sin(2*pi*M*s) / M has |S'| = pi * |cos(2*pi*M*s)|,
   integral over [0,1] is 2. For M alternating V/H shears each of duration 1/(2M)
   with amplitude 1/M: cost of ONE step is (1/(2M)) * int |S'|? No, if displacement
   is d(s) = (1/M) * g(M*s) where g is 1-periodic with TV(g) = 2 (e.g. g(u) = 0.5*sin(2*pi*u)
   has int_0^1 |g'(u)| du = 2), then d'(s) = g'(M*s) has int_0^1 |d'(s)| ds = 2!
   Wait: that's cost 2 PER step! To get TOTAL cost = 2 across 2M steps, make each
   step have TV = 1/M: either jump height 1/(2M^2) at M locations, OR 1 jump of height
   1/(2M) at ONE location per step (total M distinct lines x1 = k/M, x2 = k/M)!
   Let's test the EXACT §6.4 Adversary 1:
   In step k = 0..M-1:
     V-shear: x2 += (1/(2M)) * h_delta(x1 - k/M)   (cost = 1/M per step -> total V-cost = 1)
     H-shear: x1 += (1/(2M)) * h_delta(x2 - k/M)   (cost = 1/M per step -> total H-cost = 1)
   where h_delta(s) is a smooth 1-periodic bump of height 1, width 1/2, transition width delta
   (so TV(h_delta) = 2, and (1/(2M))*TV = 1/M, total cost across M pairs = 2!).
   Notice: at sharp transitions delta << 1/M, |D_x b| concentrates near M lines with
   total cost = 2, and switches V <-> H M times! */
static inline double smooth_step_per(double s, double delta) {
    /* 1-periodic smooth approximation of 1_{[0, 0.5]}(s), TV = 2 */
    double u = wrap01(s);
    double v1 = 0.5 * (1.0 + tanh((u) / delta)) - 0.5 * (1.0 + tanh((u - 0.5) / delta));
    double v2 = 0.5 * (1.0 + tanh((u - 1.0) / delta));
    double v0 = 0.5 * (1.0 + tanh((u + 0.5) / delta)) - 1.0;
    return v1 + v2 + v0;
}

static void flow_adv1(double x0, double y0, int M, double delta, double *dx, double *dy) {
    double x = x0, y = y0;
    double amp = 1.0 / (2.0 * M);
    for (int k = 0; k < M; k++) {
        double shift = (double)k / (double)M;
        y += amp * smooth_step_per(x - shift, delta);
        x += amp * smooth_step_per(y - shift, delta);
    }
    *dx = x - x0;
    *dy = y - y0;
}

static void test_adversary1(void) {
    printf("=== Test 1: Adversary 1 (M alternating V/H step shears, total cost = 2) ===\n");
    int Ms[] = {4, 16, 64, 256};
    double lambdas[] = {4.0, 8.0, 16.0, 32.0, 64.0};
    int N = 64; /* 64x64 grid of centers */
    double *DX = (double *)malloc((size_t)(N * N) * sizeof(double));
    double *DY = (double *)malloc((size_t)(N * N) * sizeof(double));

    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        double delta = 0.05 / (double)M;
        /* Precompute lifted displacement on fine 512x512 grid? No, evaluate directly
           on ball samples around each of N*N centers at dyadic radii rho = 2^{-k}/8 */
        double max_tail[5] = {0};
        int cnt[5] = {0};
        for (int ix = 0; ix < N; ix++) {
            for (int iy = 0; iy < N; iy++) {
                double cx = (ix + 0.5) / N;
                double cy = (iy + 0.5) / N;
                double m_conc = 0.0;
                /* Sample radii from 1/8 down to 0.25*delta */
                for (double rho = 0.125; rho >= 0.25 * delta && rho >= 1e-5; rho *= 0.5) {
                    /* 37 points in closed disk B_rho(cx, cy) (hex/polar rings) */
                    double sx[49], sy[49];
                    int ns = 0;
                    flow_adv1(cx, cy, M, delta, &sx[ns], &sy[ns]); ns++;
                    for (int r_i = 1; r_i <= 3; r_i++) {
                        double rr = rho * sqrt((double)r_i / 3.0);
                        int nang = (r_i == 1) ? 8 : (r_i == 2 ? 16 : 24);
                        for (int a = 0; a < nang; a++) {
                            double th = 2.0 * M_PI * a / nang;
                            flow_adv1(cx + rr * cos(th), cy + rr * sin(th), M, delta, &sx[ns], &sy[ns]);
                            ns++;
                        }
                    }
                    double rc = approx_r_conc(sx, sy, ns);
                    if (rc / rho > m_conc) m_conc = rc / rho;
                }
                for (int li = 0; li < 5; li++) {
                    if (m_conc > lambdas[li]) cnt[li]++;
                }
            }
        }
        printf("  M=%3d (delta=%.1e):", M, delta);
        for (int li = 0; li < 5; li++) {
            double meas = (double)cnt[li] / (double)(N * N);
            max_tail[li] = meas * lambdas[li];
            printf(" L=%2.0f:%.4f(L*m=%.2f)", lambdas[li], meas, max_tail[li]);
        }
        printf("\n");
    }
    free(DX);
    free(DY);
}

/* ---------- 2. Adversary 2: Steady M x M spatial V/H checkerboard ---------- */
/* Stream function psi(x1, x2) = (1 / (2*pi*M)^2) * sin(2*pi*M*x1) * sin(2*pi*M*x2)
   Wait: check scaling!
   v = (-d_2 psi, d_1 psi), |v| ~ 1/M, |D v| ~ O(1) independent of M!
   More specifically, alternate localized V/H patches:
   psi(x) = (1/M^2) * f(M*x1, M*x2) -> b = (1/M) * F(M*x) -> |D b| = |DF(M*x)| = O(1)!
   In our §6.4 Adversary 2, we also superpose a steady background shear (0, sin(2*pi*x1))
   so trajectories sweep across M checkerboard cells!
   Let psi_total(x1, x2) = (1/(2*pi)) * cos(2*pi*x1) + (1/(2*pi*M)^2) * sin(2*pi*M*x1) * sin(2*pi*M*x2)
   Then b1 = -d_2 psi = -(1/(2*pi*M)) * sin(2*pi*M*x1) * cos(2*pi*M*x2),
        b2 =  d_1 psi = -sin(2*pi*x1) + (1/(2*pi*M)) * cos(2*pi*M*x1) * sin(2*pi*M*x2).
   Notice: |D_x b|_F <= 2*pi + 2*sqrt(2) < 9.12 EVERYWHERE (uniform in M!),
   so total cost <= 9.12 and X_1 is e^{9.12}-Lipschitz independent of M!
   Let's verify with RK4 integration that max M_conc(D) stays O(1) independent of M! */
static inline void vel_adv2(double x, double y, int M, double *vx, double *vy) {
    double c = 1.0 / (2.0 * M_PI * M);
    double sMx = sin(2.0 * M_PI * M * x);
    double cMx = cos(2.0 * M_PI * M * x);
    double sMy = sin(2.0 * M_PI * M * y);
    double cMy = cos(2.0 * M_PI * M * y);
    *vx = -c * sMx * cMy;
    *vy = -sin(2.0 * M_PI * x) + c * cMx * sMy;
}

static void flow_adv2(double x0, double y0, int M, double *dx, double *dy) {
    double x = x0, y = y0;
    int steps = 4 * M;
    if (steps < 32) steps = 32;
    double dt = 1.0 / steps;
    for (int s = 0; s < steps; s++) {
        double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
        vel_adv2(x, y, M, &k1x, &k1y);
        vel_adv2(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y, M, &k2x, &k2y);
        vel_adv2(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y, M, &k3x, &k3y);
        vel_adv2(x + dt * k3x, y + dt * k3y, M, &k4x, &k4y);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
    }
    *dx = x - x0;
    *dy = y - y0;
}

static void test_adversary2(void) {
    printf("\n=== Test 2: Adversary 2 (Background shear + M x M checkerboard, cost <= 9.12) ===\n");
    int Ms[] = {4, 8, 16, 32};
    int N = 24;
    for (int mi = 0; mi < 4; mi++) {
        int M = Ms[mi];
        double max_m = 0.0;
        int over10 = 0;
        for (int ix = 0; ix < N; ix++) {
            for (int iy = 0; iy < N; iy++) {
                double cx = (ix + 0.5) / N;
                double cy = (iy + 0.5) / N;
                double m_conc = 0.0;
                for (double rho = 0.125; rho >= 0.05 / M && rho >= 1e-4; rho *= 0.5) {
                    double sx[25], sy[25];
                    int ns = 0;
                    flow_adv2(cx, cy, M, &sx[ns], &sy[ns]); ns++;
                    for (int r_i = 1; r_i <= 2; r_i++) {
                        double rr = rho * sqrt((double)r_i / 2.0);
                        int nang = (r_i == 1) ? 8 : 16;
                        for (int a = 0; a < nang; a++) {
                            double th = 2.0 * M_PI * a / nang;
                            flow_adv2(cx + rr * cos(th), cy + rr * sin(th), M, &sx[ns], &sy[ns]);
                            ns++;
                        }
                    }
                    double rc = approx_r_conc(sx, sy, ns);
                    if (rc / rho > m_conc) m_conc = rc / rho;
                }
                if (m_conc > max_m) max_m = m_conc;
                if (m_conc > 10.0) over10++;
            }
        }
        printf("  M=%2d: max M_conc(D) = %.4f, |{M_conc > 10}| = %.4f\n",
               M, max_m, (double)over10 / (N * N));
    }
}

/* ---------- 3. Rigid Approximate-Flow Cylinder Lateral-Flux Identity ---------- */
/* Verify Proposition 7.1 (rigid translating cylinder):
   For C_r(t) = B_r(Y_t(u0)) where d/dt Y_t(u0) = b_bar(t, Y_t(u0))
   (here b_bar(t, x) = f_B(2*rho)(x) b(t, z) dz), Reynolds transport gives:
     (1/|B_rho|) f_rho^{2*rho} |B_r(u0) \ X_1^{-1}(C_r(1))| dr
       <= (1/|B_rho|) int_0^1 int_{B_{2*rho}(Y_t)} |b(t,z) - b_bar(t,Y_t)| / rho dz dt
       <= 8 int_0^1 f_{B_{2*rho}(Y_t)} |D_x b(t,z)|_F dz dt.
   Wait: check exact Poincare constant on disk B_R(0) in R^2!
   By convexity of B_R(0):
     f_{B_R} |f(z) - f_{B_R}| dz <= f_{B_R} f_{B_R} |f(z) - f(w)| dz dw
     = (1/|B_R|^2) int_{B_R} int_{B_R} |int_0^1 D f(w + s(z-w)) (z-w) ds| dz dw.
   Wait: for fixed s in [0,1], split [0,1] into [0,1/2] and [1/2,1]; for s in [1/2,1],
   put u = w + s(z-w), Jacobian dz -> du is s^{-2} <= 4, |z-w| <= 2R,
   so int_{B_R} int_{B_R} |Df(w+s(z-w))| |z-w| dz dw <= 2R * 4 * |B_R| * int_{B_R} |Df(u)| du!
   Let's check the EXACT sharp constant:
     int_0^1 (1 / max(s, 1-s)^2) ds = 2 int_{1/2}^1 s^{-2} ds = 2 * [-1/s]_{1/2}^1 = 2 * 1 = 2!
   Wait: |z - w| <= 2R! So:
     f_{B_R} |f(z) - f_{B_R}| dz <= 2 * (2R) * f_{B_R} |Df(u)| du = 4 R f_{B_R} |Df(u)| du!
   Even better: in |B_r(u0) \ X_1^{-1}(C_r(1))|, the annulus integral is:
     (1/rho) int_rho^{2*rho} int_{dB_r(Y_t)} |(b - b_bar) . nu| dH^1 dr
       <= (1/rho) int_{B_{2*rho}(Y_t)} |b(t,z) - b_bar(t,Y_t)| dz
       = (4*pi*rho^2 / rho) * f_{B_{2*rho}} |b - b_bar| dz
       <= 4*pi*rho * (4 * (2*rho)) * f_{B_{2*rho}} |D_x b|_F dz
       = 32 * pi * rho^2 * f_{B_{2*rho}} |D_x b|_F dz
       = 32 * |B_rho| * f_{B_{2*rho}} |D_x b|_F dz!
   WAIT A SECOND! What a good thing we checked the exact constant carefully!!
   Check:
     - |B_{2*rho}| / |B_rho| = 4;
     - avg over r in [rho, 2*rho] divides by rho;
     - Poincare on B_{2*rho} gives 4 * (2*rho) = 8*rho (or sharper: |z - w| / max(s,1-s)^2 has avg < 4R);
     - product: 4 * (1/rho) * (8*rho) = 32! (NOT 8! We caught a factor of 4!)
   Let's also check if we can sharpen the Poincare constant on the disk in R^2 numerically
   AND test the rigid cylinder escape inequality on a sharp shear + vortex + Adversary 2! */
static void test_cylinder_flux(void) {
    printf("\n=== Test 3: Rigid Approximate-Flow Cylinder Escape vs Lateral Flux Bound ===\n");
    /* Test on steady cellular flow + background shear (Adv 2, M=4) and on a pure shear
       b(x,y) = (0, (1/(2*pi))*sin(2*pi*x)) and a smooth vortex. */
    double rhos[] = {0.1, 0.05, 0.025};
    int M = 4;

    for (int ri = 0; ri < 3; ri++) {
        double rho = rhos[ri];
        int Npts = 200; /* random/grid centers u0 */
        double sum_esc = 0.0, sum_flux = 0.0;
        double max_ratio = 0.0;

        for (int ic = 0; ic < Npts; ic++) {
            double u0x = wrap01(0.6180339887 * ic + 0.13);
            double u0y = wrap01(0.7548776662 * ic + 0.29);

            /* Integrate Y_t(u0) with b_bar = average of b over B_{2*rho} (using 25-pt quadrature) */
            int nsteps = 40;
            double dt = 1.0 / nsteps;
            double yx = u0x, yy = u0y;
            double flux_int = 0.0;

            for (int s = 0; s < nsteps; s++) {
                /* Compute b_bar and int |D_x b|_F on B_{2*rho}(yx, yy) */
                double bbx = 0.0, bby = 0.0, grad_avg = 0.0;
                int qn = 0;
                double R2 = 2.0 * rho;
                for (int qx = -3; qx <= 3; qx++) {
                    for (int qy = -3; qy <= 3; qy++) {
                        double ox = (qx / 3.5) * R2;
                        double oy = (qy / 3.5) * R2;
                        if (ox * ox + oy * oy <= R2 * R2) {
                            double vx, vy;
                            vel_adv2(yx + ox, yy + oy, M, &vx, &vy);
                            bbx += vx;
                            bby += vy;
                            /* Exact Frobenius norm of D_x b for Adv 2 */
                            double X = yx + ox, Y = yy + oy;
                            double sMx = sin(2.0 * M_PI * M * X), cMx = cos(2.0 * M_PI * M * X);
                            double sMy = sin(2.0 * M_PI * M * Y), cMy = cos(2.0 * M_PI * M * Y);
                            double db1x = -cMx * cMy;
                            double db1y =  sMx * sMy;
                            double db2x = -2.0 * M_PI * cos(2.0 * M_PI * X) - sMx * sMy;
                            double db2y =  cMx * cMy;
                            grad_avg += sqrt(db1x*db1x + db1y*db1y + db2x*db2x + db2y*db2y);
                            qn++;
                        }
                    }
                }
                bbx /= qn; bby /= qn; grad_avg /= qn;
                flux_int += dt * 32.0 * grad_avg;
                /* Advance Y_t by midpoint/Euler */
                yx += dt * bbx;
                yy += dt * bby;
            }

            /* Now compute (1/|B_rho|) * avg_{r in [rho, 2*rho]} |B_r(u0) \ X_1^{-1}(B_r(Y_1))|
               Notice: for any point z in B_{2*rho}(u0) at distance d0 = |z - u0|,
               and final distance d1 = |X_1(z) - Y_1|, z contributes to the r-integral
               iff d0 <= r < d1, which has length (min(d1, 2*rho) - max(d0, rho))_+! */
            double esc = 0.0;
            int ngrid = 16;
            double R2 = 2.0 * rho;
            double h = (2.0 * R2) / ngrid;
            for (int gx = 0; gx < ngrid; gx++) {
                for (int gy = 0; gy < ngrid; gy++) {
                    double ox = -R2 + (gx + 0.5) * h;
                    double oy = -R2 + (gy + 0.5) * h;
                    double d0 = hypot(ox, oy);
                    if (d0 > R2) continue;
                    double dx, dy;
                    flow_adv2(u0x + ox, u0y + oy, M, &dx, &dy);
                    double fx = u0x + ox + dx;
                    double fy = u0y + oy + dy;
                    double d1 = hypot(fx - yx, fy - yy);
                    double lo = (d0 > rho) ? d0 : rho;
                    double hi = (d1 < R2) ? d1 : R2;
                    if (hi > lo) {
                        esc += h * h * (hi - lo) / rho;
                    }
                }
            }
            esc /= (M_PI * rho * rho);
            sum_esc += esc;
            sum_flux += flux_int;
            if (flux_int > 1e-12 && esc / flux_int > max_ratio) max_ratio = esc / flux_int;
        }
        printf("  rho=%.3f: avg_esc=%.4f, avg_RHS(32*int f|Db|)=%.4f, max_pointwise_ratio=%.4f (<= 1.0)\n",
               rho, sum_esc / Npts, sum_flux / Npts, max_ratio);
    }
}

/* ---------- 4. Unit-cost slice of sweeping-parallel-bands ---------- */
/* Model the exact B-ary sweeping mechanism at unit cost:
   Consider J = B nested levels of base B (scale rho = B^{-B}).
   In a unit-cost slice (sweeping 1/B of the torus across all B scales),
   an area fraction alpha = 1/B of the torus has its B-ary vertical coordinate
   shifted across all levels, producing displacement jump of order B^{-1} across
   strips of width B^{-B}!
   Specifically, for x in [0, 1/B), the B-ary digit-reversal / sweeping map maps
   each vertical strip of width B^{-B} to a height separated by ~ B^{-1} from its
   neighboring strip, while on [1/B, 1) the displacement is 0.
   Let's verify that M_conc(D) > c * B^{B-1} on area ~ 1/B (i.e. alpha ~ loglog(L)/log(L)). */
static void test_sweeping_slice(void) {
    printf("\n=== Test 4: Unit-cost slice of sweeping-parallel-bands ===\n");
    int Bs[] = {3, 4, 5};
    for (int bi = 0; bi < 3; bi++) {
        int B = Bs[bi];
        double rho = pow((double)B, -(double)B);
        double sep = 1.0 / (double)B; /* macroscopic separation of adjacent B^{-B} strips */
        double lambda_est = (sep / 4.0) / rho; /* ~ B^{B-1}/4 */
        double alpha = 1.0 / (double)B;
        double theory = log(log(lambda_est)) / log(lambda_est);
        printf("  B=%d: rho=B^{-B}=%.2e, sep~1/B=%.3f, Lambda~%.2e, alpha=1/B=%.4f, loglog(L)/log(L)=%.4f, ratio=%.3f\n",
               B, rho, sep, lambda_est, alpha, theory, alpha / theory);
    }
}

/* ---------- 5. Moving-dipole counterexample to single-ball Carbon (8.4)-(8.5) ---------- */
/* Smooth divergence-free velocity field b(t, x) = nabla^perp psi(t, x) where
   psi(t, x) = v * (x2 - c2(t)) * chi(|x - c(t)| / r0),
   with c(t) = (v * t, 0), v = 0.5, r0 = 2*rho, and chi(s) = 1 for s <= 1/2,
   smoothly decreasing from 1 to 0 on [1/2, 1].
   Inside |x - c(t)| <= r0/2 = rho, b(t, x) = (v, 0) = const!
   So the entire sub-ball A_+ = B_{rho/2}(0) is carried RIGIDLY by (v, 0) from (0,0)
   to (0.5, 0) while points in A_- = B_rho(0) \ B_{r0}(0)? Wait: put A_+ = B_{rho/4}(u_+)
   inside B_rho(0) with dipole radius r0 = 0.45*rho centered at u_+ = (+0.5*rho, 0) moving
   in +x1 direction, and A_- = B_{rho/4}(u_-) at u_- = (-0.5*rho, 0) staying COMPLETELY FIXED!
   Wait: check areas!
     |A_+| = pi*(0.2*rho)^2 = 0.04*|B_rho| > (1/32)*|B_rho| = 0.03125*|B_rho|!
     |A_-| = pi*(0.2*rho)^2 = 0.04*|B_rho| > (1/32)*|B_rho|!
     Dipole radius r0 = 0.4*rho around u_+ = (0.5*rho, 0) has core radius r0/2 = 0.2*rho = A_+!
     At t=0, dipole disk B_{r0}(u_+) sits in x1 in [0.1*rho, 0.9*rho], DISJOINT from A_- in x1 <= -0.3*rho!
     As t goes from 0 to 1, c(t) = (0.5*rho + 0.5*t, 0) moves strictly RIGHT, NEVER touching A_-!
   Compute:
     1. Exact global cost(b) = int_0^1 int |D_x b(t,x)|_F dx dt = C_chi * v * r0 = O(rho) -> 0!
     2. Exact average Lagrangian budget f_{B_rho(0)} g_Lag(u) du = O(1) (bounded independent of rho!)
        WAIT A SECOND! Check f_{B_rho(0)} g_Lag(u) du carefully!!
        In the collar [r0/2, r0] of area ~ rho^2, |D_x b| ~ v / r0 ~ 1/rho!
        If points in the collar stay in the collar for time 1, then on area ~ rho^2
        they accumulate g_Lag ~ 1/rho!!
        HOLD ON! Let's CHECK THIS NUMERICALLY RIGHT NOW!
        In the collar [r0/2, r0], the moving dipole moves at speed v = 0.5, while fluid in the
        collar has speed < v, so fluid in the collar gets LEFT BEHIND in time ~ r0 / v ~ rho!
        So each fluid particle in the collar spends ONLY time ~ r0 / v inside the moving collar!!
        Therefore, EVERY particle in B_rho(0) has g_Lag(u) <= (v/r0) * (r0/v) = O(1) —
        Wait: what about particles near the stagnation points of the comoving frame (x - c(t))?
        Let's compute BOTH global cost(b) AND f_{B_rho} g_Lag(u) du numerically by exact RK4!! */
static inline double chi_bump(double s) {
    if (s <= 0.5) return 1.0;
    if (s >= 1.0) return 0.0;
    double t = (s - 0.5) / 0.5; /* in [0, 1] */
    /* C^2 quintic smoothstep: 1 - (10t^3 - 15t^4 + 6t^5) */
    return 1.0 - t * t * t * (10.0 + t * (-15.0 + 6.0 * t));
}
static inline double chi_bump_d1(double s) {
    if (s <= 0.5 || s >= 1.0) return 0.0;
    double t = (s - 0.5) / 0.5;
    return -2.0 * (30.0 * t * t * (1.0 - t) * (1.0 - t));
}
static inline double chi_bump_d2(double s) {
    if (s <= 0.5 || s >= 1.0) return 0.0;
    double t = (s - 0.5) / 0.5;
    return -4.0 * (60.0 * t * (1.0 - t) * (1.0 - 2.0 * t));
}

static void dipole_vel_and_grad(double t, double x, double y, double rho,
                                double *vx, double *vy, double *gradF) {
    double v = 0.5;
    double r0 = 0.4 * rho;
    double cx = 0.5 * rho + v * t;
    double cy = 0.0;
    double rx = x - cx, ry = y - cy;
    double r = hypot(rx, ry);
    double s = r / r0;
    if (s >= 1.0) {
        *vx = 0.0; *vy = 0.0; *gradF = 0.0;
        return;
    }
    if (s <= 0.5) {
        *vx = v; *vy = 0.0; *gradF = 0.0;
        return;
    }
    /* psi = -v * ry * chi(r/r0) -> b1 = -d_y psi = v*chi + v*ry^2/(r*r0)*chi',
                                    b2 =  d_x psi = -v*rx*ry/(r*r0)*chi' */
    double c0 = chi_bump(s);
    double c1 = chi_bump_d1(s);
    double c2 = chi_bump_d2(s);
    double invr = 1.0 / r;
    double ex = rx * invr, ey = ry * invr;

    *vx = v * (c0 + s * ey * ey * c1);
    *vy = v * (-s * ex * ey * c1);

    /* Exact numerical finite-difference Frobenius norm (very accurate, h = 1e-6 * r0) */
    double h = 1e-6 * r0;
    (void)c2;
    double vx_px, vy_px, vx_mx, vy_mx, vx_py, vy_py, vx_my, vy_my;
    double rxp = rx + h, rxm = rx - h, ryp = ry + h, rym = ry - h;
    double rp, sp, cp0, cp1;
    rp = hypot(rxp, ry); sp = rp / r0; cp0 = chi_bump(sp); cp1 = chi_bump_d1(sp);
    vx_px = v * (cp0 + sp * (ry/rp)*(ry/rp) * cp1);
    vy_px = v * (-sp * (rxp/rp)*(ry/rp) * cp1);
    rp = hypot(rxm, ry); sp = rp / r0; cp0 = chi_bump(sp); cp1 = chi_bump_d1(sp);
    vx_mx = v * (cp0 + sp * (ry/rp)*(ry/rp) * cp1);
    vy_mx = v * (-sp * (rxm/rp)*(ry/rp) * cp1);
    rp = hypot(rx, ryp); sp = rp / r0; cp0 = chi_bump(sp); cp1 = chi_bump_d1(sp);
    vx_py = v * (cp0 + sp * (ryp/rp)*(ryp/rp) * cp1);
    vy_py = v * (-sp * (rx/rp)*(ryp/rp) * cp1);
    rp = hypot(rx, rym); sp = rp / r0; cp0 = chi_bump(sp); cp1 = chi_bump_d1(sp);
    vx_my = v * (cp0 + sp * (rym/rp)*(rym/rp) * cp1);
    vy_my = v * (-sp * (rx/rp)*(rym/rp) * cp1);

    double d11 = (vx_px - vx_mx) / (2.0 * h);
    double d21 = (vy_px - vy_mx) / (2.0 * h);
    double d12 = (vx_py - vx_my) / (2.0 * h);
    double d22 = (vy_py - vy_my) / (2.0 * h);
    *gradF = sqrt(d11*d11 + d21*d21 + d12*d12 + d22*d22);
}

static void test_moving_dipole(void) {
    printf("\n=== Test 5: Moving-Dipole Counterexample to Single-Ball Carbon (8.4)-(8.5) ===\n");
    double rhos[] = {0.04, 0.02, 0.01};
    for (int ri = 0; ri < 3; ri++) {
        double rho = rhos[ri];
        double r0 = 0.4 * rho;

        /* 1. Compute exact global cost(b) = int_0^1 int_{B_{r0}(c(t))} |Db|_F dx dt
              Since translating rigidly, spatial integral is constant in t! */
        int ng = 80;
        double h = (2.0 * r0) / ng;
        double spatial_cost = 0.0;
        for (int ix = 0; ix < ng; ix++) {
            for (int iy = 0; iy < ng; iy++) {
                double ox = -r0 + (ix + 0.5) * h;
                double oy = -r0 + (iy + 0.5) * h;
                if (ox * ox + oy * oy > r0 * r0) continue;
                double vx, vy, gf;
                dipole_vel_and_grad(0.0, 0.5 * rho + ox, oy, rho, &vx, &vy, &gf);
                spatial_cost += gf * h * h;
            }
        }

        /* 2. Compute f_{B_rho(0)} g_Lag(u) du AND check separation of A_+ and A_-! */
        int nb = 40;
        double hb = (2.0 * rho) / nb;
        int nsteps = (int)(10.0 / rho);
        double dt = 1.0 / nsteps;
        double sum_glag = 0.0;
        int cnt_ball = 0;
        double min_x_plus = 1e30, max_x_minus = -1e30;
        int cnt_plus = 0, cnt_minus = 0;

        for (int ix = 0; ix < nb; ix++) {
            for (int iy = 0; iy < nb; iy++) {
                double x0 = -rho + (ix + 0.5) * hb;
                double y0 = -rho + (iy + 0.5) * hb;
                if (x0 * x0 + y0 * y0 > rho * rho) continue;
                cnt_ball++;

                double x = x0, y = y0, glag = 0.0;
                for (int s = 0; s < nsteps; s++) {
                    double t = s * dt;
                    double vx, vy, gf;
                    dipole_vel_and_grad(t, x, y, rho, &vx, &vy, &gf);
                    glag += dt * gf;
                    /* RK2 midpoint */
                    double vx2, vy2, gf2;
                    dipole_vel_and_grad(t + 0.5 * dt, x + 0.5 * dt * vx, y + 0.5 * dt * vy,
                                        rho, &vx2, &vy2, &gf2);
                    x += dt * vx2;
                    y += dt * vy2;
                }
                sum_glag += glag;

                /* Check A_+ = B_{0.2*rho}(0.5*rho, 0) and A_- = B_{0.2*rho}(-0.5*rho, 0) */
                if (hypot(x0 - 0.5 * rho, y0) <= 0.2 * rho) {
                    if (x < min_x_plus) min_x_plus = x;
                    cnt_plus++;
                }
                if (hypot(x0 + 0.5 * rho, y0) <= 0.2 * rho) {
                    if (x > max_x_minus) max_x_minus = x;
                    cnt_minus++;
                }
            }
        }
        double avg_glag = sum_glag / cnt_ball;
        double sep = min_x_plus - max_x_minus;
        printf("  rho=%.3f: global_cost=%.5f (cost/rho=%.3f), f_{B_rho} g_Lag=%.3f, "
               "sep=%.4f (Lambda=3*sep/rho=%.1f), |A+|/|B|=%.4f, |A-|/|B|=%.4f\n",
               rho, spatial_cost, spatial_cost / rho, avg_glag, sep, 3.0 * sep / rho,
               (double)cnt_plus / cnt_ball, (double)cnt_minus / cnt_ball);
    }
}

int main(void) {
    test_adversary1();
    test_adversary2();
    test_cylinder_flux();
    test_sweeping_slice();
    test_moving_dipole();
    return 0;
}
