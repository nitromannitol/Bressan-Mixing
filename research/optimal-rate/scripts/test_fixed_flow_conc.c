/*
 * test_fixed_flow_conc.c
 *
 * Numerical tests for Proposition 7.5 and Carbon §9.4 fixed-flow concentration integral:
 *   J_conc(b, L) = int_{T^2} min(L, log(1 + 12*max(1, M_conc(D)(u)))) du
 * vs single-shift integral:
 *   I_shift(b, L) = sup_{0<|h|<=1/16} int_{T^2} min(L, log^+(|X_1(u+h) - X_1(u)| / |h|)) du
 *
 * Tested on:
 *   1. Adversary 1 (M alternating V/H smooth shears, cost = 2)
 *   2. Adversary 2 (steady background shear + M x M spatial checkerboard)
 *   3. Pure smooth shear (varying sharpness delta)
 *   4. Steady radial vortex (varying cost c)
 *   5. Multiscale spatial superposition of rescaled single-column sweeping-bands maps
 *
 * Build & run:
 *   clang -O2 -Wall -Wextra scripts/test_fixed_flow_conc.c -lm -o /tmp/test_ffc && /tmp/test_ffc && rm -f /tmp/test_ffc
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

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double approx_r_conc(const double *dx, const double *dy, int n) {
    double tmp[64], xs[64], ys[64];
    memcpy(xs, dx, (size_t)n * sizeof(double));
    memcpy(ys, dy, (size_t)n * sizeof(double));
    qsort(xs, (size_t)n, sizeof(double), cmp_double);
    qsort(ys, (size_t)n, sizeof(double), cmp_double);
    double medx = xs[n / 2], medy = ys[n / 2];
    int target = (7 * n + 7) / 8;
    if (target > n) target = n;
    int idx = target - 1;
    double best = 1e30;
    for (int c = -1; c < n; c += (c == -1 ? 1 : 3)) {
        double cx = (c == -1) ? medx : dx[c];
        double cy = (c == -1) ? medy : dy[c];
        for (int i = 0; i < n; i++) tmp[i] = hypot(dx[i] - cx, dy[i] - cy);
        qsort(tmp, (size_t)n, sizeof(double), cmp_double);
        if (tmp[idx] < best) best = tmp[idx];
        if (c == -1) c = -3;
    }
    return best;
}

typedef void (*disp_fn)(double x0, double y0, void *ctx, double *dx, double *dy);

/* Compute J_conc(b, L) and I_shift(b, L) on an N x N grid */
static void eval_conc_and_shift(disp_fn fn, void *ctx, int N, double min_rho,
                                double L, double *J_conc, double *I_shift) {
    double sum_J = 0.0;
    for (int ix = 0; ix < N; ix++) {
        for (int iy = 0; iy < N; iy++) {
            double cx = (ix + 0.5) / N;
            double cy = (iy + 0.5) / N;
            double m_conc = 0.0;
            for (double rho = 0.125; rho >= min_rho; rho *= 0.5) {
                double sx[25], sy[25];
                int ns = 0;
                fn(cx, cy, ctx, &sx[ns], &sy[ns]); ns++;
                for (int ri = 1; ri <= 2; ri++) {
                    double rr = rho * sqrt((double)ri / 2.0);
                    int nang = (ri == 1) ? 8 : 16;
                    for (int a = 0; a < nang; a++) {
                        double th = 2.0 * M_PI * a / nang;
                        fn(cx + rr * cos(th), cy + rr * sin(th), ctx, &sx[ns], &sy[ns]);
                        ns++;
                    }
                }
                double rc = approx_r_conc(sx, sy, ns);
                if (rc / rho > m_conc) m_conc = rc / rho;
            }
            double val = log(1.0 + 12.0 * (m_conc > 1.0 ? m_conc : 1.0));
            if (val > L) val = L;
            sum_J += val;
        }
    }
    *J_conc = sum_J / (double)(N * N);

    /* Compute sup over dyadic horizontal & vertical shifts h in [min_rho, 1/16] */
    double max_I = 0.0;
    for (double h = 0.0625; h >= min_rho; h *= 0.5) {
        for (int dir = 0; dir < 2; dir++) {
            double hx = (dir == 0) ? h : 0.0;
            double hy = (dir == 1) ? h : 0.0;
            double sum_I = 0.0;
            for (int ix = 0; ix < N; ix++) {
                for (int iy = 0; iy < N; iy++) {
                    double cx = (ix + 0.5) / N;
                    double cy = (iy + 0.5) / N;
                    double d1x, d1y, d2x, d2y;
                    fn(cx, cy, ctx, &d1x, &d1y);
                    fn(cx + hx, cy + hy, ctx, &d2x, &d2y);
                    double ratio = hypot(hx + d2x - d1x, hy + d2y - d1y) / h;
                    double v = (ratio > 1.0) ? log(ratio) : 0.0;
                    if (v > L) v = L;
                    sum_I += v;
                }
            }
            sum_I /= (double)(N * N);
            if (sum_I > max_I) max_I = sum_I;
        }
    }
    *I_shift = max_I;
}

/* 1. Adversary 1 */
struct adv1_ctx { int M; double delta; };
static inline double smooth_step_per(double s, double delta) {
    double u = wrap01(s);
    double v1 = 0.5 * (1.0 + tanh(u / delta)) - 0.5 * (1.0 + tanh((u - 0.5) / delta));
    double v2 = 0.5 * (1.0 + tanh((u - 1.0) / delta));
    double v0 = 0.5 * (1.0 + tanh((u + 0.5) / delta)) - 1.0;
    return v1 + v2 + v0;
}
static void disp_adv1(double x0, double y0, void *ctx, double *dx, double *dy) {
    struct adv1_ctx *c = (struct adv1_ctx *)ctx;
    double x = x0, y = y0;
    double amp = 1.0 / (2.0 * c->M);
    for (int k = 0; k < c->M; k++) {
        double shift = (double)k / (double)c->M;
        y += amp * smooth_step_per(x - shift, c->delta);
        x += amp * smooth_step_per(y - shift, c->delta);
    }
    *dx = x - x0;
    *dy = y - y0;
}

/* 2. Adversary 2 */
struct adv2_ctx { int M; double scale; };
static inline void vel_adv2(double x, double y, int M, double sc, double *vx, double *vy) {
    double c = sc / (2.0 * M_PI * M);
    double sMx = sin(2.0 * M_PI * M * x), cMx = cos(2.0 * M_PI * M * x);
    double sMy = sin(2.0 * M_PI * M * y), cMy = cos(2.0 * M_PI * M * y);
    *vx = -c * sMx * cMy;
    *vy = -sc * sin(2.0 * M_PI * x) + c * cMx * sMy;
}
static void disp_adv2(double x0, double y0, void *ctx, double *dx, double *dy) {
    struct adv2_ctx *c = (struct adv2_ctx *)ctx;
    double x = x0, y = y0;
    int steps = 4 * c->M;
    if (steps < 24) steps = 24;
    double dt = 1.0 / steps;
    for (int s = 0; s < steps; s++) {
        double k1x, k1y, k2x, k2y;
        vel_adv2(x, y, c->M, c->scale, &k1x, &k1y);
        vel_adv2(x + 0.5*dt*k1x, y + 0.5*dt*k1y, c->M, c->scale, &k2x, &k2y);
        x += dt * k2x;
        y += dt * k2y;
    }
    *dx = x - x0;
    *dy = y - y0;
}

/* 3. Pure sharp shear (unit cost: jump = 0.5, TV = 1) */
struct shear_ctx { double delta; };
static void disp_shear(double x0, double y0, void *ctx, double *dx, double *dy) {
    struct shear_ctx *c = (struct shear_ctx *)ctx;
    (void)y0;
    *dx = 0.0;
    *dy = 0.5 * smooth_step_per(x0, c->delta);
}

/* 4. Multiscale spatial superposition of rescaled single-column sweeping-bands */
/* Theoretical exact evaluation for disjoint squares Q_k of side lam_k (sum lam_k^2 = 1)
   containing rescaled single-column sweeping bands of base B_k = 4*2^k:
   on Q_k, cost = lam_k^2 * C_*, area of exceedance = lam_k^2 / B_k,
   log M_conc ~ B_k * log(B_k). Check sum lam_k^2 * (1/B_k) * min(L, B_k*log(B_k)) vs log L! */
static void test_multiscale_sweeping(void) {
    printf("\n=== Test 4: Multiscale Spatial Superposition of Single-Column Sweeping Bands ===\n");
    double Ls[] = {20.0, 100.0, 500.0, 5000.0};
    for (int li = 0; li < 4; li++) {
        double L = Ls[li];
        /* Uniformly spread unit cost across all dyadic B_k = 4*2^k with B_k*log(B_k) <= 4*L */
        int K = 0;
        double Bs[64];
        for (int k = 1; k < 60; k++) {
            double B = 4.0 * pow(2.0, k);
            Bs[K++] = B;
            if (B * log(B) >= 4.0 * L) break;
        }
        /* Strategy A: equal weight lam_k^2 = 1/K; Strategy B: harmonic weight lam_k^2 ~ 1/(k*H_K) */
        double J_eq = 0.0, J_harm = 0.0, Hk = 0.0;
        for (int i = 0; i < K; i++) Hk += 1.0 / (double)(i + 1);
        for (int i = 0; i < K; i++) {
            double B = Bs[i];
            double logM = B * log(B);
            if (logM > L) logM = L;
            double contrib = (1.0 / B) * logM;
            J_eq += (1.0 / K) * contrib;
            J_harm += (1.0 / ((i + 1) * Hk)) * contrib;
        }
        double logL = log(L);
        printf("  L=%6.1f (K=%2d scales): J_eq=%.4f (J_eq/logL=%.3f), J_harm=%.4f (J_harm/logL=%.3f)\n",
               L, K, J_eq, J_eq / logL, J_harm, J_harm / logL);
    }
}

int main(void) {
    double L = 20.0;
    printf("=== Test 1: Adversary 1 (M alternating V/H shears, cost=2, L=%.0f) ===\n", L);
    int Ms1[] = {4, 16, 64};
    for (int i = 0; i < 3; i++) {
        struct adv1_ctx ctx = { Ms1[i], 0.05 / Ms1[i] };
        double J, I;
        eval_conc_and_shift(disp_adv1, &ctx, 32, 0.25 * ctx.delta, L, &J, &I);
        printf("  M=%2d: J_conc=%.4f, I_shift=%.4f, I_shift/(2*J_conc)=%.4f (<= 1.0)\n",
               Ms1[i], J, I, I / (2.0 * J));
    }

    printf("\n=== Test 2: Adversary 2 (steady M x M checkerboard, unit-cost scale=0.24, L=%.0f) ===\n", L);
    int Ms2[] = {4, 8, 16};
    for (int i = 0; i < 3; i++) {
        struct adv2_ctx ctx = { Ms2[i], 0.24 };
        double J, I;
        eval_conc_and_shift(disp_adv2, &ctx, 24, 0.05 / Ms2[i], L, &J, &I);
        printf("  M=%2d: J_conc=%.4f, I_shift=%.4f, I_shift/(2*J_conc)=%.4f (<= 1.0)\n",
               Ms2[i], J, I, I / (2.0 * J));
    }

    printf("\n=== Test 3: Pure smooth shear (unit cost, varying width delta, L=%.0f) ===\n", L);
    double deltas[] = {0.02, 0.005, 0.001};
    for (int i = 0; i < 3; i++) {
        struct shear_ctx ctx = { deltas[i] };
        double J, I;
        eval_conc_and_shift(disp_shear, &ctx, 48, 0.5 * deltas[i], L, &J, &I);
        printf("  delta=%.4f: J_conc=%.4f, I_shift=%.4f, I_shift/(2*J_conc)=%.4f (<= 1.0)\n",
               deltas[i], J, I, I / (2.0 * J));
    }

    test_multiscale_sweeping();
    return 0;
}
