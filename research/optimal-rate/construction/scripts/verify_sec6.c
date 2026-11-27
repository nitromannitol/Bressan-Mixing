#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * verify_sec6.c
 * Numerical & exact-grid verification for Section 6:
 *  Test 1: Exact discrete grid verification of unbalanced cat map T_k^r
 *          (bijection check, mixing defect, cost vs log(1/eps) & Theorem 6.1 bound)
 *  Test 2: Anisotropic Cooperman slice bound on rectangular torus T^2_lambda
 *          (exact 2D periodic EDT in rescaled metric g_lambda = lambda^2 dx^2 + lambda^-2 dy^2)
 *  Test 3: Algebraic constant verification for Theorems 6.1, 6.2, 6.3 across 50,000 random configs
 *  Test 4: Adversarial stress test of Conjecture M' & Theorem 6.3 on pure S_V + S_H
 *          (crosses, diagonal strips, unbalanced cat maps, local cat maps, blinking sine shears)
 */

static uint64_t rng_state = 0x123456789abcdef0ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

/* ---------- 1D Felzenszwalb-Huttenlocher exact periodic squared EDT (weighted by scale^2) ---------- */
static void edt1d_periodic(const double *f, double *out, int n, double step) {
    int m = 3 * n;
    double *g = (double *)malloc((size_t)m * sizeof(double));
    int *v = (int *)malloc((size_t)m * sizeof(int));
    double *z = (double *)malloc((size_t)(m + 1) * sizeof(double));
    double s2 = step * step;
    for (int i = 0; i < m; i++) g[i] = f[i % n];
    int k = 0;
    v[0] = 0;
    z[0] = -1e30;
    z[1] = 1e30;
    for (int q = 1; q < m; q++) {
        double s;
        while (1) {
            int r = v[k];
            s = ((g[q] + s2 * (double)q * q) - (g[r] + s2 * (double)r * r)) / (2.0 * s2 * (double)(q - r));
            if (s <= z[k]) {
                k--;
                if (k < 0) { k = 0; break; }
            } else {
                break;
            }
        }
        k++;
        v[k] = q;
        z[k] = s;
        z[k + 1] = 1e30;
    }
    int idx = 0;
    for (int q = n; q < 2 * n; q++) {
        while (z[idx + 1] < (double)q) idx++;
        double dq = (double)(q - v[idx]) * step;
        out[q - n] = dq * dq + g[v[idx]];
    }
    free(g); free(v); free(z);
}

/* Exact periodic 2D EDT on T^2_lambda = (R/lambda Z) x (R/(1/lambda) Z) */
static void edt2d_periodic_aniso(const unsigned char *inside, double *dist_out,
                                 int *px_out, int *py_out, int N, double lam) {
    double dx = lam / N;
    double dy = (1.0 / lam) / N;
    double *tmp = (double *)malloc((size_t)N * N * sizeof(double));
    double *col_in = (double *)malloc((size_t)N * sizeof(double));
    double *col_out = (double *)malloc((size_t)N * sizeof(double));
    const double INF = 1e18;

    /* Pass 1: along y (column-wise) */
    for (int ix = 0; ix < N; ix++) {
        for (int iy = 0; iy < N; iy++) {
            col_in[iy] = inside[iy * N + ix] ? INF : 0.0;
        }
        edt1d_periodic(col_in, col_out, N, dy);
        for (int iy = 0; iy < N; iy++) tmp[iy * N + ix] = col_out[iy];
    }
    /* Pass 2: along x (row-wise) */
    for (int iy = 0; iy < N; iy++) {
        edt1d_periodic(&tmp[iy * N], col_out, N, dx);
        for (int ix = 0; ix < N; ix++) dist_out[iy * N + ix] = sqrt(col_out[ix]);
    }
    /* Closest boundary pixel via exact argmin in local neighborhood? Even simpler:
       we only need dist_out for computing E(D) before and after small-time shear flow! */
    (void)px_out; (void)py_out;
    free(tmp); free(col_in); free(col_out);
}

/* Test 1: Exact discrete grid verification of unbalanced cat map */
static void test1_unbalanced_cat_grid(void) {
    printf("=== Test 1: Exact Discrete Grid Unbalanced Cat Map T_k^r ===\n");
    int N = 512;
    int *img = (int *)malloc((size_t)N * N * sizeof(int));
    int *seen = (int *)malloc((size_t)N * N * sizeof(int));
    unsigned char *A = (unsigned char *)malloc((size_t)N * N);
    int ks[] = {1, 2, 4, 8, 16};
    int rs[] = {1, 2, 3, 4};

    for (int ik = 0; ik < 5; ik++) {
        int k = ks[ik];
        for (int ir = 0; ir < 4; ir++) {
            int r = rs[ir];
            /* Build exact discrete permutation:
               V_k: (x, y) -> (x, (y + k*x) % N)
               H_{1/k}: (x, y) -> ((x + y/k) % N, y) */
            for (int i = 0; i < N * N; i++) seen[i] = 0;
            int bij_ok = 1;
            for (int y0 = 0; y0 < N; y0++) {
                for (int x0 = 0; x0 < N; x0++) {
                    int x = x0, y = y0;
                    for (int step = 0; step < r; step++) {
                        y = (y + k * x) % N;
                        x = (x + (y / k)) % N;
                    }
                    int idx = y * N + x;
                    if (seen[idx]) bij_ok = 0;
                    seen[idx] = 1;
                    img[y0 * N + x0] = idx;
                    A[idx] = (y0 < N / 2) ? 1 : 0;
                }
            }
            /* Exact box mixing defect at smallest box size B where max|frac - 0.5| <= 0.25 */
            /* Use 2D prefix sums on 2N x 2N for exact periodic box check */
            int *ps = (int *)calloc((size_t)(2 * N + 1) * (2 * N + 1), sizeof(int));
            int W = 2 * N + 1;
            for (int y = 0; y < 2 * N; y++) {
                int rowsum = 0;
                for (int x = 0; x < 2 * N; x++) {
                    rowsum += A[(y % N) * N + (x % N)];
                    ps[(y + 1) * W + (x + 1)] = ps[y * W + (x + 1)] + rowsum;
                }
            }
            int min_box = N;
            for (int bs = 2; bs <= N / 2; bs = (bs < 16 ? bs + 1 : (int)(bs * 1.15) + 1)) {
                double max_dev = 0.0;
                for (int y = 0; y < N; y += (bs > 8 ? bs / 4 : 1)) {
                    for (int x = 0; x < N; x += (bs > 8 ? bs / 4 : 1)) {
                        int cnt = ps[(y + bs) * W + (x + bs)]
                                - ps[y * W + (x + bs)]
                                - ps[(y + bs) * W + x]
                                + ps[y * W + x];
                        double dev = fabs((double)cnt / ((double)bs * bs) - 0.5);
                        if (dev > max_dev) max_dev = dev;
                    }
                }
                if (max_dev <= 0.25) {
                    min_box = bs;
                    break;
                }
            }
            free(ps);
            double cV = 2.0 * k * r;
            double cH = 2.0 * r / (double)k;
            double eps_est = (double)min_box / (2.0 * N);
            double log_inv_eps = log(1.0 / eps_est);
            /* Continuous Fibonacci period prediction: 1 / sqrt(k^2 F_{2r}^2 + F_{2r+1}^2) */
            long long f_prev = 0, f_cur = 1;
            for (int j = 2; j <= 2 * r + 1; j++) {
                long long nxt = f_prev + f_cur;
                f_prev = f_cur; f_cur = nxt;
            }
            double p_pred = 1.0 / sqrt((double)k * k * f_prev * f_prev + (double)f_cur * f_cur);
            printf("  k=%2d r=%d bij=%d cV=%5.1f cH=%5.3f sqrt(cVcH)=%4.1f box=%3d eps=%.5f p_pred=%.5f log(1/eps)=%.2f\n",
                   k, r, bij_ok, cV, cH, sqrt(cV * cH), min_box, eps_est, p_pred, log_inv_eps);
        }
    }
    free(img); free(seen); free(A);
}

/* Test 2: Verify anisotropic Cooperman energy increment on T^2_lambda */
static double cooperman_E_aniso(const unsigned char *inside, int N, double lam) {
    double *dist = (double *)malloc((size_t)N * N * sizeof(double));
    edt2d_periodic_aniso(inside, dist, NULL, NULL, N, lam);
    double sum = 0.0;
    double pix_area = 1.0 / ((double)N * N);
    double min_d = 0.5 * fmin(lam, 1.0 / lam) / N;
    for (int i = 0; i < N * N; i++) {
        if (inside[i]) {
            double d = dist[i] > min_d ? dist[i] : min_d;
            sum += log(1.0 / d) * pix_area;
        }
    }
    free(dist);
    return sum;
}

static void test2_aniso_cooperman_edt(void) {
    printf("\n=== Test 2: Anisotropic Cooperman Energy on T^2_lambda (256x256 EDT) ===\n");
    int N = 256;
    unsigned char *D0 = (unsigned char *)malloc((size_t)N * N);
    unsigned char *D1 = (unsigned char *)malloc((size_t)N * N);
    double lams[] = {1.0, 2.0, 4.0};
    int n_centers = 4;

    for (int il = 0; il < 3; il++) {
        double lam = lams[il];
        double u = lam * lam;
        double rho = 0.16 / lam; /* <= 1/(4*lam) */
        double ampV = 0.12 * u;  /* vertical shear sin(2pi x) amplitude, cV = 4 * ampV */
        double ampH = 0.12 / u;  /* horizontal shear sin(2pi y) amplitude, cH = 4 * ampH */
        double cV = 4.0 * ampV;
        double cH = 4.0 * ampH;

        double avg_dEV = 0.0, avg_dEH = 0.0;
        for (int cx_i = 0; cx_i < n_centers; cx_i++) {
            for (int cy_i = 0; cy_i < n_centers; cy_i++) {
                double cx = (cx_i + 0.5) / n_centers;
                double cy = (cy_i + 0.5) / n_centers;
                /* Initial disk B_rho(c) in T^2_lambda, plus 1-step linear tilt to break symmetry */
                for (int iy = 0; iy < N; iy++) {
                    double y = (iy + 0.5) / N;
                    for (int ix = 0; ix < N; ix++) {
                        double x = (ix + 0.5) / N;
                        /* pre-sheared slightly so initial set is non-round */
                        double xp = x, yp = y - 0.3 * sin(2.0 * M_PI * x);
                        double dx = xp - cx; dx -= round(dx);
                        double dy = yp - cy; dy -= round(dy);
                        double d_lam = sqrt(u * dx * dx + (dy * dy) / u);
                        D0[iy * N + ix] = (d_lam < rho) ? 1 : 0;
                    }
                }
                double E0 = cooperman_E_aniso(D0, N, lam);

                /* Apply vertical shear (x, y) -> (x, y + ampV * sin(2pi x)) */
                for (int iy = 0; iy < N; iy++) {
                    double y = (iy + 0.5) / N;
                    for (int ix = 0; ix < N; ix++) {
                        double x = (ix + 0.5) / N;
                        double y_back = y - ampV * sin(2.0 * M_PI * x);
                        double xp = x, yp = y_back - 0.3 * sin(2.0 * M_PI * x);
                        double dx = xp - cx; dx -= round(dx);
                        double dy = yp - cy; dy -= round(dy);
                        double d_lam = sqrt(u * dx * dx + (dy * dy) / u);
                        D1[iy * N + ix] = (d_lam < rho) ? 1 : 0;
                    }
                }
                double EV = cooperman_E_aniso(D1, N, lam);
                avg_dEV += (EV - E0) / (M_PI * rho * rho);

                /* Apply horizontal shear (x, y) -> (x + ampH * sin(2pi y), y) */
                for (int iy = 0; iy < N; iy++) {
                    double y = (iy + 0.5) / N;
                    for (int ix = 0; ix < N; ix++) {
                        double x = (ix + 0.5) / N;
                        double x_back = x - ampH * sin(2.0 * M_PI * y);
                        double xp = x_back, yp = y - 0.3 * sin(2.0 * M_PI * x_back);
                        double dx = xp - cx; dx -= round(dx);
                        double dy = yp - cy; dy -= round(dy);
                        double d_lam = sqrt(u * dx * dx + (dy * dy) / u);
                        D1[iy * N + ix] = (d_lam < rho) ? 1 : 0;
                    }
                }
                double EH = cooperman_E_aniso(D1, N, lam);
                avg_dEH += (EH - E0) / (M_PI * rho * rho);
            }
        }
        avg_dEV /= (n_centers * n_centers);
        avg_dEH /= (n_centers * n_centers);
        double bndV = 11.0 * cV / u;
        double bndH = 11.0 * cH * u;
        printf("  lam=%.1f (u=%4.1f): dEV=%.4f <= %.4f (ratio=%.4f) | dEH=%.4f <= %.4f (ratio=%.4f)\n",
               lam, u, avg_dEV, bndV, avg_dEV / bndV, avg_dEH, bndH, avg_dEH / bndH);
    }
    free(D0); free(D1);
}

/* Test 3: Verify all algebraic inequalities in Theorems 6.1, 6.2, 6.3 over 50,000 random configs */
static void test3_algebraic_constants(void) {
    printf("\n=== Test 3: Algebraic Constant Checks (Theorems 6.1, 6.2, 6.3; 50,000 trials) ===\n");
    int viol61 = 0, viol62 = 0, viol62_23 = 0, viol63 = 0;
    double max_r61 = 0.0, max_r62 = 0.0, max_r62_23 = 0.0, max_r63 = 0.0;

    for (int t = 0; t < 50000; t++) {
        double kappa = 0.01 + 0.48 * urand();
        double cV = pow(10.0, -4.0 + 8.0 * urand());
        double cH = pow(10.0, -4.0 + 8.0 * urand());
        if (t % 20 == 0) cH = 0.0;
        if (t % 25 == 0) cV = 0.0;

        /* Theorem 6.1 optimization check:
           inf_{u>0} [3 + 22(cV/u + cH*u) + (kappa/8)|log u|] <= 47 + 44*sqrt(cV*cH) + (kappa/8)log(1 + max(cV, cH)) */
        double cmax = fmax(cV, cH), cmin = fmin(cV, cH);
        double u61 = (cmax + 1.0) / sqrt(cmax * cmin + 1.0);
        double lhs61 = 3.0 + 22.0 * (cmax / u61 + cmin * u61) + (kappa / 8.0) * fabs(log(u61));
        double rhs61 = 47.0 + 44.0 * sqrt(cV * cH) + (kappa / 8.0) * log(1.0 + cmax);
        if (lhs61 > rhs61 + 1e-12) viol61++;
        if (lhs61 / rhs61 > max_r61) max_r61 = lhs61 / rhs61;

        /* Theorem 6.2 optimization & L^{2/3} constant check (A_qtr = 0) */
        double A_area = pow(10.0, -3.0 + 6.0 * urand());
        double AVh = A_area * pow(10.0, -2.0 + 4.0 * urand());
        double AHh = A_area * A_area / fmax(AVh, 1e-12); /* ensures w*h = A_area <= 0.5(AVh + AHh) */
        double Qs = 1.0 + 32.0 * A_area / kappa;
        double P = 22.0 * Qs * cV + 90.0 * AVh;
        double R = 22.0 * Qs * cH + 90.0 * AHh;
        double u62 = sqrt((P + 1.0) / (R + 1.0));
        double lhs62 = 3.0 * Qs + P / u62 + R * u62 + (kappa / 16.0) * fabs(log(u62));
        double rhs62 = 3.0 * Qs + 2.0 * sqrt((P + 1.0) * (R + 1.0)) + (kappa / 32.0) * log(1.0 + fmax(P, R));
        if (lhs62 > rhs62 + 1e-10) viol62++;
        if (lhs62 / rhs62 > max_r62) max_r62 = lhs62 / rhs62;

        /* Check M = 1 + cV + AVh + AHh + A_area => rhs62 <= (1620/kappa) M^{3/2} sqrt(1 + cH) */
        double M = 1.0 + cV + AVh + AHh + A_area;
        double rhs62_23 = (1620.0 / kappa) * pow(M, 1.5) * sqrt(1.0 + cH);
        if (rhs62 > rhs62_23 + 1e-9) viol62_23++;
        if (rhs62 / rhs62_23 > max_r62_23) max_r62_23 = rhs62 / rhs62_23;

        /* Theorem 6.3 optimization check */
        double m = pow(10.0, -6.0 + 6.0 * urand());
        double u63 = (cmax + m) / sqrt(cmax * cmin + m * m);
        double lhs63 = m * (3.0 + fabs(log(u63))) + 22.0 * (cmax / u63 + cmin * u63);
        double rhs63 = m * (47.0 + log(1.0 + cmax / m)) + 44.0 * sqrt(cV * cH);
        if (lhs63 > rhs63 + 1e-12) viol63++;
        if (lhs63 / rhs63 > max_r63) max_r63 = lhs63 / rhs63;
    }
    printf("  Thm 6.1: violations=%d, max ratio=%.6f\n", viol61, max_r61);
    printf("  Thm 6.2 (eq 6.4): violations=%d, max ratio=%.6f\n", viol62, max_r62);
    printf("  Thm 6.2 (L^{2/3}): violations=%d, max ratio=%.6f (16*1620)^(2/3)=%.3f\n",
           viol62_23, max_r62_23, pow(16.0 * 1620.0, 2.0 / 3.0));
    printf("  Thm 6.3: violations=%d, max ratio=%.6f\n", viol63, max_r63);
}

/* Test 4: Adversarial stress test of Conjecture M' on pure S_V + S_H */
static double tdist(double x1, double y1, double x2, double y2) {
    double dx = fabs(x1 - x2); if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(y1 - y2); if (dy > 0.5) dy = 1.0 - dy;
    return sqrt(dx * dx + dy * dy);
}

static void test4_conjecture_mprime_stress(void) {
    printf("\n=== Test 4: Adversarial Stress Test of Conjecture M' (Pure S_V + S_H) ===\n");
    double max_ratio_Mp = 0.0;
    const char *worst_case = "";

    /* 4a: Unbalanced cat maps T_k^r on various sets of mass m */
    int ks[] = {1, 4, 16, 64};
    int rs[] = {1, 2, 4};
    double ms[] = {0.25, 0.01, 1e-4};
    double eps = 1e-9;
    int NS = 20000;

    for (int ik = 0; ik < 4; ik++) {
        int k = ks[ik];
        for (int ir = 0; ir < 3; ir++) {
            int r = rs[ir];
            double cV = 2.0 * k * r, cH = 2.0 * r / (double)k, c = cV + cH;
            for (int im = 0; im < 3; im++) {
                double m = ms[im];
                double s = sqrt(m);
                double E = 0.0;
                double d0 = 1e-6;
                for (int j = 0; j < NS; j++) {
                    double ux = urand() * s, uy = urand() * s;
                    double ang = urand() * 2.0 * M_PI;
                    double vx = ux + d0 * cos(ang), vy = uy + d0 * sin(ang);
                    vx -= floor(vx); vy -= floor(vy);
                    double fux = ux, fuy = uy, fvx = vx, fvy = vy;
                    for (int step = 0; step < r; step++) {
                        fuy = fuy + k * fux; fuy -= floor(fuy);
                        fux = fux + fuy / k; fux -= floor(fux);
                        fvy = fvy + k * fvx; fvy -= floor(fvy);
                        fvx = fvx + fvy / k; fvx -= floor(fvx);
                    }
                    double d_in = fmax(tdist(ux, uy, vx, vy), eps);
                    double d_out = fmax(tdist(fux, fuy, fvx, fvy), eps);
                    if (d_out > d_in) E += log(d_out / d_in);
                }
                E *= m / NS;
                double rhs_Mp = m * log(1.0 + c / m) + c * log(1.0 + m / c) + c * sqrt(m);
                double ratio = E / rhs_Mp;
                if (ratio > max_ratio_Mp) { max_ratio_Mp = ratio; worst_case = "unbalanced_cat"; }
            }
        }
    }

    /* 4b: Cross E = ([0, m/2] x T) U (T x [0, m/2]) with alternating V+H jumps of cost c */
    double c_list[] = {1e-5, 1e-4, 1e-3, 1e-2, 0.1};
    double m_list[] = {0.01, 0.04, 0.16};
    for (int im = 0; im < 3; im++) {
        double m = m_list[im];
        for (int ic = 0; ic < 5; ic++) {
            double c = c_list[ic];
            int nsteps = 10;
            double dj = c / (4.0 * nsteps); /* each V/H jump has TV = 2*dj, 2*nsteps jumps => cost c */
            double E = 0.0;
            for (int j = 0; j < NS; j++) {
                double ux, uy, vx, vy;
                if (j < NS / 2) {
                    /* Vertical arm: 45-deg tilted pairs straddling x=0 */
                    double dist = 1e-7 + urand() * (m / 4.0);
                    uy = urand();
                    ux = 1.0 - dist; vx = dist; vy = uy + 2.0 * dist; vy -= floor(vy);
                } else {
                    /* Horizontal arm: 45-deg tilted pairs straddling y=0 */
                    double dist = 1e-7 + urand() * (m / 4.0);
                    ux = urand();
                    uy = 1.0 - dist; vy = dist; vx = ux + 2.0 * dist; vx -= floor(vx);
                }
                double fux = ux, fuy = uy, fvx = vx, fvy = vy;
                for (int st = 0; st < nsteps; st++) {
                    if (fux < 0.5) { fuy += dj; fuy -= floor(fuy); }
                    if (fvx < 0.5) { fvy += dj; fvy -= floor(fvy); }
                    if (fuy < 0.5) { fux += dj; fux -= floor(fux); }
                    if (fvy < 0.5) { fvx += dj; fvx -= floor(fvx); }
                }
                double d_in = fmax(tdist(ux, uy, vx, vy), eps);
                double d_out = fmax(tdist(fux, fuy, fvx, fvy), eps);
                if (d_out > d_in) E += log(d_out / d_in);
            }
            E *= m / NS;
            double rhs_Mp = m * log(1.0 + c / m) + c * log(1.0 + m / c) + c * sqrt(m);
            double ratio = E / rhs_Mp;
            if (ratio > max_ratio_Mp) { max_ratio_Mp = ratio; worst_case = "cross_alternating_jumps"; }
        }
    }

    /* 4c: Blinking local sinusoidal shears on [0, sqrt(m)]^2 for c >> sqrt(m) */
    for (int im = 0; im < 3; im++) {
        double m = m_list[im];
        double s = sqrt(m);
        double c = 2.0;
        int n_iter = (int)(c / (4.0 * s));
        if (n_iter < 1) n_iter = 1;
        double amp = c / (8.0 * n_iter); /* each sin pulse on [0,s] has TV = 4*amp, 2*n_iter pulses => cost c */
        double E = 0.0;
        double d0 = 1e-7;
        for (int j = 0; j < NS; j++) {
            double ux = urand() * s, uy = urand() * s;
            double ang = urand() * 2.0 * M_PI;
            double vx = ux + d0 * cos(ang), vy = uy + d0 * sin(ang);
            double fux = ux, fuy = uy, fvx = vx, fvy = vy;
            for (int it = 0; it < n_iter; it++) {
                if (fux >= 0 && fux < s) { fuy += amp * sin(2.0 * M_PI * fux / s); fuy -= floor(fuy); }
                if (fvx >= 0 && fvx < s) { fvy += amp * sin(2.0 * M_PI * fvx / s); fvy -= floor(fvy); }
                if (fuy >= 0 && fuy < s) { fux += amp * sin(2.0 * M_PI * fuy / s); fux -= floor(fux); }
                if (fvy >= 0 && fvy < s) { fvx += amp * sin(2.0 * M_PI * fvy / s); fvx -= floor(fvx); }
            }
            double d_in = fmax(tdist(ux, uy, vx, vy), eps);
            double d_out = fmax(tdist(fux, fuy, fvx, fvy), eps);
            if (d_out > d_in) E += log(d_out / d_in);
        }
        E *= m / NS;
        double rhs_Mp = m * log(1.0 + c / m) + c * log(1.0 + m / c) + c * sqrt(m);
        double ratio = E / rhs_Mp;
        if (ratio > max_ratio_Mp) { max_ratio_Mp = ratio; worst_case = "blinking_local_sine"; }
        printf("  blinking_sine m=%.3f c=%.1f n_iter=%2d E=%.5f rhs_Mp=%.5f ratio=%.4f\n",
               m, c, n_iter, E, rhs_Mp, ratio);
    }
    printf("  OVERALL max E / (m log(1+c/m) + c log(1+m/c) + c sqrt(m)) = %.4f (case: %s)\n",
           max_ratio_Mp, worst_case);
}

int main(void) {
    test1_unbalanced_cat_grid();
    test2_aniso_cooperman_edt();
    test3_algebraic_constants();
    test4_conjecture_mprime_stress();
    return 0;
}
