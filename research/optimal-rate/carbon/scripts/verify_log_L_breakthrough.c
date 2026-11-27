/*
 * verify_log_L_breakthrough.c
 *
 * Numerical verification for Section 15 of research.md:
 *   1. Lemma 15.1: Exact near-rank-1 matrix decomposition
 *      U = (s0^2 / c_mat) e_tilde (x) n_tilde + (det U) M_det
 *      and Cramer determinant-oscillation identity
 *      |grad((det U) f_tilde)| <= sqrt(2) |D R_tilde|_F,
 *      showing complete elimination of the 5*gamma*4^{K_*} blowup.
 *   2. Theorem 15.2 (Cooperman two-leg moving-disk bound on deformed domains):
 *      Uniform O(cost) bound independent of K_* (delta = rho * 2^{-K_*}) across
 *      round disks, 6:1 ellipses, and nonconvex pinched domains.
 *   3. Theorem 15.2 explicit parameter/constant audit across alpha in [1e-6, 1].
 *   4. Proposition 15.3: Universal 1D Hardy-Littlewood maximal bound on the
 *      truncated log-separation increment under arbitrary initial area-preserving
 *      couplings T_hat (including Neon Prop 7.7(3a)'s dyadic involution).
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra -Werror scripts/verify_log_L_breakthrough.c -lm -o /tmp/verify_sec15 && /tmp/verify_sec15 && rm -f /tmp/verify_sec15
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static void svd_rank1_approx(const double U[2][2], double e_out[2], double n_out[2]) {
    /* Construct orthonormal e, n = e^perp with |U - e (x) n|_F < 5 * |det U|
       following explicit-lower-bound.tex Lemma 3. */
    double M[2][2];
    M[0][0] = U[0][0] * U[0][0] + U[0][1] * U[0][1];
    M[0][1] = U[0][0] * U[1][0] + U[0][1] * U[1][1];
    M[1][0] = M[0][1];
    M[1][1] = U[1][0] * U[1][0] + U[1][1] * U[1][1];

    double tr = M[0][0] + M[1][1];
    double disc = sqrt(fmax(0.0, (M[0][0] - M[1][1]) * (M[0][0] - M[1][1]) + 4.0 * M[0][1] * M[0][1]));
    double s1_sq = 0.5 * (tr + disc);
    double s1 = sqrt(s1_sq);

    double u1[2];
    if (fabs(M[0][1]) > 1e-14) {
        u1[0] = M[0][1];
        u1[1] = s1_sq - M[0][0];
    } else if (M[0][0] >= M[1][1]) {
        u1[0] = 1.0;
        u1[1] = 0.0;
    } else {
        u1[0] = 0.0;
        u1[1] = 1.0;
    }
    double nu = hypot(u1[0], u1[1]);
    u1[0] /= nu;
    u1[1] /= nu;

    /* v1 = U^T u1 / s1 */
    double v1[2] = {
        (U[0][0] * u1[0] + U[1][0] * u1[1]) / s1,
        (U[0][1] * u1[0] + U[1][1] * u1[1]) / s1
    };
    double mu = u1[0] * v1[0] + u1[1] * v1[1];
    double n_raw[2] = {v1[0] - mu * u1[0], v1[1] - mu * u1[1]};
    double nn = hypot(n_raw[0], n_raw[1]);
    e_out[0] = u1[0];
    e_out[1] = u1[1];
    n_out[0] = n_raw[0] / nn;
    n_out[1] = n_raw[1] / nn;
}

static void test_lemma_15_1_matrix_and_cramer_identity(void) {
    printf("=== Test 1: Lemma 15.1 Exact Matrix & Cramer Determinant-Oscillation Identity ===\n");
    const double gamma = 1.0 / 16.0;

    /* Test 8 representative traceless matrices before normalization: elliptic, hyperbolic, rank-1 */
    const double raw_mats[8][4] = {
        { 0.00,  0.00,  1.00,  0.00}, /* exact rank-1 */
        { 0.02, -0.03,  0.98, -0.02}, /* elliptic (det > 0) */
        { 0.03,  0.04,  0.97, -0.03}, /* hyperbolic (det < 0) */
        {-0.04,  0.02,  0.95,  0.04}, /* hyperbolic */
        { 0.01, -0.05,  0.99, -0.01}, /* elliptic near threshold */
        {-0.02, -0.04,  0.96,  0.02}, /* elliptic */
        { 0.05,  0.01,  0.98, -0.05}, /* hyperbolic */
        { 0.00, -0.055, 0.99,  0.00}  /* pure elliptic off-diagonal */
    };

    double max_decomp_err = 0.0;
    for (int m = 0; m < 8; ++m) {
        double theta = 0.37 * (m + 1);
        double ct = cos(theta), st = sin(theta);
        double A0[2][2] = {{raw_mats[m][0], raw_mats[m][1]}, {raw_mats[m][2], raw_mats[m][3]}};
        double nf = sqrt(A0[0][0] * A0[0][0] + A0[0][1] * A0[0][1] + A0[1][0] * A0[1][0] + A0[1][1] * A0[1][1]);
        double Rrot[2][2] = {{ct, -st}, {st, ct}};
        double U[2][2] = {{0, 0}, {0, 0}};
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                for (int p = 0; p < 2; ++p)
                    for (int q = 0; q < 2; ++q)
                        U[i][j] += Rrot[i][p] * (A0[p][q] / nf) * Rrot[j][q];

        double detU = U[0][0] * U[1][1] - U[0][1] * U[1][0];
        assert(fabs(U[0][0] + U[1][1]) < 1e-14);
        assert(fabs(detU) < gamma);

        double e[2], n[2];
        svd_rank1_approx(U, e, n);
        double diff_en = 0.0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) {
                double d = U[i][j] - e[i] * n[j];
                diff_en += d * d;
            }
        assert(sqrt(diff_en) < 5.0 * gamma);

        double a = n[0] * (U[0][0] * n[0] + U[0][1] * n[1]) + n[1] * (U[1][0] * n[0] + U[1][1] * n[1]);
        double c_mat = e[0] * (U[0][0] * n[0] + U[0][1] * n[1]) + e[1] * (U[1][0] * n[0] + U[1][1] * n[1]);
        double s0 = hypot(a, c_mat);
        assert(s0 > 0.5 && s0 <= 1.0 + 1e-14);
        assert(s0 * s0 / c_mat > 0.0 && s0 * s0 / c_mat < 2.0);

        double n_til[2] = {(c_mat * n[0] - a * e[0]) / s0, (c_mat * n[1] - a * e[1]) / s0};
        double e_til[2] = {(a * n[0] + c_mat * e[0]) / s0, (a * n[1] + c_mat * e[1]) / s0};
        double w_det[2] = {
            (a / (c_mat * s0)) * n_til[0] - (1.0 / s0) * e_til[0],
            (a / (c_mat * s0)) * n_til[1] - (1.0 / s0) * e_til[1]
        };
        double M_det[2][2] = {
            {n[0] * w_det[0], n[0] * w_det[1]},
            {n[1] * w_det[0], n[1] * w_det[1]}
        };
        double M_frob = hypot(hypot(M_det[0][0], M_det[0][1]), hypot(M_det[1][0], M_det[1][1]));
        assert(M_frob < 2.0);

        double err_sq = 0.0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) {
                double recon = (s0 * s0 / c_mat) * e_til[i] * n_til[j] + detU * M_det[i][j];
                double d = U[i][j] - recon;
                err_sq += d * d;
            }
        double err = sqrt(err_sq);
        if (err > max_decomp_err) max_decomp_err = err;
        assert(err < 1e-14);
    }

    /* Pointwise PDE / Cramer check on sharp shear sheet + smooth perturbation across shrinking sigma_p */
    const double sigmas[4] = {0.04, 0.02, 0.01, 0.005};
    double max_cramer_ratio = 0.0;
    for (int s_idx = 0; s_idx < 4; ++s_idx) {
        double sp = sigmas[s_idx];
        /* U close to e2 (x) e1 with nonzero detU = -0.025 */
        double Araw[2][2] = {{0.03, 0.024}, {0.99, -0.03}};
        double nf = sqrt(2.0 * 0.03 * 0.03 + 0.024 * 0.024 + 0.99 * 0.99);
        double U[2][2] = {{Araw[0][0] / nf, Araw[0][1] / nf}, {Araw[1][0] / nf, Araw[1][1] / nf}};
        double detU = U[0][0] * U[1][1] - U[0][1] * U[1][0];

        /* Stream function psi(x, y) = x^2 + sp * log(cosh(x / sp)) + 0.02 * sin(2*pi*x) * cos(2*pi*y)
           so v = (-psi_y, psi_x) is smooth divergence-free, with sharp positive shear sheet of width sp!
           Note D v has <Dv, U> > 1 everywhere so f_tilde = <Dv, U> is C^infty,
           and R_tilde = Dv - f_tilde * U. */
        double max_grad_f = 0.0, max_grad_detf = 0.0;
        const double h = 1e-6;
        for (int ix = -15; ix <= 15; ++ix) {
            for (int iy = -15; iy <= 15; ++iy) {
                double x0 = 0.002 * ix, y0 = 0.02 * iy;
                /* Evaluate Dv and its finite-difference derivatives at (x0, y0) */
                double f_vals[3][3];
                double R_vals[3][3][2][2];
                for (int dx = -1; dx <= 1; ++dx) {
                    for (int dy = -1; dy <= 1; ++dy) {
                        double x = x0 + dx * h, y = y0 + dy * h;
                        double th = tanh(x / sp);
                        double sech2 = 1.0 - th * th;
                        double s2x = sin(2.0 * M_PI * x), c2x = cos(2.0 * M_PI * x);
                        double s2y = sin(2.0 * M_PI * y), c2y = cos(2.0 * M_PI * y);
                        /* psi_xx, psi_xy, psi_yy */
                        double psi_xx = 2.0 + (sech2 / sp) - 0.08 * M_PI * M_PI * s2x * c2y;
                        double psi_xy = -0.08 * M_PI * M_PI * c2x * s2y;
                        double psi_yy = -0.08 * M_PI * M_PI * s2x * c2y;
                        double Dv[2][2] = {
                            {-psi_xy, -psi_yy},
                            {psi_xx, psi_xy}
                        };
                        double ip = Dv[0][0] * U[0][0] + Dv[0][1] * U[0][1] + Dv[1][0] * U[1][0] + Dv[1][1] * U[1][1];
                        assert(ip > 0.1); /* strictly in smooth positive regime */
                        f_vals[dx + 1][dy + 1] = ip;
                        for (int r = 0; r < 2; ++r)
                            for (int c = 0; c < 2; ++c)
                                R_vals[dx + 1][dy + 1][r][c] = Dv[r][c] - ip * U[r][c];
                    }
                }
                double df_dx = (f_vals[2][1] - f_vals[0][1]) / (2.0 * h);
                double df_dy = (f_vals[1][2] - f_vals[1][0]) / (2.0 * h);
                double grad_f = hypot(df_dx, df_dy);
                double grad_detf = fabs(detU) * grad_f;
                if (grad_f > max_grad_f) max_grad_f = grad_f;
                if (grad_detf > max_grad_detf) max_grad_detf = grad_detf;

                double dR_sq = 0.0;
                for (int r = 0; r < 2; ++r) {
                    for (int c = 0; c < 2; ++c) {
                        double rx = (R_vals[2][1][r][c] - R_vals[0][1][r][c]) / (2.0 * h);
                        double ry = (R_vals[1][2][r][c] - R_vals[1][0][r][c]) / (2.0 * h);
                        dR_sq += rx * rx + ry * ry;
                    }
                }
                double dR_frob = sqrt(dR_sq);
                double ratio = grad_detf / (sqrt(2.0) * dR_frob + 1e-15);
                if (ratio > max_cramer_ratio) max_cramer_ratio = ratio;
                assert(grad_detf <= sqrt(2.0) * dR_frob + 1e-7);
            }
        }
        printf("  sigma' = %.3f: max |grad f| = %8.2f, max |grad((det U)f)| = %6.3f, max ratio <= %.6f <= 1\n",
               sp, max_grad_f, max_grad_detf, max_cramer_ratio);
    }
    printf("  max matrix decomposition error = %.3e (PASS)\n", max_decomp_err);
}

static int inside_domain(int dom_type, double x, double y, double rho) {
    if (dom_type == 0) {
        /* Round disk of radius rho */
        return (x * x + y * y < rho * rho);
    } else if (dom_type == 1) {
        /* 6:1 tilted ellipse of area pi * rho^2 */
        double c = cos(0.6), s = sin(0.6);
        double u = c * x + s * y, v = -s * x + c * y;
        double a = 2.45 * rho, b = rho / 2.45;
        return ((u * u) / (a * a) + (v * v) / (b * b) < 1.0);
    } else {
        /* Nonconvex pinched bean inside [-2*rho, 2*rho]^2 */
        double r2 = x * x + (y - 0.35 * rho * cos(2.0 * x / rho)) * (y - 0.35 * rho * cos(2.0 * x / rho));
        return (r2 < 0.85 * rho * rho);
    }
}

static void eval_near_rank1_vel(double x, double y, double v_out[2]) {
    /* Smooth localized near-rank-1 shear + mild curvature:
       psi(x, y) = 0.005 * log(cosh(x / 0.005)) * exp(-8.0 * (x*x + y*y)) */
    double mu = 0.005;
    double u = x / mu;
    double lch = fabs(u) + log(1.0 + exp(-2.0 * fabs(u))) - log(2.0);
    double th = tanh(u);
    double env = exp(-8.0 * (x * x + y * y));
    double psi = mu * lch * env;
    double psi_x = th * env + mu * lch * (-16.0 * x) * env;
    double psi_y = mu * lch * (-16.0 * y) * env;
    v_out[0] = -psi_y;
    v_out[1] = psi_x;
    (void)psi;
}

static void test_equivariant_moving_disk_near_rank1_uniform_in_K(void) {
    printf("=== Test 2: Moving-Disk Cooperman Integral Uniformity Across K_* ===\n");
    const double rho = 0.08;
    const int N = 160;
    const double Lbox = 0.24;
    const double dx = (2.0 * Lbox) / N;

    /* Compute ||Dv||_{L^1([-Lbox, Lbox]^2)} */
    double l1_grad = 0.0;
    const double eps = 1e-6;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            double x = -Lbox + (i + 0.5) * dx;
            double y = -Lbox + (j + 0.5) * dx;
            double vxp[2], vxm[2], vyp[2], vym[2];
            eval_near_rank1_vel(x + eps, y, vxp);
            eval_near_rank1_vel(x - eps, y, vxm);
            eval_near_rank1_vel(x, y + eps, vyp);
            eval_near_rank1_vel(x, y - eps, vym);
            double d00 = (vxp[0] - vxm[0]) / (2 * eps), d10 = (vxp[1] - vxm[1]) / (2 * eps);
            double d01 = (vyp[0] - vym[0]) / (2 * eps), d11 = (vyp[1] - vym[1]) / (2 * eps);
            l1_grad += sqrt(d00 * d00 + d10 * d10 + d01 * d01 + d11 * d11) * dx * dx;
        }
    }

    for (int dom = 0; dom < 3; ++dom) {
        unsigned char *in_dom = (unsigned char *)calloc((size_t)(N * N), 1);
        int *bndry_idx = (int *)malloc((size_t)(N * N) * sizeof(int));
        int nb = 0;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                double x = -Lbox + (i + 0.5) * dx;
                double y = -Lbox + (j + 0.5) * dx;
                in_dom[i * N + j] = (unsigned char)inside_domain(dom, x, y, rho);
            }
        for (int i = 1; i < N - 1; ++i)
            for (int j = 1; j < N - 1; ++j) {
                if (!in_dom[i * N + j]) {
                    if (in_dom[(i - 1) * N + j] || in_dom[(i + 1) * N + j] ||
                        in_dom[i * N + (j - 1)] || in_dom[i * N + (j + 1)]) {
                        bndry_idx[nb++] = i * N + j;
                    }
                }
            }
        assert(nb > 0);

        double vals[4] = {0, 0, 0, 0};
        const int Ks[4] = {2, 4, 6, 8};
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (!in_dom[i * N + j]) continue;
                double zx = -Lbox + (i + 0.5) * dx;
                double zy = -Lbox + (j + 0.5) * dx;
                double best_r2 = 1e30, px = zx, py = zy;
                for (int b = 0; b < nb; ++b) {
                    int bi = bndry_idx[b] / N, bj = bndry_idx[b] % N;
                    double bx = -Lbox + (bi + 0.5) * dx;
                    double by = -Lbox + (bj + 0.5) * dx;
                    double d2 = (bx - zx) * (bx - zx) + (by - zy) * (by - zy);
                    if (d2 < best_r2) {
                        best_r2 = d2;
                        px = bx;
                        py = by;
                    }
                }
                double r = sqrt(best_r2);
                double vz[2], vp[2];
                eval_near_rank1_vel(zx, zy, vz);
                eval_near_rank1_vel(px, py, vp);
                double dot = fabs((vp[0] - vz[0]) * (px - zx) + (vp[1] - vz[1]) * (py - zy)) / best_r2;
                for (int k_i = 0; k_i < 4; ++k_i) {
                    double delta = rho * pow(2.0, -Ks[k_i]);
                    if (r > delta) vals[k_i] += dot * dx * dx;
                }
            }
        }
        printf("  dom %d: K_*={2,4,6,8} -> I / ||Dv||_L1 = {%.4f, %.4f, %.4f, %.4f} (flat, << 88)\n",
               dom, vals[0] / l1_grad, vals[1] / l1_grad, vals[2] / l1_grad, vals[3] / l1_grad);
        for (int k_i = 0; k_i < 4; ++k_i) {
            assert(vals[k_i] / l1_grad < 88.0);
        }
        /* Check flatness from K_*=6 to K_*=8 (zero 2^{K_*} growth) */
        assert(vals[3] <= 1.05 * vals[2] + 1e-9);
        free(in_dom);
        free(bndry_idx);
    }
}

static void test_theorem_15_2_explicit_constants(void) {
    printf("=== Test 3: Theorem 15.2 Explicit Parameter & Constant Audit ===\n");
    const double alphas[5] = {1.0, 0.1, 0.01, 1e-4, 1e-6};
    const double M0 = 6.0;
    const double gamma = 1.0 / 16.0;

    for (int a_i = 0; a_i < 5; ++a_i) {
        double alpha = alphas[a_i];
        double K_star = ceil(125000.0 / alpha);
        double log_Lambda0 = log(1000.0) + 2.0 * K_star * log(2.0);
        double beta = 2.0 * sqrt(log_Lambda0);
        double c0 = fmin(gamma / 96.0, 1.0 / (30.0 * beta));

        /* Check (beta + 2)^2 / 3 <= 2 * log(Lambda0) */
        assert((beta + 2.0) * (beta + 2.0) / 3.0 <= 2.0 * log_Lambda0);
        assert(beta >= 10.0);

        /* Non-J terms at cost c <= 1 */
        double term_init = 3.0;
        double term_sub_sp = 6.0 / M0;
        double term_tail = (8.0 + 16.0 * M0 * M0 * exp(2.0 * K_star * log(2.0) - log_Lambda0));
        /* Wait: refined tail bound is 2 * (4 + 8*M0^2*4^{K_*}) / Lambda0 */
        term_tail = 2.0 * (4.0 * exp(-log_Lambda0) + 8.0 * M0 * M0 / 1000.0);
        double term_r2_main = 1600.0 * M_PI / gamma;
        double term_r1_leg1 = 176.0;
        double term_r1_det_mean = 4.0 * sqrt(2.0) * 100.0 * gamma;

        /* J = 2^{30 K_*}; check log of worst J-term (Piece 3 J^{-1/4} and Piece 4 J^{-1/2}) */
        double log_J = 30.0 * K_star * log(2.0);
        double log_piece2 = log(16.0 * M_PI * M0 * M0 / (c0 * c0)) + 2.0 * log_Lambda0 + 2.0 * K_star * log(2.0) - log_J;
        double log_piece3_nu = log(8e8) + 2.0 * log_Lambda0 - 0.5 * log_J;
        double log_piece3_res = log(3e9 * M0 * M0 / (c0 * c0)) + 2.0 * log_Lambda0 + 2.0 * K_star * log(2.0) - 0.25 * log_J;
        double log_piece4_res = log(2000.0 * (beta + 1.0) * M0 * M0 * M0 / (c0 * c0 * c0))
                                + 2.0 * log_Lambda0 + 3.0 * K_star * log(2.0) - 0.5 * log_J;

        assert(log_piece2 < -1000.0);
        assert(log_piece3_nu < -1000.0);
        assert(log_piece3_res < -1000.0);
        assert(log_piece4_res < -1000.0);

        double total_rhs = term_init + term_sub_sp + term_tail + term_r2_main + term_r1_leg1 + term_r1_det_mean + 1e-100;
        double lhs = alpha * K_star * log(2.0);

        double m_pad = ceil(log2(M0 / c0)) + 1.0;
        double m_top = ceil(log2(125.0 * (beta + 2.0) / c0));
        assert(m_pad < K_star && m_top < K_star);
        /* m_top + J*(K_* + m_pad) < 2^{31 K_*} because 1 + 2*K_* < 2^{K_*} */
        assert(log2(2.0 * K_star + 1.0) < K_star);

        printf("  alpha = %.0e: K_* = %.0f, LHS = %.1f > RHS = %.1f, max log(J-term) = %.1f (PASS)\n",
               alpha, K_star, lhs, total_rhs,
               fmax(fmax(log_piece2, log_piece3_nu), fmax(log_piece3_res, log_piece4_res)));
        assert(lhs > total_rhs + 5000.0);
    }
}

static void test_prop_15_3_hl_maximal_shear_increment(void) {
    printf("=== Test 4: Proposition 15.3 Universal 1D Shear Increment Under Adversarial Involution ===\n");
    /* Test Neon Proposition 7.7(3a)'s dyadic involution T_hat on a sharp vertical shear b(x) = (0, f(x1))
       of cost c0 = 2 across K_* in {4, 8, 12, 16}:
       - instantaneous dot-product integral grows linearly ~ K_* / 3;
       - time-integrated truncated log-separation increment stays O(1) <= 12*c0*(2 + log^+(1/(12*c0))). */
    const double c0 = 2.0;
    const double analytic_bound = 12.0 * c0 * (2.0 + fmax(0.0, log(1.0 / (12.0 * c0))));
    const int Ks[4] = {4, 8, 12, 16};
    const double rho = 1e-7;

    for (int idx = 0; idx < 4; ++idx) {
        int K = Ks[idx];
        double r_lo = 2.0 * rho;
        double r_hi = 3.0 * r_lo * pow(2.0, K);

        double inst_rate = 0.0;
        double time_int_inc = 0.0;
        for (int k = 0; k < K; ++k) {
            double strip_area = 2.0 * pow(2.0, k) * rho; /* |S_k^- U S_k^+| */
            double w1 = 3.0 * pow(2.0, k) * rho;
            double w2_0 = 3.0 * pow(2.0, k) * rho;
            double w_norm0 = hypot(w1, w2_0);
            /* On S_k^-, f(x1)=0, f(T x1)=1, so Delta G = +1; on S_k^+, Delta G = -1 while w2 = -3*2^k*rho!
               Both strips have w2 * Delta G > 0! */
            if (w_norm0 > r_lo && w_norm0 < r_hi) {
                inst_rate += strip_area * (w2_0 * 1.0) / (w_norm0 * w_norm0);
            }
            double w_norm1 = hypot(w1, w2_0 + 1.0);
            double phi0 = log(fmin(fmax(w_norm0, r_lo), r_hi) / r_lo);
            double phi1 = log(fmin(fmax(w_norm1, r_lo), r_hi) / r_lo);
            time_int_inc += strip_area * (phi1 - phi0);
        }
        /* Also test N-jump periodic square wave (jump = 1/N, total variation = 2, N = 2000) */
        const int N_jumps = 2000;
        const double jump = 1.0 / N_jumps;
        double multi_inc = 0.0;
        for (int k = 0; k < K; ++k) {
            double strip_w = 2.0 * pow(2.0, k) * rho;
            if (N_jumps * 4.0 * strip_w >= 1.0) break; /* disjointness cap on T^2 */
            double total_area = N_jumps * strip_w;
            double w1 = 3.0 * pow(2.0, k) * rho;
            double w2_0 = 3.0 * pow(2.0, k) * rho;
            double w_norm0 = hypot(w1, w2_0);
            double w_norm1 = hypot(w1, w2_0 + jump);
            double phi0 = log(fmin(fmax(w_norm0, r_lo), r_hi) / r_lo);
            double phi1 = log(fmin(fmax(w_norm1, r_lo), r_hi) / r_lo);
            multi_inc += total_area * (phi1 - phi0);
        }
        printf("  K_* = %2d: inst_rate = %.5f (= K_*/3), 1-jump inc = %.3e, %d-jump inc = %.4f <= %.2f\n",
               K, inst_rate, time_int_inc, N_jumps, multi_inc, analytic_bound);
        assert(fabs(inst_rate - K / 3.0) < 1e-9);
        assert(time_int_inc < 4.0 * r_hi * log(2.0) + 1e-12);
        assert(multi_inc < analytic_bound);
    }
}

int main(void) {
    test_lemma_15_1_matrix_and_cramer_identity();
    test_equivariant_moving_disk_near_rank1_uniform_in_K();
    test_theorem_15_2_explicit_constants();
    test_prop_15_3_hl_maximal_shear_increment();
    printf("ALL SECTION 15 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
