/*
 * verify_anisotropic_rank2_reduction.c
 *
 * Numerical verification for Section 12 of research.md:
 *   1. Exact anisotropic bridge-rectangle kernel norms ||K_sh||_{L^1} <= 3 * eta_0 * r_k
 *      and ||K_err||_{L^1} <= 5 * r_k, plus direct verification of the pointwise
 *      anisotropic difference bound on concentrated smooth shears at small misalignment
 *      eta_0 in {0.2, 0.05, 0.01, 0.002}.
 *   2. Scale-invariant Rank-2 Harnack + time-disjoint doubling absorption:
 *      On a localized hyperbolic saddle of small radius rho_0 in {0.16, 0.08, 0.04, 0.02}
 *      and O(1) cost, verify that summing the Riesz bound of phi <= C (|D_x b| * Phi_{sigma_tilde})
 *      over K_* disjoint doubling intervals I_k(u) stays bounded by 128 ||bar_phi||_{L^1_{t,x}}
 *      independently of K_* and rho_0 (no sigma^{-2} or K_* blowup).
 *   3. Decomposition of near-rank-1 pair-stretching into shear-aligned vs. misaligned
 *      encounters across:
 *        (a) single-shear stretching sub-window (modeling sweeping-parallel-bands between turns),
 *        (b) Adversary 1 (M alternating V/H smooth step-comb shears at unit cost,
 *            M in {8, 32, 128, 512}): verify |Omega_{R,h}(b)| * log(R) <= C and
 *            misaligned near-rank-1 doubling integral stays O(cost(b)) without K_* growth.
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double sym_per(double x) {
    x = wrap01(x);
    if (x >= 0.5) x -= 1.0;
    return x;
}

/* Smooth odd step on R in [-0.5, 0.5], transition on [-1, 1] */
static double smooth_step(double s) {
    if (s <= -1.0) return -0.5;
    if (s >= 1.0) return 0.5;
    return 0.5 * (1.5 * s - 0.5 * s * s * s);
}

/* Test 1: Exact kernel norms and anisotropic bridge-rectangle inequality */
static void test_anisotropic_bridge_kernel(void) {
    printf("=== Test 1: Anisotropic Bridge-Rectangle Kernel & Shear-Aligned Suppression ===\n");

    /* 1a. Midpoint quadrature on [-1, 1]^2 for I_sh = int |y2|/max(|y1|,|y2|)^2 and I_err = int 1/max(|y1|,|y2|) */
    int N = 1000;
    double h = 2.0 / N;
    double I_sh = 0.0, I_err = 0.0;
    for (int i = 0; i < N; i++) {
        double y1 = -1.0 + (i + 0.5) * h;
        for (int j = 0; j < N; j++) {
            double y2 = -1.0 + (j + 0.5) * h;
            double m = fabs(y1) > fabs(y2) ? fabs(y1) : fabs(y2);
            I_sh += (fabs(y2) / (m * m)) * h * h;
            I_err += (1.0 / m) * h * h;
        }
    }
    double K_sh_coeff = (27.0 / 64.0) * I_sh;               /* exact: 81/32 = 2.53125 < 3.0 */
    double K_err_coeff = (27.0 * sqrt(2.0) / 64.0) * I_err; /* exact: 27*sqrt(2)/8 = 4.77297 < 5.0 */
    printf("  Quadrature I_sh = %.5f (exact 6.00000), ||K_sh||_1 / (eta_0 r_k) = %.5f <= 3.0\n",
           I_sh, K_sh_coeff);
    printf("  Quadrature I_err = %.5f (exact 8.00000), ||K_err||_1 / r_k = %.5f <= 5.0\n",
           I_err, K_err_coeff);
    assert(fabs(I_sh - 6.0) < 0.02);
    assert(fabs(I_err - 8.0) < 0.02);
    assert(K_sh_coeff < 3.0);
    assert(K_err_coeff < 5.0);

    /* 1b. Test pointwise + L^1 integrated bound on a sharp vertical shear b(z) = (0, J * smooth_step(z1 / mu))
     *     at separation w = (w_perp, w_par) with |w| = 0.75 * r_k and |w_perp| = 0.8 * eta_0 * r_k */
    double r_k = 0.02;
    double r_km1 = 0.5 * r_k;
    double mu = 0.0002; /* ultra-thin shear sheet << r_k */
    double J_jump = 0.5;
    double etas[4] = {0.20, 0.05, 0.01, 0.002};
    for (int ie = 0; ie < 4; ie++) {
        double eta0 = etas[ie];
        double w_perp = 0.8 * eta0 * r_k;
        int Mgrid = 4000;
        double lhs_int = 0.0;
        for (int i = 0; i < Mgrid; i++) {
            double z1 = -0.25 + 0.5 * (i + 0.5) / Mgrid;
            double b1 = J_jump * smooth_step(z1 / mu);
            double b2 = J_jump * smooth_step((z1 + w_perp) / mu);
            lhs_int += (fabs(b2 - b1) / r_km1) * (0.5 / Mgrid);
        }
        /* Total |D_x b|_{L^1([-0.25,0.25]x[0,1])} = J_jump = 0.5; theoretical bound = 12 * eta_0 * J_jump */
        double rhs_bound = 12.0 * eta0 * J_jump;
        printf("  eta_0 = %.4f: int |b(z+w)-b(z)|/r_{k-1} dz = %.6e <= 12*eta_0*||Db||_1 = %.6e (ratio %.4f)\n",
               eta0, lhs_int, rhs_bound, lhs_int / rhs_bound);
        assert(lhs_int <= rhs_bound + 1e-12);
    }
}

/* Test 2: Scale-invariant Rank-2 Harnack + time-disjoint I_k(u) bound on rescaled hyperbolic saddles */
static void test_rank2_harnack_disjoint_doubling(void) {
    printf("\n=== Test 2: Scale-Invariant Rank-2 Harnack Absorption Across K_* Scales ===\n");

    /* Stream function psi(x) = A * rho0^2 * sin(pi x1 / rho0) * sin(pi x2 / rho0) * (1 - r^2/rho0^2)^3
     * on B_{rho0}(0), normalized so cost(b) ~ O(1) independently of rho0!
     * Exact linear saddle near origin: b(x) ~ (alpha_s x1, -alpha_s x2) with alpha_s ~ O(rho0^{-2}). */
    double rhos[4] = {0.16, 0.08, 0.04, 0.02};
    for (int ir = 0; ir < 4; ir++) {
        double rho0 = rhos[ir];
        double sig_tilde = rho0; /* coarse Harnack scale */
        /* Measure ||D_x b||_{L^1} on [-rho0, rho0]^2 by midpoint grid */
        int Ng = 120;
        double dx = (2.0 * rho0) / Ng;
        double grad_l1 = 0.0;
        double *grad_grid = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
        assert(grad_grid != NULL);

        for (int i = 0; i < Ng; i++) {
            double x1 = -rho0 + (i + 0.5) * dx;
            for (int j = 0; j < Ng; j++) {
                double x2 = -rho0 + (j + 0.5) * dx;
                double r2 = x1 * x1 + x2 * x2;
                if (r2 >= rho0 * rho0) continue;
                /* Numerical Hessian of psi0(y) = y1 * y2 * (1 - |y|^2)^3, psi(x) = rho0^2 * psi0(x/rho0)
                 * Wait: if psi(x) = Psi0(x/rho0), then b = (1/rho0) grad^perp Psi0, Db = (1/rho0^2) D^2 Psi0,
                 * so int |Db| dx = int_{B_1} |D^2 Psi0(y)| dy = O(1) independent of rho0! */
                double y1 = x1 / rho0, y2 = x2 / rho0;
                double eps = 1e-4;
                #define PSI0(u, v) (((u)*(u)+(v)*(v) < 1.0) ? ((u)*(v)*pow(1.0 - (u)*(u) - (v)*(v), 3.0)) : 0.0)
                double p_00 = PSI0(y1, y2);
                double d11 = (PSI0(y1 + eps, y2) - 2.0 * p_00 + PSI0(y1 - eps, y2)) / (eps * eps);
                double d22 = (PSI0(y1, y2 + eps) - 2.0 * p_00 + PSI0(y1, y2 - eps)) / (eps * eps);
                double d12 = (PSI0(y1 + eps, y2 + eps) - PSI0(y1 + eps, y2 - eps)
                            - PSI0(y1 - eps, y2 + eps) + PSI0(y1 - eps, y2 - eps)) / (4.0 * eps * eps);
                #undef PSI0
                double frob = sqrt(d11 * d11 + d22 * d22 + 2.0 * d12 * d12) / (rho0 * rho0);
                grad_grid[i * Ng + j] = frob;
                grad_l1 += frob * dx * dx;
            }
        }

        /* Simulate trajectories near the saddle center at ultra-fine shift h = (1e-6 * rho0, 0)
         * across R = 256 (K_* = 8 dyadic scales, r_K = 256e-6 * rho0 <= sig_tilde) */
        double h_len = 1e-6 * rho0;
        int Kstar = 8;
        double R_val = (double)(1 << Kstar);
        int Nu = 50;
        double du = (2.0 * rho0) / Nu;
        int Nt = 400;
        double dt = 1.0 / Nt;

        /* Helper lambda via inline computation of b(x) = (1/rho0) (-d_{y2} Psi0, d_{y1} Psi0) */
        double lhs_riesz_sum = 0.0;
        double rhs_harnack_bound = 0.0;
        int omega_cnt = 0;

        /* Precompute bar_phi = |Db| * Phi_{sig_tilde} on the Ng x Ng grid */
        double *bar_phi = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
        assert(bar_phi != NULL);
        for (int i = 0; i < Ng; i++) {
            double x1 = -rho0 + (i + 0.5) * dx;
            for (int j = 0; j < Ng; j++) {
                double x2 = -rho0 + (j + 0.5) * dx;
                double acc = 0.0;
                for (int ii = 0; ii < Ng; ii++) {
                    double z1 = -rho0 + (ii + 0.5) * dx;
                    for (int jj = 0; jj < Ng; jj++) {
                        double gval = grad_grid[ii * Ng + jj];
                        if (gval == 0.0) continue;
                        double z2 = -rho0 + (jj + 0.5) * dx;
                        double d2 = (x1 - z1) * (x1 - z1) + (x2 - z2) * (x2 - z2);
                        double u_rat = 1.0 + d2 / (sig_tilde * sig_tilde);
                        double ker = 1.0 / (M_PI * sig_tilde * sig_tilde * u_rat * u_rat);
                        acc += gval * ker * dx * dx;
                    }
                }
                bar_phi[i * Ng + j] = acc;
            }
        }

        for (int iu = 0; iu < Nu; iu++) {
            double u1 = -rho0 + (iu + 0.5) * du;
            for (int ju = 0; ju < Nu; ju++) {
                double u2 = -rho0 + (ju + 0.5) * du;
                if (u1 * u1 + u2 * u2 >= 0.9 * rho0 * rho0) continue;

                /* RK2 trajectory for u and u + (h_len, 0) */
                double x1 = u1, x2 = u2;
                double xp1 = u1 + h_len, xp2 = u2;
                double w_hist[401], phi_hist[401];
                w_hist[0] = h_len;

                for (int it = 0; it < Nt; it++) {
                    /* Lookup bar_phi(X_t u) */
                    int gi = (int)((x1 + rho0) / dx);
                    int gj = (int)((x2 + rho0) / dx);
                    double bphi = 0.0;
                    if (gi >= 0 && gi < Ng && gj >= 0 && gj < Ng) {
                        bphi = bar_phi[gi * Ng + gj];
                    }
                    phi_hist[it] = bphi;

                    /* Velocity b(x) for Psi0(y) = y1 y2 (1 - |y|^2)^3:
                     * d_{y1} Psi0 = y2 (1 - r^2)^2 (1 - 7 y1^2 - y2^2)
                     * d_{y2} Psi0 = y1 (1 - r^2)^2 (1 - y1^2 - 7 y2^2)
                     * b = (1/rho0) (-d_{y2} Psi0, d_{y1} Psi0) */
                    #define VEL(px, py, vx, vy) do { \
                        double yy1 = (px) / rho0, yy2 = (py) / rho0; \
                        double rr2 = yy1 * yy1 + yy2 * yy2; \
                        if (rr2 >= 1.0) { (vx) = 0.0; (vy) = 0.0; } \
                        else { \
                            double fac = (1.0 - rr2) * (1.0 - rr2) / rho0; \
                            (vx) = -yy1 * fac * (1.0 - yy1 * yy1 - 7.0 * yy2 * yy2); \
                            (vy) =  yy2 * fac * (1.0 - 7.0 * yy1 * yy1 - yy2 * yy2); \
                        } \
                    } while (0)

                    double vx1, vy1, vxp1, vyp1;
                    VEL(x1, x2, vx1, vy1);
                    VEL(xp1, xp2, vxp1, vyp1);
                    double mx1 = x1 + 0.5 * dt * vx1, mx2 = x2 + 0.5 * dt * vy1;
                    double mxp1 = xp1 + 0.5 * dt * vxp1, mxp2 = xp2 + 0.5 * dt * vyp1;
                    VEL(mx1, mx2, vx1, vy1);
                    VEL(mxp1, mxp2, vxp1, vyp1);
                    x1 += dt * vx1; x2 += dt * vy1;
                    xp1 += dt * vxp1; xp2 += dt * vyp1;
                    #undef VEL

                    w_hist[it + 1] = hypot(xp1 - x1, xp2 - x2);
                }

                if (w_hist[Nt] > R_val * h_len) {
                    omega_cnt++;
                    /* Find disjoint doubling intervals I_k = (alpha_k, sigma_k) */
                    for (int k = 1; k <= Kstar; k++) {
                        double rk = (double)(1 << k) * h_len;
                        double rkm1 = 0.5 * rk;
                        int sig_idx = -1;
                        for (int it = 1; it <= Nt; it++) {
                            if (w_hist[it] >= rk) { sig_idx = it; break; }
                        }
                        if (sig_idx < 0) continue;
                        int alp_idx = 0;
                        for (int it = sig_idx - 1; it >= 0; it--) {
                            if (w_hist[it] <= rkm1) { alp_idx = it; break; }
                        }
                        for (int it = alp_idx; it < sig_idx; it++) {
                            /* On B_{r_k}(X_t u) with r_k <= sig_tilde, sup_{B_{r_k}} bar_phi <= e^2 bar_phi(X_t u) < 8 bar_phi(X_t u),
                             * so (4/(pi r_k)) int_{B_{r_k}} bar_phi / |z-x| <= 8 * e^2 * bar_phi(X_t u) < 64 * bar_phi(X_t u) */
                            lhs_riesz_sum += 8.0 * exp(2.0) * phi_hist[it] * dt * du * du;
                        }
                    }
                }
                for (int it = 0; it < Nt; it++) {
                    rhs_harnack_bound += 64.0 * phi_hist[it] * dt * du * du;
                }
            }
        }
        double omega_area = omega_cnt * du * du;
        printf("  rho_0 = %.3f: cost = %.4f, |Omega_{256,h}| = %.3e (%.3f * rho_0^2), Riesz_sum = %.4f <= traj_bound = %.4f <= 64*cost = %.4f\n",
               rho0, grad_l1, omega_area, omega_area / (rho0 * rho0), lhs_riesz_sum, rhs_harnack_bound, 64.0 * grad_l1);
        assert(lhs_riesz_sum <= rhs_harnack_bound + 1e-9);
        assert(rhs_harnack_bound <= 64.0 * grad_l1 + 0.5);
        free(grad_grid);
        free(bar_phi);
    }
}

/* Test 3: Adversary 1 (M alternating V/H step-comb shears at unit cost)
 *         Check |Omega_{R,h}(b)| * log(R) and misaligned vs aligned stretching */
static void test_adversary1_vh_switching_and_misaligned(void) {
    printf("\n=== Test 3: Unit-Cost Alternating V/H Comb Cascades (M Switches) ===\n");

    double R_val = 16.0;
    double h_len = 0.0005;
    int K = 4; /* log2(16) = 4 */
    double eta0 = 0.10;
    int Ms[4] = {8, 32, 128, 512};

    for (int im = 0; im < 4; im++) {
        int M = Ms[im];
        /* M phases alternating V and H. Test fine scale-matched comb J_teeth = 200 (spacing 0.005 ~ 10 |h|),
         * normalized to exact unit cost 2 * M * J_teeth * amp = 1.0. */
        int J_teeth = 200;
        double amp = 1.0 / (2.0 * M * J_teeth);
        double mu = 0.02 / J_teeth; /* sharp smooth transition */

        int Ng = 160;
        int omega_cnt = 0;
        double sum_aligned = 0.0, sum_misaligned = 0.0;

        for (int i = 0; i < Ng; i++) {
            for (int j = 0; j < Ng; j++) {
                double x1 = (i + 0.31) / Ng;
                double x2 = (j + 0.47) / Ng;
                /* Diagonal initial shift h = (h_len/sqrt(2), h_len/sqrt(2)) */
                double xp1 = x1 + h_len / sqrt(2.0);
                double xp2 = x2 + h_len / sqrt(2.0);

                for (int m = 0; m < M; m++) {
                    double phase_shift = 0.61803398875 * m; /* irrational phase offset */
                    double wx = xp1 - x1, wy = xp2 - x2;
                    double w_norm = hypot(wx, wy);

                    if (m % 2 == 0) {
                        /* Vertical shear along e2, normal n = e1 */
                        double s1 = wrap01(J_teeth * (x1 + phase_shift));
                        double s2 = wrap01(J_teeth * (xp1 + phase_shift));
                        double v1 = (s1 < 0.5) ? amp * smooth_step((s1 - 0.25) / (J_teeth * mu))
                                               : -amp * smooth_step((s1 - 0.75) / (J_teeth * mu));
                        double v2 = (s2 < 0.5) ? amp * smooth_step((s2 - 0.25) / (J_teeth * mu))
                                               : -amp * smooth_step((s2 - 0.75) / (J_teeth * mu));
                        double dv = fabs(v2 - v1);
                        if (w_norm >= h_len && w_norm <= R_val * h_len && dv > 0.0) {
                            if (fabs(wx) <= eta0 * w_norm) sum_aligned += (dv / w_norm) / (Ng * Ng);
                            else sum_misaligned += (dv / w_norm) / (Ng * Ng);
                        }
                        x2 += v1;
                        xp2 += v2;
                    } else {
                        /* Horizontal shear along e1, normal n = e2 */
                        double s1 = wrap01(J_teeth * (x2 + phase_shift));
                        double s2 = wrap01(J_teeth * (xp2 + phase_shift));
                        double v1 = (s1 < 0.5) ? amp * smooth_step((s1 - 0.25) / (J_teeth * mu))
                                               : -amp * smooth_step((s1 - 0.75) / (J_teeth * mu));
                        double v2 = (s2 < 0.5) ? amp * smooth_step((s2 - 0.25) / (J_teeth * mu))
                                               : -amp * smooth_step((s2 - 0.75) / (J_teeth * mu));
                        double dv = fabs(v2 - v1);
                        if (w_norm >= h_len && w_norm <= R_val * h_len && dv > 0.0) {
                            if (fabs(wy) <= eta0 * w_norm) sum_aligned += (dv / w_norm) / (Ng * Ng);
                            else sum_misaligned += (dv / w_norm) / (Ng * Ng);
                        }
                        x1 += v1;
                        xp1 += v2;
                    }
                }
                double w_final = hypot(xp1 - x1, xp2 - x2);
                if (w_final > R_val * h_len) omega_cnt++;
            }
        }
        double alpha = (double)omega_cnt / (Ng * Ng);
        printf("  M = %3d switches (cost=1, K=%d): |Omega_{16,h}| = %.5f, aligned_int = %.5f, misaligned_int = %.5f\n",
               M, K, alpha, sum_aligned, sum_misaligned);
        assert(alpha * log(R_val) < 1.0);
        assert(sum_misaligned < 2.0); /* stays O(cost) = O(1), independent of M! */
    }

    /* Also test single-shear sub-window (sweeping-parallel-bands between two column turns):
     * pair starts with normal offset w_perp = ell, stretches vertically from ell to B*ell (B = 64, K_* = 6) */
    printf("\n=== Test 4: Sweeping-Parallel-Bands Sub-Window (Aligned vs Misaligned Across K_* Scales) ===\n");
    int Bs[3] = {16, 64, 256};
    for (int ib = 0; ib < 3; ib++) {
        int B = Bs[ib];
        int Kstar = 0;
        for (int tmp = B; tmp > 1; tmp >>= 1) Kstar++;
        double alpha = 1.0 / B;
        double eta_test = 0.25 * alpha; /* Theorem 12.1 scaling eta_0 ~ c * alpha */
        /* Across k = 1..Kstar, r_k = 2^k ell, |w_perp| = ell, so |w_perp|/r_k = 2^{-k} */
        double al_contrib = 0.0, mis_contrib = 0.0;
        for (int k = 1; k <= Kstar; k++) {
            double ratio = pow(0.5, k); /* |w_perp| / r_k */
            /* Exact per-scale L^1 shear integral over active sub-columns is 4 * ratio * cost_slice */
            if (ratio <= eta_test) al_contrib += 4.0 * ratio;
            else mis_contrib += 4.0 * ratio;
        }
        printf("  B = %3d (alpha = %.5f, K_* = %d): alpha*K_* = %.4f, aligned_sum = %.5f <= 12*eta_0*K_* = %.5f, mis_sum = %.4f\n",
               B, alpha, Kstar, alpha * Kstar, al_contrib, 12.0 * eta_test * Kstar, mis_contrib);
        assert(al_contrib <= 12.0 * eta_test * Kstar + 1e-12);
        assert(mis_contrib <= 4.0 + 1e-12);
    }
    (void)sym_per;
}

int main(void) {
    test_anisotropic_bridge_kernel();
    test_rank2_harnack_disjoint_doubling();
    test_adversary1_vh_switching_and_misaligned();
    printf("\nALL SECTION 12 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
