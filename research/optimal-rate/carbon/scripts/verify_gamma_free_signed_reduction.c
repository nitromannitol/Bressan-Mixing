/*
 * verify_gamma_free_signed_reduction.c
 *
 * Numerical verification for Section 16 of research.md:
 *   1. Lemma 16.1: Gamma-free two-scale local monotone-shear + phi_2-bounded
 *      projection at scale 4*r_k (combining Neon Lemma 8.2 Steps 1-2 at r = sigma
 *      with our shifted-grid Lemma 14.1), tested from pure vortex/saddle
 *      (|det U| = 0.5) down to near-rank-1 (|det U| = 1e-6) and pure shear (det U = 0)
 *      across shrinking scales r_k = sigma * 2^{-(k+5)} (zero gamma^{-5/2} and zero 2^k).
 *   2. Theorem 16.2: Explicit parameter & constant audit for the gamma-free
 *      spatial-only signed reduction across alpha in [1e-6, 1] (upgrading the
 *      conditional polynomial exponent from L^{1/52} all the way to L^{1/6}).
 *   3. Theorem 16.3: Exact projective angle-potential identity
 *      Lambda_{eta_0}(w, [n]) = log(|w| / max(eta_0 |w|, |w . n|)) in [0, log(1/eta_0)]
 *      tested on Neon Theorem 7.8 (oscillatory Stage 2 + steady Stage 3 across M)
 *      and time-modulated rotating shear sheets.
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra -Werror scripts/verify_gamma_free_signed_reduction.c -lm -o /tmp/verify_sec16 && /tmp/verify_sec16 && rm -f /tmp/verify_sec16
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static void so2_traceless_normal_form(const double U[2][2],
                                      double e_hat[2], double n_hat[2],
                                      double *s1_out, double *s2_out, double *sig2_til_out) {
    /* Step 1 of Neon Lemma 8.2: O = [e, n] in SO(2) with O^T U O = [[0, sig1*s1], [sig2*s2, 0]],
       s1 >= s2 >= 0, s1^2 + s2^2 = 1. Set e_hat = sig1 * e, n_hat = n, sig2_til = sig1 * sig2. */
    double a = U[0][0];
    double b = U[0][1];
    double c = U[1][0];
    /* q(theta) = a cos(2 theta) + 0.5*(b + c) sin(2 theta) = 0 */
    double theta0 = 0.5 * atan2(-2.0 * a, b + c);
    double e[2] = {cos(theta0), sin(theta0)};
    double n[2] = {-sin(theta0), cos(theta0)};

    double B = e[0] * (U[0][0] * n[0] + U[0][1] * n[1]) + e[1] * (U[1][0] * n[0] + U[1][1] * n[1]);
    double C = n[0] * (U[0][0] * e[0] + U[0][1] * e[1]) + n[1] * (U[1][0] * e[0] + U[1][1] * e[1]);
    if (fabs(C) > fabs(B)) {
        /* Post-multiply O by [[0, -1], [1, 0]]: (e, n) -> (n, -e), (B, C) -> (-C, -B) */
        double tmp0 = e[0], tmp1 = e[1];
        e[0] = n[0];
        e[1] = n[1];
        n[0] = -tmp0;
        n[1] = -tmp1;
        double oldB = B;
        B = -C;
        C = -oldB;
    }
    double s1 = fabs(B);
    double s2 = fabs(C);
    double sig1 = (B >= 0.0) ? 1.0 : -1.0;
    double sig2 = (C >= 0.0) ? 1.0 : -1.0;
    e_hat[0] = sig1 * e[0];
    e_hat[1] = sig1 * e[1];
    n_hat[0] = n[0];
    n_hat[1] = n[1];
    *s1_out = s1;
    *s2_out = s2;
    *sig2_til_out = sig1 * sig2;
}

static void test_lemma_16_1_gamma_free_two_scale_projection(void) {
    printf("=== Test 1: Lemma 16.1 Gamma-Free Two-Scale Projection Across Rank-2 -> Rank-1 ===\n");
    /* Test 6 values of det U: -0.499 (saddle), +0.499 (vortex), -0.10, +1e-3, -1e-6, 0.0 (pure shear) */
    const double eps_list[6] = {-0.98, 0.98, -0.20, 2e-3, -2e-6, 0.0};
    const double sigma = 0.25;

    for (int t_idx = 0; t_idx < 6; ++t_idx) {
        double eps = eps_list[t_idx];
        /* Build traceless matrix A = [[0, 1], [eps, 0]] rotated by 0.41 rad, normalized to |U|_F = 1 */
        double nf = hypot(1.0, eps);
        double A0[2][2] = {{0.0, 1.0 / nf}, {eps / nf, 0.0}};
        double ct = cos(0.41), st = sin(0.41);
        double R[2][2] = {{ct, -st}, {st, ct}};
        double U[2][2] = {{0, 0}, {0, 0}};
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                for (int p = 0; p < 2; ++p)
                    for (int q = 0; q < 2; ++q)
                        U[i][j] += R[i][p] * A0[p][q] * R[j][q];

        double detU = U[0][0] * U[1][1] - U[0][1] * U[1][0];
        double e_hat[2], n_hat[2], s1, s2, sig2_til;
        so2_traceless_normal_form(U, e_hat, n_hat, &s1, &s2, &sig2_til);

        /* Verify exact identity U = s1 e_hat (x) n_hat + sig2_til s2 n_hat (x) e_hat */
        double recon_err = 0.0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j) {
                double d = U[i][j] - (s1 * e_hat[i] * n_hat[j] + sig2_til * s2 * n_hat[i] * e_hat[j]);
                recon_err += d * d;
            }
        assert(sqrt(recon_err) < 1e-14);
        assert(s1 >= 1.0 / sqrt(2.0) - 1e-14);

        /* Build divergence-free field v on B_{2*sigma}(0) in (n_hat, e_hat) coordinates (tau = z.n_hat, xi = z.e_hat):
           If s2 == 0, add sharp shear sheet; in general:
           v(z) = (s1 * G_sharp(tau) + 0.03 * sin(6*tau)*cos(6*xi)) e_hat
                + (sig2_til * s2 * 2.0 * xi + 0.03 * cos(6*tau)*sin(6*xi)) n_hat
           Notice div v = 6*0.03*(-sin(6*tau)*sin(6*xi) + (-sin(6*tau))*(-sin(6*xi)))? Let's define via stream function!
           In (tau, xi) orthonormal coords (det[n_hat, e_hat] = +/- 1, just write stream function in (tau, xi)):
           v_n = -d_xi Psi, v_e = +d_tau Psi ensures d_tau v_n + d_xi v_e == 0 identically!
           Take Psi(tau, xi) = s1 * (0.5*tau^2 + (eps == 0.0 ? 0.002*log(cosh(tau/0.002)) : 0.0))
                             - 0.5 * sig2_til * s2 * 2.0 * xi^2
                             + 0.004 * sin(8.0 * tau) * cos(8.0 * xi).
           Then:
             d_tau v_e = Psi_{tau,tau} = s1 * (1 + sharp) - 0.256 * sin(8*tau)*cos(8*xi)
             d_xi  v_e = Psi_{tau,xi}  = -0.256 * cos(8*tau)*sin(8*xi)
             d_tau v_n = -Psi_{xi,tau} = +0.256 * cos(8*tau)*sin(8*xi)
             d_xi  v_n = -Psi_{xi,xi}  = sig2_til * s2 * 2.0 + 0.256 * sin(8*tau)*cos(8*xi).
           Notice when perturbation 0.004 -> 0, Dv = f(tau) * U where f is constant if s2 > 0, or sharp if s2 = 0!
           With phi_2(tau, xi) := 2.0 * s2 (harmonic constant matching bulk s2*f = 2*s2 when eps != 0),
           test cell error across k = 1..5 (r_k = sigma * 2^{-(k+5)})! */
        double phi2_const = (fabs(eps) > 0.0) ? (s2 * (s1 + s2) * 2.0 / 1.0) : 0.0;
        /* More precisely: for bulk linear part Dv_lin = s1*1 e_hat(x)n_hat + sig2_til*s2*2 n_hat(x)e_hat,
           f_lin = s1*1 + s2*2, so take Psi_lin = 0.5*s1*2.0*tau^2 - 0.5*sig2_til*s2*2.0*xi^2 -> f_lin = 2*(s1^2+s2^2) = 2,
           and phi2_const = 2.0 * s2! */
        phi2_const = 2.0 * s2;

        double ratios[5];
        for (int k = 1; k <= 5; ++k) {
            double rk = sigma * pow(2.0, -(k + 5)); /* rk <= sigma / 64 < sigma / 32 */
            double side = 4.0 * rk;
            enum { M = 24 };
            double ds = side / M;

            /* Evaluate on cell Q = [0.01, 0.01 + 4*rk]^2 in (tau, xi) coords */
            double a1 = 0.01, a2 = -0.015;
            double m_mass = 4.0 * M_PI * (2.0 * sigma) * (2.0 * sigma); /* upper scale reference */

            /* Compute G_Q(tau), v_e, v_n - h_Q^bd, and ||E_hat||_{L^1(Q)} on M x M grid */
            double G_Q[M];
            double tilde_G_a1 = 0.0;
            double mean_hn = 0.0;
            double E_hat_L1 = 0.0;

            double accum_G = 0.0;
            for (int i = 0; i < M; ++i) {
                double tau = a1 + (i + 0.5) * ds;
                double avg_f = 0.0;
                for (int j = 0; j < M; ++j) {
                    double xi = a2 + (j + 0.5) * ds;
                    double sharp_dd = (eps == 0.0) ? (1.0 / (0.002 * cosh(tau / 0.002) * cosh(tau / 0.002))) : 0.0;
                    double d_tau_ve = s1 * (2.0 + sharp_dd) - 0.256 * sin(8.0 * tau) * cos(8.0 * xi);
                    double d_xi_ve = -0.256 * cos(8.0 * tau) * sin(8.0 * xi);
                    double d_tau_vn = 0.256 * cos(8.0 * tau) * sin(8.0 * xi);
                    double d_xi_vn = sig2_til * s2 * 2.0 + 0.256 * sin(8.0 * tau) * cos(8.0 * xi);

                    /* <Dv, U> in (n_hat, e_hat) basis where U has (e,n)=s1, (n,e)=sig2_til*s2 */
                    double ip = s1 * d_tau_ve + sig2_til * s2 * d_xi_vn;
                    double f_val = fmax(0.0, ip);
                    avg_f += f_val / M;

                    /* E_hat = Dv - (s1*f) e_hat(x)n_hat - (sig2_til*phi2) n_hat(x)e_hat */
                    double e_nn = d_tau_vn;
                    double e_ne = d_xi_vn - sig2_til * phi2_const;
                    double e_en = d_tau_ve - s1 * f_val;
                    double e_ee = d_xi_ve;
                    E_hat_L1 += sqrt(e_nn * e_nn + e_ne * e_ne + e_en * e_en + e_ee * e_ee) * ds * ds;
                }
                G_Q[i] = accum_G + 0.5 * s1 * avg_f * ds;
                accum_G += s1 * avg_f * ds;
            }

            /* Compute tilde_G(a1) and mean of (v_n - h_Q^bd) */
            for (int j = 0; j < M; ++j) {
                double xi = a2 + (j + 0.5) * ds;
                double sharp_d = (eps == 0.0) ? tanh(a1 / 0.002) : 0.0;
                double ve_a1 = s1 * (2.0 * a1 + 0.002 * sharp_d) + 0.032 * cos(8.0 * a1) * cos(8.0 * xi);
                tilde_G_a1 += ve_a1 / M;
            }
            for (int i = 0; i < M; ++i) {
                double tau = a1 + (i + 0.5) * ds;
                for (int j = 0; j < M; ++j) {
                    double xi = a2 + (j + 0.5) * ds;
                    double vn = sig2_til * s2 * 2.0 * xi + 0.032 * sin(8.0 * tau) * sin(8.0 * xi);
                    double h_bd = sig2_til * phi2_const * (xi - a2);
                    mean_hn += (vn - h_bd) / (M * M);
                }
            }

            double cell_err_L1 = 0.0;
            for (int i = 0; i < M; ++i) {
                double tau = a1 + (i + 0.5) * ds;
                double sharp_d = (eps == 0.0) ? tanh(tau / 0.002) : 0.0;
                for (int j = 0; j < M; ++j) {
                    double xi = a2 + (j + 0.5) * ds;
                    double ve = s1 * (2.0 * tau + 0.002 * sharp_d) + 0.032 * cos(8.0 * tau) * cos(8.0 * xi);
                    double vn = sig2_til * s2 * 2.0 * xi + 0.032 * sin(8.0 * tau) * sin(8.0 * xi);
                    double ve_mod = tilde_G_a1 + G_Q[i];
                    double vn_mod = mean_hn + sig2_til * phi2_const * (xi - a2);
                    cell_err_L1 += hypot(ve - ve_mod, vn - vn_mod) * ds * ds;
                }
            }
            double bound_rhs = 14.0 * rk * E_hat_L1 + 1456.0 * pow(rk, 4.0) * m_mass / pow(sigma, 3.0);
            ratios[k - 1] = cell_err_L1 / bound_rhs;
            assert(cell_err_L1 <= bound_rhs);
        }
        printf("  det U = %+9.6f (s1=%.4f, s2=%.4f): err/RHS across k=1..5 = {%.4f, %.4f, %.4f, %.4f, %.4f} <= 1\n",
               detU, s1, s2, ratios[0], ratios[1], ratios[2], ratios[3], ratios[4]);
    }
}

static void test_theorem_16_2_explicit_constants(void) {
    printf("=== Test 2: Theorem 16.2 Gamma-Free Constant & Scale-Exponent Audit ===\n");
    const double alphas[5] = {1.0, 0.1, 0.01, 1e-4, 1e-6};
    for (int a_i = 0; a_i < 5; ++a_i) {
        double alpha = alphas[a_i];
        double M0 = 200.0 / alpha;
        double eta0 = 1e-3 * alpha;
        double K_star = ceil(2e6 / alpha);
        double log_Lambda0 = fmax(100.0, log(400.0 * K_star / alpha));
        double beta = 2.0 * sqrt(log_Lambda0);
        double c0 = fmin(1.0 / 32.0, 1.0 / (30.0 * beta));
        double log_J = 60.0 * log(10.0) + 4.0 * log(1.0 / alpha);

        assert(beta >= 20.0);
        assert((5.0 * beta + 16.25) / 3.0 + log(2.0) < 0.4 * log_Lambda0);
        assert(c0 == 1.0 / (30.0 * beta));

        double t_sub = 8.0 / M0;
        double t_tail = 16.0 * K_star * exp(-log_Lambda0);
        double t_bd = 66000.0;
        double t_align = 29.0 * eta0 * K_star;
        double t_zero = exp(log(64.0 * K_star) - log_J);
        double log_t_res = log(4e8 * K_star) + 0.4 * log_Lambda0 - 0.45 * log_J;
        double t_res = exp(log_t_res);

        double B_tot = t_sub + t_tail + t_zero + t_bd + t_align + t_res;
        double target_cap = 0.25 * alpha * K_star;
        assert(B_tot < target_cap);

        /* Check 2 * J * K_* <= 5 * 10^{66} * alpha^{-5} */
        double log_2JK = log(2.0) + log_J + log(K_star);
        double log_cap = log(5.0) + 66.0 * log(10.0) + 5.0 * log(1.0 / alpha);
        assert(log_2JK < log_cap);

        printf("  alpha = %.0e: B_no_gamma / (alpha K_*) = %.4f < 0.25, log10(2JK_*/alpha^{-5}) = %.2f < 66.70 (PASS)\n",
               alpha, B_tot / (alpha * K_star), (log_2JK - 5.0 * log(1.0 / alpha)) / log(10.0));
    }
}

static double lambda_eta0(double w0, double w1, double n0, double n1, double eta0) {
    double wn = fabs(w0 * n0 + w1 * n1);
    double wnorm = hypot(w0, w1);
    return log(wnorm / fmax(eta0 * wnorm, wn));
}

static void test_theorem_16_3_projective_angle_potential_identity(void) {
    printf("=== Test 3: Theorem 16.3 Projective Angle-Potential Identity ===\n");
    const double eta0 = 0.02;
    const double cap = log(1.0 / eta0);

    /* (a) Neon Theorem 7.8 oscillatory Stage 2 + steady Stage 3 across M in {50, 200, 800}:
       w_1(t) == 2*x1, dw_2/dt = 0.5*sin(6*pi*M*(t-1/3)) on [1/3, 2/3], and +3/8 on [2/3, 1].
       Projective normal [e_1] is constant (0 switches)! */
    const int Ms[3] = {50, 200, 800};
    for (int m_i = 0; m_i < 3; ++m_i) {
        int M = Ms[m_i];
        const int Nsteps = 200000;
        double t0 = 1.0 / 3.0, t1 = 1.0;
        double dt = (t1 - t0) / Nsteps;
        double w0 = 1e-4, w1 = 0.12 * 1e-4; /* Stage 1.5 exit state at scale r_k ~ 1e-4 */
        double n0 = 1.0, n1 = 0.0;          /* [e_1] */

        double lam_init = lambda_eta0(w0, w1, n0, n1, eta0);
        double mis_signed_int = 0.0;
        const double w1_thresh = fabs(w0) * sqrt(1.0 / (eta0 * eta0) - 1.0);
        for (int s = 0; s < Nsteps; ++s) {
            double ta = t0 + s * dt;
            double tb = ta + dt;
            /* Exact w1(t) on Stage 2 and Stage 3 so we test the analytical identity cleanly */
            double w1_next;
            if (tb <= 2.0 / 3.0) {
                w1_next = w1 + (cos(6.0 * M_PI * M * (ta - 1.0 / 3.0)) - cos(6.0 * M_PI * M * (tb - 1.0 / 3.0))) / (12.0 * M_PI * M);
            } else if (ta >= 2.0 / 3.0) {
                w1_next = w1 + 0.375 * dt;
            } else {
                double tm = 2.0 / 3.0;
                double w1_m = w1 + (cos(6.0 * M_PI * M * (ta - 1.0 / 3.0)) - 1.0) / (12.0 * M_PI * M);
                w1_next = w1_m + 0.375 * (tb - tm);
            }
            /* Integrate (w1 * dw1/dt) / (w0^2 + w1^2) over [ta, tb] on {|w1| < w1_thresh} via 2-pt Gauss,
               splitting at |w1| = w1_thresh if crossed on Stage 3 */
            double seg_t[3] = {ta, tb, tb};
            double seg_w[3] = {w1, w1_next, w1_next};
            int nseg = 1;
            if (ta >= 2.0 / 3.0 && ((fabs(w1) < w1_thresh && fabs(w1_next) > w1_thresh) ||
                                    (fabs(w1) > w1_thresh && fabs(w1_next) < w1_thresh))) {
                double target = (w1 >= 0.0) ? w1_thresh : -w1_thresh;
                double tc = ta + (target - w1) / 0.375;
                seg_t[1] = tc;
                seg_t[2] = tb;
                seg_w[1] = target;
                seg_w[2] = w1_next;
                nseg = 2;
            }
            const double gp[2] = {0.5 - 0.5 / sqrt(3.0), 0.5 + 0.5 / sqrt(3.0)};
            for (int sg = 0; sg < nseg; ++sg) {
                double sa = seg_t[sg], sb = seg_t[sg + 1], hdt = sb - sa;
                for (int q = 0; q < 2; ++q) {
                    double tq = sa + gp[q] * hdt;
                    double vq = (tq < 2.0 / 3.0) ? (0.5 * sin(6.0 * M_PI * M * (tq - 1.0 / 3.0))) : 0.375;
                    double w1q;
                    if (tq <= 2.0 / 3.0 && sa <= 2.0 / 3.0) {
                        w1q = seg_w[sg] + (cos(6.0 * M_PI * M * (sa - 1.0 / 3.0)) - cos(6.0 * M_PI * M * (tq - 1.0 / 3.0))) / (12.0 * M_PI * M);
                    } else {
                        w1q = seg_w[sg] + 0.375 * (tq - sa);
                    }
                    double wnorm2 = w0 * w0 + w1q * w1q;
                    if (fabs(w0) > eta0 * sqrt(wnorm2)) {
                        mis_signed_int += 0.5 * hdt * (w1q * vq) / wnorm2;
                    }
                }
            }
            w1 = w1_next;
        }
        double lam_final = lambda_eta0(w0, w1, n0, n1, eta0);
        double id_err = fabs(mis_signed_int - (lam_final - lam_init));
        printf("  Thm 7.8 (M=%3d): mis_signed_int = %.6f, Delta Lambda = %.6f, |err| = %.2e <= %.4f = log(1/eta0)\n",
               M, mis_signed_int, lam_final - lam_init, id_err, cap);
        assert(id_err < 1e-9);
        assert(mis_signed_int <= cap + 1e-9);
    }

    /* (b) Smoothly rotating + sign-oscillating shear sheet n(t) = (-sin(Omega t), cos(Omega t)),
       e(t) = (cos(Omega t), sin(Omega t)): verify mis_signed_int <= log(1/eta0) + |Omega|/eta0 */
    const double Omegas[3] = {1.0, 4.0, 16.0};
    for (int o_i = 0; o_i < 3; ++o_i) {
        double Omega = Omegas[o_i];
        const int Nsteps = 200000;
        double dt = 1.0 / Nsteps;
        double w0 = 1e-3, w1 = 0.4e-3;
        double mis_signed_int = 0.0;
        for (int s = 0; s < Nsteps; ++s) {
            double t = (s + 0.5) * dt;
            double e0 = cos(Omega * t), e1 = sin(Omega * t);
            double n0 = -sin(Omega * t), n1 = cos(Omega * t);
            double amp = 2.5 * sin(23.0 * t); /* rapid sign reversals + strong amplitude */
            double dw0 = amp * e0, dw1 = amp * e1;

            double w0_mid = w0 + 0.5 * dt * dw0;
            double w1_mid = w1 + 0.5 * dt * dw1;
            double wnorm_mid = hypot(w0_mid, w1_mid);
            double wn_mid = fabs(w0_mid * n0 + w1_mid * n1);
            if (wn_mid > eta0 * wnorm_mid) {
                double we_mid = w0_mid * e0 + w1_mid * e1;
                mis_signed_int += (we_mid * amp) / (wnorm_mid * wnorm_mid) * dt;
            }
            w0 += dt * dw0;
            w1 += dt * dw1;
        }
        double bound = cap + Omega / eta0;
        printf("  Rotating oscillating sheet (Omega=%4.1f): mis_signed_int = %8.4f <= %8.4f = log(1/eta0) + Omega/eta0\n",
               Omega, mis_signed_int, bound);
        assert(mis_signed_int <= bound + 1e-6);
    }
}

int main(void) {
    test_lemma_16_1_gamma_free_two_scale_projection();
    test_theorem_16_2_explicit_constants();
    test_theorem_16_3_projective_angle_potential_identity();
    printf("ALL SECTION 16 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
