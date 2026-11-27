#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *msg) {
    if (cond) {
        g_pass++;
    } else {
        fprintf(stderr, "FAIL: %s\n", msg);
        g_fail++;
    }
}

/* Smooth radial mollifier phi(r) with support in |y| < 1 and int phi = 1.
 * Exact parabolic bump phi_0(r) = (2/pi)(1 - r^2)_+ has C_phi0 = 16/(3*pi) = 1.69765.
 * To verify the smooth compactly supported version, we use a C^infty bump closely
 * matching phi_0 via mollified parabolic profile on B_1(0). */
static double phi0_parabolic(double r) {
    if (r >= 1.0) return 0.0;
    return (2.0 / M_PI) * (1.0 - r * r);
}

/* Smooth C^infty radial mollifier on B_1(0) obtained by smoothing (1 - (r/0.99)^2)_+
 * via a tiny Gaussian/bump approximation, or directly using a C^infty compact bump:
 * phi_s(r) = Z^{-1} * (1 - r^2)^2 * exp(-0.02 / (1 - r^2)) for r < 1 (actually let's check
 * a clean explicit C^infty compactly supported mollifier whose ||d_1 phi||_{L^1} < 2!). */
static double smooth_bump_raw(double r) {
    if (r >= 1.0) return 0.0;
    double u = 1.0 - r * r;
    /* u * exp(-0.01 / u) is C_c^infty(B_1(0)) and very close to (1 - r^2)_+ */
    return u * exp(-0.01 / u);
}

static double smooth_bump_d1_raw(double x, double y) {
    double r2 = x * x + y * y;
    if (r2 >= 1.0) return 0.0;
    double u = 1.0 - r2;
    /* d/du [u * exp(-0.01/u)] = (1 + 0.01/u) * exp(-0.01/u); du/dx = -2x */
    return (-2.0 * x) * (1.0 + 0.01 / u) * exp(-0.01 / u);
}

static double g_phi_Z = 1.0;

static void init_mollifier(void) {
    int Nr = 4000;
    double dr = 1.0 / Nr;
    double sum = 0.0;
    for (int i = 0; i < Nr; i++) {
        double r = (i + 0.5) * dr;
        sum += smooth_bump_raw(r) * 2.0 * M_PI * r * dr;
    }
    g_phi_Z = sum;
}

static double phi_smooth(double x, double y) {
    double r = hypot(x, y);
    return smooth_bump_raw(r) / g_phi_Z;
}

static double phi_smooth_d1(double x, double y) {
    return smooth_bump_d1_raw(x, y) / g_phi_Z;
}

/* =========================================================================
 * TEST 1: Theorem 24.1 Part 1 — Zero-C^2 Flat-Sheet L^1 Straightening
 * (micro-wiggly curves, multi-arc levels, rotated direction, adjacent-square coherence)
 * ========================================================================= */
static void test1_flat_sheet_straightening(void) {
    printf("=== Test 1: Theorem 24.1 Part 1 (Flat-Sheet L^1 Straightening & Coherence) ===\n");
    const double R = 1.0;
    const double eps0 = 0.02; /* strip half-width eps0 * R */
    const int N = 160;
    const double h = R / N;
    const double dA = h * h;

    /* Part 1A: High-frequency micro-wiggly smooth function f(x,y) = sin(2*pi*k_arc*(y + amp*sin(omega*x)))
     * All level curves lie in strips |y - eta_r| <= amp <= eps0 * R!
     * Test increasing frequency omega (blowing up C^2 norm by 100x) and multi-arc k_arc in {1, 3}. */
    double omegas[3] = {8.0 * M_PI, 24.0 * M_PI, 64.0 * M_PI};
    int karcs[2] = {1, 3};
    double max_ratio_aligned = 0.0;

    for (int ki = 0; ki < 2; ki++) {
        int k_arc = karcs[ki];
        for (int oi = 0; oi < 3; oi++) {
            double omega = omegas[oi];
            double amp = 0.9 * eps0 * R; /* strictly inside strip half-width eps0 * R */

            /* Compute ||f - bar_f(y)||_{L^1(Q)} where Q = [-R/2, R/2]^2 */
            double err_L1 = 0.0;
            for (int iy = 0; iy < N; iy++) {
                double y = -0.5 * R + (iy + 0.5) * h;
                double mean_x = 0.0;
                for (int ix = 0; ix < N; ix++) {
                    double x = -0.5 * R + (ix + 0.5) * h;
                    mean_x += sin(2.0 * M_PI * k_arc * (y + amp * sin(omega * x)));
                }
                mean_x /= N;
                for (int ix = 0; ix < N; ix++) {
                    double x = -0.5 * R + (ix + 0.5) * h;
                    double val = sin(2.0 * M_PI * k_arc * (y + amp * sin(omega * x)));
                    err_L1 += fabs(val - mean_x) * dA;
                }
            }

            /* Compute ||grad f||_{L^1(2Q)} where 2Q = [-R, R]^2 */
            int N2 = 2 * N;
            double grad_L1_2Q = 0.0;
            for (int iy = 0; iy < N2; iy++) {
                double y = -R + (iy + 0.5) * h;
                for (int ix = 0; ix < N2; ix++) {
                    double x = -R + (ix + 0.5) * h;
                    double c = 2.0 * M_PI * k_arc * cos(2.0 * M_PI * k_arc * (y + amp * sin(omega * x)));
                    double fx = c * amp * omega * cos(omega * x);
                    double fy = c;
                    grad_L1_2Q += hypot(fx, fy) * dA;
                }
            }

            double rhs = sqrt(2.0) * eps0 * R * grad_L1_2Q;
            double ratio = err_L1 / rhs;
            if (ratio > max_ratio_aligned) max_ratio_aligned = ratio;
            printf("  k_arc=%d omega/pi=%.0f: err_L1=%.6f rhs=%.6f ratio=%.5f\n",
                   k_arc, omega / M_PI, err_L1, rhs, ratio);
            check(err_L1 > 1e-4, "Test1A non-vacuous err_L1");
            check(ratio <= 1.0, "Test1A eq (24.1) aligned bound");
        }
    }

    /* Part 1B: Rotated direction e_tilde at angles theta in {5 deg, 15 deg} */
    double angles_deg[2] = {5.0, 15.0};
    double max_ratio_rot = 0.0;
    for (int ai = 0; ai < 2; ai++) {
        double th = angles_deg[ai] * M_PI / 180.0;
        double e_tx = cos(th), e_ty = sin(th);
        double nu_tx = -sin(th), nu_ty = cos(th);
        double amp = 0.8 * eps0 * R;
        double omega = 12.0 * M_PI;

        /* Bin slices along eta = x*nu_tx + y*nu_ty in [-sqrt(2)/2*R, sqrt(2)/2*R] */
        const int Neta = 240;
        double eta_max = 0.5 * sqrt(2.0) * R;
        double deta = 2.0 * eta_max / Neta;
        double err_L1 = 0.0;

        for (int ie = 0; ie < Neta; ie++) {
            double eta = -eta_max + (ie + 0.5) * deta;
            /* Sample line segment Q_eta = {xi*e_t + eta*nu_t in [-R/2, R/2]^2} */
            int Nxi = 240;
            double dxi = sqrt(2.0) * R / Nxi;
            double sum_f = 0.0;
            int cnt = 0;
            for (int ixi = 0; ixi < Nxi; ixi++) {
                double xi = -0.5 * sqrt(2.0) * R + (ixi + 0.5) * dxi;
                double x = xi * e_tx + eta * nu_tx;
                double y = xi * e_ty + eta * nu_ty;
                if (fabs(x) <= 0.5 * R && fabs(y) <= 0.5 * R) {
                    sum_f += sin(2.0 * M_PI * 2.0 * (y + amp * sin(omega * x)));
                    cnt++;
                }
            }
            if (cnt == 0) continue;
            double mean_slice = sum_f / cnt;
            for (int ixi = 0; ixi < Nxi; ixi++) {
                double xi = -0.5 * sqrt(2.0) * R + (ixi + 0.5) * dxi;
                double x = xi * e_tx + eta * nu_tx;
                double y = xi * e_ty + eta * nu_ty;
                if (fabs(x) <= 0.5 * R && fabs(y) <= 0.5 * R) {
                    double val = sin(2.0 * M_PI * 2.0 * (y + amp * sin(omega * x)));
                    err_L1 += fabs(val - mean_slice) * dxi * deta;
                }
            }
        }

        /* ||grad f||_{L^1(2Q)} */
        int N2 = 2 * N;
        double grad_L1_2Q = 0.0;
        for (int iy = 0; iy < N2; iy++) {
            double y = -R + (iy + 0.5) * h;
            for (int ix = 0; ix < N2; ix++) {
                double x = -R + (ix + 0.5) * h;
                double c = 4.0 * M_PI * cos(4.0 * M_PI * (y + amp * sin(omega * x)));
                grad_L1_2Q += hypot(c * amp * omega * cos(omega * x), c) * dA;
            }
        }
        double eps_tilde = eps0 + 0.5 * sqrt(2.0) * sin(th);
        double rhs = sqrt(2.0) * eps_tilde * R * grad_L1_2Q;
        double ratio = err_L1 / rhs;
        if (ratio > max_ratio_rot) max_ratio_rot = ratio;
        printf("  rotated theta=%.0f deg: err_L1=%.6f rhs=%.6f ratio=%.5f\n",
               angles_deg[ai], err_L1, rhs, ratio);
        check(err_L1 > 1e-3 && ratio <= 1.0, "Test1B rotated eq (24.1) bound");
    }

    /* Part 1C: Adjacent-square direction coherence (24.2): verify disjoint straight lines
     * hitting Q1=[-1/2,1/2]^2 and Q2=[1/2,3/2]x[1/2,3/2] (d_infty=1, d_2=sqrt(2)) inside W'=[-(M-4)/2,(M-4)/2]^2
     * satisfy max sin(theta) <= 14/M across M in {32, 64, 128}. */
    int Ms[3] = {32, 64, 128};
    for (int mi = 0; mi < 3; mi++) {
        int M = Ms[mi];
        double halfW = 0.5 * (M - 4);
        /* Check analytic inequalities of Part 1(b) proof */
        double s_thresh = 14.0 / M;
        double r_inter = (0.87 + 2.29) / s_thresh;
        double a_min = sqrt(halfW * halfW - 0.87 * 0.87);
        double sep = a_min * s_thresh - (0.87 + 2.22);
        check(r_inter < halfW, "Test1C S1 cap S2 strictly inside W'");
        check(sep > 1.0 / 16.0, "Test1C strict sign separation > 1/K");

        /* Direct brute-force max sin(theta) for disjoint lines hitting Q1 and Q2 inside W' */
        double max_disj_sin = 0.0;
        for (int i1 = 0; i1 < 60; i1++) {
            double t1 = (i1 * M_PI) / 60.0;
            double n1x = -sin(t1), n1y = cos(t1);
            double d1max = 0.5 * (fabs(n1x) + fabs(n1y));
            for (int i2 = 0; i2 < 60; i2++) {
                double t2 = (i2 * M_PI) / 60.0;
                double s12 = fabs(sin(t1 - t2));
                if (s12 <= max_disj_sin) continue;
                double n2x = -sin(t2), n2y = cos(t2);
                /* Line 2 hits Q2 centered at (1, 1) */
                double d2_center = 1.0 * n2x + 1.0 * n2y;
                double d2_rad = 0.5 * (fabs(n2x) + fabs(n2y));
                /* Test extreme offsets d1 = +/- d1max, d2 = d2_center +/- d2_rad */
                int found_disjoint = 0;
                for (int sgn1 = -1; sgn1 <= 1; sgn1 += 2) {
                    for (int sgn2 = -1; sgn2 <= 1; sgn2 += 2) {
                        double d1 = sgn1 * d1max;
                        double d2 = d2_center + sgn2 * d2_rad;
                        double det = n1x * n2y - n1y * n2x;
                        if (fabs(det) < 1e-12) continue;
                        double ix = (d1 * n2y - d2 * n1y) / det;
                        double iy = (n1x * d2 - n2x * d1) / det;
                        if (fmax(fabs(ix), fabs(iy)) >= halfW) {
                            found_disjoint = 1;
                        }
                    }
                }
                if (found_disjoint && s12 > max_disj_sin) max_disj_sin = s12;
            }
        }
        printf("  M=%3d: r_inter/halfW=%.4f sep=%.3f max_disj_sin=%.5f <= 14/M=%.5f\n",
               M, r_inter / halfW, sep, max_disj_sin, s_thresh);
        check(max_disj_sin <= s_thresh, "Test1C max disjoint sin(theta) <= 14/M");
    }
    printf("  Test 1 summary: max_ratio_aligned=%.5f max_ratio_rot=%.5f\n",
           max_ratio_aligned, max_ratio_rot);
}

/* =========================================================================
 * TEST 2: Theorem 24.1 Part 2 — Radial Mollifier C_phi <= 2 & Mollified
 * Tangential-Derivative Bridge (24.3)-(24.4) into Theorem 20.2(2)(c)
 * ========================================================================= */

/* Divergence-free stream function psi(x, y):
 * Crossed quadratic saddle + small wavy perturbation + localized short-loop bubble. */
typedef struct {
    double e1x, e1y, e2x, e2y;
    double nu1x, nu1y, nu2x, nu2y;
    double sigma;
    double gamma_val;
    double wig_amp;
    double wig_freq;
    double bub_amp;
    double bub_rad;
} TestFlow;

static void eval_flow_B(const TestFlow *tf, double x, double y,
                        double *b1, double *b2,
                        double *b1x, double *b1y, double *b2x, double *b2y) {
    /* Exact divergence-free affine saddle with b1 linear in z.nu1 and b2 linear in z.nu2:
     * b_aff = ( (gamma/(sigma*nu1x)) * (z.nu1),  -(gamma/(sigma*nu2y)) * (z.nu2) )
     * Check: div b_aff = gamma/sigma - gamma/sigma = 0! */
    double a1 = tf->gamma_val / (tf->sigma * tf->nu1x);
    double a2 = -tf->gamma_val / (tf->sigma * tf->nu2y);
    double znu1 = x * tf->nu1x + y * tf->nu1y;
    double znu2 = x * tf->nu2x + y * tf->nu2y;

    double v1 = a1 * znu1;
    double v2 = a2 * znu2;
    double v1x = a1 * tf->nu1x, v1y = a1 * tf->nu1y;
    double v2x = a2 * tf->nu2x, v2y = a2 * tf->nu2y;

    /* Add smooth divergence-free wavy perturbation psi_w(x,y) = wig_amp * sin(w*x)*sin(w*y) / w */
    if (tf->wig_amp != 0.0) {
        double w = tf->wig_freq;
        double sx = sin(w * x), cx = cos(w * x);
        double sy = sin(w * y), cy = cos(w * y);
        /* b_w = (-d_y psi_w, d_x psi_w) = (-A*sx*cy, A*cx*sy) */
        v1 += -tf->wig_amp * sx * cy;
        v2 +=  tf->wig_amp * cx * sy;
        v1x += -tf->wig_amp * w * cx * cy;
        v1y +=  tf->wig_amp * w * sx * sy;
        v2x += -tf->wig_amp * w * sx * sy;
        v2y +=  tf->wig_amp * w * cx * cy;
    }

    /* Add localized compactly-supported divergence-free bubble centered at (0.12, -0.08) */
    if (tf->bub_amp != 0.0) {
        double dx = x - 0.12, dy = y + 0.08;
        double r2 = dx * dx + dy * dy;
        double br2 = tf->bub_rad * tf->bub_rad;
        if (r2 < br2) {
            double s = r2 / br2;
            double e = exp(-1.0 / (1.0 - s));
            /* psi_b = bub_amp * (1 - s)^2 * e -> let's use simple C^2 polynomial (1 - s)^3! */
            (void)e;
            double u = 1.0 - s;
            double dpsi_dr2 = tf->bub_amp * (-3.0 * u * u) / br2;
            double d2psi_d2r2 = tf->bub_amp * (6.0 * u) / (br2 * br2);
            /* psi_x = 2*dx*dpsi_dr2, psi_y = 2*dy*dpsi_dr2
             * b1 = -psi_y = -2*dy*dpsi_dr2, b2 = psi_x = 2*dx*dpsi_dr2 */
            v1 += -2.0 * dy * dpsi_dr2;
            v2 +=  2.0 * dx * dpsi_dr2;
            v1x += -4.0 * dx * dy * d2psi_d2r2;
            v1y += -2.0 * dpsi_dr2 - 4.0 * dy * dy * d2psi_d2r2;
            v2x +=  2.0 * dpsi_dr2 + 4.0 * dx * dx * d2psi_d2r2;
            v2y +=  4.0 * dx * dy * d2psi_d2r2;
        }
    }

    *b1 = v1; *b2 = v2;
    if (b1x) *b1x = v1x;
    if (b1y) *b1y = v1y;
    if (b2x) *b2x = v2x;
    if (b2y) *b2y = v2y;
}

static void test2_mollified_bridge(void) {
    printf("=== Test 2: Theorem 24.1 Part 2 (C_phi <= 2 & Mollified Bridge eqs. 24.3-24.4) ===\n");
    /* 2A: Verify exact C_phi0 = 16/(3*pi) and smooth C_phi <= 2 */
    int Mgrid = 200;
    double h = 2.0 / Mgrid;
    double int_phi = 0.0, c_phi_smooth = 0.0, int_phi0 = 0.0;
    for (int iy = 0; iy < Mgrid; iy++) {
        double y = -1.0 + (iy + 0.5) * h;
        for (int ix = 0; ix < Mgrid; ix++) {
            double x = -1.0 + (ix + 0.5) * h;
            int_phi += phi_smooth(x, y) * h * h;
            c_phi_smooth += fabs(phi_smooth_d1(x, y)) * h * h;
            int_phi0 += phi0_parabolic(hypot(x, y)) * h * h;
        }
    }
    printf("  int_phi0=%.6f int_phi_smooth=%.6f C_phi_smooth=%.6f <= 2.0 (16/(3*pi)=%.6f)\n",
           int_phi0, int_phi, c_phi_smooth, 16.0 / (3.0 * M_PI));
    check(fabs(int_phi - 1.0) < 2e-3, "Test2A smooth mollifier integral == 1");
    check(c_phi_smooth < 2.0, "Test2A C_phi <= 2.0");

    /* 2B: Test eq. (24.3) and (24.4) on generic crossed angle (|sigma|=0.8) and nearly parallel (|sigma|=0.12) */
    double th1_list[2] = {0.4, 0.5};
    double th2_list[2] = {1.327, 0.6203}; /* sin(th2 - th1) ~ 0.80 and ~ 0.12 */
    double delta0_list[2] = {0.06, 0.12};

    for (int ci = 0; ci < 2; ci++) {
        TestFlow tf;
        tf.e1x = cos(th1_list[ci]); tf.e1y = sin(th1_list[ci]);
        tf.e2x = cos(th2_list[ci]); tf.e2y = sin(th2_list[ci]);
        tf.nu1x = -tf.e1y; tf.nu1y = tf.e1x;
        tf.nu2x = -tf.e2y; tf.nu2y = tf.e2x;
        tf.sigma = tf.e1x * tf.e2y - tf.e1y * tf.e2x;
        tf.gamma_val = 0.8;
        tf.wig_amp = 0.015;
        tf.wig_freq = 10.0;
        tf.bub_amp = 0.0005;
        tf.bub_rad = 0.08;

        double R = 1.0;
        /* Compute ||Db||_{L^1(2Q)} and ||grad b_i||_{L^1(Q)} */
        double db_L1_2Q = 0.0, gb1_L1_Q = 0.0, gb2_L1_Q = 0.0;
        int Ng = 120;
        double hg = 2.0 * R / Ng;
        for (int iy = 0; iy < Ng; iy++) {
            double y = -R + (iy + 0.5) * hg;
            for (int ix = 0; ix < Ng; ix++) {
                double x = -R + (ix + 0.5) * hg;
                double b1, b2, b1x, b1y, b2x, b2y;
                eval_flow_B(&tf, x, y, &b1, &b2, &b1x, &b1y, &b2x, &b2y);
                double frob = sqrt(b1x*b1x + b1y*b1y + b2x*b2x + b2y*b2y);
                db_L1_2Q += frob * hg * hg;
                if (fabs(x) <= 0.5 * R && fabs(y) <= 0.5 * R) {
                    gb1_L1_Q += hypot(b1x, b1y) * hg * hg;
                    gb2_L1_Q += hypot(b2x, b2y) * hg * hg;
                }
            }
        }

        /* Compute L^1(Q) straight-sheet errors ||b_i - b_{i,Q}^{str}||_{L^1(Q)} directly */
        double str_err[2] = {0.0, 0.0};
        for (int comp = 0; comp < 2; comp++) {
            double ex = (comp == 0) ? tf.e1x : tf.e2x;
            double ey = (comp == 0) ? tf.e1y : tf.e2y;
            double nux = (comp == 0) ? tf.nu1x : tf.nu2x;
            double nuy = (comp == 0) ? tf.nu1y : tf.nu2y;
            int Neta = 140, Nxi = 140;
            double emax = 0.5 * sqrt(2.0) * R;
            double deta = 2.0 * emax / Neta, dxi = 2.0 * emax / Nxi;
            for (int ie = 0; ie < Neta; ie++) {
                double eta = -emax + (ie + 0.5) * deta;
                double sumv = 0.0;
                int cnt = 0;
                for (int ix = 0; ix < Nxi; ix++) {
                    double xi = -emax + (ix + 0.5) * dxi;
                    double x = xi * ex + eta * nux, y = xi * ey + eta * nuy;
                    if (fabs(x) <= 0.5 * R && fabs(y) <= 0.5 * R) {
                        double b1, b2;
                        eval_flow_B(&tf, x, y, &b1, &b2, NULL, NULL, NULL, NULL);
                        sumv += (comp == 0) ? b1 : b2;
                        cnt++;
                    }
                }
                if (cnt == 0) continue;
                double mv = sumv / cnt;
                for (int ix = 0; ix < Nxi; ix++) {
                    double xi = -emax + (ix + 0.5) * dxi;
                    double x = xi * ex + eta * nux, y = xi * ey + eta * nuy;
                    if (fabs(x) <= 0.5 * R && fabs(y) <= 0.5 * R) {
                        double b1, b2;
                        eval_flow_B(&tf, x, y, &b1, &b2, NULL, NULL, NULL, NULL);
                        double v = (comp == 0) ? b1 : b2;
                        str_err[comp] += fabs(v - mv) * dxi * deta;
                    }
                }
            }
        }

        for (int di = 0; di < 2; di++) {
            double delta0 = delta0_list[di];
            double rho = delta0 * R;
            double Rp = (1.0 - 2.0 * delta0) * R;
            double L = 0.5 * Rp;

            /* Evaluate b^{(rho)}, partial_{e1} b1^{(rho)}, partial_{e2} b2^{(rho)} on Q' and P' */
            int Nk = 16; /* kernel quadrature per axis */
            double hk = 2.0 / Nk;
            double wker[16][16], dxker[16][16], dyker[16][16];
            double wsum = 0.0;
            for (int ky = 0; ky < Nk; ky++) {
                double yy = -1.0 + (ky + 0.5) * hk;
                for (int kx = 0; kx < Nk; kx++) {
                    double xx = -1.0 + (kx + 0.5) * hk;
                    wker[ky][kx] = phi_smooth(xx, yy) * hk * hk;
                    dxker[ky][kx] = phi_smooth_d1(xx, yy) * hk * hk;
                    dyker[ky][kx] = phi_smooth_d1(yy, xx) * hk * hk;
                    wsum += wker[ky][kx];
                }
            }
            for (int ky = 0; ky < Nk; ky++)
                for (int kx = 0; kx < Nk; kx++) {
                    wker[ky][kx] /= wsum;
                    dxker[ky][kx] /= wsum;
                    dyker[ky][kx] /= wsum;
                }

            /* 1) Check ||d_{e1} b1^{(rho)}||_{L^1(Q')} <= (C_phi/rho) * str_err[0]
             *    and ||b1 - b1^{(rho)}||_{L^1(Q')} <= rho * ||grad b1||_{L^1(Q)} */
            int Nq = 36;
            double hq = Rp / Nq;
            double de1_Q = 0.0, de2_Q = 0.0, moll_err1 = 0.0, moll_err2 = 0.0;
            for (int iy = 0; iy < Nq; iy++) {
                double y = -0.5 * Rp + (iy + 0.5) * hq;
                for (int ix = 0; ix < Nq; ix++) {
                    double x = -0.5 * Rp + (ix + 0.5) * hq;
                    double b1_0, b2_0;
                    eval_flow_B(&tf, x, y, &b1_0, &b2_0, NULL, NULL, NULL, NULL);
                    double b1m = 0.0, b2m = 0.0, d1e1 = 0.0, d2e2 = 0.0;
                    for (int ky = 0; ky < Nk; ky++) {
                        double py = -1.0 + (ky + 0.5) * hk;
                        for (int kx = 0; kx < Nk; kx++) {
                            double px = -1.0 + (kx + 0.5) * hk;
                            if (wker[ky][kx] == 0.0 && dxker[ky][kx] == 0.0 && dyker[ky][kx] == 0.0) continue;
                            double b1v, b2v;
                            eval_flow_B(&tf, x - rho * px, y - rho * py, &b1v, &b2v, NULL, NULL, NULL, NULL);
                            b1m += b1v * wker[ky][kx];
                            b2m += b2v * wker[ky][kx];
                            double de1_k = (dxker[ky][kx] * tf.e1x + dyker[ky][kx] * tf.e1y) / rho;
                            double de2_k = (dxker[ky][kx] * tf.e2x + dyker[ky][kx] * tf.e2y) / rho;
                            d1e1 += b1v * de1_k;
                            d2e2 += b2v * de2_k;
                        }
                    }
                    de1_Q += fabs(d1e1) * hq * hq;
                    de2_Q += fabs(d2e2) * hq * hq;
                    moll_err1 += fabs(b1_0 - b1m) * hq * hq;
                    moll_err2 += fabs(b2_0 - b2m) * hq * hq;
                }
            }
            double rhs_de1 = (2.0 / rho) * str_err[0];
            double rhs_de2 = (2.0 / rho) * str_err[1];
            check(de1_Q <= rhs_de1 * 1.05, "Test2B eq (24.3) d_{e1} b1^{(rho)}");
            check(de2_Q <= rhs_de2 * 1.05, "Test2B eq (24.3) d_{e2} b2^{(rho)}");
            check(moll_err1 <= rho * gb1_L1_Q * 1.02, "Test2B mollification removal b1");
            check(moll_err2 <= rho * gb2_L1_Q * 1.02, "Test2B mollification removal b2");

            /* 2) Check eq. (24.4) on P' directly using Theorem 20.2(2)(c) constants (c1=0, c2=0, gamma=tf.gamma_val) */
            int Np = 36;
            double du = L / Np;
            double dAreaP = fabs(tf.sigma) * du * du;
            double err1_P = 0.0, err2_P = 0.0;
            for (int i2 = 0; i2 < Np; i2++) {
                double u2 = -0.5 * L + (i2 + 0.5) * du;
                for (int i1 = 0; i1 < Np; i1++) {
                    double u1 = -0.5 * L + (i1 + 0.5) * du;
                    double x = u1 * tf.e1x + u2 * tf.e2x;
                    double y = u1 * tf.e1y + u2 * tf.e2y;
                    double b1, b2;
                    eval_flow_B(&tf, x, y, &b1, &b2, NULL, NULL, NULL, NULL);
                    double znu1 = x * tf.nu1x + y * tf.nu1y;
                    double znu2 = x * tf.nu2x + y * tf.nu2y;
                    err1_P += fabs(tf.nu1x * b1 - (tf.gamma_val / tf.sigma) * znu1) * dAreaP;
                    err2_P += fabs(tf.nu2y * b2 + (tf.gamma_val / tf.sigma) * znu2) * dAreaP;
                }
            }
            /* Bound RHS of (24.4) using direct str_err[0] + str_err[1] as the flat+nonflat L^1 error */
            double total_r = str_err[0] + str_err[1];
            double rhs1_P = rho * gb1_L1_Q + (10.0 * Rp / rho) * total_r;
            double rhs2_P = rho * gb2_L1_Q + (16.0 * Rp / rho) * total_r;
            double rhs1_db = delta0 * R * db_L1_2Q + (10.0 / delta0) * total_r;
            printf("  |sigma|=%.3f delta0=%.2f: de1/rhs=%.4f de2/rhs=%.4f P_err1/rhs1=%.4f P_err2/rhs2=%.4f (db_rhs=%.4f)\n",
                   fabs(tf.sigma), delta0, de1_Q / rhs_de1, de2_Q / rhs_de2,
                   err1_P / rhs1_P, err2_P / rhs2_P, err1_P / rhs1_db);
            check(err1_P <= rhs1_P && err1_P <= rhs1_db, "Test2B eq (24.4) line 1 on P'");
            check(err2_P <= rhs2_P, "Test2B eq (24.4) line 2 on P'");
        }
    }
}

/* =========================================================================
 * TEST 3: Theorem 24.1 Part 3 — Four-Regime Local Rigidity (A, B1, B2, B3)
 * and Exact Reverse W^{1,1} Affine Bound (24.7) (including zero-strain patchwork!)
 * ========================================================================= */
static void test3_four_regimes_and_reverse_w11(void) {
    printf("=== Test 3: Theorem 24.1 Part 3 (4 Regimes A/B1/B2/B3 & Reverse W^{1,1} Bound) ===\n");
    const double M = 4096.0, K = 1024.0;
    const double eps0 = 1.0 / K + 9.1 / M; /* 0.00319824 < 1/256 */
    const double R = 1.0;

    /* Regime A: Nearly aligned wavy shear |sigma| = 0.05 <= eps0^{1/4} */
    {
        double e1x = 1.0, e1y = 0.0;
        double th2 = 0.05;
        double deltaA = 0.5 * pow(eps0, 0.125);
        double Rp = (1.0 - 2.0 * deltaA) * R;
        double Rpp = Rp / sqrt(2.0);
        /* Divergence-free wavy shear: psi(x,y) = -cos(2*pi*(y + 0.002*sin(6*x))) / (2*pi)
         * + 0.03 * cos(2*pi*(y*cos(th2) - x*sin(th2))) / (2*pi) */
        int N = 100;
        double h = Rpp / N;
        /* Compute bar_b_par(y) and bar_b_perp on Qtilde' = [-Rpp/2, Rpp/2]^2 */
        double b2_mean = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5 * Rpp + (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5 * Rpp + (ix + 0.5) * h;
                double s1 = y + 0.002 * sin(6.0 * x);
                double s2 = y * cos(th2) - x * sin(th2);
                double b2 = 0.002 * 6.0 * cos(6.0 * x) * sin(2.0 * M_PI * s1)
                          + 0.03 * sin(th2) * sin(2.0 * M_PI * s2);
                b2_mean += b2;
            }
        }
        b2_mean /= (N * N);
        double err_A = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5 * Rpp + (iy + 0.5) * h;
            double b1_mean_x = 0.0;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5 * Rpp + (ix + 0.5) * h;
                double s1 = y + 0.002 * sin(6.0 * x);
                double s2 = y * cos(th2) - x * sin(th2);
                b1_mean_x += -sin(2.0 * M_PI * s1) - 0.03 * cos(th2) * sin(2.0 * M_PI * s2);
            }
            b1_mean_x /= N;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5 * Rpp + (ix + 0.5) * h;
                double s1 = y + 0.002 * sin(6.0 * x);
                double s2 = y * cos(th2) - x * sin(th2);
                double b1 = -sin(2.0 * M_PI * s1) - 0.03 * cos(th2) * sin(2.0 * M_PI * s2);
                double b2 = 0.002 * 6.0 * cos(6.0 * x) * sin(2.0 * M_PI * s1)
                          + 0.03 * sin(th2) * sin(2.0 * M_PI * s2);
                err_A += hypot(b1 - b1_mean_x, b2 - b2_mean) * h * h;
            }
        }
        /* ||Db||_{L^1(2Q)} */
        int N2 = 160;
        double h2 = 2.0 * R / N2, db_2Q = 0.0;
        for (int iy = 0; iy < N2; iy++) {
            double y = -R + (iy + 0.5) * h2;
            for (int ix = 0; ix < N2; ix++) {
                double x = -R + (ix + 0.5) * h2;
                double eps = 1e-5;
                /* central diff of exact b = (-psi_y, psi_x) */
                double s1 = y + 0.002 * sin(6.0 * x);
                double c1 = 2.0 * M_PI * cos(2.0 * M_PI * s1);
                double s2 = y * cos(th2) - x * sin(th2);
                double c2 = 2.0 * M_PI * cos(2.0 * M_PI * s2);
                double b1x = -c1 * 0.012 * cos(6.0 * x) + 0.03 * cos(th2) * sin(th2) * c2;
                double b1y = -c1 - 0.03 * cos(th2) * cos(th2) * c2;
                double b2x = -0.072 * sin(6.0 * x) * sin(2.0 * M_PI * s1)
                           + 0.012 * cos(6.0 * x) * 0.012 * cos(6.0 * x) * c1
                           - 0.03 * sin(th2) * sin(th2) * c2;
                double b2y = 0.012 * cos(6.0 * x) * c1 + 0.03 * sin(th2) * cos(th2) * c2;
                (void)eps; (void)e1x; (void)e1y;
                db_2Q += sqrt(b1x*b1x + b1y*b1y + b2x*b2x + b2y*b2y) * h2 * h2;
            }
        }
        double rhs_A = 7.0 * pow(eps0, 0.125) * R * db_2Q;
        printf("  Regime A (aligned shear): err_L1=%.6f rhs=%.6f ratio=%.5f\n",
               err_A, rhs_A, err_A / rhs_A);
        check(err_A > 1e-4 && err_A <= rhs_A, "Test3 Regime A bound");
    }

    /* Regime B1: Slightly tilted pure V+H shear: b = (sin(2*pi*(y + 0.02*x)), sin(2*pi*(x - 0.02*y)))
     * wait: div b = 0.02*2*pi*cos(...) - 0.02*2*pi*cos(...) != 0 unless exact psi!
     * Use exact div-free: b = (sin(2*pi*y), sin(2*pi*x)) + 0.02*(-sin(2*pi*x)*cos(2*pi*y), cos(2*pi*x)*sin(2*pi*y)) */
    {
        double deltaB1 = 0.5 * pow(eps0, 0.125);
        double Rp = (1.0 - 2.0 * deltaB1) * R;
        int N = 100;
        double h = Rp / N;
        double b1_mx[100], b2_my[100];
        for (int i = 0; i < N; i++) { b1_mx[i] = 0.0; b2_my[i] = 0.0; }
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5 * Rp + (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5 * Rp + (ix + 0.5) * h;
                double b1 = sin(2.0 * M_PI * y) - 0.02 * sin(2.0 * M_PI * x) * cos(2.0 * M_PI * y);
                double b2 = sin(2.0 * M_PI * x) + 0.02 * cos(2.0 * M_PI * x) * sin(2.0 * M_PI * y);
                b1_mx[iy] += b1 / N;
                b2_my[ix] += b2 / N;
            }
        }
        double err_B1 = 0.0;
        for (int iy = 0; iy < N; iy++) {
            double y = -0.5 * Rp + (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = -0.5 * Rp + (ix + 0.5) * h;
                double b1 = sin(2.0 * M_PI * y) - 0.02 * sin(2.0 * M_PI * x) * cos(2.0 * M_PI * y);
                double b2 = sin(2.0 * M_PI * x) + 0.02 * cos(2.0 * M_PI * x) * sin(2.0 * M_PI * y);
                err_B1 += hypot(b1 - b1_mx[iy], b2 - b2_my[ix]) * h * h;
            }
        }
        int N2 = 120;
        double h2 = 2.0 * R / N2, db_2Q = 0.0;
        for (int iy = 0; iy < N2; iy++) {
            double y = -R + (iy + 0.5) * h2;
            for (int ix = 0; ix < N2; ix++) {
                double x = -R + (ix + 0.5) * h2;
                double w = 2.0 * M_PI;
                double b1x = -0.02 * w * cos(w * x) * cos(w * y);
                double b1y = w * cos(w * y) + 0.02 * w * sin(w * x) * sin(w * y);
                double b2x = w * cos(w * x) - 0.02 * w * sin(w * x) * sin(w * y);
                double b2y = 0.02 * w * cos(w * x) * cos(w * y);
                db_2Q += sqrt(b1x*b1x + b1y*b1y + b2x*b2x + b2y*b2y) * h2 * h2;
            }
        }
        double rhs_B1 = 7.0 * pow(eps0, 0.125) * R * db_2Q;
        printf("  Regime B1 (pure V+H):     err_L1=%.6f rhs=%.6f ratio=%.5f\n",
               err_B1, rhs_B1, err_B1 / rhs_B1);
        check(err_B1 > 1e-4 && err_B1 <= rhs_B1, "Test3 Regime B1 bound");
    }

    /* Regime B2 (one-axis collapse) & Regime B3 (crossed affine + exact Reverse W^{1,1} bound (24.7)) */
    {
        /* B2: |nu_{1,1}| = 0.04 <= eps0^{3/8} = 0.116, |nu_{2,2}| = 0.70 > eps0^{1/4} = 0.238
         * Pure horizontal shear + tiny div-free tilt: b = (sin(2*pi*y), 0.3) + 0.01*affine */
        double th1 = 0.04, th2 = 0.80;
        double e1x = cos(th1), e1y = sin(th1), e2x = cos(th2), e2y = sin(th2);
        double sigma = e1x * e2y - e1y * e2x;
        double delta0 = sqrt(eps0);
        double Rp = (1.0 - 2.0 * delta0) * R;
        double L = 0.5 * Rp;
        int Np = 80;
        double du = L / Np, dAreaP = fabs(sigma) * du * du;
        double err_B2 = 0.0, db_2Q = 0.0;
        for (int i2 = 0; i2 < Np; i2++) {
            double u2 = -0.5 * L + (i2 + 0.5) * du;
            for (int i1 = 0; i1 < Np; i1++) {
                double u1 = -0.5 * L + (i1 + 0.5) * du;
                double x = u1 * e1x + u2 * e2x, y = u1 * e1y + u2 * e2y;
                double b1 = sin(2.0 * M_PI * y) + 0.01 * x;
                double b2 = 0.3 - 0.01 * y;
                err_B2 += hypot(b1 - sin(2.0 * M_PI * y), b2 - 0.3) * dAreaP;
            }
        }
        int N2 = 120;
        double h2 = 2.0 * R / N2;
        for (int iy = 0; iy < N2; iy++) {
            double y = -R + (iy + 0.5) * h2;
            for (int ix = 0; ix < N2; ix++) {
                double b1y = 2.0 * M_PI * cos(2.0 * M_PI * y);
                db_2Q += sqrt(0.01*0.01 + b1y*b1y + 0.01*0.01) * h2 * h2;
            }
        }
        double rhs_B2 = 29.0 * pow(eps0, 0.125) * R * db_2Q;
        printf("  Regime B2 (one-axis):     err_L1=%.6f rhs=%.6f ratio=%.5f\n",
               err_B2, rhs_B2, err_B2 / rhs_B2);
        check(err_B2 > 1e-4 && err_B2 <= rhs_B2, "Test3 Regime B2 bound");
    }

    /* Regime B3 + Exact Reverse W^{1,1} Affine Bound (24.7) on BOTH smooth wavy saddle
     * AND zero-strain-interior staircase patchwork approximating the exact same saddle! */
    for (int mode = 0; mode < 2; mode++) {
        double th1 = 0.55, th2 = 1.45;
        double e1x = cos(th1), e1y = sin(th1), e2x = cos(th2), e2y = sin(th2);
        double nu1x = -e1y, nu1y = e1x, nu2x = -e2y, nu2y = e2x;
        double sigma = e1x * e2y - e1y * e2x;
        double gam = 1.2;
        double delta0 = sqrt(eps0);
        double Rp = (1.0 - 2.0 * delta0) * R;
        double L = 0.5 * Rp;
        double areaP = fabs(sigma) * L * L;
        double a1 = gam / (sigma * nu1x), a2 = -gam / (sigma * nu2y);

        int Np = 140;
        double du = L / Np, dAreaP = fabs(sigma) * du * du;
        double err_aff = 0.0, db_P = 0.0;
        /* In mode 1 (staircase patchwork), smooth step function on 1D stripes along nu1 & nu2
         * of period p_step = 0.06 with flat zero-derivative plateaus covering 80% of each period! */
        double p_step = 0.06, ramp_w = 0.012;
        for (int i2 = 0; i2 < Np; i2++) {
            double u2 = -0.5 * L + (i2 + 0.5) * du;
            for (int i1 = 0; i1 < Np; i1++) {
                double u1 = -0.5 * L + (i1 + 0.5) * du;
                double x = u1 * e1x + u2 * e2x, y = u1 * e1y + u2 * e2y;
                double znu1 = x * nu1x + y * nu1y;
                double znu2 = x * nu2x + y * nu2y;
                double b1_aff = a1 * znu1, b2_aff = a2 * znu2;
                double b1, b2, b1x, b1y, b2x, b2y;
                if (mode == 0) {
                    /* Smooth wavy saddle */
                    double w = 10.0, wa = 0.02;
                    b1 = b1_aff - wa * sin(w * x) * cos(w * y);
                    b2 = b2_aff + wa * cos(w * x) * sin(w * y);
                    b1x = a1 * nu1x - wa * w * cos(w * x) * cos(w * y);
                    b1y = a1 * nu1y + wa * w * sin(w * x) * sin(w * y);
                    b2x = a2 * nu2x - wa * w * sin(w * x) * sin(w * y);
                    b2y = a2 * nu2y + wa * w * cos(w * x) * cos(w * y);
                } else {
                    /* Piecewise-flat-plateau smooth staircase approximation of b_aff (zero derivative on 80% of P') */
                    double q1 = floor(znu1 / p_step);
                    double f1 = znu1 - q1 * p_step;
                    double s1 = (f1 < ramp_w) ? (0.5 - 0.5 * cos(M_PI * f1 / ramp_w)) : 1.0;
                    double ds1 = (f1 < ramp_w) ? (0.5 * (M_PI / ramp_w) * sin(M_PI * f1 / ramp_w)) : 0.0;
                    double stair1 = p_step * (q1 + s1);
                    double dstair1 = p_step * ds1;

                    double q2 = floor(znu2 / p_step);
                    double f2 = znu2 - q2 * p_step;
                    double s2 = (f2 < ramp_w) ? (0.5 - 0.5 * cos(M_PI * f2 / ramp_w)) : 1.0;
                    double ds2 = (f2 < ramp_w) ? (0.5 * (M_PI / ramp_w) * sin(M_PI * f2 / ramp_w)) : 0.0;
                    double stair2 = p_step * (q2 + s2);
                    double dstair2 = p_step * ds2;

                    b1 = a1 * stair1;
                    b2 = a2 * stair2;
                    b1x = a1 * dstair1 * nu1x;
                    b1y = a1 * dstair1 * nu1y;
                    b2x = a2 * dstair2 * nu2x;
                    b2y = a2 * dstair2 * nu2y;
                }
                err_aff += hypot(b1 - b1_aff, b2 - b2_aff) * dAreaP;
                db_P += sqrt(b1x*b1x + b1y*b1y + b2x*b2x + b2y*b2y) * dAreaP;
            }
        }
        double lhs_rev = fmax(fabs(gam / nu1x), fabs(gam / nu2y)) * areaP;
        double rhs_rev = 2.0 * db_P + (15.0 / Rp) * err_aff;
        printf("  Regime B3 (%s): LHS_rev=%.6f RHS_rev=%.6f ratio=%.5f (err_aff=%.5f)\n",
               mode == 0 ? "wavy saddle" : "80%-zero-strain patchwork",
               lhs_rev, rhs_rev, lhs_rev / rhs_rev, err_aff);
        check(lhs_rev > 0.1 && lhs_rev <= rhs_rev, "Test3 eq (24.7) reverse W^{1,1} bound");
    }
}

/* =========================================================================
 * TEST 4: Theorem 24.2 — Exact Parameters, Inscribed Disks, Non-Flat
 * Thresholds, and Complete-Chain Constants
 * ========================================================================= */
static void test4_complete_chain_constants(void) {
    printf("=== Test 4: Theorem 24.2 (Complete Chain Constants & Geometric Inclusions) ===\n");
    const double M = 4096.0;
    const double K = 1024.0;
    const double q0 = 64.0;
    const double eps0 = 1.0 / K + 9.1 / M;
    check(eps0 < 1.0 / 256.0, "Test4 eps0 < 1/256");

    /* Inscribed disk radius across all 4 regimes */
    double deltaA = 0.5 * pow(eps0, 0.125);
    double r_in_A = (1.0 - 2.0 * deltaA) / (2.0 * sqrt(2.0));
    double r_in_B1 = (1.0 - 2.0 * deltaA) / 2.0;
    double delta0 = sqrt(eps0);
    double r_in_B23 = 0.25 * pow(eps0, 0.25) * (1.0 - 2.0 * delta0);
    double r_in_min = fmin(r_in_A, fmin(r_in_B1, r_in_B23));
    double dist_u = sqrt(2.0) / (2.0 * q0); /* max |X_t u - z_Q|_2 */
    double dist_v = dist_u + 1.5 / 60.0;    /* max |X_t v - z_Q|_2 for r_r < R/60 */
    printf("  eps0=%.7f r_in_min=%.5f (> 0.05) max|u-zQ|=%.5f max|v-zQ|=%.5f clearance=%.5f\n",
           eps0, r_in_min, dist_u, dist_v, r_in_min - dist_v);
    check(r_in_min > 0.05, "Test4 inscribed radius > R/20");
    check(r_in_min - dist_v > 0.013, "Test4 both X_t u, X_t v strictly inside B_{R/20}(z_Q) with >0.013R clearance");

    /* Area floor & unified non-flat multiplier across all 4 regimes */
    double area_A = 0.5 * pow(1.0 - 2.0 * deltaA, 2.0);
    double area_B1 = pow(1.0 - 2.0 * deltaA, 2.0);
    double area_B23 = 0.25 * pow(eps0, 0.25) * pow(1.0 - 2.0 * delta0, 2.0);
    double mult_A = (4.0 / pow(eps0, 0.125)) / area_A;
    double mult_B1 = (4.0 / pow(eps0, 0.125)) / area_B1;
    double mult_B2 = (27.0 / pow(eps0, 0.75)) / area_B23;
    double mult_B3 = (26.0 / pow(eps0, 0.875)) / area_B23;
    double mult_max = fmax(fmax(mult_A, mult_B1), fmax(mult_B2, mult_B3));
    double mult_bound = 139.0 / pow(eps0, 1.125);
    double theta_nf = pow(eps0, 1.125) / 13900.0;
    printf("  mult_max=%.2f <= 139/eps0^(9/8)=%.2f theta_nf=%.4e integrated_err/r_r=%.5f\n",
           mult_max, mult_bound, theta_nf, mult_max * theta_nf);
    check(mult_max <= mult_bound, "Test4 unified non-flat multiplier <= 139/eps0^{9/8}");
    check(mult_max * theta_nf < 0.01, "Test4 integrated non-flat velocity error < 0.01 r_r");

    /* Exact Bucket 1..6 sum vs C_red = 1.3e19 + 8.5e30 * C_PJ */
    double b1 = 68.0 + 19.0 * 384.0;          /* 7364 */
    double b2 = 1.0 + 1.2e7;                  /* 1.2e7 + 1 */
    double b3 = 200.0;
    double b4 = 544.0 * 4.0 * M;              /* 8.91e6 */
    double b5 = 20.0 * 3072.0 * sqrt(2.0) * M;/* 3.56e8 */
    double b6_const = (120.0 / theta_nf) * q0 * q0 * (1766.0 * sqrt(2.0) / 4.0) * M;
    double b6_cpj   = (120.0 / theta_nf) * q0 * q0 * (72.0 * sqrt(2.0) / 4.0) * K * K * M * M * M;
    double sum_const = b1 + b2 + b3 + b4 + b5 + b6_const;
    printf("  Buckets 1-5 = %.4e; Bucket 6 = %.4e + %.4e * C_PJ\n",
           b1 + b2 + b3 + b4 + b5, b6_const, b6_cpj);
    check(sum_const < 1.3e19, "Test4 constant part of C_red < 1.3e19");
    check(b6_cpj < 8.5e30, "Test4 C_PJ coeff of C_red < 8.5e30");

    /* Final Carbon Theorem 20.1(2b) + Neon Theorem 11.1(1),(3) constants */
    double c_riesz = 1.0 + log(768.0) + log(1.0 + 32.0 * M_PI);
    double c_mix = 5.1e6 * 13.0;
    printf("  Riesz const = %.4f < 13.0; mixing denom factor = %.3e < 6.7e7\n",
           c_riesz, c_mix);
    check(c_riesz < 13.0, "Test4 Riesz constant < 13");
    check(c_mix < 6.7e7, "Test4 mixing denominator factor < 6.7e7");
}

/* =========================================================================
 * TEST 5: End-to-End Local Bridge Check on 20 Random Squares of a Smooth
 * General Non-Monotone Divergence-Free Flow b = grad^perp psi on T^2
 * ========================================================================= */
static void general_flow(double x, double y,
                         double *b1, double *b2,
                         double *b1x, double *b1y, double *b2x, double *b2y) {
    /* Smooth non-monotone multi-mode stream function on T^2 */
    double tw = 2.0 * M_PI;
    double sx = sin(tw * x), cx = cos(tw * x);
    double sy = sin(tw * y), cy = cos(tw * y);
    double s2x = sin(2.0 * tw * x), c2x = cos(2.0 * tw * x);
    double sxy = sin(tw * (x + y)), cxy = cos(tw * (x + y));
    /* psi = (1/tw) * (sx*sy + 0.35*s2x*cy + 0.5*cxy)
     * b1 = -d_y psi, b2 = d_x psi */
    *b1 = -(sx * cy - 0.35 * s2x * sy - 0.5 * sxy);
    *b2 =  (cx * sy + 0.70 * c2x * cy - 0.5 * sxy);
    if (b1x) *b1x = -tw * (cx * cy - 0.70 * c2x * sy - 0.5 * cxy);
    if (b1y) *b1y = -tw * (-sx * sy - 0.35 * s2x * cy - 0.5 * cxy);
    if (b2x) *b2x =  tw * (-sx * sy - 1.40 * s2x * cy - 0.5 * cxy);
    if (b2y) *b2y =  tw * (cx * cy - 0.70 * c2x * sy - 0.5 * cxy);
}

static void test5_general_smooth_flow_bridge(void) {
    printf("=== Test 5: End-to-End Local Tangential-Derivative Bridge on General Smooth Flow ===\n");
    const double R = 1.0 / 32.0;
    const double delta0 = 0.08;
    const double rho = delta0 * R;
    const double Rp = (1.0 - 2.0 * delta0) * R;
    const double L = 0.5 * Rp;

    /* Prepare mollifier weights */
    const int Nk = 14;
    double hk = 2.0 / Nk;
    double wker[14][14], dxker[14][14], dyker[14][14], wsum = 0.0;
    for (int ky = 0; ky < Nk; ky++) {
        double yy = -1.0 + (ky + 0.5) * hk;
        for (int kx = 0; kx < Nk; kx++) {
            double xx = -1.0 + (kx + 0.5) * hk;
            wker[ky][kx] = phi_smooth(xx, yy) * hk * hk;
            dxker[ky][kx] = phi_smooth_d1(xx, yy) * hk * hk;
            dyker[ky][kx] = phi_smooth_d1(yy, xx) * hk * hk;
            wsum += wker[ky][kx];
        }
    }
    for (int ky = 0; ky < Nk; ky++)
        for (int kx = 0; kx < Nk; kx++) {
            wker[ky][kx] /= wsum; dxker[ky][kx] /= wsum; dyker[ky][kx] /= wsum;
        }

    unsigned int seed = 20261127u;
    int tested = 0;
    double max_ratio_de = 0.0, max_ratio_2012 = 0.0;

    for (int trial = 0; trial < 20; trial++) {
        seed = seed * 1664525u + 1013904223u;
        double zx = (seed % 10000) / 10000.0;
        seed = seed * 1664525u + 1013904223u;
        double zy = (seed % 10000) / 10000.0;

        /* Pick local level-curve tangent directions e1, e2 at z_Q from grad b_i(z_Q)^perp */
        double b1c, b2c, b1x, b1y, b2x, b2y;
        general_flow(zx, zy, &b1c, &b2c, &b1x, &b1y, &b2x, &b2y);
        double g1 = hypot(b1x, b1y), g2 = hypot(b2x, b2y);
        if (g1 < 1e-2 || g2 < 1e-2) continue;
        double e1x = -b1y / g1, e1y = b1x / g1;
        double e2x = -b2y / g2, e2y = b2x / g2;
        double nu1x = -e1y, nu1y = e1x;
        double nu2x = -e2y, nu2y = e2x;
        double sigma = e1x * e2y - e1y * e2x;
        if (fabs(sigma) < 0.15) continue;

        /* Compute direct straight-sheet L^1(Q) residual r_i = ||b_i - b_{i,Q}^{str}||_{L^1(Q)} */
        double str_err[2] = {0.0, 0.0};
        for (int comp = 0; comp < 2; comp++) {
            double ex = (comp == 0) ? e1x : e2x, ey = (comp == 0) ? e1y : e2y;
            double nux = (comp == 0) ? nu1x : nu2x, nuy = (comp == 0) ? nu1y : nu2y;
            int Ne = 48, Nx = 48;
            double em = 0.5 * sqrt(2.0) * R, de = 2.0 * em / Ne, dx = 2.0 * em / Nx;
            for (int ie = 0; ie < Ne; ie++) {
                double eta = -em + (ie + 0.5) * de;
                double sv = 0.0; int cnt = 0;
                for (int ix = 0; ix < Nx; ix++) {
                    double xi = -em + (ix + 0.5) * dx;
                    double rx = xi * ex + eta * nux, ry = xi * ey + eta * nuy;
                    if (fabs(rx) <= 0.5 * R && fabs(ry) <= 0.5 * R) {
                        double u1, u2;
                        general_flow(zx + rx, zy + ry, &u1, &u2, NULL, NULL, NULL, NULL);
                        sv += (comp == 0) ? u1 : u2;
                        cnt++;
                    }
                }
                if (!cnt) continue;
                double mv = sv / cnt;
                for (int ix = 0; ix < Nx; ix++) {
                    double xi = -em + (ix + 0.5) * dx;
                    double rx = xi * ex + eta * nux, ry = xi * ey + eta * nuy;
                    if (fabs(rx) <= 0.5 * R && fabs(ry) <= 0.5 * R) {
                        double u1, u2;
                        general_flow(zx + rx, zy + ry, &u1, &u2, NULL, NULL, NULL, NULL);
                        str_err[comp] += fabs(((comp == 0) ? u1 : u2) - mv) * dx * de;
                    }
                }
            }
        }

        /* Compute ||d_{e_i} b_i^{(rho)}||_{L^1(P')} and Theorem 20.2(2)(c) error on P' */
        int Np = 24;
        double du = L / Np, dAP = fabs(sigma) * du * du;
        double de1_P = 0.0, de2_P = 0.0;
        double F1_grid[24][24], F2_grid[24][24];
        for (int i2 = 0; i2 < Np; i2++) {
            double u2 = -0.5 * L + (i2 + 0.5) * du;
            for (int i1 = 0; i1 < Np; i1++) {
                double u1 = -0.5 * L + (i1 + 0.5) * du;
                double px = zx + u1 * e1x + u2 * e2x;
                double py = zy + u1 * e1y + u2 * e2y;
                double b1m = 0.0, b2m = 0.0, d1e1 = 0.0, d2e2 = 0.0;
                for (int ky = 0; ky < Nk; ky++) {
                    double ky_v = -1.0 + (ky + 0.5) * hk;
                    for (int kx = 0; kx < Nk; kx++) {
                        double kx_v = -1.0 + (kx + 0.5) * hk;
                        double u1v, u2v;
                        general_flow(px - rho * kx_v, py - rho * ky_v, &u1v, &u2v, NULL, NULL, NULL, NULL);
                        b1m += u1v * wker[ky][kx];
                        b2m += u2v * wker[ky][kx];
                        d1e1 += u1v * (dxker[ky][kx] * e1x + dyker[ky][kx] * e1y) / rho;
                        d2e2 += u2v * (dxker[ky][kx] * e2x + dyker[ky][kx] * e2y) / rho;
                    }
                }
                F1_grid[i2][i1] = nu1x * b1m;
                F2_grid[i2][i1] = nu2y * b2m;
                de1_P += fabs(d1e1) * dAP;
                de2_P += fabs(d2e2) * dAP;
            }
        }
        /* Fit affine c1 + gam*u2 to F1_grid and c2 + gam*u1 to F2_grid via exact mean & slope */
        double c1 = 0.0, c2 = 0.0, s_u2 = 0.0, s_u1 = 0.0, u2_sq = 0.0;
        for (int i2 = 0; i2 < Np; i2++) {
            double u2 = -0.5 * L + (i2 + 0.5) * du;
            for (int i1 = 0; i1 < Np; i1++) {
                double u1 = -0.5 * L + (i1 + 0.5) * du;
                c1 += F1_grid[i2][i1];
                c2 += F2_grid[i2][i1];
                s_u2 += F1_grid[i2][i1] * u2;
                s_u1 += F2_grid[i2][i1] * u1;
                u2_sq += u2 * u2;
            }
        }
        c1 /= (Np * Np); c2 /= (Np * Np);
        double gam_fit = 0.5 * (s_u2 + s_u1) / u2_sq;
        double err1 = 0.0, err2 = 0.0;
        for (int i2 = 0; i2 < Np; i2++) {
            double u2 = -0.5 * L + (i2 + 0.5) * du;
            for (int i1 = 0; i1 < Np; i1++) {
                double u1 = -0.5 * L + (i1 + 0.5) * du;
                err1 += fabs(F1_grid[i2][i1] - (c1 + gam_fit * u2)) * dAP;
                err2 += fabs(F2_grid[i2][i1] - (c2 + gam_fit * u1)) * dAP;
            }
        }
        double r_de = (de1_P + de2_P) / ((2.0 / rho) * (str_err[0] + str_err[1]));
        double rhs_moll = (2.0 / rho) * (str_err[0] + str_err[1]);
        double r_2012 = fmax(err1 / (5.0 * Rp * rhs_moll), err2 / (8.0 * Rp * rhs_moll));
        if (r_de > max_ratio_de) max_ratio_de = r_de;
        if (r_2012 > max_ratio_2012) max_ratio_2012 = r_2012;
        tested++;
    }
    printf("  Tested %d non-degenerate squares at R=1/32: max_ratio_de=%.5f <= 1.0, max_ratio_2012=%.5f <= 1.0\n",
           tested, max_ratio_de, max_ratio_2012);
    check(tested >= 10, "Test5 sufficient non-degenerate squares tested");
    check(max_ratio_de <= 1.0, "Test5 tangential derivative bound (24.3) on general flow");
    check(max_ratio_2012 <= 1.0, "Test5 Theorem 20.2(2)(c) bridge on general flow");
}

int main(void) {
    init_mollifier();
    test1_flat_sheet_straightening();
    test2_mollified_bridge();
    test3_four_regimes_and_reverse_w11();
    test4_complete_chain_constants();
    test5_general_smooth_flow_bridge();

    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
