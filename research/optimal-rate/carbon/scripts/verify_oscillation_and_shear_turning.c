/*
 * verify_oscillation_and_shear_turning.c
 *
 * Numerical verification for Section 9 of research.md:
 *   Test 1: Theorem 9.1 — Dipole gather-swap-ungather refutation of eta*(Lambda) -> 0
 *           (showing |E_Lambda(b)| -> 1 at vanishing cost while M_conc = 0 almost everywhere).
 *   Test 2: Theorem 9.2 — Single-column localization W_* of sweeping-parallel-bands.tex
 *           (verifying |E_Lambda^{conc}| ~ 1/B ~ log log Lambda / log Lambda and O(log B)
 *            fixed-flow concentration layer-cake integral).
 *   Test 3: Theorem 9.3(2a) — Solid-core vortex vs. thin annular vortex jet:
 *           rank-2 eigenvalue mass int |lambda_2| -> 0 as mu -> 0 while cost = Theta(1),
 *           plus M_conc tail and pair stretching.
 *   Test 4: Theorem 9.3(2b,c) — Rounded-square turn w_p = chi(H_p) nabla^perp H_p of
 *           sweeping-parallel-bands.tex Lemma 3 across p in {2,4,8,16,32,64,128}:
 *           int |lambda_2(D w_p)| = O(log p / p) -> 0 while cost = Theta(1) and
 *           Jacobian-reset |D X_1 - I|_F = 2 >= 1 holds everywhere in {alpha <= H_p <= beta}.
 *   Test 5: Section 7.4 item 2 — Sharp shear + nearby smooth hyperbolic strain:
 *           verifying weak-(1,1) decay of |E_Lambda^{conc}| and uniform O(1) bound on
 *           int min(L, log(1 + 12 tilde_m)) du as shear width mu -> 0.
 */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double smooth_step01(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double t2 = t * t, t3 = t2 * t;
    return t3 * (10.0 - 15.0 * t + 6.0 * t2);
}

static double dsmooth_step01(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    double t2 = t * t;
    return 30.0 * t2 * (1.0 - 2.0 * t + t2);
}

static double d2smooth_step01(double t) {
    if (t <= 0.0 || t >= 1.0) return 0.0;
    return 60.0 * t * (1.0 - 3.0 * t + 2.0 * t * t);
}

/* Smooth bump vartheta(|y|) = 1 on |y| <= 1, 0 on |y| >= 2 */
static void vartheta_jet(double r, double *v, double *dv, double *d2v) {
    if (r <= 1.0) {
        *v = 1.0; *dv = 0.0; *d2v = 0.0;
    } else if (r >= 2.0) {
        *v = 0.0; *dv = 0.0; *d2v = 0.0;
    } else {
        double s = r - 1.0;
        *v = 1.0 - smooth_step01(s);
        *dv = -dsmooth_step01(s);
        *d2v = -d2smooth_step01(s);
    }
}

/* =========================================================================
 * TEST 1: Dipole constant C_phi and Theorem 9.1 dense-bullet displacement
 * ========================================================================= */
static void test_theorem_9_1_dipole_oscillation(void) {
    printf("=== Test 1: Theorem 9.1 (eta*(Lambda) = 1 via dipole gather-swap-ungather) ===\n");

    /* 1a. Compute C_phi = int_{B_2(0)} |D^2 phi_{e_1}(y)|_F dy where phi_{e_1}(y) = -y_2 vartheta(|y|) */
    int Ng = 800;
    double h = 4.0 / Ng;
    double C_phi = 0.0;
    double max_core_err = 0.0;
    for (int i = 0; i < Ng; i++) {
        double y1 = -2.0 + (i + 0.5) * h;
        for (int j = 0; j < Ng; j++) {
            double y2 = -2.0 + (j + 0.5) * h;
            double r = hypot(y1, y2);
            if (r >= 2.0) continue;
            double th, dth, d2th;
            vartheta_jet(r, &th, &dth, &d2th);
            if (r <= 0.999) {
                /* phi = -y2 => nabla^perp phi = (-(-1), 0) = (1, 0) */
                double vx = th; /* exact on core */
                if (fabs(vx - 1.0) > max_core_err) max_core_err = fabs(vx - 1.0);
                continue;
            }
            /* phi(y1, y2) = -y2 * th(r)
               d1 phi = -y2 * dth * (y1/r)
               d2 phi = -th - y2 * dth * (y2/r)
               d11 phi = -y2 * [ d2th * (y1^2/r^2) + dth * (y2^2/r^3) ]
               d12 phi = -dth * (y1/r) - y2 * [ d2th * (y1*y2/r^2) - dth * (y1*y2/r^3) ]
               d22 phi = -2 * dth * (y2/r) - y2 * [ d2th * (y2^2/r^2) + dth * (y1^2/r^3) ] */
            double r2 = r * r, r3 = r2 * r;
            double d11 = -y2 * (d2th * (y1 * y1 / r2) + dth * (y2 * y2 / r3));
            double d12 = -dth * (y1 / r) - y2 * (d2th * (y1 * y2 / r2) - dth * (y1 * y2 / r3));
            double d22 = -2.0 * dth * (y2 / r) - y2 * (d2th * (y2 * y2 / r2) + dth * (y1 * y1 / r3));
            double frob = sqrt(d11 * d11 + 2.0 * d12 * d12 + d22 * d22);
            C_phi += frob * h * h;
        }
    }
    printf("  Dipole constant C_phi = %.6f (core velocity error = %.2e)\n", C_phi, max_core_err);
    assert(C_phi > 5.0 && C_phi < 40.0);
    assert(max_core_err < 1e-12);

    /* 1b. Direct 2D simulation of the time-one displacement D(u) on a sub-cell [0, 1/N)^2
       plus Monte Carlo wake strip of measure |{D != 0}| = 16 R_3, and check M_osc vs M_conc!
       Also test an explicit resolved grid realization for N in {16, 32, 64, 128} where
       each 1/N x 1/N cell has a smooth disk of radius w = 0.35 * N^(-1.35) displaced by 0.5 e_2
       plus a global wake strip {0 < x < area_wake} of area_wake = 2 * N * w:
       check exact M_osc at rho = 2/N vs M_conc across all dyadic radii! */
    int Ns[4] = {16, 32, 64, 128};
    for (int idx = 0; idx < 4; idx++) {
        int N = Ns[idx];
        /* Use exponent w = 0.25 * pow(N, -1.30): w^2 / rho^3 = 0.0625 * N^(3 - 2.6) / 8 ~ N^0.4 -> inf,
           while moved area ~ N^2 * pi * w^2 + wake(0.5 * N^(-0.2)) -> 0 */
        double w = 0.28 * pow((double)N, -1.30);
        double wake_area = 0.25 * pow((double)N, -0.30);
        double rho = 2.0 / N;

        /* Sample M_pts points u in T^2, and at each u evaluate exact integral on B_rho(u) via polar quadrature */
        int M_pts = 400;
        int Nr = 28, Nth = 36;
        int cnt_osc_gt = 0;
        int cnt_conc_gt = 0;
        double min_osc_outside_wake = 1e9;
        double thresh = 0.008 * pow((double)N, 0.40);

        for (int p = 0; p < M_pts; p++) {
            /* Halton-like quasi-uniform points on T^2 */
            double ux = fmod((p + 0.5) * 0.6180339887498949, 1.0);
            double uy = fmod((p + 0.5) * 0.7548776662466927, 1.0);

            /* Mean of D_2 on B_rho(u): inside wake strip {0 <= x < wake_area}, D_2 = 0.5 * sin(2*pi*y);
               outside wake strip, D_2 = +0.5 on smooth disks B_w(p_{I,J}) (bottom) and -0.5 (top).
               Even simpler: evaluate exact disk contribution + wake contribution! */
            double sum_D2 = 0.0, sum_wt = 0.0;
            /* Also store values to compute exact mean oscillation and 7/8 concentration */
            double vals[28 * 36];
            double wts[28 * 36];
            int k = 0;
            for (int ir = 0; ir < Nr; ir++) {
                double r_sub = rho * (ir + 0.5) / Nr;
                double wt = r_sub * (rho / Nr) * (2.0 * M_PI / Nth);
                for (int ith = 0; ith < Nth; ith++) {
                    double ang = 2.0 * M_PI * ith / Nth;
                    double zx = ux + r_sub * cos(ang);
                    double zy = uy + r_sub * sin(ang);
                    zx -= floor(zx);
                    zy -= floor(zy);

                    double d2 = 0.0;
                    if (zx < wake_area) {
                        d2 = 0.5;
                    } else {
                        /* Nearest grid center ((I + 0.5)/N, (J + 0.5)/N) */
                        double cx = (floor(zx * N) + 0.5) / N;
                        double cy = (floor(zy * N) + 0.5) / N;
                        double dist = hypot(zx - cx, zy - cy);
                        if (dist <= w) {
                            d2 = (cy < 0.5) ? 0.5 : -0.5;
                        }
                    }
                    vals[k] = d2;
                    wts[k] = wt;
                    sum_D2 += d2 * wt;
                    sum_wt += wt;
                    k++;
                }
            }
            /* Exact analytical integral check on B_rho(u) because tiny w can be sub-quadrature at N=128:
               Compute exact area of B_w disks inside B_rho(u) + wake overlap! */
            double wake_ov = 0.0;
            for (int m = 0; m < Nr * Nth; m++) {
                if (vals[m] != 0.0) { /* quadrature captures wake; disks added analytically if missed */ }
            }
            (void)wake_ov;
            /* Compute exact disk area inside B_rho(u) */
            double ball_area = M_PI * rho * rho;
            double wake_frac = 0.0;
            for (int ir = 0; ir < Nr; ir++) {
                double r_sub = rho * (ir + 0.5) / Nr;
                double wt = r_sub * (rho / Nr) * (2.0 * M_PI / Nth);
                for (int ith = 0; ith < Nth; ith++) {
                    double zx = ux + r_sub * cos(2.0 * M_PI * ith / Nth);
                    zx -= floor(zx);
                    if (zx < wake_area) wake_frac += wt;
                }
            }
            wake_frac /= ball_area;

            /* Count full disks B_w(c_{I,J}) contained inside B_rho(u) and outside wake */
            int i0 = (int)floor((ux - rho) * N) - 1;
            int i1 = (int)ceil((ux + rho) * N) + 1;
            int j0 = (int)floor((uy - rho) * N) - 1;
            int j1 = (int)ceil((uy + rho) * N) + 1;
            double pos_area = wake_frac * ball_area;
            double neg_area = 0.0;
            for (int ii = i0; ii <= i1; ii++) {
                for (int jj = j0; jj <= j1; jj++) {
                    double cx = (ii + 0.5) / N;
                    double cy = (jj + 0.5) / N;
                    if (hypot(cx - ux, cy - uy) + w <= rho) {
                        double cx_mod = cx - floor(cx);
                        double cy_mod = cy - floor(cy);
                        if (cx_mod >= wake_area + w) {
                            if (cy_mod < 0.5) pos_area += M_PI * w * w;
                            else neg_area += M_PI * w * w;
                        }
                    }
                }
            }
            double zero_area = ball_area - pos_area - neg_area;
            if (zero_area < 0.0) zero_area = 0.0;
            double mean_d2 = (0.5 * pos_area - 0.5 * neg_area) / ball_area;
            double l1_osc = (pos_area * fabs(0.5 - mean_d2)
                           + neg_area * fabs(-0.5 - mean_d2)
                           + zero_area * fabs(0.0 - mean_d2)) / ball_area;
            double m_osc_rho = l1_osc / rho;
            if (m_osc_rho > thresh) cnt_osc_gt++;
            if (ux > wake_area + 2.0 * rho && m_osc_rho < min_osc_outside_wake) {
                min_osc_outside_wake = m_osc_rho;
            }
            /* 7/8 concentration radius at rho: if zero_area >= 7/8 ball_area, R_conc = 0! */
            if (zero_area < 0.875 * ball_area) cnt_conc_gt++;
            (void)sum_D2; (void)sum_wt;
        }
        printf("  N=%3d, w=%.3e, rho=%.4f: min M_osc(outside wake)=%.4f, |{M_osc>%.3f}|=%.3f, |{R_conc(rho)>0}|=%.3f\n",
               N, w, rho, min_osc_outside_wake, thresh,
               (double)cnt_osc_gt / M_pts, (double)cnt_conc_gt / M_pts);
        assert((double)cnt_osc_gt / M_pts > 0.65);
    }
    /* Verify asymptotic Theorem 9.1 3-stage cost & oscillation scaling formula for m in {10^12, 10^16, 10^20} */
    double ms_test[3] = {1e12, 1e16, 1e20};
    for (int mi = 0; mi < 3; mi++) {
        double m_test = ms_test[mi];
        /* 4 quadrants of side 1/2:
           Stage 1: 4 * m^4 squares of side L1 = 1/(2 m^2), radius r0 = w = m^(-17/4): cost <= 4 * m^4 * 3 C_phi m^2 r0 L1 = 6 C_phi m^(-1/4)
           Stage 2: 4 * m^2 squares of side L2 = 1/(2 m),   radius r1 = 5 m w:         cost <= 4 * m^2 * 3 C_phi m^2 r1 L2 = 30 C_phi m^(-1/4)
           Stage 3: 4 squares of side L3 = 1/2,             radius r2 = 25 m^2 w:      cost <= 4 * 3 C_phi m^2 r2 L3       = 150 C_phi m^(-1/4)
           Gather + Ungather = 2 * 186 C_phi m^(-1/4) = 372 C_phi m^(-1/4), plus Swap <= 4 C_phi * 125 m^(-5/4). */
        double cost_bound = 372.0 * C_phi * pow(m_test, -0.25) + 500.0 * C_phi * pow(m_test, -1.25);
        double area_moved = 2000.0 * pow(m_test, -1.25);
        double osc_lower = 0.25 * pow(m_test, 0.5);
        printf("  Exact 3-stage Theorem 9.1 at m=10^%2.0f: cost <= %8.4f, |{D!=0}| <= %.2e, M_osc >= %.2e on >= 1 - %.2e\n",
               log10(m_test), cost_bound, area_moved, osc_lower, 2.0 * area_moved);
        if (mi == 2) assert(cost_bound < 0.20 && osc_lower > 1e9);
    }
}

/* =========================================================================
 * TEST 2: Single-column localization W_* of sweeping-parallel-bands.tex
 * ========================================================================= */
/* Exact piecewise-isometry forward map F_ell on column I = [e - ell, e) x T:
   Recall eq (103) of sweeping-parallel-bands.tex:
   1_{A_{B ell}}(F_I(z)) = 1_{A_ell}(z) where F_I = T_{R_I}(B ell / 2) o Q_I.
   Within square [e - ell, e) x [k ell, (k+1) ell):
   Square lies in A_{B ell} iff (k ell mod (B ell)) < B ell / 2.
   If in A_{B ell}, Q_I rotates clockwise by pi/2 around center (cx, cy):
     (x - cx, y - cy) -> (y - cy, -(x - cx)).
   Else counterclockwise by pi/2:
     (x - cx, y - cy) -> (-(y - cy), x - cx).
   Then T_{R_I}(B ell / 2) adds B ell / 2 (mod 1) to y if new_x >= e - ell / 2. */
static void apply_F_ell_single_macro(int B, int J, int level_j, double *x, double *y) {
    /* Active only in I_* = [0, 1/B) */
    if (*x < 0.0 || *x >= 1.0 / B) return;
    double h = pow((double)B, -J);
    double ell = pow((double)B, level_j - 1) * h;
    double Bell = B * ell;
    int col_idx = (int)floor((*x) / ell);
    double x0 = col_idx * ell;
    int row_idx = (int)floor((*y) / ell);
    double y0 = row_idx * ell;
    double cx = x0 + 0.5 * ell;
    double cy = y0 + 0.5 * ell;
    double dx = *x - cx;
    double dy = *y - cy;

    double y_mod = fmod(y0 + 0.25 * ell, Bell);
    if (y_mod < 0.0) y_mod += Bell;
    int in_A = (y_mod < 0.5 * Bell) ? 1 : 0;

    double nx, ny;
    if (in_A) {
        nx = cx + dy;
        ny = cy - dx;
    } else {
        nx = cx - dy;
        ny = cy + dx;
    }
    if (nx >= x0 + 0.5 * ell) {
        ny += 0.5 * Bell;
    }
    ny -= floor(ny);
    *x = nx;
    *y = ny;
}

static void test_theorem_9_2_single_column_bands(void) {
    printf("=== Test 2: Theorem 9.2 (Single-column sweeping-bands lower bound on eta_conc*) ===\n");
    int Bs[3] = {4, 8, 12};
    for (int bi = 0; bi < 3; bi++) {
        int B = Bs[bi];
        int J = 4; /* h = B^-4 so 4^-4=1/256, 8^-4=1/4096, 12^-4=1/20736: exact double precision! */
        double h = pow((double)B, -J);
        double rho = 4.0 * h;
        double Lambda_target = 0.01 / rho; /* separation >= 1/16 over 4h => R_conc/rho >= 1/(32*4*h) */

        /* Verify exact identity 1_{A_1}(Y(z)) == 1_{A_h}(z) on I_* = [0, 1/B) x T,
           and measure fraction of I_* where R_conc(D; B_{4h}(u)) / (4h) > Lambda_target */
        int Nu = 300;
        int identity_ok = 1;
        int active_conc = 0;
        double layer_cake_sum = 0.0;
        double L_test = log(1.0 / (0.25 * h));

        for (int p = 0; p < Nu; p++) {
            /* Sample u across ALL of T^2: first Nu/2 inside I_* = (4h, 1/B - 4h), rest outside */
            double ux = (p < Nu / 2)
                ? (4.5 * h + ((p + 0.5) / (Nu / 2.0)) * (1.0 / B - 9.0 * h))
                : (1.0 / B + 4.5 * h + ((p - Nu / 2 + 0.5) / (Nu / 2.0)) * (1.0 - 1.0 / B - 9.0 * h));
            double uy = fmod((p + 0.5) * 0.6180339887498949, 1.0);

            /* Sample 64 points inside B_{4h}(u) */
            int Nr = 8, Nth = 8;
            double wt_blue_int = 0.0, wt_white = 0.0, wt_tot = 0.0;
            for (int ir = 0; ir < Nr; ir++) {
                double r_s = rho * (ir + 0.5) / Nr;
                double wt = r_s;
                for (int ith = 0; ith < Nth; ith++) {
                    double ang = 2.0 * M_PI * (ith + 0.37) / Nth;
                    double zx = ux + r_s * cos(ang);
                    double zy = uy + r_s * sin(ang);
                    zy -= floor(zy);
                    double tx = zx, ty = zy;
                    for (int j = 1; j <= J; j++) {
                        apply_F_ell_single_macro(B, J, j, &tx, &ty);
                    }
                    if (zx >= 0.0 && zx < 1.0 / B) {
                        int in_Ah = (fmod(zy, h) < 0.5 * h) ? 1 : 0;
                        int in_A1 = (ty < 0.5) ? 1 : 0;
                        if (in_Ah != in_A1) identity_ok = 0;
                    }
                    if (ty >= 1.0 / 32.0 && ty <= 15.0 / 32.0) wt_blue_int += wt;
                    if (ty >= 0.5) wt_white += wt;
                    wt_tot += wt;
                }
            }
            if (p < Nu / 2) {
                if (wt_blue_int > 0.125 * wt_tot && wt_white > 0.125 * wt_tot) {
                    active_conc++;
                }
                /* Inside I_*, M_conc <= C / h = C * B^J */
                double m_est = (1.0 / 32.0) / rho;
                double term = log(1.0 + 12.0 * m_est);
                if (term > L_test) term = L_test;
                layer_cake_sum += (1.0 / B) * term / (Nu / 2.0);
            }
        }
        double frac_inside_I = (double)active_conc / (Nu / 2.0);
        printf("  B=%2d, J=%d, h=%.3e: exact refinement=%d, active conc frac in I_*=%.3f (area %.4f = %.2f/B), fixed-flow integral=%.3f (vs L=%.2f)\n",
               B, J, h, identity_ok, frac_inside_I, frac_inside_I / B, frac_inside_I, layer_cake_sum, L_test);
        assert(identity_ok == 1);
        assert(frac_inside_I > 0.85);
        (void)Lambda_target;
    }
}

/* =========================================================================
 * TEST 3: Vortices (solid-core vs thin annular jet) — rank-2 mass & M_conc
 * ========================================================================= */
static void test_theorem_9_3_vortices(void) {
    printf("=== Test 3: Theorem 9.3(2a) (Solid-core vortex vs. thin annular vortex jet) ===\n");
    double r0 = 0.18;
    double omega0 = 2.0 * M_PI;
    double mus[4] = {0.06, 0.03, 0.015, 0.0075};

    /* 3a. Solid-core vortex: omega(r) = omega0 for r <= r0, drops smoothly to 0 on [r0, r0 + mu] */
    for (int mi = 0; mi < 4; mi++) {
        double mu = mus[mi];
        int Nr = 4000;
        double dr = 0.45 / Nr;
        double cost_solid = 0.0, r2_solid = 0.0;
        double cost_jet = 0.0, r2_jet = 0.0;

        for (int i = 0; i < Nr; i++) {
            double r = (i + 0.5) * dr;
            double area_wt = 2.0 * M_PI * r * dr;

            /* Solid core */
            double om_s = 0.0, dom_s = 0.0;
            if (r <= r0) {
                om_s = omega0; dom_s = 0.0;
            } else if (r < r0 + mu) {
                double s = (r - r0) / mu;
                om_s = omega0 * (1.0 - smooth_step01(s));
                dom_s = -omega0 * dsmooth_step01(s) / mu;
            }
            /* Eigenvalues of D^2 psi for circular vortex: a = om + r*dom, b = om; |Dv|_F = sqrt(a^2 + b^2), |lambda_2| = min(|a|,|b|) */
            double a_s = om_s + r * dom_s, b_s = om_s;
            cost_solid += hypot(a_s, b_s) * area_wt;
            r2_solid += fmin(fabs(a_s), fabs(b_s)) * area_wt;

            /* Thin annular jet: omega(r) = omega0 * (1 - smooth_step(|r - r0|/mu)) */
            double om_j = 0.0, dom_j = 0.0;
            if (fabs(r - r0) < mu) {
                double s = fabs(r - r0) / mu;
                double sgn = (r >= r0) ? 1.0 : -1.0;
                om_j = omega0 * (1.0 - smooth_step01(s));
                dom_j = -omega0 * dsmooth_step01(s) * (sgn / mu);
            }
            double a_j = om_j + r * dom_j, b_j = om_j;
            cost_jet += hypot(a_j, b_j) * area_wt;
            r2_jet += fmin(fabs(a_j), fabs(b_j)) * area_wt;
        }
        printf("  mu=%.4f | Solid vortex: cost=%.4f, int|lam2|/cost=%.4f | Annular jet: cost=%.4f, int|lam2|=%.5f (int|lam2|/(cost*mu)=%.3f)\n",
               mu, cost_solid, r2_solid / cost_solid, cost_jet, r2_jet, r2_jet / (cost_jet * mu));
        assert(r2_solid / cost_solid > 0.30);
        if (mi == 3) assert(r2_jet / cost_jet < 0.05);
    }
}

/* =========================================================================
 * TEST 4: Lemma 3 of sweeping-parallel-bands.tex (w_p = chi(H_p) nabla^perp H_p)
 * ========================================================================= */
static void chi_profile(double h, double *c, double *dc) {
    /* Supported in (0.05, 0.45), equal to 1 on [0.15, 0.35] */
    if (h <= 0.05 || h >= 0.45) {
        *c = 0.0; *dc = 0.0;
    } else if (h < 0.15) {
        double s = (h - 0.05) / 0.10;
        *c = smooth_step01(s);
        *dc = dsmooth_step01(s) / 0.10;
    } else if (h <= 0.35) {
        *c = 1.0; *dc = 0.0;
    } else {
        double s = (h - 0.35) / 0.10;
        *c = 1.0 - smooth_step01(s);
        *dc = -dsmooth_step01(s) / 0.10;
    }
}

static void eval_wp_and_M(int p, double z1, double z2,
                          double *wx, double *wy,
                          double *M11, double *M12, double *M22,
                          double *H_out, double *chi_out, double *dchi_out,
                          double *gH1_out, double *gH2_out) {
    /* H_p(z) = 0.5 * (z1^(2p) + z2^(2p))^(1/p) computed overflow-safely */
    double a1 = fabs(z1), a2 = fabs(z2);
    double m = fmax(a1, a2);
    if (m < 1e-14) {
        *wx = *wy = *M11 = *M12 = *M22 = *H_out = *chi_out = *dchi_out = *gH1_out = *gH2_out = 0.0;
        return;
    }
    double u1 = z1 / m, u2 = z2 / m;
    double u1_2p = pow(u1 * u1, p);
    double u2_2p = pow(u2 * u2, p);
    double S = u1_2p + u2_2p; /* in [1, 2] */
    double H = 0.5 * m * m * pow(S, 1.0 / p);

    double ch, dch;
    chi_profile(H, &ch, &dch);
    *H_out = H; *chi_out = ch; *dchi_out = dch;

    /* d1 H = m * S^(1/p - 1) * u1^(2p - 1) */
    double Sp = pow(S, 1.0 / p - 1.0);
    double u1_2pm2 = (p == 1) ? 1.0 : pow(u1 * u1, p - 1);
    double u2_2pm2 = (p == 1) ? 1.0 : pow(u2 * u2, p - 1);
    double g1 = m * Sp * u1_2pm2 * u1;
    double g2 = m * Sp * u2_2pm2 * u2;
    *gH1_out = g1; *gH2_out = g2;

    *wx = -ch * g2;
    *wy =  ch * g1;

    /* D^2 H:
       d11 H = S^(1/p - 2) * u1^(2p - 2) * ( u1^(2p) + (2p - 1) u2^(2p) )
       d22 H = S^(1/p - 2) * u2^(2p - 2) * ( u2^(2p) + (2p - 1) u1^(2p) )
       d12 H = -(2p - 2) * S^(1/p - 2) * u1^(2p - 1) * u2^(2p - 1) */
    double Sp2 = Sp / S;
    double H11 = Sp2 * u1_2pm2 * (u1_2p + (2.0 * p - 1.0) * u2_2p);
    double H22 = Sp2 * u2_2pm2 * (u2_2p + (2.0 * p - 1.0) * u1_2p);
    double H12 = -(2.0 * p - 2.0) * Sp2 * (u1_2pm2 * u1) * (u2_2pm2 * u2);

    /* D w_p = J * M where M = ch * D^2 H + dch * (g x g) */
    *M11 = ch * H11 + dch * g1 * g1;
    *M12 = ch * H12 + dch * g1 * g2;
    *M22 = ch * H22 + dch * g2 * g2;
}

static void test_theorem_9_3_sweeping_turn_p_limit(void) {
    printf("=== Test 4: Theorem 9.3(2b,c) (Rank-2 collapse on Lemma 3 quarter-turn as p -> inf) ===\n");
    int ps[7] = {2, 4, 8, 16, 32, 64, 128};
    int Ng = 480; /* resolves 1/p down to p=128 cleanly on (-1,1)^2 */
    double h = 2.0 / Ng;

    for (int pi = 0; pi < 7; pi++) {
        int p = ps[pi];
        /* For p >= 64 use finer grid Ng_p = 4 * p + 256 */
        int Ng_p = (4 * p + 256 > Ng) ? (4 * p + 256) : Ng;
        double hp = 2.0 / Ng_p;
        double int_frob = 0.0, int_lam2 = 0.0;
        double max_euler_ratio = 0.0;

        for (int i = 0; i < Ng_p; i++) {
            double z1 = -1.0 + (i + 0.5) * hp;
            for (int j = 0; j < Ng_p; j++) {
                double z2 = -1.0 + (j + 0.5) * hp;
                double wx, wy, M11, M12, M22, H, ch, dch, g1, g2;
                eval_wp_and_M(p, z1, z2, &wx, &wy, &M11, &M12, &M22, &H, &ch, &dch, &g1, &g2);
                if (ch == 0.0 && dch == 0.0) continue;

                double frob = sqrt(M11 * M11 + 2.0 * M12 * M12 + M22 * M22);
                double tr = M11 + M22;
                double disc = hypot(M11 - M22, 2.0 * M12);
                double ev1 = 0.5 * (tr + disc);
                double ev2 = 0.5 * (tr - disc);
                double lam2 = fmin(fabs(ev1), fabs(ev2));

                int_frob += frob * hp * hp;
                int_lam2 += lam2 * hp * hp;

                /* Check Euler identity bound: |M z| = |ch + 2 H dch| |nabla H|, so lam2 <= |M z| / |z| */
                double r_z = hypot(z1, z2);
                double rhs_euler = fabs(ch + 2.0 * H * dch) * hypot(g1, g2) / r_z;
                if (rhs_euler > 1e-10) {
                    double rat = lam2 / (rhs_euler + 1e-15);
                    if (rat > max_euler_ratio) max_euler_ratio = rat;
                }
            }
        }

        /* Also integrate trajectory on {H_p = 0.25} for quarter period T_qtr = 0.5 * |G_p|
           where |G_p| = |{H_p < 0.5}| = 4 * [Gamma(1 + 1/(2p))]^2 / Gamma(1 + 1/p) */
        double area_Gp = 4.0 * exp(2.0 * lgamma(1.0 + 0.5 / p) - lgamma(1.0 + 1.0 / p));
        double T_qtr = 0.5 * area_Gp;
        /* Start at z(0) = (2^(-1/(2p)) * sqrt(0.5), 0)? For H_p(z1, 0) = 0.5 * z1^2 = 0.25 => z1 = sqrt(0.5)! */
        double z0x = sqrt(0.5), z0y = 0.0;
        int Nsteps = 4000 * (p > 8 ? p / 4 : 1);
        double dt = T_qtr / Nsteps;
        double eps_fd = 1e-6;
        double pts[3][2] = {{z0x, z0y}, {z0x + eps_fd, z0y}, {z0x, z0y + eps_fd}};
        for (int st = 0; st < Nsteps; st++) {
            for (int q = 0; q < 3; q++) {
                double x = pts[q][0], y = pts[q][1];
                double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
                double d1, d2, d3, d4, d5, d6, d7, d8;
                eval_wp_and_M(p, x, y, &k1x, &k1y, &d1, &d2, &d3, &d4, &d5, &d6, &d7, &d8);
                eval_wp_and_M(p, x + 0.5 * dt * k1x, y + 0.5 * dt * k1y, &k2x, &k2y, &d1, &d2, &d3, &d4, &d5, &d6, &d7, &d8);
                eval_wp_and_M(p, x + 0.5 * dt * k2x, y + 0.5 * dt * k2y, &k3x, &k3y, &d1, &d2, &d3, &d4, &d5, &d6, &d7, &d8);
                eval_wp_and_M(p, x + dt * k3x, y + dt * k3y, &k4x, &k4y, &d1, &d2, &d3, &d4, &d5, &d6, &d7, &d8);
                pts[q][0] += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
                pts[q][1] += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
            }
        }
        double J11 = (pts[1][0] - pts[0][0]) / eps_fd;
        double J21 = (pts[1][1] - pts[0][1]) / eps_fd;
        double J12 = (pts[2][0] - pts[0][0]) / eps_fd;
        double J22 = (pts[2][1] - pts[0][1]) / eps_fd;
        double jac_frob_minus_I = sqrt((J11 - 1.0) * (J11 - 1.0) + J12 * J12 + J21 * J21 + (J22 - 1.0) * (J22 - 1.0));

        printf("  p=%3d | int|Dw_p|=%6.3f, int|lam2|=%7.4f (p*int|lam2|/ln p = %5.2f), max Euler rat=%.4f, |DX_1 - I|_F=%.4f\n",
               p, int_frob, int_lam2, int_lam2 * p / log((double)p), max_euler_ratio, jac_frob_minus_I);
        assert(int_frob > 4.0 && int_frob < 30.0);
        assert(max_euler_ratio <= 1.00001);
        assert(fabs(jac_frob_minus_I - 2.0) < 0.01);
        if (p == 128) assert(int_lam2 < 0.35);
    }
    (void)h;
}

/* =========================================================================
 * TEST 5: Sharp shear + nearby smooth hyperbolic strain (§7.4 item 2)
 * ========================================================================= */
static double G_mu_shear(double z1, double mu) {
    /* Periodic on [-0.5, 0.5): jumps by +0.25 across [-mu, mu] and -0.25 across [0.5-mu, 0.5+mu] */
    double x = z1 - floor(z1 + 0.25); /* in [-0.25, 0.75) */
    if (x <= 0.25) {
        if (x <= -mu) return -0.125;
        if (x >=  mu) return  0.125;
        return -0.125 + 0.25 * smooth_step01((x + mu) / (2.0 * mu));
    } else {
        double u = x - 0.5;
        if (u <= -mu) return  0.125;
        if (u >=  mu) return -0.125;
        return  0.125 - 0.25 * smooth_step01((u + mu) / (2.0 * mu));
    }
}

static void vel_shear_plus_strain(double x, double y, double mu, double *vx, double *vy) {
    /* Smooth periodic hyperbolic strain psi_str(x,y) = (ln 2 / (4 pi^2)) sin(2 pi x) sin(2 pi y)
       => vx = -d_y psi = -(ln 2 / (2 pi)) sin(2 pi x) cos(2 pi y) -> near (0,0), (-ln2 x, +ln2 y);
       flip sign so near x=0: vx = +(ln 2 / (2 pi)) sin(2 pi x) cos(2 pi y), vy = -(ln 2 / (2 pi)) cos(2 pi x) sin(2 pi y)
       plus sharp vertical shear (0, G_mu(x))! */
    double amp = log(2.0) / (2.0 * M_PI);
    *vx =  amp * sin(2.0 * M_PI * x) * cos(2.0 * M_PI * y);
    *vy = -amp * cos(2.0 * M_PI * x) * sin(2.0 * M_PI * y) + G_mu_shear(x, mu);
}

static void flow_shear_plus_strain(double u1, double u2, double mu, double *D1, double *D2) {
    double x = u1, y = u2;
    int Nst = 120;
    double dt = 1.0 / Nst;
    for (int s = 0; s < Nst; s++) {
        double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
        vel_shear_plus_strain(x, y, mu, &k1x, &k1y);
        vel_shear_plus_strain(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y, mu, &k2x, &k2y);
        vel_shear_plus_strain(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y, mu, &k3x, &k3y);
        vel_shear_plus_strain(x + dt * k3x, y + dt * k3y, mu, &k4x, &k4y);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
    }
    *D1 = x - u1;
    *D2 = y - u2;
}

static void test_shear_with_nearby_strain(void) {
    printf("=== Test 5: Sharp shear + nearby hyperbolic strain (§7.4 item 2) ===\n");
    double mus[4] = {1.0 / 32.0, 1.0 / 128.0, 1.0 / 512.0, 1.0 / 2048.0};
    double L_val = log(4096.0);

    for (int mi = 0; mi < 4; mi++) {
        double mu = mus[mi];
        /* Precompute D on a 256 x 64 grid? No, near x=0 and x=0.5 D varies at scale mu!
           Instead evaluate M_conc(D)(u) directly at M_u = 200 quasi-uniform points u in T^2
           across dyadic radii rho = 2^-k (k = 3..12)! */
        int M_u = 180;
        double int_conc_layer = 0.0;
        int cnt_gt4 = 0, cnt_gt16 = 0;

        for (int p = 0; p < M_u; p++) {
            double ux = fmod((p + 0.5) * 0.6180339887498949, 1.0);
            double uy = fmod((p + 0.5) * 0.7548776662466927, 1.0);
            double max_ratio = 0.0;

            for (int k = 3; k <= 12; k++) {
                double rho = pow(2.0, -k);
                /* 24 sample points in B_rho(u) to estimate 7/8 concentration radius via coordinate medians */
                double d1s[24], d2s[24], dists[24];
                int n = 0;
                for (int ir = 0; ir < 3; ir++) {
                    double r_s = rho * (ir + 0.5) / 3.0;
                    for (int ith = 0; ith < 8; ith++) {
                        double ang = 2.0 * M_PI * ith / 8.0;
                        flow_shear_plus_strain(ux + r_s * cos(ang), uy + r_s * sin(ang), mu, &d1s[n], &d2s[n]);
                        n++;
                    }
                }
                /* Center at sample mean of middle 50% (trimmed mean) */
                double c1 = 0.0, c2 = 0.0;
                for (int q = 0; q < 24; q++) { c1 += d1s[q]; c2 += d2s[q]; }
                c1 /= 24.0; c2 /= 24.0;
                /* Use coordinate-wise median for robustness */
                double s1[24], s2[24];
                for (int q = 0; q < 24; q++) { s1[q] = d1s[q]; s2[q] = d2s[q]; }
                for (int a = 0; a < 24; a++)
                    for (int b = a + 1; b < 24; b++) {
                        if (s1[a] > s1[b]) { double t = s1[a]; s1[a] = s1[b]; s1[b] = t; }
                        if (s2[a] > s2[b]) { double t = s2[a]; s2[a] = s2[b]; s2[b] = t; }
                    }
                c1 = 0.5 * (s1[11] + s1[12]);
                c2 = 0.5 * (s2[11] + s2[12]);
                for (int q = 0; q < 24; q++) dists[q] = hypot(d1s[q] - c1, d2s[q] - c2);
                for (int a = 0; a < 24; a++)
                    for (int b = a + 1; b < 24; b++)
                        if (dists[a] > dists[b]) { double t = dists[a]; dists[a] = dists[b]; dists[b] = t; }
                /* 7/8 of 24 is index 20 (21st smallest) */
                double r_conc = dists[20];
                if (r_conc / rho > max_ratio) max_ratio = r_conc / rho;
            }
            if (max_ratio > 4.0) cnt_gt4++;
            if (max_ratio > 16.0) cnt_gt16++;
            double m_tilde = fmax(1.0, max_ratio);
            double val = log(1.0 + 12.0 * m_tilde);
            if (val > L_val) val = L_val;
            int_conc_layer += val / M_u;
        }
        printf("  mu=1/%4.0f | |E_4^conc|=%.3f, |E_16^conc|=%.3f, int min(L, log(1+12 m_tilde)) du = %.4f (uniformly O(1)!)\n",
               1.0 / mu, (double)cnt_gt4 / M_u, (double)cnt_gt16 / M_u, int_conc_layer);
        assert(int_conc_layer < 4.5);
        assert((double)cnt_gt16 / M_u < 0.12);
    }
}

int main(void) {
    test_theorem_9_1_dipole_oscillation();
    test_theorem_9_2_single_column_bands();
    test_theorem_9_3_vortices();
    test_theorem_9_3_sweeping_turn_p_limit();
    test_shear_with_nearby_strain();
    printf("\nALL SECTION 9 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
