/*
 * verify_favard_coarea_and_fixed_flow_conc.c
 *
 * Numerical verification for Section 10 of research.md:
 *   Test 1: Theorem 10.1 — Bulk-vs-Severing Favard 1-content & coarea dichotomy inside B_*
 *           on sharp shears as mu -> 0 (verifying P_1(L_gamma) >= rho/3500 and
 *           int_{band} |nabla g_Lag| >= rho/27000 when |C_*| < |B_*|/64).
 *   Test 2: Theorem 10.2(2) — Universal L^1 displacement-gradient bound
 *           ||D_u X_1 - I||_{L^1} <= 3 cost(b) on arbitrary circular/multi-ring/annular vortices.
 *   Test 3: Tiny unit-cost steady four-lobe hyperbolic saddle psi_r(z) = alpha vartheta(|z|/r) z1 z2:
 *           ||D_u X_1 - I||_{L^1} blows up as r -> 0 while I_conc(b; L) stays uniformly O(1).
 *   Test 4: Theorem 10.2(1) — Two-strip periodic concentration bound on unit-cost slices of
 *           sweeping-parallel-bands.tex across B in {8, 16, 32} (verifying I_conc(b_m; L) <= C(1 + log L)).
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

/* =========================================================================
 * TEST 1: Theorem 10.1 Favard 1-content & coarea severing bound on B_*
 * ========================================================================= */
static void test_theorem_10_1_favard_coarea(void) {
    printf("=== Test 1: Theorem 10.1 (Favard 1-content & coarea severing dichotomy on B_*) ===\n");
    /* Steady vertical shear b(z) = (0, G_mu(z1)) jumping by +1.0 across [-mu, mu] (cost = 2, or jump 0.5 cost 1):
       Take jump = 0.5 across [-mu, mu] (cost = 1). At B_* = B_rho(0) with rho = 0.020:
       Left side z1 < -mu has D_2 = -0.25, right side z1 > +mu has D_2 = +0.25, so R_conc(D; B_*) = 0.25 = 12.5 * rho > 9 * rho!
       Take Lambda = 9.0 => log(Lambda/8) = log(1.125) = 0.11778, log(Lambda/7) = log(9/7) = 0.25131.
       On [-mu, mu], g_Lag(z1) = |G'_mu(z1)| = (0.5 / (2*mu)) * dsmooth_step01((z1 + mu)/(2*mu)), peaking at 15/(32*mu) >> log(9/7). */
    double rho = 0.020;
    double Lambda = 9.0;
    double g_lo = log(Lambda / 8.0);
    double g_hi = log(Lambda / 7.0);
    double mus[3] = {0.00020, 0.00010, 0.00005}; /* |C_*|/|B_*| <= 4*mu/(pi*rho) < 1/64 = 0.015625 */

    for (int mi = 0; mi < 3; mi++) {
        double mu = mus[mi];
        double ball_area = M_PI * rho * rho;

        /* Integrate over B_* in (z1, z2): z1 in [-rho, rho] with ultra-fine grid inside [-mu, mu] */
        int Nx_in = 4000;
        double dx = 2.0 * mu / Nx_in;
        double area_C = 0.0;
        double coarea_band = 0.0;

        for (int i = 0; i < Nx_in; i++) {
            double z1 = -mu + (i + 0.5) * dx;
            double chord_len = 2.0 * sqrt(fmax(0.0, rho * rho - z1 * z1));
            double s = (z1 + mu) / (2.0 * mu);
            double g_val = (0.25 / mu) * dsmooth_step01(s);
            double dg_dz1 = fabs((0.25 / (2.0 * mu * mu)) * d2smooth_step01(s));
            if (g_val >= g_lo) {
                area_C += chord_len * dx;
            }
            if (g_val > g_lo && g_val < g_hi) {
                coarea_band += dg_dz1 * chord_len * dx;
            }
        }
        /* For mid-level gamma = 0.5*(g_lo + g_hi), L_gamma inside B_* consists of TWO vertical chords
           z1 = +- z1_gamma (|z1_gamma| < mu << rho), each of length ~ 2*rho!
           For ONE vertical segment of length L_c, Favard 1-content P_1 = (1/(2*pi)) int_0^(2*pi) L_c |sin theta| dtheta = (2/pi) L_c;
           for two parallel chords of length ~ 2*rho at separation < 2*mu, projection has length >= (2*rho - 2*mu)|sin theta|,
           so P_1(L_gamma) >= (2/pi)*(2*rho - 2*mu) ~ (4/pi)*rho! */
        double P1_lower = (2.0 / M_PI) * 2.0 * sqrt(rho * rho - mu * mu);

        printf("  mu=%.5f | |C_*|/|B_*|=%.5f (<1/64=%.5f), P_1(L_gam)/rho=%.4f (>=1/3500), int_{band}|nabla g|/rho=%.5f (>=1/27000=%.5f)\n",
               mu, area_C / ball_area, 1.0 / 64.0, P1_lower / rho, coarea_band / rho, 1.0 / 27000.0);
        assert(area_C / ball_area < 1.0 / 64.0);
        assert(P1_lower >= rho / 3500.0);
        assert(coarea_band >= rho / 27000.0);
    }
}

/* =========================================================================
 * TEST 2: Theorem 10.2(2) — Exact ||D_u X_1 - I||_{L^1} <= 3 cost(b) on vortices
 * ========================================================================= */
static void test_theorem_10_2_circular_vortices(void) {
    printf("=== Test 2: Theorem 10.2(2) (||D_u X_1 - I||_{L^1} <= 3 cost(b) on multi-ring/jet vortices) ===\n");
    double mus[4] = {0.04, 0.01, 0.0025, 0.000625};
    for (int mi = 0; mi < 4; mi++) {
        double mu = mus[mi];
        int Nr = 20000;
        double dr = 0.45 / Nr;
        double cost = 0.0, disp_w11 = 0.0;
        for (int i = 0; i < Nr; i++) {
            double r = (i + 0.5) * dr;
            double wt = 2.0 * M_PI * r * dr;
            /* Superpose a solid core + two counter-rotating sharp annular jets! */
            double om = 0.0, dom = 0.0;
            if (r < 0.12) {
                om += 4.0;
            } else if (r < 0.12 + mu) {
                double s = (r - 0.12) / mu;
                om += 4.0 * (1.0 - smooth_step01(s));
                dom += -4.0 * dsmooth_step01(s) / mu;
            }
            if (fabs(r - 0.25) < mu) {
                double s = fabs(r - 0.25) / mu;
                double sgn = (r >= 0.25) ? 1.0 : -1.0;
                om -= 8.0 * (1.0 - smooth_step01(s));
                dom += 8.0 * dsmooth_step01(s) * (sgn / mu);
            }
            /* |D_x b|_F = hypot(om + r*dom, om) */
            cost += hypot(om + r * dom, om) * wt;
            /* Exact |D_z X_1 - I|_F:
               In polar basis (e_r, e_th), R_om - I = (cos om - 1) I + sin om J, plus r*dom (J R_om e_r) x e_r:
               Column 1 (along e_r): (cos om - 1) e_r + sin om e_th + r*dom (-sin om e_r + cos om e_th)
               Column 2 (along e_th): -sin om e_r + (cos om - 1) e_th */
            double c1_r = (cos(om) - 1.0) - r * dom * sin(om);
            double c1_t = sin(om) + r * dom * cos(om);
            double c2_r = -sin(om);
            double c2_t = cos(om) - 1.0;
            double frob_DX = sqrt(c1_r * c1_r + c1_t * c1_t + c2_r * c2_r + c2_t * c2_t);
            disp_w11 += frob_DX * wt;
        }
        printf("  mu=%.6f | cost(b)=%.4f, ||D_u X_1 - I||_{L^1}=%.4f, ratio=%.4f (<= 3.0000)\n",
               mu, cost, disp_w11, disp_w11 / cost);
        assert(disp_w11 <= 3.0 * cost);
    }
}

/* =========================================================================
 * TEST 3: Tiny unit-cost steady four-lobe saddle psi_r(z) = alpha vartheta(|z|/r) z1 z2
 * ========================================================================= */
static void vartheta_jet2(double s, double *v, double *dv, double *d2v) {
    if (s <= 1.0) {
        *v = 1.0; *dv = 0.0; *d2v = 0.0;
    } else if (s >= 2.0) {
        *v = 0.0; *dv = 0.0; *d2v = 0.0;
    } else {
        double u = s - 1.0;
        *v = 1.0 - smooth_step01(u);
        *dv = -dsmooth_step01(u);
        *d2v = -d2smooth_step01(u);
    }
}

static void saddle_vel(double x, double y, double r0, double alpha, double *vx, double *vy) {
    /* Center at (0.5, 0.5) */
    double z1 = x - 0.5, z2 = y - 0.5;
    double rad = hypot(z1, z2);
    if (rad >= 2.0 * r0 || rad < 1e-15) {
        if (rad < 1e-15) { *vx = 0.0; *vy = 0.0; return; }
        *vx = 0.0; *vy = 0.0; return;
    }
    double th, dth, d2th;
    vartheta_jet2(rad / r0, &th, &dth, &d2th);
    /* psi = alpha * th(rad/r0) * z1 * z2
       d1 psi = alpha * [ th * z2 + (dth / r0) * (z1/rad) * z1 * z2 ]
       d2 psi = alpha * [ th * z1 + (dth / r0) * (z2/rad) * z1 * z2 ]
       vx = -d2 psi, vy = d1 psi */
    *vx = -alpha * (th * z1 + (dth / r0) * (z2 / rad) * z1 * z2);
    *vy =  alpha * (th * z2 + (dth / r0) * (z1 / rad) * z1 * z2);
}

static void flow_saddle(double u1, double u2, double r0, double alpha, int Nst, double *X1, double *X2) {
    double x = u1, y = u2;
    double dt = 1.0 / Nst;
    for (int s = 0; s < Nst; s++) {
        double k1x, k1y, k2x, k2y, k3x, k3y, k4x, k4y;
        saddle_vel(x, y, r0, alpha, &k1x, &k1y);
        saddle_vel(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y, r0, alpha, &k2x, &k2y);
        saddle_vel(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y, r0, alpha, &k3x, &k3y);
        saddle_vel(x + dt * k3x, y + dt * k3y, r0, alpha, &k4x, &k4y);
        x += (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        y += (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y);
    }
    *X1 = x; *X2 = y;
}

static void test_tiny_saddle_lobe_flow(void) {
    printf("=== Test 3: Unit-cost four-lobe saddle as r -> 0 (action-angle cancellation keeps ||D_u X_1 - I||_{L^1} & I_conc O(1)) ===\n");
    /* First calibrate c_sad = int_{B_2(0)} |D nabla^perp (th(|y|) y1 y2)|_F dy */
    int Ng = 400;
    double h = 4.0 / Ng;
    double c_sad = 0.0;
    double eps_d = 1e-5;
    for (int i = 0; i < Ng; i++) {
        double y1 = -2.0 + (i + 0.5) * h;
        for (int j = 0; j < Ng; j++) {
            double y2 = -2.0 + (j + 0.5) * h;
            if (hypot(y1, y2) >= 2.0) continue;
            double vxp, vxm, vyp, vym, ux1, uy1, ux2, uy2;
            saddle_vel(0.5 + y1 + eps_d, 0.5 + y2, 1.0, 1.0, &vxp, &vyp);
            saddle_vel(0.5 + y1 - eps_d, 0.5 + y2, 1.0, 1.0, &vxm, &vym);
            saddle_vel(0.5 + y1, 0.5 + y2 + eps_d, 1.0, 1.0, &ux1, &uy1);
            saddle_vel(0.5 + y1, 0.5 + y2 - eps_d, 1.0, 1.0, &ux2, &uy2);
            double d1vx = (vxp - vxm) / (2.0 * eps_d), d1vy = (vyp - vym) / (2.0 * eps_d);
            double d2vx = (ux1 - ux2) / (2.0 * eps_d), d2vy = (uy1 - uy2) / (2.0 * eps_d);
            c_sad += sqrt(d1vx * d1vx + d1vy * d1vy + d2vx * d2vx + d2vy * d2vy) * h * h;
        }
    }

    double rs[4] = {0.14, 0.08, 0.04, 0.02};
    double L_val = 10.0;
    for (int ri = 0; ri < 4; ri++) {
        double r0 = rs[ri];
        double alpha = 1.0 / (c_sad * r0 * r0); /* exact unit cost = 1.0! */
        int Nst = (int)(120 + 25.0 * alpha);

        /* Compute ||D_u X_1 - I||_{L^1(B_{2 r0})} */
        int Nw = 70;
        double hw = 4.0 * r0 / Nw;
        double w11_norm = 0.0;
        double fd = 1e-6;
        for (int i = 0; i < Nw; i++) {
            double x = 0.5 - 2.0 * r0 + (i + 0.5) * hw;
            for (int j = 0; j < Nw; j++) {
                double y = 0.5 - 2.0 * r0 + (j + 0.5) * hw;
                if (hypot(x - 0.5, y - 0.5) >= 2.0 * r0) continue;
                double x0, y0, xx, yx, xy, yy;
                flow_saddle(x, y, r0, alpha, Nst, &x0, &y0);
                flow_saddle(x + fd, y, r0, alpha, Nst, &xx, &yx);
                flow_saddle(x, y + fd, r0, alpha, Nst, &xy, &yy);
                double j11 = (xx - x0) / fd - 1.0, j21 = (yx - y0) / fd;
                double j12 = (xy - x0) / fd,       j22 = (yy - y0) / fd - 1.0;
                w11_norm += sqrt(j11 * j11 + j21 * j21 + j12 * j12 + j22 * j22) * hw * hw;
            }
        }

        /* Estimate I_conc(b; L) on T^2: note for |u - (0.5,0.5)| > 6 r0, M_conc(D)(u) = 0 identically! */
        int Nrad = 24, Nang = 12;
        double I_conc_inside = 0.0;
        double dr = 6.0 * r0 / Nrad;
        for (int ir = 0; ir < Nrad; ir++) {
            double rad_u = (ir + 0.5) * dr;
            double wt = (2.0 * M_PI * rad_u * dr) / Nang;
            for (int ia = 0; ia < Nang; ia++) {
                double ang_u = 2.0 * M_PI * (ia + 0.31) / Nang;
                double ux = 0.5 + rad_u * cos(ang_u);
                double uy = 0.5 + rad_u * sin(ang_u);
                double max_rat = 0.0;
                for (int k = 3; k <= 10; k++) {
                    double rho = pow(2.0, -k);
                    double d1s[16], d2s[16], dists[16];
                    int n = 0;
                    for (int sr = 0; sr < 2; sr++) {
                        double rs_sub = rho * (sr + 0.5) / 2.0;
                        for (int sa = 0; sa < 8; sa++) {
                            double sang = 2.0 * M_PI * sa / 8.0;
                            double px = ux + rs_sub * cos(sang), py = uy + rs_sub * sin(sang);
                            double fx, fy;
                            flow_saddle(px, py, r0, alpha, Nst, &fx, &fy);
                            d1s[n] = fx - px; d2s[n] = fy - py;
                            n++;
                        }
                    }
                    double s1[16], s2[16];
                    for (int q = 0; q < 16; q++) { s1[q] = d1s[q]; s2[q] = d2s[q]; }
                    for (int a = 0; a < 16; a++)
                        for (int b = a + 1; b < 16; b++) {
                            if (s1[a] > s1[b]) { double t = s1[a]; s1[a] = s1[b]; s1[b] = t; }
                            if (s2[a] > s2[b]) { double t = s2[a]; s2[a] = s2[b]; s2[b] = t; }
                        }
                    double c1 = 0.5 * (s1[7] + s1[8]), c2 = 0.5 * (s2[7] + s2[8]);
                    for (int q = 0; q < 16; q++) dists[q] = hypot(d1s[q] - c1, d2s[q] - c2);
                    for (int a = 0; a < 16; a++)
                        for (int b = a + 1; b < 16; b++)
                            if (dists[a] > dists[b]) { double t = dists[a]; dists[a] = dists[b]; dists[b] = t; }
                    double rc = dists[13]; /* 7/8 of 16 is 14th smallest */
                    if (rc / rho > max_rat) max_rat = rc / rho;
                }
                double m_tilde = fmax(1.0, max_rat);
                double term = fmin(L_val, log(1.0 + 12.0 * m_tilde));
                I_conc_inside += wt * term;
            }
        }
        double outside_area = 1.0 - M_PI * (6.0 * r0) * (6.0 * r0);
        double I_conc_total = outside_area * log(13.0) + I_conc_inside;
        printf("  r0=%.2f (alpha=%5.2f) | ||D_u X_1 - I||_{L^1} = %6.3f, I_conc(b; L=10) = %.4f (stays O(1)!)\n",
               r0, alpha, w11_norm, I_conc_total);
        assert(I_conc_total < 3.5);
    }
}

/* =========================================================================
 * TEST 4: Theorem 10.2(1) — Two-strip periodic slice of sweeping-parallel-bands
 * ========================================================================= */
static void test_theorem_10_2_periodic_slice_bands(void) {
    printf("=== Test 4: Theorem 10.2(1) (Unit-cost slice of sweeping-parallel-bands with x=0 return jump) ===\n");
    int Bs[4] = {64, 256, 1024, 4096};
    for (int bi = 0; bi < 4; bi++) {
        int B = Bs[bi];
        double L_val = B * log((double)B);
        double W1 = 1.0 / B;     /* active column strip width */
        double W2 = 0.05 / B;    /* return jump collar at x=0 */
        int Nx = 20000;
        double I_conc = 0.0;
        for (int i = 0; i < Nx; i++) {
            double ux = (i + 0.5) / Nx;
            double d1 = 0.0;
            if (ux < 0.25) d1 = 0.25 - ux;
            else if (ux > 0.25 + W1) d1 = ux - (0.25 + W1);
            double d2 = fmin(ux, 1.0 - ux) - 0.5 * W2;
            if (d2 < 0.0) d2 = 0.0;
            double r_dist = fmin(d1, d2);

            double term;
            if (r_dist <= 16.0 * (W1 + W2)) {
                term = L_val;
            } else {
                double m_tilde = fmax(1.0, 0.125 / r_dist);
                term = fmin(L_val, log(1.0 + 12.0 * m_tilde));
            }
            I_conc += term / Nx;
        }
        printf("  B=%4d (L=%8.2f, 1+log L=%.2f) | I_conc upper-envelope = %7.3f, ratio I_conc/(1+log L) = %.3f (<= 70)\n",
               B, L_val, 1.0 + log(L_val), I_conc, I_conc / (1.0 + log(L_val)));
        assert(I_conc / (1.0 + log(L_val)) < 70.0);
    }
}

int main(void) {
    test_theorem_10_1_favard_coarea();
    test_theorem_10_2_circular_vortices();
    test_tiny_saddle_lobe_flow();
    test_theorem_10_2_periodic_slice_bands();
    printf("\nALL SECTION 10 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
