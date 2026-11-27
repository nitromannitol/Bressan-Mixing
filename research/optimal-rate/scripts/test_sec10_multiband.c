/*
 * Verification of Section 10 results:
 *   Test 1 (Thm 10.1): Elementary collapse x(1+log(1+1/x)) <= 2 x^{1/3},
 *          3-stride nesting, g(u) = (u/14)^{7/6} e^{-u/42} < 1 for u >= 168,
 *          and (10.2)->(10.3) optimization across 10,000 random (m, c, Delta, L).
 *   Test 2 (Prop 10.2 Parts 1 & 2): Steady shear semi-minor axis & multi-band
 *          saturation; sweeping step shear b_mu = (0, 0.01*g_mu(x1 - t)) exact
 *          deformed disk D_t^(q)(c), verifying p_q(z) in {x1 > t + mu} on 100%
 *          of the analytic box and uniform Omega(1) per band across Q = 6 scales.
 *   Test 3 (Prop 10.2 Parts 3 & 4): Relative vertical shear wrapping fraction
 *          on [0, 8*rho/B] (>= 1/4); exact signed slit-disk Cooperman derivative
 *          of a smooth compactly supported dipole (nonnegative on D \ B_{24a},
 *          signed integral = +Omega(rho / (J * a))).
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra scripts/test_sec10_multiband.c -lm -o /tmp/test_sec10 && /tmp/test_sec10 && rm -f /tmp/test_sec10
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static unsigned long long rng_state = 0x9e3779b97f4a7c15ULL;
static double rand_u(void) {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return (double)((rng_state * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}

static double bump_step(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double ea = exp(-1.0 / t), eb = exp(-1.0 / (1.0 - t));
    return ea / (ea + eb);
}

static double phi0(double s) {
    if (s <= 2.0) return 1.0;
    if (s >= 8.0) return 0.0;
    return 1.0 - bump_step((s - 2.0) / 6.0);
}

static double dphi0(double s) {
    double h = 1e-5;
    if (s <= 2.0 || s >= 8.0) return 0.0;
    return (phi0(s + h) - phi0(s - h)) / (2.0 * h);
}

static int test1_thm101(void) {
    printf("[Test 1: Thm 10.1 — Multi-band weighted pair-stretching & scale-drop optimization]\n");
    int ok = 1;

    /* 1a: max_{x in (0, 1]} x^{2/3} (1 + log(1 + 1/x)) <= 1 + log 2 < 2 */
    double max_col = 0.0;
    for (int i = 1; i <= 10000; i++) {
        double x = exp(-20.0 * (10000 - i) / 10000.0);
        double v = pow(x, 2.0/3.0) * (1.0 + log(1.0 + 1.0 / x));
        if (v > max_col) max_col = v;
    }
    printf("  max x^{2/3}(1+log(1+1/x)) on (0,1] = %.6f (<= 1+log2 = %.6f < 2)\n", max_col, 1.0 + log(2.0));
    if (max_col > 1.0 + log(2.0) + 1e-6) ok = 0;

    /* 1b: max_{u >= 168} (u/14)^{7/6} e^{-u/42} */
    double max_g = 0.0;
    for (int i = 0; i <= 10000; i++) {
        double u = 168.0 + 0.1 * i;
        double g = pow(u / 14.0, 7.0/6.0) * exp(-u / 42.0);
        if (g > max_g) max_g = g;
    }
    printf("  max_{u>=168} (u/14)^{7/6} e^{-u/42} = %.6f (< 1)\n", max_g);
    if (max_g >= 1.0) ok = 0;

    /* 1c: Direct check of (10.2) -> (10.3) optimization across 10,000 random (m, c, delta_rel, L) */
    double max_ratio = 0.0;
    int viol = 0;
    for (int it = 0; it < 10000; it++) {
        double m = pow(10.0, -6.0 * rand_u());              /* in [1e-6, 1] */
        double c = pow(10.0, -20.0 + 24.0 * rand_u());      /* in [1e-20, 1e4] */
        double L = 210.0 + 1e6 * pow(10.0, -6.0 * rand_u());/* L >= 210 => L_rho > 202 */
        double Lrho = L - log(2000.0);
        double drel = (it % 10 == 0) ? 0.0 : exp(-Lrho * 1.2 * rand_u());
        double Delta = c * drel;

        long long Qmax = (long long)floor(Lrho / 10.0);
        double best = m * L;
        double denom = fmax(drel, exp(-Lrho));
        double logW = log(Lrho) - log(denom);
        double xstar = logW / 14.0;
        double xtilde = sqrt(5e16 * c * Lrho / (4.0 * m));
        long long cands[4];
        cands[0] = Qmax;
        cands[1] = (logW >= 192.0) ? (long long)ceil(Lrho / xstar) : Qmax;
        cands[2] = (logW >= 192.0 && xtilde >= 12.0 && xtilde <= xstar) ? (long long)ceil(Lrho / xtilde) : Qmax;
        cands[3] = 1;
        for (int j = 0; j < 4; j++) {
            long long Q = cands[j];
            if (Q < 1) Q = 1;
            if (Q > Qmax) Q = Qmax;
            double x = Lrho / (double)Q;
            if (x < 10.0) continue;
            double t4 = (Delta == 0.0) ? 0.0
                      : 3e16 * exp(2.0 * x) * pow((double)Q, 5.0/6.0) * pow(c, 5.0/6.0) * pow(Delta, 1.0/6.0);
            double rhs = 26.0 * m + 4.0 * m * x + 3.2e7 * (double)Q * c + t4;
            if (rhs < best) best = rhs;
        }
        double log_term = (Delta == 0.0) ? 1e300 : log(M_E + c * L / Delta);
        double target = 210.0 * m + 1e28 * fmax(sqrt(m * c * L), c * L / log_term);
        double rat = best / target;
        if (rat > max_ratio) max_ratio = rat;
        if (rat > 1.0) viol++;
    }
    printf("  10,000 random (m, c, Delta, L) checks of (10.2)->(10.3): viol=%d, max best/target=%.4e (<=1)\n",
           viol, max_ratio);
    if (viol > 0) ok = 0;
    return ok ? 0 : 1;
}

static int test2_prop102_parts12(void) {
    printf("\n[Test 2: Prop 10.2 Parts 1 & 2 — Steady shear saturation & sweeping step shear]\n");
    int ok = 1;

    /* 2a: Steady shear ellipse semi-minor axis b_min = rho / sqrt(lambda_max) < 3*alpha*rho <= 0.5*delta */
    double Rbs[3] = { 20.0, 100.0, 1000.0 };
    for (int k = 0; k < 3; k++) {
        double Rb = Rbs[k];
        double al = 1.0 / (6.0 * Rb);
        double M = 1.0 / (3.0 * al);
        double lmax = 0.5 * (2.0 + M*M + M*sqrt(M*M + 4.0));
        double bmin_over_delta = Rb / sqrt(lmax);
        printf("  steady shear (Rb=%.0f, alpha=%.5f): b_min/delta = %.6f (< 0.5)\n",
               Rb, al, bmin_over_delta);
        if (bmin_over_delta >= 0.5) ok = 0;
    }

    /* 2b: Sweeping step shear b_mu = (0, 0.01 * g_mu(x1 - t)) on Q=6 scales:
     * Verify exact closest point p_q(z) = q_* in {x1 > t + mu} on 100% of our analytic box
     * and compute the band-q integral value (should be uniform in q!). */
    double lam0 = 0.01;
    int box_viol = 0;
    int Nxi1 = 16, Nxi2 = 16, Nd1 = 16;
    double band_vals[6];
    for (int q = 1; q <= 6; q++) {
        double rho = pow(4.0, -(double)q) / 64.0;
        double mu = rho / 100.0;
        /* In scaled coordinates X = (x1 - t)/rho, Y = (x2 - y0)/rho, the geometry is
         * EXACTLY scale-invariant in q! Still run with actual rho_q to verify no drift. */
        double integral = 0.0;
        double h1 = (0.125 * rho) / Nxi1;
        double h2 = (0.08 * rho) / Nxi2;
        double hd = (0.05 * rho) / Nd1;
        for (int i1 = 0; i1 < Nxi1; i1++) {
            double xi1 = (-0.25 + 0.125 * (i1 + 0.5) / Nxi1) * rho;
            for (int i2 = 0; i2 < Nxi2; i2++) {
                double xi2 = (0.12 + 0.08 * (i2 + 0.5) / Nxi2) * rho;
                for (int id = 0; id < Nd1; id++) {
                    double d1 = (0.65 + 0.05 * (id + 0.5) / Nd1) * rho;
                    /* Exact radial projection q_* onto right circular arc */
                    double dx = xi1 + d1, dy = xi2;
                    double rad_O = hypot(dx, dy);
                    double r_star = rho - rad_O;
                    double qsx = -d1 + rho * dx / rad_O;
                    double qsy = rho * dy / rad_O;
                    if (qsx <= mu) box_viol++;

                    /* Brute-force check over 200 angles on left deformed boundary {q1 <= mu} */
                    double min_left = 1e9;
                    for (int ia = 0; ia < 200; ia++) {
                        double th = 2.0 * M_PI * ia / 200.0;
                        double u1 = -d1 + rho * cos(th);
                        double u2 = rho * sin(th);
                        if (u1 > mu) continue;
                        /* G(t, u1) - G0 = lam0 * u1 for u1 <= -mu, smooth in [-mu, mu] */
                        double dG = (u1 <= -mu) ? (lam0 * u1) : (lam0 * (-mu) * (mu - u1) / (2.0 * mu));
                        double qx = u1, qy = u2 + dG;
                        double dist_l = hypot(xi1 - qx, xi2 - qy);
                        if (dist_l < min_left) min_left = dist_l;
                    }
                    if (min_left <= r_star) box_viol++;

                    /* Integrand at p = q_*: lam0 * (qsy - xi2) / r_star^2 */
                    double val = lam0 * fabs(qsy - xi2) / (r_star * r_star);
                    /* Integrate over t in [1/8, 1/4] (factor 1/8), z1 in A_q (h1), c1 (hd), c2 (h2), div by pi*rho^2 */
                    integral += (0.125 / (M_PI * rho * rho)) * val * h1 * h2 * hd;
                }
            }
        }
        band_vals[q - 1] = integral;
    }
    printf("  sweeping step shear box checks: viol=%d, per-band integrals across q=1..6:\n   ", box_viol);
    for (int q = 0; q < 6; q++) printf(" %.6e", band_vals[q]);
    printf(" (uniform Omega(1) per band!)\n");
    if (box_viol > 0 || band_vals[5] < 1e-7 || fabs(band_vals[5] - band_vals[0]) / band_vals[0] > 1e-6) ok = 0;
    return ok ? 0 : 1;
}

static void add_vortex(double x, double y, double cx, double cy, double a, double sgn,
                       double *wx, double *wy) {
    double dx = x - cx, dy = y - cy;
    double r = hypot(dx, dy);
    if (r < 1e-12 || r >= 8.0 * a) return;
    double dp = dphi0(r / a) / (a * r);
    *wx += sgn * dp * dy;
    *wy += sgn * (-dp * dx);
}

static double closest_slit(double x, double y, double *px, double *py) {
    double rx = x, ry = y - 0.5;
    double rr = hypot(rx, ry);
    double best_d = 1.0 - rr;
    double bx = (rr > 1e-12) ? rx / rr : 1.0;
    double by = 0.5 + ((rr > 1e-12) ? ry / rr : 0.0);
    double qx = 0.0;
    double qy = (y > 0.0) ? 0.0 : (y < -2.0 ? -2.0 : y);
    double df = hypot(x - qx, y - qy);
    if (df < best_d) { best_d = df; bx = qx; by = qy; }
    *px = bx; *py = by;
    return best_d;
}

static int test3_prop102_parts34(void) {
    printf("\n[Test 3: Prop 10.2 Parts 3 & 4 — Decoupled E(1) shift fraction & signed slit-disk dipole]\n");
    int ok = 1;

    /* 3a: Periodic vertical shear wrapping fraction on [0, 64*rho/B] with B >= 768 */
    int Bs[3] = { 768, 1500, 3000 };
    double rho = 1.0 / 6400.0, J = 1000.0;
    for (int k = 0; k < 3; k++) {
        int B = Bs[k];
        double per = (6.0 * rho / (B * J)) / 100.0; /* 64*rho*h_B <= 6*rho/(100*B*J) */
        int N = 40000;
        double sum_frac = 0.0;
        double xmax = 64.0 * rho / B;
        for (int i = 0; i < N; i++) {
            double x1 = xmax * (i + 0.5) / N;
            /* Delta s(x1) = rho/(8*pi*J) * sin(2*pi*x1/rho) - (1/(64*J)) * x1 (worst-case counter-slope) */
            double s = (rho / (8.0 * M_PI * J)) * sin(2.0 * M_PI * x1 / rho) - (1.0 / (64.0 * J)) * x1;
            double th = fmod(s, per) / per;
            if (th < 0.0) th += 1.0;
            sum_frac += 2.0 * fmin(th, 1.0 - th);
        }
        double avg_flip = sum_frac / N;
        printf("  Part 3 shift-flip fraction (B=%4d): %.5f (>= 0.25)\n", B, avg_flip);
        if (avg_flip < 0.25) ok = 0;
    }

    /* 3b: Signed slit-disk Cooperman derivative of smooth compactly supported symmetric dipole */
    double as[3] = { 0.02, 0.005, 0.00125 };
    int neg_outer_viol = 0;
    for (int ia = 0; ia < 3; ia++) {
        double a = as[ia];
        int Nr = 250, Nth = 300;
        double rmin = 0.1 * a, rmax = 1.6;
        double lrmin = log(rmin), lrmax = log(rmax);
        double dlr = (lrmax - lrmin) / Nr, dth = 2.0 * M_PI / Nth;
        double signed_int = 0.0, inner_int = 0.0, outer_int = 0.0;
        for (int ir = 0; ir < Nr; ir++) {
            double rad = exp(lrmin + (ir + 0.5) * dlr);
            double dr = rad * dlr;
            for (int it = 0; it < Nth; it++) {
                double th = (it + 0.5) * dth;
                double x = rad * cos(th), y = rad * sin(th);
                if (x*x + (y - 0.5)*(y - 0.5) >= 1.0) continue;
                double px, py;
                double d = closest_slit(x, y, &px, &py);
                if (d < 0.05 * a) continue;
                double wzx = 0.0, wzy = 0.0, wpx = 0.0, wpy = 0.0;
                add_vortex(x, y, 4.0*a, 0.0, a, -1.0, &wzx, &wzy);
                add_vortex(x, y, -4.0*a, 0.0, a, +1.0, &wzx, &wzy);
                add_vortex(px, py, 4.0*a, 0.0, a, -1.0, &wpx, &wpy);
                add_vortex(px, py, -4.0*a, 0.0, a, +1.0, &wpx, &wpy);
                double val = ((wzx - wpx)*(px - x) + (wzy - wpy)*(py - y)) / (d * d);
                if (rad > 24.0 * a && val < -1e-12) neg_outer_viol++;
                double dA = rad * dr * dth;
                signed_int += val * dA;
                if (rad <= 24.0 * a) inner_int += val * dA; else outer_int += val * dA;
            }
        }
        printf("  Part 4 signed slit-disk (a=%.5f): signed=%+8.3f (a*signed=%+.4f), inner=%+.4f, outer=%+.3f\n",
               a, signed_int, a * signed_int, inner_int, outer_int);
        if (a * signed_int < 0.5) ok = 0;
    }
    printf("  Part 4 outer nonnegativity violations (r > 24a): %d\n", neg_outer_viol);
    if (neg_outer_viol > 0) ok = 0;
    return ok ? 0 : 1;
}

int main(void) {
    int f1 = test1_thm101();
    int f2 = test2_prop102_parts12();
    int f3 = test3_prop102_parts34();
    printf("\nSUMMARY: Test1=%s Test2=%s Test3=%s\n",
           f1?"FAIL":"PASS", f2?"FAIL":"PASS", f3?"FAIL":"PASS");
    return (f1 || f2 || f3) ? 1 : 0;
}
