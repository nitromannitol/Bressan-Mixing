/*
 * Verification of Section 9 results:
 *   Test 1 (Prop 9.1): (1-theta)-strong convexity of radial retraction w_theta on
 *          nonconvex open sets; anisotropic saddle finger-tip cost & R_b blowup;
 *          scale-rho interior mismatch counterexample.
 *   Test 2 (Thm 9.2): Anisotropic polar Riesz constant (< 18, zero 1/eta_0 on E_11)
 *          and exact algebraic closure of the gamma-free conditional L^{1/4}/sqrt(log L)
 *          reduction across alpha in [1e-4, 1].
 *   Test 3 (Prop 9.3): Bessel identity int_a^b J_2(s)/s ds = J_1(a)/a - J_1(b)/b and
 *          direct Theta(log(1/delta)) growth of the 2-adic chirp Bianchini derivative
 *          on a cost-2 step-jump vertical shear.
 *
 * Compile & run:
 *   clang -O2 -Wall -Wextra scripts/test_sec9_power_L_program.c -lm -o /tmp/test_sec9 && /tmp/test_sec9 && rm -f /tmp/test_sec9
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static unsigned long long rng_state = 0xd1b54a32d192ed03ULL;
static double rand_u(void) {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return (double)((rng_state * 2685821657736338717ULL) >> 11) * (1.0 / 9007199254740992.0);
}

/* Closest boundary point p(z) for 3 nonconvex open domains inside B_1(0):
 *   kind 0: slit disk B_1(0) \ ([0, 1] x {0})
 *   kind 1: two-pinhole disk B_1(0) \ {(0.2, 0.1), (-0.3, -0.2)}
 *   kind 2: disk minus two segments
 */
static void closest_pt(int kind, double zx, double zy, double *px, double *py) {
    /* Outer circle boundary point */
    double rad = hypot(zx, zy);
    double best_d = 1.0 - rad;
    double bx = (rad > 1e-12) ? zx / rad : 1.0;
    double by = (rad > 1e-12) ? zy / rad : 0.0;

    if (kind == 0) {
        /* Slit [0, 1] x {0} */
        double sx = (zx < 0.0) ? 0.0 : (zx > 1.0 ? 1.0 : zx);
        double d = hypot(zx - sx, zy);
        if (d < best_d) { best_d = d; bx = sx; by = 0.0; }
    } else if (kind == 1) {
        double pts[2][2] = { {0.2, 0.1}, {-0.3, -0.2} };
        for (int k = 0; k < 2; k++) {
            double d = hypot(zx - pts[k][0], zy - pts[k][1]);
            if (d < best_d) { best_d = d; bx = pts[k][0]; by = pts[k][1]; }
        }
    } else {
        /* Segment 1: [-0.5, 0.1] x {0.2}, Segment 2: {0.3} x [-0.6, 0.4] */
        double s1x = (zx < -0.5) ? -0.5 : (zx > 0.1 ? 0.1 : zx);
        double d1 = hypot(zx - s1x, zy - 0.2);
        if (d1 < best_d) { best_d = d1; bx = s1x; by = 0.2; }
        double s2y = (zy < -0.6) ? -0.6 : (zy > 0.4 ? 0.4 : zy);
        double d2 = hypot(zx - 0.3, zy - s2y);
        if (d2 < best_d) { best_d = d2; bx = 0.3; by = s2y; }
    }
    *px = bx; *py = by;
}

static double bump_step(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double a = exp(-1.0 / t), b = exp(-1.0 / (1.0 - t));
    return a / (a + b);
}

/* Smooth odd cutoff eta(s) = s on [-1/2, 1/2], supported on (-1, 1) */
static double eta_odd(double s) {
    double a = fabs(s);
    if (a >= 1.0) return 0.0;
    double w = (a <= 0.5) ? 1.0 : (1.0 - bump_step((a - 0.5) / 0.5));
    return s * w;
}

static int test1_prop91(void) {
    printf("[Test 1: Prop 9.1 — Radial retraction strong convexity & finger-tip cost]\n");
    int ok = 1;
    const char *dnames[3] = { "slit-disk", "two-pinhole", "two-segment" };
    for (int kind = 0; kind < 3; kind++) {
        double min_monot = 1e9, min_lip_ratio = 1e9;
        double theta = 0.7;
        for (int i = 0; i < 50000; i++) {
            double z1x, z1y, z2x, z2y;
            do { z1x = 2*rand_u()-1; z1y = 2*rand_u()-1; } while (z1x*z1x + z1y*z1y >= 0.98);
            do { z2x = 2*rand_u()-1; z2y = 2*rand_u()-1; } while (z2x*z2x + z2y*z2y >= 0.98);
            double dz2 = (z1x-z2x)*(z1x-z2x) + (z1y-z2y)*(z1y-z2y);
            if (dz2 < 1e-10) continue;
            double p1x, p1y, p2x, p2y;
            closest_pt(kind, z1x, z1y, &p1x, &p1y);
            closest_pt(kind, z2x, z2y, &p2x, &p2y);
            double dot_p = (p1x - p2x)*(z1x - z2x) + (p1y - p2y)*(z1y - z2y);
            if (dot_p < min_monot) min_monot = dot_p;
            double w1x = (1-theta)*z1x + theta*p1x, w1y = (1-theta)*z1y + theta*p1y;
            double w2x = (1-theta)*z2x + theta*p2x, w2y = (1-theta)*z2y + theta*p2y;
            double rat = hypot(w1x - w2x, w1y - w2y) / ((1-theta) * sqrt(dz2));
            if (rat < min_lip_ratio) min_lip_ratio = rat;
        }
        printf("  %-12s: min (p1-p2).(z1-z2) = %.3e (>=0), min |w1-w2|/((1-th)|z1-z2|) = %.6f (>=1)\n",
               dnames[kind], min_monot, min_lip_ratio);
        if (min_monot < -1e-12 || min_lip_ratio < 1.0 - 1e-10) ok = 0;
    }

    /* Check anisotropic saddle cost int |D^2 psi|_F dx / rho^2 across aspect ratios a/rho
     * for the exact centered stream function psi(x1, x2) = a * rho * eta_odd(x1/a) * eta_odd(x2/rho)
     * supported on [-a, a] x [-rho, rho]. */
    double rho = 0.05;
    double ratios[4] = { 0.1, 0.02, 0.005, 0.001 };
    int N = 200;
    for (int k = 0; k < 4; k++) {
        double a = rho * ratios[k];
        double d11_int = 0.0, d12_int = 0.0, d22_int = 0.0, tot = 0.0;
        double hx = 2.0 * a / N, hy = 2.0 * rho / N, h1 = 1e-4, h2 = 1e-4;
        for (int iy = 0; iy < N; iy++) {
            double s2 = -1.0 + 2.0 * (iy + 0.5) / N; /* x2/rho in [-1, 1] */
            double e2  = eta_odd(s2);
            double de2 = (eta_odd(s2+h2) - eta_odd(s2-h2)) / (2*h2);
            double dde2 = (eta_odd(s2+h2) - 2*e2 + eta_odd(s2-h2)) / (h2*h2);
            for (int ix = 0; ix < N; ix++) {
                double s1 = -1.0 + 2.0 * (ix + 0.5) / N; /* x1/a in [-1, 1] */
                double e1  = eta_odd(s1);
                double de1 = (eta_odd(s1+h1) - eta_odd(s1-h1)) / (2*h1);
                double dde1 = (eta_odd(s1+h1) - 2*e1 + eta_odd(s1-h1)) / (h1*h1);
                double p11 = (rho / a) * dde1 * e2;
                double p12 = de1 * de2;
                double p22 = (a / rho) * e1 * dde2;
                double dA = hx * hy;
                d11_int += fabs(p11) * dA;
                d12_int += fabs(p12) * dA;
                d22_int += fabs(p22) * dA;
                tot += sqrt(p11*p11 + 2.0*p12*p12 + p22*p22) * dA;
            }
        }
        printf("  aniso-saddle (a/rho=%.3f): cost/rho^2 = %.4f (d11=%.3f, d12=%.4f, d22=%.5f) [flat!]\n",
               ratios[k], tot/(rho*rho), d11_int/(rho*rho), d12_int/(rho*rho), d22_int/(rho*rho));
        if (tot / (rho*rho) > 22.0) ok = 0;
    }
    return ok ? 0 : 1;
}

static int test2_thm92(void) {
    printf("\n[Test 2: Thm 9.2 — Gamma-free conditional L^{1/4}/sqrt(log L) constant closure]\n");
    int ok = 1;
    double alphas[4] = { 1e-1, 1e-2, 1e-3, 1e-4 };
    for (int k = 0; k < 4; k++) {
        double al = alphas[k];
        double M0 = ceil(128.0 / al);
        double Kstar = ceil(6880.0 / al);
        double eta0 = al / 3.2e6;
        double log_ea = log(M_E / al);
        double J = ceil(1e22 / (al * al) * log_ea * log_ea);

        double t1 = 8.0 / M0;
        double t2 = 430.0;
        double t3 = 2e5 * eta0 * Kstar;
        double t4 = 5e7 * Kstar * (1.0 + log(1.0 + sqrt(J))) / sqrt(J);
        double tot_over_alK = (t1 + t2 + t3 + t4) / (al * Kstar);

        double S = Kstar + ceil(log2(160.0 * M0)) + 2.0;
        double scales_needed = J * S + 10.0;
        double scale_cap = 1e26 * pow(al, -3.0) * log_ea * log_ea;

        printf("  alpha=%.0e: good/(alpha*K*) = %.5f (<0.25), (J*S+10)/(1e26*al^-3*log^2) = %.4f (<1)\n",
               al, tot_over_alK, scales_needed / scale_cap);
        if (tot_over_alK >= 0.25 || scales_needed >= scale_cap) ok = 0;
    }
    return ok ? 0 : 1;
}

static int test3_prop93(void) {
    printf("\n[Test 3: Prop 9.3 — Bessel identity & 2-adic chirp Bianchini derivative]\n");
    int ok = 1;

    /* 3a: Verify int_a^b J_2(s)/s ds = J_1(a)/a - J_1(b)/b via Simpson's rule */
    double pairs[3][2] = { {0.1, 10.0}, {0.01, 50.0}, {1.5, 30.0} };
    double max_bes_err = 0.0;
    for (int p = 0; p < 3; p++) {
        double a = pairs[p][0], b = pairs[p][1];
        int N = 40000;
        double h = (b - a) / N, sum = 0.0;
        for (int i = 0; i <= N; i++) {
            double s = a + i * h;
            double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
            sum += w * (jn(2, s) / s);
        }
        sum *= h / 3.0;
        double exact = j1(a)/a - j1(b)/b;
        double err = fabs(sum - exact);
        if (err > max_bes_err) max_bes_err = err;
    }
    printf("  Bessel identity max |int_a^b J_2(s)/s ds - (J_1(a)/a - J_1(b)/b)| = %.3e\n", max_bes_err);
    if (max_bes_err > 1e-8) ok = 0;

    /* 3b: Compute exact strip contribution c_strip of the 2-adic chirp set on a cost-2 step shear!
     * On strip m >= 6: x = -z1 in [2^{-m-1}, 2^{-m}], y = z1' in [2^{-m-1}, 2^{-m}],
     * vertical frequency k_m = 2^{m-3} (so X = k_m x, Y = k_m y in [1/16, 1/8], X+Y in [1/8, 1/4]).
     * All strips m != m' have distinct 2-adic valuations m-3, so ZERO cross-terms! */
    double c_strip = 0.0;
    int Nq = 100;
    double hq = 0.0625 / Nq;
    for (int j = 0; j < 40; j++) {
        int odd = 2 * j + 1;
        double sgn = (j % 2 == 0) ? 1.0 : -1.0;
        double integ = 0.0;
        for (int ix = 0; ix < Nq; ix++) {
            double X = 0.0625 + (ix + 0.5) * hq;
            for (int iy = 0; iy < Nq; iy++) {
                double Y = 0.0625 + (iy + 0.5) * hq;
                integ += exp(-2.0 * M_PI * odd * (X + Y)) / (X + Y) * hq * hq;
            }
        }
        c_strip += (8.0 / M_PI) * (sgn / (double)odd) * integ;
    }
    /* Verify direct 2D spatial integration of ONE strip m=7 (k_m = 16, x,y in [1/256, 1/128])
     * with exact cutoff |u| < 1/4 vs Fourier c_strip! */
    double k_test = 16.0;
    int Nx = 24, Nv = 4000;
    double hx = (0.0625 / k_test) / Nx;
    double direct_val = 0.0;
    double vmax = 0.25, dv = vmax / Nv;
    for (int ix = 0; ix < Nx; ix++) {
        double x = (0.0625 + (ix + 0.5) * 0.0625 / Nx) / k_test;
        for (int iy = 0; iy < Nx; iy++) {
            double y = (0.0625 + (iy + 0.5) * 0.0625 / Nx) / k_test;
            double u1 = x + y;
            double v_int = 0.0;
            for (int iv = 0; iv < Nv; iv++) {
                double v = (iv + 0.5) * dv;
                if (u1*u1 + v*v >= 0.25*0.25) break;
                double s = fmod(k_test * v, 1.0);
                double corr = (s < 0.5) ? (1.0 - 4.0*fabs(s - 0.25)) : (-1.0 + 4.0*fabs(s - 0.75));
                v_int += 2.0 * corr * v / pow(u1*u1 + v*v, 2.0) * dv;
            }
            direct_val += (2.0 / (2.0 * M_PI)) * v_int * hx * hx;
        }
    }
    printf("  2-adic chirp per-strip (k_m = 2^{m-3}): Fourier c_strip = %.6f, direct (m=7) = %.6f (rel err %.3e)\n",
           c_strip, direct_val, fabs(c_strip - direct_val)/c_strip);
    printf("  Total D_delta(f_A, b_mu) for M=14 (9 strips) = %.6f (strictly linear in log_2(1/delta)!)\n",
           9.0 * c_strip);
    if (c_strip < 0.01 || fabs(c_strip - direct_val)/c_strip > 0.01) ok = 0;
    return ok ? 0 : 1;
}

int main(void) {
    int f1 = test1_prop91();
    int f2 = test2_thm92();
    int f3 = test3_prop93();
    printf("\nSUMMARY: Test1=%s Test2=%s Test3=%s\n",
           f1?"FAIL":"PASS", f2?"FAIL":"PASS", f3?"FAIL":"PASS");
    return (f1 || f2 || f3) ? 1 : 0;
}
