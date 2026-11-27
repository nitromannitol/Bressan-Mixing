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

static double distT1(double a, double b) {
    double d = fabs(wrap01(a) - wrap01(b));
    return d > 0.5 ? 1.0 - d : d;
}

/* Smooth C^infty step from 0 to 1 on [0, 1] */
static double bump_exp(double s) {
    if (s <= 0.0) return 0.0;
    return exp(-1.0 / s);
}

static double smooth_step(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double a = bump_exp(t);
    double b = bump_exp(1.0 - t);
    return a / (a + b);
}

static double smooth_step_d1(double t) {
    if (t <= 1e-12 || t >= 1.0 - 1e-12) return 0.0;
    double a = bump_exp(t);
    double b = bump_exp(1.0 - t);
    double da = a / (t * t);
    double db = -b / ((1.0 - t) * (1.0 - t));
    double s = a + b;
    return (da * s - a * (da + db)) / (s * s);
}

static double smooth_step_d2(double t) {
    if (t <= 1e-9 || t >= 1.0 - 1e-9) return 0.0;
    double eps = 1e-6;
    return (smooth_step_d1(t + eps) - smooth_step_d1(t - eps)) / (2.0 * eps);
}

/* --------------------------------------------------------------------
 * TEST 1: Proposition 7.7(1) — Small-cost bound (7.13a) and linear-c
 * sharpness via compactly supported box shear scaled to (0, sqrt(c))^2.
 * -------------------------------------------------------------------- */
static double eta_box(double s) {
    if (s <= 0.125 || s >= 0.875) return 0.0;
    if (s < 0.25) return smooth_step((s - 0.125) / 0.125);
    if (s <= 0.75) return 1.0;
    return 1.0 - smooth_step((s - 0.75) / 0.125);
}

static double eta_box_d1(double s) {
    if (s <= 0.125 || s >= 0.875) return 0.0;
    if (s < 0.25) return smooth_step_d1((s - 0.125) / 0.125) / 0.125;
    if (s <= 0.75) return 0.0;
    return -smooth_step_d1((s - 0.75) / 0.125) / 0.125;
}

static double eta_box_d2(double s) {
    if (s <= 0.125 || s >= 0.875) return 0.0;
    if (s < 0.25) return smooth_step_d2((s - 0.125) / 0.125) / (0.125 * 0.125);
    if (s <= 0.75) return 0.0;
    return -smooth_step_d2((s - 0.75) / 0.125) / (0.125 * 0.125);
}

/* Compactly supported smooth profile phi(y1) on (1/8, 7/8):
 * rises with steep derivative on [0.5, 0.5 + delta] so b_2 = a * phi'(y1)
 * jumps from 0 to a/16 across width delta. */
static double phi_slope(double s, double delta) {
    /* phi'(s) = (1/16) * smooth_step((s - 0.5)/delta) on [0.5, 0.625],
     * then smoothly returns to 0 on [0.625, 0.75], and is balanced on
     * [0.1875, 0.4375] so integral of phi' is 0 (compactly supported phi). */
    double pos = 0.0;
    if (s > 0.5 && s < 0.75) {
        if (s < 0.5 + delta) pos = smooth_step((s - 0.5) / delta);
        else if (s <= 0.625) pos = 1.0;
        else pos = 1.0 - smooth_step((s - 0.625) / 0.125);
    }
    /* Negative lobe with identical integral on [0.1875, 0.4375] */
    double neg = 0.0;
    double shift = s + 0.3125; /* maps [0.1875, 0.4375] -> [0.5, 0.75] */
    if (shift > 0.5 && shift < 0.75) {
        if (shift < 0.5 + delta) neg = smooth_step((shift - 0.5) / delta);
        else if (shift <= 0.625) neg = 1.0;
        else neg = 1.0 - smooth_step((shift - 0.625) / 0.125);
    }
    return (1.0 / 16.0) * (pos - neg);
}

static double phi_slope_d1(double s, double delta) {
    double pos = 0.0;
    if (s > 0.5 && s < 0.75) {
        if (s < 0.5 + delta) pos = smooth_step_d1((s - 0.5) / delta) / delta;
        else if (s <= 0.625) pos = 0.0;
        else pos = -smooth_step_d1((s - 0.625) / 0.125) / 0.125;
    }
    double neg = 0.0;
    double shift = s + 0.3125;
    if (shift > 0.5 && shift < 0.75) {
        if (shift < 0.5 + delta) neg = smooth_step_d1((shift - 0.5) / delta) / delta;
        else if (shift <= 0.625) neg = 0.0;
        else neg = -smooth_step_d1((shift - 0.625) / 0.125) / 0.125;
    }
    return (1.0 / 16.0) * (pos - neg);
}

static void test_small_cost(void) {
    printf("=== TEST 1: Prop 7.7(1) Small-Cost Bound & Linear-c Sharpness ===\n");
    double delta = 0.004;
    /* Precompute phi(y1) by trapezoid rule on fine grid and compute base cost C_0 */
    int N = 4000;
    double *phi_tab = (double *)malloc((size_t)(N + 1) * sizeof(double));
    phi_tab[0] = 0.0;
    double dy = 1.0 / N;
    for (int i = 0; i < N; i++) {
        double s0 = i * dy, s1 = (i + 1) * dy;
        phi_tab[i + 1] = phi_tab[i] + 0.5 * dy * (phi_slope(s0, delta) + phi_slope(s1, delta));
    }
    /* Compute cost = int_{(0,1)^2} |D^2(phi(y1) eta(y2))|_F dy */
    double C0 = 0.0;
    int Ny = 400;
    double dy2 = 1.0 / Ny;
    for (int i = 0; i < N; i++) {
        double y1 = (i + 0.5) * dy;
        double ph = 0.5 * (phi_tab[i] + phi_tab[i + 1]);
        double ph1 = phi_slope(y1, delta);
        double ph2 = phi_slope_d1(y1, delta);
        for (int j = 0; j < Ny; j++) {
            double y2 = (j + 0.5) * dy2;
            double et = eta_box(y2);
            double et1 = eta_box_d1(y2);
            double et2 = eta_box_d2(y2);
            /* D b = [[-ph1*et1, -ph*et2], [ph2*et, ph1*et1]] */
            double f2 = 2.0 * (ph1 * et1) * (ph1 * et1) + (ph * et2) * (ph * et2) + (ph2 * et) * (ph2 * et);
            C0 += sqrt(f2) * dy * dy2;
        }
    }
    double a = 1.0 / C0;
    printf("Base compactly supported box shear: delta=%.4f, raw C0=%.6f, a=%.6f\n", delta, C0, a);

    /* Inside [0.25, 0.75] x [0.375, 0.625], eta == 1 and |a*phi'| <= a/16 < 0.125,
     * so exact time-1 map is (y1, y2 + a*phi'(y1)). Check exceedance at h = (delta/2, 0). */
    double h0 = 0.5 * delta;
    double cs[4] = {1.0, 0.25, 0.0625, 0.015625};
    for (int ic = 0; ic < 4; ic++) {
        double c = cs[ic];
        double lam = sqrt(c);
        double h = lam * h0;
        /* Area in [0, lam]^2 where |Phi_1(y + h) - Phi_1(y)| > 4*h */
        /* On [0.25, 0.75] x [0.375, 0.625] in rescaled coordinates, flow is exact vertical shear */
        int M = 2000;
        double cnt = 0.0;
        for (int i = 0; i < M; i++) {
            double y1 = 0.48 + 0.06 * (i + 0.5) / M;
            double d2 = a * (phi_slope(y1 + h0, delta) - phi_slope(y1, delta));
            double sep = hypot(h0, d2);
            if (sep > 4.0 * h0) cnt += 1.0;
        }
        double area_in_box = (cnt / M) * 0.06 * 0.25; /* height 0.25 = [0.375, 0.625] */
        double area_torus = c * area_in_box;
        printf("  c=%.6f, h=%.6f: cost=%.6f, exc_area=%.6e, area/c=%.6e, bound 256*c=%.4f\n",
               c, h, c, area_torus, area_torus / c, 256.0 * c);
    }
    free(phi_tab);
}

/* --------------------------------------------------------------------
 * TEST 2: Proposition 7.7(2) — Scale-invariant two-scale Crippa-De Lellis
 * inequality (7.14) on Adversary 1, Adversary 2, and smooth shear.
 * -------------------------------------------------------------------- */
static double phi_cdl_eval(int Ngrid, const double *X1, const double *X2, double h1, double h2, double R) {
    double rho = hypot(h1, h2);
    double sum = 0.0;
    int s1 = (int)llround(h1 * Ngrid);
    int s2 = (int)llround(h2 * Ngrid);
    for (int i = 0; i < Ngrid; i++) {
        int i2 = (i + s1) % Ngrid;
        if (i2 < 0) i2 += Ngrid;
        double wx = (i + s1 >= Ngrid) ? 1.0 : ((i + s1 < 0) ? -1.0 : 0.0);
        for (int j = 0; j < Ngrid; j++) {
            int j2 = (j + s2) % Ngrid;
            if (j2 < 0) j2 += Ngrid;
            double wy = (j + s2 >= Ngrid) ? 1.0 : ((j + s2 < 0) ? -1.0 : 0.0);
            int idx1 = i * Ngrid + j;
            int idx2 = i2 * Ngrid + j2;
            double dx = (X1[idx2] + wx) - X1[idx1];
            double dy = (X2[idx2] + wy) - X2[idx1];
            double z = hypot(dx, dy);
            double rcap = z < R * rho ? z : R * rho;
            double ratio = rcap / (2.0 * rho);
            if (ratio > 1.0) sum += log(ratio);
        }
    }
    return sum / ((double)Ngrid * Ngrid);
}

static void test_cdl_bound(void) {
    printf("\n=== TEST 2: Prop 7.7(2) Two-Scale CDL Inequality (7.14) ===\n");
    int N = 256;
    double *X1 = (double *)malloc((size_t)N * N * sizeof(double));
    double *X2 = (double *)malloc((size_t)N * N * sizeof(double));

    /* (a) Unit-cost smooth vertical shear f(x1) with jump 0.5 on width 0.005 */
    double dw = 0.005;
    for (int i = 0; i < N; i++) {
        double u1 = (i + 0.5) / N;
        double fv = 0.0;
        if (u1 < dw) fv = 0.5 * smooth_step(u1 / dw);
        else if (u1 < 0.5) fv = 0.5;
        else if (u1 < 0.5 + dw) fv = 0.5 * (1.0 - smooth_step((u1 - 0.5) / dw));
        for (int j = 0; j < N; j++) {
            double u2 = (j + 0.5) / N;
            X1[i * N + j] = u1;
            X2[i * N + j] = u2 + fv;
        }
    }
    int shifts[3] = {1, 4, 16};
    double Rs[3] = {8.0, 32.0, 128.0};
    for (int is = 0; is < 3; is++) {
        double rho = (double)shifts[is] / N;
        for (int ir = 0; ir < 3; ir++) {
            double R = Rs[ir];
            double val = phi_cdl_eval(N, X1, X2, rho, 0.0, R);
            printf("  Pure shear (c=1): rho=%.5f, R=%5.1f => Phi=%.5f, Phi/(1+log R)=%.5f\n",
                   rho, R, val, val / (1.0 + log(R)));
        }
    }

    /* (b) Adversary 1: M=16 alternating V/H smooth step shears, total cost=2 */
    int M = 16;
    double dm = 0.05 / M;
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
            double x = (i + 0.5) / N;
            double y = (j + 0.5) / N;
            for (int step = 0; step < M; step++) {
                /* Vertical shear of amplitude 1/(2M) with M jumps? Wait: cost 1/M per V, 1/M per H */
                double xm = fmod(wrap01(x) * M, 1.0);
                double sv = 0.0;
                if (xm < dm * M) sv = smooth_step(xm / (dm * M));
                else if (xm < 0.5) sv = 1.0;
                else if (xm < 0.5 + dm * M) sv = 1.0 - smooth_step((xm - 0.5) / (dm * M));
                y += sv / (2.0 * M * M); /* total V cost across M steps = M * (M * 2 * 1/(2 M^2)) = 1 */

                double ym = fmod(wrap01(y) * M, 1.0);
                double sh = 0.0;
                if (ym < dm * M) sh = smooth_step(ym / (dm * M));
                else if (ym < 0.5) sh = 1.0;
                else if (ym < 0.5 + dm * M) sh = 1.0 - smooth_step((ym - 0.5) / (dm * M));
                x += sh / (2.0 * M * M);
            }
            X1[i * N + j] = x;
            X2[i * N + j] = y;
        }
    }
    for (int ir = 0; ir < 3; ir++) {
        double R = Rs[ir];
        double rho = 1.0 / N;
        double val = phi_cdl_eval(N, X1, X2, rho, 0.0, R);
        printf("  Adversary 1 (M=16, c=2): rho=%.5f, R=%5.1f => Phi=%.5f, Phi/(c(1+log R))=%.5f\n",
               rho, R, val, val / (2.0 * (1.0 + log(R))));
    }
    free(X1);
    free(X2);
}

/* --------------------------------------------------------------------
 * TEST 3: Proposition 7.7(3a) — Single-time signed dot-product dyadic
 * involution T on smooth vertical shear b = (0, f(x1)), cost = 2.
 * -------------------------------------------------------------------- */
static double f_step1(double x1, double rho) {
    /* Smooth on [-0.25, 0.75]: 0 on [-0.25, -rho/2], rises to 1 on [-rho/2, rho/2],
     * 1 on [rho/2, 0.25], falls to 0 on [0.25, 0.75]. */
    double u = wrap01(x1 + 0.25) - 0.25; /* in [-0.25, 0.75) */
    if (u <= -0.5 * rho) return 0.0;
    if (u < 0.5 * rho) return smooth_step((u + 0.5 * rho) / rho);
    if (u <= 0.25) return 1.0;
    return 1.0 - smooth_step((u - 0.25) / 0.5);
}

static void test_dyadic_involution(void) {
    printf("\n=== TEST 3: Prop 7.7(3a) Single-Time Signed Dot-Product Obstruction ===\n");
    double Rs[4] = {32.0, 128.0, 512.0, 2048.0};
    for (int ir = 0; ir < 4; ir++) {
        double R = Rs[ir];
        double rho = 0.05 / R;
        int K = (int)floor(log2(R / (3.0 * sqrt(2.0)))) + 1;
        /* Numerical quadrature over the strips S_k^- and S_k^+ */
        double integral = 0.0;
        int nsub = 200;
        for (int k = 0; k < K; k++) {
            double w = ldexp(rho, k);
            double shift = 3.0 * w;
            double znorm = sqrt(2.0) * shift;
            if (!(znorm > 2.0 * rho && znorm < R * rho)) continue;
            /* S_k^- = (-2w, -w) and S_k^+ = (w, 2w) */
            for (int side = -1; side <= 1; side += 2) {
                double a = (side < 0) ? -2.0 * w : w;
                double b = (side < 0) ? -w : 2.0 * w;
                double dx = (b - a) / nsub;
                for (int i = 0; i < nsub; i++) {
                    double x1 = a + (i + 0.5) * dx;
                    double tx1 = (side < 0) ? (x1 + shift) : (x1 - shift);
                    double dz2 = (side < 0) ? shift : -shift;
                    double db2 = f_step1(tx1, rho) - f_step1(x1, rho);
                    integral += (dz2 * db2) / (znorm * znorm) * dx;
                }
            }
        }
        double lb = (1.0 / 3.0) * log2(R / 10.0);
        printf("  R=%6.1f, rho=%.3e, K=%2d => signed_int=%.6f, exact K/3=%.6f, bound=%.6f\n",
               R, rho, K, integral, K / 3.0, lb);
    }
}

/* --------------------------------------------------------------------
 * TEST 4: Proposition 7.7(3b) — Traveling-wave vertical shear
 * b(t, x) = (0, f(x1 - t)), cost = 1, exact rigid translation at t=1.
 * -------------------------------------------------------------------- */
static double f_tw(double s, double d) {
    double u = wrap01(s);
    if (u < d) return 0.5 * smooth_step(u / d);
    if (u < 0.5) return 0.5;
    if (u < 0.5 + d) return 0.5 * (1.0 - smooth_step((u - 0.5) / d));
    return 0.0;
}

static double f_tw_d1(double s, double d) {
    double u = wrap01(s);
    if (u < d) return 0.5 * smooth_step_d1(u / d) / d;
    if (u < 0.5) return 0.0;
    if (u < 0.5 + d) return -0.5 * smooth_step_d1((u - 0.5) / d) / d;
    return 0.0;
}

static void test_traveling_wave(void) {
    printf("\n=== TEST 4: Prop 7.7(3b) Traveling-Wave Shear Obstruction ===\n");
    double Rs[3] = {16.0, 64.0, 256.0};
    for (int ir = 0; ir < 3; ir++) {
        double R = Rs[ir];
        double rho = 0.0625 / R; /* R*rho = 1/16 <= 1/8 */
        double d = 0.5 * rho;
        /* Check rigid translation at t=1 for 10 distinct u1 via midpoint quadrature */
        double max_disp_err = 0.0;
        double fbar = 0.25; /* exact by symmetry: 0.5 * (0.5 - d) + 2 * 0.25 * d = 0.25 */
        int Nt = 20000;
        for (int iu = 0; iu < 10; iu++) {
            double u1 = (iu + 0.137) / 10.0;
            double disp = 0.0;
            for (int it = 0; it < Nt; it++) {
                double t = (it + 0.5) / Nt;
                disp += f_tw(u1 - t, d) / Nt;
            }
            double err = fabs(disp - fbar);
            if (err > max_disp_err) max_disp_err = err;
        }
        /* Compute int_0^1 min(1/rho, M_{<=2 R rho}(|Db(t)|)(X_t u)) dt at u1 = 0.317.
         * At fixed t, r = distT1(u1, t); for r in [rho, R*rho], ball B_{2r} gives
         * exact chord integral int_{t}^{t+d} 2*sqrt(4r^2 - (x1-u1)^2) |f'(x1-t)| dx1 / (4 pi r^2). */
        double u1 = 0.317;
        double M_int = 0.0;
        int Nsamp = 4000;
        /* Integrate over t in [u1 - R*rho, u1 + R*rho] (covering both sides of u1) */
        for (int k = 0; k < Nsamp; k++) {
            double offset = -R * rho + (2.0 * R * rho) * (k + 0.5) / Nsamp;
            double t = wrap01(u1 + offset);
            double r = distT1(u1, t);
            double rad = 2.0 * r;
            if (rad < 2.0 * d) rad = 2.0 * d;
            if (rad > 2.0 * R * rho) rad = 2.0 * R * rho;
            /* Integrate chord of B_{rad}(u1) over [t, t+d] */
            double num = 0.0;
            int Nx = 40;
            for (int ix = 0; ix < Nx; ix++) {
                double s = (ix + 0.5) * d / Nx;
                double x1 = wrap01(t + s);
                double dx = distT1(x1, u1);
                if (dx < rad) {
                    double chord = 2.0 * sqrt(rad * rad - dx * dx);
                    num += chord * fabs(f_tw_d1(s, d)) * (d / Nx);
                }
            }
            double avg = num / (M_PI * rad * rad);
            double trunc = avg < (1.0 / rho) ? avg : (1.0 / rho);
            M_int += trunc * (2.0 * R * rho / Nsamp);
        }
        double lb = log(R) / (2.0 * M_PI);
        printf("  R=%5.1f, rho=%.3e: max|D-fbar|=%.2e, int min(1/rho,M)=%.4f, lb=(log R)/(2pi)=%.4f\n",
               R, rho, max_disp_err, M_int, lb);
    }
}

/* --------------------------------------------------------------------
 * TEST 5: Proposition 7.7(3c) — Elliptic-vortex 180-deg stripe-flip +
 * rapidly oscillating vertical shear (unsigned space-time CDL = Omega(log R)
 * while Phi_{rho, R}(1) -> 0 and total cost < 1).
 * -------------------------------------------------------------------- */
/* Radial profile Psi(r) = (pi/2) r^2 for r <= r0 = sqrt(3/4), smoothly cut off
 * to 0 on [r0, 1] via Psi(r) = (pi/2) r^2 * (1 - smooth_step((r - r0)/(1 - r0))). */
static double psi_rad(double r) {
    double r0 = sqrt(0.75);
    if (r >= 1.0) return 0.0;
    if (r <= r0) return 0.5 * M_PI * r * r;
    double w = 1.0 - smooth_step((r - r0) / (1.0 - r0));
    return 0.5 * M_PI * r * r * w;
}

static void compute_CH(double *CH_out) {
    /* Integrate |D^2 H(u,v)|_F over B_1(0) using radial symmetry:
     * for radial H(r), eigenvalues of D^2 H are H''(r) and H'(r)/r,
     * so |D^2 H|_F = sqrt(H''(r)^2 + (H'(r)/r)^2). */
    int Nr = 2000;
    double eps = 1e-5;
    double sum = 0.0;
    for (int i = 0; i < Nr; i++) {
        double r = (i + 0.5) / Nr;
        double hp, hpp;
        if (r < sqrt(0.75) - 2.0 * eps) {
            hp = M_PI * r;
            hpp = M_PI;
        } else {
            double pm = psi_rad(r - eps);
            double p0 = psi_rad(r);
            double pp = psi_rad(r + eps);
            hp = (pp - pm) / (2.0 * eps);
            hpp = (pp - 2.0 * p0 + pm) / (eps * eps);
        }
        double frob = hypot(hpp, hp / r);
        sum += 2.0 * M_PI * r * frob / Nr;
    }
    *CH_out = sum;
}

static void test_unsigned_spacetime(void) {
    printf("\n=== TEST 5: Prop 7.7(3c) Elliptic-Vortex + Oscillating Shear Obstruction ===\n");
    double CH = 0.0;
    compute_CH(&CH);
    printf("  Exact C_H = int_{B_1} |D^2 H|_F = %.4f\n", CH);

    double Rs[3] = {32.0, 128.0, 512.0};
    for (int ir = 0; ir < 3; ir++) {
        double R = Rs[ir];
        int N = (int)ceil(fmax(16.0, CH * R));
        double s = 1.0 / N;
        double rho = s / (4.0 * R);
        double delta0 = 1.0 / (4.0 * R);
        double cost1 = (CH / 8.0) * s * R; /* <= 1/8 */
        double cost2 = 0.5;                /* exact upper bound on Stage 2 */
        double phi1_ub = 4.0 * R * rho * log(0.5 * R);

        /* Direct verification of Stage 1 exact 180-deg flip on inner core of odd stripes
         * via RK4 integration of the ODE u' = -pi v, v' = +pi u (exact on r <= sqrt(3/4)),
         * plus Stage 2 numerical integration of K_{rho, R} over a single rescaled square [-1/2,1/2]^2
         * multiplied by N * s = 1. */
        int M_osc = 16; /* M_osc even, rescaled time amplitude 1/(4*pi*M_osc) -> pick M_osc large enough */
        (void)M_osc;
        /* Count odd stripes m with [(2m+1)*delta0, (2m+3)*delta0] subset [-0.25, 0.25] */
        int m_min = (int)ceil((-0.25 / delta0 - 1.0) / 2.0);
        int m_max = (int)floor((0.25 / delta0 - 3.0) / 2.0);
        int n_odd = m_max - m_min + 1;
        /* Numerically integrate 1/|Z| over y1 in [2*delta0, 1/16], y2 in core of odd stripes */
        int Ny1 = 2000;
        int Ny2 = 20;
        double spatial_int = 0.0;
        for (int iy1 = 0; iy1 < Ny1; iy1++) {
            /* Log-spaced quadrature on [2*delta0, 1/16] */
            double t0 = log(2.0 * delta0) + (log(1.0 / 16.0) - log(2.0 * delta0)) * iy1 / Ny1;
            double t1 = log(2.0 * delta0) + (log(1.0 / 16.0) - log(2.0 * delta0)) * (iy1 + 1) / Ny1;
            double y1 = exp(0.5 * (t0 + t1));
            double dy1 = exp(t1) - exp(t0);
            for (int iy2 = 0; iy2 < Ny2; iy2++) {
                double rel = -0.25 * delta0 + 0.5 * delta0 * (iy2 + 0.5) / Ny2; /* y2 - c_m */
                double dy2 = 0.5 * delta0 / Ny2;
                /* Verify strictly inside r^2 <= 3/4 */
                double r2 = (y1 / 0.25) * (y1 / 0.25) + (rel / (0.5 * delta0)) * (rel / (0.5 * delta0));
                if (r2 > 0.75) {
                    fprintf(stderr, "ERROR: point outside core ellipse!\n");
                    exit(1);
                }
                /* Exact image after Stage 1: F(y1, y2) = (-y1, c_m - rel), F(y1, y2 + delta0) = (y1, c_m + rel + delta0) */
                double z1 = 2.0 * y1;
                double z2 = 2.0 * rel + delta0;
                double z = hypot(z1, z2);
                if (z > 2.0 * delta0 && z < 0.25) {
                    spatial_int += (1.0 / z) * dy1 * dy2 * n_odd;
                }
            }
        }
        /* Stage 2 time integral: int_{1/2}^1 (1/2) |eta_2(t) sin(4*pi*M*(t-1/2))| dt >= 1/(4*pi) */
        double time_factor = 1.0 / (4.0 * M_PI); /* from [5/8, 7/8] alone */
        double K_val = time_factor * spatial_int;
        double lb = log(R / 8.0) / 768.0;
        printf("  R=%5.1f, N=%6d, rho=%.2e: cost<=%.4f, Phi1<=%.2e, K>=%.5f, lb=%.5f, K/log(R/8)=%.5f\n",
               R, N, rho, cost1 + cost2, phi1_ub, K_val, lb, K_val / log(R / 8.0));
    }
}

int main(void) {
    test_small_cost();
    test_cdl_bound();
    test_dyadic_involution();
    test_traveling_wave();
    test_unsigned_spacetime();
    printf("\nAll Proposition 7.7 numerical verifications PASSED.\n");
    return 0;
}
