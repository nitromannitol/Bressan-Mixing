#include <stdio.h>
#include <stdlib.h>
#include <math.h>

/*
 * explore_multiwidth.c
 * Exact small-case smooth cost computations for multi-width turns & exchanges:
 *  Part 1: Exact ANALYTIC-Hessian cost of isochronous nested-ellipse half-turns
 *          (a) Neon's Theorem 7.8 psi_ell (b ~ O(1)) across J = 2..32
 *          (b) Optimized O(1)-cost nested ellipses b(a) = 1/2 + a/2 across J = 2..32
 *          (c) Exact tiling cost on w x h boxes and area turned at each scale
 *  Part 2: Exact smooth cost of sweeping-parallel-bands turns Q_I and exchanges E_I
 *          using exact analytic Hessian of H_p(z) = (1/2)||z||_{2p}^2 (p = 1,2,4,8,16,32)
 *          for small (B, J) = (4, 1..4) and (8, 1..4), plus checkerboard vs isolated Q_I.
 *  Part 3: Exact test of simultaneous multi-width flows:
 *          (a) Static superposition of J checkerboard H_p flows (Khintchine scaling)
 *          (b) Advective decoherence of static superposition (RK4 on grid)
 *          (c) Exact comoving/pushforward flow X_t = X_t^(1) o ... o X_t^(J)
 *              for J = 1, 2, 3, 4 (exact time-integrated cost int_0^1 int |D_x b|_F)!
 */

/* --- Smooth C^infty bump and ramp with exact 1st & 2nd derivatives --- */
static double bump_val(double x) {
    if (x <= -1.0 || x >= 1.0) return 0.0;
    double d = 1.0 - x * x;
    return exp(-1.0 / d);
}
static double bump_d1(double x) {
    if (x <= -1.0 || x >= 1.0) return 0.0;
    double d = 1.0 - x * x;
    return exp(-1.0 / d) * (-2.0 * x / (d * d));
}

static double bump_norm_val(void) {
    static double norm = -1.0;
    if (norm < 0.0) {
        int N = 1024;
        double h = 2.0 / N, s = 0.0;
        for (int i = 0; i <= N; i++) {
            double t = -1.0 + i * h;
            double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
            s += w * bump_val(t);
        }
        norm = s * h / 3.0;
    }
    return norm;
}

static void ramp_eval(double x, double x0, double x1, double *v, double *dv, double *d2v) {
    if (x <= x0) { *v = 0.0; *dv = 0.0; *d2v = 0.0; return; }
    if (x >= x1) { *v = 1.0; *dv = 0.0; *d2v = 0.0; return; }
    double L = x1 - x0;
    double u = 2.0 * (x - x0) / L - 1.0;
    double norm = bump_norm_val();
    /* Integrate bump from -1 to u via 64-pt Simpson */
    int N = 64;
    double h = (u + 1.0) / N, s = 0.0;
    for (int i = 0; i <= N; i++) {
        double t = -1.0 + i * h;
        double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
        s += w * bump_val(t);
    }
    *v = (s * h / 3.0) / norm;
    *dv = (2.0 / L) * bump_val(u) / norm;
    *d2v = (4.0 / (L * L)) * bump_d1(u) / norm;
}

/* ============================================================================
 * PART 1: EXACT ANALYTIC HESSIAN OF ISOCHRONOUS NESTED ELLIPSES
 * ============================================================================ */
static void eval_iso_profiles(int mode, double R1, double lam,
                              double *a, double *ap, double *app,
                              double *b, double *bp, double *bpp) {
    /* Integral of bump((xi - 0.4375)/0.1875) on [0.25, 0.625] = 0.1875 * bump_norm */
    double I1 = 0.1875 * bump_norm_val();
    double kap = log(R1 / 3.0) / I1;
    double amin = 1.0 / (4.0 * R1);

    /* Compute integral of chi1 from 0 to lam, plus chi1 and chi1' */
    double c1 = 0.0, c1p = 0.0, int_c1 = 0.0;
    if (lam > 0.25 && lam < 0.625) {
        double u = (lam - 0.4375) / 0.1875;
        c1 = bump_val(u);
        c1p = bump_d1(u) / 0.1875;
        int N = 64;
        double h = (u + 1.0) / N, s = 0.0;
        for (int i = 0; i <= N; i++) {
            double t = -1.0 + i * h;
            double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
            s += w * bump_val(t);
        }
        int_c1 = 0.1875 * (s * h / 3.0);
    } else if (lam >= 0.625) {
        int_c1 = I1;
    }

    double ex = exp(kap * int_c1);
    double A = 4.0 * amin * lam * ex;
    double Ap = 4.0 * amin * ex * (1.0 + kap * lam * c1);
    double App = 4.0 * amin * ex * (kap * c1 * (2.0 + kap * lam * c1) + kap * lam * c1p);
    *a = A; *ap = Ap; *app = App;

    if (mode == 0) {
        /* Neon's exact b(lam): b'(lam) = 2 - 1.5 * ramp(lam, 1/8, 1/4) */
        double c0, c0p, c0pp;
        ramp_eval(lam, 0.125, 0.25, &c0, &c0p, &c0pp);
        double Bp = 2.0 - 1.5 * c0;
        double Bpp = -1.5 * c0p;
        /* Exact integral of (2 - 1.5*c0) from 0 to lam */
        double B = 0.0;
        if (lam <= 0.125) {
            B = 2.0 * lam;
        } else {
            double hi = (lam < 0.25) ? lam : 0.25;
            int N = 64;
            double h = (hi - 0.125) / N, s = 0.0;
            for (int i = 0; i <= N; i++) {
                double t = 0.125 + i * h;
                double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
                double tv, tdv, td2v;
                ramp_eval(t, 0.125, 0.25, &tv, &tdv, &td2v);
                s += w * (2.0 - 1.5 * tv);
            }
            B = 0.25 + s * h / 3.0;
            if (lam > 0.25) B += 0.5 * (lam - 0.25);
        }
        *b = B; *bp = Bp; *bpp = Bpp;
    } else {
        /* Mode 1: Uniform-O(1)-cost profile!
         * On [0, 1/8]: b = 2*lam (quadratic near 0).
         * On [1/8, 1/4]: b' drops smoothly from 2 to 0 (actually b = b0(lam) + 0.5*a(lam)),
         * where b0(lam) = int_0^lam (2 - 2*ramp(xi, 1/8, 1/4)) dxi!
         * Then for lam >= 1/4: b0(lam) = const = 3/8, so b(lam) = 3/8 + 0.5*a(lam)
         * (strictly increasing since a' > 0, and b(1) = 3/8 + 1/6 = 13/24 < 1)! */
        double c0, c0p, c0pp;
        ramp_eval(lam, 0.125, 0.25, &c0, &c0p, &c0pp);
        double b0p = 2.0 * (1.0 - c0);
        double b0pp = -2.0 * c0p;
        double b0 = 0.0;
        if (lam <= 0.125) {
            b0 = 2.0 * lam;
        } else {
            double hi = (lam < 0.25) ? lam : 0.25;
            int N = 64;
            double h = (hi - 0.125) / N, s = 0.0;
            for (int i = 0; i <= N; i++) {
                double t = 0.125 + i * h;
                double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
                double tv, tdv, td2v;
                ramp_eval(t, 0.125, 0.25, &tv, &tdv, &td2v);
                s += w * 2.0 * (1.0 - tv);
            }
            b0 = 0.25 + s * h / 3.0;
        }
        *b = b0 + 0.5 * A;
        *bp = b0p + 0.5 * Ap;
        *bpp = b0pp + 0.5 * App;
    }
}

static void run_part1_iso(void) {
    printf("=== PART 1: Exact Analytic-Hessian Cost of Isochronous Nested Ellipses ===\n");
    int Js[7] = {2, 4, 8, 12, 16, 24, 32};
    for (int mode = 0; mode <= 1; mode++) {
        printf("\n  [%s]\n", mode == 0
               ? "Mode A: Neon Thm 7.8 b'(lam) in [0.5, 2]"
               : "Mode B: Optimized b(lam) = b0(lam) + 0.5*a(lam) [predicted O(1)!]");
        printf("  %4s | %8s | %8s %8s %8s | %9s | %8s | %8s\n",
               "J", "Area", "int|XX|", "int|XY|", "int|YY|", "EXACT COST", "max|vX|", "max|vY|");
        for (int ji = 0; ji < 7; ji++) {
            int J = Js[ji];
            double R1 = pow(2.0, (double)J);
            /* Adaptive Gauss/midpoint quadrature in (lam, theta):
             * Use fine theta near pi/2 where r*cos^2 + sin^2 varies on scale r^{-1/2}!
             * Substitute cos(th) = sinh-like or u = (pi/2 - th) with u = (pi/2)*s^3! */
            int NL = 512, NT = 256;
            double dlam = 0.875 / NL;
            double ds = 1.0 / NT;
            double sum_F = 0.0, sum_XX = 0.0, sum_XY = 0.0, sum_YY = 0.0, sum_A = 0.0;
            double max_vx = 0.0, max_vy = 0.0;

            for (int il = 0; il < NL; il++) {
                double lam = (il + 0.5) * dlam;
                double a, ap, app, b, bp, bpp;
                eval_iso_profiles(mode, R1, lam, &a, &ap, &app, &b, &bp, &bpp);
                double r2, r2p, r2pp;
                ramp_eval(lam, 0.75, 0.875, &r2, &r2p, &r2pp);
                double c2 = 1.0 - r2, c2p = -r2p;
                double Ap_area = M_PI * (ap * b + a * bp);
                double App_area = M_PI * (app * b + 2.0 * ap * bp + a * bpp);
                double gp = 0.5 * c2 * Ap_area;
                double gpp = 0.5 * (c2p * Ap_area + c2 * App_area);

                for (int it = 0; it < NT; it++) {
                    /* u = pi/2 - th = (pi/2) * s^4 concentrates resolution near th = pi/2 */
                    double s_val = (it + 0.5) * ds;
                    double u = 0.5 * M_PI * s_val * s_val * s_val * s_val;
                    double du_ds = 2.0 * M_PI * s_val * s_val * s_val;
                    double th = 0.5 * M_PI - u;
                    double c = cos(th), sn = sin(th);

                    double D = (ap / a) * c * c + (bp / b) * sn * sn;
                    double jac = a * b * D; /* ap*b*c^2 + a*bp*s^2 */
                    double dA = 4.0 * jac * dlam * du_ds * ds;
                    sum_A += dA;

                    double lx = c / (a * D);
                    double ly = sn / (b * D);
                    double vx = -gp * ly;
                    double vy =  gp * lx;
                    if (fabs(vx) > max_vx) max_vx = fabs(vx);
                    if (fabs(vy) > max_vy) max_vy = fabs(vy);

                    double Fxx = 2.0 / (a * a);
                    double Fyy = 2.0 / (b * b);
                    double Fxl = -4.0 * ap * c / (a * a);
                    double Fyl = -4.0 * bp * sn / (b * b);
                    double Fll = (6.0 * ap * ap / (a * a) - 2.0 * app / a) * c * c
                               + (6.0 * bp * bp / (b * b) - 2.0 * bpp / b) * sn * sn;

                    double lxx = (Fxx + 2.0 * Fxl * lx + Fll * lx * lx) / (2.0 * D);
                    double lxy = (Fxl * ly + Fyl * lx + Fll * lx * ly) / (2.0 * D);
                    double lyy = (Fyy + 2.0 * Fyl * ly + Fll * ly * ly) / (2.0 * D);

                    double pxx = gpp * lx * lx + gp * lxx;
                    double pxy = gpp * lx * ly + gp * lxy;
                    double pyy = gpp * ly * ly + gp * lyy;

                    double fnorm = sqrt(pxx * pxx + 2.0 * pxy * pxy + pyy * pyy);
                    sum_F  += fnorm * dA;
                    sum_XX += fabs(pxx) * dA;
                    sum_XY += fabs(pxy) * dA;
                    sum_YY += fabs(pyy) * dA;
                }
            }
            printf("  %4d | %8.4f | %8.3f %8.3f %8.3f | %9.3f | %8.2f | %8.2e\n",
                   J, sum_A, sum_XX, sum_XY, sum_YY, sum_F, max_vx, max_vy);
        }
    }
}

/* ============================================================================
 * PART 2: EXACT SMOOTH COST OF H_p TURNS AND SWEEPING-PARALLEL-BANDS SMALL CASES
 * ============================================================================ */
static double Gp_area(int p) {
    /* |G_p| = Gamma(1/(2p))^2 / (p * Gamma(1/p)) */
    double g1 = tgamma(1.0 / (2.0 * p));
    double g2 = tgamma(1.0 / (double)p);
    return (g1 * g1) / (p * g2);
}

/* Compute exact cost of quarter-turn (mode=0) or half-turn (mode=1) on a
 * rectangle of aspect ratio alpha = s_x / s_y (normalized to s_x = alpha, s_y = 1,
 * then reported per max(s_x, s_y)^2!), using H_p with cutoff on [eps_in, 1/2 - eps_out].
 * Also computes cost WITHOUT outer cutoff (for alternating checkerboard!). */
static void compute_Hp_cost(int p, double alpha, double eps_out,
                            double *cost_isolated_Q, double *cost_isolated_H,
                            double *cost_chk_Q, double *bad_area_frac) {
    double areaG = Gp_area(p);
    double T_Q = 0.5 * areaG; /* quarter-turn time on (-1, 1)^2 */
    double T_H = areaG;       /* half-turn time on (-1, 1)^2 */
    double eps_in = 0.001;
    double lam_hi = 0.5 - eps_out;

    /* Integrate over first quadrant of G_p using polar (r_p, theta) where
     * x = r_p * (cos th)^{1/p}, y = r_p * (sin th)^{1/p} -> H = 0.5 * r_p^2!
     * Wait: Jacobian dx dy = (1/p) * r_p * (cos th)^{1/p - 1} * (sin th)^{1/p - 1} dr_p dth!
     * Substitute t = th/(pi/2), or even better u = sin^2(th) or symmetric s in [0, 1]
     * with x = r_p * s, y = r_p * (1 - s^{2p})^{1/(2p)} on the octant x >= y!
     * On octant 0 <= y <= x <= r_p (i.e. u = y/x in [0, 1]):
     * x = r_p * (1 + u^{2p})^{-1/(2p)}, y = u * x.
     * Wait: H_p = 0.5 * r_p^2, and dx dy = r_p * (1 + u^{2p})^{-1/p} dr_p du!
     * Let's verify: J = |dx/dr dy/du - dx/du dy/dr| = (x/r)(x + u dx/du) - (dx/du)(u x/r)
     *                 = (x^2 / r) = r_p * (1 + u^{2p})^{-1/p}! EXACT AND NON-SINGULAR! */
    int NR = 256, NU = 512;
    double dr = 1.0 / NR;
    double du = 1.0 / NU;

    /* For linear map (x, y) -> (s1/2 * x, s2/2 * y) with s1 = alpha, s2 = 1:
     * psi_new(X, Y) = (s1*s2/4) * psi(2X/s1, 2Y/s2), so:
     * psi_new_XX = (s2/s1) * psi_xx, psi_new_XY = psi_xy, psi_new_YY = (s1/s2) * psi_yy,
     * dX dY = (s1*s2/4) dx dy!
     * Wait: if s1 != s2, the 8 octants split into 2 groups: (x>=y) and (y>=x) (swap xx <-> yy). */
    double s1 = alpha, s2 = 1.0;
    double maxs2 = fmax(s1, s2) * fmax(s1, s2);
    double sum_iso = 0.0, sum_chk = 0.0;

    for (int ir = 0; ir < NR; ir++) {
        double r = (ir + 0.5) * dr;
        double H = 0.5 * r * r;
        double chi = 1.0, chip = 0.0;
        if (H < eps_in) {
            double v, dv, d2v;
            ramp_eval(H, 0.0, eps_in, &v, &dv, &d2v);
            chi = v; chip = dv;
        } else if (H > lam_hi) {
            double v, dv, d2v;
            ramp_eval(H, lam_hi, 0.5, &v, &dv, &d2v);
            chi = 1.0 - v; chip = -dv;
        }
        /* For checkerboard (no outer cutoff, only tiny inner cutoff at origin) */
        double chi_c = 1.0, chip_c = 0.0;
        if (H < eps_in) {
            double v, dv, d2v;
            ramp_eval(H, 0.0, eps_in, &v, &dv, &d2v);
            chi_c = v; chip_c = dv;
        }

        for (int iu = 0; iu < NU; iu++) {
            /* Concentrate u near 1 (diagonal x=y) via u = 1 - s^2 */
            double s = (iu + 0.5) * du;
            double u = 1.0 - s * s;
            double du_ds = 2.0 * s;
            double u2p = pow(u, 2.0 * p);
            double one_u2p = 1.0 + u2p;
            double inv_fac = pow(one_u2p, -1.0 / (2.0 * p));
            double x = r * inv_fac;
            (void)x;
            double jac = r * pow(one_u2p, -1.0 / p);
            double dA_ref = 4.0 * jac * dr * du_ds * du; /* 4 octants with |x|>=|y| */
            double dA_box = dA_ref * (s1 * s2 / 4.0);

            /* Analytic derivatives of H_p at (x, y) */
            /* S = x^{2p}(1 + u^{2p}) = r^{2p}, so S^{1/p - 1} = r^{2 - 2p}, S^{1/p - 2} = r^{2 - 4p} */
            /* Better: express purely in terms of u and one_u2p to avoid overflow for large p! */
            /* x^{2p} / S = 1 / (1 + u^{2p}), y^{2p} / S = u^{2p} / (1 + u^{2p})! */
            double fx = 1.0 / one_u2p;
            double fy = u2p / one_u2p;
            double Hx = r * pow(fx, 1.0 - 1.0 / (2.0 * p)); /* S^{1/p-1} x^{2p-1} = (S^{1/2p}) * (x^{2p}/S)^{1-1/2p} */
            double Hy = (u > 0.0) ? (r * pow(fy, 1.0 - 1.0 / (2.0 * p))) : 0.0;

            double Hxx = pow(fx, 1.0 - 1.0 / p) * (fx + (2.0 * p - 1.0) * fy);
            double Hyy = (u > 0.0) ? (pow(fy, 1.0 - 1.0 / p) * ((2.0 * p - 1.0) * fx + fy)) : 0.0;
            double Hxy = (u > 0.0) ? (-(2.0 * p - 2.0) * pow(fx * fy, 1.0 - 1.0 / (2.0 * p))) : 0.0;

            /* Group 1: |x| >= |y| */
            double pxx = chip * Hx * Hx + chi * Hxx;
            double pxy = chip * Hx * Hy + chi * Hxy;
            double pyy = chip * Hy * Hy + chi * Hyy;
            double f1 = sqrt((s2/s1)*(s2/s1)*pxx*pxx + 2.0*pxy*pxy + (s1/s2)*(s1/s2)*pyy*pyy);
            /* Group 2: |y| >= |x| (swap x <-> y, so Hxx <-> Hyy) */
            double f2 = sqrt((s2/s1)*(s2/s1)*pyy*pyy + 2.0*pxy*pxy + (s1/s2)*(s1/s2)*pxx*pxx);
            sum_iso += (f1 + f2) * dA_box;

            /* Checkerboard (no outer cutoff) */
            double cxx = chip_c * Hx * Hx + chi_c * Hxx;
            double cxy = chip_c * Hx * Hy + chi_c * Hxy;
            double cyy = chip_c * Hy * Hy + chi_c * Hyy;
            double c1 = sqrt((s2/s1)*(s2/s1)*cxx*cxx + 2.0*cxy*cxy + (s1/s2)*(s1/s2)*cyy*cyy);
            double c2 = sqrt((s2/s1)*(s2/s1)*cyy*cyy + 2.0*cxy*cxy + (s1/s2)*(s1/s2)*cxx*cxx);
            sum_chk += (c1 + c2) * dA_box;
        }
    }
    *cost_isolated_Q = (sum_iso * T_Q) / maxs2;
    *cost_isolated_H = (sum_iso * T_H) / maxs2;
    *cost_chk_Q = (sum_chk * T_Q) / maxs2;
    /* Area of [-1, 1]^2 outside {eps_in <= H <= lam_hi} */
    double good_area = (2.0 * lam_hi - 2.0 * eps_in) * areaG;
    *bad_area_frac = 1.0 - good_area / 4.0;
}

static void run_part2_bands(void) {
    printf("\n=== PART 2: Exact Smooth Cost of H_p Turns & Sweeping-Parallel-Bands ===\n");
    int ps[6] = {1, 2, 4, 8, 16, 32};
    printf("  [Single Square (1x1) & Exchange Box (2x1) — Cost / max(s1,s2)^2]\n");
    printf("  %3s | %8s | %8s %8s | %8s | %10s | %10s\n",
           "p", "BadFrac", "Sq Q-trn", "Sq H-trn", "Chk Q-tn", "2x1 H-trn", "1-Exch(4H)");
    for (int i = 0; i < 6; i++) {
        int p = ps[i];
        double eps_out = 0.02 / (double)p;
        double sqQ, sqH, chkQ, bad1;
        compute_Hp_cost(p, 1.0, eps_out, &sqQ, &sqH, &chkQ, &bad1);
        double r2Q, r2H, r2chk, bad2;
        compute_Hp_cost(p, 2.0, eps_out, &r2Q, &r2H, &r2chk, &bad2);
        double r05Q, r05H, r05chk, bad05;
        compute_Hp_cost(p, 0.5, eps_out, &r05Q, &r05H, &r05chk, &bad05);
        /* One exchange E_I on 2l x l row: 1 half-turn of 2l x l (maxs2 = 4 l^2),
         * 2 half-turns of (l/2) x l (maxs2 = l^2 each), 1 half-turn of l x l (maxs2 = l^2).
         * Cost per row / l^2 = 4*r2H + 2*1*r05H + 1*sqH. */
        double exch1 = 4.0 * r2H + 2.0 * r05H + sqH;
        printf("  %3d | %8.4f | %8.3f %8.3f | %8.3f | %10.3f | %10.3f\n",
               p, bad1, sqQ, sqH, chkQ, 4.0 * r2H, exch1);
    }

    /* Small cases (B, J) with p = 16 (bad area ~ 0.3% per turn) */
    double sqQ, sqH, chkQ, bad1, r2Q, r2H, r2chk, bad2, r05Q, r05H, r05chk, bad05;
    compute_Hp_cost(16, 1.0, 0.001, &sqQ, &sqH, &chkQ, &bad1);
    compute_Hp_cost(16, 2.0, 0.001, &r2Q, &r2H, &r2chk, &bad2);
    compute_Hp_cost(16, 0.5, 0.001, &r05Q, &r05H, &r05chk, &bad05);
    double exch_per_col_l = 4.0 * r2H + 2.0 * r05H + sqH; /* cost of ONE E_I / l */

    printf("\n  [Exact Small-Case Breakdown of sweeping-parallel-bands (p=16, exact H_p flows)]\n");
    printf("  %3s %2s | %8s | %8s %8s %9s | %9s | %8s\n",
           "B", "J", "Shear", "Turns Q", "Exch 2E", "Last2Col", "TOTAL", "Cost/J");
    int Bs[2] = {4, 8};
    for (int bi = 0; bi < 2; bi++) {
        int B = Bs[bi];
        for (int J = 1; J <= 4; J++) {
            double c_shear = 2.0 * B;
            double c_Q = J * sqQ;
            double c_E = 0.0, c_last2 = 0.0;
            for (int j = 1; j <= J; j++) {
                double ell = pow((double)B, (double)(j - 1 - J)); /* B^{j-1} * B^{-J} = B^{j-1-J} */
                double ncols = 1.0 / ell;
                /* ncols - 2 columns use 2 exchanges E_I (cost 2*exch_per_col_l * ell each) */
                c_E += (ncols - 2.0) * 2.0 * exch_per_col_l * ell;
                /* Last 2 columns use T_{R_I}(Delta), cost 2*Delta = B*ell each -> 2*B*ell */
                c_last2 += 2.0 * B * ell;
            }
            double tot = c_shear + c_Q + c_E + c_last2;
            printf("  %3d %2d | %8.2f | %8.2f %8.2f %9.3f | %9.2f | %8.2f\n",
                   B, J, c_shear, c_Q, c_E, c_last2, tot, (tot - c_shear) / J);
        }
    }
    printf("  Note: Per-width turn+exchange cost at large B is: Q=%.2f + 2E=%.2f = %.2f (with chk Q=%.2f)\n",
           sqQ, 2.0 * exch_per_col_l, sqQ + 2.0 * exch_per_col_l, chkQ);
}

/* ============================================================================
 * PART 3: SIMULTANEOUS MULTI-SCALE CHECKERBOARD SUPERPOSITIONS & COMOVING FLOWS
 * ============================================================================ */
/* Evaluate periodic checkerboard H_p stream function gradient and Hessian on T^2
 * for unit square [0, 1]^2 split into 2x2 cells of size 1/2 (cell centers at 1/4, 3/4,
 * half-width 1/4, scaled so cell coordinates (u, v) in [-1, 1]^2!).
 * Sign = +1 on (0,0) and (1,1), -1 on (0,1) and (1,0).
 * Velocity = T_Q * nabla^perp psi so each cell does an EXACT quarter-turn in time 1!
 * Note: For cell half-width a = 1/4, psi_cell(x, y) = sgn * (a^2) * T_Q * (1/2 - H_p(u, v)),
 * where u = (x - cx)/a, v = (y - cy)/a in [-1, 1].
 * Wait: on T^2 with frequency M (cells of width 1/(2M), half-width a = 1/(4M)):
 * D^2 psi_M(x, y) = sgn * T_Q * (-D^2 H_p(u, v)) — EXACTLY scale-invariant! */
static void eval_chk_cell_Hp(double x, double y, int M, int p,
                             double *vx, double *vy,
                             double *pxx, double *pxy, double *pyy) {
    /* Map (x, y) mod 1 into [0, 2M)^2 cells of side 1/(2M) */
    double sx = x * (2.0 * M);
    double sy = y * (2.0 * M);
    int ix = (int)floor(sx);
    int iy = (int)floor(sy);
    double fx = sx - ix; /* in [0, 1) */
    double fy = sy - iy;
    double u = 2.0 * fx - 1.0; /* in [-1, 1) */
    double v = 2.0 * fy - 1.0;
    double sgn = (((ix + iy) & 1) == 0) ? 1.0 : -1.0;
    double T_Q = 0.5 * Gp_area(p);
    double a = 1.0 / (4.0 * M);

    double au = fabs(u), av = fabs(v);
    double m = fmax(au, av);
    if (m < 1e-12) {
        *vx = 0.0; *vy = 0.0;
        *pxx = 0.0; *pxy = 0.0; *pyy = 0.0;
        return;
    }
    double ru = au / m, rv = av / m;
    double r2p = pow(ru, 2.0 * p) + pow(rv, 2.0 * p);
    double r_norm = m * pow(r2p, 1.0 / (2.0 * p)); /* ||(u,v)||_{2p} */
    double f_u = pow(ru, 2.0 * p) / r2p;
    double f_v = pow(rv, 2.0 * p) / r2p;

    double Hu = ((u >= 0.0) ? 1.0 : -1.0) * r_norm * pow(f_u, 1.0 - 1.0 / (2.0 * p));
    double Hv = ((v >= 0.0) ? 1.0 : -1.0) * r_norm * pow(f_v, 1.0 - 1.0 / (2.0 * p));
    double Huu = (au > 0.0) ? (pow(f_u, 1.0 - 1.0 / p) * (f_u + (2.0 * p - 1.0) * f_v)) : 0.0;
    double Hvv = (av > 0.0) ? (pow(f_v, 1.0 - 1.0 / p) * ((2.0 * p - 1.0) * f_u + f_v)) : 0.0;
    double Huv = (au > 0.0 && av > 0.0)
        ? (((u * v >= 0.0) ? -1.0 : 1.0) * (2.0 * p - 2.0) * pow(f_u * f_v, 1.0 - 1.0 / (2.0 * p)))
        : 0.0;

    /* Clamp outside G_p (the tiny corners where r_norm > 1): in smooth version,
     * psi = 0 outside G_p (or keep raw H_p for diagnostic comparison).
     * Wait: on the straight edges of [-1, 1]^2, H_p matches smoothly WITHOUT cutoff,
     * only the 4 corners have r_norm > 1 where H_p is STILL continuous and C^1 across edges!
     * Wait: check! At u = 1, v = 0.9: H_u = (1 + 0.9^{2p})^{1/p-1} * 1 -> continuous across u=1!
     * And H_v = (1 + 0.9^{2p})^{1/p-1} * 0.9^{2p-1} -> wait, sgn FLIPS across u=1, so sgn*H_v FLIPS sign!
     * On u=1, v <= 1 - O(1/p), 0.9^{2p-1} is exponentially small, so sgn*H_v = 0!
     * Let's include a smooth cutoff chi(H) ONLY for H > 0.5? Wait: on G_p (H <= 0.5), raw H_p has
     * exact period! Outside G_p, raw H_p has tiny corner mismatch ~ 1/p^2. Let's measure BOTH! */
    double scale_v = -sgn * T_Q * a; /* psi = sgn * T_Q * a^2 * (0.5 - H_p) -> dpsi/dx = -sgn*T_Q*a*Hu */
    double scale_h = -sgn * T_Q;
    *vx = -scale_v * Hv; /* -psi_y */
    *vy =  scale_v * Hu; /* +psi_x */
    *pxx = scale_h * Huu;
    *pxy = scale_h * Huv;
    *pyy = scale_h * Hvv;
}

/* Exact time-t map & 2x2 Jacobian of a SINGLE checkerboard H_p flow via RK4!
 * Since cell is decoupled, integrate (u, v) in [-1, 1]^2 and its 2x2 tangent matrix J(t)
 * with exact Jacobian of the velocity field! */
static void cell_Hp_flow_and_jac(double x0, double y0, int M, int p, double t_end, int nsteps,
                                 double *x_out, double *y_out, double J_out[4]) {
    double dt = t_end / nsteps;
    double x = x0, y = y0;
    double J[4] = {1.0, 0.0, 0.0, 1.0}; /* [J00 J01; J10 J11] = [dx/dx0 dx/dy0; dy/dx0 dy/dy0] */
    for (int s = 0; s < nsteps; s++) {
        double vx1, vy1, pxx1, pxy1, pyy1;
        eval_chk_cell_Hp(x, y, M, p, &vx1, &vy1, &pxx1, &pxy1, &pyy1);
        /* Db = [-pxy, -pyy; pxx, pxy] */
        double A1[4] = {-pxy1, -pyy1, pxx1, pxy1};
        double k1J[4] = {
            A1[0]*J[0] + A1[1]*J[2], A1[0]*J[1] + A1[1]*J[3],
            A1[2]*J[0] + A1[3]*J[2], A1[2]*J[1] + A1[3]*J[3]
        };

        double x2 = x + 0.5*dt*vx1, y2 = y + 0.5*dt*vy1;
        double J2[4] = {J[0]+0.5*dt*k1J[0], J[1]+0.5*dt*k1J[1], J[2]+0.5*dt*k1J[2], J[3]+0.5*dt*k1J[3]};
        double vx2, vy2, pxx2, pxy2, pyy2;
        eval_chk_cell_Hp(x2, y2, M, p, &vx2, &vy2, &pxx2, &pxy2, &pyy2);
        double A2[4] = {-pxy2, -pyy2, pxx2, pxy2};
        double k2J[4] = {
            A2[0]*J2[0] + A2[1]*J2[2], A2[0]*J2[1] + A2[1]*J2[3],
            A2[2]*J2[0] + A2[3]*J2[2], A2[2]*J2[1] + A2[3]*J2[3]
        };

        double x3 = x + 0.5*dt*vx2, y3 = y + 0.5*dt*vy2;
        double J3[4] = {J[0]+0.5*dt*k2J[0], J[1]+0.5*dt*k2J[1], J[2]+0.5*dt*k2J[2], J[3]+0.5*dt*k2J[3]};
        double vx3, vy3, pxx3, pxy3, pyy3;
        eval_chk_cell_Hp(x3, y3, M, p, &vx3, &vy3, &pxx3, &pxy3, &pyy3);
        double A3[4] = {-pxy3, -pyy3, pxx3, pxy3};
        double k3J[4] = {
            A3[0]*J3[0] + A3[1]*J3[2], A3[0]*J3[1] + A3[1]*J3[3],
            A3[2]*J3[0] + A3[3]*J3[2], A3[2]*J3[1] + A3[3]*J3[3]
        };

        double x4 = x + dt*vx3, y4 = y + dt*vy3;
        double J4[4] = {J[0]+dt*k3J[0], J[1]+dt*k3J[1], J[2]+dt*k3J[2], J[3]+dt*k3J[3]};
        double vx4, vy4, pxx4, pxy4, pyy4;
        eval_chk_cell_Hp(x4, y4, M, p, &vx4, &vy4, &pxx4, &pxy4, &pyy4);
        double A4[4] = {-pxy4, -pyy4, pxx4, pxy4};
        double k4J[4] = {
            A4[0]*J4[0] + A4[1]*J4[2], A4[0]*J4[1] + A4[1]*J4[3],
            A4[2]*J4[0] + A4[3]*J4[2], A4[2]*J4[1] + A4[3]*J4[3]
        };

        x += (dt / 6.0) * (vx1 + 2.0*vx2 + 2.0*vx3 + vx4);
        y += (dt / 6.0) * (vy1 + 2.0*vy2 + 2.0*vy3 + vy4);
        for (int k = 0; k < 4; k++) J[k] += (dt / 6.0) * (k1J[k] + 2.0*k2J[k] + 2.0*k3J[k] + k4J[k]);
    }
    *x_out = x; *y_out = y;
    for (int k = 0; k < 4; k++) J_out[k] = J[k];
}

static void mat_mul(const double A[4], const double B[4], double C[4]) {
    C[0] = A[0]*B[0] + A[1]*B[2]; C[1] = A[0]*B[1] + A[1]*B[3];
    C[2] = A[2]*B[0] + A[3]*B[2]; C[3] = A[2]*B[1] + A[3]*B[3];
}
static void mat_inv2(const double A[4], double inv[4]) {
    double det = A[0]*A[3] - A[1]*A[2];
    inv[0] =  A[3]/det; inv[1] = -A[1]/det;
    inv[2] = -A[2]/det; inv[3] =  A[0]/det;
}

static void run_part3_superpos(void) {
    printf("\n=== PART 3: Simultaneous Multi-Scale Checkerboard Superpositions ===\n");

    /* 3a: Static Khintchine scaling of int |sum_{j=1}^J D^2 psi_j|_F on T^2 (B = 4) */
    printf("  [3a. Static superposition int |sum_{j=1}^J D^2 psi_j|_F (B=4, deterministic MC 40000 pts)]\n");
    printf("  %3s | %8s %8s %8s %8s | %8s\n", "p", "J=1", "J=2", "J=4", "J=8", "ratio J8/(8*J1)");
    int ps[4] = {2, 4, 8, 16};
    int Nsamp = 40000;
    for (int pi = 0; pi < 4; pi++) {
        int p = ps[pi];
        double sums[4] = {0, 0, 0, 0};
        int Js[4] = {1, 2, 4, 8};
        /* Halton/golden-ratio quasi-random sequence on [0, 1)^2 */
        double g1 = 0.75487766624669276, g2 = 0.56984029099805327;
        for (int n = 1; n <= Nsamp; n++) {
            double x = fmod(n * g1, 1.0);
            double y = fmod(n * g2, 1.0);
            double sxx = 0.0, sxy = 0.0, syy = 0.0;
            int M = 1;
            int ji = 0;
            for (int j = 1; j <= 8; j++) {
                double vx, vy, pxx, pxy, pyy;
                eval_chk_cell_Hp(x, y, M, p, &vx, &vy, &pxx, &pxy, &pyy);
                sxx += pxx; sxy += pxy; syy += pyy;
                if (j == Js[ji]) {
                    sums[ji] += sqrt(sxx*sxx + 2.0*sxy*sxy + syy*syy);
                    ji++;
                }
                M *= 4; /* Note: for j=8, 4^7 = 16384, fine in double! */
            }
        }
        for (int k = 0; k < 4; k++) sums[k] /= Nsamp;
        printf("  %3d | %8.3f %8.3f %8.3f %8.3f | %8.4f\n",
               p, sums[0], sums[1], sums[2], sums[3], sums[3] / (8.0 * sums[0]));
    }

    /* 3b: Exact comoving/pushforward flow X_t = X_t^(1) o ... o X_t^(J) at t = 0.5 (and t-integrated)!
     * Wait: at any fixed t, changing variables z = F_t^(J)(u) (area preserving!),
     * the pushforward velocity gradient is:
     *   D_x b(t, X_t(u)) = sum_{j=1}^J D_x tilde_b_j(t, X_t(u))
     * Let's compute the EXACT leading term A_j = DF_t^(j-1) * (Db_j) * (DF_t^(j-1))^{-1}
     * (note: this LOWER-BOUNDS the true D_x tilde_b_j because it omits the second-derivative
     * advection term D^2 F_t^(j-1) * b_j, AND for fine scales b_j ~ ell_j << 1 while Db_j ~ O(1),
     * so the leading term IS the exact asymptotic gradient as B -> infty!).
     * Let's compute BOTH:
     *   - individual pushforward norm E[|A_j|_F] (to measure the Lyapunov distortion blowup!)
     *   - combined sum norm int_0^1 E[|sum_j A_j|_F] dt vs sequential cost J * E[|Db_1|_F]! */
    printf("\n  [3b. Exact Comoving Pushforward X_t = X_t^(1) o ... o X_t^(J) (p=8, B=4)]\n");
    int p = 8;
    int NT_int = 10; /* midpoint quadrature on t in [0, 1] */
    int Npts = 2000;
    double g1 = 0.75487766624669276, g2 = 0.56984029099805327;
    double indiv_cost[5] = {0}, sum_cost[5] = {0}, max_norm_DF[5] = {0}, avg_norm_DF[5] = {0};

    for (int it = 0; it < NT_int; it++) {
        double t = (it + 0.5) / NT_int;
        for (int n = 1; n <= Npts; n++) {
            double u = fmod(n * g1, 1.0);
            double v = fmod(n * g2, 1.0);
            /* Compute X_t^(j) backwards from j = 4 down to 1:
             * Actually let w_4 = (u, v), w_3 = X_t^(4)(w_4), ..., w_0 = X_t^(1)(w_1).
             * Wait: to compute DF_t^(j-1) at w_{j-1}, we need forward flows from w_{j-1}:
             * Better: start from w_0? No, just compute w_4=(u,v), then w_3, w_2, w_1, w_0
             * and store each single-layer Jacobian J_k = D X_t^(k)(w_k)!
             * Then DF_t^(j-1)(w_{j-1}) = J_1 * J_2 * ... * J_{j-1}! */
            double wx[5], wy[5];
            double Jlay[5][4]; /* Jlay[j] = D X_t^(j)(w_j) for j = 1..4 */
            wx[4] = u; wy[4] = v;
            int Ms[5] = {0, 1, 4, 16, 64};
            for (int j = 4; j >= 1; j--) {
                cell_Hp_flow_and_jac(wx[j], wy[j], Ms[j], p, t, 20,
                                     &wx[j-1], &wy[j-1], Jlay[j]);
            }
            /* Build cumulative DF_{j-1} = J_1 * ... * J_{j-1} and evaluate A_j at w_{j-1}!
             * Note: b_j is evaluated at X_t^(j)(w_j) = w_{j-1}! */
            double DF[4] = {1.0, 0.0, 0.0, 1.0};
            double S[4] = {0.0, 0.0, 0.0, 0.0};
            for (int j = 1; j <= 4; j++) {
                double vx, vy, pxx, pxy, pyy;
                eval_chk_cell_Hp(wx[j-1], wy[j-1], Ms[j], p, &vx, &vy, &pxx, &pxy, &pyy);
                double Db[4] = {-pxy, -pyy, pxx, pxy};
                double DF_inv[4], tmp[4], Aj[4];
                mat_inv2(DF, DF_inv);
                mat_mul(DF, Db, tmp);
                mat_mul(tmp, DF_inv, Aj);

                double nDF = sqrt(DF[0]*DF[0] + DF[1]*DF[1] + DF[2]*DF[2] + DF[3]*DF[3]);
                avg_norm_DF[j] += nDF;
                if (nDF > max_norm_DF[j]) max_norm_DF[j] = nDF;

                double nAj = sqrt(Aj[0]*Aj[0] + Aj[1]*Aj[1] + Aj[2]*Aj[2] + Aj[3]*Aj[3]);
                indiv_cost[j] += nAj;
                for (int k = 0; k < 4; k++) S[k] += Aj[k];
                double nS = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
                sum_cost[j] += nS;

                double newDF[4];
                mat_mul(DF, Jlay[j], newDF);
                for (int k = 0; k < 4; k++) DF[k] = newDF[k];
            }
        }
    }
    double denom = (double)(NT_int * Npts);
    printf("  %2s | %10s %10s | %10s | %10s | %10s\n",
           "J", "avg|DF|_F", "max|DF|_F", "Layer j", "Comov Sum", "Seq J*L1");
    for (int j = 1; j <= 4; j++) {
        printf("  %2d | %10.3f %10.3f | %10.3f | %10.3f | %10.3f\n",
               j, avg_norm_DF[j]/denom, max_norm_DF[j],
               indiv_cost[j]/denom, sum_cost[j]/denom, j * (indiv_cost[1]/denom));
    }
}

int main(void) {
    run_part1_iso();
    run_part2_bands();
    run_part3_superpos();
    return 0;
}
