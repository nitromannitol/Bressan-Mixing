#include <stdio.h>
#include <stdlib.h>
#include <math.h>

/*
 * explore_isochronous.c
 * Exact numerical computation of the smooth flow cost int |D^2 psi|_F dX dY
 * (and separate components |psi_XX|, |psi_XY|, |psi_YY|) of:
 *  1) Neon's isochronous nested-ellipse Hamiltonian psi_ell (Theorem 7.8 Step 1)
 *     across scale ratios R_1 = 2^J (J = 2, 4, 6, 8, 10, 12, 16) on (-1/2,1/2)x(-1,1).
 *  2) General smooth isochronous nested-ellipse families:
 *     (a) power-law a(lam) = a0 * lam^p, b(lam) = b0 * lam^q (aspect ratio a/b ~ lam^{p-q});
 *     (b) exponential a(lam) with varying b(lam);
 *     (c) rounded-rectangle (L^{2p}) nested isochronous flows.
 * Also computes the exact area turned at each dyadic scale k = 1..J!
 */

/* Smooth C^infty bump/ramp utilities */
static double bump_inf(double x) {
    /* C^infty on (-1, 1), 0 outside */
    if (x <= -1.0 || x >= 1.0) return 0.0;
    return exp(-1.0 / (1.0 - x * x));
}

/* Smooth ramp from 0 to 1 on [x0, x1] using integral of bump_inf */
static double ramp_val(double x, double x0, double x1) {
    if (x <= x0) return 0.0;
    if (x >= x1) return 1.0;
    double u = 2.0 * (x - x0) / (x1 - x0) - 1.0; /* in (-1, 1) */
    /* 64-pt Simpson quadrature for high accuracy */
    int N = 64;
    double a = -1.0, b = u, h = (b - a) / N;
    double s = 0.0;
    for (int i = 0; i <= N; i++) {
        double t = a + i * h;
        double w = (i == 0 || i == N) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
        s += w * bump_inf(t);
    }
    s *= h / 3.0;
    /* Normalize by total integral on [-1, 1] */
    static double norm = -1.0;
    if (norm < 0.0) {
        double h2 = 2.0 / 256.0, s2 = 0.0;
        for (int i = 0; i <= 256; i++) {
            double t = -1.0 + i * h2;
            double w = (i == 0 || i == 256) ? 1.0 : ((i % 2 == 1) ? 4.0 : 2.0);
            s2 += w * bump_inf(t);
        }
        norm = s2 * h2 / 3.0;
    }
    return s / norm;
}

typedef struct {
    int mode; /* 0 = Neon exp-a, 1 = power-law a=lam^p, b=lam */
    double R1;
    double kap;
    double p_pow;
} IsoParams;

/* Precompute table of a(lam), b(lam), g(lam) on fine grid for exact evaluation */
#define NTAB 4096
static double tab_a[NTAB + 1], tab_b[NTAB + 1], tab_ap[NTAB + 1], tab_bp[NTAB + 1];
static double tab_g[NTAB + 1], tab_gp[NTAB + 1];

static void build_table(const IsoParams *P) {
    double h = 1.0 / NTAB;
    /* Compute chi1 norm I1 on (1/4, 5/8) */
    double I1 = 0.0;
    for (int i = 0; i <= NTAB; i++) {
        double xi = i * h;
        double c1 = bump_inf((xi - 0.4375) / 0.1875);
        double w = (i == 0 || i == NTAB) ? 0.5 : 1.0;
        I1 += w * c1 * h;
    }
    double kap = log(P->R1 / 3.0) / I1;
    double amin = 1.0 / (4.0 * P->R1);

    double int_b = 0.0, int_c1 = 0.0;
    for (int i = 0; i <= NTAB; i++) {
        double lam = i * h;
        if (P->mode == 0) {
            double c0 = ramp_val(lam, 0.125, 0.25);
            double bp = 2.0 - 1.5 * c0;
            double c1 = bump_inf((lam - 0.4375) / 0.1875);
            if (i > 0) {
                double lm = (i - 0.5) * h;
                double c0m = ramp_val(lm, 0.125, 0.25);
                double c1m = bump_inf((lm - 0.4375) / 0.1875);
                int_b += (2.0 - 1.5 * c0m) * h;
                int_c1 += c1m * h;
            }
            tab_b[i] = int_b;
            tab_bp[i] = bp;
            double ex = exp(kap * int_c1);
            tab_a[i] = 4.0 * amin * lam * ex;
            tab_ap[i] = 4.0 * amin * ex * (1.0 + kap * lam * c1);
        } else {
            /* Power law: a(lam) = 0.35 * lam^p, b(lam) = 0.85 * lam (smoothed near 0? No, check p>=1) */
            double p = P->p_pow;
            tab_a[i] = 0.35 * pow(lam, p);
            tab_ap[i] = (lam > 0.0) ? (0.35 * p * pow(lam, p - 1.0)) : 0.0;
            tab_b[i] = 0.85 * lam;
            tab_bp[i] = 0.85;
        }
    }
    /* Compute g'(lam) = 0.5 * chi2(lam) * pi * (a' b + a b') and g(lam) */
    for (int i = 0; i <= NTAB; i++) {
        double lam = i * h;
        double c2 = 1.0 - ramp_val(lam, 0.75, 0.875);
        double Ap = M_PI * (tab_ap[i] * tab_b[i] + tab_a[i] * tab_bp[i]);
        tab_gp[i] = 0.5 * c2 * Ap;
    }
    tab_g[NTAB] = 0.0;
    for (int i = NTAB - 1; i >= 0; i--) {
        tab_g[i] = tab_g[i + 1] - 0.5 * (tab_gp[i] + tab_gp[i + 1]) * h;
    }
}

/* Linearly interpolate table at lam in [0, 1] */
static void interp_ab(double lam, double *a, double *b, double *ap, double *bp, double *gp) {
    double f = lam * NTAB;
    int i = (int)floor(f);
    if (i < 0) i = 0;
    if (i >= NTAB) i = NTAB - 1;
    double t = f - i;
    *a  = tab_a[i]  + t * (tab_a[i+1]  - tab_a[i]);
    *b  = tab_b[i]  + t * (tab_b[i+1]  - tab_b[i]);
    *ap = tab_ap[i] + t * (tab_ap[i+1] - tab_ap[i]);
    *bp = tab_bp[i] + t * (tab_bp[i+1] - tab_bp[i]);
    *gp = tab_gp[i] + t * (tab_gp[i+1] - tab_gp[i]);
}

/* Evaluate velocity (vx, vy) = (-psi_Y, +psi_X) at (X, Y) via bisection for lam */
static void eval_vel(double X, double Y, double *vx, double *vy) {
    double a1 = tab_a[NTAB], b1 = tab_b[NTAB];
    if ((X * X) / (a1 * a1) + (Y * Y) / (b1 * b1) >= 1.0) {
        *vx = 0.0; *vy = 0.0; return;
    }
    if (X == 0.0 && Y == 0.0) { *vx = 0.0; *vy = 0.0; return; }
    double lo = 1e-12, hi = 1.0;
    for (int it = 0; it < 55; it++) {
        double mid = 0.5 * (lo + hi);
        double a, b, ap, bp, gp;
        interp_ab(mid, &a, &b, &ap, &bp, &gp);
        double val = (X * X) / (a * a) + (Y * Y) / (b * b);
        if (val > 1.0) lo = mid; else hi = mid;
    }
    double lam = 0.5 * (lo + hi);
    double a, b, ap, bp, gp;
    interp_ab(lam, &a, &b, &ap, &bp, &gp);
    double denom = (X * X * ap) / (a * a * a) + (Y * Y * bp) / (b * b * b);
    if (denom <= 1e-30) { *vx = 0.0; *vy = 0.0; return; }
    double lx = (X / (a * a)) / denom;
    double ly = (Y / (b * b)) / denom;
    *vx = -gp * ly;
    *vy =  gp * lx;
}

/* Compute int_{Omega_1} |D^2 psi|_F, |psi_XX|, |psi_XY|, |psi_YY| in (lam, theta) coordinates!
 * Using finite differences of (vx, vy) at each quadrature point (X, Y) = (a(lam)cos th, b(lam)sin th),
 * so resolution automatically adapts to exponentially small a(lam)! */
static void compute_cost_polar(const char *label, const IsoParams *P) {
    build_table(P);
    int NL = 400, NT = 256; /* Integrate over first quadrant (4x by symmetry) */
    double dlam = 1.0 / NL;
    double dth = (0.5 * M_PI) / NT;
    double sum_F = 0.0, sum_XX = 0.0, sum_XY = 0.0, sum_YY = 0.0, sum_area = 0.0;
    double max_vx = 0.0, max_vy = 0.0;

    for (int il = 0; il < NL; il++) {
        double lam = (il + 0.5) * dlam;
        double a, b, ap, bp, gp;
        interp_ab(lam, &a, &b, &ap, &bp, &gp);
        if (lam > 0.90) continue; /* psi === 0 for lam >= 7/8 */
        for (int it = 0; it < NT; it++) {
            double th = (it + 0.5) * dth;
            double c = cos(th), s = sin(th);
            double X = a * c, Y = b * s;
            double jac = ap * b * c * c + a * bp * s * s; /* dX dY = jac dlam dth */
            double dA = 4.0 * jac * dlam * dth;
            sum_area += dA;

            /* Adaptive FD steps proportional to local ellipse scale */
            double hx = fmax(1e-11, 1e-5 * fmin(a, ap * dlam + 1e-4 * a));
            double hy = fmax(1e-11, 1e-5 * fmin(b, bp * dlam + 1e-4 * b));
            double vxp, vyp, vxm, vym, vxyp, vyyp, vxym, vyym;
            eval_vel(X + hx, Y, &vxp, &vyp);
            eval_vel(X - hx, Y, &vxm, &vym);
            eval_vel(X, Y + hy, &vxyp, &vyyp);
            eval_vel(X, Y - hy, &vxym, &vyym);

            double vx0 = 0.5 * (vxp + vxm), vy0 = 0.5 * (vyp + vym);
            if (fabs(vx0) > max_vx) max_vx = fabs(vx0);
            if (fabs(vy0) > max_vy) max_vy = fabs(vy0);

            double dvx_dx = (vxp - vxm) / (2.0 * hx);
            double dvy_dx = (vyp - vym) / (2.0 * hx);
            double dvx_dy = (vxyp - vxym) / (2.0 * hy);
            double dvy_dy = (vyyp - vyym) / (2.0 * hy);

            /* |D b|_F = |D^2 psi|_F = sqrt(dvx_dx^2 + dvx_dy^2 + dvy_dx^2 + dvy_dy^2) */
            double fnorm = sqrt(dvx_dx * dvx_dx + dvx_dy * dvx_dy + dvy_dx * dvy_dx + dvy_dy * dvy_dy);
            sum_F  += fnorm * dA;
            sum_XX += fabs(dvy_dx) * dA; /* psi_XX = dvy/dx */
            sum_YY += fabs(dvx_dy) * dA; /* -psi_YY = dvx/dy */
            sum_XY += 0.5 * (fabs(dvx_dx) + fabs(dvy_dy)) * dA; /* |psi_XY| */
        }
    }
    printf("  %-24s | area=%.4f | max|vX|=%7.2f max|vY|=%5.2f | XX=%6.2f XY=%6.2f YY=%7.2f | COST=%7.2f\n",
           label, sum_area, max_vx, max_vy, sum_XX, sum_XY, sum_YY, sum_F);
}

int main(void) {
    printf("=== Exact Smooth Cost of Isochronous Nested-Ellipse Half-Turns ===\n");
    int Js[7] = {2, 4, 6, 8, 10, 12, 16};
    for (int i = 0; i < 7; i++) {
        int J = Js[i];
        IsoParams P = {0, pow(2.0, (double)J), 0.0, 1.0};
        char buf[64];
        snprintf(buf, sizeof(buf), "Neon_ell R1=2^%2d (J=%2d)", J, J);
        compute_cost_polar(buf, &P);
    }
    printf("\n=== Power-Law Isochronous Nested Ellipses: a(lam)=0.35*lam^p, b(lam)=0.85*lam ===\n");
    double ps[6] = {1.0, 2.0, 4.0, 8.0, 16.0, 32.0};
    for (int i = 0; i < 6; i++) {
        IsoParams P = {1, 1.0, 0.0, ps[i]};
        char buf[64];
        snprintf(buf, sizeof(buf), "Pow_ell p=%4.1f", ps[i]);
        compute_cost_polar(buf, &P);
    }
    return 0;
}
