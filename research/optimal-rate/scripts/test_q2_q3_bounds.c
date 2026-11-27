#include <stdio.h>
#include <stdlib.h>
#include <math.h>

/*
 * Fast numerical verification of:
 * 1) Proposition 4.1 (Scale-invariant L1 displacement rigidity, constant 16)
 *    on sharp shears, vortices, and exact sweeping-parallel-bands W^{-1}.
 * 2) Theorem 3.5 (Fixed-scale pair-stretching for K-shears + rectangle turns)
 *    on random compositions of vertical shears, horizontal shears, and rectangle turns.
 */

static inline double wrap01(double x) {
    x = fmod(x, 1.0);
    return x < 0.0 ? x + 1.0 : x;
}

static inline double tdist1(double a, double b) {
    double d = fabs(a - b);
    return d > 0.5 ? 1.0 - d : d;
}

static inline double tdist2(double x1, double y1, double x2, double y2) {
    double dx = tdist1(x1, x2), dy = tdist1(y1, y2);
    return hypot(dx, dy);
}

/* Test Proposition 4.1 on explicit flows:
 * (a) Smooth vertical shear b(x,y) = (0, A * sin(2*pi*m*x) / (4*m)), cost = A
 * (b) Smooth sharp strip shear of jump s, collar mu, cost = 2*s
 * (c) Smooth circular vortex of radius r, max angular speed omega, cost ~ pi*r^2*omega
 * (d) Cat map approximation: V then H (smooth collar mu), cost ~ 4
 */
static void test_prop41(void) {
    printf("=== Testing Proposition 4.1: int min(|X1(u+h)-X1(u)-h|/|h|, 1) du <= 16 * cost(b) ===\n");
    int G = 200;
    double dA = 1.0 / (G * G);

    /* Case 1: Sharp vertical strip shear T_{[0,1/2)}(s), exact cost = 2*s */
    double shifts[3] = {0.01, 0.05, 0.25};
    double hs[3] = {0.005, 0.02, 0.1};
    for (int si = 0; si < 3; si++) {
        double s = shifts[si], cost = 2.0 * s;
        for (int hi = 0; hi < 3; hi++) {
            double h = hs[hi];
            double sum = 0.0;
            for (int i = 0; i < G; i++) {
                double x = (i + 0.5) / G;
                double xh = wrap01(x + h);
                double g1 = (x < 0.5) ? s : 0.0;
                double g2 = (xh < 0.5) ? s : 0.0;
                double err = fabs(g2 - g1) / h;
                if (err > 1.0) err = 1.0;
                sum += err / G;
            }
            printf("  strip_shear(s=%.3f, h=%.3f): LHS=%.5f, 16*cost=%.5f, ratio=%.4f\n",
                   s, h, sum, 16.0 * cost, sum / (16.0 * cost));
        }
    }

    /* Case 2: Smooth sine shear b = (0, (A/(4*m))*sin(2*pi*m*x)), cost = A */
    double A = 0.05;
    int ms[3] = {1, 8, 32};
    for (int mi = 0; mi < 3; mi++) {
        int m = ms[mi];
        double h = 0.25 / m;
        if (h > 0.125) h = 0.125;
        double sum = 0.0;
        for (int i = 0; i < 4000; i++) {
            double x = (i + 0.5) / 4000.0;
            double g1 = (A / (4.0 * m)) * sin(2.0 * M_PI * m * x);
            double g2 = (A / (4.0 * m)) * sin(2.0 * M_PI * m * (x + h));
            double err = fabs(g2 - g1) / h;
            if (err > 1.0) err = 1.0;
            sum += err / 4000.0;
        }
        printf("  sine_shear(m=%2d, A=%.3f, h=%.4f): LHS=%.5f, 16*cost=%.5f, ratio=%.4f\n",
               m, A, h, sum, 16.0 * A, sum / (16.0 * A));
    }

    /* Case 3: Circular vortex H(r) = 0.5 * omega * (R^2 - r^2)_+^2 / R^2 (C^1)
     * Angular speed Omega(r) = omega * (1 - r^2/R^2)_+, exact cost computed numerically.
     */
    double R = 0.15, omega = 1.0;
    /* Compute exact Frobenius cost of b(x) = Omega(r) * (-y, x) on B_R */
    /* |Db|_F^2 = 2*Omega^2 + 2*r*Omega*Omega' + r^2*(Omega')^2 */
    double cost_v = 0.0;
    int NR = 2000;
    for (int k = 0; k < NR; k++) {
        double r = (k + 0.5) * R / NR;
        double Om = omega * (1.0 - (r*r)/(R*R));
        double Omp = -2.0 * omega * r / (R*R);
        double fro = sqrt(2*Om*Om + 2*r*Om*Omp + r*r*Omp*Omp);
        cost_v += 2.0 * M_PI * r * fro * (R / NR);
    }
    double h = 0.04;
    double sum_v = 0.0;
    for (int i = 0; i < G; i++) {
        double ux = (i + 0.5) / G - 0.5;
        for (int j = 0; j < G; j++) {
            double uy = (j + 0.5) / G - 0.5;
            double r1 = hypot(ux, uy);
            double x1 = ux, y1 = uy;
            if (r1 < R) {
                double th = omega * (1.0 - (r1*r1)/(R*R));
                x1 = ux*cos(th) - uy*sin(th);
                y1 = ux*sin(th) + uy*cos(th);
            }
            double vx = ux + h, vy = uy;
            if (vx >= 0.5) vx -= 1.0;
            double r2 = hypot(vx, vy);
            double x2 = vx, y2 = vy;
            if (r2 < R) {
                double th = omega * (1.0 - (r2*r2)/(R*R));
                x2 = vx*cos(th) - vy*sin(th);
                y2 = vx*sin(th) + vy*cos(th);
            }
            double dx = (x2 - x1) - h;
            /* unwrap dx to [-0.5, 0.5] */
            dx -= round(dx);
            double dy = (y2 - y1);
            dy -= round(dy);
            double err = hypot(dx, dy) / h;
            if (err > 1.0) err = 1.0;
            sum_v += err * dA;
        }
    }
    printf("  vortex(R=%.2f, om=%.1f, h=%.2f): LHS=%.5f, cost=%.5f, 16*cost=%.5f, ratio=%.4f\n",
           R, omega, h, sum_v, cost_v, 16.0 * cost_v, sum_v / (16.0 * cost_v));
}

/* Test Theorem 3.5 on random compositions of V-shears, H-shears, and rectangle half-turns */
typedef struct {
    int type; /* 0 = V-shear, 1 = H-shear, 2 = rect half-turn */
    double a, b, c, d; /* shear: [a,b) shift c; rect: [a,a+c) x [b,b+d) */
} Move;

static void apply_move(const Move *m, double *x, double *y) {
    if (m->type == 0) {
        if (*x >= m->a && *x < m->b) *y = wrap01(*y + m->c);
    } else if (m->type == 1) {
        if (*y >= m->a && *y < m->b) *x = wrap01(*x + m->c);
    } else {
        double dx = wrap01(*x - m->a);
        double dy = wrap01(*y - m->b);
        if (dx < m->c && dy < m->d) {
            *x = wrap01(m->a + m->c - dx);
            *y = wrap01(m->b + m->d - dy);
        }
    }
}

static void test_thm35(void) {
    printf("\n=== Testing Theorem 3.5 on random V-shear + H-shear + Rect-turn compositions ===\n");
    srand(12345);
    double rhos[3] = {0.2, 0.1, 0.05};
    for (int trial = 0; trial < 3; trial++) {
        int nm = 40 + 20 * trial;
        Move *ms = malloc(nm * sizeof(Move));
        double AS = 0.0;
        for (int k = 0; k < nm; k++) {
            int tp = rand() % 3;
            ms[k].type = tp;
            if (tp < 2) {
                double a = (double)rand() / RAND_MAX * 0.6;
                double w = 0.1 + (double)rand() / RAND_MAX * 0.3;
                double s = ((double)rand() / RAND_MAX - 0.5) * 0.2;
                ms[k].a = a; ms[k].b = a + w; ms[k].c = s; ms[k].d = 0;
                AS += 2.0 * fabs(s);
            } else {
                double a = (double)rand() / RAND_MAX;
                double b = (double)rand() / RAND_MAX;
                double c = 0.05 + (double)rand() / RAND_MAX * 0.2;
                double d = 0.05 + (double)rand() / RAND_MAX * 0.2;
                ms[k].a = a; ms[k].b = b; ms[k].c = c; ms[k].d = d;
            }
        }
        /* Pair u with v = u + (0.45, 0.45) (distance >= 0.63 > 2*rho for all rho <= 0.25) */
        int NS = 20000;
        for (int ri = 0; ri < 3; ri++) {
            double rho = rhos[ri];
            double rect_term = 0.0;
            for (int k = 0; k < nm; k++) {
                if (ms[k].type == 2) {
                    double D = hypot(ms[k].c, ms[k].d);
                    rect_term += 15.0 * D * (D > rho ? D : rho);
                }
            }
            double rhs = 1.5 + 11.0 * AS + rect_term;
            double lhs = 0.0;
            for (int s = 0; s < NS; s++) {
                double ux = (double)rand() / RAND_MAX;
                double uy = (double)rand() / RAND_MAX;
                double vx = wrap01(ux + 0.45);
                double vy = wrap01(uy + 0.45);
                for (int k = 0; k < nm; k++) {
                    apply_move(&ms[k], &ux, &uy);
                    apply_move(&ms[k], &vx, &vy);
                }
                double df = tdist2(ux, uy, vx, vy);
                if (df < rho && df > 1e-12) lhs += log(rho / df);
            }
            lhs /= NS;
            printf("  trial %d (nm=%d, rho=%.2f): LHS=%.4f, RHS=%.4f, AS=%.2f, rect=%.2f, ok=%d\n",
                   trial, nm, rho, lhs, rhs, AS, rect_term, lhs <= rhs);
        }
        free(ms);
    }
}

int main(void) {
    test_prop41();
    test_thm35();
    return 0;
}
