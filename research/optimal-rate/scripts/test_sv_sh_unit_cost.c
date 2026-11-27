#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static inline double wrap1(double x) {
    x -= floor(x);
    return x;
}
static inline double d1(double a, double b) {
    double d = fabs(a - b);
    return (d > 0.5) ? (1.0 - d) : d;
}
static inline double d2(double x1, double y1, double x2, double y2) {
    double dx = d1(x1, x2), dy = d1(y1, y2);
    return sqrt(dx * dx + dy * dy);
}

/* Test whether pure S_V + S_H compositions of unit cost A_S = 1 can achieve large
   I_eps(G, pi) = E[log(d_eps(G u, G v) / d_eps(u, v))] across various matchings pi. */
typedef struct {
    int dir;    /* 0 = V, 1 = H */
    double pos; /* strip [pos, pos + w) */
    double w;
    double shift;
} Shear;

static void apply_shears(const Shear *sh, int n, double *x, double *y) {
    for (int i = 0; i < n; i++) {
        if (sh[i].dir == 0) {
            if (wrap1(*x - sh[i].pos) < sh[i].w) *y = wrap1(*y + sh[i].shift);
        } else {
            if (wrap1(*y - sh[i].pos) < sh[i].w) *x = wrap1(*x + sh[i].shift);
        }
    }
}

static double eval_matching(const Shear *sh, int n, double eps, int mode, int n_pairs) {
    unsigned int seed = 424242;
    double sum = 0.0;
    for (int p = 0; p < n_pairs; p++) {
        double ux = (double)rand_r(&seed) / (double)RAND_MAX;
        double uy = (double)rand_r(&seed) / (double)RAND_MAX;
        double vx, vy;
        if (mode == 0) {
            /* Fixed tiny distance eps at 45 deg */
            vx = wrap1(ux + eps * 0.70710678);
            vy = wrap1(uy + eps * 0.70710678);
        } else if (mode == 1) {
            /* Multiscale reflection across x=0, y=0: (u) <-> (-u) */
            vx = wrap1(-ux);
            vy = wrap1(-uy);
        } else if (mode == 2) {
            /* Multiscale 45-deg reflection across x=0: (x,y) <-> (-x, y - 2x) */
            double sx = (ux < 0.5) ? ux : (ux - 1.0);
            vx = wrap1(-sx);
            vy = wrap1(uy - 2.0 * sx);
        } else {
            /* Dyadic scale-matched pairs: r = 2^{-k} on disjoint vertical strips */
            double sx = (ux < 0.5) ? ux : (ux - 1.0);
            double r = fabs(sx);
            if (r < eps) r = eps;
            vx = wrap1(ux + 0.5 * r);
            vy = wrap1(uy + 0.5 * r);
        }
        double d0 = d2(ux, uy, vx, vy);
        if (d0 < eps) d0 = eps;
        apply_shears(sh, n, &ux, &uy);
        apply_shears(sh, n, &vx, &vy);
        double d1v = d2(ux, uy, vx, vy);
        if (d1v < eps) d1v = eps;
        sum += log(d1v / d0);
    }
    return sum / (double)n_pairs;
}

int main(void) {
    double eps = 1e-6;
    int ms[5] = {2, 10, 50, 200, 1000};
    const char *mnames[4] = {"fixed-eps", "origin-refl", "45deg-x0", "dyadic-45"};

    printf("=== Test 1: Alternating V/H step shears of total cost A_S = 1, uniform cuts ===\n");
    for (int mi = 0; mi < 5; mi++) {
        int m = ms[mi];
        Shear *sh = (Shear *)malloc(m * sizeof(Shear));
        double shift = 0.5 / (double)m; /* each strip shear has TV = 2*shift = 1/m, total = 1 */
        for (int i = 0; i < m; i++) {
            sh[i].dir = i % 2;
            sh[i].pos = (double)(i / 2) / (double)(m / 2);
            sh[i].w = 0.5;
            sh[i].shift = shift;
        }
        printf("  m=%4d (Thm5.11 RHS=%.2f):", m, (double)m * log(1.0 + 6.0/m) + 6.0 * log(1.0 + m/6.0));
        for (int mode = 0; mode < 4; mode++)
            printf("  %s=%.4f", mnames[mode], eval_matching(sh, m, eps, mode, 40000));
        printf("\n");
        free(sh);
    }

    printf("\n=== Test 2: Alternating V/H shears at x=0, y=0 (aligned cuts), total cost A_S = 1 ===\n");
    for (int mi = 0; mi < 5; mi++) {
        int m = ms[mi];
        Shear *sh = (Shear *)malloc(m * sizeof(Shear));
        double shift = 0.5 / (double)m;
        for (int i = 0; i < m; i++) {
            sh[i].dir = i % 2;
            sh[i].pos = 0.0;
            sh[i].w = 0.5;
            sh[i].shift = shift;
        }
        printf("  m=%4d:", m);
        for (int mode = 0; mode < 4; mode++)
            printf("  %s=%.4f", mnames[mode], eval_matching(sh, m, eps, mode, 40000));
        printf("\n");
        free(sh);
    }

    printf("\n=== Test 3: Alternating V/H shears at log-spaced cuts 2^{-k}, total cost A_S = 1 ===\n");
    for (int mi = 0; mi < 4; mi++) {
        int m = ms[mi];
        Shear *sh = (Shear *)malloc(m * sizeof(Shear));
        double shift = 0.5 / (double)m;
        for (int i = 0; i < m; i++) {
            sh[i].dir = i % 2;
            int k = (i / 2) % 20;
            sh[i].pos = pow(2.0, -(double)(k + 1));
            sh[i].w = 0.5;
            sh[i].shift = shift;
        }
        printf("  m=%4d:", m);
        for (int mode = 0; mode < 4; mode++)
            printf("  %s=%.4f", mnames[mode], eval_matching(sh, m, eps, mode, 40000));
        printf("\n");
        free(sh);
    }

    printf("\n=== Test 4: Random V/H shears (random pos, width, shift sum=0.5), total cost A_S = 1 ===\n");
    unsigned int seed = 9999;
    for (int mi = 0; mi < 5; mi++) {
        int m = ms[mi];
        Shear *sh = (Shear *)malloc(m * sizeof(Shear));
        double shift = 0.5 / (double)m;
        for (int i = 0; i < m; i++) {
            sh[i].dir = i % 2;
            sh[i].pos = (double)rand_r(&seed) / (double)RAND_MAX;
            sh[i].w = 0.05 + 0.45 * (double)rand_r(&seed) / (double)RAND_MAX;
            sh[i].shift = shift;
        }
        printf("  m=%4d:", m);
        for (int mode = 0; mode < 4; mode++)
            printf("  %s=%.4f", mnames[mode], eval_matching(sh, m, eps, mode, 40000));
        printf("\n");
        free(sh);
    }
    return 0;
}
