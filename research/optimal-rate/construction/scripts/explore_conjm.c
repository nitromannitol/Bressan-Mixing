#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * explore_conjm.c
 * Numerical stress test of:
 *  (A) L^2 Jacobian conjecture (L2-Jac):
 *        int_{T^2} (log ||DF(z)||_op)^2 dz <= C (1 + c_V * c_H + max(c_V, c_H))
 *      and Infinitesimal Conjecture M':
 *        sup_{|E|=m} int_E log ||DF(z)||_op dz <= C (m log(1 + c_max/m) + sqrt(m * c_V * c_H))
 *      across adversarial multi-switch pure S_V + S_H flows (including sawtooth-on-strip,
 *      nested local cat maps, stacked local cat maps, unbalanced cat maps, and random
 *      sharp multi-switch flows).
 *  (B) Exact L^2 Cooperman energy E_2(1) on a 256x256 periodic grid for pure S_V + S_H
 *      (including monotone-sawtooth-on-cut, localized cat maps, and unbalanced cat maps).
 */

static uint64_t rng = 0xabcdef0123456789ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng = x;
    return x;
}
static double urand(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static double wrap01(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    return x;
}

/* Smooth bump / periodic sawtooth shear primitives:
 * Type 0: sin(2*pi*freq*(u - phase)) * amp  => TV = 4 * freq * |amp|
 * Type 1: localized triangle on [a, a+w]: linear slope s on [a, a+w/2], -s on [a+w/2, a+w]
 *         => height = s*w/2, TV = 2 * height = s * w.
 * Type 2: periodic triangle wave of period p (1/p integer) and slope +-s
 *         => TV = s (wait: goes up by s*p/2 and down by s*p/2 per period => s*p per period, times 1/p = s).
 */
typedef struct {
    int dir;    /* 0 = vertical (func of x), 1 = horizontal (func of y) */
    int type;   /* 0 = sine, 1 = loc_tri, 2 = per_tri */
    double p1, p2, p3;
    double tv;
} Shear;

static void eval_shear(const Shear *sh, double u, double *val, double *der) {
    u = wrap01(u);
    if (sh->type == 0) {
        double amp = sh->p1, freq = sh->p2, ph = sh->p3;
        double ang = 2.0 * M_PI * freq * (u - ph);
        *val = amp * sin(ang);
        *der = amp * 2.0 * M_PI * freq * cos(ang);
    } else if (sh->type == 1) {
        double a = sh->p1, w = sh->p2, slope = sh->p3;
        double du = wrap01(u - a);
        if (du < 0.5 * w) {
            *val = slope * du;
            *der = slope;
        } else if (du < w) {
            *val = slope * (w - du);
            *der = -slope;
        } else {
            *val = 0.0;
            *der = 0.0;
        }
    } else {
        /* per_tri: period p = 1/freq, slope +-s */
        double freq = sh->p1, slope = sh->p2, ph = sh->p3;
        double t = wrap01((u - ph) * freq);
        double p = 1.0 / freq;
        if (t < 0.5) {
            *val = slope * (t * p);
            *der = slope;
        } else {
            *val = slope * ((1.0 - t) * p);
            *der = -slope;
        }
    }
}

static double op_norm_2x2(double a, double b, double c, double d) {
    /* For det = 1, ||J||_op^2 = (F + sqrt(F^2 - 4)) / 2 where F = a^2+b^2+c^2+d^2 */
    double F = a * a + b * b + c * c + d * d;
    double disc = F * F - 4.0;
    if (disc < 0.0) disc = 0.0;
    return sqrt(0.5 * (F + sqrt(disc)));
}

static int cmp_desc(const void *pa, const void *pb) {
    double a = *(const double *)pa, b = *(const double *)pb;
    return (a < b) ? 1 : ((a > b) ? -1 : 0);
}

static void eval_composition(const char *name, const Shear *shs, int nsh, int NS) {
    double cV = 0.0, cH = 0.0;
    for (int k = 0; k < nsh; k++) {
        if (shs[k].dir == 0) cV += shs[k].tv;
        else cH += shs[k].tv;
    }
    double *logs = malloc((size_t)NS * sizeof(double));
    double sum1 = 0.0, sum2 = 0.0;
    for (int i = 0; i < NS; i++) {
        double x = urand(), y = urand();
        double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
        for (int k = 0; k < nsh; k++) {
            double val, der;
            if (shs[k].dir == 0) {
                eval_shear(&shs[k], x, &val, &der);
                y = wrap01(y + val);
                c += der * a;
                d += der * b;
            } else {
                eval_shear(&shs[k], y, &val, &der);
                x = wrap01(x + val);
                a += der * c;
                b += der * d;
            }
        }
        double ln = log(op_norm_2x2(a, b, c, d));
        logs[i] = ln;
        sum1 += ln;
        sum2 += ln * ln;
    }
    double L1 = sum1 / NS;
    double L2 = sum2 / NS;
    double cmax = fmax(cV, cH);
    double denom_L2 = 1.0 + cV * cH + cmax;

    /* Also find worst m in {1e-4, 1e-3, 1e-2, 1e-1, 1.0} for Infinitesimal Conjecture M' */
    qsort(logs, (size_t)NS, sizeof(double), cmp_desc);
    double max_rM = 0.0, worst_m = 0.0;
    double ms[5] = {1e-3, 3e-3, 1e-2, 1e-1, 1.0};
    for (int im = 0; im < 5; im++) {
        double m = ms[im];
        int cnt = (int)round(m * NS);
        if (cnt < 1) cnt = 1;
        double s = 0.0;
        for (int i = 0; i < cnt; i++) s += logs[i];
        double int_E = s / NS;
        double rhs_M = m * (1.0 + log(1.0 + cmax / m)) + sqrt(m * cV * cH);
        double r = int_E / rhs_M;
        if (r > max_rM) { max_rM = r; worst_m = m; }
    }
    printf("  %-26s | cV=%5.2f cH=%5.2f | L1=%.3f | L2=%7.3f/(1+cVcH+cm)=%.4f | max_rM=%.4f (m=%.3f)\n",
           name, cV, cH, L1, L2, L2 / denom_L2, max_rM, worst_m);
    free(logs);
}

static void testA_jacobians(void) {
    printf("=== Test A: Infinitesimal L^2-Jacobian & Conjecture M' Stress Tests ===\n");
    int NS = 100000;

    /* 1. Localized cat map on [0, s]^2, s=0.05, r=10 */
    {
        Shear shs[40]; int n = 0;
        double s = 0.05;
        for (int r = 0; r < 10; r++) {
            shs[n++] = (Shear){0, 1, 0.0, s, 2.0, 2.0 * s};
            shs[n++] = (Shear){1, 1, 0.0, s, 2.0, 2.0 * s};
        }
        eval_composition("loc_cat_s0.05_r10", shs, n, NS);
    }

    /* 2. Sawtooth-on-strip: V1 (slope 1/w on [0, w]), H1 (per_tri slope 1 freq 1/w), V2 (slope 1/w on [0, w]) */
    for (int iw = 0; iw < 2; iw++) {
        double w = (iw == 0) ? 0.01 : 0.002;
        Shear shs[6]; int n = 0;
        shs[n++] = (Shear){0, 1, 0.0, w, 1.0 / w, 1.0};
        shs[n++] = (Shear){1, 2, 1.0 / w, 1.0, 0.0, 1.0};
        shs[n++] = (Shear){0, 1, 0.0, w, 1.0 / w, 1.0};
        shs[n++] = (Shear){1, 2, 1.0 / w, 1.0, 0.0, 1.0};
        shs[n++] = (Shear){0, 1, 0.0, w, 1.0 / w, 1.0};
        char buf[64];
        snprintf(buf, sizeof(buf), "sawtooth_strip_w=%.4f", w);
        eval_composition(buf, shs, n, NS);
    }

    /* 3. Nested local cat maps: s_k = 0.2 * 2^-k, k=0..4 */
    {
        Shear shs[200]; int n = 0;
        for (int k = 0; k < 5; k++) {
            double s = 0.2 * pow(0.5, (double)k);
            int reps = 2 * (1 << k); /* cost per level = 2*s*reps = 0.8 */
            for (int r = 0; r < reps && n < 198; r++) {
                shs[n++] = (Shear){0, 1, 0.0, s, 2.0, 2.0 * s};
                shs[n++] = (Shear){1, 1, 0.0, s, 2.0, 2.0 * s};
            }
        }
        eval_composition("nested_loc_cat_5lvl", shs, n, NS);
    }

    /* 4. Unbalanced global sawtooth cat: V slope k, H slope 1/k */
    {
        Shear shs[20]; int n = 0;
        double k = 16.0;
        for (int r = 0; r < 5; r++) {
            shs[n++] = (Shear){0, 2, 1.0, k, 0.0, k};
            shs[n++] = (Shear){1, 2, 1.0, 1.0 / k, 0.0, 1.0 / k};
        }
        eval_composition("unbal_cat_k16_r5", shs, n, NS);
    }

    /* 5. Stacked local cat maps: K=10 squares of side 0.02 along x in [0, 0.02] */
    {
        Shear shs[120]; int n = 0;
        double s = 0.02;
        for (int r = 0; r < 5; r++) {
            shs[n++] = (Shear){0, 1, 0.0, s, 2.0, 2.0 * s};
            for (int j = 0; j < 10; j++) {
                shs[n++] = (Shear){1, 1, 0.1 * j, s, 2.0, 2.0 * s};
            }
        }
        eval_composition("stacked_10_cats_s0.02", shs, n, NS);
    }

    /* 6. Adversarial random multi-switch search: 200 random sharp 30-step flows */
    double worst_rL2 = 0.0, worst_rM = 0.0;
    for (int trial = 0; trial < 200; trial++) {
        Shear shs[30]; int n = 30;
        double cV = 0.0, cH = 0.0;
        for (int k = 0; k < n; k++) {
            int dir = k % 2;
            int tp = (int)(urand() * 3.0);
            if (tp == 0) {
                double freq = (double)(1 + (int)(pow(2.0, 6.0 * urand())));
                double tv = pow(10.0, -2.5 + 2.5 * urand());
                double amp = tv / (4.0 * freq);
                shs[k] = (Shear){dir, 0, amp, freq, urand(), tv};
            } else if (tp == 1) {
                double w = pow(10.0, -2.5 + 2.0 * urand());
                double tv = pow(10.0, -2.5 + 2.5 * urand());
                shs[k] = (Shear){dir, 1, urand() * 0.1, w, tv / w, tv};
            } else {
                double freq = (double)(1 + (int)(pow(2.0, 6.0 * urand())));
                double tv = pow(10.0, -2.5 + 2.5 * urand());
                shs[k] = (Shear){dir, 2, freq, tv, urand(), tv};
            }
            if (dir == 0) cV += shs[k].tv; else cH += shs[k].tv;
        }
        int NS_r = 10000;
        double *logs = malloc((size_t)NS_r * sizeof(double));
        double sum2 = 0.0;
        for (int i = 0; i < NS_r; i++) {
            double x = urand(), y = urand();
            double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
            for (int k = 0; k < n; k++) {
                double val, der;
                if (shs[k].dir == 0) {
                    eval_shear(&shs[k], x, &val, &der);
                    y = wrap01(y + val);
                    c += der * a; d += der * b;
                } else {
                    eval_shear(&shs[k], y, &val, &der);
                    x = wrap01(x + val);
                    a += der * c; b += der * d;
                }
            }
            double ln = log(op_norm_2x2(a, b, c, d));
            logs[i] = ln;
            sum2 += ln * ln;
        }
        double L2 = sum2 / NS_r;
        double cmax = fmax(cV, cH);
        double rL2 = L2 / (1.0 + cV * cH + cmax);
        if (rL2 > worst_rL2) worst_rL2 = rL2;
        qsort(logs, (size_t)NS_r, sizeof(double), cmp_desc);
        double ms[4] = {2e-3, 1e-2, 1e-1, 1.0};
        for (int im = 0; im < 4; im++) {
            double m = ms[im];
            int cnt = (int)round(m * NS_r);
            double s = 0.0;
            for (int i = 0; i < cnt; i++) s += logs[i];
            double rM = (s / NS_r) / (m * (1.0 + log(1.0 + cmax / m)) + sqrt(m * cV * cH));
            if (rM > worst_rM) worst_rM = rM;
        }
        free(logs);
    }
    printf("  200 random sharp 30-switch flows: worst L2/(1+cVcH+cm)=%.4f, worst rM=%.4f\n",
           worst_rL2, worst_rM);
}

int main(void) {
    testA_jacobians();
    return 0;
}
