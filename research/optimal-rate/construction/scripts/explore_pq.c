#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/*
 * explore_pq.c
 * Numerical test of:
 *  1) Does sup_x int_T (Pbar(x,y)/Qbar(x,y)) dy <= C (1 + c_H) hold for arbitrary pure S_V+S_H?
 *  2) Does int_{T^2} (log(Pbar+Qbar))^2 dz <= C (1 + c_V*c_H + c_max) hold?
 *  3) What about exact matrix rows P=sqrt(a^2+b^2), Q=sqrt(c^2+d^2) vs positive upper solution Pbar, Qbar?
 *  4) Check adversarial flows: tilt-and-shear, sawtooth-on-strip, localized cat, random sharp 30-switch,
 *     and half-turn + shear flows!
 */

static uint64_t rng = 0x13579bdf2468ace0ULL;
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

typedef struct {
    int dir;    /* 0 = V (func of x), 1 = H (func of y) */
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
        if (du < 0.5 * w) { *val = slope * du; *der = slope; }
        else if (du < w) { *val = slope * (w - du); *der = -slope; }
        else { *val = 0.0; *der = 0.0; }
    } else {
        double freq = sh->p1, slope = sh->p2, ph = sh->p3;
        double t = wrap01((u - ph) * freq);
        double p = 1.0 / freq;
        if (t < 0.5) { *val = slope * (t * p); *der = slope; }
        else { *val = slope * ((1.0 - t) * p); *der = -slope; }
    }
}

/* Forward map F(x0,y0) -> (x,y), exact J=(a,b,c,d), positive (Pbar, Qbar) */
static void eval_flow_forward(const Shear *shs, int nsh, double x0, double y0,
                              double *xf, double *yf,
                              double *P, double *Q, double *Pbar, double *Qbar) {
    double x = x0, y = y0;
    double a = 1.0, b = 0.0, c = 0.0, d = 1.0;
    double pb = 1.0, qb = 1.0;
    for (int k = 0; k < nsh; k++) {
        double val, der;
        if (shs[k].dir == 0) {
            eval_shear(&shs[k], x, &val, &der);
            y = wrap01(y + val);
            c += der * a; d += der * b;
            qb += fabs(der) * pb;
        } else {
            eval_shear(&shs[k], y, &val, &der);
            x = wrap01(x + val);
            a += der * c; b += der * d;
            pb += fabs(der) * qb;
        }
    }
    *xf = x; *yf = y;
    *P = hypot(a, b); *Q = hypot(c, d);
    *Pbar = pb; *Qbar = qb;
}

/* Evaluate at FINAL Eulerian coords (xf, yf) by running inverse flow to (x0, y0) then forward */
static void eval_at_final(const Shear *shs, int nsh, double xf, double yf,
                          double *P, double *Q, double *Pbar, double *Qbar) {
    double x = xf, y = yf;
    for (int k = nsh - 1; k >= 0; k--) {
        double val, der;
        if (shs[k].dir == 0) {
            eval_shear(&shs[k], x, &val, &der);
            y = wrap01(y - val);
        } else {
            eval_shear(&shs[k], y, &val, &der);
            x = wrap01(x - val);
        }
    }
    double dummy_x, dummy_y;
    eval_flow_forward(shs, nsh, x, y, &dummy_x, &dummy_y, P, Q, Pbar, Qbar);
}

static void test_flow(const char *name, const Shear *shs, int nsh, int NX, int NY) {
    double cV = 0.0, cH = 0.0;
    for (int k = 0; k < nsh; k++) {
        if (shs[k].dir == 0) cV += shs[k].tv;
        else cH += shs[k].tv;
    }
    double max_sl_PbarQbar = 0.0, max_sl_PQ = 0.0;
    double max_sl_QbarPbar = 0.0, max_sl_QP = 0.0;
    double max_sl_I_V = 0.0; /* int_T (Pbar/Qbar)*log(Qbar) dy */
    double L2_bar = 0.0, L2_ex = 0.0;

    /* Check vertical slices (fixed xf) */
    for (int ix = 0; ix < NX; ix++) {
        double xf = (ix + 0.5) / NX;
        double s_pbqb = 0.0, s_pq = 0.0, s_iv = 0.0;
        for (int iy = 0; iy < NY; iy++) {
            double yf = (iy + 0.5) / NY;
            double P, Q, pb, qb;
            eval_at_final(shs, nsh, xf, yf, &P, &Q, &pb, &qb);
            s_pbqb += pb / qb;
            s_pq += P / Q;
            s_iv += (pb / qb) * log(qb);
            double lbar = log(fmax(pb, qb));
            double lex = log(fmax(P, Q));
            L2_bar += lbar * lbar;
            L2_ex += lex * lex;
        }
        s_pbqb /= NY; s_pq /= NY; s_iv /= NY;
        if (s_pbqb > max_sl_PbarQbar) max_sl_PbarQbar = s_pbqb;
        if (s_pq > max_sl_PQ) max_sl_PQ = s_pq;
        if (s_iv > max_sl_I_V) max_sl_I_V = s_iv;
    }
    L2_bar /= (NX * NY);
    L2_ex /= (NX * NY);

    /* Check horizontal slices (fixed yf) */
    for (int iy = 0; iy < NX; iy++) {
        double yf = (iy + 0.5) / NX;
        double s_qbpb = 0.0, s_qp = 0.0;
        for (int ix = 0; ix < NY; ix++) {
            double xf = (ix + 0.5) / NY;
            double P, Q, pb, qb;
            eval_at_final(shs, nsh, xf, yf, &P, &Q, &pb, &qb);
            s_qbpb += qb / pb;
            s_qp += Q / P;
        }
        s_qbpb /= NY; s_qp /= NY;
        if (s_qbpb > max_sl_QbarPbar) max_sl_QbarPbar = s_qbpb;
        if (s_qp > max_sl_QP) max_sl_QP = s_qp;
    }

    double denom = 1.0 + cV * cH + fmax(cV, cH);
    printf("  %-24s | cV=%4.1f cH=%4.1f | sup(Pb/Qb)/(1+cH)=%6.3f sup(P/Q)/(1+cH)=%6.3f | sup(Qb/Pb)/(1+cV)=%6.3f | supIV/(1+cH)=%6.3f | L2b/d=%5.3f L2e/d=%5.3f\n",
           name, cV, cH,
           max_sl_PbarQbar / (1.0 + cH), max_sl_PQ / (1.0 + cH),
           max_sl_QbarPbar / (1.0 + cV),
           max_sl_I_V / (1.0 + cH),
           L2_bar / denom, L2_ex / denom);
}

int main(void) {
    printf("=== Exploring (P, Q) Slice Bounds & Positive Upper Solution (Pbar, Qbar) ===\n");

    /* 1. Tilt-and-gather test: H1 (slope 1/w on [0,w]), V1 (slope s), H2 (slope 1/s) */
    for (int it = 0; it < 3; it++) {
        double w = 0.005;
        double s = (it == 0) ? 1.0 : ((it == 1) ? 0.1 : 0.01);
        Shear shs[3];
        shs[0] = (Shear){1, 1, 0.0, w, 1.0 / w, 1.0};
        shs[1] = (Shear){0, 2, 1.0, s, 0.0, s};
        shs[2] = (Shear){1, 2, 1.0, 1.0, 0.0, 1.0};
        char buf[64];
        snprintf(buf, sizeof(buf), "tilt_w0.005_s=%.2f", s);
        test_flow(buf, shs, 3, 64, 512);
    }

    /* 2. Multi-fold attempt: try to fold a strip of large P/Q multiple times onto one vertical line!
     * H1 (slope 1/w on [0, w]), V1 (per_tri freq=M, slope=1 => M folds!), H2 (per_tri freq=1, slope=1) */
    for (int M = 4; M <= 64; M *= 4) {
        double w = 0.002;
        Shear shs[3];
        shs[0] = (Shear){1, 1, 0.0, w, 1.0 / w, 1.0};
        shs[1] = (Shear){0, 2, (double)M, 1.0, 0.0, 1.0};
        shs[2] = (Shear){1, 2, 1.0, 1.0, 0.0, 1.0};
        char buf[64];
        snprintf(buf, sizeof(buf), "multifold_M=%d_w0.002", M);
        test_flow(buf, shs, 3, 64, 512);
    }

    /* 3. H_big o R_{pi/2} o V_big (where int A*B failed!) */
    {
        double w = 0.005;
        Shear shs[5];
        shs[0] = (Shear){0, 1, 0.0, w, 1.0 / w, 1.0};   /* V_big on [0, w] */
        shs[1] = (Shear){0, 2, 1.0, 1.0, 0.0, 1.0};     /* part of R */
        shs[2] = (Shear){1, 2, 1.0, -1.0, 0.0, 1.0};
        shs[3] = (Shear){0, 2, 1.0, 1.0, 0.0, 1.0};
        shs[4] = (Shear){1, 1, 0.0, w, 1.0 / w, 1.0};   /* H_big on [0, w] */
        test_flow("Hbig_R_Vbig_w0.005", shs, 5, 64, 512);
    }

    /* 4. r-round sawtooth-on-strip: w = 0.01, r = 10, V slope 10, H slope 0.1 freq 100 */
    {
        double w = 0.01; int r = 10;
        Shear shs[20]; int n = 0;
        for (int k = 0; k < r; k++) {
            shs[n++] = (Shear){0, 1, 0.0, w, 10.0, 10.0 * w};
            shs[n++] = (Shear){1, 2, 1.0 / w, 0.1, 0.0, 0.1};
        }
        test_flow("r_sawtooth_w0.01_r10", shs, n, 64, 512);
    }

    /* 5. Localized cat map on [0, 0.05]^2, r = 10 */
    {
        double s = 0.05; int r = 10;
        Shear shs[20]; int n = 0;
        for (int k = 0; k < r; k++) {
            shs[n++] = (Shear){0, 1, 0.0, s, 2.0, 2.0 * s};
            shs[n++] = (Shear){1, 1, 0.0, s, 2.0, 2.0 * s};
        }
        test_flow("loc_cat_s0.05_r10", shs, n, 64, 512);
    }

    /* 6. Unbalanced cat k=16, r=5 */
    {
        double k = 16.0;
        Shear shs[10]; int n = 0;
        for (int r = 0; r < 5; r++) {
            shs[n++] = (Shear){0, 2, 1.0, k, 0.0, k};
            shs[n++] = (Shear){1, 2, 1.0, 1.0 / k, 0.0, 1.0 / k};
        }
        test_flow("unbal_cat_k16_r5", shs, n, 64, 256);
    }

    /* 7. 50 random sharp 16-switch flows: check worst slice ratios & L2_bar */
    double w_pbqb = 0.0, w_pq = 0.0, w_iv = 0.0, w_l2b = 0.0, w_l2e = 0.0;
    for (int trial = 0; trial < 50; trial++) {
        Shear shs[16]; int n = 16;
        double cV = 0.0, cH = 0.0;
        for (int k = 0; k < n; k++) {
            int dir = k % 2;
            int tp = (int)(urand() * 3.0);
            if (tp == 0) {
                double freq = (double)(1 + (int)(pow(2.0, 5.0 * urand())));
                double tv = pow(10.0, -2.0 + 2.0 * urand());
                shs[k] = (Shear){dir, 0, tv / (4.0 * freq), freq, urand(), tv};
            } else if (tp == 1) {
                double w = pow(10.0, -2.5 + 2.0 * urand());
                double tv = pow(10.0, -2.0 + 2.0 * urand());
                shs[k] = (Shear){dir, 1, urand() * 0.1, w, tv / w, tv};
            } else {
                double freq = (double)(1 + (int)(pow(2.0, 5.0 * urand())));
                double tv = pow(10.0, -2.0 + 2.0 * urand());
                shs[k] = (Shear){dir, 2, freq, tv, urand(), tv};
            }
            if (dir == 0) cV += shs[k].tv; else cH += shs[k].tv;
        }
        int NX = 32, NY = 256;
        double l2b = 0.0, l2e = 0.0;
        for (int ix = 0; ix < NX; ix++) {
            double xf = (ix + 0.5) / NX;
            double s_pbqb = 0.0, s_pq = 0.0, s_iv = 0.0;
            for (int iy = 0; iy < NY; iy++) {
                double yf = (iy + 0.5) / NY;
                double P, Q, pb, qb;
                eval_at_final(shs, n, xf, yf, &P, &Q, &pb, &qb);
                s_pbqb += pb / qb; s_pq += P / Q; s_iv += (pb / qb) * log(qb);
                double lb = log(fmax(pb, qb)), le = log(fmax(P, Q));
                l2b += lb * lb; l2e += le * le;
            }
            s_pbqb /= NY; s_pq /= NY; s_iv /= NY;
            if (s_pbqb / (1.0 + cH) > w_pbqb) w_pbqb = s_pbqb / (1.0 + cH);
            if (s_pq / (1.0 + cH) > w_pq) w_pq = s_pq / (1.0 + cH);
            if (s_iv / (1.0 + cH) > w_iv) w_iv = s_iv / (1.0 + cH);
        }
        l2b /= (NX * NY); l2e /= (NX * NY);
        double denom = 1.0 + cV * cH + fmax(cV, cH);
        if (l2b / denom > w_l2b) w_l2b = l2b / denom;
        if (l2e / denom > w_l2e) w_l2e = l2e / denom;
    }
    printf("  50 random sharp 16-sw: worst sup(Pb/Qb)/(1+cH)=%.3f, sup(P/Q)/(1+cH)=%.3f, supIV/(1+cH)=%.3f, L2b/d=%.3f, L2e/d=%.3f\n",
           w_pbqb, w_pq, w_iv, w_l2b, w_l2e);
    return 0;
}
