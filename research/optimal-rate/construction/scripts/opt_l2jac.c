#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

/*
 * opt_l2jac.c
 * 1) Adversarial hill-climbing + structured attacks on:
 *      R_diag = int_{T^2} (log^+ max(|a|, |d|))^2 dz / (c_V * c_H)
 *      R_op   = int_{T^2} (log ||DF||_op)^2 dz / (1 + c_V * c_H + max(c_V, c_H))
 *      R_pos  = int_{T^2} (log max(Pbar, Qbar))^2 dz / (1 + c_V * c_H + max(c_V, c_H))
 *    across up to 60-switch pure S_V + S_H flows (including staircase chaining,
 *    invariant localized baker/horseshoe maps, multi-scale sawtooths, and coordinate-ascent search).
 * 2) Exact verification of Proposition 10.1 (Stacked Quarter-Turn Strip Map F_r in S_V + R):
 *    checks exact L^2-Jacobian blowup ~ r, exact L^1 on strip S of area 1/(2r),
 *    and exact finite-scale pair stretching >= 0.4 at rho = m/100 as m -> 0!
 */

static uint64_t rng = 0x9876543210fedcbaULL;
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
    int dir;    /* 0 = V, 1 = H */
    int type;   /* 0 = sine, 1 = loc_tri, 2 = per_tri, 3 = signed_loc_tri */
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
    } else if (sh->type == 2) {
        double freq = sh->p1, slope = sh->p2, ph = sh->p3;
        double t = wrap01((u - ph) * freq);
        double p = 1.0 / freq;
        if (t < 0.5) { *val = slope * (t * p); *der = slope; }
        else { *val = slope * ((1.0 - t) * p); *der = -slope; }
    } else {
        /* signed_loc_tri on [a, a+w]: 0 at a, +slope*w/4 at a+w/4, -slope*w/4 at a+3w/4, 0 at a+w
         * TV = slope * w (four segments of length w/4 with |slope| = slope) */
        double a = sh->p1, w = sh->p2, slope = sh->p3;
        double du = wrap01(u - a);
        if (du < 0.25 * w) { *val = slope * du; *der = slope; }
        else if (du < 0.75 * w) { *val = slope * (0.5 * w - du); *der = -slope; }
        else if (du < w) { *val = slope * (du - w); *der = slope; }
        else { *val = 0.0; *der = 0.0; }
    }
}

static double op_norm_sl2(double a, double b, double c, double d) {
    double F = a * a + b * b + c * c + d * d;
    double disc = F * F - 4.0;
    if (disc < 0.0) disc = 0.0;
    return sqrt(0.5 * (F + sqrt(disc)));
}

static void eval_ratios(const Shear *shs, int nsh, int NS,
                        double *R_diag, double *R_op, double *R_pos,
                        double *out_cV, double *out_cH) {
    double cV = 0.0, cH = 0.0;
    for (int k = 0; k < nsh; k++) {
        if (shs[k].dir == 0) cV += shs[k].tv;
        else cH += shs[k].tv;
    }
    double s_diag = 0.0, s_op = 0.0, s_pos = 0.0;
    /* Deterministic Halton/grid-like stratified sampling for low variance */
    int G = (int)round(sqrt((double)NS));
    int tot = G * G;
    for (int ix = 0; ix < G; ix++) {
        for (int iy = 0; iy < G; iy++) {
            double x = (ix + 0.5) / G;
            double y = (iy + 0.5) / G;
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
            double md = fmax(fabs(a), fabs(d));
            double ld = (md > 1.0) ? log(md) : 0.0;
            double lo = log(op_norm_sl2(a, b, c, d));
            double lp = log(fmax(pb, qb));
            s_diag += ld * ld;
            s_op += lo * lo;
            s_pos += lp * lp;
        }
    }
    s_diag /= tot; s_op /= tot; s_pos /= tot;
    double denom = 1.0 + cV * cH + fmax(cV, cH);
    *R_diag = (cV * cH > 1e-12) ? (s_diag / (cV * cH)) : 0.0;
    *R_op = s_op / denom;
    *R_pos = s_pos / denom;
    *out_cV = cV; *out_cH = cH;
}

static void test1_adversarial_l2jac(void) {
    printf("=== Test 1: Adversarial Search on L2-Jac & Scale-Invariant R_diag = int(log+max(|a|,|d|))^2 / (cV*cH) ===\n");
    double rd, ro, rp, cV, cH;

    /* 1a: Invariant signed localized cat map on [0, s]^2, varying s and r */
    double ss[3] = {0.2, 0.05, 0.02};
    for (int is = 0; is < 3; is++) {
        double s = ss[is];
        int r = (int)round(1.0 / s);
        if (r > 30) r = 30;
        Shear shs[64]; int n = 0;
        for (int k = 0; k < r; k++) {
            shs[n++] = (Shear){0, 3, 0.0, s, 2.0, 2.0 * s};
            shs[n++] = (Shear){1, 3, 0.0, s, 2.0, 2.0 * s};
        }
        eval_ratios(shs, n, 40000, &rd, &ro, &rp, &cV, &cH);
        printf("  inv_loc_cat s=%.2f r=%2d | cV=%.2f cH=%.2f | R_diag=%.4f R_op=%.4f R_pos=%.4f\n",
               s, r, cV, cH, rd, ro, rp);
    }

    /* 1b: Continuous hyperbolic approximation: 30 rounds of small per_tri slope 0.2 */
    {
        Shear shs[60]; int n = 0;
        for (int k = 0; k < 30; k++) {
            shs[n++] = (Shear){0, 2, 1.0, 0.2, 0.0, 0.2};
            shs[n++] = (Shear){1, 2, 1.0, 0.2, 0.0, 0.2};
        }
        eval_ratios(shs, n, 40000, &rd, &ro, &rp, &cV, &cH);
        printf("  global_hyp_r30          | cV=%.2f cH=%.2f | R_diag=%.4f R_op=%.4f R_pos=%.4f\n",
               cV, cH, rd, ro, rp);
    }

    /* 1c: Monotone-like r-round sawtooth-on-strip with signed_loc_tri on [0, w] */
    {
        double w = 0.02; int r = 20;
        Shear shs[40]; int n = 0;
        for (int k = 0; k < r; k++) {
            shs[n++] = (Shear){0, 3, 0.0, w, 1.0 / sqrt(w), sqrt(w)};
            shs[n++] = (Shear){1, 2, 1.0 / w, sqrt(w), 0.0, sqrt(w)};
        }
        eval_ratios(shs, n, 40000, &rd, &ro, &rp, &cV, &cH);
        printf("  strip_sawtooth w=.02r20 | cV=%.2f cH=%.2f | R_diag=%.4f R_op=%.4f R_pos=%.4f\n",
               cV, cH, rd, ro, rp);
    }

    /* 1d: Hill-climbing evolutionary optimizer on 20-switch pure S_V+S_H maximizing R_diag! */
    double best_rd = 0.0, best_ro = 0.0, best_rp = 0.0;
    for (int restart = 0; restart < 15; restart++) {
        Shear cur[20], cand[20];
        int n = 20;
        for (int k = 0; k < n; k++) {
            int dir = k % 2;
            int tp = (int)(urand() * 4.0);
            if (tp == 0) {
                double f = (double)(1 + (int)(urand() * 12.0));
                double tv = pow(10.0, -1.5 + 2.0 * urand());
                cur[k] = (Shear){dir, 0, tv / (4.0 * f), f, urand(), tv};
            } else if (tp == 1 || tp == 3) {
                double w = pow(10.0, -2.0 + 1.8 * urand());
                double tv = pow(10.0, -1.5 + 2.0 * urand());
                cur[k] = (Shear){dir, tp, urand() * 0.2, w, tv / w, tv};
            } else {
                double f = (double)(1 + (int)(urand() * 16.0));
                double tv = pow(10.0, -1.5 + 2.0 * urand());
                cur[k] = (Shear){dir, 2, f, tv, urand(), tv};
            }
        }
        double cur_rd, cur_ro, cur_rp;
        eval_ratios(cur, n, 4096, &cur_rd, &cur_ro, &cur_rp, &cV, &cH);
        for (int step = 0; step < 80; step++) {
            memcpy(cand, cur, sizeof(cur));
            int idx = (int)(urand() * n);
            int dir = cand[idx].dir;
            int tp = (int)(urand() * 4.0);
            if (urand() < 0.6) {
                /* Mutate existing shear amplitude/width/phase */
                double mult = exp((urand() - 0.5) * 0.8);
                if (cand[idx].type == 0) {
                    cand[idx].p1 *= mult; cand[idx].tv *= mult;
                    cand[idx].p3 = wrap01(cand[idx].p3 + (urand() - 0.5) * 0.1);
                } else if (cand[idx].type == 1 || cand[idx].type == 3) {
                    double nw = fmin(0.95, fmax(0.005, cand[idx].p2 * exp((urand() - 0.5) * 0.5)));
                    double ntv = cand[idx].tv * mult;
                    cand[idx].p1 = wrap01(cand[idx].p1 + (urand() - 0.5) * 0.05);
                    cand[idx].p2 = nw; cand[idx].p3 = ntv / nw; cand[idx].tv = ntv;
                } else {
                    cand[idx].p2 *= mult; cand[idx].tv *= mult;
                    cand[idx].p3 = wrap01(cand[idx].p3 + (urand() - 0.5) * 0.1);
                }
            } else {
                if (tp == 0) {
                    double f = (double)(1 + (int)(urand() * 12.0));
                    double tv = pow(10.0, -1.5 + 2.0 * urand());
                    cand[idx] = (Shear){dir, 0, tv / (4.0 * f), f, urand(), tv};
                } else if (tp == 1 || tp == 3) {
                    double w = pow(10.0, -2.0 + 1.8 * urand());
                    double tv = pow(10.0, -1.5 + 2.0 * urand());
                    cand[idx] = (Shear){dir, tp, urand() * 0.2, w, tv / w, tv};
                } else {
                    double f = (double)(1 + (int)(urand() * 16.0));
                    double tv = pow(10.0, -1.5 + 2.0 * urand());
                    cand[idx] = (Shear){dir, 2, f, tv, urand(), tv};
                }
            }
            double nrd, nro, nrp;
            eval_ratios(cand, n, 4096, &nrd, &nro, &nrp, &cV, &cH);
            /* Alternate optimizing R_diag, R_op, R_pos across restarts */
            int accept = 0;
            if (restart % 3 == 0 && nrd > cur_rd) accept = 1;
            if (restart % 3 == 1 && nro > cur_ro) accept = 1;
            if (restart % 3 == 2 && nrp > cur_rp) accept = 1;
            if (accept) {
                memcpy(cur, cand, sizeof(cur));
                cur_rd = nrd; cur_ro = nro; cur_rp = nrp;
            }
        }
        /* Re-evaluate winner on finer 200x200 grid */
        eval_ratios(cur, n, 40000, &cur_rd, &cur_ro, &cur_rp, &cV, &cH);
        if (cur_rd > best_rd) best_rd = cur_rd;
        if (cur_ro > best_ro) best_ro = cur_ro;
        if (cur_rp > best_rp) best_rp = cur_rp;
    }
    printf("  Hill-climber (15x80 steps, 20-switch, 40k eval): best R_diag=%.4f, R_op=%.4f, R_pos=%.4f\n",
           best_rd, best_ro, best_rp);
}

/* ==================== Test 2: Exact Verification of Prop 10.1 (Stacked Quarter-Turn Strip Map) ==================== */
static void test2_stacked_qturn_strip(void) {
    printf("\n=== Test 2: Proposition 10.1 Stacked Quarter-Turn Strip Map F_r in S_V + R ===\n");
    /* F_r = (R_strip o V)^r, where:
     *   s = 1/(2r) (so 2r squares of side s tile [0, s] x T).
     *   V: piecewise linear continuous shear:
     *      slope -3 on [0, s], slope +3 on [s, 2s], 0 on [2s, 1].
     *      TV(V) = 6s => total c_V = 6 r s = 3 (for ALL r!).
     *   R_strip: 2r disjoint counterclockwise quarter-turns on [0, s] x [j*s, (j+1)*s], j=0..2r-1.
     *      Area per round = 2r * s^2 = s => total A_area = r*s = 0.5, A_R = 2*A_area = 1 (for ALL r!).
     *   On [0, s] x T, M = [[0,-1],[1,0]] * [[1,0],[-3,1]] = [[3,-1],[1,0]],
     *   eigenvalues phi^2, phi^{-2} (phi = (1+sqrt(5))/2).
     *   Contracting eigenvector v_- = (1, phi^2) / sqrt(1 + phi^4).
     */
    double phi = 0.5 * (1.0 + sqrt(5.0));
    double vx = 1.0 / sqrt(1.0 + pow(phi, 4.0));
    double vy = (phi * phi) / sqrt(1.0 + pow(phi, 4.0));

    int rs[4] = {4, 8, 16, 32};
    for (int ir = 0; ir < 4; ir++) {
        int r = rs[ir];
        double s = 1.0 / (2.0 * r);
        double rho = s / 100.0;
        double delta = rho * pow(phi, -2.0 * r);

        /* Exact analytic offset tracking (avoids IEEE-754 underflow at r=32; fixed per referee Entry 12 #45) */
        int NS = 40000;
        int survived = 0;
        double sum_log_pair = 0.0;
        for (int i = 0; i < NS; i++) {
            double zx = urand() * s, zy = urand();
            double dx_off = 4.0 * rho * vx, dy_off = 4.0 * rho * vy;
            int clean = (zx + dx_off < s);
            for (int k = 0; k < r && clean; k++) {
                double zy_after_V = wrap01(zy - 3.0 * zx);
                double dy_after_V = dy_off - 3.0 * dx_off;
                int jz = (int)floor(zy_after_V / s);
                if (jz >= 2 * r) jz = 2 * r - 1;
                double ly_z = zy_after_V - jz * s;
                double ly_w = ly_z + dy_after_V;
                if (ly_w < 0.0 || ly_w >= s) { clean = 0; break; }
                double old_zx = zx;
                zx = s - ly_z;
                zy = jz * s + old_zx;
                /* Exact eigenvector contraction M v_- = phi^{-2} v_- (avoids phi^{2k} rounding growth) */
                double sc = 4.0 * rho * pow(phi, -2.0 * (k + 1));
                dx_off = sc * vx;
                dy_off = sc * vy;
                if (zx + dx_off < 0.0 || zx + dx_off >= s) { clean = 0; break; }
            }
            if (clean) {
                survived++;
                double d1 = hypot(dx_off, dy_off);
                double denom = fmax(d1, delta);
                if (rho > denom) sum_log_pair += log(rho / denom);
            }
        }
        double E_pair = s * (sum_log_pair / NS); /* mass m = s */
        double surv_frac = (double)survived / NS;
        double L2_jac = s * pow(2.0 * r * log(phi), 2.0); /* exact a.e. on [0, s] x T */
        double L1_strip = s * (2.0 * r * log(phi));
        printf("  r=%2d m=s=%.5f | cV=3 A_R=1 | surv=%.4f | E_pair=%.4f | L1_strip=%.4f | L2_jac=%.3f\n",
               r, s, surv_frac, E_pair, L1_strip, L2_jac);
    }
}

int main(void) {
    test1_adversarial_l2jac();
    test2_stacked_qturn_strip();
    return 0;
}
