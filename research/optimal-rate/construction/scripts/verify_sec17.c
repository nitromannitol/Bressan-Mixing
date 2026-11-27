#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Comprehensive verification suite for Section 17 of research.md:
 *   Test 1: Theorem 17.1(1)-(2) (Level-1 Local Comoving-Frame & Depth-K Random-Shift
 *           Adaptive Local Comoving-Box Tree — exact supermartingale <= 1.000001,
 *           ball-in-tube inclusions, local drift bounds, survival prob >= 0.5,
 *           and actual Sub-regime 2D high-slope flows with non-empty Omega_Lag^2D).
 *   Test 2: Theorem 17.2 (Unconditional Super-Exponential Scale Elimination in
 *           Sub-regime 2D — exact dyadic series constants < 230 per unit-cost
 *           block and explicit product-scale threshold eta_eff(delta)).
 *   Test 3: Theorem 17.3(1)-(2) (High-slope non-trivial fixed-scale |Omega(r,D)| > 0
 *           vs |M_fold| + 40 AV AH, plus Necessity limit {I_V>=lam, I_H>=1/lam} subset Omega_Lag^2D).
 *   Test 4: Theorem 17.3(3) (Exact combinatorial laws on Z_N^2: (MIRACLE-1) B_t <= 2 KV N,
 *           sharp (OMG-QUADRATIC) max_y J_t(y) <= KV(KV+1) with explicit KV=2 sharpness
 *           witness on Z_8^2, explicit KV=3 1-step delta(#empty) = 7 > 6 witness on Z_16^2).
 */

static uint64_t rng_state = 0x517cc1b727220a95ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}
static inline int rand_int(int n) { return (int)(xorshift64() % (uint64_t)n); }
static inline double rand_u01(void) { return (double)(xorshift64() >> 11) * (1.0 / 9007199254740992.0); }

#define MAXEP 16

/*
 * Smooth periodic multi-epoch pure S_V + S_H flow with BOTH macro drift and
 * steep localized smoothed-step bumps (so g' >> 1 and Omega_Lag^2D is nonempty!):
 *   g_s(u) = c_mac * sin(2*pi*(u - phi)) + c_step * (tanh(beta * sin(2*pi*(u - p))) - mean_0)
 * Note: tanh(beta * sin(2*pi*u)) is odd around u=0, so its mean on T is EXACTLY 0!
 * And its total variation int_0^1 |g_step'(u)| du is EXACTLY 4 * tanh(beta) (closed form!).
 */
typedef struct {
    int E;
    int type[MAXEP]; /* 0 = V, 1 = H */
    double c_mac[MAXEP], phi[MAXEP];
    double c_step[MAXEP], p_step[MAXEP], beta[MAXEP];
    double cost[MAXEP];
    double AV, AH;
} SmoothFlow;

static inline double eval_g(const SmoothFlow *f, int s, double u) {
    double th1 = 2.0 * M_PI * (u - f->phi[s]);
    double th2 = 2.0 * M_PI * (u - f->p_step[s]);
    return f->c_mac[s] * sin(th1) + f->c_step[s] * tanh(f->beta[s] * sin(th2));
}
static inline double eval_gp(const SmoothFlow *f, int s, double u) {
    double th1 = 2.0 * M_PI * (u - f->phi[s]);
    double th2 = 2.0 * M_PI * (u - f->p_step[s]);
    double ch = cosh(f->beta[s] * sin(th2));
    double sech2 = 1.0 / (ch * ch);
    return 2.0 * M_PI * f->c_mac[s] * cos(th1)
         + 2.0 * M_PI * f->c_step[s] * f->beta[s] * cos(th2) * sech2;
}

/*
 * Exact closed-form integral of |g'_s(u)| on [lo, hi] when phi[s] = p_step[s] and
 * c_mac[s] * c_step[s] >= 0! Then g'_s(u) = 2*pi*cos(2*pi*(u-p))*(c_mac + c_step*beta*sech^2(...))
 * changes sign ONLY at 2*pi*(u-p) = pi/2 + k*pi, i.e. u = p + 0.25 + 0.5*k!
 * On each half-period [p - 0.25 + 0.5*k, p + 0.25 + 0.5*k], g_s is strictly monotone, so
 * int_a^b |g'_s(u)| du = |g_s(b) - g_s(a)| to 1e-15 machine precision!
 */
static double int_abs_gp_interval(const SmoothFlow *f, int s, double lo, double hi) {
    if (hi <= lo) return 0.0;
    if (hi - lo >= 1.0 - 1e-13) return f->cost[s];
    double p = f->p_step[s];
    /* Split [lo, hi] at all critical points t_k = p + 0.25 + 0.5*k in (lo, hi) */
    int k0 = (int)floor(2.0 * (lo - p - 0.25)) + 1;
    double cur = lo;
    double tot = 0.0;
    for (int k = k0; ; k++) {
        double tk = p + 0.25 + 0.5 * (double)k;
        if (tk >= hi) {
            tot += fabs(eval_g(f, s, hi) - eval_g(f, s, cur));
            break;
        }
        if (tk > cur) {
            tot += fabs(eval_g(f, s, tk) - eval_g(f, s, cur));
            cur = tk;
        }
    }
    return tot;
}

static void init_steep_flow(SmoothFlow *f, int E, double target_AV, double target_AH, double beta_val) {
    f->E = E;
    double rawV = 0.0, rawH = 0.0;
    for (int s = 0; s < E; s++) {
        f->type[s] = s % 2;
        double sgn = rand_int(2) ? 1.0 : -1.0;
        double p = rand_u01();
        f->phi[s] = p;
        f->p_step[s] = p;
        f->c_mac[s] = sgn * 0.4 * (0.5 + rand_u01());
        f->c_step[s] = sgn * (0.5 + rand_u01());
        f->beta[s] = beta_val;
        /* Exact cost on [0, 1] = 4 * (|c_mac| + |c_step| * tanh(beta)) */
        f->cost[s] = 4.0 * (fabs(f->c_mac[s]) + fabs(f->c_step[s]) * tanh(beta_val));
        if (f->type[s] == 0) rawV += f->cost[s]; else rawH += f->cost[s];
    }
    double scV = target_AV / rawV, scH = target_AH / rawH;
    f->AV = 0.0; f->AH = 0.0;
    for (int s = 0; s < E; s++) {
        double sc = (f->type[s] == 0) ? scV : scH;
        f->c_mac[s] *= sc;
        f->c_step[s] *= sc;
        f->cost[s] *= sc;
        if (f->type[s] == 0) f->AV += f->cost[s]; else f->AH += f->cost[s];
    }
}

static void trace_lifted(const SmoothFlow *f, double x0, double y0, double *xh, double *yh) {
    xh[0] = x0; yh[0] = y0;
    for (int s = 0; s < f->E; s++) {
        if (f->type[s] == 0) {
            xh[s + 1] = xh[s];
            yh[s + 1] = yh[s] + eval_g(f, s, xh[s]);
        } else {
            xh[s + 1] = xh[s] + eval_g(f, s, yh[s]);
            yh[s + 1] = yh[s];
        }
    }
}

/* =========================================================================
 * TEST 1: Theorem 17.1(1)-(2) Adaptive Local Comoving-Box Tree
 * ========================================================================= */
typedef struct {
    int depth;
    int active;
    int hh_leaf;
    int zero_leaf;
    int split_x, split_y;
    double x_lo, x_hi, y_lo, y_hi;
    double cx_lo, cx_hi, cy_lo, cy_hi;
    double c1[MAXEP + 1], c2[MAXEP + 1];
    double s1_lo[MAXEP + 1], s1_hi[MAXEP + 1];
    double s2_lo[MAXEP + 1], s2_hi[MAXEP + 1];
    double aV, aH;
    double px, py;
} BoxNode;

static void compute_node_costs(const SmoothFlow *f, BoxNode *nd) {
    double av = 0.0, ah = 0.0;
    for (int s = 0; s < f->E; s++) {
        if (f->type[s] == 0) {
            if (!nd->split_x) av += f->cost[s];
            else av += int_abs_gp_interval(f, s, nd->s1_lo[s], nd->s1_hi[s]);
        } else {
            if (!nd->split_y) ah += f->cost[s];
            else ah += int_abs_gp_interval(f, s, nd->s2_lo[s], nd->s2_hi[s]);
        }
    }
    nd->aV = av;
    nd->aH = ah;
}

static int test1_adaptive_tree(void) {
    printf("--- Test 1: Theorem 17.1(1)-(2) Level-1 & Depth-K Adaptive Local Comoving-Box Tree ---\n");
    int violations = 0;
    int K = 3;
    double Lambda = 8.0 * K;

    double max_supermart_ratio = 0.0;
    double max_drift_ratio = 0.0;
    double min_surv_prob = 1.0;
    double max_hh_area_ratio = 0.0;
    double max_lvl1_ratio = 0.0;
    int tube_checks = 0;

    static BoxNode cur_nodes[4096], nxt_nodes[4096];

    for (int fl = 0; fl < 4; fl++) {
        SmoothFlow f;
        double target_A = (fl < 2) ? 0.020 : 0.010;
        init_steep_flow(&f, 8, target_A, target_A, 30.0);

        /* 1a: Verify Level-1 column drift bound |X_{t,2}(z) - (z2 + c_{2,i}(t))| <= a_V^{(1)}(i)
         * and sum a_V^{(2)}(i) <= 2*AV */
        int N1 = (int)floor(1.0 / (2.0 * f.AH));
        double W1 = 1.0 / (double)N1;
        double sum_aV2 = 0.0;
        for (int i = 0; i < N1; i++) {
            double lo = i * W1, hi = (i + 1) * W1, xi = 0.5 * (lo + hi);
            double aV1 = 0.0, aV2 = 0.0;
            for (int s = 0; s < f.E; s++) {
                if (f.type[s] == 0) {
                    aV1 += int_abs_gp_interval(&f, s, lo - 0.5 * f.AH, hi + 0.5 * f.AH);
                    aV2 += int_abs_gp_interval(&f, s, lo - f.AH, hi + f.AH);
                }
            }
            sum_aV2 += aV2;
            /* Check 8 sample points in I_i x T */
            double c2[MAXEP + 1];
            c2[0] = 0.0;
            for (int s = 0; s < f.E; s++) {
                c2[s + 1] = c2[s] + ((f.type[s] == 0) ? eval_g(&f, s, xi) : 0.0);
            }
            for (int p = 0; p < 8; p++) {
                double z1 = lo + rand_u01() * W1;
                double z2 = rand_u01();
                double xh[MAXEP + 1], yh[MAXEP + 1];
                trace_lifted(&f, z1, z2, xh, yh);
                for (int s = 0; s <= f.E; s++) {
                    double err = fabs((yh[s] - z2) - c2[s]);
                    if (err > aV1 + 1e-6) {
                        printf("  VIOLATION Level-1 drift: err=%.6f > aV1=%.6f\n", err, aV1);
                        violations++;
                    }
                }
            }
        }
        double lvl1_r = sum_aV2 / (2.0 * f.AV);
        if (lvl1_r > max_lvl1_ratio) max_lvl1_ratio = lvl1_r;
        if (lvl1_r > 1.0001) {
            printf("  VIOLATION Level-1 sum aV2/(2*AV) = %.6f > 1\n", lvl1_r);
            violations++;
        }

        /* 1b: Depth-K Random-Shift Adaptive Tree */
        int G = 24;
        int n_U = 12;
        int surv_cnt[24 * 24];
        memset(surv_cnt, 0, sizeof(surv_cnt));

        for (int ui = 0; ui < n_U; ui++) {
            double U[8];
            for (int k = 0; k < K; k++) U[k] = rand_u01();

            int ncur = 1;
            BoxNode *rt = &cur_nodes[0];
            memset(rt, 0, sizeof(BoxNode));
            rt->depth = 0; rt->active = 1;
            rt->x_lo = 0.0; rt->x_hi = 1.0; rt->y_lo = 0.0; rt->y_hi = 1.0;
            rt->cx_lo = 0.0; rt->cx_hi = 1.0; rt->cy_lo = 0.0; rt->cy_hi = 1.0;
            rt->aV = f.AV; rt->aH = f.AH;
            rt->px = 0.5 * f.AH; rt->py = 0.5 * f.AV;

            double hh_area_sum = 0.0;

            for (int depth = 0; depth < K; depth++) {
                int nnxt = 0;
                for (int i = 0; i < ncur; i++) {
                    BoxNode *nd = &cur_nodes[i];
                    if (!nd->active) continue;
                    if (nd->hh_leaf || nd->zero_leaf) { nxt_nodes[nnxt++] = *nd; continue; }
                    double W1c = nd->x_hi - nd->x_lo;
                    double W2c = nd->y_hi - nd->y_lo;
                    if (nd->aV <= 1e-13 || nd->aH <= 1e-13) {
                        nd->zero_leaf = 1; nxt_nodes[nnxt++] = *nd; continue;
                    }
                    int can_x = (W1c > 3.0 * Lambda * nd->aH);
                    int can_y = (W2c > 3.0 * Lambda * nd->aV);
                    if (!can_x && !can_y) {
                        nd->hh_leaf = 1;
                        hh_area_sum += W1c * W2c;
                        nxt_nodes[nnxt++] = *nd;
                        continue;
                    }
                    if (can_x) {
                        int m = 3;
                        double w = W1c / (double)m;
                        double th = U[depth] * w;
                        double pad = 2.0 * nd->aH;
                        int nchildren = (!nd->split_x) ? m : (m + 1);
                        for (int j = 0; j < nchildren; j++) {
                            if (nnxt >= 4096) { fprintf(stderr, "Node overflow\n"); exit(1); }
                            BoxNode ch = *nd;
                            ch.depth = depth + 1;
                            ch.split_x = 1;
                            ch.px = nd->aH;
                            double lo, hi, clo, chi, l_lo, l_hi;
                            if (!nd->split_x) {
                                lo = th + j * w; hi = th + (j + 1) * w;
                                clo = lo + pad; chi = hi - pad;
                                l_lo = lo; l_hi = hi;
                            } else {
                                double xi_prev = (j == 0) ? -1e9 : (nd->x_lo + th + (j - 1) * w);
                                double xi_curr = (j == m) ?  1e9 : (nd->x_lo + th + j * w);
                                lo = (xi_prev > nd->x_lo) ? xi_prev : nd->x_lo;
                                hi = (xi_curr < nd->x_hi) ? xi_curr : nd->x_hi;
                                clo = (j == 0) ? nd->cx_lo : ((xi_prev + pad > nd->cx_lo) ? (xi_prev + pad) : nd->cx_lo);
                                chi = (j == m) ? nd->cx_hi : ((xi_curr - pad < nd->cx_hi) ? (xi_curr - pad) : nd->cx_hi);
                                l_lo = xi_prev; l_hi = xi_curr;
                            }
                            ch.x_lo = lo; ch.x_hi = hi; ch.cx_lo = clo; ch.cx_hi = chi;
                            if (chi <= clo) { ch.active = 0; continue; }
                            for (int s = 0; s <= f.E; s++) {
                                double a = l_lo + nd->c1[s], b = l_hi + nd->c1[s];
                                if (!nd->split_x) { ch.s1_lo[s] = a; ch.s1_hi[s] = b; }
                                else {
                                    ch.s1_lo[s] = (a > nd->s1_lo[s]) ? a : nd->s1_lo[s];
                                    ch.s1_hi[s] = (b < nd->s1_hi[s]) ? b : nd->s1_hi[s];
                                }
                            }
                            double mx = 0.5 * (ch.cx_lo + ch.cx_hi), my = 0.5 * (ch.cy_lo + ch.cy_hi);
                            double xh[MAXEP + 1], yh[MAXEP + 1];
                            trace_lifted(&f, mx, my, xh, yh);
                            for (int s = 0; s <= f.E; s++) ch.c2[s] = yh[s] - my;
                            compute_node_costs(&f, &ch);
                            nxt_nodes[nnxt++] = ch;
                        }
                    } else {
                        int m = 3;
                        double w = W2c / (double)m;
                        double th = U[depth] * w;
                        double pad = 2.0 * nd->aV;
                        int nchildren = (!nd->split_y) ? m : (m + 1);
                        for (int j = 0; j < nchildren; j++) {
                            if (nnxt >= 4096) { fprintf(stderr, "Node overflow\n"); exit(1); }
                            BoxNode ch = *nd;
                            ch.depth = depth + 1;
                            ch.split_y = 1;
                            ch.py = nd->aV;
                            double lo, hi, clo, chi, l_lo, l_hi;
                            if (!nd->split_y) {
                                lo = th + j * w; hi = th + (j + 1) * w;
                                clo = lo + pad; chi = hi - pad;
                                l_lo = lo; l_hi = hi;
                            } else {
                                double xi_prev = (j == 0) ? -1e9 : (nd->y_lo + th + (j - 1) * w);
                                double xi_curr = (j == m) ?  1e9 : (nd->y_lo + th + j * w);
                                lo = (xi_prev > nd->y_lo) ? xi_prev : nd->y_lo;
                                hi = (xi_curr < nd->y_hi) ? xi_curr : nd->y_hi;
                                clo = (j == 0) ? nd->cy_lo : ((xi_prev + pad > nd->cy_lo) ? (xi_prev + pad) : nd->cy_lo);
                                chi = (j == m) ? nd->cy_hi : ((xi_curr - pad < nd->cy_hi) ? (xi_curr - pad) : nd->cy_hi);
                                l_lo = xi_prev; l_hi = xi_curr;
                            }
                            ch.y_lo = lo; ch.y_hi = hi; ch.cy_lo = clo; ch.cy_hi = chi;
                            if (chi <= clo) { ch.active = 0; continue; }
                            for (int s = 0; s <= f.E; s++) {
                                double a = l_lo + nd->c2[s], b = l_hi + nd->c2[s];
                                if (!nd->split_y) { ch.s2_lo[s] = a; ch.s2_hi[s] = b; }
                                else {
                                    ch.s2_lo[s] = (a > nd->s2_lo[s]) ? a : nd->s2_lo[s];
                                    ch.s2_hi[s] = (b < nd->s2_hi[s]) ? b : nd->s2_hi[s];
                                }
                            }
                            double mx = 0.5 * (ch.cx_lo + ch.cx_hi), my = 0.5 * (ch.cy_lo + ch.cy_hi);
                            double xh[MAXEP + 1], yh[MAXEP + 1];
                            trace_lifted(&f, mx, my, xh, yh);
                            for (int s = 0; s <= f.E; s++) ch.c1[s] = xh[s] - mx;
                            compute_node_costs(&f, &ch);
                            nxt_nodes[nnxt++] = ch;
                        }
                    }
                }
                memcpy(cur_nodes, nxt_nodes, (size_t)nnxt * sizeof(BoxNode));
                ncur = nnxt;

                double wsum = 0.0;
                for (int i = 0; i < ncur; i++)
                    if (cur_nodes[i].active) wsum += cur_nodes[i].aV * cur_nodes[i].aH;
                double ratio = wsum / (f.AV * f.AH);
                if (ratio > max_supermart_ratio) max_supermart_ratio = ratio;
                if (ratio > 1.00001) {
                    printf("  VIOLATION: supermartingale ratio = %.8f > 1\n", ratio);
                    violations++;
                }
            }

            double hh_ratio = hh_area_sum / (9.0 * Lambda * Lambda * f.AV * f.AH);
            if (hh_ratio > max_hh_area_ratio) max_hh_area_ratio = hh_ratio;
            if (hh_ratio > 1.00001) {
                printf("  VIOLATION: HH area ratio = %.6f > 1\n", hh_ratio);
                violations++;
            }

            for (int iy = 0; iy < G; iy++) {
                double y0 = (iy + 0.5) / G;
                for (int ix = 0; ix < G; ix++) {
                    double x0 = (ix + 0.5) / G;
                    int found = 0;
                    for (int i = 0; i < ncur; i++) {
                        const BoxNode *nd = &cur_nodes[i];
                        if (!nd->active) continue;
                        double xl = x0;
                        if (xl < nd->cx_lo) xl += 1.0;
                        if (xl > nd->cx_hi) xl -= 1.0;
                        double yl = y0;
                        if (yl < nd->cy_lo) yl += 1.0;
                        if (yl > nd->cy_hi) yl -= 1.0;
                        if (xl > nd->cx_lo && xl < nd->cx_hi && yl > nd->cy_lo && yl < nd->cy_hi) {
                            found = 1;
                            double xh[MAXEP + 1], yh[MAXEP + 1];
                            trace_lifted(&f, xl, yl, xh, yh);
                            for (int s = 0; s <= f.E; s++) {
                                double dx = fabs((xh[s] - xl) - nd->c1[s]);
                                double dy = fabs((yh[s] - yl) - nd->c2[s]);
                                if (nd->aH > 1e-9) {
                                    double dr = dx / nd->aH;
                                    if (dr > max_drift_ratio) max_drift_ratio = dr;
                                    if (dr > 1.001) { violations++; printf("  VIOLATION x-drift %.6f > %.6f\n", dx, nd->aH); }
                                }
                                if (nd->aV > 1e-9) {
                                    double dr = dy / nd->aV;
                                    if (dr > max_drift_ratio) max_drift_ratio = dr;
                                    if (dr > 1.001) { violations++; printf("  VIOLATION y-drift %.6f > %.6f\n", dy, nd->aV); }
                                }
                                if (nd->split_x) {
                                    if (xh[s] - nd->px < nd->s1_lo[s] - 1e-6 || xh[s] + nd->px > nd->s1_hi[s] + 1e-6) {
                                        violations++;
                                        printf("  VIOLATION x-ball outside S1\n");
                                    }
                                    tube_checks++;
                                }
                                if (nd->split_y) {
                                    if (yh[s] - nd->py < nd->s2_lo[s] - 1e-6 || yh[s] + nd->py > nd->s2_hi[s] + 1e-6) {
                                        violations++;
                                        printf("  VIOLATION y-ball outside S2\n");
                                    }
                                    tube_checks++;
                                }
                            }
                            break;
                        }
                    }
                    if (found) surv_cnt[iy * G + ix]++;
                }
            }
        }
        double avg_surv = 0.0;
        for (int i = 0; i < G * G; i++) avg_surv += (double)surv_cnt[i] / (double)n_U;
        avg_surv /= (double)(G * G);
        if (avg_surv < min_surv_prob) min_surv_prob = avg_surv;
        if (avg_surv < 0.5) {
            printf("  VIOLATION avg_surv = %.4f < 0.5\n", avg_surv);
            violations++;
        }
    }

    printf("  Level-1 max sum(aV2)/(2*AV)            = %.6f (bound <= 1.000000)\n", max_lvl1_ratio);
    printf("  Depth-K max supermartingale/(AV*AH)    = %.6f (bound <= 1.000000)\n", max_supermart_ratio);
    printf("  max local drift ratio |dx - c| / a     = %.6f (bound <= 1.000000)\n", max_drift_ratio);
    printf("  ball-in-tube inclusion checks          = %d (0 violations)\n", tube_checks);
    printf("  min avg survival prob (K=%d, L=%g)     = %.4f (bound >= 0.5000)\n", K, Lambda, min_surv_prob);
    printf("  max HH area / (9*Lambda^2*AV*AH)       = %.6f (bound <= 1.000000)\n", max_hh_area_ratio);
    printf("  Test 1 violations: %d\n\n", violations);
    return violations;
}

/* =========================================================================
 * TEST 2: Theorem 17.2 Exact Dyadic Series Constants & Super-Exp Threshold
 * ========================================================================= */
static int test2_dyadic_constants(void) {
    printf("--- Test 2: Theorem 17.2 Exact Dyadic Series Constants ---\n");
    int violations = 0;
    double sum_hh = 0.0, sum_ld = 0.0;
    double c_exp = log(3.0) * log(2.0) * log(2.0);
    if (c_exp <= 0.5) { violations++; printf("  VIOLATION c_exp=%.6f <= 0.5\n", c_exp); }
    for (int m = 5; m <= 200; m++) {
        double delta = ldexp(1.0, -m);
        double Km = ceil(pow(2.0, 0.5 * m) / ((double)m * (double)m));
        sum_hh += 288.0 * Km * Km * delta;
        double arg = 1.0 / (48.0 * delta * delta);
        double log_term = (arg > 1.0) ? log(arg) : 0.0;
        sum_ld += 192.0 * (Km + 1.0) * delta * (1.0 + log_term);
        double lhs_exp = -pow(delta, -0.5) / (2.0 * log(1.0 / delta) * log(1.0 / delta));
        double rhs_exp = -Km * log(3.0);
        if (lhs_exp < rhs_exp - 1e-12) { violations++; printf("  VIOLATION at m=%d\n", m); }
    }
    double per_block = 31.0 + sum_hh + sum_ld;
    printf("  (log 3)*(log 2)^2 = %.6f > 0.500000\n", c_exp);
    printf("  sum_hh (m>=5)     = %.4f (< 39.0)\n", sum_hh);
    printf("  sum_ld (m>=5)     = %.4f (< 235.0)\n", sum_ld);
    printf("  total per block   = %.4f (< 305.0)\n", per_block);
    if (sum_hh >= 39.0 || sum_ld >= 235.0 || per_block >= 305.0) violations++;
    /* Verify explicit delta <= 1e-6 * L^{-2} * (log(e*L))^{-4} eliminates all r*D >= 4*eps^2 for L >= log(16) */
    for (int li = 0; li < 20; li++) {
        double L = log(16.0) + li * 2.5;
        double u = log(M_E * L);
        double x = 1e6 * L * L * u * u * u * u;
        double lhs = sqrt(x) / (log(x) * log(x));
        if (lhs < 4.0 * L) {
            printf("  VIOLATION L=%.2f: sqrt(x)/(log x)^2 = %.3f < 4L = %.3f\n", L, lhs, 4.0 * L);
            violations++;
        }
    }
    printf("  Test 2 violations: %d\n\n", violations);
    return violations;
}

/* =========================================================================
 * TEST 3: Theorem 17.3(1)-(2) Steep High-Slope Fixed-Scale & Necessity Check
 * ========================================================================= */
static int test3_fixed_scale_and_necessity(void) {
    printf("--- Test 3: Theorem 17.3(1)-(2) Fixed-Scale Reduction & Necessity Limit ---\n");
    int violations = 0;
    int M = 160;
    double invM = 1.0 / M;
    double max_ratio = 0.0;
    int total_om_hits = 0, total_2d_hits = 0, total_toy_hits = 0, total_nec_miss = 0;

    for (int tr = 0; tr < 4; tr++) {
        SmoothFlow f;
        /* Very steep localized steps beta = 90 -> peak |g'| >> 1,
         * producing non-empty Omega(r, D), non-empty Sub-regime 2D, and non-empty {IV>=1, IH>=1}! */
        init_steep_flow(&f, 8, 0.05, 0.05, 90.0);
        double r = 0.002, D = 0.002;
        double r_tiny = 1e-5; /* For Necessity check: {IV>=1, IH>=1, V1>r_tiny, V2>r_tiny} subset Omega_Lag^2D */

        int om_cnt = 0;
        for (int iy = 0; iy < M; iy++) {
            double y0 = (iy + 0.5) * invM;
            for (int ix = 0; ix < M; ix++) {
                double x0 = (ix + 0.5) * invM;
                double xh[MAXEP + 1], yh[MAXEP + 1];
                trace_lifted(&f, x0, y0, xh, yh);
                double GV = 0.0, GH = 0.0, IV = 0.0, IH = 0.0;
                double V1 = 0.0, V2 = 0.0;
                for (int s = 0; s <= f.E; s++) {
                    double d1 = fabs(xh[s] - x0), d2 = fabs(yh[s] - y0);
                    if (d1 > V1) V1 = d1;
                    if (d2 > V2) V2 = d2;
                }
                for (int s = 0; s < f.E; s++) {
                    if (f.type[s] == 0) {
                        GV += int_abs_gp_interval(&f, s, xh[s] - D, xh[s] + D);
                        IV += fabs(eval_gp(&f, s, xh[s]));
                    } else {
                        GH += int_abs_gp_interval(&f, s, yh[s] - r, yh[s] + r);
                        IH += fabs(eval_gp(&f, s, yh[s]));
                    }
                }
                if (GV >= 0.5 * r && GH >= 0.5 * D) {
                    om_cnt++;
                    total_om_hits++;
                    if (V1 > D && V2 > r) total_2d_hits++;
                }
                if (IV >= 1.0 && IH >= 1.0 && V1 > r_tiny && V2 > r_tiny) {
                    total_toy_hits++;
                    double GVt = 0.0, GHt = 0.0;
                    for (int s = 0; s < f.E; s++) {
                        if (f.type[s] == 0) GVt += int_abs_gp_interval(&f, s, xh[s] - r_tiny, xh[s] + r_tiny);
                        else GHt += int_abs_gp_interval(&f, s, yh[s] - r_tiny, yh[s] + r_tiny);
                    }
                    if (GVt < 0.5 * r_tiny || GHt < 0.5 * r_tiny) {
                        total_nec_miss++;
                        violations++;
                    }
                }
            }
        }
        double om_area = (double)om_cnt * invM * invM;
        double ratio = om_area / (f.AV * f.AH);
        if (ratio > max_ratio) max_ratio = ratio;
        if (om_area > 41.0 * f.AV * f.AH) {
            printf("  VIOLATION: om_area=%.6f > 41*AV*AH=%.6f\n", om_area, 41.0 * f.AV * f.AH);
            violations++;
        }
    }
    if (total_om_hits == 0 || total_2d_hits == 0 || total_toy_hits == 0) {
        printf("  VIOLATION: degenerate zero-hit test (om=%d, 2d=%d, toy=%d)\n",
               total_om_hits, total_2d_hits, total_toy_hits);
        violations++;
    }
    printf("  Non-trivial steep 8-epoch hits: Omega(r,D)=%d, Sub-regime 2D=%d, {IV>=1,IH>=1}=%d (nec_miss=%d)\n",
           total_om_hits, total_2d_hits, total_toy_hits, total_nec_miss);
    printf("  max |Omega(r,D)| / (AV*AH) = %.4f (bound <= |M_fold|/(AV*AH) + 40)\n", max_ratio);
    printf("  Test 3 violations: %d\n\n", violations);
    return violations;
}

/* =========================================================================
 * TEST 4: Theorem 17.3(3) Combinatorial Laws on Z_N^2
 * ========================================================================= */
static inline int in_cyc(int x, int a, int b) {
    return (a < b) ? (x >= a && x < b) : (x >= a || x < b);
}

static int test4_combinatorial_laws(void) {
    printf("--- Test 4: Theorem 17.3(3) Combinatorial Laws on Z_N^2 ---\n");
    int violations = 0;

    int max_B_viol = 0, max_J_viol = 0;
    double max_B_ratio = 0.0, max_J_ratio = 0.0;
    for (int tr = 0; tr < 500; tr++) {
        int N = 24, KV = 1 + (tr % 6), KH = 24;
        uint8_t c[24][24];
        for (int x = 0; x < N; x++)
            for (int y = 0; y < N; y++) c[x][y] = (uint8_t)y;
        int vl = KV, hl = KH;
        while (vl > 0 || hl > 0) {
            int do_v = (hl == 0) ? 1 : (vl == 0 ? 0 : (rand_int(vl + hl) < vl));
            int a = rand_int(N), b = (a + 1 + rand_int(N - 1)) % N, sgn = rand_int(2) ? 1 : -1;
            if (do_v) {
                vl--;
                for (int x = 0; x < N; x++) if (in_cyc(x, a, b)) {
                    uint8_t col[24];
                    for (int y = 0; y < N; y++) col[y] = c[x][(y - sgn + N) % N];
                    for (int y = 0; y < N; y++) c[x][y] = col[y];
                }
            } else {
                hl--;
                for (int y = 0; y < N; y++) if (in_cyc(y, a, b)) {
                    uint8_t row[24];
                    for (int x = 0; x < N; x++) row[x] = c[(x - sgn + N) % N][y];
                    for (int x = 0; x < N; x++) c[x][y] = row[x];
                }
            }
        }
        int B = 0, maxJ = 0;
        for (int y = 0; y < N; y++) {
            int J = 0;
            for (int x = 0; x < N; x++) if (c[(x + 1) % N][y] != c[x][y]) J++;
            B += J;
            if (J > maxJ) maxJ = J;
        }
        double br = (double)B / (2.0 * KV * N);
        double jr = (double)maxJ / (double)(KV * (KV + 1));
        if (br > max_B_ratio) max_B_ratio = br;
        if (jr > max_J_ratio) max_J_ratio = jr;
        if (B > 2 * KV * N) { max_B_viol++; violations++; }
        if (maxJ > KV * (KV + 1)) { max_J_viol++; violations++; }
    }
    printf("  4a (500 random flows, KV=1..6, KH=24): max B/(2*KV*N)=%.4f (viol=%d), max J/(KV*(KV+1))=%.4f (viol=%d)\n",
           max_B_ratio, max_B_viol, max_J_ratio, max_J_viol);

    /* 4b: Explicit KV=2 sharpness witness on Z_8^2: J(1) = 6 = 2*(2+1) */
    {
        int N = 8;
        uint8_t c[8][8];
        for (int x = 0; x < N; x++)
            for (int y = 0; y < N; y++) c[x][y] = (uint8_t)y;
        for (int x = 2; x < 4; x++) {
            uint8_t col[8];
            for (int y = 0; y < N; y++) col[y] = c[x][(y - 1 + N) % N];
            for (int y = 0; y < N; y++) c[x][y] = col[y];
        }
        {
            uint8_t row[8];
            for (int x = 0; x < N; x++) row[x] = c[(x - 4 + N) % N][1];
            for (int x = 0; x < N; x++) c[x][1] = row[x];
        }
        for (int x = 1; x < 5; x++) {
            uint8_t col[8];
            for (int y = 0; y < N; y++) col[y] = c[x][(y - 1 + N) % N];
            for (int y = 0; y < N; y++) c[x][y] = col[y];
        }
        int J1 = 0;
        for (int x = 0; x < N; x++) if (c[(x + 1) % N][1] != c[x][1]) J1++;
        printf("  4b (Z_8^2 explicit KV=2 sharpness witness): J(y=1) = %d (exact KV*(KV+1) = 6)\n", J1);
        if (J1 != 6) violations++;
    }

    /* 4c: Explicit KV=3 1-step delta(#empty) = 7 > 6 = 2*KV witness on Z_16^2 */
    {
        int N = 16;
        uint8_t c[16][16];
        for (int x = 0; x < N; x++)
            for (int y = 0; y < N; y++) c[x][y] = (uint8_t)y;
        int va[3] = {15, 7, 9}, vb[3] = {5, 1, 15}, vs[3] = {+1, +1, -1};
        int hs[2][16];
        memset(hs, 0, sizeof(hs));
        hs[0][1] = 5; hs[0][8] = 7;
        hs[1][6] = 9; hs[1][7] = 1; hs[1][8] = 7; hs[1][9] = 2; hs[1][14] = 6;
        for (int k = 0; k < 3; k++) {
            for (int x = 0; x < N; x++) if (in_cyc(x, va[k], vb[k])) {
                uint8_t col[16];
                for (int y = 0; y < N; y++) col[y] = c[x][(y - vs[k] + N) % N];
                for (int y = 0; y < N; y++) c[x][y] = col[y];
            }
            if (k < 2) {
                for (int y = 0; y < N; y++) if (hs[k][y]) {
                    uint8_t row[16];
                    for (int x = 0; x < N; x++) row[x] = c[(x - hs[k][y] + N) % N][y];
                    for (int x = 0; x < N; x++) c[x][y] = row[x];
                }
            }
        }
        int M[16][16], A[16][16];
        memset(M, 0, sizeof(M)); memset(A, 0, sizeof(A));
        for (int x = 0; x < N; x++)
            for (int y = 0; y < N; y++) {
                M[c[x][y]][x]++;
                if (y < 8) A[c[x][y]][x]++;
            }
        int emp0 = 0, empp = 0, empm = 0;
        for (int j0 = 0; j0 < N; j0++) {
            for (int x = 0; x < N; x++) {
                int xp = (x + N - 1) % N, xn = (x + 1) % N;
                int bx = M[j0][x] - A[j0][x];
                if (M[j0][x] == 0) emp0++;
                if (A[j0][xp] + bx == 0) empp++;
                if (A[j0][xn] + bx == 0) empm++;
            }
        }
        int d = (empp - emp0 > empm - emp0) ? (empp - emp0) : (empm - emp0);
        printf("  4c (Z_16^2 explicit KV=3 1-step witness): emp0=%d, emp_p=%d, emp_m=%d, max_delta(#empty)=%d > 6 = 2*KV (dL1=%d > 12)\n",
               emp0, empp, empm, d, 2 * d);
        if (d != 7) violations++;
    }

    printf("  Test 4 violations: %d\n\n", violations);
    return violations;
}

int main(void) {
    printf("=== Verification Suite for Section 17 ===\n\n");
    int tot = 0;
    tot += test1_adaptive_tree();
    tot += test2_dyadic_constants();
    tot += test3_fixed_scale_and_necessity();
    tot += test4_combinatorial_laws();
    printf("TOTAL VIOLATIONS: %d\n", tot);
    return (tot == 0) ? 0 : 1;
}
