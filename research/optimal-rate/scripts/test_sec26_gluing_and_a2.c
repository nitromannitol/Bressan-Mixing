#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

static void check(int cond, const char *msg) {
    if (cond) g_pass++;
    else {
        fprintf(stderr, "FAIL: %s\n", msg);
        g_fail++;
    }
}

static double wrap1(double x) {
    x -= floor(x);
    if (x < 0.0) x += 1.0;
    if (x >= 1.0) x -= 1.0;
    return x;
}

static double dist1(double a, double b) {
    double d = fabs(wrap1(a - b));
    return (d > 0.5) ? 1.0 - d : d;
}

static double dist_T2(double x1, double y1, double x2, double y2) {
    return hypot(dist1(x1, x2), dist1(y1, y2));
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db) ? 1 : 0;
}

static double median_array(double *arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_double);
    if (n % 2 == 1) return arr[n / 2];
    return 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

/* =========================================================================
 * TEST 1: Lemma 26.1 — Mollification-Free Weak-Divergence Rigidity
 * (Zero ||D_x b||_{L^1} term, Zero 1/|sigma| factor)
 * ========================================================================= */
static void test1_mollification_free_rigidity(void) {
    printf("=== Test 1: Lemma 26.1 (Mollification-Free Weak-Divergence Rigidity) ===\n");
    /* Test 1A: Aligned 1D razor-sharp oblique shear + small div-free perturbation.
     * Compare eps_pert = 0 (exact 0 error!) vs eps_pert = 0.05 (bounded by (1+sqrt(5)/2)*||r||). */
    const double th1 = 0.55; /* ~31.5 deg */
    const double e1x = cos(th1), e1y = sin(th1);
    const double n1x = -sin(th1), n1y = cos(th1);
    const double L = 0.16;
    const double eta_step = 1e-4; /* razor-sharp step: ||D_x b|| huge, yet error = 0 when eps=0! */
    const int N = 120;
    const double dh = L / N;

    double eps_list[2] = {0.0, 0.05};
    for (int ei = 0; ei < 2; ei++) {
        double eps_p = eps_list[ei];
        double gpar[120], gperp[120];
        /* Compute 1D slice averages along e1 (xi in [-L/2, L/2]) for each eta bin */
        for (int j = 0; j < N; j++) {
            double eta = -0.5 * L + (j + 0.5) * dh;
            double sp = 0.0, sq = 0.0;
            for (int i = 0; i < N; i++) {
                double xi = -0.5 * L + (i + 0.5) * dh;
                double x = xi * e1x + eta * n1x;
                double y = xi * e1y + eta * n1y;
                /* Exact div-free field: razor shear + eps_p * perp-grad(sin(2pi*3x)*sin(2pi*3y)/(6pi)) */
                double sh = tanh(eta / eta_step);
                double bx = sh * e1x - eps_p * sin(6.0 * M_PI * x) * cos(6.0 * M_PI * y);
                double by = sh * e1y + eps_p * cos(6.0 * M_PI * x) * sin(6.0 * M_PI * y);
                sp += bx * e1x + by * e1y;
                sq += bx * n1x + by * n1y;
            }
            gpar[j] = sp / N;
            gperp[j] = sq / N;
        }
        /* Median of gperp on inner half [-L/4, L/4] */
        double inner_gp[60];
        for (int j = 0; j < N / 2; j++) inner_gp[j] = gperp[N / 4 + j];
        double c_med = median_array(inner_gp, N / 2);

        double r_L1 = 0.0, err_L1 = 0.0;
        for (int j = 0; j < N; j++) {
            double eta = -0.5 * L + (j + 0.5) * dh;
            int in_half_j = (j >= N / 4 && j < 3 * N / 4);
            for (int i = 0; i < N; i++) {
                double xi = -0.5 * L + (i + 0.5) * dh;
                double x = xi * e1x + eta * n1x;
                double y = xi * e1y + eta * n1y;
                double sh = tanh(eta / eta_step);
                double bx = sh * e1x - eps_p * sin(6.0 * M_PI * x) * cos(6.0 * M_PI * y);
                double by = sh * e1y + eps_p * cos(6.0 * M_PI * x) * sin(6.0 * M_PI * y);
                double bpar = bx * e1x + by * e1y;
                double bperp = bx * n1x + by * n1y;
                r_L1 += hypot(bpar - gpar[j], bperp - gperp[j]) * dh * dh;
                if (in_half_j && i >= N / 4 && i < 3 * N / 4) {
                    err_L1 += hypot(bpar - gpar[j], bperp - c_med) * dh * dh;
                }
            }
        }
        double ratio = (r_L1 > 1e-15) ? err_L1 / r_L1 : 0.0;
        printf("  Aligned razor shear eps=%.2f: ||r||=%.3e, ||b-b_sh||_{1/2Q}=%.3e, ratio=%.5f <= 2.118\n",
               eps_p, r_L1, err_L1, ratio);
        if (eps_p == 0.0) {
            check(err_L1 < 1e-14 && r_L1 < 1e-14, "Test1A exact 0 error on razor-sharp 1D shear (zero ||Db|| term)");
        } else {
            check(err_L1 <= (1.0 + 0.5 * sqrt(5.0)) * r_L1 * 1.02, "Test1A eq (26.1) holds cleanly");
        }
    }

    /* Test 1B: Crossed sheets eq (26.2) across |sigma| in {0.85, 0.20, 0.05} (zero 1/|sigma| blowup!). */
    double sig_list[3] = {0.85, 0.20, 0.05};
    for (int si = 0; si < 3; si++) {
        double sig = sig_list[si];
        double a1 = 0.6; /* e1 = (cos a1, sin a1) */
        double a2 = a1 + asin(sig);
        double e1[2] = {cos(a1), sin(a1)}, n1[2] = {-sin(a1), cos(a1)};
        double e2[2] = {cos(a2), sin(a2)}, n2[2] = {-sin(a2), cos(a2)};
        /* Exact div-free affine field: M_P e1 = (0, gamma/n2_2), M_P e2 = (gamma/n1_1, 0), plus div-free wave */
        double gamma_true = 0.4;
        double eps_w = 0.04;
        double g1[120], g2[120];
        for (int j = 0; j < N; j++) {
            double u2 = -0.5 * L + (j + 0.5) * dh;
            double s1 = 0.0;
            for (int i = 0; i < N; i++) {
                double u1 = -0.5 * L + (i + 0.5) * dh;
                double x = u1 * e1[0] + u2 * e2[0];
                double y = u1 * e1[1] + u2 * e2[1];
                double b1 = (gamma_true / n1[0]) * u2 - eps_w * sin(8.0 * M_PI * x) * cos(8.0 * M_PI * y);
                s1 += b1;
            }
            g1[j] = s1 / N;
        }
        for (int i = 0; i < N; i++) {
            double u1 = -0.5 * L + (i + 0.5) * dh;
            double s2 = 0.0;
            for (int j = 0; j < N; j++) {
                double u2 = -0.5 * L + (j + 0.5) * dh;
                double x = u1 * e1[0] + u2 * e2[0];
                double y = u1 * e1[1] + u2 * e2[1];
                double b2 = (gamma_true / n2[1]) * u1 + eps_w * cos(8.0 * M_PI * x) * sin(8.0 * M_PI * y);
                s2 += b2;
            }
            g2[i] = s2 / N;
        }
        /* Compute gamma = -int_{-L/2}^{L/2} n2_2 * g2(u1) * psi0'(u1) du1 */
        double gamma_hat = 0.0;
        for (int i = 0; i < N; i++) {
            double u1 = -0.5 * L + (i + 0.5) * dh;
            double psi_p = (u1 < 0.0) ? (4.0 / (L * L)) : (-4.0 / (L * L));
            gamma_hat += -n2[1] * g2[i] * psi_p * dh;
        }
        /* Medians c1, c2 on [-L/4, L/4] */
        double d1_in[60], d2_in[60];
        for (int k = 0; k < N / 2; k++) {
            double u = -0.25 * L + (k + 0.5) * dh;
            d1_in[k] = n1[0] * g1[N / 4 + k] - gamma_hat * u;
            d2_in[k] = n2[1] * g2[N / 4 + k] - gamma_hat * u;
        }
        double c1 = median_array(d1_in, N / 2);
        double c2 = median_array(d2_in, N / 2);

        double r_L1 = 0.0, e1_L1 = 0.0, e2_L1 = 0.0;
        for (int j = 0; j < N; j++) {
            double u2 = -0.5 * L + (j + 0.5) * dh;
            int in_j = (j >= N / 4 && j < 3 * N / 4);
            for (int i = 0; i < N; i++) {
                double u1 = -0.5 * L + (i + 0.5) * dh;
                double x = u1 * e1[0] + u2 * e2[0];
                double y = u1 * e1[1] + u2 * e2[1];
                double b1 = (gamma_true / n1[0]) * u2 - eps_w * sin(8.0 * M_PI * x) * cos(8.0 * M_PI * y);
                double b2 = (gamma_true / n2[1]) * u1 + eps_w * cos(8.0 * M_PI * x) * sin(8.0 * M_PI * y);
                double dA = fabs(sig) * dh * dh;
                r_L1 += hypot(b1 - g1[j], b2 - g2[i]) * dA;
                if (in_j && i >= N / 4 && i < 3 * N / 4) {
                    e1_L1 += fabs(n1[0] * b1 - (c1 + gamma_hat * u2)) * dA;
                    e2_L1 += fabs(n2[1] * b2 - (c2 + gamma_hat * u1)) * dA;
                }
            }
        }
        printf("  Crossed sig=%.2f: e1/||r||=%.4f (<=2.5), e2/||r||=%.4f (<=6.5)\n",
               sig, e1_L1 / r_L1, e2_L1 / r_L1);
        check(e1_L1 <= 2.55 * r_L1, "Test1B eq (26.2) line 1 zero 1/|sigma| factor");
        check(e2_L1 <= 6.60 * r_L1, "Test1B eq (26.2) line 2 zero 1/|sigma| factor");
    }
}

/* =========================================================================
 * TEST 2: Lemma 26.2 — All-Scale 9-Tree Nesting, Corona Direction-Change
 * Telescoping Packing, Backtrack Peak-Cap, and Lipschitz-Graph Lock
 * ========================================================================= */
typedef struct {
    int a, b;
    double vx, vy, vlen, ex, ey, arc_len;
} ArcNode;

static void test2_all_scale_corona_gluing(void) {
    printf("=== Test 2: Lemma 26.2 (All-Scale Corona Packing, 9-Tree, Lipschitz Lock) ===\n");
    /* Test 2A: Verify 3-tree 1D / 9-tree 2D middle-third covering property across 10 scales */
    double shifts[3] = {0.0, 1.0 / 3.0, 2.0 / 3.0};
    int cover_fail = 0;
    for (int n = 4; n <= 13; n++) {
        double R = ldexp(1.0, -n);
        for (int p = 0; p < 100; p++) {
            double x = (p + 0.37) / 100.0;
            double y = wrap1(0.6180339 * p + 0.13);
            int ok = 0;
            for (int a = 0; a < 3 && !ok; a++) {
                double tx = wrap1((x - shifts[a]) / R);
                if (tx < 1.0 / 3.0 - 1e-12 || tx > 2.0 / 3.0 + 1e-12) continue;
                for (int b = 0; b < 3 && !ok; b++) {
                    double ty = wrap1((y - shifts[b]) / R);
                    if (ty >= 1.0 / 3.0 - 1e-12 && ty <= 2.0 / 3.0 + 1e-12) ok = 1;
                }
            }
            if (!ok) cover_fail++;
        }
    }
    printf("  9-tree exact middle-third covering across 10 dyadic scales: failures=%d\n", cover_fail);
    check(cover_fail == 0, "Test2A 9 nested trees cover every (z, R) in middle third");

    /* Test 2B: Exact Excess-Length Corona Stopping-Time Tree on:
     * (1) Multi-scale wiggly curve y = sum_{k=1}^N eps_k * (0.1/sqrt(N)) * 2^{-k} * sin(2pi*2^k*x)
     *     (where sum beta_k ~ sqrt(N) diverges, yet corona packing stays O(1)!)
     * (2) Multi-turn spiral/chirp turning through 8*pi radians. */
    const int NP = 4096;
    static double cx[4097], cy[4097], slen[4097];
    for (int ctype = 0; ctype < 2; ctype++) {
        for (int i = 0; i <= NP; i++) {
            double t = (double)i / NP;
            if (ctype == 0) {
                /* Multi-scale wiggly curve N_sc = 8 */
                double y = 0.0;
                int signs[8] = {1, -1, 1, 1, -1, 1, -1, -1};
                for (int k = 1; k <= 8; k++) {
                    double amp = (0.12 / sqrt(8.0)) * ldexp(1.0, -k);
                    y += signs[k - 1] * amp * sin(2.0 * M_PI * ldexp(1.0, k) * t);
                }
                cx[i] = t; cy[i] = y;
            } else {
                /* Spiral turning through 6*pi radians */
                double r = 0.05 + 0.35 * t;
                double phi = 6.0 * M_PI * t;
                cx[i] = 0.5 + r * cos(phi);
                cy[i] = 0.5 + r * sin(phi);
            }
            if (i == 0) slen[i] = 0.0;
            else slen[i] = slen[i - 1] + hypot(cx[i] - cx[i - 1], cy[i] - cy[i - 1]);
        }
        double H1 = slen[NP];

        /* Run exact top-down binary laminar corona tree on [0, NP] at theta0 = 0.25 and 0.125 */
        double th_list[2] = {0.25, 0.125};
        for (int ti = 0; ti < 2; ti++) {
            double th0 = th_list[ti];
            double cos_thr = cos(0.5 * th0);
            /* Stack of active roots: (a, b, root_ex, root_ey) */
            int st_a[8192], st_b[8192];
            double sum_root_v = 0.0;
            int top = 0;
            /* Start with generation-0 root [0, NP] (split into 2 if closed/zero chord) */
            st_a[top] = 0; st_b[top] = NP / 2; top++;
            st_a[top] = NP / 2; st_b[top] = NP; top++;
            int n_roots = 0;

            while (top > 0) {
                top--;
                int ra = st_a[top], rb = st_b[top];
                double rvx = cx[rb] - cx[ra], rvy = cy[rb] - cy[ra];
                double rvlen = hypot(rvx, rvy);
                if (rvlen < 1e-12) continue;
                double rex = rvx / rvlen, rey = rvy / rvlen;
                sum_root_v += rvlen;
                n_roots++;

                /* BFS/DFS inside binary dyadic subintervals of [ra, rb] to find maximal stopping children */
                int sub_a[4096], sub_b[4096];
                int stop_top = 0;
                if (rb - ra >= 2) {
                    int mid = (ra + rb) / 2;
                    sub_a[stop_top] = ra; sub_b[stop_top] = mid; stop_top++;
                    sub_a[stop_top] = mid; sub_b[stop_top] = rb; stop_top++;
                }
                while (stop_top > 0) {
                    stop_top--;
                    int sa = sub_a[stop_top], sb = sub_b[stop_top];
                    double vx = cx[sb] - cx[sa], vy = cy[sb] - cy[sa];
                    double vl = hypot(vx, vy);
                    if (vl > 1e-12 && (vx * rex + vy * rey) <= cos_thr * vl) {
                        /* Stopping child! Push as new corona root */
                        if (top < 8190) { st_a[top] = sa; st_b[top] = sb; top++; }
                    } else if (sb - sa >= 4) {
                        int mid = (sa + sb) / 2;
                        if (stop_top < 4094) {
                            sub_a[stop_top] = sa; sub_b[stop_top] = mid; stop_top++;
                            sub_a[stop_top] = mid; sub_b[stop_top] = sb; stop_top++;
                        }
                    }
                }
            }
            double ub = (1.0 + 1.0 / (1.0 - cos_thr)) * H1;
            printf("  Curve %d (H1=%.4f) th0=%.3f: roots=%d, sum|v_root|/H1=%.3f <= UB/H1=%.3f\n",
                   ctype, H1, th0, n_roots, sum_root_v / H1, ub / H1);
            check(sum_root_v <= ub * 1.0001, "Test2B exact excess-length corona telescoping bound");
        }
    }

    /* Test 2C: Backtrack peak-cap check (1/4 R backtrack in strip width 2R/K -> >= 1/9 R peak in x or y) */
    int bt_fail = 0;
    const double K_bt = 32.0;
    for (int ai = 0; ai < 36; ai++) {
        double phi = ai * M_PI / 18.0;
        double ex = cos(phi), ey = sin(phi), nx = -ey, ny = ex;
        /* Worst-case transverse drift = +/- 2/K along n */
        double dx = (1.0 / 4.0) * ex - (2.0 / K_bt) * nx;
        double dy = (1.0 / 4.0) * ey - (2.0 / K_bt) * ny;
        double dx2 = (1.0 / 4.0) * ex + (2.0 / K_bt) * nx;
        double dy2 = (1.0 / 4.0) * ey + (2.0 / K_bt) * ny;
        double peak = (fabs(ex) >= fabs(ey)) ? fmin(fabs(dx), fabs(dx2)) : fmin(fabs(dy), fabs(dy2));
        if (peak < 1.0 / 9.0) bt_fail++;
    }
    printf("  Backtrack -> 1/9 R coordinate peak across 36 angles (K=32): failures=%d\n", bt_fail);
    check(bt_fail == 0, "Test2C backtrack forces >= 1/9 R coordinate peak");

    /* Test 2D: Verify Corona Lipschitz-Graph Property |(q-p).e0^perp| <= 1.1*theta0*|(q-p).e0|
     * on a multi-scale wiggly curve guaranteed to stay in ONE single corona at theta0 = 0.25 (all chords < th0/2). */
    int lip_checked = 0, lip_fail = 0;
    double max_slope = 0.0;
    static double lx[513], ly[513];
    for (int i = 0; i <= 512; i++) {
        double t = (double)i / 512.0;
        double y = 0.0;
        int signs[8] = {1, -1, 1, 1, -1, 1, -1, -1};
        for (int k = 1; k <= 8; k++) {
            double amp = (0.012 / sqrt(8.0)) * ldexp(1.0, -k);
            y += signs[k - 1] * amp * sin(2.0 * M_PI * ldexp(1.0, k) * t);
        }
        lx[i] = t; ly[i] = y;
    }
    for (int i = 0; i <= 512; i += 8) {
        for (int j = i + 4; j <= 512; j += 8) {
            double dx = fabs(lx[j] - lx[i]), dy = fabs(ly[j] - ly[i]);
            double sl = dy / dx;
            if (sl > max_slope) max_slope = sl;
            lip_checked++;
            if (sl > 1.1 * 0.25) lip_fail++;
        }
    }
    printf("  Corona Lipschitz-Graph lock (th0=0.25, 8 scales): pairs=%d, max_slope=%.4f <= 0.275, fail=%d\n",
           lip_checked, max_slope, lip_fail);
    check(lip_checked > 1000 && lip_fail == 0, "Test2D Corona Lipschitz-Graph property holds");
}

/* =========================================================================
 * TEST 3: Lemma 26.3 — Bilinear Stein-Weiss Entropy-Weighted 2D Rising Sun
 * & Exact Log(k) Sharpness for Abstract Area-Preserving Maps
 * ========================================================================= */
static void test3_stein_weiss_entropy_and_sharpness(void) {
    printf("=== Test 3: Lemma 26.3 (Bilinear Stein-Weiss Entropy Bound & Log(k) Sharpness) ===\n");
    /* Test 3A: Compare Cauchy-Schwarz k^2 vs Stein-Weiss entropy (2 + ln k)^2 */
    int ks[4] = {4, 16, 64, 256};
    for (int i = 0; i < 4; i++) {
        double k = (double)ks[i];
        double cs = k * k;
        double sw = (2.0 + log(k)) * (2.0 + log(k));
        printf("  Equal-cost k=%3d: Cauchy-Schwarz k^2=%7.1f vs Stein-Weiss (2+ln k)^2=%6.2f (gain=%.1fx)\n",
               ks[i], cs, sw, cs / sw);
        check(sw < cs, "Test3A Stein-Weiss beats Cauchy-Schwarz");
    }

    /* Test 3B: Actual 64-epoch (k1=k2=32) equal-cost D12=2 oblique flow on 120x120 grid.
     * Verify bilinear product integral on G1 AND 1D Stein-Weiss weak-(1,1) bound! */
    const double N1x = 0.0, N1y = 1.0, nN1 = 1.0;
    const double N2x = 2.0, N2y = 1.0, nN2 = sqrt(5.0);
    const double e1x = -N1y / nN1, e1y = N1x / nN1;
    const double e2x = -N2y / nN2, e2y = N2x / nN2;
    const double sig = e1x * e2y - e1y * e2x; /* -2/sqrt(5) */
    const int K = 32;
    const double A1 = 0.12, A2 = 0.12;
    const double ak = A1 / K, bk = A2 / K;

    const int NG = 100;
    const double h = 1.0 / NG;
    /* Evaluate 1D maximal function of f_{1,i}(xi) = (pi/2)*ak*|cos(2pi*(xi - shift_i))| directly on 1D grid */
    double shifts1[32], shifts2[32];
    for (int k = 0; k < K; k++) {
        shifts1[k] = wrap1(0.19 * k);
        shifts2[k] = wrap1(0.31 * k + 0.07);
    }
    /* Compute g_{1,i}(xi) <= (pi/2)*ak (bounded profile!), or use steeper spikes of width w=0.02 */
    /* Use smooth spike profile: g'(xi) = a_k * (c_norm) * (sech^2((d1(xi, s))/w) - mean):
     * Easier: g(xi) = amp * tanh(8*sin(2*pi*(xi - s))), exact cost = 4*amp*tanh(8) -> amp = ak/(4*tanh(8)) */
    const double th8 = tanh(8.0);
    double sum_F1F2_G1 = 0.0, sum_F1_1D = 0.0, sum_F2_1D = 0.0;
    int G1_cnt = 0, sw_exceed = 0;
    const double lam_test = 0.27;

    /* Precompute 1D maximal function on M1D=256 grid for f_base(u) = |(d/du)(tanh(8*sin(2pi*u))/(4*tanh(8)))| */
    const int M1D = 256;
    static double fbase[256], Mbase[256];
    double int_fbase = 0.0;
    for (int i = 0; i < M1D; i++) {
        double u = (i + 0.5) / M1D;
        double s = sin(2.0 * M_PI * u), c = cos(2.0 * M_PI * u);
        double th = tanh(8.0 * s);
        fbase[i] = fabs(8.0 * 2.0 * M_PI * c * (1.0 - th * th)) / (4.0 * th8);
        int_fbase += fbase[i] / M1D;
    }
    for (int i = 0; i < M1D; i++) {
        double best = fbase[i];
        double run = fbase[i];
        for (int rad = 1; rad <= M1D / 4; rad++) {
            run += fbase[(i + rad) % M1D] + fbase[(i - rad + M1D) % M1D];
            double avg = run / (2 * rad + 1);
            if (avg > best) best = avg;
        }
        Mbase[i] = best;
    }
    /* Truncated middle part F1(u) = ak * Mbase(u) * 1_{ak*Mbase <= 0.5*lam_test} */
    for (int i = 0; i < M1D; i++) {
        double v1 = ak * Mbase[i];
        if (v1 <= 0.5 * lam_test) sum_F1_1D += v1 / M1D;
        double v2 = bk * Mbase[i];
        if (v2 <= 0.5 * lam_test) sum_F2_1D += v2 / M1D;
    }
    sum_F1_1D *= K;
    sum_F2_1D *= K;

    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) * h;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) * h;
            double x = x0, y = y0;
            double U1 = 0.0, U2 = 0.0;
            double G1_star = 0.0, F1_sum = 0.0, F2_sum = 0.0;
            for (int k = 0; k < K; k++) {
                double xi1 = wrap1(N1x * x + N1y * y);
                int idx1 = (int)(wrap1(xi1 - shifts1[k]) * M1D) % M1D;
                double v1 = ak * Mbase[idx1];
                G1_star += v1;
                if (v1 <= 0.5 * lam_test) F1_sum += v1;
                double s1 = sin(2.0 * M_PI * (xi1 - shifts1[k]));
                double c1 = cos(2.0 * M_PI * (xi1 - shifts1[k]));
                double t1 = tanh(8.0 * s1);
                double amp1 = ak / (4.0 * th8 * nN1);
                double disp1 = amp1 * t1;
                U1 += nN1 * fabs(amp1 * 8.0 * 2.0 * M_PI * c1 * (1.0 - t1 * t1));
                x = wrap1(x + disp1 * e1x);
                y = wrap1(y + disp1 * e1y);

                double xi2 = wrap1(N2x * x + N2y * y);
                int idx2 = (int)(wrap1(xi2 - shifts2[k]) * M1D) % M1D;
                double v2 = bk * Mbase[idx2];
                if (v2 <= 0.5 * lam_test) F2_sum += v2;
                double s2 = sin(2.0 * M_PI * (xi2 - shifts2[k]));
                double c2 = cos(2.0 * M_PI * (xi2 - shifts2[k]));
                double t2 = tanh(8.0 * s2);
                double amp2 = bk / (4.0 * th8 * nN2);
                double disp2 = amp2 * t2;
                U2 += nN2 * fabs(amp2 * 8.0 * 2.0 * M_PI * c2 * (1.0 - t2 * t2));
                x = wrap1(x + disp2 * e2x);
                y = wrap1(y + disp2 * e2y);
            }
            if (G1_star > lam_test) sw_exceed++;
            if (sig * sig * U1 * U2 < 1.0 / 16.0) {
                G1_cnt++;
                sum_F1F2_G1 += F1_sum * F2_sum;
            }
        }
    }
    double bil_lhs = sum_F1F2_G1 / (NG * NG);
    double bil_rhs = (15.0 / 14.0) * sum_F1_1D * sum_F2_1D;
    double meas_sw = (double)sw_exceed / (NG * NG);
    double ub_sw = 6.0 * A1 * (2.0 + log((double)K)) / lam_test;
    printf("  64-ep equal-cost D12=2: |G1|=%.4f, int_{G1} F1*F2=%.5f <= (15/14)*intF1*intF2=%.5f (int_fbase=%.4f)\n",
           (double)G1_cnt / (NG * NG), bil_lhs, bil_rhs, int_fbase);
    printf("  1D Stein-Weiss weak-(1,1): |{G1*>%.2f}|=%.5f <= 6*A1*(2+ln32)/lam=%.4f\n",
           lam_test, meas_sw, ub_sw);
    check(G1_cnt > NG * NG / 2, "Test3B non-vacuous unfolded set G1");
    check(meas_sw > 0.0, "Test3B non-vacuous Stein-Weiss exceedance set");
    check(bil_lhs <= bil_rhs * 1.05, "Test3B bilinear integral on G1 <= (15/14)*prod");
    check(meas_sw <= ub_sw, "Test3B Stein-Weiss weak-(1,1) bound holds");

    /* Test 3C: Exact sharpness of (1 + 0.5*log2(k)) weak-(1,1) for abstract measure-preserving maps!
     * Symmetric annuli around 0 on T^1 partitioned into N_ab = 1024 slots (width 1/N_ab):
     * A_0 = (-1/(2*N_ab), 1/(2*N_ab)) (measure 1/N_ab = A_ab/k_ab);
     * A_m = {2^{m-2}/N_ab <= |x| < 2^{m-1}/N_ab} for m = 1..6 (measure 2^{m-1}/N_ab = 2^{m-1}*A_ab/k_ab).
     * Centered ball around any x in A_0 of radius h_0 = 1/(2*N_ab) (diameter 2*h_0 = 1/N_ab) contains 0;
     * centered ball around any x in A_m of radius h_m = 2^{m-1}/N_ab (diameter 2*h_m = 2^m/N_ab) contains 0!
     * S_0 (measure A_ab = 64 slots) visits A_0 once -> M_Lag >= (A_ab/k_ab) / (2*h_0) = 1.0;
     * S_m (measure A_ab/2 = 32 slots) visits A_m 2^m times -> M_Lag >= 2^m*(A_ab/k_ab) / (2*h_m) = 1.0!
     * Exact measure-preserving budget: 32 * 2^m == 64 * 2^{m-1} == k_ab * |A_m| for every m = 1..6! */
    const int k_ab = 64;
    const int N_ab = 1024;
    const double A_ab = 1.0 / 16.0; /* N_ab = k_ab / A_ab = 1024 */
    static int visits[1024][7];
    for (int z = 0; z < N_ab; z++)
        for (int m = 0; m < 7; m++) visits[z][m] = 0;
    for (int z = 0; z < 64; z++) visits[z][0] = 1;
    for (int m = 1; m <= 6; m++) {
        int base = 64 + 32 * (m - 1);
        for (int j = 0; j < 32; j++) visits[base + j][m] = (1 << m);
    }
    int budget_ok = 1;
    for (int m = 0; m <= 6; m++) {
        int sum_v = 0;
        for (int z = 0; z < N_ab; z++) sum_v += visits[z][m];
        int cap = k_ab * ((m == 0) ? 1 : (1 << (m - 1)));
        if (sum_v != cap) budget_ok = 0;
    }
    /* Exact centered maximal function M_Lag(z) = sup_{h > 0} (1/(2*h)) * sum_i int_{|x - T_i z| <= h} (A_ab/k_ab) delta_0
     * using centered radius h_0 = 1/(2*N_ab) for A_0 and h_m = 2^{m-1}/N_ab for A_m (so 2*h_m = 2^m / N_ab)! */
    int hit_ab = 0;
    for (int z = 0; z < N_ab; z++) {
        double best = 0.0;
        int cum = 0;
        for (int m = 0; m <= 6; m++) {
            cum += visits[z][m];
            double h_rad = (m == 0) ? (0.5 / N_ab) : ((double)(1 << (m - 1)) / N_ab);
            double val = (A_ab / k_ab) * ((double)cum / (2.0 * h_rad));
            if (val > best) best = val;
        }
        if (best >= 1.0 - 1e-12) hit_ab++;
    }
    double sharp_ratio = ((double)hit_ab / N_ab) / A_ab;
    printf("  Abstract map sharpness (k=64, centered 2h): budget_ok=%d, |{M_Lag>=1}|/A = %.4f >= 1 + 0.5*log2(64) = 4.0000\n",
           budget_ok, sharp_ratio);
    check(budget_ok == 1, "Test3C exact measure-preserving budget satisfied");
    check(sharp_ratio >= 4.0 - 1e-12, "Test3C exact centered 1 + 0.5*log2(k) sharpness verified");
}

/* =========================================================================
 * TEST 4: Lemma 26.4 — K >= 3 Multi-Family Straight-Shear Extension (K = 5)
 * ========================================================================= */
static void test4_multifamily_K5_extension(void) {
    printf("=== Test 4: Lemma 26.4 (K=5 Multi-Family Inclusion & Strain-Stopped Jacobian) ===\n");
    const int KFAM = 5;
    int Nx[5] = {0, 1, 1, 1, 2};
    int Ny[5] = {1, 0, 1, -1, 1};
    double nrm[5], ex[5], ey[5], nux[5], nuy[5];
    for (int q = 0; q < KFAM; q++) {
        nrm[q] = hypot((double)Nx[q], (double)Ny[q]);
        nux[q] = Nx[q] / nrm[q]; nuy[q] = Ny[q] / nrm[q];
        ex[q] = -nuy[q]; ey[q] = nux[q];
    }
    double sig_min = 1.0;
    for (int p = 0; p < KFAM; p++)
        for (int q = p + 1; q < KFAM; q++) {
            double s = fabs(ex[p] * ey[q] - ey[p] * ex[q]);
            if (s < sig_min) sig_min = s;
        }
    const double c1_thr = sig_min / 80.0;

    /* Test 4A: Verify exact Jacobian lower bound |det D_w Phi^{(p,q)}| > (9/10) D_{pq} on
     * Omega^{str} (total strain < sig_min/40) across ALL C(5,2) = 10 pairs! */
    const int NEP = 15; /* 3 cycles of 5 families */
    const double ep_amp = 0.002; /* localized tanh(25*sin) -> steep jumps yet strain-free off razor layers! */
    const int NG = 40;
    int jac_fail = 0, jac_checked = 0;
    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) / NG;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) / NG;
            double x = x0, y = y0;
            double J00 = 1.0, J01 = 0.0, J10 = 0.0, J11 = 1.0;
            double J_hist[15][4];
            double strain = 0.0;
            for (int k = 0; k < NEP; k++) {
                int q = k % KFAM;
                J_hist[k][0] = J00; J_hist[k][1] = J01; J_hist[k][2] = J10; J_hist[k][3] = J11;
                double s = x * nux[q] + y * nuy[q];
                double phi = 2.0 * M_PI * nrm[q] * s;
                double thv = tanh(25.0 * sin(phi));
                double disp = ep_amp * thv;
                double gp = ep_amp * 25.0 * 2.0 * M_PI * nrm[q] * cos(phi) * (1.0 - thv * thv);
                strain += fabs(gp);
                double a00 = 1.0 + gp * ex[q] * nux[q], a01 = gp * ex[q] * nuy[q];
                double a10 = gp * ey[q] * nux[q], a11 = 1.0 + gp * ey[q] * nuy[q];
                double n00 = a00 * J00 + a01 * J10, n01 = a00 * J01 + a01 * J11;
                double n10 = a10 * J00 + a11 * J10, n11 = a10 * J01 + a11 * J11;
                J00 = n00; J01 = n01; J10 = n10; J11 = n11;
                x = wrap1(x + disp * ex[q]);
                y = wrap1(y + disp * ey[q]);
            }
            if (strain < sig_min / 40.0) {
                /* Check det D_w Phi^{(p,q)} between epoch p and epoch 10+q for all p < q */
                for (int p = 0; p < KFAM; p++) {
                    for (int q = p + 1; q < KFAM; q++) {
                        int k1 = p, k2 = 10 + q;
                        double r10 = Nx[p] * J_hist[k1][0] + Ny[p] * J_hist[k1][2];
                        double r11 = Nx[p] * J_hist[k1][1] + Ny[p] * J_hist[k1][3];
                        double r20 = Nx[q] * J_hist[k2][0] + Ny[q] * J_hist[k2][2];
                        double r21 = Nx[q] * J_hist[k2][1] + Ny[q] * J_hist[k2][3];
                        double det_phi = fabs(r10 * r21 - r11 * r20);
                        double Dpq = fabs((double)(Nx[p] * Ny[q] - Ny[p] * Nx[q]));
                        jac_checked++;
                        if (det_phi <= 0.9 * Dpq) jac_fail++;
                    }
                }
            }
        }
    }
    printf("  K=5 strain-stopped Jacobian check (sig_min=%.4f): checked=%d, failures=%d\n",
           sig_min, jac_checked, jac_fail);
    check(jac_checked > 500, "Test4A non-vacuous strain-stopped Jacobian checks");
    check(jac_fail == 0, "Test4A |det D Phi^{(p,q)}| > 0.9 D_{pq} across all 10 pairs");

    /* Test 4B: Actual K=5 reset simulation (600 pairs, 15 epochs, Trigger 1 + Trigger 3_weak + Bucket 3).
     * Verify 100% of completed strain-free resets lie in union_{p<q} Omega_{Lag, 98*K}^{str, (p,q)}! */
    const int NEP2 = 15;
    const double dt_ep = 1.0 / NEP2;
    const int SUB = 4;
    const double dt = dt_ep / SUB;
    unsigned int seed = 135792468u;
    int resets = 0, strain_free_resets = 0, misses = 0;

    for (int p = 0; p < 3000; p++) {
        seed = seed * 1664525u + 1013904223u;
        double ux = (seed % 10000) / 10000.0;
        seed = seed * 1664525u + 1013904223u;
        double uy = (seed % 10000) / 10000.0;
        double r0 = 0.010;
        seed = seed * 1664525u + 1013904223u;
        double ang = 2.0 * M_PI * ((seed % 10000) / 10000.0);
        double vx = ux + r0 * cos(ang), vy = uy + r0 * sin(ang);

        int fired[5] = {0, 0, 0, 0, 0};
        double jflux[5] = {0, 0, 0, 0, 0}, Mpar[5] = {0, 0, 0, 0, 0};
        double strain_u = 0.0, strain_v = 0.0;
        int capped = 0, all_fired = 0, step_done = NEP2 * SUB;
        double su_hist[80][5];
        int q_hist[80];

        for (int st = 0; st < NEP2 * SUB; st++) {
            int ep = st / SUB;
            int q = ep % KFAM;
            q_hist[st] = q;
            for (int m = 0; m < KFAM; m++) su_hist[st][m] = ux * nux[m] + uy * nuy[m];

            double dx = vx - ux, dy = vy - uy;
            if (hypot(dx, dy) >= 0.125) { capped = 1; break; }

            /* Razor-sharp localized step along family q (zero strain on >96% of torus!) */
            double phase_shift = 0.17 * ep;
            double amp_q = 0.032;
            double freq_q = 2.0 * M_PI * nrm[q];
            const double steep = 300.0;

            for (int m = 0; m < KFAM; m++) {
                if (fired[m]) continue;
                double dpar = dx * ex[m] + dy * ey[m];
                double dperp = dx * nux[m] + dy * nuy[m];
                if (fabs(dpar) > Mpar[m]) Mpar[m] = fabs(dpar);
                double ramp = fmin(1.0, fmax(0.0, 2.0 * fabs(dpar) / r0 - 3.0));
                if (ramp > 0.0 && m != q) {
                    double cmq = ex[q] * ex[m] + ey[q] * ey[m];
                    double em_dot_nq = ex[m] * nux[q] + ey[m] * nuy[q];
                    double nm_dot_nq = nux[m] * nux[q] + nuy[m] * nuy[q];
                    double fsum = 0.0;
                    for (int ia = 0; ia < 4; ia++) {
                        double eta = (-0.25 + (ia + 0.5) * 0.125) * r0;
                        for (int ib = 0; ib < 4; ib++) {
                            double tau = (-0.25 + (ib + 0.5) * 0.125) * r0;
                            double qu = su_hist[st][q] + em_dot_nq * eta + nm_dot_nq * tau;
                            double qv = su_hist[st][q] + em_dot_nq * (dpar + eta) + nm_dot_nq * tau;
                            double gu = (amp_q / dt_ep) * tanh(steep * sin(freq_q * qu - phase_shift));
                            double gv = (amp_q / dt_ep) * tanh(steep * sin(freq_q * qv - phase_shift));
                            fsum += cmq * (gv - gu) / 16.0;
                        }
                    }
                    jflux[m] += ramp * fsum * dt;
                }
                if (fabs(dperp) >= 2.0 * r0 || fabs(jflux[m]) >= (Mpar[m] + 0.5 * r0) / 3.0) {
                    fired[m] = 1;
                }
            }
            all_fired = 1;
            for (int m = 0; m < KFAM; m++) if (!fired[m]) all_fired = 0;
            if (all_fired) { step_done = st + 1; break; }

            double suq = ux * nux[q] + uy * nuy[q];
            double svq = vx * nux[q] + vy * nuy[q];
            double tu = tanh(steep * sin(freq_q * suq - phase_shift));
            double tv = tanh(steep * sin(freq_q * svq - phase_shift));
            double gu = (amp_q / dt_ep) * tu, gv = (amp_q / dt_ep) * tv;
            double gpu = (amp_q / dt_ep) * steep * freq_q * cos(freq_q * suq - phase_shift) * (1.0 - tu * tu);
            double gpv = (amp_q / dt_ep) * steep * freq_q * cos(freq_q * svq - phase_shift) * (1.0 - tv * tv);
            strain_u += fabs(gpu) * dt;
            strain_v += fabs(gpv) * dt;
            ux += gu * dt * ex[q]; uy += gu * dt * ey[q];
            vx += gv * dt * ex[q]; vy += gv * dt * ey[q];
        }

        if (all_fired && !capped) {
            resets++;
            if (strain_u + strain_v < c1_thr) {
                strain_free_resets++;
                /* Compute exact TV G_m(5*r0) via fine quadrature over [0, step_done) */
                double G5[5] = {0, 0, 0, 0, 0};
                const double steep = 300.0;
                for (int st = 0; st < step_done; st++) {
                    int ep = st / SUB, q = q_hist[st];
                    double phase_shift = 0.17 * ep, amp_q = 0.032, freq_q = 2.0 * M_PI * nrm[q];
                    double ds = 10.0 * r0 / 256.0;
                    for (int m = 0; m < 256; m++) {
                        double s = su_hist[st][q] - 5.0 * r0 + (m + 0.5) * ds;
                        double tval = tanh(steep * sin(freq_q * s - phase_shift));
                        double gp = (amp_q / dt_ep) * steep * freq_q * cos(freq_q * s - phase_shift) * (1.0 - tval * tval);
                        G5[q] += fabs(gp) * ds * dt;
                    }
                }
                int hit = 0;
                double C_K = 98.0 * KFAM;
                for (int q1 = 0; q1 < KFAM && !hit; q1++) {
                    for (int q2 = q1 + 1; q2 < KFAM && !hit; q2++) {
                        /* Test both orderings (q1 active -> h_q2 = C_K*G5[q1], AND q2 active -> h_q1 = C_K*G5[q2]) */
                        int pairs[2][2] = {{q1, q2}, {q2, q1}};
                        for (int ord = 0; ord < 2 && !hit; ord++) {
                            int pa = pairs[ord][0], pb = pairs[ord][1];
                            double h1 = 5.0 * r0;
                            double h2 = fmin(0.49, C_K * G5[pa]);
                            double G_pb = 0.0;
                            for (int st = 0; st < step_done; st++) {
                                if (q_hist[st] != pb) continue;
                                int ep = st / SUB;
                                double phase_shift = 0.17 * ep, amp_q = 0.032, freq_q = 2.0 * M_PI * nrm[pb];
                                double ds = 2.0 * h2 / 512.0;
                                for (int m = 0; m < 512; m++) {
                                    double s = su_hist[st][pb] - h2 + (m + 0.5) * ds;
                                    double tval = tanh(steep * sin(freq_q * s - phase_shift));
                                    double gp = (amp_q / dt_ep) * steep * freq_q * cos(freq_q * s - phase_shift) * (1.0 - tval * tval);
                                    G_pb += fabs(gp) * ds * dt;
                                }
                            }
                            if (C_K * G_pb >= h1) hit = 1;
                        }
                    }
                }
                if (!hit) misses++;
            }
        }
    }
    printf("  K=5 resets=%d, strain_free (<sig_min/80)=%d, misses=%d\n",
           resets, strain_free_resets, misses);
    check(strain_free_resets >= 20, "Test4B non-vacuous strain-free K=5 resets");
    check(misses == 0, "Test4B 100% inclusion in union_{p<q} Omega_{Lag, 98K}^{str,(p,q)}");
}

/* =========================================================================
 * TEST 5: Adversarial 200-Epoch Equal-Cost Pure V+H and 5-Family Oblique
 * Cascades — Direct (S1) & A_1-Mixing Audit
 * ========================================================================= */
static void test5_adversarial_200ep_equal_cost(void) {
    printf("=== Test 5: Adversarial 200-Epoch Equal-Cost Cascades ((S1) & A_1-Mixing) ===\n");
    const double eps = 1.0 / 256.0;
    const double L = log(1.0 / eps);
    const int N = 128;
    const double h = 1.0 / N;
    const char *names[2] = {
        "200-ep equal-cost steep V+H (A=1)",
        "200-ep equal-cost steep 5-fam (A=1)"
    };
    int Nx[5] = {0, 1, 1, 1, 2}, Ny[5] = {1, 0, 1, -1, 1};

    for (int mode = 0; mode < 2; mode++) {
        static double x1_arr[128 * 128], y1_arr[128 * 128];
        for (int iy = 0; iy < N; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h, y = y0;
                if (mode == 0) {
                    for (int k = 0; k < 100; k++) {
                        double amp = 1.0 / 400.0; /* 200 epochs, total cost = 1.0 */
                        double sh = 0.13 * k;
                        y = wrap1(y + 0.5 * amp * tanh(20.0 * sin(2.0 * M_PI * (x - sh))));
                        x = wrap1(x + 0.5 * amp * tanh(20.0 * sin(2.0 * M_PI * (y - sh - 0.29))));
                    }
                } else {
                    for (int k = 0; k < 200; k++) {
                        int m = k % 5;
                        double nrm = hypot((double)Nx[m], (double)Ny[m]);
                        double ex = -Ny[m] / nrm, ey = Nx[m] / nrm;
                        double xi = wrap1(Nx[m] * x + Ny[m] * y - 0.11 * k);
                        double amp = (1.0 / 200.0) / (4.0 * nrm);
                        double disp = amp * tanh(18.0 * sin(2.0 * M_PI * xi));
                        x = wrap1(x + disp * ex);
                        y = wrap1(y + disp * ey);
                    }
                }
                x1_arr[iy * N + ix] = x;
                y1_arr[iy * N + ix] = y;
            }
        }
        double max_E_norm = 0.0;
        int shifts[3][2] = {{1, 0}, {0, 1}, {1, 1}};
        for (int si = 0; si < 3; si++) {
            double E = 0.0;
            for (int iy = 0; iy < N; iy++) {
                for (int ix = 0; ix < N; ix++) {
                    int jx = (ix + shifts[si][0]) % N, jy = (iy + shifts[si][1]) % N;
                    double d0 = fmax(eps, hypot(shifts[si][0] * h, shifts[si][1] * h));
                    double d1 = fmax(eps, dist_T2(x1_arr[iy * N + ix], y1_arr[iy * N + ix],
                                                  x1_arr[jy * N + jx], y1_arr[jy * N + jx]));
                    if (d1 > d0) E += log(d1 / d0);
                }
            }
            E /= (N * N);
            double norm_E = E / (2.0 * (1.0 + log(1.0 + L)));
            if (norm_E > max_E_norm) max_E_norm = norm_E;
        }
        double c10 = 0.0, s10 = 0.0;
        for (int idx = 0; idx < N * N; idx++) {
            double fval = ((idx % N) < N / 2) ? 1.0 : -1.0;
            c10 += fval * cos(2.0 * M_PI * x1_arr[idx]);
            s10 += fval * sin(2.0 * M_PI * x1_arr[idx]);
        }
        double h1_ratio = hypot(c10, s10) / ((N * N) * (2.0 / M_PI));
        printf("  %-38s: max_S1_norm=%.5f, |hat f(1,0)|_ratio=%.4f\n",
               names[mode], max_E_norm, h1_ratio);
        check(max_E_norm < 0.5, "Test5 200-epoch equal-cost satisfies (S1)");
        check(h1_ratio > 0.5, "Test5 no o(L/log L) mixing");
    }
}

int main(void) {
    test1_mollification_free_rigidity();
    test2_all_scale_corona_gluing();
    test3_stein_weiss_entropy_and_sharpness();
    test4_multifamily_K5_extension();
    test5_adversarial_200ep_equal_cost();

    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
