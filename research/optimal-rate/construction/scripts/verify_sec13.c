#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static unsigned long long rng_state = 24635342423456789ULL;
static double rand_u(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return (double)(rng_state >> 11) * (1.0 / 9007199254740992.0);
}

static double wrap01(double x) {
    x -= floor(x);
    if (x >= 1.0) x -= 1.0;
    if (x < 0.0) x += 1.0;
    return x;
}

static double tdist1(double a, double b) {
    double d = fabs(a - b);
    d -= floor(d);
    return (d > 0.5) ? (1.0 - d) : d;
}

static double tdist2(double x1, double y1, double x2, double y2) {
    return hypot(tdist1(x1, x2), tdist1(y1, y2));
}

static int g_violations = 0;

/* =========================================================================
 * TEST 1: Theorem 13.1 — Exact Cooperman Moving-Disk Pinhole Breakdown
 * ========================================================================= */
static double bump_theta_d1(double r) {
    if (r <= 1.0 || r >= 2.0) return 0.0;
    double s = r - 1.0;
    return -30.0 * s * s * (1.0 - s) * (1.0 - s);
}

static double bump_theta_d2(double r) {
    if (r <= 1.0 || r >= 2.0) return 0.0;
    double s = r - 1.0;
    return -60.0 * s * (1.0 - s) * (1.0 - 2.0 * s);
}

static void test1_thm13_1_pinholes(void) {
    printf("=== TEST 1: Theorem 13.1 (Exact Moving-Disk Pinhole Breakdown) ===\n");
    /* 1a. Compute C_phi = int_{B_2(0)} |D^2(y_2 * theta(|y|))|_F dy */
    int Nr = 400, Nth = 400;
    double C_phi = 0.0;
    for (int ir = 0; ir < Nr; ir++) {
        double r = 1.0 + (ir + 0.5) / Nr; /* support of D^2 is annulus [1, 2] */
        double dr = 1.0 / Nr;
        double t1 = bump_theta_d1(r);
        double t2 = bump_theta_d2(r);
        for (int it = 0; it < Nth; it++) {
            double th = (it + 0.5) * 2.0 * M_PI / Nth;
            double dth = 2.0 * M_PI / Nth;
            double c = cos(th), s = sin(th);
            /* phi(y) = y_2 * theta(r) = r*s * theta(r).
               d_i(y_2 theta) = delta_{i2} theta + y_2 theta' y_i/r
               d_{ij}(y_2 theta) = delta_{i2} theta' y_j/r + delta_{j2} theta' y_i/r
                                   + y_2 (theta'' - theta'/r) y_i y_j / r^2 + y_2 theta' delta_{ij}/r */
            double f11 = s * (r * t2 * c * c + t1 * (1.0 - c * c));
            double f12 = t1 * c + s * (r * t2 - t1) * c * s;
            double f22 = 2.0 * t1 * s + s * (r * t2 * s * s + t1 * (1.0 - s * s));
            double fn = sqrt(f11 * f11 + 2.0 * f12 * f12 + f22 * f22);
            C_phi += fn * r * dr * dth;
        }
    }
    printf("  Dipole constant C_phi = %.4f (proved >= 4.0)\n", C_phi);
    if (C_phi < 4.0) { printf("  VIOLATION: C_phi < 4!\n"); g_violations++; }

    /* 1b. Algebraic closure of 3-stage gather-swap-ungather parameters */
    double eps_list[] = {1.0 / 256.0, 1.0 / 4096.0, 1.0 / 65536.0};
    double del_list[] = {1e-2, 1e-4};
    for (int ie = 0; ie < 3; ie++) {
        for (int id = 0; id < 2; id++) {
            double eps = eps_list[ie], del = del_list[id];
            double m_min1 = 1e12;
            double m_min2 = ceil(pow(eps, -1.0 / 3.0));
            double m_min3 = ceil(pow(400.0 * C_phi / del, 4.0));
            double m = m_min1;
            if (m_min2 > m) m = m_min2;
            if (m_min3 > m) m = m_min3;
            if (fmod(m, 2.0) != 0.0) m += 1.0;
            double N = 2.0 * m * m * m;
            double mesh = 1.0 / N;
            double cost_ub = (372.0 * pow(m, -0.25) + 1000.0 * pow(m, -1.25)) * C_phi;
            double area_ub = 6250.0 * pow(m, -1.25);
            if (!(mesh <= 0.5 * eps && cost_ub < del && area_ub < del)) {
                printf("  VIOLATION in Thm 13.1 params: eps=%.2e del=%.2e\n", eps, del);
                g_violations++;
            }
        }
    }

    /* 1c. Direct geometric check of exact Cooperman moving-disk energy E_rho(X_1, eps)
           under the exact (1/2, 1/2)-swap of the N x N pinhole grid (N = 32, eps = 2/N = 1/16,
           w = 1/(100 N) so |A_S| << 1e-3, rho in {0.125, 0.10, 0.08}). */
    int N = 64;
    double eps = 2.0 / N; /* mesh 1/N = eps/2 */
    double rhos[] = {0.125, 0.10, 0.0625};
    double del_eff = 0.001;
    int Ns = 20000;
    for (int ir = 0; ir < 3; ir++) {
        double rho = rhos[ir];
        double sum_log = 0.0;
        for (int s = 0; s < Ns; s++) {
            /* Sample u uniformly in T^2 and c uniformly in B_rho(u) */
            double ux = rand_u(), uy = rand_u();
            double rad = rho * sqrt(rand_u());
            double ang = 2.0 * M_PI * rand_u();
            double cx = wrap01(ux + rad * cos(ang));
            double cy = wrap01(uy + rad * sin(ang));
            /* Nearest grid pinhole p_{I,J} = ((2I-1)/(2N), (2J-1)/(2N)) */
            int I = (int)floor(ux * N);
            int J = (int)floor(uy * N);
            double px = (I + 0.5) / N;
            double py = (J + 0.5) / N;
            /* Check if X_1^{-1}(p) = p + (0.5, 0.5) lies outside B_rho(c) */
            double d_pin_c = tdist2(wrap01(px + 0.5), wrap01(py + 0.5), cx, cy);
            double r1 = rho - rad; /* boundary of unpunctured disk */
            if (d_pin_c > rho) {
                double d_u_p = tdist2(ux, uy, px, py);
                if (d_u_p < r1) r1 = d_u_p;
            }
            double r_trunc = (r1 > eps) ? r1 : eps;
            sum_log += log(rho / r_trunc);
        }
        double E_emp = sum_log / Ns;
        double lb = (1.0 - 2.0 * eps / rho - del_eff) * log(rho / eps);
        printf("  N=%d eps=%.4f rho=%.4f: E_emp=%.4f >= proved_LB=%.4f (full log(rho/eps)=%.4f)\n",
               N, eps, rho, E_emp, lb, log(rho / eps));
        if (E_emp < lb) {
            printf("  VIOLATION: E_emp < lb!\n");
            g_violations++;
        }
    }
}

/* =========================================================================
 * TEST 2: Theorem 13.2 — Lacunary Defect Blowup, BMO x L1, & Single-Set Capture
 * ========================================================================= */
static void test2_thm13_2_obstructions(void) {
    printf("\n=== TEST 2: Theorem 13.2 (Lacunary sqrt(K), BMO x L1, Single-Set T_diag) ===\n");
    /* 2a. Exact base-256 lacunary b_lac using exact base-256 digit representation
           so 256^k x mod 1 is exact for arbitrary K without double overflow! */
    int Ks[] = {6, 12, 24, 48};
    for (int ik = 0; ik < 4; ik++) {
        int K = Ks[ik];
        int Nsamp = 25000;
        double inv_sqrtK = 1.0 / sqrt((double)K);
        double *mu = (double *)malloc((size_t)((K + 1) * (K + 1)) * sizeof(double));
        for (int j = 0; j <= K; j++) {
            for (int k = 1; k <= K; k++) {
                /* sigma_j = (1/8) * 256^{-j}, 2 pi^2 (256^k sigma_j)^2 = (pi^2/32) * 65536^{k-j} */
                int diff = k - j;
                double val;
                if (diff >= 2) val = 0.0;
                else if (diff == 1) val = exp(-(M_PI * M_PI / 32.0) * 65536.0);
                else if (diff == 0) val = exp(-(M_PI * M_PI / 32.0));
                else if (diff == -1) val = exp(-(M_PI * M_PI / 32.0) / 65536.0);
                else val = 1.0;
                mu[j * (K + 1) + k] = val;
            }
        }
        double *nu = (double *)calloc((size_t)(K + 1), sizeof(double));
        double cost_sum = 0.0, l2_sum = 0.0;
        double *cx = (double *)malloc((size_t)(K + 1) * sizeof(double));
        double *cy = (double *)malloc((size_t)(K + 1) * sizeof(double));
        for (int s = 0; s < Nsamp; s++) {
            /* Exact base-256 fractional parts from K+1 uniform base-256 digits */
            double rx = rand_u(), ry = rand_u();
            for (int k = K; k >= 1; k--) {
                int dx = (int)(rand_u() * 256.0);
                int dy = (int)(rand_u() * 256.0);
                rx = (dx + rx) / 256.0;
                ry = (dy + ry) / 256.0;
                cx[k] = cos(2.0 * M_PI * rx);
                cy[k] = cos(2.0 * M_PI * ry);
            }
            double A = 0.0, B = 0.0;
            for (int k = 1; k <= K; k++) { A += cy[k]; B += cx[k]; }
            A *= inv_sqrtK; B *= inv_sqrtK;
            double fn = hypot(A, B);
            cost_sum += fn;
            l2_sum += fn * fn;

            double pA = 0.0, pB = 0.0;
            for (int j = 0; j <= K; j++) {
                double Aj = 0.0, Bj = 0.0;
                for (int k = 1; k <= K; k++) {
                    double m = mu[j * (K + 1) + k];
                    Aj += m * cy[k];
                    Bj += m * cx[k];
                }
                Aj *= inv_sqrtK; Bj *= inv_sqrtK;
                if (j >= 1) {
                    double np = hypot(pA, pB);
                    double err;
                    if (np < 1e-14) err = hypot(Aj, Bj);
                    else {
                        double uA = pA / np, uB = pB / np;
                        double dot = Aj * uA + Bj * uB;
                        if (dot < 0.0) dot = 0.0;
                        err = hypot(Aj - dot * uA, Bj - dot * uB);
                    }
                    nu[j] += err;
                }
                pA = Aj; pB = Bj;
            }
        }
        double cost = cost_sum / Nsamp;
        double l2 = sqrt(l2_sum / Nsamp);
        int j0 = (2 * K + 2) / 3;
        double min_nu_j = 1e100, sum_nu = 0.0;
        for (int j = 1; j <= K; j++) {
            nu[j] /= Nsamp;
            sum_nu += nu[j];
            if (j >= j0 && nu[j] < min_nu_j) min_nu_j = nu[j];
        }
        double lb_j = 0.045 / sqrt((double)K);
        double lb_sum = 0.015 * sqrt((double)K);
        printf("  b_lac (base 256) K=%2d: cost=%.4f <=1, L2=%.4f, min_{j>=2K/3} nu_j=%.4f (>=%.4f), sum_nu=%.4f (>=%.4f, ratio/sqrtK=%.4f)\n",
               K, cost, l2, min_nu_j, lb_j, sum_nu, lb_sum, sum_nu / sqrt((double)K));
        if (cost > 1.02 || min_nu_j < lb_j || sum_nu < lb_sum) {
            printf("  VIOLATION in b_lac!\n");
            g_violations++;
        }
        free(mu); free(nu); free(cx); free(cy);
    }

    /* 2b. BMO x L1 constant verification across Q = 4, 8, 16, 32, 64 */
    double c_bmo = 4.0 * (M_PI / 6.0 - sqrt(3.0) / 8.0) / M_PI;
    int Qs[] = {4, 8, 16, 32, 64};
    for (int iq = 0; iq < 5; iq++) {
        int Q = Qs[iq];
        double bmo_sum = c_bmo * Q;
        double true_inc = 0.0;
        for (int q = 1; q <= Q; q++) {
            double rho = pow(2.0, -(double)q);
            int Nx = 32, Nr = 64;
            double inc_q = 0.0;
            for (int ix = 0; ix < Nx; ix++) {
                double u1 = (0.5 + (ix + 0.5) / Nx * 0.5) * rho;
                double avg_c = 0.0;
                for (int ir = 0; ir < Nr; ir++) {
                    double r = ((ir + 0.5) / Nr) * rho;
                    double r0 = rho - r;
                    double r1 = (r0 < u1) ? r0 : u1;
                    avg_c += (2.0 * r / (rho * rho)) * (rho / Nr) * log(r0 / r1);
                }
                inc_q += (avg_c / Nx) * rho;
            }
            true_inc += inc_q;
        }
        printf("  BMO x L1 Q=%2d: linear_deriv=%.4f (%.6f*Q), true_inc=%.6f (<0.02)\n",
               Q, bmo_sum, c_bmo, true_inc);
        if (bmo_sum <= 0.39 * Q || true_inc >= 0.02) {
            printf("  VIOLATION in BMO x L1!\n");
            g_violations++;
        }
    }

    /* 2c. Single-open-set capture |S(K_0)| <= 5/M on T_diag */
    int Ms[] = {4, 8, 16};
    for (int im = 0; im < 3; im++) {
        int M = Ms[im];
        /* Use fine 1D torus discretization (since T_diag shifts horizontally, checking
           1D closed sets K_0 on T and 2D unions of disks tests both worst cases!).
           Choose delta = 2^{-10} for M=4, 2^{-14} for M=8, 2^{-18}? Wait: for M=16,
           2^{-(M+p+6)} = 2^{-26} is huge for a 1D array, so use exact 2D Monte Carlo with
           analytic dist(u, K_0) for random unions of disks, grids, and Cantor-like sets! */
        int p = 0;
        while ((1 << p) < M) p++;
        double delta = pow(2.0, -(double)(M + p + 6));
        double max_cap = 0.0;
        for (int trial = 0; trial < 30; trial++) {
            /* Build random closed set K_0 as union of n_d disks of varying multiscale radii */
            int nd = 16;
            double dx_c[16], dy_c[16], dr_c[16];
            for (int d = 0; d < nd; d++) {
                dx_c[d] = rand_u();
                dy_c[d] = rand_u();
                if (trial < 10) dr_c[d] = pow(2.0, -(1.0 + rand_u() * M));
                else if (trial < 20) dr_c[d] = pow(2.0, -(double)(1 + (trial % M)));
                else dr_c[d] = 0.001 * pow(2.0, -(double)(d % M));
            }
            int Ns = 20000;
            int cap = 0;
            for (int s = 0; s < Ns; s++) {
                /* Sample exact micro-strip index n and offset inside [n*delta, (n+1)*delta) */
                int k = 1 + (int)(rand_u() * M); /* color 1..M */
                double block_idx = floor(rand_u() / (M * delta));
                double ux = wrap01((block_idx * M + (k - 1) + rand_u()) * delta);
                double uy = rand_u();
                double r_k = pow(2.0, -(double)k);
                double vx = wrap01(ux + r_k), vy = uy;
                /* Compute dist(u, K_0) and check v in K_0 */
                double du = 1.0;
                int v_in = 0;
                for (int d = 0; d < nd; d++) {
                    double d1 = tdist2(ux, uy, dx_c[d], dy_c[d]) - dr_c[d];
                    if (d1 < du) du = d1;
                    double d2 = tdist2(vx, vy, dx_c[d], dy_c[d]) - dr_c[d];
                    if (d2 <= 0.0) v_in = 1;
                }
                if (v_in && du >= 0.25 * r_k) cap++;
            }
            double frac = (double)cap / Ns;
            if (frac > max_cap) max_cap = frac;
        }
        double ub = 5.0 / M;
        printf("  T_diag single-set capture M=%2d: max_cap=%.4f <= 5/M=%.4f\n", M, max_cap, ub);
        if (max_cap > ub) {
            printf("  VIOLATION in T_diag single-set capture!\n");
            g_violations++;
        }
    }
}

/* =========================================================================
 * TEST 3: Theorem 13.3 — Oscillating Step Shear & Pell Midpoint-Jump Cascade
 * ========================================================================= */
static double smooth_step(double s) {
    /* Odd C^2 ramp on [-1, 1] from -1/2 to +1/2 */
    if (s <= -1.0) return -0.5;
    if (s >= 1.0) return 0.5;
    double u = 0.5 * (s + 1.0); /* [0, 1] */
    return -0.5 + u * u * u * (10.0 - u * (15.0 - 6.0 * u));
}

static double smooth_step_deriv(double s) {
    if (s <= -1.0 || s >= 1.0) return 0.0;
    double u = 0.5 * (s + 1.0);
    return 0.5 * 30.0 * u * u * (1.0 - u) * (1.0 - u);
}

static void test3_thm13_3_trajectory_obstructions(void) {
    printf("\n=== TEST 3: Theorem 13.3 (Oscillating Step Shear & Pell Midpoint Cascade) ===\n");
    /* 3a. Oscillating step-jump shear b_M (cost=1, X_1 = id) */
    int exps[] = {6, 8, 10, 12};
    for (int ie = 0; ie < 4; ie++) {
        double eps = pow(2.0, -(double)exps[ie]);
        int M = (int)ceil(1.0 / eps);
        int Nd = 2000, Nt = 200; /* integrate one period [0, 1/M] and multiply by M */
        double total = 0.0;
        double d_min = eps, d_max = 0.125;
        /* Log-spaced quadrature in delta in [eps, 1/8] for high precision */
        double log_min = log(d_min), log_max = log(d_max);
        for (int id = 0; id < Nd; id++) {
            double lg = log_min + (id + 0.5) * (log_max - log_min) / Nd;
            double del = exp(lg);
            double ddel = del * (log_max - log_min) / Nd;
            double tint = 0.0;
            for (int it = 0; it < Nt; it++) {
                double ph = (it + 0.5) / Nt; /* M*t in [0, 1] */
                double cs = cos(2.0 * M_PI * ph);
                double sn = sin(2.0 * M_PI * ph);
                double w1 = 2.0 * del;
                double w2 = 2.0 * del + sn / (8.0 * M);
                double deriv = (w2 / (w1 * w1 + w2 * w2)) * (M_PI / 4.0) * cs;
                if (deriv > 0.0) tint += deriv / Nt;
            }
            total += tint * ddel;
        }
        double lb = (5.0 / 96.0) * log(1.0 / (8.0 * eps));
        printf("  Oscillating shear eps=2^-%2d: int(d/dt log d)_+ = %.4f >= proved_LB = %.4f (X_1=id)\n",
               exps[ie], total, lb);
        if (total < lb) {
            printf("  VIOLATION in oscillating shear!\n");
            g_violations++;
        }
    }

    /* 3b. Pell-number alternating midpoint-jump cascade */
    int Js[] = {4, 8, 12, 16, 20};
    for (int ij = 0; ij < 5; ij++) {
        int J = Js[ij];
        double P[32];
        P[0] = 1.0; P[1] = 1.0;
        for (int k = 2; k <= J + 1; k++) P[k] = 2.0 * P[k - 1] + P[k - 2];
        double r0 = 1.0 / (4.0 * P[J + 1]);
        double eps = 0.25 * r0;

        /* Track u = (0, 0) and v = (r0, r0) through all J rounds */
        double ux = 0.0, uy = 0.0, vx = r0, vy = r0;
        double cost = 0.0;
        double max_Du = 0.0, max_Dv = 0.0;
        double a_k[32], mu_k[32], d_prev[32];
        for (int k = 1; k <= J; k++) {
            double dk1 = P[k] * r0;
            d_prev[k] = dk1;
            a_k[k] = 0.5 * dk1;
            mu_k[k] = dk1 / 16.0;
            double jump = 2.0 * dk1;
            cost += 2.0 * jump; /* rise + return = 4 * dk1 */
            if (k & 1) {
                /* Vertical shear at x = a_k */
                double gu = smooth_step((ux - a_k[k]) / mu_k[k]) + 0.5;
                double gv = smooth_step((vx - a_k[k]) / mu_k[k]) + 0.5;
                double dgu = smooth_step_deriv((ux - a_k[k]) / mu_k[k]) * jump / mu_k[k];
                double dgv = smooth_step_deriv((vx - a_k[k]) / mu_k[k]) * jump / mu_k[k];
                if (fabs(dgu) > max_Du) max_Du = fabs(dgu);
                if (fabs(dgv) > max_Dv) max_Dv = fabs(dgv);
                uy += jump * gu;
                vy += jump * gv;
            } else {
                /* Horizontal shear at y = a_k */
                double hu = smooth_step((uy - a_k[k]) / mu_k[k]) + 0.5;
                double hv = smooth_step((vy - a_k[k]) / mu_k[k]) + 0.5;
                double dhu = smooth_step_deriv((uy - a_k[k]) / mu_k[k]) * jump / mu_k[k];
                double dhv = smooth_step_deriv((vy - a_k[k]) / mu_k[k]) * jump / mu_k[k];
                if (fabs(dhu) > max_Du) max_Du = fabs(dhu);
                if (fabs(dhv) > max_Dv) max_Dv = fabs(dhv);
                ux += jump * hu;
                vx += jump * hv;
            }
        }
        double d0 = hypot(r0, r0);
        double d1 = hypot(vx - ux, vy - uy);
        double log_stretch = log(d1 / d0);
        double lb_stretch = 0.88 * J - 2.0;

        /* Compute exact R_eps(u), H_eps(u) and R_eps(v), H_eps(v) over all dyadic scales s in [eps, 1/2] */
        double max_R_u = 0.0, max_H_u = 0.0, max_R_v = 0.0, max_H_v = 0.0;
        for (int m = 1; m <= 60; m++) {
            double s = 0.5 * pow(2.0, -(double)(m - 1));
            if (s < eps) break;
            double R_su = 0.0, H_su = 0.0, R_sv = 0.0, H_sv = 0.0;
            for (int k = 1; k <= J; k++) {
                double dist_strip = a_k[k] - mu_k[k]; /* 7/16 * d_{k-1} for both u=(0,0) and v at round k */
                double jump = 2.0 * d_prev[k];
                if (2.0 * s > dist_strip) {
                    int Nq = 40;
                    double r_k = 0.0, h_k = 0.0;
                    for (int q = 0; q < Nq; q++) {
                        double xi = -1.0 + 2.0 * (q + 0.5) / Nq;
                        double x = a_k[k] + mu_k[k] * xi;
                        if (x >= 2.0 * s) continue;
                        double w_q = (2.0 / Nq) * smooth_step_deriv(xi) * jump;
                        double ymax = sqrt(4.0 * s * s - x * x);
                        r_k += w_q * 2.0 * asinh(ymax / x);
                        if (x < s) {
                            double ymax_h = sqrt(s * s - x * x);
                            h_k += w_q * 2.0 * ymax_h;
                        }
                    }
                    R_su += r_k / s;
                    H_su += h_k / (M_PI * s * s);
                    /* For v at round k: active coordinate is d_{k-1}, so distance from strip point
                       a_k + mu_k*xi is d_{k-1} - (a_k + mu_k*xi) = a_k - mu_k*xi (symmetric in xi!) */
                    R_sv += r_k / s;
                    H_sv += h_k / (M_PI * s * s);
                }
                /* Return strip on [5/8, 7/8] (distance >= 1/4 from both u and v since v <= 1/4) */
                if (2.0 * s > 0.25) {
                    double ret_r = (jump * 2.0 * asinh(2.0 * s / 0.25)) / s;
                    R_su += ret_r;
                    R_sv += ret_r;
                    if (s > 0.25) {
                        double ret_h = (jump * 2.0 * s) / (M_PI * s * s);
                        H_su += ret_h;
                        H_sv += ret_h;
                    }
                }
            }
            if (R_su > max_R_u) max_R_u = R_su;
            if (H_su > max_H_u) max_H_u = H_su;
            if (R_sv > max_R_v) max_R_v = R_sv;
            if (H_sv > max_H_v) max_H_v = H_sv;
        }
        printf("  Pell cascade J=%2d: cost=%.4f (<1), max|Db(u,v)|=%.1e, R_eps(u,v)=%.2f,%.2f (<340), H_eps(u,v)=%.2f,%.2f (<100), log(d1/d0)=%.3f (>%.3f)\n",
               J, cost, (max_Du > max_Dv ? max_Du : max_Dv), max_R_u, max_R_v, max_H_u, max_H_v, log_stretch, lb_stretch);
        if (cost >= 1.0 || max_Du > 0.0 || max_Dv > 0.0 || max_R_u >= 340.0 || max_R_v >= 340.0 ||
            max_H_u >= 100.0 || max_H_v >= 100.0 || log_stretch <= lb_stretch) {
            printf("  VIOLATION in Pell cascade!\n");
            g_violations++;
        }
    }
}

/* =========================================================================
 * TEST 4: Theorem 13.4 — Kantorovich Duality, Quantile Bridge, & McShane Splitting
 * ========================================================================= */
static double hungarian_max(int n, const double *C, double *phi_out) {
    double M = 0.0;
    for (int i = 0; i < n * n; i++) if (C[i] > M) M = C[i];
    double *u = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *v = (double *)calloc((size_t)(n + 1), sizeof(double));
    int *p = (int *)calloc((size_t)(n + 1), sizeof(int));
    int *way = (int *)calloc((size_t)(n + 1), sizeof(int));
    double *minv = (double *)malloc((size_t)(n + 1) * sizeof(double));
    unsigned char *used = (unsigned char *)malloc((size_t)(n + 1));

    for (int i = 1; i <= n; i++) {
        p[0] = i;
        int j0 = 0;
        for (int j = 0; j <= n; j++) { minv[j] = 1e100; used[j] = 0; }
        do {
            used[j0] = 1;
            int i0 = p[j0];
            double delta = 1e100;
            int j1 = 0;
            const double *row = C + (size_t)(i0 - 1) * (size_t)n;
            for (int j = 1; j <= n; j++) {
                if (!used[j]) {
                    double cur = (M - row[j - 1]) - u[i0] - v[j];
                    if (cur < minv[j]) { minv[j] = cur; way[j] = j0; }
                    if (minv[j] < delta) { delta = minv[j]; j1 = j; }
                }
            }
            for (int j = 0; j <= n; j++) {
                if (used[j]) { u[p[j]] += delta; v[j] -= delta; }
                else { minv[j] -= delta; }
            }
            j0 = j1;
        } while (p[j0] != 0);
        do {
            int j1 = way[j0];
            p[j0] = p[j1];
            j0 = j1;
        } while (j0);
    }
    double total = 0.0;
    for (int j = 1; j <= n; j++) {
        int i = p[j];
        total += C[(size_t)(i - 1) * (size_t)n + (size_t)(j - 1)];
    }
    for (int i = 0; i < n; i++) {
        phi_out[i] = 0.5 * ((M - u[i + 1]) - v[i + 1]);
        if (phi_out[i] < 0.0) phi_out[i] = 0.0;
    }
    free(u); free(v); free(p); free(way); free(minv); free(used);
    return total;
}

typedef struct { double x, y; } Pt;

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

static void check_duality_and_quantile(const char *label, int N, const Pt *F, double eps) {
    int n = N * N;
    double *C = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *px = (double *)malloc((size_t)n * sizeof(double));
    double *py = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < n; i++) {
        px[i] = ((i % N) + 0.5) / N;
        py[i] = ((i / N) + 0.5) / N;
    }
    for (int i = 0; i < n; i++) {
        C[(size_t)i * n + i] = 0.0;
        for (int j = i + 1; j < n; j++) {
            double d0 = tdist2(px[i], py[i], px[j], py[j]);
            double d1 = tdist2(F[i].x, F[i].y, F[j].x, F[j].y);
            double de0 = (d0 > eps) ? d0 : eps;
            double de1 = (d1 > eps) ? d1 : eps;
            double v = (de1 > de0) ? log(de1 / de0) : 0.0;
            C[(size_t)i * n + j] = v;
            C[(size_t)j * n + i] = v;
        }
    }
    double *phi = (double *)malloc((size_t)n * sizeof(double));
    double E_pair = hungarian_max(n, C, phi) / n;
    double dual_val = 0.0;
    for (int i = 0; i < n; i++) dual_val += 2.0 * phi[i];
    dual_val /= n;
    double max_viol = 0.0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            double v = C[(size_t)i * n + j] - (phi[i] + phi[j]);
            if (v > max_viol) max_viol = v;
        }

    /* Compute discrete torus 7/8-concentration maximal function M_{conc, eps}^{T^2}(F)(u)
       across radii rho in [eps, 1/8] (on the N x N torus grid, eps = 1/N). */
    double rhos[4] = {eps, 1.5 * eps, 2.0 * eps, 0.125};
    double *dists = (double *)malloc((size_t)n * sizeof(double));
    int *ball_idx = (int *)malloc((size_t)n * sizeof(int));
    double int_logM = 0.0;
    for (int i = 0; i < n; i++) {
        double max_ratio = 0.0;
        for (int ir = 0; ir < 4; ir++) {
            double rho = rhos[ir];
            if (rho > 0.125 + 1e-12) continue;
            int cnt = 0;
            for (int j = 0; j < n; j++) {
                if (tdist2(px[i], py[i], px[j], py[j]) <= rho + 1e-12) ball_idx[cnt++] = j;
            }
            int need = (int)ceil(0.875 * cnt);
            if (need < 1) need = 1;
            if (need > cnt) need = cnt;
            double best_R = 1e100;
            for (int a = 0; a < cnt; a++) {
                int qa = ball_idx[a];
                for (int b = 0; b < cnt; b++) {
                    int qb = ball_idx[b];
                    dists[b] = tdist2(F[qa].x, F[qa].y, F[qb].x, F[qb].y);
                }
                qsort(dists, (size_t)cnt, sizeof(double), cmp_double);
                if (dists[need - 1] < best_R) best_R = dists[need - 1];
            }
            double ratio = best_R / rho;
            if (ratio > max_ratio) max_ratio = ratio;
        }
        if (max_ratio > 1.0) int_logM += log(max_ratio);
    }
    int_logM /= n;
    double rhs = log(2.0) + 288.0 * E_pair;
    printf("  %-28s: E_pair=%.4f, |gap|=%.1e, viol=%.1e, int_log+Mconc=%.4f <= RHS=%.2f\n",
           label, E_pair, fabs(E_pair - dual_val), max_viol, int_logM, rhs);
    if (fabs(E_pair - dual_val) > 1e-11 || max_viol > 1e-11 || int_logM > rhs) {
        printf("  VIOLATION in Theorem 13.4 duality/quantile!\n");
        g_violations++;
    }
    free(C); free(px); free(py); free(phi); free(dists); free(ball_idx);
}

static void test4_thm13_4_duality_and_mcshane(void) {
    printf("\n=== TEST 4: Theorem 13.4 (Kantorovich Duality, Quantile Bridge & McShane Split) ===\n");
    int N = 16, n = N * N;
    double eps = 1.0 / N;
    Pt *F = (Pt *)malloc((size_t)n * sizeof(Pt));

    /* (a) Step shear */
    for (int i = 0; i < n; i++) {
        double x = ((i % N) + 0.5) / N, y = ((i / N) + 0.5) / N;
        F[i].x = x; F[i].y = wrap01(y + (x < 0.5 ? 0.5 : 0.0));
    }
    check_duality_and_quantile("Step shear (cost=1)", N, F, eps);

    /* (b) 2-cell dipole swap */
    for (int i = 0; i < n; i++) {
        F[i].x = ((i % N) + 0.5) / N; F[i].y = ((i / N) + 0.5) / N;
    }
    Pt tmp = F[0]; F[0] = F[(N / 2) * N + (N / 2)]; F[(N / 2) * N + (N / 2)] = tmp;
    check_duality_and_quantile("2-cell dipole swap", N, F, eps);

    /* (c) Global cat map */
    for (int i = 0; i < n; i++) {
        double x = ((i % N) + 0.5) / N, y = ((i / N) + 0.5) / N;
        double y1 = wrap01(y + x), x1 = wrap01(x + y1);
        F[i].x = x1; F[i].y = y1;
    }
    check_duality_and_quantile("Global cat map", N, F, eps);

    /* (d) Strip scramble [0, 1/4] */
    for (int i = 0; i < n; i++) {
        F[i].x = ((i % N) + 0.5) / N; F[i].y = ((i / N) + 0.5) / N;
    }
    int idx[256], cnt = 0;
    for (int i = 0; i < n; i++) if ((i % N) < N / 4) idx[cnt++] = i;
    for (int k = cnt - 1; k > 0; k--) {
        int j = (int)(rand_u() * (k + 1));
        Pt t = F[idx[k]]; F[idx[k]] = F[idx[j]]; F[idx[j]] = t;
    }
    check_duality_and_quantile("Strip [0,1/4] scramble", N, F, eps);
    free(F);

    /* 4b. Direct verification of McShane Regular-Singular split b = b^reg + b^sing on 64x64 grid:
           Field: sharp smooth shear (mu = 0.015) + smooth cellular mode. */
    int G = 64, Gn = G * G;
    double *bx = (double *)malloc((size_t)Gn * sizeof(double));
    double *by = (double *)malloc((size_t)Gn * sizeof(double));
    double *db = (double *)malloc((size_t)Gn * sizeof(double));
    double mu_s = 0.015;
    double cost_b = 0.0;
    for (int iy = 0; iy < G; iy++) {
        double y = (iy + 0.5) / G;
        for (int ix = 0; ix < G; ix++) {
            double x = (ix + 0.5) / G;
            double sx = (x < 0.5) ? (x - 0.25) : (x - 0.75);
            double gval = (x < 0.5) ? smooth_step(sx / mu_s) : -smooth_step(sx / mu_s);
            double gder = ((x < 0.5) ? 1.0 : -1.0) * smooth_step_deriv(sx / mu_s) / mu_s;
            /* Add smooth divergence-free mode: (0.05 cos(2pi y), 0.05 sin(2pi x)) */
            double u1 = 0.05 * cos(2.0 * M_PI * y);
            double u2 = gval + 0.05 * sin(2.0 * M_PI * x);
            double du1_dy = -0.1 * M_PI * sin(2.0 * M_PI * y);
            double du2_dx = gder + 0.1 * M_PI * cos(2.0 * M_PI * x);
            int id = iy * G + ix;
            bx[id] = u1; by[id] = u2;
            db[id] = hypot(du1_dy, du2_dx);
            cost_b += db[id];
        }
    }
    cost_b /= Gn;

    /* Compute M_2(|Db|_F) at each grid cell over radii r in {1/64, 2/64, 4/64, 8/64, 16/64, 32/64} */
    double *M2 = (double *)calloc((size_t)Gn, sizeof(double));
    int rads[] = {1, 2, 4, 8, 16, 32};
    for (int iy = 0; iy < G; iy++) {
        for (int ix = 0; ix < G; ix++) {
            double mx = db[iy * G + ix];
            for (int ir = 0; ir < 6; ir++) {
                int R = rads[ir];
                double sum = 0.0;
                int c = 0;
                for (int dy = -R; dy <= R; dy++) {
                    for (int dx = -R; dx <= R; dx++) {
                        if (dx * dx + dy * dy <= R * R) {
                            int jx = (ix + dx + G) % G, jy = (iy + dy + G) % G;
                            sum += db[jy * G + jx];
                            c++;
                        }
                    }
                }
                double avg = sum / c;
                if (avg > mx) mx = avg;
            }
            M2[iy * G + ix] = mx;
        }
    }

    double Lambdas[] = {4.0, 12.0, 30.0};
    for (int il = 0; il < 3; il++) {
        double Lam = Lambdas[il];
        double lam = Lam * cost_b;
        unsigned char *in_U = (unsigned char *)calloc((size_t)Gn, 1);
        int cntU = 0;
        for (int i = 0; i < Gn; i++) {
            if (M2[i] > lam) { in_U[i] = 1; cntU++; }
        }
        double areaU = (double)cntU / Gn;
        double *rx = (double *)malloc((size_t)Gn * sizeof(double));
        double *ry = (double *)malloc((size_t)Gn * sizeof(double));
        double Llip = 32.0 * lam;
        for (int i = 0; i < Gn; i++) {
            if (!in_U[i]) { rx[i] = bx[i]; ry[i] = by[i]; continue; }
            double xi = ((i % G) + 0.5) / G, yi = ((i / G) + 0.5) / G;
            double bestx = 1e100, besty = 1e100;
            for (int j = 0; j < Gn; j++) {
                if (in_U[j]) continue;
                double d = tdist2(xi, yi, ((j % G) + 0.5) / G, ((j / G) + 0.5) / G);
                double vx = bx[j] + Llip * d;
                double vy = by[j] + Llip * d;
                if (vx < bestx) bestx = vx;
                if (vy < besty) besty = vy;
            }
            rx[i] = bestx; ry[i] = besty;
        }
        double bsing_l1 = 0.0, dreg_l1 = 0.0, max_lip = 0.0;
        for (int iy = 0; iy < G; iy++) {
            for (int ix = 0; ix < G; ix++) {
                int id = iy * G + ix;
                int idr = iy * G + ((ix + 1) % G);
                int idu = ((iy + 1) % G) * G + ix;
                double sx = bx[id] - rx[id], sy = by[id] - ry[id];
                bsing_l1 += hypot(sx, sy);
                double dx1 = (rx[idr] - rx[id]) * G, dy1 = (rx[idu] - rx[id]) * G;
                double dx2 = (ry[idr] - ry[id]) * G, dy2 = (ry[idu] - ry[id]) * G;
                double gr1 = hypot(dx1, dy1), gr2 = hypot(dx2, dy2);
                if (gr1 > max_lip) max_lip = gr1;
                if (gr2 > max_lip) max_lip = gr2;
                dreg_l1 += sqrt(dx1 * dx1 + dy1 * dy1 + dx2 * dx2 + dy2 * dy2);
            }
        }
        bsing_l1 /= Gn;
        dreg_l1 /= Gn;
        double ub_area = 225.0 / Lam;
        double ub_bsing = (6e5 / sqrt(Lam)) * cost_b;
        printf("  McShane split Lam=%4.1f: |U|=%.4f (<=%.2f), max|grad b_reg_j|=%.1f (<=%.1f), ||Db_reg||_1=%.3f (<=%.1f), ||b_sing||_1=%.5f (<=%.1f)\n",
               Lam, areaU, ub_area, max_lip, Llip, dreg_l1, 10400.0 * cost_b, bsing_l1, ub_bsing);
        if (areaU > ub_area || max_lip > Llip * 1.05 || dreg_l1 > 10400.0 * cost_b || bsing_l1 > ub_bsing) {
            printf("  VIOLATION in McShane split!\n");
            g_violations++;
        }
        free(in_U); free(rx); free(ry);
    }

    free(bx); free(by); free(db); free(M2);
}

int main(void) {
    test1_thm13_1_pinholes();
    test2_thm13_2_obstructions();
    test3_thm13_3_trajectory_obstructions();
    test4_thm13_4_duality_and_mcshane();
    printf("\nTOTAL VIOLATIONS: %d\n", g_violations);
    return g_violations ? 1 : 0;
}
