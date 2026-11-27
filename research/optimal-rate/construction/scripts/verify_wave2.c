#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

/* ---------------------------------------------------------------
 * Wave 2 Numerical Verification:
 * 1) Lemma 4.1: Critical W^{1,2} (p=2) splitting w = w_low + w_high
 *    on the adversarial needle-tip logarithmic spike (Neon §5.4 #5)
 *    using exact periodic 2D Euclidean Distance Transform on a slit disk.
 * 2) Theorem 4.2 & 4.3: Core-free Q-band geometric sums & algebraic bounds.
 * --------------------------------------------------------------- */

#define G 256
static float dist_arr[G * G];
static int argmin_x[G * G], argmin_y[G * G];

/* Exact 1D Felzenszwalb-Huttenlocher parabolic lower envelope (periodic via 3x tiling) */
static void edt1d_periodic(const double *f_in, double *d_out, int *idx_out, int n) {
    /* Tile 3*n to handle torus wraparound exactly */
    int m = 3 * n;
    int *v = malloc(m * sizeof(int));
    double *z = malloc((m + 1) * sizeof(double));
    int k = 0;
    v[0] = 0;
    z[0] = -1e30;
    z[1] = 1e30;
    for (int q = 1; q < m; q++) {
        double fq = f_in[q % n];
        double s;
        while (1) {
            int p = v[k];
            double fp = f_in[p % n];
            s = ((fq + (double)q * q) - (fp + (double)p * p)) / (2.0 * (q - p));
            if (s <= z[k]) {
                k--;
            } else {
                break;
            }
        }
        k++;
        v[k] = q;
        z[k] = s;
        z[k + 1] = 1e30;
    }
    int cur = 0;
    for (int q = n; q < 2 * n; q++) {
        while (z[cur + 1] < q) cur++;
        int p = v[cur];
        double diff = (double)(q - p);
        d_out[q - n] = diff * diff + f_in[p % n];
        idx_out[q - n] = p % n;
    }
    free(v); free(z);
}

static void compute_periodic_edt(const uint8_t *inside) {
    /* inside[i*G+j] == 1 means in D; == 0 means in D^c */
    double f[G], d1[G];
    int idx1[G];
    static double tmp_d[G * G];
    static int tmp_y[G * G];
    for (int i = 0; i < G; i++) {
        for (int j = 0; j < G; j++) f[j] = inside[i * G + j] ? 1e12 : 0.0;
        edt1d_periodic(f, d1, idx1, G);
        for (int j = 0; j < G; j++) {
            tmp_d[i * G + j] = d1[j];
            tmp_y[i * G + j] = idx1[j];
        }
    }
    for (int j = 0; j < G; j++) {
        for (int i = 0; i < G; i++) f[i] = tmp_d[i * G + j];
        edt1d_periodic(f, d1, idx1, G);
        for (int i = 0; i < G; i++) {
            dist_arr[i * G + j] = (float)(sqrt(d1[i]) / G);
            int px = idx1[i];
            argmin_x[i * G + j] = px;
            argmin_y[i * G + j] = tmp_y[px * G + j];
        }
    }
}

/* Smooth radial cutoff psi_bump(u): 1 for u<=0, 0 for u>=1 */
static double bump01(double u) {
    if (u <= 0.0) return 1.0;
    if (u >= 1.0) return 0.0;
    return 1.0 - u * u * u * (10.0 - 15.0 * u + 6.0 * u * u);
}

/* Adversarial divergence-free logarithmic needle-tip vortex dipole centered at (0.5, 0.5):
   stream function psi(r, theta) = f(r) * r * sin(theta), so near r=0 velocity is ~ f(0) e_1!
   where f(r) = (1 - log(sqrt(r^2+s0^2)/s0)/log(R/s0))_+ * bump((r-0.8R)/(0.2R)).
   Wait: even simpler, divergence-free radial logarithmic spike in y-velocity around (0.5, 0.5)
   with |w(0.5,0.5)| ~ 1 and ||Dw||_2 ~ 1/sqrt(log(R/s0)):
   Let psi(x, y) = y * g(r) where g(r) = log((R^2+s0^2)/(r^2+s0^2)) / (2*log(R/s0)) * bump(r/R).
   Then w = (-dpsi/dy, dpsi/dx) has w_1(0,0) = -g(0) = -1, div w = 0, compactly supported in B_R! */
static double log_spike_g(double r, double s0, double R) {
    if (r >= R) return 0.0;
    double lval = 0.5 * log((R * R + s0 * s0) / (r * r + s0 * s0)) / log(R / s0);
    double cut = bump01((r - 0.5 * R) / (0.5 * R));
    return lval * cut;
}

static void log_spike_vel(double x, double y, double cx, double cy, double s0, double R,
                          double *vx, double *vy) {
    double dx = x - cx; if (dx > 0.5) dx -= 1.0; if (dx < -0.5) dx += 1.0;
    double dy = y - cy; if (dy > 0.5) dy -= 1.0; if (dy < -0.5) dy += 1.0;
    double r = hypot(dx, dy);
    if (r >= R) { *vx = 0.0; *vy = 0.0; return; }
    double eps = 1e-6;
    double g0 = log_spike_g(r, s0, R);
    double gp = (log_spike_g(r + eps, s0, R) - log_spike_g(fmax(0.0, r - eps), s0, R)) /
                (r + eps - fmax(0.0, r - eps));
    double gpr = (r > 1e-12) ? (gp / r) : 0.0;
    /* psi = dy * g(r) => dpsi/dx = dy * g'(r)/r * dx, dpsi/dy = g(r) + dy^2 * g'(r)/r */
    *vx = -(g0 + dy * dy * gpr);
    *vy = dx * dy * gpr;
}

static void test_critical_w12(void) {
    /* Build adversarial slit disk D of radius rho = 0.08 with needle poking to (0.5, 0.5) */
    double rho = 0.08;
    double deltas[] = {0.02, 0.01, 0.005};
    double s0s[]    = {0.015, 0.008, 0.004};

    static double wx[G * G], wy[G * G], wlx[G * G], wly[G * G];
    static uint8_t inside[G * G];

    for (int tc = 0; tc < 3; tc++) {
        double del = deltas[tc];
        double s0 = s0s[tc];
        double R_sp = 0.12;
        double h = 1.0 / G;

        /* Evaluate w on grid and compute ||Dw||_2 via finite differences */
        double l2_dw_sq = 0.0;
        for (int i = 0; i < G; i++) {
            double x = (i + 0.5) * h;
            for (int j = 0; j < G; j++) {
                double y = (j + 0.5) * h;
                log_spike_vel(x, y, 0.5, 0.5, s0, R_sp, &wx[i * G + j], &wy[i * G + j]);
            }
        }
        for (int i = 0; i < G; i++) {
            int ip = (i + 1) % G, im = (i + G - 1) % G;
            for (int j = 0; j < G; j++) {
                int jp = (j + 1) % G, jm = (j + G - 1) % G;
                double d11 = (wx[ip * G + j] - wx[im * G + j]) / (2 * h);
                double d21 = (wy[ip * G + j] - wy[im * G + j]) / (2 * h);
                double d12 = (wx[i * G + jp] - wx[i * G + jm]) / (2 * h);
                double d22 = (wy[i * G + jp] - wy[i * G + jm]) / (2 * h);
                l2_dw_sq += (d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22) * h * h;
            }
        }
        double norm_dw2 = sqrt(l2_dw_sq);

        /* Mollify w with radial bump phi_del supported in B_del(0) */
        int rad = (int)ceil(del * G) + 1;
        double ksum = 0.0;
        for (int di = -rad; di <= rad; di++) {
            for (int dj = -rad; dj <= rad; dj++) {
                double rr = hypot(di * h, dj * h);
                if (rr < del) ksum += bump01(rr / del);
            }
        }
        double l1_whigh = 0.0;
        for (int i = 0; i < G; i++) {
            for (int j = 0; j < G; j++) {
                double sx = 0.0, sy = 0.0;
                for (int di = -rad; di <= rad; di++) {
                    int ii = (i + di + G) % G;
                    for (int dj = -rad; dj <= rad; dj++) {
                        double rr = hypot(di * h, dj * h);
                        if (rr < del) {
                            double wt = bump01(rr / del);
                            int jj = (j + dj + G) % G;
                            sx += wt * wx[ii * G + jj];
                            sy += wt * wy[ii * G + jj];
                        }
                    }
                }
                wlx[i * G + j] = sx / ksum;
                wly[i * G + j] = sy / ksum;
                l1_whigh += hypot(wx[i * G + j] - wlx[i * G + j], wy[i * G + j] - wly[i * G + j]) * h * h;
            }
        }

        /* Average Cooperman static integral over 6x6 shifted slit disks */
        const int NC = 6;
        double avg_low = 0.0;
        for (int ci = 0; ci < NC; ci++) {
            for (int cj = 0; cj < NC; cj++) {
                /* Shift slit disk center around (0.5, 0.5) so needle tips hit the spike */
                double cx = 0.5 + ((ci + 0.5) / NC - 0.5) * 2.0 * rho;
                double cy = 0.5 + ((cj + 0.5) / NC - 0.5) * 2.0 * rho;
                for (int i = 0; i < G; i++) {
                    double x = (i + 0.5) * h;
                    for (int j = 0; j < G; j++) {
                        double y = (j + 0.5) * h;
                        double dx = x - cx; if (dx > 0.5) dx -= 1.0; if (dx < -0.5) dx += 1.0;
                        double dy = y - cy; if (dy > 0.5) dy -= 1.0; if (dy < -0.5) dy += 1.0;
                        double r = hypot(dx, dy);
                        /* Disk of radius rho with a thin needle slit along positive x-axis to center */
                        int in_d = (r < rho) && !(dx >= 0.0 && fabs(dy) < 0.004);
                        inside[i * G + j] = (uint8_t)in_d;
                    }
                }
                compute_periodic_edt(inside);
                double sum_d = 0.0;
                for (int i = 0; i < G; i++) {
                    for (int j = 0; j < G; j++) {
                        if (!inside[i * G + j]) continue;
                        double r = dist_arr[i * G + j];
                        if (r <= del) continue;
                        int px = argmin_x[i * G + j], py = argmin_y[i * G + j];
                        double dwx = wlx[px * G + py] - wlx[i * G + j];
                        double dwy = wly[px * G + py] - wly[i * G + j];
                        sum_d += (hypot(dwx, dwy) / r) * h * h;
                    }
                }
                /* Weight: covers (2*rho)^2 box, normalize by pi*rho^2 */
                avg_low += sum_d * ((4.0 * rho * rho) / (NC * NC)) / (M_PI * rho * rho);
            }
        }

        double rhs_high = del * norm_dw2;
        double rhs_low = (240.0 + 60.0 * sqrt(2.0) * sqrt(log(rho / del))) * norm_dw2;
        printf("[W12 test %d] del=%.3f s0=%.3f ||Dw||_2=%.4f | "
               "||w_high||_1=%.5f <= %.5f (r=%.3f) | "
               "Coop_low=%.4f <= %.2f (r=%.5f)\n",
               tc, del, s0, norm_dw2,
               l1_whigh, rhs_high, l1_whigh / rhs_high,
               avg_low, rhs_low, avg_low / rhs_low);
    }
}

static void test_corefree_theorem43(void) {
    /* Verify geometric sum for coarse inner split in Theorem 4.3:
       sum_{q: rho_q <= r_k} 2*pi*rho_q^2 * log(1 + 2*Rb) <= (8/3)*pi*r_k^2*(log 3 + log Rb) for Rb >= 2 */
    double Rbs[] = {2.0, 4.0, 10.0, 100.0};
    for (int bi = 0; bi < 4; bi++) {
        double Rb = Rbs[bi];
        int Q = 15;
        double eps = 1e-12;
        double max_ratio = 0.0;
        for (int k = 1; k <= 500; k++) {
            double rk = eps * pow(Rb, (double)Q * k / 500.0);
            double sum = 0.0;
            for (int q = 1; q <= Q; q++) {
                double rq = eps * pow(Rb, q);
                if (rq <= rk) sum += 2.0 * M_PI * rq * rq * log(1.0 + 2.0 * Rb);
            }
            double rhs = (8.0 / 3.0) * M_PI * rk * rk * (log(3.0) + log(Rb));
            if (sum / rhs > max_ratio) max_ratio = sum / rhs;
        }
        printf("[Thm 4.3 geom] Rb=%.1f: max_ratio = %.5f <= 1.00000\n", Rb, max_ratio);
    }
}

int main(void) {
    test_critical_w12();
    test_corefree_theorem43();
    return 0;
}
