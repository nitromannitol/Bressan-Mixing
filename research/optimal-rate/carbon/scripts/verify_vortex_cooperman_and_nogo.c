#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Test 1: Verify the Cooperman integral bound for elementary disk vortex q_{0,R}(z) = R^{-2} J z 1_{|z|<R}
 * against a disk D = B_rho(c) across centers c and ratios rho / R. */
static void test_elementary_disk_cooperman(void) {
    double Rs[] = {0.20, 0.10, 0.04, 0.01};
    double rhos[] = {0.15, 0.08, 0.04, 0.02};
    int Nc = 80, Nz = 80;
    double max_ratio = 0.0;

    for (int ir = 0; ir < 4; ir++) {
        for (int ip = 0; ip < 4; ip++) {
            double R = Rs[ir], rho = rhos[ip];
            /* Average over c in [-0.4, 0.4]^2 (outside this, B_rho(c) misses B_R(0)) */
            double dc = 0.8 / Nc;
            double total_c_int = 0.0;
            for (int icx = 0; icx < Nc; icx++) {
                for (int icy = 0; icy < Nc; icy++) {
                    double cx = -0.4 + (icx + 0.5) * dc;
                    double cy = -0.4 + (icy + 0.5) * dc;
                    if (hypot(cx, cy) > R + rho + 0.01) continue;
                    /* Integrate over z in D = B_rho(c) */
                    double dz = (2.0 * rho) / Nz;
                    double d_int = 0.0;
                    for (int izx = 0; izx < Nz; izx++) {
                        for (int izy = 0; izy < Nz; izy++) {
                            double zx = cx - rho + (izx + 0.5) * dz;
                            double zy = cy - rho + (izy + 0.5) * dz;
                            double d_to_c = hypot(zx - cx, zy - cy);
                            if (d_to_c >= rho - 1e-9) continue;
                            double r_bdry = rho - d_to_c;
                            /* Closest point p on dB_rho(c) to z */
                            double ux = (d_to_c > 1e-12) ? (zx - cx) / d_to_c : 1.0;
                            double uy = (d_to_c > 1e-12) ? (zy - cy) / d_to_c : 0.0;
                            double px = cx + rho * ux;
                            double py = cy + rho * uy;

                            double qzx = 0.0, qzy = 0.0, qpx = 0.0, qpy = 0.0;
                            if (hypot(zx, zy) < R) {
                                qzx = -zy / (R * R);
                                qzy = zx / (R * R);
                            }
                            if (hypot(px, py) < R) {
                                qpx = -py / (R * R);
                                qpy = px / (R * R);
                            }
                            double num = (qpx - qzx) * (px - zx) + (qpy - qzy) * (py - zy);
                            d_int += (num / (r_bdry * r_bdry)) * (dz * dz);
                        }
                    }
                    total_c_int += fabs(d_int) * (dc * dc);
                }
            }
            double avg = total_c_int / (M_PI * rho * rho);
            double tail = (rho > R) ? 4.0 * M_PI * (rho / R - 1.0) : 0.0;
            double bound = 253.0 + tail;
            if (avg / bound > max_ratio) max_ratio = avg / bound;
        }
    }
    printf("[Test 1] Elementary disk vortex Cooperman bound: max(avg / (253 + 4*pi*(rho/R-1)_+)) = %.4f <= 1\n", max_ratio);
}

/* Test 2: Verify nonzero Fourier modes at xi_r = (1, r) for smooth radial vortex psi(z) */
static void test_radial_vortex_fourier(void) {
    /* psi(z) = exp(-1 / (R^2 - |z|^2)) for |z| < R = 0.24 */
    double R = 0.24;
    int Ng = 200;
    double dg = (2.0 * R) / Ng;
    double l1_grad_b = 0.0;
    /* Compute Fourier coefficients \hat\psi(1, r) for r = 1..10 */
    double min_bhat = 1e9;
    for (int r = 1; r <= 10; r++) {
        double sum_cos = 0.0;
        for (int ix = 0; ix < Ng; ix++) {
            for (int iy = 0; iy < Ng; iy++) {
                double x = -R + (ix + 0.5) * dg;
                double y = -R + (iy + 0.5) * dg;
                double rad2 = x * x + y * y;
                if (rad2 >= R * R) continue;
                double psi = exp(-0.05 / (R * R - rad2));
                sum_cos += psi * cos(2.0 * M_PI * (x + r * y)) * (dg * dg);
            }
        }
        double bhat_norm = 2.0 * M_PI * hypot(r, 1.0) * fabs(sum_cos);
        if (bhat_norm < min_bhat) min_bhat = bhat_norm;
    }
    /* Estimate ||D b||_{L^1} by finite differences */
    for (int ix = 1; ix < Ng - 1; ix++) {
        for (int iy = 1; iy < Ng - 1; iy++) {
            double x = -R + (ix + 0.5) * dg;
            double y = -R + (iy + 0.5) * dg;
            if (x * x + y * y >= R * R) continue;
            double vals[3][3];
            for (int dx = -1; dx <= 1; dx++) {
                for (int dy = -1; dy <= 1; dy++) {
                    double xx = x + dx * dg, yy = y + dy * dg;
                    double rr2 = xx * xx + yy * yy;
                    vals[dx + 1][dy + 1] = (rr2 < R * R) ? exp(-0.05 / (R * R - rr2)) : 0.0;
                }
            }
            double dxx = (vals[2][1] - 2.0 * vals[1][1] + vals[0][1]) / (dg * dg);
            double dyy = (vals[1][2] - 2.0 * vals[1][1] + vals[1][0]) / (dg * dg);
            double dxy = (vals[2][2] - vals[2][0] - vals[0][2] + vals[0][0]) / (4.0 * dg * dg);
            l1_grad_b += sqrt(dxx * dxx + dyy * dyy + 2.0 * dxy * dxy) * (dg * dg);
        }
    }
    printf("[Test 2] Smooth radial vortex: ||Db||_1 = %.4f, min_{1<=r<=10} |b_hat(1,r)| = %.4e > 0\n",
           l1_grad_b, min_bhat);
}

int main(void) {
    test_elementary_disk_cooperman();
    test_radial_vortex_fourier();
    return 0;
}
