#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double torus_dist(double x1, double y1, double x2, double y2) {
    double dx = x1 - x2;
    dx -= round(dx);
    double dy = y1 - y2;
    dy -= round(dy);
    return hypot(dx, dy);
}

/* 1. Test Lemma 4.1: Parallel/single smooth elliptic vortices at high aspect ratio lambda */
static int test_elliptic_vortices(void) {
    double lambdas[5] = {1.0, 2.0, 5.0, 10.0, 25.0};
    double amps[3] = {1e-3, 0.05, 1.0};
    double hs[3] = {1e-5, 1e-3, 0.015};
    double max_ratio_pure = 0.0;
    double max_ratio_loc = 0.0;
    double min_cost_ratio = 1e9;

    for (int il = 0; il < 5; ++il) {
        double lam = lambdas[il];
        double D = 0.40;
        double R = D / (2.0 * lam); /* 2 * lam * R = D <= 0.5 */
        double delta = 0.05 * R;

        for (int ia = 0; ia < 3; ++ia) {
            double A = amps[ia];
            /* Omega(r) = A * ((r^2 + delta^2)^(-0.6) - (R^2 + delta^2)^(-0.6)) for r < R */
            int Nr = 1500, Nth = 256;
            double cost = 0.0, AV = 0.0;
            for (int ir = 0; ir < Nr; ++ir) {
                double r = (ir + 0.5) * R / Nr;
                double dr = R / Nr;
                double om = A * (pow(r * r + delta * delta, -0.6) - pow(R * R + delta * delta, -0.6));
                double dom = A * (-1.2 * r) * pow(r * r + delta * delta, -1.6);
                AV += r * r * fabs(dom) * dr;
                /* Exact Frobenius norm of diag(lam, 1/lam) D b_tilde diag(1/lam, lam) */
                double th_sum = 0.0;
                for (int it = 0; it < Nth; ++it) {
                    double th = 2.0 * M_PI * (it + 0.5) / Nth;
                    double c = cos(th), s = sin(th);
                    /* b_tilde(w) = om(r) (-w2, w1); D b_tilde = om J + (dom/r) (-w2, w1) x (w1, w2) */
                    double d11 = -dom * r * s * c;
                    double d12 = -om - dom * r * s * s;
                    double d21 = om + dom * r * c * c;
                    double d22 = dom * r * s * c;
                    double e11 = d11;
                    double e12 = lam * lam * d12;
                    double e21 = (d21) / (lam * lam);
                    double e22 = d22;
                    double frob = sqrt(e11 * e11 + e12 * e12 + e21 * e21 + e22 * e22);
                    th_sum += frob * (2.0 * M_PI / Nth);
                }
                cost += r * th_sum * dr;
            }
            double cr = cost / (0.5 * M_PI * lam * lam * AV);
            if (cr < min_cost_ratio) min_cost_ratio = cr;

            double rhs_pure = 108.0 * cost * (1.0 + (cost < 1.0 ? log(1.0 / cost) : 0.0));
            double rhs_loc = 2.0 * D * D + 60.0 * cost;

            unsigned int seed = 1337u + 17u * il + 31u * ia;
            for (int ih = 0; ih < 3; ++ih) {
                double h = hs[ih];
                int Nmc = 25000;
                double sum_stretch = 0.0;
                for (int m = 0; m < Nmc; ++m) {
                    seed = seed * 1664525u + 1013904223u;
                    double u1 = ((seed & 0xFFFFFFu) / (double)0x1000000u) - 0.5;
                    seed = seed * 1664525u + 1013904223u;
                    double u2 = ((seed & 0xFFFFFFu) / (double)0x1000000u) - 0.5;
                    seed = seed * 1664525u + 1013904223u;
                    double ang = 2.0 * M_PI * ((seed & 0xFFFFFFu) / (double)0x1000000u);
                    double v1 = u1 + h * cos(ang);
                    double v2 = u2 + h * sin(ang);

                    /* Psi(z) for ellipse c = 0, P = diag(lam, 1/lam) */
                    double tu1 = u1 / lam, tu2 = u2 * lam;
                    double ru = hypot(tu1, tu2);
                    double pu1 = u1, pu2 = u2;
                    if (ru < R) {
                        double th = -A * (pow(ru * ru + delta * delta, -0.6) - pow(R * R + delta * delta, -0.6));
                        double ntu1 = cos(th) * tu1 - sin(th) * tu2;
                        double ntu2 = sin(th) * tu1 + cos(th) * tu2;
                        pu1 = lam * ntu1;
                        pu2 = ntu2 / lam;
                    }
                    double tv1 = v1 / lam, tv2 = v2 * lam;
                    double rv = hypot(tv1, tv2);
                    double pv1 = v1, pv2 = v2;
                    if (rv < R) {
                        double th = -A * (pow(rv * rv + delta * delta, -0.6) - pow(R * R + delta * delta, -0.6));
                        double ntv1 = cos(th) * tv1 - sin(th) * tv2;
                        double ntv2 = sin(th) * tv1 + cos(th) * tv2;
                        pv1 = lam * ntv1;
                        pv2 = ntv2 / lam;
                    }
                    double d0 = torus_dist(u1, u2, v1, v2);
                    double d1 = torus_dist(pu1, pu2, pv1, pv2);
                    if (d1 > d0) sum_stretch += log(d1 / d0);
                }
                double lhs = sum_stretch / Nmc;
                if (lhs / rhs_pure > max_ratio_pure) max_ratio_pure = lhs / rhs_pure;
                if (lhs / rhs_loc > max_ratio_loc) max_ratio_loc = lhs / rhs_loc;
            }
        }
    }
    printf("[Test 1: Elliptic vortices] min(cost / (pi/2 lam^2 AV)) = %.4f >= 1, max_pure_ratio = %.5f <= 1, max_loc_ratio = %.5f <= 1\n",
           min_cost_ratio, max_ratio_pure, max_ratio_loc);
    return (min_cost_ratio >= 0.999 && max_ratio_pure <= 1.0 && max_ratio_loc <= 1.0) ? 0 : 1;
}

/* 2. Test Lemma 4.2 determinant identity 2*alpha1 - beta1 >= 1/8 on l^(2p) gauges */
static int test_convex_gauge_identities(void) {
    int ps[6] = {1, 2, 4, 8, 16, 32};
    double scales[3] = {1.0, 1.8, 2.5}; /* B_1 subset {N<=1} subset B_4 */
    double min_det = 1e9;
    double max_op_norm = 0.0;

    for (int ip = 0; ip < 6; ++ip) {
        int p = ps[ip];
        for (int is = 0; is < 3; ++is) {
            double sc = scales[is];
            /* Gauge N(w1, w2) = ((w1 / sc)^(2p) + (w2 / (1.2))^(2p))^(1/(2p)), check B_1 subset {N<=1} subset B_4 */
            int Nth = 20000;
            double alpha1 = 0.0, beta1 = 0.0, alpha2 = 0.0;
            /* Parametrize Gamma = {N = 1} by polar angle theta: w(theta) = rho(theta)(cos th, sin th) */
            double vmax = 0.0;
            for (int i = 0; i < Nth; ++i) {
                double th = 2.0 * M_PI * (i + 0.5) / Nth;
                double dth = 2.0 * M_PI / Nth;
                double c = cos(th), s = sin(th);
                double n0 = pow(pow(fabs(c / sc), 2.0 * p) + pow(fabs(s / 1.2), 2.0 * p), 1.0 / (2.0 * p));
                double g1 = c / n0, g2 = s / n0;
                /* Gradient of N at (g1, g2) (1-homogeneous, N=1): dN/dw1 = (g1/sc)^(2p-1) / sc, etc. */
                double dN1 = pow(fabs(g1 / sc), 2.0 * p - 1.0) * (g1 >= 0 ? 1.0 : -1.0) / sc;
                double dN2 = pow(fabs(g2 / 1.2), 2.0 * p - 1.0) * (g2 >= 0 ? 1.0 : -1.0) / 1.2;
                /* Since g1 dN1 + g2 dN2 = 1 and d(arg)/dtau: g1 d_tau g2 - g2 d_tau g1 = g1 dN1 + g2 dN2 = 1,
                   while in polar coords g1 dg2 - g2 dg1 = rho^2 dth = (g1^2 + g2^2) dth! So dtau = (g1^2 + g2^2) dth! */
                double dtau = (g1 * g1 + g2 * g2) * dth;
                double A = dN2 * dN2;
                alpha2 += A * dtau;
                if (fabs(g1) < 0.5) {
                    double chi = 1.0 - 2.0 * fabs(g1);
                    alpha1 += chi * A * dtau;
                    beta1 += (2.0 - 6.0 * fabs(g1)) * A * dtau;
                }
                double v_frob2 = (g1 * g1 + g2 * g2) + (dN1 * dN1 + dN2 * dN2);
                if (v_frob2 > vmax) vmax = v_frob2;
            }
            double det_val = 2.0 * alpha1 - beta1;
            if (det_val < min_det) min_det = det_val;
            if (vmax > max_op_norm) max_op_norm = vmax;
        }
    }
    printf("[Test 2: Convex-gauge identities] min(2*alpha1 - beta1) = %.5f >= 0.125, max |[v1,v2]|_F^2 = %.4f <= 17\n",
           min_det, max_op_norm);
    return (min_det >= 0.125 && max_op_norm <= 17.0) ? 0 : 1;
}

/* 3. Test Theorem 5.1: Finite-time Bianchini increment of step & square-wave BV shears */
static int test_shear_bianchini(void) {
    /* Exact unfolded 1D integral bound and test on step shear & multiscale square-wave shear */
    double eps_list[4] = {1.0 / 64.0, 1.0 / 256.0, 1.0 / 1024.0, 1.0 / 4096.0};
    printf("[Test 3: Finite-time Bianchini upper bound for unit-cost step & multiscale shears]\n");
    for (int ie = 0; ie < 4; ++ie) {
        double eps = eps_list[ie];
        double L = log(1.0 / eps);
        int Nx = 2048, Nr = 512;
        double sum_step = 0.0, sum_multi = 0.0;

        for (int ir = 0; ir < Nr; ++ir) {
            double r1 = 0.25 * (ir + 0.5) / Nr;
            double dr1 = 0.25 / Nr;
            double mr = (r1 > eps) ? r1 : eps;
            double acc_s = 0.0, acc_m = 0.0;
            for (int ix = 0; ix < Nx; ++ix) {
                double x1 = (ix + 0.5) / Nx;
                double y1 = x1 + r1;
                if (y1 >= 1.0) y1 -= 1.0;

                /* Step shear of TV = 1: G(x) = 0.5 * 1_{[0, 0.5)}(x) */
                double gs1 = (x1 < 0.5) ? 0.5 : 0.0;
                double gs2 = (y1 < 0.5) ? 0.5 : 0.0;
                double ds = fabs(gs1 - gs2);
                double term_s = (ds < mr ? ds / mr : 1.0) / mr;
                acc_s += term_s / Nx;

                /* Multiscale shear of TV = 1: sum_{k=1}^8 (1/8) * square_wave(2^k x) / (2 * 2^k) */
                double gm1 = 0.0, gm2 = 0.0;
                for (int k = 1; k <= 8; ++k) {
                    double p2 = (double)(1 << k);
                    double fx = fmod(p2 * x1, 1.0);
                    double fy = fmod(p2 * y1, 1.0);
                    gm1 += (fx < 0.5 ? 1.0 : 0.0) / (16.0 * p2);
                    gm2 += (fy < 0.5 ? 1.0 : 0.0) / (16.0 * p2);
                }
                double dm = fabs(gm1 - gm2);
                double term_m = (dm < mr ? dm / mr : 1.0) / mr;
                acc_m += term_m / Nx;
            }
            sum_step += acc_s * dr1;
            sum_multi += acc_m * dr1;
        }
        printf("  eps = 2^(-%2.0f) (L = %.2f): step_bound = %.4f, multi_bound = %.4f, log(L) = %.4f\n",
               log2(1.0 / eps), L, sum_step, sum_multi, log(L));
        if (sum_step > 10.0 * (1.0 + log(L)) || sum_multi > 10.0 * (1.0 + log(L))) return 1;
    }
    return 0;
}

/* 4. Test Proposition 4.5 on the exact spatially mollified elliptic vortex v_sigma = sigma * (u * rho_sigma) */
static int test_mollified_obstruction_vortex(void) {
    /* On (-0.5,0.5)^2, H = (1 - x1^2/a^2 - x2^2/b^2)_+ with a = 0.25, b = 0.0625, u = J grad H */
    double a = 0.25, b = 0.0625;
    double sigmas[3] = {0.02, 0.008, 0.003};
    double max_M_inf = 0.0;
    for (int is = 0; is < 3; ++is) {
        double sig = sigmas[is];
        /* Evaluate cost and L^inf norm of D v_sigma on a grid using smooth radial bump rho_1(r) = C (1-r^2)^3 1_{r<1} */
        /* int_0^1 2 pi r (1-r^2)^3 dr = pi / 4 -> norm const = 4 / pi */
        int Ng = 160, Nm = 24;
        double cost = 0.0, Minf = 0.0;
        for (int ix = 0; ix < Ng; ++ix) {
            double x1 = -0.35 + 0.70 * (ix + 0.5) / Ng;
            for (int iy = 0; iy < Ng; ++iy) {
                double x2 = -0.15 + 0.30 * (iy + 0.5) / Ng;
                double dA = (0.70 / Ng) * (0.30 / Ng);
                /* D v_sigma(x) = sig * int u(x - sig y) x grad_y rho_1(y) / sig dy = int u(x - sig y) (grad rho_1(y))^T dy */
                double m11 = 0.0, m12 = 0.0, m21 = 0.0, m22 = 0.0;
                double dy = 2.0 / Nm;
                for (int jx = 0; jx < Nm; ++jx) {
                    double y1 = -1.0 + (jx + 0.5) * dy;
                    for (int jy = 0; jy < Nm; ++jy) {
                        double y2 = -1.0 + (jy + 0.5) * dy;
                        double r2 = y1 * y1 + y2 * y2;
                        if (r2 >= 1.0) continue;
                        /* grad rho_1(y) = (4/pi) * 3 (1-r2)^2 * (-2 y) = -(24/pi)(1-r2)^2 y */
                        double fac = -(24.0 / M_PI) * (1.0 - r2) * (1.0 - r2) * dy * dy;
                        double gx1 = fac * y1, gx2 = fac * y2;
                        double z1 = x1 - sig * y1, z2 = x2 - sig * y2;
                        double q = z1 * z1 / (a * a) + z2 * z2 / (b * b);
                        if (q < 1.0) {
                            /* H = 1 - q => grad H = (-2 z1/a^2, -2 z2/b^2), u = J grad H = (2 z2/b^2, -2 z1/a^2) */
                            double u1 = 2.0 * z2 / (b * b);
                            double u2 = -2.0 * z1 / (a * a);
                            m11 += u1 * gx1;
                            m12 += u1 * gx2;
                            m21 += u2 * gx1;
                            m22 += u2 * gx2;
                        }
                    }
                }
                double frob = sqrt(m11 * m11 + m12 * m12 + m21 * m21 + m22 * m22);
                cost += frob * dA;
                if (frob > Minf) Minf = frob;
            }
        }
        if (Minf > max_M_inf) max_M_inf = Minf;
        printf("  [Prop 4.5 mollified obstruction] sig = %.4f: cost = %.5f, ||D v_sig||_inf = %.3f (bounded uniformly as sig->0)\n",
               sig, cost, Minf);
    }
    return (max_M_inf < 200.0) ? 0 : 1;
}

int main(void) {
    int rc = 0;
    rc |= test_elliptic_vortices();
    rc |= test_convex_gauge_identities();
    rc |= test_shear_bianchini();
    rc |= test_mollified_obstruction_vortex();
    if (rc == 0) {
        printf("ALL TESTS PASSED.\n");
    } else {
        printf("SOME TESTS FAILED.\n");
    }
    return rc;
}
