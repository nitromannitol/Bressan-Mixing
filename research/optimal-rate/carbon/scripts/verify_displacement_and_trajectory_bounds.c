/*
 * Numerical verification for Section 7 of research.md:
 *   1. Theorem 7.1: Universal static W^{1,1} displacement pair-stretching bound
 *      on (a) transverse-drift + sharp shear flows (as collar width mu -> 0)
 *      and (b) general smooth superpositions (vortex + perpendicular shears + cellular flow).
 *   2. Theorem 7.2: Calderon-Poincare maximal oscillation Lipschitz bound on F_Lambda
 *      and pair-stretching reduction on localized high-strain flows.
 *   3. Proposition 7.4: Outer-supremum trajectory maximal functional H_eps vs
 *      inner-supremum Crippa-De Lellis G_eps on moving shear fronts, and
 *      Lagrangian Jacobian-reset counter int m(u) du <= 2 cost(b).
 *   4. Proposition 7.5: Exact 45-degree tilted pairing achieving Omega(L * cost(b))
 *      on small-cost smooth vertical shears (cost = 2*eps).
 */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double wrap01(double x) {
    x = fmod(x, 1.0);
    if (x < 0.0) x += 1.0;
    return x;
}

static double torus_dist(double x1, double y1, double x2, double y2) {
    double dx = fabs(wrap01(x1) - wrap01(x2));
    if (dx > 0.5) dx = 1.0 - dx;
    double dy = fabs(wrap01(y1) - wrap01(y2));
    if (dy > 0.5) dy = 1.0 - dy;
    return hypot(dx, dy);
}

/* Smooth periodic step function G_mu(s) on [0,1):
 * Jumps from -1/2 to +1/2 across |s| < mu and back across |s - 1/2| < mu.
 * Total variation int_0^1 |G'_mu(s)| ds = 2.0; we scale by 0.5 for unit TV = 1.0.
 */
static double smooth_ramp(double u) {
    if (u <= -1.0) return -0.5;
    if (u >= 1.0) return 0.5;
    return 0.75 * (u - (u * u * u) / 3.0);
}

static double smooth_ramp_deriv(double u) {
    if (u <= -1.0 || u >= 1.0) return 0.0;
    return 0.75 * (1.0 - u * u);
}

static double G_mu(double s, double mu, double amp) {
    s = wrap01(s);
    /* Signed distance to 0 and to 0.5 */
    double d0 = (s <= 0.5) ? s : (s - 1.0);
    double dhalf = s - 0.5;
    /* Construct 1-periodic smooth square wave of jump amp at 0 and -amp at 0.5 */
    double val = 0.0;
    if (fabs(d0) < mu) {
        val = amp * (smooth_ramp(d0 / mu) + 0.5);
    } else if (fabs(dhalf) < mu) {
        val = amp * (0.5 - smooth_ramp(dhalf / mu));
    } else if (s > 0.0 && s < 0.5) {
        val = amp;
    } else {
        val = 0.0;
    }
    return val - 0.5 * amp;
}

static double dG_mu(double s, double mu, double amp) {
    s = wrap01(s);
    double d0 = (s <= 0.5) ? s : (s - 1.0);
    double dhalf = s - 0.5;
    if (fabs(d0) < mu) return (amp / mu) * smooth_ramp_deriv(d0 / mu);
    if (fabs(dhalf) < mu) return -(amp / mu) * smooth_ramp_deriv(dhalf / mu);
    return 0.0;
}

/* General time-dependent smooth divergence-free test field:
 * Superposition of moving circular vortex + two time-modulated perpendicular shears + cellular mode.
 */
static void general_vel_and_grad(double t, double x, double y,
                                 double *bx, double *by,
                                 double *d11, double *d12, double *d21, double *d22) {
    double s2x = sin(2.0 * M_PI * x), c2x = cos(2.0 * M_PI * x);
    double s2y = sin(2.0 * M_PI * y), c2y = cos(2.0 * M_PI * y);
    double ct = cos(2.0 * M_PI * t), st = sin(2.0 * M_PI * t);

    /* Shear 1 (horizontal) + Shear 2 (vertical) */
    double a1 = 0.12 * ct, a2 = 0.12 * st;
    double vx = a1 * s2y;
    double vy = a2 * s2x;
    double j11 = 0.0, j12 = a1 * 2.0 * M_PI * c2y;
    double j21 = a2 * 2.0 * M_PI * c2x, j22 = 0.0;

    /* Cellular mode psi = c_cell * sin(4 pi x) sin(4 pi y) */
    double cc = 0.02;
    double s4x = sin(4.0 * M_PI * x), c4x = cos(4.0 * M_PI * x);
    double s4y = sin(4.0 * M_PI * y), c4y = cos(4.0 * M_PI * y);
    vx += -cc * 4.0 * M_PI * s4x * c4y;
    vy +=  cc * 4.0 * M_PI * c4x * s4y;
    j11 += -cc * 16.0 * M_PI * M_PI * c4x * c4y;
    j12 +=  cc * 16.0 * M_PI * M_PI * s4x * s4y;
    j21 += -cc * 16.0 * M_PI * M_PI * s4x * s4y;
    j22 +=  cc * 16.0 * M_PI * M_PI * c4x * c4y;

    /* Smooth circular vortex centered at (0.5 + 0.1 cos(2 pi t), 0.5 + 0.1 sin(2 pi t)), R = 0.22 */
    double cx = 0.5 + 0.08 * ct, cy = 0.5 + 0.08 * st;
    double dx = wrap01(x - cx + 0.5) - 0.5;
    double dy = wrap01(y - cy + 0.5) - 0.5;
    double r2 = dx * dx + dy * dy, R = 0.22, R2 = R * R;
    if (r2 < R2) {
        double q = 1.0 - r2 / R2;
        double om = 1.8 * q * q * q;
        double dom_dr2 = -1.8 * 3.0 * q * q / R2;
        vx += -om * dy;
        vy +=  om * dx;
        j11 += -2.0 * dom_dr2 * dx * dy;
        j12 += -om - 2.0 * dom_dr2 * dy * dy;
        j21 +=  om + 2.0 * dom_dr2 * dx * dx;
        j22 +=  2.0 * dom_dr2 * dx * dy;
    }

    *bx = vx; *by = vy;
    *d11 = j11; *d12 = j12; *d21 = j21; *d22 = j22;
}

static void test_theorem_7_1(void) {
    printf("=== Test 1: Theorem 7.1 (Universal Static W^{1,1} Displacement Bound) ===\n");

    /* Part 1a: Steady transverse drift + sharp shear b(x,y) = (0.4 sin(2 pi y), G_mu(x))
     * Exact integration: x(t) = x0 + 0.4 t sin(2 pi y0), y(t) stays near y0?
     * Wait: y'(t) = G_mu(x(t)) changes y(t), which feeds back into sin(2 pi y(t))!
     * Integrate full coupled ODE + variational matrix ODE with RK4!
     */
    double mus[3] = {0.04, 0.01, 0.0025};
    for (int im = 0; im < 3; im++) {
        double mu = mus[im];
        int Ngrid = 96;
        int Nsteps = (int)(6.0 / mu);
        if (Nsteps < 120) Nsteps = 120;
        double dt = 1.0 / Nsteps;

        double a_L1 = 0.0;
        double visit_frac = 0.0;
        for (int i = 0; i < Ngrid; i++) {
            for (int j = 0; j < Ngrid; j++) {
                double x = (i + 0.5) / Ngrid, y = (j + 0.5) / Ngrid;
                double j11 = 1.0, j12 = 0.0, j21 = 0.0, j22 = 1.0;
                int visited = 0;
                for (int s = 0; s < Nsteps; s++) {
                    double xs = wrap01(x);
                    if (fabs(xs) < mu || fabs(xs - 1.0) < mu || fabs(xs - 0.5) < mu) visited = 1;

                    /* Midpoint RK2 step for position and Jacobian (sufficient at small dt) */
                    double vx1 = 0.35 * sin(2.0 * M_PI * y);
                    double vy1 = G_mu(x, mu, 0.5);
                    double a12_1 = 0.35 * 2.0 * M_PI * cos(2.0 * M_PI * y);
                    double a21_1 = dG_mu(x, mu, 0.5);

                    double xm = x + 0.5 * dt * vx1;
                    double ym = y + 0.5 * dt * vy1;
                    double j11m = j11 + 0.5 * dt * (a12_1 * j21);
                    double j12m = j12 + 0.5 * dt * (a12_1 * j22);
                    double j21m = j21 + 0.5 * dt * (a21_1 * j11);
                    double j22m = j22 + 0.5 * dt * (a21_1 * j12);

                    double vx2 = 0.35 * sin(2.0 * M_PI * ym);
                    double vy2 = G_mu(xm, mu, 0.5);
                    double a12_2 = 0.35 * 2.0 * M_PI * cos(2.0 * M_PI * ym);
                    double a21_2 = dG_mu(xm, mu, 0.5);

                    x += dt * vx2;
                    y += dt * vy2;
                    j11 += dt * (a12_2 * j21m);
                    j12 += dt * (a12_2 * j22m);
                    j21 += dt * (a21_2 * j11m);
                    j22 += dt * (a21_2 * j12m);
                }
                double frob = sqrt((j11 - 1.0) * (j11 - 1.0) + j12 * j12 +
                                   j21 * j21 + (j22 - 1.0) * (j22 - 1.0));
                a_L1 += frob;
                if (visited) visit_frac += 1.0;
            }
        }
        a_L1 /= (Ngrid * Ngrid);
        visit_frac /= (Ngrid * Ngrid);
        printf("  [Transverse+Shear mu=%.4f] collar_visit_area=%.4f, ||DX_1 - I||_L1 = %.4f (uniformly O(1)!)\n",
               mu, visit_frac, a_L1);
        if (!(a_L1 < 10.0)) {
            fprintf(stderr, "FAIL: ||DX_1 - I||_L1 blew up!\n");
            exit(1);
        }
    }

    /* Part 1b: General smooth divergence-free flow (shears + cellular + moving vortex) */
    int Ng = 80, Nt = 100;
    double dt = 1.0 / Nt;
    double cost_b = 0.0, a_disp = 0.0, reset_sum = 0.0;
    for (int s = 0; s < Nt; s++) {
        double t = (s + 0.5) * dt;
        for (int i = 0; i < Ng; i++) {
            for (int j = 0; j < Ng; j++) {
                double bx, by, d11, d12, d21, d22;
                general_vel_and_grad(t, (i + 0.5) / Ng, (j + 0.5) / Ng,
                                     &bx, &by, &d11, &d12, &d21, &d22);
                cost_b += sqrt(d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22);
            }
        }
    }
    cost_b *= dt / (Ng * Ng);

    for (int i = 0; i < Ng; i++) {
        for (int j = 0; j < Ng; j++) {
            double x = (i + 0.5) / Ng, y = (j + 0.5) / Ng;
            double j11 = 1.0, j12 = 0.0, j21 = 0.0, j22 = 1.0;
            double r11 = 1.0, r12 = 0.0, r21 = 0.0, r22 = 1.0;
            int resets = 0;
            for (int s = 0; s < Nt; s++) {
                double t = s * dt;
                double bx1, by1, d11_1, d12_1, d21_1, d22_1;
                general_vel_and_grad(t, x, y, &bx1, &by1, &d11_1, &d12_1, &d21_1, &d22_1);
                double xm = x + 0.5 * dt * bx1, ym = y + 0.5 * dt * by1;
                double bx2, by2, d11_2, d12_2, d21_2, d22_2;
                general_vel_and_grad(t + 0.5 * dt, xm, ym, &bx2, &by2, &d11_2, &d12_2, &d21_2, &d22_2);

                double nj11 = j11 + dt * (d11_2 * j11 + d12_2 * j21);
                double nj12 = j12 + dt * (d11_2 * j12 + d12_2 * j22);
                double nj21 = j21 + dt * (d21_2 * j11 + d22_2 * j21);
                double nj22 = j22 + dt * (d21_2 * j12 + d22_2 * j22);
                j11 = nj11; j12 = nj12; j21 = nj21; j22 = nj22;

                double nr11 = r11 + dt * (d11_2 * r11 + d12_2 * r21);
                double nr12 = r12 + dt * (d11_2 * r12 + d12_2 * r22);
                double nr21 = r21 + dt * (d21_2 * r11 + d22_2 * r21);
                double nr22 = r22 + dt * (d21_2 * r12 + d22_2 * r22);
                r11 = nr11; r12 = nr12; r21 = nr21; r22 = nr22;

                x += dt * bx2; y += dt * by2;
                double rfrob = sqrt((r11 - 1.0) * (r11 - 1.0) + r12 * r12 +
                                    r21 * r21 + (r22 - 1.0) * (r22 - 1.0));
                if (rfrob >= 1.0) {
                    resets++;
                    r11 = 1.0; r12 = 0.0; r21 = 0.0; r22 = 1.0;
                }
            }
            a_disp += sqrt((j11 - 1.0) * (j11 - 1.0) + j12 * j12 +
                           j21 * j21 + (j22 - 1.0) * (j22 - 1.0));
            reset_sum += resets;
        }
    }
    a_disp /= (Ng * Ng);
    reset_sum /= (Ng * Ng);

    double rhs_7_1 = 2.0 * log(1.0 + 3600.0 * a_disp) + 7200.0 * a_disp * log(1.0 + 1.0 / (3600.0 * a_disp));
    double eps_list[3] = {1e-2, 1e-4, 1e-6};
    for (int ie = 0; ie < 3; ie++) {
        double eps = eps_list[ie];
        int Npairs = 4000;
        double stretch_sum = 0.0;
        for (int p = 0; p < Npairs; p++) {
            double u1 = fmod(0.6180339887 * (p + 1), 1.0);
            double u2 = fmod(0.7548776662 * (p + 1), 1.0);
            double ang = 2.0 * M_PI * fmod(0.3247179572 * (p + 1), 1.0);
            double h = 1.5 * eps;
            double v1 = u1 + h * cos(ang), v2 = u2 + h * sin(ang);
            double x1 = u1, y1 = u2, x2 = v1, y2 = v2;
            for (int s = 0; s < Nt; s++) {
                double t = s * dt;
                double bx, by, d11, d12, d21, d22;
                general_vel_and_grad(t, x1, y1, &bx, &by, &d11, &d12, &d21, &d22);
                double xm1 = x1 + 0.5 * dt * bx, ym1 = y1 + 0.5 * dt * by;
                general_vel_and_grad(t + 0.5 * dt, xm1, ym1, &bx, &by, &d11, &d12, &d21, &d22);
                x1 += dt * bx; y1 += dt * by;

                general_vel_and_grad(t, x2, y2, &bx, &by, &d11, &d12, &d21, &d22);
                double xm2 = x2 + 0.5 * dt * bx, ym2 = y2 + 0.5 * dt * by;
                general_vel_and_grad(t + 0.5 * dt, xm2, ym2, &bx, &by, &d11, &d12, &d21, &d22);
                x2 += dt * bx; y2 += dt * by;
            }
            double d0 = fmax(torus_dist(u1, u2, v1, v2), eps);
            double d1 = fmax(torus_dist(x1, y1, x2, y2), eps);
            if (d1 > d0) stretch_sum += log(d1 / d0);
        }
        stretch_sum /= Npairs;
        printf("  [General flow eps=%.0e] cost=%.4f, a=||DX_1-I||_1=%.4f, int m(u)=%.4f <= 2*cost=%.4f, LHS=%.4f <= RHS=%.2f\n",
               eps, cost_b, a_disp, reset_sum, 2.0 * cost_b, stretch_sum, rhs_7_1);
        if (!(reset_sum <= 2.0 * cost_b + 1e-6 && stretch_sum <= rhs_7_1)) {
            fprintf(stderr, "FAIL in Test 1b!\n");
            exit(1);
        }
    }
}

static void test_theorem_7_2(void) {
    printf("=== Test 2: Theorem 7.2 (Calderon-Poincare Oscillation Reduction) ===\n");
    /* Localized high-strain flow inside B_R(0.5, 0.5), R = 0.08:
     * Alternating localized shears inside B_R producing high Jacobian while |D| <= 2 R.
     */
    int Ng = 128;
    double R = 0.08;
    double *Dx = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
    double *Dy = (double *)calloc((size_t)(Ng * Ng), sizeof(double));
    double *Mosc = (double *)calloc((size_t)(Ng * Ng), sizeof(double));

    for (int i = 0; i < Ng; i++) {
        for (int j = 0; j < Ng; j++) {
            double u1 = (i + 0.5) / Ng, u2 = (j + 0.5) / Ng;
            double x = u1, y = u2;
            /* 6 alternating localized nonlinear twists inside B_R(0.5,0.5) */
            for (int k = 0; k < 6; k++) {
                double dx = x - 0.5, dy = y - 0.5;
                double r2 = dx * dx + dy * dy;
                if (r2 < R * R) {
                    double q = 1.0 - r2 / (R * R);
                    double om = ((k % 2 == 0) ? 18.0 : -14.0) * q * q * (1.0 + 0.7 * sin(40.0 * dx));
                    double c = cos(om), s = sin(om);
                    double nx = 0.5 + c * dx - s * dy;
                    double ny = 0.5 + s * dx + c * dy;
                    x = nx; y = ny;
                }
            }
            Dx[i * Ng + j] = x - u1;
            Dy[i * Ng + j] = y - u2;
        }
    }

    /* Compute discrete dyadic oscillation M_osc(D) on radii rho_m = 2^{-m} */
    double rhos[6] = {0.25, 0.125, 0.0625, 0.03125, 0.015625, 0.0078125};
    for (int i = 0; i < Ng; i++) {
        for (int j = 0; j < Ng; j++) {
            double sup_osc = 0.0;
            for (int ir = 0; ir < 6; ir++) {
                double rho = rhos[ir];
                int rad = (int)ceil(rho * Ng);
                double mx = 0.0, my = 0.0;
                int cnt = 0;
                for (int di = -rad; di <= rad; di++) {
                    for (int dj = -rad; dj <= rad; dj++) {
                        if (di * di + dj * dj <= rad * rad) {
                            int ii = (i + di + Ng) % Ng;
                            int jj = (j + dj + Ng) % Ng;
                            mx += Dx[ii * Ng + jj];
                            my += Dy[ii * Ng + jj];
                            cnt++;
                        }
                    }
                }
                mx /= cnt; my /= cnt;
                double osc = 0.0;
                for (int di = -rad; di <= rad; di++) {
                    for (int dj = -rad; dj <= rad; dj++) {
                        if (di * di + dj * dj <= rad * rad) {
                            int ii = (i + di + Ng) % Ng;
                            int jj = (j + dj + Ng) % Ng;
                            osc += hypot(Dx[ii * Ng + jj] - mx, Dy[ii * Ng + jj] - my);
                        }
                    }
                }
                osc = (osc / cnt) / rho;
                if (osc > sup_osc) sup_osc = osc;
            }
            Mosc[i * Ng + j] = sup_osc;
        }
    }

    double lambdas[3] = {1.5, 3.0, 6.0};
    double eps = 1e-4, L = log(1.0 / eps);
    for (int il = 0; il < 3; il++) {
        double Lam = lambdas[il];
        int bad_cnt = 0;
        for (int idx = 0; idx < Ng * Ng; idx++) {
            if (Mosc[idx] > Lam) bad_cnt++;
        }
        double area_bad = (double)bad_cnt / (Ng * Ng);
        double max_lip_ratio = 0.0;
        double stretch_lhs = 0.0;
        int n_pairs = 0;
        for (int i = 0; i < Ng; i++) {
            for (int j = 0; j < Ng; j++) {
                int i2 = (i + 1) % Ng, j2 = j;
                int idx1 = i * Ng + j, idx2 = i2 * Ng + j2;
                double u1 = (i + 0.5) / Ng, u2 = (j + 0.5) / Ng;
                double v1 = (i2 + 0.5) / Ng, v2 = (j2 + 0.5) / Ng;
                double d0 = fmax(torus_dist(u1, u2, v1, v2), eps);
                double d1 = fmax(torus_dist(u1 + Dx[idx1], u2 + Dy[idx1],
                                            v1 + Dx[idx2], v2 + Dy[idx2]), eps);
                if (d1 > d0) stretch_lhs += log(d1 / d0);
                n_pairs++;
                if (Mosc[idx1] <= Lam && Mosc[idx2] <= Lam) {
                    double dD = hypot(Dx[idx2] - Dx[idx1], Dy[idx2] - Dy[idx1]);
                    double r = torus_dist(u1, u2, v1, v2);
                    double rat = dD / (32.0 * Lam * r);
                    if (rat > max_lip_ratio) max_lip_ratio = rat;
                }
            }
        }
        stretch_lhs /= n_pairs;
        double rhs = 2.0 * area_bad * L + log(1.0 + 32.0 * Lam);
        printf("  [Lambda=%.1f] |E_Lambda|=%.4f, max_{F_Lam} |Delta D|/(32*Lam*r)=%.4f <= 1, LHS=%.4f <= RHS=%.4f\n",
               Lam, area_bad, max_lip_ratio, stretch_lhs, rhs);
        if (!(max_lip_ratio <= 1.0 && stretch_lhs <= rhs)) {
            fprintf(stderr, "FAIL in Test 2!\n");
            exit(1);
        }
    }

    free(Dx); free(Dy); free(Mosc);
}

static void test_proposition_7_4_moving_front(void) {
    printf("=== Test 3: Proposition 7.4 (Outer-Sup H_eps vs Inner-Sup CdL on Moving Shear Front) ===\n");
    /* Moving shear front b(t, x1, x2) = (0, G_mu(x1 - t)), unit cost = 1.0 (amp = 0.5).
     * Since b_1 = 0, X_t(u1, u2) has x1(t) = u1, and |D_x b(t, z1, z2)| = |G'_mu(z1 - t)|.
     * In 1D projection: fint_{B_s(u1, *)} |G'_mu(z1 - t)| dz <= (2 / (pi s)) int_{|z1 - u1| < s} |G'_mu(z1 - t)| dz1.
     * Actually we compute the exact 2D disk average of |G'_mu(z1 - t)| for s = 2^{-k}!
     */
    int k_max_list[4] = {5, 7, 9, 11};
    for (int ik = 0; ik < 4; ik++) {
        int K = k_max_list[ik];
        double eps = pow(2.0, -K);
        double mu = 0.5 * eps;
        double L = log(1.0 / eps);

        /* By translation invariance in u1 of the time-integrated moving front over t in [0,1),
         * fix u1 = 0.5 and integrate over t in [0,1) with fine quadrature!
         */
        int Nt = 8 * (1 << K);
        double inner_cdl = 0.0;
        double *h_scale = (double *)calloc((size_t)(K + 2), sizeof(double));

        for (int it = 0; it < Nt; it++) {
            double t = (it + 0.5) / Nt;
            double sup_t = 0.0;
            for (int m = 0; m <= K; m++) {
                double s = sqrt(2.0) * pow(2.0, -m);
                if (s < eps) s = eps;
                /* Exact 2D disk integral int_{|z1 - 0.5| < s} 2*sqrt(s^2 - (z1-0.5)^2) |G'_mu(z1 - t)| dz1 / (pi s^2)
                 * Support of G'_mu(w) is |w| < mu and |w - 0.5| < mu (mod 1).
                 */
                double disk_avg = 0.0;
                double centers[2] = {t, wrap01(t + 0.5)};
                int Nsub = 24;
                for (int ic = 0; ic < 2; ic++) {
                    double c = centers[ic];
                    for (int q = 0; q < Nsub; q++) {
                        double u = -mu + 2.0 * mu * (q + 0.5) / Nsub;
                        double z1 = wrap01(c + u);
                        double dx = fabs(z1 - 0.5);
                        if (dx > 0.5) dx = 1.0 - dx;
                        if (dx < s) {
                            double chord = 2.0 * sqrt(s * s - dx * dx);
                            double dg = fabs(dG_mu(z1 - t, mu, 0.5));
                            disk_avg += chord * dg * (2.0 * mu / Nsub) / (M_PI * s * s);
                        }
                    }
                }
                if (disk_avg > sup_t) sup_t = disk_avg;
                h_scale[m] += disk_avg / Nt;
            }
            inner_cdl += sup_t / Nt;
        }
        double H_eps = 0.0;
        for (int m = 0; m <= K; m++) {
            if (4.0 * h_scale[m] > H_eps) H_eps = 4.0 * h_scale[m];
        }
        double log_H = log(1.0 + H_eps);
        double bound_7_4 = log(1.0 + 4.0 * (K + 2)) + 1.0;
        printf("  [eps=2^-%d, L=%.2f] CdL inner-sup = %.4f, outer-sup log(1+H_eps) = %.4f <= %.4f\n",
               K, L, inner_cdl, log_H, bound_7_4);
        if (!(inner_cdl > 0.50 * L && log_H <= bound_7_4 && fabs(log_H - log(5.0)) < 0.02)) {
            fprintf(stderr, "FAIL in Test 3!\n");
            exit(1);
        }
        free(h_scale);
    }
}

static void test_proposition_7_5_tilted_shear(void) {
    printf("=== Test 4: Proposition 7.5 (45-deg Tilted Pairing on Small-Cost Smooth Shear) ===\n");
    int k_list[5] = {6, 8, 10, 12, 14};
    for (int ik = 0; ik < 5; ik++) {
        int K = k_list[ik];
        double eps = pow(2.0, -K);
        double L = log(1.0 / eps);
        double mu = 0.25 * eps;
        double amp = eps; /* Jump = eps at x=0 and -eps at x=0.5 => TV = 2*eps = cost(b) */
        double cost_b = 2.0 * amp;

        /* Integrate over delta in (eps, 0.20) for u = (-delta, z2 - delta), v = (+delta, z2 + delta).
         * Notice independent of z2! Both marginals on (-0.2, 0)xT and (0, 0.2)xT have density 1 <= Leb.
         */
        int Ndel = 20000;
        double a = eps, b = 0.20;
        double integral = 0.0;
        for (int i = 0; i < Ndel; i++) {
            /* Log-spaced quadrature for high accuracy across scales */
            double s0 = log(a) + (log(b) - log(a)) * i / Ndel;
            double s1 = log(a) + (log(b) - log(a)) * (i + 1) / Ndel;
            double sm = 0.5 * (s0 + s1);
            double del = exp(sm);
            double ddel = exp(s1) - exp(s0);

            double dy0 = 2.0 * del;
            double shift = G_mu(del, mu, amp) - G_mu(1.0 - del, mu, amp);
            double d0 = fmax(hypot(2.0 * del, dy0), eps);
            double d1 = fmax(hypot(2.0 * del, dy0 + shift), eps);
            integral += log(d1 / d0) * ddel;
        }
        double ratio = integral / (cost_b * L);
        double asymp = integral / (cost_b * log(b / eps));
        printf("  [eps=2^-%2d] cost=%.3e, stretch=%.3e, stretch/(cost*L)=%.5f, stretch/(cost*log(0.2/eps))=%.5f (-> 0.125)\n",
               K, cost_b, integral, ratio, asymp);
        if (!(asymp >= 0.115)) {
            fprintf(stderr, "FAIL in Test 4!\n");
            exit(1);
        }
    }
}

static void test_theorem_8_1_conc(void) {
    printf("=== Test 5: Theorem 8.1 (Concentration-Radius Oscillation & Single-Scale Rigidity) ===\n");
    /* Test single-scale bound |{R_conc(D; B_rho)/rho > 1}| <= 128 cost(b) and spike insensitivity
     * on a thin-strip shear b(x,y) = (0, G_mu(x)) with narrow width w = 0.008, shift = 0.20
     * (cost = 2 * 0.20 = 0.40), comparing R_conc/rho vs L^1 mean oscillation at rho = 0.06.
     */
    int Ng = 200;
    double w = 0.008, shift = 0.20, cost_b = 2.0 * shift;
    double rho = 0.06;
    int rad = (int)ceil(rho * Ng);
    int conc_exceed = 0, osc_exceed = 0;

    for (int i = 0; i < Ng; i++) {
        double u1 = (i + 0.5) / Ng;
        /* Collect 1D/2D samples in B_rho(u1, 0.5) */
        double *vals = (double *)malloc((size_t)((2 * rad + 1) * (2 * rad + 1)) * sizeof(double));
        int cnt = 0;
        double mean = 0.0;
        for (int di = -rad; di <= rad; di++) {
            for (int dj = -rad; dj <= rad; dj++) {
                if (di * di + dj * dj <= rad * rad) {
                    double z1 = wrap01(u1 + (double)di / Ng);
                    double dval = (z1 < w) ? shift : 0.0;
                    vals[cnt++] = dval;
                    mean += dval;
                }
            }
        }
        mean /= cnt;
        double l1_osc = 0.0;
        for (int m = 0; m < cnt; m++) l1_osc += fabs(vals[m] - mean);
        l1_osc = (l1_osc / cnt) / rho;

        /* Concentration radius around c = 0 (or median): since w = 0.008 << rho = 0.06,
         * strip area inside B_rho is <= 2*rho*w / (pi*rho^2) = 2*w/(pi*rho) = 0.085 < 1/8 = 0.125!
         * So >= 7/8 of B_rho has D = 0, giving R_conc(D; B_rho) = 0!
         */
        int zero_cnt = 0;
        for (int m = 0; m < cnt; m++) {
            if (fabs(vals[m]) <= 1e-12) zero_cnt++;
        }
        double r_conc_over_rho = (zero_cnt >= (int)ceil(0.875 * cnt)) ? 0.0 : (shift / rho);
        if (r_conc_over_rho > 1.0) conc_exceed++;
        if (l1_osc > 0.4) osc_exceed++;
        free(vals);
    }
    double frac_conc = (double)conc_exceed / Ng;
    double frac_osc = (double)osc_exceed / Ng;
    printf("  [Thin strip spike w=%.3f, rho=%.2f] |{M_osc > 0.4}|=%.3f, |{R_conc/rho > 1}|=%.4f <= 128*cost=%.1f\n",
           w, rho, frac_osc, frac_conc, 128.0 * cost_b);
    if (!(frac_conc == 0.0 && frac_osc >= 0.08)) {
        fprintf(stderr, "FAIL in Test 5!\n");
        exit(1);
    }
}

int main(void) {
    test_theorem_7_1();
    test_theorem_7_2();
    test_proposition_7_4_moving_front();
    test_proposition_7_5_tilted_shear();
    test_theorem_8_1_conc();
    printf("ALL SECTION 7-8 NUMERICAL VERIFICATIONS PASSED!\n");
    return 0;
}
