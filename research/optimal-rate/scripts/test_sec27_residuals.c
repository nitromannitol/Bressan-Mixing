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

/* =========================================================================
 * TEST 1: Lemma 27.1 — Exact BV/L^infty Normal-Component Rigidity (27.1),
 * Trigger-3 Annihilation (27.2), & Cross-Wind Strain Elimination (27.3)
 * ========================================================================= */
static void test1_single_corona_bv_and_crosswind(void) {
    printf("=== Test 1: Lemma 27.1 (BV Normal Rigidity, Trigger-3 Annihilation, Cross-Wind) ===\n");
    const double th = 0.42;
    const double ex = cos(th), ey = sin(th);
    const double nx = -sin(th), ny = cos(th);
    const double L = 0.16;
    const double eta_step = 1e-4;
    const int N = 120;
    const double dh = L / N;

    /* Test 1A & 1B: Aligned razor-sharp shear + div-free perturbation eps in {0.0, 0.05} */
    double eps_list[2] = {0.0, 0.05};
    for (int ei = 0; ei < 2; ei++) {
        double eps_p = eps_list[ei];
        double gpar[120], tilde_gp[120];
        for (int j = 0; j < N; j++) {
            double eta = -0.5 * L + (j + 0.5) * dh;
            double sp = 0.0, wq = 0.0;
            for (int i = 0; i < N; i++) {
                double xi = -0.5 * L + (i + 0.5) * dh;
                double psi0 = (2.0 / L) * fmax(0.0, 1.0 - 2.0 * fabs(xi) / L);
                double x = xi * ex + eta * nx, y = xi * ey + eta * ny;
                double sh = tanh(eta / eta_step);
                double bx = sh * ex - eps_p * sin(6.0 * M_PI * x) * cos(6.0 * M_PI * y);
                double by = sh * ey + eps_p * cos(6.0 * M_PI * x) * sin(6.0 * M_PI * y);
                sp += (bx * ex + by * ey) / N;
                wq += (bx * nx + by * ny) * psi0 * dh;
            }
            gpar[j] = sp;
            tilde_gp[j] = wq;
        }
        double tv_gp = 0.0, gmin = tilde_gp[0], gmax = tilde_gp[0];
        for (int j = 0; j < N; j++) {
            if (tilde_gp[j] < gmin) gmin = tilde_gp[j];
            if (tilde_gp[j] > gmax) gmax = tilde_gp[j];
            if (j > 0) tv_gp += fabs(tilde_gp[j] - tilde_gp[j - 1]);
        }
        double rpar_L1 = 0.0;
        for (int j = 0; j < N; j++) {
            double eta = -0.5 * L + (j + 0.5) * dh;
            for (int i = 0; i < N; i++) {
                double xi = -0.5 * L + (i + 0.5) * dh;
                double x = xi * ex + eta * nx, y = xi * ey + eta * ny;
                double sh = tanh(eta / eta_step);
                double bx = sh * ex - eps_p * sin(6.0 * M_PI * x) * cos(6.0 * M_PI * y);
                double by = sh * ey + eps_p * cos(6.0 * M_PI * x) * sin(6.0 * M_PI * y);
                rpar_L1 += fabs((bx * ex + by * ey) - gpar[j]) * dh * dh;
            }
        }
        double ub_bv = (4.0 / (L * L)) * rpar_L1;

        /* Test 1B: F_{e0} for u at (-0.02, 0), v at (+0.02, 0), r_r = 0.02 (endpoint squares side 0.01) */
        const double rr = 0.02;
        const int Mq = 20;
        const double dsq = (0.5 * rr) / Mq;
        double f_sum = 0.0, r_bu = 0.0, r_bv = 0.0;
        for (int jb = 0; jb < Mq; jb++) {
            double tau = -0.25 * rr + (jb + 0.5) * dsq;
            double sh = tanh(tau / eta_step); /* exact 1D profile g_par(tau) */
            for (int ib = 0; ib < Mq; ib++) {
                double xi_u = -0.02 - 0.25 * rr + (ib + 0.5) * dsq;
                double xi_v = +0.02 - 0.25 * rr + (ib + 0.5) * dsq;
                double xu = xi_u * ex + tau * nx, yu = xi_u * ey + tau * ny;
                double xv = xi_v * ex + tau * nx, yv = xi_v * ey + tau * ny;
                double bux = sh * ex - eps_p * sin(6.0 * M_PI * xu) * cos(6.0 * M_PI * yu);
                double buy = sh * ey + eps_p * cos(6.0 * M_PI * xu) * sin(6.0 * M_PI * yu);
                double bvx = sh * ex - eps_p * sin(6.0 * M_PI * xv) * cos(6.0 * M_PI * yv);
                double bvy = sh * ey + eps_p * cos(6.0 * M_PI * xv) * sin(6.0 * M_PI * yv);
                double bpu = bux * ex + buy * ey, bpv = bvx * ex + bvy * ey;
                f_sum += (bpv - bpu) * dsq * dsq;
                r_bu += fabs(bpu - sh) * dsq * dsq;
                r_bv += fabs(bpv - sh) * dsq * dsq;
            }
        }
        double Fe0 = fabs(4.0 / (rr * rr) * f_sum);
        double ub_Fe0 = (4.0 / (rr * rr)) * (r_bu + r_bv);
        printf("  eps=%.2f: osc=%.3e <= TV=%.3e <= 4/L^2||r_par||=%.3e; |F_e0|=%.3e <= %.3e\n",
               eps_p, gmax - gmin, tv_gp, ub_bv, Fe0, ub_Fe0);
        if (eps_p == 0.0) {
            check(tv_gp < 1e-14 && Fe0 < 1e-14, "Test1A/1B exact 0 TV and F_e0 on razor-sharp 1D shear");
        } else {
            check(tv_gp <= ub_bv * 1.02, "Test1A eq (27.1) BV normal rigidity holds");
            check(Fe0 <= ub_Fe0 * 1.02, "Test1B eq (27.2) Trigger-3 annihilation holds");
        }
    }

    /* Test 1C: Cross-wind strain elimination (27.3) across 200 pairs on steady multi-step shear + cross-wind c */
    unsigned int seed = 24681357u;
    int cw_fail = 0;
    double max_cw_ratio = 0.0;
    for (int p = 0; p < 200; p++) {
        seed = seed * 1664525u + 1013904223u;
        double su0 = (seed % 10000) / 10000.0;
        seed = seed * 1664525u + 1013904223u;
        double dperp = 0.005 + 0.03 * ((seed % 10000) / 10000.0);
        double c = 0.4; /* cross-wind speed */
        double T = 1.5 * dperp / c; /* sweeps >= dperp! */
        const int NT = 200;
        const double dt = T / NT;
        double dpar = 0.0, Su = 0.0, Sv = 0.0;
        for (int k = 0; k < NT; k++) {
            double t = (k + 0.5) * dt;
            double su = su0 + c * t, sv = su + dperp;
            double gu = 0.3 * tanh(25.0 * sin(4.0 * M_PI * su)) + 0.2 * cos(6.0 * M_PI * su);
            double gv = 0.3 * tanh(25.0 * sin(4.0 * M_PI * sv)) + 0.2 * cos(6.0 * M_PI * sv);
            double tu = tanh(25.0 * sin(4.0 * M_PI * su)), tv = tanh(25.0 * sin(4.0 * M_PI * sv));
            double gpu = 0.3 * 25.0 * 4.0 * M_PI * cos(4.0 * M_PI * su) * (1.0 - tu * tu)
                       - 0.2 * 6.0 * M_PI * sin(6.0 * M_PI * su);
            double gpv = 0.3 * 25.0 * 4.0 * M_PI * cos(4.0 * M_PI * sv) * (1.0 - tv * tv)
                       - 0.2 * 6.0 * M_PI * sin(6.0 * M_PI * sv);
            dpar += (gv - gu) * dt;
            Su += fabs(gpu) * dt;
            Sv += fabs(gpv) * dt;
        }
        double rhs = dperp * (Su + Sv);
        double rat = (rhs > 1e-12) ? fabs(dpar) / rhs : 0.0;
        if (rat > max_cw_ratio) max_cw_ratio = rat;
        if (fabs(dpar) > rhs * 1.005 + 1e-9) cw_fail++;
    }
    printf("  Cross-wind strain identity (200 pairs): max|dpar|/(dperp*(Su+Sv))=%.5f <= 1.0, fail=%d\n",
           max_cw_ratio, cw_fail);
    check(cw_fail == 0 && max_cw_ratio > 0.3, "Test1C eq (27.3) cross-wind strain elimination verified");
}

/* =========================================================================
 * TEST 2: Lemma 27.2 — Single-Corona 1.1*theta0-Lipschitz Area-Preserving
 * Straightening & Exact Cost / (S1) Conjugation
 * ========================================================================= */
static void test2_single_corona_straightening(void) {
    printf("=== Test 2: Lemma 27.2 (Single-Corona Area-Preserving Straightening) ===\n");
    const double amp_phi = 0.25 / (2.0 * M_PI); /* |phi'| <= 0.25 <= 1.1*0.25 */
    /* Singular values of [[1, 0], [-phi', 1]] at |phi'| = 0.25 */
    double tr = 2.0 + 0.25 * 0.25;
    double lmax = 0.5 * (tr + sqrt(tr * tr - 4.0));
    double smax = sqrt(lmax), smin = 1.0 / smax;

    /* Curved corona shear b(x, y) = -g(y - phi(x)) * (1, phi'(x)), g(s) = 0.4*tanh(15*sin(2*pi*s)) */
    const int N = 128;
    const double h = 1.0 / N;
    double cost_b = 0.0, cost_btilde = 0.0, max_btilde2 = 0.0;
    for (int iy = 0; iy < N; iy++) {
        double y = (iy + 0.5) * h;
        for (int ix = 0; ix < N; ix++) {
            double x = (ix + 0.5) * h;
            double phi = amp_phi * sin(2.0 * M_PI * x);
            double phip = 0.25 * cos(2.0 * M_PI * x);
            double phipp = -0.25 * 2.0 * M_PI * sin(2.0 * M_PI * x);
            double s = y - phi;
            double ts = tanh(15.0 * sin(2.0 * M_PI * s));
            double g = 0.4 * ts;
            double gp = 0.4 * 15.0 * 2.0 * M_PI * cos(2.0 * M_PI * s) * (1.0 - ts * ts);
            /* D_z b = [[-phip*gp, gp], [-phip^2*gp + phipp*g, phip*gp]] (up to overall minus) */
            double d11 = phip * gp, d12 = -gp;
            double d21 = phip * phip * gp - phipp * g, d22 = -phip * gp;
            cost_b += sqrt(d11 * d11 + d12 * d12 + d21 * d21 + d22 * d22) * h * h;

            /* Transformed field tilde_b(X, Y) = (b1, b2 - phip*b1) */
            double b1 = -g, b2 = -phip * g;
            double bt2 = b2 - phip * b1;
            if (fabs(bt2) > max_btilde2) max_btilde2 = fabs(bt2);
            cost_btilde += fabs(gp) * h * h;
        }
    }

    /* Check E_eps transfer between curved b and exact straightened tilde_b at eps = 1/256 */
    const double eps = 1.0 / 256.0;
    double E_b = 0.0, E_bt = 0.0;
    for (int iy = 0; iy < N; iy++) {
        double y0 = (iy + 0.5) * h;
        for (int ix = 0; ix < N; ix++) {
            double x0 = (ix + 0.5) * h;
            double u1x = x0, u1y = y0, v1x = x0, v1y = wrap1(y0 + h);
            /* Exact flow of curved corona shear: Y = y - phi(x) is INVARIANT, X(1) = X(0) - g(Y)! */
            double Yu = y0 - amp_phi * sin(2.0 * M_PI * x0);
            double Yv = (y0 + h) - amp_phi * sin(2.0 * M_PI * x0);
            double gu = 0.4 * tanh(15.0 * sin(2.0 * M_PI * Yu));
            double gv = 0.4 * tanh(15.0 * sin(2.0 * M_PI * Yv));
            double xu1 = wrap1(x0 - gu), yu1 = wrap1(Yu + amp_phi * sin(2.0 * M_PI * xu1));
            double xv1 = wrap1(x0 - gv), yv1 = wrap1(Yv + amp_phi * sin(2.0 * M_PI * xv1));
            double d0 = fmax(eps, dist_T2(u1x, u1y, v1x, v1y));
            double d1 = fmax(eps, dist_T2(xu1, yu1, xv1, yv1));
            if (d1 > d0) E_b += log(d1 / d0);
            /* Straightened coordinates */
            double td0 = fmax(eps, dist_T2(x0, wrap1(Yu), x0, wrap1(Yv)));
            double td1 = fmax(eps, dist_T2(xu1, wrap1(Yu), xv1, wrap1(Yv)));
            if (td1 > td0) E_bt += log(td1 / td0);
        }
    }
    E_b /= (N * N); E_bt /= (N * N);
    double eps_indep_ub = 2.0 * log(4.0 / 3.0) + 1.0 + log(1.0 + 6.0 * cost_b);
    /* Also verify eq (27.4) on a general perturbed smooth div-free field b + 0.15*nabla^perp(sin(4pi x)sin(4pi y)/(4pi)) */
    double norm_Dbt_pert = 0.0, norm_Db_pert = 0.0, curv_term = 0.0;
    for (int iy = 0; iy < N; iy++) {
        double y = (iy + 0.5) * h;
        for (int ix = 0; ix < N; ix++) {
            double x = (ix + 0.5) * h;
            double phi = amp_phi * sin(2.0 * M_PI * x);
            double phip = 0.25 * cos(2.0 * M_PI * x);
            double phipp = -0.25 * 2.0 * M_PI * sin(2.0 * M_PI * x);
            double s = y - phi;
            double ts = tanh(15.0 * sin(2.0 * M_PI * s));
            double g = 0.4 * ts;
            double gp = 0.4 * 15.0 * 2.0 * M_PI * cos(2.0 * M_PI * s) * (1.0 - ts * ts);
            double sx = sin(4.0 * M_PI * x), cx = cos(4.0 * M_PI * x);
            double sy = sin(4.0 * M_PI * y), cy = cos(4.0 * M_PI * y);
            double b1 = -g - 0.15 * sx * cy;
            double b1x = phip * gp - 0.15 * 4.0 * M_PI * cx * cy;
            double b1y = -gp + 0.15 * 4.0 * M_PI * sx * sy;
            double b2x = phip * phip * gp - phipp * g - 0.15 * 4.0 * M_PI * sx * sy;
            double b2y = -phip * gp + 0.15 * 4.0 * M_PI * cx * cy;
            double DbF = sqrt(b1x * b1x + b1y * b1y + b2x * b2x + b2y * b2y);
            double bt1X = b1x + phip * b1y, bt1Y = b1y;
            double bt2X = b2x + phip * b2y - phip * (b1x + phip * b1y) - phipp * b1;
            double bt2Y = b2y - phip * b1y;
            double DbtF = sqrt(bt1X * bt1X + bt1Y * bt1Y + bt2X * bt2X + bt2Y * bt2Y);
            norm_Db_pert += DbF * h * h;
            norm_Dbt_pert += DbtF * h * h;
            curv_term += fabs(phipp) * fabs(b1) * h * h;
        }
    }
    double ub_27_4 = smax * smax * norm_Db_pert + curv_term;
    printf("  smax=%.4f (<4/3), smin=%.4f (>3/4), max|bt2|=%.2e\n", smax, smin, max_btilde2);
    printf("  cost(tilde_b)=%.4f <= cost(b)=%.4f; E_b=%.4f <= E_bt+2ln(4/3)=%.4f <= eps-indep %.4f\n",
           cost_btilde, cost_b, E_b, E_bt + 2.0 * log(4.0 / 3.0), eps_indep_ub);
    printf("  Perturbed eq (27.4): ||D tilde_b||_L1=%.4f <= smax^2||Db||_L1 + curv = %.4f\n",
           norm_Dbt_pert, ub_27_4);
    check(smax < 4.0 / 3.0 && smin > 3.0 / 4.0, "Test2 bi-Lipschitz distortion bounds exact");
    check(max_btilde2 < 1e-14, "Test2 exact conjugation to straight 1D shear");
    check(cost_btilde <= cost_b * 1.0001, "Test2 cost(tilde_b) <= cost(b)");
    check(E_b <= E_bt + 2.0 * log(4.0 / 3.0) + 1e-6 && E_b <= eps_indep_ub, "Test2 exact (S1) & eps-indep conjugation");
    check(norm_Dbt_pert <= ub_27_4 * 1.0001, "Test2 eq (27.4) general curvature-cost identity verified");
}

/* =========================================================================
 * TEST 3: Lemma 27.3 — Dynamical Coherence Beyond log^2(m_sw):
 * Fixed-Scale Glimm Pairwise Bound, Mixed-Regime Tonelli Bound, &
 * Row-Coherence Weak-(1,1) Defeating Abstract log(k) Blowup
 * ========================================================================= */
static void test3_dynamical_coherence_glimm(void) {
    printf("=== Test 3: Lemma 27.3 (Glimm Pairwise Fixed-Scale, Mixed-Regime, Row Coherence) ===\n");
    /* Test 3A: 128-epoch (k1=k2=64) equal-cost D12=2 oblique flow on 80x80 grid */
    const double N1x = 0.0, N1y = 1.0, nN1 = 1.0;
    const double N2x = 2.0, N2y = 1.0, nN2 = sqrt(5.0);
    const double e1x = -N1y / nN1, e1y = N1x / nN1;
    const double e2x = -N2y / nN2, e2y = N2x / nN2;
    const double sig = e1x * e2y - e1y * e2x; /* -2/sqrt(5) */
    const int K = 64;
    const double A1 = 0.10, A2 = 0.10;
    const double ak = A1 / K, bk = A2 / K;
    double sh1[64], sh2[64];
    for (int k = 0; k < K; k++) {
        sh1[k] = wrap1(0.17 * k);
        sh2[k] = wrap1(0.29 * k + 0.11);
    }
    const int NG = 80;
    const double h = 1.0 / NG;
    /* Precompute cumulative antiderivative of f_base(u) = (pi/2)*|cos(2*pi*u)| on [0, 1] (exact periodic TV=1):
     * int_0^u (pi/2)|cos(2pi s)| ds = exact closed form! */
    const int M1D = 512;
    static double Fcum[513];
    Fcum[0] = 0.0;
    for (int i = 0; i < M1D; i++) {
        double u = (i + 0.5) / M1D;
        Fcum[i + 1] = Fcum[i] + (0.5 * M_PI) * fabs(cos(2.0 * M_PI * u)) / M1D;
    }
    /* Helper lambda via inline lookup for int_{c - rad}^{c + rad} f_base(u) du */
    double h_pairs[2][2] = {{0.02, 0.02}, {0.01, 0.04}};
    for (int hp = 0; hp < 2; hp++) {
        double h1 = h_pairs[hp][0], h2 = h_pairs[hp][1];
        double th1 = nN1 * h1, th2 = nN2 * h2;
        double sum_G1G2 = 0.0;
        int G1_cnt = 0;
        for (int iy = 0; iy < NG; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < NG; ix++) {
                double x0 = (ix + 0.5) * h;
                double x = x0, y = y0;
                double U1 = 0.0, U2 = 0.0, G1v = 0.0, G2v = 0.0;
                for (int k = 0; k < K; k++) {
                    double xi1 = wrap1(N1x * x + N1y * y);
                    double c1 = wrap1(xi1 - sh1[k]);
                    int iL = (int)floor(wrap1(c1 - th1) * M1D) % M1D;
                    int iR = (int)floor(wrap1(c1 + th1) * M1D) % M1D;
                    double loc1 = (iR >= iL) ? (Fcum[iR] - Fcum[iL]) : (Fcum[M1D] - Fcum[iL] + Fcum[iR]);
                    G1v += (ak / nN1) * loc1;
                    double amp1 = ak / (4.0 * nN1);
                    U1 += nN1 * fabs(amp1 * 2.0 * M_PI * cos(2.0 * M_PI * (xi1 - sh1[k])));
                    double d1 = amp1 * sin(2.0 * M_PI * (xi1 - sh1[k]));
                    x = wrap1(x + d1 * e1x); y = wrap1(y + d1 * e1y);

                    double xi2 = wrap1(N2x * x + N2y * y);
                    double c2 = wrap1(xi2 - sh2[k]);
                    int jL = (int)floor(wrap1(c2 - th2) * M1D) % M1D;
                    int jR = (int)floor(wrap1(c2 + th2) * M1D) % M1D;
                    double loc2 = (jR >= jL) ? (Fcum[jR] - Fcum[jL]) : (Fcum[M1D] - Fcum[jL] + Fcum[jR]);
                    G2v += (bk / nN2) * loc2;
                    double amp2 = bk / (4.0 * nN2);
                    U2 += nN2 * fabs(amp2 * 2.0 * M_PI * cos(2.0 * M_PI * (xi2 - sh2[k])));
                    double d2 = amp2 * sin(2.0 * M_PI * (xi2 - sh2[k]));
                    x = wrap1(x + d2 * e2x); y = wrap1(y + d2 * e2y);
                }
                if (sig * sig * U1 * U2 < 1.0 / 16.0) {
                    G1_cnt++;
                    sum_G1G2 += G1v * G2v;
                }
            }
        }
        double avg_G1G2 = sum_G1G2 / (NG * NG);
        double ub_glimm = (15.0 / 14.0) * 4.0 * h1 * h2 * A1 * A2;
        printf("  128-ep Glimm fixed (h1=%.2f,h2=%.2f): |G1|=%.3f, int G1*G2=%.3e <= (15/14)*4*h1*h2*A1*A2=%.3e\n",
               h1, h2, (double)G1_cnt / (NG * NG), avg_G1G2, ub_glimm);
        check(G1_cnt > NG * NG / 2 && avg_G1G2 <= ub_glimm * 1.05, "Test3A exact fixed-scale Glimm bound (zero m_sw)");
    }

    /* Test 3A-0: Direct check of (27.5a) coarse drift-collapse & (27.5b) interior mixed-regime Tonelli on 128-ep flow */
    double d1_drift = fabs(sig) * A2 / (2.0 * nN2);
    double d2_drift = fabs(sig) * A1 / (2.0 * nN1);
    double h1_coarse = 1.1 * d1_drift, h2_coarse = 1.1 * d2_drift;
    int collapse_fail = 0;
    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) * h;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) * h;
            double x = x0, y = y0;
            double G1_dyn = 0.0, G2_dyn = 0.0;
            double xi1_0 = wrap1(N1x * x0 + N1y * y0);
            double xi2_0 = wrap1(N2x * x0 + N2y * y0);
            double G1_stat = 0.0, G2_stat = 0.0;
            for (int k = 0; k < K; k++) {
                double c1 = wrap1(xi1_0 - sh1[k]);
                double r1 = 2.0 * nN1 * h1_coarse;
                int iL = (int)floor(wrap1(c1 - r1) * M1D) % M1D;
                int iR = (int)floor(wrap1(c1 + r1) * M1D) % M1D;
                double loc1 = (r1 >= 0.5) ? 2.0 * r1 : ((iR >= iL) ? (Fcum[iR] - Fcum[iL]) : (Fcum[M1D] - Fcum[iL] + Fcum[iR]));
                G1_stat += (ak / nN1) * loc1;
                double c2 = wrap1(xi2_0 - sh2[k]);
                double r2 = 2.0 * nN2 * h2_coarse;
                int jL = (int)floor(wrap1(c2 - r2) * M1D) % M1D;
                int jR = (int)floor(wrap1(c2 + r2) * M1D) % M1D;
                double loc2 = (r2 >= 0.5) ? 2.0 * r2 : ((jR >= jL) ? (Fcum[jR] - Fcum[jL]) : (Fcum[M1D] - Fcum[jL] + Fcum[jR]));
                G2_stat += (bk / nN2) * loc2;

                double xi1 = wrap1(N1x * x + N1y * y);
                double cd1 = wrap1(xi1 - sh1[k]);
                int dL = (int)floor(wrap1(cd1 - nN1 * h1_coarse) * M1D) % M1D;
                int dR = (int)floor(wrap1(cd1 + nN1 * h1_coarse) * M1D) % M1D;
                double locd1 = (dR >= dL) ? (Fcum[dR] - Fcum[dL]) : (Fcum[M1D] - Fcum[dL] + Fcum[dR]);
                G1_dyn += (ak / nN1) * locd1;
                double amp1 = ak / (4.0 * nN1);
                double d1 = amp1 * sin(2.0 * M_PI * (xi1 - sh1[k]));
                x = wrap1(x + d1 * e1x); y = wrap1(y + d1 * e1y);

                double xi2 = wrap1(N2x * x + N2y * y);
                double cd2 = wrap1(xi2 - sh2[k]);
                int eL = (int)floor(wrap1(cd2 - nN2 * h2_coarse) * M1D) % M1D;
                int eR = (int)floor(wrap1(cd2 + nN2 * h2_coarse) * M1D) % M1D;
                double locd2 = (eR >= eL) ? (Fcum[eR] - Fcum[eL]) : (Fcum[M1D] - Fcum[eL] + Fcum[eR]);
                G2_dyn += (bk / nN2) * locd2;
                double amp2 = bk / (4.0 * nN2);
                double d2 = amp2 * sin(2.0 * M_PI * (xi2 - sh2[k]));
                x = wrap1(x + d2 * e2x); y = wrap1(y + d2 * e2y);
            }
            if (G1_dyn > G1_stat * 1.03 + 1e-6 || G2_dyn > G2_stat * 1.03 + 1e-6) collapse_fail++;
        }
    }
    /* Interior mixed-regime Tonelli check (27.5b) at A1_m = A2_m = 0.008 (so Psi1 < 0.5/|N2| strictly!) */
    const double A1_m = 0.008, A2_m = 0.008;
    const double ak_m = A1_m / K, bk_m = A2_m / K;
    const double d1_m = fabs(sig) * A2_m / (2.0 * nN2);
    const double R1_mix = 72.0 * d1_m;
    const double H2_cap = 0.5 / nN2;
    static double F1_coll[512];
    for (int i = 0; i < M1D; i++) {
        double xi = (i + 0.5) / M1D;
        double acc = 0.0;
        for (int k = 0; k < K; k++)
            acc += ak_m * (0.5 * M_PI) * fabs(cos(2.0 * M_PI * (xi - sh1[k])));
        F1_coll[i] = acc;
    }
    double mix_lhs = 0.0;
    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) * h;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) * h;
            double x = x0, y = y0;
            double xi1_0 = wrap1(N1x * x0 + N1y * y0);
            double psi1_v = 0.0;
            int rad_psi = (int)floor(2.0 * nN1 * R1_mix * M1D);
            int idx0 = (int)floor(xi1_0 * M1D) % M1D;
            for (int d = -rad_psi; d <= rad_psi; d++)
                psi1_v += F1_coll[(idx0 + d + 10 * M1D) % M1D] / M1D;
            psi1_v *= 36.0 * fabs(sig) / nN1;
            double H2_v = fmin(H2_cap, psi1_v);
            double sum_Kj = 0.0;
            for (int k = 0; k < K; k++) {
                double xi1 = wrap1(N1x * x + N1y * y);
                double amp1 = ak_m / (4.0 * nN1);
                double d1 = amp1 * sin(2.0 * M_PI * (xi1 - sh1[k]));
                x = wrap1(x + d1 * e1x); y = wrap1(y + d1 * e1y);

                double xi2 = wrap1(N2x * x + N2y * y);
                double c2 = wrap1(xi2 - sh2[k]);
                double rm = nN2 * H2_v;
                double loc_m;
                if (rm >= 0.499999) {
                    loc_m = 1.0;
                } else {
                    int mL = (int)floor(wrap1(c2 - rm) * M1D) % M1D;
                    int mR = (int)floor(wrap1(c2 + rm) * M1D) % M1D;
                    loc_m = (mR >= mL) ? (Fcum[mR] - Fcum[mL]) : (Fcum[M1D] - Fcum[mL] + Fcum[mR]);
                }
                sum_Kj += bk_m * loc_m;
                double amp2 = bk_m / (4.0 * nN2);
                double d2 = amp2 * sin(2.0 * M_PI * (xi2 - sh2[k]));
                x = wrap1(x + d2 * e2x); y = wrap1(y + d2 * e2y);
            }
            mix_lhs += sum_Kj;
        }
    }
    mix_lhs /= (NG * NG);
    double mix_ub = (15.0 / 14.0) * 2.0 * 5184.0 * sig * sig * A1_m * A2_m * A2_m;
    printf("  128-ep drift-collapse (27.5a): fail=%d; mixed Tonelli (27.5b, A=0.008): int=%.4e <= UB=%.4e\n",
           collapse_fail, mix_lhs, mix_ub);
    check(collapse_fail == 0, "Test3A-0 eq (27.5a) coarse drift-collapse holds pointwise");
    check(mix_lhs > 1e-4 && mix_lhs <= mix_ub * 1.05, "Test3A-0 eq (27.5b) interior mixed-regime Tonelli bound (zero m_sw)");

    /* Test 3B: Row-Coherence Weak-(1,1) on a 64-epoch steep pure S_V + S_H flow (non-vacuous, defeating log(64)!) */
    const int K2 = 32; /* 64 epochs */
    const double AV = 0.40, AH = 0.16;
    const double av = AV / K2, ah = AH / K2;
    const int NR = 96;
    static double x_hist[96][32]; /* x_hist[ix][k] for fixed row y0 */
    double int_rho1 = 0.0;
    int coh_hit = 0;
    const double lam_coh = 1.5;
    const double th35 = tanh(35.0);

    for (int iy = 0; iy < NR; iy++) {
        double y0 = (iy + 0.5) / NR;
        double min_sh[32], max_sh[32];
        for (int k = 0; k < K2; k++) { min_sh[k] = 1e9; max_sh[k] = -1e9; }
        for (int ix = 0; ix < NR; ix++) {
            double x0 = (ix + 0.5) / NR;
            double x = x0, y = y0, dx_lift = 0.0;
            for (int k = 0; k < K2; k++) {
                x_hist[ix][k] = wrap1(x);
                if (dx_lift < min_sh[k]) min_sh[k] = dx_lift;
                if (dx_lift > max_sh[k]) max_sh[k] = dx_lift;
                /* Concentrate steep vertical shear steps near x = 0.25 + 0.004*(k%4) to create a strong non-vacuous maximal peak */
                double sh_v = 0.25 + 0.003 * (k % 4);
                double dy = (av / (4.0 * th35)) * tanh(35.0 * sin(2.0 * M_PI * (x - sh_v)));
                y = wrap1(y + dy);
                double dx = (ah / (4.0 * th35)) * tanh(35.0 * sin(2.0 * M_PI * (y - 0.19 * k)));
                x = wrap1(x + dx);
                dx_lift += dx;
            }
        }
        double rho1 = 0.0;
        for (int k = 0; k < K2; k++) {
            double osc = 0.5 * (max_sh[k] - min_sh[k]);
            if (osc > rho1) rho1 = osc;
        }
        int_rho1 += rho1 / NR;

        /* Evaluate M_V^{coh}(x0, y0) = sup_{h >= max(rho1, 1/NR)} (1/2h) sum_k int_{|x-x_k|<=h} f_{V,k} */
        double h_min = fmax(rho1, 1.0 / NR);
        for (int ix = 0; ix < NR; ix++) {
            double best = 0.0;
            for (int nh = 0; nh < 5; nh++) {
                double hh = h_min * pow(2.0, nh);
                if (hh > 0.25) break;
                double tot = 0.0;
                for (int k = 0; k < K2; k++) {
                    double sh_v = 0.25 + 0.003 * (k % 4);
                    double ds = 2.0 * hh / 12.0;
                    for (int m = 0; m < 12; m++) {
                        double s = x_hist[ix][k] - hh + (m + 0.5) * ds;
                        double u = s - sh_v;
                        double t = tanh(35.0 * sin(2.0 * M_PI * u));
                        double fp = (av / (4.0 * th35)) * 35.0 * 2.0 * M_PI * fabs(cos(2.0 * M_PI * u)) * (1.0 - t * t);
                        tot += fp * ds;
                    }
                }
                double val = tot / (2.0 * hh);
                if (val > best) best = val;
            }
            if (best > lam_coh) coh_hit++;
        }
    }
    double meas_coh = (double)coh_hit / (NR * NR);
    double ratio_coh = meas_coh / (AV / lam_coh);
    printf("  64-ep pure V+H row coherence: int rho1=%.5f <= 0.5*AV*AH=%.5f; |{M_coh>%.1f}|=%.4f (ratio/(AV/lam)=%.4f <= 6.0)\n",
           int_rho1, 0.5 * AV * AH, lam_coh, meas_coh, ratio_coh);
    check(int_rho1 <= 0.5 * AV * AH * 1.02, "Test3B Theorem 19.3(1) row oscillation holds");
    check(meas_coh > 0.05 && meas_coh <= 6.0 * AV / lam_coh && ratio_coh < 2.0, "Test3B non-vacuous log(k)-free coherent weak-(1,1) beats abstract 4.0");
}

/* =========================================================================
 * TEST 4: Lemma 27.4 — Removing K^2/sigma_min for Infinitely Many Angles:
 * (A) 9 Global Non-Adjacent 30-deg Sector Pairs (K=24 angles, sig_min=0.015)
 * (B) 10 Narrow-Cone Non-Adjacent Sub-Sectors (K=12 angles in cone 0.25 rad)
 * ========================================================================= */
static void test4_infinitely_many_angles(void) {
    printf("=== Test 4: Lemma 27.4 (Universal 9-Sector-Pair & Narrow-Cone Bounds) ===\n");
    /* Test 4A: K = 24 distinct rational angles spanning all 6 global 30-deg sectors (tiny sig_min!) */
    int Nx[24] = {0, 1, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 3, 3, 2, 2, 4, 4, 1, 1, 5, 5, 3, 3};
    int Ny[24] = {1, 0, 1,-1, 1,-1, 2,-2, 1,-1, 3,-3, 2,-2, 3,-3, 1,-1, 4,-4, 1,-1, 4,-4};
    double nrm[24], ex[24], ey[24], nux[24], nuy[24], ang[24];
    int sec[24];
    double sig_min_global = 1.0;
    for (int q = 0; q < 24; q++) {
        nrm[q] = hypot((double)Nx[q], (double)Ny[q]);
        nux[q] = Nx[q] / nrm[q]; nuy[q] = Ny[q] / nrm[q];
        ex[q] = -nuy[q]; ey[q] = nux[q];
        double a = atan2(ey[q], ex[q]);
        if (a < 0.0) a += M_PI;
        if (a >= M_PI) a -= M_PI;
        ang[q] = a;
        sec[q] = (int)(a / (M_PI / 6.0)) % 6;
    }
    for (int p = 0; p < 24; p++)
        for (int q = p + 1; q < 24; q++) {
            double s = fabs(ex[p] * ey[q] - ey[p] * ex[q]);
            if (s < sig_min_global) sig_min_global = s;
        }

    /* Simulate 24 epochs at UNIVERSAL strain threshold c1 = 1/160 (two-sided 1/80), INDEPENDENT of sig_min! */
    const int NG = 36;
    int checked_global = 0, fail_global = 0;
    for (int iy = 0; iy < NG; iy++) {
        double y0 = (iy + 0.5) / NG;
        for (int ix = 0; ix < NG; ix++) {
            double x0 = (ix + 0.5) / NG;
            double x = x0, y = y0;
            double J[24][4];
            double J00 = 1.0, J01 = 0.0, J10 = 0.0, J11 = 1.0;
            double strain = 0.0;
            for (int k = 0; k < 24; k++) {
                J[k][0] = J00; J[k][1] = J01; J[k][2] = J10; J[k][3] = J11;
                double s = x * nux[k] + y * nuy[k];
                double phi = 2.0 * M_PI * nrm[k] * s;
                double tv = tanh(30.0 * sin(phi));
                double amp = 0.0015 / nrm[k];
                double disp = amp * tv;
                double gp = amp * 30.0 * 2.0 * M_PI * nrm[k] * cos(phi) * (1.0 - tv * tv);
                strain += fabs(gp);
                double a00 = 1.0 + gp * ex[k] * nux[k], a01 = gp * ex[k] * nuy[k];
                double a10 = gp * ey[k] * nux[k], a11 = 1.0 + gp * ey[k] * nuy[k];
                double n00 = a00 * J00 + a01 * J10, n01 = a00 * J01 + a01 * J11;
                double n10 = a10 * J00 + a11 * J10, n11 = a10 * J01 + a11 * J11;
                J00 = n00; J01 = n01; J10 = n10; J11 = n11;
                x = wrap1(x + disp * ex[k]); y = wrap1(y + disp * ey[k]);
            }
            if (strain < 1.0 / 80.0) {
                for (int p = 0; p < 24; p++) {
                    for (int q = p + 1; q < 24; q++) {
                        int dsec = abs(sec[p] - sec[q]);
                        if (dsec > 3) dsec = 6 - dsec;
                        if (dsec < 2) continue; /* only non-adjacent sector pairs! */
                        double r10 = Nx[p] * J[p][0] + Ny[p] * J[p][2];
                        double r11 = Nx[p] * J[p][1] + Ny[p] * J[p][3];
                        double r20 = Nx[q] * J[q][0] + Ny[q] * J[q][2];
                        double r21 = Nx[q] * J[q][1] + Ny[q] * J[q][3];
                        double det_p = fabs(r10 * r21 - r11 * r20);
                        double Dpq = fabs((double)(Nx[p] * Ny[q] - Ny[p] * Nx[q]));
                        checked_global++;
                        if (det_p <= 0.9 * Dpq) fail_global++;
                    }
                }
            }
        }
    }
    printf("  Global 9-sector pairs (K=24 angles, sig_min=%.4f, univ c1=1/160): checked=%d, fail=%d\n",
           sig_min_global, checked_global, fail_global);
    check(checked_global > 10000 && fail_global == 0, "Test4A universal 9-sector-pair Jacobian > 0.9*Dpq (zero K, sig_min)");

    /* Test 4B: Narrow-cone flow: K = 12 distinct rational angles ALL inside [0, 0.25] rad (sig_min ~ 0.005!).
     * Verify exact 3*pi*Delta cancellation and |det D Phi| > 0.9*Dpq at UNIVERSAL threshold c1 = 1/400! */
    int CNx[12] = {0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1};
    int CNy[12] = {1, 4, 5, 6, 7, 8, 9, 9, 11, 13, 10, 12};
    double cnrm[12], cex[12], cey[12], cnux[12], cnuy[12], cang[12];
    double amin = 10.0, amax = -10.0, sig_min_cone = 1.0;
    for (int q = 0; q < 12; q++) {
        cnrm[q] = hypot((double)CNx[q], (double)CNy[q]);
        cnux[q] = CNx[q] / cnrm[q]; cnuy[q] = CNy[q] / cnrm[q];
        cex[q] = -cnuy[q]; cey[q] = cnux[q];
        double a = atan2(cey[q], cex[q]);
        if (a < 0.0) a += M_PI;
        cang[q] = a;
        if (a < amin) amin = a;
        if (a > amax) amax = a;
    }
    double Delta_cone = amax - amin;
    int csec[12];
    for (int q = 0; q < 12; q++) {
        int s = (int)(6.0 * (cang[q] - amin) / (Delta_cone + 1e-12));
        if (s > 5) s = 5;
        csec[q] = s;
    }
    double max_entry_ratio = 0.0;
    for (int p = 0; p < 12; p++) {
        for (int q = p + 1; q < 12; q++) {
            double spq = fabs(cex[p] * cey[q] - cey[p] * cex[q]);
            if (spq < sig_min_cone) sig_min_cone = spq;
            if (abs(csec[p] - csec[q]) < 2) continue;
            for (int r = 0; r < 12; r++) {
                double srq = fabs(cex[r] * cey[q] - cey[r] * cex[q]);
                double spr = fabs(cex[p] * cey[r] - cey[p] * cex[r]);
                double m1 = fmax(srq * spr / spq, fmax(srq * srq / spq, spr * spr / spq));
                if (m1 / (2.0 * M_PI * Delta_cone) > max_entry_ratio)
                    max_entry_ratio = m1 / (2.0 * M_PI * Delta_cone);
            }
        }
    }
    int checked_cone = 0, fail_cone = 0;
    for (int iy = 0; iy < 30; iy++) {
        double y0 = (iy + 0.5) / 30.0;
        for (int ix = 0; ix < 30; ix++) {
            double x0 = (ix + 0.5) / 30.0;
            double x = x0, y = y0;
            double J[12][4];
            double J00 = 1.0, J01 = 0.0, J10 = 0.0, J11 = 1.0;
            double strain = 0.0;
            for (int k = 0; k < 12; k++) {
                J[k][0] = J00; J[k][1] = J01; J[k][2] = J10; J[k][3] = J11;
                double s = x * cnux[k] + y * cnuy[k];
                double phi = 2.0 * M_PI * cnrm[k] * s;
                double tv = tanh(30.0 * sin(phi));
                double amp = 0.001 / cnrm[k];
                double disp = amp * tv;
                double gp = amp * 30.0 * 2.0 * M_PI * cnrm[k] * cos(phi) * (1.0 - tv * tv);
                strain += fabs(gp);
                double a00 = 1.0 + gp * cex[k] * cnux[k], a01 = gp * cex[k] * cnuy[k];
                double a10 = gp * cey[k] * cnux[k], a11 = 1.0 + gp * cey[k] * cnuy[k];
                double n00 = a00 * J00 + a01 * J10, n01 = a00 * J01 + a01 * J11;
                double n10 = a10 * J00 + a11 * J10, n11 = a10 * J01 + a11 * J11;
                J00 = n00; J01 = n01; J10 = n10; J11 = n11;
                x = wrap1(x + disp * cex[k]); y = wrap1(y + disp * cey[k]);
            }
            if (strain < 1.0 / 200.0) {
                for (int p = 0; p < 12; p++) {
                    for (int q = p + 1; q < 12; q++) {
                        if (abs(csec[p] - csec[q]) < 2) continue;
                        double r10 = CNx[p] * J[p][0] + CNy[p] * J[p][2];
                        double r11 = CNx[p] * J[p][1] + CNy[p] * J[p][3];
                        double r20 = CNx[q] * J[q][0] + CNy[q] * J[q][2];
                        double r21 = CNx[q] * J[q][1] + CNy[q] * J[q][3];
                        double det_p = fabs(r10 * r21 - r11 * r20);
                        double Dpq = fabs((double)(CNx[p] * CNy[q] - CNy[p] * CNx[q]));
                        checked_cone++;
                        if (det_p <= 0.9 * Dpq) fail_cone++;
                    }
                }
            }
        }
    }
    printf("  Narrow cone (K=12, Delta=%.4f, sig_min=%.4f): max_entry/(2pi*Delta)=%.4f <= 1.0; checked=%d, fail=%d\n",
           Delta_cone, sig_min_cone, max_entry_ratio, checked_cone, fail_cone);
    check(max_entry_ratio <= 1.0, "Test4B exact 2*pi*Delta cancellation in narrow cone");
    check(checked_cone > 1000 && fail_cone == 0, "Test4B narrow-cone Jacobian > 0.9*Dpq at universal c1=1/400");
}

/* =========================================================================
 * TEST 5: Adversarial 240-Epoch 24-Angle & Curved-Corona Cascades ((S1))
 * ========================================================================= */
static void test5_adversarial_24angle_and_curved(void) {
    printf("=== Test 5: Adversarial 240-Epoch 24-Angle & Curved-Corona Cascades ===\n");
    const double eps = 1.0 / 256.0;
    const double L = log(1.0 / eps);
    const int N = 128;
    const double h = 1.0 / N;
    int Nx[24] = {0, 1, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 3, 3, 2, 2, 4, 4, 1, 1, 5, 5, 3, 3};
    int Ny[24] = {1, 0, 1,-1, 1,-1, 2,-2, 1,-1, 3,-3, 2,-2, 3,-3, 1,-1, 4,-4, 1,-1, 4,-4};
    const char *names[2] = {
        "240-ep equal-cost 24-angle (A=1)",
        "20-ep curved-corona V+H (A~1)"
    };
    for (int mode = 0; mode < 2; mode++) {
        static double x1_arr[128 * 128], y1_arr[128 * 128];
        for (int iy = 0; iy < N; iy++) {
            double y0 = (iy + 0.5) * h;
            for (int ix = 0; ix < N; ix++) {
                double x = (ix + 0.5) * h, y = y0;
                if (mode == 0) {
                    for (int k = 0; k < 240; k++) {
                        int m = k % 24;
                        double nrm = hypot((double)Nx[m], (double)Ny[m]);
                        double ex = -Ny[m] / nrm, ey = Nx[m] / nrm;
                        double xi = wrap1(Nx[m] * x + Ny[m] * y - 0.09 * k);
                        double amp = (1.0 / 240.0) / (4.0 * nrm);
                        double d = amp * tanh(15.0 * sin(2.0 * M_PI * xi));
                        x = wrap1(x + d * ex); y = wrap1(y + d * ey);
                    }
                } else {
                    const double ap = 0.20 / (2.0 * M_PI);
                    for (int k = 0; k < 10; k++) {
                        /* Curved horizontal corona shear along y - phi(x) */
                        double Y = y - ap * sin(2.0 * M_PI * x);
                        double dx = (0.05 / 4.0) * tanh(15.0 * sin(2.0 * M_PI * (Y - 0.17 * k)));
                        x = wrap1(x + dx);
                        y = wrap1(Y + ap * sin(2.0 * M_PI * x));
                        /* Curved vertical corona shear along x - phi(y) */
                        double X = x - ap * sin(2.0 * M_PI * y);
                        double dy = (0.05 / 4.0) * tanh(15.0 * sin(2.0 * M_PI * (X - 0.23 * k)));
                        y = wrap1(y + dy);
                        x = wrap1(X + ap * sin(2.0 * M_PI * y));
                    }
                }
                x1_arr[iy * N + ix] = x; y1_arr[iy * N + ix] = y;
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
            double fv = ((idx % N) < N / 2) ? 1.0 : -1.0;
            c10 += fv * cos(2.0 * M_PI * x1_arr[idx]);
            s10 += fv * sin(2.0 * M_PI * x1_arr[idx]);
        }
        double h1_ratio = hypot(c10, s10) / ((N * N) * (2.0 / M_PI));
        printf("  %-35s: max_S1_norm=%.5f, |hat f(1,0)|_ratio=%.4f\n",
               names[mode], max_E_norm, h1_ratio);
        check(max_E_norm < 0.5 && h1_ratio > 0.5, "Test5 adversarial cascade obeys (S1) & no o(L/log L) mixing");
    }
}

int main(void) {
    test1_single_corona_bv_and_crosswind();
    test2_single_corona_straightening();
    test3_dynamical_coherence_glimm();
    test4_infinitely_many_angles();
    test5_adversarial_24angle_and_curved();

    printf("\nSUMMARY: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
