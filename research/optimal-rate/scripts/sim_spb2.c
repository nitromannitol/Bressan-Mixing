#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

// Felzenszwalb & Huttenlocher 1D squared Euclidean distance transform (periodic of length N)
static void edt1d_periodic(const double *f, double *out, int N, int *v, double *z, double *f2) {
    // Repeat f twice (actually 3*N to handle periodicity cleanly)
    int M = 3 * N;
    for (int i = 0; i < M; i++) f2[i] = f[i % N];
    int k = 0;
    v[0] = 0;
    z[0] = -1e30;
    z[1] = 1e30;
    for (int q = 1; q < M; q++) {
        double s;
        while (1) {
            int p = v[k];
            s = ((f2[q] + (double)q * q) - (f2[p] + (double)p * p)) / (2.0 * (q - p));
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
    k = 0;
    for (int q = N; q < 2 * N; q++) {
        while (z[k + 1] < q) k++;
        int p = v[k];
        double d = (double)(q - p);
        out[q - N] = d * d + f2[p];
    }
}

static double cooperman_energy(const unsigned char *grid, int N, double *tmp1, double *tmp2, int *v, double *z, double *f2) {
    const double INF = 1e18;
    // Step 1: 1D along y for each x
    double *col = (double *)malloc(N * sizeof(double));
    for (int x = 0; x < N; x++) {
        for (int y = 0; y < N; y++) {
            col[y] = grid[x * N + y] ? INF : 0.0;
        }
        edt1d_periodic(col, tmp1 + x * N, N, v, z, f2);
    }
    // Step 2: 1D along x for each y
    for (int y = 0; y < N; y++) {
        for (int x = 0; x < N; x++) {
            col[x] = tmp1[x * N + y];
        }
        edt1d_periodic(col, tmp2 + y * N, N, v, z, f2);
    }
    free(col);
    double sum = 0.0;
    for (int x = 0; x < N; x++) {
        for (int y = 0; y < N; y++) {
            if (grid[x * N + y]) {
                double d = sqrt(tmp2[y * N + x]) / (double)N;
                if (d < 0.5 / N) d = 0.5 / N;
                sum += log(1.0 / d);
            }
        }
    }
    return sum / ((double)N * N);
}

typedef struct {
    long long label;
    int suborder;
    char kind;
    int a, b, c;
} MapOp;

static int cmp_op(const void *p1, const void *p2) {
    const MapOp *x = (const MapOp *)p1;
    const MapOp *y = (const MapOp *)p2;
    if (x->label != y->label) return (x->label < y->label) ? -1 : 1;
    return x->suborder - y->suborder;
}

static void run_spb(int B, int J, int sub) {
    int h_inv = 1;
    for (int i = 0; i < J; i++) h_inv *= B;
    int N = h_inv * sub;
    int tau_c = sub / 4;
    int h_c = sub;

    int cap = 4 * h_inv + 10 * h_inv + 100;
    MapOp *ops = (MapOp *)malloc(cap * sizeof(MapOp));
    int n_ops = 0;

    int n_shears = 4 * h_inv;
    for (int k = 0; k < n_shears; k++) {
        int t_c = k * tau_c + tau_c / 2;
        ops[n_ops++] = (MapOp){2LL * k + 1, 0, 'S', t_c, B * tau_c, 0};
    }
    for (int j = 1; j <= J; j++) {
        int ell_c = h_c;
        for (int k = 1; k < j; k++) ell_c *= B;
        int Delta_c = (B * ell_c) / 2;
        int n_cols = N / ell_c;
        for (int m = 1; m <= n_cols; m++) {
            int e_c = m * ell_c;
            long long t1 = (long long)(e_c + ell_c / 4) * 2 / tau_c;
            long long t2 = (long long)(e_c + 3 * ell_c / 4) * 2 / tau_c;
            if (n_ops + 5 >= cap) { cap *= 2; ops = (MapOp *)realloc(ops, cap * sizeof(MapOp)); }
            ops[n_ops++] = (MapOp){t1, 0, 'Q', e_c, ell_c, Delta_c};
            if (e_c <= N - 2 * ell_c) {
                ops[n_ops++] = (MapOp){t1, 1, 'E', e_c, ell_c, 0};
                ops[n_ops++] = (MapOp){t2, 2, 'E', e_c, ell_c, 0};
            } else {
                ops[n_ops++] = (MapOp){t1, 1, 'T', e_c, ell_c, Delta_c};
            }
        }
    }
    qsort(ops, n_ops, sizeof(MapOp), cmp_op);

    unsigned char *g = (unsigned char *)calloc(N * N, 1);
    unsigned char *gn = (unsigned char *)calloc(N * N, 1);
    for (int x = 0; x < N; x++)
        for (int y = 0; y < N / 2; y++)
            g[x * N + y] = 1;

    double *tmp1 = (double *)malloc(N * N * sizeof(double));
    double *tmp2 = (double *)malloc(N * N * sizeof(double));
    int *v = (int *)malloc((3 * N + 2) * sizeof(int));
    double *z = (double *)malloc((3 * N + 2) * sizeof(double));
    double *f2 = (double *)malloc((3 * N + 2) * sizeof(double));

    double E_cur = cooperman_energy(g, N, tmp1, tmp2, v, z, f2);
    double E_start = E_cur;
    double dE_S = 0, dE_Q = 0, dE_E = 0, dE_T = 0;
    double pE_S = 0, pE_Q = 0, pE_E = 0, pE_T = 0;
    double dE_E_by_lvl[10] = {0}, dE_Q_by_lvl[10] = {0};

    // Apply W^{-1} in reverse order
    for (int idx = n_ops - 1; idx >= 0; idx--) {
        MapOp op = ops[idx];
        memcpy(gn, g, N * N);
        if (op.kind == 'S') {
            int t_c = op.a, shift = op.b;
            for (int x = t_c; x < N; x++)
                for (int y = 0; y < N; y++)
                    gn[x * N + y] = g[x * N + ((y + shift) % N)];
        } else if (op.kind == 'T') {
            int e_c = op.a, ell_c = op.b, Delta_c = op.c;
            for (int x = e_c - ell_c / 2; x < e_c; x++)
                for (int y = 0; y < N; y++)
                    gn[x * N + y] = g[x * N + ((y + Delta_c) % N)];
        } else if (op.kind == 'E') {
            int e_c = op.a, ell_c = op.b;
            int r0 = e_c - ell_c / 2, p0 = e_c + ell_c, w = ell_c / 2;
            for (int dx = 0; dx < w; dx++) {
                memcpy(gn + (r0 + dx) * N, g + (p0 + dx) * N, N);
                memcpy(gn + (p0 + dx) * N, g + (r0 + dx) * N, N);
            }
        } else if (op.kind == 'Q') {
            int e_c = op.a, ell_c = op.b, Delta_c = op.c;
            int x0 = e_c - ell_c;
            int Bell = 2 * Delta_c;
            for (int y0 = 0; y0 < N; y0 += ell_c) {
                int in_A = ((y0 % Bell) < Delta_c);
                for (int ix = 0; ix < ell_c; ix++) {
                    for (int iy = 0; iy < ell_c; iy++) {
                        int fx, fy;
                        if (in_A) { fx = iy; fy = ell_c - 1 - ix; }
                        else      { fx = ell_c - 1 - iy; fy = ix; }
                        gn[(x0 + ix) * N + (y0 + iy)] = g[(x0 + fx) * N + (y0 + fy)];
                    }
                }
            }
        }
        unsigned char *sw = g; g = gn; gn = sw;
        double E_new = cooperman_energy(g, N, tmp1, tmp2, v, z, f2);
        double diff = E_new - E_cur;
        if (op.kind == 'S') { dE_S += diff; if (diff > 0) pE_S += diff; }
        else if (op.kind == 'Q') {
            dE_Q += diff; if (diff > 0) pE_Q += diff;
            int lvl = 0; int tmp_l = op.b / h_c; while (tmp_l > 1) { tmp_l /= B; lvl++; }
            dE_Q_by_lvl[lvl] += diff;
        } else if (op.kind == 'E') {
            dE_E += diff; if (diff > 0) pE_E += diff;
            int lvl = 0; int tmp_l = op.b / h_c; while (tmp_l > 1) { tmp_l /= B; lvl++; }
            dE_E_by_lvl[lvl] += diff;
        } else if (op.kind == 'T') { dE_T += diff; if (diff > 0) pE_T += diff; }
        E_cur = E_new;
    }

    int err = 0;
    for (int x = 0; x < N; x++)
        for (int y = 0; y < N; y++) {
            unsigned char target = ((y % h_c) < (h_c / 2)) ? 1 : 0;
            if (g[x * N + y] != target) err++;
        }

    printf("B=%d, J=%d, N=%d, 1/h=%d, n_ops=%d, err=%d\n", B, J, N, h_inv, n_ops, err);
    printf("  E_start=%.4f, E_end=%.4f, total_dE=%.4f (0.5*log(1/h)=%.4f)\n",
           E_start, E_cur, E_cur - E_start, 0.5 * log((double)h_inv));
    printf("  net dE: S=%.4f, Q=%.4f, E=%.4f, T=%.4f\n", dE_S, dE_Q, dE_E, dE_T);
    printf("  pos dE: S=%.4f, Q=%.4f, E=%.4f, T=%.4f\n", pE_S, pE_Q, pE_E, pE_T);
    printf("  dE_Q by lvl:"); for (int l=0;l<J;l++) printf(" L%d=%.4f", l, dE_Q_by_lvl[l]); printf("\n");
    printf("  dE_E by lvl:"); for (int l=0;l<J;l++) printf(" L%d=%.4f", l, dE_E_by_lvl[l]); printf("\n");

    free(ops); free(g); free(gn); free(tmp1); free(tmp2); free(v); free(z); free(f2);
}

int main() {
    run_spb(4, 1, 8);
    run_spb(8, 1, 8);
    run_spb(16, 1, 8);
    run_spb(32, 1, 8);
    run_spb(64, 1, 8);
    run_spb(12, 2, 8);
    return 0;
}
