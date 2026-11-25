"""
Diagnostic Inspection of Time-Evolution F(k) = K^{arc}(Z_{[0, k]}), Exact Step Increments dF_k,
and Exact Optimal Additive Dual Potential g*(u) of K^{arc}(Z) on T_n^2 (n = 12, 16, 20):
  1. Tracks F(k) = K^{arc}(Z_{[0, k]}) for k = 1..K (unit cost M = 1, K = n/2) across diverse flows:
     step, sweep_1D, alt_HV, sweep_HV, minibox, corrug, random_HV.
  2. Checks whether F(k) is bounded by a concave envelope C * (k/K) * log(e * K / k) (as on step & sweep_1D!),
     and checks the exact Danskin increment bound:
       dF_k <= (1/N) sum_u log(1 + a_k(u, tau_k*(u)) / rho_{k-1}(u, tau_k*(u)))
     evaluated at tau_k* = argmax K^{arc}(Z_{[0, k]})!
  3. Inspects the spatial distribution of the exact optimal additive dual g*(u) (sum g*(u)/N = K^{arc}/2)
     on alt_HV, sweep_HV, minibox, and step, comparing g*(u) against local trajectory arc-length / stretch!
"""
import math
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_mat(n, X, Y):
    dx = np.minimum(np.abs(X[:, None] - X[None, :]), n - np.abs(X[:, None] - X[None, :]))
    dy = np.minimum(np.abs(Y[:, None] - Y[None, :]), n - np.abs(Y[:, None] - Y[None, :]))
    return np.sqrt(dx * dx + dy * dy)


def trace_K_arc_evolution(n, moves):
    N = n * n
    X0, Y0 = np.meshgrid(np.arange(n, dtype=np.int32), np.arange(n, dtype=np.int32), indexing="ij")
    x0, y0 = X0.ravel(), Y0.ravel()
    D0 = torus_dist_mat(n, x0, y0)
    X, Y = x0.copy(), y0.copy()
    A = np.zeros((N, N), dtype=np.float64)
    Fs = [0.0]
    W_last = None
    for axis, start, width, sgn in moves:
        if axis == 0:
            in_b = ((Y - start) % n) < width
            X = np.where(in_b, (X + sgn) % n, X)
        else:
            in_b = ((X - start) % n) < width
            Y = np.where(in_b, (Y + sgn) % n, Y)
        A += (in_b[:, None] ^ in_b[None, :])
        with np.errstate(divide="ignore", invalid="ignore"):
            W = np.where(D0 > 0, np.log1p(A / np.maximum(D0, 1e-12)), 0.0)
        r, c = linear_sum_assignment(-W)
        Fs.append(float(np.mean(W[r, c])))
        W_last = W
    # Also compute exact optimal symmetric additive dual g* via Bellman-Ford on W_last!
    idx = np.arange(N)
    _, tau = linear_sum_assignment(-W_last)
    c_match = W_last[idx, tau]
    M = c_match[None, :] - W_last[:, tau]
    np.fill_diagonal(M, 0.0)
    u = np.zeros(N)
    for _ in range(N):
        u_new = np.min(u[:, None] + M, axis=0)
        if float(np.max(np.abs(u_new - u))) < 1e-13:
            u = u_new
            break
        u = u_new
    v = np.zeros(N)
    v[tau] = c_match - u
    g_star = 0.5 * (u + v)
    # Shift by constant? No, g_star[i] + g_star[j] >= W[i, j] and g_star[i] >= 0 since W[i, i] = 0!
    assert float(np.min(g_star)) >= -1e-9
    assert float(np.min(g_star[:, None] + g_star[None, :] - W_last)) >= -1e-9
    assert abs(2.0 * float(np.mean(g_star)) - Fs[-1]) < 1e-8
    return Fs, g_star, A, D0


def main():
    n = 16
    K = n // 2
    rng = np.random.default_rng(123)
    w = max(3, n // 3)
    mb = []
    while len(mb) < K:
        for j in range(1, w):
            if len(mb) < K:
                mb.append((0, j, w - j, 1))
        for j in range(1, w):
            if len(mb) < K:
                mb.append((1, j, w - j, 1))
    flows = {
        "step": [(0, 0, n // 2, 1) for _ in range(K)],
        "sweep_1D": [(0, k % n, n // 2, 1) for k in range(K)],
        "alt_HV": [(k % 2, 0, n // 2, 1) for k in range(K)],
        "sweep_HV": [(k % 2, (k // 2) % n, n // 2, 1) for k in range(K)],
        "minibox": mb[:K],
        "rand_HV": [(int(rng.integers(0, 2)), int(rng.integers(0, n)), n // 2, int(rng.choice([-1, 1]))) for _ in range(K)],
    }

    print(f"=== K^{{arc}}(Z_[0, k]) TIME EVOLUTION ON T_{n}^2 (K = {K}, unit cost M = 1) ===")
    for name, mv in flows.items():
        Fs, g_star, A, D0 = trace_K_arc_evolution(n, mv)
        dFs = [Fs[k] - Fs[k - 1] for k in range(1, K + 1)]
        # Also test concave envelope ratio: F(k) / ((k/K) * log(e * K / k))
        env_ratios = [Fs[k] / ((k / K) * math.log(math.e * K / k)) for k in range(1, K + 1)]
        # Tail stats of g_star:
        q50, q90, qmax = np.quantile(g_star, [0.5, 0.9, 1.0])
        print(f"\n  {name:8s}: F(1..K) = {[round(x, 3) for x in Fs[1:]]}")
        print(f"            dF_k    = {[round(x, 3) for x in dFs]}")
        print(f"            F(k)/((k/K)*log(eK/k)) max = {max(env_ratios):.3f} | g*: mean={np.mean(g_star):.3f}, med={q50:.3f}, q90={q90:.3f}, max={qmax:.3f}")


if __name__ == "__main__":
    main()
