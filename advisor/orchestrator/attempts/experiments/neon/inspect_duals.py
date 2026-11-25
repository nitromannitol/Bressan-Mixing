"""
Extract the EXACT symmetric Kantorovich dual weight phi*(x) of (**)_0(Z) on Z_n^2:
  phi*(x) + phi*(y) >= log(1 + d(Z(x), Z(y)) / d(x, y))  for all x != y,
  minimizing (2 / n^2) * sum_x phi*(x) = (*)_0(Z),
across 5 critical unit-cost flows (including the Sub-Box Cat Map on Q_m from Checkpoint 22!),
and inspect the exact spatial structure and level sets of phi*(x)!
"""
import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_l1_dist_matrix(n):
    coords = np.array([(x, y) for x in range(n) for y in range(n)], dtype=np.int32)
    dx = np.abs(coords[:, 0:1] - coords[None, :, 0])
    dx = np.minimum(dx, n - dx)
    dy = np.abs(coords[:, 1:2] - coords[None, :, 1])
    dy = np.minimum(dy, n - dy)
    return (dx + dy).astype(np.float64), coords


def apply_shift(perm, n, orient, a, sign, width):
    x = perm // n
    y = perm % n
    if orient == 0:
        in_band = ((y - a) % n) < width
        x_new = np.where(in_band, (x + sign) % n, x)
        return x_new * n + y
    else:
        in_band = ((x - a) % n) < width
        y_new = np.where(in_band, (y + sign) % n, y)
        return x * n + y_new


def exact_symmetric_dual(perm, D):
    """
    Solve max_pi sum_i C[i, pi(i)] via linear_sum_assignment, then recover EXACT
    optimal dual potentials (u, v) via shortest paths on the residual graph,
    and symmetrize phi*(i) = 0.5 * (u[i] + v[i]) (valid & optimal since C is symmetric!).
    """
    N = len(perm)
    D_after = D[perm][:, perm]
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = D_after / D
    np.fill_diagonal(ratio, 0.0)
    C = np.log(1.0 + ratio)
    np.fill_diagonal(C, 0.0)

    r_ind, c_ind = linear_sum_assignment(-C)
    primal_val = C[r_ind, c_ind].mean()

    # Exact dual extraction: we want u[i] + v[j] >= C[i, j] with equality on (i, pi(i)).
    # Equivalently, u[i] - u[k] >= C[i, pi(k)] - C[k, pi(k)] for all i, k!
    # Letting w[k, i] = C[k, pi(k)] - C[i, pi(k)], we need u[i] <= u[k] + w[k, i],
    # i.e., shortest path distances in the graph with edge weight w[k, i] (no negative cycles since pi is optimal!).
    # Bellman-Ford (vectorized over matrix) converges in <= N steps; typically < 30 steps!
    # We need u[i] + v[j] >= C[i, j] with v[pi[k]] = C[k, pi[k]] - u[k],
    # i.e., u[i] - u[k] >= C[i, pi[k]] - C[k, pi[k]],
    # i.e., u[k] <= u[i] + (C[k, pi[k]] - C[i, pi[k]]).
    # Let W[k, i] = C[k, pi[k]] - C[i, pi[k]]; then u[k] = min_i (u[i] + W[k, i]).
    pi = c_ind  # pi[i] = matched column for row i
    c_diag = C[np.arange(N), pi]  # shape (N,)
    W = c_diag[:, None] - C[:, pi].T  # W[k, i] = C[k, pi[k]] - C[i, pi[k]]
    u = np.zeros(N, dtype=np.float64)
    for _ in range(N):
        u_new = np.min(W + u[None, :], axis=1)
        if np.max(np.abs(u_new - u)) < 1e-12:
            u = u_new
            break
        u = u_new
    # v[j] for j = pi[k] is C[k, pi[k]] - u[k]:
    v = np.empty(N, dtype=np.float64)
    v[pi] = c_diag - u
    # Symmetrize: since C = C^T, phi = 0.5*(u + v) satisfies phi[i] + phi[j] >= C[i, j]
    # and sum(2*phi)/N = sum(u + v)/N = primal_val!
    phi = 0.5 * (u + v)
    # Shift if needed? No, 2*phi has exact sum = sum(u+v); check constraint violation:
    viol = np.max(C - (phi[:, None] + phi[None, :]))
    dual_val = 2.0 * np.mean(phi)
    assert viol <= 1e-9, f"Dual violation {viol}"
    assert abs(dual_val - primal_val) <= 1e-9, f"Duality gap {dual_val - primal_val}"
    M_Z = np.max(ratio, axis=1)
    M_Zinv = np.max(ratio, axis=0)  # wait: ratio of Z^{-1} at Z(x) is D[x,y]/D[Z(x),Z(y)], separate!
    with np.errstate(divide="ignore", invalid="ignore"):
        inv_ratio = D / D_after
    np.fill_diagonal(inv_ratio, 0.0)
    M_inv = np.max(inv_ratio, axis=1)
    return primal_val, phi, M_Z, M_inv, pi


def inspect_duals():
    n = 16
    D, coords = torus_l1_dist_matrix(n)
    K = n // 2  # cost 1.0
    print(f"=== Inspecting EXACT Symmetric Kantorovich Dual phi*(x) on Z_{n}^2 (cost 1.0, K={K}) ===")

    # 1. Static step shear
    p1 = np.arange(n * n)
    for _ in range(K):
        p1 = apply_shift(p1, n, 0, 0, +1, n // 2)

    # 2. Alt H/V fixed seam
    p2 = np.arange(n * n)
    for t in range(K):
        p2 = apply_shift(p2, n, t % 2, 0, +1, n // 2)

    # 3. Sub-box Cat Map on m x m box (m = 4, 2 Cat iterations? Wait: 1 H-tent + 1 V-tent on width m=4 costs 2*4=8 shifts = cost 1.0!)
    p3 = np.arange(n * n)
    m = 4
    # Horizontal linear ramp on rows 0..m-1 (costs m shifts up + m shifts return? Just triangle wave of height m/2: m shifts!)
    for j in range(m // 2):
        p3 = apply_shift(p3, n, 0, j, +1, m - 2 * j)
    for j in range(m // 2):
        p3 = apply_shift(p3, n, 1, j, +1, m - 2 * j)
    # Repeat a second time (total 8 shifts = cost 1.0!)
    for j in range(m // 2):
        p3 = apply_shift(p3, n, 0, j, +1, m - 2 * j)
    for j in range(m // 2):
        p3 = apply_shift(p3, n, 1, j, +1, m - 2 * j)

    # 4. Random wide shifts (cost 2.0, K = n = 16)
    rng = np.random.default_rng(42)
    p4 = np.arange(n * n)
    for _ in range(n):
        p4 = apply_shift(p4, n, int(rng.integers(0, 2)), int(rng.integers(0, n)), 1 if rng.integers(0, 2) == 0 else -1, n // 2)

    # 5. Repeated Sub-box Cat Map (cost 2.0, 4 iterations on m=4 box!)
    p5 = p3.copy()
    for _ in range(2):
        for j in range(m // 2):
            p5 = apply_shift(p5, n, 0, j, +1, m - 2 * j)
        for j in range(m // 2):
            p5 = apply_shift(p5, n, 1, j, +1, m - 2 * j)

    for label, perm in [
        ("Static step shear (cost 1)", p1),
        ("Alt H/V fixed seam (cost 1)", p2),
        ("Sub-box Cat m=4 (cost 1)", p3),
        ("Random wide shifts (cost 2)", p4),
        ("Sub-box Cat m=4 (cost 2)", p5),
    ]:
        val, phi, M_Z, M_inv, pi = exact_symmetric_dual(perm, D)
        log_MZ = np.log(1.0 + M_Z)
        # Check correlation & ratio between 2*phi and log(1+M_Z)
        corr = np.corrcoef(phi, log_MZ)[0, 1]
        # Check tail of phi: fraction of pixels with 2*phi > k*log(2)
        tail = [np.mean(2.0 * phi > k * np.log(2.0)) for k in [1, 2, 3, 4]]
        print(
            f"  {label:30s}: (*)_0={val:.4f}, mean(log(1+M_Z))={np.mean(log_MZ):.4f}, "
            f"max(2*phi)={np.max(2*phi):.3f}, max(log(1+M_Z))={np.max(log_MZ):.3f}, "
            f"corr(phi, log(1+M_Z))={corr:.3f}, tails(2^1..2^4)={[round(x, 3) for x in tail]}"
        )


if __name__ == "__main__":
    inspect_duals()
