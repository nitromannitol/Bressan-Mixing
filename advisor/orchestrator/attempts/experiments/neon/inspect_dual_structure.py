import numpy as np
from scipy.optimize import linear_sum_assignment


def torus_dist_matrix(P, Q):
    dx = np.abs(P[:, None, 0] - Q[None, :, 0])
    dx = np.minimum(dx, 1.0 - dx)
    dy = np.abs(P[:, None, 1] - Q[None, :, 1])
    dy = np.minimum(dy, 1.0 - dy)
    return np.hypot(dx, dy)


def make_grid(n):
    u = (np.arange(n) + 0.5) / n
    gx, gy = np.meshgrid(u, u, indexing='ij')
    return np.column_stack([gx.ravel(), gy.ravel()])


def exact_primal_dual(X0, X1, eps):
    D0 = torus_dist_matrix(X0, X0)
    D1 = torus_dist_matrix(X1, X1)
    C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
    N = C.shape[0]
    row_ind, col_ind = linear_sum_assignment(-C)
    match_c = C[np.arange(N), col_ind]
    W = match_c[:, None] - C[:, col_ind].T
    y = np.zeros(N)
    for _ in range(N):
        y_new = np.minimum(y, np.min(y[:, None] + W, axis=0))
        if np.max(np.abs(y_new - y)) < 1e-12:
            y = y_new
            break
        y = y_new
    u = -y
    v = np.zeros(N)
    v[col_ind] = match_c - u
    phi = 0.5 * (u + v)
    viol = np.max(C - (phi[:, None] + phi[None, :]))
    phi_sharp = np.max(C, axis=1)
    return phi, phi_sharp, match_c.mean(), col_ind, D0, D1, C, viol


def apply_general_shears(X0, steps):
    """steps: list of (theta, a, b, shift) where shear moves along e=(cos t, sin t) on x.e_perp in [a, b)."""
    X = X0.copy()
    for axis, a, b, shift in steps:
        coord = X[:, 1 - axis]
        if a < b:
            mask = (coord >= a) & (coord < b)
        else:
            mask = (coord >= a) | (coord < b)
        X[mask, axis] = (X[mask, axis] + shift) % 1.0
    return X


def apply_rotating_step(X0, K=64, cost_E=1.0):
    """Smoothly rotating step shear of total cost cost_E: K steps at rational angles (1,0), (1,1), (0,1), (-1,1)..."""
    # Use rational unit directions with period T = 1/sqrt(p^2+q^2):
    # Wait: cost of jump A across half-period strip along (p,q) is 2 * sqrt(p^2+q^2) * A (since seam length is sqrt(p^2+q^2))!
    dirs = [(1, 0), (1, 1), (0, 1), (-1, 1), (2, 1), (1, 2), (-1, 2), (-2, 1)]
    X = X0.copy()
    cost_per_step = cost_E / K
    for k in range(K):
        p, q = dirs[k % len(dirs)]
        L = np.hypot(p, q)
        ex, ey = p / L, q / L
        # Transverse coordinate s = (-q*x + p*y) mod 1 (period 1 in integer coords!)
        s = (-q * X[:, 0] + p * X[:, 1]) % 1.0
        # Two seams along s=0 and s=0.5, each of length L on T^2, so total seam length = 2*L
        # Jump height A = cost_per_step / (2 * L)
        A = cost_per_step / (2.0 * L)
        mask = s < 0.5
        X[mask, 0] = (X[mask, 0] + A * ex) % 1.0
        X[mask, 1] = (X[mask, 1] + A * ey) % 1.0
    return X


def apply_scaled_baker_alt(X0, M=4, cost_E=1.0):
    """
    Alternating H and V scaled-down Baker's map of TOTAL cost cost_E across M dyadic levels!
    Level j (j=1..M): 2^(j-1) strips of width 2^(-j) shifted by (cost_E / (2*M)) * 2^(-j) in H, then in V!
    Cost per level: 2^(j-1) * 2 * (cost_E / (2*M)) * 2^(-j) = cost_E / (2*M) for H, same for V => cost_E/M per level!
    """
    X = X0.copy()
    for j in range(1, M + 1):
        w = 2.0**(-j)
        A = (cost_E / (2.0 * M)) * w
        # H-level: shift odd strips floor(y / w) % 2 == 1 by +A
        mask_h = (np.floor(X[:, 1] / w).astype(int) % 2) == 1
        X[mask_h, 0] = (X[mask_h, 0] + A) % 1.0
        # V-level: shift odd strips floor(x / w) % 2 == 1 by +A
        mask_v = (np.floor(X[:, 0] / w).astype(int) % 2) == 1
        X[mask_v, 1] = (X[mask_v, 1] + A) % 1.0
    return X


def main():
    print("=== EXACT PRIMAL-DUAL INSPECTION FOR MULTI-SCALE & ROTATING UNIT-COST FLOWS (E = 1) ===")
    for n in [12, 16, 24]:
        X0 = make_grid(n)
        eps = 0.5 / n
        M_lev = int(np.log2(n))
        flows = [
            ("1_H_step", apply_general_shears(X0, [(0, 0.0, 0.5, 0.5)])),
            ("2_stage_VH", apply_general_shears(X0, [(0, 0.0, 0.5, 0.25), (1, 0.0, 0.5, 0.25)])),
            ("trotter_K=4n", apply_general_shears(X0, [(k % 2, 0.0, 0.5, 0.5 / (4 * n)) for k in range(4 * n)])),
            ("scaled_baker_alt", apply_scaled_baker_alt(X0, M=M_lev, cost_E=1.0)),
            ("rotating_step", apply_rotating_step(X0, K=8 * n, cost_E=1.0)),
        ]
        print(f"\n--- n = {n} (eps = {eps:.4f}, M_lev = {M_lev}) ---")
        for name, X1 in flows:
            if n <= 16:
                phi, phi_sharp, star, col_ind, D0, D1, C, viol = exact_primal_dual(X0, X1, eps)
                matched_d0 = D0[np.arange(len(X0)), col_ind]
                matched_d1 = D1[np.arange(len(X0)), col_ind]
                disp = np.hypot(np.minimum(np.abs(X1[:,0]-X0[:,0]), 1-np.abs(X1[:,0]-X0[:,0])),
                                np.minimum(np.abs(X1[:,1]-X0[:,1]), 1-np.abs(X1[:,1]-X0[:,1])))
                corr_sharp = np.corrcoef(phi, phi_sharp)[0, 1] if np.std(phi) > 1e-9 else 0.0
                print(f"  {name:18s}: (*)= {star:.4f} | mean(phi_sharp)= {phi_sharp.mean():.4f} | ratio phi/sharp={phi.mean()/phi_sharp.mean():.3f} | corr={corr_sharp:.3f} | med(d0)={np.median(matched_d0):.3f}, med(d1)={np.median(matched_d1):.3f}")
            else:
                D0 = torus_dist_matrix(X0, X0)
                D1 = torus_dist_matrix(X1, X1)
                C = np.maximum(0.0, np.log((D1 + eps) / (D0 + eps)))
                r, c = linear_sum_assignment(-C)
                print(f"  {name:18s}: (*)= {C[r, c].mean():.4f} | mean(phi_sharp)= {np.max(C, axis=1).mean():.4f}")

    # Print spatial heatmap (8x8 block summary) of exact optimal phi for trotter_K=4n on n=16
    n = 16
    X0 = make_grid(n)
    X1 = apply_general_shears(X0, [(k % 2, 0.0, 0.5, 0.5 / (4 * n)) for k in range(4 * n)])
    phi, phi_sharp, star, col_ind, D0, D1, C, viol = exact_primal_dual(X0, X1, 0.5 / n)
    print("\n--- Spatial map of exact optimal phi(x, y) for trotter_K=4n (n=16, rows=x, cols=y, rounded x100) ---")
    P = np.round(phi.reshape(n, n) * 100).astype(int)
    for row in P:
        print("  " + " ".join(f"{v:3d}" for v in row))


if __name__ == "__main__":
    main()
