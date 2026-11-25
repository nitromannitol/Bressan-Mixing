import numpy as np
from scipy.special import j0

# Verify multi-annulus quadrupole pinwheel blowup of ||Delta_Lambda T_{f_eps, eps}||_{L^infty} <= C ||T_{f_eps, eps}||_{BMO}!
rk = np.linspace(0.5, 2.0, 2000)
dk = rk[1] - rk[0]
t_b = (rk - 0.5) / 1.5
mask_b = (t_b > 0.01) & (t_b < 0.99)
w_k = np.zeros_like(rk)
w_k[mask_b] = np.exp(-1.0 / (t_b[mask_b] * (1.0 - t_b[mask_b])))
w_k /= w_k.max()

r_tab = np.linspace(0.0, 40.0, 8001)
cpsi_tab = np.zeros_like(r_tab)
for idx, rw in enumerate(r_tab):
    cpsi_tab[idx] = (1.0 / (2 * np.pi)) * np.sum(w_k * j0(rk * rw) * rk) * dk

tau_g = np.linspace(-30.0, 30.0, 2001)
dtau = tau_g[1] - tau_g[0]
u_tab = np.linspace(0.0, 25.0, 1001)
X_tab = np.zeros_like(u_tab)
for idx, uw in enumerate(u_tab):
    rad = np.sqrt(tau_g**2 + uw**2)
    vals = np.interp(rad, r_tab, cpsi_tab, right=0.0)
    X_tab[idx] = np.sum(vals) * dtau

def eval_multi_annulus(J_octaves, binary=False):
    # Disjoint annuli R_j = 0.2 * (4.0 ** (-j)) for j = 0, ..., J_octaves - 1
    # Support of chi_j(r) is [0.5 * R_j, 1.8 * R_j] (strictly disjoint since 1.8 / 4.0 = 0.45 < 0.5!)
    R_list = [0.2 * (4.0 ** (-j)) for j in range(J_octaves)]
    R_min = R_list[-1]
    eps = (R_min ** 2) / 16.0
    Lam = 32.0 / R_min # so R_min * Lam = 32 >= 32, and 4*eps = R_min^2 / 4 << R_min!
    N_list = [2 * int(np.floor(0.25 * Rj * Lam)) + 1 for Rj in R_list]

    def eval_f(rad, th):
        out = np.zeros_like(rad)
        for Rj, Nj in zip(R_list, N_list):
            u = rad / Rj
            m = (u > 0.5) & (u < 1.8)
            if np.any(m):
                # smooth cutoff on (0.5, 1.8), flat 1 on [0.7, 1.5]
                chi = np.clip((u[m] - 0.5) / 0.2, 0.0, 1.0) * np.clip((1.8 - u[m]) / 0.3, 0.0, 1.0)
                ang_part = 0.5 * (np.cos(Nj * th[m]) + np.cos((Nj + 2) * th[m]))
                if binary:
                    # Binary indicator version: 2*1_E - 1 in {-1, +1}: sign(cos(Nj th) + 0.5 cos((Nj+2) th))!
                    ang_part = np.sign(np.cos(Nj * th[m]) + 0.5 * np.cos((Nj + 2) * th[m])) * chi
                else:
                    ang_part = ang_part * chi
                out[m] = ang_part
        return out

    # Integrate over log_r from log(0.25 * R_min) to log(0.25) using 12 * J_octaves quadrature points in log r!
    log_r_grid = np.linspace(np.log(0.2 * R_min), np.log(0.25), 16 * J_octaves)
    d_log_r = log_r_grid[1] - log_r_grid[0]
    rng = np.random.default_rng(1234)
    n_mc = 40000
    total = 0.0
    for lr in log_r_grid:
        r_scale = np.exp(lr)
        lam_r = r_scale * Lam
        # Sample dimensionless xtilde, ytilde
        r1 = rng.uniform(0.15, 2.2, size=n_mc)
        y_par = rng.uniform(-2.2, -0.15, size=n_mc)
        phi = rng.uniform(0.0, 2 * np.pi, size=n_mc)
        W_max = 18.0 * (r1 - y_par) / (r1 * lam_r)
        y_perp = rng.uniform(-1.0, 1.0, size=n_mc) * W_max
        jac = (2.2 - 0.15) * (2.2 - 0.15) * (2 * np.pi) * (2.0 * W_max) * r1

        c_p, s_p = np.cos(phi), np.sin(phi)
        x1, x2 = r1 * c_p, r1 * s_p
        y1 = y_par * c_p - y_perp * s_p
        y2 = y_par * s_p + y_perp * c_p
        r2 = np.sqrt(y1**2 + y2**2)
        th_x = phi
        th_y = np.arctan2(y2, y1)

        fx = eval_f(r_scale * r1, th_x)
        fy = eval_f(r_scale * r2, th_y)
        df2 = (fx - fy)**2

        hx, hy = y1 - x1, y2 - x2
        h2 = hx**2 + hy**2
        h_norm = np.sqrt(h2)
        Psi1 = (2.0 / np.pi) * np.exp(-h2) * 0.5 * (hx**2 - hy**2)
        u_val = np.abs(lam_r * r1 * y_perp / h_norm)
        X_val = np.interp(u_val, u_tab, X_tab, right=0.0)
        K_lam = (lam_r / h_norm) * Psi1 * X_val
        total += np.mean(0.5 * K_lam * df2 * jac) * d_log_r
    return eps, total

for J in [1, 2, 3, 4, 5]:
    eps, val_cont = eval_multi_annulus(J, binary=False)
    _, val_bin = eval_multi_annulus(J, binary=True)
    print(f"J={J} octaves (log(1/eps)={np.log(1/eps):.2f}): (Delta_Lam T_f)(0)_11 = {val_cont:.5f}, binary={val_bin:.5f}")
