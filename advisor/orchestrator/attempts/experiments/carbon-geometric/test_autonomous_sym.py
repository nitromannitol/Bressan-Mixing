import numpy as np
from scipy.optimize import linear_sum_assignment

def compute_hessian_L1(H_hat, Kx, Ky, N):
    H_xx = np.fft.ifft2(-(Kx**2) * H_hat).real
    H_xy = np.fft.ifft2(-(Kx * Ky) * H_hat).real
    H_yy = np.fft.ifft2(-(Ky**2) * H_hat).real
    frob = np.sqrt(H_xx**2 + 2.0 * H_xy**2 + H_yy**2)
    return np.mean(frob)

def trace_autonomous_flow(H_hat, Kx, Ky, vbar, pts, n_steps=120):
    # Bilinear interpolation on N x N grid
    N = H_hat.shape[0]
    vx_grid = vbar[0] - np.fft.ifft2(1j * Ky * H_hat).real
    vy_grid = vbar[1] + np.fft.ifft2(1j * Kx * H_hat).real

    def eval_v(p):
        px = (p[:, 0] % 1.0) * N
        py = (p[:, 1] % 1.0) * N
        i0 = np.floor(px).astype(int) % N
        j0 = np.floor(py).astype(int) % N
        i1 = (i0 + 1) % N
        j1 = (j0 + 1) % N
        fx = px - np.floor(px)
        fy = py - np.floor(py)
        w00 = (1 - fx) * (1 - fy)
        w10 = fx * (1 - fy)
        w01 = (1 - fx) * fy
        w11 = fx * fy
        vx = w00 * vx_grid[i0, j0] + w10 * vx_grid[i1, j0] + w01 * vx_grid[i0, j1] + w11 * vx_grid[i1, j1]
        vy = w00 * vy_grid[i0, j0] + w10 * vy_grid[i1, j0] + w01 * vy_grid[i0, j1] + w11 * vy_grid[i1, j1]
        return np.stack([vx, vy], axis=-1)

    dt = 1.0 / n_steps
    traj = np.zeros((n_steps + 1, pts.shape[0], 2))
    v_traj = np.zeros((n_steps + 1, pts.shape[0], 2))
    cur = pts.copy()
    traj[0] = cur
    v_traj[0] = eval_v(cur)
    for s in range(n_steps):
        k1 = eval_v(cur)
        k2 = eval_v(cur + 0.5 * dt * k1)
        k3 = eval_v(cur + 0.5 * dt * k2)
        k4 = eval_v(cur + dt * k3)
        cur = cur + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        traj[s + 1] = cur
        v_traj[s + 1] = eval_v(cur)
    return traj, v_traj

def torus_dist(a, b):
    d = (a - b + 0.5) % 1.0 - 0.5
    return np.sqrt(d[..., 0]**2 + d[..., 1]**2)

def test_family(name, make_field, eps_list):
    print(f"=== {name} ===")
    for eps in eps_list:
        N = 256
        freqs = 2 * np.pi * np.fft.fftfreq(N, d=1.0 / N)
        Kx, Ky = np.meshgrid(freqs, freqs, indexing='ij')
        H_hat, vbar = make_field(N, Kx, Ky, eps)
        B = compute_hessian_L1(H_hat, Kx, Ky, N)
        if B > 1e-12:
            H_hat = H_hat / B
            B = 1.0
        # Sample M_pts stratified points for bistochastic assignment
        m_side = 20
        M_pts = m_side * m_side
        gx, gy = np.meshgrid((np.arange(m_side) + 0.5) / m_side, (np.arange(m_side) + 0.5) / m_side, indexing='ij')
        rng = np.random.default_rng(42)
        pts = np.stack([gx.ravel(), gy.ravel()], axis=-1) + (rng.random((M_pts, 2)) - 0.5) / m_side
        pts %= 1.0

        traj, v_traj = trace_autonomous_flow(H_hat, Kx, Ky, vbar, pts, n_steps=100)
        d0 = torus_dist(pts[:, None, :], pts[None, :, :]) + eps
        d1 = torus_dist(traj[-1][:, None, :], traj[-1][None, :, :]) + eps
        cost = np.maximum(0.0, np.log(d1 / d0))
        row_ind, col_ind = linear_sum_assignment(-cost)
        k_bi = cost[row_ind, col_ind].mean()

        # For the optimal bistochastic pairing, measure BOTH signed and unsigned dyadic up-crossing sums
        dt = 1.0 / 100
        R_t = torus_dist(traj[:, row_ind, :], traj[:, col_ind, :]) + eps # (T+1, M_pts)
        dv_t = v_traj[:, row_ind, :] - v_traj[:, col_ind, :] # (T+1, M_pts, 2)
        dv_norm = np.linalg.norm(dv_t, axis=-1)

        signed_sum = 0.0
        unsigned_sum = 0.0
        m = 1
        while (2**m) * eps <= 0.25:
            rm = (2**m) * eps
            cond = (R_t[0] < 2 * rm) & (R_t[-1] > rm)
            for idx in np.where(cond)[0]:
                r_series = R_t[:, idx]
                # tau_m^- = sup {t : R_t <= rm}
                le_rm = np.where(r_series <= rm)[0]
                t_minus = le_rm[-1] if len(le_rm) > 0 else 0
                ge_2rm = np.where(r_series[t_minus:] >= 2 * rm)[0]
                t_plus = (t_minus + ge_2rm[0]) if len(ge_2rm) > 0 else (len(r_series) - 1)
                if t_plus > t_minus:
                    vec_int = np.sum(dv_t[t_minus:t_plus, idx, :] * dt, axis=0)
                    signed_sum += np.linalg.norm(vec_int) / rm / M_pts
                    unsigned_sum += np.sum(dv_norm[t_minus:t_plus, idx] * dt) / rm / M_pts
            m += 1

        print(f"  eps={eps:.5f} (log(1/eps)={np.log(1/eps):.2f}): K_bi={k_bi:.4f}, signed_up={signed_sum:.4f}, unsigned_up={unsigned_sum:.4f}")

# 1. Multi-scale vortex cascade: H = sum_{k=1}^K c_k r_k^2 exp(-|x-x_k|^2 / r_k^2) -> wait: ||D^2 H||_L1 ~ sum c_k r_k^2!
# Wait: for H_r(x) = r * psi(x/r), |nabla H_r| = |psi'(x/r)| ~ 1, |D^2 H_r| = r^{-1} |D^2 psi(x/r)|, so ||D^2 H_r||_{L1} ~ r!
# And N_r = 1/r vortices at scale r cost N_r * r = 1!
def make_multiscale_vortices(N, Kx, Ky, eps):
    x = np.arange(N) / N
    X, Y = np.meshgrid(x, x, indexing='ij')
    H = np.zeros((N, N))
    rng = np.random.default_rng(123)
    scales = []
    r = max(2 * eps, 2.0 / N)
    while r <= 0.15:
        scales.append(r)
        r *= 2.0
    for r in scales:
        n_vort = max(1, int(0.3 / r))
        for _ in range(n_vort):
            cx, cy = rng.random(2)
            dx = (X - cx + 0.5) % 1.0 - 0.5
            dy = (Y - cy + 0.5) % 1.0 - 0.5
            sgn = rng.choice([-1.0, 1.0])
            H += sgn * r * np.exp(-(dx**2 + dy**2) / (r**2))
    H -= H.mean()
    return np.fft.fft2(H), np.array([0.0, 0.0])

# 2. Pinball / dipole column + drift
def make_pinball_swarm(N, Kx, Ky, eps):
    x = np.arange(N) / N
    X, Y = np.meshgrid(x, x, indexing='ij')
    H = np.zeros((N, N))
    r0 = max(eps, 2.5 / N)
    n_dip = max(1, int(0.5 / r0))
    for k in range(n_dip):
        cx = (k * 0.37) % 1.0
        cy = (k + 0.5) / n_dip
        dx = (X - cx + 0.5) % 1.0 - 0.5
        dy = (Y - cy + 0.5) % 1.0 - 0.5
        # Dipole cancelling horizontal flow (1, 0): H_dip ~ dy * exp(-(dx^2+dy^2)/r0^2)
        H += dy * np.exp(-(dx**2 + dy**2) / (r0**2))
    H -= H.mean()
    return np.fft.fft2(H), np.array([1.0, 0.23])

# 3. Cellular saddle network + sharp shear layers + irrational drift
def make_saddle_shear(N, Kx, Ky, eps):
    x = np.arange(N) / N
    X, Y = np.meshgrid(x, x, indexing='ij')
    w = max(eps, 2.0 / N)
    # Smooth step in Y + cellular saddles
    H = 0.05 * np.cos(2 * np.pi * X) * np.cos(2 * np.pi * Y) + w * np.log(np.cosh(np.sin(2 * np.pi * Y) / w))
    H -= H.mean()
    return np.fft.fft2(H), np.array([0.41, 0.17])

# 4. Concentric / elliptical differential rotation spiral vortex (H(r) ~ r * log(r + eps) -> |D^2 H| ~ 1/(r+eps), ||D^2 H||_L1 ~ 1!)
# WAIT A SECOND!! LOOK AT H(r) = r * log(r + eps) OR H(r) = r!!
def make_singular_cone_vortex(N, Kx, Ky, eps):
    x = np.arange(N) / N
    X, Y = np.meshgrid(x, x, indexing='ij')
    dx = (X - 0.5)
    dy = (Y - 0.5)
    # Elliptical cone H = sqrt(dx^2 + 4*dy^2 + eps^2) * cutoff!
    # Wait: for H(r) = sqrt(r^2 + eps^2), |nabla H| ~ 1, |D^2 H| ~ 1/r, int_{B(0, 1/4)} (1/r) r dr = 1/4 = O(1)!!
    r_ell = np.sqrt(dx**2 + 2.5 * dy**2 + eps**2)
    cutoff = np.exp(-16.0 * (dx**2 + dy**2)**2)
    H = r_ell * cutoff
    H -= H.mean()
    return np.fft.fft2(H), np.array([0.0, 0.0])

if __name__ == "__main__":
    eps_list = [1/16, 1/32, 1/64, 1/128]
    test_family("Multiscale Vortices", make_multiscale_vortices, eps_list)
    test_family("Pinball Swarm + Drift", make_pinball_swarm, eps_list)
    test_family("Saddle + Sharp Shear Layer", make_saddle_shear, eps_list)
    test_family("Elliptical Cone Vortex H=sqrt(x^2+2.5y^2+eps^2)", make_singular_cone_vortex, eps_list)
