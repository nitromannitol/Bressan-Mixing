import numpy as np
from verify_autonomous_mixer import AutonomousMixer

print("=== A. Check exact smoothness (div b and Db) with small h_fd ===")
for K in [1, 2]:
    eta = 0.05 / K
    delta = 0.002 / K
    mixer = AutonomousMixer(K=K, eta=eta, delta=delta, sigma=0.02)
    M = 400
    xs = (np.arange(M) + 0.5) / M
    ys = (np.arange(M) + 0.5) / M
    gx, gy = np.meshgrid(xs, ys, indexing='ij')
    psi, b1, b2, hn = mixer.eval_fields(gx, gy, need_hessian=True)
    for h_fd in [1e-6, 1e-8]:
        _, b1_px, b2_px = mixer.eval_fields(gx + h_fd, gy)
        _, b1_mx, b2_mx = mixer.eval_fields(gx - h_fd, gy)
        _, b1_py, b2_py = mixer.eval_fields(gx, gy + h_fd)
        _, b1_my, b2_my = mixer.eval_fields(gx, gy - h_fd)
        div = (b1_px - b1_mx)/(2*h_fd) + (b2_py - b2_my)/(2*h_fd)
        fd_hn = np.sqrt(((b1_px-b1_mx)/(2*h_fd))**2 + ((b1_py-b1_my)/(2*h_fd))**2 +
                        ((b2_px-b2_mx)/(2*h_fd))**2 + ((b2_py-b2_my)/(2*h_fd))**2)
        err_div = np.max(np.abs(div))
        err_hn = np.max(np.abs(hn - fd_hn))
        idx_d = np.unravel_index(np.argmax(np.abs(div)), div.shape)
        idx_h = np.unravel_index(np.argmax(np.abs(hn - fd_hn)), hn.shape)
        print(f"K={K} h={h_fd:.0e} | max|div|={err_div:.2e} at ({gx[idx_d]:.5f},{gy[idx_d]:.5f}) | max|err_Db|={err_hn:.2e} at ({gx[idx_h]:.5f},{gy[idx_h]:.5f})")

print("\n=== B. Check EXACT streamline travel time & phase for K=2 (no RK4 step error!) ===")
# Because psi(x, y) is strictly increasing in x at every y (b2 = d_x psi > 0 everywhere!),
# we can invert psi(x, y) = s to 1e-13 accuracy by vectorized bisection, and compute EXACT
# travel time tau(x, y) = int_0^y dy' / b2(x(s, y'), y')!
# WAIT: check! Is dt = dy / b2 EXACT along every streamline?!
# YES!! Since dy/dt = b2(x(t), y(t)) > 0 EVERYWHERE, dt/dy = 1 / b2(x(s, y), y) IS 100% EXACT!
for K, eta, delta in [(1, 0.015, 0.0005), (2, 0.008, 0.0002), (3, 0.005, 0.0001)]:
    mixer = AutonomousMixer(K=K, eta=eta, delta=delta, sigma=0.02)
    # Check travel time of 500 streamlines s in (0, V0) from y=0 to y=0.5!
    # Use high-res y grid to integrate 1/b2(x(s, y), y) dy!
    Ny = 600 if K < 3 else 1000
    ys = (np.arange(Ny) + 0.5) / (2.0 * Ny)  # y in (0, 0.5)
    dy = 0.5 / Ny
    Ns = 36 * (4**K)  # 18 streamlines per pocket (6 per speed strip)
    ss = (np.arange(Ns) + 0.5) / Ns * mixer.V0
    # Vectorized bisection for x(s, y) on (Ns, Ny) grid:
    # Actually do per-y bisection so memory is tiny!
    tau_cum = np.zeros((Ns, Ny))
    running = np.zeros(Ns)
    x_grid = np.empty((Ns, Ny))
    for j, yv in enumerate(ys):
        lo = np.zeros(Ns)
        hi = np.ones(Ns)
        y_arr = np.full(Ns, yv)
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            p_mid, _, _ = mixer.eval_fields(mid, y_arr)
            lo = np.where(p_mid < ss, mid, lo)
            hi = np.where(p_mid >= ss, mid, hi)
        x_sol = 0.5 * (lo + hi)
        _, _, b2_sol = mixer.eval_fields(x_sol, y_arr)
        x_grid[:, j] = x_sol
        tau_cum[:, j] = running + 0.5 * dy / b2_sol
        running += dy / b2_sol
    T_half = running  # travel time from y=0 to y=0.5!
    print(f"\nK={K}, eta={eta}, a_K={mixer.a_K:.5f}, V0={mixer.V0:.4f}:")
    print(f"  T_half quantiles [5%, 25%, 50%, 75%, 95%]: {np.quantile(T_half, [0.05, 0.25, 0.5, 0.75, 0.95])}")
    print(f"  T_half min={T_half.min():.4f}, max={T_half.max():.4f}, mean={T_half.mean():.4f} (exact area/V0 = {0.5/mixer.V0:.4f})")

    # Now compute EXACT indicator ind(x, y) on a 256x256 uniform grid using exact streamline interpolation!
    M = 256
    gx_1d = (np.arange(M) + 0.5) / M
    gy_1d = (np.arange(M) + 0.5) / M
    gx, gy = np.meshgrid(gx_1d, gy_1d, indexing='ij')
    psi_g, _, _ = mixer.eval_fields(gx, gy)  # in [0, V0]
    # Exact tau(x, y) for y in [0, 0.5), and +T_half for y in [0.5, 1)!
    # Interpolate tau_cum along s = psi_g and y = gy % 0.5:
    # Even simpler and exact: directly bisect & integrate or interpolate from (ss, ys)!
    # For each row j in gy_1d (only M/2 unique values mod 0.5!), interpolate tau(s, y) from ss!
    # Wait: even better, compute exact tau for each unique y_grid row? No, we already have tau_cum on Ny=1000!
    ind = np.empty((M, M))
    for iy in range(M):
        yv = gy_1d[iy]
        in_top = (yv >= 0.5)
        ym = yv - 0.5 if in_top else yv
        jy = min(Ny - 1, int(ym / dy))
        s_row = psi_g[:, iy]
        # Linear interp in s (using exact nearest/linear on Ns=400; wait: for K=3 there are 128 pockets -> need more Ns!)
        t_val = np.interp(s_row, ss, tau_cum[:, jy])
        Th_val = np.interp(s_row, ss, T_half)
        if in_top:
            t_val = t_val + Th_val
        phase = np.mod(t_val - 1.0, 2.0 * Th_val)
        ind[:, iy] = (phase < Th_val).astype(float)

    ind_hat = np.fft.rfft2(ind)
    dx_grid = np.minimum(np.arange(M), M - np.arange(M)) / M
    dist = np.sqrt(dx_grid[:, None]**2 + dx_grid[None, :]**2)
    print(f"  Global mean(ind) = {ind.mean():.5f}")
    for mult in [1.0, 1.5, 2.0, 3.0]:
        eps = mult * mixer.a_K
        if eps >= 0.45:
            continue
        kern = (dist <= eps).astype(float)
        kern /= kern.sum()
        dens = np.fft.irfft2(ind_hat * np.fft.rfft2(kern), s=(M, M))
        imin = np.unravel_index(np.argmin(dens), dens.shape)
        print(f"  eps={mult:.1f}*a_K={eps:.4f} | min={dens.min():.4f} at ({gx_1d[imin[0]]:.3f},{gy_1d[imin[1]]:.3f}) | max={dens.max():.4f}")
