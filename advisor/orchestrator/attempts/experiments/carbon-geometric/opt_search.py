import numpy as np

# Adversarial optimization over compositions of M alternating smooth shears on T^2
# subject to total W^{1,1} variation = 1.0, checking max possible value of:
# (A) Q_eps(1_{Phi(E_0)}) - Q_eps(1_{E_0})
# (B) mean_{z,w in P} log((|Phi(z) - Phi(w)| + eps) / (|z - w| + eps)) for worst-case pair shift

def compute_Q_eps(F, N):
    # F is N x N array on T^2; use exact Fourier formula for Gaussian Q_tilde_eps!
    # V_tilde_r(F) = ||F||_2^2 - sum_{k} |F_hat(k)|^2 exp(-pi^2 |k|^2 r^2)
    # Integrate dr/r from r_min = 4/N to r_max = 1/4
    F_hat = np.fft.fft2(F) / (N * N)
    probs = np.abs(F_hat) ** 2
    freqs = np.fft.fftfreq(N) * N  # integer frequencies in [-N/2, N/2)
    KX, KY = np.meshgrid(freqs, freqs, indexing='ij')
    K2 = KX**2 + KY**2
    r_min = 4.0 / N
    r_max = 0.25
    # Integrate (1 - exp(-pi^2 K2 r^2)) dr/r numerically with 64 log-spaced points
    rs = np.geomspace(r_min, r_max, 64)
    dlogr = np.log(r_max / r_min) / 63.0
    weights = np.ones(64) * dlogr
    weights[0] *= 0.5
    weights[-1] *= 0.5
    # Kernel in Fourier space:
    mult = np.sum((1.0 - np.exp(- (np.pi**2) * K2[:, :, None] * (rs[None, None, :]**2))) * weights[None, None, :], axis=2)
    return float(np.sum(probs * mult))

def tv_1d(arr):
    # Periodic total variation on T^1: sum |arr[i+1] - arr[i]|
    return float(np.sum(np.abs(np.roll(arr, -1) - arr)))

def adv_search():
    rng = np.random.default_rng(123)
    for N in [64, 128, 256]:
        x = np.arange(N) / N
        y = np.arange(N) / N
        X, Y = np.meshgrid(x, y, indexing='ij')
        E0 = (Y < 0.5).astype(float)
        Q0 = compute_Q_eps(E0, N)

        # Try random evolutionary search over M = 8 alternating shears (16 1D profiles)
        M = 8
        # Parameterize each profile by Fourier modes + localized sawtooths, normalized to total TV = 1.0
        best_dQ = -1e9
        # Initialize with structured candidates + random perturbations
        for trial in range(80):
            phis = []
            psis = []
            tot_tv = 0.0
            for m in range(M):
                if trial < 20:
                    # Multiscale resonant sawtooths / waves
                    k1 = 2 ** (m % max(1, int(np.log2(N // 4))))
                    c1, c2 = rng.random(), rng.random()
                    p1 = ((x * k1 + c1) % 1.0) - 0.5
                    p2 = ((x * k1 + c2) % 1.0) - 0.5
                elif trial < 50:
                    # Localized spikes / jets of random width
                    w1 = 2.0 ** (-rng.integers(1, int(np.log2(N/2))))
                    w2 = 2.0 ** (-rng.integers(1, int(np.log2(N/2))))
                    c1, c2 = rng.random(), rng.random()
                    d1 = (x - c1 + 0.5) % 1.0 - 0.5
                    d2 = (x - c2 + 0.5) % 1.0 - 0.5
                    p1 = np.exp(-(d1 / w1)**2)
                    p2 = np.exp(-(d2 / w2)**2)
                else:
                    # Power-law random Fourier spectrum 1/|k|^alpha
                    alpha = rng.uniform(0.5, 1.5)
                    ks = np.fft.rfftfreq(N) * N
                    spec1 = (rng.standard_normal(len(ks)) + 1j*rng.standard_normal(len(ks))) / np.maximum(1.0, ks)**alpha
                    spec2 = (rng.standard_normal(len(ks)) + 1j*rng.standard_normal(len(ks))) / np.maximum(1.0, ks)**alpha
                    spec1[0] = 0; spec2[0] = 0
                    p1 = np.fft.irfft(spec1, n=N)
                    p2 = np.fft.irfft(spec2, n=N)
                w_m = rng.exponential(1.0)
                p1 *= w_m / max(1e-12, tv_1d(p1))
                w_m2 = rng.exponential(1.0)
                p2 *= w_m2 / max(1e-12, tv_1d(p2))
                phis.append(p1)
                psis.append(p2)
                tot_tv += tv_1d(p1) + tv_1d(p2)

            scale = 1.0 / tot_tv
            pX, pY = X.copy(), Y.copy()
            for m in range(M):
                phi = phis[m] * scale
                psi = psis[m] * scale
                # Interpolate phi(pY) and psi(pX) linearly on periodic grid
                idx_y = (pY * N) % N
                i0 = np.floor(idx_y).astype(int) % N
                frac = idx_y - np.floor(idx_y)
                shift_x = (1.0 - frac) * phi[i0] + frac * phi[(i0 + 1) % N]
                pX = (pX + shift_x) % 1.0

                idx_x = (pX * N) % N
                j0 = np.floor(idx_x).astype(int) % N
                fracx = idx_x - np.floor(idx_x)
                shift_y = (1.0 - fracx) * psi[j0] + fracx * psi[(j0 + 1) % N]
                pY = (pY + shift_y) % 1.0

            F1 = (pY < 0.5).astype(float)
            dQ = compute_Q_eps(F1, N) - Q0
            if dQ > best_dQ:
                best_dQ = dQ
        print(f"N={N:3d}: Q0={Q0:.4f}, max_dQ (unit W^{{1,1}} budget, M=8 noncommuting) = {best_dQ:.4f}, log(N/16)={np.log(N/16):.4f}")

if __name__ == '__main__':
    adv_search()
