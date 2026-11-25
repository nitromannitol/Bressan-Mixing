import numpy as np
from test_H1_logbesov import make_logbesov_multiplier, max_dF_dt

def h1_norm_vorticity(omega, kx, ky):
    """Exact periodic H^1 norm proxy ||omega||_1 + ||R_1 omega||_1 + ||R_2 omega||_1."""
    k = np.sqrt(kx**2 + ky**2)
    nz = k > 0
    w_hat = np.fft.fft2(omega)
    r1_hat = np.zeros_like(w_hat)
    r2_hat = np.zeros_like(w_hat)
    r1_hat[nz] = (-1j * kx[nz] / k[nz]) * w_hat[nz]
    r2_hat[nz] = (-1j * ky[nz] / k[nz]) * w_hat[nz]
    r1 = np.fft.ifft2(r1_hat).real
    r2 = np.fft.ifft2(r2_hat).real
    return float(np.mean(np.abs(omega)) + np.mean(np.abs(r1)) + np.mean(np.abs(r2)))

n = 128
eps = 1.0 / n
m, kx, ky = make_logbesov_multiplier(n, eps)
coords = np.arange(n) / n - 0.5
gx, gy = np.meshgrid(coords, coords, indexing='ij')
k2 = kx**2 + ky**2
nz = k2 > 0

print("=== Exact H^1 norm vs L^1, LlogL, and max|dF/dt| (n=128) ===")
for r in [0.16, 0.08, 0.04, 0.02]:
    R2 = (gx**2 + gy**2) / (r**2)
    cases = []
    # 1. Localized Gaussian vortex (psi compact)
    cases.append(("vortex", np.exp(-0.5 * R2), False))
    # 2. Localized quadrupole
    cases.append(("quad", (gx * gy / r**2) * np.exp(-0.5 * R2), False))
    # 3. Point vortex (omega = Gaussian - mean)
    w_pt = np.exp(-0.5 * R2)
    w_pt -= w_pt.mean()
    psi_pt_hat = np.zeros_like(k2, dtype=complex)
    psi_pt_hat[nz] = np.fft.fft2(w_pt)[nz] / (-4.0 * np.pi**2 * k2[nz])
    cases.append(("pt_vort", np.fft.ifft2(psi_pt_hat).real, False))
    # 4. Thin jet (b1 = Gaussian(y/r) - mean)
    b1_jet = np.exp(-0.5 * (gy / r)**2)
    b1_jet -= b1_jet.mean()
    cases.append(("jet", b1_jet, True))
    # 5. Step shear (width r)
    b1_step = np.tanh(np.sin(2*np.pi*gy) / (2*np.pi*r))
    b1_step -= b1_step.mean()
    cases.append(("step", b1_step, True))

    print(f"\n--- r = {r:.3f} (log(1/r) = {np.log(1/r):.2f}) ---")
    for name, arr, is_shear in cases:
        if not is_shear:
            psi_hat = np.fft.fft2(arr)
            b1 = np.fft.ifft2(-2j * np.pi * ky * psi_hat).real
            b2 = np.fft.ifft2(2j * np.pi * kx * psi_hat).real
        else:
            b1 = arr
            b2 = np.zeros_like(arr)
        db1x = np.fft.ifft2(2j * np.pi * kx * np.fft.fft2(b1)).real
        db1y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b1)).real
        db2x = np.fft.ifft2(2j * np.pi * kx * np.fft.fft2(b2)).real
        db2y = np.fft.ifft2(2j * np.pi * ky * np.fft.fft2(b2)).real
        Db = np.sqrt(db1x**2 + db1y**2 + db2x**2 + db2y**2)
        L1 = float(np.mean(Db))
        b1 /= L1; b2 /= L1; Db /= L1
        omega = (db2x - db1y) / L1
        LlogL = float(np.mean(Db * np.log1p(Db)))
        H1 = h1_norm_vorticity(omega, kx, ky)
        val, _ = max_dF_dt(b1, b2, m, kx, ky, n_starts=4, n_iters=40)
        print(f"  {name:7s} | L1=1.00 | LlogL={LlogL:5.2f} | H1={H1:5.2f} | max|dF/dt|={val:5.3f} | ratio (dF/dt)/H1={val/H1:.3f}")
