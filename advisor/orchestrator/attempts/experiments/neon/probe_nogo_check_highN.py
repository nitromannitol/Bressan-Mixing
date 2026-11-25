import numpy as np
from scipy.special import k0


# ============================================================
# 1-SECOND DEFINITIVE TEST OF THE 3-LINE NO-GO PROOF FOR STATIC Q_A(psi, f) <= C_b int alpha(0) f^2!
# Take StepShear u(y) = 0.25 * 1_{[0, 0.5)}(y) (kx = 0, so Q_A = Q_0!).
# Take f_*(y) = 1_{[r0, 2 r0]}(y) with r0 = 1/sqrt(N) (or fixed r0 = 0.25!).
# Let psi_* be the EXACT harmonic extension of f_* (A psi_* = 0, -d_s psi_*(0) = f_*).
# Perturb psi = psi_* + delta * eta where eta(y, s) is a smooth bump supported
# strictly in s > 0 (so d_s eta(0) = 0, f does NOT change!).
# Optimize delta analytically:
#   Q_0(psi_* + delta eta) = delta * c1 - C_mu * delta^2 * c2
#   => max_delta Q_0 = c1^2 / (4 C_mu c2)   (where c1 = -int alpha (A eta) h_*, c2 = int alpha (A eta)^2)
# Compare max_delta Q_0 against B_pen = 0.5 * int alpha(0) f_*^2 dy as N = 32..2048!
# WAIT A SECOND!! Notice ALSO:
#   sup_{eta: d_s eta(0) = 0} c1^2 / (4 C_mu c2)
#   = (1 / (4 C_mu)) * int alpha * (h_* - proj_{ker(A^*)} h_*)^2 !
# WAIT A SECOND!! WHAT IS ker(A^*) IN L^2(alpha dy ds)?!
# Let's compute the EXACT value of c1, c2, and B_pen right now!
# ============================================================

def test_nogo(N, r0, C_mu=4.0, c_a=2.0, Ns=64):
    eps = 1.0 / N
    dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns)
    ds = s[1] - s[0]
    r = eps * np.exp(s)
    R2 = r[:, None] ** 2
    y = np.arange(N) / N  # in [0, 1)
    u_y = 0.25 * (y < 0.5).astype(np.float64)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)

    # Poisson alpha = c_a * (P_r * |u'|)
    du_abs = np.abs(np.roll(u_y, -1) - u_y) / dy
    du_hat = np.fft.fft(du_abs)
    filt_a = np.exp(-r[:, None] * K_abs[None, :])
    alpha = c_a * np.maximum(1e-12, np.real(np.fft.ifft(du_hat[None, :] * filt_a, axis=1)))

    # f_* supported on [r0, 2 r0] (strictly away from jump at y=0 and y=0.5!)
    f_star = np.where((y >= r0) & (y <= 2.0 * r0), np.sin(np.pi * (y - r0) / r0) ** 2, 0.0)
    # Subtract mean so K_0 is well-defined? Better: make f_star zero-mean by putting -bump on [0.25, 0.35] or just use zero-mean sin(2pi(y-r0)/r0)?
    # Even simpler: f_star = +bump on [r0, 2 r0] and -bump on [1 - 2 r0, 1 - r0] (antisymmetric around y = 0!)
    f_star = (np.where((y >= r0) & (y <= 2.0 * r0), np.sin(np.pi * (y - r0) / r0) ** 2, 0.0) -
              np.where((y >= 1.0 - 2.0 * r0) & (y <= 1.0 - r0), np.sin(np.pi * (1.0 - r0 - y) / r0) ** 2, 0.0))

    # Exact harmonic extension psi_* (kx = 0)
    f_hat = np.fft.fft(f_star)
    psi_star = np.zeros((Ns, N))
    h_star = np.zeros((Ns, N))
    nz = K_abs > 0
    for i in range(Ns):
        mult = np.zeros(N)
        mult[nz] = k0(K_abs[nz] * r[i])
        psi_star[i] = np.real(np.fft.ifft(f_hat * mult))
        # Exact d_s psi_* = -K_abs * r * K_1(K_abs * r)
    # Central diff for h_star and exact ghost-point A on eta
    h_star[1:-1] = (psi_star[2:] - psi_star[:-2]) / (2.0 * ds)
    h_star[0] = -f_star
    h_star[-1] = (psi_star[-1] - psi_star[-2]) / ds

    # Build a smooth bump eta(y, s) supported strictly in s > 0 around (y in [0, 3 r0], r ~ r0)
    # Wait: make eta antisymmetric in y too, and smooth in s with eta[0]=eta[1]=0!
    s_center = np.log(r0 / eps)
    env_s = np.exp(-0.5 * ((s - s_center) / 0.8) ** 2)
    env_s[0] = 0.0; env_s[1] = 0.0; env_s[-1] = 0.0
    # Wait: to test BOTH general eta AND optimal eta:
    # Actually let's test eta = env_s[:, None] * (h_star * something) — specifically
    # let's pick eta(y, s) = env_s(s) * sin(2pi y / (4 r0)) * exp(-0.5*(y_wrap/(2 r0))^2)
    y_w = ((y + 0.5) % 1.0) - 0.5
    eta = env_s[:, None] * np.sin(np.pi * y_w / (2.0 * r0)) * np.exp(-0.5 * (y_w / (1.5 * r0)) ** 2)

    # Compute A eta
    d2s_e = np.zeros_like(eta)
    d2s_e[1:-1] = (eta[2:] - 2.0 * eta[1:-1] + eta[:-2]) / (ds * ds)
    d2y_e = (np.roll(eta, -1, axis=1) - 2.0 * eta + np.roll(eta, 1, axis=1)) / (dy * dy)
    A_eta = d2s_e + R2 * d2y_e

    # Also compute exact Q_0(psi_* + delta eta) directly using EXACT A(psi_* + delta eta)!
    d2s_s = np.zeros_like(psi_star)
    d2s_s[1:-1] = (psi_star[2:] - 2.0 * psi_star[1:-1] + psi_star[:-2]) / (ds * ds)
    d2s_s[0] = 2.0 * (psi_star[1] - psi_star[0]) / (ds * ds) + 2.0 * f_star / ds
    d2y_s = (np.roll(psi_star, -1, axis=1) - 2.0 * psi_star + np.roll(psi_star, 1, axis=1)) / (dy * dy)
    A_star = d2s_s + R2 * d2y_s  # should be ~0!

    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    W = sw[:, None] * (ds * dy)
    # In Q_0(psi_* + delta eta):
    #   Q_0 = -C_mu int alpha (A_star + d A_eta)^2 - int alpha (A_star + d A_eta)(h_star + d h_eta)
    h_eta = np.zeros_like(eta)
    h_eta[1:-1] = (eta[2:] - eta[:-2]) / (2.0 * ds)
    # Quadratic in delta: q0 + q1 * d + q2 * d^2
    q0 = float(np.sum(W * alpha * (-C_mu * A_star ** 2 - A_star * h_star)))
    q1 = float(np.sum(W * alpha * (-2.0 * C_mu * A_star * A_eta - A_eta * h_star - A_star * h_eta)))
    q2 = float(np.sum(W * alpha * (-C_mu * A_eta ** 2 - A_eta * h_eta)))
    d_opt = -q1 / (2.0 * q2) if q2 < 0 else 0.0
    Q_opt = q0 + q1 * d_opt + q2 * (d_opt ** 2)
    B_pen = 0.5 * float(np.sum(alpha[0] * (f_star ** 2) * dy))
    return Q_opt, B_pen, Q_opt - B_pen, q0, q1, q2


def main():
    print("=" * 94)
    print("DEFINITIVE TEST OF STATIC NO-GO: Q_0(psi_* + d*eta) vs 0.5 int alpha(0) f_*^2 (c_a=2, C_mu=4)")
    print("=" * 94)
    for mode in ["r0=1/sqrt(N)", "r0=0.125"]:
        print(f"\n  [{mode}]")
        for N in [32, 64, 128, 256, 512, 1024]:
            r0 = 1.0 / np.sqrt(N) if mode == "r0=1/sqrt(N)" else 0.125
            Q_opt, B_pen, diff, q0, q1, q2 = test_nogo(N, r0, C_mu=4.0, c_a=2.0, Ns=64)
            print(f"    N={N:4d} (r0={r0:.4f}): max Q_0={Q_opt:+.6f} | 0.5*Bdry={B_pen:+.6f} | "
                  f"NET={diff:+.6f} (ratio={Q_opt/(B_pen+1e-15):.2f}x) [q2={q2:+.3e}]")


if __name__ == "__main__":
    main()
