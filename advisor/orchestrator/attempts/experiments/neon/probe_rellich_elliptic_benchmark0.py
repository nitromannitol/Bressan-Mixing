import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import spsolve
from scipy.special import k0, k1


# ============================================================
# EXACT SPARSE AUDIT OF THE 6-LINE RELLICH-POHOZAEV IDENTITY
# FOR THE ELLIPTIC BENCHMARK-0 RESOLVENT:
#   (1/alpha) Phi - d_s Phi - C_mu A Phi = h_0,   d_s Phi(0) = 0,  Phi(S_max) = 0
#
# Identity (multiplying by -d_s Phi):
#   LHS = D_weighted(Phi) + (C_mu/2) int eps^2 |d_y Phi(0)|^2 + 0.5 int Phi(0)^2 / alpha(0)
#   RHS = int h_0(0) Phi(0) + int (d_s h_0) Phi + 0.5 int (d_s alpha / alpha^2) Phi^2
#
# Measure EVERY term + I_rem = 0.5 int (d_s alpha / alpha^2) Phi^2,
# I_rem_pos = 0.5 int ((d_s alpha)_+ / alpha^2) Phi^2, and max |Phi / alpha|!
# ============================================================

def solve_elliptic_b0(alpha, h0, N, Ns, ds, dy, r, C_mu=2.0):
    # Unknowns: (Ns - 1) * N (last row i = Ns - 1 fixed to Phi = 0)
    M = (Ns - 1) * N
    A_mat = lil_matrix((M, M))
    rhs = np.zeros(M)
    idx = lambda i, j: i * N + (j % N)

    for i in range(Ns - 1):
        ri2 = r[i] ** 2
        for j in range(N):
            row = idx(i, j)
            alp = max(alpha[i, j], 1e-14)
            rhs[row] = h0[i, j]
            # 1/alpha term
            diag = 1.0 / alp
            # -C_mu r^2 d_yy Phi
            cy = C_mu * ri2 / (dy * dy)
            diag += 2.0 * cy
            A_mat[row, idx(i, j - 1)] -= cy
            A_mat[row, idx(i, j + 1)] -= cy
            # -d_s Phi - C_mu d_ss Phi (upwind for -d_s Phi: -(Phi_{i+1} - Phi_i)/ds)
            cs = C_mu / (ds * ds)
            ca = 1.0 / ds
            if i == 0:
                # Ghost Phi_{-1} = Phi_1 (homogeneous Neumann d_s Phi(0) = 0!)
                diag += 2.0 * cs + ca
                A_mat[row, idx(1, j)] -= (2.0 * cs + ca)
            else:
                diag += 2.0 * cs + ca
                A_mat[row, idx(i - 1, j)] -= cs
                if i + 1 < Ns - 1:
                    A_mat[row, idx(i + 1, j)] -= (cs + ca)
            A_mat[row, row] += diag

    sol = spsolve(A_mat.tocsr(), rhs)
    Phi = np.zeros((Ns, N))
    Phi[:Ns - 1, :] = sol.reshape((Ns - 1, N))
    return Phi


def analyze_case(name, alpha, f0, N, Ns=44, C_mu=2.0, use_const_h=False):
    eps = 1.0 / N; dy = 1.0 / N
    S_max = np.log(4.0 / eps)
    s = np.linspace(0.0, S_max, Ns); ds = s[1] - s[0]
    r = eps * np.exp(s)
    ky_freq = np.fft.fftfreq(N, d=dy)
    K_abs = 2.0 * np.pi * np.abs(ky_freq)
    nz = K_abs > 0

    if use_const_h:
        h0 = np.exp(-r[:, None]) * np.ones((Ns, N))
    else:
        f0_hat = np.fft.fft(f0)
        h0 = np.zeros((Ns, N))
        for i in range(Ns):
            mult = np.zeros(N); z = K_abs[nz] * r[i]
            mult[nz] = -z * k1(z)
            h0[i] = np.real(np.fft.ifft(f0_hat * mult))

    Phi = solve_elliptic_b0(alpha, h0, N, Ns, ds, dy, r, C_mu=C_mu)

    # Compute exact terms
    sw = np.ones(Ns); sw[0] = 0.5; sw[-1] = 0.5
    ds_Phi = (Phi[1:] - Phi[:-1]) / ds
    dy_Phi = (np.roll(Phi, -1, axis=1) - Phi) / dy
    D_s = float(np.sum(np.mean(ds_Phi ** 2, axis=1)) * ds)
    D_y = float(np.sum(sw * (r ** 2) * np.mean(dy_Phi ** 2, axis=1)) * ds)
    D_tot = D_s + D_y

    # d_s alpha (midpoints)
    ds_alp = (alpha[1:] - alpha[:-1]) / ds
    alp_mid = 0.5 * (alpha[1:] + alpha[:-1])
    Phi_mid = 0.5 * (Phi[1:] + Phi[:-1])
    I_rem = 0.5 * float(np.sum(np.mean((ds_alp / np.maximum(alp_mid, 1e-14) ** 2) * (Phi_mid ** 2), axis=1)) * ds)
    I_rem_pos = 0.5 * float(np.sum(np.mean((np.maximum(ds_alp, 0.0) / np.maximum(alp_mid, 1e-14) ** 2) * (Phi_mid ** 2), axis=1)) * ds)
    I_rem_neg = I_rem - I_rem_pos
    bdry_cap = 0.5 * float(np.mean(alpha[0] * (h0[0] ** 2)))
    max_ratio = float(np.max(np.abs(Phi) / np.maximum(alpha, 1e-14)))
    max_Phi = float(np.max(np.abs(Phi)))
    return D_tot, D_s, D_y, I_rem, I_rem_pos, I_rem_neg, bdry_cap, max_ratio, max_Phi


def main():
    print("=" * 106)
    print("EXACT SPARSE AUDIT OF ELLIPTIC BENCHMARK-0 RELLICH-POHOZAEV IDENTITY (N = 64, 128, 256)")
    print("=" * 106)
    for cname in ["Uniform+e^-r", "Delta0+e^-r", "SingleSlab(1/logN)+e^-r", "Cantor+e^-r",
                  "Delta0+cos", "Delta0+MSgn", "Delta0+f_pkt(L2=1)", "AltCol+e^-r"]:
        print(f"\n--- [{cname}] ---")
        for N in [64, 128, 256]:
            Ns = 44
            eps = 1.0 / N; dy = 1.0 / N
            S_max = np.log(4.0 / eps)
            s = np.linspace(0.0, S_max, Ns); r = eps * np.exp(s)
            y = np.arange(N) / N - 0.5
            ky_freq = np.fft.fftfreq(N, d=dy)
            K_abs = 2.0 * np.pi * np.abs(ky_freq)
            filt_p = np.exp(-r[:, None] * K_abs[None, :])

            if cname.startswith("Uniform"):
                mu = np.ones(N)
                alpha = np.ones((Ns, N))
            elif cname.startswith("Delta0"):
                mu = np.zeros(N); mu[N // 2] = 1.0 / dy
                alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))
            elif cname.startswith("SingleSlab"):
                w = 1.0 / np.log(N)
                mu = (np.abs(y) < 0.5 * w).astype(float)
                mu /= np.mean(mu)
                alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))
            elif cname.startswith("Cantor"):
                yy = np.arange(N) / N
                mu = np.ones(N)
                for p in [3, 9, 27]:
                    mu *= ((np.floor(yy * p).astype(int) % 3) != 1)
                mu /= np.mean(mu)
                alpha = np.maximum(0.0, np.real(np.fft.ifft(np.fft.fft(mu)[None, :] * filt_p, axis=1)))
            else:
                # AltCol (non-harmonic!)
                yy = np.arange(N) / N
                alpha = np.full((Ns, N), 1e-3)
                for i in range(Ns):
                    mask = (yy < 0.125) if (int(np.floor(s[i])) % 2 == 0) else ((yy >= 0.5) & (yy < 0.625))
                    alpha[i, mask] = 1.0 / np.mean(mask)

            J = int(np.log2(N))
            if "e^-r" in cname:
                f0 = np.ones(N); uc = True
            elif "cos" in cname:
                f0 = np.cos(2.0 * np.pi * y); uc = False
            elif "MSgn" in cname:
                w = sum((2.0 ** (-0.5 * j)) * np.cos(2.0 * np.pi * (2 ** j) * y + 0.7 * j) for j in range(J - 1))
                f0 = np.where(w >= 0, 1.0, -1.0); uc = False
            else:
                w_px = max(2, int(round(np.sqrt(N))))
                f0 = (np.abs(y) <= 0.5 * w_px * dy).astype(float)
                f0 -= np.mean(f0); f0 /= np.sqrt(np.mean(f0 ** 2)); uc = False

            D_tot, D_s, D_y, Ir, Irp, Irn, bcap, mrat, mphi = analyze_case(cname, alpha, f0, N, Ns=Ns, C_mu=2.0, use_const_h=uc)
            print(f"  N={N:3d}: D={D_tot:.4f} (Ds={D_s:.4f},Dy={D_y:.4f}) | I_rem={Ir:+.4f} (+{Irp:.4f}, {Irn:+.4f}) | "
                  f"bdry={bcap:.3f} | max|Phi/a|={mrat:.3f} max|Phi|={mphi:.3f}", flush=True)


if __name__ == "__main__":
    main()
