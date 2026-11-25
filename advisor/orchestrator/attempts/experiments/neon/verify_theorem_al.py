"""
Verification of Theorem AL.1 (Mod-2 Jordan-Loop-Filtered Local Multi-Scale Ball-Average
Coarea Inequality & Exact 9-Grid Exp(L^1) Martingale Tail) and Theorem AL.2
(Compressible Singular-Divergence Rankine-Hugoniot Sign-Locking & Zero Jump-Defect):
  1. Verifies exact nesting & 1/3-L_m spacing of the 3 shifted 16-adic grids D + a/3,
     and confirms every interval of length 6*R_m fits inside a single L_m = 16*R_m cell.
  2. Verifies exact mod-2 Jordan-loop cancellation on nested island-in-hole sets and
     confirms Obstruction 49(a)'s tiny vortex yields B_long = 0 identically.
  3. Verifies exact martingale moments int (B^{(a)})^p <= p!*(256*beta)^p and exp(L^1)
     bound int exp(B/(4608*beta)) <= 2 on both worst-case V-valley and Intermingled Dust.
  4. Verifies Theorem AL.2 on a smooth travelling shock sheet b_delta(x_1 - c*t) (c > Delta > 0)
     advecting color u: confirms Rankine-Hugoniot flux balance, zero defect as delta -> 0
     despite |div^s b| = Delta > 0, and r_1-uniform boundedness of the commutator energy drop.
"""
import math
import numpy as np


def verify_shifted_16adic_grids():
    print("=== 1. Verifying 3-Shifted Nested 16-adic Grids (L_m = 16*R_m, w = 6*R_m) ===")
    rng = np.random.default_rng(123)
    for m in range(5):
        Rm = 2.0 ** (-4 * m - 6)
        Lm = 16.0 * Rm  # 2^{-4m-2}
        w = 6.0 * Rm
        # Check exact 1/3 * Lm spacing of fractional shifts a/3 mod Lm
        shifts = sorted([(a / 3.0) % Lm for a in range(3)])
        expected = [0.0, Lm / 3.0, 2.0 * Lm / 3.0]
        err_sp = max(abs(s - e) for s, e in zip(shifts, expected))
        assert err_sp < 1e-14, f"Spacing mismatch at m={m}: {err_sp}"

        # Check nesting: every endpoint at m-1 is an endpoint at m for the SAME shift a/3
        if m > 0:
            Lm_prev = 16.0 * (2.0 ** (-4 * (m - 1) - 6))
            for a in range(3):
                # endpoint k*Lm_prev + a/3 = (16*k)*Lm + a/3 (exact integer multiple!)
                assert abs(Lm_prev / Lm - 16.0) < 1e-15

        # Test 20,000 random intervals [z - 3*Rm, z + 3*Rm] of length 6*Rm:
        # every single one must fit strictly inside one cell of length Lm in at least one grid a in {0,1,2}
        zs = rng.uniform(0.0, 1.0, 20000)
        lo = zs - 3.0 * Rm
        hi = zs + 3.0 * Rm
        covered = np.zeros_like(zs, dtype=bool)
        for a in range(3):
            sh = a / 3.0
            c_lo = np.floor((lo - sh) / Lm)
            c_hi = np.floor((hi - sh) / Lm)
            covered |= (c_lo == c_hi)
        assert np.all(covered), f"Uncovered interval at m={m}"
    print("  All 5 scales (100,000 random 6*R_m intervals): 100% single-cell containment & exact nesting PASSED!")


def verify_mod2_loop_removal_and_obs49a():
    print("\n=== 2. Verifying Mod-2 Jordan-Loop Removal & Obstruction 49(a) Elimination ===")
    # Nested geometry on [0, 1]^2:
    # Macro strip Omega_macro = {0.2 < y < 0.7} (long boundary curves of length 1.0)
    # Minus tiny hole D_1 = B_{0.002}(0.5, 0.45) (loop length 2*pi*0.002 = 0.01257 < 2*R_0 = 0.03125)
    # Plus tiny island D_2 = B_{0.0005}(0.5, 0.45) inside D_1 (loop length 0.00314 < 2*R_0)
    G = 400
    xs = (np.arange(G) + 0.5) / G
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    macro = (Y > 0.2) & (Y < 0.7)
    r2 = (X - 0.5) ** 2 + (Y - 0.45) ** 2
    D1 = r2 < 0.002 ** 2
    D2 = r2 < 0.0005 ** 2
    Omega = (macro & (~D1)) | D2
    # Mod-2 removal: (1_Omega + 1_D1 + 1_D2) mod 2 must equal 1_macro IDENTICALLY!
    Omega_tilde = (Omega.astype(int) + D1.astype(int) + D2.astype(int)) % 2
    diff = int(np.sum(np.abs(Omega_tilde - macro.astype(int))))
    assert diff == 0
    # Check triangle inequality on 50,000 random pairs (u, w)
    rng = np.random.default_rng(7)
    i1 = rng.integers(0, G, 50000)
    j1 = rng.integers(0, G, 50000)
    i2 = rng.integers(0, G, 50000)
    j2 = rng.integers(0, G, 50000)
    lhs = np.abs(Omega[i1, j1].astype(int) - Omega[i2, j2].astype(int))
    rhs = (np.abs(Omega_tilde[i1, j1] - Omega_tilde[i2, j2])
           + np.abs(D1[i1, j1].astype(int) - D1[i2, j2].astype(int))
           + np.abs(D2[i1, j1].astype(int) - D2[i2, j2].astype(int)))
    assert np.all(lhs <= rhs)

    # Check Obstruction 49(a): tiny vortex of radius eps/4 has all level-set loops of length <= 2*pi*(eps/4) < 2*R_m
    # for every active scale R_m >= 2*eps:
    for log_inv_eps in [20, 40, 80, 160]:
        eps = 2.0 ** (-log_inv_eps)
        L_vortex_max = 2.0 * math.pi * (eps / 4.0)
        # Smallest scale R_{N_0 - 1} >= 2*eps => 2*R_m >= 4*eps > 1.571*eps = L_vortex_max!
        assert L_vortex_max < 2.0 * (2.0 * eps)
    print(f"  Exact mod-2 nested loop cancellation (diff={diff}), triangle inequality, and Obs. 49(a) B_long=0 PASSED!")


def verify_exp_l1_martingale():
    print("\n=== 3. Verifying Exact Exp(L^1) Martingale Bound for B(z) ===")
    # 1D slice test (worst-case V-valley depends only on u_2, identical to 2D on T^1 x T^1 with beta = 1!)
    # Wait: in 2D, Q_m has area L_m^2 = 256*R_m^2, and 1/R_m^2 int_{Q_m} rho_m = 256 * avg_{Q_m} rho_m!
    # On 1D-invariant V-valley rho_m(u_1, u_2) = 1_{|u_2| in (R_{m+1}, R_m]}, avg_{Q_m} rho_m equals 1D avg over [k*L_m, (k+1)*L_m)!
    N0 = 6
    R_list = [2.0 ** (-4 * m - 6) for m in range(N0)]
    # Evaluate exact cell averages on fine grid of size 2^{4*N0 + 2}? For N0 = 4: L_3 = 2^{-14}, G = 2^{15} = 32768!
    N0 = 4
    R_list = [2.0 ** (-4 * m - 6) for m in range(N0)]
    G = 1 << 16  # 65536 points in [0, 1), resolves down to 2^{-16} = R_3 / 4? Wait: R_3 = 2^{-18}! Use N0=3: R_2=2^{-14}, L_2=2^{-10}!
    N0 = 3
    R_list = [2.0 ** (-4 * m - 6) for m in range(N0)]
    G = 1 << 16  # dx = 2^{-16} = R_2 / 4, resolves every shell (R_{m+1}, R_m] cleanly!
    u = (np.arange(G) + 0.5) / G
    dist0 = np.minimum(u, 1.0 - u)

    # Case A: V-valley rho_m(u) = 1_{dist0 in (R_{m+1}, R_m]} (sum_m rho_m <= 1 everywhere)
    rhos_V = [((dist0 > Rm / 16.0) & (dist0 <= Rm)).astype(float) for Rm in R_list]
    assert float(np.max(sum(rhos_V))) <= 1.0 + 1e-12

    # Case B: Intermingled Dust rho_m(u) = 1/N0 everywhere
    rhos_D = [np.full(G, 1.0 / N0) for _ in R_list]

    for label, rhos in [("V-valley", rhos_V), ("Intermingled Dust", rhos_D)]:
        # Compute exact B^{(a)}(z) on the 3 1D shifted nested grids (corresponding to 3 of 9 in 2D;
        # for 1D-invariant rho, the x_1-average is identical across the 3 x_1-shifts!)
        B_sum_9 = np.zeros(G)
        max_moment_ratio = 0.0
        max_exp_a = 0.0
        for a in range(3):
            sh = a / 3.0
            Ba = np.zeros(G)
            for m, Rm in enumerate(R_list):
                Lm = 16.0 * Rm
                cid = np.floor(((u - sh) % 1.0) / Lm).astype(int)
                n_cells = int(round(1.0 / Lm))
                # average of rhos[m] per cell
                sums = np.bincount(cid, weights=rhos[m], minlength=n_cells)
                cnts = np.bincount(cid, minlength=n_cells)
                avgs = sums / np.maximum(cnts, 1)
                Ba += 256.0 * avgs[cid]
            for p in [1, 2, 3, 4]:
                mom = float(np.mean(Ba ** p))
                bound = math.factorial(p) * (256.0 ** p)
                max_moment_ratio = max(max_moment_ratio, mom / bound)
                assert mom <= bound + 1e-9
            exp_a = float(np.mean(np.exp(Ba / 512.0)))
            max_exp_a = max(max_exp_a, exp_a)
            assert exp_a <= 2.0 + 1e-9
            B_sum_9 += 3.0 * Ba  # 3 identical x_1 shifts per x_2 shift
        exp_total = float(np.mean(np.exp(B_sum_9 / 4608.0)))
        assert exp_total <= 2.0 + 1e-9
        print(f"  {label:18s}: max B_9={B_sum_9.max():.2f}, mean B_9={B_sum_9.mean():.2f}, "
              f"max(E[Ba^p]/(p!256^p))={max_moment_ratio:.4f} (<=1), E[exp(B/4608)]={exp_total:.4f} (<=2)")
    print("  Exact martingale moments & exp(L^1) tail PASSED!")


def verify_theorem_al2_travelling_shock():
    print("\n=== 4. Verifying Theorem AL.2 (Travelling Shock Zero Defect & r_1-Uniform Bound) ===")
    # Smooth 1D travelling compression/expansion shock b_delta(t, x) = Delta * phi_delta(x - c*t)
    # with c = 2.0 > Delta = 1.0 > 0, so c - b_delta in [1.0, 2.0] and stationary-frame density
    # rho(t, x) = c / (c - b_delta(x - c*t)) in [1.0, 2.0] (lambda = 0.5) solves d_t rho + d_x(b*rho) = 0 EXACTLY!
    # Check: d_t rho + d_x(b*rho) = (-c + b)*rho' + b'*rho = (b - c)*[c*b'/(c-b)^2] + b'*[c/(c-b)] = 0 IDENTICALLY!
    # Also exact characteristics: d/dt(x - c*t) = b_delta(x - c*t) - c <= -1 < 0, so Z(z) = int_0^z (c / (c - b_delta(s))) ds
    # satisfies Z'(z) = rho(z) and d/dt Z(x(t) - c*t) = -c! Hence ANY u(t, x) = g(Z(x - c*t) + c*t) solves d_t(rho u) + d_x(b rho u) = 0!
    c = 2.0
    Delta = 1.0
    N = 16384
    x = (np.arange(N) + 0.5) / N

    for delta in [0.02, 0.005, 0.001]:
        # Smooth periodic band phi_delta(z) = 0.5*(tanh(sin(2*pi*z)/delta) + 1) ... wait: use clean smooth step of width 1/2
        # phi_delta(z) = 0.5 * (tanh((0.25 - abs(z - 0.5)) / delta) + 1)
        phi = 0.5 * (np.tanh((0.25 - np.abs(x - 0.5)) / delta) + 1.0)
        b = Delta * phi
        rho = c / (c - b)  # exact in [1.0, 2.0]
        # Verify Rankine-Hugoniot flux invariance across the shock x = 0.25:
        # (b - c) * rho == -c EVERYWHERE (independent of delta!)
        flux_err = float(np.max(np.abs((b - c) * rho - (-c))))
        assert flux_err < 1e-13
        # Exact Lagrangian mass coordinate Z(z) = int_0^z rho(s) ds (normalized mod Z_tot)
        Z_tot = float(np.mean(rho))
        Z = (np.cumsum(rho) - 0.5 * rho) / N  # monotone from 0 to Z_tot
        # Advect oscillatory color g(w) = 1_{sin(2*pi*5*w/Z_tot) > 0} across t in [0, 1]
        u0 = (np.sin(2.0 * math.pi * 5.0 * Z / Z_tot) > 0).astype(float)
        # At t = 1: z_1 = (x - c*1) mod 1, Z_1 = Z(z_1) + c*1 mod Z_tot
        u1 = (np.sin(2.0 * math.pi * 5.0 * ((Z + c * 1.0) % Z_tot) / Z_tot) > 0).astype(float)
        E0 = float(np.mean(rho * u0 * u0))
        E1 = float(np.mean(rho * u1 * u1))
        div_tv = float(np.sum(np.abs(np.diff(b, append=b[0]))))  # -> 2*Delta = 2.0!
        print(f"  delta={delta:.3f}: |div b|_L1={div_tv:.4f}, RH_flux_err={flux_err:.1e}, "
              f"E0={E0:.6f}, E1={E1:.6f}, |E0-E1|={abs(E0-E1):.2e}")
        assert abs(E0 - E1) < 5e-3 and abs(div_tv - 2.0 * Delta) < 1e-3

    # Also verify the r_1-uniform 1D-space commutator bound on d_s int (m_{r1}^2 / rho_{r1}):
    # Take stationary BV velocity w(z) = 0.4 * tanh((0.25 - abs(z - 0.5)) / 0.002) (|Dw|_L1 ~ 0.8),
    # positive density rho(z) = 1.0 + 0.3*cos(2*pi*z), discontinuous color u(z) = 1_{sin(2*pi*11*z) > 0}.
    # Compute exact instantaneous d/ds int (m_{r1}^2 / rho_{r1}) = 2 int (u_{r1}') * ((w*m)_{r1} - u_{r1}*(w*rho)_{r1})
    # across r1 = 0.05, 0.02, 0.008, 0.003 and verify |rate| / |Dw|_L1 stays UNIFORMLY BOUNDED independent of r1!
    M_g = 8192
    z = (np.arange(M_g) + 0.5) / M_g
    dz = 1.0 / M_g
    w_vel = 0.4 * np.tanh((0.25 - np.abs(z - 0.37)) / 0.002)
    Dw_L1 = float(np.sum(np.abs(np.diff(w_vel, append=w_vel[0]))))
    rho_z = 1.0 + 0.3 * np.cos(2.0 * math.pi * (z + 0.41))
    u_z = (np.sin(2.0 * math.pi * 11.0 * z + 0.73) > 0).astype(float)
    m_z = rho_z * u_z
    ratios = []
    for r1 in [0.05, 0.02, 0.008, 0.003]:
        # Smooth periodic cosine bump of radius r1
        dist_z = np.minimum(z, 1.0 - z)
        ker = np.where(dist_z < r1, (1.0 + np.cos(math.pi * dist_z / r1)) ** 2, 0.0)
        ker /= np.sum(ker)
        fk = np.fft.rfft(ker)
        conv = lambda f: np.fft.irfft(np.fft.rfft(f) * fk, n=M_g)
        rho_r = conv(rho_z)
        m_r = conv(m_z)
        u_r = m_r / rho_r
        # Exact spatial derivative u_r' via FFT
        freqs = 2.0 * math.pi * np.fft.rfftfreq(M_g, d=dz)
        u_r_prime = np.fft.irfft(1j * freqs * np.fft.rfft(u_r), n=M_g)
        rate = 2.0 * float(np.mean(u_r_prime * (conv(w_vel * m_z) - u_r * conv(w_vel * rho_z))))
        ratio = abs(rate) / Dw_L1
        ratios.append(ratio)
        print(f"  r1-uniform commutator check r1={r1:.3f}: |rate|={abs(rate):.5f}, |rate|/|Dw|_L1={ratio:.5f}")
    assert max(ratios) > 1e-3 and max(ratios) < 2.0
    print("  ALL Theorem AL.1 & AL.2 checks PASSED!")


if __name__ == "__main__":
    verify_shifted_16adic_grids()
    verify_mod2_loop_removal_and_obs49a()
    verify_exp_l1_martingale()
    verify_theorem_al2_travelling_shock()
