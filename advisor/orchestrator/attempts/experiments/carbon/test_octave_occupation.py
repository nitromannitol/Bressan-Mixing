import math
import torch

device = torch.device('cuda' if torch.cuda.is_available() else 'cpu')
print(f"Using device: {device}")

def test_octave_occupation():
    """
    Test the instantaneous octave-occupation functional:
      O_eps(v, mu) = sum_{m=1}^{M_eps} E_{(xi, eta) ~ mu} [
          min(1, (1 / r_m) * int_0^1 1_{r_m <= |Phi_t(xi) - Phi_t(eta)| + eps < 2 r_m} |v_t(Phi_t(xi)) - v_t(Phi_t(eta))| dt)
      ]
    under unit budget int_0^1 ||D_x v(t)||_{L^1_F(T^2)} dt = 1, across eps = 2^-5, 2^-7, 2^-9, 2^-11!
    Test:
      1) Time-jittered multi-scale step shears (Theorem 16.1(3) killer)
      2) Sweeping + jittering step shears
      3) Multi-step alternating 2D shears (Baker-type cascades at unit total budget)
      4) Movable 2D Lamb-Chaplygin / Gaussian dipole swarms
    """
    for log2_inv_eps in [5, 7, 9, 11]:
        eps = 2.0 ** (-log2_inv_eps)
        M_eps = log2_inv_eps

        # Test 1: Theorem 16.1(3) exact time-jittered shear + multi-scale block coupling mu_*
        N_pts = 8192
        torch.manual_seed(42)
        # Sample xi uniformly on T^2, and construct mu_* pairing blocks J_k^- with J_k^+!
        xi = torch.rand((N_pts, 2), dtype=torch.float64, device=device) - 0.5
        eta = xi.clone()
        # Assign each k in 2..M_eps-3 to its true strip J_k^- = [-0.75 a_k, -0.5 a_k]
        for k in range(2, M_eps - 2):
            r_k = (2.0 ** k) * eps
            a_k = (r_k - eps) / math.sqrt(2.0)
            mask_m = (xi[:, 0] >= -0.75 * a_k) & (xi[:, 0] < -0.5 * a_k)
            eta[mask_m, 0] = xi[mask_m, 0] + a_k
            eta[mask_m, 1] = ((xi[mask_m, 1] + a_k + 0.5) % 1.0) - 0.5
            mask_p = (xi[:, 0] >= 0.25 * a_k) & (xi[:, 0] < 0.5 * a_k)
            eta[mask_p, 0] = xi[mask_p, 0] - a_k
            eta[mask_p, 1] = ((xi[mask_p, 1] - a_k + 0.5) % 1.0) - 0.5

        # Smooth step g_eps(x1): clamp(x1 / eps, -1, 1) * (-0.25) (ignoring periodic return away from [-1/4, 1/4])
        def g_eps(x1):
            return -0.25 * torch.clamp(x1 / eps, -1.0, 1.0)

        n_t = 400
        dt = 1.0 / n_t
        acc_uncapped = torch.zeros((M_eps, N_pts), dtype=torch.float64, device=device)
        p_xi = xi.clone()
        p_eta = eta.clone()
        for step in range(n_t):
            t = (step + 0.5) * dt
            if t < 0.5:
                alpha = (0.4 * math.pi / 2.0) * math.cos(40.0 * math.pi * t)
                if step == 0:
                    alpha += 0.25 * eps / dt
            else:
                alpha = 0.8
            v_xi_2 = alpha * g_eps(p_xi[:, 0])
            v_eta_2 = alpha * g_eps(p_eta[:, 0])
            dv = torch.abs(v_xi_2 - v_eta_2)
            diff = p_xi - p_eta
            diff = diff - torch.round(diff)
            R_t = torch.sqrt((diff ** 2).sum(dim=-1)) + eps
            for m in range(1, M_eps + 1):
                r_m = (2.0 ** m) * eps
                in_oct = (R_t >= r_m) & (R_t < 2.0 * r_m)
                acc_uncapped[m - 1] += torch.where(in_oct, dv * dt / r_m, torch.zeros_like(dv))
            p_xi[:, 1] = ((p_xi[:, 1] + v_xi_2 * dt + 0.5) % 1.0) - 0.5
            p_eta[:, 1] = ((p_eta[:, 1] + v_eta_2 * dt + 0.5) % 1.0) - 0.5

        val_uncapped = acc_uncapped.sum(dim=0).mean().item()
        val_capped = torch.clamp(acc_uncapped, max=1.0).sum(dim=0).mean().item()

        # Test 2: K = M_eps alternating sawtooth shears (total budget = 1 => budget 1/M_eps per octave!)
        # Pairing eta = xi + (eps, eps) (all pairs start at scale eps!)
        p_xi = xi.clone()
        p_eta = xi.clone()
        p_eta[:, 0] = ((p_eta[:, 0] + eps + 0.5) % 1.0) - 0.5
        acc_alt = torch.zeros((M_eps, N_pts), dtype=torch.float64, device=device)
        for k in range(1, M_eps + 1):
            # Sawtooth at frequency 2^k with TV = 1 / M_eps => amplitude A_k = 1 / (4 * M_eps * 2^k)
            freq = 2.0 ** k
            amp = 1.0 / (4.0 * M_eps * freq)
            sub = 20
            dts = (1.0 / M_eps) / sub
            horiz = (k % 2 == 1)
            for _ in range(sub):
                if horiz:
                    # v = (u(x2), 0), triangle wave of period 1/freq and amplitude amp*M_eps (speed)
                    s_xi = 4.0 * amp * M_eps * (torch.abs(((p_xi[:, 1] * freq) % 1.0) - 0.5) * 2.0 - 0.5)
                    s_eta = 4.0 * amp * M_eps * (torch.abs(((p_eta[:, 1] * freq) % 1.0) - 0.5) * 2.0 - 0.5)
                    dv = torch.abs(s_xi - s_eta)
                else:
                    s_xi = 4.0 * amp * M_eps * (torch.abs(((p_xi[:, 0] * freq) % 1.0) - 0.5) * 2.0 - 0.5)
                    s_eta = 4.0 * amp * M_eps * (torch.abs(((p_eta[:, 0] * freq) % 1.0) - 0.5) * 2.0 - 0.5)
                    dv = torch.abs(s_xi - s_eta)
                diff = p_xi - p_eta
                diff = diff - torch.round(diff)
                R_t = torch.sqrt((diff ** 2).sum(dim=-1)) + eps
                for m in range(1, M_eps + 1):
                    r_m = (2.0 ** m) * eps
                    in_oct = (R_t >= r_m) & (R_t < 2.0 * r_m)
                    acc_alt[m - 1] += torch.where(in_oct, dv * dts / r_m, torch.zeros_like(dv))
                if horiz:
                    p_xi[:, 0] = ((p_xi[:, 0] + s_xi * dts + 0.5) % 1.0) - 0.5
                    p_eta[:, 0] = ((p_eta[:, 0] + s_eta * dts + 0.5) % 1.0) - 0.5
                else:
                    p_xi[:, 1] = ((p_xi[:, 1] + s_xi * dts + 0.5) % 1.0) - 0.5
                    p_eta[:, 1] = ((p_eta[:, 1] + s_eta * dts + 0.5) % 1.0) - 0.5

        val_alt_capped = torch.clamp(acc_alt, max=1.0).sum(dim=0).mean().item()
        print(f"eps=2^-{log2_inv_eps:2d}: Jitter[uncapped={val_uncapped:.4f}, CAPPED={val_capped:.4f}] | MultiScaleBaker(B=1)[CAPPED={val_alt_capped:.4f}]")

if __name__ == '__main__':
    test_octave_occupation()
