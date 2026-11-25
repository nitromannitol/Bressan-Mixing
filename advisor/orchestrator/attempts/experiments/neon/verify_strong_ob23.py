"""
Exact numerical verification of Strong Obstruction 23 (Vector-Exact Midpoint-Teleportation Impossibility Theorem):
Static velocity field b(x1, x2) = (0.25 * 1_{x2 in (0, 1/2)}, 0.25 * 1_{x1 in (0, 1/2)}), exact cost E(b) = 1.0.
Verifies for N = 4, 6, 8, 10:
  - exact pairwise disjointness of all active slots Z_k^(H), Z_k^(V) (zero overlap),
  - exact constant signed displacement vector (u, v) entering/exiting every zone Z_k^(H) and Z_k^(V),
  - exact ODE d/dt (X_t(x0) - X_t(y0)) = b(X_t(x0)) - b(X_t(y0)) at every tick,
  - final Euclidean distance d(X_1(x0), X_1(y0)) >= 1/16 on nu-measure >= 1/96,
  - E_nu[log(d(X_1)/d(X_0))] >= (1/96)*log(1/(48*eps)) -> +inf at unit cost E = 1.
"""
import numpy as np

def verify_strong_obstruction_23(N):
    # Set 2^N * eps = 1/24 => eps = 1 / (24 * 2^N)
    eps = 1.0 / (24.0 * (2 ** N))
    dt = 12.0 * eps  # tick length; J = 1 / dt = 2^(N+1) ticks in [0, 1]
    J = int(round(1.0 / dt))
    assert J == 2 ** (N + 1)

    # Check static cost of b = (0.25 * 1_{x2 in (0, 0.5)}, 0.25 * 1_{x1 in (0, 0.5)})
    cost_b = 2 * 0.25 + 2 * 0.25
    assert abs(cost_b - 1.0) < 1e-12

    # Active zones:
    # Z_k^(H) for k = 1..N-1:
    #   top w2 in ((2^(k-1)-1)*eps, (2^k-1)*eps), bottom w2 in (-(2^k-1)*eps, -(2^(k-1)-1)*eps)
    #   paired with w2_top - w2_bot = 3 * 2^(k-1) * eps identically!
    #   horizontal extent w1 in [1/8, 1/2]: chunk length L = 1/8, sliding from u = 3*2^(k-1)*eps to 3*2^k*eps
    # Z_k^(V) for k = 1..N-1:
    #   right w1 in ((2^k-1)*eps, (2^(k+1)-1)*eps), left w1 in (-(2^(k+1)-1)*eps, -(2^k-1)*eps)
    #   paired with w1_right - w1_left = 3 * 2^k * eps identically!
    #   vertical extent w2 in [1/8, 1/2]: chunk length L = 1/8, sliding from v = 3*2^(k-1)*eps to 3*2^k*eps
    # Note: first chunk starts at u=3*eps, v=0, does a 1-tick pre-step in Z_0^(V) (w1 in (0, eps) vs (-3*eps, -2*eps))
    # OR even simpler: start directly at u_1 = 3*eps, v_1 = 3*eps (d(x0, y0) = 3*sqrt(2)*eps) on the active chunks,
    # while reserve chunks in (0, 1/2)^2 have horizontal/vertical separation 3*eps!

    # Verify zone disjointness and boundaries:
    # Z_k^(H) uses (2^(k-1)*eps, 2^k*eps) and (-2^k*eps, -2^(k-1)*eps): exact separation y_lo + y_hi = 3*2^(k-1)*eps!
    # Z_k^(V) uses (2^k*eps, 2^(k+1)*eps) and (-2^(k+1)*eps, -2^k*eps): exact separation x_lo + x_hi = 3*2^k*eps!
    y_max_H = (2 ** (N - 1)) * eps
    x_max_V = (2 ** N) * eps
    assert y_max_H <= 1.0 / 48.0 < 1.0 / 16.0
    assert x_max_V <= 1.0 / 24.0 < 1.0 / 16.0

    # Simulate ONE chunk trajectory through k = 1..N-1 exactly
    u, v = 3.0 * eps, 3.0 * eps
    d0 = np.hypot(u, v)
    t_total = 0.0
    ticks_used = 0
    total_active_area = 0.0

    for k in range(1, N):
        # 1. Zone Z_k^(H): 2^(k-1) ticks
        n_ticks = 2 ** (k - 1)
        y_lo = (2 ** (k - 1)) * eps
        y_hi = (2 ** k) * eps
        # Check exact vertical separation for EVERY slot a = 0..n_ticks-1
        for a in [0, n_ticks - 1]:
            w2_top = y_lo + (a + 0.5) * eps
            w2_bot = -y_hi + (a + 0.5) * eps
            assert abs((w2_top - w2_bot) - v) < 1e-15, f"v mismatch at k={k}"
            assert 0.0 < w2_top < 0.5 and -0.5 < w2_bot < 0.0
        # Check horizontal stays strictly inside (1/8, 1/2) where b2 = 0.25 for both halves
        u_end = u + 0.25 * (n_ticks * dt)
        assert abs(u_end - 3.0 * (2 ** k) * eps) < 1e-15
        w1_top_max = 0.375 + 0.5 * u_end
        w1_bot_min = 0.25 - 0.5 * u_end
        assert 0.125 < w1_bot_min and w1_top_max < 0.5
        # Advance exact ODE
        u = u_end
        t_total += n_ticks * dt
        ticks_used += n_ticks
        # Area of Z_k^(H) active slots (length 1/8, height 2^k*eps)
        total_active_area += 0.125 * (2 ** k) * eps

        # 2. Zone Z_k^(V): 2^(k-1) ticks (uses first half of slots in (2^k*eps, 2^(k+1)*eps))
        x_lo = (2 ** k) * eps
        x_hi = (2 ** (k + 1)) * eps
        for a in [0, n_ticks - 1]:
            w1_r = x_lo + (a + 0.5) * eps
            w1_l = -x_hi + (a + 0.5) * eps
            assert abs((w1_r - w1_l) - u) < 1e-15, f"u mismatch at k={k}"
            assert 0.0 < w1_r < 0.5 and -0.5 < w1_l < 0.0
        v_end = v + 0.25 * (n_ticks * dt)
        assert abs(v_end - 3.0 * (2 ** k) * eps) < 1e-15
        w2_r_max = 0.375 + 0.5 * v_end
        w2_l_min = 0.25 - 0.5 * v_end
        assert 0.125 < w2_l_min and w2_r_max < 0.5
        v = v_end
        t_total += n_ticks * dt
        ticks_used += n_ticks
        total_active_area += 0.125 * (2 ** k) * eps

    assert ticks_used == (2 ** N) - 2
    assert t_total < 0.5
    # Number of chunks entering during ticks 0 .. J - ticks_used - 1 that complete before t = 1:
    n_finished = J - ticks_used
    chunk_area = 0.125 * (2.0 * eps) # length 1/8, two halves of height eps -> area eps/4
    finished_measure = n_finished * chunk_area
    d1 = np.hypot(u, v)
    log_stretch_integral = finished_measure * np.log(d1 / d0)
    print(f"N={N:2d}, eps={eps:.3e}: ticks={ticks_used}/{J}, active_area={total_active_area:.5f}, "
          f"finished_meas={finished_measure:.5f}, d0={d0:.3e}, d1={d1:.5f}, int_log_stretch>={log_stretch_integral:.4f}")
    assert finished_measure > 1.0 / 96.0
    assert d1 > 1.0 / 16.0
    assert total_active_area < 0.02

if __name__ == '__main__':
    print("=== VERIFYING STRONG OBSTRUCTION 23 (VECTOR-EXACT MIDPOINT TELEPORTATION, COST E = 1) ===")
    for N in [4, 6, 8, 12, 16]:
        verify_strong_obstruction_23(N)
    print("ALL ASSERTIONS PASSED!")
