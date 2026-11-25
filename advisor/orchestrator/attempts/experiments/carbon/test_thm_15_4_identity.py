import numpy as np

# Verify the exact piecewise-linear identity:
# (1/2) * Lambda_A(h) + (1/2) * Lambda_B(h) == T_tilde_r(h)
# where:
#   Lambda_A is pushforward density of x - y for x in [a/2, 3a/2), y in (-3a/2, -a/2]
#   Lambda_B is pushforward density of x - y for x in [a/2, 5a/2), y in (-3a/2, -a/2]
#   T_tilde_r(h) = -a min(1, h/a) + 3a min(1, h/(2a)) - 2a min(1, h/(4a))
#                = -2a q_{1/a}(h) + 6a q_{1/(2a)}(h) - 4a q_{1/(4a)}(h)  with q_L(h) = (1/2) min(1, L h).

for r in [3, 5, 8]:
    a = 2.0 ** (-r - 2)
    h_grid = np.linspace(0.0, 0.5, 50001)
    # Exact analytical convolution for [p1, p2) + [q1, q2)
    def rect_conv(h, p1, p2, q1, q2):
        # length of [q1, q2] intersect [h - p2, h - p1]
        lo = np.maximum(q1, h - p2)
        hi = np.minimum(q2, h - p1)
        return np.maximum(0.0, hi - lo)

    LA = rect_conv(h_grid, 0.5*a, 1.5*a, 0.5*a, 1.5*a)
    LB = rect_conv(h_grid, 0.5*a, 2.5*a, 0.5*a, 1.5*a)
    lhs = 0.5 * LA + 0.5 * LB

    L1, L2, L3 = 2**r, 2**(r+1), 2**(r+2)  # 1/(4a), 1/(2a), 1/a
    q1 = 0.5 * np.minimum(1.0, L1 * h_grid)
    q2 = 0.5 * np.minimum(1.0, L2 * h_grid)
    q3 = 0.5 * np.minimum(1.0, L3 * h_grid)
    rhs = -2.0 * a * q3 + 6.0 * a * q2 - 4.0 * a * q1

    max_err = np.max(np.abs(lhs - rhs))
    print(f"r={r}: max |0.5*LA + 0.5*LB - (-2a*q3 + 6a*q2 - 4a*q1)| = {max_err:.3e}")

# Verify telescoping sum over m = 3 .. M0 of 2^m * T_tilde_{j + m}(h):
j = 4
M0 = 15
h_grid = np.linspace(0.0, 0.5, 50001)
sum_lhs = np.zeros_like(h_grid)
for m in range(3, M0 + 1):
    r = j + m
    a = 2.0 ** (-r - 2)
    LA = np.maximum(0.0, np.minimum(1.5*a, h_grid - 0.5*a) - np.maximum(0.5*a, h_grid - 2.5*a))
    # Wait: LA uses p2 = 1.5*a:
    LA = np.maximum(0.0, np.minimum(1.5*a, h_grid - 0.5*a) - np.maximum(0.5*a, h_grid - 1.5*a))
    LB = np.maximum(0.0, np.minimum(1.5*a, h_grid - 0.5*a) - np.maximum(0.5*a, h_grid - 2.5*a))
    sum_lhs += (2.0 ** m) * (0.5 * LA + 0.5 * LB)

def qL(L):
    return 0.5 * np.minimum(1.0, L * h_grid)

# Exact 4-boundary-term telescoped formula:
# sum_{m=3}^{M0} 2^{-j-1} (-q_{2^{j+m+2}} + 3 q_{2^{j+m+1}} - 2 q_{2^{j+m}})
# = 2^{-j-1} [ -2 q_{2^{j+3}} + q_{2^{j+4}} + 2 q_{2^{j+M0+1}} - q_{2^{j+M0+2}} ]
sum_rhs = (2.0 ** (-j - 1)) * (-2.0 * qL(2**(j+3)) + qL(2**(j+4)) + 2.0 * qL(2**(j+M0+1)) - qL(2**(j+M0+2)))
print(f"Telescoping over m=3..{M0} (j={j}): max error = {np.max(np.abs(sum_lhs - sum_rhs)):.3e}")
