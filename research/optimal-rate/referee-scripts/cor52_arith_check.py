"""Referee check of the arithmetic (5.3) => (5.4) in research.md Corollary 5.2 (13:56 version).
(5.3): (k/16) L0 <= (1 + 32 Aa/k) (3 + 22 K AS + 2 AL + 32 AC) + 2 Aa,  with Aa <= AC.
Claim (5.4): X := K AS + AL + AC  >  (k/129) sqrt(L0) - 1.
We check: whenever X + 1 <= (k/129) sqrt(L0), the worst case of the RHS of (5.3) over all splits
(AS, AL, AC, Aa) with K AS + AL + AC = X, Aa <= AC, is < (k/16) L0, i.e. (5.3) is violated."""
import numpy as np
worst = 0.0
for k in [1e-3, 0.01, 0.1, 0.25, 0.4999]:
    for L0 in np.logspace(0, 12, 60):
        Xmax = k / 129 * np.sqrt(L0) - 1
        if Xmax < 0:
            continue
        for X in np.linspace(0, Xmax, 50):
            # RHS maximized: put everything in AC and Aa = AC = X (worst case)
            rhs = (1 + 32 * X / k) * (3 + 32 * X) + 2 * X
            worst = max(worst, rhs / (k / 16 * L0))
print(f"max RHS(5.3)/LHS(5.3) over the region X+1 <= k sqrt(L0)/129: {worst:.4f} (must be < 1)")
