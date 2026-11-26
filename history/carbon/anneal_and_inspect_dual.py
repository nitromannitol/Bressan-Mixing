import numpy as np
from scipy.optimize import linear_sum_assignment

class FullSlideArena:
    def __init__(self, n, reg=0.1):
        self.n = n
        self.cells = np.arange(n * n, dtype=np.int32)
        self.x, self.y = np.divmod(self.cells, n)
        delta = np.minimum(np.arange(n), n - np.arange(n))
        self.log_dist = np.log(reg + np.hypot(delta[:, None], delta[None, :]))
        self.original = self.pair_log(self.cells[:, None], self.cells)
        self.gates = []
        self.desc = []
        for axis in (0, 1):
            trans = self.y if axis == 0 else self.x
            for width in range(1, n // 2 + 1):
                for cut in range(n):
                    active = (trans - cut) % n < width
                    for sign in (-1, 1):
                        dx = sign * active if axis == 0 else 0
                        dy = sign * active if axis == 1 else 0
                        self.gates.append(((self.x + dx) % n) * n + (self.y + dy) % n)
                        self.desc.append((axis, width, cut, sign))
        self.gates = np.asarray(self.gates, dtype=np.int32)

    def pair_log(self, p, q):
        return self.log_dist[(self.x[p] - self.x[q]) % self.n,
                             (self.y[p] - self.y[q]) % self.n]

    def eval_perm(self, image):
        gain = self.original[np.ix_(image, image)] - self.original
        # Symmetrize & allow zero on diagonal (since negative-gain pairs can self-match on diagonal!)
        gain_pos = np.maximum(gain, 0.0)
        rows, cols = linear_sum_assignment(gain_pos, maximize=True)
        return gain_pos[rows, cols].mean(), cols, gain_pos

    def eval_seq(self, seq):
        img = self.cells
        for g in seq:
            img = self.gates[g, img]
        return self.eval_perm(img)

def test_structured_and_anneal():
    rng = np.random.default_rng(777)
    for n in [8, 12, 16, 24]:
        arena = FullSlideArena(n, reg=0.1)
        M = n // 2
        one_shear_gate = arena.desc.index((0, n // 2, 0, 1))
        val_one, _, _ = arena.eval_seq([one_shear_gate] * M)

        # Test staircase / conveyor-like sequences:
        # e.g. shift cut by 1 each step, or alternate horiz/vert at nested widths
        stair_h = [arena.desc.index((0, n // 2, k % n, 1)) for k in range(M)]
        val_stair, _, _ = arena.eval_seq(stair_h)

        # Multiscale alternating widths
        ms_seq = []
        for k in range(M):
            axis = k % 2
            w = max(1, (n // 2) >> (k // 2))
            ms_seq.append(arena.desc.index((axis, w, 0, 1)))
        val_ms, _, _ = arena.eval_seq(ms_seq)

        # Simulated annealing with multi-gate block replacements (to escape 1-move local optima!)
        best_val = -1.0
        best_seq = None
        for restart in range(6):
            if restart == 0:
                seq = [arena.desc.index((k % 2, n // 2, (k * 3) % n, 1)) for k in range(M)]
            elif restart == 1:
                seq = ms_seq.copy()
            else:
                seq = rng.integers(0, len(arena.gates), size=M).tolist()
            cur_val, _, _ = arena.eval_seq(seq)
            for step in range(250):
                T = 0.05 * (0.985 ** step)
                cand = seq.copy()
                # Mutate 1, 2, or 3 positions simultaneously (or replace a block by repeated gate)
                r = rng.random()
                if r < 0.5:
                    idx = rng.integers(0, M)
                    cand[idx] = int(rng.integers(0, len(arena.gates)))
                elif r < 0.8:
                    i1, i2 = rng.integers(0, M, size=2)
                    g_new = int(rng.integers(0, len(arena.gates)))
                    cand[i1] = g_new; cand[i2] = g_new
                else:
                    # Swap or shift block
                    k_mut = min(M, int(rng.integers(2, max(3, M // 2 + 1))))
                    idxs = rng.choice(M, size=k_mut, replace=False)
                    g_new = int(rng.integers(0, len(arena.gates)))
                    for idx in idxs:
                        cand[idx] = g_new
                new_val, _, _ = arena.eval_seq(cand)
                if new_val > cur_val or rng.random() < np.exp((new_val - cur_val) / max(T, 1e-6)):
                    seq, cur_val = cand, new_val
                    if cur_val > best_val:
                        best_val, best_seq = cur_val, seq.copy()

        print(f"n={n:2d} (M={M:2d} unit slides, ALL widths 1..{n//2}): "
              f"one_shear={val_one:.6f} | stair={val_stair:.6f} | multiscale_alt={val_ms:.6f} | SA_best={best_val:.6f}")
        if best_val > val_one + 1e-6:
            print("  >>> EXCEEDED ONE_SHEAR! Sequence:", [arena.desc[g] for g in best_seq])

if __name__ == "__main__":
    test_structured_and_anneal()
