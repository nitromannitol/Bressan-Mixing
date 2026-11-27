"""Referee check of Neon Lemma 28.3: the zero-mean periodic pairwise decomposition
M - J_N = sum_{a,b} D_x^{-1} C_ab D_y^{-1} on Z_N^2 for Construct eq. (18.12).

C_ab(x, y0) = (<x| (x) <1|) P_{>s_b} [H_b, T_y] P_{(t_a, s_b)} [T_x^{-1}, V_a] P_{<t_a} (|1> (x) |y0>)
for t_a < s_b (the only ordering needed here). Shifts: V_I^{+k}: (x,y)->(x,y+k) if x in I;
H_J^{+k}: (x,y)->(x+k,y) if y in J; T_x: (x,y)->(x+1,y); T_y: (x,y)->(x,y+1).
"""
import numpy as np

def run(N, ops):
    # ops: list of ('V'|'H', set, k) applied in order (first = time 0)
    def apply(op, vec):
        kind, S, k = op
        out = {}
        for (x, y), c in vec.items():
            if kind == 'V' and x in S: y = (y + k) % N
            elif kind == 'H' and y in S: x = (x + k) % N
            elif kind == 'Tx': x = (x + k) % N
            elif kind == 'Ty': y = (y + k) % N
            out[(x, y)] = out.get((x, y), 0) + c
        return out
    def sub(a, b):
        out = dict(a)
        for s, c in b.items(): out[s] = out.get(s, 0) - c
        return {s: c for s, c in out.items() if c != 0}
    def comm(A, B, vec):  # [A, B] vec = A B vec - B A vec
        return sub(apply(A, apply(B, vec)), apply(B, apply(A, vec)))
    allset = None
    # full composition multiplicity matrix M(x_f, y0) = #{x0 : X(x0,y0)_1 = x_f}
    M = np.zeros((N, N))
    for x0 in range(N):
        for y0 in range(N):
            v = {(x0, y0): 1}
            for op in ops: v = apply(op, v)
            (xf, yf), = v.keys()
            M[xf, y0] += 1
    Vs = [i for i, o in enumerate(ops) if o[0] == 'V']
    Hs = [i for i, o in enumerate(ops) if o[0] == 'H']
    def inv0(f, axis):  # zero-mean periodic inverse of forward difference along axis
        g = np.cumsum(np.roll(f, 1, axis=axis), axis=axis)  # g[x] = sum_{t<x} f[t] (with g[0] = f[-1]...)
        # build exactly: g[x] = sum_{t=0}^{x-1} f[t]
        g = np.concatenate([np.zeros_like(np.take(f, [0], axis=axis)), np.cumsum(f, axis=axis)[:-1] if axis == 0 else np.cumsum(f, axis=axis)[:, :-1]], axis=axis)
        return g - g.mean(axis=axis, keepdims=True)
    total = np.zeros((N, N)); norms = {}
    for a in Vs:
        for b in Hs:
            C = np.zeros((N, N))
            for y0 in range(N):
                vec = {(x, y0): 1 for x in range(N)}
                if a < b:
                    for op in ops[:a]: vec = apply(op, vec)
                    vec = comm(('Tx', None, -1), ops[a], vec)
                    for op in ops[a+1:b]: vec = apply(op, vec)
                    vec = comm(ops[b], ('Ty', None, 1), vec)
                    for op in ops[b+1:]: vec = apply(op, vec)
                else:
                    for op in ops[:b]: vec = apply(op, vec)
                    vec = comm(ops[b], ('Ty', None, 1), vec)
                    for op in ops[b+1:a]: vec = apply(op, vec)
                    vec = comm(('Tx', None, -1), ops[a], vec)
                    for op in ops[a+1:]: vec = apply(op, vec)
                for (x, y), c in vec.items(): C[x, y0] += c
            Mab = inv0(inv0(C, 0), 1)
            total += Mab; norms[(a, b)] = np.abs(Mab).sum()
    J = np.ones((N, N))
    return np.abs((M - J) - total).max(), norms

N = 32
err, nm = run(N, [('V', set(range(5, 12)), 1), ('H', set(range(3, 20)), 1)])
print('K=1 (V then H): decomposition err=%.1e, ||M_11||_1=%s' % (err, list(nm.values())))
for S in [4, 8, 12]:
    ops = [('V', {0}, 1), ('H', {1}, 1), ('V', {1}, 1), ('H', set(range(3, N // 2)), S)]
    err, nm = run(N, ops)
    lb = 2 * S * (1 - S / N) + (N - 2) / N * 2 * S * (1 - S / N) - 2
    print('S=%2d: err=%.1e  ||M_{0,1}||_1=%.2f  (claimed lower bound %.2f)  all pairs: %s'
          % (S, err, nm[(0, 1)], lb, {k: round(v, 2) for k, v in nm.items()}))
