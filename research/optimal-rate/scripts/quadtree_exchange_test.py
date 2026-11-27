#!/usr/bin/env python3
"""Exact grid verification of the Quadtree-Blob Strip Exchange (Proposition 5.4).

Verifies that swapping [0, ell) x T and [d, d+ell) x T pointwise (fixing the
complement pointwise) is realized by a finite composition of axis-parallel
rectangle half-turns of total cost sum D(R_i)^2 <= 312 * sqrt(d * ell).
"""

def apply_half_turn(grid, N, x0, y0, w, h):
    assert 0 <= x0 and x0 + w <= N and 0 <= y0 and y0 + h <= N
    buf = [[grid[x0 + i][y0 + j] for j in range(h)] for i in range(w)]
    for i in range(w):
        for j in range(h):
            grid[x0 + i][y0 + j] = buf[w - 1 - i][h - 1 - j]
    return max(w, h) ** 2


def swap_adj_h(ops, x0, y0, s):
    ops.append((x0, y0, 2 * s, s))
    ops.append((x0, y0, s, s))
    ops.append((x0 + s, y0, s, s))


def swap_adj_v(ops, x0, y0, s):
    ops.append((x0, y0, s, 2 * s))
    ops.append((x0, y0, s, s))
    ops.append((x0, y0 + s, s, s))


def swap_line_h(ops, x1, x2, y0, s):
    if x1 == x2:
        return
    if x1 > x2:
        x1, x2 = x2, x1
    assert (x2 - x1) % s == 0
    m = (x2 - x1) // s
    for i in range(m):
        swap_adj_h(ops, x1 + i * s, y0, s)
    for i in range(m - 2, -1, -1):
        swap_adj_h(ops, x1 + i * s, y0, s)


def swap_line_v(ops, x0, y1, y2, s):
    if y1 == y2:
        return
    if y1 > y2:
        y1, y2 = y2, y1
    assert (y2 - y1) % s == 0
    m = (y2 - y1) // s
    for i in range(m):
        swap_adj_v(ops, x0, y1 + i * s, s)
    for i in range(m - 2, -1, -1):
        swap_adj_v(ops, x0, y1 + i * s, s)


def swap_squares(ops, x1, y1, x2, y2, s):
    if x1 == x2 and y1 == y2:
        return
    if y1 == y2:
        swap_line_h(ops, x1, x2, y1, s)
    elif x1 == x2:
        swap_line_v(ops, x1, y1, y2, s)
    else:
        swap_line_h(ops, x1, x2, y1, s)
        swap_line_v(ops, x2, y1, y2, s)
        swap_line_h(ops, x1, x2, y1, s)


def build_pack_ops(x_off, ell, K, N):
    ops = []
    H = (4 ** K) * ell
    assert N % H == 0
    for r in range(N // H):
        y_base = r * H
        for k in range(K):
            sk = (2 ** k) * ell
            step = (4 ** k) * ell
            n_groups = 4 ** (K - k - 1)
            for p in range(n_groups):
                yp = y_base + p * 4 * step
                if k == 0:
                    swap_squares(ops, x_off, yp + 2 * step, x_off + sk, yp, sk)
                    swap_squares(ops, x_off, yp + 3 * step, x_off + sk, yp + sk, sk)
                else:
                    swap_squares(ops, x_off, yp + step, x_off + sk, yp, sk)
                    swap_squares(ops, x_off, yp + 2 * step, x_off, yp + sk, sk)
                    swap_squares(ops, x_off, yp + 3 * step, x_off + sk, yp + sk, sk)
    return ops


def main():
    for (a, b) in [(3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (7, 3)]:
        N = 2 ** a
        ell = 1
        d = 2 ** (a - b)
        K = (a - b) // 2
        s = (2 ** K) * ell
        H = (4 ** K) * ell

        pi0 = build_pack_ops(0, ell, K, N)
        pid = build_pack_ops(d, ell, K, N)
        sw = []
        for r in range(N // H):
            swap_line_h(sw, 0, d, r * H, s)

        full_ops = pi0 + pid + sw + list(reversed(pi0)) + list(reversed(pid))

        grid = [[(x, y) for y in range(N)] for x in range(N)]
        total_cost_pix = 0
        for (x0, y0, w, h) in full_ops:
            total_cost_pix += apply_half_turn(grid, N, x0, y0, w, h)

        errors = 0
        for x in range(N):
            for y in range(N):
                if 0 <= x < ell:
                    exp = (x + d, y)
                elif d <= x < d + ell:
                    exp = (x - d, y)
                else:
                    exp = (x, y)
                if grid[x][y] != exp:
                    errors += 1

        cost_unit = total_cost_pix / (N * N)
        sqrt_dl = ((d / N) * (ell / N)) ** 0.5
        ratio = cost_unit / sqrt_dl
        print(f"ell=2^-{a}, d=2^-{b}, K={K}: errors={errors}, ops={len(full_ops)}, "
              f"cost={cost_unit:.6f}, sqrt(d*ell)={sqrt_dl:.6f}, ratio={ratio:.2f}")
        assert errors == 0
        assert ratio <= 312.0
    print("ALL TESTS PASSED!")


if __name__ == "__main__":
    main()
