"""Check the physical sweep on every cell of its invariant h/8 grid."""

import argparse

import numpy as np


def check_sweep(base, levels, control):
    size = 8 * base**levels
    events = [(time, "shear", 0, 0) for time in range(1, size, 2)]
    width = 8
    for _ in range(levels):
        for end in range(width, size + 1, width):
            room = end + 3 * width // 2 <= size
            exchange = room or control == "wrap"
            events.append((end + width // 4, "open" if exchange else "direct", width, end))
            if exchange:
                events.append((end + 3 * width // 4, "close", width, end))
        width *= base

    colors = np.zeros((size, size), dtype=np.uint8)
    colors[: size // 2, :] = 1
    # Pull back the prescribed half-band through the actual word, last map first.
    for time, kind, width, end in sorted(events, reverse=True):
        if kind == "shear":
            strip = colors[:, time:]
            strip[:] = np.roll(strip, -2 * base, axis=0)
            continue
        half = width // 2
        left = colors[:, end - half : end]
        if kind == "direct":
            left[:] = np.roll(left, -base * half, axis=0)
        else:
            partner_start = (end + width) % size
            partner = colors[:, partner_start : partner_start + half]
            saved = left.copy()
            left[:] = partner
            partner[:] = saved
        if kind == "close":
            continue
        # For arrays indexed by increasing (y,x), rot90 with k=1 pulls
        # back by the geometric counterclockwise quarter-turn.
        for bottom in range(0, size, width):
            blue_row = bottom % (base * width) < base * half
            direction = -1 if blue_row and control != "one-direction" else 1
            square = colors[bottom : bottom + width, end - width : end]
            square[:] = np.rot90(square, k=direction).copy()

    band = (np.arange(size) % 8 < 4)[:, None]
    wrong = np.count_nonzero(colors != band)
    blue_counts = colors.reshape(size // 8, 8, size // 8, 8).sum(axis=(1, 3))
    pure = np.count_nonzero((blue_counts == 0) | (blue_counts == 64))
    print(f"B={base} J={levels} control={control} cells={size**2} "
          f"wrong_color={wrong} pure_finest_squares={pure}")
    if control == "none" and wrong:
        raise AssertionError("The sweep disagrees with the predicted horizontal bands")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("levels", type=int)
    parser.add_argument("--control", choices=["none", "wrap", "one-direction"], default="none")
    args = parser.parse_args()
    if args.base < 8 or args.base % 4 or args.levels < 1:
        parser.error("base must be a multiple of four at least eight, and levels positive")
    check_sweep(args.base, args.levels, args.control)
