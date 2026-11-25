"""Compare both exact inverse endpoint permutations on every unit pixel.

Run with Python and NumPy. Each unit pixel carries its far-side integer ID.
All square operations are rigid on individual pixels, so IDs give a direct
test of the combinatorial motion and of the prescribed half-band coloring.
"""
from collections import defaultdict

import numpy as np


class PixelTorus:
    def __init__(self, period):
        self.period = period
        self.index = np.arange(period)
        self.data = np.arange(period**2, dtype=np.int32).reshape(period, period)
        self.columns = self.index.copy()
        self.offsets = np.zeros(period, dtype=np.int64)

    def translate(self, start, end, amount):
        self.offsets[start:end] = (self.offsets[start:end] + amount) % self.period

    def transpose(self, source, target, width):
        left = slice(source, source + width)
        right = slice(target, target + width)
        for values in (self.columns, self.offsets):
            saved = values[left].copy()
            values[left] = values[right]
            values[right] = saved

    def materialize(self, start, end):
        columns = self.columns[start:end, None]
        rows = (self.index - self.offsets[start:end, None]) % self.period
        return self.data[columns, rows]

    def rotate_clockwise(self, start, width):
        # Inverse of (x,y) -> (width-1-y,x) within each square.
        cells = self.materialize(start, start + width)
        squares = cells.reshape(width, -1, width).transpose(1, 0, 2)
        image = squares.transpose(0, 2, 1)[:, :, ::-1]
        self.data[self.columns[start:start + width], :] = image.transpose(
            1, 0, 2).reshape(width, self.period)
        self.offsets[start:start + width] = 0


def endpoints(ratio, levels):
    top = ratio**levels
    period = 4 * ratio * top
    active = period - 16 * top
    stop = period - 4 * top
    lag = 0
    events = defaultdict(list)
    for level in range(1, levels + 1):
        radius = ratio**level
        for end in range(4 * radius, active + 1, 4 * radius):
            opening = end + lag
            closing = opening + 2 * radius
            target = closing + 8 * (radius // ratio)
            assert target + 2 * radius < stop
            events[opening].append((1, radius, end, target))
            events[closing].append((0, radius, end, target))
        lag += 2 * radius
    physical = PixelTorus(period)
    logical = PixelTorus(period)
    for cursor in range(active + lag, 0, -1):
        if cursor % 2:
            for torus in (physical, logical):
                torus.translate(cursor, stop, -2 * ratio)
        for opening, radius, end, target in sorted(events[cursor], reverse=True):
            source = end - 2 * radius
            physical.transpose(source, target, 2 * radius)
            if opening:
                logical.translate(source, end, -2 * ratio * radius)
                logical.translate(target, target + 2 * radius, 2 * ratio * radius)
                for torus in (physical, logical):
                    torus.rotate_clockwise(end - 4 * radius, 4 * radius)
    matched = 0
    for start in range(0, period, 32):
        stop_x = min(start + 32, period)
        actual = physical.materialize(start, stop_x)
        expected = logical.materialize(start, stop_x)
        np.testing.assert_array_equal(actual, expected)
        if start < active:
            colors = actual[:active - start] % period < period // 2
            matched += int(np.count_nonzero(colors[::2] != colors[1::2]))
    fraction = matched / (active * period // 2)
    print(f"B={ratio}, J={levels}: identical on {period**2:,} pixels; "
          f"{fraction:.6%} opposite-color active leaf pairs")


if __name__ == "__main__":
    endpoints(8, 2)
    endpoints(16, 1)
    endpoints(32, 1)
