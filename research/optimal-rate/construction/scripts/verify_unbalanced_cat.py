#!/usr/bin/env python3
"""Exact rational-arithmetic verification of Theorem 6.1's unbalanced cat map T_k^r."""
from fractions import Fraction
import random

def frac_mod1(x: Fraction) -> Fraction:
    return x - (x.numerator // x.denominator)

def V_k(x: Fraction, y: Fraction, k: int):
    return x, frac_mod1(y + k * x)

def H_inv_k(x: Fraction, y: Fraction, k: int):
    return frac_mod1(x + y / k), y

def T_k(x: Fraction, y: Fraction, k: int):
    x1, y1 = V_k(x, y, k)
    return H_inv_k(x1, y1, k)

def Pi_k(x: Fraction, y: Fraction, k: int):
    return frac_mod1(k * x), y

def Cat(X: Fraction, Y: Fraction):
    return frac_mod1(2 * X + Y), frac_mod1(X + Y)

def fib(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

rng = random.Random(20261126)
total_checks = 0
comm_mismatches = 0
set_mismatches = 0

for k in [1, 2, 3, 5, 8, 16]:
    for r in [1, 2, 3, 4, 5]:
        F2r = fib(2 * r)
        F2r1 = fib(2 * r + 1)
        for _ in range(400):
            # random rational point with denominator up to 1000
            d1 = rng.randint(2, 997)
            d2 = rng.randint(2, 997)
            x0 = Fraction(rng.randrange(d1), d1)
            y0 = Fraction(rng.randrange(d2), d2)

            # 1. Compute T_k^r(x0, y0)
            x, y = x0, y0
            for _ in range(r):
                x, y = T_k(x, y, k)

            # 2. Check Pi_k(T_k^r(x0, y0)) == C^r(Pi_k(x0, y0))
            lhs = Pi_k(x, y, k)
            X, Y = Pi_k(x0, y0, k)
            for _ in range(r):
                X, Y = Cat(X, Y)
            if lhs != (X, Y):
                comm_mismatches += 1

            # 3. Check exact membership: (x, y) in T_k^r(A_1) <=> (x0, y0) in A_1 <=> 0 <= (-k F_{2r} x + F_{2r+1} y) mod 1 < 1/2
            in_A1_init = (y0 < Fraction(1, 2))
            val = frac_mod1(-k * F2r * x + F2r1 * y)
            in_stripes = (val < Fraction(1, 2))
            if in_A1_init != in_stripes:
                set_mismatches += 1
            total_checks += 1

print(f"Exact rational checks: {total_checks}")
print(f"  Pi_k o T_k^r == C^r o Pi_k mismatches: {comm_mismatches}")
print(f"  T_k^r(A_1) == exact stripe formula mismatches: {set_mismatches}")
assert comm_mismatches == 0 and set_mismatches == 0
