#!/usr/bin/env python3
# Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
"""Cross-check the four MinimumBox computations by exact rational tangents.

Every input is also evaluated by the homogeneous quartics starting from
the raw pair (X,Z^2), even when the two entries have a common factor.
This check is independent of the Lean computation and of any point list.
"""
from fractions import Fraction
import json
from math import gcd, isqrt


# Branch, monic cubic coefficients, gcd bound, D, B, K, expected minimum N.
BOXES = (
    ("1_2", (-1, -65, 261), 144, 4608, 19, 4, 2572),
    ("1_5", (-1, -408, 6912), 14400, 460800, 86, 9, 87097),
    ("1_10", (1, -1633, 97763), 291600, 9331200, 234, 15, 127822),
    ("2_5", (1, -1633, 32963), 32400, 1036800, 113, 10, 67558),
)


def tangent(coeff, x):
    """Double on the x-line by f'(x)^2/(4f(x)) - a - 2x, with None at infinity."""
    if x is None:
        return None
    a, b, c = coeff
    value = ((x + a) * x + b) * x + c
    if not value:
        return None
    derivative = (3 * x + 2 * a) * x + b
    return derivative**2 / (4 * value) - a - 2 * x


def quartics(coeff, p, q):
    """Use the signed integer pair throughout, dividing only by positive gcd."""
    a, b, c = coeff
    f = p**4 - 2*b*p**2*q**2 - 8*c*p*q**3 + (b**2 - 4*a*c)*q**4
    g = 4 * (p**3*q + a*p**2*q**2 + b*p*q**3 + c*q**4)
    d = gcd(f, g)
    if not d:
        raise ArithmeticError(f"Undefined projective image for {coeff}, {(p, q)}")
    return f // d, g // d


def check_box(branch, coeff, g, D, B, K, expected):
    if not (D == 32*g > 0 and 1000*D <= 729*B**3 and isqrt(B) == K):
        raise ValueError(f"Invalid height constants for {branch}")
    checked = nonprimitive = 0
    minimum = None
    for X in range(-B, B + 1):
        for Z in range(1, K + 1):
            p, q = X, Z**2
            nonprimitive += gcd(p, q) != 1
            x = Fraction(p, q)
            for j in (1, 2):
                x = tangent(coeff, x)
                p, q = quartics(coeff, p, q)
                if gcd(p, q) != 1 or (Fraction(p, q) if q else None) != x:
                    raise ArithmeticError(f"Step {j} disagrees for {branch}, {(X, Z)}")
            N = 1 if x is None else max(abs(x.numerator), x.denominator)
            if N != max(abs(p), abs(q)) or N**3 <= 1024*D:
                raise ArithmeticError(f"Two-step gap failed for {branch}, {(X, Z)}")
            if minimum is None or N < minimum[0]:
                minimum = N, X, Z
            checked += 1
    if checked != (2*B + 1)*K or not nonprimitive or minimum[0] != expected:
        raise ArithmeticError(f"Box size or minimum disagrees for {branch}")
    return dict(branch=branch, coefficients=coeff, g=g, D=D, B=B, K=K,
                checked=checked, nonprimitive=nonprimitive, minimum_N=minimum[0],
                minimizer_XZ=minimum[1:], minimum_gap=minimum[0]**3 - 1024*D)


def main():
    results = [check_box(*row) for row in BOXES]
    total = sum(row["checked"] for row in results)
    nonprimitive = sum(row["nonprimitive"] for row in results)
    if (total, nonprimitive) != (11018, 4108):
        raise ArithmeticError("Incomplete coordinate coverage")
    print(json.dumps(dict(boxes=results, total=total, nonprimitive=nonprimitive),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
