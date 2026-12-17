"""Executable review of Lemma 7, independent of the mathematical root set in Lean.

Use Python 3.9 or later without -O. Exhaustive cases over F2 and F4 include
repeated roots, zero specializations, positive X valuation and no roots.
The two paths use substitution and coefficient evaluation respectively.
"""
from collections import Counter
from itertools import product
from math import comb


def multiply(x, y):
    """F4 in the basis 1, a with a^2 = a + 1. The low bit embeds F2."""
    res = 0
    while y:
        if y & 1:
            res ^= x
        x <<= 1
        if x & 4:
            x ^= 7
        y >>= 1
    return res


def strip(poly):
    order = min(i for i, _ in poly)
    return order, {(i - order, j): a for (i, j), a in poly.items()}


def y_degree(poly):
    return max(j for i, j in poly if i == 0)


def translate(poly, c):
    """Coefficients of R(X,c+Y) in ascending powers of X and Y."""
    shifted = {}
    for (i, j), a in poly.items():
        for h in range(j, -1, -1):
            if comb(j, h) % 2:
                shifted[i, h] = shifted.get((i, h), 0) ^ a
            a = multiply(a, c)
    return {k: a for k, a in shifted.items() if a}


def branches(poly, q, stats):
    """Apply Y = c + X Y', retaining roots of the specialization."""
    deg = y_degree(poly)
    mass = 0
    for c in range(q):
        shifted = translate(poly, c)
        mult = min(j for i, j in shifted if i == 0)
        if not mult:
            continue
        mass += mult
        stats['multiple'] += mult > 1
        order, child = strip({(i + j, j): a for (i, j), a in shifted.items()})
        assert 1 <= order <= mult and y_degree(child) <= mult
        stats['drop'] += order < mult
        yield c, child
    assert mass <= deg


def enumerate_roots(poly, q, depth, stats):
    """A leaf is a root precisely when its constant-in-Y coefficient vanishes."""
    order, initial = strip(poly)
    stats['stripped'] += order > 0
    width = max(j for _, j in poly)
    max_x = max(i for i, _ in poly)
    layer = [((), initial)]
    for level in range(1, depth + 1):
        layer = [(prefix + (c,), child) for prefix, p in layer
                 for c, child in branches(p, q, stats)]
        assert len(layer) <= width and sum(y_degree(p) for _, p in layer) <= width
        assert all(max(i for i, _ in p) <= max_x + level * width for _, p in layer)
    return {prefix for prefix, p in layer if all(j for _, j in p)}


def values_at(poly, p):
    """Direct univariate evaluation by Horner, without stripping or shifts."""
    coeffs = []
    for j in range(max(j for _, j in poly), -1, -1):
        new = [0] * max(len(coeffs) + len(p) - 1, max(i for i, _ in poly) + 1)
        for i, a in enumerate(coeffs):
            for h, b in enumerate(p):
                new[i + h] ^= multiply(a, b)
        for (i, h), a in poly.items():
            if h == j:
                new[i] ^= a
        coeffs = new
    return coeffs


def check(q, x_bound, y_bound, depth):
    degrees = list(product(range(x_bound + 1), range(y_bound + 1)))
    assignments = list(product(range(q), repeat=depth))
    stats = Counter()
    for vals in product(range(q), repeat=len(degrees)):
        poly = {ij: a for ij, a in zip(degrees, vals) if a}
        if not poly:
            continue
        found = enumerate_roots(poly, q, depth, stats)
        expected = {p for p in assignments if not any(values_at(poly, p))}
        assert found == expected, (poly, found, expected)
        stats['cases'] += 1
        stats['roots'] += len(found)
        stats['none'] += not found
    assert stats['cases'] == q ** len(degrees) - 1
    assert all(stats[key] > 0 for key in ('multiple', 'drop', 'stripped', 'roots', 'none'))
    print('F', q, 'degree limits', x_bound, y_bound, 'coefficients', depth,
          'assignments per polynomial', len(assignments), dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(2, 2, 3, 4)
    check(4, 1, 2, 3)
