"""Exact arithmetic in one real quadratic extension at a time.

Comparisons permit unrelated fields. The arithmetic intentionally does not.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import total_ordering
from math import isqrt


def sign(x):
    return int(x > 0) - int(x < 0)


def linear_sign(a, b, d):
    """Sign of a+b sqrt(d), where a,b are rational and d is positive."""
    if not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a * a - b * b * d)


@total_ordering
@dataclass(frozen=True, eq=False)
class Radical:
    """a + b sqrt(d), always with b nonzero and d positive and nonsquare."""

    a: Q
    b: Q
    d: Q
    __hash__ = None

    def parts(self, x):
        if isinstance(x, Radical):
            if x.d != self.d:
                raise ValueError("Distinct roots in an arithmetic operation")
            return x.a, x.b
        return Q(x), Q(0)

    def make(self, a, b):
        return Radical(a, b, self.d) if b else a

    def __neg__(self):
        return self.make(-self.a, -self.b)

    def __add__(self, x):
        a, b = self.parts(x)
        return self.make(self.a + a, self.b + b)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        a, b = self.parts(x)
        return self.make(self.a * a + self.b * b * self.d, self.b * a + self.a * b)

    __rmul__ = __mul__

    def inversion(self):
        denom = self.a * self.a - self.b * self.b * self.d
        return self.make(self.a / denom, -self.b / denom)

    def __truediv__(self, x):
        return self * x.inversion() if isinstance(x, Radical) else self * (1 / Q(x))

    def __rtruediv__(self, x):
        return self.inversion() * x

    def compare(self, x):
        if not isinstance(x, Radical):
            return linear_sign(self.a - Q(x), self.b, self.d)
        a, b, d = self.a - x.a, self.b, self.d
        if self.d == x.d:
            return linear_sign(a, b - x.b, d)
        # Compare t = a+b sqrt(d) with x.b sqrt(x.d) by sign, then squares.
        s = linear_sign(a, b, d)
        if s != sign(x.b):
            return sign(s - sign(x.b))
        return s * linear_sign(a * a + b * b * d - x.b * x.b * x.d, 2 * a * b, d)

    def __eq__(self, x):
        if not isinstance(x, (int, Q, Radical)):
            return NotImplemented
        return self.compare(x) == 0

    def __lt__(self, x):
        return self.compare(x) < 0

    def __str__(self):
        return f"({self.a} + {self.b} sqrt({self.d}))"


def root(d):
    d = Q(d)
    if d < 0:
        raise ValueError("Real square root required")
    n, m = isqrt(d.numerator), isqrt(d.denominator)
    if n * n == d.numerator and m * m == d.denominator:
        return Q(n, m)
    return Radical(Q(0), Q(1), d)
