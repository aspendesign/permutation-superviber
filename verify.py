"""Exact independent arithmetic and slot tests. Python 3.9+ standard library.
Run without -O. This is a check of instances, not the proof for all m.
"""
from math import ceil, factorial, lcm
from fractions import Fraction as Q
from functools import reduce
import sys
if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def mul(p, q):
    return tuple(p[i] for i in q)


def product(*perms):
    return reduce(mul, perms)


def power(p, n):
    assert n >= 0
    res = tuple(range(len(p)))
    while n:
        if n & 1:
            res = mul(res, p)
        n >>= 1
        p = mul(p, p)
    return res


def order(p):
    seen = set()
    h = 1
    for i in range(len(p)):
        if i not in seen:
            x, length = i, 0
            while x not in seen:
                seen.add(x)
                x, length = p[x], length+1
            assert x == i
            h = lcm(h, length)
    return h


def slot(s, row, offset):
    # The chart in Jung's notation, using inverse maps in chronological order.
    assert 0 <= row <= s-3
    if row == 0:
        assert 0 <= offset < s-2
        t = (*range(3, s+1), 2, 1)
    else:
        assert 0 <= offset < s
        v = (1, *range(3, s), 2)
        t = v[row-1:] + v[:row-1] + (s,)
    return t[offset:] + t[:offset] + (0,)


def chart(m):
    s, b, a = 3*m, 2*m-1, 2*m-2
    I = tuple(range(s+1))
    g, h = (0, s, s-2, s-1, 2, 1, *range(3, s-2)), (0, 1, s, *range(2, s))
    assert sorted(g) == sorted(h) == list(I)
    A, B = [mul(power(g, x), h) for x in (a, b)]
    P = mul(A, B)
    u = pow(7, -1, s) if s % 7 else None
    R = u*(s-u) if u is not None else 2*s//7
    assert order(P) == R and power(g, 2*m) == I
    def piece(r):
        return mul(power(P, r-1), A)
    # The first long-cell boundary is repeated after the indicated factor.
    assert product(A, piece(R), g) == I
    # Both of these witnesses start with two cells (long, short).
    # Direct powers here avoid using the symbolic simplifications in Lean.
    q1 = product(g, g, h, B, A, piece(R-1), A, B)
    q2 = product(g, g, h, A, piece(R-2), A)
    assert slot(s, 0, 0) == mul(q1, slot(s, 2, 2))
    assert slot(s, s-3, s-10) == mul(q2, slot(s, 1, 0))
    # One-line arrays L1 and L2 from the note. q1 and q2 are their inverses.
    assert mul(q1,(0,4,3,*range(5,s),2,1,s)) == I
    assert mul(q2,(0,15,14,*range(16,s),2,s,1,*range(3,11),12,13,11)) == I
    assert order(piece(R)) == (s if s % 2 else s//2)
    # Bucciotti's branch uses three special caps, then the actual order.
    r = 2 if m in (6, 7, 8) else max(2, order(piece(R)))
    return R, r


def transfer(s, p, t):
    F = factorial(s)
    assert 0 <= p <= t and t > 0 and 4*p+6 <= (s-4)*t
    d = (s*s-2*s-2)*t-2*s
    assert d > 0
    raw = (t*((s-2)*F-2*(s-1))-2*F-4*p)/d
    ans = s-2 + (s+2)*F + ceil(raw)
    # Independent algebraic normalization and ceiling.
    delta = (2*factorial(s-1) - 2*(s-1) - 4*p/t)/(s*s-2*s-2-2*s/t)
    assert raw == factorial(s-1) + delta
    assert ans == sum(factorial(j) for j in (s-1, s, s+1)) + s-2 + ceil(delta)
    return ans


def check(m):
    assert m >= 6
    s, b = 3*m, 2*m-1
    R, r = chart(m)
    K = 6 if R >= 11 else 3
    D = 2*R-1-K
    assert R >= 6 and 2+2*K <= D and 2*R-7 <= D
    p = b + Q(3, 2) + Q(1+2*K, 2*D)
    t = 2*b-1-Q(1, D)
    new = transfer(s, p, t)
    C = r*(2*R-1)-2
    old = transfer(s, b + Q(3, 2) + Q(3*r-2, 2*C), 2*b-1-Q(r, C))
    assert (new-old)*R**2*s**6 >= factorial(s)
    assert (new-old)*s**10 >= 16*factorial(s)
    return (s+1, R, r, K, D, old, new, new-old)


if __name__ == "__main__":
    max_m = int(sys.argv[1]) if len(sys.argv)>1 else 200
    assert max_m >= 6
    print("n,R,prior_cap,K,D,prior_lower,new_lower,gain")
    for m in range(6, max_m+1):
        row = check(m)
        if m <= 12 or "--all" in sys.argv:
            print(*row, sep=",")
    print("Verified", max_m-5, "instances from n=19 through n="+str(3*max_m+1),
          file=sys.stderr)

