"""Exact maximum for the local binary constraints. Python 3.9+, no packages.
A word has no bb, no alternating factor longer than d=2R-1, and no
aba (ab)^(r-1) a aba for r=R,R-1,R-2.  The cuts are precisely the aa edges.
This relaxation does not assert realizability by an overlap path.
"""
import sys
if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def maximum(R, pieces):
    assert R >= 6 and pieces >= 1
    d = 2*R-1
    h, rem = divmod(max(0, pieces-2), 3)
    return pieces*d-h*min(18,d-1)-min(6*rem,d-1)


def witness(R, pieces):
    """Length of each alternating run of consecutive letters. All start with a."""
    d = 2*R-1
    if pieces == 1:
        return [d]
    h, rem = divmod(pieces-2, 3)
    triple = [d,1,d] if d-1 < 18 else [d-6]*3
    tail = [1]+[d]*(rem-1) if d-1 < 6*rem else [d-6]*rem
    return [d] + triple*h + tail + [d]


def direct_check(R, pieces):
    """Check the constructed binary string without the piecewise DP rules."""
    lengths = witness(R, pieces)
    w = "".join("ab"*(x//2)+"a" for x in lengths)
    assert len(w) == maximum(R, pieces)
    assert sum(x==y=="a" for x,y in zip(w,w[1:])) == pieces-1
    assert "bb" not in w and "ab"*R not in w and "ba"*R not in w
    for r in range(R-2, R+1):
        assert "aba"+"ab"*(r-1)+"a"+"aba" not in w


def dp(R, upto):
    """DP over the two most recent pieces. Keep every permitted length.
    A missing left neighbor has length zero. The last piece is unrestricted
    in parity, so taking the maximum is done before filtering out even
    internal pieces. Keeping only the predicate (previous >= 3) is exact.
    """
    d = 2*R-1
    yield d
    states = {(False,l):l for l in range(1,d+1)}
    for v in range(2,upto+1):
        out = {}
        for (has_left,l), value in states.items():
            if v>=3 and l%2==0:
                continue
            for j in range(1,d+1):
                if has_left and j>=3 and l in (d,d-2,d-4):
                    continue
                key = (l>=3,j)
                out[key] = max(out.get(key,0), value+j)
        yield max(out.values())
        states = out


if __name__ == "__main__":
    N = 0
    for R in range(6,31):
        for v,ans in enumerate(dp(R,120),1):
            assert ans == maximum(R,v), (R,v,ans,maximum(R,v))
            direct_check(R,v)
            N += 1
    print("Exact DP and explicit binary witnesses verified for",N,"pairs (R=6..30, v=1..120).")
