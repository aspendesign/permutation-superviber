"""Construct finite permutation actions attaining Theorem 2 of note II."""
from math import ceil
from fractions import Fraction


def example(r,q,v):
    assert r >= 3 and q >= 3 and v >= 0
    n = r*(v+1)
    x = [i//r*r + (i+1)%r for i in range(n)]
    y = list(range(n))
    used, seq = set(), []
    pos = 0
    for i in range(v):
        change = i > 0 and i%(q-1) == 0
        seq.extend([0]*(r-1-int(change)))
        seq.append(1)
        dest = (i+1)*r
        departure = i*r+(r-1 if change else 0)
        if i%(q-1) == 0:
            start = departure
        assert departure not in used
        used.add(departure)
        y[departure] = dest
        pos = dest
        if i == v-1 or (i+1)%(q-1) == 0:
            for _ in range((q-1-(i+1)%(q-1))%(q-1)):
                y[pos] = len(x)
                pos = len(x)
                x.append(pos)
                y.append(pos)
            y[pos] = start
            used.add(pos)
    seq.extend([0]*(r-1))
    return x,y,seq


def check():
    count=0
    for r in range(3,15):
        for q in range(3,15):
            for v in range(4*q+2):
                x,y,seq=example(r,q,v)
                for p,k in [(x,r),(y,q)]:
                    assert sorted(p)==list(range(len(p)))
                    for i in range(len(p)):
                        j=i
                        for _ in range(k):
                            j=p[j]
                        assert j==i
                i=0
                seen={i}
                for a in seq:
                    i=x[i]
                    if a:
                        i=y[i]
                    assert i not in seen
                    seen.add(i)
                assert len(seq)==r*(v+1)-max(1,ceil(Fraction(v,q-1)))
                assert sum(seq)==v
                count+=1
    print('Verified',count,'sharp finite actions.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled.')
    check()
