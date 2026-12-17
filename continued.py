"""Sharp group and continued-fraction superpermutation bounds. Python 3.9+, no libraries.
Run python3 continued.py 500 to check 494 cases. Run python3 continued.py --n 28
for a single evaluation. 'Depth' uses the Lean indexing with depth zero = r.
"""
from fractions import Fraction as Fr
from math import factorial, isqrt, lcm, ceil
import argparse
import verify as old

if not __debug__:
    raise SystemExit("Use Python without -O so checks remain active.")


def stacks(k, s):
    """Cycle lengths of shift by -(7k+2) after swaps (7j,7j+1)."""
    length = 7*k + 2
    assert k >= 0 and s >= length
    q, a = divmod(s, length)
    swap = list(range(length+1))
    for i in range(7, length, 7):
        swap[i], swap[i+1] = i+1, i
    seen = set()
    out = []
    for t in range(1, length+1):
        if t in seen:
            continue
        i, total = t, 0
        while i not in seen:
            seen.add(i)
            total += q + int(i <= a)
            i = (swap[i]+a-1) % length + 1
        assert i == t
        out.append(total)
    assert sum(out) == s
    return sorted(out)


def radius(s):
    if s % 7 == 0:
        return 2*s//7
    u = pow(7, -1, s)
    return u*(s-u)


def period(s):
    assert s % 3 == 0 and s >= 18 and s != 21
    return 28 if s == 18 else lcm(*stacks(3,s))


def validate_maps(s):
    """Compare the compressed period with the explicit permutation.
    old.mul uses composition, with the rightmost map applied first.
    """
    m = s//3
    g = (0,s,s-2,s-1,2,1,*range(3,s-2))
    h = (0,1,s,*range(2,s))
    A,B = [old.mul(old.power(g, x),h) for x in (2*m-2,2*m-1)]
    P = old.mul(A,B)
    R = radius(s)
    assert old.order(P) == R
    Xinv = old.mul(old.power(P,R-4),A)
    r = old.order(Xinv)
    assert r == period(s) and 5 <= r and 4*r <= s*s
    rho = (0,2,3,1,*range(4,s+1))
    inverse = old.mul(old.power(rho,2),old.mul(Xinv,rho))
    shift = [0]+[(i-1-23)%s+1 for i in range(1,s+1)]
    for t in (7,14,21):
        i,j = (t-1)%s+1,t%s+1
        shift[i],shift[j] = shift[j],shift[i]
    assert tuple(shift) == inverse
    return R,r


def rational_value(s,R,alpha):
    """Use the same exact transfer routine as for the first bound."""
    b = 2*(s//3)-1
    w = Fr(2,1)/alpha
    C,E = 2*R-7-w,14+3*w
    assert 0 < w <= Fr(1,2) and E+1 <= C
    return old.transfer(s, b+Fr(3,2)+(1+E)/(2*C), 2*b-1-1/C)


def exact_limit(s,R,r):
    """Ceiling of a linear fractional function at a quadratic irrational.
    Rationalize only after evaluating both linear forms symbolically.
    """
    F,b,D = factorial(s), 2*(s//3)-1, 2*R-7
    T = 2*b-1
    def pair(w):
        C = D-w
        return ((T*C-1)*((s-2)*F-2*(s-1))-(2*F+4*b+6)*C-30-6*w,
                (s*s-2*s-2)*(T*C-1)-2*s*C)
    # w = R - sqrt(delta)/r. Multiplying by r clears the denominator.
    delta = (R*r)**2 - 4*R*r
    n0,d0 = pair(R)
    n1,d1 = pair(R-1)
    A,B,C,D1 = r*n0, n1-n0, r*d0, d1-d0
    P,Q,M = A*C-B*D1*delta, B*C-A*D1, C*C-D1*D1*delta
    assert M != 0
    if M < 0:
        P,Q,M = -P,-Q,-M
    u = isqrt(Q*Q*delta)
    top = P+(u+int(u*u < Q*Q*delta) if Q >= 0 else -u)
    return s-2+(s+2)*F + (top+M-1)//M


def evaluate(s,depth_check=True,full=True):
    assert s >= 18 and s%3 == 0 and s != 21
    if full:
        R,r = validate_maps(s)
    else:
        R,r = radius(s),period(s)
    b,D = 2*(s//3)-1,2*R-7
    base = old.transfer(s,b+Fr(3,2)+Fr(13,2*D),2*b-1-Fr(1,D))
    new = exact_limit(s,R,r)
    a,c = Fr(r),Fr(R)
    zero = rational_value(s,R,a)
    assert zero-base >= Fr(factorial(s), r*R**2*s**6) >= Fr(64*factorial(s),s**12)
    assert new >= zero
    sharp = rational_value(s,R,r-Fr(1,R-1))
    assert sharp >= new
    row = [s+1,R,r,base,zero,new,sharp,sharp-base]
    if depth_check:
        for j in range(2*s+1):
            value = rational_value(s,R,a)
            assert zero <= value <= new
            if value == new:
                return row+[j]
            a,c = r-1/c, R-1/a
        raise AssertionError("Depth search cap exhausted")
    return row+[""]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("max_m",nargs="?",default=100,type=int)
    p.add_argument("--n",type=int,help="Evaluate one alphabet size")
    p.add_argument("--all",action="store_true",help="Print every row")
    args=p.parse_args()
    if args.n is not None and (args.n<19 or args.n%3!=1 or args.n==22):
        p.error("Requires n=19,25,28,31,... . For n=22 use verify.py.")
    if args.max_m < 6:
        p.error("Choose max_m >= 6")
    print("n,R,r,first_bound,depth_zero,limit_bound,sharp_bound,extra_gain,first_limit_depth")
    M = [args.n//3] if args.n else range(6,args.max_m+1)
    count,dc = 0,0
    for m in M:
        if m==7:
            continue
        detailed = m<=30 or args.all or args.n is not None
        row=evaluate(3*m,depth_check=detailed)
        count+=1
        dc+=int(detailed)
        if m<=12 or args.all or args.n is not None:
            print(*row,sep=",")
    import sys
    print("Verified",count,"sizes including",dc,"exact finite-depth matches.",file=sys.stderr)


if __name__ == "__main__":
    main()
