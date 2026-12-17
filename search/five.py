"""The all-n five-spelling construction. See note III for the optimality argument."""
from collections import Counter
import argparse
import subprocess
from solve import fixed, windows

def turn(v):
    return v[1:]+v[:1]


def orbit(v,k):
    for _ in range(k):
        yield v
        v=turn(v)


def records(n):
    """Lists of successive permutation windows with multiplicities."""
    assert 5<=n<=256
    a,b,c,d=map(bytes,([0],[1],[2],[3]))
    E=bytes(range(4,n))
    F=E+b
    T=a+b+c+d+E
    Z=F[1:]+d+c+F[:1]+a
    U=c+d+F+a
    V=F+d+c+a
    def string(x,y):
        return [p for i in range(len(F)+1)
                for p in orbit(F[i:]+x+y+F[:i]+c,n)]
    A=string(a,d)
    B=string(d,a)
    left=[[*orbit(U,n+1),*A],[U,*A,*orbit(turn(U),n-1)]]
    right=[[*B,*orbit(a+F+d+c,n+1)],[*orbit(V,n-1),*B,a+F+d+c]]
    return [[T,*p,*q,Z] for p in left for q in right]+[
        [T,*orbit(U,n),*B,*A,*orbit(V,n),Z]]


def spell(parts):
    out=bytearray(parts[0])
    n=len(out)
    for v in parts[1:]:
        k=next(j for j in (1,2,3) if out[len(out)-n+j:]==v[:n-j])
        out.extend(v[-k:])
    return bytes(out)


def check(n,replay=None,exact=True):
    seq=records(n)
    required=set(seq[0])
    assert len(required)==2*n*(n-1)+2
    solutions=set()
    for path in seq:
        w=spell(path)
        assert len(w)==2*n*n+n+3 and windows(w,n)==path
        assert set(path)==required
        solutions.add(w)
    assert len(solutions)==5
    assert Counter(len(v)-len(required) for v in seq)=={0:2,1:2,2:1}
    if not exact:
        return
    sol,nodes,paths=fixed(spell(seq[-1]),n)
    assert sol==solutions
    extra=''
    if replay:
        reverse=subprocess.run([replay,str(n),bytes(x+48 for x in spell(seq[-1])).decode('ascii')],
                               capture_output=True,check=True)
        assert {bytes(x-48 for x in y) for y in reverse.stdout.splitlines()}==solutions
        extra='reverse '+reverse.stderr.decode().strip()
    print('n',n,'length',len(w),'support',len(required),'spellings',len(sol),
          'nodes',nodes,'paths',paths,extra)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay')
    args=p.parse_args()
    for n in range(5,13):
        check(n,args.replay)
    for n in range(13,51):
        check(n,exact=False)
    print('Explicit constructions also checked for n=13 through 50.')
