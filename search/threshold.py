"""Calculate the least substring width for every class edge."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from families import get, cases, count, blocks

def width(u,v):
    # A move shorter than len(u)-14 cannot touch both end permutations.
    # Either preserved end determines the relabelling.
    best=len(u)
    for target in (v,v[::-1]):
        for p in (slice(0,7),slice(-7,None)):
            w=target.translate(bytes.maketrans(target[p],u[p]))
            assert u!=w
            left=next(i for i,(a,b) in enumerate(zip(u,w)) if a!=b)
            right=next(i for i,(a,b) in enumerate(zip(u[::-1],w[::-1])) if a!=b)
            best=min(best,len(u)-left-right)
    return best

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled.')
    data=Path(__file__).resolve().parent/'evidence'/'moves.csv'
    words=[get(7,i) for i in range(98)]
    adj={tuple(map(int,line.split(','))) for line in data.read_text().splitlines()[1:]}
    expected=set()
    start=0
    for group in cases(7).values():
        m=count(group)
        k=len(next(blocks(group))[1])
        for i,j in combinations(range(m),2):
            if i%k==j%k or i//k==j//k:
                expected.update([(start+i,start+j),(start+j,start+i)])
        start+=m
    assert expected==adj and start==98
    bins=Counter()
    for i,j in combinations(range(98),2):
        best=width(words[i],words[j])
        assert (best<=200)==((i,j) in adj)
        if best<=200:
            bins[best]+=1
    print('least width, undirected edges',sorted(bins.items()))
