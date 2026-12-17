"""Exact shortest covering words with specified required permutations and terminals.
No preprocessing, assumed ordering of rotation classes or external libraries.
"""
from itertools import permutations
import argparse


def windows(w,n):
    return [v for i in range(len(w)-n+1) if len(set(v:=w[i:i+n]))==n]


def solve(required,start,stop,limit,cache=False):
    """Return shortest spellings up to limit, node count and accepted path count.

    The start is fixed. If stop is None the last permutation is free. Repeated
    occurrences are allowed even though one representative of each is chosen.
    """
    n=len(start)
    target=set(required)
    assert start in target and (stop is None or (stop in target and start!=stop))
    assert all(sorted(v)==sorted(start) for v in target)
    p=[start]+sorted(target-{start,stop})+([stop] if stop is not None else [])
    m=len(p)
    assert m>0
    if m==1:
        return ({start} if len(start)<=limit else set()),1,int(len(start)<=limit)
    ix={v:i for i,v in enumerate(p)}
    # The special index m acts like a permanently removed vertex.
    succ=[ix.get(v[1:]+v[:1],m) for v in p]
    pred=[ix.get(v[-1:]+v[:-1],m) for v in p]
    label=[-1]*m
    rings={}
    for i,v in enumerate(p):
        key=min(v[j:]+v[:j] for j in range(n))
        if key not in rings:
            rings[key]=len(rings)
        label[i]=rings[key]
    fill=[0]*len(rings)
    for i in range(m):
        if pred[i]==m:
            fill[label[i]]=1  # this orbit was already broken
    components=pred.count(m)+fill.count(0)
    def change(j):
        return 0 if fill[label[j]]==0 else 1-seen[pred[j]]-seen[succ[j]]
    seen=[0]*m+[1]
    components+=change(0)
    seen[0]=1
    fill[label[0]]+=1
    # At each visited state, slack is measured without the possible discount
    # for continuing from the current permutation along a weight-one edge.
    slack=limit-n-(m-1)-components
    if slack+1-seen[succ[0]]<0:
        return set(),1,0
    # A jump can consume at most the current adjusted slack plus 2.
    width=min(n,slack+3)
    graph=[sorted((d,j) for j,v in enumerate(p) if i!=j
                  for d in range(1,width+1) if u[d:]==v[:n-d]) for i,u in enumerate(p)]
    remaining=m-1
    nodes=hits=0
    answers=set()
    parts=[start]
    dead=set()
    def visit(i,left,raw,mask):
        nonlocal nodes,hits
        nodes+=1
        if left==0:
            hits+=1
            answers.add(b''.join(parts))
            return
        mark=hits
        if cache and (i,mask,raw) in dead:
            return
        for d,j in graph[i]:
            if d>raw+2:
                break
            if seen[j] or (stop is not None and j==m-1 and left>1):
                continue
            new=raw-(d-1)-change(j)
            if new+1-seen[succ[j]]<0:
                continue
            seen[j]=1
            fill[label[j]]+=1
            parts.append(p[j][-d:])
            visit(j,left-1,new,(mask|(1<<j)) if cache else 0)
            parts.pop()
            fill[label[j]]-=1
            seen[j]=0
        if cache and mark==hits and len(dead)<400000:
            dead.add((i,mask,raw))
    visit(0,remaining,slack,1)
    if answers:
        best=min(map(len,answers))
        assert best<=limit
        answers={a for a in answers if len(a)==best}
    return answers,nodes,hits


def fixed(word,n):
    needed=set(windows(word,n))
    return solve(needed,word[:n],word[-n:],len(word))


def small(n):
    a=bytes(range(48,48+n))
    return solve(map(bytes,permutations(a)),a,None,[0,1,3,9,33,153][n],True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,choices=range(1,6))
    args=parser.parse_args()
    result,nodes,hits=small(args.n)
    print('canonical',len(result),'nodes',nodes,'paths',hits)
    for word in sorted(result):
        print(word.decode())
