"""Standalone Python verifier and exchange decoder. No imports from the solver."""
from array import array
import argparse
from hashlib import sha256
from math import factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled")


def valid_offsets(w,n):
    last = [-1]*256
    left = 0
    for i,c in enumerate(w):
        if last[c] >= left:
            left = last[c]+1
        last[c] = i
        if i+1-left == n:
            yield left


def verify(w,n):
    if len(set(w)) != n:
        raise ValueError("wrong alphabet")
    seen=set()
    count=0
    for i in valid_offsets(w,n):
        seen.add(w[i:i+n])
        count+=1
    if len(seen)!=factorial(n):
        raise ValueError(f"covers only {len(seen)} of {factorial(n)}")
    return dict(n=n,length=len(w),distinct=len(seen),repeats=count-len(seen),
                sha256=sha256(w).hexdigest())


def canonical(w,n,one=False):
    # Halfar hash convention for matching the 98 published classes.
    target = (b'123456789' if one else b'0123456789')[:n]
    def norm(v):
        assert len(set(v[:n]))==n
        return v.translate(bytes.maketrans(v[:n],target))
    a,b=norm(w),norm(w[::-1])
    return min(a,b,key=lambda v:sha256(v).digest()) if one else min(a,b)


def positions(w,n,choice=0):
    """Occurrence representatives, in chronological order."""
    if not choice:
        seen=set()
        out=array('I')
        for i in valid_offsets(w,n):
            p=w[i:i+n]
            if p not in seen:
                seen.add(p)
                out.append(i)
    else:
        hits={}
        state=choice
        for i in valid_offsets(w,n):
            p=w[i:i+n]
            k,j=hits.get(p,(0,0))
            state=(1664525*state+1013904223)&0xffffffff
            if choice==1 or state%(k+1)==0:
                j=i
            hits[p]=(k+1,j)
        out=array('I',sorted(j for k,j in hits.values()))
    assert len(out)==factorial(n)
    return out


def parse(line):
    # One or two cycles of tail indices.
    d,x,y,*edges=map(int,line.split()[1:])
    assert len(edges)==len(set(edges))==x+y and x>=2 and y!=1
    links={}
    for cycle in [edges[:x],edges[x:]]:
        links.update(zip(cycle,cycle[1:]+cycle[:1]))
    return d,links


def patch(w,n,pos,line,local=False):
    """Recompute every overlap at changed boundaries, copy intact interiors."""
    d,links=parse(line)
    N=len(pos)
    assert min(links)>=0 and max(links)<=N
    if local:
        lo,hi=min(links),max(links)+1
        assert hi<N
    else:
        lo,hi=0,N-1
    cur=lo if local else (links.get(N,N)+1)%(N+1)
    out=bytearray()
    remaining=set(links)
    if N in links:
        remaining.remove(N)
    count=0
    while cur!=N:
        end=min((i for i in links if cur<=i<=hi),default=hi)
        assert cur<=end and count<=N
        a=pos[cur]
        k=n
        if out:
            k=next(j for j in range(1,n+1) if out[len(out)-n+j:]==w[a:a+n-j])
        out.extend(w[a+n-k:pos[end]+n])
        count+=end-cur+1
        if end in links:
            remaining.remove(end)
            cur=(links[end]+1)%(N+1)
        else:
            assert end==hi
            break
    assert not remaining and count==hi-lo+1
    if local:
        assert len(out)==pos[hi]+n-pos[lo]+d
        return pos[lo],pos[hi]+n,bytes(out)
    assert len(out)==len(w)+d
    return bytes(out)


def from_log(log,seed_dir,number):
    lines=Path(log).read_text().splitlines()
    meta=dict(t.split('=',1) for t in lines[0].split() if '=' in t)
    n=int(meta['n'])
    w=(Path(seed_dir)/Path(meta['seed']).name).read_bytes().strip()
    if int(meta['reverse']):
        w=w[::-1]
    pos=positions(w,n,int(meta['choice']))
    hits=[l for l in lines if l.startswith('H ')]
    out=patch(w,n,pos,hits[number])
    return out,verify(out,n)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file')
    p.add_argument('--hit',type=int,help='Zero-based hit in a saved exchange log')
    p.add_argument('--seeds',default='seeds')
    p.add_argument('--save')
    args=p.parse_args()
    if args.hit is None:
        word=Path(args.file).read_bytes().strip()
        print(verify(word,len(set(word))))
    else:
        word,details=from_log(args.file,args.seeds,args.hit)
        print(details)
    if args.save:
        Path(args.save).write_bytes(word)

