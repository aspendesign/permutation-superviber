"""Reduce arbitrary contiguous shortening on all 98 seven-symbol representatives
to a reproducible set of small fixed- or free-end covering problems."""
from collections import defaultdict, Counter
import argparse, sys
from audit import valid_offsets
from families import get

def intervals(w,h,stride,details=False):
    n=7
    starts=list(valid_offsets(w,n))
    assert starts[0]==0 and starts[-1]==len(w)-n
    occ=defaultdict(list)
    for i in starts:
        occ[w[i:i+n]].append(i)
    assert len(occ)==5040
    # The target interval lies inside [a,b). All n-windows changing
    # at its boundaries will lie inside [i,j+n).
    from bisect import bisect_right, bisect_left
    x=0
    while x<=len(w)-h:
        a=x
        b=min(len(w),x+h+stride-1)
        i=bisect_right(starts,a-n)-1
        j=bisect_left(starts,b)
        left=i<0
        right=j==len(starts)
        assert not (left and right)
        begin=0 if left else starts[i]
        end=len(w) if right else starts[j]+n
        sub=w[begin:end]
        req={w[k:k+n] for k in starts[max(i,0):j+1]
             if occ[w[k:k+n]][0]>=begin and occ[w[k:k+n]][-1]<=end-n}
        if not left:req.add(sub[:n])
        if not right:req.add(sub[-n:])
        key,rev=problem(sub,req,left,right)
        yield (key,rev,begin,end) if details else key
        if b==len(w):
            break
        x+=stride

def problem(sub,req,left,right):
    n=7
    def key(r):
        text=sub[::-1] if r else sub
        tr=bytes.maketrans(text[:n],b'0123456')
        last=b'-' if left or right else text[-n:].translate(tr)
        return (len(text)-1,last,b''.join(sorted((u[::-1] if r else u).translate(tr) for u in req)))
    if left or right:
        return key(left),left
    return min((key(False),False),(key(True),True))


def generate(h,stride):
    assert 20<=h and 1<=stride and h+stride<=470
    unique=Counter()
    for index in range(98):
        unique.update(intervals(get(7,index),h,stride))
    print('width',h,'stride',stride,'covers',sum(unique.values()),'unique',len(unique),file=sys.stderr)
    return sorted(unique)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('width',type=int)
    p.add_argument('stride',type=int)
    a=p.parse_args()
    for limit,terminal,required in generate(a.width,a.stride):
        print(limit,terminal.decode(),required.decode())
