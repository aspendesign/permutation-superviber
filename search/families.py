"""Unrank, verify and certify finite families of contiguous superpermutations.

    python3 families.py 10 --index 123456 --out ten.txt
    python3 families.py 8 --repeats 17 --out eight.txt
    python3 families.py 7 --all --out seven.txt
    python3 families.py --check
    python3 families.py --check --replay ./replay

Numbering is zero based. Inputs and generated words use single-byte digits.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
import argparse, json, lzma, subprocess
from audit import canonical, verify
from solve import fixed, windows

D=Path(__file__).resolve().parent/'data'
DIGITS=b'0123456789'
LENGTHS=(0,1,3,9,33,153,872,5905,46173,408689,4034853)
EXPECT={7:98,8:5**24*2**8,9:5**178*2**21,10:5**1172}


def digest(data):
    return sha256(data).hexdigest()


@lru_cache(None)
def cases(n):
    return json.loads(lzma.decompress((D/f'n{n}.json.xz').read_bytes()))


def blocks(case):
    n=case['n']
    text=case['text'].encode()
    for start,key in case['blocks']:
        template=case['templates'][key]
        relabel=bytes.maketrans(DIGITS[:n],text[start:start+n])
        opts=[w.encode().translate(relabel) for w in template['spellings']]
        yield start,opts


def count(case):
    return prod(len(case['templates'][k]['spellings']) for _,k in case['blocks'])


def generate(case,index=0,repeats=None):
    n=case['n']
    if not 0<=index<count(case):
        raise IndexError('index out of range')
    word=bytearray(case['text'].encode())
    for start,opts in blocks(case):
        if repeats is None:
            index,choice=divmod(index,len(opts))
        else:
            counts=[len(windows(s,n)) for s in opts]
            offset=min(counts)
            delta=min(repeats,max(counts)-offset)
            choice=max(i for i,c in enumerate(counts) if c==offset+delta) if n==10 else counts.index(offset+delta)
            repeats-=delta
        word[start:start+len(opts[choice])]=opts[choice]
    if repeats:
        raise ValueError('repeat count out of range')
    return bytes(word)


def get(n,index=0,repeats=None):
    if n<7:
        if n==6:
            from catalog import verify as catalog
            entries=catalog(Path('six.xz'))
        else:
            entries=[w for w in (D/'small.txt').read_bytes().splitlines() if len(w)==LENGTHS[n]]
        if repeats is not None:
            entries=(w for w in entries if len(windows(w,n))-len(set(windows(w,n)))==repeats)
            entry=next(entries,None)
            if entry is None:
                raise ValueError('no such repeat count')
            return entry
        return entries[index]
    for c in cases(n).values():
        if index<count(c):
            return generate(c,index,repeats)
        index-=count(c)
    raise IndexError('index out of range')


@lru_cache(None)
def check_template(n,s,choices,executable):
    solution,nodes,hits=fixed(s,n)
    assert len(solution)==len(choices) and solution==set(choices)
    if executable:
        p=subprocess.run([executable,str(n),s.decode()],capture_output=True,check=True)
        assert set(p.stdout.splitlines())==solution
    return nodes,hits


def certify(n,executable=None):
    # Every interval keeps the boundary letters and all its distinct windows.
    # A single scan of the base word therefore certifies all combinations.
    total=0
    known={r[2]:r[1] for line in (D/'classes7.tsv').read_text().splitlines()
           if (r:=line.split('\t'))}
    allseven=set()
    for name,case in cases(n).items():
        assert name==case['seed'] and case['n']==n
        w=case['text'].encode()
        assert digest(w)==case['sha256'] and len(w)==LENGTHS[n]
        info=verify(w,n)
        assert set(w)==set(DIGITS[:n])
        fixedpos=bytearray(b'\x01')*len(w)
        summary=Counter()
        end=0
        extra=info['repeats']
        for (start,key),(a,opts) in zip(case['blocks'],blocks(case)):
            assert start==a and a>=end and len(set(opts))==len(opts)
            end=a+len(opts[0])
            original=w[a:end]
            assert len(original)>=2*n and original in opts
            base=windows(original,n)
            support=set(base)
            extra-=len(base)-len(support)
            assert original[:n] in support and original[-n:] in support
            fixedpos[a+n:end-n]=b'\0'*(end-a-2*n)
            counts=Counter()
            for variant in opts:
                assert len(variant)==len(original)
                assert variant[:n]==original[:n] and variant[-n:]==original[-n:]
                hits=windows(variant,n)
                assert set(hits)==support
                counts[len(hits)-len(support)]+=1
            t=tuple(counts[x] for x in range(max(counts)+1))
            assert t in ((1,1),(2,2,1))
            summary[t]+=1
            relabel=bytes.maketrans(original[:n],DIGITS[:n])
            z=original.translate(relabel)
            assert digest(z).startswith(key)
            nodes,paths=check_template(n,z,tuple(x.translate(relabel) for x in opts),executable)
            assert (nodes,paths)==(case['templates'][key]['nodes'],case['templates'][key]['paths'])
        assert extra==0
        total+=count(case)
        if n==7:
            for j in range(count(case)):
                v=generate(case,j)
                verify(v,7)
                h=digest(canonical(v,7,True))
                assert h not in allseven and known[h]==name
                allseven.add(h)
            conflict='direct'
        else:
            normalized=lambda u:u.translate(bytes.maketrans(u[:n],DIGITS[:n]))
            x,y=normalized(w),normalized(w[::-1])
            conflict=next(i for i in range(len(w))
                          if fixedpos[i] and fixedpos[-1-i] and x[i]!=y[i])
        print(name,'five',summary[(2,2,1)],'two',summary[(1,1)],'reversal check',conflict)
    if n==7:
        assert allseven==set(known)
    assert total==EXPECT[n]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,nargs='?',choices=range(1,11))
    p.add_argument('--check',action='store_true')
    p.add_argument('--replay',help='independent C executable for block checks')
    p.add_argument('--out',type=Path)
    group=p.add_mutually_exclusive_group()
    group.add_argument('--all',action='store_true',help='write all representatives for n <= 7')
    group.add_argument('--index',type=int)
    group.add_argument('--repeats',type=int)
    args=p.parse_args()
    if args.check:
        for n in ([args.n] if args.n else range(7,11)):
            if n<7:
                p.error('Use catalog.py or replay for n <= 6')
            certify(n,args.replay)
        print('All selected checks passed.')
        return
    if not args.n or not args.out:
        p.error('Choose n and --out or use --check.')
    n=args.n
    if min(args.index or 0,args.repeats or 0)<0:
        p.error('Use nonnegative indices and repeat counts.')
    if args.all:
        if n>7:
            p.error('Use --index or --repeats for the large families.')
        if n==6:
            from catalog import verify as catalog
            values=catalog(Path('six.xz'))
        else:
            values=[get(n,i) for i in range(98 if n==7 else 8 if n==5 else 1)]
            for v in values:
                verify(v,n)
        args.out.write_bytes(b''.join(w+b'\n' for w in values))
        print('Saved',len(values),'representatives')
        return
    w=get(n,args.index or 0,args.repeats)
    info=verify(w,n)
    assert info['length']==LENGTHS[n]
    if args.repeats is not None:
        assert info['repeats']==args.repeats
    args.out.write_bytes(w)
    print(json.dumps(info))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main()
