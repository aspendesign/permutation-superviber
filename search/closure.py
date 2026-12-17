"""Check the finite replay logs and build the seven-symbol move graph.
Logs are a record, not a substitute for rerunning the C search."""
import argparse, hashlib
from collections import Counter,defaultdict
from pathlib import Path
from intervals import intervals,generate
from families import get
from audit import canonical,verify


def readlogs(files,keys,enumerate_ties):
    results={}
    solutions=defaultdict(set)
    for path in files:
        for line in Path(path).read_bytes().splitlines():
            if line.startswith(b'W '):
                _,i,word=line.split()
                i=int(i)
                assert enumerate_ties and len(word)==keys[i][0]+1
                solutions[i].add(word)
            else:
                i,limit,size,margin,nodes,outcome=line.split()
                i=int(i)
                assert outcome==(b'COMPLETE' if enumerate_ties else b'UNSAT')
                assert 0<=i<len(keys) and i not in results
                assert int(limit)==keys[i][0]+int(enumerate_ties) and int(size)*7==len(keys[i][2])
                results[i]=int(nodes)
    assert sorted(results)==list(range(len(keys)))
    print('problems',len(keys),'nodes',sum(results.values()))
    if enumerate_ties:
        assert set(solutions)==set(results)
        print('unique outputs per problem',sorted(Counter(map(len,solutions.values())).items()))
    return solutions


def graph(keys,solutions,h,stride):
    ids={k:i for i,k in enumerate(keys)}
    words=[get(7,i) for i in range(98)]
    known={canonical(w,7):i for i,w in enumerate(words)}
    assert len(known)==98
    moves=[set() for _ in words]
    seen=set()
    for i,w in enumerate(words):
        for key,rev,start,end in intervals(w,h,stride,True):
            sub=w[start:end]
            alphabet=sub[::-1][:7] if rev else sub[:7]
            restore=bytes.maketrans(b'0123456',alphabet)
            old=False
            for new in solutions[ids[key]]:
                block=new.translate(restore)
                if rev:
                    block=block[::-1]
                if sub==block:
                    old=True
                    continue
                diff=[j for j,(x,y) in enumerate(zip(sub,block)) if x!=y]
                if diff[-1]-diff[0]+1>h:
                    continue
                v=w[:start]+block+w[end:]
                image=canonical(v,7)
                if image not in seen:
                    verify(v,7)
                    if image not in known:
                        Path('candidate-'+hashlib.sha256(image).hexdigest()+'.txt').write_bytes(image)
                        raise ValueError('word outside the reference set')
                    seen.add(image)
                moves[i].add(known[image])
            assert old
    print('degrees',sorted(Counter(map(len,moves)).items()))
    components=[]
    for i,edges in enumerate(moves):
        assert all(i in moves[j] for j in edges)
        if any(i in c for c in components):
            continue
        c,stack={i},[i]
        while stack:
            j=stack.pop()
            for k in moves[j]-c:
                c.add(k)
                stack.append(k)
        components.append(c)
    print('directed adjacencies',sum(map(len,moves)),'components',sorted(map(len,components)))
    return moves


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('width',type=int)
    p.add_argument('stride',type=int)
    p.add_argument('logs',nargs='+')
    p.add_argument('--ties',action='store_true')
    p.add_argument('--csv',type=Path)
    a=p.parse_args()
    keys=generate(a.width,a.stride)
    results=readlogs(a.logs,keys,a.ties)
    if a.ties:
        moves=graph(keys,results,a.width,a.stride)
        if a.csv:
            a.csv.write_text('source,target\n'+''.join(f'{i},{j}\n' for i,g in enumerate(moves) for j in sorted(g)))
