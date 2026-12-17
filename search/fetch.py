"""Obtain reproducible seeds. See README.md for source and credit."""
import hashlib
import io
import lzma
import urllib.request
from math import factorial
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

PIN='507371d10375cd0906c3b0c0033f22a81136dd7b'
BASE='https://raw.githubusercontent.com/jhalfar/superpermutations/'+PIN+'/ties/'
ALMANAC='https://superpermutations.com/w/W-'
S=Path('seeds')

def detour(data):
    """Decode the pinned W-0381 stream, including its SHA-256 trailer."""
    f=io.BytesIO(lzma.decompress(data))
    assert f.read(8)==b'Detour\x01\x0a' and f.read(10)==b'0123456789'
    def var():
        t=0
        for j in range(10):
            x=f.read(1)[0]
            t |= (x&127)<<(7*j)
            if x<128:
                return t
        raise ValueError('bad varint')
    w=bytearray()
    while True:
        c=[0]*11
        for _ in range(var()):
            k=1
            while c[k]==10-k:
                c[k]=0
                k+=1
            c[k]+=1
            w.extend(w[-10:-10+k][::-1])
        code=var()
        if code==0:
            break
        if code==1:
            w.extend(f.read(10))
        elif code==2:
            w.extend(f.read(var()))
        else:
            j=code-3
            k=1
            while j>=factorial(k):
                j-=factorial(k)
                k+=1
            rev=list(w[-10:][:k][::-1])
            for i in reversed(range(k)):
                a,j=divmod(j,factorial(i))
                w.append(rev.pop(a))
    assert len(w)==4034853 and hashlib.sha256(w).digest()==f.read()
    return bytes(w)

def get(name,url):
    p=S/name
    if not p.exists():
        with urllib.request.urlopen(url,timeout=60) as u:
            data=u.read()
        p.write_bytes(data)
    return p.read_bytes()

def public(i):
    if i=='0381':
        dat=get('0381.xz',ALMANAC+i+'/download')
        assert hashlib.sha256(dat).hexdigest()=='41ac4fda144009596795082ccbbbf5f437d7908d87ec9219355b78e451224b8f'
        (S/'0381.txt').write_bytes(detour(dat))
    else:
        get(i+'.txt',ALMANAC+i+'/download/text')

def extra(i):
    name=f'7-5905-{i:03}.txt'
    get(name, BASE+'7/'+name)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    S.mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(public,'0021 0276 0360 0078 0080 0277 0270 0281 0381'.split()))
        get('classes.tsv',BASE+'classes.tsv')
        list(pool.map(extra,range(14,99)))

