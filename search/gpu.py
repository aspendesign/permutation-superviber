"""Stochastic GPU search for deep single cycles. Every saved word is CPU verified."""
import argparse, os, sys, time, datetime, hashlib, json, traceback, ctypes, shutil
from pathlib import Path
from itertools import permutations
from audit import positions, patch, canonical, verify
root=Path(__file__).resolve().parent
os.chdir(root)
sys.path.insert(0,str(root/'ocl'))
import numpy as np
import pyopencl as cl

source=r"""
uint step(uint x){x^=x<<13;x^=x>>17;return x^(x<<5);}
__kernel void sample(__global const int *g, int size, uint key, __global int *ans){
 uint rng=step((get_global_id(0)+1)*0x9e3779b9u^key)|1;
 // Each row has at most eight new edges, followed by sentinel entries.
 for(int rep=0; rep<8; rep++){
   rng=step(rng+key); int base=mul_hi(rng,(uint)size), cur=base;
   int path[39];int score=0, headroom=rep%3;
   for(int k=1;k<=39;k++){
     path[k-1]=cur;
     int candidates=0,mask=0;
     for(int j=0;j<9;j++){
       int code=g[9*cur+j]; if(code<0)break;
       int dst=code&65535, delta=(code>>16)-10;
       if(dst==base){
         if(k>=3 && (k&1) && (score+delta<0 || (k>=9 && score+delta==0))){
           // Follow the contracted tour of the cuts. Reject a proper subtour.
           int at=0,sz=0;
           do{
             int cut=path[(at+1)%k],low=99999,wrap=99999,ix=0,wx=0;
             for(int z=0;z<k;z++){
               int p=path[z];
               if(p<wrap){wrap=p;wx=z;}
               if(p>cut&&p<low){low=p;ix=z;}
             }
             at=(low<99999?ix:wx);sz++;
           }while(at!=0&&sz<=k);
           if(sz==k){
             int bank=(score+delta<0?0:1);
             int id=atomic_inc((volatile __global unsigned int*)(ans+bank));
             if(id<128){
               int b=2+(id+bank*128)*41;
               ans[b]=score+delta;ans[b+1]=k;
               for(int z=0;z<k;z++)ans[b+2+z]=path[z];
             }
           }
         }
       }else if(score+delta<=headroom){mask|=1<<j;candidates++;}
     }
     if(!candidates)break;
     rng=step(rng+key);int pick=mul_hi(rng,(uint)candidates);
     while(pick-->0)mask&=mask-1;
     int link=g[9*cur+31-clz((uint)(mask&(-mask)))];
     cur=link&65535;score+=(link>>16)-10;
     int duplicate=0;
     for(int z=0;z<k;z++)duplicate|=(path[z]==cur);
     if(duplicate)break;
   }
 }
}
"""
def graph(w,n):
    pos=positions(w,n)
    words=[w[i:i+n] for i in pos]
    ids={p:i-1 for i,p in enumerate(words)}
    rows=np.full((len(pos)-1,9),-1,dtype=np.int32)
    for i,p in enumerate(words[:-1]):
        j=0
        for d in (1,2,3):
            for t in permutations(p[:d]):
                u=ids[p[d:]+bytes(t)]
                if u>=0 and i!=u:
                    rows[i,j]=u+((10+d-(pos[u+1]-pos[u]))<<16)
                    j+=1
    return pos,rows

def run(args,out):
    until=datetime.datetime.fromisoformat(args.until).timestamp()
    dev=next(d for p in cl.get_platforms() for d in p.get_devices() if 'NVIDIA' in d.name)
    ctx=cl.Context([dev])
    queue=cl.CommandQueue(ctx)
    kernel=cl.Program(ctx,source).build().sample
    mf=cl.mem_flags
    buf=np.zeros(2+41*256,dtype=np.int32)
    result=cl.Buffer(ctx,mf.READ_WRITE,buf.nbytes)
    seeds=['0021','0080','0360','0078','0276','0277']+[p.stem for p in sorted(Path('seeds').glob('7-5905-*.txt'))]
    state=dict(device=dev.name,until=args.until,batches=0,trials=0,verified=0,shorter=0,overflow=0,pid=os.getpid())
    def report(mode):
        state.update(mode=mode,updated=time.time())
        (out/'gpu.tmp').write_text(json.dumps(state))
        os.replace(out/'gpu.tmp',out/'gpu.json')
    turn=0
    seen=set()
    size=262144
    print(dev.name,flush=True)
    while time.time()<until and not (out/'STOP').exists():
        if shutil.disk_usage(out).free<10*2**30:break
        seed=seeds[turn%len(seeds)]
        w=Path('seeds',seed+'.txt').read_bytes().strip()
        if (turn//len(seeds))%2:w=w[::-1]
        n=len(set(w))
        pos,rows=graph(w,n)
        edges=cl.Buffer(ctx,mf.READ_ONLY|mf.COPY_HOST_PTR,hostbuf=rows)
        state.update(seed=seed,reverse=bool((turn//len(seeds))%2))
        turn+=1
        stop=min(until,time.time()+360)
        raw=set()
        last=0
        while time.time()<stop and not (out/'STOP').exists():
            if os.name=='nt':
                info=ctypes.create_string_buffer(12)
                if not ctypes.windll.kernel32.GetSystemPowerStatus(info) or info.raw[0]!=1:
                    report('battery_pause');time.sleep(3);continue
            t=time.perf_counter()
            cl.enqueue_fill_buffer(queue,result,np.int32(0),0,8)
            key=np.uint32((state['batches']*2654435761+1013904223)&0xffffffff)
            kernel(queue,(size,),(128,),edges,np.int32(len(rows)),key,result)
            cl.enqueue_copy(queue,buf,result,is_blocking=True)
            elapsed=time.perf_counter()-t
            state['batches']+=1
            state['trials']+=8*size
            if elapsed<.035:size=min(2097152,2*size)
            if elapsed>.17:size=max(16384,size//2)
            for bank in (0,1):
                state['overflow']+=max(0,int(buf[bank])-128)
                for j in range(min(int(buf[bank]),128)):
                    i=2+41*(bank*128+j)
                    cost,k=map(int,buf[i:i+2])
                    path=tuple(map(int,buf[i+2:i+2+k]))
                    m=path.index(min(path))
                    path=path[m:]+path[:m]
                    if path in raw:continue
                    raw.add(path)
                    line=f'H {cost} {k} 0 '+' '.join(map(str,path))
                    word=canonical(patch(w,n,pos,line),n,n==7)
                    h=hashlib.sha256(word).hexdigest()
                    if h in seen:continue
                    v=verify(word,n)
                    seen.add(h)
                    (out/f'{n}-{len(word)}-{h}.txt').write_bytes(word)
                    with (out/'hits.jsonl').open('a') as log:
                        print(json.dumps(dict(**v,seed=seed,reverse=state['reverse'],edit=line)),file=log)
                    state['verified']+=1
                    state['shorter']+=int(len(word)<len(w))
            if time.time()-last>5:
                report('running');last=time.time()
        edges.release()
    report('stopped')
    print(state,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--until',required=True)
    p.add_argument('--out',default='gpu-run')
    args=p.parse_args()
    out=Path(args.out)
    out.mkdir(exist_ok=True)
    try:
        run(args,out)
    except Exception:
        (out/'failure.txt').write_text(traceback.format_exc())
        raise
