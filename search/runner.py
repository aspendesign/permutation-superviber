"""Offline, deadline-bounded supervisor. Run inside the prepared search directory."""
import argparse, ctypes, datetime, hashlib, json, os, queue, re, shutil, subprocess, sys, threading, time
from pathlib import Path
from collections import Counter
from audit import verify, canonical, patch, positions

root=Path(__file__).resolve().parent
os.chdir(root)
seeds=root/'seeds'
exe=root/('exchange.exe' if os.name=='nt' else 'exchange')
lock=threading.Lock()
stop=threading.Event()
active={}
counts=Counter()
unique=set()
loaded=set()
digits={7:5905,8:46173,9:408689,10:4034853}


def tasks():
    # Distinct cost widths, movable ends, choice of repeats, and pairs of cycles.
    paths={7:['0021','0360','0276']+[p.stem for p in sorted(seeds.glob('7-5905-*.txt'))],
           8:['0078','0080','0277'],9:['0270','0281'],10:['0381']}
    for n in paths:
        for s in paths[n]:
            yield (n,s,3,5,0,0,0,0,0)
    for n,cases in {
        7:[(3,11,0,6,1),(4,7,1,0,0),(3,7,2,0,0),(5,5,0,0,0)],
        8:[(3,11,0,0,0),(4,7,1,0,0),(3,7,2,0,0)],
        9:[(3,9,0,0,0),(4,6,0,0,0)],
        10:[(3,7,0,0,0)]}.items():
        for w,k,m,p,b in cases:
            for s in paths[n]:
                yield (n,s,w,k,m,0,0,p,b)
    # Alternate expensive expansions with broader coverage across seed families.
    for r in range(16):
        flip=r%2
        for n,cases in {
            7:[(3,13+min(4,r//2),1,0,0),(4,9+min(3,r//2),0,7,2),
               (3,9+min(3,r//3),2,0,0),(5,7+min(2,r//2),0,0,0),
               (3,10,1,8,2)],
            8:[(3,12+min(4,r//2),1,0,0),(4,9+min(2,r//3),0,0,0),
               (3,8,0,6,1),(5,7,0,0,0)],
            9:[(3,10+min(2,r//2),0,0,0),(4,7,0,0,0)],
            10:[(3,8+min(2,r//2),0,0,0)]}.items():
            for w,k,m,p,b in cases:
                for s in paths[n]:
                    # Avoid rerunning different random numbers on repeat-free words.
                    choice=0 if r<2 or s in ('0021','0080','0281','0381') else (1 if r<4 else r*1009)
                    yield (n,s,w,k,m,flip,choice,p,b)
    # Consecutive root ranges keep deeper searches restartable.
    for depth in range(18,35):
        for s in paths[7]:
            for lo in range(0,5040,120):
                yield (7,s,3,depth,1,depth%2,0,0,0,lo,lo+120)


def now():
    return datetime.datetime.now().astimezone().isoformat(timespec='seconds')


def log(entry):
    with (run/'events.jsonl').open('a',encoding='utf-8') as f:
        print(json.dumps(dict(time=now(),**entry),separators=(',',':')),file=f)


def ingest(path,task):
    n,s,w,k,m,flip,choice,p,b=task[:9]
    hits=[]
    done=None
    for line in path.read_text().splitlines():
        if line.startswith('H '):
            hits.append(line)
        if line.startswith('DONE '):
            done={name:int(v) for name,v in re.findall(r'(\w+)=(\d+)',line) if name!='clock'}
    selected=[x for x in hits if x.startswith('H -')]
    if n==7:
        # Decode the full result set once for each seed and distinct set of edits.
        key=(s,flip,choice,hashlib.sha256('\n'.join(sorted(hits)).encode()).digest())
        with lock:
            if key not in loaded:
                loaded.add(key)
                selected.extend(x for x in hits if x.startswith('H 0 '))
    if selected:
        word=(seeds/(s+'.txt')).read_bytes().strip()
        if flip:
            word=word[::-1]
        pos=positions(word,n,choice)
        for line in selected:
            new=patch(word,n,pos,line)
            shorter=len(new)<digits[n]
            new=canonical(new,n,n==7)
            h=hashlib.sha256(new).hexdigest()
            with lock:
                if h in unique:
                    continue
                unique.add(h)
            result=verify(new,n)
            out=run/'words'/f'{n}-{len(new)}-{h}.txt'
            out.write_bytes(new)
            with lock:
                counts['verified_words']+=1
                counts['improvements']+=int(shorter)
                counts['outside_98']+=int(n==7 and h not in known)
                log(dict(event='word',source=path.name,edit=line,**result))
    return done


def worker(jobs):
    while not stop.is_set():
        if paused.is_set():
            time.sleep(2)
            continue
        try:
            name,job=jobs.get(timeout=1)
        except queue.Empty:
            continue
        path=run/'logs'/(name+'.log')
        n,s,w,k,m,flip,choice,p,b=job[:9]
        lo,hi=job[9:] or (0,0)
        args=[exe,n,'seeds/'+s+'.txt',w,k,m,flip,choice,p,b,lo,hi,50000]
        start=time.monotonic()
        try:
            with path.open('wb') as f:
                proc=subprocess.Popen(list(map(str,args)),stdin=subprocess.DEVNULL,
                    stdout=f,stderr=subprocess.STDOUT,
                    creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW) if os.name=='nt' else 0)
                with lock:
                    active[name]=proc.pid
                reason=''
                while proc.poll() is None:
                    if stop.wait(0.2) or paused.is_set() or time.time()>=end:
                        reason='interrupted'
                        break
                    if time.monotonic()-start>1800 or f.tell()>64000000:
                        reason='job_limit'
                        break
                if reason and proc.poll() is None:
                    proc.terminate()
                proc.wait()
            done=ingest(path,job)
            event='complete' if done and proc.returncode==0 else (reason or 'failed')
            with lock:
                counts[event]+=1
                if done and event=='complete':
                    counts.update({z:done[z] for z in ('nodes','tours','pairs','shorter','omittedTies')})
                log(dict(event=event,id=name,seconds=round(time.monotonic()-start,2),stats=done))
        except Exception as e:
            with lock:
                log(dict(event='error',id=name,error=repr(e)))
                counts['errors']+=1
        finally:
            with lock:
                active.pop(name,None)
            jobs.task_done()


def power():
    if os.name!='nt':
        return True
    info=ctypes.create_string_buffer(12)
    if not ctypes.windll.kernel32.GetSystemPowerStatus(info):
        return False
    ac=(info.raw[0]==1)
    # Keep idle sleep from interrupting the job while plugged in. Leave display alone.
    ctypes.windll.kernel32.SetThreadExecutionState(0x80000001 if ac else 0x80000000)
    return ac


def status(phase):
    with lock:
        tmp=run/'progress.tmp'
        tmp.write_text(json.dumps(dict(updated=now(),deadline=deadline,phase=phase,
                pid=os.getpid(),active=active,counts=counts),indent=2))
        os.replace(tmp,run/'progress.json')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--until',required=True,help='ISO 8601 time with UTC offset')
    parser.add_argument('--workers',default=6,type=int)
    parser.add_argument('--out',default='run')
    args=parser.parse_args()
    deadline=args.until
    dt=datetime.datetime.fromisoformat(deadline)
    assert dt.tzinfo and 1<=args.workers<=16 and exe.is_file()
    end=dt.timestamp()
    run=Path(args.out)
    for sub in ('words','logs'):
        (run/sub).mkdir(parents=True,exist_ok=True)
    known={l.split('\t')[-1] for l in (seeds/'classes.tsv').read_text().splitlines() if l.startswith('7-5905-')}
    assert len(known)==98
    completed=set()
    if (run/'events.jsonl').exists():
        for l in (run/'events.jsonl').read_text().splitlines():
            a=json.loads(l)
            if a['event']=='complete':
                completed.add(a['id'])
    log(dict(event='launch',workers=args.workers,deadline=deadline,source=hashlib.sha256(Path('exchange.c').read_bytes()).hexdigest()))
    paused=threading.Event()
    jobs=queue.Queue(maxsize=args.workers*3)
    pool=[threading.Thread(target=worker,args=(jobs,),daemon=True) for _ in range(args.workers)]
    for t in pool:
        t.start()
    todo=iter(tasks())
    seen=set()
    exhausted=False
    try:
        while time.time()<end and not (run/'STOP').exists():
            if shutil.disk_usage(run).free<10*2**30:
                break
            if power():
                paused.clear()
            else:
                paused.set()
            while not jobs.full() and not exhausted and not paused.is_set():
                job=next(todo,None)
                if job is None:
                    exhausted=True
                    break
                key='_'.join(map(str,job))
                if key in seen or key in completed:
                    continue
                jobs.put((key,job))
                seen.add(key)
            status('battery_pause' if paused.is_set() else 'running')
            if exhausted and jobs.unfinished_tasks==0:
                break
            time.sleep(min(2,max(0,end-time.time())))
    finally:
        stop.set()
        for t in pool:
            t.join()
        if os.name=='nt':
            ctypes.windll.kernel32.SetThreadExecutionState(0x80000000)
        status('stopped')
        log(dict(event='stop',counts=dict(counts)))

