"""Stream combined output and retain diagnostics even when the parent is interrupted."""
import json,os,subprocess,threading,time,signal
from pathlib import Path

def cgroup():
    def read(k):
        try: return (Path('/sys/fs/cgroup')/k).read_text().strip()
        except OSError: return None
    return {k:read(k) for k in ('memory.current','memory.max','memory.events')}

def run_logged(args,out,tag,cwd,timeout=900,env=None):
    out=Path(out)
    log=out/(tag+'.log')
    start=time.monotonic()
    print('+',*map(str,args),flush=True)
    before=cgroup()
    with log.open('w',buffering=1) as f, (out/(tag+'.jsonl')).open('w',buffering=1) as metrics:
        def sample(**extra):
            metrics.write(json.dumps(dict(elapsed=time.monotonic()-start,**extra))+'\n')
        sample(start=before)
        p=subprocess.Popen(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           text=True,errors='replace',start_new_session=True)
        def stream():
            for line in p.stdout:
                msg=f'{time.monotonic()-start:.3f} '+line
                f.write(msg)
                print(msg,end='',flush=True)
        thread=threading.Thread(target=stream)
        thread.start()
        old=signal.getsignal(signal.SIGTERM)
        def terminate(*_):
            raise SystemExit(143)
        signal.signal(signal.SIGTERM,terminate)
        peak=0
        try:
            while p.poll() is None:
                if time.monotonic()-start>timeout:
                    raise subprocess.TimeoutExpired(args,timeout)
                try:
                    rss=int(Path(f'/proc/{p.pid}/status').read_text().split('VmRSS:')[1].split()[0])
                    peak=max(peak,rss)
                except (OSError,IndexError,ValueError):
                    rss=None
                sample(rss_kib=rss,cgroup=cgroup())
                time.sleep(.25)
        finally:
            signal.signal(signal.SIGTERM,old)
            if p.poll() is None:
                try: os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError: pass
                try: p.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid,signal.SIGKILL)
                    p.wait()
            thread.join()
            p.stdout.close()
            sample(exit=p.returncode,peak_sampled_kib=peak,end=cgroup())
    return p.returncode

EXPECTED={'ROVGRID.V13Integrated.'+n for n in
          ('shell_to_dynamic','shell_to_box','integrated_chain')}
ALLOWED={'propext','Classical.choice','Quot.sound'}

def validate(report):
    rows=json.loads(Path(report).read_text())
    if not isinstance(rows,list) or not rows:
        raise ValueError('empty or invalid report')
    seen=set()
    for row in rows:
        if not isinstance(row,list) or len(row)!=2 or not isinstance(row[0],str):
            raise ValueError('invalid row')
        name,r=row
        if name in seen or not isinstance(r,dict) or 'failureMode' not in r or r['failureMode'] is not None:
            raise ValueError('duplicate or failed comparison: '+name)
        seen.add(name)
        for k in ('targetInfo','solutionInfo'):
            item=r.get(k)
            if not isinstance(item,dict) or not isinstance(item.get('axioms'),list) or not set(item['axioms'])<=ALLOWED:
                raise ValueError('absent information or unauthorized axiom: '+name)
            if name in EXPECTED and item.get('constInfo',{}).get('kind')!='theorem':
                raise ValueError('unexpected kind: '+name)
    if not EXPECTED<=seen:
        raise ValueError('missing comparisons: '+str(sorted(EXPECTED-seen)))
    return sorted(seen)

def compare(binary, ref, candidate, out, cwd, env):
    """Run the binary directly so RSS is for SafeVerify, not the lake parent."""
    report=out/'safeverify.json'
    report.unlink(missing_ok=True)
    code=run_logged([binary,'--save',report,ref,candidate],out,'safeverify',cwd,env=env)
    if code:
        raise RuntimeError(f'SafeVerify exited {code}')
    names=validate(report)
    print('Checked declarations:', *names, flush=True)
    return names

def controls(binary,out,cwd,env):
    cases={
        'Good': ('theorem b : True := by trivial',None),
        'Missing': ('','notFound'),
        'Wrong': ('theorem b : 0=0 := by rfl','thmType'),
        'Forbidden': ('axiom forbidden : True\ntheorem b : True := forbidden','axioms'),
    }
    for tag,(body,expected) in cases.items():
        src=out/(tag+'.lean')
        obj=src.with_suffix('.olean')
        src.write_text('namespace Probe\ntheorem a (x : Nat) : x+0=x := by rfl\n'+body+'\nend Probe\n')
        subprocess.run(['lean','-o',obj,src],cwd=cwd,env=env,timeout=90,check=True)
        report=out/(tag+'.json')
        report.unlink(missing_ok=True)
        code=run_logged([binary,'--save',report,out/'Good.olean',obj],out,tag,cwd,env=env)
        if code!=int(expected is not None):
            raise RuntimeError(f'{tag}: unexpected exit {code}')
        rows=json.loads(report.read_text())
        if len(rows)!=2 or {n:r['failureMode'] for n,r in rows}!={'Probe.a':None,'Probe.b':expected}:
            raise RuntimeError(f'{tag}: unexpected comparison')
        print(f'Control {tag} confirmed ({expected})',flush=True)
