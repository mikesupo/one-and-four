"""Independent Lean build. LEAN_EXE and MATHLIB_PATH refer to a local Lean 4.19.0
installation and prebuilt Mathlib roots (system path separator). No downloads.
An empty build directory is created outside the source tree."""
import os, pathlib, re, tempfile, sys, subprocess, shutil, time, concurrent.futures as cf, graphlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from replay import std, math
from pathlib import Path
src=Path(__file__).resolve().parent
lean=os.getenv('LEAN_EXE','lean')
dirs=[Path(s).resolve() for s in os.environ['MATHLIB_PATH'].split(os.pathsep) if s]
outdir=Path(tempfile.mkdtemp(prefix='of-check-'))
if not __debug__:raise ValueError('Enable assertions')
version=subprocess.check_output([lean,'--version'],encoding='utf8').strip()
assert '4.19.0' in version and '6caaee842e94' in version
print(version,flush=True)
modules=std+math
assert len(set(modules))==55
imports={}
for name in modules:
    f=src/(name+'.lean')
    shutil.copyfile(f,outdir/f.name)
    imports[name]=re.findall(r'^import +(\S+)',f.read_text(encoding='utf8'),re.M)
    assert all(d in modules or d in ('Lean','Std','Init') or d.startswith(('Mathlib.','Std.','Lean.','Init.')) for d in imports[name]),imports[name]
start=time.monotonic()
def ready(n):
    return all(any((p/Path(k.replace('.','/')+'.olean')).exists() for p in dirs) for k in imports[n] if k.startswith('Mathlib.'))
def build(n):
    path=os.pathsep.join([str(outdir)]+([str(p) for p in dirs] if n in math else []))
    args=[] if n=='NNRealCandidate' else ['-o',n+'.olean']
    result=subprocess.run([lean,'-j2',*args,n+'.lean'],cwd=outdir,env=dict(os.environ,LEAN_PATH=path),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    if result.returncode:
        print('Compiler failure',n,result.stdout[:1800],flush=True)
        result.check_returncode()
    lines=result.stdout.splitlines()
    for line in lines:
        assert re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[propext(?:,(?: Classical.choice,)? Quot.sound)?\])",line),(n,line)
    return lines
ts=graphlib.TopologicalSorter({k:set(v)&set(modules) for k,v in imports.items()})
ts.prepare()
answers={};running={};queue=[]
with cf.ThreadPoolExecutor(4) as pool:
    while ts.is_active():
        queue.extend(ts.get_ready())
        for n in list(queue):
            if ready(n):
                running[pool.submit(build,n)]=n
                queue.remove(n)
        if not running:
            if '--await-deps' in sys.argv and time.monotonic()-start<2400:
                time.sleep(3);continue
            raise RuntimeError('Missing external dependencies for '+str(queue))
        done,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
        for f in done:
            n=running.pop(f)
            answers[n]=f.result()
            ts.done(n)
            print('Built',n,len(answers[n]),flush=True)
for batch,expect in [(std,'std_expected.txt'),(math[1:],'mathlib_expected.txt')]:
    reports=[l for name in batch for l in answers[name]]
    assert reports==(src/expect).read_text(encoding='utf8').splitlines()
    for line in reports:print(line)
    print('PASS',len(batch),'sources and',len(reports),'reports match',expect)
cand=answers[math[0]]
assert [k.split("'")[1] for k in cand]==['OFConcrete.nearestReal','OFConcrete.halfReal']
for l in cand:print(l)
print('PASS 55 sources. Separate candidate reports verified.')
shutil.rmtree(outdir)
