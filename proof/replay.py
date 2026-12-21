"""Self-contained replay of local Lean sources, with optional external Mathlib.
Python 3.10+. No downloads. Standard library modules are built in an empty path.
Use LEAN_EXE for the compiler. See README.md in the parent directory.
"""
from pathlib import Path
import argparse, os, re, shutil, subprocess, tempfile
root=Path(__file__).resolve().parent
lean=os.environ.get('LEAN_EXE','lean')
std='Corners Eighths AllOrders Midpoints Nearest Family Cuts Unique Shape Anchor One Mixtures Switch Half Example Boundary19 Weights Scaled LocalSupport LocalCounts Expansion Tight Squares CornersRank SupportChecks SeedSupport SeedMatrix SeedGraph Roster19 Balance19 AllCells Floor19 HCount HDim Together Slots19 ProjectFace Profile19'.split()
math='NNRealCandidate ClaudeNNReal ExtraReports ClaudeBridge ClaudeReal22 Check23_corrected ClaudeRank23 ClaudeDirected23 ClaudeFloor24 ClaudePositive24 ClaudeBirkhoff24 ClaudeKernel25 ClaudeFiber25 ClaudeFace25 ClaudeJoint25 ClaudeOptimal26 Check26'.split()
def require(cond,msg):
    if not cond:raise RuntimeError(msg)
def run():
    p=argparse.ArgumentParser()
    p.add_argument('--mathlib', action='store_true',help='Also compile the real branch. Requires prebuilt Mathlib and MATHLIB_PATH.')
    args=p.parse_args()
    extra=os.environ.get('MATHLIB_PATH','')
    if args.mathlib:
        paths=[Path(d).resolve() for d in extra.split(os.pathsep) if d]
        require(any((d/'Mathlib/Data/NNReal/Basic.olean').is_file() for d in paths),'Provide the paths to precompiled Mathlib and dependency roots in MATHLIB_PATH')
    with tempfile.TemporaryDirectory() as folder:
        t=Path(folder)
        def compile_file(*cmd,real=False,control=False):
            path=os.pathsep.join(map(str,[t]+(paths if real else [])))
            f=subprocess.run([lean,*cmd],cwd=t,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=dict(os.environ,LEAN_PATH=path))
            if control:
                require(f.returncode!=0 and 'error:' in f.stdout and
                  not re.search(r'unknown module|object file|maximum recursion depth|timeout|heartbeats|stack overflow|out of memory',f.stdout,re.I),f.stdout)
                return next(k[:130] for k in f.stdout.splitlines() if 'error:' in k)
            if f.returncode:print(f.stdout)
            f.check_returncode()
            return f.stdout.splitlines()
        ver=compile_file('--version')[0]
        require('4.19.0' in ver and '6caaee842e94' in ver,ver)
        print(ver,flush=True)
        def build(seq,expected,real=False):
            seen=[]
            for name in seq:
                src=root/(name+'.lean')
                shutil.copyfile(src,t/src.name)
                separate=(name=='NNRealCandidate')
                args=[] if separate else ['-o',name+'.olean']
                lines=compile_file(*args,src.name,real=real)
                for line in lines:
                    require(re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[propext(?:,(?: Classical.choice,)? Quot.sound)?\])",line),line)
                if separate:
                    require([x.split("'")[1] for x in lines]==['OFConcrete.nearestReal','OFConcrete.halfReal'],'Candidate reports')
                    print('PASS separate candidate, two reports')
                else:
                    seen.extend(lines)
                    for l in lines: print(l,flush=True)
                print('Built',name,len(lines),flush=True)
            require(seen==(root/expected).read_text(encoding='utf8').splitlines(),expected+' mismatch')
            print('PASS',len(seq),'sources,',len(seen),'matched reports in',expected,flush=True)
        build(std,'std_expected.txt')
        for old,new in [('length = 26 := by','length = 27 := by'),('b=6*r+2*s ∧ c=26*r+8*s+y+q := by','b=6*r+2*s ∧ c=26*r+8*s+y := by')]:
            src=(t/'Profile19.lean').read_text(encoding='utf8')
            require(src.count(old)==1,old)
            (t/'Changed.lean').write_text(src.replace(old,new),encoding='utf8')
            print('Rejected',new,compile_file('Changed.lean',control=True),flush=True)
        if args.mathlib:build(math,'mathlib_expected.txt',True)
        else: print('Std PASS including two negative controls. Mathlib omitted.')
if __name__=='__main__':run()
