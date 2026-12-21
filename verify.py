"""Check the delivered archive. Python 3.12 recommended. Optional --counts repeats the finite checks.
Use proof/independent.py for the Lean build. See README.md."""
from pathlib import Path
from hashlib import sha256
import subprocess,sys,re
if not __debug__:raise ValueError('Use Python with assertions enabled')
root=Path(__file__).resolve().parent
def contents(path):return (root/path).read_text(encoding='utf8')
def lines(path):return contents(path).splitlines()
def digest(file):return sha256(file.read_bytes()).hexdigest()
items={}
for row in lines('SHA256SUMS.txt'):
    h,f=row.split('  ',1)
    x=(root/f).resolve()
    assert x.is_relative_to(root) and f not in items and x.is_file() and digest(x)==h,f
    items[f]=h
print('PASS',len(items),'checksums')
assert sum(name.endswith('.lean') for name in items)==55
full=lines('evidence/lean-full.log')
std=lines('evidence/lean-std.log')
left=lines('proof/std_expected.txt')
right=lines('proof/mathlib_expected.txt')
assert len(left)==126 and len(right)==151
assert [l for l in std if l.startswith("'")]==left
assert sum(l.startswith('Rejected ') for l in std)==2
assert {l.split()[1] for l in full if l.startswith('Built ')}=={Path(i).stem for i in items if i.endswith('.lean')}
rep=[l for l in full if l.startswith("'")]
assert len(rep)==279 and rep[:-2]==left+right
assert [l.split("'")[1] for l in rep[-2:]]==['OFConcrete.nearestReal','OFConcrete.halfReal']
assert all(re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[propext(?:,(?: Classical.choice,)? Quot.sound)?\])",l) for l in rep)
assert full[-1].startswith('PASS 55 sources')
print('PASS stored Lean reports, 126 standard + 151 Mathlib + 2 separate')
assert 'PASS 1774 modules available' in lines('evidence/dependencies.log')
assert sum(' / 213 ' in line for line in lines('evidence/dependencies.log'))==213
if '--counts' in sys.argv:
    for fn,out in [('order19','order19'),('labels19','labels19'),('paper','paper'),('run','counts')]:
        log=subprocess.check_output([sys.executable,'-I','-B','-X','utf8',str(root/'checks'/(fn+'.py'))],encoding='utf8',cwd=root)
        expected=lines('evidence/'+out+'.log')
        assert log.splitlines()==expected,fn
        print('PASS recalculated',fn,flush=True)
print('Integrity checks passed. Run the Lean compiler separately to replay the proofs.')
