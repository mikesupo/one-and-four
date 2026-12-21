"""Compare the regenerated outputs with the claims in the manuscript."""
from pathlib import Path
import sys, subprocess
from itertools import product
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError('Enable assertions')
cases=['comparison12','direct','participants','controls19','coefficient','freecount','census19']
for name in cases:
    print('Running',name,flush=True)
    output=subprocess.check_output([sys.executable,'-I','-B','-X','utf8',name+'.py'],cwd=root,encoding='utf8')
    print(output,end='',flush=True)
    if name=='coefficient':
        numbers={int(l.split()[0]):int(l.split()[-1]) for l in output.splitlines()[1:]}
        assert numbers==dict(enumerate([4,12,56,264,1180,5364,24368],4))
    if name=='freecount':
        lines=output.splitlines()
        assert '1577 histograms including 143 absent' in lines[0]
        assert [list(map(int,l.split())) for l in lines[2:]]==[[m,a,b,4*m+a+b,1,0,numbers[m]] for m,a,b in product(range(4,11),range(3),range(3))]
    if name=='census19':
        assert '149190 mismatches 0 PASS' in output and 'residual 52373' in output
print('PASS. All 63 rows match the coefficient calculation. All other tests passed.')
