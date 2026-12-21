"""Reproduce Return 18's order-ten comparison using the original freecount.py.
Python 3.12, standard library. No figure, support masks or coefficients used.
"""
from collections import Counter
from contextlib import redirect_stdout
from pathlib import Path
from itertools import permutations
from math import factorial
import io,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import freecount as fc

def run():
    if not __debug__:raise RuntimeError("use Python with assertions enabled")
    fc.residual.cache_clear()
    out=io.StringIO()
    with redirect_stdout(out):fc.test()
    info=fc.residual.cache_info()
    assert info.hits==info.misses==0
    print(out.getvalue().strip(),flush=True)
    print('Small brute suite, residual lookups 0. Subset stage only.',flush=True)
    D=Counter()
    for p in permutations(range(1,11)):
        # Column p[r] is one-based and r is zero-based.
        D[tuple(sorted(r+c for r,c in enumerate(p)))]+=1
    assert D.total()==factorial(10) and len(D)==135036
    cases=set(D)
    for h in D:
        if h[0]>1 and h[-1]<19:
            cases.add((h[0]-1,*h[1:-1],h[-1]+1))
    assert len(cases)==149190
    print('Order 10, permutations',D.total(),'attained',len(D),'additional absent',len(cases)-len(D),flush=True)
    fc.residual.cache_clear()
    reached=0
    for j,h in enumerate(sorted(cases),1):
        before=fc.residual.cache_info()
        actual=fc.count(h)
        after=fc.residual.cache_info()
        reached+=int(after.hits+after.misses>before.hits+before.misses)
        if actual!=D[h]:raise AssertionError((h,actual,D[h]))
        if not j%30000:print('Compared',j,flush=True)
    assert reached>0 and after.misses>0 and after.hits>0
    print('Histograms reaching residual',reached,'cache hits',after.hits,'cache misses',after.misses)
    print('Order 10 compared',len(cases),'mismatches 0 PASS')
if __name__=='__main__':run()
