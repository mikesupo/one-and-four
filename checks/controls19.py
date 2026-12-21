"""Small positive and negative controls for the matching stage.
Each deliberate error is made in an isolated copy of the pinned local
source. This never writes to freecount.py or loads external code.
"""
from pathlib import Path
from functools import lru_cache
import hashlib,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import freecount as fc

def by_row(hist):
    # Independent recurrence. State is the row, unused columns and remaining
    # per-label capacities. No diagonal preplacement or components.
    n=len(hist)
    @lru_cache(None)
    def paths(i,unused,demand):
        if i==n:return int(not unused and not any(demand))
        value=0
        for c in range(1,n+1):
            bit=1<<(c-1)
            t=i+c
            if unused&bit and demand[t]:
                value+=paths(i+1,unused^bit,demand[:t]+(demand[t]-1,)+demand[t+1:])
        return value
    return paths(0,(1<<n)-1,tuple(hist.count(t) for t in range(2*n)))

def main():
    if not __debug__:raise RuntimeError('enable assertions')
    source=(root/'freecount.py').read_bytes()
    assert hashlib.sha256(source).hexdigest()=='e812a3e5f95a89348629b742c2c2f4df3c816c2a34f1c964fd95dc62316c3779'
    text=source.decode()
    examples=[(8,)+(9,)*k+(10,)*(8-2*k)+(11,)*k+(12,) for k in (1,2,3)]
    expected=[by_row(x) for x in examples]
    assert expected==[56,150,140]
    print('Order 10. Labels 8 and 12 once each, 9 and 11 each k times, 10 repeated 8-2k times.')
    print('Independent row recursion, k = 1, 2, 3',expected)
    fc.residual.cache_clear()
    first=[fc.count(x) for x in examples]
    again=[fc.count(x) for x in reversed(examples)]
    assert first==expected==again[::-1]
    assert fc.residual.cache_info().hits and fc.residual.cache_info().misses
    print('Original counts match in both orders, with cache hits and misses.')
    changes=[
        ('M4 discard equal monomials','out[code]+=1','out[code]=1'),
        ('M5 stop component growth','if not grow:break','if rows:break'),
        ('M6 ignore remaining demand in cache key','return residual(tuple(sorted(mats)),need)',
         'return wrong_cache.setdefault(tuple(sorted(mats)),residual(tuple(sorted(mats)),need))')]
    for name,old,new in changes:
        assert text.count(old)==1
        ns={'__name__':'deliberately_changed_local_counter','wrong_cache':{}}
        exec(compile(text.replace(old,new),'<negative control>','exec'),ns)
        seen=[ns['count'](x) for x in examples]
        assert seen!=expected,(name,seen)
        print(name,seen,'detected')
    print('Matching-stage regression controls PASS')
if __name__=='__main__':main()
