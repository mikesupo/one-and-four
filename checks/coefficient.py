"""Exact plus counts by pairing the two halves. Python 3.12 standard library."""
from itertools import permutations,product
from collections import Counter
from math import factorial

def half(d,k):
    # Row r=0..d-1 and column j=0..d, with one column k omitted.
    counts=Counter()
    for columns in permutations([i for i in range(d+1) if i!=k]):
        v=[0]*(2*d)
        for i,j in enumerate(columns):v[i+j]+=1
        if max(v)<=2:counts[tuple(v)]+=1
    return counts

def count(d):
    X=half(d,0);Y=half(d,1)
    H=Counter()
    for (x,u),(y,v) in product(X.items(),Y.items()):
        key=tuple(a+b for a,b in zip(x,y))
        if max(key)<=2:H[key]+=u*v
    return 4*sum(freq*H[tuple(2-c for c in reversed(h))] for h,freq in H.items())
if __name__=='__main__':
    assert __debug__
    print('m d plus_boards')
    for d in range(1,8):
        v=count(d)
        assert v==[4,12,56,264,1180,5364,24368][d-1]
        assert v%4==0 and v<=4*factorial(d)**4
        print(d+3,d,v)
