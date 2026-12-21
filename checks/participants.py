"""Exact counts in the support, including both nearest profiles."""
from collections import Counter
from itertools import combinations,product
from math import factorial
from pathlib import Path
import sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R))
from direct import make
def corners(s):
    port={1:'X',5:'X',4:'Y'}
    if s:port[0]='Y'
    valid=Counter()
    for k in (0,1,2):
        for P,Q in product(combinations(sorted(port),k),repeat=2):
            rp=''.join(sorted(port[i] for i in P));cp=''.join(sorted(port[i] for i in Q))
            if len(set(rp))!=k or len(set(cp))!=k:continue
            rows=[s+i for i in P]
            cols=sorted(6-i for i in Q)
            if all(c<=r and (i==k-1 or r<cols[i+1]) for i,(r,c) in enumerate(zip(rows,cols))):
                valid[rp,cp]+=1
    v=[1,3,3][s];u=[1,1,3][s];w=[2,6,4][s]
    assert valid=={('',''):1,('X','X'):3,('X','Y'):v,('Y','X'):v,('Y','Y'):u,('XY','XY'):w}
    return v,u,w
def formula(m,a,b):
    v,u,w=corners(a);y,x,t=corners(b)
    return (9+2*v*y+u*x+w+t)*factorial(m-3)**4
def ray(p):
    return tuple(sorted(i+j for i,j in enumerate(p)))
def boards(m,a,b):
    z,(p,q)=make(m,a,b);n=len(z);valid=set(z)
    def potential(i):
        x=i-a
        return 0 if x<6 or x>4*m-5 else -2 if x%4 in (2,3) else -1
    def cost(l):
        if l<=5+a or l>=2*n-5-b:return 0
        return -2 if l in (10+2*a,2*n-10-2*b) else -3
    rows=[(i,tuple(j for j in range(1,n+1) if i+j-1 in valid and potential(i)+potential(j)==cost(i+j-1))) for i in range(1,n+1)]
    rows.sort(key=lambda r:len(r[1]))
    work=[0]*n
    def rec(k,used):
        if k==n:
            yield tuple(work)
        else:
            i,options=rows[k]
            for j in options:
                if not (used>>j)&1:
                    work[i-1]=j
                    yield from rec(k+1,used|(1<<j))
    freq=Counter();rayq=ray(q)
    for U in rec(0,0):
        h=ray(U);freq[h]+=1
        if h==rayq:assert list(U)==q
    return freq
def affine(hist):
    labels=sorted(set().union(*map(set,hist)))
    x0=Counter(next(iter(hist)))
    piv={}
    from fractions import Fraction as F
    for h in hist:
        c=Counter(h);v=[c[t]-x0[t] for t in labels]
        for i in range(len(v)):
            if v[i]:
                if i in piv:v=[x-v[i]*y for x,y in zip(v,piv[i])]
                else:
                    piv[i]=[F(x,v[i]) for x in v];break
    return len(piv)
def main():
    print('m a b n boards distinct_profiles dimension P_count Q_count')
    for m,a,b in product(range(4,7),range(3),range(3)):
        z,(p,q)=make(m,a,b)
        freq=boards(m,a,b)
        n,count,distinct,dim=len(z),sum(freq.values()),len(freq),affine(freq)
        assert count==formula(m,a,b)
        assert dim==2*m-5
        nearest={h for h in freq if sum((Counter(h)-Counter(z)).values())==2}
        assert nearest=={ray(p),ray(q)} and freq[ray(q)]==1
        assert freq[ray(p)]==[4,12,56][m-4]
        print(m,a,b,n,count,distinct,dim,freq[ray(p)],freq[ray(q)])
    z,_=make(4,0,0)
    for p,extra,deficit,cm in [
        ([4,10,3,2,1,5,8,11,6,9,12,16,15,14,13,7],[11,27],[10,28],8),
        ([4,9,3,2,6,5,8,11,10,13,12,16,15,1,14,7],[10,22],[5,27],6)]:
        h=ray(p)
        assert sorted(p)==list(range(1,17)) and Counter(h)-Counter(z)==Counter(extra) and Counter(z)-Counter(h)==Counter(deficit)
        assert sum(i<=5 or i>=27 for i in h)==cm
    print('Both qualifications at order 16 and all 27 participant enumerations PASS')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
