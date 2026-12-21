"""Count permutation boards directly from a histogram. No support mask,
LP, corner tables, coefficient formula or preassigned cells are used.
Run with unoptimized Python 3.12. All arithmetic is integral.
"""
from collections import Counter
from itertools import combinations,permutations
from functools import lru_cache
import sys

@lru_cache(256)
def residual(matrices, need):
    # Each digit fits a component's whole local demand and the sum of
    # two vectors respecting demand. The top bit is a borrow guard.
    bits=2+max(need).bit_length()
    target=sum(c << (bits*i) for i,c in enumerate(need))
    guard=sum(1 << (bits*(i+1)-1) for i in range(len(need)))
    def fits(code):
        return ((guard+target-code)&guard)==guard
    def polynomial(mat):
        out=Counter()
        rows=sorted([[(1<<j,1<<(bits*l)) for j,l in enumerate(row) if l>=0]
                     for row in mat],key=len)
        def rec(i,used,code):
            if i==len(rows):
                out[code]+=1
                return
            for j,unit in rows[i]:
                if not (j&used) and fits(code+unit):
                    rec(i+1,used|j,code+unit)
        rec(0,0,0)
        return out
    def product(a,b):
        out=Counter()
        for i,ni in a.items():
            for j,nj in b.items():
                k=i+j
                if fits(k):out[k]+=ni*nj
        return out
    polys=[polynomial(m) for m in matrices]
    if any(not p for p in polys):return 0
    while len(polys)>2:
        polys.sort(key=len)
        polys=polys[2:]+[product(polys[0],polys[1])]
    if len(polys)==1:return polys[0][target]
    p,q=polys
    return sum(w*q[target-t] for t,w in p.items())

def count(labels):
    n=len(labels)
    if n==0:return 1
    demand=Counter(labels)
    if sum(labels)!=n*n or min(labels)<1 or max(labels)>=2*n:return 0
    # Place whole labels with short antidiagonals first. Also take the
    # two extreme remaining labels before splitting into components.
    order=sorted(t for t in demand if min(t,2*n-t)<=7)
    mid=sorted(set(demand)-set(order))
    if mid:order.extend(sorted({mid[0],mid[-1]}))
    left=sorted(set(mid)-set(order))
    index={t:k for k,t in enumerate(left)}
    need=tuple(demand[t] for t in left)
    def finish(R,C):
        if not R:return 1
        # Connected components in the remaining bipartite graph.
        adj={i:{j for j in C if i+j-1 in index} for i in R}
        if any(not s for s in adj.values()):return 0
        todo=set(R)
        mats=[]
        while todo:
            rows={todo.pop()}
            cols=adj[next(iter(rows))].copy()
            while True:
                grow={i for i in todo if cols&adj[i]}
                if not grow:break
                todo-=grow
                rows.update(grow)
                for i in grow:cols.update(adj[i])
            if len(rows)!=len(cols):return 0
            mat=tuple(tuple(index.get(i+j-1,-1) for j in sorted(cols)) for i in sorted(rows))
            mats.append(mat)
        return residual(tuple(sorted(mats)),need)
    def assign(k,R,C):
        if k==len(order):return finish(R,C)
        t=order[k]
        free=[i for i in sorted(R) if t+1-i in C]
        return sum(assign(k+1,R.difference(rows),C.difference(t+1-i for i in rows))
                   for rows in combinations(free,demand[t]))
    allpos=set(range(1,n+1))
    return assign(0,allpos,allpos)

def test():
    # All attained histograms through order 7, plus moment-preserving
    # perturbations, checked against a full permutation census.
    total=zero=0
    for n in range(1,8):
        D=Counter(tuple(sorted(i+j for i,j in enumerate(p))) for p in permutations(range(1,n+1)))
        cases=set(D)
        for x in D:
            if x[0]>1 and x[-1]<2*n-1:
                cases.add((x[0]-1,)+x[1:-1]+(x[-1]+1,))
        for t in cases:
            assert count(t)==D[t],t
            total+=1
            zero+=int(D[t]==0)
    print('Brute census through n=7 PASS',total,'histograms including',zero,'absent',flush=True)

def family(m,a,b,sign):
    # Input generator only. Does not call any witness construction.
    n=4*m+a+b
    def end(s):return [4+s]*(s+1-sign)+[5+s]*(3+sign)
    return end(a)+[2*a+4*t+2 for t in range(2,2*m-2)]*2+[2*n-i for i in end(b)]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    if len(sys.argv)==1:test()
    print('m a b n minus target plus',flush=True)
    for m in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(4,11)):
        for a in range(3):
            for b in range(3):
                triple=[count(family(m,a,b,s)) for s in (-1,0,1)]
                print(m,a,b,4*m+a+b,*triple,flush=True)
