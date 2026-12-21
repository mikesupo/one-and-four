"""Independent audit of Li, Liu and Yao, arXiv:2608.01442, section 5.
The enumeration takes the printed histogram. We also verify the published
matrix, in integer quarter units, against that histogram. We use
reversed columns. All additional statements below are our own checks.
Run with Python 3.12, standard library, assertions enabled."""
from fractions import Fraction
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import json
assert __debug__
full=(0,0,0,1,1,0,0,0,5,0,0,0,1,0,0,0,0,0,3,1,0,0,0)
n=sum(full)
assert n==12 and len(full)==2*n-1
# Li, Liu and Yao v2, page 16. Entries are multiplied by four.
quarter=[[0,0,0,2,0,0,0,2,0,0,0,0],
         [1,0,0,0,1,0,0,0,0,2,0,0],
         [0,0,0,0,0,2,0,0,0,0,2,0],
         [0,0,0,0,0,0,4,0,0,0,0,0],
         [0,0,0,0,0,0,0,2,0,0,0,2],
         [0,0,0,0,0,0,0,0,4,0,0,0],
         [0,0,0,0,0,2,0,0,0,2,0,0],
         [3,0,0,0,0,0,0,0,0,0,1,0],
         [0,2,0,0,0,0,0,0,0,0,0,2],
         [0,2,2,0,0,0,0,0,0,0,0,0],
         [0,0,2,2,0,0,0,0,0,0,0,0],
         [0,0,0,0,3,0,0,0,0,0,1,0]]
assert all(sum(row)==4 for row in quarter) and all(sum(col)==4 for col in zip(*quarter))
assert tuple(sum(quarter[i][j] for i in range(n) for j in range(n) if i-j==d) for d in range(1-n,n))==tuple(4*v for v in full)
print('Original matrix agrees with both margins and all 23 printed counts')
ls=tuple(i for i,x in enumerate(full,1) if x)
z=tuple(x for x in full if x)
assert ls==(4,5,9,13,19,20) and z==(1,1,5,1,3,1)
s=tuple(i for i,x in enumerate(full,1) for _ in range(x))
slack=[sum(s[:k])-k*k for k in range(1,n+1)]
assert min(slack[:-1])>0 and slack[-1]==0
print('ORDER, LABELS, TARGET',n,ls,z)
print('PREFIX SLACK',slack)
p=defaultdict(list)
def dfs(i,free,cols):
    # 1-based rows and columns
    if i==n+1:
        h=Counter(r+j-1 for r,j in enumerate(cols,1))
        p[tuple(h[l]-c for l,c in zip(ls,z))].append(cols)
        return
    for j in sorted(free):
        if i+j-1 in ls:dfs(i+1,free-{j},cols+(j,))
dfs(1,set(range(1,n+1)),())
# Second computation. Process the original, unreflected square one column
# at a time. Accumulate the histogram polynomial for occupied row masks.
D=Counter({(0,(0,)*len(ls)):1})
for j in range(n):
    T=Counter()
    for (mask,h),mult in D.items():
        for k,loc in enumerate(ls):
            i=loc-n+j
            if 0<=i<n and not mask>>i & 1:
                T[mask|1<<i,h[:k]+(h[k]+1,)+h[k+1:]]+=mult
    D=T
assert {(mask,tuple(x-y for x,y in zip(h,z))):v for (mask,h),v in D.items()}=={
    (2**n-1,u):len(bs) for u,bs in p.items()}
assert len(p)==40 and sum(map(len,p.values()))==143 and (0,)*6 not in p
print('DFS AND INDEPENDENT MASK DP AGREE',len(p),'profiles',sum(map(len,p.values())),'boards, zero target boards')
def opp(u):return tuple(-x for x in u)
def dist(u):return sum(map(abs,u))//2
v=(-1,1,0,0,1,-1)
w=(-1,-1,3,0,-2,1)
third=(0,1,-2,1,0,0)
assert set(u for u in p if opp(u) in p)=={v,opp(v),w,opp(w)}
assert min(map(dist,p))==2 and {u for u in p if dist(u)==2}=={v,opp(v),third}
# Every participant uses only allowed labels. The first test is nonnegative
# on all 40. On its zero set the second is nonpositive. Zero mean forces
# both equalities, even with real weights. Each surviving board participates
# by pairing it with any board from the opposite profile.
def c(u):return 3*(u[0]+u[1])+2*(u[2]+u[3])
assert all(c(u)>=0 for u in p) and c(third)==1 and len(p[third])==2
H={u for u in p if c(u)==0}
assert len(H)==5 and max(u[3] for u in H)==0
U={u for u in H if u[3]==0}
assert U=={v,opp(v),w,opp(w)}
print('EQUALITY TESTS',len(p),'->',len(H),'->',len(U),'participating profiles')
print('EXCLUDED THIRD DISTANCE-TWO PROFILE',third,'boards',len(p[third]),'cost',c(third))
print('SINGLE PROFILE EXCLUDED ON SECOND PASS',next(iter(H-U)))
for u in (v,opp(v),w,opp(w)):
    print('DISPLACEMENT',u,'distance',dist(u),'boards',len(p[u]))
    for x in p[u]:print(' ',x)
    assert len(p[u])==(2 if u[0]<0 else 1)
    for x in p[u]:
        for y in p[opp(u)]:
            assert sorted(x)==sorted(y)==list(range(1,n+1))
            assert Counter(i+j for a in (x,y) for i,j in enumerate(a))==Counter({l:2*k for l,k in zip(ls,z)})
def rank(rows):
    basis={}
    for row in rows:
        x=list(map(Fraction,row))
        for i in sorted(basis):
            if x[i]:
                a=x[i]
                x=[e-a*f for e,f in zip(x,basis[i])]
        if any(x):
            i=next(i for i,y in enumerate(x) if y)
            basis[i]=[y/x[i] for y in x]
    return len(basis)
boards=[x for u in U for x in p[u]]
edges=sorted({(i,j) for x in boards for i,j in enumerate(x,1)})
A=[[int(i==r) for i,j in edges] for r in range(1,n+1)]
A+=[[int(j==r) for i,j in edges] for r in range(1,n+1)]
A+=[[int(i+j-1==l) for i,j in edges] for l in ls]
# The equal average of the four midpoint representations is strictly
# positive on these edges. Conversely every feasible doubly stochastic
# matrix decomposes into participating permutations. Hence full support.
print('PARTICIPANTS',len(boards),'face dimension',rank(U),'directed cells',len(edges),
      'joint rank',rank(A),'fiber dimension',len(edges)-rank(A))
assert len(boards)==6 and rank(U)==2 and rank(A)-rank(A[:2*n])==2
profileData=[dict(displacement=u,distance=dist(u),price=c(u),second=u[3],participant=(u in U),boards=p[u]) for u in sorted(p)]
print('PASS')
if __name__=='__main__' and '--write' in __import__('sys').argv:
    Path('comparison12.json').write_text(json.dumps(dict(target=full,labels=ls,profiles=profileData),indent=1)+'\n',encoding='utf8')
