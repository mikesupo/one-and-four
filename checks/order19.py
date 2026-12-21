"""Check Section 7 using only the support equations, the roster and the reported witnesses."""
from pathlib import Path
from collections import Counter, defaultdict
from itertools import product
import sys,re
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from participants import boards,ray
from direct import make
def vec(values):return tuple(map(int,values.split(',')))
if not __debug__:raise RuntimeError("enable assertions")
roster=(root.parent/'proof'/'Roster19.lean').read_text(encoding='utf8')
r=vec(re.search(r'def rows : List Nat := \[([0-9,]+)\]',roster)[1])
cols=[vec(x) for x in re.findall(r'rows\.zip \[([0-9,]+)\]',roster.split('def roster :')[1].split('theorem exhaustive')[0])]
assert sorted(r)==list(range(1,20)) and all(sorted(c)==sorted(r) for c in cols)
perms=[tuple(j for i,j in sorted(zip(r,c))) for c in cols]
assert len(perms)==len(set(perms))==40
z,(P,Q)=make(4,1,2)
V=sorted(set(z))
def hist(lst):
    assert set(lst)<=set(V)
    return tuple(lst.count(t) for t in V)
target=hist(z)
X=[hist(ray(p)) for p in perms]
assert Counter(ray(x) for x in perms)==boards(4,1,2)
assert perms[3]==tuple(Q)
def score(h):return 38-6*h[0]-5*h[1]-4*h[3]
g=list(map(score,X))
assert min(g)==0 and sum(g)==164 and score(target)==3
groups=defaultdict(list)
for i,x in enumerate(X,1):groups[x].append(i)
assert len(groups)==13
def check(w):
    assert len(w)==40
    assert all(sum(a*b for a,b in zip(w,col))==sum(w)*z for z,col in zip(target,zip(*X)))
    return tuple(sum(w[j-1] for j in groups[h]) for h in sorted(groups))
W=[]
for i,j in product([6,33],[12,13,21,22]):
    v=[3]*40
    v[25]+=26;v[i-1]+=12;v[j-1]+=6
    assert sum(v)==164
    W.append(v)
assert len(set(map(check,W)))==1
assert [i for i,c in enumerate(zip(*W),1) if min(c)!=max(c)]==[6,12,13,21,22,33]
F=[1]*40
for k,b in [(2,1),(6,4),(22,2),(26,8)]:F[k-1]+=b
assert sum(F)==55
check(F)
R,S=[list(map(int,s.split())) for s in ['6 4 3 2 1 7 10 5 8 11 14 9 12 19 18 17 16 15 13','12 5 4 3 2 1 6 17 8 7 10 9 19 11 18 16 15 14 13']]
assert all(tuple(x) in perms and x!=Q for x in [R,S])
assert Counter(ray(R)+ray(S))==Counter(z*2)
assert all(sum((Counter(ray(t))-Counter(z)).values())==4 for t in (R,S))
print('Labels',V)
print('Roster totals',tuple(map(sum,zip(*X))))
print('IDs, histogram, score, units at optimum, units in length 55 witness')
for x in sorted(groups,key=lambda x:(score(x),groups[x])):
    print(','.join(map(str,groups[x])),*x,score(x),sum(W[0][j-1] for j in groups[x]),sum(F[j-1] for j in groups[x]))
print('PASS 40 permutations, 13 histograms, eight endpoint choices, 55- and 164-slot witnesses.')
