"""Independent finite check of Section 7.1, ignoring roster and construction.
Use each zero target entry to forbid its label. Visit every remaining
permutation, retaining multiplicities. Exact integer arithmetic only.
"""
from pathlib import Path
from collections import Counter
import re
if not __debug__:raise ValueError('Enable assertions')
M=(Path(__file__).resolve().parents[1]/'paper'/'manuscript.txt').read_text(encoding='utf8')
L=(5,6,12,16,20,24,31,32)
Z=(2,3,2,2,2,2,3,3)
data=M.split('|Class|Boards|')[1].splitlines()[1:14]
table={}
for row in data:
    name,total,*other=row[1:].split('|')
    h=tuple(map(int,other[:8]))
    assert h not in table and len(h)==8
    table[h]=(name,int(total),int(other[8]),int(other[9]))
assert len(table)==13
price=(0,0,-2,-3,-3,-2,0,0)
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def scan(n,labels,prices,a,b):
    U=range(1,n+1)
    rows={i:[(j,labels.index(i+j-1)) for j in U if i+j-1 in labels] for i in U}
    order=sorted(U,key=lambda i:len(rows[i]))
    choices=Counter()
    hist=[0]*len(labels)
    def visit(k,used,lt,rt):
        if k==n:
            choices[tuple(hist),lt,rt]+=1
            return
        i=order[k]
        for j,index in rows[i]:
            bit=1<<(j-1)
            if used & bit:continue
            hist[index]+=1
            visit(k+1,used|bit,lt+(i<=a+5<j),rt+(j<=n-5-b<i))
            hist[index]-=1
    visit(0,0,0,0)
    best=max(dot(h,prices) for h,l,r in choices)
    tight=Counter({(h,l,r):c for (h,l,r),c in choices.items() if dot(h,prices)==best})
    print('Order',n,'all label-compatible boards',sum(choices.values()),'different profiles',len({h for h,l,r in choices}))
    print('Maximum price',best,'attained on',sum(tight.values()),'boards')
    return best,tight
best,B=scan(19,L,price,1,2)
assert best==dot(Z,price)==-20
group,corner,extra=Counter(),Counter(),Counter()
for (h,l,r),c in B.items():
    assert l+r==2 and h in table
    group[h]+=c
    corner[l,r]+=c
    extra[l,r,table[h][0]]+=c
assert len(group)==13 and sum(group.values())==40
assert corner=={(2,0):6,(0,2):4,(1,1):30}
assert {key for (l,r,key) in extra if l!=r}==set('BJK')
for key in sorted(corner):
    print('Corner counts',key,corner[key],sorted((name,c) for (l,r,name),c in extra.items() if (l,r)==key))
S=tuple(sum(c*h[t] for h,c in group.items()) for t in range(8))
assert S==(62,136,84,76,84,76,158,84)
assert all(table[h][1]==c and table[h][2]==38-6*h[0]-5*h[1]-4*h[3]>=0 for h,c in group.items())
assert sum(c*table[h][2] for h,c in group.items())==164
assert sum(table[h][3] for h in group)==164
assert [sum(h[i]*table[h][3] for h in group) for i in range(8)]==[164*z for z in Z]
assert all(table[h][3]>=3*c for h,c in group.items())
# Splitting each class total equally among its boards witnesses positive
# participation of every maximizer. All other boards have lower price.
for N,addition,sub,expected in [(164,dict(A=12,B=6,C=26),3,(142,84,76,100,76,100,18,240)),(55,dict(A=4,B=2,C=8,U=1),1,(48,29,26,34,26,34,7,81))]:
    delta=tuple(N*z-sub*s for z,s in zip(Z,S))
    assert delta==expected==tuple(sum(addition.get(table[h][0],0)*h[i] for h in group) for i in range(8))
    print('Length',N,'excess',delta)
assert [(table[h][0],group[h]) for h in sorted(group) if sum(abs(k-t) for k,t in zip(h,Z))==4]==[('P',4),('Q',1)]
best16,T=scan(16,(4,5,10,14,18,22,27,28),price,0,0)
assert best16==dot((1,3,2,2,2,2,3,1),price)==-20 and sum(T.values())==16
print('PASS all 13 rows, 40 participating boards, both identities and counts at orders 16 and 19.')
