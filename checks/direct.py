"""Direct midpoint pair, Row and column coordinates are one-based."""
from collections import Counter
ENDS=[
 [[(5,1),(2,4),(4,2),(3,3)],[(1,5),(5,1),(2,3),(3,2)]],
 [[(1,5),(6,1),(5,2),(3,4),(4,3)],[(1,6),(6,1),(2,4),(4,2),(3,3)]],
 [[(1,6),(7,1),(2,5),(6,2),(5,3),(4,4)],[(1,7),(7,1),(2,5),(5,2),(3,4),(4,3)]]]
STEP=[(1,10),(6,5),(7,8),(8,7),(10,9),(13,6),(11,12),(12,11)]
LAST4=[(1,10),(6,5),(7,8),(9,6),(8,11),(10,9),(11,12),(16,7)]
LAST6=STEP[:6]+[(9,14),(11,12),(12,15),(14,13),(15,16),(20,11)]
def make(m,a,b):
    assert m>=4 and 0<=a<=2 and 0<=b<=2
    n=4*m+a+b
    def edge(s):return [s+4]*(s+1)+[s+5]*3
    z=edge(a)+[4*t+2+2*a for t in range(2,2*m-2) for _ in range(2)]+[2*n-i for i in reversed(edge(b))]
    r=2*m-4
    p=[];s=a
    while r>6:
        p.extend((s+i,s+j) for i,j in STEP)
        s+=8;r-=4
    p.extend((s+i,s+j) for i,j in (LAST4 if r==4 else LAST6))
    q=[e for i in range(a+4,a+4+2*(2*m-4),2) for e in [(i,i+3),(i+3,i)]]
    perms=[];rays=[]
    for c,M in enumerate([p,q]):
        M+=ENDS[a][c]
        M.extend((n+1-i,n+1-j) for i,j in ENDS[b][c])
        assert sorted(i for i,j in M)==sorted(j for i,j in M)==list(range(1,n+1))
        perms.append([y for x,y in sorted(M)])
        rays.append(Counter(i+j-1 for i,j in M))
    assert rays[0]+rays[1]==Counter(z*2)
    for k,x in enumerate(rays):
        diff={l:x[l]-CounterZ for l,CounterZ in Counter(z).items() if x[l]!=CounterZ}
        v=(-1)**k
        assert diff=={a+4:-v,a+5:v,2*n-b-4:-v,2*n-b-5:v}
    return z,perms
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    for m in range(4,251):
        for a in range(3):
            for b in range(3):make(m,a,b)
    print('PASS 2223 triples, all rows, columns, midpoint and four signed differences')
    for a,b in [(0,0),(0,1),(1,1),(1,2)]:
        z,(p,q)=make(4,a,b)
        print('n',len(z));print('Z',z);print('P',p);print('Q',q)
