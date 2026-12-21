"""Link the printed tables and plot to the checked examples. Python standard library only."""
from pathlib import Path
from collections import Counter
from itertools import product
import re,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from direct import make
P=D.parent/'paper'
doc=(P/'manuscript.txt').read_text(encoding='utf8')
if not __debug__:raise RuntimeError('Enable assertions')
def ray(p):return Counter(i+j for i,j in enumerate(p))
def flip(p,indices):
    return { (j,i) if i in indices else (i,j) for i,j in enumerate(p,1) }
for m,a,b in product(range(4,251),range(3),range(3)):
    z,(p,q)=make(m,a,b)
    n=len(z)
    total=0
    for j,t in enumerate(z,1):
        total+=t
        assert total>j*j if j<n else total==n*n
    assert z==sorted(z) and max(Counter(z).values())==3
    assert all(q[c-1]==i for i,c in enumerate(q,1))
    V=set(range(1,n+1))
    R={i for i in V if i<=5+a or (i<=n-5-b and (i-a)%4 in (1,2))}
    assert all((i in R)==(j in R) for i,j in enumerate(p,1))
    y=[tuple(j for i,j in sorted(flip(p,I))) for I in (set(),R,V-R,V)]
    assert len(set(y))==4 and all(set(t)==V for t in y)
    if (m,a,b)==(4,1,2):
        rows=[list(map(int,l.split()[1:])) for l in (P/'example19.log').read_text(encoding='utf8').splitlines()[:6]]
        assert z==rows[0] and q==rows[1] and p==rows[2] and set(map(tuple,rows[2:]))==set(y)
        for w,k,bds in [(p,'Plus',4),(z,'Target',0),(q,'Minus',1)]:
            hit=Counter(z) if k=='Target' else ray(w)
            assert '|'+k+'|'+'|'.join(str(hit[l]) for l in [5,6,31,32])+'|'+str(bds) in doc
        assert all(ray(w)+ray(q)==Counter(z*2) for w in y)
print('PASS 2,223 cases. Strict prefixes, largest entry three, Q involutive, four distinct switches. Figure 1 and its table match.')
log=(D.parent/'evidence/order19.log').read_text(encoding='utf8').splitlines()
table=doc.split('|Class|Boards|')[1].splitlines()[1:14]
for line,group,source in zip(table,'ABCUVQPDEFGJK',log[3:16],strict=True):
    ids,*x=source.split()
    assert line=='|'+group+'|'+str(len(ids.split(',')))+'|'+'|'.join(x[:-1])
print('PASS all 13 rows of Section 7.1 against the roster computation.')
counts=(D.parent/'evidence/counts.log').read_text(encoding='utf8')
rows=counts.split('Running coefficient\n')[1].split('Running freecount')[0].strip().splitlines()[1:]
assert '|Plus|'+'|'.join(f'{int(line.split()[2]):,}' for line in rows) in doc
for u,t,k in re.findall(r'DISPLACEMENT (\([^)]+\)) distance (\d+) boards (\d+)',counts):
    assert '|$'+u.replace(' ','').replace('-','−')+'$|'+t+'|'+k in doc
assert counts.count('DISPLACEMENT')==4
print('PASS Table B.2 plus counts and all four displacements and frequencies in D.1.')
