"""Independent audit of the score and all terms of the group identity on the known board."""
from math import gcd
from pathlib import Path
import json
p=Path(__file__).parent
board=json.loads((p/'winning-grid.json').read_text())['grid']
assert sorted(board)==list(range(1,50))
xy=[(x,y) for x in range(-3,4) for y in range(-3,4)]
radii=[0,1,2,4,5,8,9,10,13,18]; beta=[0,49,98,266,357,680,801,926,1397,2358]
pos={i:k for k,i in enumerate(board)}
groups=[]
for line in (p/'source/layouts.txt').read_text().splitlines():
    t=line.split()
    if t[0]=='group':groups.append((int(t[1]),list(map(int,t[2:])),{}))
    else:groups[-1][2][tuple(map(int,t[1:]))]=int(t[0])
phi=lambda d:sum(gcd(j,d)==1 for j in range(1,d+1))
weight=lambda i:sum(phi(d)*(49//d) for d in range(1,25) if i%d==0)
def score():
    return sum(gcd(i,j)*sum((xy[pos[i]][a]-xy[pos[j]][a])**2 for a in (0,1)) for i in pos for j in pos if i<j)
def moment(d):
    return phi(d)*sum(sum(xy[pos[i]][a] for i in range(d,50,d))**2 for a in (0,1))
def radial(i):
    x,y=xy[pos[i]]; rr=x*x+y*y
    return weight(i)*rr-beta[radii.index(rr)]
assert score()==57192
# Canonicalize the freely interchangeable gcd profiles; the corner anchor is already in its orientation.
for i in range(1,50):
    for j in range(i+1,50):
        if all(gcd(i,k)==gcd(j,k) for k in range(1,50) if k not in (i,j)) and pos[j]<pos[i]:
            pos[i],pos[j]=pos[j],pos[i]
assert score()==57192
anchor=[pos[i] for i in [16,32,24,48]]
if anchor>[z%7*7+z//7 for z in anchor]:
    pos={i:z%7*7+z//7 for i,z in pos.items()}
# Group listings precede the optional twin-label ordering.
charged=set();loss=0
for alpha,labels,opts in groups:
    factors={d for d in range(2,25) if set(range(d,50,d))<=set(labels)}
    assert not factors&charged
    charged|=factors
    group_loss=alpha-sum(radial(i) for i in labels)+sum(moment(d) for d in factors)
    assert group_loss==opts[tuple(pos[i] for i in labels)]
    loss+=group_loss
rest=sum(moment(d) for d in range(2,25) if d not in charged)
assert 57262-loss-rest==score()
print('Actual score',score(),'group loss',loss,'remaining moment loss',rest,'anchor',[pos[i] for i in (16,32,24,48)])
