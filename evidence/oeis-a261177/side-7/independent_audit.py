"""Independently recompute each angular layout bound and every case index."""
import itertools,json
from math import gcd
from pathlib import Path
import numpy as np
base=Path(__file__).resolve().parent
groups=[]
for row in (base/'source/layouts.txt').read_text().splitlines():
 fields=row.split()
 if fields[0]=='group':
  bound,*xs=map(int,fields[1:]);groups.append((bound,xs,set()))
 else:
  loss,*ps=map(int,fields);assert (loss,tuple(ps)) not in groups[-1][2]
  groups[-1][2].add((loss,tuple(ps)))
assert sorted(i for _,xs,_ in groups for i in xs)==list(range(1,50))
xy=np.array(list(itertools.product(range(-3,4),repeat=2)),dtype=np.int32)
radius=(xy**2).sum(axis=1)
beta_by_r=dict(zip([0,1,2,4,5,8,9,10,13,18],[0,49,98,266,357,680,801,926,1397,2358]))
beta=np.array([beta_by_r[x] for x in radius],dtype=np.int32)
phi={d:sum(gcd(d,k)==1 for k in range(1,d+1)) for d in range(1,50)}
weight={i:sum(gcd(i,j) for j in range(1,50))-sum(phi[d] for d in range(25,50) if i%d==0) for i in range(1,50)}
divisions=[]; cnt=0
for bound,labels,layouts in groups:
 dims=len(labels)
 factors=[d for d in range(2,25) if set(range(d,50,d))<=set(labels)]
 divisions.extend(factors); predicted=set(); optimum=-10**7
 if dims==1:tails=np.empty((1,0),int)
 else:
  tails=np.indices((49,)*(dims-1),dtype=np.int32).reshape(dims-1,-1).T
  tails=tails[np.all(np.diff(np.sort(tails,axis=1),axis=1)>0,axis=1)]
 for first in range(49):
  ts=tails[np.all(tails!=first,axis=1)]; P=np.column_stack((np.full(len(ts),first,dtype=np.int32),ts))
  val=sum(weight[a]*radius[P[:,k]]-beta[P[:,k]] for k,a in enumerate(labels))
  for d in factors:
   mom=sum(xy[P[:,k]] for k,a in enumerate(labels) if a%d==0)
   val-=phi[d]*(mom**2).sum(axis=1)
  optimum=max(optimum,int(val.max()))
  keep=(bound-val<=69)
  if 48 in labels:
   an=xy[P[:,labels.index(48)]];keep&=(an[:,0]>=0)&(an[:,0]<=an[:,1])
  for l,ps in zip(bound-val[keep],P[keep]):predicted.add((int(l),tuple(map(int,ps))))
 assert optimum==bound,(labels,optimum,bound)
 assert predicted==layouts,(labels,len(predicted-layouts),len(layouts-predicted))
 cnt+=len(layouts)
assert len(divisions)==len(set(divisions))
assert sum(v for v,_,_ in groups)+sum(beta)==57262
print('verified',len(groups),'groups,',cnt,'layouts, internal divisors',sorted(divisions))
manifest=json.loads((base/'manifest.json').read_text()); paths=[tuple(m['case']) for m in manifest];assert len(set(paths))==len(paths)
A=next(g for _,g,o in groups if 48 in g); AA=next(o for _,g,o in groups if 48 in g)
def trans(p):return p%7*7+p//7
C=sorted((l,p) for l,p in AA if p[A.index(48)]//7!=p[A.index(48)]%7 or p<=tuple(map(trans,p)))
D=next(o for _,g,o in groups if 18 in g);E=next(o for _,g,o in groups if 20 in g)
needed=set()
for i,(v,c) in enumerate(C):
 if (i,) in paths:needed.add((i,));continue
 ss=sorted((w,d) for w,d in D if v+w<=69 and set(c).isdisjoint(d))
 for j,(w,d) in enumerate(ss):
  if (i,j) in paths:needed.add((i,j));continue
  ts=sorted((t,e) for t,e in E if v+w+t<=69 and set(c+d).isdisjoint(e))
  for k,y in enumerate(ts):needed.add((i,j,k))
assert needed==set(paths),(needed-set(paths),set(paths)-needed)
print('independently verified exact complete prefix cover',len(paths),'models', 'for',len(C),'primary layouts')
