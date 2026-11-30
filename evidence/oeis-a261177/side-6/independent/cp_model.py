from ortools.sat.python import cp_model
from math import gcd,isqrt
from pathlib import Path
from collections import defaultdict
import json,sys
w=Path(__file__).resolve().parent
n,limit,threads=map(int,sys.argv[1:4]); N=n*n
old={'grid':list(map(int,(w.parent/'grid.txt').read_text().split()))}; assert n==6; known=21350; threshold=int(sys.argv[4]) if len(sys.argv)>4 else known+1
coords=[(2*(p//n)+1-n,2*(p%n)+1-n) for p in range(N)]
r=[x*x+y*y for x,y in coords]
k=lambda d:N//d
phi={d:sum(gcd(i,d)==1 for i in range(1,d+1)) for d in range(1,N//2+1)}
W={i:sum(c*k(d) for d,c in phi.items() if i%d==0) for i in range(1,N+1)}
ws=sorted(W.values()); rs=sorted(r);beta={rs[0]:0}
for z in range(1,N):
 if rs[z]!=rs[z-1]:
  beta[rs[z]]=beta[rs[z-1]]+(rs[z]-rs[z-1])*((ws[z]+ws[z-1])//2)
alpha={i:max(v*x-beta[x] for x in beta) for i,v in W.items()}
maxR=sum(v*x for v,x in zip(rs,ws)); assert maxR==sum(alpha.values())+sum(beta[x] for x in r)
mins={d:((n-1)*k(d))%2 for d in phi}
budget=maxR-sum(2*phi[d]*mins[d] for d in phi)-4*threshold
m=cp_model.CpModel(); pos={}; bx={}; x={}; y={}; cost=[]
for i in W:
 permitted={}
 for p,(u,v) in enumerate(coords):
  penalty=alpha[i]+beta[r[p]]-W[i]*r[p]
  if penalty<=budget and (i!=N or 0<=u<=v):
   a=m.new_bool_var(f'b{i}_{p}');permitted[p]=a
   if penalty:cost.append(penalty*a)
 bx[i]=permitted;m.add_exactly_one(permitted.values())
 pos[i]=sum(p*a for p,a in permitted.items());x[i]=sum(coords[p][0]*a for p,a in permitted.items());y[i]=sum(coords[p][1]*a for p,a in permitted.items())
for p in range(N):m.add_exactly_one([ar[p] for ar in bx.values() if p in ar])
for i in W:
 for j in range(i+1,N+1):
  if all(gcd(i,t)==gcd(j,t) for t in W if t not in (i,j)):
   m.add(pos[i]<pos[j])
for d,c in phi.items():
 if d==1:continue
 v0=mins[d]; cap=isqrt(budget//c+v0)
 for axis in (x,y):
  v=m.new_int_var(-cap,cap,f'moment_{d}_{axis is x}')
  m.add(v==sum(axis[i] for i in range(d,N+1,d)))
  z=m.new_int_var(0,budget//c,f'square_{d}_{axis is x}')
  for t in range(-cap,cap+1):
   if t%2==v0:m.add(z>=2*t*v-t*t-v0)
  cost.append(c*z)
m.add(sum(cost)<=budget)
if threshold<=known:
 grid=old['grid']; original={a:(p//n,p%n) for p,a in enumerate(grid)}
 candidates=[]
 for swap in (False,True):
  for u in (-1,1):
   for v in (-1,1):
    mapped={}
    for i,(r0,c0) in original.items():
     r0,c0=(c0,r0) if swap else (r0,c0)
     rr,cc=(n-1-r0 if u<0 else r0),(n-1-c0 if v<0 else c0)
     mapped[i]=n*rr+cc
    xx,yy=coords[mapped[N]]
    if 0<=xx<=yy:candidates.append(mapped)
 locations=candidates[0]
 for i in W:
  for j in range(i+1,N+1):
   if all(gcd(i,t)==gcd(j,t) for t in W if t not in (i,j)) and locations[j]<locations[i]:
    locations[i],locations[j]=locations[j],locations[i]
 for i in W:
  assert locations[i] in bx[i]
  for p,a in bx[i].items():m.add_hint(a,int(p==locations[i]))
solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=limit;solver.parameters.num_workers=threads
solver.parameters.random_seed=329
inst=w/f'score-{threshold}.pb';m.export_to_file(str(inst))
status=solver.solve(m);print(n,'budget',budget,solver.status_name(status),solver.wall_time,'seconds',solver.num_branches,'branches',flush=True)
if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
 g=[0]*N
 for i in W:g[solver.value(pos[i])]=i
 score=sum(gcd(a,b)*((s//n-t//n)**2+(s%n-t%n)**2) for s,a in enumerate(g) for t,b in enumerate(g[:s]))
 print('candidate',score,'expected >=',threshold,g)
 assert score>=threshold
 
