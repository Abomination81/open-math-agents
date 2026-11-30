"""Emit the group-decomposition decision problem for a given score."""
from collections import defaultdict
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import sys
base=Path(__file__).parent
threshold=int(sys.argv[1]); outfile=Path(sys.argv[2])
budget=57262-threshold
assert 0 <= budget <= 69
groups=[]
for line in (base/'layouts.txt').read_text().splitlines():
    if line.startswith('group'):
        _,alpha,*labels=line.split()
        groups.append((int(alpha),list(map(int,labels)),[]))
    else:
        loss,*cells=map(int,line.split())
        ids=groups[-1][1]
        if 48 in ids and cells[ids.index(48)]//7==cells[ids.index(48)]%7:
            if tuple(cells)>tuple(p%7*7+p//7 for p in cells):continue
        if loss<=budget: groups[-1][2].append((loss,cells))
import json
case=int(sys.argv[3]);anchor=next(j for j,(_,ls,_) in enumerate(groups) if 48 in ls)
options=groups[anchor][2]
options.sort(key=lambda t:(t[0],t[1]))
if case<0:
    print(json.dumps(options));sys.exit(0)
fixedloss,fixedcells=options[case]
primary_labels=groups[anchor][1]
fixed=dict(zip(primary_labels,fixedcells));occupied=set(fixedcells)
second=next(j for j,(_,ls,_) in enumerate(groups) if 18 in ls)
opts2=[(v,c) for v,c in groups[second][2] if v+fixedloss<=budget and occupied.isdisjoint(c)]
opts2.sort(key=lambda t:(t[0],t[1]))
subcase=int(sys.argv[4])
if subcase<0:
    print(json.dumps(opts2));sys.exit(0)
subloss,subcells=opts2[subcase]
fixed.update(zip(groups[second][1],subcells));occupied.update(subcells)
third=next(j for j,(_,ls,_) in enumerate(groups) if 20 in ls)
opts3=[(v,c) for v,c in groups[third][2] if v+fixedloss+subloss<=budget and occupied.isdisjoint(c)]
opts3.sort(key=lambda t:(t[0],t[1]))
leaf=int(sys.argv[5])
if leaf<0:
    print(json.dumps(opts3));sys.exit(0)
leafloss,leafcells=opts3[leaf]
fixed.update(zip(groups[third][1],leafcells));occupied.update(leafcells)
for j,(_,labels,opts) in enumerate(groups):
    if j==anchor:opts[:]=[(fixedloss,fixedcells)]
    elif j==second:opts[:]=[(subloss,subcells)]
    elif j==third:opts[:]=[(leafloss,leafcells)]
    else:opts[:]=[(l,c) for l,c in opts if occupied.isdisjoint(c)]
def impossible():
    outfile.write_text('* #variable= 1 #constraint= 2 #equal= 0 intsize= 32\n+1 x1 >= 1 ;\n-1 x1 >= 0 ;\n')
    print('The disjoint group minimum exceeds budget.');sys.exit(0)
from itertools import product
from math import gcd
coords=[(x,y) for x in range(-3,4) for y in range(-3,4)]
extra_grouped={8,9,10,12}
for d,mergeids in [(12,[12]),(8,[8]),(9,[15,9,27]),(10,[15,10])]:
    chosen=[next(g for g in groups if i in g[1]) for i in mergeids]
    for g in chosen: groups.remove(g)
    if any(not opts for _,_,opts in groups+chosen):impossible()
    cap=budget-sum(min(v for v,c in opts) for _,_,opts in groups)
    if cap<0:impossible()
    labels=sum((ls for _,ls,_ in chosen),[])
    components=[[(v,c,set(c)) for v,c in opts if v<=cap] for _,_,opts in chosen]
    offset=[sum(coords[p][a] for i,p in fixed.items() if i%d==0) for a in (0,1)]
    strength=sum(gcd(k,d)==1 for k in range(1,d+1))
    combos=[]
    for tpl in product(*components):
        cost=sum(v for v,c,m in tpl)
        if cost>cap:continue
        cs=sum((c for v,c,m in tpl),[])
        if len(cs)!=len(set(cs)):continue
        if d==9 and cs[labels.index(9)]>=cs[labels.index(27)]:continue
        v=cost+strength*sum((offset[a]+sum(coords[p][a] for i,p in zip(labels,cs) if i%d==0))**2 for a in (0,1))
        if v<=cap:combos.append((v,cs))
    if not combos:impossible()
    groups.append((sum(w for w,ls,opts in chosen),labels,combos))
if any(not opts for _,_,opts in groups):impossible()
mins=[min(l for l,c in opts) for _,_,opts in groups]
budget-=sum(mins)
if budget<0:impossible()
for (_,labels,opts),m in zip(groups,mins):
    if labels[0] in {1,29,31,37,41,43,47}: assert m==0
    opts[:]=[(loss-m,cells) for loss,cells in opts if loss-m<=budget]
radii=[0,1,2,4,5,8,9,10,13,18]
beta=[0,49,98,266,357,680,801,926,1397,2358]
coords=[(x,y) for x in range(-3,4) for y in range(-3,4)]
assert sum(g[0] for g in groups)+sum(beta[radii.index(x*x+y*y)] for x,y in coords)==57262
grouped={d for d in range(2,25) if any(set(range(d,50,d))<=set(ls) for _,ls,_ in groups)}
phi=lambda d:sum(gcd(d,k)==1 for k in range(1,d+1))
variables=0;constraints=[];total=[];z={};channel=defaultdict(list)
def fresh():
    global variables
    variables+=1
    return variables
def add(items,op,rhs):
    constraints.append(' '.join(f'{coeff:+d} x{var}' for coeff,var in items if coeff) + f' {op} {rhs} ;')
def one(variables):add([(1,v) for v in variables],'=',1)
neutral={1,29,31,37,41,43,47}
for _,labels,layouts in groups:
    if labels[0] in neutral:
        if labels[0]==1:
            for loss,cells in layouts:
                v=fresh();z[1,cells[0]]=v;total.append((loss,v))
        continue
    choices=[];levels=defaultdict(list)
    for loss,cells in layouts:
        y=fresh();choices.append(y);levels[loss].append(y)
        for i,p in zip(labels,cells):channel[i,p].append(y)
    if len(labels)==1:
        one(choices)
        total.extend((loss,v) for loss,vs in levels.items() for v in vs)
    else:
        buckets=[]
        for loss,vs in sorted(levels.items()):
            b=fresh();buckets.append((loss,b))
            add([(1,v) for v in vs]+[(-1,b)],'=',0)
        one([b for _,b in buckets])
        previous=None
        for k,(loss,b) in enumerate(buckets):
            if k==0:
                assert loss == 0
                continue
            t=fresh()
            if k==1: add([(1,t),(1,buckets[0][1])],'=',1)
            else: add([(1,t),(-1,previous),(1,buckets[k-1][1])],'=',0)
            total.append((loss-buckets[k-1][0],t))
            previous=t
    if len(labels)==1:
        for loss,cells in layouts:
            ip=(labels[0],cells[0]);z[ip]=channel[ip][0]
    else:
        for i in labels:
            for p in range(49):
                if (i,p) not in channel:continue
                v=fresh();z[i,p]=v
                add([(1,yy) for yy in channel[i,p]]+[(-1,v)],'=',0)
for p in range(49):one([v for (i,q),v in z.items() if q==p])
for i,j in combinations(range(1,50),2):
    if i not in neutral and j not in neutral and all(gcd(i,k)==gcd(j,k) for k in range(1,50) if k not in (i,j)):
        add([(p,v) for (k,p),v in z.items() if k==j]+[(-p,v) for (k,p),v in z.items() if k==i],'>=',1)
for d in range(2,25):
    if d in grouped or d in extra_grouped:continue
    cap=isqrt(budget//phi(d))
    for axis in [0,1]:
        choices=[(r,fresh()) for r in range(-cap,cap+1)]
        one([v for _,v in choices])
        add([(coords[p][axis],v) for (i,p),v in z.items() if i%d==0]+[(-r,v) for r,v in choices],'=',0)
        total.extend((phi(d)*r*r,v) for r,v in choices)
add([(-c,v) for c,v in total],'>=',-budget)
outfile.write_text(f'* #variable= {variables} #constraint= {len(constraints)} #equal= {sum(" = " in line for line in constraints)} intsize= 32\n'+'\n'.join(constraints)+'\n')
print(threshold,budget,variables,len(constraints),outfile)
