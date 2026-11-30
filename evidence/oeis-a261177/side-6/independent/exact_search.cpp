// Exact nonnegative-deficit branch-and-bound for a Delacorte threshold.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=uint64_t;
static constexpr int M=36, INF=1000000;
int n,N,goal,totalBudget,phi[M+1],W[M+1],X[M],Y[M],R[M],pen[M+1][M],sx[M+1],sy[M+1],leftD[M+1],loc[M+1],loLabel[M+1],hiLabel[M+1];
vector<int> ds[M+1];Mask init[M+1];
uint64_t nodes=0,leaves=0;long long startS;
inline int sq(int x){return x*x;}
inline Mask bit(int p){return Mask(1)<<p;}
inline int pop(Mask m){return __builtin_popcountll(m);}
inline int first(Mask m){return __builtin_ctzll(m);}
inline int current_pen(int d,int x,int y){return phi[d]*(sq(x)+sq(y)-2*((N/d)*(n-1)%2));}
bool dfs(Mask free, int remaining){
 nodes++; if(nodes%5000000==0){fprintf(stderr,"nodes %llu\n",(unsigned long long)nodes);fflush(stderr);}
 if(!free){
  int score=0;for(int i=1;i<=N;i++)for(int j=1;j<i;j++)score+=gcd(i,j)*(sq(X[loc[i]]-X[loc[j]])+sq(Y[loc[i]]-Y[loc[j]]));
  if(score<4*goal)throw runtime_error("inconsistent model");
  printf("witness %d\n",score/4);for(int p=0;p<N;p++)for(int i=1;i<=N;i++)if(loc[i]==p)printf("%d ",i);puts("");
  leaves++;return true;
 }
 int costs[M+1][M],minimum[M+1]{},cmin[M],sum=0,csum=0;
 Mask domains[M+1]{},owners[M]{};
 fill(cmin,cmin+N,INF);
 int radialRemain[M],radiusRemain[M],nr=0,nc=0;
 for(int i=1;i<=N;i++)if(loc[i]<0){
  radialRemain[nr++]=W[i];
  Mask mask=free&init[i];int a=loLabel[i],b=hiLabel[i];
  if(a&&loc[a]>=0)mask&=~((bit(loc[a]+1))-1);
  if(b&&loc[b]>=0)mask&=bit(loc[b])-1;
  if(!mask)return false;
  minimum[i]=INF;
  Mask scan=mask;
  while(scan){
   int p=first(scan);scan&=scan-1;
   int c=pen[i][p];
   for(int d:ds[i])if(leftD[d]==1){c+=current_pen(d,sx[d]+X[p],sy[d]+Y[p]);}
   costs[i][p]=c;minimum[i]=min(minimum[i],c);cmin[p]=min(cmin[p],c);
  }
  sum+=minimum[i];if(sum>remaining)return false;
  domains[i]=mask;
 }
 for(Mask scan=free;scan;scan&=scan-1){int p=first(scan);csum+=cmin[p];radiusRemain[nc++]=R[p];}
 if(csum>remaining)return false;
 // Exact assignment relaxation with Hungarian dual potentials.
 int labels[M+1]{},cells[M+1]{},k=0,kc=0;
 for(int i=1;i<=N;i++)if(loc[i]<0)labels[++k]=i;
 for(Mask h=free;h;h&=h-1)cells[++kc]=first(h);
 int u[M+1]{},v[M+1]{},match[M+1]{},prev[M+1]{};
 for(int r=1;r<=k;r++){
  match[0]=r;int p0=0,slack[M+1];fill(slack+1,slack+k+1,INF);bool used[M+1]{};
  do {used[p0]=true;int lr=match[p0],i=labels[lr],delta=INF,p1=0;
   for(int j=1;j<=k;j++)if(!used[j]){int p=cells[j],c=(domains[i]&bit(p)?costs[i][p]:INF/2)-u[lr]-v[j];
    if(c<slack[j]){slack[j]=c;prev[j]=p0;}
    if(slack[j]<delta){delta=slack[j];p1=j;}}
   for(int j=0;j<=k;j++)if(used[j]){u[match[j]]+=delta;v[j]-=delta;}else if(j)slack[j]-=delta;
   p0=p1;
  }while(match[p0]);
  do{int p1=prev[p0];match[p0]=match[p1];p0=p1;}while(p0);
  if(-v[0]>remaining)return false;
 }
 int dual=-v[0],rowDual[M+1]{},colDual[M]{};
 for(int r=1;r<=k;r++){rowDual[labels[r]]=u[r];colDual[cells[r]]=v[r];}
 int bestcount=100,choose=0;Mask selected=0;
 for(int i=1;i<=N;i++)if(loc[i]<0){
  Mask mask=0;
  for(Mask scan=domains[i];scan;scan&=scan-1){
   int p=first(scan);
   if(costs[i][p]+dual-rowDual[i]-colDual[p]<=remaining){
    mask|=bit(p);owners[p]|=bit(i-1);}
  }
  domains[i]=mask;
  int size=pop(mask);if(!size)return false;
  if(!ds[i].empty() && (size<bestcount || (size==bestcount && choose>0 && W[i]>W[choose]))){
   bestcount=size;choose=i;selected=mask;}
 }
 for(Mask scan=free;scan;scan&=scan-1){int p=first(scan),size=pop(owners[p]);if(!size)return false;
  bool hasNeutral=false;for(Mask h=owners[p];h;h&=h-1)hasNeutral|=ds[first(h)+1].empty();
  if(!hasNeutral&&size<bestcount){bestcount=size;choose=-(p+1);selected=owners[p];}}
 if(choose==0){
  int off=0;
  for(int j=1;j<=k;j++){int i=labels[match[j]],p=cells[j];loc[i]=p;off+=costs[i][p];}
  if(off>remaining)throw runtime_error("matching");
  return dfs(0,remaining-off);
 }
 for(Mask scan=selected;scan;scan&=scan-1){
  int z=first(scan),i=choose>0?choose:z+1,p=choose>0?z:-choose-1;
  loc[i]=p;
  for(int d:ds[i]){sx[d]+=X[p];sy[d]+=Y[p];leftD[d]--;}
  if(dfs(free^bit(p),remaining-costs[i][p]))return true;
  for(int d:ds[i]){sx[d]-=X[p];sy[d]-=Y[p];leftD[d]++;}
  loc[i]=-1;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 n=atoi(argv[1]);if(n<2||n>6)return 1;N=n*n;goal=atoi(argv[2]);
 for(int d=1;d<=N/2;d++){for(int a=1;a<=d;a++)phi[d]+=gcd(a,d)==1;leftD[d]=N/d;
  for(int i=d;i<=N;i+=d){W[i]+=phi[d]*(N/d);if(d>1)ds[i].push_back(d);}}
 for(int p=0;p<N;p++){X[p]=2*(p/n)+1-n;Y[p]=2*(p%n)+1-n;R[p]=sq(X[p])+sq(Y[p]);}
 vector<int> wr(W+1,W+N+1),rr(R,R+N);sort(wr.begin(),wr.end());sort(rr.begin(),rr.end());
 int beta[128]{},maxr=0;for(int i=0;i<N;i++){maxr+=wr[i]*rr[i];
  if(i&&rr[i]!=rr[i-1])beta[rr[i]]=beta[rr[i-1]]+(rr[i]-rr[i-1])*((wr[i]+wr[i-1])/2);}
 int anchor=0;
 for(int i=N;i>=1&&!anchor;i--){bool singleton=true;
  for(int j=1;j<=N&&singleton;j++)if(i!=j){bool identical=true;
   for(int a=1;a<=N;a++)if(a!=i&&a!=j&&gcd(i,a)!=gcd(j,a))identical=false;
   if(identical)singleton=false;}
  if(singleton)anchor=i;}
 int baseline=0;for(int d=1;d<=N/2;d++)baseline+=2*phi[d]*((n-1)*(N/d)%2);
 totalBudget=maxr-baseline-4*goal;
 for(int i=1;i<=N;i++){int alpha=-INF;for(int p=0;p<N;p++)alpha=max(alpha,W[i]*R[p]-beta[R[p]]);
  for(int p=0;p<N;p++){pen[i][p]=alpha+beta[R[p]]-W[i]*R[p];
   if(pen[i][p]<=totalBudget && (i!=anchor || (0<=X[p]&&X[p]<=Y[p])))init[i]|=bit(p);}
  loc[i]=-1;
  for(int j=i-1;j>=1;j--){bool same=true;
   for(int a=1;a<=N;a++)if(a!=i&&a!=j&&gcd(i,a)!=gcd(j,a))same=false;
   if(same){loLabel[i]=j;hiLabel[j]=i;break;}}}
 auto t=chrono::steady_clock::now();
 bool solved=dfs(bit(N)-1,totalBudget);
 printf("side %d threshold %d %s nodes %llu leaves %llu seconds %.3f\n",n,goal,solved?"SAT":"UNSAT",(unsigned long long)nodes,(unsigned long long)leaves,chrono::duration<double>(chrono::steady_clock::now()-t).count());
}
