// A self-contained integer lower bound. The final checks certify the fees
// regardless of how well the search for them performed.
#include<bits/stdc++.h>
using namespace std;
using L=int64_t;
const int D=24200,U=100000000,R=(D+5)/6,M=53;
int w(L n){return min<L>(U,L(U)*abs(n-D)/n);}
void require(bool ok){if(!ok)throw runtime_error("certificate check failed");}
struct Share{int r,c,choice=0,mom=0;};
struct Split{int n,c;vector<int> ids;};
vector<Share> shares;
vector<Split> terms;
struct Link {int t,c,j,k,u,v; L n;};
struct Path {int prev,j,k,u,v;L n;};
vector<Path> paths;
struct V{
 int p,v,goal=0,h=0,off=0;
 vector<int> inv,ids,light,f,tr;
 vector<Link> edges;
 map<L,pair<int,int>> except;
 V(int p):p(p),v(p<=113?18000000:U/2),inv(p){
  inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-p/i*inv[p%i]%p;
  for(int i=1;i<p;i++)require(inv[i]*i%p==1);
 }
 int s(int x)const{return inv[x%p];}
 void solve(){
  vector<int>a(p,v),b(p);a[0]=0;
  vector<unsigned char>back(p*ids.size());
  int t=goal;off=0;int j=0;
  for(int id:ids){
   auto &z=shares[id];int r=z.r,c=z.c;
   if(c<0){off+=c;c=-c;t=(t+p-r)%p;r=p-r;}
   for(int i=0;i<p;i++){
    int x=a[i>=r?i-r:i-r+p]+c;
    b[i]=min(x,a[i]);back[j++]=x<a[i];
   }a.swap(b);
  }
  light.resize(p);for(int i=0;i<p;i++)light[i]=a[(t+p-i)%p];
  h=light[0];
  for(auto it=ids.rbegin();it!=ids.rend();it++){
   auto &z=shares[*it];j-=p;
   bool flip=h<v&&back[j+t];z.choice=flip^(z.c<0);
   if(flip)t=(t+p+(z.c<0?z.r:-z.r))%p;
  }
 }
 pair<int,int> get(int t,L n)const{
  auto it=except.find(n);return it==except.end()?make_pair(f[t],tr[t]):it->second;
 }
 void calc(vector<int>&a,vector<int>&b,L skip){
  a=light;b.assign(p,0);
  for(int&i:a)i=min(i,v);
  vector<int>old(p),trace(p);
  for(auto&e:edges)if(e.n!=skip){
   old=a;trace=b;
   for(int i=0;i<p;i++){
    int j=i+e.t;if(j>=p)j-=p;
    if(old[j]+e.c<a[i]){
      a[i]=old[j]+e.c;b[i]=int(paths.size());
      paths.push_back({trace[j],e.j,e.k,e.u,e.v,e.n});
    }
   }
  }
 }
 bool step(){
  auto old=f;auto prev=except;except.clear();calc(f,tr,0);
  for(auto&e:edges){
   for(int h=tr[e.t];h;h=paths[h].prev)if(paths[h].n==e.n){
    vector<int>a,b;calc(a,b,e.n);
    if(a[e.t]>f[e.t])except[e.n]={a[e.t],b[e.t]};
    break;
   }
  }
  if(old!=f||except.size()!=prev.size())return true;
  for(auto&[n,x]:except)if(!prev.count(n)||prev[n].first!=x.first)return true;
  return false;
 }
};
vector<V> g;
int ix[R],start;
vector<int> small,primes;
L base=L(D)*U;
void prepare(){
 fill_n(ix,R,-1);
 for(int p=2;p<R;p++){
  bool ok=true;for(int d=2;d*d<=p;d++)if(p%d==0)ok=false;
  if(!ok)continue;
  primes.push_back(p);if(p<=113)small.push_back(p);
  if(p>=M){ix[p]=g.size();g.emplace_back(p);}
 }
 start=ix[127];
 for(int i=start;i<int(g.size());i++)for(int j=start;j<i;j++){
  auto&a=g[i];auto&b=g[j];int r=b.p>127?127:a.p>131?131:137;
  int d=a.v+b.v-w(L(a.p)*b.p*r);
  if(d>0)(a.v>b.v?a.v:b.v)-=d;
 }
 for(int p:small)for(int q:small)if(q>p)for(int r:primes)if(r>q){
  int n=p*q*r,c=w(n),cap=0;
  if(n<D)base-=(L(U)*(D-n)+n-1)/n;
  for(int t:{p,q,r})if(t>=M){
   auto&a=g[ix[t]];cap+=a.v;
   if(n<D)a.goal=(a.goal+t-a.s(n/t))%t;
  }
  if(c>=cap)continue;
  Split row{n,c,{}};
  for(int t:{p,q,r})if(t>=M){
   auto&a=g[ix[t]];int z=a.s(n/t);
   row.ids.push_back(shares.size());a.ids.push_back(shares.size());
   shares.push_back({n<D?t-z:z,0});
  }
  int sum=c,k=row.ids.size();
  for(int id:row.ids){shares[id].c=sum/k--;sum-=shares[id].c;}
  terms.push_back(row);
 }
}
void allocate(){
 vector<int> active;vector<bool> touched(shares.size());
 for(auto&e:terms)if(e.ids.size()>1)for(int j:e.ids)touched[j]=true;
 for(int i=0;i<int(g.size());i++){
  g[i].solve();for(int j:g[i].ids)if(touched[j]){active.push_back(i);break;}
 }
 L best=-1;vector<Share> opt;const int count=2500;
 for(int k=0;k<count;k++){
  L z=base;for(int i:active)g[i].solve();
  for(auto&a:g)z+=a.off+a.h;
  if(z>best)opt=shares,best=z;
  int eta=100+L(U/600)*(count-k)*(count-k)/count/count;
  for(auto&e:terms)if(e.ids.size()>1){
   int m=e.ids.size(),s=0;for(int j:e.ids)s+=shares[j].choice;
   int tot=0;
   for(int j:e.ids){
    auto&a=shares[j];a.mom=(7*a.mom+eta*(m*a.choice-s)/(m-1))/8;
    int t=j==e.ids.back()?-tot:a.mom;
    a.c+=t;tot+=t;
   }
  }
 }
 shares=opt;
 vector<int> who(shares.size()),last(shares.size());
 for(int i=0;i<g.size();++i)for(int id:g[i].ids)who[id]=i;
 for(auto&e:terms)for(int id:e.ids)last[id]=e.ids.back();
 for(int i=0;i<start;i++){
  auto &r=g[i];r.solve();int goal=r.off+r.h;
  auto ids=r.ids;
  sort(ids.begin(),ids.end(),[](int a,int b){return shares[a].c>shares[b].c;});
  for(int id:ids)if(who[last[id]]>=start&&shares[id].c>0){
   int old=shares[id].c;shares[id].c=-U;r.solve();
   int need=max(0,goal-(r.off+r.h+U));require(need<=old);
   shares[id].c=need;shares[last[id]].c+=old-need;
  }
 }
 for(auto&e:terms){
  L sum=0;for(int j:e.ids){require(abs(shares[j].c)<=U);sum+=shares[j].c;}
  require(sum<=w(e.n));
 }
 for(auto&a:g){a.solve();a.v=a.h;base+=a.off;}
 cerr<<"Before trees "<<best<<endl;
}
void collect(int ptr,vector<int>&list){
 while(ptr){
  auto&x=paths[ptr];list.push_back(x.j);collect(x.u,list);
  if(x.k>=0){list.push_back(x.k);collect(x.v,list);}
  ptr=x.prev;
 }
}
int tax(int r,int pq){
 if(r<M)return 0;
 auto&a=g[ix[r]];return max((a.v+1)/2,a.v-a.light[a.s(pq)]);
}
bool sweep(){
 for(auto&a:g)a.edges.clear();
 auto offer=[](int i,int t,L n,int c,int j,int y,int k=-1,int z=0){
  auto&a=g[i];auto&b=g[j];
  if(c-b.v+b.f[y]+(k<0?0:g[k].f[z]-g[k].v)>=a.v)return;
  auto [p,u]=b.get(y,n);int v=0;
  c+=p-b.v;
  if(k>=0){auto h=g[k].get(z,n);v=h.second;c+=h.first-g[k].v;}
  require(c>=0);
  if(c<a.v)a.edges.push_back({t,c,j,k,u,v,n});
 };
 for(int i=start;i<int(g.size());i++)for(int j=start;j<i;j++){
  auto&a=g[i];auto&b=g[j];int p=a.p,q=b.p;
  for(int r:small){
   L n=L(p)*q*r;int c=w(n)-tax(r,p*q);
   require(c>=max(a.v,b.v));
   if(c>=a.v+b.v)continue;
   int x=a.s(q*r),y=b.s(p*r);
   offer(i,x,n,c,j,y);offer(j,y,n,c,i,x);
  }
  for(int k=start;k<j;k++){
   auto&d=g[k];int r=d.p;L n=L(p)*q*r;int c=w(n);
   int s=a.v+b.v+d.v;
   require(c>=s-min({a.v,b.v,d.v}));
   if(c>=s)continue;
   int x=a.s(q*r),y=b.s(p*r),z=d.s(p*q);
   offer(i,x,n,c,j,y,k,z);offer(j,y,n,c,i,x,k,z);offer(k,z,n,c,i,x,j,y);
  }
 }
 bool changed=false;
 for(int i=start;i<int(g.size());i++)changed|=g[i].step();
 return changed;
}
int main(){
 prepare();allocate();
 for(int round=0;round<100;round++){
  paths.clear();paths.push_back({});
  for(auto&a:g){
   a.f=a.light;for(int&t:a.f)t=min(t,a.v);
   a.tr.assign(a.p,0);a.except.clear();
   require(a.f[0]==a.v&&a.v>=0&&w(L(R)*2*a.p)>=a.v);
   for(auto&b:g)if(a.p<b.p)require(w(L(R)*a.p*b.p)>=a.v+b.v);
  }
  bool bad=false;
  for(int step=1;step<=50;step++){
   bool change=sweep();
   vector<int> init;for(auto&a:g)init.push_back(a.v);
   for(int i=start;i<int(g.size());i++)if(g[i].f[0]<g[i].v){
    auto&a=g[i];vector<int>ids{i};collect(a.tr[0],ids);
    int need=init[i]-a.f[0];
    // Recompute the excess against the current, possibly lowered, caps.
    for(int j:ids)need-=init[j]-g[j].v; if(need<=0)continue;
    int dec=(need+int(ids.size())-1)/int(ids.size());
    for(int j:ids)g[j].v=max(0,g[j].v-dec);
    bad=true;
   }
   if(bad)break;
   if(!change){
    L z=base;for(auto&a:g)z+=a.v;
    cout<<"Scaled bound "<<z<<" / "<<U<<"\nLower bound "<<(z+U-1)/U<<endl;return 0;
   }
  }
  L z=base;for(auto&a:g)z+=a.v;cerr<<"Trial "<<round<<" "<<z<<endl;
  require(bad);
 }
 return 1;
}
