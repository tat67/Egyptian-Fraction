// Bounded search for a correction to the exact residual numerator.
// At each prime p choose changes matching the residual modulo p,
// subtract their contribution and divide by p. Save parents to recover the set.
#include<bits/stdc++.h>
#include<gmpxx.h>
using namespace std;
using I=mpz_class;using L=long long;
struct Opt{L c=0;I x=0;vector<int>v;bool operator<(const Opt&o)const{return c<o.c;}};
map<int,vector<Opt>> options;
vector<vector<Opt>> choices(int p,int keep,I mult){
 vector<vector<Opt>> a(p);a[0].push_back({});
 for(auto&o:options[p]){
  auto b=a;
  for(int i=0;i<p;i++){
   int j=mpz_class((i+(o.x/mult)%p+p)%p).get_si();
   for(auto&t:a[i]){
    Opt u=t;u.c+=o.c;u.x+=o.x;u.v.insert(u.v.end(),o.v.begin(),o.v.end());b[j].push_back(move(u));
   }
   sort(b[j].begin(),b[j].end());if(int(b[j].size())>keep)b[j].resize(keep);
  }a.swap(b);
 }return a;
}
struct Node{I x;L c;};
struct Step{int pre,choice;};
struct Temp{L c;int pre,choice;bool operator<(const Temp&b)const{return c<b.c;}};
int main(){
 I r,Q,mult=1;L budget;int k,width,m;
 cin>>r>>Q>>k>>width>>budget>>m;vector<int>P(m);for(int&i:P)cin>>i;
 while(cin>>k){Opt o;int n;cin>>o.x>>o.c>>n;o.v.resize(n);for(int&i:o.v)cin>>i;options[k].push_back(o);}
 vector<Node>a={{r,0}};vector<vector<Step>> hist;vector<vector<Opt>> acts;
 int count=0;
 for(int p:P){
  if(count++==5)break;
  auto d=choices(p,50,mult);vector<int>off(p);acts.emplace_back();
  for(int i=0;i<p;i++){off[i]=acts.back().size();for(auto&o:d[i]){o.x/=mult;acts.back().push_back(o);}}
  mult*=p;vector<Temp>b;L cap=budget;
  int requested=width;width=min(width,220000);for(int i=0;i<a.size();i++){
   int j=mpz_class(a[i].x%p).get_si();if(j<0)j+=p;int l=off[j];
   for(auto&o:d[j]){
    if(o.c+a[i].c>cap)break;
    b.push_back({o.c+a[i].c,i,l++});
   }
   if(b.size()>width*2){nth_element(b.begin(),b.begin()+width,b.end());cap=b[width].c;b.resize(width);}
  }
  if(b.size()>width){nth_element(b.begin(),b.begin()+width,b.end());b.resize(width);}
  sort(b.begin(),b.end());hist.emplace_back();vector<Node>nxt;
  for(auto&t:b){nxt.push_back({(a[t.pre].x-acts.back()[t.choice].x)/p,t.c});hist.back().push_back({t.pre,t.choice});}
  width=requested;a.swap(nxt);if(a.empty())return 0;
  cerr<<p<<" "<<options[p].size()<<" "<<a.size()<<" "<<a.front().c<<" "<<a.back().c<<endl;
 }

 // Five divisions bring the remaining numerators within signed 128 bits.
 using Z=__int128_t;
 auto cv=[](const I&x)->Z{
  Z z=0;size_t size;assert(mpz_sizeinbase(x.get_mpz_t(),2)<127);
  mpz_export(&z,&size,-1,16,0,0,x.get_mpz_t());
  return x<0?-z:z;
 };
 vector<Z>X;vector<int>C;
 for(auto&n:a)X.push_back(cv(n.x)),C.push_back(n.c);
 for(int h=5;h<m;h++){
  int p=P[h];auto d=choices(p,65,mult);vector<int>off(p);acts.emplace_back();
  vector<Z>dx;
  for(int i=0;i<p;i++){off[i]=acts.back().size();for(auto&o:d[i]){o.x/=mult;dx.push_back(cv(o.x));acts.back().push_back(o);}}
  mult*=p;vector<Temp>b;L cap=budget;
  int w=min(width, int(350000LL<<min(6,h-5)));
  b.reserve(2*w+100);
  for(int i=0;i<X.size();i++){
   int j=X[i]%p;if(j<0)j+=p;int l=off[j];
   for(auto&o:d[j]){
    if(o.c+C[i]>cap)break;
    b.push_back({o.c+C[i],i,l++});
   }
   if(b.size()>w*2){nth_element(b.begin(),b.begin()+w,b.end());cap=b[w].c;b.resize(w);}
  }
  if(b.size()>w){nth_element(b.begin(),b.begin()+w,b.end());b.resize(w);}
  hist.emplace_back();hist.back().reserve(b.size());vector<Z>y;vector<int>cc;y.reserve(b.size());cc.reserve(b.size());
  for(auto&t:b){y.push_back((X[t.pre]-dx[t.choice])/p);cc.push_back(t.c);hist.back().push_back({t.pre,t.choice});}
  X.swap(y);C.swap(cc);if(X.empty())return 0;
  cerr<<p<<" "<<X.size()<<" "<<*min_element(C.begin(),C.end())<<" "<<*max_element(C.begin(),C.end())<<endl;
 }
 auto os=choices(1,5000,mult)[0];
 unordered_map<L,int>lookup;
 for(int i=0;i<os.size();i++)lookup.emplace(L(cv(os[i].x/mult)),i);
 for(int j0=0;j0<X.size();j0++){
  auto it=lookup.find(L(X[j0]));if(it==lookup.end())continue;
  auto&o=os[it->second];
  int j=j0;if(C[j]+o.c>budget)continue;
  auto v=o.v;for(int i=m-1;i>=0;i--){auto t=hist[i][j];j=t.pre;auto&u=acts[i][t.choice].v;v.insert(v.end(),u.begin(),u.end());}
  sort(v.begin(),v.end());if(unique(v.begin(),v.end())!=v.end())continue;
  for(int x:v)cout<<x<<" ";return 0;
 }
}
