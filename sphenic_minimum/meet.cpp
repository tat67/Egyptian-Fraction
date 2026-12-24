#include<bits/stdc++.h>
using namespace std;
using I=__int128_t;using L=long long;
I read(){string s;cin>>s;I n=0;for(char c:s)if(c!='-')n=n*10+c-'0';return s[0]=='-'?-n:n;}
struct Opt{L c=0;I x=0;vector<int>v;bool operator<(const Opt&o)const{return c<o.c;}};
map<int,vector<Opt>> options;
vector<vector<Opt>> choices(int p,int keep){
 vector<vector<Opt>> a(p);a[0].push_back({});
 for(auto&o:options[p]){
  auto b=a;
  for(int i=0;i<p;i++){
   int j=(i+o.x%p+p)%p;
   for(auto&t:a[i]){
    Opt u=t;u.c+=o.c;u.x+=o.x;u.v.insert(u.v.end(),o.v.begin(),o.v.end());b[j].push_back(move(u));
   }
   sort(b[j].begin(),b[j].end());if(int(b[j].size())>keep)b[j].resize(keep);
  }a.swap(b);
 }return a;
}
struct Node{I x;L c;int pre,choice;bool operator<(const Node&b)const{return c<b.c;}};
int width;L goal;
struct Side{
 vector<int>pr;I target,m=1;
 vector<vector<Node>>hist;
 vector<vector<Opt>>acts;
 void load(){int n;cin>>n;target=read();pr.resize(n);for(int&i:pr)cin>>i,m*=i;}
 vector<Node> a={{0,0,-1,-1}};
 void run(){
  reverse(pr.begin(),pr.end());
  for(int p:pr){
   auto delta=choices(p,45);vector<int>off(p);acts.emplace_back();
   for(int i=0;i<p;i++){off[i]=acts.back().size();for(auto&t:delta[i])acts.back().push_back(t);}
   vector<Node>b;L cap=goal;
   for(int i=0;i<int(a.size());i++){
    auto&n=a[i];int r=((target-n.x)%p+p)%p,j=off[r];
    for(auto&o:delta[r]){
     if(n.c+o.c>cap)break;
     b.push_back({n.x+o.x,n.c+o.c,i,j++});
    }
    if(int(b.size())>width*2){nth_element(b.begin(),b.begin()+width,b.end());cap=b[width].c;b.resize(width);}
   }
   if(int(b.size())>width){nth_element(b.begin(),b.begin()+width,b.end());b.resize(width);}
   hist.push_back(move(a));a=move(b);
  }
  for(auto&n:a)n.x=(n.x-target)/m;
  sort(a.begin(),a.end());
 }
 void trace(Node n,vector<int>&v){
  for(int i=int(pr.size())-1;i>=0;i--){
   auto&o=acts[i][n.choice];v.insert(v.end(),o.v.begin(),o.v.end());n=hist[i][n.pre];
  }
 }
};
int main(int argc,char**argv){
 width=atoi(argv[1]);cin>>goal;I t=read();Side a,b;a.load();b.load();int k;
 while(cin>>k){Opt o;o.x=read();int n;cin>>o.c>>n;o.v.resize(n);for(int&i:o.v)cin>>i;options[k].push_back(o);}
 a.run();b.run();if(a.a.empty()||b.a.empty())return 0;
 auto os=choices(1,600)[0];unordered_map<L,int> map;map.reserve(width*2);
 for(int i=0;i<int(a.a.size());i++)map.emplace(L(a.a[i].x),i);
 for(auto&o:os)for(auto&n:b.a){
  if(n.c+o.c+a.a[0].c>goal)break;
  I z=t-n.x-o.x;auto it=map.find(L(z));if(it==map.end())continue;
  auto h=a.a[it->second];if(h.x!=z||h.c+n.c+o.c>goal)continue;
  auto v=o.v;a.trace(h,v);b.trace(n,v);sort(v.begin(),v.end());if(unique(v.begin(),v.end())!=v.end())continue;
  for(int x:v)cout<<x<<" ";return 0;
 }
}
