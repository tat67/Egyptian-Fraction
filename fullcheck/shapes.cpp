// Independent completion check. Reconstruct residues from the missing rational;
// enumerate extra leaves in increasing order, with exact integer brackets in units of 1/D.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using I=__int128_t;
constexpr int m=21;
int s[m]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73};
long long ties=0,positive=0,negative=0;
int d[m],need[m],core[60],len,K;
I D=1, price[5500],one[m][75],multi[m][50],base[m],z,edge;
long long runs=0,passed[3]={},plain=0,seen=0,nactive=0;
bool has;
bool prime(int n){for(int j=2;j*j<=n;j++)if(n%j==0)return false;return n>1;}
void emit(int b){
 cout<<seen<<" "<<b;
 for(int i=0;i<m;i++)if(d[i])cout<<" "<<s[i]<<":"<<d[i];
 cout<<"\n";
}
void extra(int first,int spare,I top){
 if((d[0]&1)==(need[0]!=0)){
  for(int b=0;b<=spare;b++){
   ++runs;
   I gap=top+b*edge-z;
   if(gap<0)continue;
   // Every ceil adds < 1 in units of 1/D. Fail closed if the brackets overlap.
   if(gap<K){
    mpq_class delta(b,79*83);delta.canonicalize();delta-=1;
    for(int j=0;j<len;j++)delta+=mpq_class(1,core[j]);
    for(int i=0;i<m;i++){
     int remain=d[i];
     for(int v=79;remain;v++)if(prime(v)&&(d[i]!=1||v%s[i]==need[i])){
      delta+=mpq_class(1,s[i]*v);--remain;
     }
    }
    delta.canonicalize();
    if(delta<0){negative++;continue;}
    if(delta==0)ties++;else positive++;
   }
   assert(b<=2);
   ++passed[b];has=true;emit(b);
  }
 }
 if(!spare)return;
 for(int i=first;i<m;i++){
  int old=d[i];
  for(int n=2;n<=spare+old;n++){
   d[i]=n;
   extra(i+1,spare+old-n,top-base[i]+multi[i][n]);
  }
  d[i]=old;
 }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);
 cin.tie(nullptr);assert(argc==2);K=atoi(argv[1]);assert(K==47||K==48);
 for(int p:s)D*=p;
 for(int p:s)for(int q:s)if(q>p)price[p*q]=D/(p*q);
 edge=(D+79*83-1)/(79*83);
 for(int i=0;i<m;i++){
  int p=s[i],r=0,missing=p-1;
  for(int v=79;r<K||missing;v++)if(prime(v)){
   int a=p*v;
   I hi=(D+a-1)/a;
   if(r<K){multi[i][r+1]=multi[i][r]+hi;r++;}
   if(!one[i][v%p]){one[i][v%p]=hi;missing--;}
  }
 }
 string line;
 while(getline(cin,line)){
  seen++; istringstream in(line);
  string token;int count;
  in>>token>>len>>count>>token;
  assert(in && len>0 && len+count<=K);
  map<int,int> U;
  for(int j=0;j<count;j++){int q,r;char c;in>>q>>c>>r;assert(c==':');U[q]=r;}
  in>>token;assert(token=="C");
  z=D;
  for(int j=0;j<len;j++){int n;in>>n;assert(in&&n>0&&n<5500&&price[n]);core[j]=n;z-=price[n];}
  assert(!(in>>token));
  sort(core,core+len);assert(adjacent_find(core,core+len)==core+len);
  assert(z>=0);
  int used=0;I top=0;
  for(int i=0;i<m;i++){
   int p=s[i],r=int(z%p),v=int((D/p)%p);
   // q is unsatisfied iff q does not divide z. A unique partner P then satisfies P*z = D/q mod q.
   need[i]=0;
   if(r){
    assert(U.count(p)==1 && (U[p]*v+r)%p==0);
    for(int x=1;x<p;x++)if(x*r%p==v)need[i]=x;
    assert(need[i]);
   }
   used+=d[i]=(r!=0);base[i]=one[i][need[i]];top+=base[i];
  }
  assert(used==count);
  if(!used){assert(z==0);++plain;emit(-1);continue;}
  has=false;
  extra(0,K-len-used,top);
  nactive+=has;
 }
 assert(cin.eof());
 cerr<<"cores "<<seen<<" plain "<<plain<<" tested "<<runs<<" active "<<nactive<<" shapes "<<passed[0]<<" "<<passed[1]<<" "<<passed[2]<<" exact ties "<<ties<<" exact positive "<<positive<<" exact negative "<<negative<<"\n";
}
