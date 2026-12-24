// Generate the least-cost light choices and alternatives at each large prime.
#include<bits/stdc++.h>
using namespace std;
using L=long long;
const int U=100000000;
int main(int argc,char**argv){
 int D=atoi(argv[1]);vector<L> E;L n;while(cin>>n)E.push_back(n);
 vector<int>P,M;
 for(int i=2;i<=4057;i++){bool ok=true;for(int j=2;j*j<=i;j++)if(i%j==0)ok=false;if(ok)P.push_back(i);}
 for(int a:P)for(int b:P)if(a<b&&b<=113)M.push_back(a*b);
 sort(M.begin(),M.end());
 for(int p:P)if(p>113){
  vector<int> inv(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-p/i*inv[p%i]%p;
  int t=0; for(L x:E)if(x%p==0)t-=inv[x/p%p];
  int m=M.size();vector<int>dp(p*(m+1),5*U),c(m),r(m);dp[0]=0;
  for(int j=0;j<m;j++){
   int x=M[j]*p; c[j]=min<L>(4*U,L(abs(x-D))*U/x);
   r[j]=inv[M[j]%p];if(x<D)r[j]=p-r[j],t+=r[j];
   auto a=dp.data()+p*j;
   for(int i=0;i<p;i++)a[p+i]=min(a[i],a[i>=r[j]?i-r[j]:i+p-r[j]]+c[j]);
  }
  t=(t%p+p)%p;vector<int> base(m);vector<pair<int,int>> alt;
  auto emit=[&](int skip){
   int i=t;cout<<p<<" "<<(skip<0);
   for(int j=m-1;j>=0;j--){
    int x=M[j]*p;auto a=dp.data()+p*j;
    int q=(i+p-r[j])%p;bool flip=(a[i]>a[p+i])^(skip==j);
    int use=(x<D)^flip;
    if(skip<0){
     base[j]=use;
     int d=(flip?a[i]:a[q]+c[j])-a[p+i];
     if(d<U/4)alt.push_back({d,j});
     if(use)cout<<" "<<x;
    }else if(use!=base[j])cout<<" "<<(use?x:-x);
    if(flip)i=q;
   }
   assert(!i);cout<<"\n";
  };emit(-1);sort(alt.begin(),alt.end());for(auto [w,k]:alt)emit(k);
 }
}
