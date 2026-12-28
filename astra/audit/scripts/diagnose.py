"""Immutable-source diagnostic build. Each edit is required to match once.
Run extra branch and range checks in a private translation unit only."""
from pathlib import Path
import re,subprocess,hashlib,tempfile,os,sys
base=Path(__file__).resolve().parents[1]
src=base/'cpp/solve_gpt.cpp'
sha=lambda b:hashlib.sha256(b).hexdigest()
original=src.read_bytes()
assert sha(original)=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
s=original.decode()
def change(key,rep):
    global s
    assert s.count(key)==1,(key,s.count(key))
    s=s.replace(key,rep)
def after(key,add):
    change(key,key+'\n    '+add)
def before(key,add):
    change(key,add+'\n    '+key)
counts='''reportCalls reportHit isPrimeCalls inverseCalls starUnsorted starLastNotMax
starSplit starEmpty starSingleton starExtend starPossible starResidueReject starSeenReject starPrimeReject starRecurse
directCalls directPrune directEmpty directStar directPositive directShort directQ visitCalls visitDelta visitEmit visitR visitFull visitBreak visitSkip visitDesc
tailCalls tailPrune tailEmpty tailToDirect tailNegative tailRowCalls tailRowPrune tailRowLeaf tailRowFull
transferCalls transferAccept coreCalls corePrune coreEnd coreNegative coreRowCalls coreRowPrune coreRowLeaf coreRowFull'''.split()
maxima='''largestInverse largestIsPrime largestLcm largestNumerator largestD largestStarVector largestDepth largestS largestCenter largestStarProduct
largestList largestQ largestLowIndex largestDemandSize largestReportTerm'''.split()
stats=counts+maxima+['minDirectNeed','minDirectLast']
after('set<vector<Z>> answers;',r'''
static string decimal(Wide v) {
    if (v<0) return "-"+decimal(-v);
    string z;
    do { z.push_back(char('0'+v%10)); v/=10; } while (v);
    reverse(z.begin(),z.end()); return z;
}
static void raiseMax(Wide& x, Wide y) { if (x<y) x=y; }
static Z '''+', '.join(counts)+''';
static Wide '''+', '.join(maxima)+''';
static Wide minDirectNeed=U,minDirectLast=U;''')
after('bool isPrime(Z p) {','++isPrimeCalls; raiseMax(largestIsPrime,p);')
after('int inverse(int a, int m) {','++inverseCalls; int beforeA=a; check(a>0 && m>=2 && max(a,m)<1000000); raiseMax(largestInverse,max(a,m));')
before('return int((u%m+m)%m);','check((Z(beforeA)*((u%m+m)%m))%m==1);')
after('void report(int count) {','++reportCalls; check(0<=count && count<=L);')
after('Z y=x/gcd(x,Z(D%x));','check(x>=6 && y>0); raiseMax(largestReportTerm,x);')
after('D*=y;','raiseMax(largestLcm,D);')
change('if (numerator==D) check(answers.insert(a).second);','raiseMax(largestNumerator,numerator); if (numerator==D) { ++reportHit; check(answers.insert(a).second); }')
after('++partitions;',r'''
        check(count>=0 && int(v.size())+count==L && !v.empty());
        int peak=0; bool ordered=true;
        for (auto d:v) {
            check(2<=d.p && d.p<low && d.r>0 && d.r<d.p);
            if (d.p<peak) ordered=false;
            peak=max(peak,d.p);
        }
        starUnsorted+=!ordered; starLastNotMax+=(peak!=v.back().p);
        raiseMax(largestStarVector,v.size());''')
after('D*=x.p;','raiseMax(largestD,D);')
after('void split(unsigned mask,int count,int depth) {',r'''
        ++starSplit;
        check(count+popcount(mask)==L && depth>=0 && depth<=int(v.size()));
        raiseMax(largestDepth,depth);
        starEmpty+=!mask;
        starSingleton+=(popcount(mask)==1);''')
after('int count,int depth) {\n        // f/D = fractional part of sum r_p/p, s/D = sum 1/p.',r'''
        ++starExtend;
        check((options&block)==0 && block && ((options|block)&~mask)==0 && f>=0 && f<D);
        check(0<s && s<=Wide(popcount(block))*D && depth<L);
        raiseMax(largestS,s);''')
after('Wide q=s/f;','++starPossible; raiseMax(largestCenter,q);')
before('for (int a=0;a<depth;++a) if (seen[a]==q) good=false;', 'bool wasGood=good; starResidueReject+=!good;')
after('for (int a=0;a<depth;++a) if (seen[a]==q) good=false;','starSeenReject+=wasGood && !good;')
change('if (isPrime(Z(q))) {','if (!isPrime(Z(q))) { ++starPrimeReject; } else { ++starRecurse;')
before('terms[m++]=Z(x);','check(m>=0 && m<L); raiseMax(largestStarProduct,x);')
after('int h=L-count-int(v.size());',r'''
    ++directCalls;
    check(0<=count && count<=L && 0<=low && low<int(prime.size()));
    raiseMax(largestLowIndex,low); raiseMax(largestDemandSize,v.size());
    for (auto d:v) check(d.p<prime[low] && d.p>=2 && 0<d.r && d.r<d.p);''')
change('if (h<0 || need < -L) return;','if (h<0 || need < -L) { ++directPrune; return; }')
change('if (v.empty()) { if (need<=0)','if (v.empty()) { ++directEmpty; if (need<=0)')
change('if (!h) { Stars','if (!h) { ++directStar; Stars')
after('check(need>0);','++directPositive; minDirectNeed=min(minDirectNeed,Wide(need));')
after('Z last=s/need;','minDirectLast=min(minDirectLast,Wide(last));')
change('if (last<prime[low]) return;','if (last<prime[low]) { ++directShort; return; }')
after('int q=prime[a];','++directQ; check(a+1<int(prime.size())); raiseMax(largestQ,q);')
before('auto visit=[&](auto&& self,int start,int m,Z delta,int spare,int r)->void {','raiseMax(largestList,list.size());')
after('auto visit=[&](auto&& self,int start,int m,Z delta,int spare,int r)->void {',r'''
            ++visitCalls;
            check(m>=count && m<=L && start>=0 && start<=int(list.size()) && r>=0 && r<q && spare>=0);
            if (list.size() < 128) {
                int active=0;
                for (auto x:list) active+=x.r!=0;
                check(L-m-active==spare);
            }''')
change('if (delta < -L) return;', 'if (delta < -L) { ++visitDelta; return; }')
after('if (m!=count && spare>=(r!=0)) {','++visitEmit;')
before('if (m==L) return;','visitR+=(m!=count && spare<(r!=0));')
change('if (m==L) return;', 'if (m==L) { ++visitFull; return; }')
after('auto [x,u]=list[i];','check((i<int(v.size()))==(u!=0)); check(0<=u && u<x && 2<=x && x<q);')
change('if (!u && spare<2) break;', 'if (!u && spare<2) { ++visitBreak; break; }')
change('if (cost>spare) continue;', 'if (cost>spare) { ++visitSkip; continue; } ++visitDesc;')
after('void tailRow(int j,int i,int count,int k,Z need,int a,Z slack,int r) {',r'''
    ++tailRowCalls;
    check(n<=j && j<stop && -1<=i && i<j && 0<=count && count<=L && 0<=k && k<=j && 0<=r && r<prime[j] && 0<=a && a<J);''')
change('if (slack<0 || count+k>L || need < -L) return;', 'if (slack<0 || count+k>L || need < -L) { ++tailRowPrune; return; }')
after('if (i<0) {\n        remnant[j]=r;', '++tailRowLeaf;')
after('int newK=k+(v!=0)-(u!=0);','check(newK>=0 && 0<=u && u<x && 0<=v && v<x); tailRowFull+=(count+1+newK>L);')
after('void tail(int j,int count,int k,Z need) {',r'''
    ++tailCalls;
    check(n<=j && j<=stop && 0<=count && count<=L && k>=0 && k<=j);
    int totalActive=0;
    for (int u=0;u<j;++u) {check(0<=remnant[u] && remnant[u]<prime[u]); totalActive+=remnant[u]!=0;}
    check(totalActive==k);
    tailPrune+=(count+k>L || need < -L);''')
after('if (!k) {','++tailEmpty;')
after('if (count+k==L || j==stop) {','++tailToDirect;')
change('if (b<0) return;', 'if (b<0) { ++tailNegative; return; }')
after('Z shift=(yes-no)/2;','++transferCalls;')
after('if (abs(w[i][j]-shift)<=U && abs(w[j][i]+shift)<=U) {','++transferAccept;')
after('void coreRow(const Bound& b,int i,int j,int r,Z slack,int k,int count,Z need) {',r'''
    ++coreRowCalls;
    check(0<=i && i<n && 0<=j && j<=i && 0<=r && r<prime[i] && 0<=count && count<=L && 0<=k && k<=n-1-i);''')
change('if (slack+b.f[i][j][r]<0 || count+k>L) return;', 'if (slack+b.f[i][j][r]<0 || count+k>L) { ++coreRowPrune; return; }')
after('if (!j) {','++coreRowLeaf;')
change('if (count+k==L) return;','if (count+k==L) { ++coreRowFull; return; }')
after('int v=pending[j], u=sub[j][i][v];','check(0<=v && v<prime[j] && 0<=u && u<prime[j]);')
after('void core(int i,Z need,int k,int count) {',r'''
    ++coreCalls;
    check(-1<=i && i<n && 0<=count && count<=L && 0<=k && k<=n-1-i);
    corePrune+=(count+k>L || need < -L);''')
change('if (i<0) { tail(n,count,k,need);', 'if (i<0) { ++coreEnd; tail(n,count,k,need);')
change('if (u<0) return;', 'if (u<0) { ++coreNegative; return; }')
after('prepare(threshold);','check(prime.size()==78498 && prime.back()==999983 && stop==95 && prime[stop]==503 && prime[n]==threshold && n==(threshold==83?22:21));')
after('core(n-1,U,0,0);',r'''
    check(coreCalls==corePrune+coreEnd+coreNodes && coreCalls==1+coreRowLeaf);
    check(tailCalls==tailPrune+tailEmpty+tailNodes && tailCalls==coreEnd+tailRowLeaf);
    check(directCalls==directPrune+directEmpty+directStar+directPositive && directCalls==tailToDirect+visitEmit);
    check(directPositive==directShort+directNodes && directStar==partitions);
    check(starPossible==starResidueReject+starSeenReject+starPrimeReject+starRecurse);
    check(starSplit==partitions+starRecurse && reportHit==Z(answers.size()));
    check(visitCalls==directQ+visitDesc);
    check(coreRowCalls==(coreNodes-coreNegative)+2*(coreRowCalls-coreRowPrune-coreRowLeaf)-coreRowFull);
    check(tailRowCalls==(tailNodes-tailToDirect-tailNegative)+2*(tailRowCalls-tailRowPrune-tailRowLeaf)-tailRowFull);
    '''+'\n    '.join(f'cerr<<"{v} "<<decimal({v})<<"\\n";' for v in stats))
def run():
    cc=os.getenv('CXX','g++')
    flags=['-std=c++20','-O3','-march=native','-D_GLIBCXX_ASSERTIONS','-ftrapv']
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'instrumented.cpp';f.write_text(s)
        exe=Path(tmp)/'trace'
        print('compiler',subprocess.check_output([cc,'--version'],text=True).splitlines()[0],*flags,flush=True)
        print('original',sha(original),'instrumented',sha(f.read_bytes()),flush=True)
        subprocess.run([cc,*flags,f,'-o',exe],check=True)
        for t in (83,79):
            print('threshold',t,flush=True)
            r=subprocess.run([exe,*([] if t==83 else [str(t)])],capture_output=True)
            stderr=r.stderr.decode(errors='replace')
            print(stderr,flush=True)
            assert r.returncode==0
            old=(base/f'logs/release{t}.log').read_text()
            assert re.search(r'Core nodes .*',stderr)[0]==re.search(r'Core nodes .*',old)[0]
            assert r.stdout==(base/'data/astra_subsets.txt').read_bytes()
            print('passed balances, guard assertions and byte comparison',t,len(r.stdout),sha(r.stdout),flush=True)
    assert src.read_bytes()==original
if __name__=='__main__':run()
