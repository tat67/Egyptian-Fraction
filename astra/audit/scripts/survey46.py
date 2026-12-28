"""Explore the size of a possible proof on 46 terms without changing solve_gpt.cpp."""
from pathlib import Path
import subprocess, tempfile, hashlib,sys
base=Path(__file__).resolve().parents[1]
src=(base/'cpp/solve_gpt.cpp').read_bytes()
assert hashlib.sha256(src).hexdigest()=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
text=src.decode().replace('constexpr int L = 48;', 'constexpr int L = 46;')
text=text.replace('constexpr int N = 22, M = 83','constexpr int N = 36, M = 157')
text=text.replace('check(threshold==83 || threshold==79);', 'check(threshold>=73 && threshold<=151);')
text=text.replace('Z coreNodes,', 'Z rowCalls, leaves, freq[N];\nZ coreNodes,')
text=text.replace('if (slack+b.f[i][j][r]<0', '++rowCalls; if (slack+b.f[i][j][r]<0')
text=text.replace('if (i<0) { tail(n,', '''if (i<0) { ++leaves;
        if(prime[n]==83 || leaves<=3) {
            cout<<prime[n]<<" "<<count<<" "<<k<<" "<<need<<" ";
            for(int j=0;j<n;++j) if(remnant[j]) cout<<prime[j]<<":"<<remnant[j]<<",";
            cout<<"\\n";
        }
        tail(n,''')
text=text.replace('++coreNodes;', '++coreNodes; ++freq[i];')
text=text.replace('core(n-1,U,0,0);', '''core(n-1,U,0,0);
    cerr<<"Cap 46, threshold "<<prime[n]<<", row calls "<<rowCalls<<", core leaves "<<leaves<<"\\n";
    for (int i=n-1; i>=0;--i) cerr<<prime[i]<<":"<<freq[i]<<" ";
    cerr<<"\\n";''')
print('Copy SHA-256', hashlib.sha256(text.encode()).hexdigest(),flush=True)
with tempfile.TemporaryDirectory() as wd:
    exe=Path(wd)/'cost'
    subprocess.run(['g++','-x','c++','-std=c++20','-O3','-march=native','-','-o',exe],input=text.encode(),check=True)
    for t in [73,83,89,97,103,113,127,137,149]:
        subprocess.run([exe,str(t)],check=True)
