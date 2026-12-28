"""Cost estimate only. Generate a private instrumented copy, keeping the source unchanged."""
from pathlib import Path
import subprocess, tempfile, hashlib,sys
base=Path(__file__).resolve().parents[1]
src=(base/'cpp/solve_gpt.cpp').read_bytes()
assert hashlib.sha256(src).hexdigest()=='a96943460852f9139f1b35e4ca1fcabf9e3c77f68d4d8846ba1afcafd7f20da7'
text=src.decode().replace('constexpr int L = 48;', 'constexpr int L = 46;')
text=text.replace('Z coreNodes,', 'Z rowCalls, leaves, freq[N];\nZ coreNodes,')
text=text.replace('if (slack+b.f[i][j][r]<0', '++rowCalls; if (slack+b.f[i][j][r]<0')
text=text.replace('if (i<0) { tail(n,', 'if (i<0) { ++leaves;tail(n,')
text=text.replace('++coreNodes;', '++coreNodes; ++freq[i];')
text=text.replace('core(n-1,U,0,0);', '''core(n-1,U,0,0);
    cerr<<"Cap 46. Row calls "<<rowCalls<<", core leaves "<<leaves<<"\\n";
    for (int i=n-1; i>=0;--i) cerr<<prime[i]<<":"<<freq[i]<<" ";
    cerr<<"\\n";''')
print('Copy SHA-256', hashlib.sha256(text.encode()).hexdigest(),flush=True)
with tempfile.TemporaryDirectory() as wd:
    exe=Path(wd)/'cost'
    subprocess.run(['g++','-x','c++','-std=c++20','-O3','-march=native','-','-o',exe],input=text.encode(),check=True)
    subprocess.run([exe,'83'],check=True)
    subprocess.run([exe,'79'],check=True)
