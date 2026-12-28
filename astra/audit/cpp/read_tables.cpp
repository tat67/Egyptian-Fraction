// Read the original implementation as a translation unit. Do not run its main.
#define main original_semiprime_program
#include "solve_gpt.cpp"
#undef main

static void row(const char* key, int p, const Z* z) {
    cout << key;
    for (int r=0;r<p;++r) cout << " " << (z ? z[r] : 0);
    cout << "\n";
}
static void dump_offer(int i,int a,bool coreMode) {
    const int q=prime[i];
    cout << (coreMode?"CORE ":"TAIL ") << q << " " << price[a] << "\n";
    auto* b=coreMode?&bounds[i][a]:nullptr;
    for (int j=0;j<(coreMode?n:i+1);++j) {
        const int p=prime[j];
        cout << "H " << p;
        auto* r=coreMode ? (j<=i ? b->f[j][i+1] : suffix[n][j][a].data())
                         : (j<i ? suffix[i][j][a].data() : nullptr);
        row("",p,r);
    }
    for (int j=i-1;j>=0;--j) {
        const int p=prime[j];
        const Z u=upper(p*q);
        cout << "M " << p << " " << q << " " << p*q << " " << u << " " << u-price[a]
             << " " << inv[j][i] << " " << inv[i][j] << "\n";
        row("OP",p,coreMode?b->f[j][i+1]:suffix[i][j][a].data());
        row("OQ",q,coreMode?b->f[i][j+1]:nullptr);
        row("NP",p,coreMode?b->f[j][i]:suffix[i+1][j][a].data());
        row("NQ",q,coreMode?b->f[i][j]:nullptr);
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    const int t=argc==1?83:stoi(argv[1]);
    check(t==79 || t==83);
    prepare(t);
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        value[i][j]=upper(prime[i]*prime[j]);
        for (int r=0;r<prime[i];++r)
            sub[i][j][r]=(r+prime[i]-inv[i][j])%prime[i];
    }
    for (int i=0;i<n;++i) for (int a=0;a<K;++a) bounds[i][a].build(i+1,a);

    for (int p:prime) cout << "P " << p << "\n";
    for (int i=0;i<stop;++i) {
        int p=prime[i];
        cout << "I " << p;
        for (int j=0;j<stop;++j) cout << " " << inv[i][j];
        cout << "\n";
        for (int a=0;a<J;++a) for (int j=stop;j>i;--j) {
            cout << "S " << p << " " << price[a] << " " << prime[j];
            row("",p,suffix[j][i][a].data());
        }
    }
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        cout << "D " << prime[i] << " " << prime[j] << " " << value[i][j];
        for (int r=0;r<prime[i];++r) cout << " " << sub[i][j][r];
        cout << "\n";
    }
    for (int i=n-1;i>=0;--i) for (int a=0;a<K;++a) {
        const auto& b=bounds[i][a];
        for (int j=0;j<=i;++j) {
            cout << "W " << prime[i] << " " << price[a] << " " << prime[j];
            for (int k=0;k<=i;++k) cout << " " << b.w[j][k];
            cout << "\n";
            for (int k=0;k<=i+1;++k) {
                cout << "F " << prime[i] << " " << price[a] << " " << prime[j] << " " << k;
                row("",prime[j],b.f[j][k]);
            }
        }
        dump_offer(i,a,true);
    }
    for (int i=n;i<stop;++i) for (int a=0;a<J;++a) dump_offer(i,a,false);
}
