// dumpU.cpp -- print the candidate set U for (target, K): one integer per line.  usage: dumpU a/b K
#include "core.h"
int main(int argc,char** argv){
    if(argc<3) return 1; i64 ta=0,tb=1; { std::string t=argv[1]; size_t s=t.find('/'); ta=atoll(t.c_str()); if(s!=std::string::npos) tb=atoll(t.c_str()+s+1); }
    int rc=setupProblem(ta,tb,atoi(argv[2])); if(rc){ fprintf(stderr,"rc=%d\n",rc); return 2; }
    for(int x=1;x<=K;++x) if(adm[x]) printf("%d\n",x);
    return 0;
}
