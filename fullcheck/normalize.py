import sys,gzip
for l in (gzip.open(sys.argv[1],'rb') if sys.argv[1].endswith('.gz') else open(sys.argv[1],'rb')):
    h,t=l.split(b' C ')
    c=sorted(map(int,t.split()))
    assert len(c)==int(h.split()[1])==len(set(c))
    print(h.decode(),'C',*c)
