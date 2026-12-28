"""Archive the source, data and logs. Never replace an existing deliverable."""
import pathlib,hashlib,sys,zipfile,os,subprocess
root=pathlib.Path(__file__).resolve().parents[1]
def get_files(base):
    for path in sorted(base.iterdir()):
        if path.name in {'.git','.lake','__pycache__','SHA256SUMS'} or path.is_symlink():continue
        if path.is_dir():yield from get_files(path)
        elif not path.suffix in {'.olean','.ilean','.pyc','.o','.zip'}:yield path
out=root.parent/sys.argv[1]
assert out.suffix=='.zip' and out.parent==root.parent and not out.exists()
h=lambda b:hashlib.sha256(b).hexdigest()
rows=[]
with zipfile.ZipFile(out,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for p in get_files(root):
        rel=p.relative_to(root).as_posix()
        b=p.read_bytes()
        z.writestr("audit/"+rel,b)
        rows.append(f"{h(b)}  {rel}\n")
    z.writestr("audit/SHA256SUMS","".join(rows))
with zipfile.ZipFile(out) as z:
    assert z.testzip()==None and len(set(z.namelist()))==len(z.namelist())
    for row in z.read("audit/SHA256SUMS").decode().splitlines():
        dig,name=row.split("  ",1)
        assert h(z.read("audit/"+name))==dig
print(out,out.stat().st_size,h(out.read_bytes()),len(rows),'files plus SHA256SUMS')
