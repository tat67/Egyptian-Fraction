"""Optional read-only upstream retrieval of the dependencies pinned in lake-manifest.json."""
import subprocess, pathlib, json, concurrent.futures
base=pathlib.Path(__file__).resolve().parents[1]
packages=json.loads((base/'lake-manifest.json').read_text())['packages']
def fetch(p):
    path=base/'.lake/packages'/p['name']
    def git(*args):return subprocess.check_output(['git',*args],cwd=path,text=True).strip()
    if not path.exists():
        path.mkdir(parents=True)
        git('init','-q')
        git('remote','add','origin',p['url'])
        git('fetch','-q','--depth=1','origin',p['rev'])
        git('checkout','-q','--detach','FETCH_HEAD')
    assert git('rev-parse','HEAD')==p['rev']
    print(p['name'],p['rev'],flush=True)
with concurrent.futures.ThreadPoolExecutor(5) as ex:
    list(ex.map(fetch,packages))
