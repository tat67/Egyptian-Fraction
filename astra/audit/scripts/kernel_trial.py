"""Bounded experiment only. No fallback to compiler evaluation or new axioms."""
import resource, subprocess, time, sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
source = """import Audit.Result
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
example : (Audit.Exec.parallel 83 1).length = 643 := by decide +kernel
"""
print(source,flush=True)
cmd=['lake','env','lean','-M','1200','-j1','--stdin']
start=time.monotonic()
print('Command',cmd,flush=True)
try:
    p=subprocess.run(cmd,input=source,text=True,timeout=90,capture_output=True)
    print('exit',p.returncode,p.stdout[:2400],p.stderr[:2400])
    print('kernel certification succeeded' if p.returncode==0 else 'no kernel certification in this trial')
except subprocess.TimeoutExpired as e:
    print('timed out, no certification',e)
print('elapsed seconds',round(time.monotonic()-start,3))
print('max child RSS (KiB)',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
