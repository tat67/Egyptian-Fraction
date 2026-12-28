"""Isolated kernel evaluation attempts. No result is imported as evidence
unless it separately succeeds in a built Lean module and an axiom audit.
Use only with at least 7.5 GiB available, outside running search jobs.
"""
import os,resource,subprocess,sys,time,signal
from pathlib import Path
root=Path(__file__).resolve().parents[1]
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
opts={'control':('Audit.Raw79','Audit.Output.testRows Audit.Output.common79 Audit.Output.rows79 = true'),
      'parallel':('Audit.Result','(Audit.Exec.parallel 83 1).length = 643'),
      'sequential':('Audit.Result','(Audit.Exec.solve 83).length = 643'),
      'frontier':('Audit.SpreadProof','(Audit.Exec.frontier 79).length = 110262'),
      'pending':('Audit.Segments','(Audit.Exec.pending 83 1).1.length = 29880')}
mode=sys.argv[1]
mod,claim=opts[mode]
stmt=f'''import {mod}
set_option maxHeartbeats 16000000
set_option maxRecDepth 60000
theorem numericalTrial : {claim} := by decide +kernel
#print axioms numericalTrial
'''
print(stmt,flush=True)
cmd=['lean','-M','6450','-s','65536','-j1','--stdin']
env=dict(os.environ,LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True,cwd=root).strip())
t=time.monotonic()
print('Command',cmd,'timeout 210s',flush=True)
p=subprocess.Popen(cmd,cwd=root,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
try:
    out,err=p.communicate(stmt,timeout=210)
    print('exit',p.returncode,out[:1700],err[:1700],flush=True)
    print('kernel trial succeeded' if p.returncode==0 else 'no certification from this experiment')
except subprocess.TimeoutExpired:
    os.killpg(p.pid,signal.SIGKILL)
    p.wait()
    print('timed out at 210s, no certification from this experiment')
print('elapsed seconds',round(time.monotonic()-t,3))
print('max child RSS (KiB)',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
