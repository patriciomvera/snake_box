"""Diagnostic-only alternative to actual v5 guard: same strict 27GiB limit; no raised envelope."""
import json,os,pathlib,signal,subprocess,sys,time
C=pathlib.Path('/sys/fs/cgroup')
GIB=2**30
def intfile(p):
 try:
  x=p.read_text().strip();return int(x) if x.isdigit() else x
 except OSError:return None
def keyvals(p):
 try:return {s.split()[0]:int(s.split()[1]) for s in p.read_text().splitlines() if len(s.split())>=2 and s.split()[1].isdigit()}
 except OSError:return {}
def proc_status(pid):
 try:
  r=pathlib.Path('/proc')/str(pid);status=r.joinpath('status').read_text().splitlines()
  data={line.split(':',1)[0]:line.split(':',1)[1].strip() for line in status if ':' in line}
  return {'pid':pid,'ppid':int(data['PPid']),'rssKiB':int(data.get('VmRSS','0').split()[0]),'hwmKiB':int(data.get('VmHWM','0').split()[0])}
 except (OSError,KeyError,ValueError):return None
def cgroup(pid):
 try:return (pathlib.Path('/proc')/str(pid)/'cgroup').read_text().strip()
 except OSError:return None
def proc_tree(root):
 rows=[x for p in pathlib.Path('/proc').iterdir() if p.name.isdigit() and (x:=proc_status(int(p.name))) is not None]
 ids={root};changed=True
 while changed:
  new={r['pid'] for r in rows if r['ppid'] in ids};changed=not new<=ids;ids|=new
 rows=[r for r in rows if r['pid'] in ids]
 for r in rows:
  try:
   t=(pathlib.Path('/proc')/str(r['pid'])/'smaps_rollup').read_text().splitlines()
   r['pssKiB']=int(next(s.split()[1] for s in t if s.startswith('Pss:')))
  except (OSError,StopIteration,ValueError):r['pssKiB']=None
 return rows
def telemetry(child,label):
 stat=keyvals(C/'memory.stat');events=keyvals(C/'memory.events');mem=keyvals(pathlib.Path('/proc/meminfo'))
 current=intfile(C/'memory.current');maximum=intfile(C/'memory.max');peak=intfile(C/'memory.peak')
 ps=proc_tree(child);pids=[]
 try:pids=[int(x) for x in (C/'cgroup.procs').read_text().split()]
 except OSError:pass
 # Sum RSS may double count shared pages; PSS incomplete if permission/race. Both diagnostic only.
 return {'event':label,'time':time.time(),'hostTotalBytes':mem.get('MemTotal:',0)*1024,'hostAvailableBytes':mem.get('MemAvailable:',0)*1024,'cgroupCurrentBytes':current,'cgroupMaxBytes':maximum,'cgroupPeakBytes':peak,'selfCgroup':cgroup(os.getpid()),'childCgroup':cgroup(child),'selfListedInCgroupProcs':os.getpid() in pids,'childListedInCgroupProcs':child in pids,'directCgroupProcesses':len(pids),'treeRSSKiB':sum(r['rssKiB'] for r in ps),'treePSSKiBPartial':sum(r['pssKiB'] or 0 for r in ps),'treePSSComplete':all(r['pssKiB'] is not None for r in ps),'treeProcessCount':len(ps),'cgroupAnonBytes':stat.get('anon'),'cgroupFileBytes':stat.get('file'),'inactiveFileBytes':stat.get('inactive_file'),'activeFileBytes':stat.get('active_file'),'workingSetProxyBytes':max(0,current-stat['inactive_file']) if isinstance(current,int) and 'inactive_file' in stat else None,'memoryEvents':events}
def emit(d):print('Q7_NATIVE_DIAGNOSTIC',json.dumps(d,separators=(',',':')),flush=True)
mem=keyvals(pathlib.Path('/proc/meminfo'));assert mem['MemTotal:']*1024>=29*GIB and mem['MemAvailable:']*1024>=24*GIB
# Keep existing cap. If cgroup isn't demonstrably current process differential, refuse rather than guessing.
assert os.getpid() in [int(x) for x in (C/'cgroup.procs').read_text().split()], 'memory.current cgroup scope does not list guard process'
assert isinstance(intfile(C/'memory.current'),int)
limit=intfile(C/'memory.max')
assert isinstance(limit,int) and 29*GIB<=limit<=34*GIB, f'not demonstrably isolated native 32G cgroup: {limit}'
assert cgroup(os.getpid()), 'missing self cgroup scope' 
oom_before=keyvals(C/'memory.events')
assert oom_before, 'missing cgroup OOM event counters'
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
last=0;peak_rss=0;peak_current=0;peak_pss=0
try:
 while p.poll() is None:
  mem=keyvals(pathlib.Path('/proc/meminfo'));avail=mem['MemAvailable:']*1024
  current=intfile(C/'memory.current');assert isinstance(current,int)
  child_in_scope=p.pid in [int(x) for x in (C/'cgroup.procs').read_text().split()] and cgroup(p.pid)==cgroup(os.getpid())
  if not child_in_scope and p.poll() is not None:break
  assert child_in_scope, 'child not in verified memory cgroup'
  stop=avail<2*GIB or current>27*GIB
  if stop or time.monotonic()-last>=15:
   d=telemetry(p.pid,'stop' if stop else 'sample');emit(d);last=time.monotonic();peak_rss=max(peak_rss,d['treeRSSKiB']);peak_current=max(peak_current,current);peak_pss=max(peak_pss,d['treePSSKiBPartial'])
  if stop:
   print('Q7_NATIVE_MEMORY_GUARD_STOP_SAME_LIMIT',avail,current,flush=True)
   os.killpg(p.pid,signal.SIGTERM)
   try:p.wait(timeout=20)
   except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
   sys.exit(137)
  time.sleep(1)
finally:
 if p.poll() is None:
  os.killpg(p.pid,signal.SIGTERM)
  try:p.wait(timeout=20)
  except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
 emit({'event':'final','peakSampledTreeRSSKiB':peak_rss,'peakSampledTreePSSKiBPartial':peak_pss,'memoryEventsBefore':oom_before,'peakSampledCgroupBytes':peak_current,'exit':p.poll(),'memoryEvents':keyvals(C/'memory.events')})
sys.exit(p.returncode)
