import os,sys,time,signal,pathlib,subprocess
def readmem():
 d={x.split(':')[0]:int(x.split()[1]) for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.startswith(('MemTotal:', 'MemAvailable:'))}
 return d['MemTotal']*1024,d['MemAvailable']*1024
total,avail=readmem();assert total>=29*2**30 and avail>=24*2**30,(total,avail)
print("Q7_NATIVE_MEMORY",total,avail,flush=True)
cgroup=pathlib.Path('/sys/fs/cgroup/memory.current')
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
while p.poll() is None:
 total,avail=readmem()
 current=int(cgroup.read_text()) if cgroup.exists() else 0
 if avail<2*2**30 or current>27*2**30:
  print("Q7_NATIVE_MEMORY_GUARD_STOP",avail,current,flush=True);os.killpg(p.pid,signal.SIGTERM);p.wait(timeout=20);sys.exit(137)
 time.sleep(1)
sys.exit(p.returncode)
