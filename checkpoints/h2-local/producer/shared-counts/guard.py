"""Run only an isolated foreground probe. The original audit has its own session."""
import sys,time,resource,os,subprocess,signal
from pathlib import Path
def free():
    m=dict(line.split() for line in Path('/sys/fs/cgroup/memory.stat').read_text().splitlines())
    cap=Path('/sys/fs/cgroup/memory.max').read_text().strip()
    return int(cap)-sum(int(m[k]) for k in ('anon','shmem','kernel')) if cap.isdigit() else int(1e18)
assert free()>1350000000, 'memory guard'
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
os.nice(19)
start=time.monotonic()
proc=subprocess.Popen(sys.argv[2:],start_new_session=True)
try:
    while proc.poll() is None:
        if free()<950000000 or time.monotonic()-start>int(sys.argv[1]):
            print('isolated probe guard',flush=True)
            # tools/check.sh uses GNU timeout, which creates its own group.
            # Signal only groups inside this new and still live probe session.
            groups={proc.pid}
            for entry in Path('/proc').glob('[0-9]*'):
                try:
                    pid=int(entry.name)
                    if os.getsid(pid)==proc.pid:
                        groups.add(os.getpgid(pid))
                except (ProcessLookupError,PermissionError):
                    pass
            for group in sorted(groups,reverse=True):
                try:
                    os.killpg(group,signal.SIGTERM)
                except ProcessLookupError:
                    pass
            break
        time.sleep(.07)
finally:
    print('exit',proc.wait(),'seconds',round(time.monotonic()-start,2),'rssKiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
sys.exit(proc.returncode)
