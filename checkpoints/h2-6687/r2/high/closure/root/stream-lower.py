"""Restore only selected archive members to a private transient stage.

The 106 files have never been removed from the recovered-c4 archives.
For every stream record, check the original .ltar pin and the extracted bytes,
then submit the immutable packet to the same native reader used by ApiSix.
"""
from pathlib import Path as P
import os, sys, tempfile, subprocess as sp, time, hashlib

here=P(__file__).resolve().parent
native=P(os.environ['READER_ROOT']).resolve()
sys.path.insert(0,str(native))
import streambank as sb

top=P(sys.argv[1]).resolve()
bank=P(sys.argv[2]).resolve()
saved=top/'recovered-c4'
original={m:h for h,m in map(str.split,(saved/'SHA256SUMS').read_text().splitlines())}
schedule=[(m,int(n),h) for m,n,h in map(str.split,(here/'park106.tsv').read_text().splitlines())]
assert len(schedule)==106 and sum(n for _,n,_ in schedule)==2465308024
leantar=sb._leantar(top.parent)
out=here/'ApiLower.olean'
assert not out.exists()
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix='q7-private-stage-',dir=bank) as scratch:
    temp=P(scratch)
    env=dict(os.environ, LEAN_PATH=scratch+':'+os.environ['LEAN_PATH'],Q7_STAGE=scratch)
    worker=sp.Popen([native/'read-public','ApiLower.lean',out],cwd=here,env=env,
                    stdin=sp.PIPE,stdout=sp.PIPE,text=True)
    try:
        for i,(m,n,h) in enumerate(schedule,1):
            pin=m+'.ltar'
            raw=sb._check((saved/pin).read_bytes(),original[pin],pin)
            obj=sb._check(sb._unpack(leantar,temp,m,raw),h,m,n)
            path=temp/(m+'.olean')
            with path.open('xb') as f:f.write(obj)
            with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h
            worker.stdin.write(f'{m} {path}\n')
            worker.stdin.flush()
            response=worker.stdout.readline().strip()
            if response!='read '+m:
                raise ValueError((m,response,worker.poll()))
            # Only this freshly generated scratch copy, after a successful
            # import and byte-checked park, can be released. Keep all sources,
            # prior objects, the other 299 extracted C4 packets and archives.
            (temp/m).mkdir()
            path.unlink()
            if i%20==0 or i==len(schedule):
                print(f'{time.monotonic()-start:.1f} Imported {i} / {len(schedule)} {m}',flush=True)
        worker.stdin.write('end\n')
        worker.stdin.flush()
    finally:
        worker.stdin.close()
        for line in worker.stdout:print(line,end='',flush=True)
        status=worker.wait()
    if status or not out.is_file():raise ValueError(('reader failed',status))
