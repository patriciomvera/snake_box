import re,sys
from pathlib import Path as P
sys.set_int_max_str_digits(0)
def encode(i,a,b,code):
 if a==i-1:return 4*b+(code<<17)
 if b==i-1:return 1+4*a+(code<<17)
 return 2+4*(a+32768*b)+(code<<32)
def compact(i,pairs):
 c=0
 for t in reversed(range(len(pairs))):c=encode(i+t,*pairs[t],c)
 return c
def change(m):
 n,i,c=map(lambda s:int(s,0),m.groups())
 pairs=[((c>>(30*j))%32768,(c>>(30*j+15))%32768) for j in range(n)]
 return f' {i} (Replay.Compact.unpack {n} {i} {compact(i,pairs)})'
if __name__=='__main__':
 for f in P('private-V36a33-512').glob('Segment*.lean'):
  (P('v')/f.name).write_text('import Compact\n'+re.sub(r'(?<=run )(\d+) a(\d+) (\d+) (0x\w+)',lambda m:m[1]+' a'+m[2]+change(re.match(r'(\d+) (\d+) (0x\w+)',m[1]+' '+m[3]+' '+m[4])),f.read_text()))
