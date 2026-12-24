import sys,json
from pathlib import Path as P
def stats(id):
 lines=P('c3-'+str(id)+'.txt').read_text().splitlines()
 s=[l.split() for l in lines if l.startswith('SAMPLE ')]
 t=0;pr='';entries=[]
 for _,sec,mem,mx,anon,peak,names in s:
  if names=='-':continue
  entries.append((int(sec)-t,int(mx),int(anon),names))
  t=int(sec);pr=names
 print(id,lines[-1],len(entries),'cgroup peak MiB',s[-1][5],'slowest windows',sorted(entries,reverse=True)[:2],'peak samples',sorted(entries,key=lambda v:v[1],reverse=True)[:2])
if __name__=='__main__':
 for id in sys.argv[1:]:stats(id)
