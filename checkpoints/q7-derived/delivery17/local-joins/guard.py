import re,sys
from pathlib import Path
def report(path):
 s=path.read_text()
 assert not re.search('sorryAx|error[:(]',s)
 return [' '.join(m.split()) for m in re.findall(r"'[^']+' depends on axioms: \[[^\]]+\]",s)]
if __name__=='__main__':
 for stem in (['Odd86'] if sys.argv[1]=='odd' else ['SixCheck26','Link87','Reuse89','Six90']):
  r=report(Path(sys.argv[2])/(stem+'.log'))
  assert r and all(a.endswith(('[propext, Classical.choice, Quot.sound]','[propext]')) for a in r)
  assert r==Path(stem+'.audit').read_text().splitlines()
  print(*r,sep='\n')
