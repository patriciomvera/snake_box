from pathlib import Path
import re,zipfile
root=Path('ForkEvidence.lean').read_text()
base=zipfile.ZipFile('banks/Higher-base.zip')
normalize=base.read('Normalize.lean').decode()
# reuse original actual definitions of crossing + Banned; Wedge.projection already exact same result
prefix='''\nnamespace Higher\nopen Wedge\n
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
'''
full=base.read('Full.lean').decode()
prefix+=full[full.index('variable {k'):full.index('def EquivalentTo')]+'\nend Higher\n'
mods=['Tight','Slack','RootBounds','OneLoss','Glued','Phase','Residue','Extend','SixEnds','SixPorts','SixCap','SixClauses','SixAssignment','SixGraph','SixLink','SixPhase','SixPair']
def transform(s):
 s=re.sub(r'^import .*\n','',s,flags=re.M)
 # use Wedge's source-only version of exactly the same path and projection primitives
 for old in ['Q7.Orbit001247','SnakeCut','SnakeOneCrossing','SnakePairPacking','SnakeJointNormal','SnakeForestOrbit']:
  s=re.sub(r'^open ([^\n]*)$',lambda m: 'open '+m.group(1).replace(old,'Wedge') if old in m.group(1) else m.group(0),s,flags=re.M)
 s=s.replace('SnakePairPacking.pack_lt','Wedge.pack_lt').replace('Higher.near','Wedge.near').replace('productAdj,e,col,SnakeCross45Parallel.packedVertex','e,col')
 # multiple unknown names replaced when line starts earlier; add explicit Wedge
 s=re.sub(r'^open(?: Wedge)+', 'open Wedge',s,flags=re.M)
 # Ensure Wedge scope throughout every module
 s=re.sub(r'^(namespace [^\n]+)\n',r'\1\nopen Wedge\n',s,flags=re.M)
 ns=re.search(r'^namespace (\S+)',s,re.M).group(1)
 s=s+'\nend '+ns+'\n'
 return s
out='import ForkEvidence\n'+prefix
for m in mods:out+='\n-- '+m+'\n'+transform(Path('sixrules',m+'.lean').read_text())
out+='\n-- Forty\n'+transform(Path('private/source/tools/Forty.lean').read_text())
out+='\n-- Family\n'+transform(Path('private/source/tools/Family.lean').read_text())
Path('SixRootModel.lean').write_text(out)
