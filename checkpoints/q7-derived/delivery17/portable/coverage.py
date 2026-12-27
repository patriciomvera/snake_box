from pathlib import Path
from zipfile import ZipFile
import re,ast,sys,json,subprocess,os
here=Path(__file__).resolve().parent
out=here.parents[4]/"private-blocks/guard433"
os.environ.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1",LEAN_PATH=str(out))
arc=here.parents[5]/"Pruebas Lean"
z=ZipFile(next(arc.rglob('Q7-four-A.zip')))
q=ZipFile(next(arc.rglob('Q7-coverage-22-24.zip')))
from hashlib import sha256
assert sha256(Path(z.filename).read_bytes()).hexdigest()=='4dc94b68f7743462a410c71de5fe1aac1259598fea075d6263887ac6d49e769f'
assert sha256(Path(q.filename).read_bytes()).hexdigest()=='7c3dc40a8d13c7df5d0d7d5d15a4cbaf897ace3f76f6be48af8da5300067edf8'
def get(f):
    return (z if f in z.namelist() else q).read(f).decode()
a=(here/"Bridge4221.lean").read_text(encoding="utf8")
w=(here.parent/"local-joins/SixCheck26.lean").read_text(encoding="utf8").splitlines()
o=get("OddList.lean")
normal=get("Normal.lean")
cut=get("Cuts.lean")
allcov=get("AllCover.lean")
def section(s,start,end):
    return s[s.index(start):s.index(end,s.index(start))]
def scoped(s):
    s=re.sub(r'^set_option .*(?<! in)\n','',s,flags=re.M)
    return re.sub(r'(?m)^(?=(?:private )?theorem )', 'set_option maxHeartbeats 12000000 in\nset_option maxRecDepth 16000 in\n',s)
base=('\n'.join(w[77:182]+w[815:842])+'\n').split('theorem transport')[0]+'\nend Wedge\n'
base+='namespace Nine\n'+section(a,'def adjacent','def mult')+section(a,'abbrev Path','theorem bridge (').rsplit('set_option maxHeartbeats',1)[0]
base+=section(cut,'def color','def surplus')+section(cut,'def apart','def keep')
base+=section(normal,'def rows','theorem normal')+section(o,'def oddTest','#print axioms checkedRaw')
base+=section(allcov,'theorem tripleBound','theorem oddAdmissible')+'\nend Nine\n'
base=scoped(base)
def check(stem,imports,body):
    target=out/(stem+'.lean')
    src=imports+body
    if target.exists() and target.read_bytes()==src.encode() and (out/(stem+'.olean')).exists() and (out/(stem+'.olean')).stat().st_mtime>target.stat().st_mtime:
        return
    target.write_bytes(src.encode())
    run=subprocess.run(["lean","-j1","-s65536","-o",stem+".olean",target.name],cwd=out,capture_output=True,encoding="utf8")
    msg=run.stdout+run.stderr
    (out/(stem+".log")).write_bytes(msg.encode())
    print(stem,run.returncode,[l[:140] for l in msg.splitlines() if 'error' in l][:12],flush=True)
    assert not run.returncode
check('NineBase','import Std\n',base)

rows=ast.literal_eval(re.search(r'def oddRows .*? := (.*)',o)[1])
perm={}
for t in get('Routes.lean').split('theorem hit')[1:]:
    u=ast.literal_eval(re.search(r'Excluded (\[.*?\])',t)[1])
    p=ast.literal_eval(re.search(r'let p.*?(\[.*?\])',t)[1])
    inv=ast.literal_eval(re.search(r'let q.*?(\[.*?\])',t)[1])
    trans=int(re.search(r'\) (\d+) (?:false|true) _',t)[1])
    tgt=ast.literal_eval(re.search(r'donors (\[.*?\])',t)[1])
    assert sorted(sum(((y>>j)&1)<<i for i,j in enumerate(p))^trans for y in u)==sorted(tgt)
    perm[tuple(u)]=f"({u}, {p}, {inv}, {trans})"
assert len(perm)==len(rows)==108
routes="""namespace Nine
def targets : List (List Nat) := [[0,18,36,56],[0,54,6,56],[0,3,36,56],[0,39,6,56],[0,34,36,56],[0,20,36,56],[0,6,36,56],[0,5,6,56],[0,17,33,62]]
abbrev Cert := List Nat × List (Fin 6) × List (Fin 6) × Nat
def certs : List Cert := [
"""+",\n".join(perm[tuple(row)] for row in rows)+"""]
def r (c : Cert) (i : Fin 6) : Fin 6 := c.2.1[i.val]!
def t (c : Cert) (i : Fin 6) : Fin 6 := c.2.2.1[i.val]!
def shift (c : Cert) (i : Fin 6) := c.2.2.2.testBit (t c i).val
def move (c : Cert) (x : Wedge.Word 6) (i : Fin 6) := shift c (r c i) != x (r c i)
def image (c : Cert) (x : Nat) := Wedge.pack (move c (fun i => x.testBit i.val))
def dest (c : Cert) := c.1.map (image c)
def valid (c : Cert) := decide (∀ i, t c (r c i) = i) && decide (∀ i, r c (t c i) = i) &&
  targets.any (fun l => (l.all (dest c).contains && (dest c).all l.contains))
theorem tables : certs.map Prod.fst = oddRows ∧ certs.all valid = true := by decide +kernel

def idx (x : Wedge.Word 6) : Fin 64 := ⟨Wedge.pack x, Wedge.pack_lt x⟩
theorem link (p v x y : Wedge.Word 6)
    (u : [Wedge.pack p,Wedge.pack y,Wedge.pack x,Wedge.pack v] ∈ oddRows) :
    ∃ g : Wedge.Word 6 → Fin 64, Function.Injective g ∧
      (∀ i j, adjacent (g i).val (g j).val ↔ Wedge.wordAdj i j) ∧
      ∃ l ∈ targets, ∀ w, w ∈ [(g p).val,(g v).val,(g x).val,(g y).val] ↔ w ∈ l := by
  rw [← tables.1] at u
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp u
  have h := List.all_eq_true.mp tables.2 c hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,hl,he⟩ := List.any_eq_true.mp h.2
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at he
  have iso := Wedge.isometry (shift c) (r c) (t c) h.1.1 h.1.2
  let g := fun z => idx (move c z)
  refine ⟨g,fun i j e => (iso.1 i j).mp (Wedge.pack_injective (congrArg Fin.val e)), ?_,l,hl,?_⟩
  · intro i j
    exact (Wedge.adj_pack (move c i) (move c j)).trans (iso.2 i j)
  have act (z : Wedge.Word 6) : image c (Wedge.pack z) = (g z).val := by
    have eqb : (fun i : Fin 6 => (Wedge.pack z).testBit i.val) = z := by funext i; exact Wedge.pack_bit z i
    unfold image
    rw [eqb]
    rfl
  intro w
  rw [show w ∈ l ↔ w ∈ dest c from ⟨he.1 w, he.2 w⟩,dest,eq]
  simp only [List.map_cons,List.map_nil,act,List.mem_cons,List.not_mem_nil,or_false]
  omega
end Nine
"""
routes=scoped(routes)
check('NineRoutes','import NineBase\n',routes)

admission="""namespace Nine

theorem separate {z : Path} (ord : Good z) (i j : Fin 52)
    (sideEq : (z i).1 = (z j).1) (far : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    apart (col z i) (col z j) := by
  simp only [apart,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  constructor
  · intro e
    have h := ord.1 (Prod.ext sideEq (Fin.ext e))
    omega
  · apply Bool.eq_false_iff.mpr
    intro a
    have b := (ord.2 i j).mp (Or.inl ⟨sideEq,a⟩)
    omega

theorem listedWords (v x y : Wedge.Word 6)
    (sorted : ∀ i j, i < j → digit (y i) (x i) (v i) ≤ digit (y j) (x j) (v j)) :
    [0,Wedge.pack y,Wedge.pack x,Wedge.pack v] ∈ (rows 6 0).map readRow := by
  let r := List.ofFn fun i => digit (y i) (x i) (v i)
  have hp : r.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [r,List.length_ofFn] at hi hj
    simp only [r,List.getElem_ofFn]
    exact sorted _ _ ij
  have mem := listed r 0 hp (by simp) (by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have aux : ∀ a b c, digit a b c < 8 := by decide
    exact aux _ _ _)
  rw [show r.length = 6 from List.length_ofFn] at mem
  refine List.mem_map.mpr ⟨r,mem,?_⟩
  have bits : ∀ a b c, (digit a b c).testBit 0 = a ∧
      (digit a b c).testBit 1 = b ∧ (digit a b c).testBit 2 = c := by decide
  have e0 : r.map (·.testBit 0) = List.ofFn y := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).1
  have e1 : r.map (·.testBit 1) = List.ofFn x := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).2.1
  have e2 : r.map (·.testBit 2) = List.ofFn v := by
    rw [List.map_ofFn]; congr 1; funext i; exact (bits _ _ _).2.2
  unfold readRow value
  rw [e0,e1,e2]
  rfl

theorem admitRow (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (bd : (b+d)%2=1)
    (v x y : Nat) (eq : Ports p a b c d e len = [0,v,x,y]) :
    oddTest [0,y,x,v] ∧ trim [0,y,x,v] := by
"""
odd=allcov.split("theorem oddAdmissible")[1]
admission=admission+section(odd,"  let i : Fin 52","  have sep :")+"""
  have s1 := separate ord i l (si.trans sl.symm) (by simp only [i,l];omega)
  have s2 := separate ord i k (si.trans sk.symm) (by simp only [i,k];omega)
  have s3 := separate ord i j (si.trans sj.symm) (by simp only [i,j];omega)
  have s4 := separate ord l k (sl.trans sk.symm) (by simp only [l,k];omega)
  have s5 := separate ord l j (sl.trans sj.symm) (by simp only [l,j];omega)
  have s6 := separate ord k j (sk.trans sj.symm) (by simp only [k,j];omega)
  have ee := eq
  change [col p i,col p j,col p k,col p l] = _ at ee
  simp only [List.cons.injEq,and_true] at ee
  simp only [ee.1,ee.2.1,ee.2.2.1,ee.2.2.2] at par s1 s2 s3 s4 s5 s6
  constructor
  · simp only [oddTest,Bool.and_eq_true,bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨s1,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,?_⟩
    revert par
    cases odd6 0 <;> cases odd6 v <;> cases odd6 x <;> cases odd6 y <;> decide
"""+section(odd,"  have h : Trace","theorem oddCover")+"\nend Nine\n"
admission=scoped(admission)
check("NineAdmit","import NineBase\n",admission)

target=(out.parent/"42242/target.lean").read_text(encoding="utf8")
name=target.split("def ")[1].split(" : Prop")[0]
solution="""open Nine
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : """+name+""" := by
  intro s q inj adj a b c d e len hb hc hd sh p v x y code _ zero sorted par no
  let z : Nine.Path := fun i => (s i, idx (q i))
  have ord : Good z := by
    constructor
    · intro i j h
      exact inj i j (congrArg Prod.fst h) (Wedge.pack_injective (congrArg Fin.val (congrArg Prod.snd h)))
    intro i j
    have eq : (z i).2=(z j).2 ↔ q i=q j :=
      ⟨fun e => Wedge.pack_injective (congrArg Fin.val e),fun e => congrArg idx e⟩
    rw [eq, show adjacent (col z i) (col z j) = true ↔ Wedge.wordAdj (q i) (q j) from Wedge.adj_pack _ _]
    exact adj i j
  have sideEq (i : Fin 52) : s i = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then false else true := by
    have h := congrArg (fun l : List Bool => l[i.val]?) sh
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,List.length_replicate,List.getElem?_replicate] at h
    (repeat' first | split at h | split) <;> simp_all only [Option.some.injEq] <;> first | assumption | omega | contradiction
  have shape : Shape z a b c d e := by
    intro i
    have z0 : (z 0).1 = false := by simpa [z] using sideEq 0
    unfold side
    rw [z0]
    exact sideEq i
  have null : Wedge.pack p = 0 := by
    rw [show p = fun _ => false from funext zero]
    decide
  have ports : Ports z a b c d e len = [0,Wedge.pack v,Wedge.pack x,Wedge.pack y] := by
    rw [←null]
    rfl
  have checks := admitRow z a b c d e len ord shape hb hc hd par _ _ _ ports
  have member := listedWords v x y (by
    intro i j ij
    have cmp := sorted i j ij
    unfold code at cmp
    unfold digit
    omega)
  apply no
  apply link p v x y
  rw [null,←checkedOdd,←checkedRaw,List.mem_filter,List.mem_filter]
  exact ⟨⟨member,checks.1⟩,checks.2⟩
"""
check("NineFinal","import NineRoutes\nimport NineAdmit\n"+target.split("\n",1)[1],solution+"\n#print axioms OMA.solution\n")

import hashlib
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
terminal=here.parents[2]/"q7-terminal"
oma=here.parents[4]/"oma-26b4"
pin=(terminal/"oma-main.txt").read_text().strip()
os.environ.update(OMA_LINT_BASE=pin,OMA_LINT_MERGED="1")
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=oma,text=True).strip()==pin
for row in (terminal/"oma-objects.txt").read_text().splitlines():
    _,h,path=row.split()
    assert digest(oma/path)==h
case=json.loads((terminal/"cases.json").read_text())["odd4_delivery4224"]
for path in case["inputs"]+[case["file"]]:
    assert digest(terminal/path)==digest(oma/"reductions"/Path(path).name)
assert target.split(" : Prop :=\n",1)[1].strip() in (terminal/case["file"]).read_text(encoding="utf8")
proof="proofs/"+case["target"]+".R1.H2.lean"
candidate="import OMAReductions."+name.split("OMA.")[1].split(".H2")[0]+"\nimport Mathlib\n"+base+routes+admission+solution
dest=oma/proof
dest.parent.mkdir(exist_ok=True)
assert not dest.exists() or dest.read_bytes()==candidate.encode()
dest.write_bytes(candidate.encode())
lint=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",proof,"data/catalog.json"],cwd=oma,encoding="utf8",capture_output=True)
assert not lint.stderr,lint.stderr
result=json.loads(lint.stdout)
print(result["errors"],len(candidate.encode()),digest(dest),flush=True)
assert lint.returncode==0 and result["ok"] and result["target"]==name and result["theorem"]=="OMA.solution"
check("Coverage42242","import OddSource\n",base+routes+admission+solution+"\n#oma_guard proof OMA.solution "+name+"\n#print axioms OMA.solution\n")
log=(out/"Coverage42242.log").read_text(encoding="utf8")
print(log[-260:])
assert "OMA guard: ok" in log and "sorryAx" not in log and "[propext, Classical.choice, Quot.sound]" in " ".join(log.split())
