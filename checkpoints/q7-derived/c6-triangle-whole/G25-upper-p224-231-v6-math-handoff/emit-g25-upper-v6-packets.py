"""Generated v6 source prototype on exact archived packet 97. Shared indexed inherited transport; no checker runtime."""
from pathlib import Path
import json,re,hashlib,sys
p=Path.cwd();packet_idx=int(sys.argv[1]);assert (128<=packet_idx<=247);key='g25_v6_p'+str(packet_idx);D=json.load(open(key+'-META.json'));C=json.load(open(key+'-exact-packet.json'));A=json.load(open('G25-original-archive/SOURCE-ONLY-AUDIT.json'))['files'];sha=lambda b:hashlib.sha256(b).hexdigest();stage=p/'G25-original-archive'
helper=(p/'recovered-G33-build-descendants.py').read_text();exec(helper[helper.index('def decode_bank'):helper.index('def encode_tokens')]);_decode=decode_expr
def decode_expr(expr,n):
 if expr=='0':assert n==1;return [0]
 if '.c6RootBank' in expr:
  name=re.search(r'Classical.choose OMA.R_(\S+).c6RootBank',expr)[1].replace('SnakeInBox_snake_small_dimensions_','SnakeInBox.snake_small_dimensions.').replace('_R','.R').replace('_H','.H');return decode_bank((stage/'reductions'/f'{name}.lean').read_text().replace('theorem c6RootBank','theorem c6MidBank',1),n)
 return _decode(expr,n)
def bank(i):
 s=(stage/A[i]['file']).read_text();assert sha(s.encode())==A[i]['sha256'];n=int(re.search(r'→ ∀ i<(\d+), ∃ k, \(\(Classical.choose c6MidBank\)',s)[1]);return decode_bank(s,n)
group_lo=packet_idx//8*8;first=A[256+group_lo];top=next(i for i,r in enumerate(A[:256])if r['file']==first['ordered_relative_ancestors'][5]);parent=next(i for i,r in enumerate(A[:256])if r['file']==first['ordered_relative_ancestors'][4]);assert len(A[top]['ordered_relative_ancestors'])==5;end=top+7;special={0}
for i in [parent]+list(range(top,end)):
 s=(stage/A[i]['file']).read_text();special.update(int(x,16)for x in re.findall(r'else (0x[0-9a-f]+)',s[s.index('def H1'):]))
ms=sorted(set().union(*[set(bank(i))for i in range(top,end)],set(bank(parent)),special),key=lambda m:tuple(j for j in range(m.bit_length())if m>>j&1));lookup={m:i for i,m in enumerate(ms)}
ins=decode_expr(C['input_expr'],C['input_count']);outs=decode_expr(C['output_expr'],C['output_count']);boundary=packet_idx in (group_lo,group_lo+7)
if not boundary:assert all(lookup[outs[i]]==lookup[ins[r//2]] for i,r in enumerate(C['outrefs'])if r%2==0)
template=(p/'emit-g9-archive64-79-indexed-v5.py').read_text();template=re.sub(r"key=sys.argv\[1\];assert key in \(.*?\)", f"key={key!r}",template,count=1);template=template.replace("out=p/(key.upper()+'-indexed-v5-source-only')","out=p/(key.upper()+'-indexed-v6-template-source-only')")
if packet_idx==255:template=template.replace('for n,(lo,hi) in enumerate(ranges,1):','for n,(lo,hi) in []:')
# Keep exact v5 full replay engine and generated source; transform inherited branch only.
exec(template)
rootPath,root=files[0]; newPath,new=files[-1]
R=lambda s:'OMA.R_'+s.replace('.','_');ri=R(D['input_ns']);ro=R(D['output_ns']);rs=R(D['target']+'.R1');cat=R(Path(A[top]['file']).stem)+'.c6SharedCatalogue'
N=C['input_count'];M=C['output_count'];pivot=lookup.get(ins[-1],0) if boundary else lookup[ins[-1]];literal=hex(ins[-1]);inp=C['input_expr'];wanted=C['output_expr']
old=header(D['target']+'.R1')+f'''
namespace C6IndexedInherited
noncomputable def outRef (i : Nat) : Nat := (Classical.choose {rs}.c6OutRefBank) i
noncomputable def inId (i : Nat) : Nat := if i < {N-1} then (Classical.choose {ri}.c6BankIds) i else {pivot}
noncomputable def outId (i : Nat) : Nat := (Classical.choose {ro}.c6BankIds) i
noncomputable def rootMask (i : Nat) : Nat := {inp}
noncomputable def wantedMask (i : Nat) : Nat := {wanted}
{opt}theorem inputTransport (i : Nat) : rootMask i = (Classical.choose {cat}) (inId i) := by
  unfold rootMask inId
  by_cases hi : i < {N-1}
  · simp only [if_pos hi]
    rw [(Classical.choose_spec {ri}.c6MidBank).1]
  · simp only [if_neg hi]
    rw [Classical.choose_spec {cat}]
    decide +kernel
{opt}theorem outputTransport (i : Nat) : wantedMask i = (Classical.choose {cat}) (outId i) := by
  unfold wantedMask outId
  rw [(Classical.choose_spec {ro}.c6MidBank).1]
'''
for j in range((M+63)//64):
 lo=j*64;num=min(64,M-lo)
 old+=f'''
{opt}theorem oldPg{j} : ∀ i : Fin {num}, outRef ({lo}+i.val)%2=0 → outRef ({lo}+i.val)/2<{N} ∧ outId ({lo}+i.val)=inId (outRef ({lo}+i.val)/2) := by
  unfold outRef outId inId
  rw [Classical.choose_spec {rs}.c6OutRefBank, Classical.choose_spec {ri}.c6BankIds, Classical.choose_spec {ro}.c6BankIds]
  decide +kernel
'''
old+=f'''
{opt}theorem oldRoute (i : Nat) (hi : i < {M}) : outRef i%2=0 → outRef i/2<{N} ∧ outId i=inId (outRef i/2) := by
'''+pagecase(0,(M+63)//64,'oldPg',sub='hs')+f'''
end C6IndexedInherited
open C6IndexedInherited
{opt}theorem OMA.solution : {rs}.H1 := by
  intro f h i hi e
  have rr := oldRoute i hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  have eq : wantedMask i = rootMask (outRef i/2) := by
    rw [outputTransport, inputTransport, rr.2]
  rw [eq]
  exact h _ rr.1
'''
# Exact existing new-only proof, adapt only its boundary decoder rewrites to the new accepted ancestor ABI.
def adjust(s):
 if packet_idx not in (group_lo,):
  s=s.replace(f'rw [(Classical.choose_spec {ri}.c6MidBank).1]',f'rw [(Classical.choose_spec {ri}.c6MidBank).1, Classical.choose_spec {ri}.c6BankIds, Classical.choose_spec {cat}]')
 if packet_idx not in (group_lo+7,):
  s=s.replace(f'rw [(Classical.choose_spec {ro}.c6MidBank).1]',f'rw [(Classical.choose_spec {ro}.c6MidBank).1, Classical.choose_spec {ro}.c6BankIds, Classical.choose_spec {cat}]')
 return s
new=adjust(new)
if packet_idx==255:
 assert M==1 and C['summary']['inherited_outputs']==0 and C['outrefs'][0]%2==1
 new=new.replace(header(D['target']+'.R1'),header(D['target'].rsplit('.H',1)[0]),1)
 new=new.replace(f'noncomputable def outRef (i : Nat) : Nat := (Classical.choose {rs}.c6OutRefBank) i',f'def outRef (i : Nat) : Nat := {C["outrefs"][0]}')
 new=new.replace(f'  rw [Classical.choose_spec {rs}.c6OutRefBank]\n','')
 new=new.replace(f'  rw [(Classical.choose_spec {ro}.c6MidBank).1]\n','')
 a=new.index('theorem OMA.solution :')
 new=new[:a]+f"""theorem OMA.solution : {R(D['target'].rsplit('.H',1)[0])}.H{D['target'].rsplit('.H',1)[1]} := by
  intro f h
  have good := allReplay (seedInit f h)
  have rr := routeNew 0 (by decide) (by decide)
  have ne := newEq _ rr.1 (by rw [rr.2];exact Nat.zero_lt_succ 0)
  rw [rr.2] at ne
  have hv : Replay.Sat f (wantedMask 0) := by
    rw [ne]
    exact good _
  change Replay.Sat f 0 at hv
  obtain ⟨k,hk,_⟩ := hv
  simp at hk
"""
 new,removed=re.subn(r'(?m)(theorem newPg\d+ :[^\n]+\n  unfold wantedMask\n)  rw \[[^\n]+\.c6SharedCatalogue\]\n',r'\1',new); assert removed==0 or removed==(slots+63)//64
 result=[('proofs/'+D['target']+'.lean',new)]
elif boundary:
 # External canonical boundary cannot be modified; exactly three fallback packets retain the proven four-range ABI.
 # Their interior bank proofs are adapted only to the shared catalogue representation.
 result=[(rootPath,root),files[1]]+[(f,adjust(s.replace(f'rw [Classical.choose_spec {rs}.c6OutRefBank,{inrw},{outrw}]',f'rw [Classical.choose_spec {rs}.c6OutRefBank,{inrw},{outrw}'+(f', Classical.choose_spec {ri}.c6BankIds' if packet_idx not in (group_lo,) else '')+(f', Classical.choose_spec {ro}.c6BankIds' if packet_idx not in (group_lo+7,) else '')+f', Classical.choose_spec {cat}]')))for f,s in files[2:-1]]+[(newPath,new)]
else:result=[(rootPath,root),('proofs/'+D['target']+'.R1.H1.lean',old),(newPath,new)]
out=p/f'G25-p{group_lo}-{group_lo+7}-v6-all-packets-source-only';out.mkdir(exist_ok=True);rec=[]
for path,s in result:
 q=out/path;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);assert len(s.encode())<=524288
 rec.append(dict(file=path,source_sha256=sha(s.encode()),bytes=len(s.encode())))
(out/f'PACKET{packet_idx}-AUDIT.json').write_text(json.dumps(dict(status='New exact-source candidate; no checker verdict',original=D['source_record'],archived_roundtrip=C['independent_original_stream_roundtrip'],summary=C['summary'],all_inherited_id_matches_exact=not boundary,shared_catalogue_size=len(ms),records=rec,format='boundary4'if boundary and packet_idx!=255 else 'directFinal'if packet_idx==255 else 'indexed2'),indent=2)+'\n')
print(packet_idx,len(rec),max(x['bytes']for x in rec))
