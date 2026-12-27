"""Complete pure Lean B/A source project from the same four conditioned proofs.
Reuses C5_triangle's Q7Direct chunk/assembly generator, plus the already accepted
physical root model. Data B modules use one independently kernel-checked theorem per learned clause,
not a whole-Store reduction. They import only the checked stock Lean RUP
engine; every A module proves the exact provider mapping; physical links and
final donor statements are separate. No solver or opaque compiled objects.
"""
import sys,json,hashlib,os
from pathlib import Path
sys.path.insert(0,str(Path('../c5triangle').resolve()))
import gen_rup_chunks as R
import gen_direct_project as M
import gen_rup_list_chunks as L
R.source_block=L.source_block
from collections import defaultdict
OUT=Path('list-project');M.OUT=OUT
CAP=500000
MAXADDS=1000
MAXHINTS=18000
def hfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(mod,s,order,stats):M.write(mod,s,order,stats)
def source_root_assembly(name,tag,loc,usedRoots,D,xs):
 strips=sorted({loc[r][:3]for r in usedRoots});smap={s:i for i,s in enumerate(strips)}
 refs=[(smap[loc[r][:3]],loc[r][3])for r in usedRoots]
 source=M.imports([x[0]for x in strips]+[tag+'Roots','C5Physical','RupReplay5'])+f'namespace {name}\nopen Wedge CertFive Q7.FiveReach\n'
 source+='def rootSources : List (List Nat) := ['+', '.join(s[1]for s in strips)+']\n'
 source+=f'def rootRoute : List (Nat × Nat) := {M.pairs(refs)}\n'
 source+='set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem rootIndex : Q7Rup.indexOK rootSources rootRoute = true := by decide +kernel\n'
 source+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem rootMapping : Q7Direct.{tag}Roots.words = Q7Rup.gather rootSources rootRoute := by decide +kernel\n'
 source+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\ntheorem rootsSound {M.context(D,xs)} : ∀ w ∈ Q7Direct.{tag}Roots.words, Q7Rup.Sat (total t p d) (Q7Rup.val w) := by\n'
 source+='  rw [rootMapping]\n  apply Q7Rup.gather_sound rootSources rootRoute _ rootIndex\n  intro s hs\n  simp only [rootSources,List.mem_cons,List.not_mem_nil,or_false] at hs\n'
 if len(strips)==1:
  source+=f'  subst s\n  exact {strips[0][2]} h sub fit full\n'
 else:
  source+='  rcases hs with '+'|'.join(['rfl']*len(strips))+'\n'
  for _,_,proof in strips:source+=f'  · exact {proof} h sub fit full\n'
 source+=f'end {name}\n'
 return source
def emit(g,dname,D,xs,phases,stats):
 p=Path(dname);cert=json.load(open(p/'verified-rup.json'));inp=json.load(open(p/'conditioned-input-manifest.json'))
 assert hfile(p/'subset.cnf')==cert['cnf_sha256']==inp['conditioned_cnf_sha256']
 assert hfile(p/'subset.lrat.gz')==cert['lrat_gz_sha256'] and tuple(inp['D'])==D
 raw=(p/'subset.cnf').read_text().splitlines()
 rmask={i:M.mask(map(int,l.split()[:-1]))for i,l in enumerate(raw[1:],1)}
 roots,rows,words,last=R.parse(p/'subset.cnf',p/'subset.lrat.gz')
 usedRoots=sorted({int(x)for _,_,rr in rows for x in rr if x<len(roots)})
 assert [M.decode(roots[i])for i in usedRoots]==[rmask[i]for i in usedRoots]
 name=g+'Exact'+str(D[-1]);tag=name+'Rup'
 loc,used=M.root_modules(g,name,D,xs,rmask,set(usedRoots),inp['added_units'],phases['physical'],stats)
 assert used==len(usedRoots)==len(loc)
 prov={i:(-1,j) for j,i in enumerate(usedRoots)}
 rootWords=[words[i]for i in usedRoots]
 write(tag+'Roots','import RupReplay5\nnamespace Q7Direct.'+tag+'Roots\ndef words : List Nat := ['+', '.join(map(hex,rootWords))+']\nend Q7Direct.'+tag+'Roots\n',phases['data'],stats)
 # Provider lists are tracked independently for every emitted block.
 provvals={-1:rootWords};j=k=0;meta=[];hints=0;maxlive=0
 while j<len(rows):
  end=j;hc=0
  while end<len(rows)and end-j<MAXADDS:
   rr=rows[end][2]
   if end>j and hc+len(rr)>MAXHINTS:break
   hc+=len(rr);end+=1
  while True:
   seen=set();external=set()
   for i,w,rr in rows[j:end]:
    external.update(x for x in rr if x not in seen);seen.add(i)
   I=sorted(external)
   if len(I)+end-j>=32768:end=j+max(1,(end-j)//2);continue
   slots={i:q for q,i in enumerate(I)};ts=[]
   for i,w,rr in rows[j:end]:
    krs=[slots[x]for x in rr];c=R.pack15(krs)
    assert [(c>>(15*q))%32768 for q in range(len(krs))]==krs
    ts.append((w,len(rr),c));slots[i]=len(slots)
   O=[i for i,w,rr in rows[j:end]if last.get(i,-1)>=end]
   oo=[(slots[i],words[i])for i in O]
   assert O
   bm,bs=R.source_block(tag,k,[words[i]for i in I],ts,oo)
   if len(bs.encode())<=CAP:break
   if end==j+1:raise ValueError(('one step too large',tag,j))
   end=j+max(1,(end-j)*3//4)
  assert all(i in prov for i in I)
  assert [provvals[prov[i][0]][prov[i][1]]for i in I]==[words[i]for i in I]
  # Independent compact simulation of the exact encoded chunk: no theorem
  # or proof is presumed accepted from a Python result.
  st=[M.decode(words[i])for i in I]
  for w,n,c in ts:
   rs=[(c>>(15*q))%32768 for q in range(n)]
   assert all(x<len(st)for x in rs) and M.rup(st,M.decode(w),rs)
   st.append(M.decode(w))
  assert all(st[x]==M.decode(w)for x,w in oo)
  am,ass=R.source_assembly(tag,k,prov,I)
  assert len(ass.encode())<=CAP
  write(bm,bs,phases['data'],stats);write(am,ass,phases['assembly'],stats)
  provvals[k]=[words[i]for i in O]
  for z,i in enumerate(O):prov[i]=(k,z)
  refs=sum(a[1]for a in ts);hints+=refs
  meta.append({'block':k,'start':j,'end':end,'inputs':len(I),'outputs':len(O),'hint_refs':refs,'B':bm,'A':am,'B_sha256':M.sha(bs.encode()),'A_sha256':M.sha(ass.encode())})
  j=end;k+=1
 assert rows[-1][1]==0 and prov[rows[-1][0]][0]==k-1
 lastA=f'{tag}A{k-1:05d}';lastB=f'{tag}B{k-1:05d}'
 ss=f'import {lastA}\nnamespace Q7Direct.{tag}\nopen Q7Rup\n'
 ss+=f'theorem refutes {{f : Nat → Bool}} (h : ∀ w ∈ Q7Direct.{tag}Roots.words, Sat f (val w)) : False := by\n  have z := Q7Direct.{lastA}.sound h 0 (by decide)\n  exact refute z\n'
 ss+=f'end Q7Direct.{tag}\n#print axioms Q7Direct.{tag}.refutes\n'
 write(tag+'Refutation',ss,phases['assembly'],stats)
 write(name+'RootAssembly',source_root_assembly(name,tag,loc,usedRoots,D,xs),phases['physical'],stats)
 # Reuse the exact donor witness projection and port facts; replace only the
 # final verified-refutation invocation with the generic direct RUP theorem.
 final=M.final_source(name,'C0000',D,xs)
 final=final.split('\n',1)[1]
 final=final[:final.index('  have result :=')]
 final+=f'  exact Q7Direct.{tag}.refutes (rootsSound hp sub fit full)\n#print axioms exclude\nend {name}\n'
 final=f'import {name}RootAssembly\nimport {tag}Refutation\n'+final
 write(name+'Final',final,phases['final'],stats)
 result={'name':name,'D':D,'tag':tag,'root_count':len(roots)-1,'used_root_count':used,'rup_actions':len(rows),'hint_refs':hints,'chunks':k,'CNF_sha256':cert['cnf_sha256'],'LRAT_sha256':cert['lrat_gz_sha256'],'blocks':meta,'final_theorem':name+'.exclude'}
 print(json.dumps({x:y for x,y in result.items()if x!='blocks'}),flush=True)
 return result
if __name__=='__main__':
 OUT.mkdir(exist_ok=True)
 phases={k:[] for k in ('engine','data','assembly','physical','final')};stats={}
 write('RupReplay5',(Path('RupReplay5.lean') if Path('RupReplay5.lean').exists() else Path('../c5triangle/RupReplay5.lean')).read_text(),phases['engine'],stats)
 write('RupList5',(Path('RupList5.lean') if Path('RupList5.lean').exists() else Path('../c5triangle/RupList5.lean')).read_text(),phases['engine'],stats)
 write('C5Physical',(Path('C5SourceHeader.lean') if Path('C5SourceHeader.lean').exists() else Path('C5Physical.lean')).read_text(),phases['physical'],stats)
 projects=[emit(*g,phases,stats)for g in M.GROUPS]
 write('FourShared5',M.combined([o['name']for o in projects]),phases['final'],stats)
 for k,v in phases.items():(OUT/('BUILD-'+k+'.txt')).write_text('\n'.join(v)+'\n')
 (OUT/'BUILD-ORDER.txt').write_text('\n'.join(x for v in phases.values()for x in v)+'\n')
 (OUT/'MODULES.json').write_text(json.dumps({'projects':projects,'module_count':len(stats),'total_source_bytes':sum(a['bytes']for a in stats.values()),'max_module_bytes':max(a['bytes']for a in stats.values()),'modules':stats,'phases':{k:len(v)for k,v in phases.items()}},indent=2)+'\n')
 print('complete modular B/A source',len(stats),sum(a['bytes']for a in stats.values()),max(a['bytes']for a in stats.values()),{k:len(v)for k,v in phases.items()},flush=True)
