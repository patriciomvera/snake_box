import hashlib,json,pathlib,sys
p=pathlib.Path('pkg')
claims=json.load(open('PROVIDER-CLAIMS-H4.json')); m=json.load(open(p/'cases.json'))
keys=[k for v in claims['github_groups'].values() for k in v]
assert len(keys)==len(set(keys))==187
rows={}; imports=[]
for g,ks in claims['github_groups'].items():
 f=pathlib.Path(f'{g}-raw.json')
 if not f.exists():
  print('WAIT',g); sys.exit(2)
 j=json.loads(f.read_bytes()); rr=j['rows']; assert len(rr)==len(ks) and set(x['key'] for x in rr)==set(ks)
 imports.append({'group':g,'raw_file':f.name,'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'nodes':len(rr)})
 for x in rr:
  k=x['key']; a=x['expected']; b=m[k]; assert k not in rows and x['ok'] and x['accepted']
  assert all(x[z] for z in ['targetMatch','fileMatch','hypMatch','guard','axioms','lint','ancestor','lineage','manifestOK','sourcePin'])
  assert all(a[z]==b[z] for z in ['target','file','sha256','subgoals','inputs'])
  assert hashlib.sha256((p/b['file']).read_bytes()).hexdigest()==b['sha256']
  assert [hashlib.sha256((p/z).read_bytes()).hexdigest() for z in b['inputs']]==a['input_shas']
  rows[k]=x
assert set(rows)==set(keys)
root=claims['root']+'.R1.H2'
bytarget={x['expected']['target']:x for x in rows.values()}
assert len(bytarget)==187
seen=set(); edges=[]
def visit(t):
 assert t not in seen and t in bytarget,t
 seen.add(t)
 for i in range(1,bytarget[t]['expected']['subgoals']+1):
  child=t+'.R1.H'+str(i); edges.append([t,child]); visit(child)
visit(root)
assert seen==set(bytarget) and len(edges)==186
out={'status':'ACTUAL COMPLETE exact full TripleB H4.H3.H2, no original credit','checker':claims['checker'],'root':root,'actual':187,'effective_nodes':187,'proofs':sum(x['expected']['subgoals']==0 for x in rows.values()),'reductions':sum(x['expected']['subgoals']>0 for x in rows.values()),'missing':0,'duplicates':0,'complete_exact_nodes':sorted(seen),'recursive_edges':edges,'accepted_source_hashes':{t:bytarget[t]['expected']['sha256'] for t in sorted(seen)},'receipts':imports,'max_rssMiB':max(x['rssMiB'] for x in rows.values())}
pathlib.Path('H4-H3-H2-COMPLETE.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['actual'],out['proofs'],out['reductions'],out['max_rssMiB'])
