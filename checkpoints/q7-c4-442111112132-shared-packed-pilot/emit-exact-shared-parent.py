import pathlib,json,re,hashlib,sys
d=pathlib.Path(sys.argv[1]);p=json.load(open(d/'EXACT-PLAN.json'));c={**p['cases'],**p['held_cases']};key='odd4_delivery422412442111112132';q=c[key];pfile=d/'reductions'/(q['target']+'.R1.lean');par=pfile.read_text();assert q['children']==2
def parse(i):
 x=c[key+str(i)];f=d/'proofs'/(x['target']+'.lean');b=f.read_bytes();assert hashlib.sha256(b).hexdigest()==x['source_sha256'];s=b.decode();m=re.search(r'^private def s\d+ : Store4 :=',s,re.M);assert m
 head=s[:m.start()];end=s.index('theorem endpointIff');data=s[m.start():end];tail=s[end:s.index('theorem OMA.solution')]
 b=s[s.index('theorem OMA.solution'):];pref=b[b.index('\n')+1:b.index('  have Z')];zs=dict(re.findall(r'^  have (Z\d+) := (.*)$',b,re.M));intro=re.findall(r'^  intro (h\d+.*?)$',b,re.M);assert len(intro)==1
 before,after=b.split('  intro '+intro[0]+'\n');assert all(not re.search(r'\b(?:Z|u)\d+\b',expr) for expr in zs.values())
 assert all(l.startswith('  have Z') for l in before[before.index('  have Z'):].splitlines())
 return dict(s=s,sha=x['source_sha256'],head=head,data=data,tail=tail,pref=pref,zs=zs,intro=intro[0].split(),after=after,decl=set(re.findall(r'^private (?:def|theorem|abbrev) (\w+)',data,re.M)))
a,b=parse(1),parse(2);assert a['pref']==b['pref'] and a['tail']==b['tail'] and a['intro']==b['intro'] and not (a['decl']&b['decl'])
# Verify headers differ only by one complete proved spliceBase theorem, in first header.
pat=r'\ntheorem spliceBase .*?\n(?=theorem finish_prog)'
m=re.search(pat,a['head'],re.S);assert m and [l for l in (a['head'][:m.start()]+a['head'][m.end():]).splitlines() if l.strip()]==[l for l in b['head'].splitlines() if l.strip()]
# Exact parent split with full same f predicate definition; both leaves preserve existing replay source and proof terms.
branch=re.search(r'by_cases (h\d+) : f (\d+)\n  · exact g2',par);assert branch and branch[1]=='h64' and int(branch[2])==64
target=re.search(r'theorem main : H1 → H2 → (.*?) := by',par)[1]
pintro=re.findall(r'^  intro (h\d+.*?)$',par,re.M);assert len(pintro)==1 and pintro[0].split()==[v for v in a['intro'] if v!='h64']
# Exact union of Z physical-model proof terms; each same variable expression must equal byte-for-byte.
zs=dict(a['zs'])
for k,v in b['zs'].items():
 if k in zs:assert zs[k]==v
 else:zs[k]=v
assert set(a['zs'])|set(b['zs'])==set(zs)
header=a['head'].replace(a['head'].splitlines()[0],par.splitlines()[0],1)
# Original parent introduces f existential, split on exactly that expression (the original definition elaborates to same Prop).
split=re.search(r'  let f := (fun n : Nat =>[\s\S]*?)\n  dsimp only',par)[1]
txt=header+a['data']+'set_option maxRecDepth 65536 in\n'+b['data']+a['tail']+'theorem OMA.solution : '+target+' := by\n'+a['pref']+''.join('  have '+k+' := '+v+'\n' for k,v in zs.items())+'  intro '+pintro[0]+'\n  let splitF := '+split+'\n  by_cases h64 : splitF 64\n'
for leaf in [b,a]:
 lines=leaf['after'].splitlines();assert lines and all(l.startswith('  ') for l in lines)
 txt+='  · '+lines[0].lstrip()+'\n'+''.join('  '+l+'\n' for l in lines[1:])
out=pathlib.Path(sys.argv[2]);out.mkdir();f=out/'proofs'/(q['target']+'.lean');f.parent.mkdir();f.write_text(txt)
assert len(txt.encode())<=524288
# Reverse exact replay and unchanged branch-body byte comparisons.
assert a['data'] in txt and b['data'] in txt and a['tail'] in txt
audit={'status':'SOURCE ONLY, no checker verdict','parent':key,'old_covered':[key,key+'1',key+'2'],'original_source_sha256':[q['source_sha256'],a['sha'],b['sha']],'candidate_sha256':hashlib.sha256(txt.encode()).hexdigest(),'source_bytes':len(txt.encode()),'original_leaf_bytes':len(a['s'].encode())+len(b['s'].encode()),'exact_replay_data_sha256':[hashlib.sha256(x['data'].encode()).hexdigest() for x in [a,b]],'exact_branch_body_sha256':[hashlib.sha256(x['after'].encode()).hexdigest() for x in [a,b]],'shared_physical_root_terms':len(set(a['zs'])&set(b['zs'])),'union_root_terms':len(zs),'source_header_only_superset_spliceBase':True,'original_parent_split_exact':64,'ordered_ancestors':q['ordered_ancestors'],'source_path':str(f)}
(out/'AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n');print(json.dumps(audit))
