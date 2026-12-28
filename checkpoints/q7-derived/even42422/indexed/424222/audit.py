"""Check plan, source lineage and recorded static results. No kernel verdict inferred."""
import hashlib,json,sys,subprocess,re
from pathlib import Path
home=Path(__file__).resolve().parent
def load(p):return json.loads((home/p).read_bytes())
plan=load('plan.json');lint=load('lint.json');dry=load('dry.json')
sha=lambda b:hashlib.sha256(b).hexdigest()
def chain(a):
 h,*t=a
 for s in t:h=sha(bytes.fromhex(h+s))
 return h
def read(ref,name,h):
 b=subprocess.check_output(['git','-C',sys.argv[1],'show',ref+':checkpoints/q7-derived/'+name+'.json'])
 assert sha(b)==h,name
 return json.loads(b)
base='even42422/'
graph=read(plan['packages'],base+'index',plan['graph'])
a=read(plan['seal'],base+'warm/closure',plan['closure'])['evidence']
s=read(plan['seal'],base+'indexed/4242233/verification/result',plan['result'])['rows']
assert len(s)==260 and all(v['closed'] and v['accepted'] for v in s.values())
assert graph['oma']==plan['checker']
n=graph['nodes'];ok=set(a)|set(s);nodes=plan['nodes']
def post(k):
 return [q for i in range(1,n[k][3]+1) for q in post(k+str(i))]+[k]
for k,v in plan['scope'].items():
 z=set(post(k))
 assert z=={q for q in n if q.startswith(k)}
 assert v==dict(total=len(z),accepted=len(z&ok),required=len(z-ok),frontier=sorted(q for q in z-ok if q[:-1] in ok))
assert set(plan['accepted'])==set(post('424222'))&ok
for k,v in plan['accepted'].items():
 def old(ext):return read(plan['packages'],'delivery17/even4_delivery'+k+'.'+ext,v[ext])
 r=old('receipt');t=old('verdict')
 assert t['verdict']=='accepted' and t['file']==v['target'] and 'OMA guard: ok' in t['log']
 assert r['verdict_sha256']==v['verdict'] and r['url']==v['url']
 ax=[h.strip() for h in re.search(r'depends on axioms: \[([^\]]+)\]',t['log'])[1].split(',')]
 assert ax==v['axioms'] and set(ax)<={'propext','Quot.sound','Classical.choice'}
 assert r['paths'][t['file']]==v['source']==n[k][1]
 assert chain([r['paths'][q]for q in sorted(set(r['paths'])-{t['file']},key=len)]+[v['source']])==v['ordered_chain']==n[k][2]
assert set(dry)==set(plan['groups']) and set(lint)==set(nodes)
assert sum(plan['groups'].values(),[])==[k for k in post('424222') if k not in ok]
assert set(nodes)==set(post('424222'))-ok
done={k:None for k in ok}
for g,keys in plan['groups'].items():
 deps=set()
 for k in keys:
  v=nodes[k];q=lint[k];p=nodes.get(k[:-1],plan['accepted'].get(k[:-1]))
  assert n[k][1:]==[v['original'],v['original_chain'],v['subgoals']]
  assert v['bytes']<=524288 and chain(v['ancestors'])==p['ordered_chain'] and v['ancestors'][-1]==p['source']
  assert chain(v['ancestors']+[v['source']])==v['ordered_chain']
  t=graph['target']+''.join('.R1.H'+j for j in k)
  assert t==v['target'] and q['ok'] and q['file']==v['file'] and q['target']=='OMA.R_'+t[:-3].replace('.','_')+t[-3:]
  assert q['prerequisite']=='reductions/'+t[:-3]+'.lean' and len(q.get('hypotheses',[]))==v['subgoals']
  deps.update(done[k+str(i+1)] for i in range(v['subgoals']))
  done[k]=g
 assert deps-{None,g}==set(plan['requires'].get(g,[]))
print('424222 prior',len(plan['accepted']),'pending',len(nodes),'static only')
