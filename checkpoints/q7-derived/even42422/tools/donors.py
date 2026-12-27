from convert import *
import ast
donors=json.load(open(em/'coverage-orbits.json'))['donors']
codes={tuple(v):k for k,v in donors.items()}
targets={}
def routing(g):
 ns,typ=parent_text(g);typ=typ.split('\nset_option')[0]
 lists=re.search(r'∀ t ∈ \((\[\[.*?\]\]) : List',typ)[1]
 ports=ast.literal_eval(lists)
 mod=ns+'_H'+g[-1]+'_R1'
 target=ns+'.H'+g[-1]
 s='import OMAReductions.'+ns[4:]+'\nimport Mathlib\nnamespace '+mod+'\n'
 terms=[]
 for j,v in enumerate(ports,1):
    k=g+str(j)
    p=typ.split('∀ t ∈ ')[0]+typ.split(': List (List Nat)),\n ')[1].replace('w ∈ t)',f'w ∈ ({v} : List Nat))')
    assert p.endswith('→ False')
    s+=f'def H{j} : Prop :=\n'+p+'\n'
    terms.append(f'H{j}')
    targets[codes[tuple(v)]]=(k,mod,p)
 s+='section\nset_option maxHeartbeats 8000000 in\ntheorem main : '+' → '.join(terms)+' → '+target+' := by\n  intro '+' '.join('g'+str(i) for i in range(len(terms)))+' z inj adj a b c d e len hb hc hd sh t ht he\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht\n  rcases ht with '+'|'.join(['rfl']*len(terms))+'\n'
 for j in range(len(terms)):s+=f'  · exact g{j} z inj adj a b c d e len hb hc hd sh he\n'
 s+='end\nend '+mod+'\n'
 return s
routing_sources={g:routing(g) for g in ('42422442','42422443','42422444')}
def bank(c):
 path={'001247':'raw2/Orbit001247-source.zip','003356':'raw2/Q7-ordered-0-28-44-48.zip','012347':'raw2/Q7-ordered-0-42-44-48.zip'}.get(c,'raw/Q7-'+c+'.zip')
 z=ZipFile(root/path)
 for l in z.read('ORBIT.sha256' if c=='001247' else 'SOURCE.sha256').decode().splitlines():
    h,f=l.split(None,1)
    assert sha(z.read(f))==h,(c,f)
 return z
def module(z,name):return z.read(next(n for n in z.namelist() if re.fullmatch(r'(?:Z[0-9]+)?'+name+r'\.lean',n))).decode()
def template(c,z):
 def clean(name):
    s=module(z,name).replace('OrbitCert','Cert'+c).replace('open SnakeCut SnakeOneCrossing SnakePairPacking ','open ')
    s=re.sub(r'(?m)^(?:import |#|set_option ).*\n','',s)
    return re.sub(r'(?m)^(?=(?:private )?theorem )','set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 4096 in\n',s).strip()+'\n'
 s=text(cases['424222111131'])
 geo=(clean('Forced') if c=='001247' else '')+clean('Geometry')
 bridge=s[s.index('namespace Q7.Orbit000356',s.index('end Q7.Orbit000356')):s.index('theorem bridge (')].replace('000356',c)
 bridge=bridge[:bridge.rindex('set_option maxHeartbeats')]+'end Q7.Orbit'+c+'\n'
 phys=s[s.index('theorem physicalSet'):s.index('theorem bridgeSet')].replace('000356',c)
 joined=f'namespace Q7.Orbit{c}\nopen Cert{c}\nset_option maxHeartbeats 4000000 in\nset_option maxRecDepth 4096 in\n'+phys
 t=module(z,'Bridge').split('theorem bridge (')[1].split('#print')[0].split('end Q7.')[0]
 t=re.sub(r'ports : Ports p a b c d e len = (\[[^\]]+\])',r'ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ \1',t)
 t=t.replace('ports.symm ▸ hx','(ports x).mpr hx')
 joined+='theorem bridgeSet ('+t.strip()+f'\nend Q7.Orbit{c}\nopen Q7.Orbit{c} Cert{c}\n'
 tail=(root/'tmpl').read_text().split('open Q7.Orbit003456 Cert003456')[-1].replace('003456',c)
 return geo+bridge+clean('Logic')+clean('Rules')+clean('Witness')+clean('Degree')+clean('ModelProof' if c=='001247' else 'Model')+joined+tail
if __name__=='__main__':
 for c in sys.argv[1:] or targets:
    z=bank(c);t=template(c,z)
    print(c,len(t),flush=True)
    (root/(c+'-base.lean')).write_text('import Std\n'+t.split('@@')[0]+t.split('@@')[1].split('set_option maxHeartbeats 64000000')[0]+'\n#print axioms Q7.Orbit'+c+'.Physical.model\n')

