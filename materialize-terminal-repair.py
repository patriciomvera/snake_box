import pathlib,re,hashlib,json
D=pathlib.Path(__file__).parent
A='  unfold rhs\n  split\n  · exact hr _ (by assumption)\n  · exact hi _ (by omega)\n'
B='''  unfold rhs
  dsimp only
  by_cases hroot : refAt i < 5054
  · rw [if_pos hroot]
    exact hr _ hroot
  · rw [if_neg hroot]
    exact hi _ (by omega)
'''
C='  unfold CollectiveLeaf.outRhs\n  split\n  · exact hr _ (by assumption)\n  split\n  · exact hi _ (by omega)\n  exact h _\n'
E='  unfold CollectiveLeaf.outRhs\n  split\n  · exact hr _ (by assumption)\n  exact h _\n'

def patch(s):
 old=s;edits=[]
 if A in s:
  assert s.count(A)==1;s=s.replace(A,B);edits.append((A,B))
 m=re.search(r'def seedValue \(i : Nat\) : Nat := rhs \(if i<(\d+) then i else 0\)',s)
 if m:
  R=int(m[1]);a=re.search(r'  unfold seedValue\n  split\n  · exact seedOk f hr(?: hi)? _ \(by assumption\)\n  · exact seedOk f hr(?: hi)? 0 \(by decide\)\n',s);assert a;args=' hi'if 'seedOk f hr hi'in a[0]else '';b=f'''  unfold seedValue
  by_cases hseed : i < {R}
  · rw [if_pos hseed]
    exact seedOk f hr{args} _ hseed
  · rw [if_neg hseed]
    exact seedOk f hr{args} 0 (by decide)
''';s=s.replace(a[0],b);edits.append((a[0],b))
 if C in s:
  assert s.count(C)==1;m=re.search(r'else if r<(\d+) then prevDec',s);assert m;lim=int(m[1]);b=f'''  unfold CollectiveLeaf.outRhs
  dsimp only
  by_cases hroot : CollectiveLeaf.outRef i < 5054
  · rw [if_pos hroot]
    exact hr _ hroot
  · rw [if_neg hroot]
    by_cases hprev : CollectiveLeaf.outRef i < {lim}
    · rw [if_pos hprev]
      exact hi _ (by omega)
    · rw [if_neg hprev]
      exact h _
''';s=s.replace(C,b);edits.append((C,b))
 if E in s:
  assert s.count(E)==1;b='''  unfold CollectiveLeaf.outRhs
  dsimp only
  by_cases hroot : CollectiveLeaf.outRef i < 5054
  · rw [if_pos hroot]
    exact hr _ hroot
  · rw [if_neg hroot]
    exact h _
''';s=s.replace(E,b);edits.append((E,b))
 # All archived resolution programs and data remain byte-exact. Reversal must restore complete original source.
 rev=s
 for a,b in reversed(edits):assert rev.count(b)==1,(b[:120],rev.count(b));rev=rev.replace(b,a)
 assert rev==old and len(s.encode())<=524288
 assert not any(x in s for x in (A,C,E))
 return s,edits

def sha(s):return hashlib.sha256(s.encode()).hexdigest()

def seed_patch(s):
 m=re.search(r'noncomputable def rhs \(i : Nat\) : Nat :=\n(.*?)\n\nnoncomputable def seedValue \(i : Nat\) : Nat := rhs \(if i<(\d+) then i else 0\)\n',s,re.S)
 if not m:return s,0
 body=m[1].replace('refAt i\n',f'refAt (if i<{m[2]} then i else 0)\n',1);assert body!=m[1]
 helper='theorem seedExpand : seedValue = (fun i =>\n'+body+'\n  ) := by\n  funext i\n  rfl\n'
 t=s[:m.end()]+helper+s[m.end():]
 pat=r'(theorem ok\d+ :[^\n]*:= by\n  simp only \[)([^\n]+), seedValue, rhs\](\n  rw \[)'
 t,n=re.subn(pat,r'\1\2]\3seedExpand, ',t);assert n>0
 rev=re.sub(r'(theorem ok\d+ :[^\n]*:= by\n  simp only \[)([^\n]+)\](\n  rw \[)seedExpand, ',r'\1\2, seedValue, rhs]\3',t.replace(helper,''));assert rev==s
 assert len(t.encode())<=524288
 return t,n

def main():
 import argparse
 ap=argparse.ArgumentParser()
 ap.add_argument('package',type=pathlib.Path);ap.add_argument('manifest',type=pathlib.Path);ap.add_argument('group');ap.add_argument('keys',nargs='+')
 a=ap.parse_args();p=a.package.resolve()
 cases=json.loads((p/'cases.json').read_text());groups=json.loads((p/'GROUPS.json').read_text())['groups']
 repairs=json.loads(a.manifest.read_text())['repairs'];g=groups[a.group];assert g['kind']=='step' and a.keys==g['keys'] and len(a.keys)==len(set(a.keys))
 selected={};updated={}
 for k in a.keys:
  assert k in repairs and k!='R2222221' and k!='R2222222'
  r=repairs[k];c=cases[k];f=p/c['file'];old=f.read_text();assert sha(old)==c['sha']==r['oldSHA'] and c['file']==r['file'] and c['ancestors']==r['ancestors'] and c['target']==r['target']
  z,edits=patch(old);assert sha(z)==r['zetaSHA'];s,n=seed_patch(z)
  assert sha(s)==r['newSHA'] and len(s.encode())==r['bytes'] and n==r['seedEdits']
  f.write_bytes(s.encode());c['sha']=r['newSHA'];selected[k]=c;updated[c['file']]=c['sha']
  print('EXACT_REPAIRED_SOURCE',k,c['sha'],len(s.encode()),flush=True)
 # The caller verified the original pin before invoking us; only selected proof sources change.
 q=p/'cases-terminal.json';q.write_text(json.dumps(selected,indent=2)+'\n');updated['cases-terminal.json']=hashlib.sha256(q.read_bytes()).hexdigest()
 out=[]
 for l in (p/'SHA256SUMS').read_text().splitlines():
  h,f=l.split('  ',1);out.append(updated.pop(f,h)+'  '+f)
 for f,h in updated.items():out.append(h+'  '+f)
 (p/'SHA256SUMS').write_text('\n'.join(out)+'\n')
 print('EXACT_TERMINAL_GROUP',a.group,*selected,flush=True)
if __name__=='__main__':main()
