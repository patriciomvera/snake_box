#!/usr/bin/env python3
"""Source-only fail-closed parser QA for C6 extPg/finalPg, not a theorem checker."""
import argparse, hashlib, json, pathlib, re, subprocess, sys
ROLE={'c6MidBank':'bank','c6ExternalInputIndex':'idx','c6FinalRef':'ref','c6SharedCatalogue':'cat'}
CHOOSE=re.compile(r'\(Classical\.choose [A-Za-z0-9_.]+\.(c6MidBank|c6ExternalInputIndex|c6FinalRef|c6SharedCatalogue)\)')
PAGE=re.compile(r'^theorem (extPg\d+|finalPg\d+) : ∀ j : Fin (\d+),')
ROUTE=re.compile(r'^theorem (extEq|finalEq) \(i : Nat\)')
CALL=re.compile(r'\((bank|idx|ref|cat)\)')
def sha(b): return hashlib.sha256(b).hexdigest()
def compact(s):return re.sub(r'\s+','',s)
def paren(s,p):
 assert s[p]=='('
 depth=0
 for z in range(p,len(s)):
  if s[z]=='(':depth+=1
  if s[z]==')':
   depth-=1
   if depth==0:return z+1
 raise ValueError('unbalanced argument')
def arg(s,p):
 while p<len(s) and s[p].isspace():p+=1
 if s[p]=='(':return paren(s,p)
 m=re.match(r'(?:\d+\s*\+\s*j\.val|\d+|i|j\.val)',s[p:])
 if not m:raise ValueError('unrecognized argument atom: '+s[p:p+80])
 return p+m.end()
def extract(s,m,role):
 e=arg(s,m.end())
 # Preserve old ambiguous two-argument shape when first atom is itself a naked function.
 if compact(s[m.end():e]) in ('(idx)','(ref)','(bank)','(cat)'):
  e=arg(s,e)
 # Preserve output arithmetic; independently expected syntax below determines semantic role.
 if role in ('idx','ref'):
  t=re.match(r'\s*([/%])\s*2',s[e:])
  if t:e+=t.end()
 return s[m.start():e]
def audit_line(line):
 p=PAGE.match(line);r=ROUTE.match(line)
 if not (p or r):return []
 name=(p or r).group(1); size=int(p.group(2)) if p else None
 offset=int(name.split('Pg')[1])*64 if p else None
 # Page semantics from original generator theorem ordinal: page 64*n, with finite tail.
 a=f'{offset}+j.val' if p else 'i'
 norm='('+a+')'; oracleArg=f'({offset} + j.val)' if p else 'i'
 # Independent semantic schedule from ext/final contracts, not inferred by reparenthesizing raw.
 if name.startswith('ext'):
  schedule=[('idx',f'(idx) {norm}',f'idx {oracleArg}'),
            ('cat',f'(cat) {norm}',f'cat {oracleArg}'),
            ('idx',f'(idx) {norm}',f'idx {oracleArg}'),
            ('bank',f'(bank) ((idx) {norm})',f'bank (idx {oracleArg})'),
            ('idx',f'(idx) {norm}',f'idx {oracleArg}')]
 else:
  schedule=[('ref',f'(ref) {norm}%2',f'(ref {oracleArg}) % 2'),
            ('ref',f'(ref) {norm}/2',f'(ref {oracleArg}) / 2'),
            ('ref',f'(ref) {norm}%2',f'(ref {oracleArg}) % 2'),
            ('ref',f'(ref) {norm}/2',f'(ref {oracleArg}) / 2'),
            ('bank',f'(bank) {norm}',f'bank {oracleArg}'),
            ('ref',f'(ref) {norm}%2',f'(ref {oracleArg}) % 2'),
            ('ref',f'(ref) {norm}/2',f'(ref {oracleArg}) / 2'),
            ('bank',f'(bank) ((ref) {norm}/2)',f'bank ((ref {oracleArg}) / 2)'),
            ('ref',f'(ref) {norm}/2',f'(ref {oracleArg}) / 2'),
            ('cat',f'(cat) ((ref) {norm}/2)',f'cat ((ref {oracleArg}) / 2)'),
            ('ref',f'(ref) {norm}/2',f'(ref {oracleArg}) / 2')]
 # Replace only explicit function witnesses; parentheses and all application/index bytes retained.
 abstract=CHOOSE.sub(lambda m:'('+ROLE[m.group(1)]+')',line)
 matches=list(CALL.finditer(abstract))
 if len(matches)!=len(schedule):raise ValueError(f'{name}: expected {len(schedule)} calls, found {len(matches)}')
 ans=[]
 for m,(role,expected,oracle) in zip(matches,schedule):
  raw=extract(abstract,m,m.group(1))
  ok=m.group(1)==role and compact(raw)==compact(expected)
  if not ok and not p and role in ('bank','cat') and compact(raw)==compact(expected.replace('(i)','i')):ok=True
  if not ok:raise ValueError(f'{name}: source={raw!r} expected={expected!r}')
  ans.append((name,size,raw,oracle))
 return ans
def scan(path):
 b=path.read_bytes();s=b.decode('utf-8');rows=[]
 for n,l in enumerate(s.splitlines(),1):
  try:rows.extend(audit_line(l))
  except ValueError as e:raise ValueError(f'{path.name}:{n}: {e}') from e
 if not rows:raise ValueError(f'{path.name}: no supported ext/final template; not a QA pass')
 return {'source':path.name,'sha256':sha(b),'template_occurrences':len(rows),'headers':len({x[0] for x in rows})},rows
def main():
 p=argparse.ArgumentParser();p.add_argument('sources',nargs='+',type=pathlib.Path);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--lean',help='existing pinned Lean binary (optional, no installation)');a=p.parse_args()
 records=[];cases=set()
 for f in a.sources:
  r,rows=scan(f);records.append(r)
  cases.update((size,raw,oracle) for name,size,raw,oracle in rows)
 # Static fail-closed negative controls simulate exactly old external-argument and final-page syntax.
 samples=[('external','theorem extPg3 : ∀ j : Fin 64, (idx) (192+j.val) < 50 ∧ (cat) (192+j.val) = (if (idx) (192+j.val)<49 then (bank) (idx) (192+j.val) else 0) := by'),
 ('final','theorem finalPg3 : ∀ j : Fin 64, (((ref) (192+j.val)%2=0 → (ref) (192+j.val)/2 < 50) ∧ ((ref) (192+j.val)%2≠0 → (ref) (192+j.val)/2 < 50)) ∧ (bank) 192+j.val = (if (ref) (192+j.val)%2=0 then (if ((ref) (192+j.val)/2)<49 then (bank) ((ref) (192+j.val)/2) else 0) else (cat) ((ref) (192+j.val)/2)) := by')]
 negatives=[]
 for name,s in samples:
  try:audit_line(s)
  except ValueError as e:negatives.append({'name':name,'static_rejected':True,'diagnosis':str(e)})
  else:raise AssertionError('negative unexpectedly admitted')
 a.out.mkdir(parents=True,exist_ok=True)
 pos=['-- Generated exact-application parser QA only; no Mathlib, no certified target or checker credit.','import Lean','']
 for n,(size,raw,oracle) in enumerate(sorted(cases,key=lambda t:(t[0] or 0,t[1],t[2]))):
  rename=lambda expr:re.sub(r'\b(bank|idx|ref|cat)\b',lambda m:{'bank':'qaBank','idx':'qaIndex','ref':'qaFinal','cat':'qaCat'}[m.group(1)],expr)
  raw,oracle=rename(raw),rename(oracle)
  binder=f'(j : Fin {size})' if size else '(i : Nat)'
  pos.append(f'example (qaBank qaIndex qaFinal qaCat : Nat → Nat) {binder} : {raw} = {oracle} := rfl')
 (a.out/'positive.lean').write_text('\n'.join(pos)+'\n')
 (a.out/'negative_external.lean').write_text('import Lean\nexample (bank idx : Nat → Nat) (j : Fin 64) : (bank) (idx) (192+j.val) = bank (idx (192 + j.val)) := rfl\n')
 (a.out/'negative_final.lean').write_text('import Lean\nexample (bank : Nat → Nat) (j : Fin 64) : (bank) 192+j.val = bank (192 + j.val) := rfl\n')
 result={'schema':'indexed-application-qa-v1','status':'SOURCE_ONLY_STATIC_QA_PASS_NO_LEAN','files':records,'source_count':len(records),'headers':sum(x['headers'] for x in records),'exact_occurrences':sum(x['template_occurrences'] for x in records),'unique_regression_examples':len(cases),'negative_controls':negatives,'official_proof_credit':False}
 if a.lean:
  ver=subprocess.run([a.lean,'--version'],capture_output=True,text=True,check=True).stdout
  if not re.search(r'\bversion 4\.33\.1\b',ver):raise ValueError('wrong Lean version '+ver)
  results={}
  for f in ('positive.lean','negative_external.lean','negative_final.lean'):
   r=subprocess.run([a.lean,str(a.out/f)],capture_output=True,text=True,timeout=120)
   log=r.stdout+r.stderr;(a.out/(f+'.log')).write_text(log)
   expected=0 if f=='positive.lean' else 1
   if (r.returncode==0)!=(expected==0):raise ValueError('unexpected Lean result '+f+' '+log[:1000])
   if expected and 'error:' not in log:raise ValueError('negative failed for unknown reason '+f)
   results[f]={'exit':r.returncode,'log_sha256':sha(log.encode())}
  result.update(status='ACTUAL_CORE_ONLY_QA_PASS_NO_OFFICIAL_CREDIT',lean_version=ver.strip(),lean_results=results)
 (a.out/'QA-RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k!='files'},indent=2))
if __name__=='__main__':main()
