#!/usr/bin/env bash
# Offline transport only; official Lean/checker files unchanged. No submit or dispatch.
set -euo pipefail
umask 077
[[ $# == 4 && ( "$1" == --dry || "$1" == --check ) ]] || { echo 'usage: --dry|--check DEDICATED_WARM_FC ABSOLUTE_NEW_WORK GROUP_ID'; exit 64; }
mode=$1; fc=$2; work=$3; shard=$4; [[ "$shard" =~ ^G02[12]Finish[1-4]$ ]]
[[ "$work" == /* && ! -e "$work" ]]
pkg="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$work/receipts"
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS; sha256sum --quiet -c COMPLEMENTARY-SHA256SUMS; sha256sum --quiet -c COMPLEMENTARY-RESIDUAL-SHA256SUMS; sha256sum --quiet -c COMPLEMENTARY-FINISH-SHA256SUMS)
bash "$pkg/prepare-oma-offline.sh" "$pkg/oma-vendor" "$pkg/oma-objects.txt" "$work/oma" "$pkg/oma-metadata" > "$work/offline.log" 2>&1
oma="$work/oma"
export OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
unset OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES LEAN_PATH LEAN_SRC_PATH
if [[ "$mode" == --check ]]; then
  export OMA_FC="$(realpath "$fc")"
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
  (cd "$OMA_FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$work/warm-readiness.log" 2>&1
  # Dedicated warm FC only. Don't reuse another worker's open mutable tree.
  test -z "$(git -C "$OMA_FC" status --porcelain)"
  python3 - "$OMA_FC/lakefile.toml" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);t=p.read_text()
if 'name = "OMAReductions"' not in t:
 p.write_text(t+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
  mkdir -p "$OMA_FC/OMAReductions"
fi
python3 - "$pkg" "$oma" "$work" "$mode" "$shard" <<'PY'
import base64,gzip,hashlib,json,os,pathlib,re,shutil,subprocess,sys
pkg,oma,work=map(pathlib.Path,sys.argv[1:4]);mode=sys.argv[4];shard=sys.argv[5]
cases=json.loads((pkg/'cases-complementary-residual.json').read_text())
assert list(cases)==["R1221122_root","R1221122_inherited","R1221122_new","R1221211_root","R1221211_inherited","R1221211_new","R1221212_root","R1221212_inherited","R1221212_new","R1221221_root","R1221221_inherited","R1221221_new","R1221222_root","R1221222_inherited","R1221222_new","R1222112_root","R1222112_inherited","R1222112_new","R1222121_root","R1222121_inherited","R1222121_new","R1222122_root","R1222122_inherited","R1222122_new","R1222211_root","R1222211_inherited","R1222211_new","R1222212_root","R1222212_inherited","R1222212_new","R1222221_root","R1222221_inherited","R1222221_new","R1222222_root","R1222222_inherited","R1222222_new"]
groups=json.loads((pkg/'groups-complementary-finish.json').read_text())
assert groups=={"G021Finish1":["R1221122_inherited","R1221122_new","R1221211_inherited","R1221211_new"],"G021Finish2":["R1221212_inherited","R1221212_new","R1221221_inherited","R1221221_new"],"G021Finish3":["R1221222_inherited","R1221222_new"],"G022Finish1":["R1222112_inherited","R1222112_new","R1222121_inherited","R1222121_new"],"G022Finish2":["R1222122_inherited","R1222122_new","R1222211_inherited","R1222211_new"],"G022Finish3":["R1222212_inherited","R1222212_new","R1222221_inherited","R1222221_new"],"G022Finish4":["R1222222_inherited","R1222222_new"]}
assert mode=='--dry' or shard in groups
keys=groups[shard];assert all(cases[k]['type']=='step' for k in keys)
cases={k:cases[k] for k in keys};print('EXACT_SELECTOR',shard,*cases,flush=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for k,c in cases.items():
  dest=work/'receipts'/k;dest.mkdir()
  staged=[]
  try:
    for rel,h in c['ancestors']:
      src=pkg/rel;out=oma/'reductions'/src.name;assert sha(src)==h
      if out.exists():assert sha(out)==h
      else:shutil.copyfile(src,out);staged.append(out)
    src=pkg/c['file'];out=oma/c['file'];out.parent.mkdir(exist_ok=True)
    assert sha(src)==c['sha'] and not out.exists()
    shutil.copyfile(src,out);staged.append(out)
    pp=subprocess.run(['python3','-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True,capture_output=True,check=True).stdout.splitlines()
    present=subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*pp],cwd=oma,text=True).splitlines()
    assert not present,(k,present)
    lineage={'checkerRevision':os.environ['OMA_LINT_BASE'],'sourceSHA':c['sha'],'orderedAncestors':c['ancestors'],'basePaths':pp,'present':present,'target':c['target']}
    (dest/'lineage.json').write_text(json.dumps(lineage,indent=2)+'\n')
    lint=dest/'lint.json';ll=dest/'lint.log'
    with ll.open('wb') as log:
      rc=subprocess.run(['bash','tools/check.sh',c['file'],str(lint),'--batch-lint-only'],cwd=oma,stdout=log,stderr=subprocess.STDOUT).returncode
    l=json.loads(lint.read_text())
    assert rc==0 and l['ok'] and l['target']==c['target'] and l['type']==c['type'] and len(l.get('hypotheses',[]))==c['hypotheses'],(k,l)
    assert l['imports']==c['parentModule']
    print('STATIC_LINT_OK',k,c['sha'],flush=True)
    if mode=='--check':
      fc=pathlib.Path(os.environ['OMA_FC']);module=c['parentModule']
      mkey=hashlib.sha256(module.encode()).hexdigest()
      if not (work/('warm-'+mkey+'.ok')).exists():
        with (dest/'ancestor-stage.log').open('wb') as log:
          subprocess.run(['timeout','120','lean','--run',str(oma/'tools/oma_stage.lean'),str(oma),module],cwd=fc,stdout=log,stderr=subprocess.STDOUT,check=True)
        with (dest/'ancestors.json').open('wb') as log:
          subprocess.run(['python3','-I',str(oma/'tools/lint.py'),'--merged',str(fc),module],cwd=fc,stdout=log,check=True)
        a=json.loads((dest/'ancestors.json').read_text());assert a['ok'] and len(a['checked'])==len(c['ancestors'])
        with (dest/'ancestor-warm.log').open('wb') as log:
          subprocess.run(['/usr/bin/time','-v','timeout','3600','lake','build',module],cwd=fc,stdout=log,stderr=subprocess.STDOUT,check=True)
        (work/('warm-'+mkey+'.ok')).write_text(module+'\n')
      v=dest/'verdict.json'
      with (dest/'check.log').open('wb') as log:
        rc=subprocess.run(['/usr/bin/time','-v','bash','tools/check.sh',c['file'],str(v)],cwd=oma,stdout=log,stderr=subprocess.STDOUT).returncode
      j=json.loads(v.read_text());m=re.search(re.escape("'"+j['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',j.get('log',''))
      assert sha(out)==c['sha'] and rc==0 and j['verdict']=='accepted' and j['ok'] and j['target']==c['target'] and 'OMA guard: ok' in j['log'] and m and set(filter(None,re.split(r',\s*',m[1].strip())))<= {'propext','Classical.choice','Quot.sound'},(k,j)
      print('ACTUAL_ACCEPTED',k,c['sha'],sha(v),flush=True)
    with (dest/'checked.sha256').open('w') as h:
      for p in sorted(dest.iterdir()):
        if p.name!='checked.sha256':h.write(sha(p)+'  '+p.name+'\n')
    if mode=='--check':
      raw={p.name:base64.b64encode(p.read_bytes()).decode() for p in sorted(dest.iterdir()) if p.is_file()}
      payload=gzip.compress(json.dumps(raw,sort_keys=True,separators=(',',':')).encode(),mtime=0)
      digest=hashlib.sha256(payload).hexdigest();enc=base64.b64encode(payload).decode();chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
      for i,ch in enumerate(chunks,1):print('Q7_TRI_RECEIPT',k,digest,f'{i}/{len(chunks)}',ch,flush=True)
  finally:
    for f in staged:f.unlink()
print('ALL_EXACT_'+('ACTUAL_ACCEPTED' if mode=='--check' else 'STATIC_LINT_OK'),len(cases),flush=True)
PY
