#!/usr/bin/env bash
# Dedicated HF Linux worker. No GitHub Actions dispatch, no submissions, no checker changes.
set -euo pipefail
umask 077
pkg=$(cd "$(dirname "$0")" && pwd)
cd "$pkg"
sha256sum --quiet -c SHA256SUMS
# Prefer an explicitly provisioned exact toolchain; otherwise install the official release.
if ! command -v lean >/dev/null || ! lean --version | grep -Fq '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'; then
  install=/workspace/lean-q7-4.33.1
  mkdir -p "$install"
  curl --fail --location --retry 2 --max-time 1200 -o "$install/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
  tar --zstd --extract --file "$install/lean.tar.zst" --directory "$install"
  export PATH="$install/lean-4.33.1-linux/bin:$PATH"
fi
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
work=/workspace/work
mkdir -p "$work/evidence"
test ! -e "$work/FC" || { echo "Refusing to reuse a non-fresh FC checkout"; exit 3; }
export GIT_TERMINAL_PROMPT=0
# Fail before check mode if the exact Mathlib cache cannot be provisioned.
bash check-leaves.sh probe "$work" > "$work/evidence/probe.log" 2>&1 || { tail -30 "$work/evidence/probe.log"; exit 4; }
bash check-leaves.sh warm "$work" > "$work/evidence/warm.log" 2>&1 || { tail -30 "$work/evidence/warm.log"; exit 5; }
test -z "$(git -C "$work/FC" status --porcelain)" || { echo 'Warm checkout is not clean';exit 6; }
cp "$work/FC/lakefile.toml" "$work/evidence/pristine-lakefile.toml"
if (( $# ));then groups=("$@");else mapfile -t groups < <(python3 -c 'import json;print(*sorted(json.load(open("cases.json"))),sep="\n")');fi
result=0
for group in "${groups[@]}";do
  python3 - "$group" <<'PY'
import json,sys
assert sys.argv[1] in json.load(open('cases.json'))
PY
  dest="$work/evidence/$group"
  mkdir "$dest"
  test -z "$(git -C "$work/FC" status --porcelain)" || { echo 'Refusing dirty FC before group';exit 7; }
  echo "Q7_BEGIN $group $(date -u +%FT%TZ)"
  set +e
  GROUP="$group" bash check-leaves.sh check "$work" > "$dest/run.log" 2>&1
  rc=$?
  set -e
  set +e
  python3 - "$group" "$dest" "$work" "$rc" <<'PY'
import pathlib,sys,json,hashlib,base64,gzip,re,shutil
g,d,w,rc=sys.argv[1],pathlib.Path(sys.argv[2]),pathlib.Path(sys.argv[3]),int(sys.argv[4])
runs=list(w.glob('result.*/'+g))
if len(runs)!=1:
 print('Q7_MISSING_VERDICT',g,rc);sys.exit(1)
r=runs[0];v=r/'verdict.json'
if not v.exists():
 print('Q7_MISSING_VERDICT',g,rc);sys.exit(1)
vbytes=v.read_bytes();j=json.loads(vbytes);log=j.get('log','')
guard='OMA guard: ok' in log
ax=re.search(r"depends on axioms:\s*\[([^\]]*)\]",log)
axioms=sorted(s.strip() for s in ax.group(1).split(',') if s.strip()) if ax else []
case=json.load(open('cases.json'))[g]
source_sha=hashlib.sha256(pathlib.Path(case['file']).read_bytes()).hexdigest()
assert source_sha==case['sha256']
summary={'group':g,'source_sha256':source_sha,'checker_exit':rc,'verdict':j.get('verdict'),'ok':j.get('ok'),'guard':guard,'axioms':axioms,'verdict_sha256':hashlib.sha256(vbytes).hexdigest()}
(d/'summary.json').write_text(json.dumps(summary,sort_keys=True)+'\n')
print('Q7_VERDICT '+json.dumps(summary,sort_keys=True))
for p in ['verdict.json','checked.sha256','check.log','lint.log','tests/lint.json','tests/ancestors.json','tests/lineage.json','tests/identifier']:
 src=r/p
 if src.exists():
  dst=d/p;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
# All chunks bounded under 4 KiB, reconstruct by group order and check full verdict SHA.
b=base64.b64encode(gzip.compress(vbytes,mtime=0)).decode();parts=[b[i:i+2800] for i in range(0,len(b),2800)]
for i,s in enumerate(parts,1):print(f'Q7_RECEIPT {g} {i}/{len(parts)} {s}')
receipt_ok=False
if (d/'checked.sha256').exists():
 receipt_ok=all(hashlib.sha256((d/n).read_bytes()).hexdigest()==h for h,n in (x.split(None,1) for x in (d/'checked.sha256').read_text().splitlines()))
if not (rc==0 and j.get('verdict')=='accepted' and j.get('ok') and guard and ax is not None and set(axioms)<={'propext','Classical.choice','Quot.sound'} and receipt_ok):sys.exit(1)
PY
  receipt_rc=$?
  set -e
  # Restore only the exact edits produced by configure_library, after rejecting any other mutation.
  python3 - "$work/FC" "$work/evidence/pristine-lakefile.toml" "$dest" <<'PY'
import subprocess,pathlib,sys,shutil
fc,pristine,d=map(pathlib.Path,sys.argv[1:])
git=lambda *a:subprocess.check_output(['git','-C',str(fc),*a],text=True)
assert git('rev-parse','HEAD').strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
status=git('status','--porcelain').splitlines()
allowed={' M lakefile.toml','?? OMAReductions/','?? OMAStatements/'}
assert set(status)<=allowed, f'Unexpected checker changes: {status!r}'
original=pristine.read_text();actual=(fc/'lakefile.toml').read_text()
opts='leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }'
def configure(text,lib):
 globs=f'globs = ["{lib}.+"]'
 if f'name = "{lib}"' not in text:return text+f'\n[[lean_lib]]\nname = "{lib}"\n{globs}\n{opts}\n'
 if globs+'\n'+opts not in text:return text.replace(globs+'\n',globs+'\n'+opts+'\n',1)
 return text
possible={original,configure(original,'OMAReductions'),configure(configure(original,'OMAReductions'),'OMAStatements')}
assert actual in possible,'Unexpected lakefile edit'
if actual!=original:
 shutil.copyfile(fc/'lakefile.toml',d/'checker-lakefile.toml')
 shutil.copyfile(pristine,fc/'lakefile.toml')
for lib in ('OMAReductions','OMAStatements'):
 p=fc/lib
 if p.exists():
  assert p.is_dir() and all(x.is_file() and x.suffix=='.lean' for x in p.iterdir()),f'Unexpected generated library contents: {p}'
  shutil.move(str(p),str(d/lib))
assert not git('status','--porcelain'),'FC restoration failed'
PY
  # A failed checker candidate is evidence, not a reason to repeat successes or weaken limits.
  if (( rc != 0 || receipt_rc != 0 ));then result=1;fi
  echo "Q7_END $group rc=$rc $(date -u +%FT%TZ)"
done
# Aggregate exact receipt material in one compressed stream, with bounded output tokens/line.
python3 - "$work/evidence" <<'PY'
import pathlib,sys,tarfile,io,gzip,base64,hashlib,json
p=pathlib.Path(sys.argv[1]);files=sorted(x for x in p.glob('*/summary.json'))
for f in files:print('Q7_FINAL '+f.read_text().strip())
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
 for d in sorted(x for x in p.iterdir() if x.is_dir()):
  for n in ['summary.json','verdict.json','checked.sha256','check.log','lint.log','tests/lint.json','tests/ancestors.json','tests/lineage.json','tests/identifier']:
   f=d/n
   if f.is_file():t.add(f,arcname=str(f.relative_to(p)),recursive=False)
arc=gzip.compress(buf.getvalue(),mtime=0);s=base64.b64encode(arc).decode()
print('Q7_AGGREGATE_SHA256 '+hashlib.sha256(arc).hexdigest())
parts=[s[i:i+2800] for i in range(0,len(s),2800)]
for i,x in enumerate(parts,1):print(f'Q7_AGGREGATE {i}/{len(parts)} {x}')
PY
exit "$result"
