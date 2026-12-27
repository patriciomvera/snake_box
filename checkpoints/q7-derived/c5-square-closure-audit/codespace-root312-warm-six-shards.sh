#!/usr/bin/env bash
# Public-only root312 shard on existing authorized warm Codespace. No cold build.
set -euo pipefail
umask 077
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unset GH_TOKEN GITHUB_TOKEN
export PATH="$HOME/.elan/bin:$PATH"
if [[ $# != 1 || ! $1 =~ ^[1-6]$ ]]; then echo "Pass exactly one audited shard number 1..6; never rerun accepted/live shard"; exit 64; fi
work="$(mktemp -d /tmp/square5-hf.XXXXXXXX)"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run"
echo "HF WORK $work"
for c in git curl python3 lean lake; do command -v "$c" >/dev/null || exit 69; done
command -v gh >/dev/null || exit 69
: "${Q7_WARM_FC:?Set exact existing idle pinned FC directory}"
test -d "$Q7_WARM_FC/.lake/build"
lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# Candidate-only wrapper. Parent must wait for full corrected representative cb2c0a53... acceptance before launch.
manifest="$work/root312.json"
curl --proto '=https' --retry 3 --retry-all-errors -fsSL "https://raw.githubusercontent.com/patriciomvera/snake_box/2d6988becb0880b8eac575e04709a75d72113bf3/checkpoints/q7-derived/c5-square-closure-audit/v4-root312-validated-header-shards.json" -o "$manifest"
echo "2b34778a96c8dbb53f70302a8bfc17e21363f6cf312166a380a4e027d813706b  $manifest" | sha256sum -c -
python3 - "$pkg" "$manifest" "$1" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); m=json.load(open(sys.argv[2])); shard=int(sys.argv[3]); keys=m['shards'][shard-1]
assert len(keys)==26 and len(set(keys))==26 and 'square5_delivery312222' not in keys
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+m['revision']+'/checkpoints/q7-sq3-direct/'
def get(path):
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',base+path,'-o',str(f)],check=True)
    return f.read_bytes()
def digest(x): return hashlib.sha256(x).hexdigest()
orig=get('cases.json')
assert hashlib.sha1(b'blob '+str(len(orig)).encode()+b'\x00'+orig).hexdigest()==m['caseBlob']
full=json.loads(orig)
assert set(m['cases'])=={k for k in full if k.startswith('square5_delivery312')}
files=set()
for k in keys:
    c=full[k]; a=m['cases'][k]
    assert c['file']==a['source'] and c['sha256']==a['sha'] and c['subgoals']==a['subgoals'],k
    assert digest(''.join(m['ancestorSHA'][p]+'\n' for p in c['inputs']).encode())==a['ancestorDigest'],k
    files.add(c['file']);files.update(c['inputs'])
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt']
files.update(tools)
def retrieve(path):
    data=get(path);h=digest(data)
    assert h==m['ancestorSHA'][path],path
    return path,h
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(retrieve,sorted(files)))
# Header-only source was independently kernel-accepted on exact Lean4.33.1/Mathlib.
hd=m['header']
hp=pkg/'validated-header.lean'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+hd['sourceRef']+'/'+hd['sourcePath']
subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(hp)],check=True)
assert digest(hp.read_bytes())==hd['sourceSHA']
header=hp.read_text().split('\n#print axioms CertH5.Sinz.badCols_bound')[0]
assert digest(header.encode())==hd['headerSHA']
hp.unlink()
old='      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]\n      omega'
for k in keys:
    c=full[k]
    if k in m['repair']:
        a=m['repair'][k];f=pkg/c['file'];t=f.read_text()
        assert digest(f.read_bytes())==a['sourceSHA']
        first=t.index('\n')+1; end=t.index('\nnamespace C5Leaf\n')
        assert digest(t[first:end].encode())==hd['oldHeaderSHA']
        t=t[:first]+header+t[end:]
        if a['patch'] is not None:
            assert t.count(old)==1
            assert 'have hk : k ∈ ['+', '.join(map(str,a['bits']))+']' in t
            t=t.replace(old,a['patch'])
        f.write_text(t)
        assert digest(f.read_bytes())==a['newSHA'] and len(f.read_bytes())<=512*1024
        hashes[c['file']]=a['newSHA'];c['sha256']=a['newSHA']
    print('HF_PIN',k,c['sha256'],c['target'],flush=True)
(pkg/'cases.json').write_text(json.dumps({k:full[k] for k in keys},indent=2)+'\n')
hashes['cases.json']=digest((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
(pkg/'keys.txt').write_text('\n'.join(keys)+'\n')
PY
run="$work/run"
ln -s "$(realpath "$Q7_WARM_FC")" "$run/FC"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}

# Existing warmed FC only. Preserve generated objects by moving to isolated work dir.
clean_generated
test "$(git -C "$run/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(
  cd "$run/FC"
  sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
  python3 -B "$pkg/pins.py"
  lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox
)
# Fetch one pinned checker checkout as in original check-leaves.sh, then clone it per case.
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
oma="$run/oma-pinned"
if [[ -n "${Q7_WARM_OMA:-}" && -d "$Q7_WARM_OMA/.git" ]] && git -C "$Q7_WARM_OMA" cat-file -e "$OMA_LINT_BASE^{commit}"; then
  cp -a "$Q7_WARM_OMA" "$oma"
  cd "$oma"
  # This copy only: remove generated submissions, restore pinned exact checker.
  git reset --hard "$OMA_LINT_BASE"
  git clean -fdx
  python3 - "$pkg/oma-objects.txt" "$OMA_LINT_BASE" <<'PY'
import hashlib,pathlib,subprocess,sys
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    blob,checksum,name=line.split()
    assert subprocess.check_output(['git','ls-tree',sys.argv[2],'--',name]).decode().split()[2]==blob
    data=subprocess.check_output(['git','cat-file','blob',blob])
    assert hashlib.sha256(data).hexdigest()==checksum
    assert pathlib.Path(name).read_bytes()==data
PY
else
  git init -q "$oma"
  cd "$oma"
  git remote add origin https://github.com/lefttosolve2/open-math-agents.git
  for wait_time in 0 30 60 120; do
      sleep "$wait_time"
      if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
  done
  python3 -B "$pkg/fetch-inputs.py"
  cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
  git checkout -q --detach "$OMA_LINT_BASE"
fi
test "$(git rev-parse HEAD)" = "$OMA_LINT_BASE"
mkdir "$run/receipts"
one() {
  set -euo pipefail
  local key="$1" dest="$run/receipts/$1" rc=0
  mkdir "$dest"
  cp -a "$oma" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
  local candidate id
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  test ! -e .oma/verdict.json
  bash tools/oma.sh check "$id" > "$dest/check.log" 2>&1 || rc=$?
  echo "Client exit $rc" >> "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PY
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  sha256sum -c checked.sha256 >/dev/null
  python3 - "$key" "$dest" <<'PY'
import base64,gzip,pathlib,sys
key,p=sys.argv[1],pathlib.Path(sys.argv[2])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    data=base64.b64encode(gzip.compress((p/f).read_bytes(),mtime=0)).decode()
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
  echo "Q7_HF_ACCEPTED $key"
}
result=0
while IFS= read -r key; do
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key")
  rc=$?
  set -e
  if [[ $rc != 0 ]]; then
    echo "Q7_HF_UNVERIFIED $key exit=$rc"
    for l in lint.log check.log; do [[ ! -f "$run/receipts/$key/$l" ]] || tail -c 2000 "$run/receipts/$key/$l"; done
    result=1
  fi
done < "$pkg/keys.txt"
# Highly redundant receipt files also compressed jointly to fit the tail. Monitor per-case output while running.
python3 - "$run/receipts" <<'PY'
import pathlib,json,base64,gzip,sys
p=pathlib.Path(sys.argv[1])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
out={}
for d in sorted(p.iterdir()):
    if (d/'checked.sha256').exists():
        out[d.name]={f:base64.b64encode((d/f).read_bytes()).decode() for f in files}
# Compress textual original files once across cases, not already compressed per-file data.
raw={k:{f:base64.b64decode(v).decode() for f,v in a.items()} for k,a in out.items()}
data=base64.b64encode(gzip.compress(json.dumps(raw,separators=(',',':')).encode(),mtime=0)).decode()
if len(data)>65000:
    print('Q7_HF_BATCH_TOO_LARGE use live per-case receipts',len(data))
else:
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_BATCH_RECEIPTS',i,len(chunks),c,flush=True)
print('Q7_HF_BATCH_END',len(out),'accepted')
PY
exit "$result"
