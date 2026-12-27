#!/usr/bin/env bash
# Public-only four required measured OOM candidate batch, staged source hash and identical official checker.
set -euo pipefail
umask 077
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unset GH_TOKEN GITHUB_TOKEN
export PATH="$HOME/.elan/bin:$PATH"
if [[ $# -lt 1 ]]; then echo "Pass exact unaccepted retry keys; never rerun accepted/live"; exit 64; fi
work="$(mktemp -d /tmp/square5-hf.XXXXXXXX)"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run"
echo "HF WORK $work"
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
elan default "$ELAN_TOOLCHAIN"
lean --version

# Candidate-only wrapper. Parent must wait for actual full layer-repaired checker acceptance before launch.
manifest="$work/root312.json"
curl --proto '=https' --retry 3 --retry-all-errors -fsSL "https://raw.githubusercontent.com/patriciomvera/snake_box/80ead8ff1396abc60cfbb0beaf4fd05067a1fd97/checkpoints/q7-derived/c5-square-closure-audit/high-memory-four-oom-manifest.json" -o "$manifest"
echo "b5ba2c33dbc3a5d484653d5d79a32de067d1b88282053534a087b1ccca58bc54  $manifest" | sha256sum -c -
python3 - "$pkg" "$manifest" "$@" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); m=json.load(open(sys.argv[2])); keys=sys.argv[3:]
assert len(keys)==len(set(keys)) and set(keys)<=set(m['retryGroups']) and keys
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+m['revision']+'/checkpoints/q7-sq3-direct/'
def get(path):
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',base+path,'-o',str(f)],check=True)
    return f.read_bytes()
def digest(x): return hashlib.sha256(x).hexdigest()
orig=get('cases.json')
assert hashlib.sha1(b'blob '+str(len(orig)).encode()+b'\x00'+orig).hexdigest()==m['caseBlob']
full=json.loads(orig)
assert set(m['cases'])=={k for k in full if k.startswith('square5_delivery312')}|set(m['packed'])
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
    if k in m['layerRepair']:
        import re
        a=m['layerRepair'][k];f=pkg/c['file'];t=f.read_text()
        assert digest(f.read_bytes())==a['oldSHA']
        pos='by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all'
        neg='by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢'
        lines=t.split('\n');changes=[]
        for j,line in enumerate(lines):
            if pos in line:
                z=re.search(r'jall \(\d+, (true|false), true\)',lines[j-1]);assert z
                layer=0 if z[1]=='true' else 1
                lines[j]=line.replace(pos,f'(C5Format.layer{layer}_iff s q i).mpr hs')
                changes.append(dict(line=j+1,kind='positive',layer=layer))
            elif neg in line:
                z=re.search(r'jall \(\d+, (true|false), false\)',line)
                if z is None:continue
                layer=0 if z[1]=='true' else 1
                lines[j]=line.replace(neg,f'(C5Format.layer{layer}_iff s q i).mp hl')
                changes.append(dict(line=j+1,kind='negative',layer=layer))
        t='\n'.join(lines);assert pos not in t and changes==a['changes']
        if changes:t=t.replace('\nnamespace C5Leaf\n',m['layerHelper']+'\nnamespace C5Leaf\n')
        f.write_text(t)
        assert digest(f.read_bytes())==a['newSHA'] and len(f.read_bytes())==a['bytes']<=512*1024
        hashes[c['file']]=a['newSHA'];c['sha256']=a['newSHA']
    if k in m['packed']:
        a=m['packed'][k];old=pkg/c['file'];assert digest(old.read_bytes())==c['sha256']
        f=pkg/a['directFile'];f.parent.mkdir(parents=True,exist_ok=True)
        url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+a['sourceRef']+'/'+a['sourcePath']
        subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
        b=f.read_bytes()
        assert len(b)==a['bytes']<=512*1024 and digest(b)==a['sha']
        assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==a['blob']
        c['file']=a['directFile'];c['sha256']=a['sha'];c['subgoals']=a['subgoals']
        hashes[c['file']]=a['sha']
    print('HF_PIN',k,c['sha256'],c['target'],flush=True)
(pkg/'cases.json').write_text(json.dumps({k:full[k] for k in keys},indent=2)+'\n')
hashes['cases.json']=digest((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
(pkg/'keys.txt').write_text('\n'.join(keys)+'\n')
PY
run="$work/run"
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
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
# Fetch one pinned checker checkout as in original check-leaves.sh, then clone it per case.
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
oma="$run/oma-pinned"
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
    if [[ -f "$run/receipts/$key/verdict.json" ]]; then
      python3 - "$key" "$run/receipts/$key/verdict.json" <<'PY'
import gzip,base64,sys,pathlib
b=base64.b64encode(gzip.compress(pathlib.Path(sys.argv[2]).read_bytes(),mtime=0)).decode()
c=[b[i:i+3000] for i in range(0,len(b),3000)]
for i,x in enumerate(c,1): print('Q7_HF_REJECTED_RECEIPT',sys.argv[1],i,len(c),x,flush=True)
PY
    fi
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
