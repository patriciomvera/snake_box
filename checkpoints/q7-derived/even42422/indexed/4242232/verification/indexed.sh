#!/usr/bin/env bash
# Only public pinned C4 even 112256 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
shard=$1
run_id=$2
[[ $run_id =~ ^[0-9]+$ ]] || exit 64
case "$shard" in
 left) keys=(even4_delivery42422321111 even4_delivery42422321112 even4_delivery4242232111 even4_delivery42422321121 even4_delivery42422321122 even4_delivery42422321123 even4_delivery4242232112 even4_delivery424223211 even4_delivery42422321211 even4_delivery42422321212 even4_delivery42422321213 even4_delivery4242232121 even4_delivery42422321221 even4_delivery42422321222 even4_delivery42422321223 even4_delivery4242232122 even4_delivery424223212 even4_delivery42422321) ;;
 right) keys=(even4_delivery42422322111 even4_delivery42422322112 even4_delivery4242232211 even4_delivery42422322121 even4_delivery42422322122 even4_delivery42422322123 even4_delivery42422322124 even4_delivery4242232212 even4_delivery424223221 even4_delivery424223222111 even4_delivery424223222112 even4_delivery42422322211 even4_delivery42422322212 even4_delivery42422322213 even4_delivery4242232221 even4_delivery42422322221 even4_delivery42422322222 even4_delivery42422322223 even4_delivery4242232222 even4_delivery424223222 even4_delivery42422322 even4_delivery4242232) ;;
 *) exit 64 ;;
esac
printf 'Q7_PLAN %s %s\n' "$shard" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "HF WORK $work"
python3 -I - "$pkg" "$shard" "${keys[@]}" <<'PY'
import concurrent.futures,hashlib,json,pathlib,sys,subprocess
pkg=pathlib.Path(sys.argv[1]);group=sys.argv[2];keys=sys.argv[3:]
checksum,total,parts='c36ecc81e4a78f6ced33d29c7d41b4d6919f201e6e26797693d259f336a8e34a',354,0
base='https://raw.githubusercontent.com/patriciomvera/snake_box/5ebcbcf387547f64d9e92dc2ada2778443b5b7b8/checkpoints/q7-even-42422-membership/'
def fetch(p):
 f=pkg/p;f.parent.mkdir(parents=True,exist_ok=True)
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+p,'-o',str(f)],check=True)
 assert hashlib.sha256(f.read_bytes()).hexdigest()==pins[p],p
pins={'SHA256SUMS':checksum}
fetch('SHA256SUMS')
pins={p:h for h,p in (line.split() for line in (pkg/'SHA256SUMS').read_text().splitlines())}
fetch('manifest.json')
if parts:
 f=pkg/'cases.json'
 with f.open('xb') as out:
  for i in range(parts):
   out.write(subprocess.check_output(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+f'cases.json.part{i:03d}']))
 assert hashlib.sha256(f.read_bytes()).hexdigest()==pins['cases.json']
else:fetch('cases.json')
m=json.loads((pkg/'manifest.json').read_text());cs=json.loads((pkg/'cases.json').read_text())
assert len(m)==total and set(cs)=={'even4_delivery'+k for k in m}
side=group;group='4242232'
m={k:v for k,v in m.items() if k.startswith(group)}
assert len(m)==40
common=cs['even4_delivery'+group]['inputs']
for k,v in m.items():
 c=cs['even4_delivery'+k];a=[m[k[:i]] for i in range(len(group),len(k))]
 assert c['target']==v['target'] and c['file']==v['file'] and c['sha256']==pins[c['file']]==v['sha256']
 assert c['inputs']==common+[x['file'] for x in a] and v['ancestors']==[x['sha256'] for x in a]
 assert c['subgoals'] in (0,2,3,4) and all(k+str(i) in m for i in range(1,c['subgoals']+1))
 if k!=group:assert k[:-1] in m and 1<=int(k[-1])<=cs['even4_delivery'+k[:-1]]['subgoals']
files={p for p in pins if '/' not in p}
for k in ['even4_delivery'+x for x in m]:
 c=cs[k];files.update([c['file'],*c['inputs']])

with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(fetch,sorted(files-{'manifest.json','cases.json'})))
stage=pkg.parent/'convert';stage.mkdir()
for name,ref,src,checksum2 in [
 ('stage.py','2eeedca0902772c54aef9f1de9fd72135b72d8f7','indexed/4242232/verification/stage.py','107ba454cc020a85d6f15c4ce39fcae2647605c8efd8484433fe3b86d7200a68'),
 ('emit.py','f4377998a9b9e48ad489b19138b8dd70a47b56ad','indexed/emit.py','1ee626505aa200813b4600bf000d21edf34e771559d431219799e6bd93cd79cc'),
 ('splice.py','0be1b574937a595540cd33d44f0065204b6909db','warm/splice.py','c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a')]:
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/checkpoints/q7-derived/even42422/'+src
 blob=subprocess.check_output(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url])
 assert hashlib.sha256(blob).hexdigest()==checksum2
 (stage/name).write_bytes(blob)
o=stage/'out'
subprocess.run([sys.executable,'-E','-s','-B',str(stage/'stage.py'),str(pkg),str(o)],check=True)
raw=(o/'scope.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='501fe48b3901cfc9f3be41c7b87a7c24c04d7313af8c73f2dd617f201aaebdfb'
scope=json.loads(raw);tree=scope['tree']
assert keys==['even4_delivery'+x for x in scope['plan'][side]]
assert set(tree)==set(m)
for x,v in tree.items():
 c=cs['even4_delivery'+x];f=c['file'];p=o/(x+'.lean')
 if p.exists():(pkg/f).write_bytes(p.read_bytes())
 h=hashlib.sha256((pkg/f).read_bytes()).hexdigest()
 assert h==v['source'] and c['target']==v['target'] and v['ancestors']==[pins[p] for p in c['inputs']]
 pins[f]=c['sha256']=h
q=pkg/'cases.json';q.write_text(json.dumps(cs,sort_keys=True));pins['cases.json']=hashlib.sha256(q.read_bytes()).hexdigest()
for k in keys:
 c=cs[k]
 print('Q7_LINEAGE',k,c['sha256'],*[pins[p] for p in c['inputs']],flush=True)
(pkg/'SHA256SUMS').write_text(''.join(pins[p]+'  '+p+'\n' for p in sorted(files)))
PY
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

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

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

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
source_tree=$oma
cd "$out"

one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

declare -A passed=()
result=0
for key in "${keys[@]}"; do
  if [[ $key == even4_delivery4242232 ]]; then
    [[ $result == 0 ]] || { echo "Q7_BLOCKED $key"; exit 1; }
    python3 -I - "$run_id" <<'JOIN'
import json,subprocess,time,sys
for i in range(120):
 q=subprocess.run(['curl','-q','-fsSL','--max-time','15','https://api.github.com/repos/patriciomvera/snake_box/actions/runs/'+sys.argv[1]+'/jobs?per_page=100'],capture_output=True)
 if not q.returncode:
  jobs=[v for v in json.loads(q.stdout)['jobs'] if v['name']=='verify (left)']
  if len(jobs)==1 and jobs[0]['status']=='completed':
   assert jobs[0]['conclusion']=='success',jobs[0]['id']
   print('Q7_LEFT_OK',jobs[0]['id']);break
 time.sleep(60)
else:raise SystemExit('No accepted left job observed')
JOIN
  else
    blocked=0
    for i in 1 2 3 4;do
      child="$key$i"
      if [[ " ${keys[*]} " == *" $child "* && -z ${passed[$child]:-} ]];then blocked=1;fi
    done
    if [[ $blocked == 1 ]];then echo "Q7_BLOCKED $key";result=1;continue;fi
  fi
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_HF_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_HF_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    passed[$key]=1
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
