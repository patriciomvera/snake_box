#!/usr/bin/env bash
# Only public pinned C4 even 000356 sources. No job dispatch or submission.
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
 g4|g5|g6|g7a) ;;
 *) exit 64 ;;
esac
work=$(mktemp -d /tmp/q7-even112.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir "$run"
echo "HF WORK $work"
python3 -I - "$work" "$shard" <<'PY'
from pathlib import Path
import concurrent.futures,hashlib,sys,subprocess,json,os,shutil
work=Path(sys.argv[1]);g=sys.argv[2];out=work/'pkg'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def fetch(url,p,h):
 p.parent.mkdir(exist_ok=True,parents=True)
 if 'LOCAL_222' in os.environ:
  root=Path(os.environ['LOCAL_222'])
  src=root/'next'/p.name if p.parent==work else (root/'em' if 'emergency' in url else root/'next/input')/p.relative_to(work/p.relative_to(work).parts[0])
  if not src.exists():src=root/'em'/p.name
  shutil.copyfile(src,p)
 else:
  subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','8','--retry-max-time','360','--retry-all-errors','-fsSL',url,'-o',p],check=True)
 assert sha(p)==h,p
remote='https://raw.githubusercontent.com/patriciomvera/snake_box/'
for line in """51b8158acab182efec57e35cefbab28d483e5a10cebe2d2b8b5009b97d6ece93  select_scope.py
1f21dd7b89db7ad523f4ec9efba512fccc3fd304359658075c75f0c2905e4de4  emit.py
c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a  splice.py
92fa2d9fb09be09bab5b70fcf5cd9bd1b7cba7321b6ac395ae188b2eb08b5ec7  dry.json
e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665  plan.json""".splitlines():
 h,f=line.split()
 fetch(remote+'1a8a5d756782e06f14d8b7c8c215dcd8f4158ef5/checkpoints/q7-derived/even42422/indexed/424222/'+f,work/f,h)
plan=json.loads((work/'plan.json').read_bytes());keys=plan['groups'][g]
for f,h in [('alias.py','9161277546ec25fa1f9d0c81a71c4d8a3d9b46ededb61ad8681da20870c8eef7'),('alias.json','8c5241615483f3364c4f5f9a1e8f061e56f2570a612ee21e32440cb5b35d2ecd'),('checked.json','11e3981aeec647c773f97a36299620d45a6dd7e4609d52d0b7f4c19bcd7b1149')]:
 fetch(remote+'27be5fd47c8b1189a6442aa8e0b57b163906ffe7/checkpoints/q7-derived/even42422/indexed/424222/'+f,work/f,h)
sys.path.insert(0,str(work))
from alias import repair
delta=json.loads((work/'alias.json').read_bytes())
prior=json.loads((work/'checked.json').read_bytes())['rows']
for parent in plan['requires'].get(g,[]):
 assert all(prior[k]['closed'] for k in plan['groups'][parent])
for name,h in [('q7-even-42422-membership','c36ecc81e4a78f6ced33d29c7d41b4d6919f201e6e26797693d259f336a8e34a'),('q7-even-emergency','a2ce946db20c6e47ac38bb87350dfe371afe895fb965d0e27d609c758994818d')]:
 base=remote+plan['packages']+'/checkpoints/'+name+'/'
 emergency=name.endswith('emergency')
 if emergency and g!='g1':continue
 d=work/name
 fetch(base+'SHA256SUMS',d/'SHA256SUMS',h)
 pins={p:a for a,p in (l.split()for l in(d/'SHA256SUMS').read_text().splitlines())}
 def get(p):fetch(base+p,d/p,pins[p])
 get('cases.json')
 cs=json.loads((d/'cases.json').read_bytes())
 files=set()
 if not emergency:
  get('manifest.json');m=json.loads((d/'manifest.json').read_bytes())
  tools={p:pins[p]for p in pins if '/' not in p and p not in ('manifest.json','cases.json')}
  files.update(tools)
  roots=set()
  for k in keys:
   if k not in m:continue
   while k[:-1] in m:k=k[:-1]
   roots.add(k)
  files.update(v['file'] for k,v in m.items() if k.startswith(tuple(roots)))
 for k in keys:
  c=cs.get('even4_delivery'+k)
  if c:files.update([c['file'],*c['inputs']])
 with concurrent.futures.ThreadPoolExecutor(2)as pool:list(pool.map(get,sorted(files)))
p=work/'q7-even-42422-membership'
subprocess.run([sys.executable,'-B',work/'select_scope.py',g,p,work/'q7-even-emergency',out],check=True)
for f,h in json.loads((work/'dry.json').read_bytes())[g].items():assert sha(out/f)==h
for f,h in tools.items():shutil.copyfile(p/f,out/f);assert sha(out/f)==h
cs=json.loads((out/'cases.json').read_bytes())
files=set(tools)|{'cases.json','nodes.json','order.json'}
seen={k for k,v in prior.items() if v['closed']}
allow={"g4":["424222121114"],"g5":["4242221311121","42422213113"],"g6":["424222141111"],"g7a":["4242222111131","4242222111221"]}[g]
assert all(k in keys and k not in seen and all(c in seen for c in prior[k]['children']) for k in allow)
keys=allow
assert keys
for k in keys:
 v=plan['nodes'][k];key='even4_delivery'+k
 assert not prior[k]['accepted']
 if k in delta:
  assert not v['subgoals']
  path=out/v['file']
  data,change=repair(path.read_bytes(),v)
  assert change==delta[k]
  path.write_bytes(data)
  cs[key]['sha256']=v['source']=change['source']
  v['ordered_chain']=change['ordered_chain'];v['bytes']=len(data)
 elif 'job' in prior[k]:
  assert v['subgoals'] and 'reason' in prior[k] and prior[k]['reason']=='no accepted verdict'
for name,obj in [('cases.json',{'even4_delivery'+k:cs['even4_delivery'+k] for k in keys}),('nodes.json',{k:plan['nodes'][k]for k in keys}),('order.json',['even4_delivery'+k for k in keys])]:
 (out/name).write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
with (work/'schedule').open('w')as fp:
 for k in keys:
  v=plan['nodes'][k];key='even4_delivery'+k;c=cs[key]
  assert k not in plan['accepted'] and k not in seen
  assert [sha(out/f)for f in c['inputs']+[c['file']]]==v['ancestors']+[v['source']]
  assert all(k+str(i+1) in seen for i in range(v['subgoals']))
  seen.add(k);files.update(c['inputs']+[c['file']])
  print('Q7_LINEAGE',key,v['source'],*v['ancestors'])
  print(key,*['even4_delivery'+k+str(i+1) for i in range(v['subgoals']) if k+str(i+1) in keys],file=fp)
(out/'SHA256SUMS').write_text(''.join(sha(out/f)+'  '+f+'\n'for f in sorted(files)))
PY
echo "Q7_PLAN $shard $(cut -d' ' -f1 "$work/schedule"|paste -sd' ')"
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
while read -r -u 9 key children; do
  blocked=0
  for child in $children;do
    if [[ -z ${passed[$child]:-} ]];then blocked=1;continue;fi
    (cd "$out/$child" && sha256sum --quiet -c checked.sha256) || blocked=1
  done
  if [[ $blocked == 1 ]];then echo "Q7_BLOCKED $key";result=1;continue;fi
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
done 9<"$work/schedule"
exit "$result"
