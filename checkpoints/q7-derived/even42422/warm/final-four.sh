#!/usr/bin/env bash
# Only public pinned C4 even 112256 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
shard=4242231
keys=(even4_delivery42422313121 even4_delivery42422313213 even4_delivery42422314112 even4_delivery42422314121)
(( $#==0 )) || exit 64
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
replacements={"even4_delivery42422313121":["78624719ffec448088476fa137d7cef2bb1cb1caa53278763de1948caff1f535",["108b96441cfb6da4153d769e69420690bb0bb2038aa7eff5ae44ce95f06bad99","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","3cc1ad06c586b5cd20e2d40551d51478847171b9c704661a2d9332292daf414d","3304947398bd7c7eba44bfa48f185780d8ec9087d606e54f8dd030f42ff0786f","0df4421a923108ea1d3e5c304d1b753984c071bce622c0e9247a52d3399d97c6","abfd6aa29ec25666896d8e8e7b7e2f3a513ad69ef41295ba5b5608250b0748cf"]],"even4_delivery42422313213":["f621c31947a962f227a05ab3502bbfef3d3cbf5f07f54207aace260a092c1dbf",["5eb2e533cb0f5b261e52bef53ea1465dbd858214bf212034d9e940dade544e32","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","3cc1ad06c586b5cd20e2d40551d51478847171b9c704661a2d9332292daf414d","3304947398bd7c7eba44bfa48f185780d8ec9087d606e54f8dd030f42ff0786f","602edf86e9b7605de99a848d0ceb28f4daef3847d583b335aadb306df9e6d212","bbcfb2bb01853873bf57ce6d85a330d8023485a85ce3e16306d69492ff3074e8"]],"even4_delivery42422314112":["922e87fcfc722da7510e92f25f177dec7d8d431dd46548e4cc4b98532ed28710",["88124d6c8a81ac17b37f5894b24f129046e82c87e5062a0c698e3d05a848a2df","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","3cc1ad06c586b5cd20e2d40551d51478847171b9c704661a2d9332292daf414d","43ad3066bc3c067597595945aae4733434944fc099ded62e4ae5274a1311ad41","b929e10330a2439fc5acd283214de30faf23fc7455ec32a9c7cfdc822314a5d7","f49f37786b9007d434af123c13774f09703b27f9747945fb893cd8bbd3690008"]],"even4_delivery42422314121":["d76376955b53b4bdf5786a3153f081406f19e8ba35e9afa273c18283fa0a6b1c",["282ed0acf8cfc57a86deb0200cec4d22d883fd977c895e99102c546a15b21135","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","3cc1ad06c586b5cd20e2d40551d51478847171b9c704661a2d9332292daf414d","43ad3066bc3c067597595945aae4733434944fc099ded62e4ae5274a1311ad41","b929e10330a2439fc5acd283214de30faf23fc7455ec32a9c7cfdc822314a5d7","8d515f7943f8f49aa095c6fa45805e8d22c517b84a7ba2efdd94e494ed1519b1"]]}
assert keys==list(replacements)
for k in keys:
 c=cs[k]; v=m[k[14:]]
 assert c['subgoals']==0 and c['target']==v['target'] and c['file']==v['file']
 assert [c['sha256']]+[pins[p] for p in c['inputs']]==replacements[k][1]
files={p for p in pins if '/' not in p}
for k in keys:
 c=cs[k];files.update([c['file'],*c['inputs']])

with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(fetch,sorted(files-{'manifest.json','cases.json'})))
for k in keys:
 c=cs[k];f=c['file']
 assert c['sha256']==pins[f] and all(f not in e['inputs'] for e in cs.values())
 u='https://raw.githubusercontent.com/patriciomvera/snake_box/51da1534622f848e868aab6badcec42df761f97b/checkpoints/q7-derived/even42422/warm/'+k[14:]+'.lean'
 b=subprocess.check_output(['curl','-q','--proto','=https','--retry','4','--max-time','120','--retry-all-errors','-fsSL',u])
 h=hashlib.sha256(b).hexdigest()
 assert len(b)<=524288 and h==replacements[k][0]
 assert b.split(b'theorem OMA.solution :',1)[1].split(b' := by',1)[0]==(pkg/f).read_bytes().split(b'theorem OMA.solution :',1)[1].split(b' := by',1)[0]
 (pkg/f).write_bytes(b);c['sha256']=pins[f]=h
 print('Q7_LINEAGE',k,h,*replacements[k][1][1:],flush=True)
q=pkg/'cases.json';q.write_text(json.dumps(cs,sort_keys=True));pins['cases.json']=hashlib.sha256(q.read_bytes()).hexdigest()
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

result=0
for key in "${keys[@]}"; do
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
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
