#!/usr/bin/env bash
# Only public pinned C4 even 112256 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
shard=4242234
keys=(even4_delivery424223411 even4_delivery42422341211 even4_delivery42422341212 even4_delivery42422341221 even4_delivery42422342123 even4_delivery42422342212 even4_delivery42422342222)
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
replacements={"even4_delivery424223411":["fa4a8564f0dd5de8add4d70f6f608ecd3b6503e02113729b1ed5e9a9ceb95191",["cc7c4c078701d1d121728b31bd34ca959b24e6431d9d2c7d54b1b8318ab10e50","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","8432127942fe3b5820845178113a867b85efa0683e2eb6c36120d8b303a23bb5"]],"even4_delivery42422341211":["d091e476257f8c34ce43222f0cb9981ad101f841dd51d91325a5ce39bb0da979",["4cbf354cab4f7da58e4360592e067ca303e07fdfa1cfc3f85defa22f29049c4f","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","8432127942fe3b5820845178113a867b85efa0683e2eb6c36120d8b303a23bb5","ed7b1fc41ac0a48fdfc0ba6b2bafbaf9ed1fa38d94fcb5c6553af6f31f11a311","388fe76c1087a01350ef6fcef7121fe6d84bda69eedcd426b619ff3eb95a05cb"]],"even4_delivery42422341212":["1580e68b4b21a5509d386475535f9629d83a6c73160434f359a411b262ba1c71",["f7af91d34d8c342f53a23bc52d490c33ffc55d2473f90e97a4c2d6ccbc1ba4fa","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","8432127942fe3b5820845178113a867b85efa0683e2eb6c36120d8b303a23bb5","ed7b1fc41ac0a48fdfc0ba6b2bafbaf9ed1fa38d94fcb5c6553af6f31f11a311","388fe76c1087a01350ef6fcef7121fe6d84bda69eedcd426b619ff3eb95a05cb"]],"even4_delivery42422341221":["50069ed1e5774acd93dd1c6ea4cfaf052d44a0d16afe1985ced282bf5e7736a0",["e0742603d136fd70d71dd5d7c2e6f08adf781d26c1367beeb6334a9b0fbeec41","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","8432127942fe3b5820845178113a867b85efa0683e2eb6c36120d8b303a23bb5","ed7b1fc41ac0a48fdfc0ba6b2bafbaf9ed1fa38d94fcb5c6553af6f31f11a311","5778b8963e2eccc706d027819e20b12f52af290c51d3b083f1c94c6ff08cbdae"]],"even4_delivery42422342123":["2b44b1e0bc3b54b2f9d0cbcbf1dbc222da326ada8877ffdeddac033cb842c7bf",["3ada9eb714e1cab6c777e08f0648781aba2b9dfd27a133fdb401076b0fa9dfa2","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","86e1a52f3fc0f00429cae234f1bb28e0e09d367aa0c486844bb94cc18ca59aea","9db9ebe768750bef75bdc142730de870badafe03207056a18dfa1341017e5a42","5e3610489558832a191d5bd9064a06a490bd5619d7b25ce69a9eaa3dc2cd3402"]],"even4_delivery42422342212":["300988da0304456ca1f80026940e57da049f8cc9c79ff7c180950258f8602889",["0fc20c21006e5f699f46e647f288476ca41f7d11ebbb28148bf5fbe8f06a9d88","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","86e1a52f3fc0f00429cae234f1bb28e0e09d367aa0c486844bb94cc18ca59aea","40e1c54d582ed2c6ec8c9b3b11efbb0eb2e76103f88ac50935f551087fa8b785","e2cab22d1162ef186047c79438d676351c95018f03fc4cad7cecb1ca09c9c2e3"]],"even4_delivery42422342222":["e797b457ea4b90357045dc19eb241c6e8fcf895fb9d22e0555c4b730c43050fa",["170f9a0fb807bd5c30bee93c6c5be7754f31e35915484ad65f98fcb32f705cd8","7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","9e9496316fc0cee0ea4662a0d1ba21a24a54a828b2e8475bd24ca1b58f360c94","1d758e709f36b1c54f2cccf60f696400b42e9900864c004efcd38e2597ca0426","edb242d8541caadf3cd29566b0db9e93a34d06dc5f7f08cefd6cd1550e7cefc7","9a6998db87226d038d41291803a9f7cc615a699456ae8391f2497f5312ff4c04","b64fdf8ec4979a7bc4141c854bf1828580f7f29fa71e2f8c412b93b915d45ccf","504b2ad49f848579a028933d8ef25cc9403d8c569276de5b934c7c91a23262d6","71c02da77908830f938f0953e85eaa814b44eafeb5a375f3e633bd4bc02d4fed","d3752abae71fedc26c787b0b270fd2d1ef678b75e691c65f9816397465ceb358","86e1a52f3fc0f00429cae234f1bb28e0e09d367aa0c486844bb94cc18ca59aea","40e1c54d582ed2c6ec8c9b3b11efbb0eb2e76103f88ac50935f551087fa8b785","d303cb79b4aecbd8be92fcbe66ca819637fa12e0b4b902f8ba4bcf447fd9a444"]]}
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
 u='https://raw.githubusercontent.com/patriciomvera/snake_box/0be1b574937a595540cd33d44f0065204b6909db/checkpoints/q7-derived/even42422/warm/splice.py'
 gen=pkg.parent/'splice.py'
 if not gen.exists():
  gen.write_bytes(subprocess.check_output(['curl','-q','--proto','=https','--retry','4','--max-time','120','--retry-all-errors','-fsSL',u]))
 assert hashlib.sha256(gen.read_bytes()).hexdigest()=='c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a'
 alt=pkg.parent/(k+'.lean')
 subprocess.run([sys.executable,'-I',str(gen),str(pkg/f),c['sha256'],str(alt)],check=True)
 b=alt.read_bytes()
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
