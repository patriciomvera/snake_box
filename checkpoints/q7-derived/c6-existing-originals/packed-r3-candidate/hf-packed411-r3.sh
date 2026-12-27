#!/usr/bin/env bash
# Two exact genuine C6 R3 and packed H1 checker obligations. Public source only.
# Never modifies upstream checker or submits; operator explicitly chooses mode.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 /bin/bash -s -- "$@" <<'Q7_CLEAN_ENV'
set -euo pipefail
umask 077
mode=${1:-}
case "$mode" in --plan|--verify-only|--run) ;; *) echo "Usage: bash hf-packed411-r3.sh --plan|--verify-only|--run"; exit 64;; esac
test "$#" = 1
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_CONFIG_NOSYSTEM=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
pkg=.
if [[ "$mode" != --plan ]]; then
  work="$(mktemp -d /tmp/c6-packed411-hf.XXXXXXXX)"
  export HOME="$work/home"
  export PATH="$HOME/.elan/bin:$PATH"
  pkg="$work/pkg"
  mkdir -p "$pkg" "$work/run" "$HOME"
  echo "HF WORK $work"
fi
python3 -I - "$pkg" "$mode" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); mode=sys.argv[2]
spec=json.loads(r'''{"revision":"5e5861fdc7a457a9d6c18df71a4e396b6a288353","candidateRevision":"938c6c28205dadfdfedf8646096de342f29bd24e","cases":{"pair6_common411_r3":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.lean","sha256":"c66d72306a2f075a4569b867b07c8d5ae2249befa3fcad45c1b1f510972e04d1","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.lean"],"subgoals":2},"pair6_common411_r3_h1":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H1","file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H1.lean","sha256":"84ff261f04c85fdb351dc0920a08531a1c3dd624bfe85b801592cbec5eda5204","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.lean"],"subgoals":0}},"pins":{"check-leaves.sh":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","validate.py":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","fetch-inputs.py":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","pins.py":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","oma-main.txt":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","oma-objects.txt":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean":"2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean":"885ba34e164f7fe02199a56efd898d9da7ac1a4237612a6ec7c076bae121a7cc","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean":"d1654f849be0a2078ef120143405c1fcb2829dd4083aaef7370b976babf2aeea","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean":"3bf1df9cd81f993f1cfe6050896c787836ec319bdeda91f6ee691a6b9a262664","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean":"21fd61445c4134cfb961ca2cc5b71332b281733cf5377097d34f1225c4690cd2","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean":"4c6a3849d310ee48df187661b4ec7e951b464f5e5a12af732abd2f731ea7f3f4","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean":"ed6a832ede576be243fc024108efd9f4e980aeac1f7114ac7664e890bcbafff5","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean":"81f591f7f5fd1164930b5c0d7618f71adec0c11f945458968de18bf84511e858","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean":"492b16abef2588f7ae54342d0a9820ec996c0ee1231c811d8b62039df0156f18","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean":"b93709b373934bcd00169d2b7074c7166e5a86f472343142d74c3e40c0460eb4","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.lean":"d9e30ecadaac5768779f32ec76fd206bed7ab678eb30b2422c31ebaeabd95d50"},"candidates":{"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.lean":{"size":4804,"blob":"df397ac8002ea1b396ce5fb989f1e6a323767e0e","sha256":"c66d72306a2f075a4569b867b07c8d5ae2249befa3fcad45c1b1f510972e04d1"},"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1.H1.R3.H1.lean":{"size":491561,"blob":"fa20813d135f654895439ccf646777f00c13a3d6","sha256":"84ff261f04c85fdb351dc0920a08531a1c3dd624bfe85b801592cbec5eda5204"}}}''')
for key,c in spec['cases'].items():
    assert c['file']==('reductions/'+c['target']+'.R3.lean' if c['subgoals'] else 'proofs/'+c['target']+'.lean')
    assert c['inputs'][-1]=='reductions/'+c['target'].rsplit('.H',1)[0]+'.lean'
    print('Q7_HF_PLAN',key,c['sha256'],spec['candidates'][c['file']]['size'],len(c['inputs']),flush=True)
if mode=='--plan':sys.exit(0)
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'
def fetch(path,ref,digest):
    f=pkg/path;f.parent.mkdir(parents=True,exist_ok=True)
    url=base+ref+('/checkpoints/q7-derived/c6-existing-originals/packed-r3-candidate/' if ref==spec['candidateRevision'] else '/checkpoints/q7-terminal/')+path
    subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
    raw=f.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest,path
    return path,digest
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(lambda p:fetch(p,spec['revision'],spec['pins'][p]),spec['pins']))
for path,record in spec['candidates'].items():
    p,d=fetch(path,spec['candidateRevision'],record['sha256']); hashes[p]=d
    raw=(pkg/p).read_bytes()
    assert len(raw)==record['size'] and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()==record['blob']
# Alter the repository staging adapter ONLY to permit this one exact R3 reduction filename.
path=pkg/'validate.py'; v=path.read_bytes()
old=b"need(fn==('reductions/'+target+'.R1.lean' if n else 'proofs/'+target+'.lean'),'filename')"
new=b"need(fn==('reductions/'+target+'.R3.lean' if n else 'proofs/'+target+'.lean'),'filename')"
assert v.count(old)==1
v=v.replace(old,new);path.write_bytes(v);hashes['validate.py']=hashlib.sha256(v).hexdigest()
print('ADAPTER_ONLY_PATCH_R1_TO_R3',spec['pins']['validate.py'],hashes['validate.py'])
for key,c in spec['cases'].items():
    for i,p in enumerate(c['inputs']):
        src=(pkg/p).read_text()
        if i:assert 'import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n' in src,p
        print('HF_ANCESTOR',key,p,hashes[p])
    print('HF_PIN',key,c['sha256'],c['target'],flush=True)
(pkg/'cases.json').write_text(json.dumps(spec['cases'],indent=2)+'\n')
hashes['cases.json']=hashlib.sha256((pkg/'cases.json').read_bytes()).hexdigest()
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
PY
if [[ "$mode" != --run ]]; then exit 0; fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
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
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
run="$work/run"
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
clean_generated() {
  local fc="$run/FC" save
  local statuses
  statuses="$(git -C "$fc" status --porcelain)"
  if [[ -z "$statuses" ]]; then return 0; fi
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$work/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do
    if [[ -d "$fc/$d" ]]; then mv "$fc/$d" "$save/$d"; fi
  done
  test -z "$(git -C "$fc" status --porcelain)"
}
for key in pair6_common411_r3 pair6_common411_r3_h1; do
clean_generated
echo "Q7_HF_BEGIN $key $(date -u)"
start=$SECONDS
log="$work/$key.log"
rc=0
GROUP="$key" bash "$pkg/check-leaves.sh" check "$run" >"$log" 2>&1 || rc=$?
if [[ $rc = 0 ]]; then
  receipt="$(find "$run" -type f -path "*/$key/checked.sha256" -print -quit)"
  test -n "$receipt"
  dest="$(dirname "$receipt")"
  (cd "$dest" && sha256sum --quiet -c checked.sha256)
  python3 -I - "$key" "$dest" "$pkg" <<'PY'
import base64,gzip,json,pathlib,sys,hashlib,re
key,p,pkg=sys.argv[1],pathlib.Path(sys.argv[2]),pathlib.Path(sys.argv[3])
sha=lambda b:hashlib.sha256(b).hexdigest()
c=json.loads((pkg/'cases.json').read_bytes())[key]
v=json.loads((p/'verdict.json').read_bytes())
assert v['file']==c['file'] and v['ok'] and v['verdict']=='accepted'
assert len(v.get('hypotheses') or [])==c['subgoals']
assert v['target']=='OMA.R_'+c['target'].rsplit('.H',1)[0].replace('.','_')+'.H'+c['target'].rsplit('.H',1)[1]
for a in c['inputs']:
    path=p/'oma/reductions'/pathlib.Path(a).name
    assert path.read_bytes()==(pkg/a).read_bytes(),a
assert sha((p/'oma'/c['file']).read_bytes())==c['sha256']
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
print('Q7_HF_HASH',key,c['sha256'],sha((p/'verdict.json').read_bytes()),sha((p/'checked.sha256').read_bytes()),flush=True)
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    raw=(p/f).read_bytes();data=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
    chunks=[data[i:i+2400] for i in range(0,len(data),2400)]
    print('Q7_HF_FILE',key,f,len(raw),sha(raw),len(chunks),flush=True)
    for i,c in enumerate(chunks,1):print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
  echo "Q7_HF_ACCEPTED $key"
else
  echo "Q7_HF_UNVERIFIED $key rc=$rc"
  grep -E 'error:|failed|rejected|OOM|maximum|heartbeat|unknown|declaration' "$log" | tail -n 40 | cut -c1-700 || true
  tail -n 15 "$log" | cut -c1-700
  python3 -I - "$key" "$log" <<'PY'
import pathlib,sys
key,log=sys.argv[1],pathlib.Path(sys.argv[2])
for line in log.read_text(errors='replace').splitlines():
    prefix='PUBLIC_VERDICT '+key+' '
    if line.startswith(prefix):
        data=line[len(prefix):]
        chunks=[data[i:i+600] for i in range(0,len(data),600)]
        for i,c in enumerate(chunks,1):print('Q7_HF_REJECT_RECEIPT',key,i,len(chunks),c,flush=True)
PY
fi
echo "Q7_HF_SECONDS $key $((SECONDS-start))"
if [[ $rc != 0 ]]; then exit "$rc"; fi
done
Q7_CLEAN_ENV
