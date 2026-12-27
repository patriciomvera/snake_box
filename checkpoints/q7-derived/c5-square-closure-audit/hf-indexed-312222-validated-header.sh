#!/usr/bin/env bash
# Public-only validated shared Sinz header + exact 3-bit proof-body repair. No accepted full proof claim. Does not submit; no private proof bank.
set -euo pipefail
umask 077
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unset GH_TOKEN GITHUB_TOKEN
export PATH="$HOME/.elan/bin:$PATH"
if [[ $# == 0 ]]; then echo "Pass only exact groups still not active or accepted"; exit 64; fi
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
# This package is a byte-exact public sparse projection, not altered Lean checker inputs.
python3 - "$pkg" "$@" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); keys=sys.argv[2:]
spec=json.loads(r'''{"cases":{"square5_delivery312222":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2","file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean","sha256":"b1d482aa518fcf297022000fb238b55a388ce1476dd3dc6fa8d84d219f3eebb2","subgoals":0,"inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean"]}},"files":{"check-leaves.sh":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/check-leaves.sh","blob":"5c7b16e37bcdfba1dc6d3637f74d648098db9e4e","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8"},"oma-objects.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-objects.txt","blob":"9b9b7754d863e74876bc20419ef927c20a05b608","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean","blob":"9c14a90bbb994036bcac316b52b01113d10196e9","sha256":"01420f4ee2b7feae38f4901b18b97d9906d22d5be989be4a459b5bd6c07b9c39"},"validate.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/validate.py","blob":"79be3f848b958345788aa578c16d87b35f525157","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1"},"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","blob":"0416e1668abeb4883cf7372b29c5baf053119c12","sha256":"69c3cfbba6462c409597d2150336e76bbfa8b9ac00f48daaa0538a7fab611102"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","blob":"60856da5a9b12bfa46436da3b39b48db181a83e0","sha256":"f64c02bf333d46f320ac13f3db3fcb1da2b0907541db66bde9575783a41d462d"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","blob":"5057d4fbb88baf9ca1b5343eb634b09b504aa085","sha256":"750dbedc00d81b282b485ce890cba6e6c73a99cbe7703f4c6e4b9c5bffca0615"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","blob":"c83b7e11a9d39f677865de9045711b2ba572670f","sha256":"b4211885393f843d48418d504ebaf90810d51da4e64bd621320739311a3ab50c"},"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","blob":"d3e21d81baad2d63b01ccaf55509aa67566c96a3","sha256":"3cc20ccb5102ca419300573837dd76e53273851f6e8885b1402c0c0325dfd86d"},"oma-main.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-main.txt","blob":"e82006c75e9c9eec081a9c769e98fcbe45d694f5","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a"},"fetch-inputs.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/fetch-inputs.py","blob":"f5739ccd459e192ea292ad47a6d7fab517794403","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6"},"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean","blob":"3db19286c8c95e5acd68ea4046fda85163c150e9","sha256":"b1d482aa518fcf297022000fb238b55a388ce1476dd3dc6fa8d84d219f3eebb2"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean","blob":"29d528ab7ff61d98a0b549663b60cff555533624","sha256":"8383e297c79143b0a0dc11c1c22cfa7303ca12b354dadd85622f33a4fe03d4de"},"pins.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/pins.py","blob":"7aa20f1c56fb9bf6f5a16504d81983848c64c1b6","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","blob":"83d1b6df853f9b3c0bbe2ebf4310902c81bf18bc","sha256":"cee63cd06c9323da700d2f2c975658c0d3ecbf30bd4b85c5cb78193b1c3f88ca"},"cases.json":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/cases.json","blob":"b79e36ea5180625689a5eb03d6015e75a641a18e"}},"repair":{"key":"square5_delivery312222","old":"      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]\n      omega","patch":"      change ((2 ^ 24 : Nat) ||| 2 ^ 152 ||| 2 ^ 212).testBit k = false\n      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)\n      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)\n      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)\n      rw [Nat.testBit_or, Nat.testBit_or, h24, h152, h212]\n      rfl","newSha":"51ad170a7598c139e7fe71f45519f8c91e2bf32c4abb9edb84ca4c9f1e9bcede","bits":[24,152,212]}}''')
assert keys==['square5_delivery312222'],keys
def retrieve(item):
    path,meta=item
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+meta['revision']+'/'+meta['path']
    subprocess.run(['curl','--proto','=https','--max-time','90','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
    data=f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==meta['blob'], path
    sha=hashlib.sha256(data).hexdigest()
    assert sha==meta.get('sha256',sha), path
    return path,sha
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(retrieve,spec['files'].items()))
cases=json.loads((pkg/'cases.json').read_text())
k=keys[0]
c=spec['cases'][k]
assert cases[k]==c and hashes[c['file']]==c['sha256'],k
repair=spec['repair']; f=pkg/c['file']; t=f.read_text()
assert t.count(repair['old'])==1 and 'have hk : k ∈ [24, 152, 212]' in t
t=t.replace(repair['old'],repair['patch'])
# Verify actual kernel-checked shared header and apply only to exact byte-matching prefix.
header_url='https://raw.githubusercontent.com/patriciomvera/snake_box/0424e22d8efda4565e0247a5112eddbfc3345c8b/checkpoints/q7-derived/c5-square-closure-audit/Sinz312-header-proposed-v3.lean'
hp=pkg/'verified-header.lean'
subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','-fsSL',header_url,'-o',str(hp)],check=True)
assert hashlib.sha256(hp.read_bytes()).hexdigest()=='85288a346311ed88fcfbc5f2144a3f7b091c1c7cd2b17861f5cefc139a9c7d55'
header=hp.read_text().split('\n#print axioms CertH5.Sinz.badCols_bound')[0]
assert hashlib.sha256(header.encode()).hexdigest()=='1a7ec80772b4b9c7718d26827950aff07c4dd43c416eb668c7ca77eb2972519f'
first=t.index('\n')+1; end=t.index('\nnamespace C5Leaf\n')
assert hashlib.sha256(t[first:end].encode()).hexdigest()=='5b80f0c314ae96e830d186c01c8a1a38ccbc7d63854a1ea47c1a4732565c6d6e'
t=t[:first]+header+t[end:]
hp.unlink()
repair['newSha']='cb2c0a53d697fec9c502f9248d9854de03859ad6a103930b92d06783e976c1b6'
f.write_text(t)
assert hashlib.sha256(f.read_bytes()).hexdigest()==repair['newSha']
hashes[c['file']]=repair['newSha']; cases[k]['sha256']=repair['newSha']
print('HF_PIN',k,repair['newSha'],c['target'])
(pkg/'cases.json').write_text(json.dumps({k:cases[k]},indent=2)+'\n')
hashes['cases.json']=hashlib.sha256((pkg/'cases.json').read_bytes()).hexdigest()
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
PY
run="$work/run"
# Warm the unchanged pinned official cache once. No fallback cold rebuild of Mathlib.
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
result=0
for key in "$@"; do
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  if GROUP="$key" bash "$pkg/check-leaves.sh" check "$run"; then
    receipt="$(find "$run" -type f -path "*/$key/checked.sha256" -print -quit)"
    test -n "$receipt"
    dest="$(dirname "$receipt")"
    (cd "$dest" && sha256sum -c checked.sha256)
    python3 - "$key" "$dest" <<'PY'
import base64,gzip,json,pathlib,sys
key,p=sys.argv[1],pathlib.Path(sys.argv[2])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    data=base64.b64encode(gzip.compress((p/f).read_bytes(),mtime=0)).decode()
    # Bounded log chunks are independently reconstructible.
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key"; result=1
  fi
  df -h "$run"
done
exit "$result"
