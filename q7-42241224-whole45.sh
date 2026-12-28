#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD)" = "34269775ce9b8d925f30def124ed8dad21f0916c"
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/$branch | cut -f1)"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/42241224-whole-remaining.log") 2>&1
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
# Reuse only the existing exact C4 warm workspace.
shopt -s nullglob
candidates=(/tmp/q7-c4-42231.*/work/FC /tmp/q7-c4-42242-warm.*/FC)
if (( ${#candidates[@]} == 1 )); then
 work="$(dirname "${candidates[0]}")"
elif (( ${#candidates[@]} == 0 )); then
 cache="$persist/FC-pinned.tar.zst"
 test -s "$cache" && test -s "$cache.sha256" || { echo 'STOP persistent warm cache absent'; exit 4; }
 (cd "$persist"; sha256sum -c FC-pinned.tar.zst.sha256)
 test "$(df -Pk /tmp | awk 'END{print $4}')" -gt 10485760 || { echo 'STOP disk reserve for exact FC restore'; exit 5; }
 work="$(mktemp -d /tmp/q7-c4-42242-warm.XXXXXXXX)"
 tar --zstd -xf "$cache" -C "$work"
 test -z "$(git -C "$work/FC" status --porcelain)"
 echo 'Restored verified persistent pinned FC archive'
else
 echo 'STOP ambiguous warm FC'; exit 3
fi
fc="$work/FC"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(df -Pk "$work" | awk 'END{print $4}')" -gt 2097152 || { echo 'STOP disk reserve'; exit 5; }
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -gt 10485760 || { echo 'STOP RAM reserve'; exit 5; }
base="$(mktemp -d /tmp/q7-c4-42241224.XXXXXXXX)"
pkg="$base/pkg"; mkdir "$pkg"
pin=7d923865ba31ab4b2c13bf9c09027958fac3e0a2
if ! git cat-file -e "$pin^{commit}"; then git fetch --no-tags origin "$pin"; fi
git cat-file -e "$pin^{commit}"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,hashlib,json,subprocess
p=pathlib.Path(sys.argv[1]);pin="7d923865ba31ab4b2c13bf9c09027958fac3e0a2"
show=lambda path:subprocess.check_output(["git","show",pin+":checkpoints/q7-odd-422412/"+path])
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=show("SHA256SUMS")
assert sha(manifest)=="75b01dfcfdd31dd3129b2ea69940f5484ee0afccceb30a5b4a4ae4feecb1bd8a"
pins={f:h for h,f in (x.split() for x in manifest.decode().splitlines())}
cs=show("cases.json");assert sha(cs)==pins["cases.json"]
m=show("manifest.json");assert sha(m)==pins["manifest.json"]
cases=json.loads(cs);m=json.loads(m)
selected=[["42241224",2,"13acf232b016d59558725d0f71c8c80b67f3ee3ff3800f5bbafe3e4275efcfe5","765716e8cd1cada61aa6952a48767a4275cf51343d676e1e20b210892e63e759"],["422412241",0,"a001eb5ff1a878298050737662308fae4445f5fc14793e8fdb3ff226162962a2","abf3ff49f42c6791598cd305ee1d542bc6b006f21d636a8ff3194d5d2c8d30f3"],["422412242",2,"3ace5a55375ce533ce7ca4c10d34a0ef6a8d43ecde02fc5dcfaef65fdf56c87a","140bae9b9acdb02597802297f9bacc2fc7f9fd155e89ef5765ad592ed079585f"],["4224122421",4,"6cac1329371b198e6893edb7099fa05a9e479d33bedbebb0f271ed9c3c05b574","cf700b544bd11c93ca2ffabc718a43fe683fa562968c1d3620a676edb59b278b"],["42241224211",4,"02cea259d594a71aa59740e58173b6d7d7ab318969146a6a4e7b12c5df6c9418","b6dea9e0c43ccfae3c87d9cd349f041ac7cb572cfa49000b9a7e9a685ee9fede"],["422412242111",4,"98868bb6aac980e294b4779d0ca66b1051eb2fc0e4831c3a4d9762e28f842601","d084e21d15e45de77dbf546eaa5a0e5763774b397e16dbe187960c25555e3060"],["4224122421111",2,"7e980e2a03a668c0838bbf1208b03b11cbc6c07df2fc205d8cef7cf39d2f59b6","d64a423d061a95d608018adaed41af85f663c3f8a450d43b75e20274447c4f16"],["42241224211111",0,"4e0d118a32d1943a97630efee561b112056a90b31d57d95c1f2cd84b31e97cb0","5f71dcad9f2d267640a4de223e6bef3f44e51fd3a885aa02260cea81b6b5579e"],["42241224211112",0,"4938629349d933da95fdf6531e6799faee9cdb99511caadb63ee11dc5d353e74","bf2dd9c1ffc4e30bd7e143c3678b7d7feeafbee3e4e839981e7911d5583bbd12"],["4224122421112",0,"f3f76ce72979d807fbaf4a571568787ff8dca3a268683fb5aaf83684113d62f9","387fb5b062f34f883373585d4071d360ea42728309f25071bacc8f26593dbc72"],["4224122421113",0,"5fef0f4ad1321427ac01c0f9af77bbe149bc1a9fc83068dfcbd3671cbc5e65e2","c25c23d1737a6646f89478889cb137637b28c8492d9c9d9e2da8b9ccbdd2f999"],["4224122421114",0,"30d93dbccbbb0bea8df39441c6738aae63b51c4f767fac5df993654f5cb286ed","d13cc221c5bf5044078defd3535dd1dd8efb2fb04e0dd9cff260867da8035d21"],["422412242112",3,"2bb74d5d6888879055db24a4c784b36d873a1fae8e20dd2684c2c47aca58dbf5","916a6ec927e09bc0e4fb6039d13833b22c2140bd4c2cd6221ae86d0a18c8f2e5"],["4224122421121",2,"7275d0e99b5479152cbf12622317388758c4eb21689bdcb9801d7433698c6ca6","1548ab26287349a949bba0ddec3e1ba80509ff6d1640ebaf09120943b2c4ec5e"],["42241224211211",0,"ef54d485b2609a32755c0079fc2ff0ab7e0dc26f47979dd119a5dc535c9d6b16","8e2efa7c979b3126531fb657a30132e19e347901769dafa2777b5064a4fa0e68"],["42241224211212",0,"0cf6612bddace2a5c9e71350bd8079120bb7a642475b57fd7e52a38cb60b7f1f","5113603a732f7fe5f4ef08c6984798628ff29329fe42246adc6f39194f952a3e"],["4224122421122",2,"9983a2162f57d173fab32b71f019beaa5e31471a5fc054feb2ad56c1c90e7779","ad16d62c9cf3989f9d96efc94f4a6e2790f98f6295dd03e7d6e8874d2b870d12"],["42241224211221",0,"b6aa6624bc0345f72acf46a16708351ea6860a3f7ab16217db4660858e7a32f7","cd86fe7b26103ee687d19b4dc8bafef291d5b1ce0e9443a08ca16456fe16b034"],["42241224211222",0,"045a5ee2859802eb73e03fb5eba1d2dab782ab62adf1dafbcb40f1cb086ca26a","b19510f2f8c6ac8a01762ae739016777e699c1bd35f08e2ff3cdc165f7c88531"],["4224122421123",0,"95413ccc24dbe1f41fa7eba32fdcb727ab88861f1a5faf74fd7207f7408c8265","695b4bd71bb925a1698c148a213b83229a3dd6c7d39f0f1e8857c02654349130"],["422412242113",0,"42c081ba2d542211febde3e8c6e030a0cc37b65d42473b6653f8aea196d64818","0512871681341e85b83b630330cb5d96aea94247fdef5fd48acc48937ac61728"],["422412242114",3,"1e28d291864e90173bc92708f9f00037f443ae879de0b004365af4a9b2137f6f","417204f3202dc58d11b37da8945e446626f062aab06b256d695c07667d96d60f"],["4224122421141",3,"7f7206eae19f5833da0e3425c4aa0a7a5d8d895f6c110bf159b20b8ee3288df9","7bee6ed80b42ef7793f742aff2753c4abaf6ee57c7eab242d53040b3aae59ca9"],["42241224211411",0,"93421d58ab7c84bee72ee24e85f093c587fd1f696238c201b5736664ac9bf17a","72220e34834883e0a1bc22457ad375916cc2418516830eec6d3d34d4ec0f7838"],["42241224211412",0,"4b60b7a64c2fa5f1476c08d0a325d1804e6a2a0db24a94042897431b9a252aab","7c31df126b99596297f8287b946696f256f2f83be2a40d5261f1feca140d7e23"],["42241224211413",0,"725d31429b6a07f527ce83057a20fb21227561dae27e040358ea7c65c55affe9","b90eaa9f18dcb51c7df213788e78bd624a65fdd2222d36836a0dc766bde229a5"],["4224122421142",0,"f128cf76d6885c4bbf7c358349fa441ef66f30d57dc12168a726122444e22d16","a9eb87f80fe8c99034b7e6b044738cc8917f9a5615616b9987edf11909a59b6f"],["4224122421143",0,"92adbf1b2b6c1751e6b3147856a9c5955f2b92e8aced7e83dba84854b627833b","afa7f29e90510098756e8be8d1d9cf0c78375ad168ca937f59eac1a96f240795"],["42241224212",3,"69b2f6abb00f4983331d13f053b31de4c5b9d57fce502579ddd43083d3128d55","b77f27b266721fa327c34bfbd4575675ea4f23e33205471edb592f9b4db8ffe8"],["422412242121",3,"5c26b316391fb108f93b2a996ce30ed34cc648ff8d40519730a971647738601c","5f1b65d36c402543f2d333ccd319a3160cb743c2f28e004e6577cfba64fc5dd4"],["4224122421211",0,"f2ecd9073a548fb80c38f6a249ed4d0ee0677c4b3bbf9c48eea56f338ca54014","c4ddf1685b14cd52e0de61573459a1daae091c1a8c21837dbe2016655378bc2b"],["4224122421212",0,"c84eea29b10e7a9a70d144615ce2cac29912d662c2ae68ab13ea6118a622240d","ff095126175dad55ae0c836caee40e98ee1129ad51fbf526ab855984d410ad85"],["4224122421213",0,"f065710cdf83b22e153acd4b3a3f2a9b6f7404507f4cc89caa632b725e0ed05b","5f61d4ef36ec5271bdf6b6e5950c6609ee4a69c187ef3943612a835c69f29760"],["422412242122",0,"a8242f31e3a4c5b7d7647958c099a94b557bafa417c7653be4635b2f624ff24b","1d71e58bd9b10754fc090556781989899531d52856a4b9c79da8d07f79080c7b"],["422412242123",0,"5f0c3806e0dddbb6d214d298b6d2b361c36368be0f326dce2982504bcc7ec48a","18a8049da3c878838c5dfc7eaf0ad8b7c26e4f9ff692eb05320ac3af83ddbe67"],["42241224213",0,"d290cb4e2721d2f33e5b676690eea478c27dfb8c9448a4114265c38c4d278416","cbf7180071cd9ee4fde4f2e12845cba7733e0362917cfb3df0346c3193bd8b12"],["42241224214",3,"bf2de829631ebe2cba8a533a5eea0d1a8a0881067e2fc17382a70482f1b76632","38af629383bea835ece784a136c4d1f720996f1bb6cdef382907bc1dd9bbeec8"],["422412242141",0,"db7b165214068a6124dc70ec5ef1b90a2edfdd16d31c52f15a8dbc9917153a14","d0e0f43537c86dd61f79287d24a1a68ad1e1e06f14316e1f6bc654de75290905"],["422412242142",2,"633df8a1f440263473c0ab26f82341a764ecf938b55bfae537d88f1d1158bcee","ce9b230f0493c503a75030b6ea6e5d92e48c3647a3514aa7314ffe1e3af45a44"],["4224122421421",0,"cf888b0a4893885d9e65ae076f8f4d22b8be5e1a640a859c9c01bf2c2a9a5141","e887aa27a082ec95c02f6b5024afb15100e063b2450f1ef0032915214500ea3d"],["4224122421422",0,"0bcb4f604e0d23edf90c80a8a2108156ea7ac075e95f0cf94a3fc8b3f1d5469e","ba7d25be0914db9b56fe900e2b52b41e0a92766367aebede1cc8298ed0230c48"],["422412242143",0,"29661bd7a5213ff7dab9f83fec7e500ddd4b2fc1752addeef1031fd8609fa962","9c5af7cb8c94f6180910c14a21ddc27dda4d1a6653b0ae723df6209bbebd37fa"],["4224122422",2,"24074f3c9dbbd78dea3c9923f343ce0367b98c939ada0a5fc4e67a2d0baf1f45","1c64ebde8c6d242d3d27dffd3e781f7027fd5264531b41ee8219db7890f60073"],["42241224221",0,"d78c8bb8af2cfcfc36359561f44062b1f685f256499b43aba692cf8be4e2432a","23977b255b3091164a18b759324a2663dde17874a79ac3eb9a7e033d3922af38"],["42241224222",0,"7ba3a7fa5c558fb3c6bfaa3b64c279933f35d8e6e3757b841a1a1f2095d1764f","4cdf1380a2afd645f03ddf20b4fd326f168ae03902069cceefd1dccb11e47802"]]
assert len(m)==1044 and len(cases)==1044
files={f for f in pins if "/" not in f}
for k,n,h,chain in selected:
 c=cases["odd4_delivery"+k]
 assert c["sha256"]==h==pins[c["file"]]==m[k]["sha256"] and c["subgoals"]==n
 ch=hashlib.sha256(bytes.fromhex(pins[c["inputs"][0]])+bytes.fromhex(pins[c["inputs"][1]])).digest()
 for f in [*c["inputs"][2:],c["file"]]:ch=hashlib.sha256(ch+bytes.fromhex(pins[f])).digest()
 assert ch.hex()==chain
 files.update([c["file"],*c["inputs"]])
 print("EXACT",k,h,chain)
for f in sorted(files):
 b=show(f); assert sha(b)==pins[f],f
 t=p/f;t.parent.mkdir(parents=True,exist_ok=True);t.write_bytes(b)
(p/"SHA256SUMS").write_text("".join(pins[f]+"  "+f+"\n" for f in sorted(files)))
PY
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
lean --version | grep '4.33.1.*819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
clean_generated() {
  local fc="$1/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  if [[ -z "$statuses" ]]; then return 0; fi
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$1/generated.XXXXXXXX")"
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
evidence="$repo/checkpoints/q7-derived/codespace-c4-receipts"
mkdir -p "$evidence"

# Transport-only replacement: copy a previously verified, clean exact OMA object checkout.
source_tree=''
for x in "$persist/OMA26b4-pinned" "$work"/result.*/oma; do
 [[ -d "$x/.git" ]] || continue
 [[ "$(git -C "$x" rev-parse HEAD 2>/dev/null || true)" == 26b4f6bc54ca49aa93a9f51111849daac01d9519 ]] || continue
 [[ -z "$(git -C "$x" status --porcelain)" ]] || continue
 if python3 -I - "$x" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]); lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Pinned 15 OMA objects exact",p)
PY
 then source_tree="$x"; break; fi
done
if [[ -z "$source_tree" ]]; then echo 'STOP exact persistent OMA cache absent; no cold network fetch';exit 4;fi
# Verify exact public OMA files again independently before any check.
test "$(git -C "$source_tree" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
test -z "$(git -C "$source_tree" status --porcelain)"
python3 -I - "$source_tree" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]);lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Exact pinned 15 public OMA files verified")
PY
if [[ ! -e "$persist/OMA26b4-pinned" ]]; then
 cp -a "$source_tree" "$persist/OMA26b4-pinned"
 test "$(git -C "$persist/OMA26b4-pinned" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
 test -z "$(git -C "$persist/OMA26b4-pinned" status --porcelain)"
 source_tree="$persist/OMA26b4-pinned"
 python3 -I - "$source_tree" "$pkg/oma-objects.txt" <<'PY'
import pathlib,sys,hashlib,subprocess
p=pathlib.Path(sys.argv[1]);lines=pathlib.Path(sys.argv[2]).read_text().splitlines()
assert len(lines)==15
for l in lines:
 blob,digest,f=l.split()
 assert subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD:"+f]).decode().strip()==blob
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==digest,f
print("Persistent exact OMA copy readback passed")
PY
fi
echo "LOCAL OMA TRANSPORT $source_tree"
local_check() (
  set -euo pipefail
  export OMA_FC="$work/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
  unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
  unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
  local out mode
  out="$(mktemp -d "$work/result.XXXXXXXX")"
  mode=check
  (cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test -z "$(git -C "$OMA_FC" status --porcelain)"
  (cd "$OMA_FC"; sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
  )
  lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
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
  one "$1"
)
verify_receipts() { python3 -I - "$pkg" "$evidence" "$1" <<'Q7V'
import pathlib,json,sys,hashlib,re
p,e,k=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3]
cases=json.loads((p/"cases.json").read_text())
pins={f:h for h,f in (x.split() for x in (p/"SHA256SUMS").read_text().splitlines())}
def verified(ch):
 c=cases[ch];d=e/ch
 v=json.loads((d/"verdict.json").read_text());t=json.loads((d/"tests/lint.json").read_text());lin=json.loads((d/"tests/lineage.json").read_text())
 assert v["ok"] and v["verdict"]=="accepted" and v["problem"]==c["target"]+(".R1" if c["subgoals"] else "") and v["file"]==c["file"]
 assert all(v.get(a)==t.get(a) for a in ("file","theorem","imports","target","hypotheses","prerequisite","type","polarity"))
 assert lin["sha256"]==c["sha256"]==pins[c["file"]] and lin["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
 assert "OMA guard: ok" in v["log"]
 m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"])
 assert m and set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}
 actual=re.findall(r"Proposed ancestor (\S+) ([0-9a-f]{64})",(d/"lint.log").read_text())
 assert actual==[(pathlib.Path(f).name,pins[f]) for f in c["inputs"]]
 for row in (d/"checked.sha256").read_text().splitlines():
  h,f=row.split("  ");assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h
 return True
if k=="SEAL":
 for ch in ("odd4_delivery42241224","odd4_delivery422412241","odd4_delivery422412242","odd4_delivery4224122421","odd4_delivery42241224211","odd4_delivery422412242111","odd4_delivery4224122421111","odd4_delivery42241224211111","odd4_delivery42241224211112","odd4_delivery4224122421112","odd4_delivery4224122421113","odd4_delivery4224122421114","odd4_delivery422412242112","odd4_delivery4224122421121","odd4_delivery42241224211211","odd4_delivery42241224211212","odd4_delivery4224122421122","odd4_delivery42241224211221","odd4_delivery42241224211222","odd4_delivery4224122421123","odd4_delivery422412242113","odd4_delivery422412242114","odd4_delivery4224122421141","odd4_delivery42241224211411","odd4_delivery42241224211412","odd4_delivery42241224211413","odd4_delivery4224122421142","odd4_delivery4224122421143","odd4_delivery42241224212","odd4_delivery422412242121","odd4_delivery4224122421211","odd4_delivery4224122421212","odd4_delivery4224122421213","odd4_delivery422412242122","odd4_delivery422412242123","odd4_delivery42241224213","odd4_delivery42241224214","odd4_delivery422412242141","odd4_delivery422412242142","odd4_delivery4224122421421","odd4_delivery4224122421422","odd4_delivery422412242143","odd4_delivery4224122422","odd4_delivery42241224221","odd4_delivery42241224222"):assert verified(ch)
 print("WHOLE_42241224_ACTUAL_45_OF_45")
elif k.startswith("SKIP:"):
 assert verified(k.split(":",1)[1])
else:
 for i in range(1,cases[k]["subgoals"]+1):assert verified(k+str(i))
Q7V
}
worker() {
  local work=$1 key receipt dest
  shift
  for key in "$@"; do
    if [[ -f "$evidence/$key/checked.sha256" ]]; then
      (cd "$evidence/$key" && sha256sum --quiet -c checked.sha256)
      verify_receipts "SKIP:$key"
      echo "SKIP exact accepted $key"
      continue
    fi
    shopt -s nullglob
    for prior in "$persist"/failed."$key".*; do
      if [[ -f "$prior/verdict.json" ]];then echo "STOP $key has prior actual verdict; manual exact audit needed";return 6;fi
    done
    if ! verify_receipts "$key";then echo "HOLD $key: exact child verdict absent";continue;fi
    clean_generated "$work" || return 3
    if (( $(df -Pk "$work" | awk 'END{print $4}') < 2097152 )); then echo "STOP: less than 2GiB free"; return 5; fi
    echo "BEGIN $key $(date -u)"
    local_check "$key" &
    checker_pid=$!
    while kill -0 "$checker_pid" 2>/dev/null; do
      echo "ACTIVE $key $(date -u)"
      ps -C lean -o pid,etime,time,rss,stat || true
      sleep 15
    done
    if wait "$checker_pid"; then
      receipt=$(find "$work" -type f -path "*/$key/checked.sha256" -print -quit)
      test -n "$receipt"
      dest="$(dirname "$receipt")"
      (cd "$dest" && sha256sum -c checked.sha256)
      (
        flock -x 9
        mkdir -p "$evidence/$key/tests"
        cp "$dest/"{checked.sha256,check.log,lint.log,verdict.json} "$evidence/$key/"
        cp "$dest/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$evidence/$key/tests/"
        (cd "$evidence/$key" && sha256sum -c checked.sha256)
        git -C "$repo" add -- "$evidence/$key"
        git -C "$repo" commit -m "Record C4 Codespace check: $key [skip ci]"
        for delay in 0 15 30 60; do sleep "$delay"; if git -C "$repo" push origin "HEAD:$branch"; then break; fi; done
        test "$(git -C "$repo" rev-parse HEAD)" = "$(git -C "$repo" ls-remote origin "refs/heads/$branch" | cut -f1)"
      ) 9>"$base/git.lock"
      echo "ACCEPTED $key"
    else
      echo "UNVERIFIED $key; evidence retained, move to other distinct candidates"
      faildir="$(find "$work" -type f -path "*/$key/verdict.json" -print -quit)"
      if [[ -n "$faildir" ]]; then
        faildir="$(dirname "$faildir")"
        dest="$(mktemp -d "$persist/failed.$key.XXXXXXXX")"
        for f in check.log lint.log verdict.json; do [[ ! -f "$faildir/$f" ]] || cp "$faildir/$f" "$dest/"; done
      fi
    fi
  done
}
clean_generated "$work"
(cd "$work/FC"; python3 -B "$pkg/pins.py"; timeout 120 lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox)
echo '42241224 WARM FC READY'
worker "$work" odd4_delivery422412241 odd4_delivery42241224211111 odd4_delivery42241224211112 odd4_delivery4224122421111 odd4_delivery4224122421112 odd4_delivery4224122421113 odd4_delivery4224122421114 odd4_delivery422412242111 odd4_delivery42241224211211 odd4_delivery42241224211212 odd4_delivery4224122421121 odd4_delivery42241224211221 odd4_delivery42241224211222 odd4_delivery4224122421122 odd4_delivery4224122421123 odd4_delivery422412242112 odd4_delivery422412242113 odd4_delivery42241224211411 odd4_delivery42241224211412 odd4_delivery42241224211413 odd4_delivery4224122421141 odd4_delivery4224122421142 odd4_delivery4224122421143 odd4_delivery422412242114 odd4_delivery42241224211 odd4_delivery4224122421211 odd4_delivery4224122421212 odd4_delivery4224122421213 odd4_delivery422412242121 odd4_delivery422412242122 odd4_delivery422412242123 odd4_delivery42241224212 odd4_delivery42241224213 odd4_delivery422412242141 odd4_delivery4224122421421 odd4_delivery4224122421422 odd4_delivery422412242142 odd4_delivery422412242143 odd4_delivery42241224214 odd4_delivery4224122421 odd4_delivery42241224221 odd4_delivery42241224222 odd4_delivery4224122422 odd4_delivery422412242 odd4_delivery42241224
verify_receipts SEAL
