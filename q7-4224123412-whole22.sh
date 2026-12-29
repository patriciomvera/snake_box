#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
branch=q7-codespace-c4
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse HEAD)" = "745e6cc2ab4296f194254caf3fcc5d5e13784b13"
test "$(git rev-parse HEAD)" = "$(git ls-remote origin refs/heads/$branch | cut -f1)"
test -z "$(git status --porcelain)"
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; then echo 'STOP active Lean/Lake'; exit 3; fi
persist=/workspaces/q7-c4-persistent
exec > >(tee -a "$persist/4224123412-whole22.log") 2>&1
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
base="$(mktemp -d /tmp/q7-c4-4224123412.XXXXXXXX)"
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
selected=[["4224123412",4,"c9db30bd3816e33dbd0ddd58c3564d6f469235d751e60931e29c84ac17590b44","43add117983ef79922121b94cb4017de7b2967aa2670a2bbfa8dbe7253125573"],["42241234121",4,"eb6c01fed5e888d8c0d26075b491d547741bcb08f3fe0f2488fa6c98646e09e5","520215d3adef6d4dbbe8c571c89fb65af2e0ca38613c7a437103d9f1526606ce"],["422412341211",2,"4e4bd4697ae9b6f7d1be1e5ddfa0ec58a63b4aa271dcdd0d42881a90f5f37148","d28b23f03f724ed6c8c0fdd5ae27c4668d7df6ff26abe0e5e0ccce64e0e619f5"],["4224123412111",0,"dad5fd7c402434d45b6da0ddd95e6e0b31f40c1774f1916a22f512aad178d63f","bbf6de4b246f6c80ca929370e98cb63e165966a2154b3d1a288da304407b7cc0"],["4224123412112",0,"7285d4382096c479af8da587d0cf8e2f48a9ae3956c4a7765f3fa5eb31f3a214","7f13664509286140460b2add8de8f180e4a135b7b0b9461af70a6a6d0d590200"],["422412341212",0,"1ed5826a894047a5796db72a6d191f3ffaf5c07dda903c6f439f80c7a3c1a89c","f577f98c1d2eb46db942291d60ef09f5cf47f0225cf8520bc54b499b71d6b128"],["422412341213",4,"d5ca3d9913b1a67484f4214245a73f32954defbddd4116446bf2b1d576abca89","4585167d16d52c5b75e2592492a698f1afc7a7f7c2db23cfe3fbfbab14174837"],["4224123412131",0,"074685182ab0bcf11fe8b1e862a21dd5b12a275716c2e1965a3ea927b2ec5759","ce51e7a76b39e4592342678f0ba762e27ed0118502fe975e08b93a14a94f8b9c"],["4224123412132",3,"c102a36d90203d98d30e6b48c462bc3de6e4992721a4e450fd6ba01c5e2525ad","552132a47db98c892417132229e072c01f524e6d5beb565d891307c84140b3a1"],["42241234121321",0,"c00533c66c6c56acba098618fe5f3a1f54023e0b267fc648d8cf8acb8776611c","9d6806fd45a9b98b9e2cfc6f312120c85edaa2beaf44c6114a91535cb3865c1f"],["42241234121322",0,"37615406fdfefe8e79ad22843b1b4a785f1ca67c2ebc4bfd31476962244367e1","41103e8a4f4ff3b4437860fa4de8c73b95fea5fb8482b0e690c91ea345b04eab"],["42241234121323",0,"a14f4a97f9eb0d9ce503a0fa747ea8b4d67265c8d329541fa021f20aa357b75b","255bb20679f7ffc2a7b578d203daa86c30eaf62519ad048899c467bde1a584a0"],["4224123412133",0,"243f52cc0651cc0e78a6f3c3746319bdf47aa040f61b66cbb40c8f367abf422b","f521acd954edb027e81da9e0cc043bba32d5575bfeffe27f5ea24045e2a98503"],["4224123412134",2,"f763f58a96fa87f5e37321851c7cdea47279c0db9121f050d61966fb2c012681","81617c3055e03f89daef085fe86b0c5743089df15ee36544dfdd8b71d6f7c39e"],["42241234121341",0,"7b1bb67544067bb5f7f87e164b78068aa7280e54409963901b7b15bf3d984597","357a4b8eaa02d4d0c976e798560b0886f70d4cfc89f69d4b00d7eee0714d3cd3"],["42241234121342",0,"4454ed834900abc981c3740fb4525b4989aee6e85b268f4b2a6799ea430c8ab7","93ce5a06b8d3a2b64a6b1dc45d138858d070e85cbf836ea6de7813760c857325"],["422412341214",0,"85534514d5510e2a635eff3435e5eb5bc633f0418c1e1ec44f9dee50febd2b7a","2dbe33e54df06bf2e98f51e5b0c12ee986d5bb10483af5add97f953b042be654"],["42241234122",2,"753d4f3efe3fa21550e5ece3fe2e384be284e9c8466213233a696feaae1fc21e","e7a2e2c851f8d06fbe5d9222c032b71e4cb5bffb09a57649c15a996b18648f83"],["422412341221",0,"a77f86fb77b50943f0c59dafbe3655d649cc3bcd793fe31229ca2975d9ed37b3","987c39615401740eb9c548a41f0d872f4554e232135bbfc63e6fd5f1b5e89972"],["422412341222",0,"6aac8e3a353dd3945bfca3c88f6bdfd4b028be0850d7c01a957470e9cb256880","c832d092f8a13c063dee20dabd9c6cfb4e3b7bc2d477238dc56f8aad9e28f5c4"],["42241234123",0,"622eab7a27f67eefb4b8c1ae20b397ac18cfa7cc130e5514150297f24dbae6fc","0932c6bdf3f6db58aa087b884dae1049a48275960f69b6120750257198878378"],["42241234124",0,"e0b1ceab1ee7d25eabf203c67118c4807cdd45022182e380070b94b4e8afa871","58fd10433e714ab091931cae17822d5827657d8c281ebbcb241dff710fa608d1"]]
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
 for ch in ("odd4_delivery4224123412","odd4_delivery42241234121","odd4_delivery422412341211","odd4_delivery4224123412111","odd4_delivery4224123412112","odd4_delivery422412341212","odd4_delivery422412341213","odd4_delivery4224123412131","odd4_delivery4224123412132","odd4_delivery42241234121321","odd4_delivery42241234121322","odd4_delivery42241234121323","odd4_delivery4224123412133","odd4_delivery4224123412134","odd4_delivery42241234121341","odd4_delivery42241234121342","odd4_delivery422412341214","odd4_delivery42241234122","odd4_delivery422412341221","odd4_delivery422412341222","odd4_delivery42241234123","odd4_delivery42241234124"): verified(ch)
if k=="SEAL": print("WHOLE_4224123412_ACTUAL_22_OF_22")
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
echo '4224123412 WARM FC READY'
worker "$work" odd4_delivery4224123412111 odd4_delivery4224123412112 odd4_delivery422412341211 odd4_delivery422412341212 odd4_delivery4224123412131 odd4_delivery42241234121321 odd4_delivery42241234121322 odd4_delivery42241234121323 odd4_delivery4224123412132 odd4_delivery4224123412133 odd4_delivery42241234121341 odd4_delivery42241234121342 odd4_delivery4224123412134 odd4_delivery422412341213 odd4_delivery422412341214 odd4_delivery42241234121 odd4_delivery422412341221 odd4_delivery422412341222 odd4_delivery42241234122 odd4_delivery42241234123 odd4_delivery42241234124 odd4_delivery4224123412
verify_receipts SEAL
