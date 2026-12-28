#!/usr/bin/env bash
# Dormant standard-public transport. No proof/checker changes, dispatch only after root approval.
set -euo pipefail
umask 077
[[ $# == 3 && "$2" == /* && ! -e "$2" && ( "$3" == dynamic || "$3" == final ) ]] || { echo "Usage: SOURCE_CHECKOUT ABSOLUTE_NEW_WORK dynamic|final"; exit 64; }
pkg="$(cd "$1" && pwd)"; root="$2"; shard="$3"
[[ "$shard" == dynamic ]]
test "$(git -C "$pkg" rev-parse HEAD)" = feafd4419d0fffbe3159e33d6519721b60f23df6
(cd "$pkg"; echo 'facbc1f30005cff477c36ab785e6ee3953ab6a9b83c9687a7d4e6aca2f43fe29  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo '0dff56795893fd0e272746d60d63b587970fdff8ca0e1ddac32836e00839a10c  verify-triangle-offline-warm.sh' | sha256sum -c -)
python3 -I - "$pkg" "$shard" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);c=json.load(open(p/'cases.json'));k=sys.argv[2];assert sorted(c)==['dynamic','final'] and c['dynamic']['sha']=='3a7da2ba25422c7c3705766d45c611570e592be9db1fe4ec333170c2992fbd26' and c['final']['sha']=='00822119d2dcf20552e7b18e980ec47c28df3add3825f66cb010bfbfc2a840e2' and k in c;print('EXACT_GROUP',k,flush=True)
PY
mkdir -p "$root"
export LC_ALL=C.UTF-8 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
for x in git curl tar python3 sha256sum timeout /usr/bin/time systemd-run sudo; do command -v "$x" >/dev/null || exit 2; done
if ! command -v lean >/dev/null || ! lean --version 2>/dev/null | grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'; then
 curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$root/elan.tar.gz"
 tar -xzf "$root/elan.tar.gz" -C "$root" elan-init
 "$root/elan-init" -y --no-modify-path --default-toolchain none
 export PATH="$HOME/.elan/bin:$PATH"
 elan toolchain install "$ELAN_TOOLCHAIN"
fi
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
fc="$root/FC";pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
git init -q "$fc";git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
for wait_s in 0 30 60; do sleep "$wait_s"; git -C "$fc" fetch --depth=1 --no-tags origin "$pin" && break; done
git -C "$fc" checkout -q --detach "$pin";test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
(cd "$fc"; timeout 1200 lake exe cache get >"$root/cache.log" 2>&1) || { tail -c 4000 "$root/cache.log"; exit 2; }
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$fc"; /usr/bin/time -v timeout 1200 lake build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-prewarm.log" 2>&1) || { tail -c 12000 "$root/fc-prewarm.log"; exit 2; }
(cd "$fc"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$root/fc-no-build.log" 2>&1) || { tail -c 12000 "$root/fc-no-build.log"; exit 2; }
echo "Q7_TRI_WARM_NO_BUILD_PASSED $shard"
# Diagnostic-only, exact original source. No official retry.
# If cgroup OOM stops the scope, keep prior raw evidence and retry only deduplicated residual after diagnosis.
cat > "$root/diagnostic-inner.sh" <<'EXACT_DIAGNOSTIC_INNER'
#!/usr/bin/env bash
# Offline transport only; official Lean/checker files unchanged. No submit or dispatch.
set -euo pipefail
umask 077
[[ $# == 4 && ( "$1" == --dry || "$1" == --check ) ]] || { echo 'usage: --dry|--check DEDICATED_WARM_FC ABSOLUTE_NEW_WORK dynamic|final|all'; exit 64; }
mode=$1; fc=$2; work=$3; shard=$4; [[ "$shard" == dynamic ]]
[[ "$work" == /* && ! -e "$work" ]]
pkg="$(realpath "$TRI_DIAG_PKG")"
mkdir -p "$work/receipts"
(cd "$pkg"; sha256sum --quiet -c SHA256SUMS)
bash "$pkg/prepare-oma-offline.sh" "$pkg/oma-vendor" "$pkg/oma-objects.txt" "$work/oma" "$pkg/oma-metadata" > "$work/offline.log" 2>&1
oma="$work/oma"
export OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
unset OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES LEAN_PATH LEAN_SRC_PATH
if [[ "$mode" == --check ]]; then
  export OMA_FC="$(realpath "$fc")"
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
  test "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  lean --version | grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
  (cd "$OMA_FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$work/warm-readiness.log" 2>&1
  # Dedicated warm FC only. Don't reuse another worker's open mutable tree.
  test -z "$(git -C "$OMA_FC" status --porcelain)"
  python3 - "$OMA_FC/lakefile.toml" <<'PY'
from pathlib import Path
import sys
p=Path(sys.argv[1]);t=p.read_text()
if 'name = "OMAReductions"' not in t:
 p.write_text(t+'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
PY
  mkdir -p "$OMA_FC/OMAReductions"
fi
python3 - "$pkg" "$oma" "$work" "$mode" "$shard" <<'PY'
import base64,gzip,hashlib,json,os,pathlib,re,shutil,subprocess,sys
pkg,oma,work=map(pathlib.Path,sys.argv[1:4]);mode=sys.argv[4];shard=sys.argv[5]
cases=json.loads((pkg/'cases.json').read_text())
assert list(cases)==['dynamic','final']
keys=list(cases) if shard=='all' else [shard];assert len(keys) in (1,2)
cases={k:cases[k] for k in keys};print('EXACT_SELECTOR',shard,*cases,flush=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for k,c in cases.items():
  dest=work/'receipts'/k;dest.mkdir()
  staged=[]
  try:
    for rel,h in c['ancestors']:
      src=pkg/rel;out=oma/'reductions'/src.name;assert sha(src)==h
      if out.exists():assert sha(out)==h
      else:shutil.copyfile(src,out);staged.append(out)
    src=pkg/c['file'];out=oma/c['file'];out.parent.mkdir(exist_ok=True)
    assert sha(src)==c['sha'] and not out.exists()
    shutil.copyfile(src,out);staged.append(out)
    pp=subprocess.run(['python3','-I','tools/lint.py','--base-paths',c['file']],cwd=oma,text=True,capture_output=True,check=True).stdout.splitlines()
    present=subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*pp],cwd=oma,text=True).splitlines()
    assert not present,(k,present)
    lineage={'checkerRevision':os.environ['OMA_LINT_BASE'],'sourceSHA':c['sha'],'orderedAncestors':c['ancestors'],'basePaths':pp,'present':present,'target':c['target']}
    (dest/'lineage.json').write_text(json.dumps(lineage,indent=2)+'\n')
    lint=dest/'lint.json';ll=dest/'lint.log'
    with ll.open('wb') as log:
      rc=subprocess.run(['bash','tools/check.sh',c['file'],str(lint),'--batch-lint-only'],cwd=oma,stdout=log,stderr=subprocess.STDOUT).returncode
    l=json.loads(lint.read_text())
    assert rc==0 and l['ok'] and l['target']==c['target'] and l['type']==c['type'] and len(l.get('hypotheses',[]))==c['hypotheses'],(k,l)
    assert l['imports']==c['parentModule']
    print('STATIC_LINT_OK',k,c['sha'],flush=True)
    if mode=='--check':
      fc=pathlib.Path(os.environ['OMA_FC']);module=c['parentModule']
      mkey=hashlib.sha256(module.encode()).hexdigest()
      if not (work/('warm-'+mkey+'.ok')).exists():
        with (dest/'ancestor-stage.log').open('wb') as log:
          subprocess.run(['timeout','120','lean','--run',str(oma/'tools/oma_stage.lean'),str(oma),module],cwd=fc,stdout=log,stderr=subprocess.STDOUT,check=True)
        with (dest/'ancestors.json').open('wb') as log:
          subprocess.run(['python3','-I',str(oma/'tools/lint.py'),'--merged',str(fc),module],cwd=fc,stdout=log,check=True)
        a=json.loads((dest/'ancestors.json').read_text());assert a['ok'] and len(a['checked'])==len(c['ancestors'])
        with (dest/'ancestor-warm.log').open('wb') as log:
          subprocess.run(['/usr/bin/time','-v','timeout','3600','lake','build',module],cwd=fc,stdout=log,stderr=subprocess.STDOUT,check=True)
        (work/('warm-'+mkey+'.ok')).write_text(module+'\n')
      # Diagnostic only: exact source, pinned imported parent, no official verdict.
      argv=['timeout','120','lake','env','lean','--json','-Dlinter.unusedSimpArgs=false',str(out)]
      assert sha(out)==c['sha']
      (dest/'diagnostic-argv.json').write_text(json.dumps({'argv':argv,'sourceSHA':c['sha'],'orderedAncestors':c['ancestors'],'mode':'diagnostic-only-no-official-verdict'},indent=2)+'\n')
      with (dest/'diagnostic.stdout').open('wb') as so,(dest/'diagnostic.stderr').open('wb') as se:
        rc=subprocess.run(argv,cwd=fc,stdout=so,stderr=se).returncode
      print('Q7_TRI_DIAGNOSTIC_EXIT',rc,flush=True)
      for rawline in (dest/'diagnostic.stdout').read_text(errors='replace').splitlines():
        try:
          d=json.loads(rawline)
          if d.get('severity')=='error':print('Q7_TRI_DIAGNOSTIC_ERROR',rawline,flush=True)
        except Exception: print('Q7_TRI_DIAGNOSTIC_RAW',rawline,flush=True)
      print((dest/'diagnostic.stderr').read_text(errors='replace'),flush=True)
      (dest/'diagnostic-result.json').write_text(json.dumps({'exit':rc,'officialVerdict':False},indent=2)+'\n')
      assert sha(out)==c['sha']
      with (dest/'checked.sha256').open('w') as h:
        for p in sorted(dest.iterdir()):
          if p.name!='checked.sha256':h.write(sha(p)+'  '+p.name+'\n')
      raw={p.name:base64.b64encode(p.read_bytes()).decode() for p in sorted(dest.iterdir()) if p.is_file()}
      payload=gzip.compress(json.dumps(raw,sort_keys=True,separators=(',',':')).encode(),mtime=0)
      digest=hashlib.sha256(payload).hexdigest();enc=base64.b64encode(payload).decode();chunks=[enc[i:i+3000] for i in range(0,len(enc),3000)]
      for i,ch in enumerate(chunks,1):print('Q7_TRI_DIAGNOSTIC_RAW_ARCHIVE','dynamic',digest,f'{i}/{len(chunks)}',ch,flush=True)
      raise SystemExit(0 if rc!=124 else 124)
  finally:
    for f in staged:f.unlink()
print('ALL_EXACT_'+('ACTUAL_ACCEPTED' if mode=='--check' else 'STATIC_LINT_OK'),len(cases),flush=True)
PY

EXACT_DIAGNOSTIC_INNER
rc=0
sudo -n --preserve-env=LC_ALL,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" TRI_DIAG_PKG="$pkg" bash "$root/diagnostic-inner.sh" --check "$fc" "$root/check" "$shard" || rc=$?
if [[ $rc != 0 ]]; then
 for f in "$root/check/warm-readiness.log" "$root/check/offline.log" "$root/check/receipts/$shard/actual-result.json" "$root/check/receipts/$shard/check.log"; do [[ ! -f "$f" ]] || { printf 'Q7_TRI_DIAGNOSTIC %s\n' "$f"; tail -c 2500 "$f"; }; done
fi
exit "$rc"
