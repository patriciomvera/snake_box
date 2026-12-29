#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9v6_mid51|g9v6_mid52|g9v6_p112_n0|g9v6_p112_n1|g9v6_p112_n2|g9v6_p112_n3|g9v6_p112_n4|g9v6_p112_n5|g9v6_p112_n6|g9v6_p113_n0|g9v6_p113_inherited_indent_v2|g9v6_p113_n2|g9v6_mid53|g9v6_p114_n0|g9v6_p114_inherited_indent_v2|g9v6_p114_n2|g9v6_p115_n0|g9v6_p115_inherited_indent_v2|g9v6_p115_n2|g9v6_mid54|g9v6_mid55|g9v6_p116_n0|g9v6_p116_inherited_indent_v2|g9v6_p116_n2|g9v6_p117_n0|g9v6_p117_inherited_indent_v2|g9v6_p117_n2|g9v6_mid56|g9v6_p118_n0|g9v6_p118_inherited_indent_v2|g9v6_p118_n2|g9v6_p119_n0|g9v6_p119_inherited_indent_v2|g9v6_p119_n2|g9v6_mid58|g9v6_mid59|g9v6_p120_n0|g9v6_p120_inherited_indent_v2|g9v6_p120_n2|g9v6_p121_n0|g9v6_p121_inherited_indent_v2|g9v6_p121_n2|g9v6_mid60|g9v6_p122_n0|g9v6_p122_inherited_indent_v2|g9v6_p122_n2|g9v6_p123_n0|g9v6_p123_inherited_indent_v2|g9v6_p123_n2|g9v6_mid61|g9v6_mid62|g9v6_p124_n0|g9v6_p124_inherited_indent_v2|g9v6_p124_n2|g9v6_p125_n0|g9v6_p125_inherited_indent_v2|g9v6_p125_n2|g9v6_mid63|g9v6_p126_n0|g9v6_p126_inherited_indent_v2|g9v6_p126_n2|g9v6_p127_n0}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9v6_mid51|g9v6_mid52|g9v6_p112_n0|g9v6_p112_n1|g9v6_p112_n2|g9v6_p112_n3|g9v6_p112_n4|g9v6_p112_n5|g9v6_p112_n6|g9v6_p113_n0|g9v6_p113_inherited_indent_v2|g9v6_p113_n2|g9v6_mid53|g9v6_p114_n0|g9v6_p114_inherited_indent_v2|g9v6_p114_n2|g9v6_p115_n0|g9v6_p115_inherited_indent_v2|g9v6_p115_n2|g9v6_mid54|g9v6_mid55|g9v6_p116_n0|g9v6_p116_inherited_indent_v2|g9v6_p116_n2|g9v6_p117_n0|g9v6_p117_inherited_indent_v2|g9v6_p117_n2|g9v6_mid56|g9v6_p118_n0|g9v6_p118_inherited_indent_v2|g9v6_p118_n2|g9v6_p119_n0|g9v6_p119_inherited_indent_v2|g9v6_p119_n2|g9v6_mid58|g9v6_mid59|g9v6_p120_n0|g9v6_p120_inherited_indent_v2|g9v6_p120_n2|g9v6_p121_n0|g9v6_p121_inherited_indent_v2|g9v6_p121_n2|g9v6_mid60|g9v6_p122_n0|g9v6_p122_inherited_indent_v2|g9v6_p122_n2|g9v6_p123_n0|g9v6_p123_inherited_indent_v2|g9v6_p123_n2|g9v6_mid61|g9v6_mid62|g9v6_p124_n0|g9v6_p124_inherited_indent_v2|g9v6_p124_n2|g9v6_p125_n0|g9v6_p125_inherited_indent_v2|g9v6_p125_n2|g9v6_mid63|g9v6_p126_n0|g9v6_p126_inherited_indent_v2|g9v6_p126_n2|g9v6_p127_n0) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9v6_mid51': '190b97e44bf35f84dd462748107f163b6a074430bd2cb94f98fb6110b38fbfb5', 'g9v6_mid52': '47bc8b7688a65f9c18e9b8790bc87a3b61ce839d44d7b2860712bbeef4c4e4b4', 'g9v6_p112_n0': '13a9b8588cbdcd84a2ceb55c5584de9716cf72ca0dd71e32f9dc8aad22f8ec9d', 'g9v6_p112_n1': 'e3546643d00d9008579da954e5204f41f12772f95beead564d29f1ff93eb4c04', 'g9v6_p112_n2': '0953dbe04c46e76da53179f72921a6342aaf78610e9a15480065666b8a689a1c', 'g9v6_p112_n3': '526e29bcef068b0ccd0f88e0026bfddaabad28ee4813284f36dca8ae87a2e426', 'g9v6_p112_n4': 'b1f2579f32c94af96b25f399bd53f26d67fa73159409d98f84820d17edca4c27', 'g9v6_p112_n5': 'ef2b5a31279e49f94fde1b246b46013bcbb3d2a974d6fc51866ecc92cd199f5a', 'g9v6_p112_n6': 'b88c9d96fc134fcc218f96e4cab0b48bfa7db2a088241ff408730688ab7168f2', 'g9v6_p113_n0': 'f974f43c5d7942b0a15434c4266655b8695ea0c4636e7a5b92d5ee4e3756dfd5', 'g9v6_p113_inherited_indent_v2': '4f1f3306880e501c67360701eed619e813e87a8556eb002c7a2056cd5355f917', 'g9v6_p113_n2': 'f5cc7bf6c8d195993ee17c13c8478bc0f336e4bdee5b1f5a6f97d6f76b943905', 'g9v6_mid53': 'c9f98b502ca90dc197036dbd34c83196cd448e1ac13051fc617fd0f06cb26c78', 'g9v6_p114_n0': 'f367e3d053095d97ab1316dd586e4af5ca26b18ec9865a95b4e8df15bf4c269c', 'g9v6_p114_inherited_indent_v2': '2a519b1511e53cf9831e2c500483bf611f440c286deff9ac16deadef86e8f89a', 'g9v6_p114_n2': '65fa06dc33030f67facc0dae8cfc39f88ef150fc7e79bdc4e78df8d2d557c451', 'g9v6_p115_n0': 'b0db0f6df7ed57c765e41e08827ece7e256a2903ab7089e550fb91f79d0353d5', 'g9v6_p115_inherited_indent_v2': 'daba95025cd01ab6dd445af392eed5fd1d49820177b4306c5eca95e2c140ac88', 'g9v6_p115_n2': '6961c41869a10258b226fc1abb4a90010fc4340dc069583e06e0338ee9f52cec', 'g9v6_mid54': '4034e6556ffe613e6282d419bef070778995ab4581a82588d8ba7a078b6ceed4', 'g9v6_mid55': '644d87ee4420de12673bb35b07346d13e350152d71672e85b0e94f1686066f4c', 'g9v6_p116_n0': '5a0d7296f74d0f15aec182bd541f64f88dd1b3f3edba32fe4818f6112fe4bb41', 'g9v6_p116_inherited_indent_v2': 'ebc3573b52bfa706596e5a90c90ddaf6c1c5b22716ad8065a72cf9985135e70a', 'g9v6_p116_n2': '49747ccee2bf8310bae3df01501559ce08c1f97e96134009b5cd050f2bced481', 'g9v6_p117_n0': 'd85a9a8363df287e2ed2ff43377746b370e4b517aeed554bc851df22c810443c', 'g9v6_p117_inherited_indent_v2': 'a561b7c23536559edbefe92424a603e52f8ac87941e2df83a06b9e66549e08b4', 'g9v6_p117_n2': '1a99f721452f1b118c5238ef83117798e3daeb4fa64d4a27918877e644034c32', 'g9v6_mid56': '3e7d0a77407e7b1e90b4b0049c5eaed8433f19cc69ededdce49244c27ee1b772', 'g9v6_p118_n0': 'a62dbc9b773997aab8e0750b15926cac9145251ace71fec91233f58a9afd190c', 'g9v6_p118_inherited_indent_v2': 'd6091b0e8af4d844c263c12c02d590a069aeb0dd99842eb29c4f4ea276c3ef84', 'g9v6_p118_n2': 'c9dd397a005a7b6c9f0c61de235066174fde9311ac9362e007b3b4a67dd3c887', 'g9v6_p119_n0': '6d99819ff40be2f62c113dc722a51b4021664ec8668040b36324d73e4fb9e2a3', 'g9v6_p119_inherited_indent_v2': 'fbb08312ef81857aa270bac6d7110dfff08970f870792ceb8acafc3e5b7616da', 'g9v6_p119_n2': '5e17525e5c20556986b5d451d26784b01e209b6bfdb0fa6179a9640e96a23420', 'g9v6_mid58': '680099fe517d77750c9fad35275e2b63b89656c9efdb8c6d2bff6db311a85b65', 'g9v6_mid59': '02ba12aacbb05e435c9064129fc7161970ab794c26dc9a1607ec0bd7c6165519', 'g9v6_p120_n0': '2960fb3ed06499f76cf9ba72f74aa6d1abdd1b4fba2e1ccaa4875aba4d06f149', 'g9v6_p120_inherited_indent_v2': '29fcd8f2790187425dd302c5e11bcc417a7881692bd91c87d716cded9d0d3079', 'g9v6_p120_n2': 'f1391e06527b896004d68a178f83728f5778468057570b04ed2f767aaa2abadf', 'g9v6_p121_n0': '3ed290f93f58c435ac892acb73f7fe0552c899f483af60618d8665fabfa78426', 'g9v6_p121_inherited_indent_v2': 'a23a97677ee3a8c80ebb3aaa7052fb4aaef84c10896bdb316d106da2a5bf573b', 'g9v6_p121_n2': 'fe88ef7423b62d99981aecc1f8d8199b9fb1909a6c339cad504281e4517da8e3', 'g9v6_mid60': '4ff4d188b101d281fffe982ee973e78c16c430cba970e0a93ce34e460fb07c5e', 'g9v6_p122_n0': '11b891a7991b5fdaf4728f3b47e5cd7739f5a7e2757fbfdb5d290bce6fc929f4', 'g9v6_p122_inherited_indent_v2': 'd0d12ca1d5d16df01c874839fbabc2b2dc57bd8ed315158551461564669eeb51', 'g9v6_p122_n2': '7264ed4f5ad22a5317c25085333c328858a284d3d0b4334e14367586a7c9e4bf', 'g9v6_p123_n0': '4c7edf33a42fd94d47681d6cfae48ee4b592a9d3eea3c7425dcc846c0457816e', 'g9v6_p123_inherited_indent_v2': 'eaeae3c27074f7b7ad1795fd605cac5bb88abe8d50b15a4339dca4cce38b249c', 'g9v6_p123_n2': '27ea06111c379a92dafe4fb5c33177ec262467462e65a8d4e899fd324d1dd7ba', 'g9v6_mid61': 'ef1299d176dd1997a159682487d631246c5419bf34308f2c4424fdd8107367e1', 'g9v6_mid62': '2838fa8e3324a8a91abdc6c3652db5445c565cb58e96cf3387460936aeccedb6', 'g9v6_p124_n0': '51e77b987bac693ea46d238ca551f34aa07e7b36220b38c95deb0481de1f1428', 'g9v6_p124_inherited_indent_v2': '494a0df66916a2fb96be9e7816dffe7c2c5fba889757ce9eb0d4140a3ad02fba', 'g9v6_p124_n2': '9b85d53c0233499239d38ba3a0e5ab1137143084527f3375af430bbee77bf152', 'g9v6_p125_n0': '2c70573ef2f611fc83656b3b972b6c94519771134f7c00eba166c0840b5e4897', 'g9v6_p125_inherited_indent_v2': '5b00f8be7c4e412e3da0d93f06643066f1268becbec367d63dbf575e44c6b82f', 'g9v6_p125_n2': '7006877440e356e2397970609e2f91e08a7169a771cdafc84415c7444f7a6f80', 'g9v6_mid63': 'b7dfaf8cffb7ea3332a2fbe0d79f245604010244dff0b14d71d8bd138169a26b', 'g9v6_p126_n0': '9d34f0c93326a1010ae6751f13de406611bf39a1602a6ed43cf4bfd0c7a3a7c2', 'g9v6_p126_inherited_indent_v2': 'ad3f5339c03c2dd45bab81d66c9a6bdb7ba40c4adcff474b777a335f038360e9', 'g9v6_p126_n2': 'b053929fad7cf8a9ccae78f362e4b77ee2f885e2a7689f181e8ee3c49e0c13d4', 'g9v6_p127_n0': '54abb0ef3137bb35ac765fb078c2d650d21026f68654cedd9284c7b0cede7e6d'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g9v6_mid51': 9, 'g9v6_mid52': 10, 'g9v6_p112_n0': 11, 'g9v6_p112_n1': 12, 'g9v6_p112_n2': 13, 'g9v6_p112_n3': 13, 'g9v6_p112_n4': 13, 'g9v6_p112_n5': 13, 'g9v6_p112_n6': 12, 'g9v6_p113_n0': 11, 'g9v6_p113_inherited_indent_v2': 12, 'g9v6_p113_n2': 12, 'g9v6_mid53': 10, 'g9v6_p114_n0': 11, 'g9v6_p114_inherited_indent_v2': 12, 'g9v6_p114_n2': 12, 'g9v6_p115_n0': 11, 'g9v6_p115_inherited_indent_v2': 12, 'g9v6_p115_n2': 12, 'g9v6_mid54': 9, 'g9v6_mid55': 10, 'g9v6_p116_n0': 11, 'g9v6_p116_inherited_indent_v2': 12, 'g9v6_p116_n2': 12, 'g9v6_p117_n0': 11, 'g9v6_p117_inherited_indent_v2': 12, 'g9v6_p117_n2': 12, 'g9v6_mid56': 10, 'g9v6_p118_n0': 11, 'g9v6_p118_inherited_indent_v2': 12, 'g9v6_p118_n2': 12, 'g9v6_p119_n0': 11, 'g9v6_p119_inherited_indent_v2': 12, 'g9v6_p119_n2': 12, 'g9v6_mid58': 9, 'g9v6_mid59': 10, 'g9v6_p120_n0': 11, 'g9v6_p120_inherited_indent_v2': 12, 'g9v6_p120_n2': 12, 'g9v6_p121_n0': 11, 'g9v6_p121_inherited_indent_v2': 12, 'g9v6_p121_n2': 12, 'g9v6_mid60': 10, 'g9v6_p122_n0': 11, 'g9v6_p122_inherited_indent_v2': 12, 'g9v6_p122_n2': 12, 'g9v6_p123_n0': 11, 'g9v6_p123_inherited_indent_v2': 12, 'g9v6_p123_n2': 12, 'g9v6_mid61': 9, 'g9v6_mid62': 10, 'g9v6_p124_n0': 11, 'g9v6_p124_inherited_indent_v2': 12, 'g9v6_p124_n2': 12, 'g9v6_p125_n0': 11, 'g9v6_p125_inherited_indent_v2': 12, 'g9v6_p125_n2': 12, 'g9v6_mid63': 10, 'g9v6_p126_n0': 11, 'g9v6_p126_inherited_indent_v2': 12, 'g9v6_p126_n2': 12, 'g9v6_p127_n0': 11}[key]
for i,a in enumerate(parents):
 b=(p/a['path']).read_bytes();assert sha(b)==a['sha256']
 if i:assert ('import OMAReductions.R_'+pathlib.Path(parents[i-1]['path']).stem.replace('.','_')+'\n').encode() in b
b=(p/c['file']).read_bytes();assert ('import OMAReductions.R_'+pathlib.Path(parents[-1]['path']).stem.replace('.','_')+'\n').encode() in b
l=json.loads((p/(key+'-lint-only.json')).read_bytes());assert l['ok'] and len(l.get('hypotheses',[]))==c['subgoals'] and l['file']==c['file']
print('Q7_C6_PLAN',key,c['sha256'],c['target'],*(x['sha256']for x in parents),flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# A source-only plan is intentionally not a dispatch entitlement.
if [[ "$mode" == --run ]]; then
  python3 -I "$pkg/verify-actual.py" "$pkg"
fi

# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="$(mktemp -d /tmp/q7-c6-half.XXXXXXXX)";echo "Q7_C6_WORK $work"
export HOME="$work/home";mkdir -p "$HOME" "$work/run"
export PATH="$HOME/.elan/bin:$PATH"
# Exact proven C4 transport reconstruction: 15 pinned public blobs +184 immutable metadata objects.
# Fetch only pinned files from the user's public checkpoint; no upstream Git transport at runtime.
offline="$work/pinned-oma"; vendor="$work/oma-vendor"; metadata="$work/oma-metadata"; mkdir -p "$vendor" "$metadata"
python3 -I - "$pkg" "$work" <<'PYVENDOR'
import concurrent.futures,subprocess,hashlib,sys,pathlib
pkg,work=map(pathlib.Path,sys.argv[1:]);base='https://raw.githubusercontent.com/patriciomvera/snake_box/618dd9f339fd497b0e42d5f1ad7c861c523f9081/checkpoints/q7-c4-42222-recovery/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def retrieve(item):
 rel,h=item;dest=work/rel;dest.parent.mkdir(parents=True,exist_ok=True);subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+rel,'-o',str(dest)],check=True);b=dest.read_bytes();assert sha(b)==h,rel;return rel,len(b)
fixed=[('prepare-oma-offline.sh','bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc'),('oma-metadata/chunks.sha256','8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2'),('oma-metadata/objects.txt','fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5')]
with concurrent.futures.ThreadPoolExecutor(4) as e:initial=list(e.map(retrieve,fixed))
rows=[line.split() for line in (pkg/'oma-objects.txt').read_text().splitlines()];assert len(rows)==15
items=[('oma-vendor/'+name,digest)for blob,digest,name in rows]
chunks=[line.split()for line in (work/'oma-metadata/chunks.sha256').read_text().splitlines()];assert len(chunks)==9 and all(name==f'part-{i:02d}.b64'for i,(_,name)in enumerate(chunks));items.extend(('oma-metadata/'+name,digest)for digest,name in chunks)
with concurrent.futures.ThreadPoolExecutor(6) as e:done=list(e.map(retrieve,items))
print('Q7_HF_OFFLINE_VENDOR_VERIFIED',len(initial)+len(done),sum(n for _,n in initial+done),flush=True)
PYVENDOR
bash "$work/prepare-oma-offline.sh" "$vendor" "$pkg/oma-objects.txt" "$offline" "$metadata"
export GIT_NO_LAZY_FETCH=1
test "$(git -C "$offline" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519

export OMA_PINNED_LOCAL="$offline"
run="$work/run"
if [[ "$mode" == --verify-only ]]; then
  mkdir "$work/static"
  cp -a "$offline" "$work/static/oma"
  python3 -I - "$pkg" "$key" "$work/static/oma" <<'PYSTATIC'
import pathlib,sys,json,shutil
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];oma=pathlib.Path(sys.argv[3]);c=json.loads((p/'cases.json').read_text())[key]
for f in c['inputs']:
 d=oma/'reductions'/pathlib.Path(f).name;assert not d.exists();shutil.copyfile(p/f,d)
d=oma/c['file'];d.parent.mkdir(exist_ok=True);assert not d.exists();shutil.copyfile(p/c['file'],d)
print(c['file'])
PYSTATIC
  f="$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))[sys.argv[2]]["file"])' "$pkg/cases.json" "$key")"
  (cd "$work/static/oma";OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 bash tools/check.sh "$f" "$work/static/lint.json" --batch-lint-only)
  echo Q7_C6_OFFLINE_LINT_OK
  exit 0
fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh;fi
fi
if ! command -v elan >/dev/null;then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# cold worker cache restored solely with official pinned commands; no duplicated prior proof roots.
bash "$pkg/check-leaves-local-transport.sh" probe "$run"
bash "$pkg/check-leaves-local-transport.sh" warm "$run"
echo "Q7_C6_BEGIN $key $(date -u)"
rc=0
export GROUP="$key" RUN="$run" PKG="$pkg"
test -x /usr/bin/time
sudo -n --preserve-env=GROUP,RUN,PKG,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" /usr/bin/time -v -o "$work/metrics.txt" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
cat "$work/metrics.txt"
cat "$work/check.log"
python3 -I - "$run" "$key" "$rc" <<'PYRECEIPT'
import pathlib,sys,gzip,base64,hashlib,json
run=pathlib.Path(sys.argv[1]);key=sys.argv[2]
dirs=list(run.glob('result.*/'+key))
if dirs:
 assert len(dirs)==1
 p=dirs[0]
 for f in ['verdict.json','check.log','lint.log','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
  x=p/f
  if not x.is_file():continue
  b=x.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode();chunks=[s[i:i+1800]for i in range(0,len(s),1800)]
  print('Q7_C6_RAW_FILE',key,f,len(b),hashlib.sha256(b).hexdigest(),len(chunks),flush=True)
  for i,c in enumerate(chunks,1):print('Q7_C6_RAW_CHUNK',key,f,i,len(chunks),c,flush=True)
print('Q7_C6_END',key,sys.argv[3],flush=True)
PYRECEIPT
exit "$rc"
