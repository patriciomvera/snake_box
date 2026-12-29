#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g33v6_lower1_02|g33v6_lower1_03|g33v6_lower1_04|g33v6_lower1_05|g33v6_lower1_06|g33v6_lower1_07|g33v6_lower1_08|g33v6_lower1_09|g33v6_lower1_10|g33v6_lower1_11|g33v6_lower1_12|g33v6_lower1_13|g33v6_lower1_14|g33v6_lower1_15|g33v6_lower1_16|g33v6_lower1_17|g33v6_lower1_18|g33v6_lower1_19|g33v6_lower1_20|g33v6_lower1_21|g33v6_lower1_22|g33v6_lower1_23|g33v6_lower1_24|g33v6_lower1_25|g33v6_lower1_26|g33v6_lower1_27|g33v6_lower1_28|g33v6_lower1_29|g33v6_lower1_30|g33v6_lower1_31|g33v6_lower1_32|g33v6_lower1_33|g33v6_lower1_34|g33v6_lower1_35|g33v6_lower1_36|g33v6_lower1_37|g33v6_lower1_38|g33v6_lower1_39|g33v6_lower1_40|g33v6_lower1_41|g33v6_lower1_42|g33v6_lower1_43|g33v6_lower1_44|g33v6_lower1_45|g33v6_lower1_46|g33v6_lower1_47|g33v6_lower1_48|g33v6_lower1_49|g33v6_lower1_50|g33v6_lower1_51|g33v6_lower1_52|g33v6_lower1_53|g33v6_lower1_54|g33v6_lower1_55|g33v6_lower1_56|g33v6_lower1_57|g33v6_lower1_58|g33v6_lower1_59|g33v6_lower1_60|g33v6_lower1_61|g33v6_lower1_62|g33v6_lower1_63|g33v6_lower1_64|g33v6_lower1_65|g33v6_lower1_66|g33v6_lower1_67|g33v6_lower1_68|g33v6_lower1_69|g33v6_lower1_70|g33v6_lower1_71|g33v6_lower1_72|g33v6_lower1_73|g33v6_lower1_74|g33v6_lower1_75|g33v6_lower1_76|g33v6_lower1_77}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g33v6_lower1_02|g33v6_lower1_03|g33v6_lower1_04|g33v6_lower1_05|g33v6_lower1_06|g33v6_lower1_07|g33v6_lower1_08|g33v6_lower1_09|g33v6_lower1_10|g33v6_lower1_11|g33v6_lower1_12|g33v6_lower1_13|g33v6_lower1_14|g33v6_lower1_15|g33v6_lower1_16|g33v6_lower1_17|g33v6_lower1_18|g33v6_lower1_19|g33v6_lower1_20|g33v6_lower1_21|g33v6_lower1_22|g33v6_lower1_23|g33v6_lower1_24|g33v6_lower1_25|g33v6_lower1_26|g33v6_lower1_27|g33v6_lower1_28|g33v6_lower1_29|g33v6_lower1_30|g33v6_lower1_31|g33v6_lower1_32|g33v6_lower1_33|g33v6_lower1_34|g33v6_lower1_35|g33v6_lower1_36|g33v6_lower1_37|g33v6_lower1_38|g33v6_lower1_39|g33v6_lower1_40|g33v6_lower1_41|g33v6_lower1_42|g33v6_lower1_43|g33v6_lower1_44|g33v6_lower1_45|g33v6_lower1_46|g33v6_lower1_47|g33v6_lower1_48|g33v6_lower1_49|g33v6_lower1_50|g33v6_lower1_51|g33v6_lower1_52|g33v6_lower1_53|g33v6_lower1_54|g33v6_lower1_55|g33v6_lower1_56|g33v6_lower1_57|g33v6_lower1_58|g33v6_lower1_59|g33v6_lower1_60|g33v6_lower1_61|g33v6_lower1_62|g33v6_lower1_63|g33v6_lower1_64|g33v6_lower1_65|g33v6_lower1_66|g33v6_lower1_67|g33v6_lower1_68|g33v6_lower1_69|g33v6_lower1_70|g33v6_lower1_71|g33v6_lower1_72|g33v6_lower1_73|g33v6_lower1_74|g33v6_lower1_75|g33v6_lower1_76|g33v6_lower1_77) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g33v6_lower1_02': 'bd165cf3fe3dbb489dd96ca7712ab14b77a03a1df6f1bf2534c8fae9cc6484e9', 'g33v6_lower1_03': '3f25c4f294fe6138ad8cc46d2b4db92a3c1840383150d8cf5fd61c23a85f05bd', 'g33v6_lower1_04': '4013724c69315e4fe4e83855f1ea376262c96aae9fcb541358723149e36e0930', 'g33v6_lower1_05': '7cb968fd082791e47cb180cc77610c62ce18e5d331ee3fcf83ef9797a2f33ba5', 'g33v6_lower1_06': 'd286b2b0e1cdd7a0bb4bd95ec4df1ea7fb157023c92b05e1dffb75c6d584d290', 'g33v6_lower1_07': '823eb23029f9cfcda6fff432f60d7a19dc64941491d7657efcd74daf1797bad4', 'g33v6_lower1_08': '5273158451c5f3211c19da45299b118fb0a0f505c07df2a0a2e6e5b4375cfc7f', 'g33v6_lower1_09': '509469eb7a26d5f3827378db72e8dc8281f7dfa507bbbf20ec0bf71a6ba5a3fb', 'g33v6_lower1_10': '580f1753de577dc9bac917c817a7ba271534b35bd7565198b7464dbb93366b1b', 'g33v6_lower1_11': '08d1c7a1725e0350b387b5bd331927ba2cdfc5183b29521f06ff4b26550cf508', 'g33v6_lower1_12': '456000e50484ec5554a7cfe1bd67c402aa9e36137fdae88738f65ad7bd3b985a', 'g33v6_lower1_13': '9f76893e0fc47587ca6944595c83d288c8639325527d8aeaca2efe0a71a07b0c', 'g33v6_lower1_14': '762eea127cabb3fe09451fd14980d06c712a4751a42ae0a03f83c0309adf12d2', 'g33v6_lower1_15': 'e152a39433237bbd7dbd12936f392530234f5525a0933d85a412b96ed6dca6d5', 'g33v6_lower1_16': 'db5e86f93ba7b15c512f94861d11d03ac51a8ddb12ef1212b2ceac631467ff00', 'g33v6_lower1_17': 'ff5e509cf726f8af421eeae784392dc3d219c22aca9dd82e3f03a29c082b0f26', 'g33v6_lower1_18': '00ed6245fff6f1bd2c4a409edc7dad64d21a3efa556f37ed77e60932c15d9054', 'g33v6_lower1_19': '114f184d97f5b842ae08ea5209d0f7a399460cdb2fa9d31b9567e08d68ae720d', 'g33v6_lower1_20': 'c0b80d847ce6e7d6f6a8e9006a972c7ceeda03f4def5dd8087eab055b8989b3c', 'g33v6_lower1_21': '35b05b9237256547c5d671793533b2023068783ef6a91602d4201618ced1bbbb', 'g33v6_lower1_22': 'bc8a78ad010be2638ccf934f39d69245a1cffb250a7768b5e62f57f4fd125087', 'g33v6_lower1_23': 'd022c40e8c7d65f8f56194c4921ac0ef27dd874fe1bf9512ac5ec213ad61ec8a', 'g33v6_lower1_24': 'fbf1a0e272bf2571dc87be6dc7e26f6799e8c4b39bf4e54d315445a04862fe88', 'g33v6_lower1_25': 'd1fd3db56e61288380159204a7284049863b8b7525aa890bceed092b8241c293', 'g33v6_lower1_26': '0ff26e3ff46a8a0be6fcef88415c67658e95b50eec1d967ff01df14b7dafe69d', 'g33v6_lower1_27': '6ed9b3f6d78ee289a0c1642072cd54266d03a77dfadc6832b4477997964e4af7', 'g33v6_lower1_28': 'e5bbd9c9855ad299e36d3336c4dc67783794cf134ada963f2f7e0b77368f7441', 'g33v6_lower1_29': '902a481a908fd32e1b2f3957a5fbbfa2810f4eeb6e737da5d577b36b957412f2', 'g33v6_lower1_30': 'd54315a3ef233f9063fb195bd2c4bc56be55f2d642b58765b4ae9ab7721e2d1a', 'g33v6_lower1_31': '6e2280b886b7796d585f83aa02f36b2509e3a310f094a8b44882e71827b5906c', 'g33v6_lower1_32': '0d69f1df6b957985e09dbca94a4973bb91fed32521b73dfab2c12d51b0fe742b', 'g33v6_lower1_33': '62d56c3725d2f4341549bc635d116ee47c58df1f4ba25dfd9ca82ecebb81fa9f', 'g33v6_lower1_34': '92d166c10790679182e805ef3baa01e156248ed55dadb75f5b8c35abc550f0b6', 'g33v6_lower1_35': '1b04ea0823bb6a4eb92e78a00f6878ef684423ab5fad5b06585ba494e9a94800', 'g33v6_lower1_36': 'c9664466bcbbf546cd15eb285b7f4708e22b102df39cb4309446ff8de48d4319', 'g33v6_lower1_37': '902599f0fe9e12c964fa9abe47b4f671c299b50f51c9e459547b058dca19d113', 'g33v6_lower1_38': 'b2b8f24e22bd90d194703ce50b788cc6c630b78cb76ecbf82cb3f8e5da5e4032', 'g33v6_lower1_39': '2d1e0b29ffdd64a2ffc9cb1b6475f133426403aeafc337fb4275d11d0098a0fc', 'g33v6_lower1_40': '79170641f79b64a61f0cb8596c148985316ecbea949c991d28ae15fbf675fde4', 'g33v6_lower1_41': '005b2a357754acbba6c4cb67c3427c2fb6261a3da050ec553212f4ef1f8630b2', 'g33v6_lower1_42': '28fa80f9d3ae76eff6f6bb43fcf0d0a5537a60436401d5c10d9960be63b238e7', 'g33v6_lower1_43': 'e422d623633f58485e78ee5eb756da3a90ab814da1b0cd29d17812bcff880cd2', 'g33v6_lower1_44': 'dd3db645b069660daf620f60e5a191e814d59b3e97ce0c239dfb38e344da1733', 'g33v6_lower1_45': '096c8a124d54f3c4c494f2b9e6d06f63b75437afd07730f93c2ba7dd5462a392', 'g33v6_lower1_46': '5ae7facd229d4944aef703ade0d1047cd3865f7a0bcce4b09fd2d5ad3fb32bfb', 'g33v6_lower1_47': 'dd37dead5a57af74d0dce5828436ba862a1adcc019d8fea42f79aeb637729db1', 'g33v6_lower1_48': '977488fbdf5ef4ad97c2560d1a0a3f3452bac912b91a30be97c08068f5d9dc83', 'g33v6_lower1_49': '6b321865dc2840aa1e04c9d4e13159fc4924e2ed7768663f92304743a74e8f33', 'g33v6_lower1_50': 'fcb2c81a297f42532bf798a6788c0a5d14b8392499d834371d9dba4be5fc5baa', 'g33v6_lower1_51': 'db84fa5264e3cf08972d5e1669973c61b5b7d795d015309156455eeedd61e16f', 'g33v6_lower1_52': '77f1f2f67e2c13bcfc349dd964de1861e1ea119acabcc552677be185b07b1875', 'g33v6_lower1_53': 'f9543084c11e3719ac2d075d8a4a7990cd9bf16f0862528b626c1224f4ecdcca', 'g33v6_lower1_54': '0c919cffe8ffbc8eacdcf089ac7482cc5f5e90993b736b740e4c4c1321516b1c', 'g33v6_lower1_55': '843816885e49ddb6188eda4119e2b3f220b28d67503a79c884c166a12c91b3ac', 'g33v6_lower1_56': '408dd884cc2e3d9a9395ad3426f4c326b139e0c81fa33a391ed07ce1004f2ebd', 'g33v6_lower1_57': '0d75713e58e5eb1b0d7d2bab30a4b32712c0f502ec56195de038801d571be63d', 'g33v6_lower1_58': '3353cde4d5385fde054caf3f96a30ecac2ad94be284fcafb11a157c44b43bb15', 'g33v6_lower1_59': 'f742d04b12c077db1a82ba61abf8b718b04799084589b8469710773012d91e2c', 'g33v6_lower1_60': 'd8d23a68a756ac2780d2d42d4fcba16560c9cccb8909b10dd4bb3917ab5d271f', 'g33v6_lower1_61': '7c0c96973bc6b423997a46bc36026dbe7a45ceca27407151f1e1dcb432e04fa7', 'g33v6_lower1_62': '34e38fbc3c0d6045920b676ad518d9b5a07b51f20149ae39e4fe15f99f775668', 'g33v6_lower1_63': 'c878d9ae283201f33a5456dfb954467d02cee6535c098fa2db99e782e3495164', 'g33v6_lower1_64': 'e42f7411455d40083c17bfa98f3edba0d2704ecb51f3dba63983e95651e6ed30', 'g33v6_lower1_65': '7e47ea379352e4d7465686affddcf02ef77365538e86fc840013786e6d36bb2c', 'g33v6_lower1_66': '0198187fe28e1f221ed138ac9e1dc893788833b6d471f11280581196925ba9a9', 'g33v6_lower1_67': '3b204b6e6f0845f655a9da149b42326a0b21c9f098ee9a7b6decb78f304a4163', 'g33v6_lower1_68': 'a0f66fb3dad8e143842b6170939b7fd0fb9ccea339a9d04abf957b1380a5bdb7', 'g33v6_lower1_69': 'd58a160c6e7ca114976090569b5231c65c10fa2867a8ec00823a045516819b98', 'g33v6_lower1_70': 'fc588821a3d625f71150cca677d814ba37eba8c994793bdb967d737c860a07ae', 'g33v6_lower1_71': '0a64d8948d47543227e86f4d0466f007c87ebb81f3e4e15e87054d4dd764c7ed', 'g33v6_lower1_72': '475960abc52adbc290956ea8ceb494f0d2bfdf5e5607d061931ae17036945c6d', 'g33v6_lower1_73': '505babda23db39b61ead27effe93b6ecf98160b7792da59b006820ea7a477ef0', 'g33v6_lower1_74': '693daa6d38556948e29caa23d55426b2dc26d90b5953a84700ce2a2765b98369', 'g33v6_lower1_75': 'f465087c1885751728a81d41f164bb5e7f3c2134fbd8f09dc774eb03deb1a6fd', 'g33v6_lower1_76': '9b304ae0fde22cfb7a92c0600aeb827061b603fe4d4ba5f016b2ee91dcfc06a9', 'g33v6_lower1_77': '5f2e9ac193da0587a71e9e9ee098bfe36a4746cf84cce99213ddbd2bfa20b0c0'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g33v6_lower1_02': 8, 'g33v6_lower1_03': 8, 'g33v6_lower1_04': 8, 'g33v6_lower1_05': 8, 'g33v6_lower1_06': 9, 'g33v6_lower1_07': 9, 'g33v6_lower1_08': 9, 'g33v6_lower1_09': 9, 'g33v6_lower1_10': 9, 'g33v6_lower1_11': 9, 'g33v6_lower1_12': 9, 'g33v6_lower1_13': 9, 'g33v6_lower1_14': 10, 'g33v6_lower1_15': 10, 'g33v6_lower1_16': 10, 'g33v6_lower1_17': 10, 'g33v6_lower1_18': 10, 'g33v6_lower1_19': 10, 'g33v6_lower1_20': 10, 'g33v6_lower1_21': 10, 'g33v6_lower1_22': 10, 'g33v6_lower1_23': 10, 'g33v6_lower1_24': 10, 'g33v6_lower1_25': 10, 'g33v6_lower1_26': 10, 'g33v6_lower1_27': 10, 'g33v6_lower1_28': 10, 'g33v6_lower1_29': 10, 'g33v6_lower1_30': 11, 'g33v6_lower1_31': 11, 'g33v6_lower1_32': 11, 'g33v6_lower1_33': 11, 'g33v6_lower1_34': 11, 'g33v6_lower1_35': 11, 'g33v6_lower1_36': 11, 'g33v6_lower1_37': 11, 'g33v6_lower1_38': 11, 'g33v6_lower1_39': 11, 'g33v6_lower1_40': 11, 'g33v6_lower1_41': 11, 'g33v6_lower1_42': 11, 'g33v6_lower1_43': 11, 'g33v6_lower1_44': 11, 'g33v6_lower1_45': 11, 'g33v6_lower1_46': 11, 'g33v6_lower1_47': 11, 'g33v6_lower1_48': 11, 'g33v6_lower1_49': 11, 'g33v6_lower1_50': 11, 'g33v6_lower1_51': 11, 'g33v6_lower1_52': 11, 'g33v6_lower1_53': 11, 'g33v6_lower1_54': 11, 'g33v6_lower1_55': 11, 'g33v6_lower1_56': 11, 'g33v6_lower1_57': 11, 'g33v6_lower1_58': 11, 'g33v6_lower1_59': 11, 'g33v6_lower1_60': 11, 'g33v6_lower1_61': 11, 'g33v6_lower1_62': 12, 'g33v6_lower1_63': 12, 'g33v6_lower1_64': 12, 'g33v6_lower1_65': 12, 'g33v6_lower1_66': 12, 'g33v6_lower1_67': 12, 'g33v6_lower1_68': 12, 'g33v6_lower1_69': 12, 'g33v6_lower1_70': 12, 'g33v6_lower1_71': 12, 'g33v6_lower1_72': 12, 'g33v6_lower1_73': 12, 'g33v6_lower1_74': 12, 'g33v6_lower1_75': 12, 'g33v6_lower1_76': 12, 'g33v6_lower1_77': 12}[key]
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
