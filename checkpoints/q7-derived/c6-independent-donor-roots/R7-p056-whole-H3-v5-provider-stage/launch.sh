#!/usr/bin/env bash
set -euo pipefail
umask 077
export Q7_JOB_START_EPOCH="$(date +%s)"
ref="${1:?exact immutable wrapper ref}";key="${2:?sole exact key}";mode="${3:?plan or run}"
[[ "$ref" =~ ^[0-9a-f]{40}$ && "$key" == r7_p056_H3_whole_v5 ]]
[[ "$mode" == plan || "$mode" == run ]]
unset HF_TOKEN GH_TOKEN GITHUB_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
d=$(mktemp -d /tmp/q7-p056-whole-wrapper.XXXXXXXX)
root="https://raw.githubusercontent.com/patriciomvera/snake_box/$ref/checkpoints/q7-derived/c6-independent-donor-roots/R7-p056-whole-H3-v5-provider-stage"
curl -q --proto '=https' --retry 3 --retry-all-errors --max-time 75 -fsSL "$root/WRAPPER-PINS.json" -o "$d/WRAPPER-PINS.json"
printf '%s  %s\n' '877dd42c6e8797cfb582c9a7654694ba73e98e2f0cd6d94509611c49cdc26334' "$d/WRAPPER-PINS.json" | sha256sum -c -
python3 -I - "$d" "$root" <<'PYBOOT'
from pathlib import Path,PurePosixPath
import sys,json,subprocess,hashlib,concurrent.futures
d=Path(sys.argv[1]);base=sys.argv[2];j=json.loads((d/'WRAPPER-PINS.json').read_bytes())
assert j['key']=='r7_p056_H3_whole_v5' and j['hardSeconds']==2700
def fetch(item):
 p,h=item;rel=PurePosixPath(p);assert not rel.is_absolute() and '..' not in rel.parts
 out=d/p;out.parent.mkdir(parents=True,exist_ok=True);subprocess.run(['curl','-q','--proto','=https','--retry','3','--retry-all-errors','--max-time','75','-fsSL',base+'/'+p,'-o',str(out)],check=True);assert hashlib.sha256(out.read_bytes()).hexdigest()==h
with concurrent.futures.ThreadPoolExecutor(5) as e:list(e.map(fetch,j['files'].items()))
print('Q7_WHOLE_WRAPPER_PINS_PASS',len(j['files']),flush=True)
PYBOOT
python3 -I "$d/provider.py" "$mode" "$key" --actual-prior
