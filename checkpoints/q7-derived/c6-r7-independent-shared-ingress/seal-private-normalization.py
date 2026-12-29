from pathlib import Path
import json,sys,hashlib
G=sys.argv[1];p=Path.cwd();src=p.parent/('c6-r7-restored-2355'if G=='R7'else'c6-r21-restored-0055')/'verify/monotone-next8-shared-catalogue-recovery';out=p/G
sha=lambda x:hashlib.sha256(x).hexdigest();plan=json.load(open(src/'plan.json'));meta=json.load(open(src/(G+'-compact/meta.json')));leaves=[x for x in plan['nodes']if x['kind']=='packed_transition_leaf'];rows=[]
for n in range(32,256):
 f=out/f'PRIVATE-packet-{n:03d}.json';z=json.load(open(f));x=leaves[n];assert x['target']==z['target']and x['operations']==z['summary']['exact_ops']and x['input_count']==z['input_count']and x['output_count']==z['output_count']and z['summary']['all_actual_block_masks_exact']
 rows.append(dict(packet=n,target=z['target'],archive_range=[x['lo_index'],x['hi_index']],summary=z['summary'],input_ids_sha256=z['input_ids_sha256'],output_ids_sha256=z['output_ids_sha256'],artifact=f.name,sha256=sha(f.read_bytes())))
d=dict(status='PRIVATE exact deterministic archived normalization; no Lean/SAT/runtime',group=G,planSHA=sha((src/'plan.json').read_bytes()),rootSHA=plan['summary']['root_source_sha256'],arraySHAs=meta['sha256'],allFullArchiveOps=plan['summary']['exact_full_ops'],normalizedPackets=len(rows),normalizedExactOps=sum(v['summary']['exact_ops']for v in rows),records=rows)
(out/'PRIVATE-NORMALIZED-PACKETS.json').write_text(json.dumps(d,indent=2)+'\n');print(G,d['normalizedPackets'],d['normalizedExactOps'],sha((out/'PRIVATE-NORMALIZED-PACKETS.json').read_bytes()))
