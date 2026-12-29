"""New explicit v2 source-only G9 packet recovery from an authorized exact archived source.

Inputs: hash-verified G9-OMA-retarget-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g9_046': '364926aad925665fadadd7e4e63be2a72c0b545bd935ea6c195796d86de88601', 'g9_047': '4d3a968471bf17cdc10f8558a252a50fb575998c49a75828635ae0f358794de5', 'g9_048': '793aea22c494dbe4545ad0b248444548bb34c645a376bd3cb7350b02a9419769', 'g9_049': '74821108d40a071aeb5c3ad6126c2a7e0eae01ed2d229b40d2b87b0a441275ea', 'g9_050': 'a7babd9773e12782013c0fe8640e313be8327b129e744b842206e63e0d05fd18', 'g9_051': '905a12a4c422bc844bdc4ef3a0e63605408df2c8354c32c2e41c8acd17fe25cc', 'g9_052': 'f4ec3b59b69e299d3a0b8ab9d418aceee2f3d4ba7f627aaa0f2008e88672ecd2', 'g9_053': '3e7f81457749fa1ca6c8d169b2fb733bd7231cc96044e0b5b4e93aa6b89a52d9'};assert key in allowed
stage=Path('archive');a=json.loads((stage/'SOURCE-ONLY-AUDIT.json').read_text());rec=next(x for x in a['files']if x['sha256']==allowed[key]);C={key:rec};sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(Path('G9-OMA-retarget-source-PENDING.zip').read_bytes())=='828df6123405c77eba9c42eb584cfe4dabc844f26110a33fd9ff5458c5dfa3f4'
helper=Path('recovered-G33-build-descendants.py').read_text();assert sha(helper.encode())=='09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c'
part=helper[helper.index('def decode_bank'):helper.index("L=packet(")].replace("else:assert [hex(m)for m in ins[:-1]]==D['old_midpoint']","else:pass");exec(part);P=packet(key,False)
# Independent full original-stream replay with explicit literal sets and unique opposite pivot.
s=(stage/rec['file']).read_text();ins=decode_expr(P['input_expr'],P['input_count']);outs=decode_expr(P['output_expr'],P['output_count']);seed=P['seed_ids'];state={i:{k for k in range(ins[j].bit_length())if ins[j]>>k&1} for i,j in enumerate(seed)};tok=[]
for d,w in re.findall(r'ReplayFast.packedGroup (\d+) (0x[0-9a-f]+)',s):
 x=int(w,16);tok += [(x>>(17*j))&131071 for j in range(16*2**int(d))]
tok=[x for x in tok if x];ops=0
for x in tok:
 k,t=x>>2,x%4
 if t==1:acc=set(state[k])
 elif t==2:
  v=state[k];p=[a for a in acc if (a^1) in v];assert len(p)==1;p=p[0];acc=(acc-{p})|(v-{p^1});ops+=1
 else:state[k]=set(acc)
assert ops==rec['exact_ops']==P['summary']['exact_ops']
for j,r in enumerate(P['outrefs']):
 m=ins[r//2]if r%2==0 else sum(1<<k for k in state[r//2]);assert m==outs[j]
newtok=[]
for row in P['blocks']:
 for d,w in re.findall(r'ReplayFast.packedGroup (\d+) (0x[0-9a-f]+)',row['program']):
  x=int(w,16);newtok += [(x>>(17*j))&131071 for j in range(16*2**int(d))]
assert [x for x in newtok if x]==tok
P['independent_original_stream_roundtrip']=dict(ops=ops,token_count=len(tok),token_sha256=sha(json.dumps(tok,separators=(',',':')).encode()),output_sha256=sha(json.dumps(list(map(hex,outs))).encode()),all_outputs_equal=True,all_tokens_same_order=True)
R=lambda e:re.search(r'Classical.choose OMA.R_(\S+).c6MidBank',e)[1].replace('SnakeInBox_snake_small_dimensions_','SnakeInBox.snake_small_dimensions.').replace('_R','.R').replace('_H','.H')
D={'target':Path(rec['file']).stem,'input_ns':R(P['input_expr']),'output_ns':R(P['output_expr']),'source_record':rec,'archive_sha256':sha(Path('G9-OMA-retarget-source-PENDING.zip').read_bytes()),'version':'explicit-new-v4-generic'}
Path(key+'-META.json').write_text(json.dumps(D,indent=2)+'\n');Path(key+'-exact-packet.json').write_text(json.dumps(P,separators=(',',':')));print(P['summary'],P['independent_original_stream_roundtrip'])
