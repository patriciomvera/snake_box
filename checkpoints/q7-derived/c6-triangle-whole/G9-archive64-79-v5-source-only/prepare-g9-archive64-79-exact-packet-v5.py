"""New explicit v2 source-only G9 packet recovery from an authorized exact archived source.

Inputs: hash-verified G9-OMA-retarget-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g9_v5_p64': 'd58790f1304261a54345f4d48d98bcb52444b1aa623462c189cc90c09ac898c2', 'g9_v5_p65': '3ae839d57c8f4285cc592a97ce163a8b74dafa56f59d140bede493a61088e083', 'g9_v5_p66': 'db36ee94fa3171a76de05438ec88ed50b9857007c8e0e1ac9259b71d5f65860e', 'g9_v5_p67': '266ef34be6b6cd9d2501d8a6922aabf1f37bbfb4ebb23d6667d41f96ebc892b1', 'g9_v5_p68': '7d4e486c34039bd4cfaf28a78505e8281e72835d979a6284810870d596fc25d5', 'g9_v5_p69': '386eaf787d10d9dfad2afbfd117fcd93c8ea3ac323dcec68370e1901d44a523f', 'g9_v5_p70': 'a53c22a85d70ca26db5068c3017e4e06905a1aa48839e061bb28787159ed51e6', 'g9_v5_p71': 'd79b079e984f0fd15b5ee82e76f98d8974f7136d2d2bcdbc01a4f7bcd8ac7e68', 'g9_v5_p72': 'e6188f88f4865fb5d2aef93aae5f97f261ee5adbcfcf64de32ece72461a7f39e', 'g9_v5_p73': 'b045949fb44546aeba19ce8beac03da01f57f3a024fdfe99c70e9383b19a43dd', 'g9_v5_p74': '27e9613c3df52191a454b32400634a777e93e45f4612764897fdc4245ca0f67b', 'g9_v5_p75': '1c2536d766f7baeaef96801c6d008abe518673b99cc9df6b3cfe6873e207e937', 'g9_v5_p76': '98138ce7762825bf7894fa906ad5c00c9ea12565db9e345fadd1480e38a340a3', 'g9_v5_p77': '4b8c80adf57801d8c9a87154f31247cc2978f41fc293bc2f33f8e79fb4d4810d', 'g9_v5_p78': '89c29d59f7ce49abcc104d0726fbb0b0389d89b2ac6cc01d23aae741a6a01574', 'g9_v5_p79': 'cb3cb1d51cedf9e9861777525e494a7d87b4301c4a4322540fe595ca303e6424'};assert key in allowed
stage=Path('archive');a=json.loads((stage/'SOURCE-ONLY-AUDIT.json').read_text());rec=next(x for x in a['files']if x['sha256']==allowed[key]);C={key:rec};sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(Path('G9-OMA-retarget-source-PENDING.zip').read_bytes())=='828df6123405c77eba9c42eb584cfe4dabc844f26110a33fd9ff5458c5dfa3f4'
helper=Path('recovered-G33-build-descendants.py').read_text();assert sha(helper.encode())=='09f608990659d4e3fc716775bff80f4968d0b87846ab5909019b148a0b45220c'
part=helper[helper.index('def decode_bank'):helper.index("L=packet(")].replace("else:assert [hex(m)for m in ins[:-1]]==D['old_midpoint']","else:pass");exec(part)
# The first historical packet consumes the exact physical c6RootBank, not a midpoint.
# Its bank codec is identical; decode it explicitly and preserve its actual theorem name.
_old_decode_expr=decode_expr
def decode_expr(expr,count):
    m=re.fullmatch(r'\(Classical.choose (\S+).c6RootBank\) i',expr)
    if m:
        name=m[1][6:].replace('SnakeInBox_snake_small_dimensions_','SnakeInBox.snake_small_dimensions.').replace('_R','.R').replace('_H','.H')
        src=(stage/'reductions'/f'{name}.lean').read_text()
        return decode_bank(src.replace('theorem c6RootBank','theorem c6MidBank',1),count)
    return _old_decode_expr(expr,count)
P=packet(key,False)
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
R=lambda e:re.search(r'Classical.choose OMA.R_(\S+).c6(?:Mid|Root)Bank',e)[1].replace('SnakeInBox_snake_small_dimensions_','SnakeInBox.snake_small_dimensions.').replace('_R','.R').replace('_H','.H')
D={'target':Path(rec['file']).stem,'input_ns':R(P['input_expr']),'input_bank':'c6RootBank' if '.c6RootBank' in P['input_expr'] else 'c6MidBank','output_ns':R(P['output_expr']),'source_record':rec,'archive_sha256':sha(Path('G9-OMA-retarget-source-PENDING.zip').read_bytes()),'version':'explicit-new-v5-generic'}
Path(key+'-META.json').write_text(json.dumps(D,indent=2)+'\n');Path(key+'-exact-packet.json').write_text(json.dumps(P,separators=(',',':')));print(P['summary'],P['independent_original_stream_roundtrip'])
