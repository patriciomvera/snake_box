"""New explicit v2 source-only G33 packet recovery from an authorized exact archived source.

Inputs: hash-verified G33-real-ancestor-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g33_v6_p64': 'f04294f4dac3eb5fffc5980ff8efcdf65c345c7194bc84f3c89e374f8bad397d', 'g33_v6_p65': 'b9eb017b56d43ac83ea4fd72f9aaee053ee5298782138a4c6c5b017c94d7c731', 'g33_v6_p66': 'f059542e322344b87f24de49bc429b2ba8809319f2c30a9fc0de12fa551eb86e', 'g33_v6_p67': '0cd6abaa1006f36c791c9fbb6db779d52e744cb0499dddfa4553144c2db1d123', 'g33_v6_p68': '6c67fd6852dd12d2eb0f32d26acbe4227d13d3705d9ca040d64546b4cc960c07', 'g33_v6_p69': '4f7e7d3e9db9b69fa3e390a753b9fb7fbb59f2c6753d0fa9a5695dfa8a5abd8d', 'g33_v6_p70': '9ffd2fc586a074907bfcdd382ff8017d9a720829a5d6a3f2e7426deefd1c32ef', 'g33_v6_p71': '5e5979a823b507b3bcf87b2389a2555314cda132e5f78511a457265f417053ad', 'g33_v6_p72': '923d478e6cea6a3cd067d1d392a47947324502ded8f2fd8f8d2584223d147122', 'g33_v6_p73': 'becf31ca855e6110f5990463f0cd7e0e153637c171faee128a4b387902b5f184', 'g33_v6_p74': 'fd8a1652eb6fcf5584d34f999dcc89d2eb7d7d47b00a1a7914449d073ca8e64a', 'g33_v6_p75': '23fc8ca05725ac6758a49bdf4257db35d1b6ee3208b5b353c8eb79fd7cbfb7aa', 'g33_v6_p76': 'c185a2486e6bc0699b99a3336d470fdb68364d671b22bd9a249660dadca7eb28', 'g33_v6_p77': '9656e774ee02c8d8b550b31f6c0e85496a0942c4e16a0ca53cc3aec556ac4d09', 'g33_v6_p78': '99d6b35ba752426758ede4c1bab5e9adf825832d95c2019e1959b0017774d733', 'g33_v6_p79': 'c692dd7b95b4696561bc5098aca3676b35d0c0a8a523a19c117537af7fa8df0a'};assert key in allowed
stage=Path('G33-original-archive');a=json.loads((stage/'SOURCE-ONLY-AUDIT.json').read_text());rec=next(x for x in a['files']if x['sha256']==allowed[key]);C={key:rec};sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(Path('G33-real-ancestor-source-PENDING.zip').read_bytes())=='24e9917b49a7f236d65de3c2594bc690f15eead06443b9430b309ed5eb7bc7e4'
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
    if expr=="0":
        assert count==1
        return [0]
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
D={'target':Path(rec['file']).stem,'input_ns':R(P['input_expr']),'input_bank':'c6RootBank' if '.c6RootBank' in P['input_expr'] else 'c6MidBank','output_ns':R(P['output_expr']) if P['output_expr']!='0' else Path(rec['file']).stem.rsplit('.H',1)[0],'source_record':rec,'archive_sha256':sha(Path('G33-real-ancestor-source-PENDING.zip').read_bytes()),'version':'explicit-new-v6-catalog'}
Path(key+'-META.json').write_text(json.dumps(D,indent=2)+'\n');Path(key+'-exact-packet.json').write_text(json.dumps(P,separators=(',',':')));print(P['summary'],P['independent_original_stream_roundtrip'])
