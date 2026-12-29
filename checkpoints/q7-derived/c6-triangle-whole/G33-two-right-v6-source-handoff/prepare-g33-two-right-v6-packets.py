"""New explicit v2 source-only G33 packet recovery from an authorized exact archived source.

Inputs: hash-verified G33-real-ancestor-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g33_v6_p88': 'f422c9c6417d54f21afba48ba33f41506210426244abdf9170051a0834304d96', 'g33_v6_p89': 'b956eb5e6e404d8d72cb97e9a003d22899c6b7938b39fb12a4c4db9f65224b12', 'g33_v6_p90': 'e6feedf757665f0b00b5be314c0cb056e6e1b09386af70a160f79cb7b9902220', 'g33_v6_p91': 'dc5c716cdef37f68416c638964fe9c8fec934bf0120576fb05f800cd95fb96d4', 'g33_v6_p92': '3f76b64f45fbb1d8b63c34d55720a94c01bd25c16601e2c260a4db37c112ef04', 'g33_v6_p93': 'bfc95b42b3e7658b88442d725ae529d36b03c1e06194c19c8b3f4722ca448e3a', 'g33_v6_p94': '93fdfe7924e721ecadae4d7ad8c7b7f57b540c744c6257ed94b034164a23a720', 'g33_v6_p95': '23ed68fe2e3c1f51f9fefbbf93e8b1dda11b1bf2be3db21c3a4586cd9641a148', 'g33_v6_p104': 'f2a26e7adade44c56278eb918d959104f22b887bae3a3bd4df7743181ec217a2', 'g33_v6_p105': '9f330f7ec3585826eeba0017e135a1a70288972b94bd6ffc24e3a41d72615954', 'g33_v6_p106': '09d604e484907b8d72df3e333b54db523542e2d7d5c7d122e110f200014718ce', 'g33_v6_p107': 'b0d0d9764f218c93fc5572d5bbd1d2fbc22395652c24b26fb5c69ddbce5a0e5a', 'g33_v6_p108': '75d3e5fd1b70be4e5161a0ef802364d7d530c510898133e0559158c679a9d1b0', 'g33_v6_p109': '47da9ed00c8a1009a40a42af0be77235e8ac8b7cd62bd25f3edbfae3228d44c6', 'g33_v6_p110': '6d7829fcc2043b256b6d9902e5347bde45a1887b39d115df229b1f841f91a506', 'g33_v6_p111': '582c6142782f4f6a43bc76d8b2c43aee76db9f958365f431dcf1f76bd0d37a81'};assert key in allowed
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
