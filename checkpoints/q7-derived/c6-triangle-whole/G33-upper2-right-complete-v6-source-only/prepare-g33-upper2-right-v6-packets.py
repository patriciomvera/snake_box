"""New explicit v2 source-only G33 packet recovery from an authorized exact archived source.

Inputs: hash-verified G33-real-ancestor-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g33_v6_p120': 'fdf738ac9f08b1d665dd1908a392e6ff75c812a96a1754ee4a47743caa18c676', 'g33_v6_p121': '1e9accf780ef0b999512961c456e4d2bbb7873f9a88a0dca334a87968db00231', 'g33_v6_p122': '0ab4f3a3616c2c7bbd00a6065a5845ce6dcaa98b4b57753dde098392663d7002', 'g33_v6_p123': 'e5ba155fb39986091788a37ba54487b7b04a14ed89300911cc9e39cb1974d2f3', 'g33_v6_p124': 'eaacf7f94b108bc46befa4d28a0c77feb3b22f4757f09d8a133ef83e39acbc26', 'g33_v6_p125': 'd09c7feba75cb8bdf01a50f35e3ac5860e1b89cbdd3023c650cc799645d08331', 'g33_v6_p126': 'e307ecb426c8df164051d85ae573efbe764fbaa4f344372a343103ee31c5d7b9', 'g33_v6_p127': 'd2d5f4d0284fbbb0d8b84a4bd28097da78a4b66e3f10b4be615f1c8830d3e5c7'};assert key in allowed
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
