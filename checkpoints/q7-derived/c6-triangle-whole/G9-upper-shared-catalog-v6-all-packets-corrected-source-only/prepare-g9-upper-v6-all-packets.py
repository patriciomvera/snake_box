"""New explicit v2 source-only G9 packet recovery from an authorized exact archived source.

Inputs: hash-verified G9-OMA-retarget-source-PENDING.zip extracted to archive/,
and immutable G33 build-descendants.py recovered to recovered-G33-build-descendants.py.
Outputs are PRIVATE intermediate packet/meta; do not publish those data.
"""
from pathlib import Path
import re,json,hashlib,sys
key=sys.argv[1];allowed={'g9_v6_p96':'ce9003dc4d74e1a053c553047ea51f6cae04954798a12d99d7fce83f5e9d758c', 'g9_v6_p97':'4ee45c84c912bdb4a2e8c5a8845eb5c036b2ae8e27b977c26b0ba57e375f0128', 'g9_v6_p98':'8626313e7bae88afc019be4c9e87d4f271fc737ca620ae6ab67699c8d9b50db3', 'g9_v6_p99':'5de2e7bca22a7ab407906a1369dd0969ebc451695b738629b3e8c49c86de0aec', 'g9_v6_p100':'271718a8ffdca328ac3c0e5ddccca80b63e4ce94d131a65f52c5498795cdd356', 'g9_v6_p101':'724440f3400556937c349ccbd9684db85b788f12b9c34ebf4eede5a63fd5701a', 'g9_v6_p102':'5d67f9f4264aaee9378031dc70675c5d75aa9ed905c942452c988a4858408191', 'g9_v6_p103':'201ea41a2d02513fbc160a5d0f73b618bd3f0e84c8e27a3247854d911f0b43ab', 'g9_v6_p104':'1806726497db7fe6218de2931e11b2376b564d94fb0289e2abdfb7ec1fa9b36e', 'g9_v6_p105':'fd65acc1ab8016b9b6e2c65ec5a418ecd1fc65b4166fc7e7371f2a58696186aa', 'g9_v6_p106':'3d41c8984a4273038c922051f62cdcc7123ed3b93461b7e7b09926c39f982047', 'g9_v6_p107':'90c333a7ff397a5a9dd85b5a1b5b81e23959c5101082d2d57cf0b725cb4ad5c3', 'g9_v6_p108':'24d949d28aece527ffcb4ad7fbfcb6c748409375e51a81e1cfcd4e05b353284a', 'g9_v6_p109':'1c6c939cd1ec33280935639463e6fca416c460a8fc03ca0d349f267882fdb408', 'g9_v6_p110':'f484e29db4a470e9a31dd95b058181730046d88495273bae74dbb6d4153dbb29', 'g9_v6_p111':'bd9d2d357747804dde19f3233daa7ab767de328284d0fc9676c89ac694cc452a', 'g9_v6_p112':'2350bdaa2a18a29ee42c8a0e67d57bf37a65727592edbaea95e88dafec17020d', 'g9_v6_p113':'fe647014d7fc74410326086013f7760bd6737293c50c8c90428f31d4787a401a', 'g9_v6_p114':'f1584e0b9b96ade2dcaa93180719ccd96629c97c53ebd5549923262dcac7f0e2', 'g9_v6_p115':'eec28148068bbc07ab72eabf3b60d68165d7dbb3f88838bf697dc4655cc710f9', 'g9_v6_p116':'6ac4b4bcca1dc235eb27bebeb462e9b59853c1746c48b6bd69df5aa8c08f16a8', 'g9_v6_p117':'d40f7e8467c00585956779dfd73780ac3b5bb32d83f7ccf71fffb477583ce249', 'g9_v6_p118':'a4e83e4937b989c4475ad9c89b9e0a9987c202fe0a3eea19f6d43203241d091a', 'g9_v6_p119':'a297c2dfabd97eafe1e41d4be60ae4cdb5681628ec21790e521f16e5f98aac7f', 'g9_v6_p120':'c9b848e0bcbce891bdd845269d34c95fb71f96bdeaf43e6c6f87fea6b42254e2', 'g9_v6_p121':'4ae9b06b4bb2911b86a48301b5394e71be4cdd4512c7558b6bf40463490e7e93', 'g9_v6_p122':'64022660e93181ebeca3dd93dea643f6382b9fdb56b59a5ea91d1895eedcebd2', 'g9_v6_p123':'fd4461bba7041d1a65f1bba48182fd27b331035134d63852a44b7ce684c4f004', 'g9_v6_p124':'6498a45c2e47df6a98e0c044f9a01bd2a0d3960e3621fe639c549d7a0ccc53c9', 'g9_v6_p125':'a27a5ff4dabfcca8102ff5b0b084e152beeaacd3fb669db862d31d562d9c67ed', 'g9_v6_p126':'d5d5bf88b0da3e7bc5cfb192f9793574e8b64369107c735c4f75b5b57a665fcb', 'g9_v6_p127':'df8ba2e00c9a40d1b1e18ef0bc5861ee72591a0e292fbfacc0469fcc69cda660'};assert key in allowed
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
D={'target':Path(rec['file']).stem,'input_ns':R(P['input_expr']),'input_bank':'c6RootBank' if '.c6RootBank' in P['input_expr'] else 'c6MidBank','output_ns':R(P['output_expr']) if P['output_expr']!='0' else Path(rec['file']).stem.rsplit('.H',1)[0],'source_record':rec,'archive_sha256':sha(Path('G9-OMA-retarget-source-PENDING.zip').read_bytes()),'version':'explicit-new-v6-catalog'}
Path(key+'-META.json').write_text(json.dumps(D,indent=2)+'\n');Path(key+'-exact-packet.json').write_text(json.dumps(P,separators=(',',':')));print(P['summary'],P['independent_original_stream_roundtrip'])
