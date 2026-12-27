from pathlib import Path
p=Path('trim.py')
s=p.read_text().replace('{x} {masks[x]}','{x}').replace('{z} {masks[z]}','{z}')
# Only final clauses of LRAT lines can occur as later hints.
# All intermediate masks are reconstructed by the Lean metaprogram.
s=s.replace('masks.append(u)','masks.append(0)').replace(' out[i]=idx',' masks[idx]=u\n out[i]=idx')
s=s.replace('bytes of raw visible resolution masks','bytes of visible LRAT results').replace('bytes of saved masks','bytes of reused LRAT results')
s=s.replace('1800000','300000')
assert 'masks[idx]=u' in s
p.write_text(s)
