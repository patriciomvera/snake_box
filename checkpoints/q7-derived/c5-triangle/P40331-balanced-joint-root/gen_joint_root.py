import pathlib, json, importlib.util, hashlib,re
D=pathlib.Path(__file__).parent
spec=importlib.util.spec_from_file_location('enc',D/'variable-width-balanced-bank.py');enc=importlib.util.module_from_spec(spec);spec.loader.exec_module(enc)
spec=importlib.util.spec_from_file_location('ext',D/'extract-collective-packet.py');ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext)
n,roots=ext.read_cnf(D/'subset.cnf');assert len(roots)==5054
p=json.loads((D/'midpoint100-private.json').read_text());ids=[x['id'] for x in p['cut'] if x['root']];assert len(ids)==41;assert all(roots[x['id']]==int(x['mask'],16) for x in p['cut'] if x['root'])
codes=[enc.sparse_code(x) for x in roots];expr,np=enc.encode(codes);assert np==79
pairs='['+',\n  '.join(f'({i}, 0x{codes[i]:x})' for i in ids)+']'
look=f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem p40331RootLookup : ∃ b : Nat → Nat,
  b = {expr} ∧
  (∀ i : Fin {len(ids)}, let pair := ({pairs} : List (Nat × Nat))[i.val]?.getD (0,0)
    b pair.1 = pair.2) := by
  refine ⟨_,rfl,?_⟩
  decide

'''
s=(D/'MidPacket-tree-source.lean').read_text();start=s.index('def H1 : Prop :=');end=s.index('\ndef H2 : Prop :=',start);h1=s[start:end];q=h1.rfind('  ∀ j < 5169,');assert q>0
h1=h1[:q]+h1[q:].replace('5169','5054').replace('p40331MidPacket','p40331RootLookup')
dec=h1[h1.index('  let dec :='):h1.index('\n  ∀ f : Nat → Bool,')]
def bank(name,n):return f'(∀ j < {n}, ∃ k, (dec ((Classical.choose {name}) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0))'
r=bank('p40331RootLookup',5054);m=bank('p40331MidPacket',5169);a=bank('p40331MidPacket',5269)
new=f'''\n{h1}

def H2 : Prop :=
  ∀ f : Nat → Bool,
{dec}
  {r} → {m}

def H3 : Prop :=
  ∀ f : Nat → Bool,
{dec}
  {r} → {a} → False

'''
main=s[s.index('theorem main :'):];main=main.replace('H1 → H2 →','H1 → H2 → H3 →').replace('intro h1 h2\n','intro h1 h2 h3\n').replace('  have all := (Classical.choose_spec p40331MidPacket).2 f h\n  exact h2 z zi za z0 z1 zp zo f link all','  have old := h2 f h\n  have all := (Classical.choose_spec p40331MidPacket).2 f old\n  exact h3 f h all');assert 'exact h3 f h all' in main
# Same R2 key as existing source-only alternative, new version only, not official accepted lineage.
out=s[:start]+look+new+main
assert all(k not in out for k in ['sorry','admit','native_decide'])
file=D/'P40331-Joint-Root-Midpoint.lean';file.write_text(out);print(json.dumps(dict(source=str(file),bytes=len(out.encode()),sha=hashlib.sha256(out.encode()).hexdigest(),rootCount=len(roots),rootPages=np,rootLookupCount=len(ids),H=[len(h1.split(":=",1)[1].strip()),len(new.split('def H2 : Prop :=')[1].split('def H3')[0].strip()),len(new.split('def H3 : Prop :=')[1].strip())])))
