from pathlib import Path
import contextlib,io
here=Path(__file__).resolve().parent
output=io.StringIO()
with contextlib.redirect_stdout(output):
 exec((here/'reconcile.py').read_text())
assert output.getvalue().encode()==(here/'closure.json').read_bytes()
parent='4242231'
older={g.removeprefix(prefix):(jid,encoded) for jid,g,encoded in json.loads((here/'51948786863-verdicts.json').read_bytes())}
urgent={g.removeprefix(prefix):(jid,encoded) for jid,pairs,_ in json.loads((here/'emergency.json').read_bytes()) for g,encoded in pairs}
raw={};rows={}
def visit(k):
 assert k not in rows
 v=nodes[k];cs=children(k);record=ev.get(k)
 row=rows[k]=dict(target=v['target'],children=cs,source_sha256=v['sha256'],ancestry=[files[p] for p in v['inputs']],ordered_chain_sha256=sha(bytes.fromhex(chain[k[:-1]]+v['sha256'])),evidence=record)
 if record:
  if record=='registered':
   b=read(ix[prefix+k+'.verdict.json'])
  elif record[0] in ('emergency','job'):
   j,enc=(urgent if record[0]=='emergency' else older)[k]
   assert j==record[2]
   b=gzip.decompress(base64.b64decode(enc,validate=True))
  else:
   assert record[0]=='warm'
   if record[2] not in raw:raw[record[2]]=json.loads((here/(str(record[2])+'.json')).read_bytes())
   d=raw[record[2]][prefix+k]
   b=gzip.decompress(base64.b64decode(''.join(d['f']['verdict.json'][2]),validate=True))
   assert sha(b)==record[3]
  assert valid(k,b),k
  obj=json.loads(b)
  m=re.search(re.escape("'"+obj['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',obj['log'])
  row.update(verdict_sha256=sha(b),guard='ok',axioms=re.split(r',\s*',m[1].strip()))
 checks=[visit(c) for c in cs]
 row['closed']=bool(record) and all(checks)
 return row['closed']
closed=visit(parent)
assert len(rows)==165 and closed==summary[parent]['closed']
print(json.dumps(dict(root=parent,source_pin=src,checker=pin,closed=closed,accepted=sum(bool(v['evidence']) for v in rows.values()),open_keys=frontier(parent),rows=rows),sort_keys=True,separators=(',',':')))

