"""Measure reversible dependency streams, excluding clause payloads."""
import collections,base64,hashlib,itertools,json
ABC=b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
def emit(i,b):
 while i>=b:
  yield i%b+b;i//=b
 yield i
def take(it,b):
 v=0;mul=1
 while True:
  x=next(it);v+=mul*(x%b)
  if x<b:return v
  mul*=b
def test(pairs,b,k):
 # Negative integers represent fixed root slots. The dictionary stores absolute IDs.
 hot=[a for a,_ in collections.Counter(itertools.chain.from_iterable(pairs)).most_common(k)]
 index={x:j for j,x in enumerate(hot)}
 buf=bytearray()
 for x in hot:buf.extend(emit(x+32768,b))
 for i,p in enumerate(pairs):
  for x in p:
   assert -32768<=x<i
   buf.extend(emit(index.get(x,i-x-1+k),b))
 if b==128:
  wire=base64.b64encode(buf)
  dec=iter(base64.b64decode(wire,validate=True))
 else:
  wire=bytes(buf).translate(bytes.maketrans(bytes(range(64)),ABC))
  dec=iter(wire.translate(bytes.maketrans(ABC,bytes(range(64)))))
 table=[take(dec,b)-32768 for _ in range(k)]
 for i,p in enumerate(pairs):
  for x in p:
   v=take(dec,b)
   assert x==(table[v] if v<k else i-1-(v-k))
 assert next(dec,None) is None
 return dict(source_payload_bytes=len(wire),raw_bytes=len(buf),sha256=hashlib.sha256(wire).hexdigest())
if __name__=='__main__':
 from costs import groups
 for n in ['V','U']:
  p=groups(n)[0]
  r={f'radix{b}_dictionary{k}':test(p,b,k) for b,k in [(128,0),(128,127),(32,0),(32,31)]}
  open(n+'-bytes.json','w').write(json.dumps(r,indent=2)+'\n')
