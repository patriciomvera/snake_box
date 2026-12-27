"""Check the exact text of the declarations consumed on the local slice."""
import sys
from pathlib import Path as P
from hashlib import sha256
base=P(__file__).resolve().parent
root=P(sys.argv[1])
fc=(root/'FC-fresh/FormalConjectures/Wikipedia/SnakeInTheBox.lean').read_bytes()
r1=(root/'current/reductions/SnakeInBox.snake_small_dimensions.R1.lean').read_bytes()
r2=(root/'current/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.lean').read_bytes()
assert sha256(fc).hexdigest()=='3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83'
assert sha256(r1).hexdigest()=='2562a471370c120a333cac3126d5f5868d58b5ddd97e4d27b84507ae33292b1c'
assert sha256(r2).hexdigest()=='c758ec39cd02deca765582e03f860f1318f0d7a14890e037131b1e343fb4fc13'
src=(base/'PublicSlice.lean').read_bytes()
start=src.index(b'universe u')
fragment=src[start:src.index(b'end SnakeInBox')].rstrip()
assert fragment in fc
pfx=b'namespace OMA.R_SnakeInBox_snake_small_dimensions_R1'
frag=src[src.index(pfx):src.index(b'end OMA.R_SnakeInBox_snake_small_dimensions_R1')].rstrip()
assert frag in r1
last=src[src.rindex(b'def H1 : Prop :='):].split(b'end OMA.',1)[0].rstrip()
assert last in r2
print('Exact definitions and R1.H2 and R2.H1 match pinned sources.')
