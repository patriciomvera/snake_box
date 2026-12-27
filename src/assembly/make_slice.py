import hashlib,pathlib
P=pathlib.Path
pins=dict(l.split() for l in P("UPSTREAM.lock").read_text().splitlines())
def read(name,key):
 b=P(name).read_bytes()
 assert hashlib.sha256(b).hexdigest()==pins[key]
 return b.decode()
s=read("SnakeInTheBox.lean","formal_conjectures_target_sha256")
t=read("SnakeInBox.snake_small_dimensions.R1.lean","reduction_sha256")
end=':= LongestSnakeInGraph <| Hypercube n'
ns='OMA.R_SnakeInBox_snake_small_dimensions_R1'
P('PinnedSlice.lean').write_text("""import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic.Tauto

-- Definition-only slice for local checking. See UPSTREAM.lock for the exact sources.
"""+s[s.index('universe u'):s.index(end)+len(end)]+'\nend SnakeInBox\n\n'+t[t.index('namespace '+ns):t.index('def H3')]+'end '+ns+'\n')
