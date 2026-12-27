import Region
section
open SFE SPL SPP SFS SnakeForestCert C3Rank12 SnakePairTail SnakePairSecond LeftToSolvePilot
namespace FastNine
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

def freeAfter (x f : Nat) := f &&& (l6.all ^^^ l6.adj[x]!)
def cert (rows : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0,x,f,s => visit (fun z => rows.contains (s ||| oneBit z)) 64 (freeAfter x f)
| k+1,x,f,s =>
  let g := freeAfter x f
  visit (fun y => cert rows k y g (s ||| oneBit y)) 6 (f &&& l6.adj[x]!)

end FastNine
end
section
namespace Dispatch3
open SnakeCross3PortColor SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12 C3Affine
abbrev Row := C3Rank12.Node × List Nat
def e147 : Row := ((⟨22,17289124854368568320,273723531,5⟩,17271110455858824192),[191692654446424203,191700351027818635,191763006010732683,191770702592127115,4803097197897101451,4803104894478495883,4875152592911773835,5270068582273036427,5307779632082497675,5451893720512509067,9412812891487514763,9412820588068909195,9412883243051823243,9412890939633217675,9486074433477324939,9918416699035792523,9918416699069345931,12188230911230522507,12188230911264075915,14024568986601304203,14024576683182698635,14097760177026805899,14422579276359709835,14422579276393263243,14494073920444216459,14494073920477769867])
open FastNine
def pass (e : Row) := cert e.2 15 e.1.1.x e.1.1.free e.1.1.selected
def restBits (x : Nat) := if x == 0 then 0 else x ^^^ oneBit x.log2
def slotBits (e : Row) : Nat → Nat
| 0 => e.1.1.free &&& l6.adj[e.1.1.x]!
| i+1 => restBits (slotBits e i)
def down (e : Row) (y : Nat) := cert e.2 14 y (freeAfter e.1.1.x e.1.1.free) (e.1.1.selected ||| oneBit y)
def item (e : Row) (i : Nat) := slotBits e i == 0 || down e (slotBits e i).log2
theorem unroll {e : Row} {i k : Nat} (h : item e i = true)
    (t : visit (down e) k (slotBits e (i+1)) = true) :
    visit (down e) (k+1) (slotBits e i) = true := by
  rw [visit]
  by_cases z : (slotBits e i == 0) = true
  · rw [z]; rfl
  · rw [slotBits,restBits,if_neg z] at t
    simpa only [item,t,Bool.and_true] using h
theorem packet (e : Row)
    (a : item e 0 = true) (b : item e 1 = true) (c : item e 2 = true)
    (d : item e 3 = true) (j : item e 4 = true) (f : item e 5 = true)
    (g : (slotBits e 6 == 0) = true) : pass e = true := by
  have h : visit (down e) 0 (slotBits e 6) = true := g
  exact unroll a (unroll b (unroll c (unroll d (unroll j (unroll f h)))))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_0 : item e147 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_1 : item e147 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_2 : item e147 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_3 : item e147 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_4 : item e147 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_5 : item e147 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt52 : pass (e147) = true := packet e147 z147_0 z147_1 z147_2 z147_3 z147_4 z147_5 (by decide +kernel)
#print axioms packet
#print axioms coverAt52
end Dispatch3
end
