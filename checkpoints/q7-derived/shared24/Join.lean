import Sheet2
import Bits
open DepthNine FastNine
namespace Proof9
def valid (e : Entry) := e.1.1.x < 64 && (e.1.2 &&& freeAfter e.1.1.x e.1.1.free == e.1.2)
def pass (e : Entry) := cert e.2 15 e.1.1.x e.1.1.free e.1.1.selected
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem validAll : rows.all valid = true := by decide +kernel
theorem assemble (p : rows.all pass = true) : rows.all (sheet 0) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have good := List.all_eq_true.mp validAll e he
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  have fit : Fits e.1.1.x e.1.1.free e.1.2 := by
    intro z hz b
    have eq := congrArg (fun m : Nat => m.testBit z) good.2
    simpa [Nat.testBit_and,b] using eq
  apply List.all_eq_true.mpr
  intro m hm
  have q := sound e.2 15 e.1.1 e.1.2 m good.1 fit (List.all_eq_true.mp p e he) hm
  simpa using q
end Proof9
#print axioms Proof9.validAll
#print axioms Proof9.assemble
