import Route2
import Bit0
import Bit1
import Bit2
import Bit3
import Bit100
import Bit347
open DepthNine Proof9
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
theorem nodeProofs : (rows.take 4).all pass = true ∧
    ((rows.drop 100).take 1).all pass = true ∧
    (rows.drop 347).all pass = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨node, Bool.and_eq_true_iff.mpr ⟨checked1,
      Bool.and_eq_true_iff.mpr ⟨checked2,Bool.and_eq_true_iff.mpr ⟨checked3,rfl⟩⟩⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨checked100,rfl⟩
  · exact Bool.and_eq_true_iff.mpr ⟨checked347,rfl⟩

theorem restRoute (a : ((rows.drop 4).take 96).all pass = true)
    (b : ((rows.drop 101).take 246).all pass = true) {m : Nat}
    (h : m ∈ C3Rows.masks 24 0) : m ∈ Routing.available := by
  apply Routing.linked h
  apply Proof9.assemble
  have cut (n : Nat) (xs : List Entry) (u : (xs.take n).all pass = true)
      (v : (xs.drop n).all pass = true) : xs.all pass = true := by
    rw [← List.take_append_drop n xs,List.all_append,u,v]; rfl
  exact cut 4 rows nodeProofs.1 (cut 96 _ a (cut 1 (rows.drop 100) nodeProofs.2.1
    (cut 246 _ b nodeProofs.2.2)))
#print axioms nodeProofs
#print axioms restRoute
