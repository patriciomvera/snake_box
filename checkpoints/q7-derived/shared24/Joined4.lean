import Parts4
import Fine
open DepthNine
theorem firstRank12 : sheet 12 (rows.head (by decide)) = true := by
  exact fine00
theorem rank12Route (rest : rows.tail.all (sheet 12) = true)
    {m : Nat} (h : m ∈ C3Rows.masks 24 12) : m ∈ Routing.available := by
  apply Routing.linked h
  exact Bool.and_eq_true_iff.mpr ⟨firstRank12, rest⟩
#print axioms firstRank12
#print axioms rank12Route
