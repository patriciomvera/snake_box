import Four033556
import Four123457
import Four125566
def supportedRows : List (List Nat) := [[0, 14, 50, 60], [0, 14, 54, 56], [0, 30, 38, 56], [0, 37, 54, 56], [0, 41, 50, 60], [0, 53, 38, 56], [0, 7, 54, 56], [0, 13, 50, 60], [0, 38, 56, 63], [0, 54, 7, 56]]
theorem tenRows (B : Nat → Prop) (u : List Nat) (hu : u ∈ supportedRows) :
    Batch.Excluded u B := by
  simp only [supportedRows, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact New033556.exact_row0_14_50_60 B
  · exact New033556.exact_row0_14_54_56 B
  · exact New033556.exact_row0_30_38_56 B
  · exact New123457.exact_row0_37_54_56 B
  · exact New123457.exact_row0_41_50_60 B
  · exact New123457.exact_row0_53_38_56 B
  · exact New125566.exact_row0_7_54_56 B
  · exact New125566.exact_row0_13_50_60 B
  · exact New125566.exact_row0_38_56_63 B
  · exact New125566.exact_row0_54_7_56 B
#print axioms tenRows
