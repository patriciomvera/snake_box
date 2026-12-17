import Done409
namespace Higher
theorem twelveClosed : Banned 5 [0,12,48] := by
  apply cover5_12
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact root127
  · exact crossTransfer _ root409
  · exact root1221
  · exact root1231
  · exact banFive61
#print axioms twelveClosed
