import Fifth
namespace Higher.Fifth
theorem combine4033 (a1 : Done [0, 40, 48, 33] [34]) (a2 : Done [0, 40, 48, 33] [7, 11]) (a3 : Done [0, 40, 48, 33] [25, 38]) (a4 : Done [0, 40, 48, 33] [31]) : Done [0, 40, 48, 33] [7, 11, 25, 31, 34, 38] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a2 7 (by decide)
  · exact a2 11 (by decide)
  · exact a3 25 (by decide)
  · exact a4 31 (by decide)
  · exact a1 34 (by decide)
  · exact a3 38 (by decide)
#print axioms combine4033
theorem combine4025 (a1 : Done [0, 40, 48, 25] [11, 26, 31]) (a2 : Done [0, 40, 48, 25] [7, 14, 35, 38]) : Done [0, 40, 48, 25] [7, 11, 14, 26, 31, 35, 38] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a2 7 (by decide)
  · exact a1 11 (by decide)
  · exact a2 14 (by decide)
  · exact a1 26 (by decide)
  · exact a1 31 (by decide)
  · exact a2 35 (by decide)
  · exact a2 38 (by decide)
#print axioms combine4025
theorem combine4035 (a1 : Done [0, 40, 48, 35] [24]) (a2 : Done [0, 40, 48, 35] [7, 11, 37]) (a3 : Done [0, 40, 48, 35] [13, 31]) : Done [0, 40, 48, 35] [7, 11, 13, 24, 31, 37] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a2 7 (by decide)
  · exact a2 11 (by decide)
  · exact a3 13 (by decide)
  · exact a1 24 (by decide)
  · exact a3 31 (by decide)
  · exact a2 37 (by decide)
#print axioms combine4035
theorem combine4011 (a1 : Done [0, 40, 48, 11] [7, 13, 19, 31]) (a2 : Done [0, 40, 48, 11] [21, 55]) : Done [0, 40, 48, 11] [7, 13, 19, 21, 31, 55] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1 7 (by decide)
  · exact a1 13 (by decide)
  · exact a1 19 (by decide)
  · exact a2 21 (by decide)
  · exact a1 31 (by decide)
  · exact a2 55 (by decide)
#print axioms combine4011
