import Roll348
namespace C24Bank
theorem total24_blocked : SnakeCross3Completion.LowerTotalBlocked 24 := by
  apply of_pending0
  have hempty : pending0 = [] := List.eq_nil_of_length_eq_zero lengths348.2
  rw [hempty]
  simp
#print axioms total24_blocked
end C24Bank
