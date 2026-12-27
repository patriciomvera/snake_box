import ColorBridge
open SPP SPL SFS
namespace Joint24
abbrev Entry := Nat × Nat
def roomAt (p : Entry) :=
  let unused := l6.all ^^^ p.1
  room l6 25 (after l6 0 (xS l6 p.2 unused) ||| after l6 p.2 (xS l6 0 unused))
def alive := catalogueRows.filter roomAt
def gone := catalogueRows.filter fun p => !roomAt p
theorem cut {p : Entry} (h : roomAt p = false) : verify p.1 p.2 = true := by
  unfold verify
  rw [both]
  unfold roomAt at h
  simp only [h,Bool.not_false,Bool.true_or]
theorem rejects (p : Entry) (h : p ∈ gone) : verify p.1 p.2 = true :=
  cut (by simpa using (List.mem_filter.mp h).2)
theorem lift (hs : ∀ p ∈ alive, verify p.1 p.2 = true) (p : Entry) (h : p ∈ catalogueRows) :
    verify p.1 p.2 = true := by
  cases e : roomAt p with
  | false => exact cut e
  | true => exact hs p (List.mem_filter.mpr ⟨h,e⟩)
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem sizes : catalogueRows.length = 1228 ∧ alive.length = 768 ∧ gone.length = 460 := by decide +kernel
end Joint24
#print axioms Joint24.sizes
#print axioms Joint24.rejects
#print axioms Joint24.lift
