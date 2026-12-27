import Ledger
namespace Higher
open Q7.Orbit001247
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def allowed (a b x : Nat) : Bool :=
  !(x==0 || x==a || x==b || adjacent 0 x || adjacent a x || adjacent b x) &&
  (odd6 x || (decide (cube.countP (near [0,a,x]) ≤ 15) &&
    decide (cube.countP (near [0,b,x]) ≤ 15) &&
    decide (cube.countP (near [a,b,x]) ≤ 15) &&
    decide (cube.countP (near [0,a,b,x]) ≤ 17)))
def extras (a : Nat) := cube.filter (allowed a 48)
theorem nextCut {k : Nat} (hk : k=5 ∨ k=6) {d : List Nat} (h : Compatible k d)
    {a} (ha : a=40 ∨ a=12) (sub : [0,a,48] ⊆ d) (x) (hx : x ∈ d) (out : x ∉ [0,a,48]) :
    x ∈ extras a := by
  have z := sub (show 0 ∈ [0,a,48] by simp)
  have u := sub (show a ∈ [0,a,48] by simp)
  have v := sub (show 48 ∈ [0,a,48] by simp)
  have sep := h.2.2.2.1
  have ea : odd6 a = false := by rcases ha with rfl|rfl <;> decide
  have eq : cap k = 9 := by rcases hk with rfl|rfl <;> rfl
  have cut := h.2.2.2.2
  rw [eq] at cut
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (h.2.2.1 x hx),?_⟩
  simp at out
  simp only [allowed,sep 0 z x hx,sep a u x hx,sep 48 v x hx,Bool.or_false,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨by simp [out],?_⟩
  cases e : odd6 x
  · right
    have e0 : odd6 0 = false := by decide
    have e48 : odd6 48 = false := by decide
    exact ⟨⟨⟨cut [0,a,x] (by simp [z,u,hx]) false (by simp [e0,ea,e]),
       cut [0,48,x] (by simp [z,v,hx]) false (by simp [e0,e48,e])⟩,
       cut [a,48,x] (by simp [u,v,hx]) false (by simp [ea,e48,e])⟩,
       cut [0,a,48,x] (by simp [z,u,v,hx]) false (by simp [e0,ea,e48,e])⟩
  · exact .inl rfl
theorem sizes : (extras 40).length = 32 ∧ (extras 12).length = 23 := by decide +kernel
#print axioms nextCut
#print axioms sizes
