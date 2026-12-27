import RupReplay5
namespace Q7Rup
def ValidList (f : Nat → Bool) : List Nat → Prop
 | [] => True
 | m::ms => Sat f m ∧ ValidList f ms
def testList : Nat → List Nat → Bool
 | _,[] => false
 | a,m::ms =>
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && testList (augment a k) ms
theorem testList_bad {f : Nat → Bool} (a : Nat) (ms : List Nat)
    (h : ValidList f ms) (bad : Bad f a) (ok : testList a ms = true) : False := by
  induction ms generalizing a with
  | nil => simp [testList] at ok
  | cons m ms ih =>
    have hs := h.1
    simp only [testList] at ok
    split at ok
    · rename_i z
      exact conflict hs bad z
    · obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
      have t := unit hs bad (beq_iff_eq.mp eq)
      exact ih _ h.2 (bad_extend bad t) rest
theorem testList_sound {f : Nat → Bool} (a : Nat) (ms : List Nat)
    (h : ValidList f ms) (ok : testList a ms = true) : Sat f a := by
  apply Classical.byContradiction
  intro no
  exact testList_bad a ms h (bad_of_not_sat no) ok
def arrayWord (xs : Array Nat) (i : Nat) := (xs[i]?).getD 0
theorem array_input {f : Nat → Bool} (xs : Array Nat)
    (h : ∀ w ∈ xs.toList, Sat f (val w)) (i : Nat) (hi : i < xs.size) :
    Sat f (val (arrayWord xs i)) := by
  unfold arrayWord
  rw [Array.getElem?_eq_getElem hi,Option.getD_some]
  exact h _ (Array.getElem_mem_toList hi)
end Q7Rup
#print axioms Q7Rup.testList_sound
#print axioms Q7Rup.array_input
