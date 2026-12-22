import Masks26
namespace Component26
def source : Nat := 10638799968620798411
def donor : Nat := 14494073920542782603

-- The three swaps and XOR 1 from Q7Extend.out2, in packed coordinates.
def send (x : Nat) : Nat :=
  ((x &&& 48) ||| ((x &&& 7) <<< 1) ||| ((x &&& 8) >>> 3)) ^^^ 1
def back (x : Nat) : Nat :=
  let y := x ^^^ 1
  (y &&& 48) ||| ((y &&& 14) >>> 1) ||| ((y &&& 1) <<< 3)

set_option maxHeartbeats 12000000 in
theorem mapping :
    (∀ i : Fin 64, send i.val < 64 ∧ back (send i.val) = i.val ∧
      source.testBit i.val = donor.testBit (send i.val)) ∧
    (∀ i j : Fin 64, step (send i.val) (send j.val) = step i.val j.val) ∧
    send 20 = 25 ∧ send 8 = 0 ∧ send 13 = 10 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem others (m : Nat) (hm : m ∈ restored) (hs : m ≠ source) (hd : m ≠ donor) :
    ∀ z, z < 64 → m.testBit z → ∃ y ∈ sites m, step z y := by
  have test : restored.all (fun a => a == source || a == donor ||
      (sites a).all fun z => (List.range 6).any fun i => a.testBit (z ^^^ (1 <<< i))) := by decide +kernel
  have r := List.all_eq_true.mp test _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,hs,hd,false_or] at r
  intro z hz b
  have mem : z ∈ sites m := List.mem_filter.mpr ⟨List.mem_range.mpr hz,b⟩
  obtain ⟨i,hi,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp r z mem)
  have small : ∀ a : Fin 64, ∀ j : Fin 6, (a.val ^^^ (1 <<< j.val)) < 64 := by decide +kernel
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (small ⟨z,hz⟩ ⟨i,List.mem_range.mp hi⟩),e⟩,
    List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr rfl⟩⟩

theorem route (m : Nat) (hm : m ∈ restored) (p : Fin 27 → Nat)
    (inj : ∀ i j, p i = p j → i=j)
    (mem : ∀ i, p i ∈ sites m)
    (adj : ∀ i j, i.val+1=j.val → step (p i) (p j)) :
    ∃ f : Nat → Nat, (∀ i : Fin 64, f i.val < 64 ∧ m.testBit i.val = donor.testBit (f i.val)) ∧
      (∀ i j : Fin 64, f i.val = f j.val → i = j) ∧
      ∀ i j : Fin 64, step (f i.val) (f j.val) = step i.val j.val := by
  by_cases hd : m = donor
  · subst m
    exact ⟨id,fun i => ⟨i.isLt,rfl⟩,fun _ _ e => Fin.ext e,fun _ _ => rfl⟩
  by_cases hs : m = source
  · subst m
    refine ⟨send,fun i => ⟨(mapping.1 i).1,(mapping.1 i).2.2⟩,?_,mapping.2.1⟩
    intro i j e
    exact Fin.ext ((mapping.1 i).2.1.symm.trans ((congrArg back e).trans (mapping.1 j).2.1))
  have h := small m hm (others m hm hs hd) 26 p inj mem adj
  omega
#print axioms route
end Component26
