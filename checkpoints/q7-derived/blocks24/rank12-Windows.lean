import Region
namespace RootPartition24
open SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12
  SnakeForestJointBudget SnakeInteriorFast SnakePairPrunedFirst SnakePairUnfoldedRight
  SnakePairParity SnakePairSecond SnakePairTail
abbrev Row := C3Rank12.Node × List Nat
def covers (r : List Nat) (i : Nat) : Nat → State → Nat → Bool
| 0,s,a =>
  if jointBudget l6 24 (s.selected ||| s.free) && extraBudget l6 12 a && enoughFast l6 12 a then
    (List.range 8).all fun j =>
      let z := j*8 + i
      if a.testBit z then
        (SFE.sideMasks l6 12 z (a &&& (l6.all ^^^ oneBit z))).all (fun b => r.contains (s.selected ||| b))
      else true
  else true
| k+1,s,a =>
  if (extraBudget l6 12 a && enoughFast l6 12 a && permit l6 (k+1) s.x s.free) &&
      jointBudget l6 24 (s.selected ||| s.free) then
    (next l6 s).all (fun t => covers r i k t (xS l6 t.x a))
  else true
theorem sound (r : List Nat) (n : Nat) (s : State) (a m : Nat)
    (ck : ∀ i < 8, covers r i n s a = true)
    (hm : m ∈ eM l6 12 24 n s a) : m ∈ r := by
  induction n generalizing s a with
  | zero =>
    rw [eM] at hm
    split at hm
    · rename_i g
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hb
      split at h
      · rename_i good
        have bound : z < 64 := List.mem_range.mp hz
        have one := ck (z%8) (by omega)
        rw [covers,if_pos g] at one
        have ok := List.all_eq_true.mp one (z/8) (List.mem_range.mpr (by omega))
        dsimp only at ok
        rw [show z/8*8 + z%8=z by omega,if_pos good] at ok
        exact List.contains_iff_mem.mp (List.all_eq_true.mp ok b h)
      · simp at h
    · simp at hm
  | succ n ih =>
    rw [eM] at hm
    split at hm
    · rename_i g
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      refine ih t _ (fun i hi => ?_) u
      have one := ck i hi
      rw [covers,if_pos g] at one
      exact List.all_eq_true.mp one t ht
    · simp at hm
def win (e : Row) (i : Nat) := covers e.2 i 3 e.1.1 e.1.2
theorem join (e : Row) (a : win e 0 = true) (b : win e 1 = true)
    (c : win e 2 = true) (d : win e 3 = true) (f : win e 4 = true)
    (g : win e 5 = true) (h : win e 6 = true) (j : win e 7 = true) :
    (eM l6 12 24 3 e.1.1 e.1.2).all e.2.contains = true := by
  refine List.all_eq_true.mpr fun m hm => List.contains_iff_mem.mpr (sound e.2 3 e.1.1 e.1.2 m ?_ hm)
  intro i hi
  change win e i = true
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact f
  · exact g
  · exact h
  · exact j
end RootPartition24
#print axioms RootPartition24.join
