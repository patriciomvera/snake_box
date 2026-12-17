import CensusHigher
namespace Higher
open SnakeCut SnakeAllCrossings SnakeCrossingCaps SnakeOneCrossing
set_option maxHeartbeats 4000000

theorem parity (w : Snake) (i : Fin 7) :
    count i w % 2 = 1 ↔ w 0 i ≠ w 51 i := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes (w ⟨a,by omega⟩ i) (List.ofFn fun j : Fin n => w ⟨a+j.val+1,by omega⟩ i) % 2 = 1 ↔
      w ⟨a,by omega⟩ i ≠ w 51 i := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => w ⟨a+j.succ.val+1,by omega⟩ i) =
          (List.ofFn fun j : Fin n => w ⟨a+1+j.val+1,by omega⟩ i) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => w x i) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  simpa [count,sideSequence,splitWord,swapWord,swapZero] using aux 51 0 rfl

def odd (n : Nat) := n%2 == 1
theorem noChord {w : Snake} (g : Ordered (@wordAdj 7) w) :
    (profile w).countP odd ≠ 1 := by
  unfold profile
  rw [List.Perm.countP_eq odd (List.mergeSort_perm _ _)]
  intro h
  rw [List.countP_eq_length_filter] at h
  have eq : (List.ofFn fun i : Fin 7 => count i w) = (List.finRange 7).map (fun i => count i w) := by
    simp [List.finRange,List.map_ofFn]
  rw [eq,List.filter_map,List.length_map] at h
  obtain ⟨i,e⟩ := List.length_eq_one_iff.mp h
  have iff (j : Fin 7) : w 0 j ≠ w 51 j ↔ j = i := by
    rw [← parity]
    have t : j ∈ (List.finRange 7).filter (odd ∘ fun z => count z w) ↔ j ∈ List.finRange 7 ∧ odd (count j w) = true := List.mem_filter
    rw [e] at t
    simpa [odd] using t.symm
  have chord : wordAdj (w 0) (w 51) := by
    refine ⟨i,(iff i).mpr rfl,?_⟩
    intro j ne
    exact Classical.byContradiction (fun hj => ne ((iff j).mp hj))
  have := (g.2 0 51).mp chord
  exact (by decide : ¬ ((0 : Fin 52).val+1=(51 : Fin 52).val ∨ (51 : Fin 52).val+1=(0 : Fin 52).val)) this

def residual (k : Nat) := (profiles k).filter fun l => l.contains k && l.countP odd != 1
theorem survivors {w : Snake} {k} (g : Ordered (@wordAdj 7) w) (m : Minimum k w)
    (a : Fin 7) (e : count a w = k) : profile w ∈ residual k := by
  refine List.mem_filter.mpr ⟨covered g m,?_⟩
  have mem : k ∈ profile w := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_ofFn.mpr ⟨a,e⟩)
  simp [mem,noChord g]
#eval [5,6,7].map fun k => (residual k).length
#print axioms survivors
