import QBase

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 26) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) = 1 := by
    have h : i.val ≠ u := by omega
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    simp only [e,Fintype.sum_ite_eq]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  decide
theorem positive (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 26) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 26, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 26 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 14) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 26 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 27 := ⟨i.val, by omega⟩
  let z := fun i => q x (pos i)
  have same (i j) : x (pos i) 0 = x (pos j) 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  apply cap z
  · intro i j e
    have t := hx.1 (show x (pos i) = x (pos j) from
      funext fun k => Fin.cases (same i j) (fun a => congrFun e a) k)
    exact Fin.ext (show (pos i).val = (pos j).val from congrArg Fin.val t)
  · intro i j
    have e := adj u x hx (pos i) (pos j)
    have f : seq u (pos i) (pos j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      dsimp only [seq,pos]; omega
    rw [← f,e]
    simp [same i j,z]

end Q6TwoAxis.Pair26
end
