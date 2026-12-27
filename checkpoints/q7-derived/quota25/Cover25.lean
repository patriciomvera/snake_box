import PHoles
namespace Q6TwoAxis.Mid25
theorem cover25 (z : X)
    (inj : Function.Injective z)
    (induced : ∀ i j, edge6 (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (cap : ∀ w : Fin 15 → W, Function.Injective w →
      (∀ i j, edge (w i) (w j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ p : Fin 6 ≃ Fin 6, let x : X := fun i j => z i (p j);
      ordered 26 x ∧ 1 ≤ count 26 x ∧ count 26 x ≤ 4 ∧
      (∀ a, count 26 x ≤ flips 26 x a) ∧
      ∃ D ∈ charts (count 26 x), ∃ E : N ≃ W,
        (∀ i j, near i j = true ↔ edge (E i) (E j)) ∧
        (∀ i : N, D.testBit i.val = true ↔ doubl x (E i) = 1) ∧
        ∃ l ∈ menu D (count 26 x), ∀ i, i ∈ l ↔ hole x (E i) = 1 := by
  have hz : ordered 26 z := by
    refine ⟨inj,fun i j => ?_⟩
    rw [induced,seq]
    omega
  obtain ⟨p,hx,lo,hi,mins⟩ := rotateMin 26 z rfl hz cap
  let x : X := fun i j => z i (p j)
  obtain ⟨D,hd,E,iso,ports,shape,balance,top⟩ := atlasMid 26 x rfl hx lo hi
  exact ⟨p,hx,lo,hi,mins,D,hd,E,iso,ports,menuMem D _ _ ⟨lo,hi⟩ shape balance top⟩
#print axioms cover25
end Q6TwoAxis.Mid25
