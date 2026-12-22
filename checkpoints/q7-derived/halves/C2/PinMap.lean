import Menu
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
theorem endsIn (z : X) (hz : ordered 13 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (hm : ∀ a, m.testBit (f a) = true ↔ ∃ i, z i = a)
    (bound : ∀ a, m.testBit a → ∃ i, f (z i) = a) :
    ends.map (f ∘ z) ⊆ tips m := by
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  have sub : ends.map (f ∘ z) ⊆ tips m := by
    intro x h
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have hit (j) : m.testBit (f (z j)) := (hm _).mpr ⟨j,rfl⟩
    have ex : ∃ j, ∀ k, seq 13 i k ↔ k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨1,by intro k; unfold seq; omega⟩
      · exact ⟨12,by intro k; unfold seq; omega⟩
      · exact ⟨15,by intro k; unfold seq; omega⟩
      · exact ⟨26,by intro k; unfold seq; omega⟩
    obtain ⟨j,hj⟩ := ex
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩,?_⟩
    have one : (Cert26.adj (f (z i))).filter m.testBit = [f (z j)] := by
      have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
      have mem : f (z j) ∈ (Cert26.adj (f (z i))).filter m.testBit :=
        List.mem_filter.mpr ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr ((hj _).mpr rfl)),hit j⟩
      have sub : (Cert26.adj (f (z i))).filter m.testBit ⊆ [f (z j)] := by
        intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        obtain ⟨k,rfl⟩ := bound x b
        rw [(hj k).mp ((hz.2 _ _).mp ((hf.link _ _).mp a))]
        simp
      have le := ((n ⟨_,hf.bd (z i)⟩).filter m.testBit).length_le_of_subset sub
      revert mem le
      generalize List.filter _ _ = l
      cases l with
      | nil => simp
      | cons a l =>
        intro h b
        have : l = [] := by simpa using b
        subst l; simp at h; rw [h]
    change (deg m (f (z i)) == 1) = true
    rw [deg,one]; rfl
  exact sub


theorem pinMap (flag : Bool) (targets : List (Nat × Nat)) (ok : HasMenu flag targets)
    (small : ∀ p ∈ targets, p.2 < 2^64)
    (z : X) (hz : ordered 13 z) :
    ∃ h m, (h,m) ∈ targets ∧ ∃ f, Iso f ∧
      (∀ a, h.testBit (f a) = true ↔ ∃ i, z i = a) ∧
      (∀ i, m.testBit i = true ↔ i = f (z 13) ∨ i = f (z 14) ∨ (flag ∧ i = f (z 27))) := by
  obtain ⟨h,u,f,e,hit⟩ := classify13 z hz
  have chk : ∀ a ∈ donors, a < 2^64 ∧ (Cert26.bits a).length = 28 := by decide +kernel
  have bound (a) (ha : h.testBit a) : ∃ i, f (z i) = a := by
    let w := f ∘ z
    have nd := (List.nodup_finRange 28).map (e.inj.comp hz.1)
    have sub : (List.finRange 28).map w ⊆ Cert26.bits h := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (e.bd _),(hit _).mpr ⟨i,rfl⟩⟩
    have bd : a < 64 := by
      by_contra! l
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (chk h u).1 (Nat.pow_le_pow_right (by decide) l))
      simp [this] at ha
    by_contra no
    have n : (a :: (List.finRange 28).map w).Nodup :=
      List.nodup_cons.mpr ⟨fun d => no (by simpa [w] using d),nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 28).map w ⊆ Cert26.bits h by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hh
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
      · exact sub hh)
    simp [(chk h u).2] at big
  have tip (i : Fin 28) (hi : i ∈ ends) : f (z i) ∈ tips h :=
    endsIn z hz f e h hit bound (List.mem_map_of_mem hi)
  have inj := e.inj.comp hz.1
  obtain ⟨m,mem,g,hg,pin⟩ := ok h u _ (tip 13 (by decide)) _ (tip 14 (by decide)) _ (tip 27 (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨h,m,mem,g ∘ f,⟨fun _ => hg.bd _,fun {i j} a => e.inj (hg.inj _ _ (e.bd i) (e.bd j) a),
    fun i j => (hg.adj' _ _ (e.bd i) (e.bd j)).trans (e.link i j)⟩,
    fun a => by simp only [Function.comp_apply,hg.bit _ (e.bd a),hit],?_⟩
  intro i
  by_cases hi : i < 64
  · let w : Fin 64 → Fin 64 := fun j => ⟨g j.val,hg.bd _⟩
    have sur : Function.Surjective w := Finite.surjective_of_injective (f := w)
      (fun a b d => Fin.ext (hg.inj _ _ a.isLt b.isLt (congrArg Fin.val d)))
    obtain ⟨j,hj⟩ := sur ⟨i,hi⟩
    have eq (t : Word) : g j.val = g (f t) ↔ j.val = f t :=
      ⟨hg.inj _ _ j.isLt (e.bd _),congrArg g⟩
    rw [← show g j.val = i from congrArg Fin.val hj,pin _ j.isLt]
    simp only [Function.comp_apply,eq]
  have d := Nat.testBit_lt_two_pow (lt_of_lt_of_le (small _ mem) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
  simp only [d,Function.comp_apply,Bool.false_eq_true,false_iff]
  have := hg.bd (f (z 13))
  have := hg.bd (f (z 14))
  have := hg.bd (f (z 27))
  exact fun h => by rcases h with h|h|⟨_,h⟩ <;> omega
#print axioms pinMap
end Q6TwoAxis.Pair26
end
