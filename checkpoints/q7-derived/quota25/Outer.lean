import Both
noncomputable section
open scoped Classical
namespace Cert26.L.Pair25
open Cert26 Cert26.L

def along (b : Nat) (i j : Fin 26) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 26) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 26) := i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 26) : Decidable (mark b i) := by unfold mark; infer_instance
def deg26 (b : Nat) (i : Fin 26) :=
  ((List.finRange 26).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 35000000 in
theorem ranges : ∀ b : Fin 26, b.val ≤ 24 → ∀ i : Fin 26,
    let y := if mark b.val i then 1 else 2
    deg26 b.val i ≤ y ∧ y ≤ deg26 b.val i + (if i = 0 then 1 else 0) + (if i = 25 then 1 else 0) := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

structure Tight (m : Nat) (v : Nat → Bool) (b z : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 26
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + (if i = b then 1 else 0) + (if i = z then 1 else 0)

theorem good (t : Fin 26 → Nat) (b m : Nat) (bb : b ≤ 24)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Tight m (track t) (t 0) (t 25) := by
  have nd : ((List.finRange 26).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : track t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 26) :
      ((Cert26.adj (t i)).filter (track t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (track t)).length + (if t i = t 0 then 1 else 0) + (if t i = t 25 then 1 else 0) := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 26).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (track t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,track,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins]
    have w := ranges ⟨b,by omega⟩ bb i
    simpa [l,deg26,inj.eq_iff] using w
  refine ⟨inside,?_,?_,?_⟩
  · rw [lengths ((List.nodup_range).filter _) nd (by
      intro z
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,List.mem_range]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨inside z (decide_eq_true h),decide_eq_true h⟩⟩)]
    simp
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).1
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).2

end Cert26.L.Pair25
end
