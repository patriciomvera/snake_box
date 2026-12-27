import Odd1
import Odd22
import Odd8201
import Odd268435465
namespace Q6TwoAxis.Pair26.Solo
open Area
def oddRows : List (Nat × Nat) :=
  (ids1.map (fun h => (1,h))) ++ ((ids22.map (fun h => (22,h))) ++
  ((ids8201.map (fun h => (8201,h))) ++ (ids268435465.map (fun h => (268435465,h)))))
theorem useOdd (d : Nat) (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (hd : d ∈ charts k)
    (l : List N) (hl : l ∈ extra d k) :
    ∃ ids ts refs, certified d k ids ts refs ∧ ∀ h ∈ ids, (d,h) ∈ oddRows := by
  rcases hk with rfl|rfl|rfl|rfl
  · change d ∈ [1] at hd
    simp at hd
    subst d
    exact ⟨_,_,_,work1,fun h hh => List.mem_append_left _ (List.mem_map.mpr ⟨_,hh,rfl⟩)⟩
  · simp [extra] at hl
  · change d ∈ [22,8201,268435465] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact ⟨_,_,_,work22,fun h hh => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hh,rfl⟩))⟩
    · exact ⟨_,_,_,work8201,fun h hh => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hh,rfl⟩)))⟩
    · exact ⟨_,_,_,work268435465,fun h hh => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hh,rfl⟩)))⟩
  · simp [extra] at hl

theorem cover (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)  :
    ∃ D H, (D,H) ∈ labels26 ++ oddRows ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨D,hd,E,hE,db,sh,col,top⟩ := atlasMid u x hu hx lo hi
  obtain ⟨l,h,inl⟩ := menuMem _ _ _ ⟨lo,hi⟩ sh col top
  have r : ∃ H, (D,H) ∈ labels26 ++ oddRows ∧ ∃ F : N ≃ N, (∀ i j, near i j = near (F i) (F j)) ∧
      (∀ i, D.testBit i.val = D.testBit (F i).val) ∧
      (∀ i : N, H.testBit i.val = true ↔ F i ∈ l) := by
    rcases List.mem_append.mp h with a|b
    · obtain ⟨ids,ts,refs,cert,sub⟩ := dispatch _ (by omega) D hd
      obtain ⟨H,hl,z⟩ := Pair26.resolve _ _ _ _ _ cert l a
      exact ⟨H,List.mem_append_left _ (sub H hl),z⟩
    · obtain ⟨ids,ts,refs,cert,sub⟩ := useOdd D _ (by omega) hd l b
      obtain ⟨H,hl,z⟩ := resolve _ _ _ _ _ cert l b
      exact ⟨H,List.mem_append_right _ (sub H hl),z⟩
  obtain ⟨H,hl,F,adj,fix,hit⟩ := r
  refine ⟨D,H,hl,F.trans E,fun i j => ?_,fun i => ?_⟩
  · change near i j = true ↔ edge (E (F i)) (E (F j))
    rw [adj i j,hE]
  · change occupancy D H i = mass x (E (F i))
    have t := columnTypes u x hx (E (F i))
    have ind := (hit i).trans (inl (F i))
    unfold hole at ind
    rw [occupancy,fix i]
    split
    next a => have := (db _).mp a; omega
    next a =>
      have := mt (db _).mpr a
      split
      next b => have := ind.mp b; omega
      next b => have := mt ind.mpr b; omega
#print axioms cover
end Q6TwoAxis.Pair26.Solo
