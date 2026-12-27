import Common13
import Work1
import Work9
import Work129
import Work2147483649
import Work22
import Work8201
import Work268435465
import Work105
import Work278
import Work32790
import Work16777238
import Work134217750
import Work24585
import Work2105353
import Work268443657
import Work2415919113
import Physical
namespace Q6TwoAxis.Pair26
open Area
def labels26 : List (Nat × Nat) :=
  ids1.map (fun h => (1,h)) ++ (
  ids9.map (fun h => (9,h)) ++ (
  ids129.map (fun h => (129,h)) ++ (
  ids2147483649.map (fun h => (2147483649,h)) ++ (
  ids22.map (fun h => (22,h)) ++ (
  ids8201.map (fun h => (8201,h)) ++ (
  ids268435465.map (fun h => (268435465,h)) ++ (
  ids105.map (fun h => (105,h)) ++ (
  ids278.map (fun h => (278,h)) ++ (
  ids32790.map (fun h => (32790,h)) ++ (
  ids16777238.map (fun h => (16777238,h)) ++ (
  ids134217750.map (fun h => (134217750,h)) ++ (
  ids24585.map (fun h => (24585,h)) ++ (
  ids2105353.map (fun h => (2105353,h)) ++ (
  ids268443657.map (fun h => (268443657,h)) ++ (
  ids2415919113.map (fun h => (2415919113,h)) ++ [])))))))))))))))
set_option maxHeartbeats 6000000 in
theorem dispatch (k : ℤ) (hk : k=1 ∨ k=2 ∨ k=3 ∨ k=4) (D : Nat) (hd : D ∈ charts k) :
    ∃ ids ts refs, certified D k ids ts refs ∧ ∀ h ∈ ids, (D,h) ∈ labels26 := by
  rcases hk with rfl|rfl|rfl|rfl
  · change D ∈ ([1] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · refine ⟨_,_,_,work1,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([9, 129, 2147483649] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · refine ⟨_,_,_,work9,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work129,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2147483649,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([22, 8201, 268435465] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · refine ⟨_,_,_,work22,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work8201,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work268435465,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
  · change D ∈ ([278, 105, 32790, 16777238, 134217750, 24585, 2105353, 268443657, 2415919113] : List Nat) at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨_,_,_,work278,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work105,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work32790,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work16777238,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work134217750,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work24585,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2105353,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work268443657,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
    · refine ⟨_,_,_,work2415919113,fun h hh => ?_⟩
      unfold labels26
      apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_map.mpr ⟨_,hh,rfl⟩
theorem cover (u : Nat) (x : X) (hu : u = 27) (hx : ordered u x)
    (lo : 1 ≤ count u x) (hi : count u x ≤ 4)  :
    ∃ D H, (D,H) ∈ labels26 ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i) := by
  obtain ⟨D,hd,E,hE,db,sh,col,top⟩ := atlasMid u x hu hx lo hi
  obtain ⟨ids,ts,refs,cert,sub⟩ := dispatch _ (by omega) D hd
  obtain ⟨l,h,inl⟩ := menuMem _ _ _ ⟨lo,hi⟩ sh col top
  obtain ⟨H,hl,F,adj,fix,hit⟩ := resolve _ _ _ _ _ cert l h
  refine ⟨D,H,sub H hl,F.trans E,fun i j => ?_,fun i => ?_⟩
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
end Q6TwoAxis.Pair26
