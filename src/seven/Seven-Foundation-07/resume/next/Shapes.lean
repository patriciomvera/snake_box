import Smaller
namespace Higher
open SnakeCut SnakeOneCrossing SnakePairPacking SnakeJointNormal SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem rawThree : raw 5 = [[0, 40, 48], [0, 12, 48], [0, 60, 48], [0, 48, 60], [0, 46, 48], [0, 34, 60], [0, 58, 60], [0, 15, 48], [0, 63, 48], [0, 3, 60], [0, 51, 60], [0, 63, 60], [0, 48, 63], [0, 60, 63]] := by decide +kernel
theorem triplesOnly {p : Path} (g : Good p) {k : Nat} (eq : crossings p = k) (hi : k ≤ 7)
    (a : k = 7 → Banned 7 [6,40,48]) (b : k = 7 → Banned 7 [0,3,63])
    (s : List Nat) (sz : s.length = 3) (nd : s.Nodup)
    (dbl : ∀ x ∈ s, Double p x) (color : Bool) (mono : ∀ x ∈ s, odd6 x = color) :
    ∃ f, Isometry f ∧ s.map (act f) ∈ K5.kept := by
  obtain ⟨f,iso,mem⟩ := normalize s (.inl sz) dbl
  obtain ⟨dn,c,m⟩ := routed s nd dbl iso color mono
  have valid : s.map (act f) ∈ raw 5 := by
    refine List.mem_filter.mpr ⟨?_,?_⟩
    · rw [sz] at mem
      exact mem
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true]
    exact ⟨dn,by cases c; exact .inr (fun y hy => by simp [m y hy]); exact .inl m⟩
  have left : ¬ Banned k (s.map (act f)) := by
    intro ex
    exact transfer iso (fun _ hl => hl) ex p g eq dbl
  have aa : Banned k [6,40,48] := by
    by_cases e : k=7
    · exact e.symm ▸ a e
    apply overfull (t:=[6,40,48]) (by decide) false (by decide)
    rw [show cube.countP (near [6,40,48]) = 16 by decide +kernel]
    simp [cap]; omega
  have bb : Banned k [0,3,63] := by
    by_cases e : k=7
    · exact e.symm ▸ b e
    apply overfull (t:=[0,3,63]) (by decide) false (by decide)
    rw [show cube.countP (near [0,3,63]) = 16 by decide +kernel]
    simp [cap]; omega
  refine ⟨f,iso,?_⟩
  rw [rawThree] at valid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; unfold K5.kept; decide
  · rw [h]; unfold K5.kept; decide
  · rw [h]; unfold K5.kept; decide
  · rw [h]; unfold K5.kept; decide
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ aa
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ aa
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ aa
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 3 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 3 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    apply overfull (t:=[0,51,60]) (by decide) false (by decide)
    rw [show cube.countP (near [0,51,60]) = 18 by decide +kernel];simp [cap];omega
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 63 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exfalso; apply left; rw [h]
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 63 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bb
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
#print axioms triplesOnly
theorem in6 (a : Banned 7 [6, 40, 48]) : Banned 7 [0, 6, 40, 48] := by
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
theorem in58 (a : Banned 7 [6, 40, 48]) : Banned 7 [0, 58, 12, 48] := by
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
theorem in51 (b : Banned 7 [0, 3, 63]) : Banned 7 [0, 51, 12, 48] := by
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 51 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
theorem donor7 (b : Banned 7 [0, 3, 63]) : Banned 7 [0, 12, 21, 31, 47, 48, 51] := by
    let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 51 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
theorem sevenFromTriples (a : Banned 7 [6,40,48]) (b : Banned 7 [0,3,63])
    (rest : Left 7 fifths [0,12,21,31,47,48,51]) : ¬ SnakeAllCrossings.CaseWitness 7 :=
  reduce7 (donor7 b) (pending7 (in6 a) (in58 a) (in51 b) (smaller (in6 a) (donor7 b) rest))
#print axioms sevenFromTriples
