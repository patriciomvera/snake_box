import Split
namespace Higher
open SnakeForestOrbit
def pairRoots : List (List Nat) :=
  (choices40.map fun x => [0,40,48,x]) ++
  ([7,21,31,60,61].map fun x => [0,12,48,x])

theorem distinctRows : pairRoots.length=13 ∧ pairRoots.Nodup := by decide +kernel

theorem crossTransfer (k : Nat) (h : Banned k [0,40,48,9]) :
    Banned k [0,12,48,20] := by
  let q : Fin 6 → Fin 6 := fun i => ([3,0,1,2,5,4] : List (Fin 6))[i.val]'(by simp)
  apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Surjective; decide +kernel)) _ h
  simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem merged {k donor} (hk : k=5 ∨ k=6) (done : Banned k donor)
    (r : Left k pairRoots donor) : Left k [[0,40,48],[0,12,48]] donor := by
  have ex := useDonor done r
  have a (x) (hx : x ∈ choices40) : Banned k [0,40,48,x] :=
    ex _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)))
  have b (x) (hx : x ∈ choices12) : Banned k [0,12,48,x] := by
    by_cases e : x=20
    · subst x
      exact crossTransfer k (a 9 (by decide))
    apply ex
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨x,by simp [choices12] at hx; simp; grind,rfl⟩
  have u := stepMore k 40 hk (.inl rfl) (route40 k a)
  have v := stepMore k 12 hk (.inr rfl) (route12 k b)
  rintro d _ ⟨s,hs,sub⟩ _ p g e dbl
  simp at hs
  rcases hs with rfl|rfl
  · exact u p g e (fun x hx => dbl x (sub hx))
  · exact v p g e (fun x hx => dbl x (sub hx))
theorem pending5 (done : Banned 5 [0,12,31,47,48])
    (r : Left 5 pairRoots [0,12,31,47,48]) : open5 := merged (.inl rfl) done r
theorem pending6 (done : Banned 6 [0,31,11,40,12,48])
    (r : Left 6 pairRoots [0,31,11,40,12,48]) : open6 := merged (.inr rfl) done r
#print axioms pending5
#print axioms pending6
#print axioms distinctRows
