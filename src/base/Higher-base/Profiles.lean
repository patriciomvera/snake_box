import AllCrossings
namespace Higher
open SnakeCut SnakeAllCrossings SnakeCrossingCaps SnakeOneCrossing
abbrev Snake := Fin 52 → Word 7
def Minimum (k : Nat) (w : Snake) := ∀ i, k ≤ count i w
def Below (k : Nat) := ∀ j, j < k → ¬ CaseWitness j
theorem minimum {w : Snake} {k : Nat} (g : Ordered (@wordAdj 7) w) (h : Below k) :
    Minimum k w := by
  intro i
  exact Nat.le_of_not_gt fun e => h _ e ⟨i,w,g,rfl⟩

def profile (w : Snake) := (List.ofFn fun i : Fin 7 => count i w).mergeSort (fun a b => decide (a ≥ b))
theorem total {w : Snake} (g : Ordered (@wordAdj 7) w) : (profile w).sum = 51 := by
  obtain ⟨fs,walk⟩ := actual_walk w g 51 0 (by decide)
  have e : (List.ofFn fun i : Fin 7 => count i w) = (List.range 7).map (fun i => fs.count i) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    simpa [count, sideSequence, splitWord, swapWord, swapZero, List.map_ofFn] using walk.crosses ⟨i,by simpa using hi⟩
  unfold profile
  rw [List.Perm.sum_nat (List.mergeSort_perm _ _),e,tally_total _ _ List.nodup_range
    (fun i hi => List.mem_range.mpr (walk.length_and_range.2 i hi)),walk.length_and_range.1,List.length_ofFn]

def Valid (k : Nat) (l : List Nat) := l.length = 7 ∧ l.sum = 51 ∧
  l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, k ≤ a
theorem valid {w : Snake} {k : Nat} (g : Ordered (@wordAdj 7) w) (m : Minimum k w) :
    Valid k (profile w) := by
  refine ⟨by simp [profile], total g, ?_, ?_⟩
  · simpa [profile] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≥ b))
      (by simp; intros; omega) (by simp; intros; omega) (List.ofFn fun i : Fin 7 => count i w)
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)
    exact m i
theorem seven {l : List Nat} (h : Valid 7 l) :
    l = [9,7,7,7,7,7,7] ∨ l = [8,8,7,7,7,7,7] := by
  obtain ⟨len,s,ord,b⟩ := h
  match l with
  | [a,b',c,d,e,f,g] =>
    simp [List.pairwise_cons] at ord b s ⊢
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_ => simp at len
#print axioms valid
#print axioms seven
