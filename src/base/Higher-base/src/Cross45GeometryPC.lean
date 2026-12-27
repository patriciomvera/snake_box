import Cross45PairPC
import Cross45Lengths

namespace SnakeCross45Parallel
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings
  SnakeCross45 SnakeForestSearch SnakePairRoute SnakePairPacking SnakePairFirst
  SnakePairLink LeftToSolvePilot

def packedVertex {n : Nat} (p : Fin (n+1) → Bool × Word 6) (i : Fin (n+1)) : Nat :=
  pack (p i).2

def occupiedOn {n : Nat} (p : Fin (n+1) → Bool × Word 6) (s : Bool) : Nat :=
  drawn ((List.finRange (n+1)).filterMap fun j => if (p j).1=s then some (packedVertex p j) else none)

theorem occupiedOn_spec {n v : Nat} (p : Fin (n+1) → Bool × Word 6) (s : Bool) :
    (occupiedOn p s).testBit v = true ↔ ∃ j, (p j).1=s ∧ packedVertex p j=v := by
  rw [occupiedOn,drawn_spec,List.mem_filterMap]
  constructor
  · rintro ⟨j,_,h⟩
    by_cases e : (p j).1=s
    · exact ⟨j,e,by simpa [e] using h⟩
    · simp [e] at h
  · rintro ⟨j,e,h⟩
    exact ⟨j,List.mem_finRange j,by simp [e,h]⟩

private theorem last_words {n e : Nat} (p : Fin (e+1) → Word n) (len off : Nat) :
    (segment p off len).getLastD (getW p off) = getW p (off+len) := by
  induction len generalizing off with
  | zero => simp [segment]
  | succ len ih =>
    rw [segment_cons,List.getLastD_cons,ih]
    congr 1
    omega

def toOtherPath {len : Nat} (p : Fin (len+1) → Word 6)
    (h : Ordered (@wordAdj 6) p) : OtherPath len := by
  let u := (segment p 0 len).map pack
  refine ⟨pack (p 0),u,by simp [u,segment],?_,?_⟩
  · have ind := packed_suffix (ordered_segment h len 0 (by omega))
    simpa [getW,u] using ind
  · apply List.nodup_cons.mpr
    refine ⟨?_,numeric_segment_nodup h len 0 (by omega)⟩
    intro mem
    obtain ⟨j,jpos,eq⟩ := numeric_member p mem
    have eqi := congrArg Fin.val (h.1 (pack_injective eq))
    change 0=j.val at eqi
    omega

theorem toOtherPath_last {len : Nat} (p : Fin (len+1) → Word 6)
    (h : Ordered (@wordAdj 6) p) :
    (toOtherPath p h).suffix.getLastD (toOtherPath p h).root =
      pack (p ⟨len,by omega⟩) := by
  change ((segment p 0 len).map pack).getLastD (pack (p 0)) = _
  have start : p 0 = getW p 0 := by simp [getW]
  calc
    _ = ((segment p 0 len).map pack).getLastD (pack (getW p 0)) :=
      congrArg (fun x => ((segment p 0 len).map pack).getLastD (pack x)) start
    _ = _ := by rw [List.getLastD_map,last_words]; simp [getW, Nat.zero_add]

theorem packed_crossing_is_end {n off len : Nat} (p : Fin (n+1) → Bool × Word 6)
    (ord : Ordered (productAdj (@wordAdj 6)) p) (bd : off+len≤n) (s : Bool)
    (run : RunSide p off len bd (!s)) (i : Fin (len+1))
    (hit : (occupiedOn p s).testBit (packedVertex p (atRun off len bd i)) = true) :
    i.val=0 ∨ i.val=len := by
  obtain ⟨j,hj,eq⟩ := (occupiedOn_spec p s).mp hit
  have different : (p j).1 ≠ (p (atRun off len bd i)).1 := by
    rw [hj,run i]
    cases s <;> decide
  have adj : productAdj (@wordAdj 6) (p j) (p (atRun off len bd i)) :=
    Or.inr ⟨different,pack_injective eq⟩
  have close := (ord.2 _ _).mp adj
  have outside : ∀ k : Fin (len+1), j ≠ atRun off len bd k := by
    intro k e
    rw [e,run k] at hj
    cases s <;> contradiction
  by_cases b : i.val=0
  · exact Or.inl b
  by_cases e : i.val=len
  · exact Or.inr e
  exfalso
  have hi := i.isLt
  change j.val+1=off+i.val ∨ off+i.val+1=j.val at close
  rcases close with prev | next
  · apply outside ⟨i.val-1,by omega⟩
    apply Fin.ext
    change j.val=off+(i.val-1)
    omega
  · apply outside ⟨i.val+1,by omega⟩
    apply Fin.ext
    change j.val=off+(i.val+1)
    omega

theorem passes_for_separated_runs {n off next k r : Nat} (p : Fin (n+1) → Bool × Word 6)
    (ord : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (bk : off+k≤n) (br : next+r≤n) (gap : off+k+1<next)
    (left : RunSide p off k bk (!s)) (right : RunSide p next r br (!s)) :
    passesGuarded (occupiedOn p s)
      (packedVertex p (atRun off k bk 0)) (packedVertex p (atRun off k bk ⟨k,by omega⟩))
      (packedVertex p (atRun next r br 0)) (packedVertex p (atRun next r br ⟨r,by omega⟩))
      k r = true := by
  let l : Fin (k+1) → Word 6 := fun i => (p (atRun off k bk i)).2
  let q : Fin (r+1) → Word 6 := fun j => (p (atRun next r br j)).2
  have ol : Ordered (@wordAdj 6) l := same_run p ord bk (!s) left
  have oq : Ordered (@wordAdj 6) q := same_run p ord br (!s) right
  let a := toOtherPath l ol
  let b := toOtherPath q oq
  have aa : a.root = pack (l 0) := rfl
  have bb : b.root = pack (q 0) := rfl
  have ae : a.suffix.getLastD a.root = pack (l ⟨k,by omega⟩) := toOtherPath_last l ol
  have be : b.suffix.getLastD b.root = pack (q ⟨r,by omega⟩) := toOtherPath_last q oq
  have aux {off len : Nat} (bd : off+len≤n) (run : RunSide p off len bd (!s))
      (i : Fin (len+1)) :
      (occupiedOn p s).testBit (packedVertex p (atRun off len bd i)) = false ∨
      i.val=0 ∨ i.val=len := by
    cases e : (occupiedOn p s).testBit (packedVertex p (atRun off len bd i))
    · exact Or.inl rfl
    · exact Or.inr (packed_crossing_is_end p ord bd s run i e)
  have allowedA : ∀ v ∈ a.suffix, v<64 ∧
      ((occupiedOn p s).testBit v=false ∨ v=a.suffix.getLastD a.root) := by
    intro v hv
    obtain ⟨i,ipos,rfl⟩ := numeric_member l hv
    refine ⟨pack_lt _,?_⟩
    rcases aux bk left i with free | root | tip
    · exact Or.inl free
    · omega
    · right
      rw [ae]
      exact congrArg (fun j => pack (l j)) (Fin.ext tip)
  have allowedB : ∀ v ∈ b.root::b.suffix, v<64 ∧
      ((occupiedOn p s).testBit v=false ∨ v=b.root ∨ v=b.suffix.getLastD b.root) := by
    intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · rw [he,bb]
      exact ⟨pack_lt _,Or.inr (Or.inl rfl)⟩
    · obtain ⟨i,ipos,rfl⟩ := numeric_member q hv
      refine ⟨pack_lt _,?_⟩
      rcases aux br right i with free | root | tip
      · exact Or.inl free
      · omega
      · exact Or.inr (Or.inr (be.symm ▸ congrArg (fun j => pack (q j)) (Fin.ext tip)))
  have member {k : Nat} (q : Fin (k+1) → Word 6) (o : Ordered (@wordAdj 6) q)
      {v : Nat} (hv : v ∈ (toOtherPath q o).root :: (toOtherPath q o).suffix) :
      ∃ i, v=pack (q i) := by
    rcases List.mem_cons.mp hv with e | e
    · exact ⟨0,e⟩
    · obtain ⟨i,_,rfl⟩ := numeric_member q e
      exact ⟨i,rfl⟩
  have apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false := by
    intro u hu v hv
    obtain ⟨i,rfl⟩ := member l ol hu
    obtain ⟨j,rfl⟩ := member q oq hv
    obtain ⟨h,ha⟩ := apart_runs p ord bk br gap (!s) left right i j
    exact ⟨fun e => h (pack_injective e.symm),
      Bool.eq_false_iff.mpr (fun ed => ha ((packAdj _ _).mp ed))⟩
  have good := passesGuarded_sound a b allowedA allowedB (by rw [aa]; exact pack_lt _) apart
  rw [ae,be,aa,bb] at good
  exact good


theorem not_excluded_of_accept {m u v x y b d : Nat}
    (yes : passesGuarded m u v x y b d = true) :
    excludesTotal m u v x y (b+d)=false := by
  apply Bool.eq_false_iff.mpr
  intro no
  unfold excludesTotal at no
  have sub := (List.all_eq_true.mp no) b (List.mem_range.mpr (by omega))
  rw [show b+d-b=d by omega,yes] at sub
  contradiction

-- This is a reduction on the original CaseWitness 4, not a heuristic
-- on an externally generated mask.  Once the opposite three-run side
-- is catalogued it suffices to reject these fixed four-port rows.
theorem case4_row (hw : CaseWitness 4) :
    ∃ (p : Fin 52 → Bool × Word 6) (a b c d e : Nat)
      (len : a+b+c+d+e=47),
      let s := (p 0).1
      let m := occupiedOn p s
      let u := packedVertex p ⟨a+1,by omega⟩
      let v := packedVertex p ⟨a+1+b,by omega⟩
      let x := packedVertex p ⟨a+1+b+1+c+1,by omega⟩
      let y := packedVertex p ⟨a+1+b+1+c+1+d,by omega⟩
      Ordered (productAdj (@wordAdj 6)) p ∧
      (sideSequence p = List.replicate a (s) ++
        List.replicate (b+1) (!s) ++
        List.replicate (c+1) (s) ++
        List.replicate (d+1) (!s) ++
        List.replicate (e+1) (s)) ∧
      2≤b ∧ 2≤d ∧ b+d≤26 ∧ excludesTotal m u v x y (b+d)=false := by
  obtain ⟨axis,w,good,counted⟩ := hw
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  have order : Ordered (productAdj (@wordAdj 6)) p := cut_order axis w good
  obtain ⟨a,b,c,d,e,shape⟩ := shape4 s (sideSequence p) counted
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d+e=47 := by omega
  have bound_a : 0+a≤51 := by omega
  have bound_b : 0+a+1+b≤51 := by omega
  have bound_c : 0+a+1+b+1+c≤51 := by omega
  have bound_d : 0+a+1+b+1+c+1+d≤51 := by omega
  have bound_e : 0+a+1+b+1+c+1+d+1+e≤51 := by omega
  have run_a : RunSide p (0) a bound_a (s) := by
    exact initial_run p bound_a (List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) (by simpa only [List.append_assoc] using shape)
  have run_b : RunSide p (0+a+1) b bound_b (!s) := by
    apply later_run p bound_b (List.replicate a (s)) (List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_c : RunSide p (0+a+1+b+1) c bound_c (s) := by
    apply later_run p bound_c (List.replicate a (s) ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) (s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_d : RunSide p (0+a+1+b+1+c+1) d bound_d (!s) := by
    apply later_run p bound_d (List.replicate a (s) ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) (s)) (List.replicate (e+1) (s)) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_e : RunSide p (0+a+1+b+1+c+1+d+1) e bound_e (s) := by
    apply later_run p bound_e (List.replicate a (s) ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s)) ([]) (s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape

  have cap := pair_cap p order (!s) bound_b bound_d (by omega) run_b run_d
  have min_b := interior_min p order s bound_a bound_b bound_c run_a run_b run_c
  have min_d := interior_min p order s bound_c bound_d bound_e run_c run_d run_e
  have accepted := passes_for_separated_runs p order s bound_b bound_d (by omega) run_b run_d
  have no := not_excluded_of_accept accepted
  refine ⟨p,a,b,c,d,e,len,order,shape,min_b,min_d,cap,?_⟩
  simpa only [atRun,Nat.zero_add,Fin.val_zero,Nat.add_zero] using no

#print axioms passes_for_separated_runs
#print axioms case4_row

end SnakeCross45Parallel


