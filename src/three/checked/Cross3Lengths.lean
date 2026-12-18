import Cross45Runs
namespace SnakeCross3
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings
open SnakeCross45 SnakeTwoForest

theorem shape3 (s : Bool) (xs : List Bool) (h : changes s xs=3) :
    ∃ a b c d, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) := by
  obtain ⟨a,ls,len,shape⟩ := change_shape s xs
  have len' : ls.length=3 := len.trans h
  obtain ⟨_,b,c,d,ls'⟩ := list4 (0::ls) (by simp [len'])
  have eq := (List.cons.inj ls').2
  subst ls
  exact ⟨a,b,c,d,by simpa [render,List.append_assoc] using shape⟩

theorem cut_order (axis : Fin 7) (w : Fin 52 → Word 7) (good : Ordered (@wordAdj 7) w) :
    Ordered (productAdj (@wordAdj 6)) (fun i => splitWord (swapWord axis (w i))) := by
  constructor
  · intro i j eq
    apply good.1
    have e := congrArg (@joinWord 6) eq
    simp only [join_split] at e
    simpa only [swapWord_invol] using congrArg (swapWord axis) e
  · intro i j
    exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)

theorem case3_lengths (hw : CaseWitness 3) :
    ∃ a b c d : Nat, a+b+c+d=48 ∧ 2≤b ∧ 2≤c ∧ a+c≤26 ∧ b+d≤26 ∧
      (a+c=24 ∨ a+c=25 ∨ a+c=26 ∨ b+d=25 ∨ b+d=26) ∧
      Nonempty (Separate (@wordAdj 6) a c) ∧ Nonempty (Separate (@wordAdj 6) b d) := by
  obtain ⟨axis,w,good,counted⟩ := hw
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  have order : Ordered (productAdj (@wordAdj 6)) p := cut_order axis w good
  obtain ⟨a,b,c,d,shape⟩ := shape3 s (sideSequence p) counted
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d=48 := by omega
  have bound_a : 0+a≤51 := by omega
  have bound_b : 0+a+1+b≤51 := by omega
  have bound_c : 0+a+1+b+1+c≤51 := by omega
  have bound_d : 0+a+1+b+1+c+1+d≤51 := by omega
  have run_a : RunSide p (0) a bound_a (s) := by
    exact initial_run p bound_a (List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s)) (by simpa only [List.append_assoc] using shape)
  have run_b : RunSide p (0+a+1) b bound_b (!s) := by
    apply later_run p bound_b (List.replicate a s) (List.replicate (c+1) s ++ List.replicate (d+1) (!s)) (!s)
    · simp
    · simpa only [List.append_assoc] using shape
  have run_c : RunSide p (0+a+1+b+1) c bound_c s := by
    apply later_run p bound_c (List.replicate a s ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s)) s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc] using shape
  have run_d : RunSide p (0+a+1+b+1+c+1) d bound_d (!s) := by
    apply later_run p bound_d (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s) [] (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have pair_ac := pair_cap p order s bound_a bound_c (by omega) run_a run_c
  have pair_bd := pair_cap p order (!s) bound_b bound_d (by omega) run_b run_d
  have min_b := interior_min p order s bound_a bound_b bound_c run_a run_b run_c
  have min_c := interior_min p order (!s) bound_b bound_c bound_d run_b (by simpa using run_c) run_d
  refine ⟨a,b,c,d,len,min_b,min_c,pair_ac,pair_bd,by omega, ?_,?_⟩
  · exact ⟨⟨_,_,same_run p order bound_a s run_a,same_run p order bound_c s run_c,apart_runs p order bound_a bound_c (by omega) s run_a run_c⟩⟩
  · exact ⟨⟨_,_,same_run p order bound_b (!s) run_b,same_run p order bound_d (!s) run_d,apart_runs p order bound_b bound_d (by omega) (!s) run_b run_d⟩⟩
#print axioms case3_lengths
end SnakeCross3
