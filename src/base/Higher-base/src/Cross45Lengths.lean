import Cross45Runs
namespace SnakeCross45
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings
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

theorem case4_lengths (hw : CaseWitness 4) :
    ∃ a b c d e : Nat, a+b+c+d+e=47 ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ a+c≤26 ∧ a+e≤26 ∧ b+d≤26 ∧ c+e≤26 ∧ a+c+e≤39 ∧ b+d≤26 := by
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
  have pair_ac := pair_cap p order (s) bound_a bound_c (by omega) run_a run_c
  have pair_ae := pair_cap p order (s) bound_a bound_e (by omega) run_a run_e
  have pair_bd := pair_cap p order (!s) bound_b bound_d (by omega) run_b run_d
  have pair_ce := pair_cap p order (s) bound_c bound_e (by omega) run_c run_e
  have min_b := interior_min p order (s) bound_a bound_b bound_c run_a (by simpa using run_b) run_c
  have min_c := interior_min p order (!s) bound_b bound_c bound_d run_b (by simpa using run_c) run_d
  have min_d := interior_min p order (s) bound_c bound_d bound_e run_c (by simpa using run_d) run_e
  exact ⟨a,b,c,d,e,len,min_b,min_c,min_d,pair_ac,pair_ae,pair_bd,pair_ce,by omega,by omega⟩
#print axioms case4_lengths

theorem case5_lengths (hw : CaseWitness 5) :
    ∃ a b c d e f : Nat, a+b+c+d+e+f=46 ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ 2≤e ∧ a+c≤26 ∧ a+e≤26 ∧ b+d≤26 ∧ b+f≤26 ∧ c+e≤26 ∧ d+f≤26 ∧ a+c+e≤39 ∧ b+d+f≤39 := by
  obtain ⟨axis,w,good,counted⟩ := hw
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  have order : Ordered (productAdj (@wordAdj 6)) p := cut_order axis w good
  obtain ⟨a,b,c,d,e,f,shape⟩ := shape5 s (sideSequence p) counted
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d+e+f=46 := by omega
  have bound_a : 0+a≤51 := by omega
  have bound_b : 0+a+1+b≤51 := by omega
  have bound_c : 0+a+1+b+1+c≤51 := by omega
  have bound_d : 0+a+1+b+1+c+1+d≤51 := by omega
  have bound_e : 0+a+1+b+1+c+1+d+1+e≤51 := by omega
  have bound_f : 0+a+1+b+1+c+1+d+1+e+1+f≤51 := by omega
  have run_a : RunSide p (0) a bound_a (s) := by
    exact initial_run p bound_a (List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s) ++ List.replicate (f+1) (!s)) (by simpa only [List.append_assoc] using shape)
  have run_b : RunSide p (0+a+1) b bound_b (!s) := by
    apply later_run p bound_b (List.replicate a (s)) (List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s) ++ List.replicate (f+1) (!s)) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_c : RunSide p (0+a+1+b+1) c bound_c (s) := by
    apply later_run p bound_c (List.replicate a (s) ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s) ++ List.replicate (e+1) (s) ++ List.replicate (f+1) (!s)) (s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_d : RunSide p (0+a+1+b+1+c+1) d bound_d (!s) := by
    apply later_run p bound_d (List.replicate a (s) ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) (s)) (List.replicate (e+1) (s) ++ List.replicate (f+1) (!s)) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_e : RunSide p (0+a+1+b+1+c+1+d+1) e bound_e (s) := by
    apply later_run p bound_e (List.replicate a (s) ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s)) (List.replicate (f+1) (!s)) (s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_f : RunSide p (0+a+1+b+1+c+1+d+1+e+1) f bound_f (!s) := by
    apply later_run p bound_f (List.replicate a (s) ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) ([]) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have pair_ac := pair_cap p order (s) bound_a bound_c (by omega) run_a run_c
  have pair_ae := pair_cap p order (s) bound_a bound_e (by omega) run_a run_e
  have pair_bd := pair_cap p order (!s) bound_b bound_d (by omega) run_b run_d
  have pair_bf := pair_cap p order (!s) bound_b bound_f (by omega) run_b run_f
  have pair_ce := pair_cap p order (s) bound_c bound_e (by omega) run_c run_e
  have pair_df := pair_cap p order (!s) bound_d bound_f (by omega) run_d run_f
  have min_b := interior_min p order (s) bound_a bound_b bound_c run_a (by simpa using run_b) run_c
  have min_c := interior_min p order (!s) bound_b bound_c bound_d run_b (by simpa using run_c) run_d
  have min_d := interior_min p order (s) bound_c bound_d bound_e run_c (by simpa using run_d) run_e
  have min_e := interior_min p order (!s) bound_d bound_e bound_f run_d (by simpa using run_e) run_f
  exact ⟨a,b,c,d,e,f,len,min_b,min_c,min_d,min_e,pair_ac,pair_ae,pair_bd,pair_bf,pair_ce,pair_df,by omega,by omega⟩
#print axioms case5_lengths

end SnakeCross45
