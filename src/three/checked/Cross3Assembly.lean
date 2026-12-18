import Cross3Lengths

namespace SnakeCross3Completion

open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeAllCrossings SnakeForestCert

def Shape (axis : Fin 7) (w : Fin 52 → Word 7) (a b c d : Nat) : Prop :=
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
    List.replicate (c+1) s ++ List.replicate (d+1) (!s)

structure WindowData (p : Fin 52 → Bool × Word 6) (a b c d : Nat) where
  total : a+b+c+d=48
  ha : 0+a≤51
  hb : 0+a+1+b≤51
  hc : 0+a+1+b+1+c≤51
  hd : 0+a+1+b+1+c+1+d≤51
  ra : RunSide p 0 a ha (p 0).1
  rb : RunSide p (0+a+1) b hb (!(p 0).1)
  rc : RunSide p (0+a+1+b+1) c hc (p 0).1
  rd : RunSide p (0+a+1+b+1+c+1) d hd (!(p 0).1)

theorem windows (p : Fin 52 → Bool × Word 6) (a b c d : Nat)
    (shape : let s := (p 0).1
      sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
        List.replicate (c+1) s ++ List.replicate (d+1) (!s)) : WindowData p a b c d := by
  let s := (p 0).1
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d=48 := by omega
  have ha : 0+a≤51 := by omega
  have hb : 0+a+1+b≤51 := by omega
  have hc : 0+a+1+b+1+c≤51 := by omega
  have hd : 0+a+1+b+1+c+1+d≤51 := by omega
  refine ⟨len,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · exact initial_run p ha (List.replicate (b+1) (!s) ++ List.replicate (c+1) s ++
      List.replicate (d+1) (!s)) (by simpa only [List.append_assoc] using shape)
  · apply later_run p hb (List.replicate a s) (List.replicate (c+1) s ++ List.replicate (d+1) (!s)) (!s)
    · simp
    · simpa only [List.append_assoc] using shape
  · apply later_run p hc (List.replicate a s ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s)) s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc] using shape
  · apply later_run p hd (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s) [] (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape

def SingletonBlocked : Prop :=
  ∀ (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    (s : Bool) (k : Nat) (short : k≤22)
    (hb : 0+0+1+k≤51) (hc : 0+0+1+k+1+26≤51)
    (hd : 0+0+1+k+1+26+1+(22-k)≤51),
    RunSide p 0 0 (by decide) s → RunSide p (0+0+1) k hb (!s) →
    RunSide p (0+0+1+k+1) 26 hc s → RunSide p (0+0+1+k+1+26+1) (22-k) hd (!s) → False

private theorem singleton_reverse (blocked : SingletonBlocked)
    (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    {a c : Nat} (data : WindowData p a 26 c 0) : False := by
  have total := data.total
  let s := (p 0).1
  let q : Fin 52 → Bool × Word 6 := fun i => p i.rev
  have hb : 0+0+1+c≤51 := by omega
  have hc : 0+0+1+c+1+26≤51 := by omega
  have hd : 0+0+1+c+1+26+1+(22-c)≤51 := by omega
  apply blocked q (reverse_ordered ord) (!s) c (by omega) hb hc hd
  · intro i
    have eq : (atRun 0 0 (by decide : 0+0≤51) i).rev =
        atRun (0+a+1+26+1+c+1) 0 data.hd i.rev := Fin.ext (by simp [atRun]; omega)
    simpa [q,eq] using data.rd i.rev
  · intro i
    have eq : (atRun (0+0+1) c hb i).rev =
        atRun (0+a+1+26+1) c data.hc i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq,s] using data.rc i.rev
  · intro i
    have eq : (atRun (0+0+1+c+1) 26 hc i).rev =
        atRun (0+a+1) 26 data.hb i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq] using data.rb i.rev
  · intro i
    let j : Fin (a+1) := ⟨22-c-i.val, by have := i.isLt; omega⟩
    have eq : (atRun (0+0+1+c+1+26+1) (22-c) hd i).rev =
        atRun 0 a data.ha j := Fin.ext (by simp [atRun,Fin.val_rev,j]; omega)
    simpa [q,eq,s] using data.ra j

/-- Each remaining heavy total has a separate four-run obligation. -/
def LowerTotalBlocked (edges : Nat) : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      a+c≤edges → b+d≤edges → (a+c=edges ∨ b+d=edges) → False

def BalancedBlocked : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      (a=13 ∧ c=13) ∨ (b=13 ∧ d=13) → False

def Partition26 : Prop := ∀ a c, a+c=26 → Separate (@wordAdj 6) a c →
  (a=0 ∧ c=26) ∨ (a=13 ∧ c=13) ∨ (a=26 ∧ c=0)

theorem case3_from_classified_families (classify : Partition26)
    (singleton : SingletonBlocked) (balanced : BalancedBlocked)
    (lower24 : LowerTotalBlocked 24) (lower25 : LowerTotalBlocked 25) : ¬ CaseWitness 3 := by
  rintro ⟨axis,w,ordered,counted⟩
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  obtain ⟨a,b,c,d,shape⟩ := SnakeCross3.shape3 s (sideSequence p) counted
  have ord : Ordered (productAdj (@wordAdj 6)) p := SnakeCross3.cut_order axis w ordered
  let data := windows p a b c d shape
  have total := data.total
  have pairAC : Separate (@wordAdj 6) a c := ⟨_,_,same_run p ord data.ha s data.ra,
    same_run p ord data.hc s data.rc,apart_runs p ord data.ha data.hc (by omega) s data.ra data.rc⟩
  have pairBD : Separate (@wordAdj 6) b d := ⟨_,_,same_run p ord data.hb (!s) data.rb,
    same_run p ord data.hd (!s) data.rd,apart_runs p ord data.hb data.hd (by omega) (!s) data.rb data.rd⟩
  have capAC := q6TwoComponents a c pairAC
  have capBD := q6TwoComponents b d pairBD
  have minB := interior_min p ord s data.ha data.hb data.hc data.ra data.rb data.rc
  have minC := interior_min p ord (!s) data.hb data.hc data.hd data.rb (by simpa using data.rc) data.rd
  by_cases ac : a+c=26
  · rcases classify a c ac pairAC with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have e : d=22-b := by omega
      subst d
      exact singleton p ord s b (by omega) data.hb data.hc data.hd data.ra data.rb data.rc data.rd
    · exact balanced axis w ordered 13 b 13 d shape (Or.inl ⟨rfl,rfl⟩)
    · omega
  by_cases bd : b+d=26
  · rcases classify b d bd pairBD with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · omega
    · exact balanced axis w ordered a 13 c 13 shape (Or.inr ⟨rfl,rfl⟩)
    · exact singleton_reverse singleton p ord data
  by_cases h25 : a+c=25 ∨ b+d=25
  · exact lower25 axis w ordered a b c d shape (by omega) (by omega) h25
  · exact lower24 axis w ordered a b c d shape (by omega) (by omega) (by omega)

#print axioms case3_from_classified_families
end SnakeCross3Completion
