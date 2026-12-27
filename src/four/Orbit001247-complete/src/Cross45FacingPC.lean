
import Cross45GeometryPC

namespace SnakeCross45Parallel
open SnakeCut SnakeOneCrossing SnakeAllCrossings SnakeTwoCrossings SnakeCross45
  SnakePairPacking LeftToSolvePilot

def IndependentPorts (x y : Nat) : Prop := x ≠ y ∧ singleFlip 6 x y = false

theorem separated_port_pair {n a b off next : Nat} (p : Fin (n+1) → Bool × Word 6)
    (ord : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (ab : off+a≤n) (bb : next+b≤n) (gap : off+a+1<next)
    (ar : RunSide p off a ab s) (br : RunSide p next b bb s)
    (i : Fin (a+1)) (j : Fin (b+1)) :
    IndependentPorts (packedVertex p (atRun off a ab i)) (packedVertex p (atRun next b bb j)) := by
  obtain ⟨neq,non⟩ := apart_runs p ord ab bb gap s ar br i j
  exact ⟨fun eq => neq (pack_injective eq),Bool.eq_false_iff.mpr (fun yes => non ((packAdj _ _).mp yes))⟩

theorem run_port_pair {n off len : Nat} (p : Fin (n+1) → Bool × Word 6)
    (ord : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (lb : off+len≤n) (run : RunSide p off len lb s) (long : 2≤len) :
    IndependentPorts (packedVertex p (atRun off len lb 0))
      (packedVertex p (atRun off len lb ⟨len,by omega⟩)) := by
  have h := same_run p ord lb s run
  constructor
  · intro eq
    have i := congrArg Fin.val (h.1 (pack_injective eq))
    change 0=len at i
    omega
  · apply Bool.eq_false_iff.mpr
    intro yes
    have i := (h.2 0 ⟨len,by omega⟩).mp ((packAdj _ _).mp yes)
    change 0+1=len ∨ len+1=0 at i
    omega

-- Only the endpoints facing the two opposite components may serve
-- as ports: one of each outside run and both of the middle run.
-- No enumeration of four arbitrary occupied vertices is needed.
theorem case4_facing (hw : CaseWitness 4) :
    ∃ (p : Fin 52 → Bool × Word 6) (a b c d e : Nat)
      (len : a+b+c+d+e=47),
      let s := (p 0).1
      let m := occupiedOn p s
      let u := packedVertex p ⟨a,by omega⟩
      let v := packedVertex p ⟨a+1+b+1,by omega⟩
      let x := packedVertex p ⟨a+1+b+1+c,by omega⟩
      let y := packedVertex p ⟨a+1+b+1+c+1+d+1,by omega⟩
      Ordered (productAdj (@wordAdj 6)) p ∧
      (sideSequence p = List.replicate a (s) ++ List.replicate (b+1) (!s) ++
        List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) ∧
      2≤b ∧ 2≤c ∧ 2≤d ∧ b+d≤26 ∧
      List.Pairwise IndependentPorts [u,v,x,y] ∧
      (∀ t ∈ [u,v,x,y], m.testBit t = true) ∧
      excludesTotal m u v x y (b+d)=false := by
  obtain ⟨p,a,b,c,d,e,len,ord,shape,min_b,min_d,cap,pass⟩ := case4_row hw
  let s := (p 0).1
  have bound_a : 0+a≤51 := by omega
  have bound_b : 0+a+1+b≤51 := by omega
  have bound_c : 0+a+1+b+1+c≤51 := by omega
  have bound_d : 0+a+1+b+1+c+1+d≤51 := by omega
  have bound_e : 0+a+1+b+1+c+1+d+1+e≤51 := by omega
  have run_a : RunSide p 0 a bound_a s := by
    exact initial_run p bound_a (List.replicate (b+1) (!s) ++ List.replicate (c+1) (s) ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) (s)) (by simpa only [List.append_assoc] using shape)
  have run_b : RunSide p (0+a+1) b bound_b (!s) := by
    apply later_run p bound_b (List.replicate a s) (List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s) (!s)
    · simp only [List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_c : RunSide p (0+a+1+b+1) c bound_c s := by
    apply later_run p bound_c (List.replicate a s ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s) ++ List.replicate (e+1) s) s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_d : RunSide p (0+a+1+b+1+c+1) d bound_d (!s) := by
    apply later_run p bound_d (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s) (List.replicate (e+1) s) (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have run_e : RunSide p (0+a+1+b+1+c+1+d+1) e bound_e s := by
    apply later_run p bound_e (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s ++ List.replicate (d+1) (!s)) [] s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
  have rb' : RunSide p (0+a+1+b+1) c bound_c (!!s) := by simpa using run_c
  have re' : RunSide p (0+a+1+b+1+c+1+d+1) e bound_e (!!s) := by simpa using run_e
  have min_c := interior_min p ord (!s) bound_b bound_c bound_d run_b rb' run_d
  let ia : Fin (a+1) := ⟨a,by omega⟩
  let ib : Fin (b+1) := ⟨b,by omega⟩
  let ic : Fin (c+1) := ⟨c,by omega⟩
  let id : Fin (d+1) := ⟨d,by omega⟩
  have eq_u := (neighbor_runs p ord bound_a bound_b s run_a run_b ia 0).mpr ⟨rfl,rfl⟩
  have eq_v := (neighbor_runs p ord bound_b bound_c (!s) run_b rb' ib 0).mpr ⟨rfl,rfl⟩
  have eq_x := (neighbor_runs p ord bound_c bound_d s run_c run_d ic 0).mpr ⟨rfl,rfl⟩
  have eq_y := (neighbor_runs p ord bound_d bound_e (!s) run_d re' id 0).mpr ⟨rfl,rfl⟩
  let u := packedVertex p ⟨a,by omega⟩
  let v := packedVertex p ⟨a+1+b+1,by omega⟩
  let x := packedVertex p ⟨a+1+b+1+c,by omega⟩
  let y := packedVertex p ⟨a+1+b+1+c+1+d+1,by omega⟩
  have un : u = packedVertex p ⟨a+1,by omega⟩ := by
    simpa only [u,packedVertex,atRun,ia,Fin.val_zero,Nat.zero_add,Nat.add_zero] using congrArg pack eq_u
  have vn : packedVertex p ⟨a+1+b,by omega⟩ = v := by
    simpa only [v,packedVertex,atRun,ib,Fin.val_zero,Nat.zero_add,Nat.add_zero] using congrArg pack eq_v
  have xn : x = packedVertex p ⟨a+1+b+1+c+1,by omega⟩ := by
    simpa only [x,packedVertex,atRun,ic,Fin.val_zero,Nat.zero_add,Nat.add_zero] using congrArg pack eq_x
  have yn : packedVertex p ⟨a+1+b+1+c+1+d,by omega⟩ = y := by
    simpa only [y,packedVertex,atRun,id,Fin.val_zero,Nat.zero_add,Nat.add_zero] using congrArg pack eq_y
  have independent : List.Pairwise IndependentPorts [u,v,x,y] := by
    have uv := separated_port_pair p ord s bound_a bound_c (by omega) run_a run_c ia 0
    have ux := separated_port_pair p ord s bound_a bound_c (by omega) run_a run_c ia ic
    have uy := separated_port_pair p ord s bound_a bound_e (by omega) run_a run_e ia 0
    have vx := run_port_pair p ord s bound_c run_c min_c
    have vy := separated_port_pair p ord s bound_c bound_e (by omega) run_c run_e 0 0
    have xy := separated_port_pair p ord s bound_c bound_e (by omega) run_c run_e ic 0
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      List.Pairwise.nil,and_true]
    refine ⟨?_,?_,?_,?_⟩
    · intro z h
      rcases h with rfl|rfl|rfl
      · simpa only [u,v,atRun,ia,Fin.val_zero,Nat.zero_add,Nat.add_zero] using uv
      · simpa only [u,x,atRun,ia,ic,Nat.zero_add,Nat.add_zero] using ux
      · simpa only [u,y,atRun,ia,Fin.val_zero,Nat.zero_add,Nat.add_zero] using uy
    · intro z h
      rcases h with rfl|rfl
      · simpa only [v,x,atRun,Fin.val_zero,Nat.zero_add,Nat.add_zero] using vx
      · simpa only [v,y,atRun,Fin.val_zero,Nat.zero_add,Nat.add_zero] using vy
    · intro z h
      subst z
      simpa only [x,y,atRun,ic,Fin.val_zero,Nat.zero_add,Nat.add_zero] using xy
    · intro z h
      exact False.elim h
  have hit : ∀ t ∈ [u,v,x,y], (occupiedOn p s).testBit t = true := by
    intro t ht
    apply (occupiedOn_spec p s).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨atRun 0 a bound_a ia,run_a ia,by simp only [u,atRun,ia,Nat.zero_add]⟩
    · exact ⟨atRun (0+a+1+b+1) c bound_c 0,run_c 0,by simp only [v,atRun,Fin.val_zero,Nat.zero_add,Nat.add_zero]⟩
    · exact ⟨atRun (0+a+1+b+1) c bound_c ic,run_c ic,by simp only [x,atRun,ic,Nat.zero_add]⟩
    · exact ⟨atRun (0+a+1+b+1+c+1+d+1) e bound_e 0,run_e 0,by simp only [y,atRun,Fin.val_zero,Nat.zero_add,Nat.add_zero]⟩
  have no : excludesTotal (occupiedOn p s) u v x y (b+d)=false := by
    rw [un,←vn,xn,←yn]
    exact pass
  exact ⟨p,a,b,c,d,e,len,ord,shape,min_b,min_c,min_d,cap,independent,hit,no⟩

#print axioms case4_facing
end SnakeCross45Parallel

