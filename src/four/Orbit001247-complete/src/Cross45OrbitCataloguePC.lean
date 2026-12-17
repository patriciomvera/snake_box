
import Cross45OrbitPC

namespace SnakeCross45Parallel
open SnakeCut SnakeOneCrossing SnakeAllCrossings SnakeTwoCrossings SnakeCross45
  SnakePairPacking SnakeForestOrbit

theorem no_through_contradicted_by_windows {n off next k r : Nat}
    (p : Fin (n+1) → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (lb : off+k≤n) (rb : next+r≤n) (gap : off+k+1<next)
    (left : RunSide p off k lb (!s)) (right : RunSide p next r rb (!s))
    (no : NoTwoThroughWords (occupiedOn p s)
      (packedVertex p (atRun off k lb 0)) (packedVertex p (atRun off k lb (Fin.last k)))
      (packedVertex p (atRun next r rb 0)) (packedVertex p (atRun next r rb (Fin.last r)))
      (k+r)) : False := by
  apply no rfl (fun i => (p (atRun off k lb i)).2) (fun j => (p (atRun next r rb j)).2)
    (same_run p ord lb (!s) left) (same_run p ord rb (!s) right) rfl rfl rfl rfl
  · intro i i0 ik
    change (occupiedOn p s).testBit (packedVertex p (atRun off k lb i)) = false
    cases h : (occupiedOn p s).testBit (packedVertex p (atRun off k lb i))
    · rfl
    · exact False.elim ((packed_crossing_is_end p ord lb s left i h).elim i0 ik)
  · intro j j0 jr
    change (occupiedOn p s).testBit (packedVertex p (atRun next r rb j)) = false
    cases h : (occupiedOn p s).testBit (packedVertex p (atRun next r rb j))
    · rfl
    · exact False.elim ((packed_crossing_is_end p ord rb s right j h).elim j0 jr)
  · exact apart_runs p ord lb rb gap (!s) left right

def RejectedViaRepresentative (row : ForestRow) (ports : PortRow) : Prop :=
  ∃ (p : Fin 6 → Fin 6) (t target : Nat), Function.Injective p ∧ Function.Surjective p ∧
    OrbitImage p t row.mask target ∧
    excludesTotal target (movePort p t ports.1) (movePort p t ports.2.1)
      (movePort p t ports.2.2.1) (movePort p t ports.2.2.2) (47-row.edges)=true

theorem no_four_from_orbit_catalogue (catalogue : List ForestRow)
    (coverage : CoversFour catalogue)
    (checked : ∀ row ∈ catalogue, ∀ ports ∈ row.rows, RejectedViaRepresentative row ports) :
    ¬ CaseWitness 4 := by
  intro hw
  obtain ⟨p,a,b,c,d,e,len,ord,shape,min_b,min_c,min_d,cap,_,_,_⟩ := case4_facing hw
  obtain ⟨row,mem,mask,total,ports⟩ := coverage p a b c d e len ord shape min_b min_c min_d cap
  obtain ⟨perm,shift,target,inj,surj,image,closed⟩ := checked row mem _ ports
  have fail : NoTwoThroughWords row.mask (packedVertex p ⟨a,by omega⟩)
      (packedVertex p ⟨a+1+b+1,by omega⟩)
      (packedVertex p ⟨a+1+b+1+c,by omega⟩)
      (packedVertex p ⟨a+1+b+1+c+1+d+1,by omega⟩) (47-row.edges) :=
    representative_check_rejects_member inj surj image closed
  rw [mask,show 47-row.edges=b+d by omega] at fail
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
  change NoTwoThroughWords (occupiedOn p s) u v x y (b+d) at fail
  rw [un,←vn,xn,←yn] at fail
  have no : NoTwoThroughWords (occupiedOn p s)
      (packedVertex p (atRun (0+a+1) b bound_b 0))
      (packedVertex p (atRun (0+a+1) b bound_b (Fin.last b)))
      (packedVertex p (atRun (0+a+1+b+1+c+1) d bound_d 0))
      (packedVertex p (atRun (0+a+1+b+1+c+1) d bound_d (Fin.last d))) (b+d) := by
    simpa only [NoTwoThroughWords,atRun,Fin.val_zero,Fin.val_last,Nat.zero_add,Nat.add_zero] using @fail
  exact no_through_contradicted_by_windows p ord s bound_b bound_d (by omega) run_b run_d no

#print axioms no_four_from_orbit_catalogue
end SnakeCross45Parallel



