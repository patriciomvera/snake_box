import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x5841020b1323112e220c1c280c0d0058430b0221032118161f0f14040404150f040813005841020b1323112e0d3d10240c0058430b130f14112e4a340a00430b03330509030c01050408102e1c100b1912000b100803100503060609070308018e0e0014183c620b1301120d083a0d2130070f0158430b0333110c12104a0f0c190d00430b03330509030804223d0d1b0b0e0f0058430b0333040d2e4a1b190b000188430b0333112e4a3409000b23030d01050208070504120660280f00430b490626011108091f081b0d0c0e00300b020271101d0808060e2d0c00,220)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<12 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail) ((fun i : Nat => if i<3 then 0+(i-0) else if i<5 then 4+(i-3) else if i<6 then 9+(i-5) else if i<7 then 11+(i-6) else if i<12 then 14+(i-7) else 0) i) else (Classical.choose c6Fresh) (i-12)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<7290 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) i else (Classical.choose c6Left) (i-7290)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail) ((fun i : Nat => if i<1 then 3+(i-0) else if i<4 then 6+(i-1) else if i<5 then 10+(i-4) else if i<7 then 12+(i-5) else if i<39 then 19+(i-7) else 0) i)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<26, T (if i<12 then x ((fun i : Nat => if i<3 then 0+(i-0) else if i<5 then 4+(i-3) else if i<6 then 9+(i-5) else if i<7 then 11+(i-6) else if i<12 then 14+(i-7) else 0) i) else y (i-12)))
    (r : ∀ i<39, T (x ((fun i : Nat => if i<1 then 3+(i-0) else if i<4 then 6+(i-1) else if i<5 then 10+(i-4) else if i<7 then 12+(i-5) else if i<39 then 19+(i-7) else 0) i))) : ∀ i<51, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<3 then 0+(i-0) else if i<5 then 4+(i-3) else if i<6 then 9+(i-5) else if i<7 then 11+(i-6) else if i<12 then 14+(i-7) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<1 then 3+(i-0) else if i<4 then 6+(i-1) else if i<5 then 10+(i-4) else if i<7 then 12+(i-5) else if i<39 then 19+(i-7) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<3 then 0+(i-0) else if i<4 then 12+(i-3) else if i<6 then 3+(i-4) else if i<9 then 13+(i-6) else if i<10 then 5+(i-9) else if i<11 then 16+(i-10) else if i<12 then 6+(i-11) else if i<14 then 17+(i-12) else if i<19 then 7+(i-14) else if i<51 then 19+(i-19) else 0)
  have checked : ∀ j : Fin 51, if ix j.val<12 then ix j.val<26 ∧ lp (ix j.val)=j.val else ix j.val-12<39 ∧ rp (ix j.val-12)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<12 then ix i<26 ∧ lp (ix i)=i else ix i-12<39 ∧ rp (ix i-12)=i) at d
  by_cases e : ix i<12
  · rw [if_pos e] at d
    have a := l (ix i) d.1
    rw [if_pos e] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) d.2) a
  · rw [if_neg e] at d
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) d.2) (r _ d.1)
theorem appendValid (T : Nat → Prop) (x y z : Nat → Nat) (n m : Nat)
    (ez : z = fun i : Nat => if i < n then x i else y (i-n))
    (a : ∀ i < n, T (x i)) (b : ∀ i < m, T (y i)) : ∀ i < n+m, T (z i) := by
  subst z
  intro i hi
  by_cases e : i < n
  · simpa only [if_pos e] using a i e
  · simpa only [if_neg e] using b (i-n) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7290, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<26, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7316, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<39, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    7290 26 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
