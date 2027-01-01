import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x2e0b2205230c1f4505340a00430b270b05040c030c08170628200c0b191100430b22290b1f4a0701430b561f4604340700430b0234080c0408041b0e40300d00,64)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<21 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left) ((fun i : Nat => if i<4 then 0+(i-0) else if i<7 then 5+(i-4) else if i<20 then 10+(i-7) else if i<21 then 30+(i-20) else 0) i) else (Classical.choose c6Fresh) (i-21)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<7252 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-7252)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left) ((fun i : Nat => if i<1 then 4+(i-0) else if i<3 then 8+(i-1) else if i<10 then 23+(i-3) else if i<17 then 31+(i-10) else 0) i)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<26, T (if i<21 then x ((fun i : Nat => if i<4 then 0+(i-0) else if i<7 then 5+(i-4) else if i<20 then 10+(i-7) else if i<21 then 30+(i-20) else 0) i) else y (i-21)))
    (r : ∀ i<17, T (x ((fun i : Nat => if i<1 then 4+(i-0) else if i<3 then 8+(i-1) else if i<10 then 23+(i-3) else if i<17 then 31+(i-10) else 0) i))) : ∀ i<38, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<4 then 0+(i-0) else if i<7 then 5+(i-4) else if i<20 then 10+(i-7) else if i<21 then 30+(i-20) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<1 then 4+(i-0) else if i<3 then 8+(i-1) else if i<10 then 23+(i-3) else if i<17 then 31+(i-10) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<4 then 0+(i-0) else if i<5 then 21+(i-4) else if i<8 then 4+(i-5) else if i<10 then 22+(i-8) else if i<23 then 7+(i-10) else if i<30 then 24+(i-23) else if i<31 then 20+(i-30) else if i<38 then 31+(i-31) else 0)
  have checked : ∀ j : Fin 38, if ix j.val<21 then ix j.val<26 ∧ lp (ix j.val)=j.val else ix j.val-21<17 ∧ rp (ix j.val-21)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<21 then ix i<26 ∧ lp (ix i)=i else ix i-21<17 ∧ rp (ix i-21)=i) at d
  by_cases e : ix i<21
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7252, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<26, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7278, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<17, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    7252 26 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
