import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x1bf010701cf40201807030e070101cb010701db4020180703060202b7010501ff010501f5010501f3010502b1010502c110080402040600,56)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<645 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) ((fun i : Nat => if i<295 then 0+(i-0) else if i<307 then 349+(i-295) else if i<319 then 362+(i-307) else if i<338 then 503+(i-319) else if i<549 then 568+(i-338) else if i<617 then 828+(i-549) else if i<641 then 899+(i-617) else if i<645 then 951+(i-641) else 0) i) else (Classical.choose c6Fresh) (i-645)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<8069 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-8069)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) ((fun i : Nat => if i<54 then 295+(i-0) else if i<55 then 361+(i-54) else if i<184 then 374+(i-55) else if i<230 then 522+(i-184) else if i<279 then 779+(i-230) else if i<282 then 896+(i-279) else if i<310 then 923+(i-282) else if i<327 then 955+(i-310) else 0) i)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<655, T (if i<645 then x ((fun i : Nat => if i<295 then 0+(i-0) else if i<307 then 349+(i-295) else if i<319 then 362+(i-307) else if i<338 then 503+(i-319) else if i<549 then 568+(i-338) else if i<617 then 828+(i-549) else if i<641 then 899+(i-617) else if i<645 then 951+(i-641) else 0) i) else y (i-645)))
    (r : ∀ i<327, T (x ((fun i : Nat => if i<54 then 295+(i-0) else if i<55 then 361+(i-54) else if i<184 then 374+(i-55) else if i<230 then 522+(i-184) else if i<279 then 779+(i-230) else if i<282 then 896+(i-279) else if i<310 then 923+(i-282) else if i<327 then 955+(i-310) else 0) i))) : ∀ i<972, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<295 then 0+(i-0) else if i<307 then 349+(i-295) else if i<319 then 362+(i-307) else if i<338 then 503+(i-319) else if i<549 then 568+(i-338) else if i<617 then 828+(i-549) else if i<641 then 899+(i-617) else if i<645 then 951+(i-641) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<54 then 295+(i-0) else if i<55 then 361+(i-54) else if i<184 then 374+(i-55) else if i<230 then 522+(i-184) else if i<279 then 779+(i-230) else if i<282 then 896+(i-279) else if i<310 then 923+(i-282) else if i<327 then 955+(i-310) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<295 then 0+(i-0) else if i<349 then 645+(i-295) else if i<361 then 295+(i-349) else if i<362 then 699+(i-361) else if i<374 then 307+(i-362) else if i<503 then 700+(i-374) else if i<522 then 319+(i-503) else if i<568 then 829+(i-522) else if i<779 then 338+(i-568) else if i<828 then 875+(i-779) else if i<896 then 549+(i-828) else if i<899 then 924+(i-896) else if i<923 then 617+(i-899) else if i<951 then 927+(i-923) else if i<955 then 641+(i-951) else if i<972 then 955+(i-955) else 0)
  have checked : ∀ j : Fin 972, if ix j.val<645 then ix j.val<655 ∧ lp (ix j.val)=j.val else ix j.val-645<327 ∧ rp (ix j.val-645)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<645 then ix i<655 ∧ lp (ix i)=i else ix i-645<327 ∧ rp (ix i-645)=i) at d
  by_cases e : ix i<645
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<8069, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<655, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<8724, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<327, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    8069 655 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
