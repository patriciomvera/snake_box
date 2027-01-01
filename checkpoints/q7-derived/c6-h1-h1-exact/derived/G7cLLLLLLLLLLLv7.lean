import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x1804040e1a01cf0180490800600a12030702082f021b0a00160a01f31c6418041908001818041201f1080201b708001e120602143a01807801061110210d011e1206021402b9400237090001800702000180050200,85)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<775 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<544 then 0+(i-0) else if i<616 then 599+(i-544) else if i<622 then 709+(i-616) else if i<633 then 719+(i-622) else if i<637 then 735+(i-633) else if i<717 then 744+(i-637) else if i<719 then 880+(i-717) else if i<765 then 885+(i-719) else if i<773 then 949+(i-765) else if i<775 then 961+(i-773) else 0) i) else (Classical.choose c6Fresh) (i-775)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6137 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6137)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<55 then 544+(i-0) else if i<93 then 671+(i-55) else if i<97 then 715+(i-93) else if i<102 then 730+(i-97) else if i<107 then 739+(i-102) else if i<163 then 824+(i-107) else if i<166 then 882+(i-163) else if i<184 then 931+(i-166) else if i<188 then 957+(i-184) else if i<203 then 963+(i-188) else 0) i)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<783, T (if i<775 then x ((fun i : Nat => if i<544 then 0+(i-0) else if i<616 then 599+(i-544) else if i<622 then 709+(i-616) else if i<633 then 719+(i-622) else if i<637 then 735+(i-633) else if i<717 then 744+(i-637) else if i<719 then 880+(i-717) else if i<765 then 885+(i-719) else if i<773 then 949+(i-765) else if i<775 then 961+(i-773) else 0) i) else y (i-775)))
    (r : ∀ i<203, T (x ((fun i : Nat => if i<55 then 544+(i-0) else if i<93 then 671+(i-55) else if i<97 then 715+(i-93) else if i<102 then 730+(i-97) else if i<107 then 739+(i-102) else if i<163 then 824+(i-107) else if i<166 then 882+(i-163) else if i<184 then 931+(i-166) else if i<188 then 957+(i-184) else if i<203 then 963+(i-188) else 0) i))) : ∀ i<978, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<544 then 0+(i-0) else if i<616 then 599+(i-544) else if i<622 then 709+(i-616) else if i<633 then 719+(i-622) else if i<637 then 735+(i-633) else if i<717 then 744+(i-637) else if i<719 then 880+(i-717) else if i<765 then 885+(i-719) else if i<773 then 949+(i-765) else if i<775 then 961+(i-773) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<55 then 544+(i-0) else if i<93 then 671+(i-55) else if i<97 then 715+(i-93) else if i<102 then 730+(i-97) else if i<107 then 739+(i-102) else if i<163 then 824+(i-107) else if i<166 then 882+(i-163) else if i<184 then 931+(i-166) else if i<188 then 957+(i-184) else if i<203 then 963+(i-188) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<544 then 0+(i-0) else if i<599 then 775+(i-544) else if i<671 then 544+(i-599) else if i<709 then 830+(i-671) else if i<715 then 616+(i-709) else if i<719 then 868+(i-715) else if i<730 then 622+(i-719) else if i<735 then 872+(i-730) else if i<739 then 633+(i-735) else if i<744 then 877+(i-739) else if i<824 then 637+(i-744) else if i<880 then 882+(i-824) else if i<882 then 717+(i-880) else if i<885 then 938+(i-882) else if i<931 then 719+(i-885) else if i<949 then 941+(i-931) else if i<957 then 765+(i-949) else if i<961 then 959+(i-957) else if i<963 then 773+(i-961) else if i<978 then 963+(i-963) else 0)
  have checked : ∀ j : Fin 978, if ix j.val<775 then ix j.val<783 ∧ lp (ix j.val)=j.val else ix j.val-775<203 ∧ rp (ix j.val-775)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<775 then ix i<783 ∧ lp (ix i)=i else ix i-775<203 ∧ rp (ix i-775)=i) at d
  by_cases e : ix i<775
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6137, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<783, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<6920, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<203, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6137 783 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
