import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0xc08040c01d52801801f08000e01051c0106190e32700a000a0608040c039c06000f0d01e701804105000d031d130c037e1008000a9404ff02000a8204fd020009f204f9020004fe0581020004f004fb0200120a0c01f3040206029201802904000806060608040c039c0800150cd9020001805702000180070200,123)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<735 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<438 then 0+(i-0) else if i<509 then 605+(i-438) else if i<560 then 732+(i-509) else if i<563 then 809+(i-560) else if i<574 then 827+(i-563) else if i<679 then 847+(i-574) else if i<684 then 1152+(i-679) else if i<686 then 1168+(i-684) else if i<687 then 1173+(i-686) else if i<735 then 1182+(i-687) else 0) i) else (Classical.choose c6Fresh) (i-735)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<167 then 438+(i-0) else if i<223 then 676+(i-167) else if i<249 then 783+(i-223) else if i<264 then 812+(i-249) else if i<273 then 838+(i-264) else if i<473 then 952+(i-273) else if i<484 then 1157+(i-473) else if i<487 then 1170+(i-484) else if i<495 then 1174+(i-487) else if i<549 then 1230+(i-495) else 0) i)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<751, T (if i<735 then x ((fun i : Nat => if i<438 then 0+(i-0) else if i<509 then 605+(i-438) else if i<560 then 732+(i-509) else if i<563 then 809+(i-560) else if i<574 then 827+(i-563) else if i<679 then 847+(i-574) else if i<684 then 1152+(i-679) else if i<686 then 1168+(i-684) else if i<687 then 1173+(i-686) else if i<735 then 1182+(i-687) else 0) i) else y (i-735)))
    (r : ∀ i<549, T (x ((fun i : Nat => if i<167 then 438+(i-0) else if i<223 then 676+(i-167) else if i<249 then 783+(i-223) else if i<264 then 812+(i-249) else if i<273 then 838+(i-264) else if i<473 then 952+(i-273) else if i<484 then 1157+(i-473) else if i<487 then 1170+(i-484) else if i<495 then 1174+(i-487) else if i<549 then 1230+(i-495) else 0) i))) : ∀ i<1284, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<438 then 0+(i-0) else if i<509 then 605+(i-438) else if i<560 then 732+(i-509) else if i<563 then 809+(i-560) else if i<574 then 827+(i-563) else if i<679 then 847+(i-574) else if i<684 then 1152+(i-679) else if i<686 then 1168+(i-684) else if i<687 then 1173+(i-686) else if i<735 then 1182+(i-687) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<167 then 438+(i-0) else if i<223 then 676+(i-167) else if i<249 then 783+(i-223) else if i<264 then 812+(i-249) else if i<273 then 838+(i-264) else if i<473 then 952+(i-273) else if i<484 then 1157+(i-473) else if i<487 then 1170+(i-484) else if i<495 then 1174+(i-487) else if i<549 then 1230+(i-495) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<438 then 0+(i-0) else if i<605 then 735+(i-438) else if i<676 then 438+(i-605) else if i<732 then 902+(i-676) else if i<783 then 509+(i-732) else if i<809 then 958+(i-783) else if i<812 then 560+(i-809) else if i<827 then 984+(i-812) else if i<838 then 563+(i-827) else if i<847 then 999+(i-838) else if i<952 then 574+(i-847) else if i<1152 then 1008+(i-952) else if i<1157 then 679+(i-1152) else if i<1168 then 1208+(i-1157) else if i<1170 then 684+(i-1168) else if i<1173 then 1219+(i-1170) else if i<1174 then 686+(i-1173) else if i<1182 then 1222+(i-1174) else if i<1230 then 687+(i-1182) else if i<1284 then 1230+(i-1230) else 0)
  have checked : ∀ j : Fin 1284, if ix j.val<735 then ix j.val<751 ∧ lp (ix j.val)=j.val else ix j.val-735<549 ∧ rp (ix j.val-735)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<735 then ix i<751 ∧ lp (ix i)=i else ix i-735<549 ∧ rp (ix i-735)=i) at d
  by_cases e : ix i<735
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6785, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<751, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7536, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<549, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6785 751 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
