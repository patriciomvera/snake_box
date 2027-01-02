import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0xc930e7a06640500130f0c752e050009ce5d1f0109050012111e0109019606002d3f0908421e101001051c0204080e00052801ef2b5505014901a7480302040298018003014801a0074838482907003d0d9f6403001804121a01a04f018029080011180705019205003e0111135d0501019a2622146d36060016020410021901ca0180331c0a001804030f01e301804f070024200306782c06001c031130405c06000c032120406c06001108070301a205001801d7020401a830503041050008042710350104020503040c04190e00201f0c751e05000cc90626542c4c060009b11f0180040400200f0907050192060001802f30180804290700201c02010901920600300e010918018e06000f11180705019206001c040e1a04030d1b019903020e01b401807f04003d0d996a030007110205014701920700300f0504782e0600200f0f010901920600201f0504781e0600201e01050c018606000807212040680600,355)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<160 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (0+(i-0)) else if i<203 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (648+(i-160)) else if i<208 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (779+(i-203)) else if i<232 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (798+(i-208)) else if i<243 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (854+(i-232)) else if i<438 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (889+(i-243)) else (Classical.choose c6Fresh) (i-438)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<8739 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-8739)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<488 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (160+(i-0)) else if i<576 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (691+(i-488)) else if i<590 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (784+(i-576)) else if i<622 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (822+(i-590)) else if i<646 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (865+(i-622)) else if i<1037 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1084+(i-646)) else 0) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<479, T (if i<160 then x (0+(i-0)) else if i<203 then x (648+(i-160)) else if i<208 then x (779+(i-203)) else if i<232 then x (798+(i-208)) else if i<243 then x (854+(i-232)) else if i<438 then x (889+(i-243)) else y (i-438)))
    (r : ∀ i<1037, T (if i<488 then x (160+(i-0)) else if i<576 then x (691+(i-488)) else if i<590 then x (784+(i-576)) else if i<622 then x (822+(i-590)) else if i<646 then x (865+(i-622)) else if i<1037 then x (1084+(i-646)) else 0)) : ∀ i<1475, T (x i) := by
  intro i hi
  by_cases e0 : i<160
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<160 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e160 : i<648
  · have shift : 160+((0+(i-160))-0)=i := by omega
    have a := r (0+(i-160)) (by omega)
    rw [if_pos (show (0+(i-160))<488 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e648 : i<691
  · have shift : 648+((160+(i-648))-160)=i := by omega
    have a := l (160+(i-648)) (by omega)
    rw [if_neg (show ¬ (160+(i-648))<160 by omega)] at a
    rw [if_pos (show (160+(i-648))<203 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e691 : i<779
  · have shift : 691+((488+(i-691))-488)=i := by omega
    have a := r (488+(i-691)) (by omega)
    rw [if_neg (show ¬ (488+(i-691))<488 by omega)] at a
    rw [if_pos (show (488+(i-691))<576 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e779 : i<784
  · have shift : 779+((203+(i-779))-203)=i := by omega
    have a := l (203+(i-779)) (by omega)
    rw [if_neg (show ¬ (203+(i-779))<160 by omega)] at a
    rw [if_neg (show ¬ (203+(i-779))<203 by omega)] at a
    rw [if_pos (show (203+(i-779))<208 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e784 : i<798
  · have shift : 784+((576+(i-784))-576)=i := by omega
    have a := r (576+(i-784)) (by omega)
    rw [if_neg (show ¬ (576+(i-784))<488 by omega)] at a
    rw [if_neg (show ¬ (576+(i-784))<576 by omega)] at a
    rw [if_pos (show (576+(i-784))<590 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e798 : i<822
  · have shift : 798+((208+(i-798))-208)=i := by omega
    have a := l (208+(i-798)) (by omega)
    rw [if_neg (show ¬ (208+(i-798))<160 by omega)] at a
    rw [if_neg (show ¬ (208+(i-798))<203 by omega)] at a
    rw [if_neg (show ¬ (208+(i-798))<208 by omega)] at a
    rw [if_pos (show (208+(i-798))<232 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e822 : i<854
  · have shift : 822+((590+(i-822))-590)=i := by omega
    have a := r (590+(i-822)) (by omega)
    rw [if_neg (show ¬ (590+(i-822))<488 by omega)] at a
    rw [if_neg (show ¬ (590+(i-822))<576 by omega)] at a
    rw [if_neg (show ¬ (590+(i-822))<590 by omega)] at a
    rw [if_pos (show (590+(i-822))<622 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e854 : i<865
  · have shift : 854+((232+(i-854))-232)=i := by omega
    have a := l (232+(i-854)) (by omega)
    rw [if_neg (show ¬ (232+(i-854))<160 by omega)] at a
    rw [if_neg (show ¬ (232+(i-854))<203 by omega)] at a
    rw [if_neg (show ¬ (232+(i-854))<208 by omega)] at a
    rw [if_neg (show ¬ (232+(i-854))<232 by omega)] at a
    rw [if_pos (show (232+(i-854))<243 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e865 : i<889
  · have shift : 865+((622+(i-865))-622)=i := by omega
    have a := r (622+(i-865)) (by omega)
    rw [if_neg (show ¬ (622+(i-865))<488 by omega)] at a
    rw [if_neg (show ¬ (622+(i-865))<576 by omega)] at a
    rw [if_neg (show ¬ (622+(i-865))<590 by omega)] at a
    rw [if_neg (show ¬ (622+(i-865))<622 by omega)] at a
    rw [if_pos (show (622+(i-865))<646 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e889 : i<1084
  · have shift : 889+((243+(i-889))-243)=i := by omega
    have a := l (243+(i-889)) (by omega)
    rw [if_neg (show ¬ (243+(i-889))<160 by omega)] at a
    rw [if_neg (show ¬ (243+(i-889))<203 by omega)] at a
    rw [if_neg (show ¬ (243+(i-889))<208 by omega)] at a
    rw [if_neg (show ¬ (243+(i-889))<232 by omega)] at a
    rw [if_neg (show ¬ (243+(i-889))<243 by omega)] at a
    rw [if_pos (show (243+(i-889))<438 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1084 : i<1475
  · have shift : 1084+((646+(i-1084))-646)=i := by omega
    have a := r (646+(i-1084)) (by omega)
    rw [if_neg (show ¬ (646+(i-1084))<488 by omega)] at a
    rw [if_neg (show ¬ (646+(i-1084))<576 by omega)] at a
    rw [if_neg (show ¬ (646+(i-1084))<590 by omega)] at a
    rw [if_neg (show ¬ (646+(i-1084))<622 by omega)] at a
    rw [if_neg (show ¬ (646+(i-1084))<646 by omega)] at a
    rw [if_pos (show (646+(i-1084))<1037 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  omega
theorem appendValid (T : Nat → Prop) (x y z : Nat → Nat) (n m : Nat)
    (ez : z = fun i : Nat => if i < n then x i else y (i-n))
    (a : ∀ i < n, T (x i)) (b : ∀ i < m, T (y i)) : ∀ i < n+m, T (z i) := by
  subst z
  intro i hi
  by_cases e : i < n
  · simpa only [if_pos e] using a i e
  · simpa only [if_neg e] using b (i-n) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<8739, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<479, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<9218, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1037, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    8739 479 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
