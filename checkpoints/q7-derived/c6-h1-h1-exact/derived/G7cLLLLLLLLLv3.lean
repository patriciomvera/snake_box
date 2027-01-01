import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x430b4f071f4604340800182c1c019a0b750d20510900182c1c019a0b264f3648090030087f430b1343051a013408090d04430b361c04051a4601032c080c000c1c019a0b0220537e080030082857430b47141a050d230d0103010304100403110817000828019a0b2a4b354908003014021a01fb245c040801080c1c019a0b264f052040190b004509390e181403122a05010502070b0607031213000b05300e0a1810502e09000b321d10163d0d340800541c030c0918030c051c0309140d00181c121a01a701807107002d01980d0215030907081110030f018e0e000b390c105d023f070001e01001df03001201ce1f0306083001a0080001c0010e111113040808000209020509081f0d04019e0a00020c303f10106107000824080305082804040c021a039808003014021a01fb3c4407021814021a01fb245c0419090039050c1c5201e010080642060b0001c719050215020407001818041004031e120602060c021a03980900,362)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<617 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<771 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (622+(i-617)) else if i<806 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (785+(i-771)) else if i<812 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (821+(i-806)) else if i<821 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (828+(i-812)) else if i<992 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (839+(i-821)) else if i<997 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1015+(i-992)) else if i<1085 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1021+(i-997)) else (Classical.choose c6Fresh) (i-1085)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6137 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6137)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<5 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (617+(i-0)) else if i<14 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (776+(i-5)) else if i<15 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (820+(i-14)) else if i<16 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (827+(i-15)) else if i<18 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (837+(i-16)) else if i<23 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1010+(i-18)) else if i<24 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1020+(i-23)) else if i<81 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1109+(i-24)) else 0) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6137, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1115, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7252, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<81, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (by
    intro i hi
    rw [Classical.choose_spec c6Right]
    dsimp only
    by_cases e : i<6137
    · rw [if_pos e]
      exact hf i e
    · rw [if_neg e]
      exact l (i-6137) (by omega))
  intro i hi
  by_cases e0 : i<617
  · have a := l (0+(i-0)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_pos (show (0+(i-0))<617 by omega)] at a
    have shift : 0+((0+(i-0))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e617 : i<622
  · have a := r (0+(i-617)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_pos (show (0+(i-617))<5 by omega)] at a
    have shift : 617+((0+(i-617))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e622 : i<776
  · have a := l (617+(i-622)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (617+(i-622))<617 by omega)] at a
    rw [if_pos (show (617+(i-622))<771 by omega)] at a
    have shift : 622+((617+(i-622))-617)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e776 : i<785
  · have a := r (5+(i-776)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (5+(i-776))<5 by omega)] at a
    rw [if_pos (show (5+(i-776))<14 by omega)] at a
    have shift : 776+((5+(i-776))-5)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e785 : i<820
  · have a := l (771+(i-785)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (771+(i-785))<617 by omega)] at a
    rw [if_neg (show ¬ (771+(i-785))<771 by omega)] at a
    rw [if_pos (show (771+(i-785))<806 by omega)] at a
    have shift : 785+((771+(i-785))-771)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e820 : i<821
  · have a := r (14+(i-820)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (14+(i-820))<5 by omega)] at a
    rw [if_neg (show ¬ (14+(i-820))<14 by omega)] at a
    rw [if_pos (show (14+(i-820))<15 by omega)] at a
    have shift : 820+((14+(i-820))-14)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e821 : i<827
  · have a := l (806+(i-821)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (806+(i-821))<617 by omega)] at a
    rw [if_neg (show ¬ (806+(i-821))<771 by omega)] at a
    rw [if_neg (show ¬ (806+(i-821))<806 by omega)] at a
    rw [if_pos (show (806+(i-821))<812 by omega)] at a
    have shift : 821+((806+(i-821))-806)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e827 : i<828
  · have a := r (15+(i-827)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (15+(i-827))<5 by omega)] at a
    rw [if_neg (show ¬ (15+(i-827))<14 by omega)] at a
    rw [if_neg (show ¬ (15+(i-827))<15 by omega)] at a
    rw [if_pos (show (15+(i-827))<16 by omega)] at a
    have shift : 827+((15+(i-827))-15)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e828 : i<837
  · have a := l (812+(i-828)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (812+(i-828))<617 by omega)] at a
    rw [if_neg (show ¬ (812+(i-828))<771 by omega)] at a
    rw [if_neg (show ¬ (812+(i-828))<806 by omega)] at a
    rw [if_neg (show ¬ (812+(i-828))<812 by omega)] at a
    rw [if_pos (show (812+(i-828))<821 by omega)] at a
    have shift : 828+((812+(i-828))-812)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e837 : i<839
  · have a := r (16+(i-837)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (16+(i-837))<5 by omega)] at a
    rw [if_neg (show ¬ (16+(i-837))<14 by omega)] at a
    rw [if_neg (show ¬ (16+(i-837))<15 by omega)] at a
    rw [if_neg (show ¬ (16+(i-837))<16 by omega)] at a
    rw [if_pos (show (16+(i-837))<18 by omega)] at a
    have shift : 837+((16+(i-837))-16)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e839 : i<1010
  · have a := l (821+(i-839)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (821+(i-839))<617 by omega)] at a
    rw [if_neg (show ¬ (821+(i-839))<771 by omega)] at a
    rw [if_neg (show ¬ (821+(i-839))<806 by omega)] at a
    rw [if_neg (show ¬ (821+(i-839))<812 by omega)] at a
    rw [if_neg (show ¬ (821+(i-839))<821 by omega)] at a
    rw [if_pos (show (821+(i-839))<992 by omega)] at a
    have shift : 839+((821+(i-839))-821)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1010 : i<1015
  · have a := r (18+(i-1010)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (18+(i-1010))<5 by omega)] at a
    rw [if_neg (show ¬ (18+(i-1010))<14 by omega)] at a
    rw [if_neg (show ¬ (18+(i-1010))<15 by omega)] at a
    rw [if_neg (show ¬ (18+(i-1010))<16 by omega)] at a
    rw [if_neg (show ¬ (18+(i-1010))<18 by omega)] at a
    rw [if_pos (show (18+(i-1010))<23 by omega)] at a
    have shift : 1010+((18+(i-1010))-18)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1015 : i<1020
  · have a := l (992+(i-1015)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (992+(i-1015))<617 by omega)] at a
    rw [if_neg (show ¬ (992+(i-1015))<771 by omega)] at a
    rw [if_neg (show ¬ (992+(i-1015))<806 by omega)] at a
    rw [if_neg (show ¬ (992+(i-1015))<812 by omega)] at a
    rw [if_neg (show ¬ (992+(i-1015))<821 by omega)] at a
    rw [if_neg (show ¬ (992+(i-1015))<992 by omega)] at a
    rw [if_pos (show (992+(i-1015))<997 by omega)] at a
    have shift : 1015+((992+(i-1015))-992)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1020 : i<1021
  · have a := r (23+(i-1020)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (23+(i-1020))<5 by omega)] at a
    rw [if_neg (show ¬ (23+(i-1020))<14 by omega)] at a
    rw [if_neg (show ¬ (23+(i-1020))<15 by omega)] at a
    rw [if_neg (show ¬ (23+(i-1020))<16 by omega)] at a
    rw [if_neg (show ¬ (23+(i-1020))<18 by omega)] at a
    rw [if_neg (show ¬ (23+(i-1020))<23 by omega)] at a
    rw [if_pos (show (23+(i-1020))<24 by omega)] at a
    have shift : 1020+((23+(i-1020))-23)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1021 : i<1109
  · have a := l (997+(i-1021)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (997+(i-1021))<617 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<771 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<806 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<812 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<821 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<992 by omega)] at a
    rw [if_neg (show ¬ (997+(i-1021))<997 by omega)] at a
    rw [if_pos (show (997+(i-1021))<1085 by omega)] at a
    have shift : 1021+((997+(i-1021))-997)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1109 : i<1166
  · have a := r (24+(i-1109)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (24+(i-1109))<5 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<14 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<15 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<16 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<18 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<23 by omega)] at a
    rw [if_neg (show ¬ (24+(i-1109))<24 by omega)] at a
    rw [if_pos (show (24+(i-1109))<81 by omega)] at a
    have shift : 1109+((24+(i-1109))-24)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
