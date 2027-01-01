import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x198070602030d052c0709132d0c0104121a01980708030d056b110b010d02030d052c08010712012d600d001c0401c70612021720010f01980b003101980f03150903041923018d0b0018040f031a01a701807108004801980d0203150907041523018d0c0001c4010401d02c542c4505000d02040c021e090810040f06060838231e11000d172414105304201d090001050c1c01a701807107000703020328043c11780900181c032901db021001ab08001201ed0180610400028a2858281d0500390c105d02053a0700,203)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<599 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<709 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (617+(i-599)) else if i<719 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (771+(i-709)) else if i<735 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (787+(i-719)) else if i<739 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (806+(i-735)) else if i<744 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (812+(i-739)) else if i<880 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (821+(i-744)) else if i<949 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (992+(i-880)) else if i<961 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1085+(i-949)) else (Classical.choose c6Fresh) (i-961)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6137 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6137)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<18 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (599+(i-0)) else if i<62 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (727+(i-18)) else if i<68 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (781+(i-62)) else if i<71 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (803+(i-68)) else if i<73 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (810+(i-71)) else if i<77 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (817+(i-73)) else if i<112 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (957+(i-77)) else if i<136 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1061+(i-112)) else if i<154 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1097+(i-136)) else 0) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6137, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<978, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7115, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<154, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  by_cases e0 : i<599
  · have a := l (0+(i-0)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_pos (show (0+(i-0))<599 by omega)] at a
    have shift : 0+((0+(i-0))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e599 : i<617
  · have a := r (0+(i-599)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_pos (show (0+(i-599))<18 by omega)] at a
    have shift : 599+((0+(i-599))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e617 : i<727
  · have a := l (599+(i-617)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (599+(i-617))<599 by omega)] at a
    rw [if_pos (show (599+(i-617))<709 by omega)] at a
    have shift : 617+((599+(i-617))-599)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e727 : i<771
  · have a := r (18+(i-727)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (18+(i-727))<18 by omega)] at a
    rw [if_pos (show (18+(i-727))<62 by omega)] at a
    have shift : 727+((18+(i-727))-18)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e771 : i<781
  · have a := l (709+(i-771)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (709+(i-771))<599 by omega)] at a
    rw [if_neg (show ¬ (709+(i-771))<709 by omega)] at a
    rw [if_pos (show (709+(i-771))<719 by omega)] at a
    have shift : 771+((709+(i-771))-709)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e781 : i<787
  · have a := r (62+(i-781)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (62+(i-781))<18 by omega)] at a
    rw [if_neg (show ¬ (62+(i-781))<62 by omega)] at a
    rw [if_pos (show (62+(i-781))<68 by omega)] at a
    have shift : 781+((62+(i-781))-62)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e787 : i<803
  · have a := l (719+(i-787)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (719+(i-787))<599 by omega)] at a
    rw [if_neg (show ¬ (719+(i-787))<709 by omega)] at a
    rw [if_neg (show ¬ (719+(i-787))<719 by omega)] at a
    rw [if_pos (show (719+(i-787))<735 by omega)] at a
    have shift : 787+((719+(i-787))-719)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e803 : i<806
  · have a := r (68+(i-803)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (68+(i-803))<18 by omega)] at a
    rw [if_neg (show ¬ (68+(i-803))<62 by omega)] at a
    rw [if_neg (show ¬ (68+(i-803))<68 by omega)] at a
    rw [if_pos (show (68+(i-803))<71 by omega)] at a
    have shift : 803+((68+(i-803))-68)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e806 : i<810
  · have a := l (735+(i-806)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (735+(i-806))<599 by omega)] at a
    rw [if_neg (show ¬ (735+(i-806))<709 by omega)] at a
    rw [if_neg (show ¬ (735+(i-806))<719 by omega)] at a
    rw [if_neg (show ¬ (735+(i-806))<735 by omega)] at a
    rw [if_pos (show (735+(i-806))<739 by omega)] at a
    have shift : 806+((735+(i-806))-735)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e810 : i<812
  · have a := r (71+(i-810)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (71+(i-810))<18 by omega)] at a
    rw [if_neg (show ¬ (71+(i-810))<62 by omega)] at a
    rw [if_neg (show ¬ (71+(i-810))<68 by omega)] at a
    rw [if_neg (show ¬ (71+(i-810))<71 by omega)] at a
    rw [if_pos (show (71+(i-810))<73 by omega)] at a
    have shift : 810+((71+(i-810))-71)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e812 : i<817
  · have a := l (739+(i-812)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (739+(i-812))<599 by omega)] at a
    rw [if_neg (show ¬ (739+(i-812))<709 by omega)] at a
    rw [if_neg (show ¬ (739+(i-812))<719 by omega)] at a
    rw [if_neg (show ¬ (739+(i-812))<735 by omega)] at a
    rw [if_neg (show ¬ (739+(i-812))<739 by omega)] at a
    rw [if_pos (show (739+(i-812))<744 by omega)] at a
    have shift : 812+((739+(i-812))-739)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e817 : i<821
  · have a := r (73+(i-817)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (73+(i-817))<18 by omega)] at a
    rw [if_neg (show ¬ (73+(i-817))<62 by omega)] at a
    rw [if_neg (show ¬ (73+(i-817))<68 by omega)] at a
    rw [if_neg (show ¬ (73+(i-817))<71 by omega)] at a
    rw [if_neg (show ¬ (73+(i-817))<73 by omega)] at a
    rw [if_pos (show (73+(i-817))<77 by omega)] at a
    have shift : 817+((73+(i-817))-73)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e821 : i<957
  · have a := l (744+(i-821)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (744+(i-821))<599 by omega)] at a
    rw [if_neg (show ¬ (744+(i-821))<709 by omega)] at a
    rw [if_neg (show ¬ (744+(i-821))<719 by omega)] at a
    rw [if_neg (show ¬ (744+(i-821))<735 by omega)] at a
    rw [if_neg (show ¬ (744+(i-821))<739 by omega)] at a
    rw [if_neg (show ¬ (744+(i-821))<744 by omega)] at a
    rw [if_pos (show (744+(i-821))<880 by omega)] at a
    have shift : 821+((744+(i-821))-744)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e957 : i<992
  · have a := r (77+(i-957)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (77+(i-957))<18 by omega)] at a
    rw [if_neg (show ¬ (77+(i-957))<62 by omega)] at a
    rw [if_neg (show ¬ (77+(i-957))<68 by omega)] at a
    rw [if_neg (show ¬ (77+(i-957))<71 by omega)] at a
    rw [if_neg (show ¬ (77+(i-957))<73 by omega)] at a
    rw [if_neg (show ¬ (77+(i-957))<77 by omega)] at a
    rw [if_pos (show (77+(i-957))<112 by omega)] at a
    have shift : 957+((77+(i-957))-77)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e992 : i<1061
  · have a := l (880+(i-992)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (880+(i-992))<599 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<709 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<719 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<735 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<739 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<744 by omega)] at a
    rw [if_neg (show ¬ (880+(i-992))<880 by omega)] at a
    rw [if_pos (show (880+(i-992))<949 by omega)] at a
    have shift : 992+((880+(i-992))-880)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1061 : i<1085
  · have a := r (112+(i-1061)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (112+(i-1061))<18 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<62 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<68 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<71 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<73 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<77 by omega)] at a
    rw [if_neg (show ¬ (112+(i-1061))<112 by omega)] at a
    rw [if_pos (show (112+(i-1061))<136 by omega)] at a
    have shift : 1061+((112+(i-1061))-112)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1085 : i<1097
  · have a := l (949+(i-1085)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (949+(i-1085))<599 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<709 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<719 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<735 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<739 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<744 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<880 by omega)] at a
    rw [if_neg (show ¬ (949+(i-1085))<949 by omega)] at a
    rw [if_pos (show (949+(i-1085))<961 by omega)] at a
    have shift : 1085+((949+(i-1085))-949)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1097 : i<1115
  · have a := r (136+(i-1097)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (136+(i-1097))<18 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<62 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<68 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<71 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<73 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<77 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<112 by omega)] at a
    rw [if_neg (show ¬ (136+(i-1097))<136 by omega)] at a
    rw [if_pos (show (136+(i-1097))<154 by omega)] at a
    have shift : 1097+((136+(i-1097))-136)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
