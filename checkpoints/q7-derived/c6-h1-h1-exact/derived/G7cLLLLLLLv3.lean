import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x31010c040719242b18191d0b000e150e0d0b2a0f0d031f18092d0d000d0105100f0c1f161c244c0b001c2c082f040d0b091c010303080d030914110001ca1107194f0503019a0f220d040719242b180a020c22110702080f242b050e050c0201c00b0d040719241912090301a9101211050219041a02250a18191d0f005e05190102110e0220011c02040d0c0f003901c3200418090f2c1d090001b8180601091707010d040406040d00422f0e210f03050a06030612020c0e001804047f019910202f040d08070907190f0001fe0105040510230f101f0a001c042801980304030e301f21780c00018060030b01020b030704270d0207071210003b2103190403031207030e080c002b05c7067a06320600270e8502002707ab020021021b01060308701e09000c01c40180710400300806010501a206000199010504080d037d610900290c9f0201e4040048180718050c181807050c080c00,346)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<1113 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<1411 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1167+(i-1113)) else if i<2030 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1480+(i-1411)) else if i<2280 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2150+(i-2030)) else (Classical.choose c6Fresh) (i-2280)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6137 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6137)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<54 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1113+(i-0)) else if i<69 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1465+(i-54)) else if i<120 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2099+(i-69)) else if i<322 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2400+(i-120)) else 0) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6137, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<2307, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<8444, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<322, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  by_cases e0 : i<1113
  · have a := l (0+(i-0)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_pos (show (0+(i-0))<1113 by omega)] at a
    have shift : 0+((0+(i-0))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1113 : i<1167
  · have a := r (0+(i-1113)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_pos (show (0+(i-1113))<54 by omega)] at a
    have shift : 1113+((0+(i-1113))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1167 : i<1465
  · have a := l (1113+(i-1167)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (1113+(i-1167))<1113 by omega)] at a
    rw [if_pos (show (1113+(i-1167))<1411 by omega)] at a
    have shift : 1167+((1113+(i-1167))-1113)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1465 : i<1480
  · have a := r (54+(i-1465)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (54+(i-1465))<54 by omega)] at a
    rw [if_pos (show (54+(i-1465))<69 by omega)] at a
    have shift : 1465+((54+(i-1465))-54)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1480 : i<2099
  · have a := l (1411+(i-1480)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (1411+(i-1480))<1113 by omega)] at a
    rw [if_neg (show ¬ (1411+(i-1480))<1411 by omega)] at a
    rw [if_pos (show (1411+(i-1480))<2030 by omega)] at a
    have shift : 1480+((1411+(i-1480))-1411)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2099 : i<2150
  · have a := r (69+(i-2099)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (69+(i-2099))<54 by omega)] at a
    rw [if_neg (show ¬ (69+(i-2099))<69 by omega)] at a
    rw [if_pos (show (69+(i-2099))<120 by omega)] at a
    have shift : 2099+((69+(i-2099))-69)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2150 : i<2400
  · have a := l (2030+(i-2150)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (2030+(i-2150))<1113 by omega)] at a
    rw [if_neg (show ¬ (2030+(i-2150))<1411 by omega)] at a
    rw [if_neg (show ¬ (2030+(i-2150))<2030 by omega)] at a
    rw [if_pos (show (2030+(i-2150))<2280 by omega)] at a
    have shift : 2150+((2030+(i-2150))-2030)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2400 : i<2602
  · have a := r (120+(i-2400)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (120+(i-2400))<54 by omega)] at a
    rw [if_neg (show ¬ (120+(i-2400))<69 by omega)] at a
    rw [if_neg (show ¬ (120+(i-2400))<120 by omega)] at a
    rw [if_pos (show (120+(i-2400))<322 by omega)] at a
    have shift : 2400+((120+(i-2400))-120)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
