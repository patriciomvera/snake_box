import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x9250d0304060402020c0a020c093f040b171a130015020c020d03010d021107020c035514020c0e130015020c020d03010d021107020c47270c0a041200181804121a01a70180710800,74)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<39 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) ((fun i : Nat => if i<5 then 0+(i-0) else if i<18 then 18+(i-5) else if i<23 then 62+(i-18) else if i<24 then 68+(i-23) else if i<25 then 73+(i-24) else if i<31 then 77+(i-25) else if i<36 then 112+(i-31) else if i<39 then 136+(i-36) else 0) i) else (Classical.choose c6Fresh) (i-39)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<7115 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-7115)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) ((fun i : Nat => if i<13 then 5+(i-0) else if i<44 then 31+(i-13) else if i<45 then 67+(i-44) else if i<49 then 69+(i-45) else if i<52 then 74+(i-49) else if i<81 then 83+(i-52) else if i<100 then 117+(i-81) else if i<115 then 139+(i-100) else 0) i)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<43, T (if i<39 then x ((fun i : Nat => if i<5 then 0+(i-0) else if i<18 then 18+(i-5) else if i<23 then 62+(i-18) else if i<24 then 68+(i-23) else if i<25 then 73+(i-24) else if i<31 then 77+(i-25) else if i<36 then 112+(i-31) else if i<39 then 136+(i-36) else 0) i) else y (i-39)))
    (r : ∀ i<115, T (x ((fun i : Nat => if i<13 then 5+(i-0) else if i<44 then 31+(i-13) else if i<45 then 67+(i-44) else if i<49 then 69+(i-45) else if i<52 then 74+(i-49) else if i<81 then 83+(i-52) else if i<100 then 117+(i-81) else if i<115 then 139+(i-100) else 0) i))) : ∀ i<154, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<5 then 0+(i-0) else if i<18 then 18+(i-5) else if i<23 then 62+(i-18) else if i<24 then 68+(i-23) else if i<25 then 73+(i-24) else if i<31 then 77+(i-25) else if i<36 then 112+(i-31) else if i<39 then 136+(i-36) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<13 then 5+(i-0) else if i<44 then 31+(i-13) else if i<45 then 67+(i-44) else if i<49 then 69+(i-45) else if i<52 then 74+(i-49) else if i<81 then 83+(i-52) else if i<100 then 117+(i-81) else if i<115 then 139+(i-100) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<5 then 0+(i-0) else if i<18 then 39+(i-5) else if i<31 then 5+(i-18) else if i<62 then 52+(i-31) else if i<67 then 18+(i-62) else if i<68 then 83+(i-67) else if i<69 then 23+(i-68) else if i<73 then 84+(i-69) else if i<74 then 24+(i-73) else if i<77 then 88+(i-74) else if i<83 then 25+(i-77) else if i<112 then 91+(i-83) else if i<117 then 31+(i-112) else if i<136 then 120+(i-117) else if i<139 then 36+(i-136) else if i<154 then 139+(i-139) else 0)
  have checked : ∀ j : Fin 154, if ix j.val<39 then ix j.val<43 ∧ lp (ix j.val)=j.val else ix j.val-39<115 ∧ rp (ix j.val-39)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<39 then ix i<43 ∧ lp (ix i)=i else ix i-39<115 ∧ rp (ix i-39)=i) at d
  by_cases e : ix i<39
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
theorem composeRefs (T : Nat → Prop) (src x y u v w : Nat → Nat)
    (eu : u = (fun i : Nat => if i<39 then x ((fun i : Nat => if i<5 then 0+(i-0) else if i<18 then 18+(i-5) else if i<23 then 62+(i-18) else if i<24 then 68+(i-23) else if i<25 then 73+(i-24) else if i<31 then 77+(i-25) else if i<36 then 112+(i-31) else if i<39 then 136+(i-36) else 0) i) else y (i-39)))
    (ev : v = (fun i : Nat => if i<7115 then src i else u (i-7115)))
    (ew : w = (fun i : Nat => x ((fun i : Nat => if i<13 then 5+(i-0) else if i<44 then 31+(i-13) else if i<45 then 67+(i-44) else if i<49 then 69+(i-45) else if i<52 then 74+(i-49) else if i<81 then 83+(i-52) else if i<100 then 117+(i-81) else if i<115 then 139+(i-100) else 0) i)))
    (a : (∀ j<7115, T (src j)) → ∀ i<43, T (u i))
    (b : (∀ j<7158, T (v j)) → ∀ i<115, T (w i))
    (hf : ∀ i<7115, T (src i)) : ∀ i<154, T (x i) := by
  have l := a hf
  have r := b (appendValid T src u v 7115 43 ev hf l)
  subst u
  subst w
  exact gather T x y l r
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7115, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<43, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7158, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<115, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  exact composeRefs (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail)
    (Classical.choose c6Fresh) (Classical.choose c6Left) (Classical.choose c6Right) (Classical.choose c6Tail)
    (Classical.choose_spec c6Left) (Classical.choose_spec c6Right) (Classical.choose_spec c6Tail)
    (h1 f) (h2 f) hf

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
