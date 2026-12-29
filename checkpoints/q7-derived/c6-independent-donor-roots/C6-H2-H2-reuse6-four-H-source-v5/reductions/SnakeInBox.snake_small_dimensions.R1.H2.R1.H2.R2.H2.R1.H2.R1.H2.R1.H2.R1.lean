import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [7, 21], has n → ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,n] : List Nat) ⊆ d
def H2 : Prop :=
¬ ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d
def H3 : Prop :=
¬ ∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,21] : List Nat) ⊆ d
def H4 : Prop := (let edge := fun x y : Fin 6 → Bool => ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j=y j; ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool), (∀ i j, s i=s j → q i=q j → i=j) → (∀ i j, ((s i=s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i=q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val) → ∀ a b c d e f g: Nat, a+b+c+d+e+f+g=45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f → List.ofFn s=List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false → let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i=u ∧ q j=u; let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x; let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w; ¬triangle → let has := fun n: Nat => ∃ i j, s i ≠ s j ∧ q i=(fun h : Fin 6 => n.testBit h.val) ∧ q j=(fun h : Fin 6 => n.testBit h.val); has 0 → has 12 → has 48 → ∀ n ∈ [7,21], has n → False) → (let edge := fun x y : Fin 6 → Bool => ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j=y j; ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool), (∀ i j, s i=s j → q i=q j → i=j) → (∀ i j, ((s i=s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i=q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val) → ∀ a b c d e f g: Nat, a+b+c+d+e+f+g=45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f → List.ofFn s=List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false → let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i=u ∧ q j=u; let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x; let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w; ¬triangle → let has := fun n: Nat => ∃ i j, s i ≠ s j ∧ q i=(fun h : Fin 6 => n.testBit h.val) ∧ q j=(fun h : Fin 6 => n.testBit h.val); has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,31,60,61,63], has n → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro project r7 r21 reuse
  apply reuse
  intro s q inj adj a b c d e f g sum b2 c2 d2 e2 f2 shape port near tri nt has p0 p12 p48 n hn pn
  have j := project s q inj adj a b c d e f g sum b2 c2 d2 e2 f2 shape p0 p12 p48 n hn pn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact r7 j
  · exact r21 j
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
