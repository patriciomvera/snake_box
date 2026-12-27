import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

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
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11], has n → False

def H2 : Prop :=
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
  has 0 → has 40 → has 48 → ∀ n ∈ [25, 33], has n → False

def H3 : Prop :=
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
  has 0 → has 40 → has 48 →
  ∃ q' : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → q' i = q' j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (let has' := fun n : Nat => ∃ i j, s i ≠ s j ∧
       q' i = (fun h : Fin 6 => n.testBit h.val) ∧ q' j = (fun h : Fin 6 => n.testBit h.val)
     has' 0 ∧ has' 40 ∧ has' 48 ∧ ∃ n ∈ [7, 9, 11, 25, 33], has' n)

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2
  intro edge s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  obtain ⟨q2,inj2,adj2,p02,p402,p482,m,hm,pm⟩ := h3 s q inj adj a b c d e f g sum hb hc hd he hf shape p0 p40 p48
  have split : m ∈ [7, 9, 11] ∨ m ∈ [25, 33] := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using hm
  rcases split with hl|hr
  · exact h1 s q2 inj2 adj2 a b c d e f g sum hb hc hd he hf shape p02 p402 p482 m hl pm
  · exact h2 s q2 inj2 adj2 a b c d e f g sum hb hc hd he hf shape p02 p402 p482 m hr pm

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
