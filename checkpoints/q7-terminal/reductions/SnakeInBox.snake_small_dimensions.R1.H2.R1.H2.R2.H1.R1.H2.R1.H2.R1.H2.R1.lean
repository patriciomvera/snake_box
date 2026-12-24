import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 25) ∨ (j.val + 1 = i.val ∧ j.val ≠ 25)) →
  ∃ p ∈ ([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177), (9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857), (9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)] : List (Nat × Nat)), ∃ f: (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    (∀ b, p.1.testBit (f b) = true ↔ ∃ i, z i = b) ∧
    ∀ i, p.2.testBit i = true ↔ i=f (z 26) ∨ i=f (z 0) ∨ i=f (z 25)
def H2 : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  let budget := fun m i : Nat => if m.testBit i then 1 else 2
  ∀ p ∈ ([(9236187362892986057, 422212465065985), (9240409358647704673, 140737505132545), (9240409358681257057, 140737488356353), (9308242757874104009, 140737488356353), (9308242757907658441, 140737488355841), (9308242758611384009, 140737488359425), (9308242758812710601, 140737488356353), (9308267738095433417, 2098177), (9308267738096481929, 1153), (9312464753662377057, 140746078289921), (9312486787045272673, 17592186175489), (9312486787547544673, 4503599627371521), (9312486787548593185, 274877907969), (9384734613479373929, 9223374235878031361), (9384735712991000681, 9223372036854777857), (9384806460739304553, 33554497), (9384806460756077673, 8257), (9387352361980814441, 140737505132545), (9387352362249241705, 140737488355361), (9387389771899997921, 8590458881), (9456598883261626049, 72057594037928001), (9456598883278402241, 4398046511169)] : List (Nat × Nat)),
    ∀ (v : Nat → Bool) (a : Nat),
      (∀ i, v i → i < 64) → ((List.range 64).filter v).length = 25 →
      (∀ i, v i → ((adj i).filter v).length ≤ budget p.2 i) →
      (∀ i, v i → budget p.2 i ≤ ((adj i).filter v).length + if i = a then 1 else 0) →
      (∀ i, p.2.testBit i → v i) → (∀ i, v i → (((2^64-1) ^^^ p.1) ||| p.2).testBit i) → False
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 27 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 25) ∨ (j.val + 1 = i.val ∧ j.val ≠ 25)) →
  ∀ p : Nat × Nat, (∃ f: (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    (∀ b, p.1.testBit (f b) = true ↔ ∃ i, z i = b) ∧
    ∀ i, p.2.testBit i = true ↔ i=f (z 26) ∨ i=f (z 0) ∨ i=f (z 25)) →
  ∀ b : Nat, 2 ≤ b ∧ b ≤ 23 →
  ∀ y : Fin 25 → Fin 6 → Bool, Function.Injective y →
  (∀ i j, edge (y i) (y j) ↔ (i.val+1=j.val ∧ i.val ≠ b) ∨ (j.val+1=i.val ∧ j.val ≠ b)) →
  (∀ i j, z i = y j ↔ (i.val = 26 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = b) ∨ (i.val = 25 ∧ j.val = b+1)) →
  ¬ (
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  let budget := fun m i : Nat => if m.testBit i then 1 else 2
    ∀ (v : Nat → Bool) (a : Nat),
      (∀ i, v i → i < 64) → ((List.range 64).filter v).length = 25 →
      (∀ i, v i → ((adj i).filter v).length ≤ budget p.2 i) →
      (∀ i, v i → budget p.2 i ≤ ((adj i).filter v).length + if i = a then 1 else 0) →
      (∀ i, p.2.testBit i → v i) → (∀ i, v i → (((2^64-1) ^^^ p.1) ||| p.2).testBit i) → False
)
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  let edge6 := fun x y : Fin 6 → Bool => ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  intro cl cuts connect s q inj rel _ a b c d sum lo _ shape len _ _ ha _
  subst a
  have hc : c = 25 := by omega
  subst c
  change ∀ i j, ((s i = s j ∧ edge6 (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val at rel
  have col (i : Fin 52) : s i = true ↔ (1 ≤ i.val ∧ i.val ≤ b+1) ∨ b+28 ≤ i.val := by
    have h := congrArg (fun l : List Bool => l[i.val]?) shape
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,
      List.length_replicate,List.getElem?_replicate] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> first | omega | (rw [h]; simp <;> omega)
  let p (i : Fin 27) : Fin 52 := if i.val < 26 then ⟨i.val+b+2,by omega⟩ else 0
  let t (i : Fin 25) : Fin 52 := if i.val ≤ b then ⟨i.val+1,by omega⟩ else ⟨i.val+27,by omega⟩
  have a (i) : s (p i) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,col]; unfold p; split <;> simp <;> omega
  have c (i) : s (t i) = true := by
    rw [col]; unfold t; split <;> simp <;> omega
  have heavy : Function.Injective (q ∘ p) ∧ ∀ i j, edge6 ((q ∘ p) i) ((q ∘ p) j) ↔ (i.val+1=j.val ∧ i.val ≠ 25) ∨ (j.val+1=i.val ∧ j.val ≠ 25) := by
    constructor
    · intro i j h
      have e := inj (p i) (p j) (by rw [a,a]) h
      unfold p at e
      split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
    · intro i j
      have e := rel (p i) (p j)
      simp only [a,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
      simp only [Function.comp_apply,e]
      unfold p; split_ifs <;> simp <;> omega
  obtain ⟨pair,mem,inc⟩ := cl _ heavy.1 heavy.2
  refine connect _ heavy.1 heavy.2 pair inc b (by omega) (q ∘ t) ?_ ?_ ?_ (cuts pair mem)
  · intro i j h
    have e := inj (t i) (t j) (by rw [c,c]) h
    unfold t at e; split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
  · intro i j
    have e := rel (t i) (t j)
    simp only [c,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
    change edge6 (q (t i)) (q (t j)) ↔ _ at e
    change edge6 (q (t i)) (q (t j)) ↔ _
    rw [e]
    unfold t; split_ifs <;> simp <;> omega
  · intro i j
    have e := rel (p i) (t j)
    simp [a,c] at e
    simp only [Function.comp_apply,e]
    unfold p t; split_ifs <;> simp <;> omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
