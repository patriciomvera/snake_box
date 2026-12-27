import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∃ h ∈ ([6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075, 9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555, 11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∀ b : Nat, 2 ≤ b → b < 23 → ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ b) ∨ (j.val+1=i.val ∧ j.val ≠ b)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)) →
  ¬ ∃ h ∈ ([6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∀ b : Nat, 2 ≤ b → b < 23 → ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ b) ∨ (j.val+1=i.val ∧ j.val ≠ b)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)) →
  ¬ ∃ h ∈ ([9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∀ b : Nat, 2 ≤ b → b < 23 → ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ b) ∨ (j.val+1=i.val ∧ j.val ≠ b)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)) →
  ¬ ∃ h ∈ ([11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H3 := by
  intro classif left mid right s q inj rel _ a b c d sum lo _ shape ha hc
  subst a c
  let edge6 := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let seq := fun i j : Fin 28 => (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)
  let along := fun i j : Fin 24 => (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
  let touch := fun (i : Fin 28) (j : Fin 24) => (i.val = 13 ∧ j.val = 0) ∨ (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)
  change ∀ i j, ((s i = s j ∧ edge6 (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val at rel
  have col (i : Fin 52) : s i = true ↔ (14 ≤ i.val ∧ i.val ≤ b+14) ∨ b+29 ≤ i.val := by
    have h := congrArg (fun l : List Bool => l[i.val]?) shape
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,
      List.length_replicate,List.getElem?_replicate] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> first | omega | (rw [h]; simp <;> omega)
  let p (i : Fin 28) : Fin 52 := if i.val < 14 then ⟨i.val,by omega⟩ else ⟨i.val+b+1,by omega⟩
  let t (i : Fin 24) : Fin 52 := if i.val ≤ b then ⟨i.val+14,by omega⟩ else ⟨i.val+28,by omega⟩
  have a (i) : s (p i) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,col]; unfold p; split <;> simp <;> omega
  have c (i) : s (t i) = true := by
    rw [col]; unfold t; split <;> simp <;> omega
  have heavy : Function.Injective (q ∘ p) ∧ ∀ i j, edge6 ((q ∘ p) i) ((q ∘ p) j) ↔ seq i j := by
    constructor
    · intro i j h
      have e := inj (p i) (p j) (by rw [a,a]) h
      unfold p at e
      split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
    · intro i j
      have e := rel (p i) (p j)
      simp only [a,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
      simp only [Function.comp_apply,e,seq]
      unfold p; split_ifs <;> simp <;> omega
  suffices light : Function.Injective (q ∘ t) ∧ (∀ i j, edge6 ((q ∘ t) i) ((q ∘ t) j) ↔ along i j) ∧
      (∀ i j, (q ∘ p) i = (q ∘ t) j ↔ touch i j) by
    obtain ⟨h,e,f,g⟩ := classif _ heavy.1 heavy.2
    change h ∈ ([6416268772469163147, 11640446539105882251, 11640447621437640843, 13878729919447748747, 14059830324736848075] : List Nat) ++ [9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555] ++ [11640448600690184331, 13882094425029526667, 13946281851738181771, 13946323616000159883, 15099456244289684619] at e
    rw [List.mem_append,List.mem_append] at e
    rcases e with (e|e)|e
    · exact left _ heavy.1 heavy.2 b lo (by omega) _ light.1 light.2.1 light.2.2 ⟨h,e,f,g⟩
    · exact mid _ heavy.1 heavy.2 b lo (by omega) _ light.1 light.2.1 light.2.2 ⟨h,e,f,g⟩
    · exact right _ heavy.1 heavy.2 b lo (by omega) _ light.1 light.2.1 light.2.2 ⟨h,e,f,g⟩
  refine ⟨?_,?_,?_⟩
  · intro i j h
    have e := inj (t i) (t j) (by rw [c,c]) h
    unfold t at e; split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
  · intro i j
    have e := rel (t i) (t j)
    simp only [c,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
    simp only [Function.comp_apply,e,along]
    unfold t; split_ifs <;> simp <;> omega
  · intro i j
    have e := rel (p i) (t j)
    simp [a,c] at e
    simp only [Function.comp_apply,e,touch]
    unfold p t; split_ifs <;> simp <;> omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1
