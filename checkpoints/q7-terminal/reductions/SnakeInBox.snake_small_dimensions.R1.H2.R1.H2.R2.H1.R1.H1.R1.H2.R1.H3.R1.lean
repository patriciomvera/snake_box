import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0) →
  ∃ h ∈ ([13878729919447748747, 11640448600690184331, 13882094425029526667, 14059830324736848075, 15099456244289684619, 13946279653250748555, 13946281851738181771, 14059829242421604555, 9917834937763153035, 6416268772469163147, 13953571614366942347, 13946323616000159883, 13878737616029143179, 11640447621437640843, 11640446539105882251] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ¬ (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0) →
  ∃ h ∈ ([13878729919447748747, 11640448600690184331, 13882094425029526667, 14059830324736848075, 15099456244289684619, 13946279653250748555, 13946281851738181771, 14059829242421604555, 9917834937763153035, 6416268772469163147, 13953571614366942347, 13946323616000159883, 13878737616029143179, 11640447621437640843, 11640446539105882251] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ 23) ∨ (j.val+1=i.val ∧ j.val ≠ 23)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = 23) ∨ (i.val = 27 ∧ j.val = 23+1)) →
  ¬ ∃ h ∈ ([13878729919447748747, 11640448600690184331, 13882094425029526667, 14059830324736848075, 15099456244289684619, 13946279653250748555, 13946281851738181771, 14059829242421604555] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ z : Fin 28 → Fin 6 → Bool, Function.Injective z →
    (∀ i j, edge (z i) (z j) ↔
      (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)) →
  ∀ y : Fin 24 → Fin 6 → Bool, Function.Injective y →
    (∀ i j, edge (y i) (y j) ↔
      (i.val+1=j.val ∧ i.val ≠ 23) ∨ (j.val+1=i.val ∧ j.val ≠ 23)) →
    (∀ i j, z i = y j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = 23) ∨ (i.val = 27 ∧ j.val = 23+1)) →
  ¬ ∃ h ∈ ([9917834937763153035, 6416268772469163147, 13953571614366942347, 13946323616000159883, 13878737616029143179, 11640447621437640843, 11640446539105882251] : List Nat), ∃ f : (Fin 6 → Bool) → Nat,
    (∀ i, f i < 64) ∧ Function.Injective f ∧
    (∀ i j, f j ∈ [f i ^^^ 1,f i ^^^ 2,f i ^^^ 4,f i ^^^ 8,f i ^^^ 16,f i ^^^ 32] ↔ edge i j) ∧
    ∀ a, Nat.testBit h (f a) = true ↔ ∃ i, z i = a
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro h0 hp left right a b c sum hb ha
  subst a b
  have hc : c = 13 := by omega
  subst c
  rintro ⟨l,m,r,_,_,hl,hm,hr,lm,mr,sep⟩
  let edge := fun x y : Fin 6 → Bool => ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  change Function.Injective l ∧ ∀ i j, edge (l i) (l j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val at hl
  change Function.Injective r ∧ ∀ i j, edge (r i) (r j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val at hr
  change Function.Injective m ∧ ∀ i j, edge (m i) (m j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val at hm
  let seq := fun i j : Fin 28 => (i.val + 1 = j.val ∧ i.val ≠ 13) ∨ (j.val + 1 = i.val ∧ j.val ≠ 13)
  let z := fun i : Fin 28 => if h : i.val ≤ 13 then l ⟨i.val,by omega⟩ else r ⟨i.val-14,by omega⟩
  have hz : Function.Injective z ∧ ∀ i j, edge (z i) (z j) ↔ seq i j := by
    have both (i j : Fin 28) : (z i = z j → i = j) ∧ (edge (z i) (z j) ↔ seq i j) := by
      dsimp only [z,seq]
      split_ifs
      · rw [hl.2]; refine ⟨fun e => Fin.ext (congrArg (@Fin.val 14) (hl.1 e)),?_⟩; dsimp; omega
      · have e := sep ⟨i.val,by omega⟩ ⟨j.val-14,by omega⟩
        exact ⟨fun t => False.elim (e.1 t),iff_of_false e.2 (by omega)⟩
      · have e := sep ⟨j.val,by omega⟩ ⟨i.val-14,by omega⟩
        refine ⟨fun t => False.elim (e.1 t.symm),iff_of_false ?_ (by omega)⟩
        rintro ⟨a,n,t⟩
        exact e.2 ⟨a,n.symm,fun j ne => (t j ne).symm⟩
      · rw [hr.2]
        exact ⟨fun e => by have := congrArg Fin.val (hr.1 e); dsimp at this; omega,by dsimp; omega⟩
    exact ⟨fun {i j} => (both i j).1,fun i j => (both i j).2⟩
  have ey : ∀ i j, edge (m i) (m j) ↔
      (i.val+1=j.val ∧ i.val ≠ 23) ∨ (j.val+1=i.val ∧ j.val ≠ 23) := by
    intro i j
    rw [hm.2]; omega
  have meet : ∀ i j, z i = m j ↔ (i.val = 13 ∧ j.val = 0) ∨
      (i.val = 14 ∧ j.val = 23) ∨ (i.val = 27 ∧ j.val = 23+1) := by
    intro i j
    unfold z
    split
    · rw [lm]; dsimp; omega
    · rw [eq_comm,mr]; dsimp; omega
  have ex := Classical.byCases (p := (∃ a : Fin 6, (∑ i : Fin 27, if i.val ≠ 13 ∧ z i.castSucc a ≠ z i.succ a then (1:ℤ) else 0) = 0)) (h0 z hz.1 hz.2) (hp z hz.1 hz.2)
  obtain ⟨h,u,f,t⟩ := ex
  change h ∈ ([13878729919447748747, 11640448600690184331, 13882094425029526667, 14059830324736848075, 15099456244289684619, 13946279653250748555, 13946281851738181771, 14059829242421604555] : List Nat) ++ [9917834937763153035, 6416268772469163147, 13953571614366942347, 13946323616000159883, 13878737616029143179, 11640447621437640843, 11640446539105882251] at u
  rcases List.mem_append.mp u with e|e
  · exact left z hz.1 hz.2 m hm.1 ey meet ⟨h,e,f,t⟩
  · exact right z hz.1 hz.2 m hm.1 ey meet ⟨h,e,f,t⟩
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
