import Final2
import Lit2_00
import Lit2_01
import Lit2_02
import Lit2_03
import Lit2_04
import Lit2_05
import Lit2_06
import Lit2_07
import Lit2_08
import Lit2_09
import Lit2_10
import Lit2_11
import Lit2_12
import Lit2_13
import Lit2_14
import Lit2_15
import Lit2_16
import Lit2_17
import Lit2_18
import Lit2_19
import Lit2_20
import Lit2_21
import Lit2_22
import Lit2_23
import Lit2_24
import Lit2_25
import Lit2_26
import Lit2_27
import Lit2_28
import Lit2_29
import Lit2_30
import Lit2_31
import Lit2_32
import Lit2_33
import Lit2_34
import Lit2_35
import Lit2_36
import Lit2_37
import Lit2_38
import Lit2_39
import Lit2_40
import Lit2_41
import Lit2_42
import Lit2_43
import Lit2_44
import Lit2_45
import Lit2_46
import Lit2_47
import Lit2_48
import Lit2_49
import Lit2_50
import Lit2_51
import Lit2_52
import Lit2_53
import Lit2_54
import Lit2_55
import Lit2_56
import Lit2_57
import Lit2_58
import Lit2_59
import Lit2_60
import Lit2_61
import Lit2_62
import Lit2_63
import Lit2_64
import Lit2_65
import Lit2_66
open Q6TwoAxis.Pair26 Cert26.L2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem complete2 : (
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 13 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))) := by
  apply public2
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun g f => Lit2_00 g f
  · exact fun g f => Lit2_01 g f
  · exact fun g f => Lit2_02 g f
  · exact fun g f => Lit2_03 g f
  · exact fun g f => Lit2_04 g f
  · exact fun g f => Lit2_05 g f
  · exact fun g f => Lit2_06 g f
  · exact fun g f => Lit2_07 g f
  · exact fun g f => Lit2_08 g f
  · exact fun g f => Lit2_09 g f
  · exact fun g f => Lit2_10 g f
  · exact fun g f => Lit2_11 g f
  · exact fun g f => Lit2_12 g f
  · exact fun g f => Lit2_13 g f
  · exact fun g f => Lit2_14 g f
  · exact fun g f => Lit2_15 g f
  · exact fun g f => Lit2_16 g f
  · exact fun g f => Lit2_17 g f
  · exact fun g f => Lit2_18 g f
  · exact fun g f => Lit2_19 g f
  · exact fun g f => Lit2_20 g f
  · exact fun g f => Lit2_21 g f
  · exact fun g f => Lit2_22 g f
  · exact fun g f => Lit2_23 g f
  · exact fun g f => Lit2_24 g f
  · exact fun g f => Lit2_25 g f
  · exact fun g f => Lit2_26 g f
  · exact fun g f => Lit2_27 g f
  · exact fun g f => Lit2_28 g f
  · exact fun g f => Lit2_29 g f
  · exact fun g f => Lit2_30 g f
  · exact fun g f => Lit2_31 g f
  · exact fun g f => Lit2_32 g f
  · exact fun g f => Lit2_33 g f
  · exact fun g f => Lit2_34 g f
  · exact fun g f => Lit2_35 g f
  · exact fun g f => Lit2_36 g f
  · exact fun g f => Lit2_37 g f
  · exact fun g f => Lit2_38 g f
  · exact fun g f => Lit2_39 g f
  · exact fun g f => Lit2_40 g f
  · exact fun g f => Lit2_41 g f
  · exact fun g f => Lit2_42 g f
  · exact fun g f => Lit2_43 g f
  · exact fun g f => Lit2_44 g f
  · exact fun g f => Lit2_45 g f
  · exact fun g f => Lit2_46 g f
  · exact fun g f => Lit2_47 g f
  · exact fun g f => Lit2_48 g f
  · exact fun g f => Lit2_49 g f
  · exact fun g f => Lit2_50 g f
  · exact fun g f => Lit2_51 g f
  · exact fun g f => Lit2_52 g f
  · exact fun g f => Lit2_53 g f
  · exact fun g f => Lit2_54 g f
  · exact fun g f => Lit2_55 g f
  · exact fun g f => Lit2_56 g f
  · exact fun g f => Lit2_57 g f
  · exact fun g f => Lit2_58 g f
  · exact fun g f => Lit2_59 g f
  · exact fun g f => Lit2_60 g f
  · exact fun g f => Lit2_61 g f
  · exact fun g f => Lit2_62 g f
  · exact fun g f => Lit2_63 g f
  · exact fun g f => Lit2_64 g f
  · exact fun g f => Lit2_65 g f
  · exact fun g f => Lit2_66 g f
#print axioms complete2
