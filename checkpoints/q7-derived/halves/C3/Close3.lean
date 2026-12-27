import Final3
import Lit3_00
import Lit3_01
import Lit3_02
import Lit3_03
import Lit3_04
import Lit3_05
import Lit3_06
import Lit3_07
import Lit3_08
import Lit3_09
import Lit3_10
import Lit3_11
import Lit3_12
import Lit3_13
import Lit3_14
import Lit3_15
import Lit3_16
import Lit3_17
import Lit3_18
import Lit3_19
import Lit3_20
import Lit3_21
import Lit3_22
import Lit3_23
import Lit3_24
import Lit3_25
import Lit3_26
import Lit3_27
import Lit3_28
import Lit3_29
import Lit3_30
import Lit3_31
import Lit3_32
import Lit3_33
import Lit3_34
import Lit3_35
import Lit3_36
open Q6TwoAxis.Pair26 Cert26.L3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem complete3 : (
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, a+b+c+d = 48 → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a = 13 → c = 13 → False) := by
  apply public3
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun g f => Lit3_00 g f
  · exact fun g f => Lit3_01 g f
  · exact fun g f => Lit3_02 g f
  · exact fun g f => Lit3_03 g f
  · exact fun g f => Lit3_04 g f
  · exact fun g f => Lit3_05 g f
  · exact fun g f => Lit3_06 g f
  · exact fun g f => Lit3_07 g f
  · exact fun g f => Lit3_08 g f
  · exact fun g f => Lit3_09 g f
  · exact fun g f => Lit3_10 g f
  · exact fun g f => Lit3_11 g f
  · exact fun g f => Lit3_12 g f
  · exact fun g f => Lit3_13 g f
  · exact fun g f => Lit3_14 g f
  · exact fun g f => Lit3_15 g f
  · exact fun g f => Lit3_16 g f
  · exact fun g f => Lit3_17 g f
  · exact fun g f => Lit3_18 g f
  · exact fun g f => Lit3_19 g f
  · exact fun g f => Lit3_20 g f
  · exact fun g f => Lit3_21 g f
  · exact fun g f => Lit3_22 g f
  · exact fun g f => Lit3_23 g f
  · exact fun g f => Lit3_24 g f
  · exact fun g f => Lit3_25 g f
  · exact fun g f => Lit3_26 g f
  · exact fun g f => Lit3_27 g f
  · exact fun g f => Lit3_28 g f
  · exact fun g f => Lit3_29 g f
  · exact fun g f => Lit3_30 g f
  · exact fun g f => Lit3_31 g f
  · exact fun g f => Lit3_32 g f
  · exact fun g f => Lit3_33 g f
  · exact fun g f => Lit3_34 g f
  · exact fun g f => Lit3_35 g f
  · exact fun g f => Lit3_36 g f
#print axioms complete3
