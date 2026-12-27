import Residual
import CenterNode
import NodeOne
import ColorFirst
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 24 → a ≤ c →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
section
open SnakeCenter SPP SPL SnakePairPrunedFirst Center24Buckets
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def testPair (p : Nat × Nat) := Joint24.verify p.1 p.2
def testState (s : State) := (endpoints l6 16 s).all known24
theorem exactAssembly (nodes : (pinned24.drop 2).all testState = true)
    (arms : residual.tail.all testPair = true) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  have casesOK : pinned24.all testState = true :=
    Bool.and_eq_true_iff.mpr ⟨node0,Bool.and_eq_true_iff.mpr ⟨node1,nodes⟩⟩
  have pinned24_checked : (endpoints l6 24 (starting l6)).all known24 = true :=
    checked_centers (a:=16) (d:=8) (s:=starting l6) (rows:=pinned24) (pass:=known24) fixed_front
      (fun t ht => List.all_eq_true.mp casesOK t ht)
  have allLive : residual.all (fun p => Joint24.verify p.1 p.2) = true :=
    Bool.and_eq_true_iff.mpr ⟨armTest,arms⟩
  have known_rejected (p : Nat × Nat) (hp : Center24Buckets.known24 p = true) :
      Joint24.verify p.1 p.2 = true := by
    rcases p with ⟨m,t⟩
    change ((Center24Buckets.buckets[t]?).getD []).contains m = true at hp
    have ht : t < Center24Buckets.buckets.size := by
      by_cases h : t < Center24Buckets.buckets.size
      · exact h
      · have hs : Center24Buckets.buckets.size ≤ t := by omega
        rw [Array.getElem?_eq_none hs] at hp
        simp at hp
    have hm : m ∈ (Center24Buckets.buckets[t]?).getD [] :=
      List.contains_iff_mem.mp hp
    have hr : (m,t) ∈ catalogueRows := by
      apply List.mem_flatMap.mpr
      exact ⟨t, List.mem_range.mpr ht, List.mem_map.mpr ⟨m, hm, rfl⟩⟩
    apply Joint24.lift _ (m,t) hr
    intro w hw
    rw [← residual_eq] at hw
    exact List.all_eq_true.mp allLive w hw
  rintro a b c len rfl small ⟨l,m,r,_,_,lo,mo,ro,lm,mr,lr⟩
  apply Joint24.exclude (a:=a) (b:=24) (c:=c) rfl small len
  · intro p hp
    exact known_rejected p (List.all_eq_true.mp pinned24_checked p hp)
  · exact ⟨⟨l,m,r,lo,mo,ro,lm,mr,lr⟩⟩
end
#print axioms exactAssembly
