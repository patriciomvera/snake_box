import Siblings
import Branch0
import Branch1
import Branch2
import Branch3
import Branch4
import Branch5

namespace C3Stem
open C3Rows C3Joint C3Extra C3Sat SnakeCross3PortColor

def groups := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5

theorem groups_cover : groups.map Prod.fst = masks20 := by decide +kernel

theorem groups_checked : groups.all (fun (m,d) => accepted m d) = true := by
  simp only [groups,List.all_append,group0_checked,group1_checked,group2_checked,
    group3_checked,group4_checked,group5_checked,Bool.and_self]

theorem sibling_closed {s m x y z : Nat} (hm : m ∈ masks20) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rw [←groups_cover] at hm
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact applyCheck (d:=d) (List.all_eq_true.mp groups_checked (a,d) h) mark

theorem parent_closed {m x y z : Nat} (hm : m ∈ parentMasks) (mark : Marked 25 12 m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases parent_covered hm with h|h
  · exact stem12_closed h mark
  · exact sibling_closed h mark

def bank := scope ++ masks20 ++ [mask25]
theorem bank_size : bank.length = 42 ∧ bank.Nodup := by decide +kernel

theorem bank_closed {s m x y z : Nat} (hm : m ∈ bank) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  simp only [bank,List.mem_append,List.mem_singleton] at hm
  rcases hm with (h|h)|rfl
  · exact local_exclusion h mark
  · exact sibling_closed h mark
  · exact mask000_closed mark

def Outside25 (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, m ∉ bank → ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → LightExcluded 0 23 m x y z

theorem remaining25_of_outside {s : Nat} (outside : Outside25 s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases hm : m ∈ bank
  · exact bank_closed hm mark
  exact outside m mem hm x y z mark fit

theorem lower25_of_outside (rest : ∀ s, s ≤ 12 → Outside25 s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining25_of_outside (rest s hs))
end C3Stem
