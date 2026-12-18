import StarTree
namespace C3Sat
open C3Rows SnakeCross3PortColor
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000
abbrev TreeEntry := Nat × Nat × Nat × Nat × Tree
def trees : List TreeEntry := [
(9267043763581407371, 0, 22, 63, (.cut 56 58 60 24 .leaf (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))) (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))) (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))))),
(9267043901020360843, 0, 22, 45, (.cut 58 56 59 62 (.cut 43 11 35 59 (.cut 56 57 60 24 .leaf (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(9267043901020360843, 0, 22, 63, (.cut 5 37 21 13 (.cut 56 58 60 24 .leaf (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf)),
(9267051460162801803, 0, 22, 63, (.cut 56 40 58 60 .leaf (.cut 56 58 60 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf))) (.cut 56 40 60 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf)) (.cut 44 40 46 60 .leaf (.cut 21 5 17 53 .leaf .leaf .leaf .leaf) (.cut 21 5 17 53 .leaf .leaf .leaf .leaf) (.cut 21 5 17 53 .leaf .leaf .leaf .leaf))) (.cut 56 40 58 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 58 57 .leaf .leaf .leaf .leaf) (.cut 56 40 58 57 .leaf .leaf .leaf .leaf) (.cut 56 40 58 57 .leaf .leaf .leaf .leaf))))),
(9267051597601755275, 0, 22, 45, (.cut 58 56 62 59 (.cut 56 57 60 24 .leaf (.cut 21 17 5 53 .leaf (.cut 56 60 24 40 .leaf .leaf .leaf .leaf) (.cut 56 60 24 40 .leaf .leaf .leaf .leaf) (.cut 56 60 24 40 .leaf .leaf .leaf .leaf)) (.cut 21 17 5 53 .leaf (.cut 56 57 24 40 .leaf .leaf .leaf .leaf) (.cut 56 57 24 40 .leaf .leaf .leaf .leaf) (.cut 56 57 24 40 .leaf .leaf .leaf .leaf)) (.cut 56 57 60 40 .leaf (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf)),
(9267051597601755275, 0, 22, 63, (.cut 56 40 58 60 .leaf (.cut 5 37 21 13 (.cut 56 58 60 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) (.cut 5 37 21 13 (.cut 56 40 60 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) (.cut 5 37 21 13 (.cut 56 40 58 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf))),
(13878729764828926091, 0, 22, 42, (.cut 61 57 60 53 (.cut 39 35 38 47 .leaf (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13878737461410320523, 0, 22, 42, (.cut 61 57 60 53 (.cut 39 35 38 47 .leaf (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13946246667901915275, 0, 22, 37, (.cut 41 43 9 57 (.cut 59 43 57 58 (.cut 11 43 9 10 (.cut 60 44 61 52 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(13946246667901915275, 0, 37, 62, (.cut 41 43 9 57 (.cut 11 43 9 10 (.cut 21 23 17 20 (.cut 43 59 35 47 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(13917613168373575819, 0, 25, 63, (.cut 51 35 19 49 (.cut 22 6 23 30 .leaf (.cut 10 42 14 11 (.cut 22 23 30 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 14 42 11 (.cut 22 6 30 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 42 14 11 (.cut 22 6 23 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13935032405212844171, 0, 56, 63, (.cut 36 38 44 52 (.cut 21 5 17 20 .leaf (.cut 51 19 35 50 (.cut 21 17 20 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 51 35 19 50 (.cut 21 5 20 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 51 19 35 50 (.cut 21 5 17 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf))
]
theorem trees_verified : trees.all (fun (m,x,y,z,l) => verify x y z l m) = true := by
  decide +kernel

theorem trees_sealed : ∀ e ∈ trees, batch e.1 e.2.1 e.2.2.1 e.2.2.2.1 := by
  rintro ⟨m,x,y,z,l⟩ h
  exact treeSix l (List.all_eq_true.mp trees_verified _ h)

def treeRecorded (m x y z : Nat) : Prop :=
  ∃ a b c l, (m,a,b,c,l) ∈ trees ∧
    ((x=a ∧ y=b ∧ z=c) ∨ (x=b ∧ y=a ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
     (x=c ∧ y=a ∧ z=b) ∨ (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=b ∧ z=a))

theorem treeRecorded_excluded {m x y z : Nat} (h : treeRecorded m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨a,b,c,l,e,perm⟩ := h
  exact trees_sealed _ e x y z perm

def AfterTrees (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → ¬ recorded m x y z → ¬ treeRecorded m x y z → LightExcluded 0 23 m x y z

theorem afterTrees {s : Nat} (rest : AfterTrees s) : Rest25 s := by
  intro m mem x y z mark fit prev
  by_cases h : treeRecorded m x y z
  · exact treeRecorded_excluded h
  exact rest m mem x y z mark fit prev h

theorem lowerAfterTrees (rest : ∀ s, s ≤ 12 → AfterTrees s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower25 (fun s hs => afterTrees (rest s hs))

end C3Sat
