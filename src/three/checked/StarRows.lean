import Saturation
namespace C3Sat
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
abbrev Entry := Nat × Nat × Nat × Nat × List Star
def entries : List Entry := [
(9267043763581407371, 22, 34, 63, [(5, 4, 13, 21), (9, 8, 11, 13), (17, 16, 19, 21), (24, 8, 16, 56)]),
(9267051460162801803, 22, 34, 63, [(5, 4, 13, 21), (9, 8, 11, 13), (17, 16, 19, 21), (24, 8, 16, 56)]),
(13917613168373575819, 0, 25, 43, [(23, 19, 22, 31), (30, 14, 22, 31), (51, 19, 49, 55), (54, 22, 52, 55)]),
(13935032405212844171, 34, 56, 63, [(5, 4, 13, 21), (9, 8, 11, 13), (17, 16, 19, 21), (20, 4, 16, 21)]),
(13953641827953586315, 0, 25, 43, [(23, 19, 22, 31), (30, 14, 22, 31), (45, 37, 44, 61), (60, 44, 52, 61)]),
(13953641827953586315, 25, 36, 43, [(6, 2, 14, 22), (10, 2, 8, 14), (23, 19, 22, 31), (30, 14, 22, 31)]),
(14096562001510969483, 0, 43, 62, [(17, 19, 21, 49), (23, 19, 21, 31), (29, 21, 31, 61), (51, 19, 49, 50)]),
(14096562001510969483, 43, 48, 62, [(6, 2, 4, 14), (10, 2, 8, 14), (23, 19, 21, 31), (29, 21, 31, 61)]),
(14096562001510977675, 0, 43, 62, [(17, 19, 21, 49), (23, 19, 21, 31), (29, 13, 21, 31), (45, 13, 44, 61)]),
(14096562001510977675, 43, 48, 62, [(5, 4, 13, 21), (23, 19, 21, 31), (29, 13, 21, 31), (45, 13, 44, 61)]),
(16223456040148316299, 0, 25, 43, [(23, 19, 22, 31), (30, 14, 22, 31), (51, 19, 49, 55), (54, 22, 52, 55)]),
(16223456040148316299, 25, 36, 43, [(6, 2, 14, 22), (10, 2, 8, 14), (23, 19, 22, 31), (30, 14, 22, 31)])
]
theorem certificates : entries.all (fun (m,x,y,z,l) => refutes m x y z l) = true := by
  decide +kernel
theorem sealed : ∀ e ∈ entries, batch e.1 e.2.1 e.2.2.1 e.2.2.2.1 := by
  rintro ⟨m,x,y,z,l⟩ h
  exact six l (List.all_eq_true.mp certificates _ h)
#print axioms sealed

open C3Rows SnakeCross3PortColor

def recorded (m x y z : Nat) : Prop :=
  ∃ a b c l, (m,a,b,c,l) ∈ entries ∧
    ((x=a ∧ y=b ∧ z=c) ∨ (x=b ∧ y=a ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
     (x=c ∧ y=a ∧ z=b) ∨ (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=b ∧ z=a))

theorem recorded_excluded {m x y z : Nat} (h : recorded m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨a,b,c,l,e,perm⟩ := h
  exact sealed _ e x y z perm

def Rest25 (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → ¬ recorded m x y z → LightExcluded 0 23 m x y z

theorem remaining25 {s : Nat} (rest : Rest25 s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases h : recorded m x y z
  · exact recorded_excluded h
  exact rest m mem x y z mark fit h

theorem lower25 (rest : ∀ s, s ≤ 12 → Rest25 s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining25 (rest s hs))

end C3Sat
