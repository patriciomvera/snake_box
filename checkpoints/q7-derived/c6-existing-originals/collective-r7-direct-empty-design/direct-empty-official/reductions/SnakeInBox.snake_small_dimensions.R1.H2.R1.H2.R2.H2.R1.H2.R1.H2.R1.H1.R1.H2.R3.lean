import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R3
private theorem tail : ∀ (f : Nat → Prop), (∀ c∈([[-20,23,-52,-63],[74,75],[-82,-86,-90],[22,86],[23,87],[26,90],[56,120],[42,106],[63,127],[-20,-51,-52],[-20,-50,-52],[-59,-63],[62,126],[-23,-31,-63],[-34,-42],[-104,-120],[-63,-64],[-75,-83],[-56,-64],[-16,-32],[20,83,116],[-50,-52,-56],[-51,-52,-56],[-22,-54,-56],[56,116,-120,-127],[-23,54,-56,-63,120],[75,-106],[20,82,116],[-107,-120,-127],[78,-82,-90,104],[70,-120],[32,94,-127],[75,107],[-10,-74],[50,51,-61,-62,-63],[-20,-52,120],[16,-22,34,-42,-56,64],[-70,75,90],[-26,43,120],[-78,-83,104],[20,-87,116],[20,-94,116],[64,-120,-127],[-120,-126],[31,55,59,61,64,127,191],[-20,-23,50,-55,-62,-120,127],[-20,-23,-62,126,127,188],[43,90,-127],[52],[-116],[-43,64,75,127],[10,16,-23,34,-42,-43,50,51,-56,64,106,120]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → (∀ c∈([[-188,-191]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → False := by
  classical
  intro f hl hr
  have p6081009 : (f 20 → ¬f 23 → f 52 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([-20,23,-52,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change f 23 at hv
      exact u1 hv
    · change ¬f 52 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
  have p6092438 : (¬f 74 → ¬f 75 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([74,75] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 74 at hv
      exact u0 hv
    · change f 75 at hv
      exact u1 hv
  have p6092440 : (f 82 → f 86 → f 90 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-82,-86,-90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 82 at hv
      exact hv u0
    · change ¬f 86 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
  have p6092442 : (¬f 22 → ¬f 86 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([22,86] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 22 at hv
      exact u0 hv
    · change f 86 at hv
      exact u1 hv
  have p6092444 : (¬f 23 → ¬f 87 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([23,87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 23 at hv
      exact u0 hv
    · change f 87 at hv
      exact u1 hv
  have p6092446 : (¬f 26 → ¬f 90 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([26,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 26 at hv
      exact u0 hv
    · change f 90 at hv
      exact u1 hv
  have p6092448 : (¬f 56 → ¬f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([56,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 120 at hv
      exact u1 hv
  have p6092450 : (¬f 42 → ¬f 106 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([42,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 42 at hv
      exact u0 hv
    · change f 106 at hv
      exact u1 hv
  have p6092451 : (¬f 63 → ¬f 127 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([63,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 63 at hv
      exact u0 hv
    · change f 127 at hv
      exact u1 hv
  have p6092452 : (f 20 → f 51 → f 52 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-20,-51,-52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 51 at hv
      exact hv u1
    · change ¬f 52 at hv
      exact hv u2
  have p6092453 : (f 20 → f 50 → f 52 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-20,-50,-52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 50 at hv
      exact hv u1
    · change ¬f 52 at hv
      exact hv u2
  have p6092459 : (f 59 → f 63 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-59,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 59 at hv
      exact hv u0
    · change ¬f 63 at hv
      exact hv u1
  have p6092463 : (¬f 62 → ¬f 126 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([62,126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 62 at hv
      exact u0 hv
    · change f 126 at hv
      exact u1 hv
  have p6092466 : (f 23 → f 31 → f 63 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-23,-31,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change ¬f 31 at hv
      exact hv u1
    · change ¬f 63 at hv
      exact hv u2
  have p6092468 : (f 34 → f 42 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-34,-42] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 34 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
  have p6092469 : (f 104 → f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-104,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 104 at hv
      exact hv u0
    · change ¬f 120 at hv
      exact hv u1
  have p6092471 : (f 63 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-63,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 63 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p6092475 : (f 75 → f 83 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-75,-83] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 75 at hv
      exact hv u0
    · change ¬f 83 at hv
      exact hv u1
  have p6092483 : (f 56 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-56,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 56 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p6092487 : (f 16 → f 32 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-16,-32] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 16 at hv
      exact hv u0
    · change ¬f 32 at hv
      exact hv u1
  have p6092490 : (¬f 20 → ¬f 83 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([20,83,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 83 at hv
      exact u1 hv
    · change f 116 at hv
      exact u2 hv
  have p6092493 : (f 50 → f 52 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-50,-52,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 50 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6092495 : (f 51 → f 52 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-51,-52,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 51 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6092500 : (f 22 → f 54 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-22,-54,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 22 at hv
      exact hv u0
    · change ¬f 54 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p6092506 : (¬f 56 → ¬f 116 → f 120 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([56,116,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 116 at hv
      exact u1 hv
    · change ¬f 120 at hv
      exact hv u2
    · change ¬f 127 at hv
      exact hv u3
  have p6092514 : (f 23 → ¬f 54 → f 56 → f 63 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([-23,54,-56,-63,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 23 at hv
      exact hv u0
    · change f 54 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
    · change f 120 at hv
      exact u4 hv
  have p6092522 : (¬f 75 → f 106 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([75,-106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 75 at hv
      exact u0 hv
    · change ¬f 106 at hv
      exact hv u1
  have p6092536 : (¬f 20 → ¬f 82 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([20,82,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 82 at hv
      exact u1 hv
    · change f 116 at hv
      exact u2 hv
  have p6092569 : (f 107 → f 120 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-107,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 107 at hv
      exact hv u0
    · change ¬f 120 at hv
      exact hv u1
    · change ¬f 127 at hv
      exact hv u2
  have p6092575 : (¬f 78 → f 82 → f 90 → ¬f 104 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([78,-82,-90,104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 78 at hv
      exact u0 hv
    · change ¬f 82 at hv
      exact hv u1
    · change ¬f 90 at hv
      exact hv u2
    · change f 104 at hv
      exact u3 hv
  have p6092580 : (¬f 70 → f 120 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([70,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 70 at hv
      exact u0 hv
    · change ¬f 120 at hv
      exact hv u1
  have p6092583 : (¬f 32 → ¬f 94 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([32,94,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 32 at hv
      exact u0 hv
    · change f 94 at hv
      exact u1 hv
    · change ¬f 127 at hv
      exact hv u2
  have p6092598 : (¬f 75 → ¬f 107 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([75,107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 75 at hv
      exact u0 hv
    · change f 107 at hv
      exact u1 hv
  have p6092603 : (f 10 → f 74 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-10,-74] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 10 at hv
      exact hv u0
    · change ¬f 74 at hv
      exact hv u1
  have p6092608 : (¬f 50 → ¬f 51 → f 61 → f 62 → f 63 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([50,51,-61,-62,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 50 at hv
      exact u0 hv
    · change f 51 at hv
      exact u1 hv
    · change ¬f 61 at hv
      exact hv u2
    · change ¬f 62 at hv
      exact hv u3
    · change ¬f 63 at hv
      exact hv u4
  have p6092618 : (f 20 → f 52 → ¬f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-20,-52,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change f 120 at hv
      exact u2 hv
  have p6092628 : (¬f 16 → f 22 → ¬f 34 → f 42 → f 56 → ¬f 64 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([16,-22,34,-42,-56,64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 22 at hv
      exact hv u1
    · change f 34 at hv
      exact u2 hv
    · change ¬f 42 at hv
      exact hv u3
    · change ¬f 56 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
  have p6092637 : (f 70 → ¬f 75 → ¬f 90 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-70,75,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 70 at hv
      exact hv u0
    · change f 75 at hv
      exact u1 hv
    · change f 90 at hv
      exact u2 hv
  have p6092639 : (f 26 → ¬f 43 → ¬f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-26,43,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change f 43 at hv
      exact u1 hv
    · change f 120 at hv
      exact u2 hv
  have p6092644 : (f 78 → f 83 → ¬f 104 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-78,-83,104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 78 at hv
      exact hv u0
    · change ¬f 83 at hv
      exact hv u1
    · change f 104 at hv
      exact u2 hv
  have p6092653 : (¬f 20 → f 87 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([20,-87,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 87 at hv
      exact hv u1
    · change f 116 at hv
      exact u2 hv
  have p6092660 : (¬f 20 → f 94 → ¬f 116 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([20,-94,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 94 at hv
      exact hv u1
    · change f 116 at hv
      exact u2 hv
  have p6092685 : (¬f 64 → f 120 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([64,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 64 at hv
      exact u0 hv
    · change ¬f 120 at hv
      exact hv u1
    · change ¬f 127 at hv
      exact hv u2
  have p6092687 : (f 120 → f 126 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-120,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 120 at hv
      exact hv u0
    · change ¬f 126 at hv
      exact hv u1
  have p6092700 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → ¬f 191 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([31,55,59,61,64,127,191] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 31 at hv
      exact u0 hv
    · change f 55 at hv
      exact u1 hv
    · change f 59 at hv
      exact u2 hv
    · change f 61 at hv
      exact u3 hv
    · change f 64 at hv
      exact u4 hv
    · change f 127 at hv
      exact u5 hv
    · change f 191 at hv
      exact u6 hv
  have p6092716 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → f 120 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([-20,-23,50,-55,-62,-120,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 23 at hv
      exact hv u1
    · change f 50 at hv
      exact u2 hv
    · change ¬f 55 at hv
      exact hv u3
    · change ¬f 62 at hv
      exact hv u4
    · change ¬f 120 at hv
      exact hv u5
    · change f 127 at hv
      exact u6 hv
  have p6092719 : (f 20 → f 23 → f 62 → ¬f 126 → ¬f 127 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([-20,-23,-62,126,127,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 23 at hv
      exact hv u1
    · change ¬f 62 at hv
      exact hv u2
    · change f 126 at hv
      exact u3 hv
    · change f 127 at hv
      exact u4 hv
    · change f 188 at hv
      exact u5 hv
  have p6092720 : (¬f 43 → ¬f 90 → f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([43,90,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 43 at hv
      exact u0 hv
    · change f 90 at hv
      exact u1 hv
    · change ¬f 127 at hv
      exact hv u2
  have p6092883 : (¬f 52 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([52] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 52 at hv
    exact u0 hv
  have p6092884 : (f 116 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 116 at hv
    exact hv u0
  have p6092897 : (f 43 → ¬f 64 → ¬f 75 → ¬f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([-43,64,75,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change f 64 at hv
      exact u1 hv
    · change f 75 at hv
      exact u2 hv
    · change f 127 at hv
      exact u3 hv
  have p6092900 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    obtain ⟨n,hn,hv⟩ := hl ([10,16,-23,34,-42,-43,50,51,-56,64,106,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 10 at hv
      exact u0 hv
    · change f 16 at hv
      exact u1 hv
    · change ¬f 23 at hv
      exact hv u2
    · change f 34 at hv
      exact u3 hv
    · change ¬f 42 at hv
      exact hv u4
    · change ¬f 43 at hv
      exact hv u5
    · change f 50 at hv
      exact u6 hv
    · change f 51 at hv
      exact u7 hv
    · change ¬f 56 at hv
      exact hv u8
    · change f 64 at hv
      exact u9 hv
    · change f 106 at hv
      exact u10 hv
    · change f 120 at hv
      exact u11 hv
  have p4046 : (f 188 → f 191 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hr ([-188,-191] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 188 at hv
      exact hv u0
    · change ¬f 191 at hv
      exact hv u1
  have p6092901 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 51
    · exact p6092495 hn u7 u8
    · exact p6092900 u0 u1 u2 u3 u4 u5 u6 hn u8 u9 u10 u11
  have p6092902 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 50
    · exact p6092493 hn u6 u7
    · exact p6092901 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10
  have p6092903 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 16
    · exact p6092487 hn u2
    · exact p6092902 u0 hn u1 u3 u4 u5 u6 u7 u8 u9 u10
  have p6092904 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 106 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 56
    · exact p6092903 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9
    · exact p6092448 hn u9
  have p6092905 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → ¬f 120 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 32
    · exact p6092904 u0 u1 hn u2 u3 u4 u5 u6 u8 u9
    · exact p6092583 hn u7 u10
  have p6092906 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 120
    · exact p6092569 u9 hn u10
    · exact p6092905 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u10
  have p6092907 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 94 → ¬f 106 → f 107 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 127
    · exact p6092906 u0 u1 u2 u3 u4 u5 u6 u8 u9 u10 hn
    · exact p6092897 u4 u6 u7 hn
  have p6092908 : (¬f 10 → ¬f 20 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 94
    · exact p6092660 u1 hn u11
    · exact p6092907 u0 u2 u3 u4 u5 u6 u7 u8 hn u9 u10
  have p6092909 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 23
    · exact p6092908 u0 u1 hn u2 u3 u4 u5 u6 u7 u9 u10 u11
    · exact p6092444 hn u8
  have p6092910 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 87
    · exact p6092653 u1 hn u10
    · exact p6092909 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10
  have p6092911 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 107
    · exact p6092910 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9
    · exact p6092598 u7 hn
  have p6092912 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → f 74 → ¬f 75 → ¬f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 10
    · exact p6092603 hn u6
    · exact p6092911 hn u0 u1 u2 u3 u4 u5 u7 u8 u9
  have p6092913 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 74
    · exact p6092912 u0 u1 u2 u3 u4 u5 hn u6 u7 u8
    · exact p6092438 hn u6
  have p6092914 : (¬f 20 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 34
    · exact p6092468 hn u1
    · exact p6092913 u0 hn u1 u2 u3 u4 u5 u6 u7
  have p6092915 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 42
    · exact p6092914 u0 hn u1 u2 u3 u4 u5 u6
    · exact p6092450 hn u5
  have p6092916 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 106
    · exact p6092522 u4 hn
    · exact p6092915 u0 u1 u2 u3 u4 hn u5
  have p6092917 : (¬f 20 → f 43 → f 52 → ¬f 64 → f 83 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 75
    · exact p6092475 hn u4
    · exact p6092916 u0 u1 u2 u3 hn u5
  have p6092918 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 83
    · exact p6092917 u0 u1 u2 u3 hn u4
    · exact p6092490 u0 hn u4
  have p6092919 : (¬f 20 → f 43 → ¬f 64 → ¬f 116 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 52
    · exact p6092918 u0 u1 hn u2 u3
    · exact p6092883 hn
  have p6092920 : (¬f 20 → f 43 → ¬f 64 → False) := by
    intro u0 u1 u2
    by_cases hn : f 116
    · exact p6092884 hn
    · exact p6092919 u0 u1 u2 hn
  have p6092921 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → ¬f 86 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 22
    · exact p6092628 u0 hn u1 u2 u3 u4
    · exact p6092442 hn u5
  have p6092922 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 86
    · exact p6092440 u5 hn u6
    · exact p6092921 u0 u1 u2 u3 u4 hn
  have p6092923 : (f 32 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 16
    · exact p6092487 hn u0
    · exact p6092922 hn u1 u2 u3 u4 u5 u6
  have p6092924 : (f 32 → ¬f 34 → f 42 → ¬f 64 → f 82 → f 90 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 56
    · exact p6092923 u0 u1 u2 hn u3 u4 u5
    · exact p6092448 hn u6
  have p6092925 : (f 32 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 120 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 90
    · exact p6092924 u0 u1 u2 u4 u5 hn u6
    · exact p6092720 u3 hn u7
  have p6092926 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → ¬f 120 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 32
    · exact p6092925 hn u0 u1 u2 u3 u4 u6 u7
    · exact p6092583 hn u5 u7
  have p6092927 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → f 107 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 120
    · exact p6092569 u6 hn u7
    · exact p6092926 u0 u1 u2 u3 u4 u5 hn u7
  have p6092928 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 94 → f 107 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 82
    · exact p6092927 u1 u2 u3 u4 hn u5 u6 u8
    · exact p6092536 u0 hn u7
  have p6092929 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 107 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 94
    · exact p6092660 u0 hn u6
    · exact p6092928 u0 u1 u2 u3 u4 hn u5 u6 u7
  have p6092930 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 107
    · exact p6092929 u0 u1 u2 u3 u4 hn u6 u7
    · exact p6092598 u5 hn
  have p6092931 : (¬f 20 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 34
    · exact p6092468 hn u1
    · exact p6092930 u0 hn u1 u2 u3 u4 u5 u6
  have p6092932 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 42
    · exact p6092931 u0 hn u1 u2 u3 u5 u6
    · exact p6092450 hn u4
  have p6092933 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 106
    · exact p6092522 u3 hn
    · exact p6092932 u0 u1 u2 u3 hn u4 u5
  have p6092934 : (¬f 20 → ¬f 43 → ¬f 64 → f 83 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 75
    · exact p6092475 hn u3
    · exact p6092933 u0 u1 u2 hn u4 u5
  have p6092935 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 83
    · exact p6092934 u0 u1 u2 hn u3 u4
    · exact p6092490 u0 hn u3
  have p6092936 : (¬f 20 → ¬f 64 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 43
    · exact p6092920 u0 hn u1
    · exact p6092935 u0 hn u1 u2 u3
  have p6092937 : (¬f 20 → ¬f 64 → f 127 → False) := by
    intro u0 u1 u2
    by_cases hn : f 116
    · exact p6092884 hn
    · exact p6092936 u0 u1 hn u2
  have p6092938 : (¬f 22 → f 82 → f 90 → False) := by
    intro u0 u1 u2
    by_cases hn : f 86
    · exact p6092440 u1 hn u2
    · exact p6092442 u0 hn
  have p6092939 : (f 54 → f 56 → f 82 → f 90 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 22
    · exact p6092500 hn u0 u1
    · exact p6092938 hn u2 u3
  have p6092940 : (¬f 26 → f 54 → f 56 → f 82 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 90
    · exact p6092939 u1 u2 u3 hn
    · exact p6092446 u0 hn
  have p6092941 : (f 23 → ¬f 26 → f 56 → f 63 → f 82 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 54
    · exact p6092940 u1 hn u2 u4
    · exact p6092514 u0 hn u2 u3 u5
  have p6092942 : (f 23 → ¬f 43 → f 56 → f 63 → f 82 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 26
    · exact p6092639 hn u1 u5
    · exact p6092941 u0 hn u2 u3 u4 u5
  have p6092943 : (f 23 → ¬f 43 → f 63 → f 82 → ¬f 120 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 56
    · exact p6092942 u0 u1 hn u2 u3 u4
    · exact p6092448 hn u4
  have p6092944 : (f 70 → ¬f 75 → ¬f 78 → f 82 → ¬f 104 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 90
    · exact p6092575 u2 u3 hn u4
    · exact p6092637 u0 u1 hn
  have p6092945 : (f 70 → ¬f 75 → f 82 → f 83 → ¬f 104 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 78
    · exact p6092644 hn u3 u4
    · exact p6092944 u0 u1 hn u2 u4
  have p6092946 : (¬f 75 → f 82 → f 83 → ¬f 104 → f 120 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 70
    · exact p6092945 hn u0 u1 u2 u3
    · exact p6092580 hn u4
  have p6092947 : (¬f 75 → f 82 → f 83 → f 120 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 104
    · exact p6092469 hn u3
    · exact p6092946 u0 u1 u2 hn u3
  have p6092948 : (f 23 → ¬f 43 → f 63 → ¬f 75 → f 82 → f 83 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 120
    · exact p6092947 u3 u4 u5 hn
    · exact p6092943 u0 u1 u2 u4 hn
  have p6092949 : (f 23 → ¬f 43 → ¬f 75 → f 82 → f 83 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 63
    · exact p6092948 u0 u1 hn u2 u3 u4
    · exact p6092451 hn u5
  have p6092950 : (¬f 20 → f 23 → ¬f 43 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 127
    · exact p6092937 u0 u3 hn
    · exact p6092949 u1 u2 u4 u5 u6 hn
  have p6092951 : (¬f 20 → f 23 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 43
    · exact p6092920 u0 hn u2
    · exact p6092950 u0 u1 hn u2 u3 u4 u5
  have p6092952 : (¬f 20 → ¬f 64 → ¬f 75 → f 82 → f 83 → ¬f 87 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 23
    · exact p6092951 u0 hn u1 u2 u3 u4
    · exact p6092444 hn u5
  have p6092953 : (¬f 20 → ¬f 64 → f 82 → f 83 → ¬f 87 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 75
    · exact p6092475 hn u3
    · exact p6092952 u0 u1 hn u2 u3 u4
  have p6092954 : (¬f 20 → ¬f 64 → f 83 → ¬f 87 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 82
    · exact p6092953 u0 u1 hn u2 u3
    · exact p6092536 u0 hn u4
  have p6092955 : (¬f 20 → ¬f 64 → f 83 → ¬f 116 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 87
    · exact p6092653 u0 hn u3
    · exact p6092954 u0 u1 u2 hn u3
  have p6092956 : (¬f 20 → ¬f 64 → ¬f 116 → False) := by
    intro u0 u1 u2
    by_cases hn : f 83
    · exact p6092955 u0 u1 hn u2
    · exact p6092490 u0 hn u2
  have p6092957 : (¬f 20 → ¬f 64 → False) := by
    intro u0 u1
    by_cases hn : f 116
    · exact p6092884 hn
    · exact p6092956 u0 u1 hn
  have p6092958 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 191
    · exact p4046 u6 hn
    · exact p6092700 u0 u1 u2 u3 u4 u5 hn
  have p6092959 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 127 → f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 55
    · exact p6092716 u0 u1 u3 hn u6 u8 u9
    · exact p6092958 u2 hn u4 u5 u7 u9 u10
  have p6092960 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 188
    · exact p6092959 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 hn
    · exact p6092719 u0 u1 u6 u9 u10 hn
  have p6092961 : (f 20 → f 23 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 31
    · exact p6092466 u1 hn u6
    · exact p6092960 u0 u1 hn u2 u3 u4 u5 u7 u8 u9 u10
  have p6092962 : (f 20 → ¬f 50 → f 52 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 23
    · exact p6092961 u0 hn u1 u3 u4 u5 u6 u7 u8 u9 u10
    · exact p6081009 u0 hn u2 u6
  have p6092963 : (f 20 → ¬f 50 → f 52 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 59
    · exact p6092459 hn u5
    · exact p6092962 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9
  have p6092964 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 61
    · exact p6092608 u1 u2 hn u4 u5
    · exact p6092963 u0 u1 u3 hn u4 u5 u6 u7 u8 u9
  have p6092965 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 63
    · exact p6092964 u0 u1 u2 u3 u4 hn u5 u6 u7 u8
    · exact p6092451 hn u8
  have p6092966 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 62
    · exact p6092965 u0 u1 u2 u3 hn u4 u5 u6 u7
    · exact p6092463 hn u6
  have p6092967 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 127
    · exact p6092685 u4 u5 hn
    · exact p6092966 u0 u1 u2 u3 u4 u5 u6 hn
  have p6092968 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 126
    · exact p6092687 u5 hn
    · exact p6092967 u0 u1 u2 u3 u4 u5 hn
  have p6092969 : (f 20 → ¬f 50 → f 52 → ¬f 64 → f 120 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 51
    · exact p6092452 u0 hn u2
    · exact p6092968 u0 u1 hn u2 u3 u4
  have p6092970 : (f 20 → f 52 → ¬f 64 → f 120 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 50
    · exact p6092453 u0 hn u1
    · exact p6092969 u0 hn u1 u2 u3
  have p6092971 : (f 20 → f 52 → ¬f 64 → False) := by
    intro u0 u1 u2
    by_cases hn : f 120
    · exact p6092970 u0 u1 u2 hn
    · exact p6092618 u0 u1 hn
  have p6092972 : (f 52 → ¬f 64 → False) := by
    intro u0 u1
    by_cases hn : f 20
    · exact p6092971 hn u0 u1
    · exact p6092957 hn u1
  have p6092973 : (¬f 64 → False) := by
    intro u0
    by_cases hn : f 52
    · exact p6092972 hn u0
    · exact p6092883 hn
  have p6092974 : (f 56 → False) := by
    intro u0
    by_cases hn : f 64
    · exact p6092483 u0 hn
    · exact p6092973 hn
  have p6092975 : (f 63 → False) := by
    intro u0
    by_cases hn : f 64
    · exact p6092471 u0 hn
    · exact p6092973 hn
  have p6092976 : (¬f 120 → False) := by
    intro u0
    by_cases hn : f 56
    · exact p6092974 hn
    · exact p6092448 hn u0
  have p6092977 : (¬f 56 → ¬f 116 → f 127 → False) := by
    intro u0 u1 u2
    by_cases hn : f 120
    · exact p6092506 u0 u1 hn u2
    · exact p6092976 hn
  have p6092978 : (¬f 56 → f 127 → False) := by
    intro u0 u1
    by_cases hn : f 116
    · exact p6092884 hn
    · exact p6092977 u0 hn u1
  have p6092979 : (f 127 → False) := by
    intro u0
    by_cases hn : f 56
    · exact p6092974 hn
    · exact p6092978 hn u0
  have p6092980 : (¬f 127 → False) := by
    intro u0
    by_cases hn : f 63
    · exact p6092975 hn
    · exact p6092451 hn u0
  have p6092981 : (False) := by
    by_cases hn : f 127
    · exact p6092979 hn
    · exact p6092980 hn
  exact p6092981
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n≤128 then
  ∃ i, (z i).2.val=(n-1)%64∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n≤192 then n-129=(z 0).2.val∨ n-129=(z 51).2.val else n-193 ∈ d
 ∀ c∈([[-20,23,-52,-63],[74,75],[-82,-86,-90],[22,86],[23,87],[26,90],[56,120],[42,106],[63,127],[-20,-51,-52],[-20,-50,-52],[-59,-63],[62,126],[-23,-31,-63],[-34,-42],[-104,-120],[-63,-64],[-75,-83],[-56,-64],[-16,-32],[20,83,116],[-50,-52,-56],[-51,-52,-56],[-22,-54,-56],[56,116,-120,-127],[-23,54,-56,-63,120],[75,-106],[20,82,116],[-107,-120,-127],[78,-82,-90,104],[70,-120],[32,94,-127],[75,107],[-10,-74],[50,51,-61,-62,-63],[-20,-52,120],[16,-22,34,-42,-56,64],[-70,75,90],[-26,43,120],[-78,-83,104],[20,-87,116],[20,-94,116],[64,-120,-127],[-120,-126],[31,55,59,61,64,127,191],[-20,-23,50,-55,-62,-120,127],[-20,-23,-62,126,127,188],[43,90,-127],[52],[-116],[-43,64,75,127],[10,16,-23,34,-42,-43,50,51,-56,64,106,120]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n≤128 then
  ∃ i, (z i).2.val=(n-1)%64∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n≤192 then n-129=(z 0).2.val∨ n-129=(z 51).2.val else n-193 ∈ d
 ∀ c∈([[-188,-191]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hl hr ex
  obtain ⟨z,w,d,h⟩ := ex
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  exact tail f (hl z w d h) (hr z w d h)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R3
