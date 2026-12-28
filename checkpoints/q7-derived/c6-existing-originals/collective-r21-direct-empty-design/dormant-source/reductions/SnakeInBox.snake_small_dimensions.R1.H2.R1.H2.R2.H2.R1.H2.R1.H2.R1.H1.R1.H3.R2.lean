import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2
private theorem tail : ∀ (f : Nat → Prop), (∀ c∈([[-30,-54],[-26,-30,-32],[-53,-54,-56],[-66,-67],[-67,-71,-99],[-70,-72,-102],[-72,-88,-96],[27,91],[-2,-34,-98,-100],[68,71,-72,88,-100,-102],[-67,68,70,-72,-87,104],[20,36,-68,-72],[2,66],[2,56],[7,16,-20,-23,-27,-32,64,87,151,160],[39,103],[56,67],[56,72],[42,56,106],[23,56,87],[26,56,90],[66,-71,-75],[20,56],[48,56],[20,48],[-20,-56],[-51,-56],[-50,-56],[-28,-32],[-44,-48],[20,72],[20,-69],[20,42,106],[20,63,127],[-102,-118]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → (∀ c∈([[-26,-42,-58],[20,23,87],[-16,-32,-48],[-4,-20],[16,-38,44,47,-48,64,176],[-32,-64],[38,102],[20,66,67],[36,44,68,98,-100,104,106],[-2,4,16,-26,28,30,44,58,90],[-2,16,-20,-26,44,140],[-16,20,-48],[20,-55,87,103],[-2,16,-20,-26,-32,44,64,96],[20,-23,28,36,-39,54,-56,64,69],[20,38,-72,-100,-106],[68,-72,-94,-100,-102],[16,-39,44,-48,-56,-63,176],[16,-39,40,-48,56,64,75,-91,99,-106,176],[-2,-20,36,-48,56,71,-90],[-2,-20,-48,56,-71,-90,99],[-2,-20,36,-48,56,-90,-99],[-10,-42,-67],[36,56,-72,-96,-102],[36,56,71,-72,90,-96],[-2,20,28,36,40,47,50,51,53,55,64,99,103,127,-176],[20,36,38,-66,-72],[32,36,-72],[-36],[100],[20,39,-72],[20,-72,-103],[20,-38,-72],[20,-72,-96,-127],[-2,10,20,-23,28,30,-32,34,-39,40,-42,-48,53,55,-56,64,87,94,96,106,118]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → (∀ c∈([[-140,-151],[-140,-160],[-39,-40,-47,-48],[-39,-40,-48,-56],[-39,-47,-48,-63],[-140,-176],[-67,-71,-72,-87],[-67,-71,-72,-103],[-7,-67,-71,-72],[-72,-100,-102,-104]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → False := by
  classical
  intro f hA hB hC
  have p54097 : (f 30 → f 54 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-30,-54] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 30 at hv
      exact hv u0
    · change ¬f 54 at hv
      exact hv u1
  have p54129 : (f 26 → f 30 → f 32 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([-26,-30,-32] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change ¬f 30 at hv
      exact hv u1
    · change ¬f 32 at hv
      exact hv u2
  have p54217 : (f 53 → f 54 → f 56 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([-53,-54,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 53 at hv
      exact hv u0
    · change ¬f 54 at hv
      exact hv u1
    · change ¬f 56 at hv
      exact hv u2
  have p54237 : (f 66 → f 67 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-66,-67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 66 at hv
      exact hv u0
    · change ¬f 67 at hv
      exact hv u1
  have p54274 : (f 67 → f 71 → f 99 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([-67,-71,-99] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change ¬f 71 at hv
      exact hv u1
    · change ¬f 99 at hv
      exact hv u2
  have p54290 : (f 70 → f 72 → f 102 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([-70,-72,-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 70 at hv
      exact hv u0
    · change ¬f 72 at hv
      exact hv u1
    · change ¬f 102 at hv
      exact hv u2
  have p54408 : (f 72 → f 88 → f 96 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([-72,-88,-96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 72 at hv
      exact hv u0
    · change ¬f 88 at hv
      exact hv u1
    · change ¬f 96 at hv
      exact hv u2
  have p1669072 : (¬f 27 → ¬f 91 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([27,91] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 27 at hv
      exact u0 hv
    · change f 91 at hv
      exact u1 hv
  have p3459752 : (f 2 → f 34 → f 98 → f 100 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hA ([-2,-34,-98,-100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change ¬f 34 at hv
      exact hv u1
    · change ¬f 98 at hv
      exact hv u2
    · change ¬f 100 at hv
      exact hv u3
  have p4962147 : (¬f 68 → ¬f 71 → f 72 → ¬f 88 → f 100 → f 102 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hA ([68,71,-72,88,-100,-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 68 at hv
      exact u0 hv
    · change f 71 at hv
      exact u1 hv
    · change ¬f 72 at hv
      exact hv u2
    · change f 88 at hv
      exact u3 hv
    · change ¬f 100 at hv
      exact hv u4
    · change ¬f 102 at hv
      exact hv u5
  have p4962206 : (f 67 → ¬f 68 → ¬f 70 → f 72 → f 87 → ¬f 104 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hA ([-67,68,70,-72,-87,104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change f 68 at hv
      exact u1 hv
    · change f 70 at hv
      exact u2 hv
    · change ¬f 72 at hv
      exact hv u3
    · change ¬f 87 at hv
      exact hv u4
    · change f 104 at hv
      exact u5 hv
  have p5747690 : (¬f 20 → ¬f 36 → f 68 → f 72 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hA ([20,36,-68,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change ¬f 68 at hv
      exact hv u2
    · change ¬f 72 at hv
      exact hv u3
  have p5760893 : (¬f 2 → ¬f 66 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([2,66] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 2 at hv
      exact u0 hv
    · change f 66 at hv
      exact u1 hv
  have p5782395 : (¬f 2 → ¬f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([2,56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 2 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
  have p5813074 : (¬f 7 → ¬f 16 → f 20 → f 23 → f 27 → f 32 → ¬f 64 → ¬f 87 → ¬f 151 → ¬f 160 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    obtain ⟨n,hn,hv⟩ := hA ([7,16,-20,-23,-27,-32,64,87,151,160] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 7 at hv
      exact u0 hv
    · change f 16 at hv
      exact u1 hv
    · change ¬f 20 at hv
      exact hv u2
    · change ¬f 23 at hv
      exact hv u3
    · change ¬f 27 at hv
      exact hv u4
    · change ¬f 32 at hv
      exact hv u5
    · change f 64 at hv
      exact u6 hv
    · change f 87 at hv
      exact u7 hv
    · change f 151 at hv
      exact u8 hv
    · change f 160 at hv
      exact u9 hv
  have p5819733 : (¬f 39 → ¬f 103 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([39,103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 39 at hv
      exact u0 hv
    · change f 103 at hv
      exact u1 hv
  have p5820656 : (¬f 56 → ¬f 67 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([56,67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 67 at hv
      exact u1 hv
  have p5893102 : (¬f 56 → ¬f 72 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([56,72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 56 at hv
      exact u0 hv
    · change f 72 at hv
      exact u1 hv
  have p5893109 : (¬f 42 → ¬f 56 → ¬f 106 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([42,56,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 42 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
    · change f 106 at hv
      exact u2 hv
  have p5893113 : (¬f 23 → ¬f 56 → ¬f 87 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([23,56,87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 23 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
    · change f 87 at hv
      exact u2 hv
  have p5893163 : (¬f 26 → ¬f 56 → ¬f 90 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([26,56,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 26 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
    · change f 90 at hv
      exact u2 hv
  have p5968477 : (¬f 66 → f 71 → f 75 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([66,-71,-75] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 66 at hv
      exact u0 hv
    · change ¬f 71 at hv
      exact hv u1
    · change ¬f 75 at hv
      exact hv u2
  have p5985790 : (¬f 20 → ¬f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([20,56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
  have p5985793 : (¬f 48 → ¬f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([48,56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 48 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
  have p5985795 : (¬f 20 → ¬f 48 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([20,48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 48 at hv
      exact u1 hv
  have p5985799 : (f 20 → f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-20,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 56 at hv
      exact hv u1
  have p5985801 : (f 51 → f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-51,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 51 at hv
      exact hv u0
    · change ¬f 56 at hv
      exact hv u1
  have p5985803 : (f 50 → f 56 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-50,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 50 at hv
      exact hv u0
    · change ¬f 56 at hv
      exact hv u1
  have p5985811 : (f 28 → f 32 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-28,-32] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 28 at hv
      exact hv u0
    · change ¬f 32 at hv
      exact hv u1
  have p5985815 : (f 44 → f 48 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-44,-48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 44 at hv
      exact hv u0
    · change ¬f 48 at hv
      exact hv u1
  have p5985819 : (¬f 20 → ¬f 72 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([20,72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 72 at hv
      exact u1 hv
  have p5985821 : (¬f 20 → f 69 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([20,-69] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 69 at hv
      exact hv u1
  have p5985825 : (¬f 20 → ¬f 42 → ¬f 106 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([20,42,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 42 at hv
      exact u1 hv
    · change f 106 at hv
      exact u2 hv
  have p5985828 : (¬f 20 → ¬f 63 → ¬f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hA ([20,63,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 63 at hv
      exact u1 hv
    · change f 127 at hv
      exact u2 hv
  have p5985841 : (f 102 → f 118 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hA ([-102,-118] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 102 at hv
      exact hv u0
    · change ¬f 118 at hv
      exact hv u1
  have p5985846 : (f 26 → f 42 → f 58 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([-26,-42,-58] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 26 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 58 at hv
      exact hv u2
  have p5985851 : (¬f 20 → ¬f 23 → ¬f 87 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([20,23,87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 23 at hv
      exact u1 hv
    · change f 87 at hv
      exact u2 hv
  have p5985858 : (f 16 → f 32 → f 48 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([-16,-32,-48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 16 at hv
      exact hv u0
    · change ¬f 32 at hv
      exact hv u1
    · change ¬f 48 at hv
      exact hv u2
  have p5985872 : (f 4 → f 20 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hB ([-4,-20] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 4 at hv
      exact hv u0
    · change ¬f 20 at hv
      exact hv u1
  have p5985893 : (¬f 16 → f 38 → ¬f 44 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([16,-38,44,47,-48,64,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 38 at hv
      exact hv u1
    · change f 44 at hv
      exact u2 hv
    · change f 47 at hv
      exact u3 hv
    · change ¬f 48 at hv
      exact hv u4
    · change f 64 at hv
      exact u5 hv
    · change f 176 at hv
      exact u6 hv
  have p5985919 : (f 32 → f 64 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hB ([-32,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 32 at hv
      exact hv u0
    · change ¬f 64 at hv
      exact hv u1
  have p5985957 : (¬f 38 → ¬f 102 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hB ([38,102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change f 38 at hv
      exact u0 hv
    · change f 102 at hv
      exact u1 hv
  have p5985963 : (¬f 20 → ¬f 66 → ¬f 67 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([20,66,67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 66 at hv
      exact u1 hv
    · change f 67 at hv
      exact u2 hv
  have p5985967 : (¬f 36 → ¬f 44 → ¬f 68 → ¬f 98 → f 100 → ¬f 104 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([36,44,68,98,-100,104,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 44 at hv
      exact u1 hv
    · change f 68 at hv
      exact u2 hv
    · change f 98 at hv
      exact u3 hv
    · change ¬f 100 at hv
      exact hv u4
    · change f 104 at hv
      exact u5 hv
    · change f 106 at hv
      exact u6 hv
  have p5985970 : (f 2 → ¬f 4 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 58 → ¬f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := hB ([-2,4,16,-26,28,30,44,58,90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change f 4 at hv
      exact u1 hv
    · change f 16 at hv
      exact u2 hv
    · change ¬f 26 at hv
      exact hv u3
    · change f 28 at hv
      exact u4 hv
    · change f 30 at hv
      exact u5 hv
    · change f 44 at hv
      exact u6 hv
    · change f 58 at hv
      exact u7 hv
    · change f 90 at hv
      exact u8 hv
  have p5985973 : (f 2 → ¬f 16 → f 20 → f 26 → ¬f 44 → ¬f 140 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hB ([-2,16,-20,-26,44,140] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change f 16 at hv
      exact u1 hv
    · change ¬f 20 at hv
      exact hv u2
    · change ¬f 26 at hv
      exact hv u3
    · change f 44 at hv
      exact u4 hv
    · change f 140 at hv
      exact u5 hv
  have p5985985 : (f 16 → ¬f 20 → f 48 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([-16,20,-48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 16 at hv
      exact hv u0
    · change f 20 at hv
      exact u1 hv
    · change ¬f 48 at hv
      exact hv u2
  have p5986004 : (¬f 20 → f 55 → ¬f 87 → ¬f 103 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hB ([20,-55,87,103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 55 at hv
      exact hv u1
    · change f 87 at hv
      exact u2 hv
    · change f 103 at hv
      exact u3 hv
  have p5986013 : (f 2 → ¬f 16 → f 20 → f 26 → f 32 → ¬f 44 → ¬f 64 → ¬f 96 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := hB ([-2,16,-20,-26,-32,44,64,96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change f 16 at hv
      exact u1 hv
    · change ¬f 20 at hv
      exact hv u2
    · change ¬f 26 at hv
      exact hv u3
    · change ¬f 32 at hv
      exact hv u4
    · change f 44 at hv
      exact u5 hv
    · change f 64 at hv
      exact u6 hv
    · change f 96 at hv
      exact u7 hv
  have p5986055 : (¬f 20 → f 23 → ¬f 28 → ¬f 36 → f 39 → ¬f 54 → f 56 → ¬f 64 → ¬f 69 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    obtain ⟨n,hn,hv⟩ := hB ([20,-23,28,36,-39,54,-56,64,69] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 23 at hv
      exact hv u1
    · change f 28 at hv
      exact u2 hv
    · change f 36 at hv
      exact u3 hv
    · change ¬f 39 at hv
      exact hv u4
    · change f 54 at hv
      exact u5 hv
    · change ¬f 56 at hv
      exact hv u6
    · change f 64 at hv
      exact u7 hv
    · change f 69 at hv
      exact u8 hv
  have p5986091 : (¬f 20 → ¬f 38 → f 72 → f 100 → f 106 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hB ([20,38,-72,-100,-106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 38 at hv
      exact u1 hv
    · change ¬f 72 at hv
      exact hv u2
    · change ¬f 100 at hv
      exact hv u3
    · change ¬f 106 at hv
      exact hv u4
  have p5986100 : (¬f 68 → f 72 → f 94 → f 100 → f 102 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hB ([68,-72,-94,-100,-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 68 at hv
      exact u0 hv
    · change ¬f 72 at hv
      exact hv u1
    · change ¬f 94 at hv
      exact hv u2
    · change ¬f 100 at hv
      exact hv u3
    · change ¬f 102 at hv
      exact hv u4
  have p5986111 : (¬f 16 → f 39 → ¬f 44 → f 48 → f 56 → f 63 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([16,-39,44,-48,-56,-63,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 39 at hv
      exact hv u1
    · change f 44 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change ¬f 56 at hv
      exact hv u4
    · change ¬f 63 at hv
      exact hv u5
    · change f 176 at hv
      exact u6 hv
  have p5986113 : (¬f 16 → f 39 → ¬f 40 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → f 91 → ¬f 99 → f 106 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    obtain ⟨n,hn,hv⟩ := hB ([16,-39,40,-48,56,64,75,-91,99,-106,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 16 at hv
      exact u0 hv
    · change ¬f 39 at hv
      exact hv u1
    · change f 40 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change f 56 at hv
      exact u4 hv
    · change f 64 at hv
      exact u5 hv
    · change f 75 at hv
      exact u6 hv
    · change ¬f 91 at hv
      exact hv u7
    · change f 99 at hv
      exact u8 hv
    · change ¬f 106 at hv
      exact hv u9
    · change f 176 at hv
      exact u10 hv
  have p5986142 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → ¬f 71 → f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([-2,-20,36,-48,56,71,-90] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change ¬f 20 at hv
      exact hv u1
    · change f 36 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change f 56 at hv
      exact u4 hv
    · change f 71 at hv
      exact u5 hv
    · change ¬f 90 at hv
      exact hv u6
  have p5986154 : (f 2 → f 20 → f 48 → ¬f 56 → f 71 → f 90 → ¬f 99 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([-2,-20,-48,56,-71,-90,99] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change ¬f 20 at hv
      exact hv u1
    · change ¬f 48 at hv
      exact hv u2
    · change f 56 at hv
      exact u3 hv
    · change ¬f 71 at hv
      exact hv u4
    · change ¬f 90 at hv
      exact hv u5
    · change f 99 at hv
      exact u6 hv
  have p5986157 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 90 → f 99 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hB ([-2,-20,36,-48,56,-90,-99] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change ¬f 20 at hv
      exact hv u1
    · change f 36 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change f 56 at hv
      exact u4 hv
    · change ¬f 90 at hv
      exact hv u5
    · change ¬f 99 at hv
      exact hv u6
  have p5986169 : (f 10 → f 42 → f 67 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([-10,-42,-67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 10 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 67 at hv
      exact hv u2
  have p5986208 : (¬f 36 → ¬f 56 → f 72 → f 96 → f 102 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hB ([36,56,-72,-96,-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
    · change ¬f 72 at hv
      exact hv u2
    · change ¬f 96 at hv
      exact hv u3
    · change ¬f 102 at hv
      exact hv u4
  have p5986400 : (¬f 36 → ¬f 56 → ¬f 71 → f 72 → ¬f 90 → f 96 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hB ([36,56,71,-72,90,-96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 56 at hv
      exact u1 hv
    · change f 71 at hv
      exact u2 hv
    · change ¬f 72 at hv
      exact hv u3
    · change f 90 at hv
      exact u4 hv
    · change ¬f 96 at hv
      exact hv u5
  have p5986696 : (f 2 → ¬f 20 → ¬f 28 → ¬f 36 → ¬f 40 → ¬f 47 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → ¬f 64 → ¬f 99 → ¬f 103 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    obtain ⟨n,hn,hv⟩ := hB ([-2,20,28,36,40,47,50,51,53,55,64,99,103,127,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change f 20 at hv
      exact u1 hv
    · change f 28 at hv
      exact u2 hv
    · change f 36 at hv
      exact u3 hv
    · change f 40 at hv
      exact u4 hv
    · change f 47 at hv
      exact u5 hv
    · change f 50 at hv
      exact u6 hv
    · change f 51 at hv
      exact u7 hv
    · change f 53 at hv
      exact u8 hv
    · change f 55 at hv
      exact u9 hv
    · change f 64 at hv
      exact u10 hv
    · change f 99 at hv
      exact u11 hv
    · change f 103 at hv
      exact u12 hv
    · change f 127 at hv
      exact u13 hv
    · change ¬f 176 at hv
      exact hv u14
  have p5986978 : (¬f 20 → ¬f 36 → ¬f 38 → f 66 → f 72 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hB ([20,36,38,-66,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change f 38 at hv
      exact u2 hv
    · change ¬f 66 at hv
      exact hv u3
    · change ¬f 72 at hv
      exact hv u4
  have p5987423 : (¬f 32 → ¬f 36 → f 72 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([32,36,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 32 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change ¬f 72 at hv
      exact hv u2
  have p5987425 : (f 36 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hB ([-36] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 36 at hv
    exact hv u0
  have p5987427 : (¬f 100 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hB ([100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 100 at hv
    exact u0 hv
  have p5987691 : (¬f 20 → ¬f 39 → f 72 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([20,39,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 39 at hv
      exact u1 hv
    · change ¬f 72 at hv
      exact hv u2
  have p5987771 : (¬f 20 → f 72 → f 103 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([20,-72,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 72 at hv
      exact hv u1
    · change ¬f 103 at hv
      exact hv u2
  have p5988100 : (¬f 20 → f 38 → f 72 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hB ([20,-38,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 38 at hv
      exact hv u1
    · change ¬f 72 at hv
      exact hv u2
  have p5988133 : (¬f 20 → f 72 → f 96 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hB ([20,-72,-96,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change ¬f 72 at hv
      exact hv u1
    · change ¬f 96 at hv
      exact hv u2
    · change ¬f 127 at hv
      exact hv u3
  have p5988160 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → ¬f 30 → f 32 → ¬f 34 → f 39 → ¬f 40 → f 42 → f 48 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    obtain ⟨n,hn,hv⟩ := hB ([-2,10,20,-23,28,30,-32,34,-39,40,-42,-48,53,55,-56,64,87,94,96,106,118] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 2 at hv
      exact hv u0
    · change f 10 at hv
      exact u1 hv
    · change f 20 at hv
      exact u2 hv
    · change ¬f 23 at hv
      exact hv u3
    · change f 28 at hv
      exact u4 hv
    · change f 30 at hv
      exact u5 hv
    · change ¬f 32 at hv
      exact hv u6
    · change f 34 at hv
      exact u7 hv
    · change ¬f 39 at hv
      exact hv u8
    · change f 40 at hv
      exact u9 hv
    · change ¬f 42 at hv
      exact hv u10
    · change ¬f 48 at hv
      exact hv u11
    · change f 53 at hv
      exact u12 hv
    · change f 55 at hv
      exact u13 hv
    · change ¬f 56 at hv
      exact hv u14
    · change f 64 at hv
      exact u15 hv
    · change f 87 at hv
      exact u16 hv
    · change f 94 at hv
      exact u17 hv
    · change f 96 at hv
      exact u18 hv
    · change f 106 at hv
      exact u19 hv
    · change f 118 at hv
      exact u20 hv
  have p1321 : (f 140 → f 151 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hC ([-140,-151] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 140 at hv
      exact hv u0
    · change ¬f 151 at hv
      exact hv u1
  have p1855 : (f 140 → f 160 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hC ([-140,-160] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 140 at hv
      exact hv u0
    · change ¬f 160 at hv
      exact hv u1
  have p2318 : (f 39 → f 40 → f 47 → f 48 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-39,-40,-47,-48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 39 at hv
      exact hv u0
    · change ¬f 40 at hv
      exact hv u1
    · change ¬f 47 at hv
      exact hv u2
    · change ¬f 48 at hv
      exact hv u3
  have p2352 : (f 39 → f 40 → f 48 → f 56 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-39,-40,-48,-56] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 39 at hv
      exact hv u0
    · change ¬f 40 at hv
      exact hv u1
    · change ¬f 48 at hv
      exact hv u2
    · change ¬f 56 at hv
      exact hv u3
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-39,-47,-48,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 39 at hv
      exact hv u0
    · change ¬f 47 at hv
      exact hv u1
    · change ¬f 48 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
  have p2935 : (f 140 → f 176 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hC ([-140,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 140 at hv
      exact hv u0
    · change ¬f 176 at hv
      exact hv u1
  have p4436 : (f 67 → f 71 → f 72 → f 87 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-67,-71,-72,-87] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change ¬f 71 at hv
      exact hv u1
    · change ¬f 72 at hv
      exact hv u2
    · change ¬f 87 at hv
      exact hv u3
  have p4437 : (f 67 → f 71 → f 72 → f 103 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-67,-71,-72,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change ¬f 71 at hv
      exact hv u1
    · change ¬f 72 at hv
      exact hv u2
    · change ¬f 103 at hv
      exact hv u3
  have p4438 : (f 7 → f 67 → f 71 → f 72 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-7,-67,-71,-72] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 7 at hv
      exact hv u0
    · change ¬f 67 at hv
      exact hv u1
    · change ¬f 71 at hv
      exact hv u2
    · change ¬f 72 at hv
      exact hv u3
  have p5973 : (f 72 → f 100 → f 102 → f 104 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hC ([-72,-100,-102,-104] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 72 at hv
      exact hv u0
    · change ¬f 100 at hv
      exact hv u1
    · change ¬f 102 at hv
      exact hv u2
    · change ¬f 104 at hv
      exact hv u3
  have p5988161 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → ¬f 30 → f 32 → ¬f 34 → f 39 → f 42 → f 48 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 40
    · exact p2352 u8 hn u10 u13
    · exact p5988160 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p5988162 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → ¬f 30 → f 32 → ¬f 34 → f 39 → f 48 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 42
    · exact p5988161 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    · exact p5985825 u2 hn u17
  have p5988163 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → ¬f 30 → f 32 → ¬f 34 → f 39 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 48
    · exact p5988162 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13 u14 u15 u16 u17
    · exact p5985795 u2 hn
  have p5988164 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 34 → f 39 → ¬f 53 → f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 30
    · exact p54097 hn u9
    · exact p5988163 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17
  have p5988165 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 34 → f 39 → f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 53
    · exact p54217 hn u8 u10
    · exact p5988164 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p5988166 : (f 2 → ¬f 10 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → f 56 → ¬f 64 → ¬f 69 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 54
    · exact p5988165 u0 u1 u2 u3 u4 u5 u6 u8 hn u9 u10 u11 u13 u14 u15 u16 u17
    · exact p5986055 u2 u3 u4 u7 u8 hn u10 u11 u12
  have p5988167 : (f 2 → ¬f 10 → ¬f 20 → ¬f 28 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → f 56 → ¬f 64 → ¬f 69 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 23
    · exact p5988166 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    · exact p5985851 u2 hn u12
  have p5988168 : (f 2 → ¬f 10 → ¬f 20 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → f 56 → ¬f 64 → ¬f 69 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 28
    · exact p5985811 hn u3
    · exact p5988167 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p5988169 : (f 2 → ¬f 10 → ¬f 20 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → f 56 → ¬f 69 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 64
    · exact p5985919 u3 hn
    · exact p5988168 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13 u14
  have p5988170 : (f 2 → ¬f 10 → ¬f 20 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → f 56 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
    by_cases hn : f 69
    · exact p5985821 u2 hn
    · exact p5988169 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13
  have p5988171 : (f 2 → ¬f 10 → ¬f 20 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 55 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    by_cases hn : f 56
    · exact p5988170 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10 u11 u12
    · exact p5985790 u2 hn
  have p5988172 : (f 2 → ¬f 10 → ¬f 20 → f 32 → ¬f 34 → f 39 → ¬f 55 → ¬f 87 → ¬f 94 → ¬f 96 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 36
    · exact p5987425 hn
    · exact p5988171 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u9 u10 u11
  have p5988173 : (f 2 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 63 → ¬f 64 → ¬f 99 → ¬f 103 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 47
    · exact p2828 u4 hn u6 u11
    · exact p5986696 u0 u1 u2 u3 u5 hn u7 u8 u9 u10 u12 u13 u14 u15 u16
  have p5988174 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → f 63 → ¬f 64 → ¬f 99 → ¬f 103 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 176
    · exact p5988173 u0 u2 u3 u4 u5 u6 u8 u9 u10 u11 u12 u14 u15 u16 u17 u18 hn
    · exact p5986111 u1 u5 u7 u8 u13 u14 hn
  have p5988175 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → f 63 → ¬f 64 → f 67 → f 71 → ¬f 103 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 99
    · exact p54274 u16 u17 hn
    · exact p5988174 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 hn u18 u19
  have p5988176 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → f 67 → f 71 → ¬f 103 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 63
    · exact p5988175 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn u14 u15 u16 u17 u18
    · exact p5985828 u2 hn u18
  have p5988177 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → f 72 → ¬f 88 → f 100 → f 102 → ¬f 103 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 71
    · exact p5988176 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 hn u21 u22
    · exact p4962147 u16 hn u17 u18 u19 u20
  have p5988178 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → f 72 → ¬f 88 → f 96 → f 100 → f 102 → ¬f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 127
    · exact p5988133 u2 u17 u19 hn
    · exact p5988177 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u20 u21 u22 hn
  have p5988179 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → f 72 → f 96 → f 100 → f 102 → ¬f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 88
    · exact p54408 u17 hn u18
    · exact p5988178 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 hn u18 u19 u20 u21
  have p5988180 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → f 72 → ¬f 87 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
    by_cases hn : f 96
    · exact p5988179 u0 u2 u3 u4 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 hn u23 u24 u25
    · exact p5988172 u0 u1 u3 u5 u6 u8 u15 u21 u22 hn u26 u27
  have p5988181 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 54 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → f 72 → ¬f 87 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
    by_cases hn : f 53
    · exact p54217 hn u14 u16
    · exact p5988180 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p5988182 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 34 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
    by_cases hn : f 54
    · exact p5988181 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15 u16 u17 u18 u19 u21 u22 u23 u24 u25 u26 u27 u28
    · exact p5986055 u3 u4 u5 u8 u9 hn u16 u17 u20
  have p5988183 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → ¬f 55 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 98 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
    by_cases hn : f 34
    · exact p3459752 u0 hn u23 u24
    · exact p5988182 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u24 u25 u26 u27 u28
  have p5988184 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → f 23 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 98 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
    by_cases hn : f 55
    · exact p5986004 u3 hn u20 u25
    · exact p5988183 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p5988185 : (f 2 → ¬f 10 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 98 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 23
    · exact p5988184 u0 u1 u2 u3 hn u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    · exact p5985851 u3 hn u19
  have p5988186 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 98 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 10
    · exact p5986169 hn u8 u15
    · exact p5988185 u0 hn u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
  have p5988187 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 87 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 104 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 98
    · exact p5988186 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 hn u21 u22 u23 u25 u26
    · exact p5985967 u5 u9 u16 hn u21 u24 u25
  have p5988188 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → f 67 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 104 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 87
    · exact p4962206 u15 u16 u18 u19 hn u24
    · exact p5988187 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u19 hn u20 u21 u22 u23 u24 u25 u26
  have p5988189 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 104 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 67
    · exact p5988188 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    · exact p5985963 u2 u15 hn
  have p5988190 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → f 42 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 104 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
    by_cases hn : f 2
    · exact p5988189 hn u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
    · exact p5760893 hn u14
  have p5988191 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 104 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
    by_cases hn : f 42
    · exact p5988190 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
    · exact p5985825 u1 hn u23
  have p5988192 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → ¬f 94 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
    by_cases hn : f 104
    · exact p5973 u17 u19 u20 hn
    · exact p5988191 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 hn u22 u23
  have p5988193 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → ¬f 70 → f 72 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 94
    · exact p5986100 u14 u17 hn u18 u19
    · exact p5988192 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 hn u18 u19 u20 u21 u22
  have p5988194 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → f 72 → f 100 → f 102 → ¬f 103 → ¬f 106 → ¬f 118 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 70
    · exact p54290 hn u16 u18
    · exact p5988193 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 hn u16 u17 u18 u19 u20 u21
  have p5988195 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 66 → ¬f 68 → ¬f 69 → f 72 → f 100 → f 102 → ¬f 103 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 118
    · exact p5985841 u18 hn
    · exact p5988194 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 hn
  have p5988196 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 38 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → f 102 → ¬f 103 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 66
    · exact p5986978 u1 u4 u5 hn u16
    · exact p5988195 u0 u1 u2 u3 u4 u6 u7 u8 u9 u10 u11 u12 u13 hn u14 u15 u16 u17 u18 u19 u20
  have p5988197 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 38 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → f 102 → ¬f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 106
    · exact p5986091 u1 u5 u16 u17 hn
    · exact p5988196 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 hn
  have p5988198 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 38 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → ¬f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 102
    · exact p5988197 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 hn u18
    · exact p5985957 u5 hn
  have p5988199 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → ¬f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 38
    · exact p5988100 u1 hn u15
    · exact p5988198 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p5988200 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 103
    · exact p5987771 u1 u15 hn
    · exact p5988199 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn
  have p5988201 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 40
    · exact p2352 u5 hn u7 u10
    · exact p5988200 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p5988202 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 39
    · exact p5988201 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    · exact p5987691 u1 hn u13
  have p5988203 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
    by_cases hn : f 50
    · exact p5985803 hn u8
    · exact p5988202 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12 u13
  have p5988204 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    by_cases hn : f 51
    · exact p5985801 hn u7
    · exact p5988203 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12
  have p5988205 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 16
    · exact p5985985 hn u0 u5
    · exact p5988204 hn u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p5988206 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 44
    · exact p5985815 hn u4
    · exact p5988205 u0 u1 u2 u3 hn u4 u5 u6 u7 u8 u9 u10
  have p5988207 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 68
    · exact p5747690 u0 u3 hn u8
    · exact p5988206 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9
  have p5988208 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 64 → ¬f 69 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 56
    · exact p5988207 u0 u1 u2 u3 u4 hn u5 u6 u7 u8
    · exact p5985790 u0 hn
  have p5988209 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 64 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 69
    · exact p5985821 u0 hn
    · exact p5988208 u0 u1 u2 u3 u4 u5 hn u6 u7
  have p5988210 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 48
    · exact p5988209 u0 u1 u2 u3 hn u4 u5 u6
    · exact p5985795 u0 hn
  have p5988211 : (¬f 20 → f 32 → ¬f 36 → ¬f 64 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 28
    · exact p5985811 hn u1
    · exact p5988210 u0 hn u1 u2 u3 u4 u5
  have p5988212 : (¬f 20 → f 32 → ¬f 36 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 64
    · exact p5985919 u1 hn
    · exact p5988211 u0 u1 u2 hn u3 u4
  have p5988213 : (¬f 20 → ¬f 36 → f 72 → f 100 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 32
    · exact p5988212 u0 hn u1 u2 u3
    · exact p5987423 hn u1 u2
  have p5988214 : (¬f 20 → f 72 → f 100 → False) := by
    intro u0 u1 u2
    by_cases hn : f 36
    · exact p5987425 hn
    · exact p5988213 u0 hn u1 u2
  have p5988215 : (¬f 20 → f 72 → False) := by
    intro u0 u1
    by_cases hn : f 100
    · exact p5988214 u0 u1 hn
    · exact p5987427 hn
  have p5988216 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 90 → ¬f 99 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 71
    · exact p5986154 u0 u1 u3 u4 hn u5 u6
    · exact p5986142 u0 u1 u2 u3 u4 hn u5
  have p5988217 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 99
    · exact p5986157 u0 u1 u2 u3 u4 u5 hn
    · exact p5988216 u0 u1 u2 u3 u4 u5 hn
  have p5988218 : (f 2 → f 20 → f 48 → ¬f 56 → f 90 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 36
    · exact p5987425 hn
    · exact p5988217 u0 u1 hn u2 u3 u4
  have p5988219 : (¬f 16 → ¬f 27 → f 39 → ¬f 40 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 99 → f 106 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 91
    · exact p5986113 u0 u2 u3 u4 u5 u6 u7 hn u8 u9 u10
    · exact p1669072 u1 hn
  have p5988220 : (¬f 16 → ¬f 27 → f 39 → f 47 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 99 → f 106 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 40
    · exact p2318 u2 hn u3 u4
    · exact p5988219 u0 u1 u2 hn u4 u5 u6 u7 u8 u9 u10
  have p5988221 : (¬f 16 → ¬f 27 → f 47 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 99 → ¬f 103 → f 106 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 39
    · exact p5988220 u0 u1 hn u2 u3 u4 u5 u6 u7 u9 u10
    · exact p5819733 hn u8
  have p5988222 : (¬f 7 → ¬f 16 → f 20 → f 23 → f 32 → f 47 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 103 → f 106 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 27
    · exact p5813074 u0 u1 u2 u3 hn u4 u8 u10 u14 u15
    · exact p5988221 u1 hn u5 u6 u7 u8 u9 u11 u12 u13 u16
  have p5988223 : (¬f 7 → ¬f 16 → f 20 → f 32 → f 47 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 103 → f 106 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 23
    · exact p5988222 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    · exact p5893113 hn u6 u9
  have p5988224 : (¬f 7 → ¬f 16 → f 20 → f 32 → ¬f 42 → f 47 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 103 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 106
    · exact p5988223 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 hn u13 u14 u15
    · exact p5893109 u4 u7 hn
  have p5988225 : (¬f 7 → ¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 103 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 47
    · exact p5988224 u0 u1 u2 u3 u5 hn u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    · exact p5985893 u1 u4 u6 hn u7 u9 u16
  have p5988226 : (¬f 7 → ¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 71 → f 72 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 103
    · exact p4437 u10 u11 u12 hn
    · exact p5988225 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u13 u14 u15 hn u16 u17 u18
  have p5988227 : (¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 71 → f 72 → ¬f 75 → ¬f 87 → ¬f 99 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 7
    · exact p4438 hn u9 u10 u11
    · exact p5988226 hn u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p5988228 : (¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 71 → f 72 → ¬f 75 → ¬f 87 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 99
    · exact p54274 u9 u10 hn
    · exact p5988227 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn u14 u15 u16
  have p5988229 : (¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 71 → f 72 → ¬f 75 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 87
    · exact p4436 u9 u10 u11 hn
    · exact p5988228 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hn u13 u14 u15
  have p5988230 : (¬f 16 → f 20 → f 32 → f 38 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 75
    · exact p5968477 u9 u11 hn
    · exact p5988229 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 hn u13 u14 u15
  have p5988231 : (¬f 16 → f 20 → f 32 → ¬f 42 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 102 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 38
    · exact p5988230 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15
    · exact p5985957 hn u12
  have p5988232 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 102 → ¬f 151 → ¬f 160 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 42
    · exact p5985846 u2 hn u7
    · exact p5988231 u0 u1 u3 hn u4 u5 u6 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p5988233 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 102 → f 140 → ¬f 151 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 160
    · exact p1855 u14 hn
    · exact p5988232 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u15 hn u16
  have p5988234 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 102 → f 140 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 151
    · exact p1321 u14 hn
    · exact p5988233 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15
  have p5988235 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 71 → f 72 → ¬f 102 → f 140 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 176
    · exact p2935 u14 hn
    · exact p5988234 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn
  have p5988236 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → f 96 → ¬f 102 → f 140 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 71
    · exact p5988235 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 hn u12 u15 u16
    · exact p5986400 u4 u7 hn u12 u13 u14
  have p5988237 : (¬f 16 → f 20 → f 26 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → f 58 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → f 96 → f 140 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 102
    · exact p5986208 u4 u7 u12 u14 hn
    · exact p5988236 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15
  have p5988238 : (f 2 → ¬f 4 → ¬f 16 → f 20 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → f 96 → f 140 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 58
    · exact p5988237 u2 u3 u4 u7 u8 u9 u10 u11 hn u12 u13 u14 u15 u16 u17 u18
    · exact p5985970 u0 u1 u2 u4 u5 u6 u9 hn u16
  have p5988239 : (f 2 → ¬f 4 → ¬f 16 → f 20 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → f 96 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 140
    · exact p5988238 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 hn
    · exact p5985973 u0 u2 u3 u4 u9 hn
  have p5988240 : (f 2 → ¬f 4 → ¬f 16 → f 20 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 96
    · exact p5988239 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn
    · exact p5986013 u0 u2 u3 u4 u7 u9 u12 hn
  have p5988241 : (f 2 → ¬f 4 → ¬f 16 → f 20 → f 26 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 30
    · exact p54129 u4 hn u6
    · exact p5988240 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p5988242 : (f 2 → ¬f 4 → ¬f 16 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → ¬f 90 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 26
    · exact p5988241 u0 u1 u2 u3 hn u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    · exact p5893163 hn u9 u14
  have p5988243 : (f 2 → ¬f 4 → ¬f 16 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
    by_cases hn : f 90
    · exact p5988218 u0 u3 u8 u9 hn
    · exact p5988242 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn
  have p5988244 : (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    by_cases hn : f 16
    · exact p5985858 hn u4 u7
    · exact p5988243 u0 u1 hn u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p5988245 : (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 56 → ¬f 64 → ¬f 66 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 44
    · exact p5985815 hn u6
    · exact p5988244 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11
  have p5988246 : (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 66
    · exact p54237 hn u9
    · exact p5988245 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10
  have p5988247 : (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 48
    · exact p5988246 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9
    · exact p5985793 hn u6
  have p5988248 : (¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 2
    · exact p5988247 hn u0 u1 u2 u3 u4 u5 u6 u7 u8
    · exact p5782395 hn u5
  have p5988249 : (¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 67
    · exact p5988248 u0 u1 u2 u3 u4 u5 u6 hn u7
    · exact p5820656 u5 hn
  have p5988250 : (f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 4
    · exact p5985872 hn u0
    · exact p5988249 hn u0 u1 u2 u3 u4 u5 u6
  have p5988251 : (f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 56
    · exact p5985799 u0 hn
    · exact p5988250 u0 u1 u2 u3 hn u4 u5
  have p5988252 : (¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 20
    · exact p5988251 hn u0 u1 u2 u3 u4
    · exact p5988215 hn u4
  have p5988253 : (¬f 28 → f 32 → ¬f 36 → f 72 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 64
    · exact p5985919 u1 hn
    · exact p5988252 u0 u1 u2 hn u3
  have p5988254 : (f 32 → ¬f 36 → f 72 → False) := by
    intro u0 u1 u2
    by_cases hn : f 28
    · exact p5985811 hn u0
    · exact p5988253 hn u0 u1 u2
  have p5988255 : (¬f 36 → f 72 → False) := by
    intro u0 u1
    by_cases hn : f 32
    · exact p5988254 hn u0 u1
    · exact p5987423 hn u0 u1
  have p5988256 : (f 72 → False) := by
    intro u0
    by_cases hn : f 36
    · exact p5987425 hn
    · exact p5988255 hn u0
  have p5988257 : (¬f 56 → False) := by
    intro u0
    by_cases hn : f 72
    · exact p5988256 hn
    · exact p5893102 u0 hn
  have p5988258 : (¬f 20 → False) := by
    intro u0
    by_cases hn : f 72
    · exact p5988256 hn
    · exact p5985819 u0 hn
  have p5988259 : (f 20 → False) := by
    intro u0
    by_cases hn : f 56
    · exact p5985799 u0 hn
    · exact p5988257 hn
  have p5988260 : (False) := by
    by_cases hn : f 20
    · exact p5988259 hn
    · exact p5988258 hn
  exact p5988260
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
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n≤128 then
  ∃ i, (z i).2.val=(n-1)%64∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n≤192 then n-129=(z 0).2.val∨ n-129=(z 51).2.val else n-193 ∈ d
 ∀ c∈([[-30,-54],[-26,-30,-32],[-53,-54,-56],[-66,-67],[-67,-71,-99],[-70,-72,-102],[-72,-88,-96],[27,91],[-2,-34,-98,-100],[68,71,-72,88,-100,-102],[-67,68,70,-72,-87,104],[20,36,-68,-72],[2,66],[2,56],[7,16,-20,-23,-27,-32,64,87,151,160],[39,103],[56,67],[56,72],[42,56,106],[23,56,87],[26,56,90],[66,-71,-75],[20,56],[48,56],[20,48],[-20,-56],[-51,-56],[-50,-56],[-28,-32],[-44,-48],[20,72],[20,-69],[20,42,106],[20,63,127],[-102,-118]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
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
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n≤128 then
  ∃ i, (z i).2.val=(n-1)%64∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n≤192 then n-129=(z 0).2.val∨ n-129=(z 51).2.val else n-193 ∈ d
 ∀ c∈([[-26,-42,-58],[20,23,87],[-16,-32,-48],[-4,-20],[16,-38,44,47,-48,64,176],[-32,-64],[38,102],[20,66,67],[36,44,68,98,-100,104,106],[-2,4,16,-26,28,30,44,58,90],[-2,16,-20,-26,44,140],[-16,20,-48],[20,-55,87,103],[-2,16,-20,-26,-32,44,64,96],[20,-23,28,36,-39,54,-56,64,69],[20,38,-72,-100,-106],[68,-72,-94,-100,-102],[16,-39,44,-48,-56,-63,176],[16,-39,40,-48,56,64,75,-91,99,-106,176],[-2,-20,36,-48,56,71,-90],[-2,-20,-48,56,-71,-90,99],[-2,-20,36,-48,56,-90,-99],[-10,-42,-67],[36,56,-72,-96,-102],[36,56,71,-72,90,-96],[-2,20,28,36,40,47,50,51,53,55,64,99,103,127,-176],[20,36,38,-66,-72],[32,36,-72],[-36],[100],[20,39,-72],[20,-72,-103],[20,-38,-72],[20,-72,-96,-127],[-2,10,20,-23,28,30,-32,34,-39,40,-42,-48,53,55,-56,64,87,94,96,106,118]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z∧
 (∀ i j, ((z i).1=(z j).1∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val))∨
 ((z i).1≠(z j).1∧ (z i).2=(z j).2)↔i.val+1=j.val∨ j.val+1=i.val)∧
 (z 0).1=(z 51).1∧ w.Nodup∧ d.Nodup∧ w.length=46∧ d.length=6∧
 (∀ x,x ∈ w↔∃ i,(z i).2.val=x)∧
 (∀ x,x ∈ d↔∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1)∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2)∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9)∧
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n≤128 then
  ∃ i, (z i).2.val=(n-1)%64∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n≤192 then n-129=(z 0).2.val∨ n-129=(z 51).2.val else n-193 ∈ d
 ∀ c∈([[-140,-151],[-140,-160],[-39,-40,-47,-48],[-39,-40,-48,-56],[-39,-47,-48,-63],[-140,-176],[-67,-71,-72,-87],[-67,-71,-72,-103],[-7,-67,-71,-72],[-72,-100,-102,-104]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro ha hb hr ex
  obtain ⟨z,w,d,h⟩ := ex
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  exact tail f (ha z w d h) (hb z w d h) (hr z w d h)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2
