import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1
private theorem tail : ∀ (f : Nat → Prop), (∀ c∈([[-6,-70],[-100,-104,-120],[-82,-98,-114],[44,46,47,-48,64,112,176],[12,36,-67,-76,80,92,-100,104,-106,116],[66,-98,102,106,114],[-59,-60,91,107,127],[12,-67,-76,80,92,-100,-107],[-46,-48,-62,102,106],[6,34,-38,46,-48,54,102,166],[36,98,99,-100,104,116],[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[12,-26,43,120],[12,66,-67,-96,-100,112,120,124],[-84,-96,-120,-126],[-24,36,-56,100,-126,-127],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[-48,-84,-96,100,-116,-127],[66,-75,-83],[12,63,127],[20,82,92,-100,-120],[-48,-67,-96,-100,-116,124],[-48,62,66,-84,-96,-100,124],[12,66,-70,75,-76,90,92],[-20,-42,-43,-48,-62,-63,112,124],[47,59,61,-63,64,127,-176],[-20,-43,44,58,-62,-63,124,188],[-12],[67],[-73],[-66],[-36,-40,-96],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[-32,-62,-84,-120],[-39],[-20,23,-52,-63],[36,-100,-103,-127],[84],[-92],[-88],[-99,100,-103],[-87,-100,-103],[-102],[103],[-71],[-91],[-36,-52,-120],[-36,100],[-36,75],[32,44,47,52,59,-60,-63,64,68,-70,71,73,-76,79,80,83,-84,87,88,91,92,-96,99,102,-103,104,107,116,124,127]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → (∀ c∈([[-43,-47,-48,-63],[-166,-176],[-176,-188],[-54,-58,-61,-62],[-48,-60,-62,-64],[-67,-75,-76,-79],[-34,-98,-100,-114],[-67,-99,-100,-103],[27,36,91,100],[36,38,100,102],[38,42,102,106]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → ∀ c∈([[-43,-47,-48,-63],[-48,-60,-62,-64],[-34,-98,-100,-114],[-67,-99,-100,-103],[27,36,91,100],[36,38,100,102],[-6,-70],[-100,-104,-120],[-82,-98,-114],[44,46,47,-48,64,112,176],[12,36,-67,-76,80,92,-100,104,-106,116],[66,-98,102,106,114],[-59,-60,91,107,127],[12,-67,-76,80,92,-100,-107],[-46,-48,-62,102,106],[36,98,99,-100,104,116],[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[12,-26,43,120],[12,66,-67,-96,-100,112,120,124],[-84,-96,-120,-126],[-24,36,-56,100,-126,-127],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[-48,-84,-96,100,-116,-127],[12,63,127],[-48,-67,-96,-100,-116,124],[-48,62,66,-84,-96,-100,124],[12,66,-70,75,-76,90,92],[-12],[67],[-73],[-66],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[-20,23,-52,-63],[36,-100,-103,-127],[84],[-92],[-99,100,-103],[-102],[103],[-71],[-91],[-36],[6,34,-43,44,46,47,-48,59,-62,-63,64,82,92,-100,102,106,112,-120,124,127,-176]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs := by
  classical
  intro f hl hr
  have p53985 : (f 6 → f 70 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-6,-70] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 6 at hv
      exact hv u0
    · change ¬f 70 at hv
      exact hv u1
  have p54453 : (f 100 → f 104 → f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-100,-104,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 100 at hv
      exact hv u0
    · change ¬f 104 at hv
      exact hv u1
    · change ¬f 120 at hv
      exact hv u2
  have p54503 : (f 82 → f 98 → f 114 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-82,-98,-114] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 82 at hv
      exact hv u0
    · change ¬f 98 at hv
      exact hv u1
    · change ¬f 114 at hv
      exact hv u2
  have p100667 : (¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([44,46,47,-48,64,112,176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 44 at hv
      exact u0 hv
    · change f 46 at hv
      exact u1 hv
    · change f 47 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change f 112 at hv
      exact u5 hv
    · change f 176 at hv
      exact u6 hv
  have p755982 : (¬f 12 → ¬f 36 → f 67 → f 76 → ¬f 80 → ¬f 92 → f 100 → ¬f 104 → f 106 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    obtain ⟨n,hn,hv⟩ := hl ([12,36,-67,-76,80,92,-100,104,-106,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change ¬f 67 at hv
      exact hv u2
    · change ¬f 76 at hv
      exact hv u3
    · change f 80 at hv
      exact u4 hv
    · change f 92 at hv
      exact u5 hv
    · change ¬f 100 at hv
      exact hv u6
    · change f 104 at hv
      exact u7 hv
    · change ¬f 106 at hv
      exact hv u8
    · change f 116 at hv
      exact u9 hv
  have p758754 : (¬f 66 → f 98 → ¬f 102 → ¬f 106 → ¬f 114 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([66,-98,102,106,114] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 66 at hv
      exact u0 hv
    · change ¬f 98 at hv
      exact hv u1
    · change f 102 at hv
      exact u2 hv
    · change f 106 at hv
      exact u3 hv
    · change f 114 at hv
      exact u4 hv
  have p884709 : (f 59 → f 60 → ¬f 91 → ¬f 107 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([-59,-60,91,107,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 59 at hv
      exact hv u0
    · change ¬f 60 at hv
      exact hv u1
    · change f 91 at hv
      exact u2 hv
    · change f 107 at hv
      exact u3 hv
    · change f 127 at hv
      exact u4 hv
  have p1664994 : (¬f 12 → f 67 → f 76 → ¬f 80 → ¬f 92 → f 100 → f 107 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([12,-67,-76,80,92,-100,-107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change ¬f 67 at hv
      exact hv u1
    · change ¬f 76 at hv
      exact hv u2
    · change f 80 at hv
      exact u3 hv
    · change f 92 at hv
      exact u4 hv
    · change ¬f 100 at hv
      exact hv u5
    · change ¬f 107 at hv
      exact hv u6
  have p1974111 : (f 46 → f 48 → f 62 → ¬f 102 → ¬f 106 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([-46,-48,-62,102,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change ¬f 46 at hv
      exact hv u0
    · change ¬f 48 at hv
      exact hv u1
    · change ¬f 62 at hv
      exact hv u2
    · change f 102 at hv
      exact u3 hv
    · change f 106 at hv
      exact u4 hv
  have p2337765 : (¬f 6 → ¬f 34 → f 38 → ¬f 46 → f 48 → ¬f 54 → ¬f 102 → ¬f 166 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := hl ([6,34,-38,46,-48,54,102,166] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 6 at hv
      exact u0 hv
    · change f 34 at hv
      exact u1 hv
    · change ¬f 38 at hv
      exact hv u2
    · change f 46 at hv
      exact u3 hv
    · change ¬f 48 at hv
      exact hv u4
    · change f 54 at hv
      exact u5 hv
    · change f 102 at hv
      exact u6 hv
    · change f 166 at hv
      exact u7 hv
  have p2614608 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([36,98,99,-100,104,116] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 98 at hv
      exact u1 hv
    · change f 99 at hv
      exact u2 hv
    · change ¬f 100 at hv
      exact hv u3
    · change f 104 at hv
      exact u4 hv
    · change f 116 at hv
      exact u5 hv
  have p3926048 : (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([-67,70,-76,-96,-103,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change f 70 at hv
      exact u1 hv
    · change ¬f 76 at hv
      exact hv u2
    · change ¬f 96 at hv
      exact hv u3
    · change ¬f 103 at hv
      exact hv u4
    · change ¬f 120 at hv
      exact hv u5
  have p4929196 : (¬f 2 → ¬f 36 → ¬f 100 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([2,36,100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 2 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change f 100 at hv
      exact u2 hv
  have p5186161 : (¬f 12 → ¬f 43 → ¬f 107 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([12,43,107] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 43 at hv
      exact u1 hv
    · change f 107 at hv
      exact u2 hv
  have p5197973 : (¬f 12 → f 26 → ¬f 43 → ¬f 120 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([12,-26,43,120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change ¬f 26 at hv
      exact hv u1
    · change f 43 at hv
      exact u2 hv
    · change f 120 at hv
      exact u3 hv
  have p5232319 : (¬f 12 → ¬f 66 → f 67 → f 96 → f 100 → ¬f 112 → ¬f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := hl ([12,66,-67,-96,-100,112,120,124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 66 at hv
      exact u1 hv
    · change ¬f 67 at hv
      exact hv u2
    · change ¬f 96 at hv
      exact hv u3
    · change ¬f 100 at hv
      exact hv u4
    · change f 112 at hv
      exact u5 hv
    · change f 120 at hv
      exact u6 hv
    · change f 124 at hv
      exact u7 hv
  have p5387149 : (f 84 → f 96 → f 120 → f 126 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([-84,-96,-120,-126] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 84 at hv
      exact hv u0
    · change ¬f 96 at hv
      exact hv u1
    · change ¬f 120 at hv
      exact hv u2
    · change ¬f 126 at hv
      exact hv u3
  have p5400265 : (f 24 → ¬f 36 → f 56 → ¬f 100 → f 126 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([-24,36,-56,100,-126,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 24 at hv
      exact hv u0
    · change f 36 at hv
      exact u1 hv
    · change ¬f 56 at hv
      exact hv u2
    · change f 100 at hv
      exact u3 hv
    · change ¬f 126 at hv
      exact hv u4
    · change ¬f 127 at hv
      exact hv u5
  have p5421057 : (¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 64 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 99 → f 103 → f 120 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    obtain ⟨n,hn,hv⟩ := hl ([39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 39 at hv
      exact u0 hv
    · change f 40 at hv
      exact u1 hv
    · change f 44 at hv
      exact u2 hv
    · change ¬f 48 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change ¬f 67 at hv
      exact hv u5
    · change f 68 at hv
      exact u6 hv
    · change f 71 at hv
      exact u7 hv
    · change f 73 at hv
      exact u8 hv
    · change f 80 at hv
      exact u9 hv
    · change ¬f 84 at hv
      exact hv u10
    · change f 92 at hv
      exact u11 hv
    · change ¬f 96 at hv
      exact hv u12
    · change f 99 at hv
      exact u13 hv
    · change ¬f 103 at hv
      exact hv u14
    · change ¬f 120 at hv
      exact hv u15
    · change ¬f 127 at hv
      exact hv u16
  have p5423212 : (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([-48,-84,-96,100,-116,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 48 at hv
      exact hv u0
    · change ¬f 84 at hv
      exact hv u1
    · change ¬f 96 at hv
      exact hv u2
    · change f 100 at hv
      exact u3 hv
    · change ¬f 116 at hv
      exact hv u4
    · change ¬f 127 at hv
      exact hv u5
  have p5547749 : (¬f 66 → f 75 → f 83 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([66,-75,-83] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 66 at hv
      exact u0 hv
    · change ¬f 75 at hv
      exact hv u1
    · change ¬f 83 at hv
      exact hv u2
  have p5555292 : (¬f 12 → ¬f 63 → ¬f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([12,63,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 63 at hv
      exact u1 hv
    · change f 127 at hv
      exact u2 hv
  have p5555337 : (¬f 20 → ¬f 82 → ¬f 92 → f 100 → f 120 → False) := by
    intro u0 u1 u2 u3 u4
    obtain ⟨n,hn,hv⟩ := hl ([20,82,92,-100,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · change f 20 at hv
      exact u0 hv
    · change f 82 at hv
      exact u1 hv
    · change f 92 at hv
      exact u2 hv
    · change ¬f 100 at hv
      exact hv u3
    · change ¬f 120 at hv
      exact hv u4
  have p5555611 : (f 48 → f 67 → f 96 → f 100 → f 116 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hl ([-48,-67,-96,-100,-116,124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 48 at hv
      exact hv u0
    · change ¬f 67 at hv
      exact hv u1
    · change ¬f 96 at hv
      exact hv u2
    · change ¬f 100 at hv
      exact hv u3
    · change ¬f 116 at hv
      exact hv u4
    · change f 124 at hv
      exact u5 hv
  have p5555910 : (f 48 → ¬f 62 → ¬f 66 → f 84 → f 96 → f 100 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([-48,62,66,-84,-96,-100,124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 48 at hv
      exact hv u0
    · change f 62 at hv
      exact u1 hv
    · change f 66 at hv
      exact u2 hv
    · change ¬f 84 at hv
      exact hv u3
    · change ¬f 96 at hv
      exact hv u4
    · change ¬f 100 at hv
      exact hv u5
    · change f 124 at hv
      exact u6 hv
  have p5555919 : (¬f 12 → ¬f 66 → f 70 → ¬f 75 → f 76 → ¬f 90 → ¬f 92 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([12,66,-70,75,-76,90,92] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 66 at hv
      exact u1 hv
    · change ¬f 70 at hv
      exact hv u2
    · change f 75 at hv
      exact u3 hv
    · change ¬f 76 at hv
      exact hv u4
    · change f 90 at hv
      exact u5 hv
    · change f 92 at hv
      exact u6 hv
  have p5556158 : (f 20 → f 42 → f 43 → f 48 → f 62 → f 63 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := hl ([-20,-42,-43,-48,-62,-63,112,124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 42 at hv
      exact hv u1
    · change ¬f 43 at hv
      exact hv u2
    · change ¬f 48 at hv
      exact hv u3
    · change ¬f 62 at hv
      exact hv u4
    · change ¬f 63 at hv
      exact hv u5
    · change f 112 at hv
      exact u6 hv
    · change f 124 at hv
      exact u7 hv
  have p5588628 : (¬f 47 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    obtain ⟨n,hn,hv⟩ := hl ([47,59,61,-63,64,127,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 47 at hv
      exact u0 hv
    · change f 59 at hv
      exact u1 hv
    · change f 61 at hv
      exact u2 hv
    · change ¬f 63 at hv
      exact hv u3
    · change f 64 at hv
      exact u4 hv
    · change f 127 at hv
      exact u5 hv
    · change ¬f 176 at hv
      exact hv u6
  have p5665732 : (f 20 → f 43 → ¬f 44 → ¬f 58 → f 62 → f 63 → ¬f 124 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    obtain ⟨n,hn,hv⟩ := hl ([-20,-43,44,58,-62,-63,124,188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change ¬f 20 at hv
      exact hv u0
    · change ¬f 43 at hv
      exact hv u1
    · change f 44 at hv
      exact u2 hv
    · change f 58 at hv
      exact u3 hv
    · change ¬f 62 at hv
      exact hv u4
    · change ¬f 63 at hv
      exact hv u5
    · change f 124 at hv
      exact u6 hv
    · change f 188 at hv
      exact u7 hv
  have p5846214 : (f 12 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-12] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 12 at hv
    exact hv u0
  have p5855348 : (¬f 67 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 67 at hv
    exact u0 hv
  have p5855350 : (f 73 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-73] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 73 at hv
    exact hv u0
  have p5855351 : (f 66 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-66] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 66 at hv
    exact hv u0
  have p5908038 : (f 36 → f 40 → f 96 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-36,-40,-96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 36 at hv
      exact hv u0
    · change ¬f 40 at hv
      exact hv u1
    · change ¬f 96 at hv
      exact hv u2
  have p5959748 : (f 112 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-112] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 112 at hv
    exact hv u0
  have p6062164 : (f 124 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 124 at hv
    exact hv u0
  have p6062166 : (¬f 60 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([60] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 60 at hv
    exact u0 hv
  have p6062169 : (¬f 76 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([76] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 76 at hv
    exact u0 hv
  have p6062171 : (f 44 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-44] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 44 at hv
    exact hv u0
  have p6062173 : (f 68 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-68] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 68 at hv
    exact hv u0
  have p6074231 : (¬f 96 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 96 at hv
    exact u0 hv
  have p6074233 : (f 80 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-80] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 80 at hv
    exact hv u0
  have p6074236 : (¬f 48 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 48 at hv
    exact u0 hv
  have p6078852 : (f 32 → f 62 → f 84 → f 120 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([-32,-62,-84,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 32 at hv
      exact hv u0
    · change ¬f 62 at hv
      exact hv u1
    · change ¬f 84 at hv
      exact hv u2
    · change ¬f 120 at hv
      exact hv u3
  have p6080817 : (f 39 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-39] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 39 at hv
    exact hv u0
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
  have p6085092 : (¬f 36 → f 100 → f 103 → f 127 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hl ([36,-100,-103,-127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change ¬f 100 at hv
      exact hv u1
    · change ¬f 103 at hv
      exact hv u2
    · change ¬f 127 at hv
      exact hv u3
  have p6085411 : (¬f 84 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([84] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 84 at hv
    exact u0 hv
  have p6085414 : (f 92 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-92] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 92 at hv
    exact hv u0
  have p6085416 : (f 88 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-88] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 88 at hv
    exact hv u0
  have p6086076 : (f 99 → ¬f 100 → f 103 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-99,100,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 99 at hv
      exact hv u0
    · change f 100 at hv
      exact u1 hv
    · change ¬f 103 at hv
      exact hv u2
  have p6090095 : (f 87 → f 100 → f 103 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-87,-100,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 87 at hv
      exact hv u0
    · change ¬f 100 at hv
      exact hv u1
    · change ¬f 103 at hv
      exact hv u2
  have p6090385 : (f 102 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 102 at hv
    exact hv u0
  have p6090853 : (¬f 103 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 103 at hv
    exact u0 hv
  have p6090855 : (f 71 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-71] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 71 at hv
    exact hv u0
  have p6090864 : (f 91 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hl ([-91] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 91 at hv
    exact hv u0
  have p6092051 : (f 36 → f 52 → f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hl ([-36,-52,-120] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 36 at hv
      exact hv u0
    · change ¬f 52 at hv
      exact hv u1
    · change ¬f 120 at hv
      exact hv u2
  have p6092273 : (f 36 → ¬f 100 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-36,100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 36 at hv
      exact hv u0
    · change f 100 at hv
      exact u1 hv
  have p6092317 : (f 36 → ¬f 75 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hl ([-36,75] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 36 at hv
      exact hv u0
    · change f 75 at hv
      exact u1 hv
  have p6092327 : (¬f 32 → ¬f 44 → ¬f 47 → ¬f 52 → ¬f 59 → f 60 → f 63 → ¬f 64 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 79 → ¬f 80 → ¬f 83 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
    obtain ⟨n,hn,hv⟩ := hl ([32,44,47,52,59,-60,-63,64,68,-70,71,73,-76,79,80,83,-84,87,88,91,92,-96,99,102,-103,104,107,116,124,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 32 at hv
      exact u0 hv
    · change f 44 at hv
      exact u1 hv
    · change f 47 at hv
      exact u2 hv
    · change f 52 at hv
      exact u3 hv
    · change f 59 at hv
      exact u4 hv
    · change ¬f 60 at hv
      exact hv u5
    · change ¬f 63 at hv
      exact hv u6
    · change f 64 at hv
      exact u7 hv
    · change f 68 at hv
      exact u8 hv
    · change ¬f 70 at hv
      exact hv u9
    · change f 71 at hv
      exact u10 hv
    · change f 73 at hv
      exact u11 hv
    · change ¬f 76 at hv
      exact hv u12
    · change f 79 at hv
      exact u13 hv
    · change f 80 at hv
      exact u14 hv
    · change f 83 at hv
      exact u15 hv
    · change ¬f 84 at hv
      exact hv u16
    · change f 87 at hv
      exact u17 hv
    · change f 88 at hv
      exact u18 hv
    · change f 91 at hv
      exact u19 hv
    · change f 92 at hv
      exact u20 hv
    · change ¬f 96 at hv
      exact hv u21
    · change f 99 at hv
      exact u22 hv
    · change f 102 at hv
      exact u23 hv
    · change ¬f 103 at hv
      exact hv u24
    · change f 104 at hv
      exact u25 hv
    · change f 107 at hv
      exact u26 hv
    · change f 116 at hv
      exact u27 hv
    · change f 124 at hv
      exact u28 hv
    · change f 127 at hv
      exact u29 hv
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-43,-47,-48,-63] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 43 at hv
      exact hv u0
    · change ¬f 47 at hv
      exact hv u1
    · change ¬f 48 at hv
      exact hv u2
    · change ¬f 63 at hv
      exact hv u3
  have p2948 : (f 166 → f 176 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hr ([-166,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 166 at hv
      exact hv u0
    · change ¬f 176 at hv
      exact hv u1
  have p3820 : (f 176 → f 188 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hr ([-176,-188] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 176 at hv
      exact hv u0
    · change ¬f 188 at hv
      exact hv u1
  have p3906 : (f 54 → f 58 → f 61 → f 62 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-54,-58,-61,-62] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 54 at hv
      exact hv u0
    · change ¬f 58 at hv
      exact hv u1
    · change ¬f 61 at hv
      exact hv u2
    · change ¬f 62 at hv
      exact hv u3
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-48,-60,-62,-64] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 48 at hv
      exact hv u0
    · change ¬f 60 at hv
      exact hv u1
    · change ¬f 62 at hv
      exact hv u2
    · change ¬f 64 at hv
      exact hv u3
  have p4628 : (f 67 → f 75 → f 76 → f 79 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-67,-75,-76,-79] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change ¬f 75 at hv
      exact hv u1
    · change ¬f 76 at hv
      exact hv u2
    · change ¬f 79 at hv
      exact hv u3
  have p5700 : (f 34 → f 98 → f 100 → f 114 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-34,-98,-100,-114] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 34 at hv
      exact hv u0
    · change ¬f 98 at hv
      exact hv u1
    · change ¬f 100 at hv
      exact hv u2
    · change ¬f 114 at hv
      exact hv u3
  have p5732 : (f 67 → f 99 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([-67,-99,-100,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change ¬f 67 at hv
      exact hv u0
    · change ¬f 99 at hv
      exact hv u1
    · change ¬f 100 at hv
      exact hv u2
    · change ¬f 103 at hv
      exact hv u3
  have p17283 : (¬f 27 → ¬f 36 → ¬f 91 → ¬f 100 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([27,36,91,100] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 27 at hv
      exact u0 hv
    · change f 36 at hv
      exact u1 hv
    · change f 91 at hv
      exact u2 hv
    · change f 100 at hv
      exact u3 hv
  have p17325 : (¬f 36 → ¬f 38 → ¬f 100 → ¬f 102 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([36,38,100,102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 36 at hv
      exact u0 hv
    · change f 38 at hv
      exact u1 hv
    · change f 100 at hv
      exact u2 hv
    · change f 102 at hv
      exact u3 hv
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hr ([38,42,102,106] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · change f 38 at hv
      exact u0 hv
    · change f 42 at hv
      exact u1 hv
    · change f 102 at hv
      exact u2 hv
    · change f 106 at hv
      exact u3 hv
  have p6092328 : (¬f 32 → ¬f 44 → ¬f 47 → ¬f 52 → ¬f 59 → f 60 → f 63 → ¬f 64 → ¬f 66 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 75 → f 76 → ¬f 79 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 83
    · exact p5547749 u8 u13 hn
    · exact p6092327 u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u14 u15 u16 hn u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p6092329 : (¬f 32 → ¬f 44 → ¬f 47 → ¬f 52 → ¬f 59 → f 60 → f 63 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 75 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 79
    · exact p4628 u9 u14 u15 hn
    · exact p6092328 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 hn u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p6092330 : (¬f 32 → f 36 → ¬f 44 → ¬f 47 → ¬f 52 → ¬f 59 → f 60 → f 63 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 75
    · exact p6092329 u0 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    · exact p6092317 u1 hn
  have p6092331 : (¬f 32 → f 36 → f 43 → ¬f 44 → f 48 → ¬f 52 → ¬f 59 → f 60 → f 63 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
    by_cases hn : f 47
    · exact p2825 u2 hn u4 u8
    · exact p6092330 u0 u1 u3 hn u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p6092332 : (¬f 32 → f 36 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 60 → f 63 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 59
    · exact p884709 hn u6 u20 u27 u30
    · exact p6092331 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p6092333 : (¬f 12 → ¬f 32 → f 36 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 60 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 63
    · exact p6092332 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    · exact p5555292 u0 hn u30
  have p6092334 : (¬f 12 → ¬f 32 → f 36 → ¬f 39 → ¬f 40 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 60 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32
    by_cases hn : f 127
    · exact p5421057 u3 u4 u6 u7 u10 u12 u13 u15 u16 u18 u19 u23 u24 u25 u27 u31 hn
    · exact p6092333 u0 u1 u2 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u32 hn
  have p6092335 : (¬f 12 → ¬f 32 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 52 → f 60 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
    by_cases hn : f 43
    · exact p6092334 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
    · exact p5186161 u0 hn u28
  have p6092336 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 52 → f 60 → f 62 → ¬f 64 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
    by_cases hn : f 32
    · exact p6078852 hn u8 u18 u30
    · exact p6092335 u0 hn u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p6092337 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 52 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
    by_cases hn : f 64
    · exact p4064 u5 u7 u8 hn
    · exact p6092336 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p6092338 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → f 70 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
    by_cases hn : f 52
    · exact p6092051 u1 hn u28
    · exact p6092337 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
  have p6092339 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
    by_cases hn : f 70
    · exact p6092338 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 hn u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
    · exact p3926048 u9 hn u13 u20 u23 u27
  have p6092340 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
    by_cases hn : f 87
    · exact p6090095 hn u21 u23
    · exact p6092339 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 hn u16 u17 u18 u19 u20 u22 u23 u24 u25 u26 u27 u28
  have p6092341 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
    by_cases hn : f 99
    · exact p5732 u9 hn u20 u22
    · exact p6092340 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 hn u20 u21 u22 u23 u24 u25 u26 u27
  have p6092342 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26
    by_cases hn : f 107
    · exact p1664994 u0 u9 u13 u14 u18 u20 hn
    · exact p6092341 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 hn u24 u25 u26
  have p6092343 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25
    by_cases hn : f 104
    · exact p54453 u20 hn u24
    · exact p6092342 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 hn u23 u24 u25
  have p6092344 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
    by_cases hn : f 62
    · exact p6092343 u0 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
    · exact p5555910 u5 hn u7 u14 u18 u19 u24
  have p6092345 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
    by_cases hn : f 116
    · exact p5555611 u5 u8 u18 u19 hn u23
    · exact p6092344 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 hn u22 u23
  have p6092346 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
    by_cases hn : f 120
    · exact p6092345 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 hn u23
    · exact p5232319 u0 u7 u8 u18 u19 u22 hn u23
  have p6092347 : (¬f 12 → f 36 → ¬f 39 → ¬f 40 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 100
    · exact p6092346 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 hn u19 u20 u21 u22
    · exact p6092273 u1 hn
  have p6092348 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 91 → ¬f 92 → f 96 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 40
    · exact p5908038 u1 hn u17
    · exact p6092347 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p6092349 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 92 → f 96 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 91
    · exact p6090864 hn
    · exact p6092348 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15 u16 u17 u18 u19 u20
  have p6092350 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 92 → f 96 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 60
    · exact p6092349 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    · exact p6062166 hn
  have p6092351 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 88
    · exact p6085416 hn
    · exact p6092350 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hn u13 u14 u15 u16 u17 u18
  have p6092352 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 102
    · exact p6090385 hn
    · exact p6092351 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn u15 u16 u17
  have p6092353 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 73 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 71
    · exact p6090855 hn
    · exact p6092352 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p6092354 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 73 → f 76 → f 84 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 80
    · exact p6074233 hn
    · exact p6092353 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 hn u10 u11 u12 u13 u14 u15
  have p6092355 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → f 84 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 73
    · exact p5855350 hn
    · exact p6092354 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9 u10 u11 u12 u13 u14
  have p6092356 : (¬f 12 → f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
    by_cases hn : f 84
    · exact p6092355 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11 u12 u13
    · exact p6085411 hn
  have p6092357 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → ¬f 92 → f 96 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    by_cases hn : f 44
    · exact p6062171 hn
    · exact p6092356 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p6092358 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → ¬f 92 → f 96 → f 103 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 124
    · exact p6062164 hn
    · exact p6092357 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 hn
  have p6092359 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → ¬f 92 → f 103 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 96
    · exact p6092358 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10
    · exact p6074231 hn
  have p6092360 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → f 103 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 92
    · exact p6085414 hn
    · exact p6092359 u0 u1 u2 u3 u4 u5 u6 u7 hn u8 u9
  have p6092361 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → f 76 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 103
    · exact p6092360 u0 u1 u2 u3 u4 u5 u6 u7 hn u8
    · exact p6090853 hn
  have p6092362 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 68 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 76
    · exact p6092361 u0 u1 u2 u3 u4 u5 u6 hn u7
    · exact p6062169 hn
  have p6092363 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 66 → f 67 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 68
    · exact p6062173 hn
    · exact p6092362 u0 u1 u2 u3 u4 u5 hn u6
  have p6092364 : (¬f 12 → f 36 → ¬f 39 → f 48 → f 67 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 66
    · exact p5855351 hn
    · exact p6092363 u0 u1 u2 u3 hn u4 u5
  have p6092365 : (¬f 12 → f 36 → ¬f 39 → f 48 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 67
    · exact p6092364 u0 u1 u2 u3 hn u4
    · exact p5855348 hn
  have p6092366 : (¬f 12 → f 36 → ¬f 39 → ¬f 112 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 48
    · exact p6092365 u0 u1 u2 hn u3
    · exact p6074236 hn
  have p6092367 : (f 36 → ¬f 39 → ¬f 112 → False) := by
    intro u0 u1 u2
    by_cases hn : f 12
    · exact p5846214 hn
    · exact p6092366 hn u0 u1 u2
  have p6092368 : (f 36 → ¬f 112 → False) := by
    intro u0 u1
    by_cases hn : f 39
    · exact p6080817 hn
    · exact p6092367 u0 hn u1
  have p6092369 : (f 36 → False) := by
    intro u0
    by_cases hn : f 112
    · exact p5959748 hn
    · exact p6092368 u0 hn
  have p6092370 : (¬f 6 → ¬f 34 → ¬f 42 → ¬f 46 → f 48 → ¬f 54 → ¬f 102 → ¬f 106 → ¬f 166 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 38
    · exact p2337765 u0 u1 hn u3 u4 u5 u6 u8
    · exact p17335 hn u2 u6 u7
  have p6092371 : (¬f 6 → ¬f 34 → ¬f 42 → ¬f 46 → f 48 → f 58 → f 61 → f 62 → ¬f 102 → ¬f 106 → ¬f 166 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 54
    · exact p3906 hn u5 u6 u7
    · exact p6092370 u0 u1 u2 u3 u4 hn u8 u9 u10
  have p6092372 : (¬f 6 → f 20 → ¬f 34 → ¬f 42 → f 43 → ¬f 44 → ¬f 46 → f 48 → f 61 → f 62 → f 63 → ¬f 102 → ¬f 106 → ¬f 124 → ¬f 166 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 58
    · exact p6092371 u0 u2 u3 u6 u7 hn u8 u9 u11 u12 u14
    · exact p5665732 u1 u4 u5 hn u9 u10 u13 u15
  have p6092373 : (¬f 6 → f 20 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → f 48 → f 61 → f 62 → f 63 → ¬f 102 → ¬f 106 → ¬f 112 → ¬f 124 → ¬f 166 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 42
    · exact p5556158 u1 hn u3 u6 u8 u9 u12 u13
    · exact p6092372 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15
  have p6092374 : (¬f 6 → f 20 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 102 → ¬f 106 → ¬f 112 → ¬f 124 → ¬f 127 → ¬f 166 → f 176 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 61
    · exact p6092373 u0 u1 u2 u3 u4 u5 u7 hn u9 u10 u12 u13 u14 u15 u17 u19
    · exact p5588628 u6 u8 hn u10 u11 u16 u18
  have p6092375 : (¬f 6 → f 20 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 102 → ¬f 106 → ¬f 112 → ¬f 124 → ¬f 127 → f 176 → ¬f 188 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 166
    · exact p2948 hn u17
    · exact p6092374 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn u17 u18
  have p6092376 : (¬f 6 → f 20 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 102 → ¬f 106 → ¬f 112 → ¬f 124 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 188
    · exact p3820 u17 hn
    · exact p6092375 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 hn
  have p6092377 : (¬f 6 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 82 → ¬f 92 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 20
    · exact p6092376 u0 hn u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u14 u15 u16 u18 u19 u20
    · exact p5555337 hn u11 u12 u13 u17
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-43,-47,-48,-63] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-43) (by decide)
    change ¬¬f 43 at h0
    have h1 := hneg (-47) (by decide)
    change ¬¬f 47 at h1
    have h2 := hneg (-48) (by decide)
    change ¬¬f 48 at h2
    have h3 := hneg (-63) (by decide)
    change ¬¬f 63 at h3
    exact p2825 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-48,-60,-62,-64] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-48) (by decide)
    change ¬¬f 48 at h0
    have h1 := hneg (-60) (by decide)
    change ¬¬f 60 at h1
    have h2 := hneg (-62) (by decide)
    change ¬¬f 62 at h2
    have h3 := hneg (-64) (by decide)
    change ¬¬f 64 at h3
    exact p4064 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-34,-98,-100,-114] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-34) (by decide)
    change ¬¬f 34 at h0
    have h1 := hneg (-98) (by decide)
    change ¬¬f 98 at h1
    have h2 := hneg (-100) (by decide)
    change ¬¬f 100 at h2
    have h3 := hneg (-114) (by decide)
    change ¬¬f 114 at h3
    exact p5700 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-67,-99,-100,-103] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-67) (by decide)
    change ¬¬f 67 at h0
    have h1 := hneg (-99) (by decide)
    change ¬¬f 99 at h1
    have h2 := hneg (-100) (by decide)
    change ¬¬f 100 at h2
    have h3 := hneg (-103) (by decide)
    change ¬¬f 103 at h3
    exact p5732 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([27,36,91,100] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (27) (by decide)
    change ¬f 27 at h0
    have h1 := hneg (36) (by decide)
    change ¬f 36 at h1
    have h2 := hneg (91) (by decide)
    change ¬f 91 at h2
    have h3 := hneg (100) (by decide)
    change ¬f 100 at h3
    exact p17283 h0 h1 h2 h3
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([36,38,100,102] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (36) (by decide)
    change ¬f 36 at h0
    have h1 := hneg (38) (by decide)
    change ¬f 38 at h1
    have h2 := hneg (100) (by decide)
    change ¬f 100 at h2
    have h3 := hneg (102) (by decide)
    change ¬f 102 at h3
    exact p17325 h0 h1 h2 h3
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-6,-70] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-6) (by decide)
    change ¬¬f 6 at h0
    have h1 := hneg (-70) (by decide)
    change ¬¬f 70 at h1
    exact p53985 (Classical.byContradiction h0) (Classical.byContradiction h1)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-100,-104,-120] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-100) (by decide)
    change ¬¬f 100 at h0
    have h1 := hneg (-104) (by decide)
    change ¬¬f 104 at h1
    have h2 := hneg (-120) (by decide)
    change ¬¬f 120 at h2
    exact p54453 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-82,-98,-114] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-82) (by decide)
    change ¬¬f 82 at h0
    have h1 := hneg (-98) (by decide)
    change ¬¬f 98 at h1
    have h2 := hneg (-114) (by decide)
    change ¬¬f 114 at h2
    exact p54503 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([44,46,47,-48,64,112,176] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (44) (by decide)
    change ¬f 44 at h0
    have h1 := hneg (46) (by decide)
    change ¬f 46 at h1
    have h2 := hneg (47) (by decide)
    change ¬f 47 at h2
    have h3 := hneg (-48) (by decide)
    change ¬¬f 48 at h3
    have h4 := hneg (64) (by decide)
    change ¬f 64 at h4
    have h5 := hneg (112) (by decide)
    change ¬f 112 at h5
    have h6 := hneg (176) (by decide)
    change ¬f 176 at h6
    exact p100667 h0 h1 h2 (Classical.byContradiction h3) h4 h5 h6
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,36,-67,-76,80,92,-100,104,-106,116] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (36) (by decide)
    change ¬f 36 at h1
    have h2 := hneg (-67) (by decide)
    change ¬¬f 67 at h2
    have h3 := hneg (-76) (by decide)
    change ¬¬f 76 at h3
    have h4 := hneg (80) (by decide)
    change ¬f 80 at h4
    have h5 := hneg (92) (by decide)
    change ¬f 92 at h5
    have h6 := hneg (-100) (by decide)
    change ¬¬f 100 at h6
    have h7 := hneg (104) (by decide)
    change ¬f 104 at h7
    have h8 := hneg (-106) (by decide)
    change ¬¬f 106 at h8
    have h9 := hneg (116) (by decide)
    change ¬f 116 at h9
    exact p755982 h0 h1 (Classical.byContradiction h2) (Classical.byContradiction h3) h4 h5 (Classical.byContradiction h6) h7 (Classical.byContradiction h8) h9
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([66,-98,102,106,114] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (66) (by decide)
    change ¬f 66 at h0
    have h1 := hneg (-98) (by decide)
    change ¬¬f 98 at h1
    have h2 := hneg (102) (by decide)
    change ¬f 102 at h2
    have h3 := hneg (106) (by decide)
    change ¬f 106 at h3
    have h4 := hneg (114) (by decide)
    change ¬f 114 at h4
    exact p758754 h0 (Classical.byContradiction h1) h2 h3 h4
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-59,-60,91,107,127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-59) (by decide)
    change ¬¬f 59 at h0
    have h1 := hneg (-60) (by decide)
    change ¬¬f 60 at h1
    have h2 := hneg (91) (by decide)
    change ¬f 91 at h2
    have h3 := hneg (107) (by decide)
    change ¬f 107 at h3
    have h4 := hneg (127) (by decide)
    change ¬f 127 at h4
    exact p884709 (Classical.byContradiction h0) (Classical.byContradiction h1) h2 h3 h4
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,-67,-76,80,92,-100,-107] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (-67) (by decide)
    change ¬¬f 67 at h1
    have h2 := hneg (-76) (by decide)
    change ¬¬f 76 at h2
    have h3 := hneg (80) (by decide)
    change ¬f 80 at h3
    have h4 := hneg (92) (by decide)
    change ¬f 92 at h4
    have h5 := hneg (-100) (by decide)
    change ¬¬f 100 at h5
    have h6 := hneg (-107) (by decide)
    change ¬¬f 107 at h6
    exact p1664994 h0 (Classical.byContradiction h1) (Classical.byContradiction h2) h3 h4 (Classical.byContradiction h5) (Classical.byContradiction h6)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-46,-48,-62,102,106] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-46) (by decide)
    change ¬¬f 46 at h0
    have h1 := hneg (-48) (by decide)
    change ¬¬f 48 at h1
    have h2 := hneg (-62) (by decide)
    change ¬¬f 62 at h2
    have h3 := hneg (102) (by decide)
    change ¬f 102 at h3
    have h4 := hneg (106) (by decide)
    change ¬f 106 at h4
    exact p1974111 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) h3 h4
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([36,98,99,-100,104,116] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (36) (by decide)
    change ¬f 36 at h0
    have h1 := hneg (98) (by decide)
    change ¬f 98 at h1
    have h2 := hneg (99) (by decide)
    change ¬f 99 at h2
    have h3 := hneg (-100) (by decide)
    change ¬¬f 100 at h3
    have h4 := hneg (104) (by decide)
    change ¬f 104 at h4
    have h5 := hneg (116) (by decide)
    change ¬f 116 at h5
    exact p2614608 h0 h1 h2 (Classical.byContradiction h3) h4 h5
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-67,70,-76,-96,-103,-120] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-67) (by decide)
    change ¬¬f 67 at h0
    have h1 := hneg (70) (by decide)
    change ¬f 70 at h1
    have h2 := hneg (-76) (by decide)
    change ¬¬f 76 at h2
    have h3 := hneg (-96) (by decide)
    change ¬¬f 96 at h3
    have h4 := hneg (-103) (by decide)
    change ¬¬f 103 at h4
    have h5 := hneg (-120) (by decide)
    change ¬¬f 120 at h5
    exact p3926048 (Classical.byContradiction h0) h1 (Classical.byContradiction h2) (Classical.byContradiction h3) (Classical.byContradiction h4) (Classical.byContradiction h5)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([2,36,100] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (2) (by decide)
    change ¬f 2 at h0
    have h1 := hneg (36) (by decide)
    change ¬f 36 at h1
    have h2 := hneg (100) (by decide)
    change ¬f 100 at h2
    exact p4929196 h0 h1 h2
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,43,107] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (43) (by decide)
    change ¬f 43 at h1
    have h2 := hneg (107) (by decide)
    change ¬f 107 at h2
    exact p5186161 h0 h1 h2
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,-26,43,120] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (-26) (by decide)
    change ¬¬f 26 at h1
    have h2 := hneg (43) (by decide)
    change ¬f 43 at h2
    have h3 := hneg (120) (by decide)
    change ¬f 120 at h3
    exact p5197973 h0 (Classical.byContradiction h1) h2 h3
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,66,-67,-96,-100,112,120,124] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (66) (by decide)
    change ¬f 66 at h1
    have h2 := hneg (-67) (by decide)
    change ¬¬f 67 at h2
    have h3 := hneg (-96) (by decide)
    change ¬¬f 96 at h3
    have h4 := hneg (-100) (by decide)
    change ¬¬f 100 at h4
    have h5 := hneg (112) (by decide)
    change ¬f 112 at h5
    have h6 := hneg (120) (by decide)
    change ¬f 120 at h6
    have h7 := hneg (124) (by decide)
    change ¬f 124 at h7
    exact p5232319 h0 h1 (Classical.byContradiction h2) (Classical.byContradiction h3) (Classical.byContradiction h4) h5 h6 h7
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-84,-96,-120,-126] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-84) (by decide)
    change ¬¬f 84 at h0
    have h1 := hneg (-96) (by decide)
    change ¬¬f 96 at h1
    have h2 := hneg (-120) (by decide)
    change ¬¬f 120 at h2
    have h3 := hneg (-126) (by decide)
    change ¬¬f 126 at h3
    exact p5387149 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-24,36,-56,100,-126,-127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-24) (by decide)
    change ¬¬f 24 at h0
    have h1 := hneg (36) (by decide)
    change ¬f 36 at h1
    have h2 := hneg (-56) (by decide)
    change ¬¬f 56 at h2
    have h3 := hneg (100) (by decide)
    change ¬f 100 at h3
    have h4 := hneg (-126) (by decide)
    change ¬¬f 126 at h4
    have h5 := hneg (-127) (by decide)
    change ¬¬f 127 at h5
    exact p5400265 (Classical.byContradiction h0) h1 (Classical.byContradiction h2) h3 (Classical.byContradiction h4) (Classical.byContradiction h5)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (39) (by decide)
    change ¬f 39 at h0
    have h1 := hneg (40) (by decide)
    change ¬f 40 at h1
    have h2 := hneg (44) (by decide)
    change ¬f 44 at h2
    have h3 := hneg (-48) (by decide)
    change ¬¬f 48 at h3
    have h4 := hneg (64) (by decide)
    change ¬f 64 at h4
    have h5 := hneg (-67) (by decide)
    change ¬¬f 67 at h5
    have h6 := hneg (68) (by decide)
    change ¬f 68 at h6
    have h7 := hneg (71) (by decide)
    change ¬f 71 at h7
    have h8 := hneg (73) (by decide)
    change ¬f 73 at h8
    have h9 := hneg (80) (by decide)
    change ¬f 80 at h9
    have h10 := hneg (-84) (by decide)
    change ¬¬f 84 at h10
    have h11 := hneg (92) (by decide)
    change ¬f 92 at h11
    have h12 := hneg (-96) (by decide)
    change ¬¬f 96 at h12
    have h13 := hneg (99) (by decide)
    change ¬f 99 at h13
    have h14 := hneg (-103) (by decide)
    change ¬¬f 103 at h14
    have h15 := hneg (-120) (by decide)
    change ¬¬f 120 at h15
    have h16 := hneg (-127) (by decide)
    change ¬¬f 127 at h16
    exact p5421057 h0 h1 h2 (Classical.byContradiction h3) h4 (Classical.byContradiction h5) h6 h7 h8 h9 (Classical.byContradiction h10) h11 (Classical.byContradiction h12) h13 (Classical.byContradiction h14) (Classical.byContradiction h15) (Classical.byContradiction h16)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-48,-84,-96,100,-116,-127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-48) (by decide)
    change ¬¬f 48 at h0
    have h1 := hneg (-84) (by decide)
    change ¬¬f 84 at h1
    have h2 := hneg (-96) (by decide)
    change ¬¬f 96 at h2
    have h3 := hneg (100) (by decide)
    change ¬f 100 at h3
    have h4 := hneg (-116) (by decide)
    change ¬¬f 116 at h4
    have h5 := hneg (-127) (by decide)
    change ¬¬f 127 at h5
    exact p5423212 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) h3 (Classical.byContradiction h4) (Classical.byContradiction h5)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,63,127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (63) (by decide)
    change ¬f 63 at h1
    have h2 := hneg (127) (by decide)
    change ¬f 127 at h2
    exact p5555292 h0 h1 h2
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-48,-67,-96,-100,-116,124] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-48) (by decide)
    change ¬¬f 48 at h0
    have h1 := hneg (-67) (by decide)
    change ¬¬f 67 at h1
    have h2 := hneg (-96) (by decide)
    change ¬¬f 96 at h2
    have h3 := hneg (-100) (by decide)
    change ¬¬f 100 at h3
    have h4 := hneg (-116) (by decide)
    change ¬¬f 116 at h4
    have h5 := hneg (124) (by decide)
    change ¬f 124 at h5
    exact p5555611 (Classical.byContradiction h0) (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3) (Classical.byContradiction h4) h5
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-48,62,66,-84,-96,-100,124] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-48) (by decide)
    change ¬¬f 48 at h0
    have h1 := hneg (62) (by decide)
    change ¬f 62 at h1
    have h2 := hneg (66) (by decide)
    change ¬f 66 at h2
    have h3 := hneg (-84) (by decide)
    change ¬¬f 84 at h3
    have h4 := hneg (-96) (by decide)
    change ¬¬f 96 at h4
    have h5 := hneg (-100) (by decide)
    change ¬¬f 100 at h5
    have h6 := hneg (124) (by decide)
    change ¬f 124 at h6
    exact p5555910 (Classical.byContradiction h0) h1 h2 (Classical.byContradiction h3) (Classical.byContradiction h4) (Classical.byContradiction h5) h6
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([12,66,-70,75,-76,90,92] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (12) (by decide)
    change ¬f 12 at h0
    have h1 := hneg (66) (by decide)
    change ¬f 66 at h1
    have h2 := hneg (-70) (by decide)
    change ¬¬f 70 at h2
    have h3 := hneg (75) (by decide)
    change ¬f 75 at h3
    have h4 := hneg (-76) (by decide)
    change ¬¬f 76 at h4
    have h5 := hneg (90) (by decide)
    change ¬f 90 at h5
    have h6 := hneg (92) (by decide)
    change ¬f 92 at h6
    exact p5555919 h0 h1 (Classical.byContradiction h2) h3 (Classical.byContradiction h4) h5 h6
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-12] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-12) (by decide)
    change ¬¬f 12 at h0
    exact p5846214 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([67] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (67) (by decide)
    change ¬f 67 at h0
    exact p5855348 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-73] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-73) (by decide)
    change ¬¬f 73 at h0
    exact p5855350 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-66] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-66) (by decide)
    change ¬¬f 66 at h0
    exact p5855351 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-112] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-112) (by decide)
    change ¬¬f 112 at h0
    exact p5959748 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-124] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-124) (by decide)
    change ¬¬f 124 at h0
    exact p6062164 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([60] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (60) (by decide)
    change ¬f 60 at h0
    exact p6062166 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([76] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (76) (by decide)
    change ¬f 76 at h0
    exact p6062169 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-44] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-44) (by decide)
    change ¬¬f 44 at h0
    exact p6062171 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-68] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-68) (by decide)
    change ¬¬f 68 at h0
    exact p6062173 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([96] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (96) (by decide)
    change ¬f 96 at h0
    exact p6074231 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-80] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-80) (by decide)
    change ¬¬f 80 at h0
    exact p6074233 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([48] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (48) (by decide)
    change ¬f 48 at h0
    exact p6074236 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-20,23,-52,-63] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-20) (by decide)
    change ¬¬f 20 at h0
    have h1 := hneg (23) (by decide)
    change ¬f 23 at h1
    have h2 := hneg (-52) (by decide)
    change ¬¬f 52 at h2
    have h3 := hneg (-63) (by decide)
    change ¬¬f 63 at h3
    exact p6081009 (Classical.byContradiction h0) h1 (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([36,-100,-103,-127] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (36) (by decide)
    change ¬f 36 at h0
    have h1 := hneg (-100) (by decide)
    change ¬¬f 100 at h1
    have h2 := hneg (-103) (by decide)
    change ¬¬f 103 at h2
    have h3 := hneg (-127) (by decide)
    change ¬¬f 127 at h3
    exact p6085092 h0 (Classical.byContradiction h1) (Classical.byContradiction h2) (Classical.byContradiction h3)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([84] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (84) (by decide)
    change ¬f 84 at h0
    exact p6085411 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-92] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-92) (by decide)
    change ¬¬f 92 at h0
    exact p6085414 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-99,100,-103] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-99) (by decide)
    change ¬¬f 99 at h0
    have h1 := hneg (100) (by decide)
    change ¬f 100 at h1
    have h2 := hneg (-103) (by decide)
    change ¬¬f 103 at h2
    exact p6086076 (Classical.byContradiction h0) h1 (Classical.byContradiction h2)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-102] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-102) (by decide)
    change ¬¬f 102 at h0
    exact p6090385 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([103] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (103) (by decide)
    change ¬f 103 at h0
    exact p6090853 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-71] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-71) (by decide)
    change ¬¬f 71 at h0
    exact p6090855 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-91] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-91) (by decide)
    change ¬¬f 91 at h0
    exact p6090864 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-36] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-36) (by decide)
    change ¬¬f 36 at h0
    exact p6092369 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([6,34,-43,44,46,47,-48,59,-62,-63,64,82,92,-100,102,106,112,-120,124,127,-176] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (6) (by decide)
    change ¬f 6 at h0
    have h1 := hneg (34) (by decide)
    change ¬f 34 at h1
    have h2 := hneg (-43) (by decide)
    change ¬¬f 43 at h2
    have h3 := hneg (44) (by decide)
    change ¬f 44 at h3
    have h4 := hneg (46) (by decide)
    change ¬f 46 at h4
    have h5 := hneg (47) (by decide)
    change ¬f 47 at h5
    have h6 := hneg (-48) (by decide)
    change ¬¬f 48 at h6
    have h7 := hneg (59) (by decide)
    change ¬f 59 at h7
    have h8 := hneg (-62) (by decide)
    change ¬¬f 62 at h8
    have h9 := hneg (-63) (by decide)
    change ¬¬f 63 at h9
    have h10 := hneg (64) (by decide)
    change ¬f 64 at h10
    have h11 := hneg (82) (by decide)
    change ¬f 82 at h11
    have h12 := hneg (92) (by decide)
    change ¬f 92 at h12
    have h13 := hneg (-100) (by decide)
    change ¬¬f 100 at h13
    have h14 := hneg (102) (by decide)
    change ¬f 102 at h14
    have h15 := hneg (106) (by decide)
    change ¬f 106 at h15
    have h16 := hneg (112) (by decide)
    change ¬f 112 at h16
    have h17 := hneg (-120) (by decide)
    change ¬¬f 120 at h17
    have h18 := hneg (124) (by decide)
    change ¬f 124 at h18
    have h19 := hneg (127) (by decide)
    change ¬f 127 at h19
    have h20 := hneg (-176) (by decide)
    change ¬¬f 176 at h20
    exact p6092377 h0 h1 (Classical.byContradiction h2) h3 h4 h5 (Classical.byContradiction h6) h7 (Classical.byContradiction h8) (Classical.byContradiction h9) h10 h11 h12 (Classical.byContradiction h13) h14 h15 h16 (Classical.byContradiction h17) h18 h19 (Classical.byContradiction h20)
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
 ∀ c∈([[-6,-70],[-100,-104,-120],[-82,-98,-114],[44,46,47,-48,64,112,176],[12,36,-67,-76,80,92,-100,104,-106,116],[66,-98,102,106,114],[-59,-60,91,107,127],[12,-67,-76,80,92,-100,-107],[-46,-48,-62,102,106],[6,34,-38,46,-48,54,102,166],[36,98,99,-100,104,116],[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[12,-26,43,120],[12,66,-67,-96,-100,112,120,124],[-84,-96,-120,-126],[-24,36,-56,100,-126,-127],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[-48,-84,-96,100,-116,-127],[66,-75,-83],[12,63,127],[20,82,92,-100,-120],[-48,-67,-96,-100,-116,124],[-48,62,66,-84,-96,-100,124],[12,66,-70,75,-76,90,92],[-20,-42,-43,-48,-62,-63,112,124],[47,59,61,-63,64,127,-176],[-20,-43,44,58,-62,-63,124,188],[-12],[67],[-73],[-66],[-36,-40,-96],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[-32,-62,-84,-120],[-39],[-20,23,-52,-63],[36,-100,-103,-127],[84],[-92],[-88],[-99,100,-103],[-87,-100,-103],[-102],[103],[-71],[-91],[-36,-52,-120],[-36,100],[-36,75],[32,44,47,52,59,-60,-63,64,68,-70,71,73,-76,79,80,83,-84,87,88,91,92,-96,99,102,-103,104,107,116,124,127]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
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
 ∀ c∈([[-43,-47,-48,-63],[-166,-176],[-176,-188],[-54,-58,-61,-62],[-48,-60,-62,-64],[-67,-75,-76,-79],[-34,-98,-100,-114],[-67,-99,-100,-103],[27,36,91,100],[36,38,100,102],[38,42,102,106]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro hl hr z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  exact tail f (hl z w d h) (hr z w d h)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1
