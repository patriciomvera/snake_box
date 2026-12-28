import Lean
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
def H2 : Prop :=
∀ (f : Nat → Prop), (∀ c∈([[-43,-47,-48,-63],[-48,-60,-62,-64],[-34,-98,-100,-114],[-67,-99,-100,-103],[27,36,91,100],[36,38,100,102],[-6,-70],[-100,-104,-120],[-82,-98,-114],[44,46,47,-48,64,112,176],[12,36,-67,-76,80,92,-100,104,-106,116],[66,-98,102,106,114],[-59,-60,91,107,127],[12,-67,-76,80,92,-100,-107],[-46,-48,-62,102,106],[36,98,99,-100,104,116],[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[12,-26,43,120],[12,66,-67,-96,-100,112,120,124],[-84,-96,-120,-126],[-24,36,-56,100,-126,-127],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[-48,-84,-96,100,-116,-127],[12,63,127],[-48,-67,-96,-100,-116,124],[-48,62,66,-84,-96,-100,124],[12,66,-70,75,-76,90,92],[-12],[67],[-73],[-66],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[-20,23,-52,-63],[36,-100,-103,-127],[84],[-92],[-99,100,-103],[-102],[103],[-71],[-91],[-36],[6,34,-43,44,46,47,-48,59,-62,-63,64,82,92,-100,102,106,112,-120,124,127,-176]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs) → ∀ c∈([[-67,70,-76,-96,-103,-120],[2,36,100],[12,43,107],[-84,-96,-120,-126],[-48,-84,-96,100,-116,-127],[12,63,127],[-12],[67],[-112],[-124],[60],[76],[-44],[-68],[96],[-80],[48],[84],[-92],[103],[-36],[-100],[38],[27],[-99],[39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127],[12,66,-70,75,-76,90,92],[-24,36,-56,100,-126,-127],[12,-26,43,120],[-20,23,-52,-63],[-73],[-71]]:List (List Int)), ∃ n∈c,if 0<n then f n.natAbs else ¬f n.natAbs
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  classical
  intro f hb
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hb ([-43,-47,-48,-63] : List Int) (by decide)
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
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hb ([-48,-60,-62,-64] : List Int) (by decide)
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
  have p5700 : (f 34 → f 98 → f 100 → f 114 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hb ([-34,-98,-100,-114] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-67,-99,-100,-103] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([27,36,91,100] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([36,38,100,102] : List Int) (by decide)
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
  have p53985 : (f 6 → f 70 → False) := by
    intro u0 u1
    obtain ⟨n,hn,hv⟩ := hb ([-6,-70] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · change ¬f 6 at hv
      exact hv u0
    · change ¬f 70 at hv
      exact hv u1
  have p54453 : (f 100 → f 104 → f 120 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hb ([-100,-104,-120] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-82,-98,-114] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([44,46,47,-48,64,112,176] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,36,-67,-76,80,92,-100,104,-106,116] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([66,-98,102,106,114] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-59,-60,91,107,127] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,-67,-76,80,92,-100,-107] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-46,-48,-62,102,106] : List Int) (by decide)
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
  have p2614608 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hb ([36,98,99,-100,104,116] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-67,70,-76,-96,-103,-120] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([2,36,100] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,43,107] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,-26,43,120] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,66,-67,-96,-100,112,120,124] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-84,-96,-120,-126] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-24,36,-56,100,-126,-127] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([39,40,44,-48,64,-67,68,71,73,80,-84,92,-96,99,-103,-120,-127] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-48,-84,-96,100,-116,-127] : List Int) (by decide)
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
  have p5555292 : (¬f 12 → ¬f 63 → ¬f 127 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hb ([12,63,127] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change f 12 at hv
      exact u0 hv
    · change f 63 at hv
      exact u1 hv
    · change f 127 at hv
      exact u2 hv
  have p5555611 : (f 48 → f 67 → f 96 → f 100 → f 116 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5
    obtain ⟨n,hn,hv⟩ := hb ([-48,-67,-96,-100,-116,124] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([-48,62,66,-84,-96,-100,124] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([12,66,-70,75,-76,90,92] : List Int) (by decide)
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
  have p5846214 : (f 12 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-12] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 12 at hv
    exact hv u0
  have p5855348 : (¬f 67 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([67] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 67 at hv
    exact u0 hv
  have p5855350 : (f 73 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-73] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 73 at hv
    exact hv u0
  have p5855351 : (f 66 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-66] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 66 at hv
    exact hv u0
  have p5959748 : (f 112 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-112] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 112 at hv
    exact hv u0
  have p6062164 : (f 124 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-124] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 124 at hv
    exact hv u0
  have p6062166 : (¬f 60 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([60] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 60 at hv
    exact u0 hv
  have p6062169 : (¬f 76 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([76] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 76 at hv
    exact u0 hv
  have p6062171 : (f 44 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-44] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 44 at hv
    exact hv u0
  have p6062173 : (f 68 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-68] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 68 at hv
    exact hv u0
  have p6074231 : (¬f 96 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([96] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 96 at hv
    exact u0 hv
  have p6074233 : (f 80 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-80] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 80 at hv
    exact hv u0
  have p6074236 : (¬f 48 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([48] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 48 at hv
    exact u0 hv
  have p6081009 : (f 20 → ¬f 23 → f 52 → f 63 → False) := by
    intro u0 u1 u2 u3
    obtain ⟨n,hn,hv⟩ := hb ([-20,23,-52,-63] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([36,-100,-103,-127] : List Int) (by decide)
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
    obtain ⟨n,hn,hv⟩ := hb ([84] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 84 at hv
    exact u0 hv
  have p6085414 : (f 92 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-92] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 92 at hv
    exact hv u0
  have p6086076 : (f 99 → ¬f 100 → f 103 → False) := by
    intro u0 u1 u2
    obtain ⟨n,hn,hv⟩ := hb ([-99,100,-103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · change ¬f 99 at hv
      exact hv u0
    · change f 100 at hv
      exact u1 hv
    · change ¬f 103 at hv
      exact hv u2
  have p6090385 : (f 102 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-102] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 102 at hv
    exact hv u0
  have p6090853 : (¬f 103 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([103] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change f 103 at hv
    exact u0 hv
  have p6090855 : (f 71 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-71] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 71 at hv
    exact hv u0
  have p6090864 : (f 91 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-91] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 91 at hv
    exact hv u0
  have p6092369 : (f 36 → False) := by
    intro u0
    obtain ⟨n,hn,hv⟩ := hb ([-36] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    change ¬f 36 at hv
    exact hv u0
  have p6092377 : (¬f 6 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 82 → ¬f 92 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → f 176 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    obtain ⟨n,hn,hv⟩ := hb ([6,34,-43,44,46,47,-48,59,-62,-63,64,82,92,-100,102,106,112,-120,124,127,-176] : List Int) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change f 6 at hv
      exact u0 hv
    · change f 34 at hv
      exact u1 hv
    · change ¬f 43 at hv
      exact hv u2
    · change f 44 at hv
      exact u3 hv
    · change f 46 at hv
      exact u4 hv
    · change f 47 at hv
      exact u5 hv
    · change ¬f 48 at hv
      exact hv u6
    · change f 59 at hv
      exact u7 hv
    · change ¬f 62 at hv
      exact hv u8
    · change ¬f 63 at hv
      exact hv u9
    · change f 64 at hv
      exact u10 hv
    · change f 82 at hv
      exact u11 hv
    · change f 92 at hv
      exact u12 hv
    · change ¬f 100 at hv
      exact hv u13
    · change f 102 at hv
      exact u14 hv
    · change f 106 at hv
      exact u15 hv
    · change f 112 at hv
      exact u16 hv
    · change ¬f 120 at hv
      exact hv u17
    · change f 124 at hv
      exact u18 hv
    · change f 127 at hv
      exact u19 hv
    · change ¬f 176 at hv
      exact hv u20
  have p6092378 : (¬f 6 → ¬f 34 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 82 → ¬f 92 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 176
    · exact p6092377 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 hn
    · exact p100667 u3 u4 u5 u6 u10 u16 hn
  have p6092379 : (¬f 6 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 82 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 114 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 34
    · exact p5700 hn u12 u13 u17
    · exact p6092378 u0 hn u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16 u18 u19 u20
  have p6092380 : (¬f 6 → f 43 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 114 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 82
    · exact p54503 hn u11 u16
    · exact p6092379 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 hn u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p6092381 : (¬f 6 → f 43 → ¬f 44 → ¬f 46 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 114 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 47
    · exact p2825 u1 hn u4 u7
    · exact p6092380 u0 u1 u2 u3 hn u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p6092382 : (¬f 6 → f 43 → ¬f 44 → ¬f 46 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 66 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 114
    · exact p6092381 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 hn u16 u17 u18
    · exact p758754 u9 u11 u13 u14 hn
  have p6092383 : (f 43 → ¬f 44 → ¬f 46 → f 48 → ¬f 59 → f 62 → f 63 → ¬f 64 → ¬f 66 → f 70 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 6
    · exact p53985 hn u9
    · exact p6092382 hn u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p6092384 : (f 43 → ¬f 44 → ¬f 46 → f 48 → f 60 → f 62 → f 63 → ¬f 64 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 59
    · exact p884709 hn u4 u10 u16 u20
    · exact p6092383 u0 u1 u2 u3 hn u5 u6 u7 u8 u9 u11 u12 u13 u14 u15 u17 u18 u19 u20
  have p6092385 : (¬f 12 → f 43 → ¬f 44 → ¬f 46 → f 48 → f 60 → f 62 → ¬f 64 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → f 98 → f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 112 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 63
    · exact p6092384 u1 u2 u3 u4 u5 u6 hn u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    · exact p5555292 u0 hn u20
  have p6092386 : (¬f 12 → ¬f 36 → f 43 → ¬f 44 → ¬f 46 → f 48 → f 60 → f 62 → ¬f 64 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → ¬f 99 → f 100 → ¬f 102 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
    by_cases hn : f 98
    · exact p6092385 u0 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hn u14 u15 u17 u18 u19 u21 u22 u23
    · exact p2614608 u1 hn u13 u14 u16 u20
  have p6092387 : (¬f 12 → ¬f 36 → f 43 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 64 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → ¬f 99 → f 100 → ¬f 102 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 46
    · exact p1974111 hn u4 u6 u14 u16
    · exact p6092386 u0 u1 u2 u3 hn u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p6092388 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 64 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → ¬f 99 → f 100 → ¬f 102 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 43
    · exact p6092387 u0 u1 hn u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    · exact p5186161 u0 hn u16
  have p6092389 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 70 → ¬f 91 → ¬f 92 → ¬f 99 → f 100 → ¬f 102 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 64
    · exact p4064 u3 u4 u5 hn
    · exact p6092388 u0 u1 u2 u3 u4 u5 hn u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p6092390 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
    by_cases hn : f 70
    · exact p6092389 u0 u1 u2 u3 u4 u5 u6 hn u9 u10 u12 u13 u14 u16 u17 u18 u19 u20 u21 u22 u23
    · exact p3926048 u7 hn u8 u11 u15 u21
  have p6092391 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 91 → ¬f 92 → f 96 → ¬f 99 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
    by_cases hn : f 127
    · exact p6085092 u1 u13 u15 hn
    · exact p6092390 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 hn
  have p6092392 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 106 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 99
    · exact p5732 u7 hn u12 u14
    · exact p6092391 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 hn u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p6092393 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 107 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
    by_cases hn : f 106
    · exact p755982 u0 u1 u7 u8 u9 u11 u13 u16 hn u19
    · exact p6092392 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 hn u17 u18 u19 u20 u21
  have p6092394 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 104 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
    by_cases hn : f 107
    · exact p1664994 u0 u7 u8 u9 u11 u13 hn
    · exact p6092393 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn u17 u18 u19 u20
  have p6092395 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → f 62 → ¬f 66 → f 67 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 104
    · exact p54453 u13 hn u18
    · exact p6092394 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 hn u16 u17 u18 u19
  have p6092396 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 112 → ¬f 116 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    by_cases hn : f 62
    · exact p6092395 u0 u1 u2 u3 u4 hn u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
    · exact p5555910 u3 hn u5 u9 u12 u13 u19
  have p6092397 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 112 → f 120 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
    by_cases hn : f 116
    · exact p5555611 u3 u6 u12 u13 hn u18
    · exact p6092396 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn u17 u18
  have p6092398 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → ¬f 102 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
    by_cases hn : f 120
    · exact p6092397 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 hn u17
    · exact p5232319 u0 u5 u6 u12 u13 u16 hn u17
  have p6092399 : (¬f 12 → ¬f 36 → ¬f 44 → f 48 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
    by_cases hn : f 102
    · exact p6090385 hn
    · exact p6092398 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 hn u14 u15 u16
  have p6092400 : (¬f 12 → ¬f 36 → ¬f 44 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → f 103 → ¬f 112 → ¬f 124 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    by_cases hn : f 48
    · exact p6092399 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
    · exact p6074236 hn
  have p6092401 : (¬f 12 → ¬f 36 → ¬f 44 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → f 103 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
    by_cases hn : f 124
    · exact p6062164 hn
    · exact p6092400 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hn
  have p6092402 : (¬f 12 → ¬f 36 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → f 103 → ¬f 112 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
    by_cases hn : f 44
    · exact p6062171 hn
    · exact p6092401 u0 u1 hn u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p6092403 : (¬f 12 → ¬f 36 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → ¬f 92 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
    by_cases hn : f 112
    · exact p5959748 hn
    · exact p6092402 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 hn
  have p6092404 : (¬f 12 → ¬f 36 → f 60 → ¬f 66 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
    by_cases hn : f 92
    · exact p6085414 hn
    · exact p6092403 u0 u1 u2 u3 u4 u5 u6 u7 u8 hn u9 u10 u11
  have p6092405 : (¬f 12 → ¬f 36 → f 60 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
    by_cases hn : f 66
    · exact p5855351 hn
    · exact p6092404 u0 u1 u2 hn u3 u4 u5 u6 u7 u8 u9 u10
  have p6092406 : (¬f 12 → ¬f 36 → f 67 → f 76 → ¬f 80 → f 84 → ¬f 91 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
    by_cases hn : f 60
    · exact p6092405 u0 u1 hn u2 u3 u4 u5 u6 u7 u8 u9
    · exact p6062166 hn
  have p6092407 : (¬f 12 → ¬f 36 → f 67 → f 76 → ¬f 80 → f 84 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7 u8
    by_cases hn : f 91
    · exact p6090864 hn
    · exact p6092406 u0 u1 u2 u3 u4 u5 hn u6 u7 u8
  have p6092408 : (¬f 36 → f 67 → f 76 → ¬f 80 → f 84 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6 u7
    by_cases hn : f 12
    · exact p5846214 hn
    · exact p6092407 hn u0 u1 u2 u3 u4 u5 u6 u7
  have p6092409 : (f 67 → f 76 → ¬f 80 → f 84 → f 96 → f 100 → f 103 → False) := by
    intro u0 u1 u2 u3 u4 u5 u6
    by_cases hn : f 36
    · exact p6092369 hn
    · exact p6092408 hn u0 u1 u2 u3 u4 u5 u6
  have p6092410 : (f 67 → f 76 → ¬f 80 → f 84 → f 96 → f 100 → False) := by
    intro u0 u1 u2 u3 u4 u5
    by_cases hn : f 103
    · exact p6092409 u0 u1 u2 u3 u4 u5 hn
    · exact p6090853 hn
  have p6092411 : (f 67 → f 76 → ¬f 80 → f 84 → f 100 → False) := by
    intro u0 u1 u2 u3 u4
    by_cases hn : f 96
    · exact p6092410 u0 u1 u2 u3 hn u4
    · exact p6074231 hn
  have p6092412 : (f 76 → ¬f 80 → f 84 → f 100 → False) := by
    intro u0 u1 u2 u3
    by_cases hn : f 67
    · exact p6092411 hn u0 u1 u2 u3
    · exact p5855348 hn
  have p6092413 : (¬f 80 → f 84 → f 100 → False) := by
    intro u0 u1 u2
    by_cases hn : f 76
    · exact p6092412 hn u0 u1 u2
    · exact p6062169 hn
  have p6092414 : (f 84 → f 100 → False) := by
    intro u0 u1
    by_cases hn : f 80
    · exact p6074233 hn
    · exact p6092413 hn u0 u1
  have p6092415 : (f 100 → False) := by
    intro u0
    by_cases hn : f 84
    · exact p6092414 hn u0
    · exact p6085411 hn
  have p6092416 : (¬f 36 → ¬f 38 → ¬f 100 → False) := by
    intro u0 u1 u2
    by_cases hn : f 102
    · exact p6090385 hn
    · exact p17325 u0 u1 u2 hn
  have p6092417 : (¬f 38 → ¬f 100 → False) := by
    intro u0 u1
    by_cases hn : f 36
    · exact p6092369 hn
    · exact p6092416 hn u0 u1
  have p6092418 : (¬f 38 → False) := by
    intro u0
    by_cases hn : f 100
    · exact p6092415 hn
    · exact p6092417 u0 hn
  have p6092423 : (¬f 27 → ¬f 91 → ¬f 100 → False) := by
    intro u0 u1 u2
    by_cases hn : f 36
    · exact p6092369 hn
    · exact p17283 u0 hn u1 u2
  have p6092424 : (¬f 27 → ¬f 100 → False) := by
    intro u0 u1
    by_cases hn : f 91
    · exact p6090864 hn
    · exact p6092423 u0 hn u1
  have p6092425 : (¬f 27 → False) := by
    intro u0
    by_cases hn : f 100
    · exact p6092415 hn
    · exact p6092424 u0 hn
  have p6092426 : (f 99 → ¬f 100 → False) := by
    intro u0 u1
    by_cases hn : f 103
    · exact p6086076 u0 u1 hn
    · exact p6090853 hn
  have p6092427 : (f 99 → False) := by
    intro u0
    by_cases hn : f 100
    · exact p6092415 hn
    · exact p6092426 u0 hn
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    have hneg (n : Int) (hm : n ∈ ([103] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (103) (by decide)
    change ¬f 103 at h0
    exact p6090853 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-36] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-36) (by decide)
    change ¬¬f 36 at h0
    exact p6092369 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-100] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-100) (by decide)
    change ¬¬f 100 at h0
    exact p6092415 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([38] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (38) (by decide)
    change ¬f 38 at h0
    exact p6092418 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([27] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (27) (by decide)
    change ¬f 27 at h0
    exact p6092425 h0
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-99] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-99) (by decide)
    change ¬¬f 99 at h0
    exact p6092427 (Classical.byContradiction h0)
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
    have hneg (n : Int) (hm : n ∈ ([-73] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-73) (by decide)
    change ¬¬f 73 at h0
    exact p5855350 (Classical.byContradiction h0)
  · apply Classical.byContradiction
    intro hn
    have hneg (n : Int) (hm : n ∈ ([-71] : List Int)) : ¬ (if 0<n then f n.natAbs else ¬f n.natAbs) := fun hv => hn ⟨n,hm,hv⟩
    have h0 := hneg (-71) (by decide)
    change ¬¬f 71 at h0
    exact p6090855 (Classical.byContradiction h0)
#print axioms OMA.solution
