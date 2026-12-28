import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x2f32ed1f030e300f0302052707043c091010002c01e32fdd285d1b02cb0d1232440f07181f0f0132c51b02cb0d122003021d060b070b023a221e110004b52d31dd431d14040f0507050b002c01e32fdd28530a02e60d470d340a0c550e002c01e32d019d5c2dbc235d02e60d131f12030c0103310a0c153b051700338d029e0d13242020205c0900028f2d01f92dbc018002e60d3212030c01030b0a1c0a0c153b14012d328b44019c100f03230f5304050c0001c03f030e106040070001c31d100f0306018807003f030e040c04030803040347400d002c01e32d01f92ddf5d1b02cb0d5411230a0c143c051100338f029c0d262d07030e0c7c0a002d30dd0180370c14210c0c080a0033af01fc0d2611407c07002d33f30201d40400019f2de42804d8670406002f33f10201c11305002d31b5019203002c2c5b308404042c2c5b03af2cd504b62f506b09002c2c01b702d32cd510019f03872f5016550c0004892d2e2d84792e02801c0d0909230201033c100b20071a0c0f0518002c01e302d32db27902ca0d09092006033c110a200a180b14140001e32d01f92d2e2d84793001fc1e010c1223020103310b1b23040317011f1a002c2c01b702d32cd510019f0a02fd2f5016550d0001ff120a0c1441060034ad018001930a20031f1f0800029a010c132220019e070004892d2e2d8452550284180d092f03011a160b1035181a05150034ad01807e150a231f1f08002c2c01b702d32cd510019f0a02fd2f500b0b550e002c01e32d2efb01af02f10d09092303031b0c0a0d0c02171702041810101900318b01af02b1400d090923030a140c23022e0204182013002c2c038101892cd51001a91d02e02906031c311614221f120003d901892e2d84028d26019a3503060105061015260c140a0b0c011a0518002c2c01e302a72cd510019f038708052c2c01e302a72cd510019f02f1162f5016371e0e002d30d901803b0c14300c0509002c2c038101892cd55d5202f1451c04300a610e002c2c01e302a72cd510019f0a02e7455016371e0e002f31d50402101013060301051305080b4d0e0e0a0f0515002c2c5b03af2cd504b62f5017540a002c30ef2a02e87e1609261c05131c14570e002c30ef04900604020a042b09130519130d273a1100319b01a901e97e0d1223031c05131c14570e002c2c01e302a72cd51004d5203014391e0c00010c122003071818018709002c2c03812f2daf5d03c33f0302040c0d03310a2024031505150003901c019f03002c2c328e02f040561457080034ad01807e1514160a3708002c2c01b702d32cd51004a62f5014381f0c002c2c34fe0937560a0307190601370d002c34837b2020562a41080031c57501f301bf0450145708002c2c01b702d32cd5100490162c035014381f0e0003812f2daf02a80188703f0907051b260a20410f002c2c01b702d32cd5100490162c03500b09381f0f00038101892e8402d95f0d0180270509002c02a4201c030914020a583a0b002c31c5019c30029a06043b092b1c0b042c2c01b702d32cd50284029c162f1e0c261437011f1000,1125) else (0x5801b72d30b51b02cb1f0d251006030503060e1a04073701100817010180401b051f09030c05090002bd2f2ed401851b02cb030a12321006120d3a221e110034af018001910f07193c07005801b75b2ecd01ba1b02cb1f0d071e1006080a0d0e0c04070b2c120705190001c03807030e701807001f03060b1e0f010905030628421e0e0058359e08053b3d071130140a000283111e0f01090503066a1e0b001f1101061a10061101274218060d002f30871b02cb1f11310611010d1a0b10400f012d32cf0180610f074907050900028f02d32d8a285d1b02cb1f0d280d072d0b0407193c120002bb2f6f2f32a31b080232292004030d01028f5b01f72f2d845d1b02cb1f0d35070a070d1a0407191c030414051800,277)) else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25State : ∃ b : Nat → Nat, b = (fun i => if i<4642 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i else (Classical.choose u25Fresh) (i-4642)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4642, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<79, ∃ k, ((Classical.choose u25Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4721, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3091, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4721, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u25State]
    by_cases h : j<4642
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4642) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
