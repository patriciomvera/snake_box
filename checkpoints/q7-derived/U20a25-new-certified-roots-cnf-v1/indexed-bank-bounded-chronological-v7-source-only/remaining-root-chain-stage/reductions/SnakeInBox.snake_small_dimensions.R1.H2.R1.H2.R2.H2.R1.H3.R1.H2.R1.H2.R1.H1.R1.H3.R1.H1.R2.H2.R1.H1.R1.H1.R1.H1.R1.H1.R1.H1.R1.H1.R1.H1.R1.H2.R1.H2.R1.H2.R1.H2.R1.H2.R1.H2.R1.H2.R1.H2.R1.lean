import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1e35b30871b02cb01060602070a2603071201130e020a0f1007064419002d30b51b02ff5219105108002c04892d2cd504a0070613291a160b04170504031402091205040714190034eb3f0404397f050418011f0b002c2c01b72fa801b0038609274f16140b170d120f002c2c01b75b01cb2d825d5d1b02ca2021093013090b0b14221f150034af01807c0c092a4107002c2c01b72d01f92ebc1b02ca202a3013090b070414221f13002c2c01b72fa801b002f01609274f16140b170d1210002c2c01b75b01f72cd601d502cb1f21091a052d0e0a2c2c01b75b01f72eab02cb1f21091a0524090b0b1403081706070d0518002d30b51b01fd0180540c1001133c0e0c0036970e3509040f2c35eb030b152902310304020208020404040c02021015002c34837c1f2a1a02270912041428190e0001ff09090f040233af01807c0d12044002210608101b410e002c2c01b72fa8104d03d9304f16140a0c012c2c34fe206d090f1b03070a012c2c01b72fa8104d03d930212e16140a0d012c34817d041c762a0307370a002c2c01b75b01f72cd65d03c24123042e0a0c140a1803170514002c2c01b72fa8104d03c31630212e16140a370f005802bf712fad082201f80109020a2a010302030519050a292003060a0e0f1b0201e00b0c0803390c05080003d92f2fa902c71023060d09020726120e03120d0e0b0614002c2c01b730857802cb160a261a072e0a0c14031f1f120036835b180c08480507002c01e330857802cb010c090a260218071d110a10052c04b52f2d847802cb010c090a0422021803040f030b02190c171e011f1a001b01eb0180661903060335010e020f0d002c2c01b72fa85d5302f0160927212e1614251c10002c01e35b6f01882f2d845d1b02cb0d0909271d040f030b020e0c0b0b1e10171b0103d92f592f2d8403f6250b10440518180f050f001b6b01e01f05043813131a600b00028f5b01f72f2d8401950c08018208019c0a06032502020615040c03031b170b45051c002c34837c1f2a1a04121c1614251c0d0001ff0405092a41060034ff0d1229180703021c780a002c2c01b72fa8104d520387304f16550c002c2c01b730857902e0092007034c0b0b0d052c2c01b730857902e0092007031e2e0c062c2c01b730857902e0092007031e1d1116140a17011f130034ad018001850e2a0307370800338701f80d12291f2178080001807f060e2a03073708002f2d8401a95a3001900a0c09140c05020305190f0346311015005a01c00a0c290302020305120a050703018710002c01e32d01f92d825d5c02f432560a0c14221a0510002c2c01b73085520b03ac4f16361f0b0036bf370c142103041408012c2c01b72d01f95b2d845202f10d12271c050f0f092c01e32d01f95b2d845202f10d12271c070d030b100b0c0b2a1b05170004892d2eab02ca0d1225021a02050f0e601c0f002d30dd0180370c14210a02140a002c2c01b72fa8104d03d9304f09032c2c01b72fa8104d03d930242b16371e0d002c2c01b75b2d2ea0104d520a02fd1e2f072b163719051300318b03a27e0d12200a0a0e02070f0b112a0a191e1200319b019f01f5018954180a1216550a00,1157) else (0,0)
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
theorem u25State : ∃ b : Nat → Nat, b = (fun i => if i<4804 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i else (Classical.choose u25Fresh) (i-4804)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4804, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<60, ∃ k, ((Classical.choose u25Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4864, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3091, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4864, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u25State]
    by_cases h : j<4804
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4804) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
