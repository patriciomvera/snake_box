import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x3d901892ce504900d381e1627340d0e0c050e0002a937040c0c0703020d01870a002c03ad01892ce52a03e60d381f3114380e110e0003d901892fb50a01b60a15200302050506254f010b0c010e0c05160033af01fc0d1720407c070032ba01f301bf045014190737090031c57502f106063909183d2304191d0d002d2eaa0390019c1f05002f33f102795b05002c2c5b2d2fd704b67f6b08002c2c01b72fa8102504817f105b0a006f32e40201713294506b04002c2c01b72d5a2ea11004a67f105b0b00019f32c4206b040032bc0a02006f32e66b03002c2c01b72d2e019d5b2cd51004a67f105b0d002c01e32d2e01cb2d2ce501c602ca0d09301c1e0411101d060117011f17002c01e32d2e2d712dbf01c602ca0604020a060406281504120704110f011d1e010e111e002c2c01b72d2e019d5b2cd51004a67f101f3c0e002c2c01b72d2e01cb2d2eab02ca1f271c01320f011f1d0e1114002c01e32d2e31d1019c060415200a1a0301050d1c0f1b052b0c0517002c33e2217c1f25041803040302290f203c10002d30dd01806004062d30dd7b085d01170108032c04892d2eab02ca0d1244320a05013c0e0c0510002c01e32d01f92d2ce5019f02f10d391c330e023c0f022c01e32d01f92d2ce501a902e70d32071c01320e021a220e11140034ad018001880b0d203e07007130b301a61a020d0c07030512020107020208035902121a16002c01e32d2e01cb2d2ce501c602ca0d09301c33101f1d11022c01e32d2e01cb2d2ce501c602ca0d09301c33103b01110201e32d2f8b019f02f106040c301a0f05020328043c0f1013002c01e32d5b019e2d2e8402f10d55010903260e02371104019e2d2e8e02c92b32230109030a2a021a1302080401071815002c01e32d2e01cb2d2ce501c602ca0d09301c33103b010b041014002c01e32d5b019e2d2ce5049006040c1019070305150c07030d0e100111120109020c01050621042c01e32d2e2d019e2d2ce501a91d02ca0a1c2814010c0a1c103b010407040407051c000401170303010d040101870a002d32cf0180610f18380c0800028f2d5b019e2d30f50a350a05150c04061b1012120109020c010b0807051b002c01e32d01f92d2e8f1c02ca0d391c010c26103b010b080c1400028f2d31ff0201be021e021a02010b01071019030311301a15002c01e32d01f92d2ce501c602ca0d09301c33103b010b04030d140004b52d2e8e1d02f03c010c05050d1c03112a010b0c12012c01e32d01f92d2ce501c602ca06040c10201c010c0502030d1a05112a010b04081c012d30dd0180600117010b0c080a0001e32d339b06040c09200703170f05020328043c0f1014002d30d762041802010c05052a021d0717011f11002c01e32d01f92d2e2cb7019f02f10d5502152c3c1a0511002c2c01b72d01cb5b2cd51004a6301b34105b0e000180411f1c0309080c08003f03060b0d010504050a01870b002c01e32d02a52f2ca75d5202f10606470d0103310a063e13022f2cb74d03a75b200203411f1f18050d002c2c03832c5b2cd5102a04ac1b0301111f105b10002c2c03835a2d2e2ca73a7501d6019b6001181c105611012d592f2d8402a873280d320a0a0d0118463c0511002c01e32d01f92d2ce501c602ca0604021a20080310030a27105b15002c01e32d01f92d2e2d847902ca0606451003151c0a06560514003f050507010f01051301870a007132c4206b040035ab0d12251c0303140a7c0a00,1259) else (0x5801b75b6f01892efd5c019c3f05100f0c14120a0a1621011a05160032ba55029c0d092f1e0c15106c0b002c2c01b702d32ce50490455014380e110c002d2ed9028425320504010b0f164f0117010e0c05120001ff120a051b4106002c2c01e32f6f01892ef90401f83f0510410a03010616210f0c0516002c31c5019c3002a0043b092b1c0d07370d022c32e13002a03f09470d072017011f0d00,155)) else (0,0)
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
theorem u25State : ∃ b : Nat → Nat, b = (fun i => if i<4570 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i else (Classical.choose u25Fresh) (i-4570)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4570, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<72, ∃ k, ((Classical.choose u25Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4642, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3091, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank1773) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<4642, ∃ k, ((Classical.choose u25State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u25State]
    by_cases h : j<4570
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-4570) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
