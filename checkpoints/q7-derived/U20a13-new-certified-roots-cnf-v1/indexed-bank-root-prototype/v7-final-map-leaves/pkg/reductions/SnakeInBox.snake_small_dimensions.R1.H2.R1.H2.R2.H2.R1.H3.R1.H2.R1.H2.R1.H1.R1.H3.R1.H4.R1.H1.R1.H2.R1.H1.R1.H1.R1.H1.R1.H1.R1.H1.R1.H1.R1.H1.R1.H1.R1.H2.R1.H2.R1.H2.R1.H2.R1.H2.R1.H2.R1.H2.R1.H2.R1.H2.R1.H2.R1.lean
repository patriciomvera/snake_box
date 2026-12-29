import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c2c2c31a503ae010607161b40400c012c2c2c34d301080514020259033d410e0001c94002360202020121021e3804062d0510002c30e5049a0107010514020219400c032c2c2c34d30108051402021a3f033d0e012c2c2c31e302f001060205140202590d022c2c2c31e302f0010602051402022534404110002c2c2c31e302f0010602051402022534400938110002e95b5b432dcb03c92704152704350906320f00018f01ad340601020302010302080305071902040141041c1804061e141b00582f2f028f2ebc3a02bc340705160202051808340e320a3715002c2c2c31a503ae010d1701db09002c2c2c34d3010805171b043b037e0d002c5802ed17018830c7010501020504020e0201110a040205072d030a1a19090303200d052100029a01050309100201110a060c30245a0f005803dd2f30b710010501020504020e0201110a04020203070505230324190f200604082100029a01050c100201110a06040830245a0f0035ab060107060e0201110e02020201112822283213002c2c2c02ed2ef602f0010805162723112020093811002c2c2c31a503ae010d171a01c10a002c2c30e5049a01080516011a40034603350f0001050c0d061a0302043a3e400c002c2c30e5049a010805171a40033d0903350f002c2c30e56c03ae010805171a404904340e0001e430c301c93401050305070f011a053e0b131f053c13002c338301fc03030e10011f073440410d002c5b2d01892e01cb2dc73d0d160298360103050c101a09032e060b3e06131f1b0001872d349a025a404107000c02e401050c13110943245a0b002c2c2c34d3010805175a0345390c005830e5049a010805171b3f4805340c002c2c2c34d301081c5a08052c2c2c34d301081c1a40030b0b032c2c2c34d301081c1a0c340e3a04350e002c582f32e401c0010501021c1a05040f1513070733042418160033af01fc060e115f7c07002d5b2f32dd1720400960100f0c050d002c2c2c31a503ae010d175b01800a0001872d32b6457c0601020b1020041807050c08060638140201872d32fb7c010501020902111a0302041f050c08020406340424181a0003997130f50108360a022e470704350d002c2c30e5049a010805175b023e08380d0030e503a27801081c1f040137020b330803102511002c02bd01f930f5060305070f06150b01230b11023c0303131a05170030e503a27801081c1f04011324020b3308102811002c02bd01f930f5060305070f06150b01230b11023c030303101a170101c03c0303052806012c02bd01887130f506030506060a061507040107021a0b11023606010203131a051e0002bd01881731cf060e1022020a020c0703020d4a06020e0f1816001731d6020536020202010f060703040b52030d0d13051500,1011) else (0,0)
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
theorem u13State : ∃ b : Nat → Nat, b = (fun i => if i<5149 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i else (Classical.choose u13Fresh) (i-5149)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5149, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<50, ∃ k, ((Classical.choose u13Fresh) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5199, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3296, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13TaggedBank) i % 2 ≠ 0 → ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank1738) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf i hi he
  have hnew := h1 f hf
  have hstate : ∀ i<5199, ∃ k, ((Classical.choose u13State) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0) := by
    intro j hj
    rw [Classical.choose_spec u13State]
    by_cases h : j<5149
    · simp only [if_pos h]
      exact hf j h
    · simp only [if_neg h]
      exact hnew (j-5149) (by omega)
  exact h2 f hstate i hi he
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
