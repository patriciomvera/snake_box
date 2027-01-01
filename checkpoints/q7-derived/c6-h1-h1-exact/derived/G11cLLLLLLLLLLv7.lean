import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0x27088b02002903b604d1030027088902002903b404d1030027088702002903b204d10300270885020001eb06020501db0383047c040806000d8301807c030020100c0301810c060007a904a3020006d7049102000787049d02000403032d01c50500110c030301a205000f0d01fb01802d050002011170320500330c1206090194060009e404f3020009d204f1020009c404eb020009b404e7020004e004f7020004ce04f5020004c004ef020004ae04ed0200049e04e90200048004df020003ee04dd020003de04d9020003be04d1020003b004cb020003a004c70200038e04c50200038004bf020002ee04bd020001e0100804020406000188128b020002800280138a0300018811fb02000280028012fa0300018811c102000280028012c0030001840101018211ab02000280028012aa03007c128f02007e128d020002800280128a03007c11ff02007e11fd02000280028011fa0300019011b102000280028011c003007811b302000280028011aa0300150ce10200150cdf0200150cdd0200150cdb020001f00804024222060001e01804024212060001c020180a020c080700,419) else (0x2901be049503002901be02012901bc0497030001e502020101e50495020001c50387018008040001c5038301800c04000d8101807e030057049a02060204ed060055049c020604ef05003f04b20204f50400150cf10180780400290cc5020007970202070783038704027a04020408002906d802012906d604930300270aeb020006fd04930200270ae9020009e004027a040204070007e9067a067a05002904c804f703002903fe04df03002708df02002903fc04df03002708dd02002903fa04df03002708db02002903f804df03002708d902002708d702002708d502002903bc04d1030027088f02002903ba04d1030027088d02002903b804d10300,254))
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
set_option maxHeartbeats 90000000 in
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<1182 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<605 then 0+(i-0) else if i<732 then 954+(i-605) else if i<809 then 1094+(i-732) else if i<827 then 1312+(i-809) else if i<847 then 1395+(i-827) else if i<1152 then 1675+(i-847) else if i<1166 then 2051+(i-1152) else if i<1168 then 2117+(i-1166) else if i<1173 then 2120+(i-1168) else if i<1182 then 2128+(i-1173) else 0) i) else (Classical.choose c6Fresh) (i-1182)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) ((fun i : Nat => if i<349 then 605+(i-0) else if i<362 then 1081+(i-349) else if i<503 then 1171+(i-362) else if i<568 then 1330+(i-503) else if i<828 then 1415+(i-568) else if i<899 then 1980+(i-828) else if i<951 then 2065+(i-899) else if i<952 then 2119+(i-951) else if i<955 then 2125+(i-952) else if i<972 then 2137+(i-955) else 0) i)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<1284, T (if i<1182 then x ((fun i : Nat => if i<605 then 0+(i-0) else if i<732 then 954+(i-605) else if i<809 then 1094+(i-732) else if i<827 then 1312+(i-809) else if i<847 then 1395+(i-827) else if i<1152 then 1675+(i-847) else if i<1166 then 2051+(i-1152) else if i<1168 then 2117+(i-1166) else if i<1173 then 2120+(i-1168) else if i<1182 then 2128+(i-1173) else 0) i) else y (i-1182)))
    (r : ∀ i<972, T (x ((fun i : Nat => if i<349 then 605+(i-0) else if i<362 then 1081+(i-349) else if i<503 then 1171+(i-362) else if i<568 then 1330+(i-503) else if i<828 then 1415+(i-568) else if i<899 then 1980+(i-828) else if i<951 then 2065+(i-899) else if i<952 then 2119+(i-951) else if i<955 then 2125+(i-952) else if i<972 then 2137+(i-955) else 0) i))) : ∀ i<2154, T (x i) := by
  let lp : Nat → Nat := (fun i : Nat => if i<605 then 0+(i-0) else if i<732 then 954+(i-605) else if i<809 then 1094+(i-732) else if i<827 then 1312+(i-809) else if i<847 then 1395+(i-827) else if i<1152 then 1675+(i-847) else if i<1166 then 2051+(i-1152) else if i<1168 then 2117+(i-1166) else if i<1173 then 2120+(i-1168) else if i<1182 then 2128+(i-1173) else 0)
  let rp : Nat → Nat := (fun i : Nat => if i<349 then 605+(i-0) else if i<362 then 1081+(i-349) else if i<503 then 1171+(i-362) else if i<568 then 1330+(i-503) else if i<828 then 1415+(i-568) else if i<899 then 1980+(i-828) else if i<951 then 2065+(i-899) else if i<952 then 2119+(i-951) else if i<955 then 2125+(i-952) else if i<972 then 2137+(i-955) else 0)
  let ix : Nat → Nat := (fun i : Nat => if i<605 then 0+(i-0) else if i<954 then 1182+(i-605) else if i<1081 then 605+(i-954) else if i<1094 then 1531+(i-1081) else if i<1171 then 732+(i-1094) else if i<1312 then 1544+(i-1171) else if i<1330 then 809+(i-1312) else if i<1395 then 1685+(i-1330) else if i<1415 then 827+(i-1395) else if i<1675 then 1750+(i-1415) else if i<1980 then 847+(i-1675) else if i<2051 then 2010+(i-1980) else if i<2065 then 1152+(i-2051) else if i<2117 then 2081+(i-2065) else if i<2119 then 1166+(i-2117) else if i<2120 then 2133+(i-2119) else if i<2125 then 1168+(i-2120) else if i<2128 then 2134+(i-2125) else if i<2137 then 1173+(i-2128) else if i<2154 then 2137+(i-2137) else 0)
  have checked : ∀ j : Fin 2154, if ix j.val<1182 then ix j.val<1284 ∧ lp (ix j.val)=j.val else ix j.val-1182<972 ∧ rp (ix j.val-1182)=j.val := by
    unfold ix lp rp
    decide +kernel
  intro i hi
  have d := checked ⟨i,hi⟩
  change (if ix i<1182 then ix i<1284 ∧ lp (ix i)=i else ix i-1182<972 ∧ rp (ix i-1182)=i) at d
  by_cases e : ix i<1182
  · rw [if_pos e] at d
    have a := l (ix i) d.1
    rw [if_pos e] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) d.2) a
  · rw [if_neg e] at d
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) d.2) (r _ d.1)
theorem appendValid (T : Nat → Prop) (x y z : Nat → Nat) (n m : Nat)
    (ez : z = fun i : Nat => if i < n then x i else y (i-n))
    (a : ∀ i < n, T (x i)) (b : ∀ i < m, T (y i)) : ∀ i < n+m, T (z i) := by
  subst z
  intro i hi
  by_cases e : i < n
  · simpa only [if_pos e] using a i e
  · simpa only [if_neg e] using b (i-n) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6785, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1284, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<8069, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<972, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6785 1284 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
