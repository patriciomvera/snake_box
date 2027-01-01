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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<605 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<732 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (954+(i-605)) else if i<809 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1094+(i-732)) else if i<827 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1312+(i-809)) else if i<847 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1395+(i-827)) else if i<1152 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1675+(i-847)) else if i<1166 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2051+(i-1152)) else if i<1168 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2117+(i-1166)) else if i<1173 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2120+(i-1168)) else if i<1182 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2128+(i-1173)) else (Classical.choose c6Fresh) (i-1182)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<349 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (605+(i-0)) else if i<362 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1081+(i-349)) else if i<503 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1171+(i-362)) else if i<568 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1330+(i-503)) else if i<828 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1415+(i-568)) else if i<899 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1980+(i-828)) else if i<951 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2065+(i-899)) else if i<952 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2119+(i-951)) else if i<955 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2125+(i-952)) else if i<972 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2137+(i-955)) else 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<1284, T (if i<605 then x (0+(i-0)) else if i<732 then x (954+(i-605)) else if i<809 then x (1094+(i-732)) else if i<827 then x (1312+(i-809)) else if i<847 then x (1395+(i-827)) else if i<1152 then x (1675+(i-847)) else if i<1166 then x (2051+(i-1152)) else if i<1168 then x (2117+(i-1166)) else if i<1173 then x (2120+(i-1168)) else if i<1182 then x (2128+(i-1173)) else y (i-1182)))
    (r : ∀ i<972, T (if i<349 then x (605+(i-0)) else if i<362 then x (1081+(i-349)) else if i<503 then x (1171+(i-362)) else if i<568 then x (1330+(i-503)) else if i<828 then x (1415+(i-568)) else if i<899 then x (1980+(i-828)) else if i<951 then x (2065+(i-899)) else if i<952 then x (2119+(i-951)) else if i<955 then x (2125+(i-952)) else if i<972 then x (2137+(i-955)) else 0)) : ∀ i<2154, T (x i) := by
  intro i hi
  by_cases e0 : i<605
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<605 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e605 : i<954
  · have shift : 605+((0+(i-605))-0)=i := by omega
    have a := r (0+(i-605)) (by omega)
    rw [if_pos (show (0+(i-605))<349 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e954 : i<1081
  · have shift : 954+((605+(i-954))-605)=i := by omega
    have a := l (605+(i-954)) (by omega)
    rw [if_neg (show ¬ (605+(i-954))<605 by omega)] at a
    rw [if_pos (show (605+(i-954))<732 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1081 : i<1094
  · have shift : 1081+((349+(i-1081))-349)=i := by omega
    have a := r (349+(i-1081)) (by omega)
    rw [if_neg (show ¬ (349+(i-1081))<349 by omega)] at a
    rw [if_pos (show (349+(i-1081))<362 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1094 : i<1171
  · have shift : 1094+((732+(i-1094))-732)=i := by omega
    have a := l (732+(i-1094)) (by omega)
    rw [if_neg (show ¬ (732+(i-1094))<605 by omega)] at a
    rw [if_neg (show ¬ (732+(i-1094))<732 by omega)] at a
    rw [if_pos (show (732+(i-1094))<809 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1171 : i<1312
  · have shift : 1171+((362+(i-1171))-362)=i := by omega
    have a := r (362+(i-1171)) (by omega)
    rw [if_neg (show ¬ (362+(i-1171))<349 by omega)] at a
    rw [if_neg (show ¬ (362+(i-1171))<362 by omega)] at a
    rw [if_pos (show (362+(i-1171))<503 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1312 : i<1330
  · have shift : 1312+((809+(i-1312))-809)=i := by omega
    have a := l (809+(i-1312)) (by omega)
    rw [if_neg (show ¬ (809+(i-1312))<605 by omega)] at a
    rw [if_neg (show ¬ (809+(i-1312))<732 by omega)] at a
    rw [if_neg (show ¬ (809+(i-1312))<809 by omega)] at a
    rw [if_pos (show (809+(i-1312))<827 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1330 : i<1395
  · have shift : 1330+((503+(i-1330))-503)=i := by omega
    have a := r (503+(i-1330)) (by omega)
    rw [if_neg (show ¬ (503+(i-1330))<349 by omega)] at a
    rw [if_neg (show ¬ (503+(i-1330))<362 by omega)] at a
    rw [if_neg (show ¬ (503+(i-1330))<503 by omega)] at a
    rw [if_pos (show (503+(i-1330))<568 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1395 : i<1415
  · have shift : 1395+((827+(i-1395))-827)=i := by omega
    have a := l (827+(i-1395)) (by omega)
    rw [if_neg (show ¬ (827+(i-1395))<605 by omega)] at a
    rw [if_neg (show ¬ (827+(i-1395))<732 by omega)] at a
    rw [if_neg (show ¬ (827+(i-1395))<809 by omega)] at a
    rw [if_neg (show ¬ (827+(i-1395))<827 by omega)] at a
    rw [if_pos (show (827+(i-1395))<847 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1415 : i<1675
  · have shift : 1415+((568+(i-1415))-568)=i := by omega
    have a := r (568+(i-1415)) (by omega)
    rw [if_neg (show ¬ (568+(i-1415))<349 by omega)] at a
    rw [if_neg (show ¬ (568+(i-1415))<362 by omega)] at a
    rw [if_neg (show ¬ (568+(i-1415))<503 by omega)] at a
    rw [if_neg (show ¬ (568+(i-1415))<568 by omega)] at a
    rw [if_pos (show (568+(i-1415))<828 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1675 : i<1980
  · have shift : 1675+((847+(i-1675))-847)=i := by omega
    have a := l (847+(i-1675)) (by omega)
    rw [if_neg (show ¬ (847+(i-1675))<605 by omega)] at a
    rw [if_neg (show ¬ (847+(i-1675))<732 by omega)] at a
    rw [if_neg (show ¬ (847+(i-1675))<809 by omega)] at a
    rw [if_neg (show ¬ (847+(i-1675))<827 by omega)] at a
    rw [if_neg (show ¬ (847+(i-1675))<847 by omega)] at a
    rw [if_pos (show (847+(i-1675))<1152 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1980 : i<2051
  · have shift : 1980+((828+(i-1980))-828)=i := by omega
    have a := r (828+(i-1980)) (by omega)
    rw [if_neg (show ¬ (828+(i-1980))<349 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1980))<362 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1980))<503 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1980))<568 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1980))<828 by omega)] at a
    rw [if_pos (show (828+(i-1980))<899 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2051 : i<2065
  · have shift : 2051+((1152+(i-2051))-1152)=i := by omega
    have a := l (1152+(i-2051)) (by omega)
    rw [if_neg (show ¬ (1152+(i-2051))<605 by omega)] at a
    rw [if_neg (show ¬ (1152+(i-2051))<732 by omega)] at a
    rw [if_neg (show ¬ (1152+(i-2051))<809 by omega)] at a
    rw [if_neg (show ¬ (1152+(i-2051))<827 by omega)] at a
    rw [if_neg (show ¬ (1152+(i-2051))<847 by omega)] at a
    rw [if_neg (show ¬ (1152+(i-2051))<1152 by omega)] at a
    rw [if_pos (show (1152+(i-2051))<1166 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2065 : i<2117
  · have shift : 2065+((899+(i-2065))-899)=i := by omega
    have a := r (899+(i-2065)) (by omega)
    rw [if_neg (show ¬ (899+(i-2065))<349 by omega)] at a
    rw [if_neg (show ¬ (899+(i-2065))<362 by omega)] at a
    rw [if_neg (show ¬ (899+(i-2065))<503 by omega)] at a
    rw [if_neg (show ¬ (899+(i-2065))<568 by omega)] at a
    rw [if_neg (show ¬ (899+(i-2065))<828 by omega)] at a
    rw [if_neg (show ¬ (899+(i-2065))<899 by omega)] at a
    rw [if_pos (show (899+(i-2065))<951 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2117 : i<2119
  · have shift : 2117+((1166+(i-2117))-1166)=i := by omega
    have a := l (1166+(i-2117)) (by omega)
    rw [if_neg (show ¬ (1166+(i-2117))<605 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<732 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<809 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<827 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<847 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<1152 by omega)] at a
    rw [if_neg (show ¬ (1166+(i-2117))<1166 by omega)] at a
    rw [if_pos (show (1166+(i-2117))<1168 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2119 : i<2120
  · have shift : 2119+((951+(i-2119))-951)=i := by omega
    have a := r (951+(i-2119)) (by omega)
    rw [if_neg (show ¬ (951+(i-2119))<349 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<362 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<503 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<568 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<828 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<899 by omega)] at a
    rw [if_neg (show ¬ (951+(i-2119))<951 by omega)] at a
    rw [if_pos (show (951+(i-2119))<952 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2120 : i<2125
  · have shift : 2120+((1168+(i-2120))-1168)=i := by omega
    have a := l (1168+(i-2120)) (by omega)
    rw [if_neg (show ¬ (1168+(i-2120))<605 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<732 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<809 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<827 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<847 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<1152 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<1166 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-2120))<1168 by omega)] at a
    rw [if_pos (show (1168+(i-2120))<1173 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2125 : i<2128
  · have shift : 2125+((952+(i-2125))-952)=i := by omega
    have a := r (952+(i-2125)) (by omega)
    rw [if_neg (show ¬ (952+(i-2125))<349 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<362 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<503 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<568 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<828 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<899 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<951 by omega)] at a
    rw [if_neg (show ¬ (952+(i-2125))<952 by omega)] at a
    rw [if_pos (show (952+(i-2125))<955 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2128 : i<2137
  · have shift : 2128+((1173+(i-2128))-1173)=i := by omega
    have a := l (1173+(i-2128)) (by omega)
    rw [if_neg (show ¬ (1173+(i-2128))<605 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<732 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<809 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<827 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<847 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<1152 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<1166 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<1168 by omega)] at a
    rw [if_neg (show ¬ (1173+(i-2128))<1173 by omega)] at a
    rw [if_pos (show (1173+(i-2128))<1182 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2137 : i<2154
  · have shift : 2137+((955+(i-2137))-955)=i := by omega
    have a := r (955+(i-2137)) (by omega)
    rw [if_neg (show ¬ (955+(i-2137))<349 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<362 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<503 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<568 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<828 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<899 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<951 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<952 by omega)] at a
    rw [if_neg (show ¬ (955+(i-2137))<955 by omega)] at a
    rw [if_pos (show (955+(i-2137))<972 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  omega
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
