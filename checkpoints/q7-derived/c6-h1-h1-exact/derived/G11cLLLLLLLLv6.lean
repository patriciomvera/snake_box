import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0x12010710070508020b04020b03020d0c040109081e01090602040706050a1e1f000abf01c70c071e0d020807020b050d100111071806090206010703050c0b111d0002c809be13170c08020807020f0c0e040111071305060902060107080a0d0d041e000c0c02170d020826100111071905090206010703050c0b1701140109070d021f020b02103709060a12100201c70c0c02170d020808110d1001110719050902060107030f0d19010ae8019e310d0a08011d100111071e0902060107030e14020c862a140a080c10120109081a14020601070a04030e11160001f3225e0606161e0700019e0c0c02170d020807022d0111071905090206010a05090e11190001e50e720e060634070029019e0c0c02170d020807022d0111071905090206010f08011f19000c0c0215020d020807020b1e04010908042a0206010f12161800019e0c0c02170d02080a0f0d100111071e09020601070305171119000c860c0c120705080208080c050d0c040111071305060902060107030f1c0308d60c0c180105080208081119040111071806090206010908080d0d041c00081e1a080718060b0707011e110d001e1240080601170703080601111e080f00110c3a021e0918280800441e140208070d03020b0e0e36020601020d02081e15000bb41802160e020801070c03021904011107190e02070205121803089d3940100e011b04010908300e0109080d0d041300297b2b09fe3931030a12111d0109082e020e01020726150009ce1f0f020f110e0c0412071e0910030508020d0b0215010c0c0210060608020801060d05190401110713060504050206010f0a16041e0108ee1806100f09010b060a1d301023040f000abf01c7130517020d0a01060d051d0109081a060e0206010213030a151b00304008071e0407060111060a020c080f000c862a060e0a181a0401110713060e02060117011b0415000c0c02170d02081a0c100111071e090206010703050c0b1701261a2d0407060107030709070203110f000c0c0217050802080703100c10011107190e080107082817000c02100401020d110d031b24120e400f00530bb32a0c38100109081a040704070601070310090311160001b60c0c0217050802080703100c101927080107082815000c021005020508020f030a120c040a080718060306060a03050a011d1c0009963e0a180c020c040111071806090206010711021904160011081001aa0c021c08020f2b1d190e18281000530afa3918120c480109080601130b0407181e081300304008071e04070601111d090c00010b02060f0611020602050714402628100001c70c07071c080a080f030c1019271003111c12000abf01c73608241c0a050307270211110b11100008860180101e01110703161e0109280d0d041000530ab3364a2a0c48010908061404070b360811002b020e01060d1008053f01081b1c0e00099e070602230e0f18110601260d040e00265a261a26120601070a15050c0d0001ae0c0c2602081a1c400c0403050c0e010b820401aa18260a08121c400c0403110e01080401aa0c020a26020f090a0c1037090907141201028510010f040b093f09241c0b005309f10c08040c1e01802a540109081a163e10000c08040c02b51e0247080001800f09180b0d28121e0304091008280f0070010e0307090e070e0407300c00290bdd0180560400290bdf0180540400270db30200330d6112121c06002901fd01801f040018111103150a040a0301850a0001f33050062a05010d235006060123100800,1287) else (0x12011d01050404020f02100d10010908100e010906020412281900,27))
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<973 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<1124 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1012+(i-973)) else if i<1352 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1168+(i-1124)) else if i<1439 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1403+(i-1352)) else if i<1762 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1495+(i-1439)) else if i<2147 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1837+(i-1762)) else if i<2226 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2238+(i-2147)) else if i<2254 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2366+(i-2226)) else (Classical.choose c6Fresh) (i-2254)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<39 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (973+(i-0)) else if i<44 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1163+(i-39)) else if i<51 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1396+(i-44)) else if i<56 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1490+(i-51)) else if i<75 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1818+(i-56)) else if i<91 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2222+(i-75)) else if i<140 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2317+(i-91)) else if i<256 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2394+(i-140)) else 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<2319, T (if i<973 then x (0+(i-0)) else if i<1124 then x (1012+(i-973)) else if i<1352 then x (1168+(i-1124)) else if i<1439 then x (1403+(i-1352)) else if i<1762 then x (1495+(i-1439)) else if i<2147 then x (1837+(i-1762)) else if i<2226 then x (2238+(i-2147)) else if i<2254 then x (2366+(i-2226)) else y (i-2254)))
    (r : ∀ i<256, T (if i<39 then x (973+(i-0)) else if i<44 then x (1163+(i-39)) else if i<51 then x (1396+(i-44)) else if i<56 then x (1490+(i-51)) else if i<75 then x (1818+(i-56)) else if i<91 then x (2222+(i-75)) else if i<140 then x (2317+(i-91)) else if i<256 then x (2394+(i-140)) else 0)) : ∀ i<2510, T (x i) := by
  intro i hi
  by_cases e0 : i<973
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<973 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e973 : i<1012
  · have shift : 973+((0+(i-973))-0)=i := by omega
    have a := r (0+(i-973)) (by omega)
    rw [if_pos (show (0+(i-973))<39 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1012 : i<1163
  · have shift : 1012+((973+(i-1012))-973)=i := by omega
    have a := l (973+(i-1012)) (by omega)
    rw [if_neg (show ¬ (973+(i-1012))<973 by omega)] at a
    rw [if_pos (show (973+(i-1012))<1124 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1163 : i<1168
  · have shift : 1163+((39+(i-1163))-39)=i := by omega
    have a := r (39+(i-1163)) (by omega)
    rw [if_neg (show ¬ (39+(i-1163))<39 by omega)] at a
    rw [if_pos (show (39+(i-1163))<44 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1168 : i<1396
  · have shift : 1168+((1124+(i-1168))-1124)=i := by omega
    have a := l (1124+(i-1168)) (by omega)
    rw [if_neg (show ¬ (1124+(i-1168))<973 by omega)] at a
    rw [if_neg (show ¬ (1124+(i-1168))<1124 by omega)] at a
    rw [if_pos (show (1124+(i-1168))<1352 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1396 : i<1403
  · have shift : 1396+((44+(i-1396))-44)=i := by omega
    have a := r (44+(i-1396)) (by omega)
    rw [if_neg (show ¬ (44+(i-1396))<39 by omega)] at a
    rw [if_neg (show ¬ (44+(i-1396))<44 by omega)] at a
    rw [if_pos (show (44+(i-1396))<51 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1403 : i<1490
  · have shift : 1403+((1352+(i-1403))-1352)=i := by omega
    have a := l (1352+(i-1403)) (by omega)
    rw [if_neg (show ¬ (1352+(i-1403))<973 by omega)] at a
    rw [if_neg (show ¬ (1352+(i-1403))<1124 by omega)] at a
    rw [if_neg (show ¬ (1352+(i-1403))<1352 by omega)] at a
    rw [if_pos (show (1352+(i-1403))<1439 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1490 : i<1495
  · have shift : 1490+((51+(i-1490))-51)=i := by omega
    have a := r (51+(i-1490)) (by omega)
    rw [if_neg (show ¬ (51+(i-1490))<39 by omega)] at a
    rw [if_neg (show ¬ (51+(i-1490))<44 by omega)] at a
    rw [if_neg (show ¬ (51+(i-1490))<51 by omega)] at a
    rw [if_pos (show (51+(i-1490))<56 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1495 : i<1818
  · have shift : 1495+((1439+(i-1495))-1439)=i := by omega
    have a := l (1439+(i-1495)) (by omega)
    rw [if_neg (show ¬ (1439+(i-1495))<973 by omega)] at a
    rw [if_neg (show ¬ (1439+(i-1495))<1124 by omega)] at a
    rw [if_neg (show ¬ (1439+(i-1495))<1352 by omega)] at a
    rw [if_neg (show ¬ (1439+(i-1495))<1439 by omega)] at a
    rw [if_pos (show (1439+(i-1495))<1762 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1818 : i<1837
  · have shift : 1818+((56+(i-1818))-56)=i := by omega
    have a := r (56+(i-1818)) (by omega)
    rw [if_neg (show ¬ (56+(i-1818))<39 by omega)] at a
    rw [if_neg (show ¬ (56+(i-1818))<44 by omega)] at a
    rw [if_neg (show ¬ (56+(i-1818))<51 by omega)] at a
    rw [if_neg (show ¬ (56+(i-1818))<56 by omega)] at a
    rw [if_pos (show (56+(i-1818))<75 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1837 : i<2222
  · have shift : 1837+((1762+(i-1837))-1762)=i := by omega
    have a := l (1762+(i-1837)) (by omega)
    rw [if_neg (show ¬ (1762+(i-1837))<973 by omega)] at a
    rw [if_neg (show ¬ (1762+(i-1837))<1124 by omega)] at a
    rw [if_neg (show ¬ (1762+(i-1837))<1352 by omega)] at a
    rw [if_neg (show ¬ (1762+(i-1837))<1439 by omega)] at a
    rw [if_neg (show ¬ (1762+(i-1837))<1762 by omega)] at a
    rw [if_pos (show (1762+(i-1837))<2147 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2222 : i<2238
  · have shift : 2222+((75+(i-2222))-75)=i := by omega
    have a := r (75+(i-2222)) (by omega)
    rw [if_neg (show ¬ (75+(i-2222))<39 by omega)] at a
    rw [if_neg (show ¬ (75+(i-2222))<44 by omega)] at a
    rw [if_neg (show ¬ (75+(i-2222))<51 by omega)] at a
    rw [if_neg (show ¬ (75+(i-2222))<56 by omega)] at a
    rw [if_neg (show ¬ (75+(i-2222))<75 by omega)] at a
    rw [if_pos (show (75+(i-2222))<91 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2238 : i<2317
  · have shift : 2238+((2147+(i-2238))-2147)=i := by omega
    have a := l (2147+(i-2238)) (by omega)
    rw [if_neg (show ¬ (2147+(i-2238))<973 by omega)] at a
    rw [if_neg (show ¬ (2147+(i-2238))<1124 by omega)] at a
    rw [if_neg (show ¬ (2147+(i-2238))<1352 by omega)] at a
    rw [if_neg (show ¬ (2147+(i-2238))<1439 by omega)] at a
    rw [if_neg (show ¬ (2147+(i-2238))<1762 by omega)] at a
    rw [if_neg (show ¬ (2147+(i-2238))<2147 by omega)] at a
    rw [if_pos (show (2147+(i-2238))<2226 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2317 : i<2366
  · have shift : 2317+((91+(i-2317))-91)=i := by omega
    have a := r (91+(i-2317)) (by omega)
    rw [if_neg (show ¬ (91+(i-2317))<39 by omega)] at a
    rw [if_neg (show ¬ (91+(i-2317))<44 by omega)] at a
    rw [if_neg (show ¬ (91+(i-2317))<51 by omega)] at a
    rw [if_neg (show ¬ (91+(i-2317))<56 by omega)] at a
    rw [if_neg (show ¬ (91+(i-2317))<75 by omega)] at a
    rw [if_neg (show ¬ (91+(i-2317))<91 by omega)] at a
    rw [if_pos (show (91+(i-2317))<140 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2366 : i<2394
  · have shift : 2366+((2226+(i-2366))-2226)=i := by omega
    have a := l (2226+(i-2366)) (by omega)
    rw [if_neg (show ¬ (2226+(i-2366))<973 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<1124 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<1352 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<1439 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<1762 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<2147 by omega)] at a
    rw [if_neg (show ¬ (2226+(i-2366))<2226 by omega)] at a
    rw [if_pos (show (2226+(i-2366))<2254 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2394 : i<2510
  · have shift : 2394+((140+(i-2394))-140)=i := by omega
    have a := r (140+(i-2394)) (by omega)
    rw [if_neg (show ¬ (140+(i-2394))<39 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<44 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<51 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<56 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<75 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<91 by omega)] at a
    rw [if_neg (show ¬ (140+(i-2394))<140 by omega)] at a
    rw [if_pos (show (140+(i-2394))<256 by omega)] at a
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6785, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<2319, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<9104, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<256, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6785 2319 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
