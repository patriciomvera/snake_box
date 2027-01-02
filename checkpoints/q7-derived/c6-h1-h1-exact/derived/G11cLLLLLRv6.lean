import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0xa01e7225e0a181f0700040c020a01e7018041070010020a01a83f0908010f60400b00040e0901b137180a01801f0900120901b1413e423707000404040303041a045c280a0001c11e2003020408131d090009827d431917030606030e0a000f18090f0504018807003e100e0d03145e1e080023100b020201810e07001c17081103100a0201910900090415020c141a237009001f0e10230f10090511090014111c030a07018c07003b0415080d177c07000f050c01200f120b0221700b00401c0d0710601c070001c5041b091018080802020902080d0c701000140c0c15030a0201910800040e0a01af5b257907001f410b04310f4f0700142d030a02751c07002c541502080d0b39080c240b00142d030c1c593a07001b29180d175320090800146903144d060901130c0a001206040c01db071c5d410900043c040b1a1748340800050e060401e70180241d0800050c0206040c01db018041090001c50202242808080202090a0d0c10600f0014290403081a01930700120a01af3823255c1d0800041b0d04041309031c01910a000c08040c01a02e3b1733490a003008210d020191060018030f0e19080d336009003e02121717423a07000830051c0f514007000f1003062a0e010c751e0a00790e320e2a07070703260a001b41010c174d110d020f0a00021e1210020c51231d09001b140d030a020191070001c91752177c0500030280040801b505003f0302070607080d5f340a003e020d021a17423a08001d400c120503384108000a01e70b175e221f07000a01e70a185e0a3707000a01e70a760a0a2d0700443c2d1403033b0e111f0a000cc50a32443c40060017090715030181040700030501030201020b04020a580e2c0e000c02061001e57d031a1d09000502260201090201050c020a583a0e00050c0c0c01e70180082d08000601052b01c7050008c401804003041910010e110a001f1108070301a206002909c401d3070a141e0d10444e0b00,721) else (0x1c96917601c050001a7225e0b171e2f0f2009001469174d131c06006906114f2d0500501902025316177c04001232242a0e010c14033e06080a06120e10004d020e0c17423a0700240f29010c1205037909006917403c04000344121317463607003f0bc3025b2059060045034b100b02156e0e09000ba522032930020b176e0a040b002010033e640418030304020804080e005d0c17401e05010e060401af01805b1e070001c502020308252c0d021504780c000e06040c01a301807907000810142d03019d06004f0e020a174b0829080014110f0d030a0193070009827d034007191003060609080c00142004090f0191060001bc181a020e0e721f0800146903144c10030f0602060b002401a3020501b059010c741f06001838090a0203019107002a018002462317032a110f2f0b000b14141c0d0d02157c09000e100908313f60070069171b61040069028707ce040e0604676704023303140402232302040f0901021d1900063b06011113019307004469170b1005015316171b610500690afd420402383b02061d1c0b02690ab901860402541f030e30031d0c00040e061001d3200a760a1f0a00690ad867040236023b23020418010207020c0812005e0b173d3f0500690ad867040273040c19180102090c080f003f0bc302730859060069028708d16704024a0402230520040f0901020702080c150008f40e018006040226200e100102070104090811006909d91404018a4404027303011f1e01020f0e1100690ab901860402541f030e3001021d0d00033e020f1a174602340900400f1a173d051b1f080009fd01c969177c05000b05010b1001020931474c0b000106081112061906192020500c001e220f0f010c35400801500f010c02731e07003b2e177c04003f0be9045720401f07001e3f0908100240271701110e0c00690ab90180060402541f090831021d0d0001c9691777050500,699))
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<88 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (0+(i-0)) else if i<101 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (867+(i-88)) else if i<138 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (983+(i-101)) else if i<152 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1169+(i-138)) else if i<295 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1297+(i-152)) else (Classical.choose c6Fresh) (i-295)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<9798 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-9798)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<779 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (88+(i-0)) else if i<882 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (880+(i-779)) else if i<1031 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1020+(i-882)) else if i<1145 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1183+(i-1031)) else if i<1602 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1440+(i-1145)) else 0) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<419, T (if i<88 then x (0+(i-0)) else if i<101 then x (867+(i-88)) else if i<138 then x (983+(i-101)) else if i<152 then x (1169+(i-138)) else if i<295 then x (1297+(i-152)) else y (i-295)))
    (r : ∀ i<1602, T (if i<779 then x (88+(i-0)) else if i<882 then x (880+(i-779)) else if i<1031 then x (1020+(i-882)) else if i<1145 then x (1183+(i-1031)) else if i<1602 then x (1440+(i-1145)) else 0)) : ∀ i<1897, T (x i) := by
  intro i hi
  by_cases e0 : i<88
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<88 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e88 : i<867
  · have shift : 88+((0+(i-88))-0)=i := by omega
    have a := r (0+(i-88)) (by omega)
    rw [if_pos (show (0+(i-88))<779 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e867 : i<880
  · have shift : 867+((88+(i-867))-88)=i := by omega
    have a := l (88+(i-867)) (by omega)
    rw [if_neg (show ¬ (88+(i-867))<88 by omega)] at a
    rw [if_pos (show (88+(i-867))<101 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e880 : i<983
  · have shift : 880+((779+(i-880))-779)=i := by omega
    have a := r (779+(i-880)) (by omega)
    rw [if_neg (show ¬ (779+(i-880))<779 by omega)] at a
    rw [if_pos (show (779+(i-880))<882 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e983 : i<1020
  · have shift : 983+((101+(i-983))-101)=i := by omega
    have a := l (101+(i-983)) (by omega)
    rw [if_neg (show ¬ (101+(i-983))<88 by omega)] at a
    rw [if_neg (show ¬ (101+(i-983))<101 by omega)] at a
    rw [if_pos (show (101+(i-983))<138 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1020 : i<1169
  · have shift : 1020+((882+(i-1020))-882)=i := by omega
    have a := r (882+(i-1020)) (by omega)
    rw [if_neg (show ¬ (882+(i-1020))<779 by omega)] at a
    rw [if_neg (show ¬ (882+(i-1020))<882 by omega)] at a
    rw [if_pos (show (882+(i-1020))<1031 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1169 : i<1183
  · have shift : 1169+((138+(i-1169))-138)=i := by omega
    have a := l (138+(i-1169)) (by omega)
    rw [if_neg (show ¬ (138+(i-1169))<88 by omega)] at a
    rw [if_neg (show ¬ (138+(i-1169))<101 by omega)] at a
    rw [if_neg (show ¬ (138+(i-1169))<138 by omega)] at a
    rw [if_pos (show (138+(i-1169))<152 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1183 : i<1297
  · have shift : 1183+((1031+(i-1183))-1031)=i := by omega
    have a := r (1031+(i-1183)) (by omega)
    rw [if_neg (show ¬ (1031+(i-1183))<779 by omega)] at a
    rw [if_neg (show ¬ (1031+(i-1183))<882 by omega)] at a
    rw [if_neg (show ¬ (1031+(i-1183))<1031 by omega)] at a
    rw [if_pos (show (1031+(i-1183))<1145 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1297 : i<1440
  · have shift : 1297+((152+(i-1297))-152)=i := by omega
    have a := l (152+(i-1297)) (by omega)
    rw [if_neg (show ¬ (152+(i-1297))<88 by omega)] at a
    rw [if_neg (show ¬ (152+(i-1297))<101 by omega)] at a
    rw [if_neg (show ¬ (152+(i-1297))<138 by omega)] at a
    rw [if_neg (show ¬ (152+(i-1297))<152 by omega)] at a
    rw [if_pos (show (152+(i-1297))<295 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1440 : i<1897
  · have shift : 1440+((1145+(i-1440))-1145)=i := by omega
    have a := r (1145+(i-1440)) (by omega)
    rw [if_neg (show ¬ (1145+(i-1440))<779 by omega)] at a
    rw [if_neg (show ¬ (1145+(i-1440))<882 by omega)] at a
    rw [if_neg (show ¬ (1145+(i-1440))<1031 by omega)] at a
    rw [if_neg (show ¬ (1145+(i-1440))<1145 by omega)] at a
    rw [if_pos (show (1145+(i-1440))<1602 by omega)] at a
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<9798, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<419, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<10217, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1602, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    9798 419 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
