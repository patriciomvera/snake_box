import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
theorem bankWitness (v : Nat → Nat) : ∃ b : Nat → Nat, b = v := ⟨v, rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0xe100908313f60070069028707ce040e0604676704023303140402232302040f0901021d1900063b0601111301930700690afd420402383b02061d1c0b02690ab901860402541f030e30031d0c00040e061001d3200a760a1f0a00690ad867040236023b23020418010207021002690ad867040273040c19180102090c080f003f0bc302730859060069028708d16704024a0402230520040f0901020702080c150008f40e018006040226200e100102070104090811006909d91404018a4404027303011f1e01020f0e1100690ab901860402541f030e3001021d0d000b05010b1001020931474c0b000106081112061906192020500c001e220f0f010c35400801500f010c02731e07001e3f0908100240271701110e0c00690ab90180060402541f090831021d0d000a01e7225e0a181f0700040c020a01e7018041070010020a01a83f0908010f60400b00040e0901b137180a01801f0900120901b1413e423707000404040303041a045c280a0001c11e2003020408131d090009827d431917030606030e0a000f18090f05040188070023100b020201810e07001c17081103100a0201910900090415020c141a2370090014111c030a07018c07003b0415080d177c07000f050c01200f120b0221700b00140c0c15030a0201910800040e0a01af5b257907001f410b04310f4f0700142d030a02751c0700142d030c1c593a0700050e060401e70180241d0800050c0206040c01db018041090014290403081a01930700120a01af3823255c1d0800041b0d04041309031c09013008210d020191060018030f0e19080d336009000830051c0f514007000f1003062a0e010c751e0a00790e320e2a07070703260a00021e1210020c51231d09001b140d030a0201910700030280040801b505003f0302070607080d5f340a001d400c120503384108000a01e70b175e221f07000a01e70a185e0a3707000a01e70a760a0a2d07000cc50a32443c400600170907150301810407000c02061001e57d031a1d0900050c0c0c01e70180082d08000601052b01c705001f1108070301a206002909c401d3070a141e0d10444e0b00,783) else (0x4d3230103105000180601e0111301e0700530bd002050101d9060053099a03c005040001c3520c22521e06001c01e7443c043d06000caa20200538064228080001e01f120629011f07002801d3087808410600110201210f0c01af0700019109941f0160250b030e09001008040c5c01c03f0908030d011f0d000c01db0a760a370600530c8b303810070f021008070b0608010f0f030e13000c930e7a6a0400611e09080f03020408111f0b000ac4060a02740c1007000ce006097704010be42a06503005010cc90656245c1c0600530ad1018060031c11012f090111030518243c0403080907111808100f010303020c0c243c04031107111818200f000309090f20407c0700530ad1018060011e050c30200a002908a3100c01fc6b043d0800530cd0020b054f06002a0a0701061b018e070008dd5606245c1c06000abe06126818100600180401e7071960410700790201110c243c01091503061a1e200f0002851a293d06161f0700033518165a2610070009031804344d480700030908301f019b06000ceb070701091801020f1c03217e0d000f0504191f40700700301f01050b11018e07000216060303018b06000a370105011b018e070009eb02851e100d45060109eb01f0151e10520601182003021c604007003f0bc3025b205906002010033e640418030304020804080e005d0c17401e05010e060401af01805b1e07000e06040c01a301807907000810142d03019d060014110f0d030a0193070009827d034007191003060609080c00142004090f0191060001bc181a020e0e7207012401a3020501b059010c741f06001838090a020301910700,604))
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<171 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (0+(i-0)) else if i<207 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (867+(i-171)) else if i<252 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (983+(i-207)) else if i<272 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1169+(i-252)) else if i<485 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1297+(i-272)) else (Classical.choose c6Fresh) (i-485)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<9798 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i else (Classical.choose c6Left) (i-9798)) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<696 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (171+(i-0)) else if i<776 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (903+(i-696)) else if i<917 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1028+(i-776)) else if i<1025 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1189+(i-917)) else if i<1412 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (1510+(i-1025)) else 0) := by exact bankWitness _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<606, T (if i<171 then x (0+(i-0)) else if i<207 then x (867+(i-171)) else if i<252 then x (983+(i-207)) else if i<272 then x (1169+(i-252)) else if i<485 then x (1297+(i-272)) else y (i-485)))
    (r : ∀ i<1412, T (if i<696 then x (171+(i-0)) else if i<776 then x (903+(i-696)) else if i<917 then x (1028+(i-776)) else if i<1025 then x (1189+(i-917)) else if i<1412 then x (1510+(i-1025)) else 0)) : ∀ i<1897, T (x i) := by
  intro i hi
  by_cases e0 : i<171
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<171 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e171 : i<867
  · have shift : 171+((0+(i-171))-0)=i := by omega
    have a := r (0+(i-171)) (by omega)
    rw [if_pos (show (0+(i-171))<696 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e867 : i<903
  · have shift : 867+((171+(i-867))-171)=i := by omega
    have a := l (171+(i-867)) (by omega)
    rw [if_neg (show ¬ (171+(i-867))<171 by omega)] at a
    rw [if_pos (show (171+(i-867))<207 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e903 : i<983
  · have shift : 903+((696+(i-903))-696)=i := by omega
    have a := r (696+(i-903)) (by omega)
    rw [if_neg (show ¬ (696+(i-903))<696 by omega)] at a
    rw [if_pos (show (696+(i-903))<776 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e983 : i<1028
  · have shift : 983+((207+(i-983))-207)=i := by omega
    have a := l (207+(i-983)) (by omega)
    rw [if_neg (show ¬ (207+(i-983))<171 by omega)] at a
    rw [if_neg (show ¬ (207+(i-983))<207 by omega)] at a
    rw [if_pos (show (207+(i-983))<252 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1028 : i<1169
  · have shift : 1028+((776+(i-1028))-776)=i := by omega
    have a := r (776+(i-1028)) (by omega)
    rw [if_neg (show ¬ (776+(i-1028))<696 by omega)] at a
    rw [if_neg (show ¬ (776+(i-1028))<776 by omega)] at a
    rw [if_pos (show (776+(i-1028))<917 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1169 : i<1189
  · have shift : 1169+((252+(i-1169))-252)=i := by omega
    have a := l (252+(i-1169)) (by omega)
    rw [if_neg (show ¬ (252+(i-1169))<171 by omega)] at a
    rw [if_neg (show ¬ (252+(i-1169))<207 by omega)] at a
    rw [if_neg (show ¬ (252+(i-1169))<252 by omega)] at a
    rw [if_pos (show (252+(i-1169))<272 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1189 : i<1297
  · have shift : 1189+((917+(i-1189))-917)=i := by omega
    have a := r (917+(i-1189)) (by omega)
    rw [if_neg (show ¬ (917+(i-1189))<696 by omega)] at a
    rw [if_neg (show ¬ (917+(i-1189))<776 by omega)] at a
    rw [if_neg (show ¬ (917+(i-1189))<917 by omega)] at a
    rw [if_pos (show (917+(i-1189))<1025 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1297 : i<1510
  · have shift : 1297+((272+(i-1297))-272)=i := by omega
    have a := l (272+(i-1297)) (by omega)
    rw [if_neg (show ¬ (272+(i-1297))<171 by omega)] at a
    rw [if_neg (show ¬ (272+(i-1297))<207 by omega)] at a
    rw [if_neg (show ¬ (272+(i-1297))<252 by omega)] at a
    rw [if_neg (show ¬ (272+(i-1297))<272 by omega)] at a
    rw [if_pos (show (272+(i-1297))<485 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1510 : i<1897
  · have shift : 1510+((1025+(i-1510))-1025)=i := by omega
    have a := r (1025+(i-1510)) (by omega)
    rw [if_neg (show ¬ (1025+(i-1510))<696 by omega)] at a
    rw [if_neg (show ¬ (1025+(i-1510))<776 by omega)] at a
    rw [if_neg (show ¬ (1025+(i-1510))<917 by omega)] at a
    rw [if_neg (show ¬ (1025+(i-1510))<1025 by omega)] at a
    rw [if_pos (show (1025+(i-1510))<1412 by omega)] at a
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<9798, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<606, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<10404, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1412, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) (Classical.choose c6Left) (Classical.choose c6Right)
    9798 606 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
