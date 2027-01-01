import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0x502e0109081f110e0109071f0c00019f601e0109080d091a1f09160c001601a41b0f0f2f030628200606340d00062a0e122e01070a07270907110d0148080f1f0111072f010701101f0d0001e025304709301007000419030c11065808092f110b00290a94070d2d0217020b0d5115021d0e00020f0f03061303020b040a01840c0007180b170906090a0202040701870d0005070c0710170201030909010b021a024215120139500f1f010908300e0109071f0d00022402090313020d50062a100c001c01b6140e020e0a241a0810120e09370f00010d1005020328030d0e364e0c005302dd08d62a262e0109081a160e0109071b0411006e100109081f061207110e110c00078f02971e22250b0e01090603070509080f001c01ba0307180c02080303010607035609090301171c150009fe50140a10020c340709100e0201020c09081200018020182801270f0918090e110c00080d130e025d0606181c0a00130b250607030202090e01840b002b020f0d041a360e060c060a1e0d00030c021e010c03020e370910130c110f0004120c0102032b110207374e0c000c0215020d020f0d031b330305091817100109fe251c110f060710020b3507190e03020b0111130008c401800c342011020c0d040a002b020f020b041a360e180a1e0c001804080d06040a02184506060106111c1000310f0f02040617602c09001c110f020407030d0e01840a00530bdd55200b054f070001d323020f1c03020b741e0a001c130e0209084c0606181c0b001e05020d02110b03020b0210370906060412020b1401083808072906010701100e110c000ace120c100e1d2709101d06040c001e05111c02010d040406661e0c002b02dd0980160f060901110a301d1907130410000c0c2602080a101c4010080c1c0d00040802160e020f2b14220e180a1e0e00530ab301802a540109081a161f1f0c000aa4225e1e040c120700720e304002100717070910300c00010b021506110208050711432602260f000838081f110601070109071f0c00010d100b09022218360e22021c0d00081e1a081f060b0707010915110d0007d501c9181a0e0f0920060117011b040e000b1d110206020507020f69280c000285243725241c060001d510300e02010d01050401880b00420e10011e11120e110509030e0d00010d02010202090105018c0a00510bd70601d404002142012d0f031e120e01021f0e0d000180200a36240c07090a16200b005a1e0106051323060118051a0c003c021a030914010204070e29040213060a121200290af10180400400281903100c0901880700030b11033e01080532600a00,961) else (if page < 2 then (0x98609352207090f02080e071e01110e0001d30c190f0f060703020b740b0101d314201c03020b04701e0a001e32030404050e0184080007941801aa48170f100109081f1807110e1110000c0c170f0208170f100111072709070828110029018f08e20c060b06060902080304060703020b0210120d0311050806060103080a0d050c23000c080f0303090208070d030d0210400907081202140f06090208070d03020b52090f0a1e100001a00807050417090a02140a0204280840100050730d10011e030e2011020c110d000c17020d02150a020d02400608230d1010000c0c080e0106090208070d030d120a06102018091f150001ab11030f060b1f0d042e600b000c080f02040b150703020b0440062b1d100008d6610d1001090810200e11020705030e10000c0c260208080f0f100111072709070828110007070408040506091707030d0e33030105082f1301230604050210050a020b043d0c060504120558040508121d110b000c01aa0c0c170204090210050703020b040a162006080606161e19000c0c1702040b10050703020b042020062b11010c17020404071c03020b040a36310e010c1702040b150703020f09681d0d0004080a081e1a08071f08020707111f0f001e05111c02010d040a661e0b004301800a0e0a05050417090c0e0612071708080606043016000180300d33121e030d06060103032d0e00120c0c2602080d0a0f010f01110727090708171114001c0198440c0a26410f0907120d030e0e001c01e80a0d0420450c23040d0b0001ea05041758020708060623110c001001040920031e201f210a013005090a080e0102070e0801110727090701101301300608122e0111071f080907111f0e000c0c170f02080d19010f0111072709070828120001aa2f0f02080d06050e010f1226081030100001aa320c020808040c040a1001110727090701090711040a17002e0c0214104e0c060601330b0001d90205080a070d040f470809370d0032080214105208060601330b0001e80a080c18043e080909101e0c0001e70c121e222e0207040301090612060810001811140c090a0e03018509003e0a080506041f0111071f08090708091f110009120e0a020c480702092e0b004404083048081010030f06080c000f170703100641084009000c0c260208360111071e09090708280f001818010f0806010706030d0103018e0e00300e02100f0c1301110727090712100e10000c010b18100f02040710010301095c281000530ab301802a540109080d0d163e0c00041801d902170d090f03018e0a000f1205090f03020c01181b030910111f1000230c0403043a0c4008000c862a141206280111071314090708091b0411001e120e122e01110707200a0430020c122e0111071b0c0907111f0e00020f2f31140c40070009960f0204180301602304060b00030c020f060703050907060412071e0910131d1300502e01110718180701101f0b00171702080104071001026702260d00,1089) else (0xbb41e140c1e060a02100109080706030e01030c1014020ca40c060207051e1002220707020f0a0509071f1114000ca40c0807051e101320100a051e220e0001c60c0c0804120c0c05031e02080d07030d02100d0901c60c0c2602080d07030d02010f0111072709070817150101b60c1a03090208070607030d410207080919120201b60c180203090208070607030d02100a0f190e0907120d17010c0c190d020814030d02100111072709070817130108f45010051406030e01150a130b010e010790040c0c29019f50101f030e011f1f0e0101c10c190409020f0607030d410207080606231113000c0c260208170f1001110727090708091f110001861102120409210207040208080a2e0830101200610d100109081e01110e11020705110f000c0c1e080208170f1001110727090708281100,310)))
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<1012 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<1168 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1051+(i-1012)) else if i<1403 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1213+(i-1168)) else if i<1495 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1464+(i-1403)) else if i<1837 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1557+(i-1495)) else if i<2238 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1942+(i-1837)) else if i<2366 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2377+(i-2238)) else (Classical.choose c6Fresh) (i-2366)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<39 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1012+(i-0)) else if i<45 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1207+(i-39)) else if i<61 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1448+(i-45)) else if i<62 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1556+(i-61)) else if i<105 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1899+(i-62)) else if i<139 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2343+(i-105)) else if i<400 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2505+(i-139)) else 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<2510, T (if i<1012 then x (0+(i-0)) else if i<1168 then x (1051+(i-1012)) else if i<1403 then x (1213+(i-1168)) else if i<1495 then x (1464+(i-1403)) else if i<1837 then x (1557+(i-1495)) else if i<2238 then x (1942+(i-1837)) else if i<2366 then x (2377+(i-2238)) else y (i-2366)))
    (r : ∀ i<400, T (if i<39 then x (1012+(i-0)) else if i<45 then x (1207+(i-39)) else if i<61 then x (1448+(i-45)) else if i<62 then x (1556+(i-61)) else if i<105 then x (1899+(i-62)) else if i<139 then x (2343+(i-105)) else if i<400 then x (2505+(i-139)) else 0)) : ∀ i<2766, T (x i) := by
  intro i hi
  by_cases e0 : i<1012
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<1012 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1012 : i<1051
  · have shift : 1012+((0+(i-1012))-0)=i := by omega
    have a := r (0+(i-1012)) (by omega)
    rw [if_pos (show (0+(i-1012))<39 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1051 : i<1207
  · have shift : 1051+((1012+(i-1051))-1012)=i := by omega
    have a := l (1012+(i-1051)) (by omega)
    rw [if_neg (show ¬ (1012+(i-1051))<1012 by omega)] at a
    rw [if_pos (show (1012+(i-1051))<1168 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1207 : i<1213
  · have shift : 1207+((39+(i-1207))-39)=i := by omega
    have a := r (39+(i-1207)) (by omega)
    rw [if_neg (show ¬ (39+(i-1207))<39 by omega)] at a
    rw [if_pos (show (39+(i-1207))<45 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1213 : i<1448
  · have shift : 1213+((1168+(i-1213))-1168)=i := by omega
    have a := l (1168+(i-1213)) (by omega)
    rw [if_neg (show ¬ (1168+(i-1213))<1012 by omega)] at a
    rw [if_neg (show ¬ (1168+(i-1213))<1168 by omega)] at a
    rw [if_pos (show (1168+(i-1213))<1403 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1448 : i<1464
  · have shift : 1448+((45+(i-1448))-45)=i := by omega
    have a := r (45+(i-1448)) (by omega)
    rw [if_neg (show ¬ (45+(i-1448))<39 by omega)] at a
    rw [if_neg (show ¬ (45+(i-1448))<45 by omega)] at a
    rw [if_pos (show (45+(i-1448))<61 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1464 : i<1556
  · have shift : 1464+((1403+(i-1464))-1403)=i := by omega
    have a := l (1403+(i-1464)) (by omega)
    rw [if_neg (show ¬ (1403+(i-1464))<1012 by omega)] at a
    rw [if_neg (show ¬ (1403+(i-1464))<1168 by omega)] at a
    rw [if_neg (show ¬ (1403+(i-1464))<1403 by omega)] at a
    rw [if_pos (show (1403+(i-1464))<1495 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1556 : i<1557
  · have shift : 1556+((61+(i-1556))-61)=i := by omega
    have a := r (61+(i-1556)) (by omega)
    rw [if_neg (show ¬ (61+(i-1556))<39 by omega)] at a
    rw [if_neg (show ¬ (61+(i-1556))<45 by omega)] at a
    rw [if_neg (show ¬ (61+(i-1556))<61 by omega)] at a
    rw [if_pos (show (61+(i-1556))<62 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1557 : i<1899
  · have shift : 1557+((1495+(i-1557))-1495)=i := by omega
    have a := l (1495+(i-1557)) (by omega)
    rw [if_neg (show ¬ (1495+(i-1557))<1012 by omega)] at a
    rw [if_neg (show ¬ (1495+(i-1557))<1168 by omega)] at a
    rw [if_neg (show ¬ (1495+(i-1557))<1403 by omega)] at a
    rw [if_neg (show ¬ (1495+(i-1557))<1495 by omega)] at a
    rw [if_pos (show (1495+(i-1557))<1837 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1899 : i<1942
  · have shift : 1899+((62+(i-1899))-62)=i := by omega
    have a := r (62+(i-1899)) (by omega)
    rw [if_neg (show ¬ (62+(i-1899))<39 by omega)] at a
    rw [if_neg (show ¬ (62+(i-1899))<45 by omega)] at a
    rw [if_neg (show ¬ (62+(i-1899))<61 by omega)] at a
    rw [if_neg (show ¬ (62+(i-1899))<62 by omega)] at a
    rw [if_pos (show (62+(i-1899))<105 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1942 : i<2343
  · have shift : 1942+((1837+(i-1942))-1837)=i := by omega
    have a := l (1837+(i-1942)) (by omega)
    rw [if_neg (show ¬ (1837+(i-1942))<1012 by omega)] at a
    rw [if_neg (show ¬ (1837+(i-1942))<1168 by omega)] at a
    rw [if_neg (show ¬ (1837+(i-1942))<1403 by omega)] at a
    rw [if_neg (show ¬ (1837+(i-1942))<1495 by omega)] at a
    rw [if_neg (show ¬ (1837+(i-1942))<1837 by omega)] at a
    rw [if_pos (show (1837+(i-1942))<2238 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2343 : i<2377
  · have shift : 2343+((105+(i-2343))-105)=i := by omega
    have a := r (105+(i-2343)) (by omega)
    rw [if_neg (show ¬ (105+(i-2343))<39 by omega)] at a
    rw [if_neg (show ¬ (105+(i-2343))<45 by omega)] at a
    rw [if_neg (show ¬ (105+(i-2343))<61 by omega)] at a
    rw [if_neg (show ¬ (105+(i-2343))<62 by omega)] at a
    rw [if_neg (show ¬ (105+(i-2343))<105 by omega)] at a
    rw [if_pos (show (105+(i-2343))<139 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2377 : i<2505
  · have shift : 2377+((2238+(i-2377))-2238)=i := by omega
    have a := l (2238+(i-2377)) (by omega)
    rw [if_neg (show ¬ (2238+(i-2377))<1012 by omega)] at a
    rw [if_neg (show ¬ (2238+(i-2377))<1168 by omega)] at a
    rw [if_neg (show ¬ (2238+(i-2377))<1403 by omega)] at a
    rw [if_neg (show ¬ (2238+(i-2377))<1495 by omega)] at a
    rw [if_neg (show ¬ (2238+(i-2377))<1837 by omega)] at a
    rw [if_neg (show ¬ (2238+(i-2377))<2238 by omega)] at a
    rw [if_pos (show (2238+(i-2377))<2366 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2505 : i<2766
  · have shift : 2505+((139+(i-2505))-139)=i := by omega
    have a := r (139+(i-2505)) (by omega)
    rw [if_neg (show ¬ (139+(i-2505))<39 by omega)] at a
    rw [if_neg (show ¬ (139+(i-2505))<45 by omega)] at a
    rw [if_neg (show ¬ (139+(i-2505))<61 by omega)] at a
    rw [if_neg (show ¬ (139+(i-2505))<62 by omega)] at a
    rw [if_neg (show ¬ (139+(i-2505))<105 by omega)] at a
    rw [if_neg (show ¬ (139+(i-2505))<139 by omega)] at a
    rw [if_pos (show (139+(i-2505))<400 by omega)] at a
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
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6785, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<2510, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<9295, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<400, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6785 2510 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
