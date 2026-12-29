import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x120b1906040402cc120b1f29171f3a0800019c01ca0105180308122a27020f03052415030914130008101d51020f03050c301d0b002f994b01d707200102120f1b01990b0002cc120b031c29170702135d01c10707141a0b1a0538081f3a0e0001d72701142406019907005d6060010707141a0b18023d11163a0f0001d0352a27020f08401909001002cc120b1f29171f3a09003401a02102120b031c380809160b17180f001002cc1203071002cc0c060b041b29171f3a0b00282b201601c8200102120b221e1727051c1911000b1f2917021d0601360b48171f3a0600111001021203084808031110010212030804443622180c000f02a8020b0f02a1070809100102120b0f1029700e002d030a0244360d07011b3827080705082d0800360b4817041b06013601062412020948171f3a08000c10184001f708091003050d020948700f00018801c007111001021202091f59063a0e001810030c060209780622180b00360209481718073a08000802dc07360b0f39170414070d04290e00360108241202090b3d1718073a0a0031c1111001021202090f3958180c0010260b48171f3a070010260b48171f0d2d0800038132d02d020b0244080720140d18080e00502d030a025327070210260b1038171f0d2d09001b400718080c080409200a001502cf0808110102120209100f49160d0f0301c8101101021216050f491605080d180810002f991502981c03122a64080d140c0c0002a82103120e1c0199070002c80721031202091f590606340c0002cf0907120f050b100f29360d2d0d001020060b4817060209270602091038080f1f3a0b00,599) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<7234 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) i else (Classical.choose u25Fresh1) (i-7234)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2ac0421150b0b2f0e23130a015501cf0421150b0b2e0f090218150b48363a0600556c630419080607556c630419040415162e1e0938200e0001cf211916614c060038530601d81815440f181e0a01348b0c01c0033a050533af02a80325150b5721060901000602aa27150b48363a0700049d32d9021020020d1808090002a901060918150b104702110e060d013302aa27150b4836070135d806211515023c040d23020b010e19150b4805020e19150b0b3d363a080001854a0e111d461c0908071a0f1404080f000e19150b48360e2c080001c10e19150b4836070101c0010e2e0b0b3538063a0a0001c1010835d80e19150b48060335d80e19150b1b2d360d2d0a000291490e19150b1b2d24122d0d0c00070719150b48363a080001c20707191553181e0b2f0a00349601d02e53181e0e2c0800000a01c107072e0b40170908160a0107072e0b20201702071e3a0b00049d2ff901c20e2e620230020d200b000b48171f3a05000c102b4901d40206200102120707083508362e0408140001d12001020c050601c0080f20040601ca0720010e064b083621190b0001d50227011401c30600071901020c062b28360e2c0b007f3101f30c19030c06160401a90b0002a52001140d1806019808000b1f29171f3a0600339e0602ac1108010e061a091404180f0c1e17010916140032b7587c01db2e0d0e531b050825080d00120b1f29171f3a0700,521) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<7282 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i else (Classical.choose u25Fresh2) (i-7282)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35e6010535d80e2e0b480502000635e52e0b0c3c050232fa02dd0e030501cf2e0b48363a060001c0030420160b501810060d0421080e00349601c00f2e0b0b35380609013497010632fb019c01cf2e0b48360701348901cf0e2e0402055721063a0b0033b66101c00f2e0b5711100632080c0028060b48040228060b1038360601616f2e164c0901021b090128060b10102806020828060b48363a07002f02b809180d0b4819021b0a28080d0002d728060b0f393607010b482f03020b482703030b48072008073a070035d707082e0b0b0e0b33140408070d050b18051200150b48360401150b4830060501038115040704032501050421150b48363a070003a0030408190b0c180960400b0025150b482f07060125150b0b3d363a07002201d104082e53180c03080732080d0001c0033a0b0b6d40070002ab0520150b372027080101cf25150b0b3d36070101cf25150b0b3d270f080101cf0421150b0b3d363a090008190f060b4870070001cf0421150b0b2f0e270f3a0b0001ac044b0421070e0b48231332080d00,395) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<7327 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i else (Classical.choose u25Fresh3) (i-7327)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x26163d171f05011915163d082e06015320163a040002dd0807090808010e06230729700d004b01d52901021201c3070036532016040136932b28363a05004335d0163d0f0840070143359b3562481906003694532016040135d80630062b283607013694010535df352a29040335d93b020435d905365320163a070035d93b020535d906355320162119080048351a1029363a070035d93b2b2820160602348e01cb35062b280603302001020c061b38080335d90530062b2836070235de360a10115e2119080035de360a2140081607010b483603011b0420160b57090711060a013c0b483604013c0b4820163a06003c0b4803043c0b202820162119080033ae02b9200d15014c0203040802140d2d0f003c0b2028201611101909006b200601c93c0b48021e160110290d002001cf3c0b48020618070f14260c0002e3360b4820163a0700349e4f20162a4916112909003c0b482115050100050d2e02040d091a0b0b48363a080031da02b003040d131d5b04104d0b00091a0b0b0927090f360c06280c00,390) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<7367 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3) i else (Classical.choose u25Fresh4) (i-7367)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x8091015030404140b1a1f1f02050e1319110002e311250b0f10310810163a0b002ede0402984007112503080b041019031d1f09381200328b01ec30602017290e01090807090f180920110002e3112502091f310810160a0102dc182502091f31080b050f073a0d000810151a3a0f100f07050c020f180e0003a01825020504140b31080704050f070238110003a018250209031c31080704050f073a0f00329f01d801801815070408030405040727010903150f150329160001d5042507040807054b041b0e2c0d0002e311252a3920063a080011252a390719062119090002e311251b0f392006080102f4256b1e3a050009252a38090816111011080b0002f4251a511e3a0600250b0f10310709081611290b002ede02c43848122e1840080010150b0f4107091e11290a002a01864906020f10150b5007180f32080f0001d810150b3720271129090001f931d101e1101709181f1010270b010402f0251a511e060101cf0910150b372011163a0a0001d009250b0f10380908070f12280d00794807080910150b0f1028091a0509182008120002f4251a49081e3a0700018901c00304080910150b0f5b0e06120e010106080910150b0f213a0e180c0102b809250b020d213a26280a000302f1251a49081e3a0800049d2ede03992b3808082007290a0035e60807017105000302f1251a49080c123a09000302f1251a49080c070310283320028605174c0808041221190e002f9902b1200805170e524c090003019901f008050b0f101821141221190e0002a73298650202021e373b041011080d00328b019301a140250b0f10181928061110190f0002f4256b0717050153363a030031c210250a1037020f080831200c00163d360301163d181e3a05000f091f06163d244c080026163d363a0500,659) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<7409 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State4) i else (Classical.choose u25Fresh5) (i-7409)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33a004029f06200102122a2a350b01019301e1131201893a060002b13f050404140103031147410c0002a42503120601bd0600019301ca17130403019301ca1711021201893a080001f801061110011f01b8080002f4080b120a20380859090002f4252b5e3a050001d701e1100102120b0f1120172711290e002901f80711100102120b0f01a90b0001d701d12003120f1c1808100720070d0102f42563263a05003f2920080c0c02060216019408200102122b381f07020c2c1700510c0c02060201aa0808180102120205040f11381f07020c03180118030c062b10081808260d04290d000c02060201aa2b1202090f6f06082c0e0002f4252a39263a060003a810250b040b1039071807020f0d0233cf20386b120b1f110f07191807050c0f0214110b1f110f190718071111180d0002f4252a3920063a0700358f03120b03150711480b1d180c001302e1252a392606011302e1252a391f073a0800328b01860201f4080102120a2001800b0102f42503081f391f0721090133b3021a58185102120308100f11080e0a2707021f140103ad30fa01803a060e310c0c100a0102eb092503080f10391f0721190c0002e3112563040202e3010602dc0711255b050320041c019604030908100102120b0f113010036401f807112505046401f807111f065b08263a0a0033b62901f80304040d10151a114816020830100034ee090810150b472051090002e311252a3108260701029c47360a201946070102e311250b1f310810163a0a00,556) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<7457 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i else (Classical.choose u25Fresh6) (i-7457)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1402ca26150b58263a08002ef2525e019a071f150b031501061101880e001402ca26150b38463a080003dd13101808011708101611290c001402ca2615241f2007031402cb05201543011f2621190b0007110f061a2a103508011402ca26150b381f273a090002db1511150b0315201f2722180c001402ca26150b381f20073a0a004335aa261a48084019080032fb1402ca26150b381f20073a0b0031bc2603120b03151870180a0032fb02e3360e0c09201f273a0a0035de10260e0c09201f2702380b004402de261502180a1f1f2007050c0331c603a22615021107030717081807200702030c0c1d140033f62877040a43130507270a2801070e001d371020052b0f070035eb29021b26110e031d02050a1315080f0031c603dd021829050a31c602df7e0241011707200702030c0c0e011402ca3b03401f20071d1d0a001402ca26150b1b633a0800036026050c1019070042400703011402ca26150b18036308011402ca26150b18033d2609011402ca26150b18031d4609011402ca26150b18031d1f273a0b0002db0e071103120b1b1d1f270a300d0002db02130d0403120b1b3c081f0c01010d071103120b0f0c15081f273a0e0031de0403120b1b150f1808590b0031de07120b1b15270810490a000205110f061a1b404e09000e180312230315081808260b011402f0150b18033d0808160a011402ca2610050b180344041b0b01341010353a05001402d0356e1b210601181d6a043c1906000301c1019a0620150b1803481b22180d000620153b270c14073a090035d806181d6a0455070002f42501893a0400029f2006010e060b0f0902011d1f0c14070201020c1102161700049d2ef203d221080c0a020c0a1f0b001601c12701140205041801a00a0002f4131201893a0500,654) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<7498 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6) i else (Classical.choose u25Fresh7) (i-7498)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1402f01503021402f0031201893a06002d01f933b1404808025708007131c603a13c13020a0b191807111611290f00328b1402f01501893a060001cd33b1404808045507006120100c2a191f111609011402f015424705011402f01563263a060003dd1307091808031508101611290d001402f0152b5e05011402f0152b17473a07004702da16262b37111602380a004702f02643021d11160b16190b0002de26150189040102de26152a5f050102de26152a39263a0700181d6a103019060002e3360a7f040103990a3847040102de26150b7e0501338e02c90201040d14080d0b104008170e0302a12803040d14080d0b10400807100906100102de26150b38463a070002a80d1403050d16050f3108170f130e19100002de0620150b3846070102de0620150b381f27080102de26150b0f6f060102cb060f11151a49260801354247030102de0521150b0f6f3a080001d70421031226019d070002cb052110050b0f05231908260c03329e02cb052110050b14051707192e0a07291000369342473a04001c02af052110050b14051707192e0a07291000023942473a05001c02af05051c10050b14051707192e0a0729110002af0a1c10050b0415061107192e0a07101911005b08080f0f0505071005140b0002af0a1c10050b1906112f1f050507101910005702cb3b132808181f0f11290b0003770f050c101907001c02ad0205051c10050b03110517202e0f017301d60205051c150209031105371f0f3a1000029d0205051c15020903110b311f0906061b1912001402ca26150b7e3a0700,579) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<7548 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i else (Classical.choose u25Fresh8) (i-7548)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5101d51e166227011c0402170b0001e810060b7e011c04190900018701e8160b2a2e0b0d0e3203050c00165b2e3a04001807060b3721261e1c0900165b18163a050002cc280b066b010716012004150c0025165b18163a060025165b18163505070011055b2e3a05003b2b400f020d330708002611055b2e3a060026165b1f0f350507000399010203841501893a040001d70621157a02400708000e101801062103120202071f31101e0a0711020c49062110050b182414070903150611101912000384151b6e04010384156303020384151a492605010384156a03020384151b4f1f3a060002e310264220084019080003841543463a0500328b01860201dc1808150a204040190c0002f320101001a905000384150b380402038415020503840f060b102806020384150b0a2e463a0700261a29021d11160b16090126151519021e1016021f190b00261a091808031d101611290b00150640082602300808002643022905160a17190900,364) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<7595 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i else (Classical.choose u25Fresh9) (i-7595)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1f00e4247221806001b02d50b04060b08100701990a0002890a4220180f060201f5094247040201f50942030401f5093b030501f5092417072126070201f0050942472218070001e31204052a020214190809110c240f07100034830291250907450f0702019c01f705030642060301f005090e344706026b1e020201fd424703020d6b1e03026b0f0f2204016b01050007125b100f0f1a08180800080a0224045f3a070067040f03046704030c04045a0d02061a6702061a5b0c03060812670306125a0d040f0f1a081809001601893a03001601890202160b7e211905002601cf160b5c130f0614011f0b00162a5f1b09160600160b7e021f0501160b7e1d0419060001fd0b191e473a060001e8160b7e011c04190800,280) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<7631 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i else (Classical.choose u25Fresh10) (i-7631)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x60a1041071413220c04080b00020c061a4107151222180a0036936227220f09060002e430061a104d24280800369362020536934a18030535e52e6214130503348d01d0082e1574220f09090034885e01ad4a181301130b17180b00369362120213220f0908004332b62c142d01f7080910080225090711025e1018130034cf01a10d62120213220f090a0034e601802d1a4812021322180a003685010834cf01a0020834e0206f0e62120213220f090b00019d0b300f1812021322180a0002a521142a380210153a090001fe01892218040030da146c144606140b1101023e030c0e0001fe7a020301fe4a300f2218060035de356a100f3a060001fe1b020401fe0b105f0f22060101c102120b3f3f011011090101fe0b5718040301c8367a030301c8360b6f0f221807001b283708070535070001c8360b630c050301c836020501c824020601c8081c1202780f221809001a29180810161129080001c107361b400817070301c824120260180f2218090001c8241202094f10100f3a0a0001c836022355050301fe25490c0f050201fe42020301fe010501ec12241e4722180700,419) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<7667 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i else (Classical.choose u25Fresh11) (i-7667)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x261a2127272206011a212727121006012b0a1328200727221809003b200727220b0d0700251a2127271210180800250108180d02081804091a21272712100c0c0b00781804090b0f1b010d1f13011312280f00361a210305361a1d042727121018090002f5180d0b0f0912063c24280b0010190d1a1b06272722180a0002df280e1a21050505090b302727220c0c090001cd02d031d210070424383722090f0c00361a482712100b0d0800112507080b023b0b2705110c0c0c0e0036940f0b0227141c0f070511041404080f0036936227221805001a0210080f1f2005022e04080c0035dd08091f0601891210080136935b020436933b200727050234e677363b0913041816090236934516030433c102d25b030433c102d24417040433c102c0125b07272207011c03120b1807050c70180a0004241226045f3a070033c102963c0b5725020526030c0b0035dd361a6906221807003681121b40072722090f090024120b572007060435e51c120b5727011011180a0036931b4007270220070336930a114007272209030c0a0036934a182722180600651b360a0727022c08024701e01e0409431f14132e040b0130c901c4054018180b040918080b0021020c060b106e070236931a30182722180700,465) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<7710 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11) i else (Classical.choose u25Fresh12) (i-7710)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x828060c027b06021401890202140183060302141a6f0302141a68030301c1140b304707060201f6140189030201a72e1a6906050201f6141b6e2218060002a730ea01ff142a58081029090001f61477030301f6141a5d040301cf27147712050201f6141b3b332218070001fe0d44103505012e2a48173a0500191401890302191473030301dc2d5b1816050201dd010501d409191401892206012d7316111118060002852a48173a050000042e6227030201d562200704020962020300050a3b272704020a3b27180f05022501051f063b27270502253b27141305021c0902051c03063b040400060a1a212704030a1a2120072722180800,249) else (0,0)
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
theorem u25State13 : ∃ b : Nat → Nat, b = (fun i => if i<7754 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State12) i else (Classical.choose u25Fresh13) (i-7754)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35a4018306030134ef356227040134ee360b7806050131c77f042501fb0430060209010254273a0f0002bd01e031da6d1209030503130a170d0c0e007857042c0406024e12270a013391080201d336025907180f3a0b000291028c31bc3264100f19030d07190c003481080201cd06365b07180f0a0133a701c03d0b78050234ee360b4f29050234ee11250b6315060235a463020335a45b08200605015a31c748018c01d3022e060c4f131b0c015a32c62901f807091b12020901024d2e0e01101c0184480710260b01020d4008170f0f0135a41a410820063a070033b602a8091b12461518161d1d0b0035d72b120b581010061e1c0a0034ee210f060b0f6940080001855b080b0c0f060134f62e1a410820060234ee080913120b78070234ef351a410820060237060b303c0c0607016f2a020c060239081808260b0135a40a592006050135a40208500926060134e73d0a510820060201c9082102120d1e58063a0a000c061a111818082611290a00651b4008260238070000033e018902024b3e0202018201037b07072204017b0707061c0501360b700e060c100701064a38030300050f2e018203030f2e7a0804030f2e1b670722180700,443) else (0,0)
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
theorem u25State14 : ∃ b : Nat → Nat, b = (fun i => if i<7792 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State13) i else (Classical.choose u25Fresh14) (i-7792)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2412430f1105030624050d142f201f08390a002101070d240639600800000235a301023693018902015b2e3a030034e601802d430f0918232d090035a45b2e3a04003d01030601890139040035a4018902380400000334ee3501890301355a2f0301018301025b2802023d018302023d5a2903020f2e018303020f2e5b28040200043c01043e0104033b0b780402000407360183030201c03d0b3741063a070002a801062101140b7840090001c90736030301c80730060183050201c80730066e150607016e019706620505021b080101c807042c066e150608010c160a6c600709190e060b010254270f0135dd360183030201c929140b78050235dd082e01830402360a79063a0500,266) else (0,0)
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
theorem u25State15 : ∃ b : Nat → Nat, b = (fun i => if i<7837 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State14) i else (Classical.choose u25Fresh15) (i-7837)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x153b1719580500153b1719233506000f43581904002a18107104005210610300125271030000042b125203022b122a28040201c03d141304032407022b12262c116006000552020105272b03013005527104003005521958050000043105521c55050005521061040035521018490500240d05521061060001c82202050d754e070052100a0e0e3306012202125b28281007011b403102082508070002e32101021201832818080005523003010552111f41050001a15e090118024d07000724070b520a071749090001815f1e01020701370e090002c828031213221d11144c0a002803125b0305090e0415300b0007210102050d636008000006280552110b144107000736520a070b0c49080007092805520c050b1d380a00430f111708410600101803122a2802020d600a00092d430f020f0b0c19300a00430f11170403171e4337040302e436430f11170808390900,338) else (0,0)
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
theorem u25State16 : ∃ b : Nat → Nat, b = (fun i => if i<7876 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State15) i else (Classical.choose u25Fresh16) (i-7876)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18a0a0f2004005b2f390300181e5b0713024c070063141303016a2002014a4002010003362a600301362a38280401362a3808203906002516614c040020162a31680500039a2a600301039a2a2040390500220601ef10061614202c202d0b000385010402e421152a6039060022080199030002e42115230760211808000d2307311009064908001501a001af280e2a501019200a0002d510050b0b0d074128030d08180d002501b40807040002e421152a59070601039a2a40200401210102122a5808390800210102050d0b0b14592810080c002103122a580802370800039a2a39072039060002b3210312631708142d0900210114164d1f0839080002e4360b1f3907100940090001e903122a39600600161420200402061614402039060001fd0b0b0d6040060052710200521958030052190202520a0f203805001b40012f0b250807002b0f18710400,333) else (0,0)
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
theorem u25State17 : ∃ b : Nat → Nat, b = (fun i => if i<7919 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i else (Classical.choose u25Fresh17) (i-7919)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x25754e03001b4365030006160401a904004a141804420706001501ae020015624c03001501a90201154762050400154720470400150185020115493c290400150201ac030025150101ad04001506436504000005152515015f4e060015180d03120101ad070001d13a06105f4e06005901cb3a0a0b0160212c0900250b0a0101ad0500250b0a013e6f060006250b0a015e4f070002dd04092a34051003091403210c017d035d0a15010209380c0a001106250b0a0101ad070001c117250b0b5f4e070001d71106250b0a015e4f090001fd0b0b6d4005002e01a917250b0a5f020c410a0001d71e1e2a3418041a0602270b0001d502090a49180c1a06210a00155f020c2120060001ef0e0b0a015e024d0800028206250b0a015e4f080001d9250b0a0101ad060002882515013f6e060001d9071e150101ad0600018a01011476390300018a083103006228390300622809300400,340) else (0,0)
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
theorem u25State18 : ∃ b : Nat → Nat, b = (fun i => if i<7961 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i else (Classical.choose u25Fresh18) (i-7961)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x2bc34b402293b050001e01e010533100f070001cb35a2202029050033a201801202293b060036ee1c04051b150f070136820801870a3605060001804738061b20060031e601c13704147034070002a502152d01ba050001cb34a50201e4040035e60a760a66050035eb6a080871050001e0318e770c046a3b070001c33b011110019606001123292318050001803b142a03031124080031c3384f360338060031e101803b142a1229070031f802080198143b060001bd122c040e050101803b0c2a0e0429070035de4b3b0300443c3512240506004436a1082e122906003f030609030606124e122e0b0002710d052405060001bd122c040e03260700328d73121b07070600328f254c12290500264b0f2c040001c30100754e020074064903003601c3020036019d2603001601ad02001655580300160501a8030000030516604d040001c0250b12621c230508000516604607050001b401b01113120c0a0401a909001120050c5e3106031113120c5e10211110070a0016451b0449050001b0111003120b010e01a90900255b011a04210226080016451b042029060024126a1030021007011113121a050b40131d120f0b021b40015f0107060026166003012616342c4d05004a111b0404014a20104904001634111b480506000004000511251647194d060002e3111003121a15701f090111255b0318041c280509001125164403194d070016481846070500,527) else (0x29033f54b2613341405080043359a181010050f0a4320142c0c00029032fe67102e3209190204291b050d00358e01a51d1e1008030449090035dd40102301860500308601e01f090102053040600a00433592081801e105003680503056040035de0180120264050004b7400420050500,113)) else (0,0)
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
theorem u25State19 : ∃ b : Nat → Nat, b = (fun i => if i<8003 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i else (Classical.choose u25Fresh19) (i-8003)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x17331b0186040042081b250c1441070002e8207f04201d060002ed33171b250c1441080033171b250c14081029090003ac31a23727191b250c1b3a0a0017331b2660050017331b260759060017331b26072039070001be0a0d1d161b2d2c2d090030fa2858281206200b14091807190d00172c071b01860500018834950b030709040b192f0937410d0071019e2d01e12ee202da020e0206021a100315010912250c1b11101108190043070813315506002d33a20b08020c010e1c0c4010510d0035a86a202041050033cb5a02241e1c250c14140410190d005b31af0402da025a011b31550a0043071b311e0a2d07004a08134f0a042907002e319210701012311e0a040304020e08020811003c3001f104030806070c040b111006021a01861100028d2fc901f1090c15021f080d08124c11101108110001fa0f0207070807191014040201860d00049d2edd05270451100801c81004040c0404060111080e021a253821081a000401dc040c0404071c20018d0a0001cb01cc32ff182215390b2d090001cb34cb182215350f0d07190a0035dd40042f01860500368a463a4c040036854b2660040035e66a1670040036854b151113050102bb01b430f7018f104b150b194d0a0002bb01b42fde02890712061022291208040309180440120036854b150a07134d070036854b150a07130845080036854b150a0713082d18090034e67724044b150a07134d0a00029c225d03061801020701370e0c0033c902bc4b150a07070309082d180c0036852e1d1511050236852e1d150c05060234e6019f2e1d1511060234e6019f2e1d150a07134d0900,597) else (0,0)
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
theorem u25State20 : ∃ b : Nat → Nat, b = (fun i => if i<8077 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19) i else (Classical.choose u25Fresh20) (i-8077)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1f10708060b0c0c100b14132e18132d0f00000702f10b0c4e25212707010b0c4e2521130e06190900348b070803022311080e02071316700e0002de0b0c13090f10130e08182b250d010801d90f080c422e2f21080a000b0c1c320e081818070c0d0106190e001802b1182714047c2d080002d00e2a192216181f080402dd0b0c1c32050902dd0b0c1c0f230e081818070c0d07190f00,151) else (0,0)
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
theorem u25State21 : ∃ b : Nat → Nat, b = (fun i => if i<8123 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State20) i else (Classical.choose u25Fresh21) (i-8123)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 7234) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 48) : (Classical.choose u25State1) (7234+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 7234+i < 7234 := by omega
  simp only [if_neg hn]
  rw [show 7234+i-7234=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 7282) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 45) : (Classical.choose u25State2) (7282+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 7282+i < 7282 := by omega
  simp only [if_neg hn]
  rw [show 7282+i-7282=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 7327) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 40) : (Classical.choose u25State3) (7327+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 7327+i < 7327 := by omega
  simp only [if_neg hn]
  rw [show 7327+i-7327=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 7367) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 42) : (Classical.choose u25State4) (7367+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 7367+i < 7367 := by omega
  simp only [if_neg hn]
  rw [show 7367+i-7367=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 7409) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 48) : (Classical.choose u25State5) (7409+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 7409+i < 7409 := by omega
  simp only [if_neg hn]
  rw [show 7409+i-7409=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 7457) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 41) : (Classical.choose u25State6) (7457+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 7457+i < 7457 := by omega
  simp only [if_neg hn]
  rw [show 7457+i-7457=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 7498) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 50) : (Classical.choose u25State7) (7498+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 7498+i < 7498 := by omega
  simp only [if_neg hn]
  rw [show 7498+i-7498=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 7548) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 47) : (Classical.choose u25State8) (7548+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 7548+i < 7548 := by omega
  simp only [if_neg hn]
  rw [show 7548+i-7548=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 7595) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 36) : (Classical.choose u25State9) (7595+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 7595+i < 7595 := by omega
  simp only [if_neg hn]
  rw [show 7595+i-7595=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 7631) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 36) : (Classical.choose u25State10) (7631+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 7631+i < 7631 := by omega
  simp only [if_neg hn]
  rw [show 7631+i-7631=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 7667) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 43) : (Classical.choose u25State11) (7667+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 7667+i < 7667 := by omega
  simp only [if_neg hn]
  rw [show 7667+i-7667=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 7710) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 44) : (Classical.choose u25State12) (7710+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 7710+i < 7710 := by omega
  simp only [if_neg hn]
  rw [show 7710+i-7710=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited13 (i : Nat) (h : i < 7754) : (Classical.choose u25State13) i = (Classical.choose u25State12) i := by
  rw [Classical.choose_spec u25State13]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt13 (i : Nat) (h : i < 38) : (Classical.choose u25State13) (7754+i) = (Classical.choose u25Fresh13) i := by
  rw [Classical.choose_spec u25State13]
  have hn : ¬ 7754+i < 7754 := by omega
  simp only [if_neg hn]
  rw [show 7754+i-7754=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited14 (i : Nat) (h : i < 7792) : (Classical.choose u25State14) i = (Classical.choose u25State13) i := by
  rw [Classical.choose_spec u25State14]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt14 (i : Nat) (h : i < 45) : (Classical.choose u25State14) (7792+i) = (Classical.choose u25Fresh14) i := by
  rw [Classical.choose_spec u25State14]
  have hn : ¬ 7792+i < 7792 := by omega
  simp only [if_neg hn]
  rw [show 7792+i-7792=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited15 (i : Nat) (h : i < 7837) : (Classical.choose u25State15) i = (Classical.choose u25State14) i := by
  rw [Classical.choose_spec u25State15]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt15 (i : Nat) (h : i < 39) : (Classical.choose u25State15) (7837+i) = (Classical.choose u25Fresh15) i := by
  rw [Classical.choose_spec u25State15]
  have hn : ¬ 7837+i < 7837 := by omega
  simp only [if_neg hn]
  rw [show 7837+i-7837=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited16 (i : Nat) (h : i < 7876) : (Classical.choose u25State16) i = (Classical.choose u25State15) i := by
  rw [Classical.choose_spec u25State16]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt16 (i : Nat) (h : i < 43) : (Classical.choose u25State16) (7876+i) = (Classical.choose u25Fresh16) i := by
  rw [Classical.choose_spec u25State16]
  have hn : ¬ 7876+i < 7876 := by omega
  simp only [if_neg hn]
  rw [show 7876+i-7876=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited17 (i : Nat) (h : i < 7919) : (Classical.choose u25State17) i = (Classical.choose u25State16) i := by
  rw [Classical.choose_spec u25State17]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt17 (i : Nat) (h : i < 42) : (Classical.choose u25State17) (7919+i) = (Classical.choose u25Fresh17) i := by
  rw [Classical.choose_spec u25State17]
  have hn : ¬ 7919+i < 7919 := by omega
  simp only [if_neg hn]
  rw [show 7919+i-7919=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited18 (i : Nat) (h : i < 7961) : (Classical.choose u25State18) i = (Classical.choose u25State17) i := by
  rw [Classical.choose_spec u25State18]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt18 (i : Nat) (h : i < 42) : (Classical.choose u25State18) (7961+i) = (Classical.choose u25Fresh18) i := by
  rw [Classical.choose_spec u25State18]
  have hn : ¬ 7961+i < 7961 := by omega
  simp only [if_neg hn]
  rw [show 7961+i-7961=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited19 (i : Nat) (h : i < 8003) : (Classical.choose u25State19) i = (Classical.choose u25State18) i := by
  rw [Classical.choose_spec u25State19]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt19 (i : Nat) (h : i < 74) : (Classical.choose u25State19) (8003+i) = (Classical.choose u25Fresh19) i := by
  rw [Classical.choose_spec u25State19]
  have hn : ¬ 8003+i < 8003 := by omega
  simp only [if_neg hn]
  rw [show 8003+i-8003=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited20 (i : Nat) (h : i < 8077) : (Classical.choose u25State20) i = (Classical.choose u25State19) i := by
  rw [Classical.choose_spec u25State20]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt20 (i : Nat) (h : i < 46) : (Classical.choose u25State20) (8077+i) = (Classical.choose u25Fresh20) i := by
  rw [Classical.choose_spec u25State20]
  have hn : ¬ 8077+i < 8077 := by omega
  simp only [if_neg hn]
  rw [show 8077+i-8077=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited21 (i : Nat) (h : i < 8123) : (Classical.choose u25State21) i = (Classical.choose u25State20) i := by
  rw [Classical.choose_spec u25State21]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt21 (i : Nat) (h : i < 12) : (Classical.choose u25State21) (8123+i) = (Classical.choose u25Fresh21) i := by
  rw [Classical.choose_spec u25State21]
  have hn : ¬ 8123+i < 8123 := by omega
  simp only [if_neg hn]
  rw [show 8123+i-8123=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60GatherRef : ∃ b : Nat → Nat, b = (fun i => (0x7107881c3fe1f70f7879c3be1d70e386fc36e1af0d3867c32e18f0c385fc2ee16f0b3857c2ae14f0a384fc26e12f093847c22e10f08383fc1ee0ef073837c1ae0cf06382fc16e0af053827c12e08f04381fc0ee06f033817c0ae04f02380fc06e02f013807c02e00f0037ffbfedfeeff37f7bfadfcefe37efbf6dfaefd37e7bf2df8efc37dfbeedf6efb37d7beadf4efa37cfbe6df2ef937c7be2df0ef837bfbdedeeef737b7bdadecef637afbd6deaef537a7bd2de8ef4379fbcede6ef33797bcade4ef2378fbc6de2ef13787bc2de0ef0377fbbeddeeef3777bbaddceee376fbb6ddaeed3767bb2dd8eec375fbaedd6eeb3757baadd4eea374fba6dd2ee93747ba2dd0ee8373fb9edceee73737b9adccee6372fb96dcaee53727b92dc8ee4371fb8edc6ee33717b8adc4ee2370fb86dc2ee13707b82dc0ee036ffb7edbeedf36f7b7adbcede36efb76dbaedd36e7b72db8edc36dfb6edb6edb36d7b6adb4eda36cfb66db2ed936c7b62db0ed836bfb5edaeed736b7b5adaced636afb56daaed536a7b52da8ed4369fb4eda6ed33697b4ada4ed2368fb46da2ed13687b42da0ed0367fb3ed9eecf3677b3ad9cece366fb36d9aecd3667b32d98ecc365fb2ed96ecb3657b2ad94eca364fb26d92ec93647b22d90ec8363fb1ed8eec73637b1ad8cec6362fb16d8aec53627b12d88ec4361fb0ed86ec33617b0ad84ec2360fb06d82ec13607b02d80ec035ffafed7eebf35f7afad7cebe35efaf6d7aebd35e7af2d78ebc35dfaeed76ebb35d7aead74eba35cfae6d72eb935c7ae2d70eb835bfaded6eeb735b7adad6ceb635afad6d6aeb535a7ad2d68eb4359faced66eb33597acad64eb2358fac6d62eb13587ac2d60eb0357fabed5eeaf3577abad5ceae356fab6d5aead3567ab2d58eac355faaed56eab3557aaad54eaa354faa6d52ea93547aa2d50ea8353fa9ed4eea73537a9ad4cea6352fa96d4aea53527a92d48ea4351fa8ed46ea33517a8ad44ea2350fa86d42ea13507a82d40ea034ffa7ed3ee9f34f7a7ad3ce9e34efa76d3ae9d34e7a72d38e9c34dfa6ed36e9b34d7a6ad34e9a34cfa66d32e9934c7a62d30e9834bfa5ed2ee9734b7a5ad2ce9634afa56d2ae9534a7a52d28e94349fa4ed26e933497a4ad24e92348fa46d22e913487a42d20e90347fa3ed1ee8f3477a3ad1ce8e346fa36d1ae8d3467a32d18e8c345fa2ed16e8b3457a2ad14e8a344fa26d12e893447a22d10e88343fa1ed0ee873437a1ad0ce86342fa16d0ae853427a12d08e84341fa0ed06e833417a0ad04e82340fa06d02e813407a02fbce807401f86cffe7fb3fb9fccfde7eb3f39f8cfbe7db3eb9f4cf9e7cb3e39f0cf7e7bb3db9eccf5e7ab3d39e8cf3e79b3cb9e4cf1e78b3c39e0cefe77b3bb9dccede76b3b39d8cebe75b3ab9d4ce9e74b3a39d0ce7e73b39b9ccce5e72b3939c8ce3e71b38b9c4ce1e70b3839c0cdfe6fb37b9bccdde6eb3739b8cdbe6db36b9b4cd9e6cb3639b0cd7e6bb35b9accd5e6ab3539a8cd3e69b34b9a4cd1e68b3439a0ccfe67b33b99cccde66b333998ccbe65b32b994cc9e64b323990cc7e63b31b98ccc5e62b313988cc3e61b30b984cc1e60b303980cbfe5fb2fb97ccbde5eb2f3978cbbe5db2eb974cb9e5cb2e3970cb7e5bb2db96ccb5e5ab2d3968cb3e59b2cb964cb1e58b2c3960cafe57b2bb95ccade56b2b3958cabe55b2ab954ca9e54b2a3950ca7e53b29b94cca5e52b293948ca3e51b28b944ca1e50b283940c9fe4fb27b93cc9de4eb273938c9be4db26b934c99e4cbec9918c8be45b22b914c89e44b223910c87e43b21b90cc85e42b213908c83e41b20b904c81e40b203900c7fe3fb1fb8fcc7de3eb1f38f8c7be3db1eb8f4c79e3cb1e38f0c77e3bb1db8ecc75e3a31cf8e6c72e3931c78e2c70e3831bf8dec6ee36f1b58d9c6c635f1ad8d5c6a634f1a58d1fbd634319f8cec66e3331978cac64e32318f8c6c62e3131878c2c60e30317f8bec5ee2f31778bac5ce2e316f8b6c5ae2d3167d43c5962c71618afc5762b71558a9c54629f14d8a5c52628f1458a1c50627f13d89dc4e626f135899c4c625f12d895c49e24b123890c47e23b11b88cc45e22b113888c43e21b10b884c41e20b103880c3fe1fb0fb87cc3de1eb0f3878c3be1db0eb874c39e1cb0e3870c37e1bb0db86cc35e1ab0d3868c33e19b0cb864c31e18b0c3860c2fe17b0bb85cc2de16b0b3858c2be15b0ab854c29e14b0a3850c27e13b09b84ac24611f08d845c22610f085841c2060ff07d83dc1e60ef075839c1c60df06d835c1a60cf065831c1860bf05d82dc1660af055829c14609f04d825c12608f045821c10607f03d81dc0e606f035816c0ae053027db4c09604702180fc07603701980bc056027011807c036017009803c0160070017ffbff5ff6ff97fbbfd5fe6ff17f7bfb5fd6fe97f3bf8dfc2fdf7eebf6dfb2fd77eabf4dfa2fcf7e6bf2df92fc77e2bf0df82fbf7debeedf72fb77dabecdf62faf7d6beadf52fa77d2be8df42f9f7cebe6df32f977cabe4df22f8f7c6be2df12f877c2be0df02f7f7bebdedef2f777babdcdee2f6f7b6bdaded2f677b2bd8dec2f5f7aebd6deb2f577aabd4dea2f4f7a6bd2de92f477a2bd0de82f3d79dbce5e6ef35799bcc5e5ef2d795bca5e4ef25791bc85e3af1b78cbc5de2af13788bc3de1af0b784bc1de0af03780bbfddfaefb77cbbdddeaef3778bbbdddaeeb774bb9ddcaee3770bb7ddbaedb76cbb5ddaaed3768bb3dd9aecb764bb1dd8aec3760bafdd7aebb75cbaddd6aeb3758babdd5aeab753ba95d46ea174fba75d36e9974bba55d26e91747ba35d16e89743ba15d06e7f73eb9edcf2e7773ab9cdce2e6f736b9adcd2e67732b98dcc2e5d72db965caee55729b945c9ee4d725b925c8ee45721b905c7ee3d71db8e5c6ee35719b8c5c5ee2d715b8a5c4ee25711b885c3ee1d70db865c2ee13708b83dc1ae0b704b81dc0ae03700b7fdbfadfb6fcb7ddbeadf36f8b7bdbdadeb6f4b79dbcade36f0b77dbbaddb6ecb75dbaadd36e8b73db9adcb6e4b71db8adc36ddb6e5b6edb56d9b6c5b5edad6d4b69db4ada36d0b675b36d976cab64db22d8f6c6b62db12d876c2b60db02d7f6beb5edaf2d776bab5cdae2d6f6b6b5adad2d676b2b58dac2d5f6aeb56dab2d556a9b545a9ed4d6a2b50da7ed3d69db4e5a6ed35699b4bda5ad2b694b49da4ad23690b47da3ad1b68cb45da2ad13688b43da1ad0b684b41da0ad03680b3fd9facfb67cb3dd9eacf3678b3bd9daceb674b39d9cace3670b37d9bacdb66cb35d9aacd3668b33d99accb664b31d98acc165fb2f5977eeb65cb2dd96acb3658b2bd95acab654b29d94aca3650b27d93ac9b64cb25d92ac93648b23d91ac8b644b21d906c8163fb1f58f6c7963bb1d58e6c71637b1b58d6c69633b1958c6c6162fb1758b6c5962bb1558a6c51627b135896c49623b115886c4161fb0f5876c3961bb0d5866c31617b0ad84ec25611b08583ec1d60db06582ec13608b03d81ac0b604b01d80ac03600affd7fabfb5fcafdd7eabf35f8afbd7dabeb5f4af9d7cabe35f0af7d7b6bd95ebaf4d7a2bcf5e6af2d792bc75e2af0d782bbf5deaeed772bb75daaecd762baf5d6aead752ba75d2ae8d742b9f5ceae6d732b975caae4d722b8f5c6ae2d712b875c2ae0d702b7f5befd056f6b795bbadd56e6b715b7adb56d6b695b3ad956c6b615afad756b6b595abad556a6b515a7ad35692b475a2ad0d682b3f59eaced672b3759aaccd662b2f596acad64eb25591ac8563eb1d58dac6562eb15589ac4561eb0d585ac2560eb05581ac055feafd57dabe55eeaf5579abc55deaed575aba55ceae5571ab855beadd56dab655aead5569ab4559eacd565ab2558eac5561ab0557eabd55daae556eab5559aac555aaab554aa9d54aaa3550aa7d53aa9b54caa5d52aa93548aa3d51aa8b544aa1d50aa83540a9fd4f6a7953ba9d54e6a6f536a9ad4d2a67532a98d4c2a5f52ea96d4b2a5752aa94d4a2a4f526a92d492a47522a90d482a3f51ea8ed472a3751aa8cd462a2f516a8ad452a27512a88d442a1f50ea86d432a1750aa84d422a0f506a82d412a07502a80d4029fd4fda7e53ee9f54f9a7c53de9ed4f5a7a53ce9e54f1a7853be9dd4eda7653ae9d54e9a74539e9cd4e5a72538e9c54e1a70537e9bd4dda6e536e9b54d9a6c535e9ad4d5a6a534e9a54d1a68533e99d4cda66532e9954c9a64531e98d4c5a62530e9854c1a6052fe97d4bda5e52ee9754b9a5c52de96d4b5a5a52ce9654b1a5852be95d4ada5652ae9554a9a54529e94d4a5a52528e9454a1a50527e93d49da4e526e935499a4c525e92d495a4a524e925491a48523e91d48da46522e915489a44521e90d485a42520a903480a3fd1fa8fb47ca3dd1ea8f3478a3bd1da8ebf9dfc451d28e7472a38d1c28df46ea36feebf4946ca35d1aa8d3468a33d19a8cb464a31d18a8c3460a2fd17a8bb45ca2dd16a8b3458a2bd15a8ab454a29d14a8a3450a27d13a89b44ca25d12a893448a23d11a88b444a21d10a883440a1fd0fbf4543da1e50ee875439a1c50de86d435a1a50ce865431a1850be85d42da1650ae855429a14509a84b424a11d08a843420a0fd07a83b41ca0dd06a833418a0bd05a82b414a09d04a823410a07d03a81b40ca05d02a813408a03d01a80b404a01d00a8034009ffcffa7fb3fc9fdcfea7f33f89fbcfda7eb3f49f9cfca7e33f09f7cfba7d93eb9f54fa67d13e79f34f967c93e39f14f867c13df9ef4f767b93db9ed4f667b13d79eb4f567a93d39e94f467a13cf9e74f367993cb9e54f27eef3c89e3cf1b9ff3c59e24f0e7853c19e04efe77d3bd9de4eee7753b99dc4ede76d3b59da4ece7653b19d84ebe75d3ad9d64eae7553a99d44e9e74d3a59d24e8e7453a19d04e7e73d39d9ce4e667313979cb4e567293939c94e4672138e9c6ce327173879c34e167093839c14e0670137f9bf4df66f937b9bd4de66f13779bb4dd66e93739b94dc66e136f9b74db66d936b9b54da66d13659b24d8e6c535f9af4d766b935b9ad4d626af3569aacd526a73529a8cd4269d34c9a5cd2a6933489a3cd1a68b3449a1cd0a68334099fccfa67b33c99dccea67333899bccda66bf9a99a4ccff853319984cbe65d32d9964cae6553299944c9e64d3259924c8e6453219904c7e63d31d98e4c6e63531998c4c5e62d31598a4c4e6253119884c3e61d30d9864c2a613308983cc1a60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32f0977cbba5db2ec9754ba65d12e6972cb925c72e2970cb825bf2de96ecb725b72da96ccb625af2d696acb525a72d2968cb4259f2ce966cb325972ca964cb2258f2c6962cb125872c2960cb03ef12bf95f4af65792bb95d4ae65712b795b4ad65692b39594ac65612af9574ab65592ab9554aa65512a79534a965492a39514a8654129f94f4a7653929b94d4a6653129794b4a565292939494a4652128f9474a3651928bfc24a2a513288943ca1a50b284941ca0a50328093fc9fa4fb27c93dc9ea4f327793b49d64e927393949c64e126f93749b64d926b93549a64d126793349964c9263930497e4bd25d92e496e4b525992c495e4ad25592a494a4a3250926c93249724a924c92248f246922c91248524192048fa47b23c91dc8ea47323791b48d646923391948c646122f91748b645922b91548a6451227913489644922390e486e43521990c485e42d21590a484e425211908483e41d20d906482e415209904481e40df87902c812407202900c8023ff1fb8fd47e63f11f78fb47d63e91f38f947c63e11ef8f747b63d91eb8f547a63d11e78f347923c71e28f0c77e3bd1dd8ed47663b11d78ea474e3a51d18e747363991cb8e54726391f9b8e3c71a38b1c48e1c70a3811bf8df46f23771ba8dcc6de36d1b58d9c6ca3631b08d7c6ba35b1ac8d546a63511a78d346963491a38d1468634119f8cf467633919b8cd46663311978cac64632118f8c7463631918b8c546263111878c346163091838c1460630117f8bf45f62f917b8bd45e62f11778bb45d62e71718b845be2dd16d8b645ae2d51688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc5662b11578aac5522a71528a8c54229ff858a7453629914b8a545262911468a2c51228113e89ec4f227713a89cc4e226f13689ac4d2267132898c4c225f12e896c4b225712a894c49e24d125892448e245121890447e23d11d88e446e23511988c445e22d11588a444a22110f887443621910b885442220f106882c412207102880c4021ff0fe87ec3f21f70fa87cc3e21effab87b43d61e90f3878c3c21df0ee876c3b21d70ea874c3a21cf0e6872c3921c70e2870c3821bf0de86ec3721b70da86cc3621a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1810bf85f42f61790bb85d42e61710b785b42d61690b385942c61610af85742b61590ab85542a61510a785342961490a3851428614109f84f427613709a84cc26212f09684ac252127092846c232117084841c20a10308083fc1fa0fb07c83dc1ea0f307883bc1da0eb07483941c60e106d83641ae0d5069834419e0cd065832418e0c5061830417a0bb05c82d41660b105782b41560a9053829414209f04e826c13209704a824c12208f046822c112087042820c10207f03e81ec0f207503981c40de06d03581a40ce06503181840be05d02d81640ae053028813c09a04b024811c08a04302080fc07a03b01c80dc06a033018f69c05a02b014809c04a023010807c03a01b00c805c02a013008801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfcdfe4ff17f83fbdfd8feb7f53f99fcafe47f1bf89fc2fe07efbf79fbafdc7edbf69fb2fd87ebbf59faafd47e9bf41f9efce7e6bf31f96fca7e33f15f88fc37e13f05f80fbf7df3ef5f79f9c7dcbecdf64fb17d83ebdf5cfad7d63eadf54fa97d33e95f48fa37d0be81f3ef9e7ce3e6df34f997cc3e5df2cf957c8be3df1af8b7c53e25f10f877c33e15f08f837c13e05f00f7f7bf3df5ef8f7b7bd3de5ef0f777bb3dd5ee8f737b8bdc1edef6e7b6bdb1ed6f6a7b4bda1ecef667b2bd91ec6f627b03d7debcf5c7adbd69eb2f567aa3d4dea4f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a13d05e80f3f79f3cf5e78f3b79d3ce5e70f3779b3cd5e68f337993cc1e5ef2e796bcb1e56f2a794bca1e4ef26792bc91e46f22790bc81e3ef1e78ebc71e36f1a78cbc61e2ef1678abc51e26f12788bc41e1ef0e786bc31e16f0a784bc21e0ef06782bc11e06f02780bc01dfeefe77ebbf1df6efa77cbbe1deeef677abbd1de6ef2778bbc1ddeeee776bbb1dd6eea774bba1dceee6772bb91dc6ee2770bb81dbeede76ebb71db6eda76cbb61daeed676abb51da6ed2768bb41d9eece766bb31d96eca764f51dd90ec77633b15d88ec37613b05d80ebf75f3af5d78ebb75d3ae5d70eb775b3ad5d68eb37593ac5d60eaf7573ab5d58eab754baa1d4eea6752ba91d46ea2750fea9d3ce9d74e3a6dd34e9974c3a5dd2ce9574a3a4dd24e917483a3dd1ce8d745ba21d0ee86742ba11d06e82740ba01cfee7e73eb9f1cf6e7a73cb9ddcece7573a39cdce4e7173839bdcdce6d73639adcd4e69734399dccce65732398dcc4e61730397dcbce5d72e396dcb4e5972b3955ca8e52728b941c9ee4e726b931c96e4a724b921c8ee46722b911c86e42720b901c7ee3e71e38e9c72e3871bb8d9c6ae34719b8c9c62e30717b8b9c5ae2c715b8a9c52e28713b899c4ae247113885c40e1f70f3875c38e1b70d3865c2ee1570a384dc24e11708383dc1dd0e706b831c14e097043819c0ae04701b809c02e006ffb7f9bfadfc6fdb7e5bf0df76fb37d5be8df36f937c5be0def6f737b5bd8deb6f537a5bd0de76f33795bc8de36f13785bc0ddf6ef3775bb8dda6ecb761baedd66ea374dba4dd16e8373db9cdcd6e6372db94dc96e43719b8adc46e1b709b82dbd6de36edb74db96dc36d9b6adb46d9b6cbeecdb06d7b6b9b5adac6d5b6abedada96d4369db4cda56d2368db44da16d0367db3cd9d6ce366db34d996cbb659b2ad946c9b649b22d906c73635b18d8b6c53625b10d876c33615b08d83fc13609b02d80fbfb5fdafcd7c6bdb5e9af0d776bb7dc1aead736b935c5aded6e6b6b5b1ad6d6a6b4b5a1aced666b2b591ac6d616b0357dabcd5d6ae3569ab2d586abb559aaad546a9b549aa2d4f6a73535a98d4b6a53525a90d476a2b511a86d426a0b501a7ed3e69eb4f1a76d3a69cb4e1a6ed3669ab4d1a66d32698b4c1a5ed2e69634ada54d29694349da4cd246913485a40d1e68eb469a30d1768b3451a22d10687b439a1ad0c685b429a12d08683b419a0ad04681b409a02cfd67e33ed9f4cf967c33dd9eacf4679b3c99e2cf067733b59d8ceb67533a59d0ce767333959c8ce367133859c0cdf66f33759b8cdb66d33659b0cd766b33559a8cd366933459a0ccf6673335996cca664b32198ecc5662330d984cc166032fd97ccbd65e32ed974cb965c32dd96ccb565a32cd964cb165832bd95ccac655b2a9952ca8653b29994aca4651b289942c9f64f3275938c9b64cb26192ec96fb93255928c93649324591ec8e646b231914c89644321d90cc85642320d904c8063fb1f98fac7c63db1e98f2c7863bb1d98eac74639b1c98e2c70637b1b98dac6c635b1a98d2c68633b1998cac64631b1898c2c6062fb1798b8c5b62d31658b0c5762b31558a8c5362931458a0c4f6273135898c4b6253125890c476233115888c436213105880c3f61f30f5878c3b61d30e5870c3761b30d5868c3361930c5860c2f61730b5858c2b61530a5850c276133091847f7b6113085840c1f60f3075838c1b60d3065830c1760b3055828c136093045820c0f6073035818c0b6053025810c076033015808c036013005800bff5ff2ff57f8bfb5fd2fe57f0bf75fb2fd57e8bf35f92fc57e0bef5f72fb57d8beb5f52fa57d0be75f32f957c8be35f12f857c0bdf5ef2f757b8bdb5ed2f657b0bd75eb2f557a8bd35e92f457a0bcf5e72f35798bcb5e52f25790bc75e32f15788bc35e12f05780bbf5df2ef5778bbb5dd2ee5770bb75db2ed5768bb35d92ec5760baf5d72eb5758bab5d52ea5750ba65d2ae91746ba25d0ae8173eb9e5ceae71736b9a5ccae6172cb955ca2e4d724b915c82e3d71cb8d5c62e2d714b895c42e1d70cb855c22e0d704b815c02dfd6fcb7d5be2ded6f4b795bc2ddd6ecb755ba2dcd6e4b715b82dbd6dcb6d5b62dad6d4b695b42d9d6ccb655b22d8d6c4b615b02d7d6bcb5d5ae2d6d6b4b595ac2d5d6acb555aa2d4d6a4b515a82d3d69cb4d5a62d2d694b495a42d1d68cb455a22d0d684b415a02cfd67cb3d59e2ced674b3959c2cdd66cb3559a2ccd664b315982cbd65cb2d5962cad654b295942c9d64cb255922c8d644b215902c7d63cb1d58e2c6d634b1958c2c5d62df6a58aac51626b12588ac4161eb0e586ac31616b0a584ac2160eb06582fef9608b035812c05600aff57f2bf55f8afb57d2be55f0af757b2bd15e6af0577abb95daaec575aba95d2ae8573ab955c8ae35712b855c0adf56f2b755b8adb56d2b655b0ad756b2b555a8ad35682b3959aacc565ab25590ac75632b17f8cac35612b05580abf55f2af1576aba55caae1569f9f5592ac5560aaf5572ab5558aaa554aaa154eaa6552aa91546aa25502a7d53ca9d54e2a6d534a9954c2a5d52ca9554a2a4d524a915482a3d51ca8d5462a2d514a895442a1d50ca855422a0d502a8053fa9f94faa7c53da9e94f2a7853ba9d94eaa74539a9c94e2a70537a9b94daa6c535a9a94d2a68533a9994caa64531a9854c0a5f52f29754b8a5b52d29654b0a5752b29554a8a535292947ecaa50527a93949aa4c525a925490a475232915488a435212905480a3f51f28f5478a3b51d28e5470a3751b28d5468a32518a8c145ea2e516a8b1456a2a514a8a144ea26512a891444a2050fa87943aa1c50da869432a1850ba859428a135092845420a0f5072835418a0b5052825410a075032815408a0350128013fe9fe4fea7f13f69fa4fca7e13ee9f64faa7d13e69f24f8a7c13dff804f727b53d89eb4f527a53d09e74f327953c89e34f127853c09df4ef27713b69da4ec275d3ac9d54ea274d3a49d14e8273d39c9cd4e67d99397f6b4e52727ee29c84e327153889c24e0a70137e9ba4dca6e136e9b64daa6cd3649b04d7a6b935a9ac4d5a6a53509a74d326953489a34d1268534099f4cf2675339f6f4cda6693329984cba65932a9944c9a6493229904c7a63931a98c4c5a6293129884c3a61930a9844c1a6093029804bf25f52f897b4bd25e52f09774baa5cd2e29704b7a5b92da96c4b5a5a92d3f6e4b4259d2cc9654b2258d2c49614b0257d2ba95c4ada5692b29584aba5592aa9544a9a5492a29504a7a53929a94c4a5a5292929484a3a51928a9424a0a50127e93e49ea4f127693a49ca4e126e93649aa4d1266932498a4c125e92e496a4b125692a494a4a124e926492a491246922490a48123e91e48ea47123691a48ca46122e91648aa451226912488a44121e90e486a42d214909484241d20c90348124052008ff47f23f51f88fb47d23e51f08f747b23d51e88f347923c51e08ef47723b51d88eb47523a51d08e7472a3911c68e2470a3811be8de46ea3711b68da46ca3611ae8d646aa3511a68d2468a34119e8ce466a3311968ca464a32118e8c6462a3111868c2460a30117e8be45ea2f11768ba45ca2e116e8b645aa2d11668b2458a2c115e8ae456a2b11568aa454a2a114e8a6452a2911468a2450a28113e89e44ea27113689a44ca26112e89644a224d124891448223d11c88d446222d114889444221d10c885442220d10488144021fd0fc87d43e21ed0f487943c21dd0ec87543a21cd0e487143821bd0dc86d43621ad0d4869434219d0cc865432218d0c4861430217d0bdf7342ea1710b685a42ca1610ae85642aa1510a6852428a14109e84e426a13109684a424a12108e846422a111086842420a0fd07c83d41e20ed07483941c20dd06c83541a20cd06483141820bd05c82d41620ad054829414209d04c825412208d044821410207d03c81d40e206d03481940c205d02c81540a204d024811408203d01c80d406202d014809404201d00c805402200d0048014001ffcffc7fd3fe1fecff47f83fb9fd8fea7f43f99fc8fe27f03f79fb8fda7ec3f59fa8fd27e83f39f98fca7e43f19f88fc27e03ef9f78fba7dc3ed9f68fb27d83eb9f58faa7d43e99f48fa27d03e79f38f9a7cc3e49f20f8e7c63e29f10f867c23e09f00f7e7be3de9ef0f767ba3dc9ee0f6e7b63da9ed0f667b23d89ec0f5e7ae3d61eacf547a93d41e9cf4c7a53d27df0f467a13d01e7cf3c79d3ce1e6cf347993cc1e5cf2c7953ca1e4cf247913c81e3cf1c78d3c61e2cf147893c41e1cf0c7853c21e0cf047813c01dfcefc77d3bd9de8ef27783bb9dd8eea7743b99dc8ee076f3b71db4ed876b3b51da4ed07653b21d8cec47613b01d7cebc75d3ae1d6ceb47593ac1d5ceac7553aa1d4cea47513a81d38e9a74c3a59d28e927483a39d18e8a7443a19d08e8274039f9cf8e7a73c39d9ce8e7073739b1cd4e687333991cc4e6072f3971cb0e5672a3949c9ce4c7253921c8ce4471f38f1c74e3871b38d1c64e3071738b1c54e287133891c47f707103879c38e1a70c3859c28e127083839c18e0a7043819c08e0270037f9bf8dfa6fc37d9be8df26f837b9bd8dea6f43799bc8de26f03779bb8dda6ec3759ba8dd06e73731b94dc86e33711b84dc06df36f1b74db86db36d1b64db06d736b1b54da86d33691b44da06cf3671b34d986cb3651b24d906c73631b14d886c33611b04d7a6bc35d1ae4d706b735b1ad4d686b33591ac4d606af3571ab4d586aa3549aa0d4e6a63529a90d466a23509a80d3e69e34e9a70d3669a34c9a60d2e69634a9a50d26691fe29a3cd1c68d3461a2cd146893441a1cd0c6843419a08d0067e33e99f0cf667a33c99e0cee67633a99d0ce667233899c0cde66e33699b0cd666a33499a0cce6663329990cc66623309980cbe65e32e196ccb465932c195ccac65532a194cca4651328193cc9c64d326192cc946493239918c8a6443219908c8264031f98f8c7a63c31d98e8c7263831b98d8c6a63431998c8c6263031798b8c5a62c31598a8c526283139898c4a6243119888c4262030f9878c3a61c30d9868c3261830b9858c2a6133091847f606103079838c1a60cfcf182cc126083039818c086033011804c005ff2ff17f4bf85fb2fd17e4bee5f62fa97d0be65f12f817bcbdc5ed2f617acbd45e92f4179cbcc5e52f2178cbc25e02ef9778bb85db2ed1764bb05d72eb1754ba85d32e91744ba05cf2e71734b985cb2e51724b905c62e2170cb845c12e016fcb7c5bd2de16ecb745b92dc16dcb6c5b52da16ccb625b02d796b8b5a5ac2d596a8b525a82d39698b4a5a42d19688b425a02cf9678b3a59c2cd9668b325982cb9658b2a5942c99648b225902c79638b1a58c2c59628b125882c39618b0a5842c19608b025802bf95f8afa57c2bd95e8af25782bb95d8aea5742b995c8ae25702b795b8ad856a2b495a0ace5662b2158cac45612b0157cabc55c2ad1564ab05572ab1557ee85542a9953ca9c54d2a61528a925482a39518a8a5442a19508a8254029f14f4a7653a29c94e0a6e53629a94d0a6653029714b4a5852b29514a4a505272931494a485232911484a4051f28f1474a3851b28d1464a3051728b1454a265122889440a1e50e2869430a1650a284141ca0c505282140ca0450128013fc9fc4fd27e13ec9f44f827b93d89ea4f427993c89e24f027793b89da4ec27593a89d24e827393989ca4e427193889c24e026f93789ba4dc26d93689b24d826b93589aa4d426993489a24d0267933899a4cc26593289924c8263931898a4c426193089824c025f92f897a4bc25d92e89724b825b92d896a4b425992c89624b025792b895a4ac25592a89524a8253929894a4a4251128494049f24f127493849b24d126493049724b1254928493249124492048f247123491848b24512249104872431214908483241120490047f23f11f48f847b23d11e48f047723b11d48e847323911c48e046f23711b48d846b23511a48d046723311948c846323111848c045f22f11748b845b22d11648b045722b11548a845322911448a044f227113489844b2251124890447223111488844322010fff0243e21e90f087643a21c90e086e43621a90d086643221890c085e42e21690b085642a21490a084c425212108c844421210107c83c41d20e106c83441920c105c82c41520a104c824411208103c81c40d206102c814409204101c80c405202100c8044012000ffc7fc3fd1fe0fec7f43f81fb8fd87e63f21f88fc07de3ee1f68fb07d63ea1f48fa07ce3e61f28f907c63e21f08f807be3de1ee8f707b63da1ec8f607ae3d51ea0f4c7a43d11e80f3c79df2b1e68f307963ca1e48f2078e3c61e28f107863c21e08f0077e3be1de8ef07763ba1dc8ee076e3b51da0ecc7643b11d80eb875a3ac1d58ea87523a81d38e9874a3a41d18e887423a01cf8e7873a39c1cd8e687323981cbf82872c3951ca0e4c7243911c80e3c71c38d1c60e2c7143891c40e1c70c3851c20e0c7043811c00dfc6fc37c1bd8de86f23781bb8dd86ea3741b98dc86e23701b78db46d836b1b50da46d03671b30d946c63611af8d786ba35c1ad8d686b23581ab8d586aa3541a98d486a23501a78d3869a34c1a58d286923481a38d1868a3431a10d0468033f19f0cf467833b19d0ce467033719b0cd06663321988cc065c32d1960cac6503271930c946483231910c8464031e18e8c7063631a18c8c6062e31618a8c506263121888c4061e30e1868c2c6143091840c1c60c3041818c0860230017f8bf7f802fc17d8be85f22f817b8bd85ea2f41798bc45e02ef1768bb05d62ea1748b9c5cc2e51720b8c5c42e11700b7c5bc2dd16e0b6c5b42d916c0b5c5ac2d516a0b4c5a42d0167f24c59be201658b285922c81638b1858a2c41608b0057e2be15e8af05762ba15c8ae056e2b615a8ad05662b21588ac055e2ae1568ab05562aa1548aa054e2a61528a905462a21508a8053e29d14e0a6c53429914c0a5c52c2941498a485222901478a3851a28c1458a285122871430a145082831410a0450027f13f09f44f827b13d09e44f027713b09d44e827313909c44e026f13709b44d826b13509a44d026713309944c9fa513189884c226012f89784b825b12d09644b025712b09544a825312909444a024f127093449824b125092448e2461228910486242120890047e23e11e88ec47423911c08dc46c23511a08cc46423111808b845a22c11588a8452228113889844a224111fd9c444221110087c43c21c10d886843221810b8858428213109084442020f107083441820b1050824410207103081440820310108044001ff0ff07f43f81fb0fd07e43f01f70fb07d43e81f30f907c43e01ef0f707b43d81eb0f507a43d01e70f307943c81e30f107843c01df0ef07743b81db0ed07643b01d70eb07543a81d30e907443a01cf0e707343981cb0e507243901c70e307143881c30e107043801bf0df06f43781bb0dd06e43701b70db06d43681b30d906c43601af0d706b43581ab0d506a43501a70d306943481a30d1068434019f0cf067433819b0cd06643301970cb7df432a1940c986483221900c7863831a18c0c586283121880c3861830a1840c186083021800bf85f82fa17c0bd85e82f21780bb85d82ea1740b985c82e21700b785b82da16b0b57db02d21680b385982ca1640b185882c21600affda42bc15d0ae056c2b41590ab85582aa1540a985482a21500a7853829a14c0a585242901470a305142881430a1050428013f09f04f427813b09d04e427013709b04d4268133fc184c826213009784b825a12c09584a8252128093849824a124091848824212008f847823a11c08d846823211808b845822a1140898448222110087843821a10c0858428212108083841820a10308104042000ff07f03f41f80fb07d03e41f00f707b03d41e80f307903c41e00ef07703b41d80eb07503a41d00e707303941c80e307103841c00de06e83701b60da06c83601ae0d606a83501a60d2068834019e0ce06683301960ca064832018e0c606283101860c2060830017e0be05e82f01740b905c02dc16c0b505a02cc1640b105802bc15c0ad05602ac1540a90547df814e0a605282901460a2050828013e09e04e827013609a04c826012c09504a024c124091048023c11c08d046022c1140890440214108083041020410007f03f01f40f807b03d01e40f007703b01d40e807203881c00de06e03681b00d606a03481a00ce06603281900c606203081800be05e02e81700b605a02c81600ae05602a81500a6052028814009e04e026813009604a024812008e0460228110086042020810007e03e01e80f007603a01c80e006e03601a80d006603201880c005e02e01680b005602a01480a004e026012008c044021010007c03c01d00e006c03201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000 >>> (13*i)) &&& 8191) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60BankGather : ∃ b : Nat → Nat, b = (fun i => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State21) ((Classical.choose u60GatherRef) i % 8135)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7234, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<8135, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<6871, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u60BankGather) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<6839, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have all := h1 f hf
  apply h2 f
  intro i hi
  rw [Classical.choose_spec u60BankGather]
  exact all _ (Nat.mod_lt _ (by decide))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1
