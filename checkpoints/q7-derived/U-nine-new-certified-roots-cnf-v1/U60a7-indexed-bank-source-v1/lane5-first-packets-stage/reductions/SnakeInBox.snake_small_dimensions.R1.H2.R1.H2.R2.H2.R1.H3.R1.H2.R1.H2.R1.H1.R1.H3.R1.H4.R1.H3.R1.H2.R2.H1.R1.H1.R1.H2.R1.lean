import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5c31a2552b1f21010204280a0101fa5a2fe402dd01071f0302040d1a090828301729120001fa2c30923402a918180d3b181b550c0032cb01c0012f0d02090b0d3030132d0d002f318101c03f070508040960063a0c0001c907180302040d1a1101980a0030eb02dd1e0b02112b1f0d0c0f11400d000f240c0c08040960142c0a002d2fa1029c01802f110c0f1c0c290b00339c1e0b02112b1807190f510b00348b011e050c030a163d10144c0c00339c2902112b18070910040b153c0d0031f701b54307050715011f380a0001ce028d31e402112b18030419040407153c0f0001ce028d31e402112b1803040c0d08073b160f00339c1e0b02112b1807190f143d0c0003cb1d23201d0500348b121e03040653244c090001b32ec802a878010e10080302040d1318180705264e130001b231ea1e0b02112b1807090401b231ea1e0b02070a2b1f190f140c0102d430f401cd01070710080302070a2b28330f012d2fa1039c2f1d23060102d430a102a0010e2404062330333d0c0003af21030406091c02504c0a002c32f01e0b02050c27041f190f510d00040407030d0305030204010c2403042810601200000732ef1e1e4a08110f070101ce33f102114604080415070a0132ef1e1e2b1f08110f5109002d2fad4c0194011e0809380335431d0d0001c10107031408090d23401206480d0032ef1e1e2b1f08110f19380a0032ee011e08090d630c0602040e1e030217100034930810730254060001b22e31cb6e1b2102020b0a0a0035953c4a2851050035953c4a28173a0600011e050c01020a234012024c0c0032b702de3c4a2851060032d31540332d0e060032b7018e01d03c4a2851070035953c1b2f1d0b170d0f1e0a000e130e01020a165f024c0a0035953c02043595320a4a091f5107003595320a4a04043595320a1733091f054c090033ab17143c0403041007021a05190d0035d117141f1d07041c0c0b1e0b00,705) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<5474 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) i else (Classical.choose u25Fresh1) (i-5474)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2fe91002cb1c18061a0c4c170a0132f21c11070613030439363a0b0002d432c51b18062b1f240429280b0030fb02a0013c02050f0d301f11400c002e2fe43c02a1010304071018060211130528100b04111402309201a902019a18010704031018060211130528100b04030e271918000627041f24042928080002d32fe9038f0616040d2309100f2414190e000c1011070613030439700a002c2d2fe9376101c2020b101e2304234c1419100003940613070d041f240405301c0c00593299181016020a1204041f3907200e012c2d32c33b0322021c073f0d14190d0031be1d11010c131410043a133b0c0002d432d12d1611232803024c0a0032f806160458024f07002103040616045d070132f509774c04002b1f24042905022b1f2404032606022b1f2404030125070233ab2b1f2404290b1d0800339d3b16114b0849070002a731ae01a8272e2b1f2404340a0133d72b1f2404290b1d08000f051c070613073970090001ce31fa01db2905165c510800339c012911091b03041f091f1701110e0120061c020201aa122306070202010a0405341f29281400339c0239090d0e071f210717260c0133c611081f041f091807171214140d0002a504141018040303160464340c002b1f081c04290b1d08002a0b06091e041f190807030212120a0a100132c21d0d0b062403041f19080703020e0401fb5a2fc203801d0d0b0627041f19080705121214141300339d2e0d16113c12024c09003c2b1f2404290b1d08002c308b0c1002c8013c1a0a2f1f173a0d002c309702d91e0d1127041f28044d0c002d2ffb3c0c1002c90e02019e510a00339c1e0209339c110d0b02112b1f190f28290c00339b121e0d163d244c080030c302d9100e1e16151f190b04280d1c0e00339c1e0b02112b1f190f280c08150d00,661) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<5525 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) i else (Classical.choose u25Fresh2) (i-5525)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2a732fd100c120e16071f190f29280d0033fc04671051050002f4290527041f282928090002a633a3047751050002f424050527041f2829090102a731ae01cf2e0e1d1f51080132cc03800527232829070131c201c02908060503216409012b1f24042928060002d42fe403950513144707022fe91003800513134804080102d332f905090a035c51080031f7010631a2552b1f2404292808002ee203840c050b0f0c051f2107110a0d0302d52fe803840c0509020f0c051f210711060410032ee202f70d0c050b0f0c051f2107050c0a0f0332bd02f70d0c050902030c0c051f2107050c060402151f150003da2ed60c1003800513401f11400b0032bd03840c0509020102050c07051f210711060615130132b10c1002e818050702021b240914040711061b1f130035b518050702020b102d100f0b0332b10c02e01c080c0507020201071305281f11110232b10c02e01c080c0507020201071305281f05110302a7338e100d0702020b102d10140c063a0f00338f18057251050032b10c02e01705080c05070202081305281f050c120202a72f32c717050804080c02021b053820063a110003800509021b111b20110606340c00062b1f2404292807007332f901cd1907041b111308130d110621140511002fcc02f40b060b01130724090c0c020513160f19120003ad30ec01c718060b0113340c0e051316280f0002a914030d1804031107090858340d002fa002ff060b01021824240418050c0f0415100003ad2eea1a1c01a001c7180607040113070924301828120003ef2ec85802d024110b010218090c37050c0c0c120f0714002fa002d0240b060b010218092320110c0c28100001b124040d070403110709480c0606340f0031a2018040030419190619090031a20180120d21071c350800022ef202e80c0b060b0f0c24091807290f19100032973602ca2f02040602090f09032d1f050c18110135a41117060b0b0430091f110612280e0032a8550a10114007321f09000c111706130304391f11063a0c0003db2edd0503d20d382819080003d82ee41002ff061a0c2428090103d82ee41002ca1d18061a0c4c0a0103d82ee41002ca1d18061a0c2c20510c0032f8062b1f24042928080035971c11070613030439700a0002d332f8061604481051080002d432f8020702d432e018062b1f240429280a0030cf02a0140b050c0106061310141c10263a100002d432c41c0d111610051f21070533190e00,896) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<5571 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i else (Classical.choose u25Fresh3) (i-5571)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x30a702c7030e0f1107064a082302230d01309710602001d827064406081c2c290d00000533ab2b1f28040233ab2b1f091f0502092b1f282928060035951f0c0c062318280f510a0032fd2e2b1f091f060233a30902051d2b1f282928060014095220510500338e1d2b1f091f2928080001cf33e61403060211030421181f11400e00130a2b1f282906010008338e130a2b1f28052428090003db31dd080501020a131014043a4e0d0033a10a2b1f18100524080135d1010535b31e2b1f282928070002c50403120e0180350700359c170c080406161510280f510c0033a5063a6128050007100c05030406164d600a00000635cd010635c0010735b9010802a73392070d052b1f28290901052b1f2809202807002d2fe2029918241b051c03050c3b11210619100031ce01cd0f2e02050f0d022e1f030e400e005b32a8180f1c1202140d030547050c211f100001fa339b0f1c12070f0d03240820510d0028052b1f282906012e32d02d26051f28082109010527041f282928070033ab2d1611232851070031cc230a241322160308490a0032ff161277173a0600000832fd290527041f282928090030e20c1002c80f24050572510a0002a732fd10190524071f28290b0b01049d31ba140b140a23080c13190f1c08100f0102a732fd25040524071f28290b1d0c00,489) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<5628 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i else (Classical.choose u25Fresh4) (i-5628)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1a0500f0672190f0524090001b431bd1c1107062b4408121c0702150e0033df250807062b0440084c0a0034c82b1f24040501348c1e18062b1f28510800052b1f28040233c6010e10190553100f054c0b0034a908166d0254060018052b1f28054c070034e0596a030032b11c02c92602020501020a2d1d090808120203301914003c2b1f2206510600052b1f1810050236052b1f28050236052b1f190f054c080033c8021b11010c091e4e4e0a003596021b05192b1f280503490b0035b30519081f040a152107034e0c0035d1081f041f21010651090033c701cf021b05192b1f2808490b0005071011010205051340101423290e00359736052b1f190f054c090033eb0c01020a23081f19070d330c01018a349b2d4406080910200817190c00359835020935980c29052b190609100f054c0c0001b831fd01e02407060c2b1f190807510d0035980c2405052b190609100f054c0d0002ce3096601b111f05052b1906280512210f0a110033ac2b1f2851050002c8010e101101020a090a401012022329100033a6062b1f280501339c36062b1f190f070132f135062b1f2851070032f22d0706130739244c090032f11d18062b1f28510800309202e01c18062b1f28034e0a0033ac4a10402905000f051c010c13013f224e0a0032f21c050c0102040613033d700c0030a702ca1d1107061340244c0a0033ac010532ff2d2b030432ef3d1a111f08205108001f0504080706093228600a0032ef27161a111f081c04510a00,552) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<5674 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i else (Classical.choose u25Fresh5) (i-5674)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x8090706030305033405060618700e0031e60385080d0903080102341217100d0234eb0816030b5d0b0517490a000386070d0903080136120f18600c001409631464050003972d2ef303cb3c04440d3f050a000188018531f71603030d062009210b026e3032fc0d0903030d062009120f27510f00019e32f4080d09030b05062912270f054c0f006e33ac0a0c0316200948044d0b00019e018531ef080c0a03030d06200948510e00080c0a060503340199080002a331ef050316033609321608490c002d2e33a104067151070001db0c0a06050301cd0700318d02850310062948024f09005d2fcc01d301dd0a1d02063b36510b00060c07292127173a080001d70d0903030c41010f270a012d31d301e010030c410136510a0001d701d80d09060c07200948173a0c007f410c2c01b70a0309060c0522091236054c11003d0285030f27094804133a0a0001db090805030f05170b1b36054c0d0001f80401ab110103300404131201870c0001e30c0a03030c271a1027173a0c0002b8160303050707201a0101870b0015060c0729212717080131ed02c20b072754143a080001e80815033609212708012e338401f0150336093414510a000915060c07200948080201e71509030f0720092820173a0c0002b01e0303050707201a0101870b0006131f0a212706024104242001af081006060c260a48173a0f0030c001af1e380a480849080032f41e06131f0a381051090001a12f0b03001e010500071f010702a51b09152b1f28054c090030f6552b1f240417300a09002d32c1031c090b040672090231d91e2b1f28054c070033c602021b0908030406095a124e0d00020d100908030406096e0a01030c10090803040677090131d908162b1f28054c080001f906030519200f29080031b9201e2b1f280507010306170908030406096e0a010405170908030406774c0a003593031d1103040609221f200d33190e0003db31d91e2b1f28054c080001b96e338d18062b4007051202380c0001b933dc1f1806232720080533190c0034aa1e2b1f28054c070034d52817201e2b1906190f510b0032c301ff064a2008281019090034aa1e2b1f2805371508002e03ad2ff10189431c0901070d2f151f0c1c38100034aa1e2b1f21070537150900,829) else (0x31ef091539092708061308490b0002a532fd151306205107012d32cf1603030d0620092127510c0032cf0d09030306022b09212708490d00,56)) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<5720 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i else (Classical.choose u25Fresh6) (i-5720)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x805030f275104130801019f34bf081105030b04072009291b0405123a1100019f32ec01d311040405030b040502200944040512162414002d30fb019f21380711334010050b002e34ec081604092e34ec080c0a03100608062e34ec080c0a031001052921081f173a0f0002a501b42ff4019f0809030a030b081f0d030e181b040547140103c301882eb301c1019f08090d030b1d0a020b030e330405083f0516007702b008090d0b01020b20091239024c0f0001f8318c01e808160316200912171f09480e00302fcd7f3101f70816030b0506200912270f100130ec0802b00816030c0a080601e80816030f07200912171f510c001e191f0a212706021e0e04260a212304173a0a0002db101105382b3e0d04290a0003960d0b010225052b080f15123a0d0032c71e0e030732c71e0c0204260a390b04510b0032c71e0c0204260a390b04034e0c002fc24d392c041401bb110706030902041908050318330428160136e30804032117040701308f651801c4150c021d0805031833040d1b100132b92d010505320a162409022d30df01f8041537040310111704290d002f02ce0b1f0e55060102b01e0b0720060a4b4e09002d309301af30260a712808001e19294404080f3a080032c719050c022b09440408490b0032c719050e2b1a180c040b09033d0c0e001e0316294404080f3a09002d30df01e81e03090d29440408490c001e030a0c2948080f3a090031ef1e03350a480602018832c71e030b0b2912320408490c002602df080a0c0b01262201870a0001f00d090b010d2054080133cf090c090b37121710124e0b0032c7140a030b3412320408490b0032c7080c0a030b341217100b09033d0c0f000805040706033f29700900019e018531ef1e030b0b294808490b000185328d07122905042d33e10c1230212407022d5b0185328d1929211410030a0131e701f9030a030f07201a0136510c002d5b018531ef1e1929351308490b00060106030313292127173a080033ad15031620091222140901018531ef091503030d0620093513510d00,756) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<5788 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i else (Classical.choose u25Fresh7) (i-5788)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e809083d040502e7090807364206030f490a001002c80f0504083d03072915120910300f0002c80f05040833050503072915120910032d11000f05040e190502020b0a033030400e0032fd091b04262a090f0603580b003198484830081f110703021c0225060336221100019f02b831a43708104325080301cb01b430cb69125c0107021b134a0c0401cb31d80190125d0908135d090401d709100b04262a090f0603580c0003d72f2fad01ef0704020c0b6d050b0135a720203d090c5b070036970c730504010211040903140c00359b1d63780400080601090e01091d22390a015f01e01e01020701151012063a4e0d00359b01801d5b040001f733a32f07200921081f173a0b0001f807030618010204190e0921080f060d4e1100422d33aa0a06071107080a0e0912171f5110003801ff0a06070a03040f0a400b0101f10e0a0614045970080001f733a3120c110720020721081f0c012d339c0e0c1c1929170f100a014501f72d32f1170c1107200207291f0d013595180b020f03041e021a18150a510e006e2d339e0c09021d190e0207291f024f0f0019292127173a06002e339c01de120f4217060560050b001929212703143a070006029e0204070307031004070316170b0717701200192921141303143a0800028f5b2d2fa003af0c0a19120e0911211204084911004502a52d2fa003af0c0a03090d1217121d0312040312010c070608010501271b394e0b0035b719292701071903143a0a001d630d6b04001e19292127173a070001cc30eb01d42401af1e0e0b1c040935130302040e26141300000934911e120720092820173a0a00358a706b03007334eb1e1920094803060e0a011e192921081f173a08007334eb1e12072009121d190a0101a16e33cf140a120720091236510c0001a132d601e71e4248024f080035e6156b7004000009000a2e34ec0816192921081f173a0b0001e201e12ef401d401db160e780405380f050d0001f730f3019f3508090d020a020b0a160218180619030d41150001e230f7038d090d020a020b0a160108291b04051226141400349728019f08090d0c02151609290f0a02041725151300349728019f0816231807050d290d171b071810002e34ec081603162921081f173a0c00,825) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<5841 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i else (Classical.choose u25Fresh8) (i-5841)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x91c0326420502091c03263210065b0800091c0326480503091c0326331506030907150326480603090715032643050410470a003c01f00e0107020902030a164a700d00090f0d0326485b0700090f0d03264804104709000b1f1905030b063a0d09000829480407093b0c0800090f0d032642065b080001d7091f0521480e4d0800090f030d26480e07080108030d264815460700091804072248060102bc2104072243055b080009180429420617440800104e42060b3020070001ef1903052d43055b08002d30bb01c0420657400d08005a01e004140403033e0188090001ff0918040b1e33150b500a00091f08091542065b080001f00708091b041115330f0642190d005701f118270915485b080007111803041115420602400b0102c80708091f111532100642190c00091f0809152a180702091f0809152a090f0802091f0809150a38065b0900091f020809100f0809150a380643180b001002d709180f09152a090f065b0c0009100f111503072008100643180d0008091f0809150a38065b0a0008091f0809150a3806420a010708091f11150a3806033f190c0002b408091f0809150a3806430b0102b408091f0809150a38060241180d0002ac070809100818150a29155b0c0002b408091f080915040638060241180e00092702060907201e330f060303980816420612060109083d4206030f490800,509) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<5899 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8) i else (Classical.choose u25Fresh9) (i-5899)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x945020309083d42040209083d330f065b070009083d330f064207017701bd191017090805172b0a0701bd192711050b3706031c0f0b0338050b37060320010a0410190c0001af0811171907060704104e420603580600094542060259060026105801b04f0919020d50240b1809200f0009453210060259070001d82404190d3216233809000f0945330f06025908000f0945330f0602045509000f09111024330f065b09000e0107020707020308040f1a1818700f000945420612050109454206030f49070009454206124207070001e7180612084106002b480b074207060009083d4206124907001402cf080908080102320a3e5b0c003002bc09083d4206124909000908330a330f06121c1f0e0b00091c29485b0500091c0204090715294816450700091c2943055b06000804323c0c15460700091c29430517440700091c293211055b0700091c293211051546080035e6255b160b030403023c080b000180710b03044405070036fc04070304032d11080900091c0326485b0600,383) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<5945 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i else (Classical.choose u25Fresh10) (i-5945)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x940054804040940053e0a03232e07090009450204093f0205090f30062a1e035808002a1e03030c14080429090001b8090f290d33151214082d0b0002dc1818031d07062a1905030f21280e00093b04063b0d0358080002e8092018030a485b080009452a1e03243407004401bb09330d052a1e12490a004401bb0933050305052a1e5b0b00090f362a1e032434080002bc092414030a480f4c090004052a0811055b070002e007090f151b06480f18340b003d240201d9092414030a480f4c0c00090f362a0915032408010807090403030a0715030309030204081018102c341500040c060b3d03203001070a0003f8052a110d4211080800090f0321122a091503580a0001c0330507062a1e0457090001b809453315040e490800091f264803580600091f264803233507000810262a1e03230e27090005041f262a09155b08002d2ee302d80f2404200633700a0003af091f21052a1e5b0800091f2632160358070001b001b709300f051c0188080001f801a91818030411152a190503580d00091f10162a08165b0800053216230b2d060002e7091f26482f2c070008091f264803580700,424) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<5983 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i else (Classical.choose u25Fresh11) (i-5983)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x4c05050a28090d12021a2d0b0003b5321612021a04220709000532090d060c1c2d08000532090d060c1c2805090034cc01e011020507410808000d03102c0a3216121010290b00490533155b0500143f05051713110d2e2d0a00252402041930053315050103910420053b0d5b070035921008018e22102907000f190b250533155b080003111c011f030a173109034010522210290600000902b10f190a01250533155b0a000246020302b10f190a011d030a0332132210290e0009450202093b0a485b05000945481249050004053216025906006801f00f091b1d40700800093f06485b050009454803580500094548032f29060001b401af08093f061b2860090009400548035806000940054803330601094005480313202508000548030f1131070700094005480353060109400548031f34070109400548031f151f05090002df0809310205030a482210290c0002d8142b0903080a0314018c0a00094005480323350700,360) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<6021 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i else (Classical.choose u25Fresh12) (i-6021)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x4e0406023c540707004e3d0b3210050101e901ff0612301906002001c0100f110f050d0f01070b0001f04e3d0b3210041508003d2001dc210208090c150a0539261c190f002001c0100f110f05031901070b0001cf4e3d0b270b100415090001fb03010e301207070001cf4e0a330b270b1004150a0001cf4e033a0b2405091003160b004e3d0b171b2906003101ff4e3e0a171b240509004e0b320b171b29070001c41c062c43053210080101db140a06112b1907004e01061c323e0a171b06024e43050230111807004e480b0c1b0501252948030225293c0c322906004905485b04000180670a0e282506003f0a0a3e221010190800242505485b0500242505482338060007242505485b060001bd4e3c0c151d0227080048141e0202250600000608242503040824200505480602084405050a0d312e2d090021031d0b0a03073e271c180b004905173112031928050900,339) else (0,0)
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
theorem u25State13 : ∃ b : Nat → Nat, b = (fun i => if i<6059 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i else (Classical.choose u25Fresh13) (i-6059)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x4e48034018050001db04100d030901b407004e4803073918060002ad0f0d03070b02050b030a030d0e0602022812024c150001bc4e48034018060001ef4e0a3e04032529480308500600440a16320358060002ec044a485b05001f070a1303020807060307020f283810100177200196011e070a130302060c060702050305020226481817004e42065b04004e48322904000b37060342020c080800113d480302103e0d3b0402000502b04e4305322906004001bc241c03120f6034090001ff19062f430532290800781f0a0205031501050c060a1a03110404080c070d04300418004e4305322405060001df1d0d33090c2f2c080001bd222c482d2e06004e4305240e2906002d30df018c10241f1d02040e3c010f07190f030d050c14022001c0100f030e0f031e03050b003c0c030f120e10120709004e430532111806004e48023004014e3d0b3204014e01053a143d0b032f29070001c5391548030150070101a71c1d15484311070800,365) else (0,0)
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
theorem u25State14 : ∃ b : Nat → Nat, b = (fun i => if i<6095 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13) i else (Classical.choose u25Fresh14) (i-6095)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d328a68490400340802043c01061f1d0d3c0c12301908001733954f18087101170741080b0001f51f1d0d3c0c06031f1d0d3c060606033d4802030b1421093c0c123008013c0c060c201006010b050f21093c0c1230190a000836020501e01f05040b2a3c0c1220290b0001f50b050f21093c0c1230190b007b01f5100f2a3c0c1222270a001001e828010229093c0c1211120d190e0034830601d7031602050205014126010e0b05041f261300028b0411270c320227080003fc07201010050101f50b050f21093c0c030f0a022a120c12301906004e4802014e3e0a5b040001db140a060c3019070001e10f0508031202051b04091818244c0f004e4802024e3c0c0b5005004e480e064705004e484303014e480f3404014e4802044e0106242a14340b0335180800,298) else (0,0)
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
theorem u25State15 : ∃ b : Nat → Nat, b = (fun i => if i<6130 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State14) i else (Classical.choose u25Fresh15) (i-6130)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5642061249050056420612292006005642061229080601564206021031180700028923251249050042061208410500000403a416480302162a1e0302160a3e03020004360104200105031d153c0c1249070002113b010c322405080001c001021d15484318080020153c0c120346070001af01a0031e0306071015031f2602590e0001e02803062c43055b080020152d0f0c120346080036e105090121170607010425103a01b5213515180f0c12031805291000053c020337050c1249050001c0031d152d1b152e18090010060a18265b06002d308c01bf0a023e021c3f21280b003c0c1230190500,233) else (0,0)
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
theorem u25State16 : ∃ b : Nat → Nat, b = (fun i => if i<6163 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i else (Classical.choose u25Fresh16) (i-6163)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1c31d152a0c122e2d080033d701bb20241110415b08002d32ab0180040b0c08042009140417090107142329130002b4170c280a360d052e2d0a0002d81d152a0c1206012f02d81d152a120c5b080012040201e70a023243050d4e0b0001c401b70c150815430543180a0001c31d152a120606070101b80b1d152a120c07011536080a5b050001c401f52a050f0a06114409006301de17250d17131e0b044c0b0048010200040a371112490500029e2226121c2d06000a3711121d2c06005648124904002d30bb01df1d0606330408650a002948124904002c2a48124207060001df1d15430502201010190a002c2a4812043e060103c32d31bf5940091e0f131607050b11010710005648030f49050036ef030a04070730190800560104223448123118060001e0280b2a43055b070002800901344802040c0802220232481205025648030f31180600,330) else (0,0)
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
theorem u25State17 : ∃ b : Nat → Nat, b = (fun i => if i<6191 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State16) i else (Classical.choose u25Fresh17) (i-6191)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x92f02d5041c153501120802201536040e2d2e070002e40d1409171522262d26080b003002d508200d150d2608010d140a16153c0c0701152a0c125b050002b90a180d12050418602e0a00040517152a120c5b08003d2a120c0655060009040517152a120c080209040517152a1207050d4e0b0001ff09040517152a1207055b0b001731b002b704140604050673560b0009040517152a120c14470a0003060103040a0e150a20030e0805170f0101b70920150a201e020411440b0001a11703060103040a23030739600d0020150307201e0303112c180b0020150327120c040211440a0013051c1504042e010404040c0c152a120c0801028b2a12060605013b160a01de200105020a233b0107055b0f0002b001f7080306076107003b160a01de17090105020a230b055101ff020701072d3b0107055b0c00160a01de120503060105020a260739600f00053814121a2001bc040418152a120c04571000242a120c0655060001c01b2e4804011d152a0c12050101c017102248050104322a1204020c020604021a01d403050c212a0c060c5b10002d2f9f742801c01403030e04160644342c0f0001c31d152a0c12060101c30e0f152a120c5b0800,446) else (0,0)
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
theorem u25State18 : ∃ b : Nat → Nat, b = (fun i => if i<6224 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i else (Classical.choose u25Fresh18) (i-6224)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31d3602020a2c125b040003a333260543180600360c0603013d36125b040000043e01040a3436122e0501361203012a05013636122e2d050000043536123328050008222a1e261c19070003981d02035636125b0400563612030256360c06322906000548233804002020164804010004201536125b0500210818153c0c332808002015020520100536050d32290800171534020402041c153501125b070001807f0306072006013d481a41040001b011100818153c0c5b0900294201bd111020152c100c04570c000536060c2c2f0600041c153501122d2e0800,220) else (0,0)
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
theorem u25State19 : ∃ b : Nat → Nat, b = (fun i => if i<6263 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State18) i else (Classical.choose u25Fresh19) (i-6263)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x4c12481a190f1907001d0a19251a4106001d0a19251a180601140923251a1202040801100d0a19251a182908000934141c1002041d0c090010030a0a19251a18080110030a23251a090b0409011d0a19251a15032908001d0a19251a0c3507001d0a19251a0c1d1808000b1223251a0c0c290800054802031c02f0181706232507031c02f018170623180d08031c03881d23071e1a0c35090016485b030016480202160b3d421905001c02c81810181d43052301020b021c01d8305030400f050427090315200e0000061c160b1f1e421907002a100e5b04000c1001d801807708050427132e0b0007160b1f1e261c07011408160b1f05033d2a1e42040101db1e06201c050102e70c1408162a1e1b27090102d81f0a02250d03271e261c190c003d2a1e3b2005001c02e007090102141e2a110d1b0b1c0e0118100102052d2307110d420b0108160b1f1e1a28190800,336) else (0,0)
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
theorem u25State20 : ∃ b : Nat → Nat, b = (fun i => if i<6296 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i else (Classical.choose u25Fresh20) (i-6296)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3601035601031d481a41040002dc0718211d050301a91810082d43055b080003a81222261a41060001af30110b04061b018808001d01040c1123251a4106001d230204120b18251a19280700,76) else (0,0)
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
theorem u25State21 : ∃ b : Nat → Nat, b = (fun i => if i<6331 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State20) i else (Classical.choose u25Fresh21) (i-6331)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 5474) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 51) : (Classical.choose u25State1) (5474+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 5474+i < 5474 := by omega
  simp only [if_neg hn]
  rw [show 5474+i-5474=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 5525) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 46) : (Classical.choose u25State2) (5525+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 5525+i < 5525 := by omega
  simp only [if_neg hn]
  rw [show 5525+i-5525=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 5571) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 57) : (Classical.choose u25State3) (5571+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 5571+i < 5571 := by omega
  simp only [if_neg hn]
  rw [show 5571+i-5571=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 5628) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 46) : (Classical.choose u25State4) (5628+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 5628+i < 5628 := by omega
  simp only [if_neg hn]
  rw [show 5628+i-5628=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 5674) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 46) : (Classical.choose u25State5) (5674+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 5674+i < 5674 := by omega
  simp only [if_neg hn]
  rw [show 5674+i-5674=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 5720) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 68) : (Classical.choose u25State6) (5720+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 5720+i < 5720 := by omega
  simp only [if_neg hn]
  rw [show 5720+i-5720=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 5788) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 53) : (Classical.choose u25State7) (5788+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 5788+i < 5788 := by omega
  simp only [if_neg hn]
  rw [show 5788+i-5788=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 5841) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 58) : (Classical.choose u25State8) (5841+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 5841+i < 5841 := by omega
  simp only [if_neg hn]
  rw [show 5841+i-5841=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 5899) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 46) : (Classical.choose u25State9) (5899+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 5899+i < 5899 := by omega
  simp only [if_neg hn]
  rw [show 5899+i-5899=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 5945) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 38) : (Classical.choose u25State10) (5945+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 5945+i < 5945 := by omega
  simp only [if_neg hn]
  rw [show 5945+i-5945=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 5983) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 38) : (Classical.choose u25State11) (5983+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 5983+i < 5983 := by omega
  simp only [if_neg hn]
  rw [show 5983+i-5983=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 6021) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 38) : (Classical.choose u25State12) (6021+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 6021+i < 6021 := by omega
  simp only [if_neg hn]
  rw [show 6021+i-6021=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited13 (i : Nat) (h : i < 6059) : (Classical.choose u25State13) i = (Classical.choose u25State12) i := by
  rw [Classical.choose_spec u25State13]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt13 (i : Nat) (h : i < 36) : (Classical.choose u25State13) (6059+i) = (Classical.choose u25Fresh13) i := by
  rw [Classical.choose_spec u25State13]
  have hn : ¬ 6059+i < 6059 := by omega
  simp only [if_neg hn]
  rw [show 6059+i-6059=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited14 (i : Nat) (h : i < 6095) : (Classical.choose u25State14) i = (Classical.choose u25State13) i := by
  rw [Classical.choose_spec u25State14]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt14 (i : Nat) (h : i < 35) : (Classical.choose u25State14) (6095+i) = (Classical.choose u25Fresh14) i := by
  rw [Classical.choose_spec u25State14]
  have hn : ¬ 6095+i < 6095 := by omega
  simp only [if_neg hn]
  rw [show 6095+i-6095=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited15 (i : Nat) (h : i < 6130) : (Classical.choose u25State15) i = (Classical.choose u25State14) i := by
  rw [Classical.choose_spec u25State15]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt15 (i : Nat) (h : i < 33) : (Classical.choose u25State15) (6130+i) = (Classical.choose u25Fresh15) i := by
  rw [Classical.choose_spec u25State15]
  have hn : ¬ 6130+i < 6130 := by omega
  simp only [if_neg hn]
  rw [show 6130+i-6130=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited16 (i : Nat) (h : i < 6163) : (Classical.choose u25State16) i = (Classical.choose u25State15) i := by
  rw [Classical.choose_spec u25State16]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt16 (i : Nat) (h : i < 28) : (Classical.choose u25State16) (6163+i) = (Classical.choose u25Fresh16) i := by
  rw [Classical.choose_spec u25State16]
  have hn : ¬ 6163+i < 6163 := by omega
  simp only [if_neg hn]
  rw [show 6163+i-6163=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited17 (i : Nat) (h : i < 6191) : (Classical.choose u25State17) i = (Classical.choose u25State16) i := by
  rw [Classical.choose_spec u25State17]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt17 (i : Nat) (h : i < 33) : (Classical.choose u25State17) (6191+i) = (Classical.choose u25Fresh17) i := by
  rw [Classical.choose_spec u25State17]
  have hn : ¬ 6191+i < 6191 := by omega
  simp only [if_neg hn]
  rw [show 6191+i-6191=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited18 (i : Nat) (h : i < 6224) : (Classical.choose u25State18) i = (Classical.choose u25State17) i := by
  rw [Classical.choose_spec u25State18]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt18 (i : Nat) (h : i < 39) : (Classical.choose u25State18) (6224+i) = (Classical.choose u25Fresh18) i := by
  rw [Classical.choose_spec u25State18]
  have hn : ¬ 6224+i < 6224 := by omega
  simp only [if_neg hn]
  rw [show 6224+i-6224=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited19 (i : Nat) (h : i < 6263) : (Classical.choose u25State19) i = (Classical.choose u25State18) i := by
  rw [Classical.choose_spec u25State19]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt19 (i : Nat) (h : i < 33) : (Classical.choose u25State19) (6263+i) = (Classical.choose u25Fresh19) i := by
  rw [Classical.choose_spec u25State19]
  have hn : ¬ 6263+i < 6263 := by omega
  simp only [if_neg hn]
  rw [show 6263+i-6263=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited20 (i : Nat) (h : i < 6296) : (Classical.choose u25State20) i = (Classical.choose u25State19) i := by
  rw [Classical.choose_spec u25State20]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt20 (i : Nat) (h : i < 35) : (Classical.choose u25State20) (6296+i) = (Classical.choose u25Fresh20) i := by
  rw [Classical.choose_spec u25State20]
  have hn : ¬ 6296+i < 6296 := by omega
  simp only [if_neg hn]
  rw [show 6296+i-6296=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited21 (i : Nat) (h : i < 6331) : (Classical.choose u25State21) i = (Classical.choose u25State20) i := by
  rw [Classical.choose_spec u25State21]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt21 (i : Nat) (h : i < 11) : (Classical.choose u25State21) (6331+i) = (Classical.choose u25Fresh21) i := by
  rw [Classical.choose_spec u25State21]
  have hn : ¬ 6331+i < 6331 := by omega
  simp only [if_neg hn]
  rw [show 6331+i-6331=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60GatherRef : ∃ b : Nat → Nat, b = (fun i => (0x1561ab0557eabd55daae556eab5559aac555eaad555aaa554eaa5551aa8553ea9d54daa5d526a8f546aa2d512a85541aa054fea7d53da9e54eea75539a9c54dea6d535a9a54cea65531a9854bea5d52da9654aea55529a94549ea4d525a92548ea45521a90547ea3d51da8e546ea35519a8c545ea2d515a8a544ea25511a88543ea1d50da86542ea15509a84541ea0d505a82540ea05501a8053fe9fd4fda7e53ee9f54f9a7c53de9ed4f5a7a53ce9e54f1a7853be9dd4eda7653ae9d54e9a74539e9cd4e5a72538e9c54e1a70537e9bd4dda6e536e9b54d9a6c535e9ad4d5a6a534e9a54d1a68533e99d4cda66532e9954c9a64531e98d4c5a62530e9854c1a6052fe97d4bda5e52ee9754b9a5c52de96d4b5a5a52ce9654b1a5852be95d4ada5652ae9554a9a54529e94d4a5a52528e9454a1a50527e93d49da4e526e935499a4c525e92d495a4a524e925491a48523e91d48da46522e915489a44521e90d485a42520e905481a4051fe8fd47da3e51ee8f5479a3c51de8ed475a3a51ce8e5471a3851be8dd46da3651ae8d5469a34519e8cd465a32518e8c5461a30517e8bd45da2e516e8b5459a2c515e8ad455a2a514e8a5451a28513e89d44da26512e895449a24511e88d445a22510e885441a2050fe87d43da1e50ee875439a1c50de86d435a1a50ce865431a1850be85d42da1650ae855429a14509e84d425a12508e845421a10507e83d41da0e506e835419a0c505e82d415a0a504e825411a08503e81d40da06502e815409a04501e80d405a02500e805401a004ffe7fd3fd9fe4fee7f53f99fc4fde7ed3f59fa4fce7e53f19f84fbe7dd3ed9f64fae7d53e99f44f9e7cd3e59f24f8e7c53e19f04f7e7bd3dd9ee4f6e7b53d99ec4f5e7ad3d59ea4f4e7a53d19e84f3e79d3cd9e64f2e7953c99e44f1e78d3c59e24f0e7853c19e04efe77d3bd9de4eee7753b99dc4ede76d3b59da4ece7653b19d84ebe75d3ad9d64eae7553a99d44e9e74d3a59d24e8e7453a19d04e7e73d39d9ce4e6e7353999cc4e5e72d3959ca4e4e7253919c84e3e71d38d9c64e2e7153899c44e1e70d3859c24e0e7053819c04dfe6fd37d9be4dee6f53799bc4dde6ed3759ba4dce6e53719b84dbe6dd36d9b64dae6d53699b44d9e6cd3659b24d8e6c53619b04d7e6bd35d9ae4d6e6b53599ac4d5e6ad3559aa4d4e6a53519a84d3e69d34d9a64d2e6953499a44d1e68d3459a24d0e6853419a04cfe67d33d99e4cee67533999c4cde66d33599a4cce6653319984cbe65d32d9964cae6553299944c9e64d3259924c8e6453219904c7e63d31d98e4c6e63531998c4c5e62d31598a4c4e6253119884c3e61d30d9864c2e6153099844c1e60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32ef9774bb65d92eb9754ba65d12e79734b965c92e39714b865c12df96ecb725b72da96ccb625af2d696acb525a72d2968cb4259f2ce966cb325972ca964cb2258f2c6962cb125872c2960cb0257f2be95ecaf25772ba95ccae256f2b695acad25672b2958cac255f2ae956cab25572aa954caa254f2a6952ca925472a2950ca8253f29e94eca7253729a94cca6252f29694aca52527292948ca4251f28eb44ca3651928b9454a265112879434a165092839414a0650127f93f49f64f927b93d49e64f127793b49d64e927393949c64e126f93749b64d926b93549a64d126793349964c926393149864c125f92f49764b925b92d49664b125792b49564a925392949464a124f927493649924b92549264912479234916489243921490648123f91f48f647923b91d48e647123791b48d646923391948c646122f91748b645922b91548a64512279134896449223911488644121f90f487643921b90d486643121790b4856429213909484642120f907483641920b9054826411207903481640920390148064011ff8ff47f63f91fb8fd47e63f11f78fb47d63e91f38f947c63e11ef8f747b63d91eb8f547a63d11e78f347963c91e38f147863c11df8ef47763b91db8ed47663b11d78eb47563a91d38e947463a11cf8e747363991cb8e547263911c78e347163891c38e147063811bf8df46f63791bb8dd46e63711b78db46d63691b38d946c63611af8d746b63591ab8d546a63511a78d346963491a38d1468634119f8cf467633919b8cd46663311978cb46563291938c9464632118f8c7463631918b8c546263111878c346163091838c1460630117f8bf45f62f917b8bd45e62f17f08bbc5da2eb1748b9c5ca2e31708b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2b915b8ad45662b11578ab45562a91538a945462a114f8a7453629914b8a545262911478a345162891438a1450628113f89f44f627913b89d44e627113789b44d626913389944c626112f89744b625912b89544a62511278934496249123891448624111f88f447623911b88d446623111788b4456229113889444622110f887443621910b8854426211107883441620910388144062010ff87f43f61f90fb87d43e61f10f787b43d61e90f387943c61e10ef87743b61d90eb87543a61d10e787343961c90e387143861c10df86f43761b90db86d43661b10d786b43561a90d386943461a10cf86743361990cb86543261910c786343161890c386143061810bf85f42f61790bb85d42e61710b785b42d61690b385942c61610af85742b61590ab85542a61510a785342961490a3851428614109f84f427613909b84d426613109784b4256129093849424612108f847423611908b84542261110878434216109083841420610107f83f41f60f907b83d41e60f107783b41d60e907383941c60e106f83741b60d906b83541a60d106783341960c906383141860c105f82f41760b905b82d41660b105782b41560a905382941460a104f827413609904b82541260910478234116089043821410608103f81f40f607903b81d40e607103781b40d606903381940c606102f81740b605902b8155a32053028813c09a04b024811c08a04302080fc07a03b01c80dc06a03301880bc05a02b014809c04a023010807c03a01b00c805c02a013008803c01a00b004801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff07f7bfb9fdafec7f5bfa9fd2fe87f3bf99fcafe47f1bf89fc2fe07efbf79fbafdc7edbf69fb2fd87ebbf59faafd47e9bf49fa2fd07e7bf39f9afcc7e5bf29f92fc87e3bf19f8afc47e1bf09f82fc07dfbef9f7afbc7ddbee9f72fb87dbbed9f6afb47d9bec9f62fb07d7beb9f5afac7d5bea9f52fa87d3be99f4afa47d1be89f42fa07cfbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f22f907c7be39f1af8c7c5be29f12f887c3be19f0af847c1be09f02f807bfbdf9efaf7c7bdbde9ef2f787bbbdd9eeaf747b9bdc9ee2f707b7bdb9edaf6c7b5bda9ed2f687b3bd99ecaf647b1bd89ec2f607afbd79ebaf5c7adbd69eb2f587abbd59eaaf547a9bd49ea2f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a1bd09e82f4079fbcf9e7af3c79dbce9e72f3879bbcd9e6af34799bcc9e62f30797bcb9e5af2c795bca9e52f28793bc99e4af24791bc89e42f2078fbc79e3af1c78dbc69e32f1878bbc59e2af14bc33c49e22f10787bc39e1af0c785bc29e12f08783bc19e0af04781bc09e02f0077fbbf9dfaefc77dbbe9df2ef877bbbd9deaef4779bbc9de2ef0777bbb9ddaeec775bba9dd2ee8773bb99dcaee4771bb89dc2ee076fbb79dbaedc76dbb69db2ed876bbb59daaed4769dc8dda4ed17683b3dd9cecd7663b2dd94ec97643b1dd8cec57623b0dd84ec17603afdd7d76475ebaf1d76eba75ce2fdd70eb775b3ad5d68eb37593ac5d60eaf7573ab5d58eab7553aa5d50ea77533a95d48ea37513a85d40e9f74f3a75d38e9b74d3a65d30e9774b3a55d28e937493a45d20e8f7473a35d18e8b7453a25d10e877433a15d08e837413a05d00e7f73f39f5cf8e7bb3fb9e9cf2e7873bb9d9ceae74739b9c9ce2e70737b9b9cdae6c735b9a9cd2e68733b999ccae64731b989cc2e6072fb979cbae5c72db969cb2e5872bb959cab67d72a394dca4e51728393dc9ce4c725b929c92e48723b919c8ae44721b909c82e4071fb8f9c7ae3c71db8e9c72e3871bb8d9c6ae34719b8c9c62e30717b8b9c5ae2c715b8a9c52e28713b899c4ae24711b889c42e2070fb879c3ae1c70db869c32e1870bb859c2ae14709b849c22e10707b839c1ae0c705b829c12e08703b819c0ae04701b809c02e006ffdbf1bfcdfd6fe37edbf4df96fc37ddbecdf56fa37cdbe4df16f837bdbdcded6f637adbd4de96f4379dbccde56f2378dbc4de06efb779bbaddc6edb769bb2dd86ebb759baadd46e9b749ba2dd06e7b739b9adcc6e5b729b92dc86e3b719b8adc46e1b709b82dc06dfb6f9b7adbc6ddb6eadb4db96dc36ddb6cdb56da36cdb64db16d836bdb5cdad6d636adb54da96d45cc9b4eda66d2b691b44da16d0367db3cd9d6ce366db34d996cc365ef26d966cab651b26d926c8d6a5b215ba6c7dd9db1cd8d6c6362db14d896c4361db0cd856c2360db0574e6c0dbadb00d7f6bf35f5af8d7b6bd35e5af0d776bb35d5ae8d736b935c5ae0d6f6b735b5ad8d6b6b535a5aced666b2b592dc0d636b15b95ac2d606afb579abad5c6adb569ab2d586abb559aab64e6aa354daa4d516a8353da9cd4d6a63529a92d486a3b519a8ad446a1b509a82d4069fb4f9a7ad3c69db4e9a72d3869bb4d9a6ad34699b4c9a62d30697b4b9a5ad2c695b4a9a52d28693b499a4ad24691b489a42d2068fb479a3ad1c68db469a32d1868bb459a2ad14c1e344da24d11688343da1cd0d686342da14d09684341da0cd056825a4da06d0268033fd9fccfd67db3e99f2cf867bb3d99eacf4679b3c99e2cf0677b3b99dacec675b3a99d2ce8673b3999cace4671b3899c2ce066fb3799bacdc66db3699b2cd866bb3599aacd4669b3499a2cd0667b33999accc665b329992cc8663b31998acc4661b309982cc0c2eb2fd97ccbd65e32ed974cb965c32dd96ccb565a32cd964cb1658584995ecae656b2b1956caa654b2a194eca6652b291946ca2650b28193ec9e64eb271936c9a64c325d92ac94649b249922c90647b23991b62bbc7b231916c8a644b22190ec86642b211906c82640b2018fec7e63eb1f18f6c7a63cb1e18eec7663ab1d18e6c72638b1c18dec6e636b1b18d6c6a634b1a18cec66632b1918c6c62630b1818bec5e62eb1718b6c5a62cb1618aec5662ab1518a6c52628b14189ec4e626b131896c4abfee2a9892c48623b11988ac436213105880c3f61f5be587ac3c61db0e9872c3761ab0d312ec33c51b0c98616fe617b0b985ac2c615b0a9852c28613b099848c23c19308183cc1d60e306d834c1960c305d82cc1560a304d824c11608303d81cc0d606302d814c09604301d80cc05602300d804c016002ffd7fcbfd5fe2fed7f4bf95fc2fdd7ecbf55fa2fcd7e4bf15f82fbd7dcbed5f62fad7d4be95f42f9d7ccbe55f22f8d7c4be15f02f7d7bcbdd5ee2f6d7b4bd95ec5c06e04bd65eaaf517a6bd25e8af4179ebce5e6af31796bca5e4af2178cbc55e22f0d784bc15e02efd77cbbd5de2eed774bb95dc2edd76cbb55da2ecd764bb15d82ebd75cbad5d62ead754ba95d42e9d74cba5ab8d941748ba35d12e85740b9f5cf2e75738b9b5cd2e65730b975cb2e5572968a5c9ae4ad096a15c8ae42c3eb8f5c75bcd71ab8c5c5ae29712b885c3ae1970ab845c1d7e9704b815c02dfd6fd5795bdade96f2b785bbadd96eab745b9adcac996545b8adc16deb6e5b6adb16d6b6a5b4ada16ceb665b2ad916c6b625b0ad816beb5e5aead716b6b5a5acad616aeb565aaad516a6b525a8ad4169eb4e5a6ad316975b35a52d25690b475a32d15688b435a12d05680b3f59f2cf5678b3b59d5921672b3859bacd966ab34599acc9662b30597acb965ab2c595aca9652b28593ac9964ab24591dbeac32b22590ac8163eb1eb7dac75638b1b58d2c66dceb1858bd8c562cb1558a2c4d624b115882c3d61cb0d5862c2d614b095842c1d60cb055822c0d604b015802bfd5fcafd57e2bed5f4af957c2bdd5ecaf557a2bcd5e4af15782bbd5dcaed5762bad5d4ae95742b9d5ccae55722b8d5c4ae15702b795baadc56dab695b35b156bd9a15acad556a2b4d5a4ad15682b3d59cacdad92b31596aca564d5f1590ac75632b15588ac35612b05580abf55f2af5578abb55d2ae5570ab755b2ad5568ab35592ac5560aaf5572ab5558aab5552aa154eaa6ac1d65d54b7fa5522a8d544aa15502a7d53ca9c54d59c2ca565154caa6152ca95ab42a51526a92548d5b6b3ca8f5472a35518a8b5452a25510a875432a15508a835412a05500a7f53f29f54f8a7ac0929e54f0a7753b29d54e8a7353929c54e0a6f53729b7084a6c535a9a94d2a68533a9994c8a6353129854c0a5f52f29754b8a5b52d29654b0a5752b29554a8a5352929454a0a4f5272935498a4b5252925490a475232915488a435212905480a3f51f28f5478a3b51d28e5470a3751b28d5468a3351928c5460a2f51728b5458a2b51528a5450a275132895448a235112885440a1f50f2875438a1b50d2865430a1750b2855428a135092845420a0f5072835418a0b5052825410a075032815408a0350128054009ff4ff27f53f89fb4fd27e53f09f74fb27d53e89f34f927c53e09ef4f727b53d89eb4f527a53d09e74f327953c89e34f127853c09df4ef27753b89db4ed27653b09d74eb27553a89d34e927453a09cf4e727353989cb4e527253909c7c3e63130f78c5c61a71938a9c44e1a7093829c04dfa6fae949bd4de26ed3749b94dc26dd36c9b54da26cd3649b14d826bd35c9ad4d626ad3549a94d4269d34c9a54d2268d3449a14d0267d33c99d4ce266d3349994cc265d32c9954ca264d3249914c8263d31c98d4c6262d3149894c4261d30c9854c2260d3049814c025fd2fc97d4be25ed2f49794bc55f92ee9764baa5d12e69724b8a5c12de96e4b6a5b12d696a4b4a5a12ce9664b2258d2c49614b0257d2bc95d4ae256d2b49594ac255d2ac9554aa254d2a49514a8253d29c94d4a6252d2949494a4251d28c9454a2250d2849414a024fd27c93d49e24ed27493949c24dd26c93549a24cd26493149824bd25c92d49624ad254929494249d24c925492248d244921490247d23c91d48e246d23491948c245d22c91548a244d224911488243d21c90d486242eb6a90a484a42120e906482a411206902480a4011fe8fe47ea3f11f68fa47ba3d91ea8f4479a3c91e28f0477a3b91da8ec475a3a91d28e8473a3991ca8e4471a3891c28e0b015bbadf167b46fa3791ba8dc46da3691b28d846ba3591aa8d4469a34ab208d1468233d19c8cd466232d1948c9464231d18c8c5462230d1848c146022fd17c8bd45e22ed1748b945c22dd16c8b545a22cd1648b145822bd15c8ad45622af10a8aa454a2a114e8a6452228d1448a1450227d13c89d44e226d13489944c225d12c89544a224d124891448223d11c88d446222d114889444221d10c885442220d10488144058550fe87e43ea1f10f687a43ca1e10ee87643aa1d10e687243821bd0dc86d43621ad0d4869434574d0ce866432a1910c6862430a1810be85e42ea1710b685a42ca1610ae85642aa1510a6852428a14109e84e426a13109684a424a12108e846422a111086842420a10107e83e41ea0f10777df41d20e507083741b20d506883341920c506082f41720b505882b41520a50508274132095048823411208504081f40f207503881b40d206503081740b2055028812408a04101e80e406a03101680a404a02100e805402200d0048014001ffcffc7fd3fe1fecff47f93fc1fdcfec7f53fa1fccfe47f13f81fbcfdc7ed3f61facfd47e93f41f9cfcc7e53f21f8cfc47e13f01f7cfbc7dd3ee1f6cfb47d93ec1f5cfac7d53ea1f4cfa47d13e81f3cf9c7cd3e61f2cf947c93e41f1cf8c7c53e21f0cf847c13e01efcf7c7bd3de1eecf727b73db1ed4f687b33d91ec70de7b03d79eb8f5a7ac3d59ea8f527a83d39e98f4a7a43d19e88f427a03cf9e78f3a79c3cd9e68f327983cb9e5b1447953ca1e4cf247913c81e3cf1c78d3c61e2cf147893c41e1cf0c7853c21e0cf047813c01dfcefc77d3be1decef47793bc1ddceec7753ba1dc4ee076f3b71db4ed876b3b51da4ed07673b31d90ec47613b01d7cebc75d3ae1d6ceb47593ac1d5ceac7553aa1d4cea47513a81d3ce9c74d3a61d2ce947493a41d1ce8c7453a21d0ce847413a01cfce7a73c39d9ce8e7273839b9cd8e6a7343999cc8e627303979cb8e5a72c3959ca8e527283939c98e4a7243919c88e4272038f9c78e3a71cac69c6ce3471938c1c5ce2c71538a1c4ce247113881c3ce1c70d3861c2ce147093841c1ce0c7053821c0ce047013801bfcdfc6fd37e1becdf46f937c1bdcdec6f537a1bccde46f13781bbcddc6ed3761bacdd46e93741b9cdcc6e53721b8cdc46e13701b7cdbc6dd36e1b6cdb46d936c1b5cdac6d536a1b4cda46d13681b3cd9a6cc3659b28d926c83639b18d8a6c43619b08d826c035f9af8d7a6bc35d1ae4d706b735b1ad4d696653599ac8d626b03579ab8d5a6ac3559aa8d526a83539a98d4a6a4351e068d446a13501a7ed756b734f1a74d3869b34d1a64d3069734b1a54d286933491a44d2068f3471a34d1868b3451a24d106873431a14d086833415ad0d02680afa19fccfd61333e99f0cf667a33c99e0cee67633a99d0ce667233899c0cde66e33699b0cd666a33499a0cce666332d89f0286643319988cc266032f9974cb865b32d1964cb065732b1954ca86533291944ca064f3271934c9864b3251924c906473231914c886433211904c8063f31f18f4c7863b31d18e4c7063731b18d4c6863331918c4c6062f31718b4c5862b31518a4c506273131894c486233111884c4061f30f1874c3861bc011868c3261830b9858c2a6143099848c226103079838c1a60c3059828c137b7304181cc0c605302180cc0460130017fcbfc5fd2fe17ecbf45f92fc17dcbec5f52fa17ccbe45f12f817bcbdc5ed2f617acbd45e92f4179cbcc5e52f2178cbc45e12f0177cbbc5dd2ee176cbb45d92ec175cbac5d52ea174cba45d12e8173cb9c5cd2e6172cb945c92e4171cb8c5c52e2170cb845c12e016fcb7c5bd2de16ecb745b92dc16dcb6c5b52da16ccb645b12d816bcb5c5ad2d616acb545a92d4169cb4c5a52d2168cb445a12d0167cb3c59d2ce166cb345992cc165cb2c5952ca164cb245912c8163cb1c58d2c6162cb145892c4161cb0c5852c2160cb045812c015fcafc57d2be15ecaf45792bc15dcaec5752ba15ccae45712b815bcadc56d2b615acad45692b4159cacc5652b2158cac45612b0157cabc55d2ae156cab45592ac155caac5552aa154caa45512a8153ca9c54d2a6152ca945492a4151ca8c5452a2150ca845412a014ff13653e29e94f0a7653a29c94e0a6e53629a94d0a6653229894c0a5e52e29694b0a5652a29494a0a4c5242919488a4252028f9478a3a51c28d9468a3251828be298a2c51528a144ca24511288143ca1c50d286142ca15754284141ca0a5042819408a0250027f93f89fa4fc27d93e89f24f827b93d89ea4f427993c89e24f027713b49d84eb27513a49d04e727313949c84e327113849c04df26f13749b84db26d13649b04d726b13549a84d326913449a04cf26713349984cb26513249904c7263131498958426193089824c025f92f897a4bc25d92e89724b825b92d896a4b425992c89624b025792b895a4ac25592a89524a8253929894a4a425192889424a024f927893a49c24d926893249824b925892a4942499248922490247923891a48c2459228912488243921890a484241920890248023f91f88fa47c23d91e88f247823b91d88ea47423991c88e247023791b88da46c23591a88d246823391988cb8352325efc8c6462ae691808be45e22e91708b645a22c91608ae45622a91508a6452228914089e44ec4f113489844b22556d8892448223911888b800221910888244021f90f887a43c21d90e887243821b90d886a43421990c8862430217d75085c42d21610ac854429214109c84c425212108c844421210107c83c41d20e106c83441920c105c82c41520a104c824411208103c81c40d206102c814409204101c80c405202100c8044012000ffc7fc3fd1fe0fec7f43f91fc0fdc7ec3f51fa0fcc7e43f11f80fbc7dc3ed1f60fac7d43e91f40f9c7cc3e51f20f8c7c23e01ef8f787ba3dc1ed8f687b23d81eb8f587aa3d41e98f4afd03d11e80f3c79c3cd1e60f2c7943c91e40f1c78c3c51e20f0c7843c11e00efc77c3bd1de0eec7743b91dc0edc76c3b51da0ecc7643b11d80ebc75c3ad1d60eac7543a91d40e9c74c3a51d20e8c7443a11d00e7c73c39d1ce0e6c7343991cc0e5c72c3951ca0e4c7243911c80e3c71c38d1c60e2c7143891c40e1c70c3851c20e0c7043811c00dfc6fc37d1be0dec6f43791bc0ddc6ec3751ba0dcc6e43711b80dbc6dc36d1b60dac6d43691b40d9c6cc3651b20d8c6c43611b00d7c6bc35d1ae0d6c6b43581ab8d586aa3541a98d486a23501a78d3869a34c1a58d286923481a38d1868a3441a18d0868234019f8cfadfa33d19e0cec67433919c0cdc66c33519a0ccc6643311980cbc65c32d1960cac6543291940c9c64c3251920c8c6443211900c7c63c31d18e0c6c63431918c0c5c62c31518a0c4c6243111880c3c61c30d1860c2c6143091840c1c60c3051820c0c6043011800bfc5fc2fd17e0bec5f42f917c0bdc5ec2f517a0bcc5e42f11780bbc5dc2ed1760bac5d556b1748ba05ce2e61728b905c62e21708b805be2de16e8b705b62da16c8b605ae2d616a8b505a62d21688b42e482cf1670b345982cb1650b245902c71630b145882c31610b045802bf15f0af45782bb15d0ae45702b715b0ad45682b31590ac6d622b01578ab855a2ac1558aa85522a81538a9854a2a41518a885422a014f8a7853a29c14d8a6853229814b8a5852a2941498a485222901478a3851a28c1458a285122881438a1850a2841418a0850228013f89f84fa27c13d89e84f227813bd9c44ec27513a09cc4e427113809bc4dc26d13609ac4d4269134099c4cc265132098c4c4261130097c4bc25d12e096c4b425912c095c4ac25512a094c4a4251128093c49c24d126092c494249124091c48c245122090c48424112008fc47c23d11e08ec47423911c08dc46c23511a08caf4c23111808bc45c22d11608ac454229114089c44c225112088c444221110087843a21b10c085c42c21510a084c424211108083c41c20d106082c414209104081c40c20510208084022000ff87f83fa1fc0fd87e83f21f80fb07d43e81f30f907c43e01ef0f707b43d81eb0f507a43d01e70f307943c81e30f107843c01df0ef07743b81db0ed07643b01d70eb07543a81d30e907443a01cf0e707343981cb0e507243901c70e307143881c20e0870037e1be0de86f03761ba0dc86e036e1b60da86d03661b20d886c035e1ac0d586a83521a80d3869834a1a40d186883421a00cf867833a19c0cd06643301970cb06543281930c9064432018f0c7063431818b0c506243101870c306143081830c1060430017f0bf05f42f97c8be585ec2f41790bc05dc2ec1750ba05cc2e41710b805bc2dc16d0b605ac2d41690b4059c2cc1650b2058c2c41610b0057c2bc15d0ae056c2b41590ac055c2ac1550aa054c2a41510a8053c29c14d0a6052c2941490a4051c28c1450a2050c284141b7684fc27c13d09e04ec27413909c04dc26c13509a04cc26413109804bc25c12d09604ac254129b9d84a024e1260928490246122090848023e11e08e847023769208d046423011708b0454228113089044422010f087043421810b0850424210107083041420810308104042000ff07f03f41f80fb07d03e41f00f707b03d41e80f307903c41e00ef07703b41d80eb07503a41d00e707303941c80e307103841c00df06f03741b80db06d03641b00d706b03541a80d306903441a00cf06703341980cb06503241900c706303141880c306103041800bf05f02f41780bb05d02e41700b705b02d41680b305902c41600af05702b41580ab05502a41500a705302941480a3051028414009fb66827813a09c04d826813209804b825812a0940498248122090047823811a08c0458228112088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f8176fae05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001780b805802b01500a40500270130094048023011008404001f00f007403801b00d006403001700b0054028013009004001e00e0068030016008003801800a0040018008002000 >>> (13*i)) &&& 8191) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60BankGather : ∃ b : Nat → Nat, b = (fun i => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State21) ((Classical.choose u60GatherRef) i % 6342)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5474, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<6342, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5517, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u60BankGather) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5525, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  have all := h1 f hf
  apply h2 f
  intro i hi
  rw [Classical.choose_spec u60BankGather]
  exact all _ (Nat.mod_lt _ (by decide))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1
