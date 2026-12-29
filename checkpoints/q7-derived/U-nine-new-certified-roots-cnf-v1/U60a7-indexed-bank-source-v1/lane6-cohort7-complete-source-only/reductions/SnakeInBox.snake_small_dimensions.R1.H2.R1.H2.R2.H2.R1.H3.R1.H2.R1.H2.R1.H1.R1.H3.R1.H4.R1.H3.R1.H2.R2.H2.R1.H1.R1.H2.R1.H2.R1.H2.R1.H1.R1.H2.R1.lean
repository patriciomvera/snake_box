import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34f6180854071c030509010205030d0703081508360f031019180054070d0807030509010205030b0c0806014c0f1313061600471c0d04030510070b0716360e041014051100000a730c0907031d080a2c15260b0077140c090720080a2c0f060d190d0001cc30a602b001881807080504080304050407120e0803062840160033de031c110f051c01160208670c00018c0c0907031d080a2c15260b00340c090720080a2c150d190b0001ad030809011e11041b1103050c00183f340c090720080a2c150d190d001507031d122c2318080032b60294080c4c3003060204050407030f0e08361211040f0517001507031d09092c231809001279070104052b122c0f06260c00021507031d122c2318090033ea01c3300c03020b290c640a00338e019c01837407040d3608026901df1e020708060106031d122c3b0e0031e6018c2b281d03211b11300807031e0305100002a5121f09060507029e47011106010908018e090001af01e202060f07031d122c3b0b0001af01c40e10020609060a021b122c0d2e0f00338e25027901b41f16070102060b0403091b11220b0d0529160001af01e2021507031d12121a3b0b0001db07020f02040a020c0f12121a0d026f01b631101106010908272c0b0232f901af01f72a520d2e070001af01e40f0607031d12121a0c2f0c00705101930503090412060f090306120f0b07072d13001f0802ec07080607031d120a047901f3070503020b20080a0a04340802ec0708020407031d120b04347501ff0708020407031d0a063475018679070802040a0e0f0909121a0c2f11001f5f02931007180f122c3b0a0001e102150307000b018101e1020f0607031d122c23180c0030fa07018101b20508120f18070b07322c050c040c03051400018101e1020f0607031d122c160d180d00,665) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<6522 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) i else (Classical.choose u25Fresh1) (i-6522)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1d1f1226063b060002f5011e122c0318200800280103150a1d122c05010e050c1f090926063b09004001f05304032d0909080558019a0401fe062d1226080402b05304032d09091a0c060318200d00112b09092606041e19090000080215081f090927053b09000f0c240a020804091947400b0032b602f8373a02050c0439270503380d00150106080d0a1d080a2c3b08001f080a2c0437060002080d0a0815080a2c3b0a00581902050307020412060f1227050e02580f0203050703090412060f122c0338100072020503070612060f080a2c22190e006d0208460a2c12290800080508081f0504100f10080a05021507031d122c3b07003a0206020706271227050f2c0c0005030508070b15080a2c0e14190d000c0907031d122c3b080018190a0403020407031d122c0d2e0e000c0720080a2c140e190900150107080d07031d09092c3b0900080d07031d09092c0f2c0a001507031d122c15260800338d02d80c2d0305030405040759050f2c0f00383c080405040720122c0f060c0203d009091e0e0e070d19090003f4442d030f032105080014080d07031d122c15260a0035d510300186040134ad01b80c2d0b0d0759053b0a00140814031d09092c0f060d190c00462211050304050b031d122c0f06260f00349905041f020f030804050b120e0908012f120d1914001507031d080a2c15260900,506) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<6565 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State1) i else (Classical.choose u25Fresh2) (i-6565)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1986c050f4127050b07051c080c000e11312c0210240508000a04422705070b030d13060b0001923e3405502705122909000839020804422705121013060c0034ae01fc0442270507340800369f0a044227053b0700711f310305711f112004050e11111e022c030f24090101f10a04041e202c1210140a0102f10e11111e022c030f24050b00019475020804221e022c1210190c0035ee1f1c0403021c18092c3b0b002f9401cb6420422c030f10140a01711708111f012c030f0902380a02018c2f421f0709380a02018c2f420a15111f012c03040b0f0234970198710208070e30080602f2020c09081106071f02b0440903221f012c030f240c0102b141020c0919202c1210140b0102a00180412f0f2405070002b1410208040919202c121013060d00711708111f012c03030c24050c0001c33506011101a6060034ae01f10a0422202c3b0800040182710b251f012c03030c10140d010280711f03090280710a15111f012c03030c240c0134970198710a45012c03030c1014050d000180018512101905000840313d3b0500339a02932e0a0409080a07202c03030c240f0101cd34960c032d010a0409120763100c0305100044339a02932e0a041111202c0324140d002901f80711030d200101b7090044339a4f01b011030429010a15114c03241410004404862fe301b0140408210b1511153a1f050c08110033de01ff050c070920037a0901122c3b030001e1630429010a0409080a070e112d360510000004018f0104375802041d010403a5010502b4711e20040302b4711e0b15122c3b080002830601030e100196070002b4711e0b151226063b090002b4711e0b1512260623090108039c081206070b070e030e220506030f111812003301033c01030834020303eb093303031c20122c3b05006c040201050c040c06020417092d030f03210513003c1226063b0500,690) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<6609 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2) i else (Classical.choose u25Fresh3) (i-6609)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x36a00a462c0221060236a00a462c071c1407016f722c37040135ff210a370f050519080a462c071c14040900300601050305041008018e0a00210a25212c071c14080136af412c033405010189502c071b1504070000034d010300041811312c3b050035d608152329312c36050900241811312c3b0600081424090f03021c0188090035d21811312c3b06002f130516074c0d022c090002e60319070f0c060207020e080601202c0734120035933f1811312c06010a0274353b050002bd339a1802022309030804030204191f300f032613001b241811312c06015f043c1120102202093b0a00481b240903060204050c302206050f2c10000180403315260500030104369514020536950c08040404339a01f80714300c11312c3b0a002c132803000005000602db461f312c1229070033b52901ac4c0304050807290401130c035a0e280513001f312c1225040600711f312c122405070004029e19022c010801812e09000c101b0c313a6e1a0230140423030205502c122405150030f902a417022c030815580c340b0001a84a0210042751091a121224050d002b0c313a018802400404170c0302050a462c0e040524150032ba6801f7111b0c5170080033aa045d18018c4324031610312c07040724100134a301cf20090403117010180403050d000c101f070102a114040319080f3d08353b10000c105801f0010e05041c5c700b0033aa61180601863f0424031610312c07040724110130ea3c0c107c01dd032838401e290c0135ae711f312c122405080033b52901f80705080403290401130c035a3b100001f80705018b022c1229080069081f312c1224050800,608) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<6669 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State3) i else (Classical.choose u25Fresh4) (i-6669)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x32f250631e0f0107030d070b1d091c062e1008120035ae0180020435ae2858412c0e2d070032f93402d9191712064d0d2e0a0030be0402d84801110612550b0104290d00018038092c0e2d060032f902dd140418190710120618350d2e0e0002e4080c1c12291e092c3b0a0035af018038092c0e2d070033e806084007420f380305011e0e021227100033e80608402f04160a053a06011d01030b0239120002e040141c0c0d0708023f1b11020b2e0f0035e605350f3808012c14270a0035d70f052312080738092c3b0b0035d61c38172608012c14270a00018802d030f2470f08320b0d18011708011e20021f08130034d33f1c6d08353b0700018802d030f2470f081d1508030d12060117081f033e0814003f19031c3326092c3b090001803807022c0e2d070035d714041f1208073809090235d707111f120a0541080201e140020511030d210a460a0235f12e0a3d07022c3b08000180412c040a2d060038084908353b0600338f02c8181f1309053809270507072d0e003c412c3b040002b4018041300e2108070031d73c412c0e2d06003c4126060401085e02012d0f4103022d0f221f04022d0f0819202c3b07000b722c3605050001a70e3c21202c1724080031d724090f41050231d724090f08392c3b080033c248140b090b2d141b0908100403033e08110031bb0f0d170d090205030d2f04061b060b100131bb07080504100819020503462c3b0e0031d72d0f0830092c070231d72d0f0830091e0e07340a00019801c03f09010a723b080002d71d7d2c3605012ee202e50f2d30050501ce0f2d1719202c2313050a002d0f412c22190600147d2c3b0400152d0f412c022019080035de420f412c0e14051409000a143c27050734070036af412c37040132ff03f12c022114040700,656) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<6722 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State4) i else (Classical.choose u25Fresh5) (i-6722)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1c001040197292b030301c023080303695702041001c02b462c3b06005622080106402c0338090035ff712c3b0400720846330406720835143008093d2c22190b0034be01c1020334be01b5020434be01b1040c040333a702b2020b09107107026b35420a462c3b070001af142d010a04220187080035df2071030233ae5f01d90c7e2c3b0700625e712c2318060035df2023030333a70702b1073c050335df0818234e2c060134bf01c023440a1e0e3b080032f250019003150711011609011e30190e0035e60c0d234e2c0734080033a702bf0c0d231f2f070333a70702b83c113d2c1526090035ef030d21502c07340800412c020101ff080c0d20037a070131010301f0010301e10f412c3b050001e10f412c0734060035fe22020d040301c03041030201c030122f2c3b0600018041320c101405070034be01c0230d122f06025130412c3b0500410103370a2c0e2d0500594405202c22190700019f10202c04370600019701c22c22140506000f370a2c0e2d060032f93401fb77290204170a2c3b0b00018833c24f2040326205080032fe019801c73809010a723b09000180412c0e2d0500,425) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<6777 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State5) i else (Classical.choose u25Fresh6) (i-6777)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x368129020436810c1d7112111807004401f001802f112d0e0429090035dd242971040135dd2429036e3b060035dd241d0c712318070035dd24020435dd180c29630e3b070035dd01be1328040035dd010832fd02e0180c294c170e080203a708090709032903492512290c0035dd2429540f0e060135fd2d71030135fd010435f6072d333e3b060003b010310b0d040305080035fd2d135e3b050035fd2d13030335fd2d03105e0502368e1c031020211d1229090035dd202d135e05010002000336a9010308010336a00104368f11020435d64a0a03030108462c3b05004535a270190f0f4108080035d6381c172f05024a0108462c3b0600018831b10291481b0c1118030d070b07203e2108110043010846040201c80102710102244d02022c0103230945030201c0712c3b0400,303) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<6826 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State6) i else (Classical.choose u25Fresh7) (i-6826)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x369e7d1328040035de370c7a0e1518070034e678087f05040761080035e53005281b3e0e070236960b3c3e030b1507010505060c1d03080d071217580c01359601800b3c3e030b0702369d7e0203369d05790e1518060034d64001800c3c0835030b2d0a0002d90c432a03010e05240900369d053b3e0e150601369d053b3e0e0510070137811a0e1504013781010536e61b020536e6010736dd0908131a0e041118090002bf050506343d700700369d490813040535fd691b1a040436a12025082409060435fd2124241b050535fd21242419021a0e0411180b0033aa02ac1434010f2f09082d1205240d004001bc0704191c03081960072d0c0033aa0b02a820214819021a0e0411180d0035fd702e12040132fe6803800810011c040a04290b0033a902f5242418031a070435e53c0c65040533a902d43311074a090e04110a0102018901c020031507126f180a00338e03945f1a2f04080700090106092308040907121758180d0036aa71020136aa3b363b040003b010310b0d07050700368129713b04003681290203368105247112050101c730080c04340429080033b30202cc050f154c253b09004101f9060504080f2140600a00368129630e12290600,450) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<6867 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i else (Classical.choose u25Fresh8) (i-6867)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x81803050309040304125b140c0135fd019e020235fd4c52030235ee01ad020235ee3479030235ee345326230501358e123d115a530320180900358e4f2068360338070033c502dd790221050135a2730d7923050135a2344c79032018070002ec300c43090304261205240b00369d7e020236e635020236e6010436a244270e040235d618276008100806080235f571270e2318060001cc31a6080294560107020709200b0d0712170b0d0f311305160035a25329483523060130b60802ea010907092018194e041d180e0001803b142a1205240700369d700e030235fd69020335fd21020435fd10114835050234e9018d67241a050235e528740812050235aa53111048050335fd09085835050235fd6d1f040e050235fd09085803322318080033cd01d55b254039230c0c090036860858032111230701379b0e15030104040c0803150810070508053b340e0135dd01be020335dd018836030336a17a020336a13c3e0e15180600,362) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<6912 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8) i else (Classical.choose u25Fresh9) (i-6912)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35fe180a0d111f3e3b080033c257030204101216030b02080a060f0908630513000302041b1d030d120618700b0035fe18176e1328060035fe2f08663b050035fe2f08661229060035fe67020235fe382f03023695181a1e040235fe30082f040236a540020235fe2810121d363b070035fe28020635fe181010121d361229090033b401da70180b050738363b0a0035ee1008301206430a0f2c0a0035ae0109358e2050171110121d3612290b00358d097f110709121d361205240c003686030c02030c0c0412064d0f2c0d00358e2050170408358e20500c0b1110121d2d0a03358e20500c0b11180a011c210c0912290f00358e205c0b11071b011c1a070c09120524100033ad02d12810121d3612290900358d7d233805311205180c0a0034950280110709121d361205240b0033b401da7c233809111c0801338e02f03037040235fe2810070b1d36070135ae580f110808070b262d0a0133c502b9300f0b1d36070136a20c402d040135fe280709070b1d363b090035fe280709070b1d3612290a0032e101c20f081808030706070b0722410b1405110035fe24040709070b1d3612290b0031f902c10a160a06070b071f03150725100c03051200358e5f4038363b0600379b23180300,461) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<6952 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i else (Classical.choose u25Fresh10) (i-6952)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x379b010235ee01ad020236e536020236ad6e0338040035ed406e3b040036ad010435dd5068030335ee3f3038060338070035ee3f280838060601358e5f406e3b05000190270c080403060c0c0f1110180804341000379b010236e13a020236ae6d06350400379b13280300379b020435040036a2793b030036a2790338040035a1019c5e0635050003a9030d0f25100c0305090036960185020136960b7a3b040036960b7a030236960b45351229060002d031a2180f09011e140804221718201807191100358e019f131d09270e070236960b3d08351229070035fe019d020135fe2479030135fe170c7a040135fe5f3e030135fe2f6e3b040035fe2f6e122905002e5a33c2480f07020106092b0d0810010e090b3c1019150033bd02d81830092f06070235fe2f313d1229060035fe2f3118253b060035fe2f105e040235fe2f30390512060134d6083001cf09270905060c290b0035fe18176e040135fe1817313d050135fe1817111f3e3b0700,367) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<6992 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10) i else (Classical.choose u25Fresh11) (i-6992)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x273f10360e2d0600274f3603380500270c4303020976363b040001a6060204040108039c01850635050009260203090e1850360501170f0d071f1614290801090f1709473606010f080f090407160953090109264808363b0600043c28092409330808000926410f0c2a3b07002601861328040019170f0d071f16142912290b0011010609080926410f36070109080926500d293b080003f8210e0836063507000932443604011a274f0d29050109320c38363b060009320c38040309320c102836122908000932440c2a3b06000f221b08041b02044d0f0310190d001009324436050103a00811321d270d29080103a019260c0c111f0808021009321c28363b07000809321c28360f2c0800210e030c100b1d09031c0e33080d000809270b1c2836070111274f0d2905010709093244363b070007121a185104252318090035de09093208041012018709001227018522190500070909260c440602070909260c2d17070203a007380c0d200116363b0a00021636041e1906000183029d07030f260a0244363b0b00018201aa07380a0208215122190b001801020510030f02054c23180c000183029d07030f260a0244360220190d00379b010135e501b63b0300,451) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<7035 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State11) i else (Classical.choose u25Fresh12) (i-7035)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x4f3603380400349150101301860500360333050400018601023a4c1328040036030f24050500432901fa0d0b01240507060b05061101470522130614003836030f2405060009030804051d0e080904031d04050f031001359b13240903050304051c0116092706030f291200327d142d0b04224c0312260b00359b13240903050304051c011609081f06030f29130008039c018503022ed60803a3040c3836033809001536030f2405011636030f051f05070002f50318080c080403180716360f14180f00160d290305160d0326030f051f08013718031f16092d0705000c2018220e0809032a030f100b0201db052504030804070212062325050f13141101721636030f051f050800020180293b040001af410b04030612071609032a03140c0f02120612071609031c0e23130b01391636030f051f05080001af142d0b04031e0188080008062c18180116280e2313050c00126e3d3b0400092007091304031f4c030f05240d0016082e030f05033a16082e12051f05080002e3141507081420064c23180b0002fe2eea1e029c040b02fe2f884301d9030d0807291963180403050f0076363b030076361625040002c23f12080620180c09030807290d0076360239040076360203760d2902152406002f47360e2d0500274f363b04002f7d13280400,485) else (0,0)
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
theorem u25State13 : ∃ b : Nat → Nat, b = (fun i => if i<7084 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State12) i else (Classical.choose u25Fresh13) (i-7084)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e32b54001f00711073f673b0a0003a83c14290338060003b72d1423060501039b5d24050401039b4815030201b4028440290401039b481523063b060002dc0f09010611301f08192503380d00039b4815290402039b481524051a210700404529030103a30102039c077e030171010100023c01021e1e0202043c020203eb363b030024120e2d04001524123b04007d0102324b13280400030d12021b36121118090001080c04066b2e0700101202051636121118090000030280010338500202000502e3380c44040202e3380c0d3736060138503006040138500c2a040138500204380c440c25053b07000838500c2a2318070001c8380c440c25053b080038500c25052219070002d038500c2a3b06000402df38330620032a0234050b000004373b15363b0500360338030031fa1405053b032a0331070a00,315) else (0,0)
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
theorem u25State14 : ∃ b : Nat → Nat, b = (fun i => if i<7130 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State13) i else (Classical.choose u25Fresh14) (i-7130)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2f02d85c1910070e3b080002eb793d0338050003a879020102eb28147a040101b301c11807143d3d070102eb28143c3e0501039b01860201039b780e030102f11b0f0186040101a701f4780e040102f4271b6b040132b702fb20780e3b060032b702dd1e2001861427070002ec010302df0d2f01863b050002df0d2f01862219060002df0d20030402df0d18080f018623180800039b780e0a31050002db40020202db1030030201b301ab020b09180f01860801039b493d03010838018603011b026c030202dc3f020302dc1926493d3b060032b602dc0c0c012628052c1410090c0202dc0c0309010f030f0528055923180e0002dc3f0c3d3d050102dc3f0c3d370606010802dc18270c0f6b3b0800039b493d0239050002dc18270c750515260800053b313d3b050002db40493d0239060002db40493d02211807003002c82607021c213d3b0900039b0c6c0e0204350700039b0d3c3d023906002020430204780600019b01e0200a037915260800039b5d0202039b0c51293b0500,381) else (0,0)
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
theorem u25State15 : ∃ b : Nat → Nat, b = (fun i => if i<7175 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State14) i else (Classical.choose u25Fresh15) (i-7175)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x200d790303203a0204200c2e4c1224060120780e12101405070001c03f0c1533240e1205240a0018083a0304180828124c12240508000b0c0c0828124c12050c0a01140407090f30050d4c23180b0001c10e0602091827673b09002803140c080d07124728180b0018083a321a050318083a3b110503140c3a22101a122405090001b53b02000c0804191014053b4c09001001a50201377e0201583726030110280203100105080808201f5e060101af01020f01a002020f287806040101a70102018f180e030101a701030f019802030f395f0905050177300e3b040001c04b1538280512051c080a0077300806040104a1010102eb01b63b030002eb01b606350400,259) else (0,0)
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
theorem u25State16 : ∃ b : Nat → Nat, b = (fun i => if i<7219 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State15) i else (Classical.choose u25Fresh16) (i-7219)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e232922190500330d0f352922140508000c224c030201943202021410114c221906000c1002c81c281c193b0c09020c03970524110f1424053b0a000c1002f701962c0f06001410114c031f1907007e010105790201205e0201077e3b03007e1328030001a63b020000031801a612290400297d3b0300000418297d02390500182978053b0500297d02043505002d793b03000c432a030f290600052e4b3b040001a6360503006d1328030040390314240500693d360504000c0b4d1c2c111328080000041f01a602031f2c7a0303000802b90f0829532a060302b90f0829531c0e1224050a001702b9500f3103190308061205240d00070d080329242c1c0b0612050c180e000c101802b0140814087c113b0b000706080329240d3b1123180b001f010608172c512905031f28047a04032001861224050500,314) else (0,0)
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
theorem u25State17 : ∃ b : Nat → Nat, b = (fun i => if i<7255 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State16) i else (Classical.choose u25Fresh17) (i-7255)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x6e3b020002da110f0e1b0701870700340c0401a50400190f050c0f0601a30700182705070c03020460400a0012121907080403120c54340b0035e7225d0a18020449080036d701010261020101b001015d0101359b01bd020101aa3b02000c28070300290101329d0261030133ae0101503b02000f2c0200114c02010e3e3b03001812360504000a5d0201121701953b0400320902000a31020013280200763b02007a043703002e4c3b03005f2604370400022e0202181f0f4c0401019d29020102b8342e030201b71020030201b11c15020f1f4c070101b11c10030801b429070f100a054309090101b11c15020f07184c3b090001b103200907270733190521150c0002c80418053f012320093b0a00019c151c172e4c271408000c22020217200e0302010c150d04020c0c164c04012e0103270702030d21222a3b05002e4c22190400,325) else (0,0)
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
theorem u25State18 : ∃ b : Nat → Nat, b = (fun i => if i<7299 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State17) i else (Classical.choose u25Fresh18) (i-7299)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x309a028041010a0a0a6508012faf0c10038809140a190810081f0d340e002fdb0c1002f72e231808332d0a00329a291004050a060876400106181110080102080a0a19201f0508120132960421081404010a0a0a392c340d00329a2120010a0a0a31081f0409072d0e0001b432d309142308181f15090101b432d309142308181f090c2c0b0001b42faf0c02df113001140a39071804110e0201b42faf03832108010e060a190837090c130f0101b42faf02eb110725040102120a4040190e0001882ff703880801142308181f090c2c0d0034a2310f060a2178070001882ff702cf390801140b18201f090c2c0e0031d3473907021423201f410a0001882fe301b301e909050730eb01b301e90801142307191f09380c00329101f6080114230738091f190b0030eb0301b001e90801142307191f09200d0130e201af01f6080114230711081f041411180f0001b430ea01e90914231f20152c0a0001f832d307020e06233f0202140908180e0001b430ea01b0390914231f20152c0b00329e01b03b02040114053d08590b0001b430ea01b0390914041f1f20150b0101b430ea01e90914233f080d2c0a0001f830ea01b0391d0406193f090c0c200d0032e20286620202060b2c080031de0a02aa210b2a43600800329f01af410807060a217809000710060a400d0c1710190a0031a2750b600119050c0d090030be029c0180071006232718090f09011f0e0001e901804d230f21170c04290a0032da018b0c06233f180a1f0900103803080a2240340d090002dd102318080a061c08071014030c18080a22112f180a0c0311063622112f221206070a0002dd102311040102080a061c103018051c0811003d25021c6005002f8902b52807090f11031104010208050503032c111f18051c08180002dd07090f050c18010212032f080937291000349b4d224004010f051f110401020709030c051f11040306020a06110b350b4110000180700f05051727070132cf4d370b38290600020a086c021c0600440401a80300348c29411e0819400700036a25342d05003b0100063502002e0101673b02000c2f02003e3b02002219020012010132ff3b020001ae010201ad36050300,803) else (0x30c701f906291008011423201f140d200e002faf1c038809140a1908181f0d340c00,34)) else (0,0)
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
theorem u25State19 : ∃ b : Nat → Nat, b = (fun i => if i<7350 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i else (Classical.choose u25Fresh19) (i-7350)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d907552a10291729080001cd31b202d8010e090718190d0330102008081018120101cd348a010e09180f110d2a090f31280e0101cd348b0e0927140a141f0f312404080e0030ee02d90e09271e33630d090033825718062a1861070001cd31b202d8010e09081020030a03300f240d2808120009550204381d2a104005012e33ca3f040c31100d2a1527140c0108381d0304083817062a104029080031dd6701ae18030510180709170622084138100031d601b0142c030507091f2006332f18052410000107381d2a1040290800329901b1281801071018070917062a41380f0001cd31b202d8010707091f09100d2a09380828081100329901d9180107101807091d220841380e0002d031a237081001911820080001cd31b26801f0010e0918204040030d18080f0035de010435950204553a40290700030c09180f090b0d3030400b0035b30c6c0402010804070905140c0001d01808010f05030403640a0201b001d018080114030403580c1c190d002fe7038018080114030403580a0432ff0801140703193f0903150b0132d308010e060a1918081f21200c0032d308010e060a1918081f2108180d00019f01d12001140304031101880a00582f9f0388080114070319201f090b0d0e012ff703881d230711081f0c15200b0032c31008011423201f20090132c31008011423201f0d13210b00583283010a05050a1907110807180d070f020410081400028c31eb18011403072010090741180d0032ff0801142307191f0c082d0b0033810601142307110807180c080c09180f00309302ee0601140a1907113003350c0030ff1b02ad301801140307110f1907590e0033df1818010e0603072009100741180e0032d62b0601142a1907180c080c210d0032d309142308181f41080032c006112808011423201f053c0c0032c13e0801142308181f0c082d0c0032f701f3041107090818153310600c00309301c030157b28060032c13e080114230818080532c13e080114230810081f0c080d200e00010411070908120615034032060a1e0f0032d6290801140a1908181f0c082d0d0030e5018040270c080c21080032c006291008011423201f050f0d200e0032d309142308181f0d34090032c639020b32c61029080102120b18201f0d070d01019f2d32ab018f1051183b080130c701ff101910080102120b18201f0d072d1000,866) else (0,0)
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
theorem u25State20 : ∃ b : Nat → Nat, b = (fun i => if i<7416 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19) i else (Classical.choose u25Fresh20) (i-7416)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x6701f9371e3a310f29080031ec01af0e301e752e07006701f9371e3a400425080002db05371e3a05025501044f06020407552a1040050107552a102917290700,64) else (0,0)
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
theorem u25State21 : ∃ b : Nat → Nat, b = (fun i => if i<7475 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State20) i else (Classical.choose u25Fresh21) (i-7475)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 6522) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 43) : (Classical.choose u25State1) (6522+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 6522+i < 6522 := by omega
  simp only [if_neg hn]
  rw [show 6522+i-6522=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 6565) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 44) : (Classical.choose u25State2) (6565+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 6565+i < 6565 := by omega
  simp only [if_neg hn]
  rw [show 6565+i-6565=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 6609) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 60) : (Classical.choose u25State3) (6609+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 6609+i < 6609 := by omega
  simp only [if_neg hn]
  rw [show 6609+i-6609=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 6669) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 53) : (Classical.choose u25State4) (6669+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 6669+i < 6669 := by omega
  simp only [if_neg hn]
  rw [show 6669+i-6669=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 6722) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 55) : (Classical.choose u25State5) (6722+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 6722+i < 6722 := by omega
  simp only [if_neg hn]
  rw [show 6722+i-6722=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 6777) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 49) : (Classical.choose u25State6) (6777+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 6777+i < 6777 := by omega
  simp only [if_neg hn]
  rw [show 6777+i-6777=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 6826) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 41) : (Classical.choose u25State7) (6826+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 6826+i < 6826 := by omega
  simp only [if_neg hn]
  rw [show 6826+i-6826=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 6867) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 45) : (Classical.choose u25State8) (6867+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 6867+i < 6867 := by omega
  simp only [if_neg hn]
  rw [show 6867+i-6867=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 6912) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 40) : (Classical.choose u25State9) (6912+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 6912+i < 6912 := by omega
  simp only [if_neg hn]
  rw [show 6912+i-6912=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 6952) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 40) : (Classical.choose u25State10) (6952+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 6952+i < 6952 := by omega
  simp only [if_neg hn]
  rw [show 6952+i-6952=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 6992) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 43) : (Classical.choose u25State11) (6992+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 6992+i < 6992 := by omega
  simp only [if_neg hn]
  rw [show 6992+i-6992=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 7035) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 49) : (Classical.choose u25State12) (7035+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 7035+i < 7035 := by omega
  simp only [if_neg hn]
  rw [show 7035+i-7035=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited13 (i : Nat) (h : i < 7084) : (Classical.choose u25State13) i = (Classical.choose u25State12) i := by
  rw [Classical.choose_spec u25State13]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt13 (i : Nat) (h : i < 46) : (Classical.choose u25State13) (7084+i) = (Classical.choose u25Fresh13) i := by
  rw [Classical.choose_spec u25State13]
  have hn : ¬ 7084+i < 7084 := by omega
  simp only [if_neg hn]
  rw [show 7084+i-7084=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited14 (i : Nat) (h : i < 7130) : (Classical.choose u25State14) i = (Classical.choose u25State13) i := by
  rw [Classical.choose_spec u25State14]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt14 (i : Nat) (h : i < 45) : (Classical.choose u25State14) (7130+i) = (Classical.choose u25Fresh14) i := by
  rw [Classical.choose_spec u25State14]
  have hn : ¬ 7130+i < 7130 := by omega
  simp only [if_neg hn]
  rw [show 7130+i-7130=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited15 (i : Nat) (h : i < 7175) : (Classical.choose u25State15) i = (Classical.choose u25State14) i := by
  rw [Classical.choose_spec u25State15]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt15 (i : Nat) (h : i < 44) : (Classical.choose u25State15) (7175+i) = (Classical.choose u25Fresh15) i := by
  rw [Classical.choose_spec u25State15]
  have hn : ¬ 7175+i < 7175 := by omega
  simp only [if_neg hn]
  rw [show 7175+i-7175=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited16 (i : Nat) (h : i < 7219) : (Classical.choose u25State16) i = (Classical.choose u25State15) i := by
  rw [Classical.choose_spec u25State16]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt16 (i : Nat) (h : i < 36) : (Classical.choose u25State16) (7219+i) = (Classical.choose u25Fresh16) i := by
  rw [Classical.choose_spec u25State16]
  have hn : ¬ 7219+i < 7219 := by omega
  simp only [if_neg hn]
  rw [show 7219+i-7219=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited17 (i : Nat) (h : i < 7255) : (Classical.choose u25State17) i = (Classical.choose u25State16) i := by
  rw [Classical.choose_spec u25State17]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt17 (i : Nat) (h : i < 44) : (Classical.choose u25State17) (7255+i) = (Classical.choose u25Fresh17) i := by
  rw [Classical.choose_spec u25State17]
  have hn : ¬ 7255+i < 7255 := by omega
  simp only [if_neg hn]
  rw [show 7255+i-7255=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited18 (i : Nat) (h : i < 7299) : (Classical.choose u25State18) i = (Classical.choose u25State17) i := by
  rw [Classical.choose_spec u25State18]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt18 (i : Nat) (h : i < 51) : (Classical.choose u25State18) (7299+i) = (Classical.choose u25Fresh18) i := by
  rw [Classical.choose_spec u25State18]
  have hn : ¬ 7299+i < 7299 := by omega
  simp only [if_neg hn]
  rw [show 7299+i-7299=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited19 (i : Nat) (h : i < 7350) : (Classical.choose u25State19) i = (Classical.choose u25State18) i := by
  rw [Classical.choose_spec u25State19]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt19 (i : Nat) (h : i < 66) : (Classical.choose u25State19) (7350+i) = (Classical.choose u25Fresh19) i := by
  rw [Classical.choose_spec u25State19]
  have hn : ¬ 7350+i < 7350 := by omega
  simp only [if_neg hn]
  rw [show 7350+i-7350=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited20 (i : Nat) (h : i < 7416) : (Classical.choose u25State20) i = (Classical.choose u25State19) i := by
  rw [Classical.choose_spec u25State20]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt20 (i : Nat) (h : i < 59) : (Classical.choose u25State20) (7416+i) = (Classical.choose u25Fresh20) i := by
  rw [Classical.choose_spec u25State20]
  have hn : ¬ 7416+i < 7416 := by omega
  simp only [if_neg hn]
  rw [show 7416+i-7416=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited21 (i : Nat) (h : i < 7475) : (Classical.choose u25State21) i = (Classical.choose u25State20) i := by
  rw [Classical.choose_spec u25State21]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt21 (i : Nat) (h : i < 8) : (Classical.choose u25State21) (7475+i) = (Classical.choose u25Fresh21) i := by
  rw [Classical.choose_spec u25State21]
  have hn : ¬ 7475+i < 7475 := by omega
  simp only [if_neg hn]
  rw [show 7475+i-7475=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBank : ∃ b : Nat → Nat, b = (fun i => if i<6522 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) i else if i<6565 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) else if i<6609 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) else if i<6669 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) else if i<6722 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-6669) else if i<6777 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) else if i<6826 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-6777) else if i<6867 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) else if i<6912 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-6867) else if i<6952 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-6912) else if i<6992 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-6952) else if i<7035 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-6992) else if i<7084 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-7035) else if i<7130 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh13) (i-7084) else if i<7175 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (i-7130) else if i<7219 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh15) (i-7175) else if i<7255 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh16) (i-7219) else if i<7299 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh17) (i-7255) else if i<7350 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh18) (i-7299) else if i<7416 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19) (i-7350) else if i<7475 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh20) (i-7416) else (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh21) (i-7475)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBankEq (i : Nat) (hi : i < 7483) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State21) i = (Classical.choose u25FlatBank) i := by
  rw [Classical.choose_spec u25FlatBank]
  by_cases h0 : i < 6522
  · simp only [if_pos h0]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    rw [u25Inherited4 i (by omega)]
    rw [u25Inherited3 i (by omega)]
    rw [u25Inherited2 i (by omega)]
    rw [u25Inherited1 i (by omega)]
  by_cases h1 : i < 6565
  · simp only [if_neg h0, if_pos h1]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    rw [u25Inherited4 i (by omega)]
    rw [u25Inherited3 i (by omega)]
    rw [u25Inherited2 i (by omega)]
    simpa only [show 6522+(i-6522)=i by omega] using u25FreshAt1 (i-6522) (by omega)
  by_cases h2 : i < 6609
  · simp only [if_neg h0, if_neg h1, if_pos h2]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    rw [u25Inherited4 i (by omega)]
    rw [u25Inherited3 i (by omega)]
    simpa only [show 6565+(i-6565)=i by omega] using u25FreshAt2 (i-6565) (by omega)
  by_cases h3 : i < 6669
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    rw [u25Inherited4 i (by omega)]
    simpa only [show 6609+(i-6609)=i by omega] using u25FreshAt3 (i-6609) (by omega)
  by_cases h4 : i < 6722
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    simpa only [show 6669+(i-6669)=i by omega] using u25FreshAt4 (i-6669) (by omega)
  by_cases h5 : i < 6777
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    simpa only [show 6722+(i-6722)=i by omega] using u25FreshAt5 (i-6722) (by omega)
  by_cases h6 : i < 6826
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    simpa only [show 6777+(i-6777)=i by omega] using u25FreshAt6 (i-6777) (by omega)
  by_cases h7 : i < 6867
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    simpa only [show 6826+(i-6826)=i by omega] using u25FreshAt7 (i-6826) (by omega)
  by_cases h8 : i < 6912
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    simpa only [show 6867+(i-6867)=i by omega] using u25FreshAt8 (i-6867) (by omega)
  by_cases h9 : i < 6952
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    simpa only [show 6912+(i-6912)=i by omega] using u25FreshAt9 (i-6912) (by omega)
  by_cases h10 : i < 6992
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    simpa only [show 6952+(i-6952)=i by omega] using u25FreshAt10 (i-6952) (by omega)
  by_cases h11 : i < 7035
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    simpa only [show 6992+(i-6992)=i by omega] using u25FreshAt11 (i-6992) (by omega)
  by_cases h12 : i < 7084
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    simpa only [show 7035+(i-7035)=i by omega] using u25FreshAt12 (i-7035) (by omega)
  by_cases h13 : i < 7130
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_pos h13]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    simpa only [show 7084+(i-7084)=i by omega] using u25FreshAt13 (i-7084) (by omega)
  by_cases h14 : i < 7175
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_pos h14]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    simpa only [show 7130+(i-7130)=i by omega] using u25FreshAt14 (i-7130) (by omega)
  by_cases h15 : i < 7219
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_pos h15]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    rw [u25Inherited16 i (by omega)]
    simpa only [show 7175+(i-7175)=i by omega] using u25FreshAt15 (i-7175) (by omega)
  by_cases h16 : i < 7255
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_pos h16]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    rw [u25Inherited17 i (by omega)]
    simpa only [show 7219+(i-7219)=i by omega] using u25FreshAt16 (i-7219) (by omega)
  by_cases h17 : i < 7299
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_pos h17]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    rw [u25Inherited18 i (by omega)]
    simpa only [show 7255+(i-7255)=i by omega] using u25FreshAt17 (i-7255) (by omega)
  by_cases h18 : i < 7350
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_pos h18]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    rw [u25Inherited19 i (by omega)]
    simpa only [show 7299+(i-7299)=i by omega] using u25FreshAt18 (i-7299) (by omega)
  by_cases h19 : i < 7416
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_pos h19]
    rw [u25Inherited21 i (by omega)]
    rw [u25Inherited20 i (by omega)]
    simpa only [show 7350+(i-7350)=i by omega] using u25FreshAt19 (i-7350) (by omega)
  by_cases h20 : i < 7475
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_pos h20]
    rw [u25Inherited21 i (by omega)]
    simpa only [show 7416+(i-7416)=i by omega] using u25FreshAt20 (i-7416) (by omega)
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20]
  simpa only [show 7475+(i-7475)=i by omega] using u25FreshAt21 (i-7475) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6522, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<7483, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7483, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<6264, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
