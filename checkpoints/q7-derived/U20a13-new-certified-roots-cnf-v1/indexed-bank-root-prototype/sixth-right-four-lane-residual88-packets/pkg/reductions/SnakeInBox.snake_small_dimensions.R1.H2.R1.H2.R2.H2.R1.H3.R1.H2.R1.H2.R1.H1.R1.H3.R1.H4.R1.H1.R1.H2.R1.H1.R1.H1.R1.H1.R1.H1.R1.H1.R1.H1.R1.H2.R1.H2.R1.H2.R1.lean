import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x121b141c0d02454c080034a3080d431750031e20090001b531d60801a0051b0f0c05081601590801062911003285029e080d431750031e0901338d2d01f1080d1b0f111f0909338d2d01f1080d1b0f111e011107111c0b0f0430fd7960200d1b0f111f0a070304111017090f120231cb02e00d1b201f104018090a010d43174404040d431711330c031e20090034b872104029050034ab0d1b0f1108280216100b0c03060f0f0248744003122a090212240704340306020d0920130001f00f03061b050331cb02d80a0b1b0f11300205040d03180c182911000d43171101320c031e200a000180780106120f200f29090034a2090d2a690b0c070534a202142a0180050501b532ed090d2a42060801b532f2040d6b01270b0c03060f090d010d4317380c0c031e2009005b32cb027e021c600102041d0b0401b52d32c302040d0b102008080e01111014031b023c140007060d0e011f08080f0a17081a4e0e0034a2090d0b1f50180c0c03060f090d015b32e901806001060815030c2d0b01080d4317380505080d431721170c0c031e200b000b4d33600400080d431730080c0c031e200b00080d0b38172010140c031e08180d00,437) else (0,0)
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
theorem u13State1 : ∃ b : Nat → Nat, b = (fun i => if i<3842 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank3645) i else (Classical.choose u13Fresh1) (i-3842)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33de15261e16040f050417490b00650a0414040601050b210a1e0c006f30de135c041404380a06180b000191064e0204050001b30d0106380a07070030de01e00b030030de0191040254050035ec236b0508010204380c050b0001e30d0f0938018e060001a62a1c0c030e018807000202ea0180400738031e20090033b10a0d040a16170305040540480d0001e718030609020c2120090033dd0f010b201f090126025f0b0002925868032c090711083f031e200d000201fd0502040105022e020539025e0e0001e71803020409020c21200a002f01b531a03708025e2117211b050c0001c0201f03067810070002be11070140070192070031a001801f210f08211b0509002d01e3319a018d02082c1d0802319a018d02082c0c111e2009002f33ec0185025405002d32b178681807750102410c0b0002ea0180403f03061820080002029201c02f0907030e018809001301070719100708090101870b000c040f250703050405090101f10820100703050901880900319a018d020829031d1e20090034b71b0719100f434e0800338c02851b071907397008000d43175004030d4317143c05030d4317140c3006030d4317140537060307064317143c031e20090033dd0b030d38070901071f091718091b05100034ab0d431750031e20080001b52d32c302040d0b102008080e011110081c0e02043815005a33cb02040d0b60182a020418200d0001e232c302040d0b10041c08080e011110081c0e020438150034b80b100f051417110f091c0b03060f09201100121b031d100e01454c09005b33d8051b0f11081601450b0405040407291100,598) else (0,0)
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
theorem u13State2 : ∃ b : Nat → Nat, b = (fun i => if i<3874 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State1) i else (Classical.choose u13Fresh2) (i-3874)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35ec1a400a1f0b0e020403460b0031cd0a09020528090f09010b0408580810100033de1a40211060060035ec130205093709010f07090a010e020702110603f131fb021603f131ed0e130205093709010f0702070a010e02091c041504049f2ee002df0e1302050907181809010f0702070a010e0209200c0206101b00319a0180400147080e070002018a02c8200807090708090177100d0031c8050b0802050306370a09061b10350f014a103148040135ec1302450a0f0703060a010d0102071e100215130226100f0a0b04381206100d01070e130226100f0a0b3c0a0302a0070e132305100f0a4712160c0131f2090f04020509132301090a0204180c101c1018140028123e01e705090f04020509280c020113021c0c1044150035a80818630402338d02a50e154414027c080030ec611307211f09010f09030f0e02092c08010f130035ec1a4a2a0707020403460a0035ec64161404030601020403360c0102e932e023131040010e0809010a0d0102071509100810150002e932fe050f041010081018010b030b060121061810181500224001950803060b0d0102070510210b05100002e930e00194018f4b180f0809030804090102091c040c0e0a150002a97a08204905001a402110060402540800348a1109402110065a080002c62e1001090503066a0e100b0035ec1a740e020403351109003b0c1d0b13050407020e210a1e0d00,520) else (0,0)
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
theorem u13State3 : ∃ b : Nat → Nat, b = (fun i => if i<3920 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State2) i else (Classical.choose u13Fresh3) (i-3920)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2fba01e01e01146d071a06570a00028e2fc2018224422c20602d0a0507045008030e10040b050f150c18032fc201a66e20018d0a0c5c030e100f05040b21080705130001c33c030e102310250800028e30c46601d90a0c043f1306110b060a04033c05120130c46601d90a0c5507030e0b05080304034105110032aa03ab04120a68111107070302440d005b34ed04025405007807030e10080703020c380b000c6407080306031503090f30050d0035ad010c35aa03120a050b55132005240c080d0131fe01b40801f003120a1068021e0524140c0f0035ec1a740e02040346080003d930de01eb030001b434b81a690b0e020403460a005d01830b06070304032d190a0030de53018018040001b434b8130738310b0e020403460c0030de0b0a7660050035b20e0a050407092f130a7c0b0035ec1a4a2a0e02040346090030f15d0f063d120b130910010605440e0034b872102049050034b803070504022d10120b0418600d0035ec1a400a2a0e020403460a0001f1070703022b140508001505400a0b130917211008100c000a0808380819087008001240210708050333de1a4028091749070032d708025f101806001a40181009174907005d1a4028091106051b24050b001302054009010b040f0917210c031302054009010b040810381008100e00,486) else (0,0)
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
theorem u13State4 : ∃ b : Nat → Nat, b = (fun i => if i<3952 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State3) i else (Classical.choose u13Fresh4) (i-3952)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x32de250a403021012f0f0c050b00100a740707024d070001b532ed040d050a0191013e090103f331b8150a050103380e160b11060a01093511010510037b070601020501360b0131fe6f040d050a700306183f0b0130ea6d02046d1e010539090102bd32fe050a0b44160b030204183f110e000b01800604025406001a01050a10740e02044907002fc201ec50700709054b2f03020418500e0004e131aa3a022b080d01020402420c0104e1319510043b2d08100444050b001a740e02040346070032aa1c142e018e01c002050e2f1c2938201f0f0032f1040e0a0c115c0b060703040341050f0001e0130903780944070032aa018208022a01f9040e0f085e0e080603070106030224060e0c18002fc2018a022a01f9040e0a0508360c0b08090e0809070106030224060e071b012eba3b5102a70e133802051208170a0e07030224060411150131d6019f0e0a5a110e0a06010707030225130705120002bf0a05013c455a0700019f182903150703019608001a581c0e02040346080033d801e01e1572021a0657090032aa018a240801f6150a0b020358030e100f03020f21080c150004862dca01a6018e018d0a103f110206030e100f050f2108020505160033b4240801f6080d0a0b025608760c0035eb1604581c10040346090033ac6601ac2d165c1c100415340b00,493) else (0,0)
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
theorem u13State5 : ∃ b : Nat → Nat, b = (fun i => if i<3988 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State4) i else (Classical.choose u13Fresh5) (i-3988)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bc32dd11152a084814060a0c220e0d0231a001c11f18010605030c050a0003f22fba01ed11152a080444140616410d002fc201ec1001b0152d021c2f312f110c003f2061013e110e070030a601c03f0507152f310f20110b002fc2029401882513382f21300f0302070d0102bd32ee1515360e160b140d3f0309050e0034b80a103f21140e023c110a0002bc2ebb1c145208081c063828019803120a020304380e061b17030701130e0e020409050c220035ad018d1307080e0a37080030f71c662c0660019803120a020304170a170e0a0116170307010e11081b03029401ad1321170216015f090331ff4569660198150a0207170a1718171a080e190a0618150001e901ff0e1307080e41080031ff01ae660198150a02071a0717180a470f0a0618120030f71c14240a5001fe152b4f30050c10200f002ebb1c1401bc280198152f1c184812060d0330a82801983f050502151848090f0a06180f002ebb1c142e018e01c0152f1c2f40031d110e0031d7250a4030140d013e0c0a0131d7252b4f21220e0f0309050b0002bd31fb0a103f21140e023c0a0134a204120a701a0701021f1d0b0102bd31e6150a10310e070602bd31e6150a1031010d21140e023c110e0003f12ebc2e5a7a01d0070829191603060a010e023c020a140103f12eba021a145a7a01d00708291207164011020a03050705160001b533830a103f21140e080301b533830a09462114060701023c110d001a740707024d060003f12eba021a145a02ca0f032610020716212808020a03050705170002bd2fee0201f60201121302016408690d0031ae01b010152f1c101f140d3f0309050e00,606) else (0,0)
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
theorem u13State6 : ∃ b : Nat → Nat, b = (fun i => if i<4019 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State5) i else (Classical.choose u13Fresh6) (i-4019)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3c531fb0a0504020a2c0e0a0c2c1f11020607050c130003c52ef503860a0902360703040a0c4b20110f00120a0504020a1715010603040202060c5e060c13012e028f2fde142e02e30a410e16250730070503050c1200021a142e02b601c126110702030c080d0004b8083103002e8c1c02f20e250a10304a0807280609050c100033840a1061284806001c02f20e250a10304a080728010509050c100035bf0a1061284806000a103f03060a10310e21140e023c110a0030a001c0030c2901186f18090003f131e6150a0938010d0b1614060701020c300c12012fde142e02cd160a650b21010e051c0d0432ab021a142e038e40300f050c100f0507051000160a20450b21011f3009000a10310e21140e020d2f110b0032ee150a0b0508290e0b0b0b1103031a220d0c120103f12eba01eb01c1150a050605080d07150e04071611063a020a03050719012fc2039c1015131c1c2f140d3f0309050e002fc201af01fd150a0504020a2c010d2111061a2f050c130033830a090c03290e0b1614060701022e0f0332ed160a20450b1a07012f010e0c0d0102910a05600b210f2101090431d601ad021231d60198150a090c03290e0b1613010607032e0e0309140131a001c1160c15010605030c0a0102bc31d601871115130f08031e19161301060a2e0e03090515002e8c0202927a462f0907110129014f0e0e00,508) else (0,0)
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
theorem u13State7 : ∃ b : Nat → Nat, b = (fun i => if i<4053 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State6) i else (Classical.choose u13Fresh7) (i-4053)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2ed7019801f8070e0a02030704082901180b0b1a03052f070508170201987a7e03040e0a020307040829011808030b1a030511201206061a00021a142e567a7e0205051c590e1307080e033e130001987a0e7003040e0a020307040829011808030b1a03051033180201f803040e0a02030704080b091501180b283612060615000309090c0a092c010f11033d20130c0f00702de71403910a41020c160b1a082f060105100130f703b40d7a1a37070302140a002ebb1c142e503e01c0070e2f1c61200d012ebb1c142e503e01c0070e2f1c6109170e012fe901fe070e01aa02201f080031cd0a10310e350e0234190a0001c1100f18070514070001b501b631c8050a20210e01201406070102341001319a01804708111e060119090001b501b62ebc038c050a410e211406070102341108110031a001c116180907050f080102bd2eba01ec01c0070e2a051c0f203127140e0101b52fc201ec01c0080d2f1c0f201a3707050f05100001c03f05070c090f5140090060207f08091116210705140b0001b532ed040d050a701a070136190c0001b532ee10050a41010d211406070102341108110001b532ee0709050a0b36010d21140d01020746110001c1102707050c060101b501b62ebc038c050a410e2114060701022e061108120031ae01c0152d0204186040090001b532f509050a090236010d2113010d0102074612000a103f350e023c070102bd32fd060a10310e160c1003030308370711110003c531e6150a09020a2c0e0a0c1c030d0137070c05130030fe082801b0100f06230c1c07100217130d3f11120003c530ce01ad0a09020a2c0e0a0c1e010d0137070c05130003c530ce01ad0a09020a2c0e0a0c1e010d011e1907120102bd2fde03a50a1008290e160c1306083e110f002e028f2fde03a50a05040c03290e16250730020a03050c1400,680) else (0,0)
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
theorem u13State8 : ∃ b : Nat → Nat, b = (fun i => if i<4083 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State7) i else (Classical.choose u13Fresh8) (i-4083)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x33b40408062f400435080033b404080276050133b80a215536050031a0018060180a020c08080033e3206b030033ae0180060c022c060033ae552b4004005a32de077934050033b80180072d040032ad04018d030231ef4002018f1018060032fa027e6002101629110a0a0031ef4004018d1018060033ae0a760a092d06002f01b531a01f180801a1180c0f050b00329f38086110050132970183061804003389206b030033ba2957072d0500338337018034040032d950020133a76b020032d310087b022c060033ac018040030031d940020331f9200183030230ce01b72c1f0e600a06080132a70804018d10050130d001e31502080e600a06180a0033dc27590e04050032e40201ac030034ae0601d4030032a33010466b05003388018036030033f801804e030033fa01804c03002fc43a03b60c022d023e023d0a00338a018034030034ae01805a030032a901b03b03002fc403f00c026b040f2e0800329c067a06040132a0018018030032be0180280300338a027e0234050033833501803604002d2d31ce5708047d18011a050b0032e6027e02040133b40c022d40080b2c080032e401802e030032e601802c030033b40c022d40130d1f0800329a01801e030033fa027e024c05002feb068702002fed0202012fed0685020033d2018048030031a0370804019d190b0c08090031be7110204f08031414050a0033832b01804004000a103f03050009150a10310e350e0234190a00,538) else (0x2bd2fc21c1402fb040d057208050418010e212011000a107403030a103f350e024d070033b10a10018938100600150a103f350e024d08002fdf01a8050a02070c2c07110f0814060701020c3c05140030f6150a103f350e024d090001b532ee10050a150b2107070a010e08140607010248140134b3051f0b23250814060701020c221a0f0102bd308648019810050a090c0b210711010e08140607010248160102bd30ce01a805130c2c0711010e081301060701020c3c051500225e700f09010901060701024d0d00001030f7070e0a0506053f161c18280602060210010a4001890810050033ba493734040033d73b020032d701bb0200358f2073030032e602713b040032d9018d022c040034816b020034e13d0254040031a05708045d380a02140900049f2e8c021a142403c107093730020a03050c100033e1018b020033ae060c026c4006005930fb01e01807030f530c10180b00,345)) else (0,0)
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
theorem u13State9 : ∃ b : Nat → Nat, b = (fun i => if i<4119 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State8) i else (Classical.choose u13Fresh9) (i-4119)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34ab08050b741c0f1130090003f12eba1c762a5801980f061a083909382f0c0807051300161a740304161a581c0e020c41080002bd2fc21c038f040c061a085038051c0f05070511001a40340e024d0600021a140c1801c001d728110101870b001a403403041a4033010e020c41080002e930d4225001a803040e1a0814240a0f1a07111e2206140002e92fc20294019f0e22380901160507050916050e05090c08070517001a402310010e020c4109002ed36d01e01803043020312017210a02140f001a402310010e020705410a0002e930d42201f803040e1a08140c1b06010f1a07114006140034b3057d021c0f18290800050b140338090f1b01060701020c410f0001b52ff202fb110563012a060701024d0d0001b52ff202fb110563012a080631a70c02f20e056b190a080601b52ff202fb1105721c060701020c410d00,322) else (0,0)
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
theorem u13State10 : ∃ b : Nat → Nat, b = (fun i => if i<4211 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State9) i else (Classical.choose u13Fresh10) (i-4211)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33d40192244b11052a480810050c01020c3c051100018834a1090d1a7a08020c410a002e34a111050a1058081a08020c21200e0030f503c20a104018081a08024d0b002e34a111050a101048081a08020c21200f0001a53c24100c031d100f0c050b0034a6110a10053b18081a08024d0c0030f603bc050a10114007081a08020c21200f0033da5d0a104018081a084f0a0002e35e2b400708151b21140205050d0004e230c70908051a700a08020c410c0032b96f018a08245408056b24040107010248100101a60401c2552b400708151b21140205050f0034a10907061a0182060334a110060b50171d0c01020c410c00028401126b0102040c0f0f024d0c006010062a481805060601020c3c050e006302112a41070c0c050d020c2f120e005b32e7018060071d0606012f200b0030c710060b50050a2fe76010061f3c171805050701020c30111000028401126b010207090f0f024d0c002fe76010061f0b31171b0204010701020c210f1113006302112a410703090f020409020c410f0002cb762b40071d1b210f050205050d0034aa07060b0f4011310803018834aa0d0b0f050437111021022d200e000297720c04204906001a740e024d050031ae2801881015220805071c090916140d014a110131a001801f2222150c030c050a0034a2162a64060701024d09001a740e020c410600,501) else (0,0)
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
theorem u13State11 : ∃ b : Nat → Nat, b = (fun i => if i<4232 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State10) i else (Classical.choose u13Fresh11) (i-4232)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5b32e7018060240507012f200a0034a1090d1a582a020c41090034a1090d1a582a020c21200a005b32fb018060100606010248050b0001e231f0018001126b0102040c1e020c410e00018934a10908052a31171d060601020c2120100036a92f111f0e1209151109002e33a4062c3c12060d2a31100102040c050c060601020c21201800018934a1160a1040182307024d0b0034a1090d1a582208070401872e34a4131f3c100102071a050701020c21201200018701e232f0136b01020709160701023c110f00018934a111052a31171d050701020c21200f0002e932f0136b0102070f100701231b110e0001b534a6111f3c10010211100c030c21200f0033d2067a060d2a410102040309050a0f020c41120002e92fc203c12b40071d1b210f0507050d0033da5d0a1040181909084f0a005b32e7018060071d0c012f200a00018834a1090d1a0182020c41090034a111051a10480822020c20210c0003ab11050a03060c0c200106030503060f08090c0c01020903051e0608040c1e002e34a111051a58081b07020c21200d0034a40e050a10053b1103040822024d0e002e34a111051a104807072e34a111051a103018081b07020c0d022e34a1160a1907480804110606010204050311022e30f603bc050a10114007081b07020c210f012e33da5d0a104018081b0702110715200f005b32ff7c044f080a0b060601020405081c0c08120103e04c030408150c03090807290c0d0034a111050b670815060601020c21200e00,553) else (0,0)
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
theorem u13State12 : ∃ b : Nat → Nat, b = (fun i => if i<4265 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State11) i else (Classical.choose u13Fresh12) (i-4265)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x49f2e8c023a02f71b06380f03072b1b21020604080c130001b434a10809050b14500b15060601020c211010120001920180700906030403090e010e15110b0605051200047c136b010306081004190b0130f6771020490f03210c410a0035a90808060b641b050c012f0b015a34a1160b0f40142707020c210c0133d54c080e0b631110060601131c0d0134a10808060b0f40142707022d200d005b32e601954f1c050606010204050f21080c1000018834a1160b0f403a07055a33c160161a40141c0a08020c21200e00328e01cc5d2357100a0701024d0b002fe771051f4c03020a150c030b0301b4329c0401b6044710061a40141c0a08020c2120120034a1090d1a0182020c41080034a1090d1a0182020c2120090034a1090d1a0182020c2110100a0034a1090d0b0f0182020c21200a00018934a1021413070838201002030f09032102060414140034a1090d1a7a08020c21200a0034a1090d0a107a08020c31100b00,359) else (0,0)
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
theorem u13State13 : ∃ b : Nat → Nat, b = (fun i => if i<4297 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State12) i else (Classical.choose u13Fresh13) (i-4297)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b530f61c4202e31f0c40370803020c300e0034a1161a0182020c2120080034a1161a0182020c211010090034a1161a542e020c2120090001b534a6110a101c35010211100f0c0507150f1101018701e232f0136b010210160701023c110e0034a1161a542e020c2110100a0003f32e8c023a02f2051b06380f0a07190b0507010605032114070518005a34a4020c050a1051032e020c0507152010002f31fc01901065100f1d100f0c050c0034a40e050a1051030c22023d100c000009018834a1160b0f0182020c21200a002d35a8087b027c06002fe7600809056f0b100509075a34a1080e0b63210c01020c210f110e00029e700f050b050c01020c210f0c050e0034a10808060b63210c01020c210c0234a402110b600102210c01020c0c150f1110000284136b0102100f0f020c13240a0d0001c0010e120f0f0c05080034a402110b600321050701020c0c150f111000018830507e0118090707010e260901070a1000018834a1160b0f0182020c2110100b0001b534a1080e0b4f15200606010e21140c0f00,394) else (0,0)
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
theorem u13State14 : ∃ b : Nat → Nat, b = (fun i => if i<4319 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State13) i else (Classical.choose u13Fresh14) (i-4319)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0x1e0100c034104060001e0100e014106060001e01008060147060001e0180601040201e01008074106060001fc02020401f80601216032060001c038020401f0080601040201c0300807040201c0300e012106060001c03008060101a7060001c0300807040201f008020401c03806030301c0300e01210186060001e01008060101c7060001f008020401e01806030301e0100e01040201e0100807410186060001f008020401e0180403040201e01008074104060001c03008040325060001c0201008070189060002d6010502ca010502da010502c8010502ce201c03030192060001c02018030301e0100807030186060001f80403216032060002d0201c0301810c060002d2201c0303018a060002e2010502de201c0301810c060002da201c0303018a060001fc02020401f00e0141404a060001c0300807040201c020100f030186060031ec0180040204050001f00804030201c0300c03040101c0300807040101c038040301a5050001e0100807040101f008020301e018040301c5050032c202020131be0186040300020292019f210f290703050970180c005b32e7018060240c010629200a00348c019f15133807030e0c64180b00018830f603b408050b60240c01020c2110100f0001ca018070010b010211011b1b050c00329c04018a087808056b07080a060302020406010e05041810040c190032b96f018a08245408056b1f050507010248051100018a0180780106070406010612110303261210002d34ab01807e070b070612113e0b00018834aa08050b6003210c01020c21200e0034a1161a0182020c410700,593) else (0x1f00f03020418060102ce010602ca201f0306080190070031e8067a06040204070001c020100f03020c070001ff030204081060070001ff0306081020060101ff030204083040070001e0100f0306050201e0100f0504380190070001f80703020c300198070002a01c02011130019a07000180780403111054070001807c031110203a070001e0180703023c18070001e01f03020c30060101e0180703023c0198070001ff05040810204007000180700e0109184e07000180700e012105020180700f0918202e070001e01e010504084e070001e01e01050c050201e01e0109040301e01f050408301e070001fc02010918607a070001ff03020c102040070001807c020111105a070001807c02011130060101fc02020501807e011110203a070001fc02010938407a070001f00f091820406e070001f00c030938406c070001c0201f03020c08070001c0201807030214070001f80703020c30060101f80703021c2038070001ff03060810050201ff030204182001c0070001c03f03020c10060101c0380703021c060101c03807050c050201c03807030e100198070001fe0105040810019e070001c03e0105040801ae070001c03e01050c10019e070001c02018060117060001c038020401e0180601040201c0201807040201c0201e011106060002d4201c03030192060001c03804030301c0300c032104060001c0201f03060188060001f00c0341404a060001807c02012112060001807c0203030180700e01410a060001c0300807210406000180780601040201807804032112060001e010080403450600,588)) else (if page<3 then (0x1e0100f030204060101e0100807033e060101c020100f05050201c0201f030204060101e0180703020c08070001c0201e011170060101c020180601018116070002b01c02011130019a070001c020180705050201c0380703020c08070001e01807030e300198070002ba18060111300196070001f80703021c20060101f80703020c30060101f807030e102001b8070001fe011110040301f8060121040301f807111020050201f80601113040060101f8060111106076070001f00807051c050201f00807031e20060101c0380703020c01a8070001f80703020c100198070001c0300f03020401a8070001c0300f0306050201c0300f0504180190070001c0201807040301e0180601117016070001fe01050408101e070036dd3c020109181a070001e01e010504381e070002ca010602c0010602d4010602d0010602c4010602ce201c0309781a070001e01f05040830060101c03f05040810060101c03e01050418060101c03e01090810060101e01e0109040301fe0105040830060101e01e01050438060101e01e01050c30019e070002c4201f0306080190070001f00f03021c2030070001f008070302050201e0100807053c08070001e01f030204380190070002ae1c0303060801cc070001f00f030204380190070001e0100f03020401c8070002ac010602a0010602a21c0303060801cc070001f00c03091860060101fc030918040301f00c0321040301f00f091820406c070001c03f03020418060101e0100f03023c060101c0300f03021c01900700,568) else (0x2bc18040311300194070001ff03020c102001b8070001f80703020c1001d8070001f807050c102001b8070002aa180403113001940700021c2a020c0a04ce070001c0300f030204060101c020100f0306080700,84))) else (0,0)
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
theorem u13State15 : ∃ b : Nat → Nat, b = (fun i => if i<4344 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State14) i else (Classical.choose u13Fresh15) (i-4344)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0x1e0180703020c060101c0201807030e060101c0201f030401c0380703020c060101c020100f05040188070001c020100f030204070001c020100f0302018c070001e0100e01053c060101e0100f050438018e070001807e010918202e070001c03f050408050201c03e01050c101e070001c03e0105040806010180700e0109382e070001f0080703023c060101f00807031e050201f00807051c2028070001f00f03020438060101ff030204040301f00f0306040301f00f0504182001b0070001e0180703023c0188070001f00f0302041801d0070001f00f03021c2028070002a4010602ac010602b0010602ba010602b6010602aa080601212001a6070003aa010603a8010603a2010603a00106039a01060398300c0309180c070001ff030204182030070001f00f0302041850070001f00f03020438060101f00f0504182030070001e0100e01053c060101c0300e010978060101c020100e010181060101c0201e0109780e070002a8010602b4010602b6010602ae18040311300194070001f0080703023c0188070002bc010602b8010602b2010602ae010602aa010602a8080403212001a4070001c0201807030e08070001f00f0306182030070036eb300c0309180c070002c0010602b8010602b0010602b2010602ba010602c2300c030918018c0700,489) else (0x2a2010602b2010602b0010602ac010602a83c0303060801ac070001fc020109182001ba070001fe01091820407a070001e01e0105040801ce070001e01807050c300198070001fc03091820407a070001807806011110560700018078060111300601018078060121050201807e0111102036070001ff030204081001e0070001c0201008070306070001c03008070302040700018040300e01050201804020100f0502018040201e0403018060100e010906070001c03f020501f80703020c10060101c0380703021c060101c03807030e1018070001c0380703020c28070001e0100f03020448070001f00f03020438060101e0100f03023c060101e0100f05043810070001f0080703021c48070001f80703021c2028070001f00c03031e050201fc03020501f00f03061820060101f00c030306382c070001f00c030306184c070001ff030204182040070001fc031110204074070001e0180703023c08070001f00e010504380e070001e0100807030244070001e0100f03023c08070001e01e01030401e0100f0504380e0700038c0106039a0106039c180601113016070036dd0106039e0106039801060396010603920106038c010603881c020111301a070001c03806011170060136e11806011130160700039a010603a801060394010603a0010636e9300e0109180e070036e1080601212026070001e0100807053c01880700,518)) else (if page<3 then (0x1e01f030204050201e0100f03063810070001c0300f0302040188070002f8010602fa0106038001060382010603860106038a40201c0309060101c0201008070504070001ff03020c040301ff0504081020060101ff030204083001c0070001fe010504182001ae070001f00e01091860060101f00e010938050201f00e012120406e070001c020100f09780e070001e0100f03023c0188070001e0100807030201c4070001e0100807033e0188070001f00e010504050201e0100e0109050201e01e01050438018e070001f00f03021c2001b0070001e0100e01050401c6070001e0100e0109780e070001ff03020c040301f807030e040301f807050c102038070001f80703020c1058070036e3010603920106039c0106039e180403113014070003a2180601113016070003a418040311301407000394180601113016070003961804031130140700039218060111301607000390180403113014070003880106038a0106039001060394010603980106039a3c030306082c070002a4010602b4010602a0010602b2010602ae010602aa3c02010918019a070002be010602b2010602ac010602c0010602b8010602b6300e010918018e070002a41c02011130019a070001807804031130060101807804032105020180780711102034070001807807111020360700,491) else (0x3960106039c0106038a01060388010603941c030306084c070001e0100f0302040188070003b2010603b6201f030608100700,51))) else (0,0)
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
theorem u13State16 : ∃ b : Nat → Nat, b = (fun i => if i<4544 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State15) i else (Classical.choose u13Fresh16) (i-4544)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0xe1ac10404060818045e09040e1ac10404060808106209040e1ac20404060818045e09040e1ac20404060808106210040c0f0d0031e4027e020c0406000d1aca020a0f1ac9020c040e104e041c10090c00021a140c0a0e0a04ce080003b8010603bc010603b2010603ac010603b6010603a8201c0309080a0700039e010603a6300e0109180e070036e30106039201060390010603a4010603a00106039a01060396080403212024070003a20106039e0106039801060394010603920106038c080601212026070001f0080703021c01c8070001f80703021c20060101f0080703023c060101f00f03021c2001a8070002b218060111300196070003c2010603bc201c03030e060102f6010602f240201c0311060103b0201c03030e04070001f80711102040060101f8040311106074070001f80403031e2001b4070001f8040311304074070002b41c0303060801cc070002aa010602ac010602a4010602b418060111300196070002a81c0303060801cc0700039c0106039a010603920106038c01060388010603963c020109181a070001fe01050408301e070002b6010602aa010602ae1c02011130019a070001e01f020501f80703020c050201e01807030e3018070001e0180703020c48070003901c030306084c0700,474) else (0x1ce02b70200018602ff020001ba02cb0200019602ef020001ee0297020001a602df0200021a200a0e0a04824c0800021a200a0e0a038201cc0800038c0102039a010203c401020382010203e0010203a4010203de0102039701804d03001c2a020c0a03d07e07001c2a020c0a02d001fe070003ae01020392010202e8010202da010202d0010202f1010202e601807f03002f34dd02042f34df0204713499067a06050101873497087808050134e1067a0604012d34e302022d34e502022d34e7020234e901806a03005b33f302042f33f10204349e027e025405002d33f102022d33f30202349c01805603005b2fc202032f2fc002032fed04b302022d33f302022d33f50202349e01805403002f34bd02042f34bb02044534a3027e026406002d34bf02022d34bd02022d34bb02024334a301806604002f308c02032f308a0203452ff204b303022d34bd02022d34bf02024334a5020234c101806403000e19ff040c32050a0e1a83020d0e1a840c042e050a0e1a80040c32040406082a02020c402f0f00,390)) else (if page<3 then (0x2b5300c030918018c070002ad18040311300194070002c7201c0309781a070002a51c0303060801cc070002cd201c0303050102af180402420192060002d5201c0303050102b7300c0222018a060002af08040201e40500038f0804018604002603fb02002c03f502003403ed02005403cd02005603cb02005c03c502006c03b502006e03b302007c03a502002403fd020003af201c0309080a07000395080403212024070002f540201c0311040700038f3c020109181a0700038d1c030306084c070002fd40201c030904070003951804031130140700038d3c030306082c0700038f1c020111301a0700039d300c030918060103ad201c0606080c070003c52010080403050700039f300c02220a06000397180402421206000397080402640500018e02fb0200019402f50200019c02ed020001c402c5020001d602b3020001e402a50200018c02fd020001d402b5020001bc02cd020001be02cb020002ff40201008060107080003ab201c0309080a0700038f0806012120260700038b3c020109181a0700038f1806011130160700038b1c020111301a07000397300e0109180e0700039b300c02220a06000393180402421206000393080402640500018a02fb0200018e02f7020001b602cf020001be02c7020001c602bf020001d202b3020001de02a7020001e6029f020001f6028f0200,502) else (0x7e039f0200018603970200018e038f020002a73c02010918060102a71c02011130019a070002a53c0303060801ac070002c5201c060608018c070002ad080403212001a40700,70))) else (0,0)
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
theorem u13State17 : ∃ b : Nat → Nat, b = (fun i => if i<4744 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State16) i else (Classical.choose u13Fresh17) (i-4744)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0x1c202cf020001c802c9020001ca02c7020001cc02c5020001e002b1020001ea02a7020001ec02a502000282028f020002880289020001e802a9020002800291020001c402cd020001c602cb020001a202ef02000387402010080601070800039908040321202407000397080601212026070002f940201c0311040700039718060111301607000399180403113014070003c92010080403050700039b18040242120600039b080402640500019602f70200019802f5020001a402e9020001c602c7020001c802c5020001d402b9020001da02b3020001e802a5020002840289020001c402c9020001f40299020001e602a7020001e402a9020001d602b7020001d802b50200019402f9020001f60297020001b402d9020002d72010080601018106080002a718060111300196070002a33c02010918019a070002af300e010918018e070002a7080601212001a6070002c3201c0309781a070002a31c02011130019a070002ab180402420192060002b3300c0222018a060002ab08040201e40500038b0804018604001e03ff02002203fb02002603f702002e03ef02003e03df02004e03cf02005203cb02005603c702005e03bf02006603b702006a03b302007603a70200,454) else (0x2b118040311300194070002b1080403212001a4070002d1201c0303050102b3180402420192060002b308040201e4050003930804018604002c03f902002e03f702003003f502003c03e902004c03d902005c03c902005e03c702006003c502006c03b902006e03b702007003b502007203b302007c03a902007e03a70200018003a50200018c03990200018e03970200019c03890200038f40201008060107080003bb201c0309080a070003991c030306084c070003b5201f030608100700038940201c030904070003a11804031130140700039f1806011130160700039b1c020111301a070003b9201c0606080c070003d1201008040305070003a31804024212060001c402d1020001c602cf020001ce02c7020001d002c502000286028f0200028c0289020001cc02c9020001f6029f020001b402e1020001fc0299020002840291020001c802cd020001ca02cb020001fe0297020001b602df020001bc02d90200038b402010080601070800039d0804032120240700039b0806012120260700038540201c030904070003a3300e0109180e070003a5300c0309180c070003cd201008040305070003a7300c02220a0600039f08040264050001a002f1020001a402ed020001a802e9020001c002d10200,469)) else (if page<3 then (0x18e039f0200019403990200019603970200019c03910200019e038f020001a403890200039340201008060107080003bf201c0309080a070003c5201c03030e040700039f3c020109181a070003b9201f030608100700038d40201c0309040700039d3c030306082c070003ab300e0109180e070003ad300c030918060103bd201c0606080c070003d5201008040305070003af300c02220a060001da02bf020001e002b9020001e602b3020001e802b1020001f402a50200028a028f020002900289020001fa029f020002800299020001f202a7020001f002a9020001e202b7020001d802c1020002880291020001e402b5020002820297020002e32010080601018106080002bb300e010918018e070002b3080601212001a6070002b5080403212001a4070002bd300c030918018c070002dd201c0303050102bf300c0222018a060002b708040201e4050003970804018604003803f102003a03ef02003c03ed02004003e902005803d102005a03cf02005c03cd02005e03cb02006003c902006203c702006403c502007803b10200018003a90200018203a70200018403a50200019803910200019a038f020001a00389020002df2010080601018106080002af18060111300196070002af080601212001a60700,472) else (0x5403d902005c03d102005e03cf02006003cd02006203cb02006403c902006603c702006803c50200,40))) else (0,0)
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
theorem u13State18 : ∃ b : Nat → Nat, b = (fun i => if i<4944 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State17) i else (Classical.choose u13Fresh18) (i-4944)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0x2c5834e101f2040032ec040204040031fc58019303005b35b073030031be04018603005935bd66030033e9018060030031ec7713030001e00b02005c35c9020035bb6a020001c0201807040201e0180601110186060002e5010402e1010402d8010402d0201c03018d050002ca010502ce201c0309050101fc02020301f80601030201f80403210192050002eb2010080601018106080002b73c02010918019a070002c3300e010918018e070002b53c0303060801ac070002d5201c060608060102c5300c030918018c070002d7201c0309781a070002d1201f0306080190070002dd201c03030192060002e5201c0301810c060002c7300c0222018a0600039f0804018604007003c102007203bf02007803b902007a03b702007c03b502007e03b30200018003b10200018803a90200018a03a70200018c03a502000192039f0200019803990200019a0397020001a00391020001a2038f020001a80389020002e72010080601018106080002b718060111300196070002d1201c060608018c070002b918040311300194070002b31c02011130019a070002d3201c0309781a070002b11c0303060801cc070002cd201f0306080190070002d9201c0303050102bb180402420192060002e1201c0301810c0600039b0804018604004c03e102004e03df0200,487) else (0x1f00e0109382e060001c0300e01090186060001c020100e01018f060001c0201e0109050101c0201e01110186060001c0201806010197060001fe011110040201f8060121040201f807111020050101f80601113001b6060001f80601111001d6060001f00c03091801cc060001fc030918040201f00c0321040201f00f09182001ac060031e8018006040204060001e30d0e01480187060001f80403111054060001807c0321203a060001f00e0109184e060001f00e0121040201f00f0918202e060001fc020121607a060001807c0201215a060001807c020141050101fc02020401807e0121203a060001fc020141407a060001f00f09182001ae060001f00c03093801ac060002ca010402ce201c03019b050002dd010402d9201c030195050002dd201c03018d050002d1010402cd201c030195050002d5201c03018d050033f3027e0254050013271b2b4005005b34b301800c6405005b34b3067a70050031df0d01018405050001f00c03410a050001f80403210192050002b7213c03018d050002d4201c030195050001f00c0301814a050001fc02012112050001fc02020301f00e01410a050001f80601030201f804032112050002c8201c030195050001fc02020301f00e0101814a050001fc02020201f80601030101f804020201c7350301b304000b4d3360040033ef040201d4040033b82b5536040034ef0402540400,517)) else (if page<3 then (0x3cd201c030904060003bb201c03110a060003c9010503c5201c0309050103b9201c031104060002c3010502c7201c03090192060003af201c03110a060003b5201c0311050103bd201c030904060003ab201c03110a060035af7c06061361060031cd02916a10304106003f20623e110e060001e0130903784d060001b30e06380a07060001f80403110b59060034e401800627090a060001fc0311102034060036dd390609131f060001e01807305146060001f90608162334060001f807062a1138060001e01008073e0189060001bd23100f0a05060003b2010503b6201c03110a060003bc010503b0201c031104060001f80711102001b4060001f80403111001d4060001f804032120050101f80403113001b4060003b8010503c0201c030904060001fe0109182001ae060001f00e01091801ce060001f00e010938050101f00e01212001ae060001c020100f040201e0100e01090186060001f804031130050101f8040321040201f80711102034060001f80711102036060001fc0201212001ba060001fe01020401fc032120407a060001f80601111056060001f806011130050101f8060121040201fe0111102036060001c0300e01040201c020100f040201c0201e030301e0100e010906060001f00c0321040201fc03020401f00f091820050101f00c0309382c060001f00c0309184c060001fc0311102001b4060001c0380601110186060001fe010918202e0600,534) else (0x1e0031507030e0188070034af019f025b060674070032ad04b03c03040332ad04b0390609131f070002d7010502d3201c03090192060003bf201c03110a060003c5201c0311040600,73))) else (0,0)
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
theorem u13State19 : ∃ b : Nat → Nat, b = (fun i => if i<5144 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State18) i else (Classical.choose u13Fresh19) (i-5144)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<4 then (if page<2 then (if page<1 then (0x1807c030c0c092735080001c03f0c0c090f514008005c01fe0e050a604041080033cb1e055b071d3d1f080033b20a113f0a3902070133b20a11073803424c080001e718030609020c41080002b0019f1e231f050416080001cf0809071803024408000a19370a16101051080031e901e024040830406008002d34af01fc0201202c2f080001f30c030607181930080033e960280206012f20080001fc0303060324113c080001807f05091012113e08000180403c03030924050800018037182f0105032f080001c1021d100f0a7710080001e0110e0301380c05080001c0011f10010e05018c080001cf0810090f033e0188080002a1201807050307018a080001f807140d20030c01a9080001d92010010d01090188080001bd061d1e010908018e080001e70c0804031e602808001a200a0e0a03ed045d0800019f30082107030e0188080034af019b620203061361080002b4040c040b033e0188080034af01807c030306185c08004f7c042d0309380c080001c0010e121e0c05070001f00f0309152030070012402808091749070001f00f0505172030070001e901ff0e1a080e4107000a143c03063c060131fc0801d9104a454c070001e31b0106380a018707000d1a4010043c41070001b7281d03117034070001c01718090714050700019f1829031c030196070032a502920f4b202051070001b70c0c111f080191070034a6080a363904780700028c050a60023e41070001fc03040e36397c0700019f10321e0403019f10311f0403019f102030030905070001bb051718101101880700019f210f300309050700019f21231507110188070001af141d100f0908070001e0031c03050901880700019f210f141c080191070001e10f0807053c08070001e0100f0207380e070001f90602081a1d3a070034af019b045d060674070001f80706023c0c290700,684) else (0x5b32e7018060071d0c012f200a0001fc040715251f070a70180a0031d05708043c3021081b050a0006030b0a0a0730221e600a0014070719100708090101870a0002c62e1001090503066a1e0a0030a601c03f0c152f310f20110a002f32a501b708021f1008034d0a0035ec236b05090204380c050a00070302130c051818080203040e0a09081b1540600a0007030e10080703020c380a0060019f08091116210705140a0033d11860071110081818200a0032de250a4030222f0f0c090130d801bf10111f050c014a050a001b1a070e030607030e01880a0004030e030409083040600a0002c00c0309170d0f03424c0a000f05041820100f050401880a005930fb01e01807030f530c280a002d32cf027e60021016291b0a001f090b111c06060331600a0007140d0f140c031e60280a003f0507051007030e48400a0032e901800182020202040430200a002d2d31ce5708040195011a050a000708062a05040f0960400a00010504081201112b080201050c1201110922217e0a0031a001801f2222150f0c0509000c040f2c0305040501880900029908201007080901080102861b011f100f03070187090031a0018708020e21172120090001b1100807300805050187090001c708181107031d21018809001b010619100f03070187090031a001c11f180106080c050900339d150a09083f31144c090001b532ed04120a0191013e11090034a203080a5a2020044d0900019f1e231f09050a690801061f1d090206026e1e090001910e110908310d32600900027e6002100d09070232fa027e60021016291b0900150a03112d0f31144c09002ffe03b60c022d023e023d090031be7110204f08031419090001f00f0907121f012f080001f1082017030509018808000299082017070107018a080001f80106120f200f29080033b20a500a16101051080001f00708031f061930080002b006290e010502018a080036da090c0318291f05080001f30c03061b0c1130080001d70a170106053c08080031a001c1161809071405080001e1170106051b21080800083106050305050187080001e0100803042024050800,782)) else (if page<3 then (0x33c1700603183f090b1c080c0c2101041b100033c170063a2014300c071a011f0c0006031008201708090101870a0033c1761b073814041803050901020c21051b110033c2750b103f111f1101020c21200d004c03090315020a03090321020a08020a100008032e06080a3a4d080001cd03090315020d111c020a08020a0e0035c00d0608300106030503060802221b21020a120234b70b02060807290f030e020608140606010e120634a908060d060807290f0310221b21020604110201f80d0d06083001060305030608020608141b21020a080c170002860d0608300106030401034d21021e0f0035f906083001060305030608241b051c020a080c13002d32d5671009371f08031e053c080d0002a0010605030504270504081001a00d001f0908180810070503092848180d00380c1001a704030b2a0c03254d400d0002e92fc203c12b40071d1b210f0c050c0003e04c0304082103090807290c0c00225e700f090109010608024d0c0035ad120a1055132005240c080c0c007007080306031503090f30050c003b0c1d0b13050b020e210a1e0c00043401ac0c04040722070f0a01870c0001b631bf0509131c1408184708390c00021a200a0e01c801af2a20060a0b0102018a02c8200807090708090101870c0007050c10201807050307720b010f13070708210711013f30180c000e11090820110d0109010a021802d8150a05040837080a27600c000c43210804030c031a0403050c002107140c0306010d01090a020804310507030607030e60280c001801c71906011701051351181e0c003a01be0304030b13190a175d410c00028f2d2fef021a200a180382018344050c0001875d31cb01fc060e30401c0606540c00020292019f210f290703050901880b003296020c0a5e02851b0f1140700b002f01b531a03708025e38211b0a01360d2517030e07090714050b007c03090305040c07040c747c030c0c090c140c300b0002ba339d10052d710c110304290b0002922a05070d0f07010a53340b00021a201801c801c03702060a01870b0002d803121c06290f09010b7c0b00050307210e0807031e60280b00070110340d010d01032e0a011f05040820100f03022c600b00011e05041a1f09082e421e0b000c03050403150c140c340a010f050410080705142818700b00190807050c0807031e60280b00030c0c0d080705142818700b000d200807030607030e090210200f03020407050c60280b00011e05040831050408701e0b0002a00807060a0507050f61600b00348c019f15133807030e0c7c0a00328e01cc5d2357100a08024d0a0001a560100c031d100f0c050a00,965) else (0x33c1761b073107030e101817051c200e0033c170061308072906010811033c21021e100033c170061b073814250b0c2101041b0e00060318071917080a0187090033c1700602203814300c071a011f0d0033c170061b0749031c03050901020c21050b10120031a64f4020113f051c07190a004f0603100830010501080901073f051c021e1200,135))) else (0,0)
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
theorem u13State20 : ∃ b : Nat → Nat, b = (fun i => if i<5344 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State19) i else (Classical.choose u13Fresh20) (i-5344)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x29a7a30070931060032bf0c01c5556b0f150c01020c03040a10011a0512002d34ab7d0879040209130f0e221f0d0030d5050f019501853a20110f21030c2101130c10002e328e0b04019524616b030c101101020c2110101200290719070a06080a0187090001cf0c21033810060101980c24616b030c150c03110c2b050e0034b70b1050100f1101020c2110100d00030c061b201f090c7c090034b1060b10370811041b1101020c21200f00030c061b20100f090c7c0a0002cb60040c066b073821011f0b0030f602cb640c060b10020530080b042eba0202ea4f4020113f21200a0030f602cb640c061b07300809052fc202ec4f063a20113f21011f0b0033c1761b50030d0f1101020c2110100e002e8e4602f3211b1c080a691e0a0033c170061b073008070633c170063a2014300c21011f0b0033c1761b50030d0f1101020c210c04100f0030d701c9280f11030408210c0f050c0033c1761b3719030d0f1101020c210c0410100033c170063a201103300c21051b0c0033c170061b201708141c11010204490e0002a1180817080a01870700766e04210801020444050a0001cf120f0801060544080030d701c9280f11070503210c0807050d0033c170061308201708141c11010204490f0033c1761b0749030d0f030e01020c21050b101100,485) else (0,0)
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
theorem u13State21 : ∃ b : Nat → Nat, b = (fun i => if i<5544 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State20) i else (Classical.choose u13Fresh21) (i-5544)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<3842, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank3645) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5576, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5576, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u13State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3909, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank5379) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
