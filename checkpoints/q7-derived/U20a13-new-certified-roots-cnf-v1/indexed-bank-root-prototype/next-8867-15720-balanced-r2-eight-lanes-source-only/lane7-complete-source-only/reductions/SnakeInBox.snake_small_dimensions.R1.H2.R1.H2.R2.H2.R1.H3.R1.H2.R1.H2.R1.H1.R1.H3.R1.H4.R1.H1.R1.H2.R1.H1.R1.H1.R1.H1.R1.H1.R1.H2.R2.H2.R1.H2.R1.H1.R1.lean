import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35ec0b1f18110198060001b40187339b162a181803060b042c11071c14100133a77b162a4404082411040330050d00338902d50e0b140b1818351c043c0c0035ec0b130c180a0e70080201b432fb01bd3506072108070302360c04348f01ca050e0b130c181853070b0335ec0b631d0611121608190a0035ec0b1f181178200700018d0b600106030511060d181c190d000180710b010209380c080032ab03ae060d0b1f5022022d0a0335d9060d0b1f4b05220e10110b0332f202e7060d0b1f4b0503120f2d0711080f0035ec0b1f18111b5d20080030f703942d6b030430290714050b0035ec0b1f18111b0c5120090035ec0b130c18187107190900348b17162a4533290714050a0035ec0b130c1818145d080235ec0b130c1818140c51090235ec0b130c1818140c252c07190c0035de0e0b13040818181455080c080c0e0035ec0b130c1818140c510711080c000a18019d0908050b10030c181831143302171100309a01e01e0604050a691e09000201ea01ff03020c070960400a0035de0e0b130c1818140c510711080d000b0a06030c181831144c0a0035ec0b1305071818140c5107190c0032ad03dd4d030c2404350c03050b0035ec0b1f181108019007001c040d0b4818011f1318150f110d0006031903031928010187090035ec0b130c181108019008005a03972f8102ed07061b070811072267070d04030512000706030811021d18102818480c0030f703942d6b03043029071103050c0035ec0b1f1811081f71080035ec0b1f2908140b224f090035ec0b130c181108130c710a00,580) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<5241 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) i else (Classical.choose u25Fresh1) (i-5241)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x32e703850b1f440c21070e0a1111030d0232f202fa0b1f442d070e1b1404080c0035de0e0b1f01a120060035de0e0b17081917454c090035de0e0b180701a1060135de0e0b1807752c2008001c0205280f09013b4c090035de0e0b1f3170060135de0e0b1f1801892007000b171910070831144c090035de0e0b180718180191080001b45b309c03c12307090f1007011101020c25081c28130035de0e0b180718180189080135de0e0b180718184544080a0035de0e0b1f1819702008001c3801c0019a26200f09071201870b0032af01890f080e22081810090916252408140c11005b31a501e010500116200937110b0002b02c041108070907125f280b00028f30b8038f080e22081810120a0c510d0430b803800f080e220818101216252c0f090305110035de0e0b1807317020080035d97e01050c060110070741080c0035ec0b1f290198050001b434a2162a48080a0c0c02070a04033005100035ec0b17313814230821090001b401b52fde202202cd080e2a194c200b0d1c08100035ec0b1f2978050135ec0b1f2927512007002fc2038427162a1020294f14050b0035ec0b1f291b0c5120080001b45b33c7090d130b040819120401140c162318120301b402eb31b705111e04081912040114040816230f090c0c08160001b434a71143280304081524030c2103050f0035de0e0b1f297820070002e93383432801020c0927210714050d0035de0e0b130c295820080135de0e0b1f294f1415080135ec0b1f290870200700049f2fec2e01b31b033518340b050408100c050708120001b401b532ed162a192b041e3b070b03028f31ec3d433709300f10080c050c0035de0e0b1f290870200800,621) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<5282 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) i else (Classical.choose u25Fresh2) (i-5282)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1e040803020c0710123b0c18280d0001b45b33dd1e04111807120a0408210f0c240c05120001d61e0408110710123b24280b0035ec0b1f182a020c21042c0f110c0001807e010501080a293e090032f202fa0b1f11072a02152d1308140c0e0035ec0b180701a120060002bd308a02bc270907062a1917181148180305100035df0d0b18071917454c09000907061e050709100f07010a01870d0001b531f07d161317091f080a0a0408160b01062029130035ec0b1807180189200700121c0205180709070701440b0132ab03af050d0b180718182a1a4d0c0003f03c3903000b671906011049070035d9324c010908130b0309380c0c00028f33cb121e05071810070112060b010617034d12000f0c03051305070907070101910c0035ec0b1807181815032d090112130b05071810080a0b304c0c0035ec0b1f182d030c061803031821100e0035ec0b1807182c5d070135ec0b1807182c31070235ec0b1807182c161b2c200a0035ec0b1807182c161b2c18080b0035ec0b1807182a025d20090032ca01800d063b07180a070102070108200c411100019d092a09031c110153340a0001b434b86b01020c091b0444050b0035ec0b1807182a02312c200a0035ec0b6304080a071001060e1b18080e0035ec0b180731050235ec0b180718197020080035ec0b1f7404290f09080900028f33d403062a11071007120106121e080d0b181113007c110b60010605140c0b490b0035af7c010b195b060035ec0b18071819291b2408200b0002ae0180130b1001070711071019030403160705082428150035ec0b1f1859040321080f090b0135e6060b1f183012170403180920080e0032e60380060b1f4803082518310b00309c02e45706330807090712081007011704032120130135ec0b1f5028290f09080900,662) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<5325 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2) i else (Classical.choose u25Fresh3) (i-5325)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35ec0b1f180189050135ec0b1f1801810820070002e932f0131f0b410102041218020c210e0302e932f0131f4c010207081f020c11100f0c05110032f202fa0b1f18018108200800061c0608110710123a4d0a0035ec010632f202fa0b1f18385120080001b5308901e7018013330810070809010707030522022104140132b105100708090108201027280c0035ec0b1f1838510f11080032ab3c1802da130b140b48030522143b0e0033b301856b010e0918031d300a0032f202fa0b110e110738510f110b0001807e01090810233b080001b401b532f001121e0408181007120708242d20110036de08090318183005080001b401b532f0131e4d070803212d0c03050c0f00309701d1132a0507050710124718280d0001b45b33c71622081809190a0408242d1b0f0101b434b81f4f0408220248090101b401b532ed162a440408242d0f0c050d0002ae01af4d030408244d080035ec0b1f185d050235ec0b1f1819442c20080001b402eb2ea82002f2131b010204081810071204030825241401121b0102040d04030c09070b070b30170d28120001b45b309c1c200385222010120701060821041c100f0c140101b45b30b8038f16220811071009090b0319142c1b05130001b401b52fde038f161b01020408110710120b032d1c080820150001b401b52fde2b1702cd162a1107030d030e010b031b120e1628160001b45b30b8039213220811071012070403081110042c0f0c05160002e901b631ba3d02132c010303080405010711031106090c0c08170102e933831c020408050c071012080e210424080f050c140035ec0b1f182c31060335ec0b1f182c0c252c0f110a0033dd1605010630123b4c090035ec010a35d9130b1f182a020c252c0f110c00308901ed7a060d1b010905031510070a080102041168140035d9130b1f11072a020c252c0f110d0001b402eb2ea82c02e6131c4008070102040841100f0c05130032f202e7130b10010e11072a020c41100e0235ec0b1f182c0c21042c0f110b0001b45b30e302fa2208031510120703040821042c0f0c051400,765) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<5370 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i else (Classical.choose u25Fresh4) (i-5370)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b45b31fa01cd1622081909060909166c0e0101b45b31fc01cb16220503190f09093b470e0101b43193202202cd162a195f140c1503050705100035ec0b1f1801a9050001b401b5308902e4162a180a06080a0e0822022c1c05120035ec0b18071801a9060035ec0b180718387107002c32c602ed0d2307180a06080a1624044405100035ec0b1f18190190060001b45b30b84201b50198161f0308091801090e010e08240d0b150301b45b32af01ae1f03080919090e01070304082418240c05150001b45b31ab02b21f0413230210072c1821080c100035ec0b1f185d4c060035ec0b130c1819019007005b32af2177161e040809030c0901090e010e0831130301b531d52177162a091801090e010a040821010f0b2411150001e31c02042a180187070031fa01e3222a1816204011090035ec0b13050718190190080035ec0b13050718380a56090a012d31db222e600f023e05041801091d080a1710220d050408170001b531d521018d2a0919090e01070102040809181b2411140035de010532f202ec0e0b1f1801a9070031a401856b0f03021f3c11090035de0e0b1f185d06010b17081810083114080132f202ec0e0b1f1819444c090032f202ec0e0b1f18194424280a0035de0e0b1807185d4c080035ec010435d9130b1f01a120060001b401b5308a02e3090d2a191712022e022d1b05100032f202e7130b1f01a1060135ec0b1f75040235ec0b1f42332c20070001b45b30e402e3162208190f09090806591b05100032f202fa0b1f42332c20080001b45b33dd2208190f09090e086c050d0032f202fa0b1f42025d200800,595) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<5415 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i else (Classical.choose u25Fresh5) (i-5415)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xe0b180718190190070001fe0f0603081f090f2c210c0705330e0233d801fe150b632d07052b0809080c000e0b180718194407010e0b1807181913314c09003201cc0f0603081807090820133133190f0033c61201fe150b632d073008090b0133994501db06018310080403350804080d000b180718191f7107000e0b1f18382103040803070e0b1f1810190f150c070b030e0b1f182c0c2103043809080c005b33cb1c61020c051006060714240c050f0035eb0b6f2107052b0809080a000b180718191f254c0800767a0907090807380903050b000e0b180718102821043b0a020e0b1f18101c0c210403380b0203c10b081718101a020c2104031424090810002fc21c201802ed2a0220251e10100106150c05030c1300150b08171810190f150c073809080e00151317181012164020110a005b33b631630c21070d1c0c080c0c0034a90e0b074019180c0c072918080d000b18071811081f254c09006b07111008071415070d0403050d0035dd0e2307181108140b10154c0c0034e57a082049050032aa01e00c01c0070e0f1407051311081f0907154c12002dca01e00c01c0070e0f0f0c05131702100f09100804032915042dca01e002182e9101990c01c0070e0f0f0c0504081e021f0910080403141507111802318b2a100817120f09100807290c03090310012e9101a501c0070e2a050408100e021f1908071415071405150035eb0b630c2107300809080a0035ec0b1f01c1040035ec0b1f5071050001b401b52fde2b02e4162a190906030503061722020d043705150034bb6f0838500919024d090035ec0b1f754c050035ec0b180701c1050035ec0b18075071060035ec0b180750254c070001b45b30b8038f162a190f0909661c050d00,640) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<5455 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i else (Classical.choose u25Fresh6) (i-5455)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3041110200315071201870a00150308080f08091f110b050721031d1f111100766b030c150c0309142407050c0034b7130f11180711080f050d030c03091421030c130035bf6b03050721030518100f09080d000008070e0b1f1819400702070e0b1f1819132d37190a0033b018070806220818224720070503020708110004029a6e1c061a101d03050c0b0060070e0b1f1819132d0902070e0b1f18191f2137190a0035be18070e033037050b10410711080e0060150b170841240c3007190b0035c610070e032718210c0b10110334081110000008070e0b1f181940044c090033b810070e220818100702091621041c100f050c13000e0b1f1819400444080130f603c10b60030c21043308090b01070e0b1f1819400444080a000858150308080b0408091f110b0507213020120034b70d0609020411180701990a00349115110b6003091a0a0c300309080e0002d415116b03091302051630030903050f00260b651a05020a0f261b0a00070e0b1f181108400803070e0b1f1811081f210444080c0032aa1c019801f803040e031f080920080f10100908044c140032d46e750b130449280830200b005b31cf3001c803042c04110f22260840190f00070e0b1f1819132d04330a02070e0b1f1819130c2137110b0134b70b630c16050533c2750b6003220b3c0309080b000006150b180718190190070072210807050f15070d070a0132bb610f06230718220e2108032d0f0903051100060b1f1830290403380902348a2d531f1110080106290f0b02060b1f182c042904033809080c0033ef766c0204110711071b1f0703050e00339902910f062a181020210906339902910f063b3711100804033d04080e0031a001801f210f29110703050a00,640) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<5499 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) i else (Classical.choose u25Fresh7) (i-5499)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xb1f181940050133aa040401856b010303080907040d500e0032c67c030804018d68121322081829040308090c0c300807160133c2030801f902236b010e090c0c20100f0f0132c6018704018d018d2208182901030308090c101b0908080711160034ca680d0b60012f070234ca680d0b6001230c30200a00150b1f1819400601150b1f18191f2150080032c601870401956010152208181910040308090c0c300818150032aa01a3040285152a0947152b090808040311100032c6018701996010152208181910040b090c0c042c0818140001e31c02043b07018707002eba021a2001d801f8193b2410180b0034f660080d0b171118071108042c0d0234f660150b174904031c0d30200c000b1f1819132d500700040289116b010209183c020a080c0d0034ec12131b07081810121720300f0c050f000b1f1819130c215008000b1f1819130c214808090034d87d1622081107100b110c10150c051328110033cd0401956010080d220818101903210e0433cd0401956010080d2208181019030c150c300f120133cd04019560256b030408090c0c20100c031001151e040818101216251b0917110d0033b810152208181012162128080f050408100034ca680d0b17111807110b2d30200d000007150b1f1819403719080002c901e818113705030504080a00080d0b170850213708110a000202c901e80819083007080363040809071137080c050a000e0b1f18194050070003ae0509050b1f1810095f310b00000860070e0b1f18194050090011150308080c0308093008082803111c0804080c1400,583) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<5545 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i else (Classical.choose u25Fresh8) (i-5545)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1cf120f08010644050800150b180718590602150b1807182930302009000b144f0418110102040524140c0d000f061c1f100f0a01870800150b18071838213020090010050b130507182d7c0900150b1807182c0c210802018831c30189040870151e05071810080a0a0408101113020e0b1f185905020e0b1f1838213020080001a102a11b04110807090f0a0a210f25080c080c1200070e0b1f1838213020090033cd04029a2a023f0406081002020b02071a0c0c041014002d33a001fb01b2211b0c04010306060c002201ce0f0a06060b01021d300b0033cd0401b9611f5b08081101020c10110c0410110032aa01a30401957003040e03271107092f0306071101020c210c14180003040e2a090810243c400a0033cd040195243418070e1f0308110729030c101101022d1010170003aa3304081818093b4d090033cf0e22081817010a3b4c0a0060070e0b1f1829240c09020e0b1807185930200800018831b7019330043c101323280f09010701020c101104460616005b32e7018060010e150c0729200b0035bf0b18280f0908180c0c3007190d00070e0b180718593008010708060b1f182930070524200c0035bf0b60240c070524070d0c0b00070e0b18071838210802070e0b18071838150c30200b0035d615330807090708151b080c0202490f0035d6152a181008153c40090009050b180718101904140c0c042c0e01070e0b1807182c0c21300a01070e0b1807182c0c21042c200c006809050b180718410c0c040e02011b1410016809050b180718410c04080410011b0c081101018701e32faf01eb660810070805040126080a060b02011b140c1600018833805d23280f09011f07113714050e0035d6070e2a11101f1010610a0060150b1807090f290f21300b0160150b1f090f290f150c0729200d000b1f181901900500,675) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<5584 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i else (Classical.choose u25Fresh9) (i-5584)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34f5761e04083011040b091820300d000b130408111f20215009002e8e03da0f300504012640210a000b13040830140c2130200a001b0106290f0505018708000b100f30140c21011f100a010b130408111f140c2130200b0065027a030c090c0c0102111c0c080c0f000b130408111f140c21042c200c0033a6705f65111b070305050c0808180b0c1011014f140032fa23029508051b07031e2008031038350f000b1f1801a904000b1f185950050033a6342c01e50b01030b05040c0716200e211b3512000b1708185950060033b2022e2001aa0e050b1403050c02010507210801021f020c011107021b1c0135b208056c021c030203090102331a0e005b32e663324c0111020e020c01020f07320511000b1f185904020b1f18382130060134f569020c34f561080d1f0b1818150b1011012f200f0034d80678152a1107092004030b06010609090e1031140034f561080d1f0b1818150b1008090d0335b20d0b144f0c21012f09010b130c18593006010b130c1859042c070131fe0187040418454844340c090e170505131814040809070b0a1b11201b002e8c018702ba33080709190e180831280d0034ca680d0b60032d012f09010b1802050b130507185906020b1802060b1305071838213008010b130507183821042c090134b70b6304080918010629200b00,492) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<5629 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9) i else (Classical.choose u25Fresh10) (i-5629)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xb1708210f11030c2130200b00339902a61f4c0f05040c0c014f0b00160b1708410504160b17082120032d30200a0034e51f4c030c150c0324090f0c050d00160b1708210f11032d0902160b1708210f11030c2130200c0034b71f030819080f110f050418024e0e00160b10040b41030c21012f10100d000b1304087105010b1304084405020b13040841032d500800160b1f3110030d2037190a000b1304082150500700019e60080d0b170810110719042c30200f000b13040821232d50080001ea01c00106381110604009000b1304082105040b130408111020032d500a00160b1f3110030d20024e0a000b130408111020032d090234c970061b0f1108081010031c11014f0f0034ae7b10062a4103031e2007350c000b1304085005020b130408212f06020b13040821200f2150090035eb2a11101f10106108000b10030408212007030b100304082118080f21500b006808050b040c0106083908042c30200f003491260b600f0918011f101404080d000b130408440c2107010b130408304150070032d6082c01ad021c04290708454c0c00019f18380907140507000b130408302006020b13040830110f21500900750b1304083011042c044c0b00,449) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<5665 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i else (Classical.choose u25Fresh11) (i-5665)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x80d0b170821050400090d0b17081110203030200a00030c062208300a0b7c09000b1708212005040b1708210f110f2130200a00150b17081020110f21012f07190d0035b20d0b144c0f21011f100a010b170811100f110f2130200b0032bf02a61f4c0f150c01020c1824050d0003040e2a1110243c4009000d0b170811100f110f2130200c00761f5308101101021d2b050b00021a3802d8340b050c1007110147400e000d0b1708111018080f211f11200d00150b17084107293007190a00160b1708212030500800160b17084130302008000b1708442d5006000b12020b2107080707431e220e018f160b12020b09180a02030908032d10221e16000b1708442d30200700039001060806031c0b0c0508140252400f002e319203910608061f030819081f041c11302011002fde3802d801060e03100c0b0c150712474010002e329901e1102d1f2427041c11011f10071108110001e230e501e128010608061b07081908194734070512000106080603271110600901010608062208210f51400a000b170841040400090d0b17082105050b1702080b100708111020032d30200b0034c9610f06220819081010031c1130140c100034c9610f061b070811080810020e031c115011000b1708210f11032d30200a00,473) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<5703 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11) i else (Classical.choose u25Fresh12) (i-5703)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xb1f210f113006020b1f210f110f21302009002fc203af040e2a190f07015d340b0060180705040807052418080b000b130c210f110f2130200a002fbb019c680e0f0f0507210f0a070f0907110705142808150002920b1f052b110711180c240b010b130c11100f110f2109020b130c11100f111810080a020b1f210f11032d07020b1f210f11030c21080233c2750b1305280f110f150c300c012e33c161070e1e050711100f11030c10112711022e33c161070e1e0c11100f11030c10110709170920140031b80738050c100f070326081009400e002e33c16104030e1e0c11100f11030c150c07091709201500160b1f2120300601160b1f3110032d500800160b1f410f150c3f110900160b1f210f113050080032d601e10f504304450700160b1f210f11300702160b1f210f110604160b140b41032d07020b140b41030c210702160b130c11100f11032d30200c0010061e05071108080e0101910b0002ef160b130c210f11030c210b0234b70b1305280f11030408091830200e000b1708715005002eba03c14327101011300708050403050e000b170821505006000b17082150302007002fc2039b1103040e03270910105711101404030512000b17082150102020080031a403843d4327081831072103050c0032c603a51f03081108081f051b11500d0032aa1c38019801d51f0b050c101f0818610e0001f00f06221901b0060032aa1c3802db121f0b211f1010610c000b17084104020b1708212030500700,550) else (0,0)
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
theorem u25State13 : ∃ b : Nat → Nat, b = (fun i => if i<5741 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State12) i else (Classical.choose u25Fresh13) (i-5741)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xb1f7103020b1f02040b130c2150302007002f32a5202f080801910807110807240d01018831fc1c01b003040e1e0c190810090b24080709201b0515000b1f21232d3006012e34a2010608061e050719081012011e03040810202015002e3491266e1e03040807140c09140c0e00010608060d1105071110071b3e400e0002ea31fb431039070807290f0c050c000b1f210f4105020b1f210f142d3020080035dd0e1e050719080f102009580c0035de0d2307192720090830200b0033dd1f0470081b0c2405090032c603a5230719081f20080930200c0003af040e13170c15071201870a0035eb131709180718041c060e0420090f11100033f601141317090810071b231b400d0035dd0e130b0507190807090f200c0535eb130b050709100807090f041c05010b3020120035d6152a0a0215220638400a0032ee0114131709071107590c340c0015130b05070908100759400b0032c603a5230719080f10200809500c0032c602af76230719081f201130200c00358e203d2a19081f1010090807490d0034c961152a213f110720090f110c0032c638028c612307210f10200809500d0032c63802df0e1317210708101010610d000b1f41305005005b32e70180601f090830011f0a000b1f02040b130c21203006010b130c2120270950080034c9610f062a213f11072018110c00760183070908070e2a0903050b0032990289070e2a11103f081009051b140e01339902910f063b37181107201d0c0c000b1f21200f2150070030f101d52803040905131719080709090b1438280305140018026660110707090802054102060e0034ca185d0b60030c02021d073809080e000b1f210f1130500700,620) else (0,0)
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
theorem u25State14 : ∃ b : Nat → Nat, b = (fun i => if i<5783 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State13) i else (Classical.choose u25Fresh14) (i-5783)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35b208050b06020f2009070811032d300f0135b208050b60032d011f100a0135b20d0b06020f190709070811030c210f022c35a9160b1721083f08090a022c35a9080e0b080f21080708300c032c35a90809050b080f21080f0927113020100034b205220918080f434e090035bf0b60030c1011012609200b0035a9090d0b1721083f080534a1090d0b1721080f181808093008180f0034b70b6007180809111609011f0c002c35a9160b1729083708090a0201b434a1080e0b080f2009082710060b3020100001b434a1080e0b080f20090f2010060b300719110034b70310090638090188080034a1080e0b1720090f141c060b012f0e0233e23f080e11110917090f14312c07190f0034a90e11111907090f454c0a002c35a9080e0b1721080837060b300d0134b70b17210808181f060b2010200d000b1f01c1030033e201d7061b07033e270840190b000b1f2101a004000b1f21018004010b1f21275920060035d60f061b0106210824240c2c0f110e000b1f2120030459200800018832e7610f061b0106081908070909070304210c2c140233b8100f061b01060819080709093b0c201b0512000f061b010204081110071247400d00150b1a05410304213807190b00160b1f21018020060033ef6302116b0102041d041c040f290e0002110b1f4107212315140c0b006b0102041107092f090714050c000b1f210f7120060032c603a52a19083f0808510900338802ce0f06130807081011071c1f0201050206022c0609090818002202ce0f06130801090528030e2c201c06090903130130a002ce0f06130801020c11080f072a1c3b0c05120035d510061b070819083f0302030b022c20100035bf2a210f3008085108000b1f71500400,637) else (0,0)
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
theorem u25State15 : ∃ b : Nat → Nat, b = (fun i => if i<5827 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i else (Classical.choose u25Fresh15) (i-5827)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33c1762b40030c1011300f110b0034a1080e03100f090818070871200d0032d601e103100f3008454c09002c35a9090d0b17293f080930200c0002c901a140071d010b0f11100f0c050d0034b703083710110807180602091f110f1110002c35a90908050b17293f09042c35a90908050b1729231c080930200e0034f5766b030408090c0c20100b034007290f050c07090f0c050b0035a9090d030b35a90908050b1720090708300809300e013392018f16220910100f0968200b00,188) else (0,0)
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
theorem u25State16 : ∃ b : Nat → Nat, b = (fun i => if i<5870 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15) i else (Classical.choose u25Fresh16) (i-5870)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 5241) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 41) : (Classical.choose u25State1) (5241+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 5241+i < 5241 := by omega
  simp only [if_neg hn]
  rw [show 5241+i-5241=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 5282) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 43) : (Classical.choose u25State2) (5282+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 5282+i < 5282 := by omega
  simp only [if_neg hn]
  rw [show 5282+i-5282=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 5325) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 45) : (Classical.choose u25State3) (5325+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 5325+i < 5325 := by omega
  simp only [if_neg hn]
  rw [show 5325+i-5325=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 5370) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 45) : (Classical.choose u25State4) (5370+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 5370+i < 5370 := by omega
  simp only [if_neg hn]
  rw [show 5370+i-5370=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 5415) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 40) : (Classical.choose u25State5) (5415+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 5415+i < 5415 := by omega
  simp only [if_neg hn]
  rw [show 5415+i-5415=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 5455) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 44) : (Classical.choose u25State6) (5455+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 5455+i < 5455 := by omega
  simp only [if_neg hn]
  rw [show 5455+i-5455=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 5499) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 46) : (Classical.choose u25State7) (5499+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 5499+i < 5499 := by omega
  simp only [if_neg hn]
  rw [show 5499+i-5499=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 5545) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 39) : (Classical.choose u25State8) (5545+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 5545+i < 5545 := by omega
  simp only [if_neg hn]
  rw [show 5545+i-5545=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 5584) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 45) : (Classical.choose u25State9) (5584+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 5584+i < 5584 := by omega
  simp only [if_neg hn]
  rw [show 5584+i-5584=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 5629) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 36) : (Classical.choose u25State10) (5629+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 5629+i < 5629 := by omega
  simp only [if_neg hn]
  rw [show 5629+i-5629=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 5665) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 38) : (Classical.choose u25State11) (5665+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 5665+i < 5665 := by omega
  simp only [if_neg hn]
  rw [show 5665+i-5665=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 5703) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 38) : (Classical.choose u25State12) (5703+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 5703+i < 5703 := by omega
  simp only [if_neg hn]
  rw [show 5703+i-5703=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited13 (i : Nat) (h : i < 5741) : (Classical.choose u25State13) i = (Classical.choose u25State12) i := by
  rw [Classical.choose_spec u25State13]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt13 (i : Nat) (h : i < 42) : (Classical.choose u25State13) (5741+i) = (Classical.choose u25Fresh13) i := by
  rw [Classical.choose_spec u25State13]
  have hn : ¬ 5741+i < 5741 := by omega
  simp only [if_neg hn]
  rw [show 5741+i-5741=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited14 (i : Nat) (h : i < 5783) : (Classical.choose u25State14) i = (Classical.choose u25State13) i := by
  rw [Classical.choose_spec u25State14]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt14 (i : Nat) (h : i < 44) : (Classical.choose u25State14) (5783+i) = (Classical.choose u25Fresh14) i := by
  rw [Classical.choose_spec u25State14]
  have hn : ¬ 5783+i < 5783 := by omega
  simp only [if_neg hn]
  rw [show 5783+i-5783=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited15 (i : Nat) (h : i < 5827) : (Classical.choose u25State15) i = (Classical.choose u25State14) i := by
  rw [Classical.choose_spec u25State15]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt15 (i : Nat) (h : i < 43) : (Classical.choose u25State15) (5827+i) = (Classical.choose u25Fresh15) i := by
  rw [Classical.choose_spec u25State15]
  have hn : ¬ 5827+i < 5827 := by omega
  simp only [if_neg hn]
  rw [show 5827+i-5827=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited16 (i : Nat) (h : i < 5870) : (Classical.choose u25State16) i = (Classical.choose u25State15) i := by
  rw [Classical.choose_spec u25State16]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt16 (i : Nat) (h : i < 13) : (Classical.choose u25State16) (5870+i) = (Classical.choose u25Fresh16) i := by
  rw [Classical.choose_spec u25State16]
  have hn : ¬ 5870+i < 5870 := by omega
  simp only [if_neg hn]
  rw [show 5870+i-5870=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBank : ∃ b : Nat → Nat, b = (fun i => if i<5241 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) i else if i<5282 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) else if i<5325 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) else if i<5370 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) else if i<5415 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) else if i<5455 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-5415) else if i<5499 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) else if i<5545 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) else if i<5584 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-5545) else if i<5629 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-5584) else if i<5665 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-5629) else if i<5703 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-5665) else if i<5741 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-5703) else if i<5783 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-5741) else if i<5827 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-5783) else if i<5870 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-5827) else (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-5870)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBankEq (i : Nat) (hi : i < 5883) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose u25FlatBank) i := by
  rw [Classical.choose_spec u25FlatBank]
  by_cases h0 : i < 5241
  · simp only [if_pos h0]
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
  by_cases h1 : i < 5282
  · simp only [if_neg h0, if_pos h1]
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
    simpa only [show 5241+(i-5241)=i by omega] using u25FreshAt1 (i-5241) (by omega)
  by_cases h2 : i < 5325
  · simp only [if_neg h0, if_neg h1, if_pos h2]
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
    simpa only [show 5282+(i-5282)=i by omega] using u25FreshAt2 (i-5282) (by omega)
  by_cases h3 : i < 5370
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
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
    simpa only [show 5325+(i-5325)=i by omega] using u25FreshAt3 (i-5325) (by omega)
  by_cases h4 : i < 5415
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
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
    simpa only [show 5370+(i-5370)=i by omega] using u25FreshAt4 (i-5370) (by omega)
  by_cases h5 : i < 5455
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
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
    simpa only [show 5415+(i-5415)=i by omega] using u25FreshAt5 (i-5415) (by omega)
  by_cases h6 : i < 5499
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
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
    simpa only [show 5455+(i-5455)=i by omega] using u25FreshAt6 (i-5455) (by omega)
  by_cases h7 : i < 5545
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    simpa only [show 5499+(i-5499)=i by omega] using u25FreshAt7 (i-5499) (by omega)
  by_cases h8 : i < 5584
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    simpa only [show 5545+(i-5545)=i by omega] using u25FreshAt8 (i-5545) (by omega)
  by_cases h9 : i < 5629
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    simpa only [show 5584+(i-5584)=i by omega] using u25FreshAt9 (i-5584) (by omega)
  by_cases h10 : i < 5665
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    simpa only [show 5629+(i-5629)=i by omega] using u25FreshAt10 (i-5629) (by omega)
  by_cases h11 : i < 5703
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    rw [u25Inherited12 i (by omega)]
    simpa only [show 5665+(i-5665)=i by omega] using u25FreshAt11 (i-5665) (by omega)
  by_cases h12 : i < 5741
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    rw [u25Inherited13 i (by omega)]
    simpa only [show 5703+(i-5703)=i by omega] using u25FreshAt12 (i-5703) (by omega)
  by_cases h13 : i < 5783
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_pos h13]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    rw [u25Inherited14 i (by omega)]
    simpa only [show 5741+(i-5741)=i by omega] using u25FreshAt13 (i-5741) (by omega)
  by_cases h14 : i < 5827
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_pos h14]
    rw [u25Inherited16 i (by omega)]
    rw [u25Inherited15 i (by omega)]
    simpa only [show 5783+(i-5783)=i by omega] using u25FreshAt14 (i-5783) (by omega)
  by_cases h15 : i < 5870
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_pos h15]
    rw [u25Inherited16 i (by omega)]
    simpa only [show 5827+(i-5827)=i by omega] using u25FreshAt15 (i-5827) (by omega)
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]
  simpa only [show 5870+(i-5870)=i by omega] using u25FreshAt16 (i-5870) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5241, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5883, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5883, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5253, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
