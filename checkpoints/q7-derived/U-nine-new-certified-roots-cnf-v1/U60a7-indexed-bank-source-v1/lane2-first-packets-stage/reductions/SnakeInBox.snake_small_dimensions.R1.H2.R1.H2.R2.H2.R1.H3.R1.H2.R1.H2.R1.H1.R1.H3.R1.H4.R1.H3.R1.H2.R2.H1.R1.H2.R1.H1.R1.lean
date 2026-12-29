import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2b65b1f124f05000d5b1c030b2d1507010d5b1c030b1e2414080002b65b1f0a084f06005b1c031227050304571c033905035b0715030b2e0b0914090002b65b1f12410e060035fc5b1f0a081e31070002b60f06461f30032e08000401dc0d0f063e0188070002b90c152e11592806080002c60f06461c0330032e09000282060d2e027a042d080002b65b020502b60d4e1f12033e0e080001896f01b432b9393b06152f09140b0002b60d6a060f051903200e0a0002b65b1f1241010d0700000531b702b65b030331b702b62e2d1b0461070001862ee14802aa0c2e04113316022d200d00028e2ee2103702aa0c072b44162f07190d0030af4401e60c2e04225f040b0d0403050e0002b633281b0461060033e90507541f124f070002b606551b04610600028e2fa94501f12e05431622090407190d0002b6062c291b0461070003d82fa9452401c00d2e040341162b0407190f0035ac0c062c291b04124f090035ac0c06030735ac0c03032c291b041226290b00049d2ff101d0120c030c2311280b161718200f0001ff120c0317182118700900339b02910c064d1836011010190b00420b5b1b04124f07003f030b3968160b1108090001e00d060f3e0188060001f30c091721018e060002b6010502aa0c5b1b0413060102bc31a50c2e5f0501000830af02aa0c32291b04134e090002d301862fa902aa0c062c1118600b150c00,515) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<5525 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) i else (Classical.choose u25Fresh1) (i-5525)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1cd02ce2f2fbf0e01c025230a2818200e060b020409120e140001e33288182020019b1e1a1e330f14130b02042911005931e00c0181202e060001e302e72fb92020019b1e1a0f05094314130b020429120031d402c57a134e050001af3008180601a3060033e20b3954040133e10c7a134e050062186103006218124f040033c133018028040062180c0626290600323018124f05004531f201f801cd3254111c20080a0062180c0646090600062c3018124f060002c862181247080600066218124f05005b1f02015b08176104001e5b1f0859050033ed5b1f61040031a60b6322025406000e6378030033e00d5b1f2839060004ca31a40d63220254070032d80d032b04071b31021b20190c0033e7065b1f61050033e7065b1f2905015b1f0a1f3805002d33e7065b040233ed02591f61050033ed02591f28390600055b1f0958050035fb02591f61050035f50602019f0120190700000435fc0104028e33ee5b1f134e060001ca33ee02591f4c15070035fc0105039732e55b1f133a140700028f2e2eb0038102040c01c90800028f01b401882ec402e0010c018d0802039732e55b1f0c073a14080001e302e82ec402ed018d142119080002b65b1f610400,449) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<5572 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i else (Classical.choose u25Fresh2) (i-5572)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1ff1e7a030102aa1e2456040101d01e7a030101ff01043001cf1e255505013a02aa1e7a040101ff1e250d4805011e39416104001e39412704011e394121063a060002100c1c020d0e023f090135dd1e7a0301000435de1e4337040118063842040135de1905433761060032d04c071e03171e33140f1c042d0d0035de190543370958070035de190543370953050800348c0d034044084c070044048631ad057a05041e21090235de1e04344204102014140a014403d72f31ad050340370901034f0c0102c4384841172007140509002fcc02cf1905062f4521142c0a0035de1905390a3761070033841f19050303290a0a400137200d0035de1e2e0b0a370409272d0a0032a81f1e0303330a400137041c0c0035de190543040335f705380b370c55070035f705380b370c361f08001e0278610400018832e005431126090102550a00049d31da054337090102410c080b00028e318002e107052e4c0a02280d0c0c03050f002fb802fc05431121050c282d0a00018832d90705390a370c292c0a00349505053e37091e3a08007a134e0300349a03776104007a1326280400349a4343490c05000674132628050034997a134e040034997a132529050001b801eb140306037507012d30bb01ac18270c08030103021c48142c0f0034997a132104290600,485) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<5619 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i else (Classical.choose u25Fresh3) (i-5619)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2ba30c102f40d01b20501028e30ed03811b2818480f29090002ba2ffd03a0180d01d3080700349a63780300319902f40d01a210050102bb33b40d019718050204ca31a50d0d021c78070304ca31a50d0d021c37410c03290b0031b201a60c02022506002eb502b04d73310e0227080004ca2fe501c00d2b0730410c09022fe469580d0d0201a0070204ca31b2221030410c070230cd481d041e03018a0329090003a3020e4960050003812201a118040002bb33b40d018d0a180329080004ca2eb10381221041110a07020c090609200f0004ca2eb103812210411b090c0906091b0d0103972fe40381221041241407041907050d0004ca2eb102e41d3340111f08032eb101882c01804d065d4009060a0101b401c00d2e0a690110080104ca31a50d0c03772907022eea01e3650301ac0306012eb102c43d0201820206022eb13a028a300d0c03772c290a0033ed2e030658202c070002bb029031a40d019718030701049d2e2eb002f40d2e5f0702049d2e2eb002f40d2e590625290a0002bc31b12e5f4e050002bb029031a40d018c0b1803080101e131e006331a5f060101e35801e22e2eb03902bb0d06285e0b0c02039701862e2eb07c01f8010c06285e02091b290f00039701862e2eb002f4010c03032804104a02380f01039701862e2edb055801ed0c03033c4a023404151000049d2ede038143490b1b051807050b00049d2e2eb03f3d01ff06060f2057260c0101e25902902eb002f40d0187050b1b0a012e2eb03a028a3001060601872b0a0102bb029031a40d0186060b1803090101e202bb2e2fac028501862c07014403d92fda01ff063b3b2b11290a00319902f40d1571084805080001e3580290030801e35801e22e31a40d0186070501e301b401862e31a4010c2e58060b18030d0101e302ba2e2eb07c0285151d0340020f0626290f00049d2e2fac028503121d031e22020f0647080f00049d2ede7c02856a220b1b1d07050b00028f018801b42eea02ba010c2e58111803290d00039730d034100201c2010c0e203d1803111803240512007a6102007a3928030002c87a61030002c87a590804001e7a610300,785) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<5668 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i else (Classical.choose u25Fresh4) (i-5668)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x49c31da06035201860600049c31da06035245410700018530c301970603171e6218290a00049c31da060301b00501049c31da0603515f2807005f0603019d3b050006033001a804000603306e3a0500000633bb0603306e112907002c01e22fec0201e40d2e052f1325090c03028f2c01e231d20d2e260e2a170f10190d0033b60b2e0b0a1f3f02080233052a410f050132df0603303005022006032b354f2907000603306f3905000603019d1229050006332f400402080601a22019050000040706033f0401070603300f01990600070603300f3069070002e1070603300f0199070002f4070603300f018019080033053b300f2906000286035101870400017901cd033f7128070000020501af02010201ad020163010203604c2c04000286032f0181040101cd555e28040001af0102624d03290400018801862ede02f50606032b26222d30080d0035fc010335ef0d01af0302580d173e0e4c060235ef0d624d0305012c3384300d2e25010e340d0f290c0001e50d173c0101870600583384300d2e0b1a0f14200d0f24050e002d33e00d2e25014207012d30c002f40d0196450600,421) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<5727 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i else (Classical.choose u25Fresh5) (i-5727)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3491018064030034ed060773780500018040013806050c080800018632eb146c1c3a060032c0067a0a021c0600018040300b042103050800018734a601e503000001000235ef0d020135ef080501db0400630e165404003d433464040031e043019803005f06382a510f19070031e0390a3365050031e043020231e0380b6f040131e043343b2905000d3301a8030031db0501db03000004049d31d20d3301a8050031a23d062d1001980600049d31d20d072c5454070035fc331043113f0507000d4202010d321001990400049d32e511200b0d07050800221010019904000d2302050d1a090b0410018118080001c00d1a090b04100199080001c10d2308030d07057c180a000d420202330f782104000301d8020003320201032b0701a604000301b0280300019d01c70830032501990700032902070401032b020501a605000301a73103000301a817190400060301d80300338e0288651b40481820080035f6060301d804002ef20288651b403f0918110f0a00049c31da060301d80500,384) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<5775 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i else (Classical.choose u25Fresh6) (i-5775)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x348d3b43070819011618290a0032c301ff06522051060031ba031c0908010c270e09032f9a02a0031c0908010606352e124e0d0034be0406522051060001cf1c0908030406095a144c0b00021d0908030406093228600b0034b21006522051060034c85208400401432d01b2309d01dc270643181820070c012d01b2309d5c01802706430f0405033c290e003286038b0804018605003703c40414210c03050800029f3d04100a01a3060001cc10091f067b28070031c602f801800539021f1101070721080d002d32930304050810240b0a6f340c0001cd339a0311340b0a174c400a0031af1402d719010204210d2b780b00202e5a201c0d060034e83b10080102044108090033a9202e5a20050233a9202e5a1d031c0d080033a9202e5a1d031c0904090033a9202e5a031a06032c33a9202e04052c33a92017175a0604000b000c7001a02c33a92017173b1f1d031c0d0d007001a02c33a9202404063b1f1d1f05080e005a01cc32d25720280606351f033e04040e007101cc30be02ee06081214110615062018010204201c0d14002f8f02e83403173901190304031d1c06070f0031ee01c02a080a060618602c0a00049d32a2121d2011120601110601070d0001b4070105020218164a700a0003a0010e0907050d2f40600a002d32d2031d0f1107220800028b01f007070105012a1f0900018632da0c01802e050078070504010701062918080b0001e11f09170304031e07080270180d0033da0180063a040032d101ed1d03021a0c050f0900038c0c0820272206000397090c0321170429080002fe31fe06045a1c0a3e2209001f0c050d2604396008001e0917220610292040090035a06c14086a050036d01b313a040018061c0d40170919080001df1d0303050907690801400818019c241c0305030a0b64340d0001b32fe501c03008030b1a540c06220c002d32ec0819040036bf1f140d033c060201cc02d12d3195060806030d2c10021a0d08019e2e1701b301872d31950608090d2c101c0311040f38041405160034937a020414640600338f03cb1d0b350309080c0900445a02ff2ef202d0060206043945080b28100414051200338f03cb0408110b350309080c0b00,806) else (0x7001e131e20f064a06027033bf040f062327285109007033c30f064a28054c0800348a290f064a28510700348a290f064a2810410800348d3b457e040030eb4803954a28100414290900348a290f064a282928080034c2065220510500,93)) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<5825 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i else (Classical.choose u25Fresh7) (i-5825)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d028d31a21f18084147191f190b00030c090703110a0969090234ee08090712020a1a1147050b0134ee08090712020a1a1147030b0202c8010e0907030e01020a75020c01030c090703020f0a0969050b0134ee0809070210020a1a114a024c0d00349a25091a1147510700029001b33294030408090703020d0c1a11190f100f034e1400349a25091a1147044d080002bc01e131d9021c442e031f16190b00029001b33294030408090703020d0c1a11190f020e0f03140103ad31ba031507040d010c53220b0103c33294030408090703020d0c1a11190f020e0b04034e1500349a25091a111f28044d090001e131a237021c2b1f28034e0a00348c0e25091a1147510800348c0e25091a1147054c090034c20672030134c2010434bc06062a040234bc06061b0f4806017033d20203348d3506725105004430a748019001e80709070615151a062b024c1000710105442d339c35067251070071339d210c070616040c0420090f151f2d100071339c35062b470601348e1c18030331af03930672040131af0393020431af02dc370662105107002d30eb01e4019f1030190106113f290c0031af02e00d26066210070133c82610064a250351080002fc67401029050001cc31ab220201e4180d5322024c0b0034c2064b2751050034ee1118030a163d244c09007133d1064b2751060001cd33a111180706160439370c140c0131a24202112b370907191f190b0034b30f0672040134b30f064a285106007133d71b2f2810142d080034b30f061a3028510700348b24040f063b2860080034b30f064a040334b30f061b2f050334ae050f064a28114008007133d71b4017190b2d080034c84a10402905007033c30f064a2811400800,632) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<5898 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i else (Classical.choose u25Fresh8) (i-5898)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bc01873294030c1009150b031c0b06091f0f0303ad31ba1f0c060c2a390f034e0b0034c84a2408180804170802080b0002d131c9220c1a3108100f034e0b0034c84a2408180804220709007033aa2509165c044d0800019f210102041c160619090003c32fb01c02fc1e0c291113040418082d0e00020602021001a43802050502010409070508573513002d30df01c0380f04100560340a0070339e0c2509165c044d0900338f03f308182d050232b7481002fc1e59070a3c03050b004433ca0c130f0309165c09024433ca0c130f03091604580a024433c703110e0f0c0e070104100c034431e701e003110e0f0c0b030701090b48044d1100348e1f01040a0c070403110b44040419072d11004433ca0c130f0c165c0434190b0002b5300c020109782c08004430ea02e00c130f0c165c04340b01018731c87803110b030509010c0b030503090b110906191216100f191a0031bd1c040e0c0704031110461a340d0044018732c003050c0e0e010c0f07142910123519120001e103050c0b030e010c0906071439124e100034e703040810112304102910600c00348e0c10030f0c1604391f0a06348e0c10030f0c0e050201045803060f110f191200030408102c08041071280a00348b03110e0f0c1501050f48042014190f0031ec7a06063a17190b04090102d131ba03110b11010c0e083d071b25290f0034c815065704180814190900349a2e2b47510500030c10030e030a160d40600b00349a2e2b470402349a2e2b281f05060130c31002cb0408210d09321822024c0d007133a90204348c010570339c0e2e2b4751070070339c0e2e163c20054c090070339c0e2e2b28081751090070339c0e2e2b47044d0800349a2e1a1147510600349a2e1a114705060101cc2ffb03a304080913080a770a01349a101e1a1147050701349a0907140a2b4702034c0a00,684) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<5952 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i else (Classical.choose u25Fresh9) (i-5952)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3ad2ede02eb100211010a2a29100f0c022ede02dc010e100211010a131018181f054c10007033aa02047031cd01dd2204037031cd01dd051d0c725108000e050d10020a134022024c0b007030bf02de0d051d0c7219380a004401872fe402de120c010f01020a1a10110f2d140f2913007030bf02eb081a0c7251080044018732d40c130a2a1a06110a060c140e01348f1c1d4a110a0d193809000f03021c030a371c244c0a007030be018f01dd220c7251080011010f0305051308081818244c0d007033aa220c3a3851070032a32801c3142615060f3810054c0c007033aa130f0c7206017033aa130f04047030f3381c01d50e220c363c0a017033aa130f0c370437080131e302a7020e2e72060170339d0d130f0c370437510a0070339e0c082615261017103a170c00029031f101f81b2d17060b0d03203e0c007033aa10120c7251070032f701fe0110020f01023e1f700b00339901dd10110408339901dd10030e01020a27103e024c0d00018d01de101101020a090a10140401880d007033aa10120c363c5108003601f601070a08080837060201970c000c1012020a363f024c09007033aa10120c52060234e81e1e2a28050270339d0d10120c371b2009017033aa10120c165c51080034f6101101020a161429240a0102b40e030b020f01020a090a0303114d4c10007033aa2e72044d0600010e101101020a163d224e0b007033aa250972044d07007001e12ed6080388080944061908010624042910007033aa1915175b044d0800,559) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<6001 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i else (Classical.choose u25Fresh10) (i-6001)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x298018040070c2c031e20090030ea03a00415250310370803105e0c0001cd33b210150b080365140c10180c00348a3e440608026f070034f306060c04151303342506060708051c18110001cc33a706060c04150b0803590606140c28100034f30c0c0415036c0c08400a00348a112d440608710700348a201e4a79050031af02ec1206080d034007153b290c00349b2d43071960060034a5680d0408650600348e0d2d43071960070034c8010234920103348f03367251050034e608071101e1050034c81a30285105005b31c878031c110d2a190106110812021339110034c84a281938050034c84a0808690500348a3e4a281938060001e41c1101020a75024c09005931bb68781f050c3020010611081216381000349a0103348e0c2e725105005a2fe802d803040d0b09090c15010d4f080f01050b13017a062f111708100c04290a00348e0c2e1a5851060034c84a10204905005a2fe802d803110b150913020104092728080f013913005a2fe802d803110b120c13020104092728080f010534140071339a03110b120c130201040927240705201b0e130003110b120c020c0502010409520e400f0001f732d1152f061110031d0f1b0e0c0031af02df0c2e0402349a240203349a13110a7251060002dc010e21030a13030439244c0c0001f72ef403a43917331908010e19131d0d00349a13020f0a725107001f030e030a23033d144c0a007033aa2e72510500030c10030e030a2340144c0b0070339f0b2e72341d07007030be02ec2e7251060003972d30e701c03c0303011d300b241009140f0001e01807030e33380815090032fa01b11401ac033906010907030a300b280c1d110003ad31c91002110105052a29100f054c0e00,635) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<6044 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i else (Classical.choose u25Fresh11) (i-6044)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31af02fc08154303041861090001cd31da01c001471f590a360900348b0127040c050b1f220f090704140a2e08110034e70107020513060f062a1c0c100409140a36120031af02fc020731af0302f91d4303041829380a00328b02eb11020610051a53020c2a060d0131b202e81915024103041c07020c10041c18100031af0302e819154303040d0b0b020c1003082d110031af1402d0181d4303110b082c0c210d0001e41801806003041107090818380c0031af0302f91d4303041829090231af0302f91d4303041808210c2c0c0031af0302f902091243030418082d0c021e0f0002d90f03160f0601c3070031af0302f91d4303040513290c2c0c0002d90109051904116d020c480b0031af0302e3160b1243030418082d0c200e002fb802e00407040d08030c061a7d140d01328b02e6051102060102121a6130180d0031b202f9010a1243030418082d0c200d00328b018501e611080102121a6130180c0031af0302f91d4303040c0c29380b00349b101d43030418610800348a3e0202348a102e4a79050002bc33aa030e020504120340071802130b05201c12000180600304180c0530200900348a101903124a790700348a101903124a39070101a033d1051306150347180819400c004433cb04021602060312432838011f0e00348a101903122f1b3841090002bc339f060513060312162d030418081d030c2d1200018020430418110f041d200a00713399102e4a0501713399102e2e1c79070002a5041c04031201c3070030da2060203a06031c09080f21200d0001d7190f062a01990600712ffa039f1019154a5c05180a0001e0100811461c045d080034c845027c040001f8040312260401990700348a3e4406790500702ffb03ac030510041503043d06180407020c30120101ca2fa101d40401d70510041503471814052c04181100348a3e44061a5f06002ffb3c0c1002d705101975024c0b00348a3e44061a1f400700348a3e440608710600,721) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<6094 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i else (Classical.choose u25Fresh12) (i-6094)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33e71a01d60f051401070d4301212f0f011f100031ee02a51808080d43011e0938200c002b3740210400029f061a06011401c3070034ab1d43030434ab1d232003041861080031ae6920142c019516110312021908081f11501008130031ee02bd1d232003041861090002a00807190f03050308160858400d0031ee02bd011c43050434ab1d2a1903041861080032c201eb010501020507062a19071150180f0034ab180543040434ab1805024103041861090032983f2602082020113b2d0a0034a308180543050401cb32d20e1d020938070434a30818050340030418610a0001cb2fe302de0e09080801021202480c0401cb2fe302de0e09080801021202093f0908501811000199013c0207020b0d60400a0034ab1d430304100861080031df20601808063a03041811080e0218201000010e0910010e065370090034ab1d43030418060234ab1d43030411070958090034ab1d43030418093820090034ab1d43030418090f49090070018632a42e16141c041809010e28031e0f0034ab1d4303041809020d490a007031ab2401cc010e240a162d18100f1928081000319d01b708201c04110709580a0001c0013c02090b0d6022021c0b000186319d01871a14161419030411070405580f007033aa111d162d031c09391f0b0034ab1d2b180304110709090201e030c3780f2e1615180304110704053a1e10007033aa111d162d031c0207391f0c007001e131c9111d162d031c09580b007133ba1d430304186108004433c803040711020213064328020234011f11007133ba1d4303041808590900452c33ba1d43030418610900452c33a207111706161419031c0b02271518110031a9029e0e19080d620209371f0b007130e91002a91808080d130314110b1c0b02270f0618140031a9029e0e1306080d6d084e0a0045028c31c9111d162d031c09580b0031af02fc1d430304186108004433ee162a220f070207043814080d00,710) else (0,0)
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
theorem u25State13 : ∃ b : Nat → Nat, b = (fun i => if i<6145 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i else (Classical.choose u25Fresh13) (i-6145)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x30d02001a10212271c0703020c331d180e007001e131c2071102060102122a19011e610f0031cd01dd131b24514e070034ab1d43071809580700029f090319156204401d090001ca32e11d4307180958080034ab1d430718050334ab1d43070315093721090001f632a41504152a1a06020f100f41080e0034ab071643071861070034ab1d430710080958080034ab07164307040d0761090034ab07164307040d0728390a0001dd130f0c24514e070031ea02c102097033bb0209705a32e107164307040d0728390c0001ca582f8c02dd03090313020d0c0b381220100a142013002d30eb02946807025e040d0b0d0710390e0001ca582f8c02dd03090313020d0c0b03351220101e201300348b0f1118050b38010a0d07092413210f0034ab1706430718060134ab17064307021661080034ab010831ae02fd17064307041428390a0001ca32c10c080c0710060b0b2d011e21400f004433e707100643011e055c0a0031ae02dd0f110710060b380117072d0c0e0134ab0710061b28011e39280a0034ab1706430710080701349b101d0304349a11080f0643071861090031ee02bd08080d43071848190a0031cf6c630c111d4307180309550c007031d201d811080102122a1108071803461810007131d101d81108080d2a11080718610d00442d31d101d120152a11092207023408180f007131d101d81108080d07077130fd2d1c083401a7110808010c2a11080718134e1300049d2fc4061a023c0198030507110404080d2a110801210802250f0404181b0032ca02a520080d441e025f0900349a11080f062b18071809017133d71b101807030e07610a0002aa061a06011401c3070032b701f408151b1018071107033125080e0031ee02ac11080f062b180718610b0003ee5a2fb108080501c9030c1101070102050d2b18011e045d1600,675) else (0,0)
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
theorem u25State14 : ∃ b : Nat → Nat, b = (fun i => if i<6195 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State13) i else (Classical.choose u25Fresh14) (i-6195)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1e35a01e02ede02dc24080c0c07150304051b181110060a07090117180134b5020c055b07041045080a0001cb32e8080d4a182839080002d12fe40a01f4040c050c1806200b0302d12fe40a01f410050c021c041c18035e0e002d2ec501b001b70920010215071170180d0034c2010501ca32f8064a18283907004402dc030c280602090f0960400c0034c84505186105007031cd01cf1e1e4615070a0e41080c0034b41445051861060034b41445051829060101ca32fe4a18181138070002d131f745051861060034b5132f17041809040c10380b0002d131f72a1b051861070032da01804003430218031d090001cd31da01c0016620401029090034c84604180a1f38070001f00e010c24514e07007031cd01f008060d242618053c200c0034931709011423010619021d41031d0e00018731d3018006063403430218200b0002d131e40e052a1b051861090002d131e40e052a1b051828390a0001cd339a011e09031d1f11480a021c180e00349e0e4f180859060002d131e4020c0545051828390a0002d131e1162a1b051861080034b50211460418092038090002d131e4020c050b3a0518091f0b0134b5020c050b192105180207031c390e00029401cf14040c0c2029080032fc3072020c480304020f010f0848080f0002d131f72520051861070002d131e4020c054a021609044c080c0034e7010e1308060d0b1f38021f0a171f0f0002d131e2152520051861080002d131ba0f10050404110b1b0419021d09180a0234130031ea02a10f100504150b1b040415031c09180c14201300592f9a02a0011e0504081818030411480c1c100104170c120b1b041170180a001b0b13260420180859090002d131f725200504146108000404170b1323030438020b350c0130c218480180120603041107112709011f0f0002d131e31425051b0518080134b403112303041b05050902348c0e190103114a0302130a01349b18041123071b070302d131e30212252005070234c84208030234ab1d43071861060033b4331a3e0198030c150401070d230304051401212f0f010718180001f0030c121001804f0700705b32c30c1207010212241f07180445181000,798) else (0,0)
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
theorem u25State15 : ∃ b : Nat → Nat, b = (fun i => if i<6242 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i else (Classical.choose u25Fresh15) (i-6242)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x7133a91c122624110f08014433f2124304044433f212271c07140c59090001a033c7021d0c050d24032319070c0201a031d1360a100e040194021d021705070802130303202020391700338701e00e1109030530013f600b0034b303122302021c07050f382d0c001e220189180400349a1c124a10040c59080031b37701f0091003124a09042404440d00338701e00f0907090312233010600c004433f212430705054433f21243010611030c21380b000c13050403050d095a600a007033c402124305077033c402122b18010611030c21380d0070018632bd0102050d2308190611031c3118100002d02ef302ec040f064a142d09017001e131de040102124301061130380d0034c84a1861040034c84a180958050034c2064a1861050034c2064a18085906007133d74a186105007133d74a180958060032fb03dc0711030418110f290a00019401f008070601c306007131d101f101144a186108005f61011e200918011f090031da01c0035409030459063a0a0034c801047033d84a120661060034c84a18283905004433e60802145b011e3112060b0002bc5a32c1031c110d2320010611030413054108120034c84a18121639060034ba0e4a1861050001cb32f00d4a182839070002bd01e031ba031f080e1001021501092e100810060a10031508170001cb32f00d2f1b18283908007031cd01f00802040d24261841031d0d0001cb32f00d250a1b1828390900,530) else (0,0)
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
theorem u25State16 : ∃ b : Nat → Nat, b = (fun i => if i<6299 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15) i else (Classical.choose u25Fresh16) (i-6299)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x49d31d9020b112b1f2003182206160d0031c302d71d11250223140c21380b0034c823071907110f59080034e70a15050401070d2307391812360e000a15030601070d2340600a007133d7020771339c3b23071907110f590a004501b22fcc2702a40c1d112604041c5a11060810002702a10305070d08081b19030439600e0001cd339a1f0a03040d230106200b0334e70f100b021123271907590b0030a20201b90502132302051170180c0034c84307110f20390700349e025b201049060001cd30d202c8011e0901070d230304201927391000339a011e0d040d230106201907590d0001a033c7040b100d114a1907200b01329f17145501c8220601070d0d16022519180f1101348e3a4307110f2039080001cd31d201cb1c0d040d2723190741180d0032c602a1020a32c65901c8030c100d114a190720390d002d33f1025b2059060005170901070d23013f600a0032c65901c8030c100d112624190720390e0034b61243030334b612271c0720590700329b01ff05294a1069070001ca32ec12271c07200701339f01e7110d2228120e59090002a9031904031227040198090034ae010734ad010812271c072059090002a630f901f80d4a120e40190900339e01c91f0903050d273c600a0001ca01862ff301c92107142704180304120b030c4d110001ca01862ff301c92107142b18090802d02ef303851b280304120b030c301d0d0034ad010812271c072002570a0001cb32e30812271c072059090002d130a201c010051a090a3a140c0b0401f72fe302b20e0217100524091d120b050f020a1f050c0c150003973094360601f0010e1308060d2408170304120b0302110a3c1700039730ea080601c91e0a070d2426120e3c1d0f0002b92fb801f51e24262010490900450186309f042d2801ea0108124307203c1d0f0001a24e010e2153101d01020701370e0e0031d201f80d4a120e4019080034b61243071405024533ea07050d272311030c590b00,721) else (0,0)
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
theorem u25State17 : ∃ b : Nat → Nat, b = (fun i => if i<6341 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State16) i else (Classical.choose u25Fresh17) (i-6341)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x348c2703122a19073049090032aa0289152a190779070032aa0289152a19070574080001cd018730d301c0014b1b204003360b007031cd01dd1312092437030d010e490d0032aa0289152a0514070574090001cd31da2801980127380106051b4003360e0031ea02a326031223011f07111f490c0032aa0289020632aa01e227152a19073148090001cb309f02a2072003122a24750a0032aa01f01903122a201069090032aa028904112a190779080032aa028904112a19071168090002a830ff01c001371001175808400b00039731a801b709150c1e1c04050c03051c0b21181100440c7020180722030c030d010205074910007133c4020c054303047909005a32d272026c030d08070202450c0032aa01e42504112a190779090001cd018730d301c0035d274020190a007031cf0c01c327020c052320070809680e007031cf0c01c33505160d2007080911021c39100032aa01e42504112a190709700a0001cd018730d301c0530409600c340a0032aa01e42504112a190709480a0131ea611810019b11140c04050b0803041020040d10010221070528190001e0010f010205030449090001de30f40180601001020550090034b5020804055b100256090034b502114301061130380900329b01f30c2e4a1069070032aa02890103112a190779090032aa02890103112a190711680a0032cb0c01b71e0b0c050d041504190711120f0201ca318101c31e0b0c050d16271110021d390f00318101c0035d2719270237090032aa01ea1f0103112a190711680b0001e4210420031503040301960a0032aa01e2270103112a1907790a00329b01ff032b4a1069070034c843072059050003ad2fda01e01f0901070d23400a0101c90f09070915091a3010600b00349a0914112b1f09171110380b0035930c052b1f201148080031c302d71d112228202138090034c843020434c8232007110f59070002a3329f063a10110f211f11080b00349a1d1123081f021e21380a00,724) else (0,0)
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
theorem u25State18 : ∃ b : Nat → Nat, b = (fun i => if i<6391 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State17) i else (Classical.choose u25Fresh18) (i-6391)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34c82a1907112345070001d7090f0f0105034f080034c82a190711163919080034c82a1907110365070036be190304050f0504231c08150c0034c82a190730050134c82a1907121e49070034b502115b100f4107014433f102115b1f043d08090034c8250519073148070033a701c00123080c05230304200217180f391000705b2fe8018c0c01c222192604190711680e0032cb01fd260419071120080232cb01c13705261d0711130d1f290c00329b02ad2a1907102148080034ac1c2604190731291f090034ac1c071f0419071021480a00329b01ff121c4a050231df02bb2e0b0f210f0702349a120319071c03091b10690b0002f00c2708040903040199090002a732c00f1519160d0304200420550d0034ac1c260419071120291f0a0003090315200f0d030901940a0034ac1c26041907050c20291f0b0034e70123080c050c02080d030420310f3910007003802d2ede02dc0123031111170304190711080b05080f2b0e170034ae1a2604190731070134c82a190304100d0f05480a0034b315020434b304112a190779070001cb309302c5091c240619070919022d280e0034b304112a190711680800358f080d25020351480800348c2704112a1907116809007031db01e815052005190304110310550e007031db01e8150520051907050f101c20190f007133c204112a19071168090001cd31da01c0016620402019090071339d2504112a190711680a0034b3152a19073006017033c708095b0c040f0801348c27152a190730490800,560) else (0,0)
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
theorem u25State19 : ∃ b : Nat → Nat, b = (fun i => if i<6442 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i else (Classical.choose u25Fresh19) (i-6442)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34e703110b05050304040923081f14051b0c3912005933c708672045060001cd31da01c0033a23081f40390a00140b05030203040409233b051b0d0131fa01e01014055e200701349e0208670f1145070034e7030c10140a2b1f190a1d390c0034c8010634bf010702d131ee09430106043045090001cd339a0309081019160d081f4020190e0034ae110943010604304509007001e1020d01ca018731e60809161523190413181004190f0002d031be0c100d0809162d04140408042b05281100348e0c100d080916151804140408042b051018120034c843010604301c29080034c8430106340d38070034b612162d010634070134b612162d0106052f45090034b612162d010634070234b612162d01060430080234b612162d010609070334b612162d010605042b1d0a0134ea0c1015090f07151f090b200c11280f0032fd010501cd33d70f1c1f403907003493080409670f1145080034b6080a162d01060908680a0001cd030908100712161501980a0034b60909162d0106092b1d230b0134b6090405162d010634400a01348e09080b08040d050b0b4501273b050f0034c84301060403348e29114307102445080032cb01ec0c05160d2007312024040c000c100d0809532b0b1223050b0001af1021100e010946080034c82a1907040134c82a19020579060034c82a1901063544070034c82a19071168060034c82a1907111a4e070034c82a19071116520700,530) else (0,0)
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
theorem u25State20 : ∃ b : Nat → Nat, b = (fun i => if i<6485 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State19) i else (Classical.choose u25Fresh20) (i-6485)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d80f091f0602090b040930432d0d0034c8232007340508070102a332a5232007340d070134c206020c1520073405080a0132cf78011e110706232003041101070820100134c84307121e1138070034c206020c1520073405080a0232cf78011e1107062320030411010708201f19120001f807140d130d38070001b25b31a218011e110d23083808130d0302a332a5232007340d1f1909007133d74307344506007133d7430205403907000f28080c0804096018280a0033a601c1011e0c050d0707080d0b0233a601c11f0408050d2340600a0034c843010634450600,222) else (0,0)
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
theorem u25State21 : ∃ b : Nat → Nat, b = (fun i => if i<6529 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State20) i else (Classical.choose u25Fresh21) (i-6529)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 5525) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 47) : (Classical.choose u25State1) (5525+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 5525+i < 5525 := by omega
  simp only [if_neg hn]
  rw [show 5525+i-5525=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 5572) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 47) : (Classical.choose u25State2) (5572+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 5572+i < 5572 := by omega
  simp only [if_neg hn]
  rw [show 5572+i-5572=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 5619) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 49) : (Classical.choose u25State3) (5619+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 5619+i < 5619 := by omega
  simp only [if_neg hn]
  rw [show 5619+i-5619=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 5668) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 59) : (Classical.choose u25State4) (5668+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 5668+i < 5668 := by omega
  simp only [if_neg hn]
  rw [show 5668+i-5668=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 5727) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 48) : (Classical.choose u25State5) (5727+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 5727+i < 5727 := by omega
  simp only [if_neg hn]
  rw [show 5727+i-5727=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 5775) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 50) : (Classical.choose u25State6) (5775+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 5775+i < 5775 := by omega
  simp only [if_neg hn]
  rw [show 5775+i-5775=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 5825) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 73) : (Classical.choose u25State7) (5825+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 5825+i < 5825 := by omega
  simp only [if_neg hn]
  rw [show 5825+i-5825=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 5898) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 54) : (Classical.choose u25State8) (5898+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 5898+i < 5898 := by omega
  simp only [if_neg hn]
  rw [show 5898+i-5898=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 5952) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 49) : (Classical.choose u25State9) (5952+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 5952+i < 5952 := by omega
  simp only [if_neg hn]
  rw [show 5952+i-5952=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 6001) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 43) : (Classical.choose u25State10) (6001+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 6001+i < 6001 := by omega
  simp only [if_neg hn]
  rw [show 6001+i-6001=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 6044) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 50) : (Classical.choose u25State11) (6044+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 6044+i < 6044 := by omega
  simp only [if_neg hn]
  rw [show 6044+i-6044=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 6094) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 51) : (Classical.choose u25State12) (6094+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 6094+i < 6094 := by omega
  simp only [if_neg hn]
  rw [show 6094+i-6094=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited13 (i : Nat) (h : i < 6145) : (Classical.choose u25State13) i = (Classical.choose u25State12) i := by
  rw [Classical.choose_spec u25State13]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt13 (i : Nat) (h : i < 50) : (Classical.choose u25State13) (6145+i) = (Classical.choose u25Fresh13) i := by
  rw [Classical.choose_spec u25State13]
  have hn : ¬ 6145+i < 6145 := by omega
  simp only [if_neg hn]
  rw [show 6145+i-6145=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited14 (i : Nat) (h : i < 6195) : (Classical.choose u25State14) i = (Classical.choose u25State13) i := by
  rw [Classical.choose_spec u25State14]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt14 (i : Nat) (h : i < 47) : (Classical.choose u25State14) (6195+i) = (Classical.choose u25Fresh14) i := by
  rw [Classical.choose_spec u25State14]
  have hn : ¬ 6195+i < 6195 := by omega
  simp only [if_neg hn]
  rw [show 6195+i-6195=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited15 (i : Nat) (h : i < 6242) : (Classical.choose u25State15) i = (Classical.choose u25State14) i := by
  rw [Classical.choose_spec u25State15]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt15 (i : Nat) (h : i < 57) : (Classical.choose u25State15) (6242+i) = (Classical.choose u25Fresh15) i := by
  rw [Classical.choose_spec u25State15]
  have hn : ¬ 6242+i < 6242 := by omega
  simp only [if_neg hn]
  rw [show 6242+i-6242=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited16 (i : Nat) (h : i < 6299) : (Classical.choose u25State16) i = (Classical.choose u25State15) i := by
  rw [Classical.choose_spec u25State16]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt16 (i : Nat) (h : i < 42) : (Classical.choose u25State16) (6299+i) = (Classical.choose u25Fresh16) i := by
  rw [Classical.choose_spec u25State16]
  have hn : ¬ 6299+i < 6299 := by omega
  simp only [if_neg hn]
  rw [show 6299+i-6299=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited17 (i : Nat) (h : i < 6341) : (Classical.choose u25State17) i = (Classical.choose u25State16) i := by
  rw [Classical.choose_spec u25State17]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt17 (i : Nat) (h : i < 50) : (Classical.choose u25State17) (6341+i) = (Classical.choose u25Fresh17) i := by
  rw [Classical.choose_spec u25State17]
  have hn : ¬ 6341+i < 6341 := by omega
  simp only [if_neg hn]
  rw [show 6341+i-6341=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited18 (i : Nat) (h : i < 6391) : (Classical.choose u25State18) i = (Classical.choose u25State17) i := by
  rw [Classical.choose_spec u25State18]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt18 (i : Nat) (h : i < 51) : (Classical.choose u25State18) (6391+i) = (Classical.choose u25Fresh18) i := by
  rw [Classical.choose_spec u25State18]
  have hn : ¬ 6391+i < 6391 := by omega
  simp only [if_neg hn]
  rw [show 6391+i-6391=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited19 (i : Nat) (h : i < 6442) : (Classical.choose u25State19) i = (Classical.choose u25State18) i := by
  rw [Classical.choose_spec u25State19]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt19 (i : Nat) (h : i < 43) : (Classical.choose u25State19) (6442+i) = (Classical.choose u25Fresh19) i := by
  rw [Classical.choose_spec u25State19]
  have hn : ¬ 6442+i < 6442 := by omega
  simp only [if_neg hn]
  rw [show 6442+i-6442=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited20 (i : Nat) (h : i < 6485) : (Classical.choose u25State20) i = (Classical.choose u25State19) i := by
  rw [Classical.choose_spec u25State20]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt20 (i : Nat) (h : i < 44) : (Classical.choose u25State20) (6485+i) = (Classical.choose u25Fresh20) i := by
  rw [Classical.choose_spec u25State20]
  have hn : ¬ 6485+i < 6485 := by omega
  simp only [if_neg hn]
  rw [show 6485+i-6485=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited21 (i : Nat) (h : i < 6529) : (Classical.choose u25State21) i = (Classical.choose u25State20) i := by
  rw [Classical.choose_spec u25State21]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt21 (i : Nat) (h : i < 17) : (Classical.choose u25State21) (6529+i) = (Classical.choose u25Fresh21) i := by
  rw [Classical.choose_spec u25State21]
  have hn : ¬ 6529+i < 6529 := by omega
  simp only [if_neg hn]
  rw [show 6529+i-6529=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60GatherRef : ∃ b : Nat → Nat, b = (fun i => (0xaca564eb25591ac8563eb1d58dac6562eb15589ac4561eb0d585ac2560eb05581ac055feafd57dabe55eeaf5579abc55deaed575aba55ceae5571ab855beadd56dab655aead5569ab4559eacd565ab2558eac5561ab0557eabd55daae556eab5559aac555eaad555aaa554eaa5551aa8553ea9d54daa6552ea95549aa4551ea8d545aa2550ea85541aa054fea7d53da9e54eea75539a9c54dea6d535a9a54cea65531a9854bea5d52da9654aea55529a94549ea4d525a92548ea45521a90547ea3d51da8e546ea35519a8c545ea2d515a8a544ea25511a88543ea1d50da86542ea15509a84541ea0d505a82540ea05501a8053fe9fd4fda7e53ee9f54f9a7c53de9ed4f5a7a53ce9e54f1a7853be9dd4eda7653ae9d54e9a74539e9cd4e5a72538e9c54e1a70537e9bd4dda6e536e9b54d9a6c535e9ad4d5a6a534e9a54d1a68533e99d4cda66532e9954c8a63d31a98b4c4a61d30a9834c0a5fd2fa97b4bca5dd2ea9734b8a5bd2da96b4b4a59d2ca9634b0a57d2ba95b4aca55d2aa9534a8a53d29a94b4a4a51d28a9434a0a4fd27a93b49ca4dd26a933498a4bd25a92b494a49d24a923490a47d23a91b48ca45d22a913488a43d21a90b484a41d20a903480a3fd1fa8fb47ca3dd1ea8f3478a3bd1da8eb474a39d1ca8e3470a37d1ba8db46ca35d1aa8d3468a33d19a8cb464a31d18a8c3460a2fd17a8bb45ca2dd16a8b3458a2bd15a8ab454a29d14a8a3450a27d13a89b44ca25d12a893448a23d11a88b444a21d10a883440a1fd0fa87b43ca1dd0ea873438a1bd0da86b434a19d0ca863430a17d0ba85b42ca15d0aa853428a13d09a84b424a11d08a843420a0fd07a83b41ca0dd06a833418a0bd05a82b414a09d04a823410a07d03a81b40ca05d02a813408a03d01a80b404a01d00a8034009ffcffa7fb3fc9fdcfea7f33f89fbcfda7eb3f49f9cfca7e33f09f7cfba7db3ec9f5cfaa7d33e89f3cf9a7cb3e49f1cf8a7c33e09efcf7a7bb3dc9edcf6a7b33d89ebcf5a7ab3d49e9cf4a7a33d09e7cf3a79b3cc9e5cf2a7933c89e3cf1a78b3c49e1cf0a7833c09dfcefa77b3bc9ddceea7733b89dbceda76b3b49d9ceca7633b09d7ceba75b3ac9d5ceaa7533a89d3ce9a74b3a49d1ce8a7433a09cfce7a73b39c9cdce6a7333989cbce5a72b3949c9ce4a7233909c7ce3a71b38c9c5ce2a7133889c3ce1a70b3849c1ce0a7033809bfcdfa6fb37c9bdcdea6f33789bbcdda6eb3749b9cdca6e33709b7cdba6db36c9b5cdaa6d33689b3cd9a6cb364b5d4d8e6c53619b04d7e6bd35d9ae4d6e6b53599ac4d5ef7b3569aacd526a73529a8cd4269f34e9a6cd3269734ab5cccde66d33599a4cce6653319984cbe65d32d9964cae6553299944c9e64d3259924c8e6453219904c7e63d31d98e4c6e63531998c4c5e62d31598a4c4e6253119884c3e61b30c985cc2a613308983cc1a60b304981cc0a60330097fcbfa5fb2fc97dcbea5f32f897bcbda5eb2f4979cbca5e32f0977cbba5db2ec975cbaa5d32e8973cb9a5cb2e4971cb8a5c32e096f4b765b92db96d4b665b12d796b4b565a92d39694b465a12cf9674b365972ca964cb2258f2c6962cb125872c19604afe57d2bd95e4aee5752b995c4ade56d2b595a4ace5652b19584abe55d2ad9564aae5552a99544a9e54d2a5951ca8a5432a094fca7a53b29c94dca6a53329894bca5a52b294949ca4a523290947ca3a51b28c945ca2a513288943ca1a50b284941ca0a50328093fc9f64f927b93d49e64f127793b49d64e9273938e0db05f270bedc9be4dd26d93649ae4d5269bf949a24cf8aa93349964c926393149864c125f92f49764b925b92d49664b125792b49524a7252928c94249f24e926c93249724a924c92248f246922c912487242920c90247f23e91ec8f247723a91cc8e246f23691ac8d2467232918c8c245f22e916c8b2457229914489e44d225912488e445221910487e43d21d90e486e43521990c485e42d21590a484e425211908483e41d20d906482e415209904481e40d205902480e40520190047fe3fd1fd8fe47ee3f51f98fc47de3ed1f58fa47ce3e51f18f847be3dd1ed8f647ae3d51e98f4479e3cd1e58f2478e3c51e18f0477e3bd1dd8ee476e3b51d98ec475e3ad1d58ea474e3a51d18e8473e39d1cd8e6472e3951c98e4471e38d1c58e2470e3851c18e046fe37d1bd8de46ee3751b98dc46de36d1b58da46ce3651b18d846be35d1ad8d646ae3551a98d4469e34d1a58d2468e3451a18d0467e33d19d8ce466e3351998cc465e32d1958ca464e3251918c8463e31d18d8c6462e3151898c4461e30d1858c2460e3051818c045fe2fd17d8be45ee2f51798bc45de2ed1758ba45ce2e51718b845be2dd16d8b645ae2d51698b4459e2cd1658b2458e2c51618b0457e2bd15d8ae456e2b51598ac455e2ad1558aa454e2a51518a8453e29d14d8a6452e2951498a4451e28d1458a2450e2851418a044fe27d13d89e44ee27513989c44de26d13589a44ce26513189844be25d12d89644ae255129894449e24d125892448e245121890447e23d11d88e446e23511988c445e22d11588a444e225111b79c442bdb10f887443621910b883c41a20b104881c40a20310087fc3fa1fb0fc87dc3ea1f30f887bc3da1eb0f4879c3ca1e30f0877c3ba1db0ec875c3aa1d30e887343961c90e387143821bf0de86ec3721b70da86cc3621af0d686ac3521a70d2868c34219f0ce866c3321970ca864c32218f0c6862c3121850c186042fe17d0bd85e42ee1750b985c42de16d0b585a42ce1650b185842be15d0ad85642ae1550a9854429e14d0a5852428e1450a1850427e13d09d84e426e13509984c425efb309684ac252127698849424612108f847423611908b84542261110878434216109083841420610107f83f41f60f907b83d41e60f107783b41d60e907383941c60e106fbeac1bb28106d83641ae0d5069834419b2c7065832418e0c5061c6c41820bf05e82ec1720b705a82cc1620af05682ac1520a7052828c14209f04e826c13209704a824c12208f046822c112087042820c10207f03ebbec0f607903b81d40e607103781b40d606903381940c606102f81740b605902b81540a60510278134097207024811c08a04302080fc07a03b01c80dc06a03301880bc05a02b014809c04a023010807c03a01b00c805c02a013008803c01a00b004801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff07f7bfb9fdafec7f5e4f5fd4fe97f43f99fcafe47f1bf89fc2fe07efbf79fbafdc7edbf69fb2fd87ebbf59faafd47e9bf49fa2fd07e7bf39f9afcc7e5bf29f92fc87e3bf19f8afc47e1bf09f82fc07dfbef9f7afbc7ddbee9f72fb87dbbed9f6afb47d9bec9f62fb07d7beb9f5afac7d5bea9f52fa87d3be99f4afa47d1be89f42fa07cfbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f22f907c7be39f1af8c7c5be29f12f887c3be19f0af847c1be05f00f7f7bf3df5ef8f7b7bd3de5ef0f777bb3dd5ee8f737b93dc5ee0f6f7b73db5ed8f6b7b53da5ed0f677b33d95ec8f637b13d85ec0f5f7af3d75eb8f5b7ad3d65eb0f577ab3d55ea8f537a93d45ea0f4e7a6bd31e96f4a7a4bd21e8ef467a23d0de84f417a03cfde7cf3d79e3cede74f3979c3cdde6cf3579a3ccde64f317983cbde5cf2d7963cade54f297943c9de4cf257923c8de44f217903c7de3cf1d78e3c6de34f1978c3c5de2cf1578a3c4de24f117883c3de1cf0d7863c2de14f097843c1de0cf057823c0de04f017803bfddfcefd77e3beddf4ef977c3bdddecef577a3bcdde4ef17783bbdddceed7763baddd4ee97743b9ddccee57723b8ddc4edf76f3b75db8edb76d3b65db0ed776b3b55da8ed37693b45da0ecf7673b35d98ecb7653b25d90ec77633b15d88ec37613b05d80ebf75f3af5d78ebb75d3ae5d70eb775b3ad5d68eb37593ac5d5eeae756bab1d56eaa754baa1d4eea6752ba91d46ea2750ba81d3ee9e74eba6dd34e9974c3a5dd2ce9574a3a4dd24e917483a3dd1ce8d7463a2dd14e897443a1dd0ce857423a0edeae82740ba01cfee7e73eb9f1cf6e7a73cb9e1ceee7673ab9d1ce6e72738b9c1cdee6e736b9b1cd6e6ab8239a5cd0e677333995cc8e637315f59cc2e60bf46569cbee5e72eb971cb6e5a72cdafdcb0e5772a394dca4e517285bb9c9ce4d726392dc94e49724391dc8ce45722390dc84e4172038fdc7ce3d71e38edc74e3971c38ddc6ce3571a38cdc64e3171838bdc5ce2d71638adc54e29714389dc4ce25712388dc44e21710387dc3ce1d70e386dc34e1970c385dc2ce1570a384dc24e11708383dc1ce0d706382dc14e09704381dc0ce05702606dc06e0170037fdbfd6dc6feb7f1bf6dfa6fcb7e1beedf66fab7d1be6df26f8b7c1bdedee6f6b7b1bd6dea6f4b7a1bcede66f2b791bc6de16f0377dbbcddd6ee376dbb4dd96ec375dbacdd56ea374dba4dd16e8373db9cdcd6e6372db94dc96e4371db8cdc56e2370db84dc16e036fdb7cdbd6de36edb74db96dc36ddb6cdb56da36cdb64db16d836bdb5cdab6d536a5b50da76d33691b46da26d0b681b3ed9e6ceb671b36d9a6ccb661b2ed966cab651b26d92b673645b20d8fc8564071b7943c8f6509b1cd8d6c6362ef72d8a6c4b621b0ed866c2b60db04d816c035fdafcd7d6be35edaf4d796bc35ddaecd756ba35cdae4d716b835bdadcd6d6b635adad4d696b4359daccd656b2358dac4d616b0357dabcd5d6ae356dab4d596ac355daacd55be13551aa6d526a8b541a9ed4e6a6b531a976c06a55b11a8ed466a2350da84d416a034fda7cd3d69e34eda74d3969c34dda6cd34699b4c9a62d30697b4b9a5ad2c695b4a9a52d28693b499a4ad24691b489a42d2068fb479a3ad1c68db469a32d1868bb459a2ad1468962c5a1ed0d686342da0ed06682b411a06d02680b4019fecfe67eb3f19f4cf967c33dd9eccf5c5bb3d19e765067933c59e0cef67733b59d8ceb67533a6db6ce8673b3999cace4671b38b1ff8f2cc133859c0cdf66f33759b8cdb66d3366e9d98366c335f17f8df66b33571a8cd36693346da18ee666b331996cca664dc41990cc7b7d331998acc4661b30af86cc166032ff1758fe65eb2f1976cba65cb2e196ecb665ab2d1966cb265832bd95ccad65632ad954ca9654329d94cca5652328d944ca1650327d93cc9d64e326d934c9964c325d92d84764ab2531c1900649b249922c90647b23991b87f64663b1916c8a644b22190ec86642b211906c82640e031900c7f63f31f58f8c7b63d31e58f0c7663ab1d18e6c7163831bd8dcc6d63631ad8d4c6963331958c8c6363131858c0c5f62f31758b8c5b62d31658aec5662ab1518a6c51628313d89cc4d626312d894c49624311d88cc45621b10af80c4162030fd87cc3d61e30ed874c3961c30dd86cc3561a30cd864c3161830bd85cc2d61630ad854c29614309d84cc24611b089842c2060fb079838c1b60d3065830c1760b3055828c13c86b049822c10607b03b0c6c0d606302d814c09604301d80cc05602300d804c016002ffd7fcbfd5fe2fed7f4bf95fc2fdd7ed9535fa2fcd7e4bf15f82fbd7dabec5f5afa97d2be85f3af997cabe2c2fe15310cbe15f02f7d7bcbdd5ee2f6d7b4bd95ec2f5d7acbd55ea2f4d7a4bd15e82f3d79cbcd5e62f25790bc75e32f11786bc25e0af0177ebbe5deaef1776bbab99aee57717745dbaed9768bb35d92ec5760baf5d75bf975b8045d5aea9752ba85d3ae9974aba45d1ae89742ba05cfae7973ab9c5cd2e65730b975cb2e55728b935c92e45720b8f5c72e35718b8b5c52e25710b875c32e15708b835c12e05700b7f5bf2df6e84b7c5bdade96f2b785bbadd96eab715b82dbd6dcb6d5b62dad6d4b695b42d9d6ccb655b22d8d6c4b615b02d7d6bcb5d5ae2d6d6b4b595ac2d5d6acb555aa2d4d6a4b515a82d3d69cb4d5a62d2d694b485a3ad1968ab445a1ad09682b4059facf5676b3ab8c5e9eeef79059c2cdd66cb3559a2ccef457a45992cc5660b2d5962cad654b295942c9ef6eb26592ddf2f02b22590dd2d640b1f58f2c75638b1b58d2c65630b1758b2c55628b135892c45620b0f5872c31616b0a584dec160eb06582ac11606b02580ac015ff8e9c652bf95faafcc95abed5f4af957c2bdd5ecaf557a2bcd5e4af15782bbd5dcaedc872bb15d79335752ba55d0ae75732b971f8ae4571ab895c2ae056fab795baadc56dab695b2ad856bab595aaad4569ab495a2ad0567ab3959aacc565ab29592ac8563ab1958aac4cadab09583986cc0e5fd580abf55f2af5578abb55d2ae5570ab755b2ad5568ab35592ac5560aaf5572ab5558aab5552aa5550aa75532a95548aa3c8baa89542aa054faa7953aa9c54daa69532a9854baa5952aa94549aa49522a90547aa3951aa8c545aa29512a88543aa1950aa84541aa09500a7f53f29f54f8a7b53d29e54f0a7753b29d54e8a7353929b94daa6c535a9a94d2a68533a9994caa64531a9894c2a6052fa9794baa5c52da9694b2a5852ba9594aaa54529a9494a2a50527a93949aa4cc0f292d494a49524291d48ca45522290d484a415205bbd47ea3e51ea8f1474a3951c28dd46ca3551a28cd464a31b67a8c145ea2e516a8b2f58a2b515646ef8ea29514289d44ca25512288d444a21510287d43ca1d50e286d434a1950c285d42ca1550a284d424a11508283d41ca0d506282d414a09504281d40ca05502280d404a0150027fd3fc9fd4fe27ed3f49f94fc27dd3ec9f54fa27cd3e49f14f827bd3d69ea4f4a7a13ce9e64f2a7913c69e24f0a7813be9de4eea7713b69da4eca75d3ac9d54ea274d3a49d14e8273d39a9cc4e5a7293929c84e3a71938a9c44e127053809bf4df26f53789bb4dd26e53709b74db26d53689b34d926c53609af4d726b53569aa4d4a6a134e9a64d2268d3449a14d0267d33c99d4ce266d3349994cba65932a9944c9a6493229904c7a63931a98c4c5a6293129884c3a61930a9844c1a6093036cd4c025fd2fc97d4be25ed2f49794bc25dd2ec9754ba25cd2e49714b825bd2dd6bd4b625a12ce9664b2a592daa9614b0257f14e95e4aea5712b695acb3659d2b29584aba5592aa9544a9a5492a29504a7a53b2f494d4a6252d2949494a4251d28c9454a2250d2849414a024fd27c93d49e642d27693ac59a4e71ea93849ba4d926a934499a4cb31a92e496e3f731f98949624ad255990494a4a124e926492a491246922490a48123e91e48ea47123691948c245d22c91548a244d224911488243d21c90d486242d214909484241d20c905482240d20490148023feffe8fe47ea3f11f68fa47ca3e11ee8f647aa3d11e68f2478a3c11de8ee476a3b11d68ea474a3a11ce8e6472a3911c68e2470a3811be8de46ea3711b68da46ca3611ae8d646aa3511a68d2468a33d19c8cd466232d1956f0464db2d1908c746323111868c2b6523051808bf45f22f51788bb45d22e51708b745b22d51688b345922c51608af45722b6ece8ac455a2a91528a8453a29914a8a4451a2891428a044fa27913a89c44da269132898c88a25d12c89544a224d124891448223d11c88d446222d114889444221d10c885442220d10488144021fd0fc87d43e21ed0f487943c21dd0ec87543a21cd0e487143821bd0dc86d43621ad0d4869434219d0cc865432218d0c4861430217d0bc85d42e216d0b485942c215d0ac85542a214d0a4851428213d09c84d426212d094849424211d08c845422210d08484142020fd07c83d41e20ed07483941c20dd06c83541a20cd0656d8418a0c105e82e416a0b105682a414a0a104e826412a091046822410a08103e81e40ea07103681a40ca06102c81540a204d022810407a03901a80c405a029012808403a01900a80340120050007ff3ff1ff4ff87fb3fd1fe4ff07f73fb1fd4fe87f33f91fc4fe07ef3f71fb4fd87eb3f51fa4fd07e73f31f94fc99913f19f88fc27e03ef9f78fba7dc3ed9f68fb27d83eb9f58faa7d43e99f48fa27d03e79f38f9a7cc3e59f28f907c73e29f0cf847c13e01efcf7c7bc3dd9ee8f727b83db9ed8f6a7b43d99ec8f627b03d79eb8f5a7ac3d59ea8f527a83d39e98f4a7a43d19e88f4375d3d01e7cf3c79d3ce1e6cf347993cc1e5edbc7963ca9e50f267923c89e40f1e78e3c69e30f1678a3c49e20f0e7863c29e10f067823c09e00efe77e3be9df0ef677a3bc9de0eee7763ba9dd0ee67723b89dc0ede76e3b69db0ed676a3b49da0ece7663b29d90ec67623b09d80ebe75eb859d74eb96f83ad9d68eb2758b8f1d5ceac7553aa1d4cea47513a81d3ce9a74c3a59d28e927483a39d18e8a7443a19d08e8274039f9cf8e7a73cc3c9cece7473939c1cdce6c73539a1cc8e6272f3975c6f11072b3951ca4e507273931c94e487233911c80e3f8ab38f1c74e3871b38d1c64e3071738b1c54e287123889c40e1e70e3869c30e176f73851c24e107073831c14e087033811c06da470037f9bf4df97b237ddd48df46f937c1bdcdec6f43799bc8de26f03779bb4dd86eb3751ba4dd06e7b791b98dca6e4baa1b8cdc46e136f9b78dba6dc36d9b68db26d836b9b58daa6d43699b44da06cf3669b30d966ca3649b20d8e6c63629b10d866c23609b00d7e6be35e9af0d746b935c1adcd6c6b535a6610d666b23589ac0d5e6ae3569ab0d566aa3549a9cd4c6a53521a8cd446a134f1a74d3869b34d1a64d3069734a9a50d266913481a3cd1c68d3461a2cd146893441a1cd0c6853421a0cd0468134019fccfc67d33e19eccf467933c19dccec67533a19ccce467133819bccdc66d33619accd4669334199cccc665332198ccc4661330197ccbc65d32e196ccb465932c195ccac65532a194cca4651328193cc9c64d326192cc94649324191cc8c645322190cc8464132018fcc7c63d31e18ecc7463931c18dcc6c63531a18ccc6463131818bcc5c62d31618acc54629314189cc4c6243119888c4262030f9878c3a61b30d1864c3061730b1854c286133091844c2060f3071834c1860b3051820c0e6063029810c066023009800bfe5fe2fe97f0bf65fa2fc97e0bee5f62fa97d0be65f22f897c0bde5ee2f697b2da36d32f597a8bd25e7b6d1798bca5e42f1db24bc45e12efe0c0bbc5dd2ee176cbb45d92ec175cbac5d52ea174cba45d12e81738b9a5cc2e59728b925c82e39718b8a5c42e19708b825c02df96f8b7a5bc2dd96e8b725b82db96d8b6a5b42d996cafca5b12d816bcb5c5ac2d596a8b525a82d39698b4b7dabe69692fbc5a32d11684b4059f2cf1674b3859b2cd1664b318832cb9658b2a5942c99648b225902c79638b1858b2c51624b105872c31614b085832c116070205802bf95f8afa57c2bd95e8af36d92bc15dcaec5752ba15ccae45712b815bcadc56d2b615acad45692b4159cacc5652b2158f1505622b09580abe55e2ae9570ab655a2ac9560aae5562aa9550aa65522a89540a9e54e2a69530a9654a2a49520a8e5462a29510a865422a09500a7e53e29e94f0a7653a29c94e0a6e53629a94d0a6653229894c0a5e52ebce94b4a5852b29514a4a5052729314971125242919488a4252028f9478a3a51c28d9468a3251828b9458a2a5132891444a2050f2871434a19812285daf0a125082839418a0a5042819408a0250027f93f89fa4fc27d93e89f24f827b93d89ea4f427993c89e24f027793b89da4ec27593a89d24e827393949c84e327113849c04df26f13749b84db26d13649b04d726b13549a84d3269645725c4d1268133c99c4cd265932899373f264131f3104c626293109864c2260930097e4be25e92f09764ba25c92e096e4b625a92d09664b225892c095e4ae25692ac9544a9254129c94c4a5252128c9444a1b661282d9049d24e126c93449924c125c92c49524a124492048f247123491976a2459228912488243921b17a485242120c90448124011fc8fa47c23d91e88f247823b91d88ea47423991c88e247023791b88da46cc4ae3af0e046b23511a48d046723311948c846323111848c045f22f11748b845b22d1166dac45822b91588aa45422991488a2450227913889a44c2259128892448223911888a444221910888244021f90f887a43c21d90e887243821b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f907883a41c20d906883241820b905882b7cb20a104c824411cb8904081e40e206903081640a204902080e406202901080640220090007fe3fe1fe8ff07f63fa1fc0fdc7ec3f51fa0fcc7e43f11f80fbc7dc3ed1f60fac7d43e91f40f9c7cc3e51f20f8c7c43e11f00f7c7bc3dd1ee0f6c7b43d91ec0f5c7ac3d51ea0f4c7a43d11e80f3c79c3cd1e60f2c7943c91e40f1c78c3c51e20f0c7843c11e00efc77c3bd1de0eec7743b91dc0edc76c3b51da0ecef3c3b21d88ec075e3ae1d68eb07563aa1d40e9c74c3a51d20e8c7443a11d00e7c73c39d1ce0e6c7343991cc0e5c72c3951ca0e4c7243911c80e3c71c38d1c60e2c7143891c40e1c70c3851c20e0c7043811c00dfc6fc37d1be0dec6f43791bc0ddc6ea3741b98dc86e23701b78db86da36c1b58da86d23681b38d986ca3641b18d886c035f1af0d746b835b1ad0d646b03571ab0d546a83531a90d446a034f1a70d3469834b1a48d2068e3461a28d106863421a08d0067e33e19e0cec67433919c0cdc66c33519a5b506663321988cc065e32e1968cb065632a1948ca064e3261928c90646322190deac64031f18f0c7463831b18d0c6463031718b0c546283131890c4462030f1870c3461830b1850c246103071830c146083031810c046002ff17f0bf45f96ed17d8be85f22f817b8bd85ea2f41798bc85e22f01778bb85da2ec1758ba85d22e81738b985ca2e41718b885c22e016f8b785ba2dc16d8b685b22d816b8b585aa2d41698b485a22d01678b3859a2cc1658b285922c81638b1858a2c4b618b0c5842c11600afc57c2bd15e0aec5742b915c0ad856a2b41598ac85602af1570ab45582ab1550aa45502a71530a945482a31510a8454029f14f0a7453829b14d0a6453029714b0a545282931490a4452028f1470a3451828b1450a245102871430a145082831408a004fe27e13e89f04f627a13c89e04ee27613a89d04e627213889c04da26cca689ac4d4269134099c4cc265132098c4c4261130097c4bd6ec12e897329825b12d09644b025712b09544a825312909444a024f127093449824bb788928492248123891848a244121890848224011f88f847a23cb6be3e047423911c08dc46c23511a08cc46423111808b845a22c11588a8452228113889ad7c225112088c444221110087c43c21d10e086c43421910c085c42c21510a0848422210107883841a20c1058828412208103881840b76e102080c40420110007fc3fc1fd0fe07ec3f41f90fc07dc3ec1f50fa07cc3e41f10f807bc3dc1ed0f607ac3d41e9bb607a03ce1e60f287903c61e20f087803be1de0ee87703b61da0ec87603ae1d60ea87503a61d20e8874039e1ce0e6072c3941c90e4071c38c1c50e2070c3841c10e006fc37a1bc0dd86e83721b80db86d836a1b40d906c43601af0d706b43581ab0d506a43501a70d306943481a30d1068434019f0cf067433819b0cd06643301970cb06543281930c9064432018f0c7063431818b0c506243101870c306143081830c1060430017f0bf05f42f817b0bd05e42f01770bb05d42e81730b905c42e016f0b705b42d816b0b505a42d01670b305942c81630b105842c015f0af05742b815b0ad05642b01570ab05542a61520a8854029e14e0a6853029614a0a4852028c1450a2050c2841410a004f827a13c09d84e827213809b84d826a13409984c826213009784b825a12c09584a8252128093849824a124091848824212008f847823a11c08d846823211808b8454228113089044422010f087043421810b0850424210107083041420810308104042000ff07f03f41f80fb07d03e41f00f707b03d41e80f307903c41e00ef07703b41d80eb07503a41d00e707303941c60e207083801be0de06e83701b60da06c83601ae0d606adb1c1a80d306903441a00cf06703341980cb06503241900c706303101860c2060830017e0be05e82ec1740b905c02dc16c0b505a02cc1640b1058583015e0ae05682b01560aa054db181500a705302941480a3051028414009f04f027413809b04d026413009704a8250126092048824011c08d0458228112088043821810a084041820810208003f81f80fa07b03d01e40f007703b01d40e807303901c40e006f03681b00d76a403481a00ce06603281900c606203081800bf76502f0176d7605c02d81680b005702b01540a6052b7a013809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001780b805a02c01580a8052028013809804a024011808804202000f807803a01c00d806803201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000 >>> (13*i)) &&& 8191) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u60BankGather : ∃ b : Nat → Nat, b = (fun i => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State21) ((Classical.choose u60GatherRef) i % 6546)) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<5525, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<6546, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5512, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u60BankGather) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<6841, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 f hf
  have all := h1 f hf
  apply h2 f
  intro i hi
  rw [Classical.choose_spec u60BankGather]
  exact all _ (Nat.mod_lt _ (by decide))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
