import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34aa130925241a1206090f0e03020d0a07131101339e30122f170d02181206090f110205082405120019260302040807050418080b0001b5010e2c018934a21b0c221e0632180e03020d092010002c018934a21b0408221e061b17180e030f091907120001b534a208132e170d32090f11020805091b100133fa3013522d1d11020805240b012c02bf32ec08132e07100d131906090f11020d091b05140034a21b2e1e06322704171f0a00018834a21b04291f065a39090032dc7d32180f0a110e11090034a21b2e1e0632270202171f0b0032e21a01a608132e10070d3227020f290e0034a21b2e1e0632180f0202171f0c0034a21b2e1e0632180f02020d0919070e0001b53281042501f81b0d212432180f02020d0920110034bd040840063218070701b534aa13044e32090f0b0608070919070f0034a21b2e1e0632270202171a0b0132dc01af180f0a10010e0c050a00359815019b200306081020090002a4182d14110193060034a21b0d211e06322702020d091b0d012d2fb96847181910125608070321050e0002a5122f11135d36070001f8071404181101b8070034a21b0d10111e063229020607091b050f0032aa01d0281b0d20254a11080705240d0034bd0408211f0632230402191a0c0132dc01c0160a10010e0903050a0031eb2d0f090706020191080034aa135232090f0b04020f091b050d0033fa3013524a11080705240a002e2402022e091b543f050003d92fb37501af020f310e050c0521112208371000018501da10050a06060193080032e15201ff050c31394204010710200d002e091b540936060030b201a0201611170404053209190c01280624543f05002a0707070302115d360900280624540837060006050a022a0106180c01930a00019d31d8112b060e05110802000531d8132e2454050103db2ee902fd2d060e050b061a03370c0131d8132e241b390601000608132905240502081329051014543f0800,713) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<4677 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) i else (Classical.choose u25Fresh1) (i-4677)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34aa1352322304110a06190a0034a21b2e12050d322b0d0a1f0b0034aa1352323107050506190a0001a7080623090807051c090132d401853b3801061108080034a207142e24050434a207142e170d322b171f0a0035f60180202103030111080131f10d0302a8142e1311322702020d090c0c08110001f91b2e0f03050d5d3609002e32f80d0302a8142e243229020607091808100032f81001e147142e13113229020610200e0001f91b2e070b050d0193080034a21b2e24321813171f09002d34b101932e13111a120618131d190d0034a207142e170d321813171f0b0033842b06070705115d0a2c0a00348901862c06090f0b030a09090f08080e0007140d210e160193070034a207140c22170d32180f04171f0d000c030903151405070c040d01930c0001b433e230100c0f09250e090d32180f0208111f120034bd04292532180b150a06190b005001a807120f0f110f1011080b0034a9140429180d32180b150a06190d0001b433a61024200a102603044e13100906090f0b03030a02030a0f0b051b0001952b013707100f0208090034a21b2e030634a21b1d1124322b070334a21b2e243229021707180a0034a21b1c121e063229020d0a1f0c0034a21b1d11243229021707180b0001b531bc0198042e01d60a1c0d052d180b031c0e050c120001f807140d200f01a9070034a21b0c111107071006322902171f0e005a01b633c6081307020c08110707090d032f091d0302171a160102ea30cf029d08070903090c190707090d2b101d030216010e0c170133c6081307020c08110707090d03101f26030206111a05160001b534a21b0c111107071006322b171f0e004a38070109050001b531bc03d33223031c020c110a0033b610081307020c0811070709030a03550516011708150034a21b2e24321811020d0a07180c002d2d338401f807140d21242c0625040f0a0f0101b5328104253801c01b0d21170d4a0e03020d09011f130004b52f816b01cd042e245803020d0918080e003281042501d0281b0d21244a110208052405100001f80711030d2001b807006b018e3f042e245b020d051c080c0034a21b0c2224321811020d0a07180d0001b434bd0429180d1a090807090f0d04070507150804041500,821) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<4730 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i else (Classical.choose u25Fresh2) (i-4730)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x199081329050f080d5d360a0034a3081003290512050d322b0d0908180f0036d707120e18030e0705040a0103ad30f6140403042505170d13070708122f0920120034a31b0c1d05241a070a01062902360e00038131a208132905170d322b0d0908180e00038131a20810032905170706322b0d09200f0034a31803042505070c04070602110707023838120034a3081003290512050706322b0d290e000199081329050b04080d5d360b0034a30810030c1d051205070621112b0d29100034ab06087278050007142e030707142806170d322b1707180b0035ab07142707170706130347171f0d0007142905170d32290217070b0107142e12050d5d0e10090107142e170d322b0d0a0902048731a803201b04031b0932250105170e020714020a0711032905170d322b0d0a070c01038131a20714042914040d21112315110e0107142e12050d322b0d0a070b0101b732ec0714042a170d3249180b0034bd2e24322b171f070001b534c14e324202041108090034a4020413044e131f23150a0204190e0034a21b2e24322b171f080032d401853b3801060811080001b531bc03c50e32231f0619090031bc02ee13523223150a020408110c0034a21b2e170d322b171f09002d35a91b2905070c040d1a04750c0001b534a2081304180d050e090d32261c0619100001b534a2081304180d050e090d32261c0611081100029032ec0c0a0207180d05070705040d3230151c120034a21b2e170d322704171f0a0001b4328e02941b0418120e090d1307211e1a0719110001b534a21b2e170d322704171f0b0033e24008130418110f090d32081b041a07191100048930e25b042914040d131f23060810200f0034a21b2e170d322b0d0a1f0a0001b534a2081304181213040d32380a06190f00,654) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<4781 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i else (Classical.choose u25Fresh3) (i-4781)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x7142e2421112b170801000a02a007142e2421112b0d0a1f0b005b34a3071407021e0204251220610d001b2e170d322b171f080001f807061b203806001b2905170d21112b171f0a0034a3081329050f080d130e1a221601060f0134a308132905170d130e1a220d0c0302d231ec520308038131a21404030425051704091307071a2f090719130002a008122a050f080d5d360a0002a01a2a050f01070d0193090007142e170d322b171f09002e02200b060e163b2216010b0201b632d2740c09161c25140906190c0007142806242111070401f907080c280624322b0d0a1f0c00140c1c0624211109220d0a060c01028f01fa31da0b151532093807190b0007142e170d20122b17090107142e170d20122b0d0a0a01071402090711032905170d21112b170b011807142e120508055d0e091f0c005b34a307142905170d12202b360c000714020a0711032905170d2108050711032e12050d130e112b0d0a1f0e005b34a3071429050f080d12202b360d001b2e24322b170718080002d231d1071409041c052432251c0f110e001b2e170d322b170718090034be28050a0e0d1a0711610a0001b633b40e0415160225022804280c001b2905170d322b1707180a00018734a41b042505170d1a06123908200e0018032905170d21112b17070b0134a30810030425050e090d210b06410818100003da5b30f608100304180b02040f090d130e11062307311500349201994405070c040d13071209203e0e0035c604091c0414040d131f230608100818100034a31b290513040d1307070b0f38200e0034a3081329050f080d21112b0e100d0134a308132e170d322b0d0908180c007c12094e1a05011229380a0034a30414032704030704191a07020f25060d29120034a30813030a34a30810032905170d322b0d0908180e0036d707120e18030e07080203ad30f61803290513040d1307070812220d09201200,700) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<4824 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i else (Classical.choose u25Fresh4) (i-4824)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x283340040e131f2a070404090b140e005b34a3071103270205071d12200c030711032905170d211131110b01071103290512050d2111270e0d0d01071402080711032905240605071103290512122111380a1f0c0007030203050402280707081501930d000189339a0711032d170e213b09020305050f10110034a30711032e160e211131070a0c015b34a307110327070708151220420d010711032905170d2111380a1f0c0007030e0329050f080d01930a002f34aa020d33370e0e0320030707070a0f0134a20714290524211142090134a207142905242111380a1f0b0031e6490e130e08020403230707070a170f010657120f0802072a0e21080b0033c60711032905242111380a0233c6071103290524211131070a1f0d002f8603a9210e080303032307070705051708100033c6071103290524120f11380a1f0d00339a0711032e070b12150c023405070709201100339a0711032d256a20090900029133a1050c312415420507070504200e0033c607142905170d2111421f0b0002eb33ec300f0a0710010e09080b0033c60714030933c60711032905170d2111380a1f0d0001e230fa02a70f11281107061301180920070e21110102eb33b5373f030707070918080b002d01b633c6071103290512050d32380a1f0f0002bd32ec0711032e12050d13190631070a170811002d01e2339a07142905170d1220421f0d00028f339a07080c2905170d15173007070920100035a90711032e12050d15460807031e080f00339a0711032d180d6a20090a0007030e032e0f03050d01930a000291339a07142905170d32420a010291339a071404080291339a0711032905170d32380a0c0135b2024037031c23031c09010291339a030411032905170d0a040291339a03041103290517070632380a1f0f0002eb32ec03041103290512050d13490e0918081100339a0711032d1807066a20090b0035ab07142905170d1220421f0b0035ab071429050f080d1542050710200e0000061b010607142e24322b171f0800,743) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<4875 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i else (Classical.choose u25Fresh5) (i-4875)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x180329050f153231070a1f0b0031a20102070509030524050f0b0431a2010902030504030524050708080d771c110034a21b29050f153231111f0a00038d010636d7071230070729070002bf32ec1b29050f153231110a011b290524122042070108130522020425122023070e0a1f0e0031a80a0e7d121a0623070e0a0e070a0e0001020c090329040f1601930a00318a770e5c0e0a0f06080131a80a018b2c092007070709010e070a0e00038031a208040f0522020408100d3231070a100107142e0304071429052432421f0800029132c007030e03270205071d2939310e00319028770e131f23070711150a0c0007142905241220070207142e24211142070132f00c060109380c092134020b121f0e0006222015130e0a2a02050710200d000c5d120f116106000711032e242111421f090002bd7032bd0415281f3009080a0132fa1c6006100208221e0409160b08090322020207080920170007030e030734a20711032e242111421f0a002d01b631d601f0041408301d14090f06091a0205061202140101e331d601f0040b0908303001090f06030617030d11031d150033e701f00f0908303001091503061a1e0e0103db2ee901b11801a53c1713131f0938200d000703020a022b060e1601930a0034a20711032e24211131110a0134a20711032e242111380a1f0b00319502f30e010915121008670a00018734a4026915081523020104050c07021d100001e331d601f0040b09381f1101090f062302010913051a140031d601f00f09381f121008670a0033c607030509032806081c02111906380a1f110035ab0711032806081c131f261c051a0e0032ec0711032e24211131070a17080d002d34fc07050a022b0624121709610d00071402070711032905240604071103290512122111420a015b34a307030e03290512040e323009090f010711032905170605071103290512050d2111420b01071103290524211131111f0b00,713) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<4926 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i else (Classical.choose u25Fresh6) (i-4926)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bf01f630f608130524040f0907061303041823070612140135ab17042905170d320802048931a218032905170d1b0903048931a218032905170d021917421f0d00200e41160208111742090201b5358f130102070f0623071806190d00000835ab1b29050f153242080104892fec01cd042e0f070e1307180b0304892fec01cd042e0f070e13070f09300d0201ca318a70070e5c0603200e42070e1b41061209011b29050f080d3242080133bb01f00202040c020109301d131f2307181001180329050f153242080135aa0f09032905170d0230380b022e0187038031a204043c0507100d130712062303040e0a140135ab180329050f1532080235ab180329050f152c06421f0b0002e901cc31fa070e1d0f3006110107180d0035ab180329050f080d2c060a0201e431a302a41b2905170d1d15421f0c006001980703152901170106190b0002a4031805240507100d01930a0002bf32ec180329050f1532420a0101fe0102160623030418090102bf32ec1b2905170d1a18380a1f0c0002ad18281807060193070032d401851a18380a0619080032c0030c0903290507100d02563b0d0003090305042c020307010f0d01930d0035850e571b7805001b2905243231060235ab080f040524040f16131f2307070e021b29050f150504180329052432310702339d0510030524040f080e130712060e053194300c040c4c48100824040f05030e131f230707140218032905170d3231111f0a002d02bd32ef0513052202010314040d1307080a062307180e1117001803290507100d3231111f0b0003150329050707090d5c370b0002eb33872d0f16130712062307070c0235ab1803290524060402be01cb31a21b29050e163231111f0c002f01cb308a2001c00f161307050d062a370e003194300c040c4c2820100824040f0511131f2307071402180329050f153231111f0a00,689) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<4976 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6) i else (Classical.choose u25Fresh7) (i-4976)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bf32eb1c3d151a0f0405230706121f0e0034e20b3d15230604353109005c34ce170a38151a18230707110c0135aa09130528251b172307181f0c0013010a100305170d04080711050b01880c0001b502d231eb2d0f090d130102160b0535aa04050e57050735aa090e42151b11062307180b0135aa090e571b1106230707070a0c0135b2142e243242060135bb0b3d1513010213092307181f0d0034e20b3d15210804353109001b2e243242050134b27c04132d080705040409322302050f022d01e232d945172d080705040d1a182a181f100035ae040e0a4d2c062302050e0a020d012d35b20e572b0106230201040512031d0f00071226030205070709200a0035ab1b2e243242060135af040e042c0e10091a1302032302050f091f120035af040e300e191a1302032302050f09021d110032c4010c04892ebb02e7081328051015322307180d0132f002fe5613050205360618011f0c0001b631f601bb151516020212062a0b2c0d0002ec30cf01f01404032b0a01071516020908043531120035b313052305251b172307181f0c0032ce020189371e07061101020c110c0001b534c24d16160b1e020506080901021d0f001b29052432421f0700030d0f0d040807160b01880a00018834a3180329040f161307070809091a07181f1200018834bb031c11080710061307073a380e0031a208130524040f080e131f230706121f100031e120210712060608318a57202107031523060106110106190f0001f831ba2c040f05030806130712062a06121f110001e61d0f2c041701020c070a0b0032a201902c040807050b061307030f060920381100048931a208130524040f080e131f230706121f11003184065720281823060106110106190e00048931a2180329040f08080613071823070612110135ab0f090329040f1613070e0a231f0e0104b531aa130524040f080e130817230706121f1100318a01800532181217160a090004b531aa0e4111050a090817230205180e0102eb01ca3281080655070611010a011b010718032905170d32420801028f338218040410030524040f090d13071210062d02bd31ee7e08130524040f0907061303160623070612150132a2603030080705040d130712062a180f0135ab0108048931a21b2905170d3208020489010a0189038031a21b2905170d2d05421f0c00,858) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<5024 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State7) i else (Classical.choose u25Fresh8) (i-5024)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bd32f13f02100408010c1301090f29040307040428140001fe01090b2d3e060002eb01ca308a01e10f080d1342070710200d00308a01ae2c0204071101020a3240210d0031d007140524050708080d75021c0d0035ab071429050f080d122031300c00142e240303142e0f15322b3607002c0303181907100f0a090035b2142e24322b36070031d00c0a020a270707080601cb31af16270e05040d5d181e0b00048931bd042914040805131f230e300d0035b2142e0f15050335b20108048931a9142e0f080d322b360a0031d10c0309030425020307100d0201910e00048931a9142e0f08010c322b360b0034a604142e0f080d322b05310b0035b2142e0f15050435b2142e0f080d322b06300a00038131a9142e0f080d322b1e0a0131d7132f0f080d5d1806180a0001c31c20030e1719070035ae04142e0f080d322b06300b0034a604142e0f08010c080302bf32f3142e0f15322b36090002bf33872e0f15131f2b0610200b00000735b2142e242d052b3608003382241616111304080532093a1e0d0035b2142e0f152d050702029133a1142e0f15322b36090001e433e252290466060032ac43182e0f15131f2b06300b0035b2142e2412202b3608002e2432420401318d02a82d0807090d130712062a180d0131ee01992d0f090d1301020405020b0623070612120102bd33b52d0807090d130712062a180d0102bd32ac44172d0f1613071206230707110f012d03da31a1040513052814111a120c0535a9090e42152c062307090235ac02040e571304140106230304181f0f0035ad7c0712260307070709200b002d02bc32bf0455151a120623070e0a0d01142e243242050134e8437e0f040635ab027c040b0a062307180a0135c62e243242050132a260332d0807090d130712062a0d0235aa010b02bf32eb09130528252d080502bf32eb0913052825210c050a040601800e571301020407080402030d0435aa0405130528252d052307180c015c34ce091305282532230707110c0135aa1c0538151a1807042d2f34ce0413295703062307180c0102bf32eb59151a030f06230607120c0135aa170a38151a1206230707110c0135aa1c0538151a13052307180b0132e102c901880e0a231f070135aa1c3d151a0f0405230706121f0d00,832) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<5081 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State8) i else (Classical.choose u25Fresh9) (i-5081)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31d007050a0208290e05040d5c191e0e000c3602040f0504010c01930a00142e0f15320501142e0f1512200601142e0f080d3261070002bd348702081308070f09180e09200d00000807142e0f080d323130090010043d15130e34020507100b0131a201d010180711032d252c30070709200f00071429050f080d3231300a00339a07142d13121319290204080709200f00071429050f080d122031300b0007142e0f080d323114090132820198020514052906110d213b07070902021c120035d707142e0f080d070335d707142e0f08030a3231300b0035b2142e0f153261070032810e7b08100500029034b4322302010306090903040f0a0e0035b2142e0f15323130080002e9019e2ee903bf070e322307191e0b0002e901cc2ebb03bf10053223060810030c0d0204b52ebb03cf051220290807090c030b060e0035b2142e0f080d3261080035aa08143d1532051e0706310b0035aa080f571d15051e0d08290b0035ad020c0b2702050f080d131f2a07300f0031d2021c220205170d75021c0b002fb3029f1e2207170d751e090035ab07142e0f080d326109000103030503092a0403081c01930c0035ab07142905050503db31d007142e0f080d32610a0001b35d34b414021606051e030406310d0003db31d007142e0f080d3238290b0002b32c011d010c020191080002bf32ec071405290f08010c021f083306080c1d120033823101f807110328060701100c050e450f0233822b0601f80601080c2706010701210e033f030437140035ab07142e040635ab071429050f080d32310a0103da31d10714052202050f0305010c134907301100071405220205070808010c01930c0002ea01cb31a207050a2c0204180d13160306230707071f0a150003da31d107142603050f080d131f610d0002ea01cb31a9050a2e0407110d13160306230707071f130101cb30fa2f0f2e040711030a2903300707051a110130fa280c36020408100d2c2f08071f0a0f0003db31d007142e0f080d3231300b0001e402a5308a019803041405240506090305010c13460307042c1600,765) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<5145 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i else (Classical.choose u25Fresh10) (i-5145)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2bf019c31d01b040802bf019c31d0031829050f080d32310c0102bf01ca308a0198030513052202041008010c122029083014002e170d322b050102a41b2f245d05010007000801ca31d01b2e170d322b36090002bf01ca31a21b2e170d32181305310c0036d70321011d02011e1d090033842b060e05115d3608000188038131a21b2e170d322b05310b00000a02bf019c31d01b2e170d322b06300b001b2902061b270205170d322b36090034a31b042302050e090d1a120630310e00018803812ebc038129040f090d1a0711230e300f00000a019c31d01b270205170d322b0a0132ee02013d0618010c5d360a0002a1011a231f0c01930700048931a6170423061404010c190613230e301000000831d01b2e0f080d322b36090001f630f60404122804030b0408010c5d05311000000d01ca308a01a00e2d0510080d2f03230e300e001b2902071b2702050f080d322b360a00000b31d01b2702050f080d322b06300c0001fe011528070f090c5d09011b2702050f03050d322b360b00000c31d01b2702050f03050d322b06300d00019c30b410018c1f23020506050c0d1306081131070902021c16000489308601b72702050f08010c131f2b0610201000308a01ae2c02040711010c3240210c0001e402a5308601a40e0923021c010c131c03230e301100080e0923020407050d0c12200c01142e240302000607142e030407142707170d326108004001a01e221e010c01930800000707142e030507142707170d32313009000714270205170d32610900,566) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<5196 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i else (Classical.choose u25Fresh11) (i-5196)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b5018801f831bd2d080705040d1a12062a1a1d10001f110807050407060193090003da31d404130522060f09010309322302040830120003db31eb2806170d3261080001b502d231eb2b030b03090409161c250b310f0001f630f068130522060f09010606131f053c20110001b502d231d841170d131f05042119011d0e00000e048931aa1305040b0189038031aa0e0a2201051008010c32230737100031d01b2905170d326108002e02fe30d878081824050e05040d1a030f06291a1e130034b07d019b200306081020090003db31d01b2905170d3261090031905b2d0f090d161c230608300c0031d01b29050f080d32610900308a01e0180d6a1f0109080003db31d01b29050f080d32610a0001e402a531a21b29050f080d32092810200e0030b8019803182905170d3240210b00308a01e0180d1a180859080002bf019c31d01b29050f080d32610b00,334) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<5246 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11) i else (Classical.choose u25Fresh12) (i-5246)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 4677) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 53) : (Classical.choose u25State1) (4677+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 4677+i < 4677 := by omega
  simp only [if_neg hn]
  rw [show 4677+i-4677=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 4730) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 51) : (Classical.choose u25State2) (4730+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 4730+i < 4730 := by omega
  simp only [if_neg hn]
  rw [show 4730+i-4730=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 4781) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 43) : (Classical.choose u25State3) (4781+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 4781+i < 4781 := by omega
  simp only [if_neg hn]
  rw [show 4781+i-4781=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 4824) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 51) : (Classical.choose u25State4) (4824+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 4824+i < 4824 := by omega
  simp only [if_neg hn]
  rw [show 4824+i-4824=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 4875) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 51) : (Classical.choose u25State5) (4875+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 4875+i < 4875 := by omega
  simp only [if_neg hn]
  rw [show 4875+i-4875=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 4926) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 50) : (Classical.choose u25State6) (4926+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 4926+i < 4926 := by omega
  simp only [if_neg hn]
  rw [show 4926+i-4926=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 4976) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 48) : (Classical.choose u25State7) (4976+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 4976+i < 4976 := by omega
  simp only [if_neg hn]
  rw [show 4976+i-4976=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 5024) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 57) : (Classical.choose u25State8) (5024+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 5024+i < 5024 := by omega
  simp only [if_neg hn]
  rw [show 5024+i-5024=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 5081) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 64) : (Classical.choose u25State9) (5081+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 5081+i < 5081 := by omega
  simp only [if_neg hn]
  rw [show 5081+i-5081=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 5145) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 51) : (Classical.choose u25State10) (5145+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 5145+i < 5145 := by omega
  simp only [if_neg hn]
  rw [show 5145+i-5145=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 5196) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 50) : (Classical.choose u25State11) (5196+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 5196+i < 5196 := by omega
  simp only [if_neg hn]
  rw [show 5196+i-5196=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 5246) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 22) : (Classical.choose u25State12) (5246+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 5246+i < 5246 := by omega
  simp only [if_neg hn]
  rw [show 5246+i-5246=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBank : ∃ b : Nat → Nat, b = (fun i => if i<4677 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) i else if i<4730 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) else if i<4781 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) else if i<4824 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) else if i<4875 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) else if i<4926 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-4875) else if i<4976 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-4926) else if i<5024 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-4976) else if i<5081 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5024) else if i<5145 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5081) else if i<5196 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-5145) else if i<5246 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-5196) else (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-5246)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBankEq (i : Nat) (hi : i < 5268) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose u25FlatBank) i := by
  rw [Classical.choose_spec u25FlatBank]
  by_cases h0 : i < 4677
  · simp only [if_pos h0]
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
  by_cases h1 : i < 4730
  · simp only [if_neg h0, if_pos h1]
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
    simpa only [show 4677+(i-4677)=i by omega] using u25FreshAt1 (i-4677) (by omega)
  by_cases h2 : i < 4781
  · simp only [if_neg h0, if_neg h1, if_pos h2]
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
    simpa only [show 4730+(i-4730)=i by omega] using u25FreshAt2 (i-4730) (by omega)
  by_cases h3 : i < 4824
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    rw [u25Inherited4 i (by omega)]
    simpa only [show 4781+(i-4781)=i by omega] using u25FreshAt3 (i-4781) (by omega)
  by_cases h4 : i < 4875
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    simpa only [show 4824+(i-4824)=i by omega] using u25FreshAt4 (i-4824) (by omega)
  by_cases h5 : i < 4926
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    simpa only [show 4875+(i-4875)=i by omega] using u25FreshAt5 (i-4875) (by omega)
  by_cases h6 : i < 4976
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    simpa only [show 4926+(i-4926)=i by omega] using u25FreshAt6 (i-4926) (by omega)
  by_cases h7 : i < 5024
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    simpa only [show 4976+(i-4976)=i by omega] using u25FreshAt7 (i-4976) (by omega)
  by_cases h8 : i < 5081
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    simpa only [show 5024+(i-5024)=i by omega] using u25FreshAt8 (i-5024) (by omega)
  by_cases h9 : i < 5145
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    simpa only [show 5081+(i-5081)=i by omega] using u25FreshAt9 (i-5081) (by omega)
  by_cases h10 : i < 5196
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    simpa only [show 5145+(i-5145)=i by omega] using u25FreshAt10 (i-5145) (by omega)
  by_cases h11 : i < 5246
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    rw [u25Inherited12 i (by omega)]
    simpa only [show 5196+(i-5196)=i by omega] using u25FreshAt11 (i-5196) (by omega)
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
  simpa only [show 5246+(i-5246)=i by omega] using u25FreshAt12 (i-5246) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4677, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5268, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5268, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<4753, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
