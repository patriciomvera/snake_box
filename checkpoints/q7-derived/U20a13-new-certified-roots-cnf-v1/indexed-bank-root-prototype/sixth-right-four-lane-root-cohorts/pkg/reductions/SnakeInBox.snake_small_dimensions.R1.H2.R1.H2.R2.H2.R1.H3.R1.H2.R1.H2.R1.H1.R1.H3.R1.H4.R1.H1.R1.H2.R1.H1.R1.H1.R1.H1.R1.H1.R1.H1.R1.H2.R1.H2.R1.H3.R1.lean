import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b432a65e019e0f090307020309070904011308060406020f0f090613020c0c0b0907050c220102e933ae6818061109010605030504080e005b33e607011001c90600018730ab01a701c90f07020a0509070504182117061c0223090106050305041b0134a222060810501f03020c200c03090e0134a2220608101818201f03020403050e0734a2180a06080705041818200f13020c17090205130331fa3a3601a018070901070307061206011709093521170907050c081a0031221e01b00e0107020a020c0102070204120618093b4c160034a2180a0608070504181808180f13020c17090205050c08170030d12501e018070901070307061206181a06014717090205050c02061a0030f601f80711030d180180071010190c005b32a901c001030d2e1107691e0b0034a222020e34a2180a060810501f03020c200c055b34a2180307060810180f3d030b0207051709010b03090817000e0107020a02040801020405041818080117244c140034a2180a06081050180703020c20010b030908120033e501a61a231c030e1202020a10580d00028f30d1252c01cc0e0307010b04080102070204180f1101150a0710050c0b07050504010e0902062500338501f80a040a106639040c290b0034a21803070608101838180a020705170901070403090816003381042c3401980e0d09040803181c12150b06090c170c291600241c01b00f09030904080304050418180818241201018731cd3601ba01050837110139024c0d0031d601c018271101470c34090034a222060810501f03020c2001060503091001019f18380907050c080800,595) else (0,0)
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
theorem u13State1 : ∃ b : Nat → Nat, b = (fun i => if i<4131 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank7231) i else (Classical.choose u13Fresh1) (i-4131)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34a2220608020e501014070517090c030306110101b531fd0402b80b020408020509182f2d07050f0503090705080408190001ef080210080304053d01870a0034a2220e106f03020c200c03090c0134a222060810184812020403051007090c0c08120031ba018c3434041404102c281007050b110305110034a2220e10501f03020c200c03090d012d01872eea3a02e0270407030b0a023d39021e05090f05040816000107010b020c010203010302784c0e00019f212f0907050c070134a2180a05091018382202070517090c030911012f2d2c018732a3341c280f090a0b0f2f2d2c018732a3341c370c07050907031e1a400204030d0f051c081900220495101019050034a2180a0509070504180f0942020c400f0000145a34a2180a05091018382202070517090106050309140101b430f703eb431114041410020a04010605080411015a34a218030705091018382202070517090106050309150132e7049828070907050305040a01328102a1021632815301ce0f09030705091018380919020705110832a801fc2103010c0409592717090106050309110102e930f401fc02221a6404181709010605030504110132810183019e0f02070307020309101838091902070517090106050309081b00,467) else (0,0)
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
theorem u13State2 : ∃ b : Nat → Nat, b = (fun i => if i<4159 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State1) i else (Classical.choose u13Fresh2) (i-4159)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e92fc403ea64010b100b0c090c0305040e0134a2220608105022020c18080c03090e0132ac312201b5190e08020a0e0102075402061a300f05041501348a182206081050220809348a182206081050180a090901b5348a18220608105022020c180807050309110131c6019030281028012f181808070505070f0134a222060810502202080418080c030908100003a1200c0418080c030903050b00348a1822060810060c348a182206080c0450220208041808070503090813005a01b501b52e8e3a03860c040208010224221706222a1806140034a2071b06080c044808150d0204081808010602030804160130f803aa2206080c041739170b020804071907050309140134a22206080c041739170b020404040719010605080408160002bc31c60190180e0a100807030639151a080c100902e931c601c02838011720020a041808070503090305130034a2220e106f11200c03090a0135221e01a0100c03050403070e010902040b01950f0504150102d801c0012e0907050c08015b01e12ef602f0080e0c030502040106053d1706060408012f0807050305041c0101b5018731e6160c06080103083d17060a0c0a02280c0c140134a2220e106f050c200c03090b0134a208100a03050204030d501008090a05170907050303061701018a02b92fa402f00806080207030e03431802060a082f090705030504081a00,513) else (0,0)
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
theorem u13State3 : ∃ b : Nat → Nat, b = (fun i => if i<4184 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State2) i else (Classical.choose u13Fresh3) (i-4184)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b55932aa020a06082007050b0b073902041a020428140001b534ca080703061748071a20070505030408110002e933ae5f061b050a030e0c080c0c0034a2220608105022020c200c0309080e00308c182201ce0f090a0e010207760225090f05040206140001b534a2220608105022020c200c03090e0102e92fc44603a45f211403090c0305040d0101b534a2180a0608105022020c200c030908100001895b319f02cc02022321330418450c0030a401f00f02071801021d0182022c0c0001b531be3c019001bc0202182711430505030a0a040c080c140031d601c018271101470710290a0001c0201f030e0188060032d5190e14060801020403064e02201017090c030903150102e832ee0e1a0801020403064e023012050420051200348a18220608105022020c20070503090810005b30f803aa170b060807096719070b05090705080c130002d801c02f0907050507080101b5348a18220608070972020c050a0305040507050503041601348a18180a0608105022020c0b06348a011131be02cc18180a0608105022020804200705030912012d0187018730ab0c02cc18160c0608072a18390223090702030507170101b434a2180a060801020d50171504071009100501b5348a18180a0608105022020c2007050309110101b5348a182206080709670b020c050a0305040507050503041701348a18180a06081050180a020c200705030908120001b531b10c02e40e080210080102040311430206410420051500348a1822060801020d173930170907050309081200,573) else (0,0)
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
theorem u13State4 : ∃ b : Nat → Nat, b = (fun i => if i<4209 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State3) i else (Classical.choose u13Fresh4) (i-4209)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b432990199025618180a0608104f210202040810020509150501b4329901f1585f211205040507050804080f002d329801994801803721041c0106150804030510002d33b10401fb0d14041c0106290b002c32990289180a0608101848120204081007090c080414012f2d2c01b52ffd02d818160c0608010224223f1f0907050c150134a22206081072020c18080c0309080e002d5b01e030e5611001c00f09392621120603050804080714015b2d2d02bb2ef64f0414045d10287e08120f033f15011011190205010710040309030521002d02bb2ef66b5d1001c00f42160d2d070107100711120030be1001b30d0f142e5f10180a0001b5592fa40386020a0608271012162302041709170b1301018501c0121d040c030806010181060c000a01be01c0191f071a07015f280b0034a22206081072020c180807050309080f000201fd0c15020915022e090002e830cd046d08382c2c260a220630080115011011040403051001070807050c081f005b32da0401ad7e0802221d2215010c04110b15012f130001b43281532601ca0e104f101102020403050f09080705030908170003a8061f011b0c080c080001b43281532601ca0e10104f110202040305050d060807050302070819002d31fe04f03b04002d338802af03051b6e060b02020202030a1b0c0305040206160034a222060810720208041808070503090810002d32b90c5403b526150c080c0a0030f80189042501f8071b060810175b020c0c3410002d34b8202001a9050034a2180a060810720208040f0908070503090812005b2d2c5b01b32e2ef64c03532601a816020a0608010204192937020208090d0204081f075b2d2c5b01e12ef602f016120807033f2611020a091704070503020703051b0001b534c40608104f10110202040818080c030908120001b531be3c019001bc02021827114305050d0a040c080c130001b559319c018e0c06082007100b07160709070c020411020702040320051b00,726) else (0,0)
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
theorem u13State5 : ∃ b : Nat → Nat, b = (fun i => if i<4238 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State4) i else (Classical.choose u13Fresh5) (i-4238)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x349210220e1072020c2007050b0332990289220e10502202080420010b0d0334a2220e1072020c18080c0309080d002d5b2d34a1180a020c010203040e030c21010b470d03200517001e080c0509010203012010123728080f05040206140034a2010d349210220e1072020c180807050309080f0032d62629030610292f1818080705050702061100349210220e105022020c090734a2220e107202080418090634a2220e10720208040f0908070503090810002d2c018730ab02f0180a050907410137020208090d0e070503020718022d2c018730ab02f0180a0509073b060127120227050106050c0305180002d801c0330507050507080900595b30d702f02205090102044237020a20040705030207150232e70498080c240705030903050b0034a2220e105022020804180807050d0334a22206081072020c200c0309080d0001e033960803040306271247170420050e002c32990199019206081017102821020204081007150804140134a22206081072020c20090534a22206081072020c1b0507050309080f00,396) else (0,0)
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
theorem u13State6 : ∃ b : Nat → Nat, b = (fun i => if i<4271 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State5) i else (Classical.choose u13Fresh6) (i-4271)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5b33c7160c0608030420222e15090a080907051204028d2fa402d7190e080c06080304191111071502062f0d02030b0a080403051c0032940e010702100803040514281842022c100034a222060810740c1808070503090d010188328179484818280807095f0908010f180807050c0815005b30d70a02028401ff0908012f0702170d005b2d2c5b30d7600701f1182808030420212711010b240705080403051a003a0c5403af03030b300c080c0b005b30d76701a94801b70908010b24070508040305110034921022060810740c1808070503090e0101b434a2200808030405045f0908010f0f090807050302070817002d2d2f32c10701d530160210080304053c180609071a0f030608020a08020a1d0001b534c40608020505045f150c0f0306080205050302140232d6261a080705041029151a0b0832d630100807050410292f1818080705050711013492102008080304095f11010b041808070503090814002d2d5b02bb31e6161208030414052917060e010b0c0404070d080c190402e830a002be100e12080803040939151109080c041206080705030903051b0001e01f030608032e019f080002bc32d6180e0a100f090b0529151a180b0d080705050702061700028e32de1e0a1008030409391718080c041808070503090305170001b534e25f110c040f030e07050b0334a2220e1072020c200c0309080c0034a2180a05090705040b1c0942020c400f003492100818020802040102030a3830181709010b03090816005b028d30a401f0161a0102041940063c022c0f0034a2220e1072020c2007050309080d00,592) else (0,0)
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
theorem u13State7 : ∃ b : Nat → Nat, b = (fun i => if i<4293 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State6) i else (Classical.choose u13Fresh7) (i-4293)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1e030e1040401a501800808030409180f121511110105020820010b031903028e318d01b9361a08030409180f12472f090305110034a222060810175d0c200c0309080d0030e104046d387808080807091710121511110105020820010b030903051c002d32d901e010080304410101870a002d01875b01e12ef66702a10a060f422602050b0b1c080206040804030519002d01875b30d70c1602cf2106040b2010030f0187100030e101bf6610080709271215111101050a1b060e0c0514005b32e708787f060b01072808180c0030e101bf6610080709271215140e01050a1b170905130003a705090105023a0806090032b90c02d301b003030b300c080c0b0034921022060810740c200c0309080d0001eb063801060308066a09015b028f31b822060802010924070b0727142e1e110034921022060810740804200c0309080e0001b5028d2fa42202ce0e0812080304191007030f1502062f0d022c170002e932ee0e1a0803040910171215020f1d04050f03090c0309030519005d31b102fe0812080304200907121706412910002ef62202dc08120f191a0f09032ef62202dc080210280b0f0e015f10180e00102107071011015f2809002ef62202dc08120f190c0e0f5f10180d00210707050b11015f28090034a222060810740c200705030b0201885b339f28160c06080304053d1d020837050b080908150001b4329201a070220608030d6709010f17040507050313012d2d5b32c071700e0812080304142e1d0614012618111500018833c248182206080304096808010f170907050c130134921022060810740c2007050309080e005b33c7220402080201092509082e142e1e1000349210220608107408042007050309080f005b01b32fa402f0160c060802010409060a080909080717060a14081b0b1e1b00,668) else (0,0)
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
theorem u13State8 : ∃ b : Nat → Nat, b = (fun i => if i<4320 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State7) i else (Classical.choose u13Fresh8) (i-4320)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34a2220e10740c180807090434a2220e1074050934a2220e1060140c18080106050309080f002f595b30d7432401a912043218180a05090304413801032c0106050602020203051f002f595b30d7019001c818220509030469400106050c1201349210220e10740c2007050309080d0001d801df100901030311040c080c0c0032940e010702180304030214071308074c350612005b31e701e0220e032e3f60090034921022030b349210180a0e10740c180807050309080f00308902e50e0a08020509030409101a0f1511110404030518080205050507021d015b32ff019c600e08020810030403020f05071308071511090828081a1a0130ca028c260a1b0409010a0511182f180b0d0807050507150231b10c02e40e0802180304200a18150809090804040314030e0205050302030202020621005b30d7038807030509070514070a110726390a1e12004002bd1807051407225f280a00018401f90a2e070901050c06015f0a1e0e0032d6300a1e10100612012f18180802050505071201349210180f0907095f11010308041808070503090814000191487b3c080a060914040b04031a08040305120002e830de02900e0a0f0c04091029151111010f18080205050507020619005b30d702f0160c0509030419070a110727380a1e120034a222060810740c200c0309080c0001a701eb0618180801061101691e0c0001b431d402f60803040927591704250c00,529) else (0,0)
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
theorem u13State9 : ∃ b : Nat → Nat, b = (fun i => if i<4353 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State8) i else (Classical.choose u13Fresh9) (i-4353)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31be03860608010f171038080c0508120e010b0503130132d901d11a0e01030606322d0503190b070e0606080c140034c40608105f090802010508180801070403091201338c1e140608010f0812180715160c0305081808010b0305040819002f3385100801170807031f3f20280d005b30d70a0203fa09090802011815010b03070203051300304135090504081b15010b030502020f0134a222060810720e180807050309080e0034af080120203106086a090001eb040a01030638018e0800329901f91022060801020d174e1b20020505030908130030e52901e01f03060810213e060b030d0b04030e0c08020a160002bb31e60e0812080703112e150812080216031502050503050402061a0034a222020d34a2180a060810720e180801060503090f0132b90c01960401ec0e01093f29030e2d0106050c110132d401ce22060810680a0e18080106050309100102bb31d5110e0812080703112e150812231507050c0814002fdd01c301be1e140e010609392b0408030d0b0d0812085b30d70c0483090802012d0106050307020305110034a2220e10740c200c0309080b00021a202201b601f807030e013b23290d00309f01b10a0e070524060112691e0c0032de1008061202030b0304092007121511090801030c1709020d0504081c0035850612630b11090830200a0001f0030c0918031d01b0080031fe03d001a03b040001d801ef0907030f5e29080034aa180208020b096808040c18080206070911012ec802e01e080c152009060112372808020d05041201595b33cf180186020801032c010e0502020f0134a2220e10740c2007050309080c00,605) else (0,0)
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
theorem u13State10 : ∃ b : Nat → Nat, b = (fun i => if i<4379 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State9) i else (Classical.choose u13Fresh10) (i-4379)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d01875b01e12ef66702a10a060f422602050b02250802060408040305190034a22808105f11010205081808010704030908120001990707080210080711300101870c002ef602fe08020709080742263910180d0034a222060810171039110f200c0c0334a2010c349210220608100180180807050309080e002f30e2019d01d608021008071907222c33280f0002bb2fc303eb651b0f030e0c080c0b0034a2010d34921022030c349210180a06081068181808070503090810003089019d01c80e0a100807093915110908100f030608070503020703051a00018401ef081208071907225f280b0032b90c02d401a609090801022d020505030702030512005b33c7160c060807200a1827421e0d0034a2220608100180180801060503090d012c329901a948400807095f090801020d180801060508041501018832992801c940080709018018080106050e0334a222060810720e18080c0a0334c40608105f1102010508180801070403090812005b595b30d70c547801c02f1012260824150c080c12003492320608010f5f080903050818080107040309081400,413) else (0,0)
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
theorem u13State11 : ∃ b : Nat → Nat, b = (fun i => if i<4411 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State10) i else (Classical.choose u13Fresh11) (i-4411)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5b30d76702a92b5405020208010b0f1507050503040305150034c2204718090801020d0b0d080705030908110001b55b30d703907f090801022d070503090305100002a87f050408011a150205050c02060e0034c103050907090b5411100b04090802050503020708150033d6290910292f0a0e1206080205050507020612005b028f2ec802e0260c051020223728080206070504120134c4050907095f11030d1808010b03090810002f30d702df1906120505026208090908032d010b0f051400349232050907095f1102010d1808010b0309110133c268180a02145f0908030d0b070608010b03020708150036fb0403110f150606080403050c0031be02ec180a02145f090802010b0931be02ec2202145f02070b0d0f11010b050304110134c4050907095f1103080934c401113492320e07095f090802010d180801060503090813002fdd2c02d51e0a0a0e010609392b040803030a180801060503070203051b0002bb32d55964010b020e0b150c0305040206100034a2220e10602018080c03090b01018f01d1280a350901051201372808020d0504110134a2220e106020060734a2010d349210220e1060120e1808010b0309080f002c5b01b32fa46704018d2c4c080e0c080204010604100c1f030e0f0a08080303150409080106050309030528003a0c5b01bd01fc03032a010b05030c0d0034a222060810018018080c0309080c00,521) else (0,0)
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
theorem u13State12 : ∃ b : Nat → Nat, b = (fun i => if i<4434 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State11) i else (Classical.choose u13Fresh12) (i-4434)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5b30d702904801b7090803240901060503070203051200349210220e040834921022060810018020010b0309080d002f02b9308c3f7d4c16020a0e010938240e0c02011c08090f050402061a0002e933ae641c050f0309010b0305040d01349210220608100180200106050309080e002ec802d801e7080405010605050703050d003492505f0908030d17090106050c0334a2220e030934a222060810602020010b0309080d0001e030cd18113001b01807071a080709394717090106050804160201e030cd2901e01807071a0f0901801704050106050c0305140030cd2901e01807070d0d0f090a0930f601e0180711030d180b7517090106050c0811005b34ce1f01401906002f32dd01f01402021866390818110c0001b401b501872ef66701e11018160c060801481d0a1003051f0901060503091a0201b401b501872ef60c02984c160c060801481d0a100305280c08041602028e30e541307050080709271247171503090305120030cd2901e7110e1a0f094e1a18170907050c1001349210220e040934921022060810602020010b0b0334a2220e10018018080c0309080b002f328b029048022419105711050c012f0205050c0206140001b4329901f13a0509010609176920020a080408110030a04501f13018010609170a182f18200705080403051400349210220e10018018080c0309080c00,506) else (0,0)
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
theorem u13State13 : ∃ b : Nat → Nat, b = (fun i => if i<4461 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State12) i else (Classical.choose u13Fresh13) (i-4461)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x349210220e100180200c0309080b0002a87f0504010730020d050402060d0035f72a550504010715030105120c080c0f003583060180160403081811100a0402e92ec802fe080c06080729070b071502060e211209020a0804030519002ec803920638070b06014c1d031b0c00349210220e1001802007050309080c0032940f09030706080705141001050c0717100332940f09030706080705141001050c0618351d1e1300329a02c85f11030d0f08090205050c045b028f2ec802f0160c0e070f30200a1003120a0809020a0302070818005b30d7670289160c0608072a1817060a1312120902050505030403051a0001b55b30d701d201c03e01521113090205050503040812005b028f31b8220e07300b0727421e0c005b30d7680288160c0e070f1b15200a1003110b080902050503020703051b005b34ea07094d0500023b020034a2220e1001802006053491112808105f110305081709010b030908110001e032ee07071a0807092712471704200e0133b7110e1a080709071102bb308a02d33908070306271215111102010d1007090c0802020305190032b90c02d301b01102032b0c08020a0c00018832990401a538282808070927380908030d100709010b0804081800018931b1670401dd280e08090908073012150809141d071508040305190001802f12320507051c0801018832990401a53828280807092738090802010d100709010b0804180131d670501827121f0127080807051c080f0033ae0180060908181107002d33a003ad211b010b080c09005b30d70c0284140201e9090802012d01130205051100349111280f095f11030d17090106050309081100,612) else (0,0)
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
theorem u13State14 : ∃ b : Nat → Nat, b = (fun i => if i<4488 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State13) i else (Classical.choose u13Fresh14) (i-4488)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1a7081208030420210101870a00018931be0284018002060810170a172709080404040420010704160101b532da680180080810171011270502020808040420010b1416000189018701e32ec80c019b69760a02060807200a1701260908042c0107181900018833c25010220608103827090c040818080107071114002ef60b1701a601b60802100f1928015f100e01018833c26022060810211727090b095a33c2602206081047180504080404081808010718140034a222060810382710050408181007110f000189018701e32ec84f04018501ae0c060807200a170139023418140034a2220e106020200c03110a0034a2220e030734a2220608100180200c0309080b002202ce07070812080730030f01870c0001b431d44501e11018280807095f080c0d17090705030908150007140d0807050f0c2201870a0034a2220608106818200c09033491112808105f0908030508061109020a030912012202b601c02f0907050c080134a2220e030834a2220608106020200c0309080c002d33f901805b080d08072109024503ad0c03090403031115080403050e005a3299190f01974a3007096a06030d0f08090c03111300,436) else (0,0)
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
theorem u13State15 : ∃ b : Nat → Nat, b = (fun i => if i<4520 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State14) i else (Classical.choose u13Fresh15) (i-4520)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d01b42d32e74a0c030b07120e0b04120109020309060c100210050211040105040214210031be5b7101b80a02144718090810180404010704080c140001b32f30d70c028401800505025b18090830200f005a018701b52ef66801f8260a020802040741010e0f0909080404041c08010704030506062000447901b6080230080721015f280c002d31cd01f0030b072a1839024c0b005a018701b52ebc3a687001ae0a02030b0741010e0f090702080404041c08010704030b0620005a018732bb760a02030b07120e0f12010e0f090502020804080f15010b141c0030ce01e316185f1018070001b32f309c02cb01800505025b18090830200e002d01b433c8081a030502040709171011010e180907050c2f11170035ab027b081861060034a2010b000d018834921022060810740c20010b03110e00018701b52f8101cd0188280a06080741013704170d08010707050c1600018831be02d41022060810680c0c20010b031110002d329c3901826e0c03043d1e100e0103043a0404061300028e30fe01f0181810512f060920110c002d01872d5a30ab0c019601f00e072a1826090802022c0c08020a16000390180903110f21140800329a01f81022060810740c20010b03110e000189018701e32ec80c02960836260c0608072021010f0e0908090404200801070705061e010801e805090105023a08060a00018931b102f00e0812080304201011010f0608350d2813005b32e701806718080930011f0a0033c2501022060810680c0c20010b03110f00018730b602d5280a02040807110f10020f013704170d08010e050c1800018931be028401800206081017212709080404040420010704141600,621) else (0,0)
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
theorem u13State16 : ∃ b : Nat → Nat, b = (fun i => if i<4544 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State15) i else (Classical.choose u13Fresh16) (i-4544)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18931bd1701b601982205090709081f0908072013020c18281500018931ca0a01b60198220509070908030c10090807081813020c4017005b32e70180601f07020830011f0b00018931be03840203070407095f0908040c1808010704080c150034a2220e106f050c20010b03110c0001895b01e12ef601d801ae06040202010b010504112d010e1807020705080f0d08010704060e21002f028e308902e50e0a0a030704010203010405083001170f150c1828190001895b028f2ec81801c001ae06040202010b0105040e1a05050c010e1807020705080f15010b0622012e8e3a1801f8423e421e1f03063801110e0f00329b20180a01b601a608060602010b0105040e1f050c01060818154c190001e330e4038402030b07093926090a020c1808010704080c1500018834a2020a01883492020b018831be02d4030b0188338a018810220e107408060188338a018810220e1064100c200b04018830f801a1046d0198220e10640e020c061a010b031113002ddd150a030b010203040e030c03050d0c010a310611030a0212080c1b00038c1b0601110f181f08005a018701b52ef60b01cd382c2410160a020802040741010e0f090901070424040401070403050c2300,454) else (0,0)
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
theorem u13State17 : ∃ b : Nat → Nat, b = (fun i => if i<4573 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State16) i else (Classical.choose u13Fresh17) (i-4573)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d31bc01bd01c004073c02b7080230080721015f280b00018834a2220e10720e20010b03110c002d5b2d32a501fc33184820202d0b000a0101bd01b608020a0e0105040e080721015f2812000a3d0299280a0e0105041d21013728080f050c12005a5b32e7601602080a020401560f0909080201090f15010b08020a1a005a31be02e418080a0204104718090b09041804040107041502018834a222060810018020010b03110c000188338a0198280807090b2d27050309100b0d080107040815015b01872ef60b02f308020a060810380126050408082013062d01b52ef60b01cd01a608020a06080709380126050408280801070718027f050408011f10010e050c0b00018831be038606081038271405040418040401070403111400018831be01cc01b80818171011270503091020010b080c1300018831be03860608103827090b05040418040401070403111500018831be01cc01ba06080709382709080309041804040107041502018733b308020402040404032a17010e18090803090f15010b080c190001eb040a01030627180187090034a2220e10740c200c03110a00018834c40e030409382711101808020d02308902f30a0a030b030409380147180a0618100001875b30d70c1602ee0a025b18090830200e002ef62202dc0812080304330e015f10180e0034a2220e10382710050408180a06070e0134a2220e10740c20010b030a01018931bd01cd01982205090709382711040c1808010707111400,549) else (0,0)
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
theorem u13State18 : ∃ b : Nat → Nat, b = (fun i => if i<4593 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State17) i else (Classical.choose u13Fresh18) (i-4593)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<2 then (if page<1 then (0x31f801be221018385e1b0409080b0001c1023c030204186040090033b82457053204060002b001fc0321203a060036f803041c04180106050f050b002d35b66b0300039b29070920070a07005b33a93e421e1f0320061801060c035b33e7601f0326180104020302140d00319a0180063a2007290e080003af290709081f0a070001895b33c91e601f12022d200a005b33c91e144c150a12022d140c0c000199020d051c021e0201ae090001875b32fa4f1e601f12022d200b0001804708111f09080e080003c531c90642040401b5329167070931060001b53291670709052c0700018732f630030301b5029031c906426707093109003290103030030507090a020f050c0001b001c0380601050c01a608003201fe01090409050620407e0b007f01c0201f0a771e070001f807061b2001b8060001c0201f0a0e691e070001b001e0011e05043801019f090034af01800188090f203c070032d10180610f18380c070001c02018070a080187070033d10180780300019729150228110607005b34e6070d15081007050309080c001c4202d538083b7e07000180610f0c03410c0700018532bc01ad03000232a7018040040001c03f050401071001019f09005f01e910061f1f018d070002af11020b350d0192070002e304081404012d32b90c02e3101001e1070001807e01060b17191f1f09005b34b7014039066a07002d31fe03ad0201fc050034a2220e1001802c060234a2220e100180200c0311090031bd03870e07093848180a06180b007901b60821020f030c21015f280c00595b30d70c1602e41a072010030e0126090803250820140002f20812080403120e10030e015f280e0034a2220e10018020010b03110a002f8102f308021008071928015f0b022f018731f408020a060305011a2d013a05130d1018130001b52ffd0c0284143c10160c0e271011011d09080c05041c08010e050c1a000f05041004040403190721011748280f002f2ffd0c02f208020a06080105211011013f48110002f20802100305072010030e0b0201cc01c02f1003020c0101870900018901b501872ef602f0160c0e1038011d09090b05041c0801070403050c19002ef602fe08091107142d01263910180d0001895b30d70c04830908030924010b080c0e00018834a2220e10018020010b03110b00,848) else (0x1fe0109180f1808317e090002ae021f030c0233019a08002d32d1018060100c0c380c09005a34ae4035080c10203c090002bc181805030c01a107002d34aa102001c90500019f18202107050c0808005a34ae403d17061a063b09000703021c1a0601051c60360b0035b2024056061a061c1f090031d101f807111021025f02540a0003f03c39030001e101022d32de018b030001b70a370106050c070101af141e0f0f09080700018732dc018b030001c038040311110193070001f807060b3001b806005001a8070a07012f030507740d280d000399091303114c060033cb02660435050032b8018041462805060033b8018034030007050c10201807050d01870a0034ca63730300,266)) else (0,0)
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
theorem u13State19 : ∃ b : Nat → Nat, b = (fun i => if i<4620 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State18) i else (Classical.choose u13Fresh19) (i-4620)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh20 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31e40247370909060001c0031d100f090188070032ad38070109050033cb1d61030f0601061107053c080d0001b718111f050311070001e22fca02a4050c0a0608030d0b0c0504210e040606180508040304030604241d00049d32a2060229061107052010020d0d01049d32a2060229061107052010020a03050f0001c0300807051d5f28080031ad029e05050c07092008070524030f070611070544140001b2329e050c0a0608100b0c0504140d0e040c250407030628170031c60c0a0e120204010203020705040e06055f0a0c0210160001e231f30c0a060b0d08030c0504130e0e040c180508040304030604241b0003c12f31f30c101c040305040305040c02020641050f0702041704049d31d21020090605040c0202093e050f0d0412060c140033c8080f050414253704060630032e0e002f31fb0707020c030906070205110d06401e020e1e1400028d5b338a18081d400117180f0512080a0f0036af40011707050c0f051c080b005a01f93191090c031d0808161d05011704140f0514130131a01f0d0e020408030f0905100e3115140f0b0a02140233824f0d07090408030d0b05100e2b0611040c060c0203170210190001e332a70180060c022c070033c8080f0504142537040c300306280e0001e22f31ba021e060810202f040c1d040f032e110001872d5d31ba021e06081b150e080a120d1d0906041f12150031980e120e10010904086c0c050d0d0033cb7e060c0d0d163e080033c8080f09142537040c1c1403060d012d01b402912ed402e90c062a1828011e250b090f0131fc01cc080f09142537040c1c140306280f0031e4027e0210050001e1319901990197081839160210120d1c051202041612130032c602e7021b61120d261b0502050c080e0002c50730050321018c07002f32dc5d022c050001fd031d100e01019107000d07090c03090f0507174624280d005b308902a547140d1404202f040c23020209032e120001e25b2fc403ae0c0b04214001050408010e290503020e1e150002e9309502f8031e2e1c05030601310503020e0c12120032ab023a0a1803cf0908060108080b1b310f005b32f03e4003020d071323050d1f0d0033ae4140080b2c0600081004030503092355090132c50e0a02cd0305180201934c0a00018532bb01ae030002b601c02f09071103050800,855) else (0,0)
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
theorem u13State20 : ∃ b : Nat → Nat, b = (fun i => if i<4710 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State19) i else (Classical.choose u13Fresh20) (i-4710)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh21 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0xe01b238040201030407150804060d0034d50d0b0211020b040303120608080a0f00012c01b72e2ed102ee1404090b18051e1309020606010d110a03040323121b002c02a72e9d02e00f0909233f050406071403183111002c01b631e90203140409184f040607170a0e10022c01e431bb02030f05040910084f040607171811022c01b631e90203140409184609040607170f042c01b62ebb0203b10311040918410e04060714030a0e032e1500021a2003f10e250b020e310a002ebb021a02c84f03110d18410e042103030601090513022c01b62ebb0203b114040918410e040607010b08030a0e032e1600021a202203cf0e250b020e310b0001e22ebb0203b11404070208030d410e04060701130309010e16022c01e431bb02030f050409184f040607170b0607032e140034cc1e020756050035aa081801a3031a21070001b4012c01e42e8d0203ac050f050409182e12030c03060107140308030607031c121e00028d2d33a4050c0703060b150110072a08060107171237150033d0140702040b1602050709010d5b0f0a100132a001b011030702040b1602150168191e0f002c01e42e8d0203ac050f0504091008430c040607171008032e16004f0508070d200807052d0f0117072128100032ad04ab023f030913070132a741122e0608030f1f09002c01e431bb050f050409100808031501220705040d22020b030f0b141a0001e32f8001e901803e4001020f072e0407022c0f0004a00831030032f003e8110601210d3908002f4231cf105f0435070033c8080f0504145c04060630032e0d003386101808030c05040e21370104040302041612130033cb05050c07030604040305080b0c0504230c0406061d08040304032e1c00018731a7018040011e25040a022c0b0001f831b61710070918401f120a0002917030ca05050c0205030604040810081008060909030f0d29032d1a0102e901f830f805050c070908030d0b0c05040e0a0801020c030d110c0f0403021a0a08200032ae47111008030d0b0c05040e12010e10250407030204160909190001f730b701802818011e25040a022c0c0033cb05050c07030608030d0b0c0504230c040606180508040304032e1b00,808) else (0,0)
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
theorem u13State21 : ∃ b : Nat → Nat, b = (fun i => if i<4758 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State20) i else (Classical.choose u13Fresh21) (i-4758)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh22 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x21a2001f20180050d04030d144401050c0718030e3e140033ae2e021f370903021a120a005b2fc20203ac051103040908030904430c0406072f13025b2fc2021a01af01e3051103090408030904430c043c032e150030fa03d0021e2328080c08005b2fc2021a039205110304020708030904430c040636032e16002fc2021a029201803e40010207050310121b03022c120002af06070402070803090f23464c0d00018733c80818140458043c032e0b0031e901e711020104090b0414163f600d0001ef0602020c040803040532464c0d00309d025c02d0051103040908030904430c0406071a15032e160003f031e90a0c03040504080c044001020708010d220204030304022c1a0004a80a270300021a202202d50d04030d144508101b4c0f002c2e32f102030f05040910084f0406072f10022c01e52e8c023a2202d0050f0504095b020a040607170b0d032e170020607e0111070706110209201e0d002c01e52e8c023a2202d004010f050409640304060704020e02010b18042c02a72dca023a2202d0050f0504096403040607060e030308020b121f1a00021a202202864f0d070d59080f01170403031531130001cf1107170105012a1f09002c02a72ea702d10514040918090b02d32ea702d10514040909020d0b380c040607170b0d032e150033cb7e060c060117070b1f17080c002c01e531ba02030f050409184f040607170a0e032e130001c001021d10010e0191080002914f030a070d234d180703150c012c02a72dca023a02f2050f09095e04050406071403030714022c01e52ec802f202030f0504095e090406071702080e3114002c01b72e2e8c023a02f70f0504095902020a040607170a0e15022c01b77030c63714042c3f0504060912020103060708032e1600012c01b72e2e8c023a1802a60c2d140409281e130902060601070202020a0402010a0302020a1c122500,696) else (0,0)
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
theorem u13State22 : ∃ b : Nat → Nat, b = (fun i => if i<4797 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State21) i else (Classical.choose u13Fresh22) (i-4797)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh23 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5b308902e7050708050d0810200e12030c030706030e140b05041602101b0032ae47140d08100b150e12010e30050205040504080e121600181808070504010d010a5f280c005b308902e7050708050d0810200e12030f0706030e100f05041602101a0001872c339c081870043c31090033e8620b130203021630140a0002d230f905110304090808080b050c040f070a030f01050106110c040216281d0033cb0514040908030d0b0520100309060105010605020a040c02090d0216060a1f002c2ff10203ac05090b04091810022e03020d0105010710040c02160216020e1d002c01b531ef1404092102051021120d0113150f18120131ef0d070403060803160205100e3214150f1602101400019101a4100c031d100e01454c0b002c30ce02d10e0a0509121831100d011310281411002d01b52ebc023a02a255140409281e1304040907071004241602020e190030d91802da027c060c071b0e3e0b0001872c339c081870043c032e0a0033ae1837370903022c08002c2f32ed08110304700406072f0c025b2fde0392020311030409181c2a09040636032e120033cb024735060c181b06161f0b00309502e003020c10180b1112213b051f120f005b2fde039202170421460405043c0c022c2f32ed081103041d530406072f032e0f00,481) else (0,0)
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
theorem u13State23 : ∃ b : Nat → Nat, b = (fun i => if i<4830 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State22) i else (Classical.choose u13Fresh23) (i-4830)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull1 (f : Nat → Bool) (h : ∀ i<4159, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4131, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank7231) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<28, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4159)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State1] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4131+i) (by omega : 4131+i < 4159)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State1] at v
    simp only [if_neg (show ¬ 4131+i < 4131 by omega), show 4131+i-4131=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull2 (f : Nat → Bool) (h : ∀ i<4184, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4159, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<25, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4184)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State2] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4159+i) (by omega : 4159+i < 4184)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State2] at v
    simp only [if_neg (show ¬ 4159+i < 4159 by omega), show 4159+i-4159=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull3 (f : Nat → Bool) (h : ∀ i<4209, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4184, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<25, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4209)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State3] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4184+i) (by omega : 4184+i < 4209)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State3] at v
    simp only [if_neg (show ¬ 4184+i < 4184 by omega), show 4184+i-4184=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull4 (f : Nat → Bool) (h : ∀ i<4238, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4209, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<29, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4238)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State4] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4209+i) (by omega : 4209+i < 4238)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State4] at v
    simp only [if_neg (show ¬ 4209+i < 4209 by omega), show 4209+i-4209=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull5 (f : Nat → Bool) (h : ∀ i<4271, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4238, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<33, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4271)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State5] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4238+i) (by omega : 4238+i < 4271)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State5] at v
    simp only [if_neg (show ¬ 4238+i < 4238 by omega), show 4238+i-4238=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull6 (f : Nat → Bool) (h : ∀ i<4293, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4271, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<22, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4293)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State6] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4271+i) (by omega : 4271+i < 4293)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State6] at v
    simp only [if_neg (show ¬ 4271+i < 4271 by omega), show 4271+i-4271=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull7 (f : Nat → Bool) (h : ∀ i<4320, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4293, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<27, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4320)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State7] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4293+i) (by omega : 4293+i < 4320)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State7] at v
    simp only [if_neg (show ¬ 4293+i < 4293 by omega), show 4293+i-4293=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull8 (f : Nat → Bool) (h : ∀ i<4353, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4320, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<33, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4353)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State8] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4320+i) (by omega : 4320+i < 4353)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State8] at v
    simp only [if_neg (show ¬ 4320+i < 4320 by omega), show 4320+i-4320=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull9 (f : Nat → Bool) (h : ∀ i<4379, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4353, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<26, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4379)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State9] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4353+i) (by omega : 4353+i < 4379)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State9] at v
    simp only [if_neg (show ¬ 4353+i < 4353 by omega), show 4353+i-4353=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull10 (f : Nat → Bool) (h : ∀ i<4411, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4379, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<32, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4411)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State10] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4379+i) (by omega : 4379+i < 4411)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State10] at v
    simp only [if_neg (show ¬ 4379+i < 4379 by omega), show 4379+i-4379=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull11 (f : Nat → Bool) (h : ∀ i<4434, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4411, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<23, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4434)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State11] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4411+i) (by omega : 4411+i < 4434)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State11] at v
    simp only [if_neg (show ¬ 4411+i < 4411 by omega), show 4411+i-4411=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull12 (f : Nat → Bool) (h : ∀ i<4461, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4434, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<27, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4461)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State12] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4434+i) (by omega : 4434+i < 4461)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State12] at v
    simp only [if_neg (show ¬ 4434+i < 4434 by omega), show 4434+i-4434=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull13 (f : Nat → Bool) (h : ∀ i<4488, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4461, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<27, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4488)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State13] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4461+i) (by omega : 4461+i < 4488)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State13] at v
    simp only [if_neg (show ¬ 4461+i < 4461 by omega), show 4461+i-4461=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull14 (f : Nat → Bool) (h : ∀ i<4520, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4488, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<32, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4520)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State14] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4488+i) (by omega : 4488+i < 4520)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State14] at v
    simp only [if_neg (show ¬ 4488+i < 4488 by omega), show 4488+i-4488=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull15 (f : Nat → Bool) (h : ∀ i<4544, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4520, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<24, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4544)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State15] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4520+i) (by omega : 4520+i < 4544)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State15] at v
    simp only [if_neg (show ¬ 4520+i < 4520 by omega), show 4520+i-4520=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull16 (f : Nat → Bool) (h : ∀ i<4573, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4544, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<29, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4573)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State16] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4544+i) (by omega : 4544+i < 4573)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State16] at v
    simp only [if_neg (show ¬ 4544+i < 4544 by omega), show 4544+i-4544=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull17 (f : Nat → Bool) (h : ∀ i<4593, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4573, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<20, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4593)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State17] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4573+i) (by omega : 4573+i < 4593)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State17] at v
    simp only [if_neg (show ¬ 4573+i < 4573 by omega), show 4573+i-4573=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull18 (f : Nat → Bool) (h : ∀ i<4620, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4593, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<27, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4620)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State18] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4593+i) (by omega : 4593+i < 4620)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State18] at v
    simp only [if_neg (show ¬ 4593+i < 4593 by omega), show 4593+i-4593=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull19 (f : Nat → Bool) (h : ∀ i<4710, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4620, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<90, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4710)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State19] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4620+i) (by omega : 4620+i < 4710)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State19] at v
    simp only [if_neg (show ¬ 4620+i < 4620 by omega), show 4620+i-4620=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull20 (f : Nat → Bool) (h : ∀ i<4758, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State20) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4710, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<48, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh20) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4758)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State20] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4710+i) (by omega : 4710+i < 4758)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State20] at v
    simp only [if_neg (show ¬ 4710+i < 4710 by omega), show 4710+i-4710=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull21 (f : Nat → Bool) (h : ∀ i<4797, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4758, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State20) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<39, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4797)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State21] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4758+i) (by omega : 4758+i < 4797)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State21] at v
    simp only [if_neg (show ¬ 4758+i < 4758 by omega), show 4758+i-4758=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull22 (f : Nat → Bool) (h : ∀ i<4830, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State22) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4797, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State21) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<33, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh22) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4830)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State22] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4797+i) (by omega : 4797+i < 4830)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State22] at v
    simp only [if_neg (show ¬ 4797+i < 4797 by omega), show 4797+i-4797=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull23 (f : Nat → Bool) (h : ∀ i<4853, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State23) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4830, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State22) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<23, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13Fresh23) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4853)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State23] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4830+i) (by omega : 4830+i < 4853)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State23] at v
    simp only [if_neg (show ¬ 4830+i < 4830 by omega), show 4830+i-4830=i by omega] at v
    exact v
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4131, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank7231) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<4853, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State23) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4853, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.u13State23) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<4189, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u13Bank7953) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
