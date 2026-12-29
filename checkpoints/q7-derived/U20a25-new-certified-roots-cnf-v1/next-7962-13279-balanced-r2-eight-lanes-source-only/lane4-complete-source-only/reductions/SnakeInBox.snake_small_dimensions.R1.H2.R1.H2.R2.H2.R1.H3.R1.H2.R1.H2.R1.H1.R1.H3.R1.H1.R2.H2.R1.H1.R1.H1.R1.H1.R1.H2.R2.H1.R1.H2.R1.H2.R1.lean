import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x30fa2b04080c2e0f080d022a37071f0a0f0002bd01f831a504142e0f080d135010200d0035c60529030635c60524050f080d1209780a002e2432610400018834be0517110f080e13070f030f3a1402081100019d32b00e1a120623150b1e0a0031a237400e1a1843140a090031d8132d170e3223201e09000c0c0517110f08050901930a00318a0180053b380c03070a090033c428071226030205170f110b00048731d8132d170e3223201e0a000e52051b172a17030408110b002e170d3261050033c60413572903060d1607370b0031eb010531df0c02050487010603db31eb2e170d3261070031eb2e170d320859070003db31d404080b0524040807090d13072120073112002e170d1b1761060030d47e02040e0a22020513040d13031c0839021e13002e170d1b170958070001b502d231d841170d13031c092119011d0e0031cf0418052913040d751e0a00000631eb2e0f080d32610700048731a604182404180d130712062307070729110002bc7031cf0413330f080d1a12062a0e0b140a110003db31eb2e0f080d3261080035bb0b3d1529043531080003db31d24007170d130705132a191e0d0003db31d3182e0f080d32080131eb2e0f080d1b1761080030e24404182404180d13031c230608300f0004050e42151b11062307370b001b2e0204000731a21b020631a203182905170d3261090031d11b05170d05170d1307420e290d0031d01b2e170d326107002d01e301f631d813052201050f09010c1a050d06092007311500,558) else (0,0)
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
theorem u25State1 : ∃ b : Nat → Nat, b = (fun i => if i<4753 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) i else (Classical.choose u25Fresh1) (i-4753)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x48931aa13042a0f080d1b58011f0c0002eb3382572b0d1d070e03060117080d00048931aa1003042a0f080d1b58010c01048931a2080e0207270208040c0d1204051129070e0a1f150035ed572c290707070a1502080b0035aa090e094e1b410e09200a00048931a20810030425050f080d1b58011f0f0032c00f09030420050512050f563b0d0002bf01ca31a21b0425050f080d135010200e00048931aa1003042505170d12094f09011f0f0035ed572c3007070a0e070a0a0004b531a5051003042504180d1209410e09011f110030fa30040c0304250418090730fa3010030429130507061b410707290f00031804250418030a0193090003db31d7142e170504048931a914042a0f080d1b590a0104b531a6031103042910080409161d22020b121f120004b5308a01e0180d55070e090106050b0d01339a0711032d1015018a090900048931a9140425050f080d13610b01048931a914030a048931a911030425050f080d13600c02318a1b0414040a318a1b0411030425050708080d73011f0f00048931a914042504180d563d0a00029101f831a9140425050f080d13600c02029133a110043d1555070611011f0c00029101f831a9142e0f080d135010200c00048931a914042a0f080d1209591f0c0001f901090c2d0624019308000188038131a91404090188038131a911030425050f080d12621f0e0004b5328a31260a070709010e110b0002e933c63d2a0a1e080d04090001b4018901f831a50411030423020410080d121139181f130011030429180706019308000189038031a914042a0607018903ac30fd140425050f080d1209591f0e0032f22f1004525c0707080102bd339a071103290425121a300e290d0001b503ac30f904140425050f080d1209080a47100103db31eb0529170d1b59080103db31d0071405290e090d741f0b0001c02001170102041908000c0c2c05070705040d5c370b0031eb2d0f090d72021f08002d2f34d204142e0e090d2903670c002d2f34d603082d2f34d204142e0e090d12176a0c00048931bd0208048931a21b05290f080d1b590a0135b2024037033f02010301050c070d012d5b018901f831a207142e0f080d1316032b0c111f120030fa2807080c29050f080d022a37071f0a1000048931a51805290f080d1b590a012d5b018901f831a504142e0f080d13160337111f1100,864) else (0,0)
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
theorem u25State2 : ∃ b : Nat → Nat, b = (fun i => if i<4798 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) i else (Classical.choose u25Fresh2) (i-4798)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3db31d7142e0f080d1b48300a0031a90f0923011d010c72210a0002bf019c31d7142e0f080d1b48300b00048931ba030424060f08010c1b780c00048931aa10030423010518010c1b3a07070729110004b5318509030423010e0f010c550608131d100001030b1023040b0f0803048931a911030424060f08010c01930c0002905933b41215163f020506140408110e00080903042301051008010c0201910d0001ca318a1f112a0115080107055c06310e0003db31eb29050f080d0702048931aa10030425050f08010c1b780d0004892ebb02ef1003042302041008010c1b3a0e30110030fa30080803042504180d1b410707290f0030fa280f0903042302041008010c2c2f08070817130130fa280f090304230204180d022a2f08071f0a120004892ebb02e7081003042302041008010c1b3a0e1020130003db31d71429050f080d1b780a0003db31d711030425050f080d750b0103db31d711030425050f080d63121e0d00029001f931a9110304230204180d144107071020110002bf01f62e8f02ee1103042302041008010c1d380e17191300110304180b020418010c0201910c0036c41d0f29070707100f0a0a0008090304230204180d0201910b0032f003d4630709070f0a080003db31eb05290f080d1b78090004b530f6071405290f08010c62141d0d00029101f831a9140c220f080d1319371315080f0003db31eb0524050f080d1b780a000524050f08010c1b47310a0003db31e8030524050f080d1b48300c0031a8280711030524050f080d2c37121e0f0003db31eb2e170d1b59070102bf019c31e7040425050e090d22521f0d0002bf30a24e3c01cc0830050e092f330205071020110003db31e8032e170d1b591f0900010e090723060107010605061801860e0004b530f6081003042a0701061616053c0c10031d120033b20c0201ac0400010e091818010701060501a40b0002d030e61f1010416010030c090b01318a018060011701021508090003db31e8020803db31d018032905170d1b591f0b0001f630f60f09030425070601f630f60f0903042302050e090d62310e0004b530fe10030425050e090d1b3c0c10011f1000048931bd042504180d563d090004b530fe10030425050e090d12094810011f100035ae05100329050e090d12094810200e00048931aa13042a0f080d1b591f0b00,859) else (0,0)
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
theorem u25State3 : ∃ b : Nat → Nat, b = (fun i => if i<4855 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i else (Classical.choose u25Fresh3) (i-4855)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x32ec01020c0903042302041008070601930f0002c42910080706030190080031e8030529040331e803052405170d01930800018901f831a11009030524040f161a03040b2902043813005b31d902c91771030c2d3d090031d01803052405170d0193090031d01803052405170d741f0a005b34a3180329050e090d1a030c1129102010002d2f34cf180329040f1612080f6a0d0031eb05290f080d019307000a4d1a1207220e0729090031eb2e170d1b78060001b631ba1c723e40180731011c1402070f290205180204191600038d023f02010418021d090031d6727e0f090731011e1101090f291f1f100007050c200c050e050408055c370d0031eb2e020531eb2905030531e8032e0f080d1b78080032c202e902692c29020c0709070f020d012d029001ca31a2040311032704030807100521084b021514010186210803032607070710030c02080e0031e80329050f080d1b78090002a430fd0809030423020418010c13192902040807101915002d048731a21b042504180d563d0b000c033302041404010c0301900b002d2d5a038031a911030423020418010c1202153307071f15020380328a05290303280507070504030c0702081100029001f630f60c0c03042302050f080d62310f002d01b602a431a405110304230204180d21080a220e070a171501328a183f03070711021509012d2d01b602a431a9110304230204180d12020d083307070a1708170003db31eb2e170d1b78070035aa2020500a0c1d0737090003db31e8032e170d1b780800318a1f11030424060e09010c01930c0003db31e8020703db31d018032905170d1b780a0003db31e8032905170d1b48300a002ff0040401dc04130403260b04090d0204042960120003db31d018032905170d1b48300b0031d0180327060f09010c0270210c0003db31d00f09032905170d1b48300c0014042302040f09010c01930a0003db31e803052917060303db31eb2e0f080d1b78080030fa3e2c010518010c2b310707031c0a0f0003db31d7142e0f080d1b780900,749) else (0,0)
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
theorem u25State4 : ∃ b : Nat → Nat, b = (fun i => if i<4908 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3) i else (Classical.choose u25Fresh4) (i-4908)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1b631f00201d415130102070206151b020b03060b1d1300000903db31df09032e0f080d2d660a0002bd01ca31df09032e0f080d1f0b38310d0003db31df090304240e0f0d13420608300e0031d0040b070923040e04080d1208152d0f0130f51c0439151a3b0737090035af7c07030e3038070048151a1002670600020c48151307122907090235af0c48151307123007300a0030f8010a35ad020c0b3d151307132f370b0031d0180329050f080d019309002d02bd019c30d20e700318042505170d220901370f21130030d20e7003182905170d140e090137121e100031d00f090329050f080d01930a00048731a21b042504180d130712290707070920110031d00f090329050f080d72210b0031d00f020931d0030c090329050f080d1201810c0002bd019c31d00c030903260305170d121a3e29100004b430f6030c090304230204100807061516310730130003db31d018030703db31d00f090329050f080d01930b0003db31d0180329050f080d296a0b005b2d02d331ef0921170d1307083a16041d0f0002bf01ca31a2100b04250410080d1a0f0329071001048931b20b2d10080d12080f0330370d0003db31d00f090329050f080d2c670c000f04050315140507100d01930b0031d00f09032905170d7208190b0003db31d00f090329050f0807062c670d0034a30f0504030425020307020e0706021107077213000f050407230204080808070601930d00018801b632ed040b09030425051707061307122b3c120031d0030c09032905170d72210b0002bf019c020b029101ca31d00f090329050f080d2c670d00018702d431d00f090329050f080d1201810d0002a401020c0c270204180d01930b0002eb01ca2ebb02e701020c09030423020410080d631020130003db31d0180329050f080d290a0203db31d0180329050f080d210804660d000189018801ca31d00f090329050f080d1301800e0001f630f60f0903042302050f080d62310e00018901b6019c31d00f0903290517080513570a1f1000029101ca31d00f090329050f0807061301800e0032ec040b09030425050f090531ab01c1040b09030423020410080106060193100001ca31a20f0903042505170d72021f0d000f09030423020418030a0201910c0002bf019c31d0030c090329050f080d1301800e002f8602ca0f0504072505177f041d0c0003db31d0180329050f080d121704660d00,880) else (0,0)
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
theorem u25State5 : ∃ b : Nat → Nat, b = (fun i => if i<4957 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i else (Classical.choose u25Fresh5) (i-4957)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e5b2c018801f831a402140329040807090d130708330716211600028f01ca31904202140329040807090d1307080a29071720150032a20190032904080716021107030e014e191000048931a4020c080329040807090d13073b0737110001e433d70b521a0f0169080031ba030d0f0d040807090d72210c0002bf01f6318608030d1c0408071613010204030c01210a0d150104b5318608030d1c0408071629041e17310f0031d0180329040431d01803270205170d0193090032df02ce0183030e2b3d070031d018032702050710080231d0031503270205170d01930a0034e8437e06090a290737090003db31d0180329050403db31d0180327020517080203db31d0180327020507100d01930b0003db31d0180327020517080303db31d0180327020507100d2d660c00029101ca2fb30185019c3e060a05090d0a0907033807112613002fb30185019818032706080205090d72210e0003db31d00315032905170d01930a00080329050e090d1208790a0031df09032e170d0193070002be30fd100401e00b09030431100409130719601100070902052307080605110a0131df09032905170d01930800328501c10f05040729080705240703020d2f38110003db31df09032905170d0193090001e401f731e8032608070716130304030815591000029101ca31df09032905170d01930a0001f631850903042302050e090d62310d0031df09032905170d722109002eac03ad0204018018060034e60201e4030002e931c3113f782808070004b23287431d020a04020c0a160b0031802017097106021008002eae03ad02019c040035a90f0829490602060a600a0031dc037a020103180700358a067a060401359e0878086a050034d3102001c9040035e6026403003293018028030031e10180020131db047c0418050034e60180660300328701801e030031dd01801c030034e8018064030031df09032e040431df09032905170d120181090031e8032e0f080d0193070003db31e00b04240510080d1a3b0b0203db31e00b04240510080d1a132807370e000c0657120879060031df09032e0f080d01930800018e2001de01020716220201041a06170e0001b501b633d913071229020104090509031d0f0003da31e62d05180d13071229070707290e0003db31df090304240510080d1a1207223e0f00,854) else (0,0)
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
theorem u25State6 : ∃ b : Nat → Nat, b = (fun i => if i<5012 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5) i else (Classical.choose u25Fresh6) (i-5012)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x411032905170d6a08010411032905170d1d4d090115032905170d620808010411032905170d1d0d400a01182905170d12580701182905170d12094f08010411032905170d125809012d30f90411032905170d2a3907290d000e01951d0e01290707071f0a0b00041103290507100d2a40290b0031eb2e170d0193050001c00f300302041b0c11090035bb0704282a1a3b071a1d0a0031eb2905170d0193060035aa0512571307110404600a0031eb29050611050231d01b290507100d0193080035ad027c0711300137080031d3010631d003182905170d0193080031eb2905170d120181070031eb2e0f080d0193060032c402eb13042b0e041513073b021f1d0e0031eb29050f040331eb29050708080d0193080031eb29050708080d6330090031d318020603db31eb02063190431829050f080d080102a9112b08240193060031eb2e0205000803db31eb29050f080d1201810900000603db31e8032e170d0193070003db31e8032e170d1d76080031e8032905170d01930700,380) else (0,0)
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
theorem u25State7 : ∃ b : Nat → Nat, b = (fun i => if i<5075 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State6) i else (Classical.choose u25Fresh7) (i-5075)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18834a3180329040f16120807086a0d0011032e24040100040005048731eb2e0f150193060004b531bd2e241a1237072909002d10020631e7043d070e1b18223e0900048731e70207048731d710043d070e1b18600a00038230fa2f1004440e333007290b00032d10070e1b18223e0900049d2ed302e707050c2c041a06050329290e0709160a130031e8032d10070e1b18223e0a00000703db31eb3d070e33060203db31eb3d070e2d062f31090002d431b870070e332f21100900000b048731d711032d10070e33220e300c00048731d711032d10070e33220a0302bd01ca2ee902ee11032d10070e2c290e07290f000008048931bd3d070e2d0603048931bd3d070e29040630300a002e170d019304002e170d1b7805002d31ab727e0f090731012f01090f291f1f10002d31ab01f00f090731311008670b002d31fd01bd231e010c1301090f293e0d00329c02020432860457202105002e170d6a04012e170d1b4f050111032e170d6a060111032e170d1d4d070111032e170d1258070111032e170d2a402908002905170d019305002905170d1b78060029050f080d0193060029050f080d1b780700110329050f080d019308001103290507100604142e070b050d2b3f2909000e2807050c2c04252b01290707071f0a1000110329050f080d2a69090018010515032905170d01930700182905170d6a0601182905170d1b4f290800,518) else (0,0)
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
theorem u25State8 : ∃ b : Nat → Nat, b = (fun i => if i<5112 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i else (Classical.choose u25Fresh8) (i-5112)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3db32990f080d5d06300800018802d331d80e330f080d5409360b00018802d32eea45051e600601a00e2e050f080d543f110001fc0309090b050003db2eea45051e600601a00e032b050f080706543f12000188338701b209251c030a13072120380d0001cf2907245d360600018902d232990f080d5d0630090001b502d22eea4a1e01ff07023a050f080d543f0f00019f1c251c030a0193070030cf02b32c07245d36070003db31d742030603db31d70f330f080d5d060901018802d32eea68065a0201a30f330f080805213310022d5b02d32eea68065a01a50f330f08040405540f30120003db2eea68065a01a5030e3117040405543f0f0035ee56570c0709030419090032c51c4c0601f906030e2a0737441f1d0e0002eb019c2eea03be15542204190900018831bd6e5c01a3030c2e0418030a130e0c2a3c1100018902d231d7420f080d5d080203db32990f080d550603018802d331e633170d0605018802d331e6331707061a3b0806300c0034ab060e6c780500018902d232990f080d550806300a00029101ca31d80e331707061342080607290e0003af1802040601930600029130b403aa041803040613073b0e0709200f0002bf019c31d0080e3317070613083a08060e0202be2b050e2e04180304061b133507290f0002bf32f40e2e05170d120f3c360b0003db31d7420307048931a90f3304070189038031a9420f080d550806300b000f331707065d060135b23d050f080d124b3609002e24019303004201b607122906012101150a00019d32b50405031a0f290706110107180e00019d2f3286040503173b070611200c00018834a31b29040f16120807086a0c0002e9019d2f8702e9402107030f290608300d0031eb2e240193040031d81305280f080e33220d310b0031eb2e24633005007a0807010905002d2d34fc08100329040f161208790d0003db31eb2e2463300600142e240193040004b531aa130524040807110513190722021c20110002eb019c32af0806550706310900048731ef400e5c37060003db31eb020503db31e80305292463300800,765) else (0,0)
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
theorem u25State9 : ∃ b : Nat → Nat, b = (fun i => if i<5163 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8) i else (Classical.choose u25Fresh9) (i-5163)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x3db2fb32402800f2e050f080d550e300d0001f903040f2e050f080d01930a0002be019d2fb302a40f33170409332207070d0204b52ebb03cb0405630729080002bf019c2fb302a40f330f0804093330300d0004b52ebb03cb040563071f080103db2fb302a40f0a29170d290a2907070c130a100035ed0a29242e052907070c1302080d0003db2fb302a40f2e050f08030a550e300d00019d2fb32501e01f0f020725050f08030a5c0f28110002be01cb2faa01ff030c092a2412173307260e012f01cb318a1f1808465c17160a0b0002be019d2fb3251801e70f33170d3322070707291000018501e5019d2fb302a40f090822245c070708210f0002be019d2fb32501ff0f092a241204460e0d0101cb2faa01d02b04030c092a245c0707290e00029030ea3301fe0a0c030625050f08030a01930f0002bf019c2fb302a40f2e050f08030a550e300e000487309a01bd03150822245c070708170d012faa01d02b04030c09250517030a5c070e0303db2fb32402800f0925050f08030a1350071f0a110002bf019c2fb302a40f0a24050f08030a550e300f00018932f22f0f01025421083307071f0d010487309a01bd030c0a0722241f0f05240507070817120101f830fa2f20462e2d0807031c0b01018931a201d02b04030c332421083307071f0a100002bf01ca2fec01bd0f032b050f08030a12210e0302bf31b601bd030c0a24050f08030406121b062907301300018931a201d0280304030c332421083307071f0a110002801924050f08030a0193090003db2fb302a40f2e050f080d32230e300d0003db2fb302a40f2e050f080d090503db2fb302a40f2e050f08030a32230e07290f00028f2f019d309a1801a5122b050f08030a131f230e1020130002bd38050f08030a0193080001e431aa02a40f0a2405170d1220610c0002bf019c2fb302a40f2e05170d090602bf019c2fb302a40f2e0517030a322307070729100031fa0201de100216270c454c0a002ef102b101150a2202041801020a3240210f0002bf01ca31a9033f170d131f2307070709200f0002bf31b601bd122b0517030a12202a070d0132990f080d5d063007002d03da2f8602a3030f2b0414040d2108052902040602050a060f0a180003da3299170d55080607290900308a01e0180d1a140431071f0a0b0002bd019c2fb302e105170d1a1427080607290e0004872fec01fa0517030a1a142708060709160a10002d048730f948250418030a1a050c072306081020120034a101ff241a142f06032d0290019c31d74205082d0290019c31d73d05170d2134080607290e002d2d338401f8071230241220610b0033df01f8070363630709030411080c002d33845c01a3030f06251c030a210805043107100f0a140002bd019c2fb302a4122b05170d5508060705240f00,1024) else (0,0)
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
theorem u25State10 : ∃ b : Nat → Nat, b = (fun i => if i<5218 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State9) i else (Classical.choose u25Fresh10) (i-5218)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2d01e201ca2fb32501ff060b2d01e201ca2fb32501d02f0f092a242e2e070709031d1200028f01f82fa902800f0925050f0804092e2e073010004338040110030407050c080b002fb302a40f2e050f08030a630a0101b631ce018877030f06251c0304061303183530110001ca2fd842018e2f030c030629252e2e07070810012fd84201b90412062a2472210a002d01e201ca2fb32501ff0f09250517030a2e2e0707092013002d2d01e201ca2fb32501ff0f092a241204182d080729120001f82faa01fb04030c09250517030a5c07070920110002bd01ca2fd84201bd0f03062a240a0432f22f0f0102545c0707290a002fb32402800f2e050f08030a63300c002d2d33bc34018c341005170d060c047d0e0004872ee901b101c03e255b0807050b0f02080e0031d70f0a24050f080d63300a002d2d338401ff0f330f15210809230707070c1508120002bd01f82ebb01cf019f0f321804092e2e0707290f002fb302a40f0a24050f080d63300b002fa901f94202050b04080d020257060207030207130a14002fb302a40f0a24050f080d550e300c0002bd31b601ba034224171b2a07070504180e0157160b080504230707070c150c012e02bd31b601ba034224322a0707050418080f0003db31d70f0a24050f080d63300b0003db2fd86010018f0f330609080409540f0729100003db2fb302a40f0a24050f080d63300c0033b301f807030e0829371f033e031d0d0003db2fb302a40f0a290f08040933210f300e0002b14202041807060202018f0a0031d70f0a24050f08030a630a012d01b601f62fb32501ff060c2d01b601f62fb32501f8070f0a290f080d210d04230e3013002d2d01e201ca2fd84201b6070f03300f15210d042307071014012d028f01ca2fd84201b607030e3124131b0423070707092014002e2d01e201ca2fb32501f8070f33242e0423070f0302bd01f82ebb6f01f80703632e28060b0331a201d0280304030c33245c070b022d01e201f82f852501d028070f3324121c0429080729120003db31d70f0a24050f08030a630b0103db31d007050a0a290f08040933300d0103db31d70f2e050f080d550e0a0103db2fb402a30f0925050f08030a63300d00018803812ebb775801980412031b14180d1b06160f160707100d0c1700018803812ebb01cf019c1232180d210c0a250707100f0a120002eb019c2fb4029c44050f08030a164d17190e0004892f8602a30f0a24050f080d550707300e00338f02a31924050f080d32230707131d0e0002a31924050f08030a0193090003db2fb302a40f2e050f080d550e300c00,948) else (0,0)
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
theorem u25State11 : ∃ b : Nat → Nat, b = (fun i => if i<5274 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i else (Classical.choose u25Fresh11) (i-5274)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x31d70f0a290f080d63300900000a03db31d70f0a290f080d6307290b0031d73d050f080d633008005d02a531a8010b0e260309020c0d164607070c1d120031d701082fb302a43d050f08030a63300a00338a01ae0a25050f08030a13037d0c0031d71924050f08030a080231d70f2e050f080d6330090031d70f2e050f080d6307290a0001f82faa01f80304030c331f055c0707091808100031d70f2e050f08030a6307290b002d33bc34018c04301005170d061b0805090f0f07070709070f0a18002fb302a40f2e050f080d63300a00,209) else (0,0)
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
theorem u25State12 : ∃ b : Nat → Nat, b = (fun i => if i<5325 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State11) i else (Classical.choose u25Fresh12) (i-5325)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited1 (i : Nat) (h : i < 4753) : (Classical.choose u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) i := by
  rw [Classical.choose_spec u25State1]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt1 (i : Nat) (h : i < 45) : (Classical.choose u25State1) (4753+i) = (Classical.choose u25Fresh1) i := by
  rw [Classical.choose_spec u25State1]
  have hn : ¬ 4753+i < 4753 := by omega
  simp only [if_neg hn]
  rw [show 4753+i-4753=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited2 (i : Nat) (h : i < 4798) : (Classical.choose u25State2) i = (Classical.choose u25State1) i := by
  rw [Classical.choose_spec u25State2]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt2 (i : Nat) (h : i < 57) : (Classical.choose u25State2) (4798+i) = (Classical.choose u25Fresh2) i := by
  rw [Classical.choose_spec u25State2]
  have hn : ¬ 4798+i < 4798 := by omega
  simp only [if_neg hn]
  rw [show 4798+i-4798=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited3 (i : Nat) (h : i < 4855) : (Classical.choose u25State3) i = (Classical.choose u25State2) i := by
  rw [Classical.choose_spec u25State3]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt3 (i : Nat) (h : i < 53) : (Classical.choose u25State3) (4855+i) = (Classical.choose u25Fresh3) i := by
  rw [Classical.choose_spec u25State3]
  have hn : ¬ 4855+i < 4855 := by omega
  simp only [if_neg hn]
  rw [show 4855+i-4855=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited4 (i : Nat) (h : i < 4908) : (Classical.choose u25State4) i = (Classical.choose u25State3) i := by
  rw [Classical.choose_spec u25State4]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt4 (i : Nat) (h : i < 49) : (Classical.choose u25State4) (4908+i) = (Classical.choose u25Fresh4) i := by
  rw [Classical.choose_spec u25State4]
  have hn : ¬ 4908+i < 4908 := by omega
  simp only [if_neg hn]
  rw [show 4908+i-4908=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited5 (i : Nat) (h : i < 4957) : (Classical.choose u25State5) i = (Classical.choose u25State4) i := by
  rw [Classical.choose_spec u25State5]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt5 (i : Nat) (h : i < 55) : (Classical.choose u25State5) (4957+i) = (Classical.choose u25Fresh5) i := by
  rw [Classical.choose_spec u25State5]
  have hn : ¬ 4957+i < 4957 := by omega
  simp only [if_neg hn]
  rw [show 4957+i-4957=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited6 (i : Nat) (h : i < 5012) : (Classical.choose u25State6) i = (Classical.choose u25State5) i := by
  rw [Classical.choose_spec u25State6]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt6 (i : Nat) (h : i < 63) : (Classical.choose u25State6) (5012+i) = (Classical.choose u25Fresh6) i := by
  rw [Classical.choose_spec u25State6]
  have hn : ¬ 5012+i < 5012 := by omega
  simp only [if_neg hn]
  rw [show 5012+i-5012=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited7 (i : Nat) (h : i < 5075) : (Classical.choose u25State7) i = (Classical.choose u25State6) i := by
  rw [Classical.choose_spec u25State7]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt7 (i : Nat) (h : i < 37) : (Classical.choose u25State7) (5075+i) = (Classical.choose u25Fresh7) i := by
  rw [Classical.choose_spec u25State7]
  have hn : ¬ 5075+i < 5075 := by omega
  simp only [if_neg hn]
  rw [show 5075+i-5075=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited8 (i : Nat) (h : i < 5112) : (Classical.choose u25State8) i = (Classical.choose u25State7) i := by
  rw [Classical.choose_spec u25State8]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt8 (i : Nat) (h : i < 51) : (Classical.choose u25State8) (5112+i) = (Classical.choose u25Fresh8) i := by
  rw [Classical.choose_spec u25State8]
  have hn : ¬ 5112+i < 5112 := by omega
  simp only [if_neg hn]
  rw [show 5112+i-5112=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited9 (i : Nat) (h : i < 5163) : (Classical.choose u25State9) i = (Classical.choose u25State8) i := by
  rw [Classical.choose_spec u25State9]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt9 (i : Nat) (h : i < 55) : (Classical.choose u25State9) (5163+i) = (Classical.choose u25Fresh9) i := by
  rw [Classical.choose_spec u25State9]
  have hn : ¬ 5163+i < 5163 := by omega
  simp only [if_neg hn]
  rw [show 5163+i-5163=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited10 (i : Nat) (h : i < 5218) : (Classical.choose u25State10) i = (Classical.choose u25State9) i := by
  rw [Classical.choose_spec u25State10]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt10 (i : Nat) (h : i < 56) : (Classical.choose u25State10) (5218+i) = (Classical.choose u25Fresh10) i := by
  rw [Classical.choose_spec u25State10]
  have hn : ¬ 5218+i < 5218 := by omega
  simp only [if_neg hn]
  rw [show 5218+i-5218=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited11 (i : Nat) (h : i < 5274) : (Classical.choose u25State11) i = (Classical.choose u25State10) i := by
  rw [Classical.choose_spec u25State11]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt11 (i : Nat) (h : i < 51) : (Classical.choose u25State11) (5274+i) = (Classical.choose u25Fresh11) i := by
  rw [Classical.choose_spec u25State11]
  have hn : ¬ 5274+i < 5274 := by omega
  simp only [if_neg hn]
  rw [show 5274+i-5274=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25Inherited12 (i : Nat) (h : i < 5325) : (Classical.choose u25State12) i = (Classical.choose u25State11) i := by
  rw [Classical.choose_spec u25State12]
  simp only [if_pos h]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FreshAt12 (i : Nat) (h : i < 15) : (Classical.choose u25State12) (5325+i) = (Classical.choose u25Fresh12) i := by
  rw [Classical.choose_spec u25State12]
  have hn : ¬ 5325+i < 5325 := by omega
  simp only [if_neg hn]
  rw [show 5325+i-5325=i by omega]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBank : ∃ b : Nat → Nat, b = (fun i => if i<4753 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) i else if i<4798 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) else if i<4855 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) else if i<4908 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) else if i<4957 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4908) else if i<5012 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4957) else if i<5075 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-5012) else if i<5112 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-5075) else if i<5163 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-5112) else if i<5218 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-5163) else if i<5274 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (i-5218) else if i<5325 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh11) (i-5274) else (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh12) (i-5325)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u25FlatBankEq (i : Nat) (hi : i < 5340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State12) i = (Classical.choose u25FlatBank) i := by
  rw [Classical.choose_spec u25FlatBank]
  by_cases h0 : i < 4753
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
  by_cases h1 : i < 4798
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
    simpa only [show 4753+(i-4753)=i by omega] using u25FreshAt1 (i-4753) (by omega)
  by_cases h2 : i < 4855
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
    simpa only [show 4798+(i-4798)=i by omega] using u25FreshAt2 (i-4798) (by omega)
  by_cases h3 : i < 4908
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
    simpa only [show 4855+(i-4855)=i by omega] using u25FreshAt3 (i-4855) (by omega)
  by_cases h4 : i < 4957
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    rw [u25Inherited5 i (by omega)]
    simpa only [show 4908+(i-4908)=i by omega] using u25FreshAt4 (i-4908) (by omega)
  by_cases h5 : i < 5012
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    rw [u25Inherited6 i (by omega)]
    simpa only [show 4957+(i-4957)=i by omega] using u25FreshAt5 (i-4957) (by omega)
  by_cases h6 : i < 5075
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    rw [u25Inherited7 i (by omega)]
    simpa only [show 5012+(i-5012)=i by omega] using u25FreshAt6 (i-5012) (by omega)
  by_cases h7 : i < 5112
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    rw [u25Inherited8 i (by omega)]
    simpa only [show 5075+(i-5075)=i by omega] using u25FreshAt7 (i-5075) (by omega)
  by_cases h8 : i < 5163
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    rw [u25Inherited9 i (by omega)]
    simpa only [show 5112+(i-5112)=i by omega] using u25FreshAt8 (i-5112) (by omega)
  by_cases h9 : i < 5218
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    rw [u25Inherited10 i (by omega)]
    simpa only [show 5163+(i-5163)=i by omega] using u25FreshAt9 (i-5163) (by omega)
  by_cases h10 : i < 5274
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]
    rw [u25Inherited12 i (by omega)]
    rw [u25Inherited11 i (by omega)]
    simpa only [show 5218+(i-5218)=i by omega] using u25FreshAt10 (i-5218) (by omega)
  by_cases h11 : i < 5325
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    rw [u25Inherited12 i (by omega)]
    simpa only [show 5274+(i-5274)=i by omega] using u25FreshAt11 (i-5274) (by omega)
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
  simpa only [show 5325+(i-5325)=i by omega] using u25FreshAt12 (i-5325) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<4753, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<5340, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<5340, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<4727, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
