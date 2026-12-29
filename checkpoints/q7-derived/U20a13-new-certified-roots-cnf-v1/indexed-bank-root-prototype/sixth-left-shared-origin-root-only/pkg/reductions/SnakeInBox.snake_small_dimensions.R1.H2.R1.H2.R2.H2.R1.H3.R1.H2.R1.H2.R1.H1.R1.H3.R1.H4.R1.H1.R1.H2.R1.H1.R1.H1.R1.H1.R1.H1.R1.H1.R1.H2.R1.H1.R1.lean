import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh1 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x319103a0061b0729010e11030418080901020c051c2014002ebc1903a040201103041d010b030309051c1b05120033c2750a113f11100f1101020c210d0234b70a113f11100f080901020c051c0e02018930f603c10a1104032b05081104040812040118211302018834b70a113f11100f080901020c051c0f0234b70a113f040c34b70a11073811030d0f080901020c21011f110030f603b30e1b040319100708370142170e002ee802e0530e13080403191007080a0a210c01022e10030c1600018930f603b30e0a090f30085002200c01018d0180116b0321020d0c02051b0c01018930f603b40d0a09080730081108082f21011f11005b34ce180701590600368b70010b0102111c011a050b0001b534b7018a05031d1c01060d0c0b00018930f603b407060a0908073008113f21011f10003299029e018a05031d1c01060d0c0b00018934aa07060a09080719170850210d02018834b70210018834aa0d0a11073811100f080901020c051c011f130002bd700c03030e1c0615050a0034b70b10501f1101020c2110100c0001b43299040195240c470e1b07290f11040b101101020c21021e170034a5040e2238156715080001b43299040195240c470e1b07290f11040b101101020c051c020a1419002d34ab7d087d02091012113e0b002e30f601a70195240c556b0f101101020c05021a02030214010202ea0180403f050c1007190a0003b30e1b0729010501080a4621021e0e0001b4328905030804028c0e5a11040b101101020c21011f140001b432910c01c5470e3b2808040b101101020c2101041b14000b04019524045d6b0f10110102040821011a110101c8045d7a150c0102043410050c00019501856b0f09071101020c073a0c0001b43291080401c5470e22300811040b13020c01020c21011f160032f1040e223008154834090001b432910c01c5470e22300811040b13020c01020c2101041b1600,704) else (0,0)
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
theorem u13State1 : ∃ b : Nat → Nat, b = (fun i => if i<3909 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank5379) i else (Classical.choose u13Fresh1) (i-3909)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh2 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5a31bc020c0a02b62d1b0f0c051f210f2918020a14130033c2750a113f11100f1101020c051c200f0003c42eba5402ed0a113f030e040c0311020203050106030203051c020a080c1c002eba54028b620a113f11040c2f210c0133c2750a11073811100f1101020c051c20100003962eba5402ed0a030e0738030608040c140219051c020a080c170034b70a11073811040c0f080901020c051c021e1200018934b70a0908073811041b05011a051c020604080c1400018934b70a11073811100f0701180c03018834b70a11073811040c0f080901020c21021e12002e319103a0061b0729010e1107180602090f052e319103a0063a2011071d0c03030921200f00018830f603c11b07290f3007011821021e0e0033c2750a113f11030d0f1101020c051c2010005b34e607011049060033c2750a11073811030d0f1101020c051c201100018934b70a11073811030d0f080901020c051c110203b30e130807290106080a4621021e0e005b34e60701401906002eba02ec4708060a113f0306083f21200e00018934aa0d0a1107381108080f20210d02018934b70a11073811030418080901020c051c11022f5a34aa0d0a11073811100f2021021e0f00018833c2750a113f11030d0f1101020c051c2011002eba03bb063a2011240219051c020a080c0f0030f603ac0f061b043b111f0809010204082120110033c264116b030418120204080b04018833c26f060a11073811031c0b08319102b16f061b07290f110304181101020c051c021e1400,560) else (0,0)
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
theorem u13State2 : ∃ b : Nat → Nat, b = (fun i => if i<3947 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State1) i else (Classical.choose u13Fresh2) (i-3947)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh3 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18833c2750a110738111f1101020c21200f0034b70a0d040403191f3002411e0c0030f65402ed0a032d1907110202241721200f00339101a60d06040404032912066a1e0d0030f65402ed0a032d19071102022417051c20100032fe02ed0a032040027c0800030e072a06080a690801018834b70a110738110f10080901020c21021e11002e2d319d01c701980e0a090804034108040b150c01020c4115005c01ff040e0a657c07002e30f65402df0e0a0908041b200908040b150c030309051c020519190001b431ca02df0e0a09083f090c3b02210d0130f603c11b300f090f18081821021e0d00029b0194120a09030507290711010b7c0e0008310402080a0187070001c7083007030503060188090030f603c11f4c030c1006020901020c21200f00018833c2750a113f111f110906018834b70a110738110f10080901020c210f02018834b70a110738110f10080901020c051c10022e33b2520819120f0c070d1c020d110403081006020901020c21011f1b000194120f040305070d1c0711010b7c0e0001e231fe01853a20110708210906018834b70a11073811040b1007010901020f0431fe01853a20110f031e030c0a0301b430f6029c01970e0a0908073008153b210e02018834b70a11073811030c10080901020e05018834b70a110738140c1003040109030c051c110230f6029c01970e1b040329020508140c13040109030c031e011f17003191028001980e0a090804033879180c0001b430f603b30e0a090f30085002201f0d0033c2750a113f11100f1101020c21200e00,578) else (0,0)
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
theorem u13State3 : ∃ b : Nat → Nat, b = (fun i => if i<3976 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State2) i else (Classical.choose u13Fresh3) (i-3976)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh4 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2c018834b71b3f11030d10070a020c031e0f0201b434b1061308043b11031d1001020c021f011f12000f060a0908201f0a27600a00028d116b03230d0c02201f0a0035910a090807380a170804338c02850a110738212f031e200b0034b71b501f1101020c2110100b0001b43299040195240c550a11073811040b10111006018834b70a113f110f10080901020c21021e100001b4328905030804018d018d0a113f11040b101101020c21011f160034b71b50100f050733c2751b501f11060633c2751b501f080901020c2110100d002201ce0f0a090e01051a300a0008121e010501080901691e0b00349a01a60a090807053c0c0b130e01054a0f00018934b70a113f110f0d0307010a0e21021e100001b530f602cc751f4c030c101101020c21020e10110033c2750a113f111f1101020a04018934b70a113f11040b1003040109030c21011f1200319102f321120a11043b151e04011107031e01071201319102800194120a0908040338153b031e0818100001b530f603c11f2e1e030c10080901020c21011f110031a401856b0f051c01040a22100f0c0003c332a93a20252b05180401130c0c00018833c2750a113f111f1101020c21200e00018734e51f5b1203040801020444050d0004882df002ed0a030e043b03100203081504080102040821201600018734e51f530815040801020444050d0003e04c030c15020a03090321020a08020a1000018834b70a113f110f1008090102040821021e1100,546) else (0,0)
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
theorem u13State4 : ∃ b : Nat → Nat, b = (fun i => if i<4008 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State3) i else (Classical.choose u13Fresh4) (i-4008)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh5 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35a8101063027c0600018834b1061b120d201102021c0808030c211001018834b71b3f11040c100808030c0c03018830f602ec282007060a113f11280f08031e20110035e5060a11201f0a0b0c700a0035b9060a09083f0a07041c1f031e200e00018834b71b3f11030d101001020c21011f0f002d018834b70a08106d041702031c01130c0f00018834b71b030d018834b713083f11030d101001020c031e0f022d018834b1061b1f2011031d130b042c018834b71b3f11030d101001020c210e022c018834b71b3f11030d101001020c031e0f0234a908061209201f141d08080102040821011f1200029e1f6e0204080102040d1c010b0c0305100032a601fc070e0a0819403f03021c200d00018830f603b407060a11201f1103250801020408031e011f150002a10f110710080a0187080031a403c12b4003042108010605030c0335910a080907191f0a172f031e200d002c018834b713083f11030d10080b0c031e0f022c018834b73a2011030d10130a04018834b71b3f111010070901020c21011f0f0035e5060a09083f0a0b1c600a00018834b71b3f11030d10070901020c210e022d018834b10613083f11031d130c021f011f100001b5028e32a3063a20252b050f0d01130c0e002c018834b71b3f11030d10070901020c21011f1100,483) else (0,0)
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
theorem u13State5 : ∃ b : Nat → Nat, b = (fun i => if i<4039 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State4) i else (Classical.choose u13Fresh5) (i-4039)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh6 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x33e255130810200f09080738031e200e0034aa07061b3f11030d101001020c031e011f11005c028e0180400738031e2009005a028e31c602610a0809043b140d120e01020c031e120e150001b534a110060a08480908241b03021c01130c110034b71b3f11030d1007095b2e34a60309051b3f11031d070901020c031e011f14005b2e34a2070e2a2316080201100f04010a020c031e010619170034a21513080403191f3101050b301f0e00018934a2070e2a23160802101004010a020c03020d0f010616015b34ed01103019060001872e34a2040309051b3f090801021d070901020c031e011f170001872e34a909052a23160801021013010a020c031e0106191600071809080f1117080a27600b001f09081808100708092848180c0033e240151308102f11031d1f031e200e005b2e34a10809050a61032e0a062e2d2e34aa0d1b3f11031d070901020c031e011f130001b55b028f31b8300f110718090b0419070901020c21011a0516001f09080f1107100808031f0908201b040928600900018701e233832a410102040c1e020c031f1f0f0001872e34a4131f4c0102041b050901020f3e10005b2e34a1160a610304200901020c031e0110015b2e34a1160a20410304200901020c031f1f110001872e34a4131f4c01130e02030901020f3e1000018934b10613083f11030d1011020c031e0f02018834b71b3f1110101001020c21011f0e00,523) else (0,0)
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
theorem u13State6 : ∃ b : Nat → Nat, b = (fun i => if i<4067 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State5) i else (Classical.choose u13Fresh6) (i-4067)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh7 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e33d6610a080d4c0304082101022e1f0f00566b03040821030c21011a050c0034a21513082718110304191001020c031e011f12005b33867560100408010215180b055b33fb530d1003090102111c0106050f05100031d402ce151308102f11030419100c0701862e34a1160a113f09080304082101020c031e011f14002e33d64e131f4c01020408130e01020f3e1000359540160a610304082101020c21011a05100034b71b3f1110101001020c210b0234b71b3f1110101001020c0a042e5b34aa0d1b3f11041c110e031e011f0f0001d718090703020c0188080035ba060a1120347c070034b71b3f11030d101001020c21011f0e0032ad3a0c03f8100c030e031c011a0c0135dd7a0201040d1020020202011104011307110101e0100c0320082005080002ae7b021e6103040d10203c0b0001b5028e32950e061b122d13120c040c030c050f0d120234b71b3f11030d1010080701872e34a2070e13083f11031d080801020c031e011f140001b534a2070e1308040311081018280402021719120401b534a2070e03102008282c0202201008010619120034b106020e34aa0d1b3f11030d101001020c031e011f1000018734e51f4f04210801020444050c0033e2551b102f09080738031e200c005b2e34b71308271811030419080801020c031e0113015b2e34a4132a4103042901020c031f1f0f00,506) else (0,0)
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
theorem u13State7 : ∃ b : Nat → Nat, b = (fun i => if i<4095 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State6) i else (Classical.choose u13Fresh7) (i-4095)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh8 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x5e2a630204080102040821010614050f002e33e141070e1b042c240b11040c01024d1000018834aa020e018834a5050d1b3f1120040c01020c031e011f110033832a232d13021b030d11010b06020c0f0001a21e07080a090e010e0306081001110f012e33e1561f2e1e07081302040801020c031e01060b0e1500018834b71b102f11201001020c031e011f0f002c018834b71b102020040b1102010d01020c031e201300018634e51b1020200403081102010608020c031e1b0514002201ce07080a09010608024d0b0000102c018834b71b102f1120040c01020c031e011f1100018634e51b10202004030811040c01020c031e011a05140001f007080a17011f300800000e018834b71b3f11031d1001020c031e011f0f0032a97a3010310500018833b2240c480d1b3f110f05100c01020c031e2013002c018834b71b3f11031d1001020c031e0e0234a2070e13080f111f11031d1001020c21011f120001b532a14c2808041c1f0a090801b532a14c2808041c1f09010a0c111001024805120033e240070e1b102f11031d1f031e200e00566b030c2101020c21011a050c0001862e34a1080e0a61030c05100d0e031e011f110001922b400f3003041a080102ab01833c400311101b031e200b002c018834aa0d1b3f11031d1001020c031e011f110002a26e0408190801020444050b00,500) else (0,0)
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
theorem u13State8 : ∃ b : Nat → Nat, b = (fun i => if i<4125 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State7) i else (Classical.choose u13Fresh8) (i-4125)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh9 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x457c031110201c020a08020a0c002c04e230d00d0a11102f030e0f150c01020c031e021e140001fc03030108241107350900039a5d03110a05002c018834b71b3f050a2c018834b71b102f111010041b031e02120f012c35b20d0a11102f03070710141b031e020a080c130034b71b3f11201001020c21010b01018834b71b12071720020d111001020c050c030e1f13002c018834b70f0c1207172002020b1102070701020c411400018834b70a230737020d150c03110c032d0f00039d010836eb100c03110c032805090034b71b3f11201001020c031e011f0d0033e243120f1c200f11043b031e200d0034b7010d34aa0d1b3f1120040c01020c031e011f0f0001b530f603c12b400f151b031e01130c0d00018834b71b3f11201001020c031e011f0e0031c8061f071109080f111e010a2709080e031e061505150034a203040e0f0c30241c090701020f1e061a1100018834aa0d1b3f11201001020c031e011f0f0034a5120f0c0f1818150319020716031e010506141300018834b71b3f1120040c01020c031e010e0103c332a96b0f0a1701020c031f0b0101862e34a90e1b0f21240b11040c01020c21011f1200,434) else (0,0)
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
theorem u13State9 : ∃ b : Nat → Nat, b = (fun i => if i<4155 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State8) i else (Classical.choose u13Fresh9) (i-4155)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh10 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x1872e3281018306019a130a02070c0e15091206080102041d0c01020c19042ebc02ea5f1110101f0a073f031e021e0e00018834b71b3f11201001020c0a0335aa04040d0a050c310e0a07040b1109080e031e20140035a905110a2041040b1a08113e0c00018834b71b0f3011040c1010030c031e200f0034a5120f0c0f3003121c090701020c031e061a1200018834b71b102f11201001020c031e200e005a35910a11201f0a0b0c700a00018834b71b3f1120040c01020c031e200e002f0187319e01b708022017010248050c0034a20708061b20110e31600a00018834aa0d1b3f1120040c01020c031e200f0033a40677160a204104030b060118110638100001ff060a110f1101b00700018831d4028e550a11102f030e3f0b032c018834b71b3f112007082c018834b71b3f11031d040c01020c031e2010005a33d5625a08090f2101020c410c0001b532a14c0729041c1f0a0a0c11100102480511002c018834aa0d1b3f11031d040c01020c031e10012fc21c42018e018040152a110709011f07083003020814201500211c01e003120a08090f21010d32600e002e32a601bb41150a150b410304081504080102111c13022c018834a1090d0a110f3011030c150c01020c031e021e1500018833e2480d1b3f11030c150c01020c031e06061413002e338401a0131f0e1e060c0e010204082101020f201e140044111f4c030408150c030c0309150c0f1001457c030c150c03111c021405050d002c018834b71b102f1120040c01020c031e20100034a90e1b102f11030c11040a063192038f080e0a11102f11030c150f0c031e021e1200,598) else (0,0)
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
theorem u13State10 : ∃ b : Nat → Nat, b = (fun i => if i<4181 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State9) i else (Classical.choose u13Fresh10) (i-4181)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh11 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18834b71b102f11031d040c030b050188028e31983c2827061b102f11031d040f0c021f021e1400039631983c3f10060a214003210f0c0c152010002c018834b71b102f1120040c030c021f021e10002c35a904120a21400f150c030c020a05101b0512002c018831b203851b3f11040c10040c030c210f022c018834b71b102f11031d040c030c021f02100108121e010608090169090133e141070e1b1b1520030c11040c0311071502120101b434b70a113f2030020e130a012c01883192038f160a11102f11030c150c030c020f10021e150040030408150f0c05070510020a08020a10002c018834b1061b102f070a018834a20f061b100f2011031d040f0c021f021e1200349c020a3d432b043a030202030507240510002c018834a110060a6103210f0c020307350f0034b71b3f112010060634b71b3f1120050801b534a2151b042d0e140c11040c01020c031e20120035aa160a20410f150c01020c210219050f0034b71b3f1110050901b534a2151b0f220e140d10040c01020c031e20120034a2070e1b20110e0928600a0001b534a2080d1b0f220e140d10100c0634a1161b3f111010040c01020c031e200f0001872e3281414206019a131308040e150912060801020419040c01020c031e021e1e00,471) else (0,0)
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
theorem u13State11 : ∃ b : Nat → Nat, b = (fun i => if i<4213 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State10) i else (Classical.choose u13Fresh11) (i-4213)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh12 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x35c00a110f031e0111101e421e0c0033836c3e02132c060036da2d03110c0328050800018934b71b102f1120130c021f021e0d0035ae120a050c121e01211e600b0034a5120f0c1b15010e12033b020a04310f005b30f602ec550a1110022d113f1110021e0f0003c531f5060a113f11043b21200b00018934b70a11102f113f021f02031b0d00022f8103842324090a46081b1e0b00018834b71b3f11201001020c21200c00018833b22848151b0f220e110f0a071001021d3012002c018834a2151b30011f040b11110e11102010002e34b71b0f21120e030c111001020c02211001140a110f031e0111101e421e0c0034b76b01020c2101020c02030c300d00060a110f031f0e0a691e0a00018834b71b102f11201001020c21200d0030f602ec470e0a1110022d113f1110021e0f0001b534b76c0e240c020307350a00018833e2480d0a0b06102f110f300c042c018834b70f0c102f11040b110603080e021f021e13002c35a9160a2140040b1703080e0c0510201000018834b71b020e2f11101010030c0c04018833e2281710061506020e2f11041c1f021f021e13002c018834b70f0c1b160e11040c1010030c021f201200018834b71b102f1120040c030c0b040188028e31d42827061b10260911041c1f0e040188028e31d43f10060a1110260911043b021f021e1200,495) else (0,0)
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
theorem u13State12 : ∃ b : Nat → Nat, b = (fun i => if i<4239 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State11) i else (Classical.choose u13Fresh12) (i-4239)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh13 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x36da30030e0c032805080034b71b07092f1110070734b71b07092f11030d10130309021f200f0001cf30031d08200507000189028e32940f061b070b2d13120c1f050f0d01130c13007b02140a61030d0410203c0b0034b71b5031040634b71b50032e020c031e100a012e32da2a01a0060d13080f033e03042a020c21020e130134b71b50032e020c031e010f100c0034841e1513080403191f31110b0434841e1513080403191f31020f111e011f10003391019115130804032918280a0102a81f09080f03060810400a0134a2151b0719110e316009002e2d2e34a1160a2041032e020c031f1f0f0034b1061b50032e020c031e010f0c0134b71b104031050634b71b1040032e020c031e10100c00018834b71b07380507018834b71b07092f111010130c21200d0034b1061b070b0e1f13021c600b005a5a34b71b073811040c101f0b02018834b71b07092f11030d10130c21200e002d018834b1061b073811031d130c02031c011f11002c018834b71b07092f11030d10130c210e0135910a1107380a172f031e200b0034b71b503001020c2110100a00,410) else (0,0)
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
theorem u13State13 : ∃ b : Nat → Nat, b = (fun i => if i<4268 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State12) i else (Classical.choose u13Fresh13) (i-4268)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh14 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18834b71b070940100f12020c031e0d0134b1061b070940041b12020c030e100e01018834b71b1040031c12020c031e200d0034a6112b40031c140408031e020d110e004547350321180807150212020203050f0003ea401f140c030e100f09080b00018834a6110a1104030940030d140c010e031e1104018834a60b060a1107094003210c010e030e10020d050c1500000c018834b70b1010401f12020c031e200d0034b70b20401f12020408031e0f110d00018834b70b10070940100f12020c031e200f00018834b1060b170940041b12020c030e100f111100000d018834b70b101040031c12020c031e0d0131bd019d2001b7060b10070910301f050c0f03160820130001bd01c03807031e6028080034b70b2040031c12020c030e100c02018834a110060b63210d020c210f0c0134b72b401f12020c031e010e110c0003ea40300f030e100f03020c0b00018834aa0d1f2e3d080901020f021c01110e100076018f0c010e051c010e0507050c0034b71b5031020c2110100900018934b71b0708214013030902201f0d00,399) else (0,0)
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
theorem u13State14 : ∃ b : Nat → Nat, b = (fun i => if i<4296 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State13) i else (Classical.choose u13Fresh14) (i-4296)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh15 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18834b71b07491f12020c030e10011f0e00564d400e010e031e010e0507050d0033c176018f0c010e21010e050c0b0034b71b10030734b71b07094031020c031e200b0033e2550a11070940102f031608021e0e0032ad04ce0c01141b010e0507050b00018834b71b104031020c031e200b00018834b71b104020040c01060503031e0f050c110031f8029750060a111b0510201010040c07050807150212040305180003ea40300f030e100f08035a34b70a111040240c010e031e010e0504081100018834b71b07094031020c031e200c005a34b71b070940240d020c030e10021e0f00018834b70a110709403f030d110b032e34b72b202003210d020c030e10020d111000018834b71b07094031020c031e011f0d00018832da2001bd03071107196f0811280d0001e50c141c0609030207050a00000b018834b71b100408018834b71b0709401f12020c031e200d00,338) else (0,0)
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
theorem u13State15 : ∃ b : Nat → Nat, b = (fun i => if i<4321 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State14) i else (Classical.choose u13Fresh15) (i-4321)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh16 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x188348a2d2a08104829180f110b00018834b71b07491f12020c030e10200d005a31bc020c0a5e01c828151b0f513808011e111100018834b71b07491f12020c03020c10200e0001883492250a110708184811030c080910020d111200018832ac401801a60d0a201813084d081b1e0f0033e1560a150329201f12020c030e10020d111100018834b70b1007491f12020c031e200d00018834b70b1f0810291f050c0117180f110f00018834b70b1007491f12020c030e0c02018834b70b1007491f12020c03020c10200f0001b55b33e7144c1f12021d100f0c050d002c018834b203102c0188349220050b10070809381f12020c050c10021e14002c018834b2050b08080708091f0b0e240d020903050c10020a14180001883384019d04120b1f2b080e240c010e051c020a080c1400018832aa300401d4050b08080403113803210d020903050c1020170034e51f4c0f150d021d07090f0c050d00018833e24f060b100403082120240c010e030e100f111400018834b1061b040308215f08390b00018834b1061b0708215f0810290b00018833e1560b1708221f1f1101022d200e00018834b71b07491f12020c031e011f0d00,438) else (0,0)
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
theorem u13State16 : ∃ b : Nat → Nat, b = (fun i => if i<4343 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State15) i else (Classical.choose u13Fresh16) (i-4343)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh17 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x2e31ca2b102101fc151b0404071130101011020f02012a020f1700001b018631f85a01fe04110a11040b11111f10140408010204050602012c03041b0101fe150a20221f0105220801040205062f0708120002ad0e11090830010d32600a00018834b71b5031020c030e10200b0001883491261b0f61030d0102040b1e18080f005a3491261b040b0958040d0a04349120061b0f091f320711020438110e005b31ba03a0080b0a0705380403050c00110f060a1130390710010204053606081000000b2c018834b71b501f12020c031e200c0033d801fe150a2022217e08005b31b602c56b110102040535030b025b33b6454c1f1101020405241404080e00018834b71b074931020c031e0a01018834b71b074931020c030e10200c00019830616b030c2103110c2b050c0001883492251b0403081849100f080910020d050c1200018834b71b500f1111020c03020b04018834b71b0f410f11040d020c050c10011f1000018834b71b0708412011020c08090709200f0033e2551b0708412010010e0306080d035a33e1561b0403086111021d100f110e0001ff060a1107081801a90800018834b71b07491f12020c031e200c00018833ee492a08102c410103380b00018832da20040c01802d0307110708114f291008020d111400,477) else (0,0)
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
theorem u13State17 : ∃ b : Nat → Nat, b = (fun i => if i<4366 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State16) i else (Classical.choose u13Fresh17) (i-4366)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh18 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x34b71b074931050534b71b0749240d020c031e200b000e11110711180106070a0127600d00348a2d2a08105120180f110a0034b71b074924030a020c090334b71b074924030a020903031e200d0001c02018010611010187080001990e11090830010d32600a002e028f33830a110f08101b0e030f0707021d03031d1e14005b2e028d3295151308040b1107210820040d020f0204180f08091800018934a1160a2051140d020c210b02018934b70a180841240d020c030e100f110f0034b71b50030734b71b07491f12020c031e200b005b34b71b07081110013e070131280d00368b70010b010211011b1b050b005b34b71b07110810013e070131280d0003c531cd2a08104808590800018934a20f060a1104030811070a1f100f1101022d20140032de2c4c4c0f060318040319100117180f080901024d1500018934a1162a41100f12020c210f110d0001b5028d32aa0a11040308184805200418020d050309130001b534b70a150308411f050c010e030e100f050c1200018901b5018732861f3a071f12020c051c0f0c051000018834b71b5031020c031e200a00,414) else (0,0)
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
theorem u13State18 : ∃ b : Nat → Nat, b = (fun i => if i<4395 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State17) i else (Classical.choose u13Fresh18) (i-4395)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Fresh19 : ∃ b : Nat → Nat, b = (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<1 then (0x18831bd01bd01bd22196f0811280a00752d430c0102090503021a0c08020a0f0034e52b400f150d020c18090f0c050d00018834b70b200739240c010e11100f050c0f002c018834a110060b01840d020c210f110d0034b71b5031020c031e200900018934b71b0f61040d020408210f110d00,115) else (0,0)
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
theorem u13State19 : ∃ b : Nat → Nat, b = (fun i => if i<4420 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State18) i else (Classical.choose u13Fresh19) (i-4420)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull1 (f : Nat → Bool) (h : ∀ i<3947, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<3909, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank5379) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<38, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 3947)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State1] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (3909+i) (by omega : 3909+i < 3947)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State1] at v
    simp only [if_neg (show ¬ 3909+i < 3909 by omega), show 3909+i-3909=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull2 (f : Nat → Bool) (h : ∀ i<3976, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<3947, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State1) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<29, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 3976)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State2] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (3947+i) (by omega : 3947+i < 3976)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State2] at v
    simp only [if_neg (show ¬ 3947+i < 3947 by omega), show 3947+i-3947=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull3 (f : Nat → Bool) (h : ∀ i<4008, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<3976, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State2) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<32, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4008)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State3] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (3976+i) (by omega : 3976+i < 4008)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State3] at v
    simp only [if_neg (show ¬ 3976+i < 3976 by omega), show 3976+i-3976=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull4 (f : Nat → Bool) (h : ∀ i<4039, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4008, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State3) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<31, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4039)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State4] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4008+i) (by omega : 4008+i < 4039)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State4] at v
    simp only [if_neg (show ¬ 4008+i < 4008 by omega), show 4008+i-4008=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull5 (f : Nat → Bool) (h : ∀ i<4067, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4039, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State4) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<28, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4067)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State5] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4039+i) (by omega : 4039+i < 4067)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State5] at v
    simp only [if_neg (show ¬ 4039+i < 4039 by omega), show 4039+i-4039=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull6 (f : Nat → Bool) (h : ∀ i<4095, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4067, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State5) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<28, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4095)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State6] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4067+i) (by omega : 4067+i < 4095)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State6] at v
    simp only [if_neg (show ¬ 4067+i < 4067 by omega), show 4067+i-4067=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull7 (f : Nat → Bool) (h : ∀ i<4125, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4095, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State6) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<30, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4125)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State7] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4095+i) (by omega : 4095+i < 4125)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State7] at v
    simp only [if_neg (show ¬ 4095+i < 4095 by omega), show 4095+i-4095=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull8 (f : Nat → Bool) (h : ∀ i<4155, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4125, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State7) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<30, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4155)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State8] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4125+i) (by omega : 4125+i < 4155)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State8] at v
    simp only [if_neg (show ¬ 4125+i < 4125 by omega), show 4125+i-4125=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull9 (f : Nat → Bool) (h : ∀ i<4181, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4155, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State8) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<26, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4181)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State9] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4155+i) (by omega : 4155+i < 4181)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State9] at v
    simp only [if_neg (show ¬ 4155+i < 4155 by omega), show 4155+i-4155=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull10 (f : Nat → Bool) (h : ∀ i<4213, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4181, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State9) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<32, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4213)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State10] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4181+i) (by omega : 4181+i < 4213)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State10] at v
    simp only [if_neg (show ¬ 4181+i < 4181 by omega), show 4181+i-4181=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull11 (f : Nat → Bool) (h : ∀ i<4239, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4213, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State10) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<26, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4239)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State11] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4213+i) (by omega : 4213+i < 4239)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State11] at v
    simp only [if_neg (show ¬ 4213+i < 4213 by omega), show 4213+i-4213=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull12 (f : Nat → Bool) (h : ∀ i<4268, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4239, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State11) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<29, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4268)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State12] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4239+i) (by omega : 4239+i < 4268)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State12] at v
    simp only [if_neg (show ¬ 4239+i < 4239 by omega), show 4239+i-4239=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull13 (f : Nat → Bool) (h : ∀ i<4296, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4268, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State12) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<28, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4296)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State13] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4268+i) (by omega : 4268+i < 4296)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State13] at v
    simp only [if_neg (show ¬ 4268+i < 4268 by omega), show 4268+i-4268=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull14 (f : Nat → Bool) (h : ∀ i<4321, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4296, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State13) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<25, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4321)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State14] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4296+i) (by omega : 4296+i < 4321)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State14] at v
    simp only [if_neg (show ¬ 4296+i < 4296 by omega), show 4296+i-4296=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull15 (f : Nat → Bool) (h : ∀ i<4343, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4321, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State14) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<22, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4343)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State15] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4321+i) (by omega : 4321+i < 4343)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State15] at v
    simp only [if_neg (show ¬ 4321+i < 4321 by omega), show 4321+i-4321=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull16 (f : Nat → Bool) (h : ∀ i<4366, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4343, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State15) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<23, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4366)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State16] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4343+i) (by omega : 4343+i < 4366)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State16] at v
    simp only [if_neg (show ¬ 4343+i < 4343 by omega), show 4343+i-4343=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull17 (f : Nat → Bool) (h : ∀ i<4395, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4366, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State16) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<29, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4395)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State17] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4366+i) (by omega : 4366+i < 4395)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State17] at v
    simp only [if_neg (show ¬ 4366+i < 4366 by omega), show 4366+i-4366=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull18 (f : Nat → Bool) (h : ∀ i<4420, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4395, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State17) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<25, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4420)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State18] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4395+i) (by omega : 4395+i < 4420)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State18] at v
    simp only [if_neg (show ¬ 4395+i < 4395 by omega), show 4395+i-4395=i by omega] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem u13Pull19 (f : Nat → Bool) (h : ∀ i<4427, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) : (∀ i<4420, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State18) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) ∧ (∀ i<7, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13Fresh19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) := by
  constructor
  · intro i hi
    have v := h i (by omega : i < 4427)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State19] at v
    simpa only [if_pos hi] using v
  · intro i hi
    have v := h (4420+i) (by omega : 4420+i < 4427)
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State19] at v
    simp only [if_neg (show ¬ 4420+i < 4420 by omega), show 4420+i-4420=i by omega] at v
    exact v
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<3909, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank5379) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<4427, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<4427, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u13State19) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)) → ∀ i<3928, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u13Bank5897) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 f hf
  exact h2 f (h1 f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
