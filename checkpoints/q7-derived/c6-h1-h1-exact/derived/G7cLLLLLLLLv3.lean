import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (if page < 1 then (0xd02030d052c0907070b2e600c002718181f1f22010c1002040d0c0d001c041801a8080502040c020314100404070207070b26103c1c1800390c105d02201f07001804041801b53b03110b057b190c001818041201c1481007021804040e0a01b7582871090001ac582858190500230307160a060a080601880a000229040d020109021602018a0b0006e90493020007a904a302006940040407210807051c1c04030d1414100045030315018d05003001b802023101030d1b01b7018061050025023909019205000301e80801d90400290caf0401e604003101cf2c01801d0500290d9a6b03001804042801cb01804d0700160204040c020a0c039c09001102970180041905004901fb3c441d050001f00f03021c202807000730114076050016020202040e0a0c039c090001fc010402822858281d050001c00f18100b020c070030400f0918030c0903080d200c0001d50b100507060600380403031e018406000a9404ff02000a8204fd020009f204f9020009e404f3020009d204f1020009c404eb020009b404e7020004fe0581020004f004fb020004e004f7020004ce04f5020004c004ef020004ae04ed0200049e04e90200048004df020003ee04dd020003de04d9020003be04d1020003a004c70200038004bf020002ee04bd020001e010080402040600150ce10200150cdf0200150cdd0200150cdb020001f00804024222060001e01804024212060001c02010120204080700,537) else (if page < 2 then (0x120b0234020f0606070b0403092e0f1322040813007d1c020b571e1e243003090b000b34414d040f1e070058430b43060c020e07092022012f0e01120b0205100c033e110e20040b1110070d0c12001511131b03030b01018d0900020b12481803011c610900584102010a12241118164a04300d00030b12634d042d07001e0b1b0830040d0b061e24011b0d021e0b46110f0f01411c0c140b00720b03610b04020f0738300b00040912090820030d040e0628600d001e0b12032e10040608060a2220011b2010000b153e0a0810431e021b0a005841020b13233f2d1d340a000b3608082c031d610800020b36081c1b4d0410021b0b00020b02244f1d04401d09000b1b203a0d08204908000b02056e021f10301d0900430b270f112e4a3408007a060573020a0c1020380a006908de0a02a5380b3d3840060619190d006f03010a1261021205170f410c00430b5f14020111080820020609020e0611041200430b561f4a3406000c018c2a0b0220292a08052a0b4b0f100b0541080c240b0030245b430605230325030c1407013c0904043013001c040c020a0c01a36020790a002408040c18742a06052303091c0f11020846080c2415002a0b4b2a05301107042a050602086b46080c0b0a01620b13600201042c2d07190b000b3221060c1047091502170b002a0b0208204b4607042a0b4b2a1630080c0b190a000b12200c370d084029090002030603082808102808780b005f03010a021162220c37190b00090209180120030c031518700c0001992b04142904080304290a003060420e120b1243051c1c120e03110407030d0414010b8e42200b134220012e0e03300e0d0002010a02106351200d09002e010a34130d2112300c01061d0c0e002a0b341709061b16300801020421080f007c08171110202003040d042705070517191100184027030204080703190d0b0002040c110f150f0f061c6c0b000b05300e060b2107020b053e040618040c502e0a005512194a020d07100801211f07080e00720b03422e0f0207191f300b0007061b17091f58280801620b1312301e022e072907190c00200b13261c5d03071802040b0e0d00170c0f040d1309080403691c0c003101cf08018041050001c106081111060d0c0800390c105d02102f07002b02093d0a402b0504080c04140c0e000d02030d052c0907122e600b00,861) else (0x9f71804040c185b430b4b2a01042a0e0504080102250816005841020b2a2d0d111e0f10050d022d0f00712a0b1252112d08080d052f0c0058430b362f060a1e2c072d0b00712a0b4b2a05301104040127080d001908070c080507090711013f480d00200b120210170f22093d120f070b0e0f002a0b2d1e0f0b0601091630080127080f00410f21206f05010b01021f020c0d0058430b363f4a062e080058430b12112003091610013c05010734100002080e16030198040c031e03041940700f00020b44160a111e0f5109000d02030d11031e030c12011d10322e0f0058430b363f2e1c34080001c0230409070b0207015841020b23340e101e10140c01230c0f00,259)))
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
set_option maxHeartbeats 90000000 in
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<622 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1113+(i-622)) else if i<801 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1411+(i-785)) else if i<821 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1441+(i-801)) else if i<828 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1547+(i-821)) else if i<839 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1582+(i-828)) else if i<1015 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2030+(i-839)) else if i<1021 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2280+(i-1015)) else (Classical.choose c6Fresh) (i-1021)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6137 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6137)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<491 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (622+(i-0)) else if i<626 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1276+(i-491)) else if i<640 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1427+(i-626)) else if i<726 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1461+(i-640)) else if i<754 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1554+(i-726)) else if i<1191 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1593+(i-754)) else if i<1265 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2206+(i-1191)) else if i<1286 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2286+(i-1265)) else 0) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6137, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1166, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<7303, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<1286, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (by
    intro i hi
    rw [Classical.choose_spec c6Right]
    dsimp only
    by_cases e : i<6137
    · rw [if_pos e]
      exact hf i e
    · rw [if_neg e]
      exact l (i-6137) (by omega))
  intro i hi
  by_cases e0 : i<622
  · have a := l (0+(i-0)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_pos (show (0+(i-0))<622 by omega)] at a
    have shift : 0+((0+(i-0))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e622 : i<1113
  · have a := r (0+(i-622)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_pos (show (0+(i-622))<491 by omega)] at a
    have shift : 622+((0+(i-622))-0)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1113 : i<1276
  · have a := l (622+(i-1113)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (622+(i-1113))<622 by omega)] at a
    rw [if_pos (show (622+(i-1113))<785 by omega)] at a
    have shift : 1113+((622+(i-1113))-622)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1276 : i<1411
  · have a := r (491+(i-1276)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (491+(i-1276))<491 by omega)] at a
    rw [if_pos (show (491+(i-1276))<626 by omega)] at a
    have shift : 1276+((491+(i-1276))-491)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1411 : i<1427
  · have a := l (785+(i-1411)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (785+(i-1411))<622 by omega)] at a
    rw [if_neg (show ¬ (785+(i-1411))<785 by omega)] at a
    rw [if_pos (show (785+(i-1411))<801 by omega)] at a
    have shift : 1411+((785+(i-1411))-785)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1427 : i<1441
  · have a := r (626+(i-1427)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (626+(i-1427))<491 by omega)] at a
    rw [if_neg (show ¬ (626+(i-1427))<626 by omega)] at a
    rw [if_pos (show (626+(i-1427))<640 by omega)] at a
    have shift : 1427+((626+(i-1427))-626)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1441 : i<1461
  · have a := l (801+(i-1441)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (801+(i-1441))<622 by omega)] at a
    rw [if_neg (show ¬ (801+(i-1441))<785 by omega)] at a
    rw [if_neg (show ¬ (801+(i-1441))<801 by omega)] at a
    rw [if_pos (show (801+(i-1441))<821 by omega)] at a
    have shift : 1441+((801+(i-1441))-801)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1461 : i<1547
  · have a := r (640+(i-1461)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (640+(i-1461))<491 by omega)] at a
    rw [if_neg (show ¬ (640+(i-1461))<626 by omega)] at a
    rw [if_neg (show ¬ (640+(i-1461))<640 by omega)] at a
    rw [if_pos (show (640+(i-1461))<726 by omega)] at a
    have shift : 1461+((640+(i-1461))-640)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1547 : i<1554
  · have a := l (821+(i-1547)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (821+(i-1547))<622 by omega)] at a
    rw [if_neg (show ¬ (821+(i-1547))<785 by omega)] at a
    rw [if_neg (show ¬ (821+(i-1547))<801 by omega)] at a
    rw [if_neg (show ¬ (821+(i-1547))<821 by omega)] at a
    rw [if_pos (show (821+(i-1547))<828 by omega)] at a
    have shift : 1547+((821+(i-1547))-821)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1554 : i<1582
  · have a := r (726+(i-1554)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (726+(i-1554))<491 by omega)] at a
    rw [if_neg (show ¬ (726+(i-1554))<626 by omega)] at a
    rw [if_neg (show ¬ (726+(i-1554))<640 by omega)] at a
    rw [if_neg (show ¬ (726+(i-1554))<726 by omega)] at a
    rw [if_pos (show (726+(i-1554))<754 by omega)] at a
    have shift : 1554+((726+(i-1554))-726)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1582 : i<1593
  · have a := l (828+(i-1582)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (828+(i-1582))<622 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1582))<785 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1582))<801 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1582))<821 by omega)] at a
    rw [if_neg (show ¬ (828+(i-1582))<828 by omega)] at a
    rw [if_pos (show (828+(i-1582))<839 by omega)] at a
    have shift : 1582+((828+(i-1582))-828)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e1593 : i<2030
  · have a := r (754+(i-1593)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (754+(i-1593))<491 by omega)] at a
    rw [if_neg (show ¬ (754+(i-1593))<626 by omega)] at a
    rw [if_neg (show ¬ (754+(i-1593))<640 by omega)] at a
    rw [if_neg (show ¬ (754+(i-1593))<726 by omega)] at a
    rw [if_neg (show ¬ (754+(i-1593))<754 by omega)] at a
    rw [if_pos (show (754+(i-1593))<1191 by omega)] at a
    have shift : 1593+((754+(i-1593))-754)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2030 : i<2206
  · have a := l (839+(i-2030)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (839+(i-2030))<622 by omega)] at a
    rw [if_neg (show ¬ (839+(i-2030))<785 by omega)] at a
    rw [if_neg (show ¬ (839+(i-2030))<801 by omega)] at a
    rw [if_neg (show ¬ (839+(i-2030))<821 by omega)] at a
    rw [if_neg (show ¬ (839+(i-2030))<828 by omega)] at a
    rw [if_neg (show ¬ (839+(i-2030))<839 by omega)] at a
    rw [if_pos (show (839+(i-2030))<1015 by omega)] at a
    have shift : 2030+((839+(i-2030))-839)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2206 : i<2280
  · have a := r (1191+(i-2206)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (1191+(i-2206))<491 by omega)] at a
    rw [if_neg (show ¬ (1191+(i-2206))<626 by omega)] at a
    rw [if_neg (show ¬ (1191+(i-2206))<640 by omega)] at a
    rw [if_neg (show ¬ (1191+(i-2206))<726 by omega)] at a
    rw [if_neg (show ¬ (1191+(i-2206))<754 by omega)] at a
    rw [if_neg (show ¬ (1191+(i-2206))<1191 by omega)] at a
    rw [if_pos (show (1191+(i-2206))<1265 by omega)] at a
    have shift : 2206+((1191+(i-2206))-1191)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2280 : i<2286
  · have a := l (1015+(i-2280)) (by omega)
    rw [Classical.choose_spec c6Left] at a
    dsimp only at a
    rw [if_neg (show ¬ (1015+(i-2280))<622 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<785 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<801 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<821 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<828 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<839 by omega)] at a
    rw [if_neg (show ¬ (1015+(i-2280))<1015 by omega)] at a
    rw [if_pos (show (1015+(i-2280))<1021 by omega)] at a
    have shift : 2280+((1015+(i-2280))-1015)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  by_cases e2286 : i<2307
  · have a := r (1265+(i-2286)) (by omega)
    rw [Classical.choose_spec c6Tail] at a
    dsimp only at a
    rw [if_neg (show ¬ (1265+(i-2286))<491 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<626 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<640 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<726 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<754 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<1191 by omega)] at a
    rw [if_neg (show ¬ (1265+(i-2286))<1265 by omega)] at a
    rw [if_pos (show (1265+(i-2286))<1286 by omega)] at a
    have shift : 2286+((1265+(i-2286))-1265)=i := by omega
    exact Eq.mp (congrArg (fun z : Nat => ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) z : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) shift) a
  omega
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
