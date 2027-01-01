import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Fresh : ∃ b : Nat → Nat, b = (fun i : Nat =>
    let page := i/64
    let k := i%64
    let pair : Nat × Nat := (0x601052c0504020701050803020b1004031524080107080c1c19000618680c0c20041428010303390206010f08011f140006013108010204040508031d0304152406030205080c1c1700060131040410080201070204100106030215120d02040208080c06080e1d004a1e18380405020701050a010d1002050504070524080107080c1c1b004a364109101e02050502020705032901070107060201110e18000632020702080508030d10010204390603020501070c1601020a34020109120303065a1e1c0d005a1e01060302132306180109080e0e0001d2010b2514050b1d1c240b05080c0e013c021a030914010204050c2a0201030105161c13001c0c01db05010605030d600b350c000618320107081e0102040507040503230204020303010205091f1a00019924081403110c0c1303061c04031104041c12000618600102040302070c2306191f0e000403030630020a020109040201092048101c1200040c0c0c01e70878350800040e16019d093e06020106057c280d0024110c0e050c750c100900040e1601e4080106051c60280b00018060071803024b11080022420c100e141e20041a061a0c0014040c01ae100e0605071e01090849450f0001803b24110c0309131109000524173c0405241c08000e0c01650e0607330800,480)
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
theorem c6Left : ∃ b : Nat → Nat, b = (fun i : Nat => if i<954 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (0+(i-0)) else if i<1094 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (973+(i-954)) else if i<1312 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1124+(i-1094)) else if i<1395 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1352+(i-1312)) else if i<1675 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1439+(i-1395)) else if i<2051 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1762+(i-1675)) else if i<2117 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2147+(i-2051)) else if i<2120 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2226+(i-2117)) else if i<2128 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2254+(i-2120)) else (Classical.choose c6Fresh) (i-2128)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Right : ∃ b : Nat → Nat, b = (fun i : Nat => if i<6785 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i else (Classical.choose c6Left) (i-6785)) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6Tail : ∃ b : Nat → Nat, b = (fun i : Nat => if i<19 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (954+(i-0)) else if i<30 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1113+(i-19)) else if i<40 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1342+(i-30)) else if i<44 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1435+(i-40)) else if i<87 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (1719+(i-44)) else if i<96 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2138+(i-87)) else if i<109 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2213+(i-96)) else if i<134 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2229+(i-109)) else if i<191 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (2262+(i-134)) else 0) := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem gather (T : Nat → Prop) (x y : Nat → Nat)
    (l : ∀ i<2154, T (if i<954 then x (0+(i-0)) else if i<1094 then x (973+(i-954)) else if i<1312 then x (1124+(i-1094)) else if i<1395 then x (1352+(i-1312)) else if i<1675 then x (1439+(i-1395)) else if i<2051 then x (1762+(i-1675)) else if i<2117 then x (2147+(i-2051)) else if i<2120 then x (2226+(i-2117)) else if i<2128 then x (2254+(i-2120)) else y (i-2128)))
    (r : ∀ i<191, T (if i<19 then x (954+(i-0)) else if i<30 then x (1113+(i-19)) else if i<40 then x (1342+(i-30)) else if i<44 then x (1435+(i-40)) else if i<87 then x (1719+(i-44)) else if i<96 then x (2138+(i-87)) else if i<109 then x (2213+(i-96)) else if i<134 then x (2229+(i-109)) else if i<191 then x (2262+(i-134)) else 0)) : ∀ i<2319, T (x i) := by
  intro i hi
  by_cases e0 : i<954
  · have shift : 0+((0+(i-0))-0)=i := by omega
    have a := l (0+(i-0)) (by omega)
    rw [if_pos (show (0+(i-0))<954 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e954 : i<973
  · have shift : 954+((0+(i-954))-0)=i := by omega
    have a := r (0+(i-954)) (by omega)
    rw [if_pos (show (0+(i-954))<19 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e973 : i<1113
  · have shift : 973+((954+(i-973))-954)=i := by omega
    have a := l (954+(i-973)) (by omega)
    rw [if_neg (show ¬ (954+(i-973))<954 by omega)] at a
    rw [if_pos (show (954+(i-973))<1094 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1113 : i<1124
  · have shift : 1113+((19+(i-1113))-19)=i := by omega
    have a := r (19+(i-1113)) (by omega)
    rw [if_neg (show ¬ (19+(i-1113))<19 by omega)] at a
    rw [if_pos (show (19+(i-1113))<30 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1124 : i<1342
  · have shift : 1124+((1094+(i-1124))-1094)=i := by omega
    have a := l (1094+(i-1124)) (by omega)
    rw [if_neg (show ¬ (1094+(i-1124))<954 by omega)] at a
    rw [if_neg (show ¬ (1094+(i-1124))<1094 by omega)] at a
    rw [if_pos (show (1094+(i-1124))<1312 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1342 : i<1352
  · have shift : 1342+((30+(i-1342))-30)=i := by omega
    have a := r (30+(i-1342)) (by omega)
    rw [if_neg (show ¬ (30+(i-1342))<19 by omega)] at a
    rw [if_neg (show ¬ (30+(i-1342))<30 by omega)] at a
    rw [if_pos (show (30+(i-1342))<40 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1352 : i<1435
  · have shift : 1352+((1312+(i-1352))-1312)=i := by omega
    have a := l (1312+(i-1352)) (by omega)
    rw [if_neg (show ¬ (1312+(i-1352))<954 by omega)] at a
    rw [if_neg (show ¬ (1312+(i-1352))<1094 by omega)] at a
    rw [if_neg (show ¬ (1312+(i-1352))<1312 by omega)] at a
    rw [if_pos (show (1312+(i-1352))<1395 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1435 : i<1439
  · have shift : 1435+((40+(i-1435))-40)=i := by omega
    have a := r (40+(i-1435)) (by omega)
    rw [if_neg (show ¬ (40+(i-1435))<19 by omega)] at a
    rw [if_neg (show ¬ (40+(i-1435))<30 by omega)] at a
    rw [if_neg (show ¬ (40+(i-1435))<40 by omega)] at a
    rw [if_pos (show (40+(i-1435))<44 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1439 : i<1719
  · have shift : 1439+((1395+(i-1439))-1395)=i := by omega
    have a := l (1395+(i-1439)) (by omega)
    rw [if_neg (show ¬ (1395+(i-1439))<954 by omega)] at a
    rw [if_neg (show ¬ (1395+(i-1439))<1094 by omega)] at a
    rw [if_neg (show ¬ (1395+(i-1439))<1312 by omega)] at a
    rw [if_neg (show ¬ (1395+(i-1439))<1395 by omega)] at a
    rw [if_pos (show (1395+(i-1439))<1675 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1719 : i<1762
  · have shift : 1719+((44+(i-1719))-44)=i := by omega
    have a := r (44+(i-1719)) (by omega)
    rw [if_neg (show ¬ (44+(i-1719))<19 by omega)] at a
    rw [if_neg (show ¬ (44+(i-1719))<30 by omega)] at a
    rw [if_neg (show ¬ (44+(i-1719))<40 by omega)] at a
    rw [if_neg (show ¬ (44+(i-1719))<44 by omega)] at a
    rw [if_pos (show (44+(i-1719))<87 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e1762 : i<2138
  · have shift : 1762+((1675+(i-1762))-1675)=i := by omega
    have a := l (1675+(i-1762)) (by omega)
    rw [if_neg (show ¬ (1675+(i-1762))<954 by omega)] at a
    rw [if_neg (show ¬ (1675+(i-1762))<1094 by omega)] at a
    rw [if_neg (show ¬ (1675+(i-1762))<1312 by omega)] at a
    rw [if_neg (show ¬ (1675+(i-1762))<1395 by omega)] at a
    rw [if_neg (show ¬ (1675+(i-1762))<1675 by omega)] at a
    rw [if_pos (show (1675+(i-1762))<2051 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2138 : i<2147
  · have shift : 2138+((87+(i-2138))-87)=i := by omega
    have a := r (87+(i-2138)) (by omega)
    rw [if_neg (show ¬ (87+(i-2138))<19 by omega)] at a
    rw [if_neg (show ¬ (87+(i-2138))<30 by omega)] at a
    rw [if_neg (show ¬ (87+(i-2138))<40 by omega)] at a
    rw [if_neg (show ¬ (87+(i-2138))<44 by omega)] at a
    rw [if_neg (show ¬ (87+(i-2138))<87 by omega)] at a
    rw [if_pos (show (87+(i-2138))<96 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2147 : i<2213
  · have shift : 2147+((2051+(i-2147))-2051)=i := by omega
    have a := l (2051+(i-2147)) (by omega)
    rw [if_neg (show ¬ (2051+(i-2147))<954 by omega)] at a
    rw [if_neg (show ¬ (2051+(i-2147))<1094 by omega)] at a
    rw [if_neg (show ¬ (2051+(i-2147))<1312 by omega)] at a
    rw [if_neg (show ¬ (2051+(i-2147))<1395 by omega)] at a
    rw [if_neg (show ¬ (2051+(i-2147))<1675 by omega)] at a
    rw [if_neg (show ¬ (2051+(i-2147))<2051 by omega)] at a
    rw [if_pos (show (2051+(i-2147))<2117 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2213 : i<2226
  · have shift : 2213+((96+(i-2213))-96)=i := by omega
    have a := r (96+(i-2213)) (by omega)
    rw [if_neg (show ¬ (96+(i-2213))<19 by omega)] at a
    rw [if_neg (show ¬ (96+(i-2213))<30 by omega)] at a
    rw [if_neg (show ¬ (96+(i-2213))<40 by omega)] at a
    rw [if_neg (show ¬ (96+(i-2213))<44 by omega)] at a
    rw [if_neg (show ¬ (96+(i-2213))<87 by omega)] at a
    rw [if_neg (show ¬ (96+(i-2213))<96 by omega)] at a
    rw [if_pos (show (96+(i-2213))<109 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2226 : i<2229
  · have shift : 2226+((2117+(i-2226))-2117)=i := by omega
    have a := l (2117+(i-2226)) (by omega)
    rw [if_neg (show ¬ (2117+(i-2226))<954 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<1094 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<1312 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<1395 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<1675 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<2051 by omega)] at a
    rw [if_neg (show ¬ (2117+(i-2226))<2117 by omega)] at a
    rw [if_pos (show (2117+(i-2226))<2120 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2229 : i<2254
  · have shift : 2229+((109+(i-2229))-109)=i := by omega
    have a := r (109+(i-2229)) (by omega)
    rw [if_neg (show ¬ (109+(i-2229))<19 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<30 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<40 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<44 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<87 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<96 by omega)] at a
    rw [if_neg (show ¬ (109+(i-2229))<109 by omega)] at a
    rw [if_pos (show (109+(i-2229))<134 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2254 : i<2262
  · have shift : 2254+((2120+(i-2254))-2120)=i := by omega
    have a := l (2120+(i-2254)) (by omega)
    rw [if_neg (show ¬ (2120+(i-2254))<954 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<1094 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<1312 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<1395 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<1675 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<2051 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<2117 by omega)] at a
    rw [if_neg (show ¬ (2120+(i-2254))<2120 by omega)] at a
    rw [if_pos (show (2120+(i-2254))<2128 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  by_cases e2262 : i<2319
  · have shift : 2262+((134+(i-2262))-134)=i := by omega
    have a := r (134+(i-2262)) (by omega)
    rw [if_neg (show ¬ (134+(i-2262))<19 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<30 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<40 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<44 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<87 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<96 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<109 by omega)] at a
    rw [if_neg (show ¬ (134+(i-2262))<134 by omega)] at a
    rw [if_pos (show (134+(i-2262))<191 by omega)] at a
    exact Eq.mp (congrArg (fun z : Nat => T (x z)) shift) a
  omega
theorem appendValid (T : Nat → Prop) (x y z : Nat → Nat) (n m : Nat)
    (ez : z = fun i : Nat => if i < n then x i else y (i-n))
    (a : ∀ i < n, T (x i)) (b : ∀ i < m, T (y i)) : ∀ i < n+m, T (z i) := by
  subst z
  intro i hi
  by_cases e : i < n
  · simpa only [if_pos e] using a i e
  · simpa only [if_neg e] using b (i-n) (by omega)
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6785, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<2154, ∃ k, ((Classical.choose c6Left) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<8939, ∃ k, ((Classical.choose c6Right) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) → ∀ i<191, ∃ k, ((Classical.choose c6Tail) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 f hf
  have l := h1 f hf
  have r := h2 f (appendValid (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0))
    (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) (Classical.choose c6Left) (Classical.choose c6Right)
    6785 2154 (Classical.choose_spec c6Right) hf l)
  rw [Classical.choose_spec c6Left] at l
  rw [Classical.choose_spec c6Tail] at r
  exact gather (fun z : Nat => ∃ k, z.testBit k ∧ f (k/2) = (k%2 == 0)) (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) (Classical.choose c6Fresh) l r
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
