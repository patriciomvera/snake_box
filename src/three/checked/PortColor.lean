import Cross3PortGeometry
import ForestJointBudget
import Cross45Lengths

namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail
  SnakePairParity SnakeForestJointBudget LeftToSolvePilot

def farSites (mask x y z : Nat) (wanted : Bool) : List Nat :=
  (List.range 64).filter fun v =>
    !mask.testBit v && !singleFlip 6 x v && !singleFlip 6 y v && !singleFlip 6 z v &&
      (color v == wanted)

def colorNeed (start edges : Nat) (wanted : Bool) : Nat :=
  if color start = wanted then edges/2+1 else (edges+1)/2

def colorCapacity (mask x y z remainingTail : Nat) (wanted : Bool) : Nat :=
  (farSites mask x y z wanted).length + 2 +
    (if remainingTail > 0 then 1 else (color z == wanted).toNat)

def splitFits (mask x y z interior tail : Nat) : Bool :=
  [false,true].all fun c => decide (colorNeed x interior c + colorNeed z tail c ≤
    colorCapacity mask x y z tail c)

def occupied {k : Nat} (w : Fin (k+1) → Word 6) := pack (w 0) :: (segment w 0 k).map pack

theorem occ_mem {k : Nat} (w : Fin (k+1) → Word 6) {v : Nat}
    (h : v ∈ occupied w) : ∃ i, v = pack (w i) := by
  rcases List.mem_cons.mp h with e | t
  · exact ⟨0,e⟩
  · obtain ⟨i,_,e⟩ := numeric_member w t
    exact ⟨i,e⟩

private theorem occupied_nodup {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) : (occupied w).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,numeric_segment_nodup ord k 0 (by omega)⟩
  intro repeat'
  obtain ⟨i,positive,eq⟩ := numeric_member w repeat'
  have equal := congrArg Fin.val (ord.1 (pack_injective eq))
  change 0=i.val at equal
  omega

private theorem occupied_color {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) (wanted : Bool) :
    countColor wanted ((occupied w).map color) = colorNeed (pack (w 0)) k wanted := by
  have tail : InducedSuffix (pack (w 0)) ((segment w 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment ord k 0 (by omega)
  have alt := induced_alternates tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member w mem
    exact pack_lt (w i))
  obtain ⟨other,own⟩ := colorBudget _ _ alt
  have size : (((segment w 0 k).map pack).map color).length = k := by simp [segment]
  rw [size] at other own
  change (if color (pack (w 0)) = wanted then 1 else 0) +
    countColor wanted (((segment w 0 k).map pack).map color) = _
  by_cases same : color (pack (w 0)) = wanted
  · rw [←same,own]
    simp [colorNeed,Nat.add_comm]
  · have away : wanted = !color (pack (w 0)) := by
      revert same
      cases wanted <;> cases color (pack (w 0)) <;> simp
    rw [away,other]
    simp [colorNeed]

private theorem adjacent_color {u v : Word 6} (edge : wordAdj u v) :
    color (pack v) = !color (pack u) := by
  rw [color_lookup ⟨pack v, pack_lt v⟩, color_lookup ⟨pack u, pack_lt u⟩]
  exact singleFlip_changesParity ((packAdj u v).mpr edge)

private theorem pair_count {u v : Word 6} (edge : wordAdj u v) (wanted : Bool) :
    (([pack u,pack v]).filter (fun s => color s == wanted)).length = 1 := by
  rw [←count_filtered]
  simp only [List.map_cons,List.map_nil]
  rw [adjacent_color edge]
  cases color (pack u) <;> cases wanted <;> decide

private theorem far_mem {mask x y z v : Nat} {wanted : Bool}
    (bound : v<64) (free : mask.testBit v=false)
    (xAway : singleFlip 6 x v=false) (yAway : singleFlip 6 y v=false)
    (zAway : singleFlip 6 z v=false) (colored : color v == wanted) :
    v ∈ farSites mask x y z wanted := by
  simp [farSites,bound,free,xAway,yAway,zAway,colored]

private theorem packed_not_adj {u v : Word 6} (separate : ¬ wordAdj u v) :
    singleFlip 6 (pack u) (pack v) = false :=
  Bool.eq_false_iff.mpr (fun h => separate ((packAdj u v).mp h))

theorem split_fits_of_words {m k r : Nat} (mk : 2≤k)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (avoidA : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (avoidB : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) :
    splitFits m (pack (a 0)) (pack (a (Fin.last k))) (pack (b 0)) k r = true := by
  apply List.all_eq_true.mpr
  intro wanted _
  rw [decide_eq_true_eq]
  let x := pack (a 0)
  let y := pack (a (Fin.last k))
  let z := pack (b 0)
  let first : Fin (k+1) := ⟨1,by omega⟩
  let prior : Fin (k+1) := ⟨k-1,by omega⟩
  let leftPorts := [x,pack (a first)]
  let rightPorts := [y,pack (a prior)]
  let tailPort := if hr : 0<r then [z,pack (b ⟨1,by omega⟩)] else [z]
  let slots := farSites m x y z wanted ++
    ((leftPorts ++ rightPorts ++ tailPort).filter fun v => color v == wanted)
  have lu := pair_count ((oa.2 0 first).mpr (Or.inl rfl)) wanted
  have ru := pair_count ((oa.2 (Fin.last k) prior).mpr (Or.inr (by
    change k-1+1=k
    omega))) wanted
  change (leftPorts.filter (fun v => color v == wanted)).length = 1 at lu
  change (rightPorts.filter (fun v => color v == wanted)).length = 1 at ru
  have tu : (tailPort.filter (fun v => color v == wanted)).length =
      if r>0 then 1 else (color z == wanted).toNat := by
    by_cases h : r>0
    · have p := pair_count ((ob.2 0 ⟨1,by omega⟩).mpr (Or.inl rfl)) wanted
      simpa only [tailPort,dif_pos h,if_pos h,z] using p
    · simp only [tailPort,dif_neg h,if_neg h,List.filter_cons,List.filter_nil]; cases e : (color z == wanted) <;> simp
  have nd : (occupied a ++ occupied b).Nodup := by
    refine List.nodup_append.mpr ⟨occupied_nodup a oa, occupied_nodup b ob, ?_⟩
    intro u hu v hv eq
    obtain ⟨i,rfl⟩ := occ_mem a hu
    obtain ⟨j,rfl⟩ := occ_mem b hv
    exact (apart i j).1 (pack_injective eq)
  have bound : ((occupied a ++ occupied b).filter (fun v => color v == wanted)).length ≤ slots.length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro v hv
    obtain ⟨mem,col⟩ := List.mem_filter.mp hv
    apply List.mem_append.mpr
    by_cases near : v ∈ leftPorts ++ rightPorts ++ tailPort
    · exact .inr (List.mem_filter.mpr ⟨near,col⟩)
    left
    rcases List.mem_append.mp mem with ma|mb
    · obtain ⟨i,rfl⟩ := occ_mem a ma
      have not0 : i.val ≠ 0 := fun h => near (by rw [show i=0 from Fin.ext h]; simp [leftPorts,x])
      have not1 : i.val ≠ 1 := fun h => near (by rw [show i=first from Fin.ext h]; simp [leftPorts])
      have notk : i.val ≠ k := fun h => near (by rw [show i=Fin.last k from Fin.ext h]; simp [rightPorts,y])
      have notp : i.val ≠ k-1 := fun h => near (by rw [show i=prior from Fin.ext h]; simp [rightPorts])
      exact far_mem (pack_lt _) (avoidA i not0 notk)
        (packed_not_adj (fun h => by have := (oa.2 0 i).mp h; simp at this; omega))
        (packed_not_adj (fun h => by have := (oa.2 (Fin.last k) i).mp h; simp at this; omega))
        (packed_not_adj (fun h => (apart i 0).2 (wordAdj_sym 6 h))) col
    · obtain ⟨j,rfl⟩ := occ_mem b mb
      have not0 : j.val ≠ 0 := by
        intro h
        apply near
        rw [show j=0 from Fin.ext h]
        simp [tailPort,z]; split <;> simp
      have not1 : j.val ≠ 1 := by
        intro h
        have hr : r>0 := by omega
        apply near
        rw [show j=⟨1,by omega⟩ from Fin.ext h]
        simp [tailPort,hr]
      exact far_mem (pack_lt _) (avoidB j not0)
        (packed_not_adj (apart 0 j).2) (packed_not_adj (apart (Fin.last k) j).2)
        (packed_not_adj (fun h => by have := (ob.2 0 j).mp h; simp at this; omega)) col
  rw [← count_filtered,count_append_color,occupied_color a oa,occupied_color b ob] at bound
  simp only [slots,List.filter_append,List.length_append,lu,ru,tu] at bound
  simpa [colorCapacity,x,y,z,Nat.add_assoc] using bound
end SnakeCross3PortColor

namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail SnakePairParity
  LeftToSolvePilot

theorem endParity {k : Nat} (hk : 0<k) (a : Fin (k+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) :
    color (pack (a (Fin.last k))) = if k%2=0 then color (pack (a 0)) else !color (pack (a 0)) := by
  have tail : InducedSuffix (pack (a 0)) ((segment a 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment oa k 0 (by omega)
  have h := SnakeCross3Ports.portColor tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member a mem
    exact pack_lt (a i))
  have length : (segment a 0 k).length = k := by simp [segment]
  have last : (segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some,segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  rw [List.getLastD_map,last,List.length_map,length] at h
  exact h

def LightExcluded (short total m x y z : Nat) : Prop :=
  ∀ k, k≤total → 2≤k → short≤min k (total-k) →
  ∀ (a : Fin (k+1) → Word 6) (b : Fin (total-k+1) → Word 6),
    Ordered (@wordAdj 6) a → Ordered (@wordAdj 6) b →
    pack (a 0)=x → pack (a (Fin.last k))=y → pack (b 0)=z →
    (∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false) →
    (∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false) →
    (∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) → False

theorem row168 : LightExcluded 5 24 9683467679614196289 0 44 54 := by
  intro k hk mk rank a b oa ob hx hy hz ha hb apart
  have parity := endParity (by omega : 0 < k) a oa
  have bound := List.all_eq_true.mp (split_fits_of_words mk a b oa ob ha hb apart) true (by simp)
  rw [hx,hy] at parity
  rw [hx,hy,hz] at bound
  have odd : k%2 ≠ 0 := by
    intro e
    rw [if_pos e] at parity
    exact (by decide : color 44 ≠ color 0) parity
  have hr : 24-k>0 := by omega
  have sites : (farSites 9683467679614196289 0 44 54 true).length = 9 := by decide +kernel
  simp only [decide_eq_true_eq,colorCapacity,if_pos hr,sites,colorNeed,if_neg (by decide : color 0 ≠ true),
    if_neg (by decide : color 54 ≠ true)] at bound
  omega
end SnakeCross3PortColor
