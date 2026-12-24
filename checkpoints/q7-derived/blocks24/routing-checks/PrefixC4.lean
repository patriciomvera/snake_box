import Region
namespace SFE
open SnakeInteriorFast SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
open C3Rank12
set_option maxHeartbeats 600000000 in
theorem prefix_route {edges x free selected used av : Nat}
    {xs : List Nat}
    (normal : NormalTail used x xs)
    (trace : Tail x free xs) {r : Nat} (o : OtherPath r)
    (fit : Fits o av)
    (sub : ∀ v < 64, av.testBit v=true → free.testBit v=true)
    (separate : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v≠u ∧ singleFlip 6 u v=false)
    (nonadjacent : ∀ v < 64, av.testBit v=true → singleFlip 6 x v=false)
    {pre : List Nat} {start : Bool}
    (prefixBits : ∀ v ∈ pre, v<64 ∧ selected.testBit v=true)
    (len : (pre++xs).length + (o.root::o.suffix).length = edges+2)
    (nd : ((pre++xs)++(o.root::o.suffix)).Nodup)
    (alt : Alternates start ((pre++xs).map color))  (n : Nat) (h : n ≤ xs.length) :
    ∃ v ∈ front n (⟨x,free,selected,used⟩,av),
      v.1.selected = selected ||| drawn (xs.take n) ∧
      (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
        eM cfg r edges (xs.length-n) v.1 v.2 := by
  induction n generalizing x free selected used xs av pre with
  | zero =>
    refine ⟨_,List.mem_singleton_self _,by simp [drawn],?_⟩
    exact extremal_masks_sound normal trace o fit sub separate nonadjacent prefixBits len nd alt
  | succ n ih =>
    cases normal with
    | nil => simp at h
    | @cons used x y ys i dim canonical flip norm =>
      cases trace with
      | @cons _ _ _ _ j jdim hx step good rest =>
        let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
        let av' := xS cfg y av
        have hy := (good.2.1 y (by simp)).1
        have fit' : Fits o av' := by
          intro v hv
          have h := fit v hv
          have sep := separate y (by simp) v hv
          exact ⟨h.1,excludeSite_preserves hy h.1 h.2 sep.1 sep.2⟩
        have sub' : ∀ v < 64, av'.testBit v=true → (trim x free).testBit v=true := by
          intro v hv h
          have prev := excludeSite_subset h
          exact remains_free hx hv (sub v hv prev) (nonadjacent v hv prev)
        have p' : ∀ v ∈ pre++[y], v<64 ∧ (selected ||| oneBit y).testBit v=true := by
          intro v h
          rcases List.mem_append.mp h with h | h
          · have b := prefixBits v h
            exact ⟨b.1,by simp [Nat.testBit_or,b.2]⟩
          · have same : v=y := by simpa using h
            subst v
            exact ⟨hy,by simp [Nat.testBit_or,oneBitTest]⟩
        have same : (pre++[y])++ys = pre++(y::ys) := by simp [List.append_assoc]
        obtain ⟨v,hv,sel,mem⟩ := ih norm rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
          (by simpa using h)
        refine ⟨v,List.mem_flatMap.mpr ⟨t,?_,?_⟩,?_,?_⟩
        · rw [←configure6_exact]
          apply List.mem_filterMap.mpr
          refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
          simp [flip.symm,trim,t,(good.2.1 y (by simp)).2,cfg]
        · change v ∈ front n (t,xS l6 y av)
          rw [← show cfg=l6 from configure6_exact]
          exact hv
        · simpa only [List.take_succ_cons,drawn,Nat.or_assoc] using sel
        · simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,drawn,Nat.or_assoc] using mem
end SFE
namespace C3Geometry
open SnakeCross3PortColor
open SFE SnakeForestJointBudget SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
set_option maxHeartbeats 600000000 in
theorem oriented {a b : Nat} (w : Separate (@wordAdj 6) a b)
    (total : a+b=24) (long : 9 ≤ a) {f : Word 6 → Word 6} (iso : Isometry f)
    (origin : f (w.left 0) = (fun _ => false))
    (norm : NormalSeq 0 (f (w.left 0)) ((q7Segment w.left 0 a).map f)) :
    ∃ v ∈ C3Rank12.front 9 (starting l6,startAvailable l6),
      v.1.selected = 1 ||| drawn ((((q7Segment w.left 0 a).map f).map pack).take 9) ∧
      drawn (occupied (f ∘ w.left) ++ occupied (f ∘ w.right)) ∈ eM l6 b 24 (a-9) v.1 v.2 := by
  let l := f ∘ w.left
  let r := f ∘ w.right
  have orderedL : Ordered (@wordAdj 6) l :=
    ⟨fun _ _ h => w.leftOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.leftOrdered.2 i j)⟩
  have orderedR : Ordered (@wordAdj 6) r :=
    ⟨fun _ _ h => w.rightOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.rightOrdered.2 i j)⟩
  have lzero : pack (l 0) = 0 := by
    change pack (f (w.left 0)) = 0
    rw [origin,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have lenL : ll.length = a := by simp [ll,q7Segment]
  have lenR : rr.length = b := by simp [rr,q7Segment]
  have lSuffix : InducedSuffix 0 ll := by
    have proof := packed_suffix (ordered_segment orderedL a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at proof
    have z : pack (getW l 0)=0 := by simpa [getW] using lzero
    rwa [z] at proof
  have rSuffix : InducedSuffix (pack (r 0)) rr := by
    have proof := packed_suffix (ordered_segment orderedR b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at proof
    have z : pack (getW r 0)=pack (r 0) := by simp [getW]
    rwa [z] at proof
  have lTrace : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) lSuffix (numeric_segment_nodup orderedL a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided orderedL lzero hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have lNorm : NormalTail 0 0 ll := by
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
      exact norm
    simpa only [lzero,ll] using normal_pack h
  have rNoRepeat : (pack (r 0)::rr).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedR b 0 (by omega)⟩
    intro repeated
    obtain ⟨j,pos,e⟩ := numeric_member r repeated
    have e' := orderedR.1 (pack_injective e)
    have zero := congrArg Fin.val e'
    change 0=j.val at zero
    omega
  let other : OtherPath b := ⟨pack (r 0),rr,lenR,rSuffix,rNoRepeat⟩
  have member (v : Nat) (hv : v ∈ other.root::other.suffix) :
      ∃ j, v=pack (r j) := by
    change v ∈ pack (r 0)::rr at hv
    rcases List.mem_cons.mp hv with same | rest
    · exact ⟨0,same⟩
    · obtain ⟨j,_,eq⟩ := numeric_member r rest
      exact ⟨j,eq⟩
  have apart (i : Fin (a+1)) (v : Nat) (hv : v ∈ other.root::other.suffix) :
      v≠pack (l i) ∧ singleFlip 6 (pack (l i)) v=false := by
    obtain ⟨j,rfl⟩ := member v hv
    constructor
    · intro e
      exact (w.apart i j).1 ((iso.1 (pack_injective e)).symm)
    · apply Bool.eq_false_iff.mpr
      intro e
      exact (w.apart i j).2 ((iso.2 _ _).mp ((packAdj _ _).mp e))
  have fit : Fits other (startAvailable cfg) := by
    intro v hv
    obtain ⟨j,eq⟩ := member v hv
    have bound : v<64 := eq ▸ pack_lt _
    have present : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    obtain ⟨different,notAdj⟩ := apart 0 v hv
    rw [lzero] at different notAdj
    exact ⟨bound,excludeSite_preserves (by decide) bound present different notAdj⟩
  have lNoRepeat : (0::ll).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedL a 0 (by omega)⟩
    intro mem
    exact (numeric_zero_avoided orderedL lzero mem).2 rfl
  have joined : ((0::ll)++(other.root::other.suffix)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨lNoRepeat,other.nodup,?_⟩
    intro u hu v hv same
    rcases List.mem_cons.mp hu with h | h
    · have bad := (apart 0 v hv).1
      rw [lzero] at bad
      exact bad (same.symm.trans h)
    · obtain ⟨i,_,e⟩ := numeric_member l h
      exact (apart i v hv).1 (same.symm.trans e)
  have startSubset : ∀ v < 64, (startAvailable cfg).testBit v=true →
      (starting cfg).free.testBit v=true := by
    intro v hv h
    change (xS cfg 0 cfg.all).testBit v = true at h
    have all : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hv
    change (cfg.all ^^^ 1).testBit v=true
    simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all,
      Bool.and_eq_true] at h
    cases b : (1:Nat).testBit v <;> simp_all [oneBit]
  have len : ([0]++ll).length + (other.root::other.suffix).length=24+2 := by
    simp [lenL,other,lenR]
    omega
  have tailAlt := induced_alternates lSuffix (by decide)
    (fun v h => (tail_fits lTrace v h).1)
  have fullAlt : Alternates (!color 0) (([0]++ll).map color) := by
    change (color 0 = !(!color 0)) ∧ _
    exact ⟨by simp,tailAlt⟩
  obtain ⟨v,hv,key,h⟩ := prefix_route (edges:=24) (selected:=1) lNorm lTrace other fit startSubset
    (fun u hu v hv => by
      obtain ⟨i,_,rfl⟩ := numeric_member l hu
      exact apart i v hv)
    (fun v hv h => excludeSite_nonadjacent (by decide : 0<64) hv h)
    (pre:=[0]) (by
      intro v hv
      have e : v=0 := List.mem_singleton.mp hv
      subst v
      decide)
    len joined fullAlt 9 (by omega)
  change v ∈ C3Rank12.front 9 (starting cfg,startAvailable cfg) at hv
  rw [show cfg=l6 from configure6_exact] at hv
  refine ⟨v,hv,?_,?_⟩
  · rw [key]
    unfold ll
    rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
  change drawn ((pack (l 0)::ll)++(other.root::other.suffix)) ∈ _
  have append_draw (p q : List Nat) : drawn (p++q)=drawn p ||| drawn q := by
    induction p with
    | nil => simp [drawn]
    | cons u us ih => simp [drawn,ih,Nat.or_assoc]
  rw [append_draw,lzero]
  simp only [drawn]
  change (1 ||| drawn ll) ||| (oneBit other.root ||| drawn other.suffix) ∈ _
  rwa [lenL,show cfg=l6 from configure6_exact] at h
end C3Geometry
#print axioms C3Geometry.oriented
