import ExtendRule
namespace Q7Extend
open C3Rows C3Sat LeftToSolvePilot
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SnakeForestExtremalFast SnakePairLiteral SnakePairProgram C3Banks

private theorem occurs {k : Nat} (p : Fin (k+1) → Word 6) (v : Word 6) :
    pack v ∈ occupied p ↔ ∃ i, v = p i := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := occ_mem p h
    exact ⟨i,pack_injective e⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i.val=0
    · rw [show i=0 from Fin.ext h]; exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨p i, List.mem_ofFn.mpr ⟨⟨i.val-1,by omega⟩,?_⟩,rfl⟩
    simp only [getW]
    rw [dif_pos (by omega)]
    congr 1
    exact Fin.ext (by simp; omega)

private theorem normalized {a c n : Nat} (H : Separate (@wordAdj 6) a c) (sum : a+c=n) :
    ∃ f m, Isometry f ∧ Support H f m ∧ m ∈ masks n (min a c) := by
  rcases Nat.le_total c a with h|h
  · obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate H sum
    refine ⟨f,drawn (occupied (f ∘ H.left) ++ occupied (f ∘ H.right)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs]; rfl
    · unfold masks; rw [Nat.min_eq_right h,show n-c=a by omega]; exact mem
  · let R : Separate (@wordAdj 6) c a :=
      ⟨H.right,H.left,H.rightOrdered,H.leftOrdered,fun i j =>
        ⟨(H.apart j i).1.symm,fun e => (H.apart j i).2 (wordAdj_sym 6 e)⟩⟩
    obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate R (by omega : c+a=n)
    refine ⟨f,drawn (occupied (f ∘ H.right) ++ occupied (f ∘ H.left)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs,or_comm]; rfl
    · unfold masks; rw [Nat.min_eq_left h,show n-a=c by omega]; exact mem
private theorem unpacked {p : Nat} (hp : p<64) : ∃ w : Word 6, pack w=p := by
  let w : Word 6 := fun i => p.testBit i.val
  refine ⟨w,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i<6
  · exact pack_bit w ⟨i,hi⟩
  have le : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp le)]


private theorem mem_near {q m x : Nat} :
    q ∈ near m x ↔ singleFlip 6 x q = true ∧ m.testBit q = true := by
  simp [near, singleFlip, List.mem_map, List.any_eq_true]

private theorem unique_of {xs : List Nat} {y : Nat} (sub : ∀ v ∈ xs, v=y) :
    unique xs = true := by
  exact List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb =>
    beq_iff_eq.mpr ((sub a ha).trans (sub b hb).symm)

private theorem recover {q m : Nat} {x : Word 6} (h : q ∈ near m (pack x)) :
    ∃ v, q = pack v ∧ m.testBit (pack v) = true ∧ wordAdj x v := by
  obtain ⟨edge,bit⟩ := mem_near.mp h
  have lt : q < 64 := by
    obtain ⟨i,hi,e⟩ := List.any_eq_true.mp edge
    rw [← beq_iff_eq.mp e]
    apply Nat.xor_lt_two_pow (pack_lt _)
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)
  obtain ⟨v,rfl⟩ := unpacked lt
  exact ⟨v,rfl,bit,(packAdj _ _).mp edge⟩

attribute [local irreducible] pack
theorem restore {a c : Nat} (H : Separate (@wordAdj 6) a (c+1))
    (sum : a+(c+1)=26) (tests : prefixes.all acceptedAt = true) :
    ∃ f m, Isometry f ∧ Support H f m ∧ m ∈ restored := by
  let T : Separate (@wordAdj 6) a c :=
    ⟨H.left,fun i => H.right i.castSucc,H.leftOrdered,
     ⟨fun i j e => Fin.ext (congrArg (@Fin.val (c+2)) (H.rightOrdered.1 e)),
      fun i j => H.rightOrdered.2 i.castSucc j.castSucc⟩, fun i j => H.apart i j.castSucc⟩
  obtain ⟨f,m,iso,supp,mem⟩ := normalized T (by omega : a+c=25)
  have listedMem := covered (by omega) mem
  let X := Fin.last (c+1)
  let Y := (Fin.last c).castSucc
  let x := f (H.right X)
  let y := f (H.right Y)
  have empty : m.testBit (pack x) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases (supp x).mp h with ⟨i,e⟩|⟨i,e⟩
    · exact (H.apart i X).1 (iso.1 e).symm
    · have bad : X=i.castSucc := H.rightOrdered.1 (iso.1 e)
      have := congrArg Fin.val bad; simp [X] at this; omega
  have adj : wordAdj x y := (iso.2 _ _).mpr ((H.rightOrdered.2 X Y).mpr (.inr rfl))
  have present : pack y ∈ near m (pack x) := mem_near.mpr
    ⟨(packAdj _ _).mpr adj,(supp y).mpr (.inr ⟨Fin.last c,rfl⟩)⟩
  have right {i : Fin (c+2)} {q : Nat} (hq : q ∈ near m (pack (f (H.right i)))) :
      ∃ j : Fin (c+1), q = pack (f (H.right j.castSucc)) ∧
        (i.val+1=j.val ∨ j.val+1=i.val) := by
    obtain ⟨v,rfl,bit,e⟩ := recover hq
    rcases (supp v).mp bit with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact False.elim ((H.apart j i).2 (wordAdj_sym 6 ((iso.2 _ _).mp e)))
    · exact ⟨j,rfl,(H.rightOrdered.2 i j.castSucc).mp ((iso.2 _ _).mp e)⟩
  have good : eligible m (pack x) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨by simp [empty], List.any_eq_true.mpr
      ⟨pack y,present,Bool.and_eq_true_iff.mpr ⟨unique_of (y:=pack y) ?_,
        unique_of (y:=pack (f (H.right (⟨c-1,by omega⟩ : Fin (c+1)).castSucc))) ?_⟩⟩⟩
    · intro q hq
      obtain ⟨j,rfl,step⟩ := right (i:=X) hq
      have e : j=Fin.last c := Fin.ext (by simp [X] at step ⊢; omega)
      rw [e]
    · intro q hq
      obtain ⟨j,rfl,step⟩ := right (i:=Y) hq
      have e : j=(⟨c-1,by omega⟩ : Fin (c+1)) := Fin.ext (by simp [Y] at step ⊢; omega)
      rw [e]
  have accept := List.all_eq_true.mp (List.all_eq_true.mp tests m listedMem) (pack x)
    (List.mem_range.mpr (pack_lt _))
  refine ⟨f,m ||| 2^pack x,iso,?_,by simpa [good] using accept⟩
  intro v
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,supp]
  constructor
  · rintro ((hl|⟨j,e⟩)|e)
    · exact .inl hl
    · exact .inr ⟨j.castSucc,e⟩
    · exact .inr ⟨X,(pack_injective e).symm⟩
  · rintro (hl|⟨j,rfl⟩)
    · exact .inl (.inl hl)
    · induction j using Fin.lastCases with
      | last => exact .inr rfl
      | cast j => exact .inl (.inr ⟨j,rfl⟩)
#print axioms restore
end Q7Extend
