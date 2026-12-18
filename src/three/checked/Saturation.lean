import WindowRows

namespace C3Sat
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairParity SnakePairLink
  SnakePairFirst SnakeCross3PortColor LeftToSolvePilot

def InRun {k : Nat} (a : Fin (k+1) → Word 6) (u : Nat) := ∃ i, pack (a i) = u

def claw (u v w t : Nat) : Bool :=
  v != w && w != t && v != t && singleFlip 6 u v && singleFlip 6 u w && singleFlip 6 u t

private theorem noClaw {k r u v w t : Nat}
    {a : Fin (k+1) → Word 6} {b : Fin (r+1) → Word 6}
    (oa : Ordered (@wordAdj 6) a) (sep : ∀ i j, ¬wordAdj (a i) (b j))
    (hu : InRun a u) (hv : InRun a v ∨ InRun b v) (hw : InRun a w ∨ InRun b w)
    (ht : InRun a t ∨ InRun b t) (h : claw u v w t = true) : False := by
  obtain ⟨i,rfl⟩ := hu
  simp only [claw,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ne1,ne2⟩,ne3⟩,ev⟩,ew⟩,et⟩ := h
  have near : ∀ p, InRun a p ∨ InRun b p → singleFlip 6 (pack (a i)) p = true →
      ∃ j, pack (a j) = p ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩) e
    · exact ⟨j,rfl,(oa.2 i j).mp ((packAdj _ _).mp e)⟩
    · exact False.elim (sep i j ((packAdj _ _).mp e))
  obtain ⟨j,rfl,hj⟩ := near _ hv ev
  obtain ⟨l,rfl,hl⟩ := near _ hw ew
  obtain ⟨p,rfl,hp⟩ := near _ ht et
  have neq : ∀ x y, pack (a x) ≠ pack (a y) → x.val ≠ y.val :=
    fun _ _ h e => h (congrArg (fun i => pack (a i)) (Fin.ext e))
  have := neq _ _ ne1
  have := neq _ _ ne2
  have := neq _ _ ne3
  omega

def room (m x y z : Nat) : Bool :=
  let f := (farSites m x y z false).length
  let t := (farSites m x y z true).length
  decide (9 ≤ f ∧ 9 ≤ t ∧ 19 ≤ f + t)

theorem fits_room {k r m x y z : Nat} (len : k+r=23)
    (ok : splitFits m x y z k r = true) : room m x y z = true := by
  have f := List.all_eq_true.mp ok false (by simp)
  have t := List.all_eq_true.mp ok true (by simp)
  simp only [room,decide_eq_true_eq]
  simp only [colorNeed,colorCapacity] at f t
  cases hx : color x <;> cases hz : color z <;>
    by_cases hr : 0 < r <;> simp [hx,hz,hr] at f t <;> omega

abbrev Star := Nat × Nat × Nat × Nat

def refutes (m x y z : Nat) (stars : List Star) : Bool :=
  let forced := fun p => !room (m ||| drawn [p]) x y z
  stars.all (fun (u,v,w,t) => claw u v w t && forced v && forced w && forced t) &&
    !room (m ||| drawn (stars.map Prod.fst)) x y z

theorem light {m x y z : Nat} (stars : List Star) (cert : refutes m x y z stars = true) :
    LightExcluded 0 23 m x y z := by
  intro k hk mk _ a b oa ob hx hy hz ha hb apart
  let used := fun u => InRun a u ∨ InRun b u
  have space : ∀ l : List Nat, (∀ u ∈ l, ¬ used u) → room (m ||| drawn l) x y z = true := by
    intro l h
    have free : ∀ u, used u → m.testBit u = false → (m ||| drawn l).testBit u = false := by
      intro u hu hm
      rw [Nat.testBit_or,hm,Bool.false_or]
      exact Bool.eq_false_iff.mpr (fun e => h u ((drawn_spec _ _).mp e) hu)
    rw [←hx,←hy,←hz]
    exact fits_room (by omega : k+(23-k)=23) (split_fits_of_words mk a b oa ob
      (fun i e f => free _ (.inl ⟨i,rfl⟩) (ha i e f))
      (fun i e => free _ (.inr ⟨i,rfl⟩) (hb i e)) apart)
  have must : ∀ v, (!room (m ||| drawn [v]) x y z) = true → used v := by
    intro v h
    apply Classical.byContradiction
    intro miss
    rw [space [v] (by simpa using miss)] at h
    contradiction
  obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp cert
  suffices room (m ||| drawn (stars.map Prod.fst)) x y z = true by rw [this] at bad; contradiction
  apply space
  intro u hu hit
  obtain ⟨⟨p,v,w,t⟩,hm,rfl⟩ := List.mem_map.mp hu
  have h := List.all_eq_true.mp ok _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨e,hv⟩,hw⟩,ht⟩ := h
  rcases hit with hit|hit
  · exact noClaw oa (fun i j => (apart i j).2) hit (must _ hv) (must _ hw) (must _ ht) e
  · exact noClaw ob (fun j i g => (apart i j).2 (wordAdj_sym 6 g)) hit
      (must _ hv).symm (must _ hw).symm (must _ ht).symm e


private theorem farSwap (m x y z : Nat) (c : Bool) :
    farSites m x y z c = farSites m y x z c ∧ farSites m x y z c = farSites m x z y c := by
  unfold farSites
  constructor <;> congr 1 <;> funext i <;> simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private theorem same {m x y z a b c : Nat} {stars : List Star}
    (h : ∀ mask col, farSites mask x y z col = farSites mask a b c col)
    (cert : refutes m x y z stars = true) : refutes m a b c stars = true := by
  simpa only [refutes,room,h] using cert

def batch (m x y z : Nat) := ∀ a b c,
    (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=x ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨
    (a=z ∧ b=x ∧ c=y) ∨ (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=y ∧ c=x) →
    LightExcluded 0 23 m a b c

theorem six {m x y z : Nat} (stars : List Star) (cert : refutes m x y z stars = true) :
    batch m x y z := by
  have yxz := same (fun n c => (farSwap n x y z c).1) cert
  have xzy := same (fun n c => (farSwap n x y z c).2) cert
  have zxy := same (fun n c => (farSwap n x z y c).1) xzy
  have yzx := same (fun n c => (farSwap n y x z c).2) yxz
  have zyx := same (fun n c => (farSwap n y z x c).1) yzx
  rintro a b c (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  all_goals apply light stars; assumption

end C3Sat
