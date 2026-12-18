import StarRows

namespace C3Sat
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairFirst SnakePairLink
  SnakeCross3PortColor LeftToSolvePilot

inductive Tree where
| leaf
| cut (u v w t : Nat) (a b c d : Tree)

def verify (x y z : Nat) : Tree → Nat → Bool
| .leaf, m => !room m x y z
| .cut u v w t a b c d, m =>
    claw u v w t && verify x y z a (m ||| drawn [u]) &&
    verify x y z b (m ||| drawn [v]) && verify x y z c (m ||| drawn [w]) &&
    verify x y z d (m ||| drawn [t])

theorem sound {m x y z : Nat} (tree : Tree) (cert : verify x y z tree m = true) :
    LightExcluded 0 23 m x y z := by
  induction tree generalizing m with
  | leaf =>
    intro k hk mk _ a b oa ob hx hy hz ha hb apart
    have ok := fits_room (by omega : k+(23-k)=23) (split_fits_of_words mk a b oa ob ha hb apart)
    rw [hx,hy,hz] at ok
    simp [verify,ok] at cert
  | cut u v w t _ _ _ _ iu iv iw it =>
    simp only [verify,Bool.and_eq_true] at cert
    obtain ⟨⟨⟨⟨e,cu⟩,cv⟩,cw⟩,ct⟩ := cert
    intro k hk mk rk a b oa ob hx hy hz ha hb apart
    have must : ∀ p, LightExcluded 0 23 (m ||| drawn [p]) x y z → InRun a p ∨ InRun b p := by
      intro p h
      apply Classical.byContradiction
      intro miss
      apply h k hk mk rk a b oa ob hx hy hz _ _ apart
      · intro i hi hj
        rw [Nat.testBit_or,ha i hi hj,Bool.false_or]
        exact Bool.eq_false_iff.mpr (fun bad =>
          miss (.inl ⟨i,List.mem_singleton.mp ((drawn_spec _ _).mp bad)⟩))
      · intro i hi
        rw [Nat.testBit_or,hb i hi,Bool.false_or]
        exact Bool.eq_false_iff.mpr (fun bad =>
          miss (.inr ⟨i,List.mem_singleton.mp ((drawn_spec _ _).mp bad)⟩))
    rcases must u (iu cu) with h|h
    · exact noClaw oa (fun i j => (apart i j).2) h (must v (iv cv)) (must w (iw cw)) (must t (it ct)) e
    · exact noClaw ob (fun j i g => (apart i j).2 (wordAdj_sym 6 g)) h
        (must v (iv cv)).symm (must w (iw cw)).symm (must t (it ct)).symm e

private theorem congrVerify {x y z a b c : Nat}
    (h : ∀ mask col, farSites mask x y z col = farSites mask a b c col)
    (tree : Tree) (m : Nat) : verify x y z tree m = verify a b c tree m := by
  induction tree generalizing m with
  | leaf => simp only [verify,room,h]
  | cut _ _ _ _ _ _ _ _ iu iv iw it => simp only [verify,iu,iv,iw,it]

theorem treeSix {x y z m : Nat} (tree : Tree) (cert : verify x y z tree m = true) :
    batch m x y z := by
  have yxz := (congrVerify (fun n c => (farSwap n x y z c).1) tree m).symm.trans cert
  have xzy := (congrVerify (fun n c => (farSwap n x y z c).2) tree m).symm.trans cert
  have zxy := (congrVerify (fun n c => (farSwap n x z y c).1) tree m).symm.trans xzy
  have yzx := (congrVerify (fun n c => (farSwap n y x z c).2) tree m).symm.trans yxz
  have zyx := (congrVerify (fun n c => (farSwap n y z x c).1) tree m).symm.trans yzx
  rintro a b c (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  all_goals apply sound tree; assumption

end C3Sat
