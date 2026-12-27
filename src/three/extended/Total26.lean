import Restore26
import Test26
import Transport26
namespace Q7Extend
open C3Rows C3Sat LeftToSolvePilot
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SnakeForestExtremalFast SnakePairLiteral SnakePairProgram C3Banks

open SnakeAllCrossings
private theorem moved {k : Nat} {p : Fin (k+1) → Word 6} {f : Word 6 → Word 6}
    (iso : Isometry f) (h : Ordered (@wordAdj 6) p) : Ordered (@wordAdj 6) (f ∘ p) :=
  ⟨fun _ _ e => h.1 (iso.1 e),fun i j => (iso.2 _ _).trans (h.2 i j)⟩

private theorem useLight {s t m x y z k r : Nat} (cut : LightExcluded s t m x y z)
    (sum : k+r=t) (mk : 2≤k) (rank : s≤min k r)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (hx : pack (a 0)=x) (hy : pack (a (Fin.last k))=y) (hz : pack (b 0)=z)
    (ha : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (hb : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) : False := by
  have e : r=t-k := by omega
  subst r
  exact cut k (by omega) mk rank a b oa ob hx hy hz ha hb apart

theorem ranked (s : Nat) : Ranked 26 s := by
  intro a b c d p g r budget rank tie
  have total := r.total
  have mb := interior_min p g (p 0).1 r.ha r.hb r.hc r.ra r.rb r.rc
  have mc := interior_min p g (!(p 0).1) r.hb r.hc r.hd r.rb (by simpa using r.rc) r.rd
  let H : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra,same_run p g r.hc _ r.rc,
     apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  obtain ⟨f,m,iso,supp,mem⟩ : ∃ f m, Isometry f ∧ Support H f m ∧ m ∈ restored := by
    cases c with
    | zero => omega
    | succ c => exact restore H budget allTests
  let B := fun i : Fin (b+1) => (p (atRun (0+a+1) b r.hb i)).2
  let D := fun i : Fin (d+1) => (p (atRun (0+a+1+b+1+c+1) d r.hd i)).2
  have ab := neighbor_runs p g r.ha r.hb _ r.ra r.rb
  have bc := neighbor_runs p g r.hb r.hc _ r.rb (by intro j; simpa using r.rc j)
  have cd' := neighbor_runs p g r.hc r.hd _ r.rc r.rd
  have ad : ∀ i j, H.left i ≠ D j := by
    intro i j eq
    have step := (g.2 (atRun 0 a r.ha i) (atRun (0+a+1+b+1+c+1) d r.hd j)).mp
      (Or.inr ⟨by rw [r.ra i,r.rd j]; simp, eq⟩)
    simp only [atRun] at step
    omega
  have mark : Marked 26 s m (pack (f (B 0))) (pack (f (B (Fin.last b)))) (pack (f (D 0))) := by
    refine ⟨a,c,H,f,budget,rank,mc,iso,supp,?_,?_,?_⟩
    · exact congrArg (fun v => pack (f v)) ((ab (Fin.last a) 0).mpr ⟨rfl,rfl⟩)
    · exact congrArg (fun v => pack (f v)) ((bc (Fin.last b) 0).mpr ⟨rfl,rfl⟩).symm
    · exact congrArg (fun v => pack (f v)) ((cd' (Fin.last c) 0).mpr ⟨rfl,rfl⟩)
  refine useLight (checkedBank m mem mark) (by omega : b+d=22) mb (Nat.zero_le _)
    (f ∘ B) (f ∘ D) (moved iso (same_run p g r.hb _ r.rb))
    (moved iso (same_run p g r.hd _ r.rd)) rfl rfl rfl ?_ ?_ ?_
  · intro i hi hj
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (B i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact hi (((ab j i).mp (iso.1 h).symm).2)
    · exact hj (((bc i j).mp (iso.1 h)).1)
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (D i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact ad j i (iso.1 h).symm
    · exact hi (((cd' j i).mp (iso.1 h).symm).2)
  · intro i j
    have ap := apart_runs p g r.hb r.hd (by omega) _ r.rb r.rd i j
    exact ⟨fun eq => ap.1 (iso.1 eq),fun edge => ap.2 ((iso.2 _ _).mp edge)⟩
theorem total26_blocked : LowerTotalBlocked 26 := by
  intro axis w good a b c d shape ac bd hit
  let p : P := fun i => splitWord (swapWord axis (w i))
  have g : Good p := SnakeCross3.cut_order axis w good
  have r : WindowData p a b c d := windows p a b c d shape
  have len := r.total
  by_cases dir : a+c=26 ∧ (26=24 → min a c ≤ min b d)
  · exact ranked (min a c) p g r dir.1 rfl dir.2
  · exact ranked (min d b) _ (reverse_ordered g) (reverse_windows r)
      (by omega) rfl (by omega)
theorem three_of_24 (lower24 : LowerTotalBlocked 24) : ¬ CaseWitness 3 := by
  have lower25 := SnakeQ7Assembly.crossing3_heavy25_blocked
  rintro ⟨axis,w,ordered,counted⟩
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  obtain ⟨a,b,c,d,shape⟩ := SnakeCross3.shape3 s (sideSequence p) counted
  have ord : Ordered (productAdj (@wordAdj 6)) p := SnakeCross3.cut_order axis w ordered
  let data := windows p a b c d shape
  have total := data.total
  have pairAC : Separate (@wordAdj 6) a c := ⟨_,_,same_run p ord data.ha s data.ra,
    same_run p ord data.hc s data.rc,apart_runs p ord data.ha data.hc (by omega) s data.ra data.rc⟩
  have pairBD : Separate (@wordAdj 6) b d := ⟨_,_,same_run p ord data.hb (!s) data.rb,
    same_run p ord data.hd (!s) data.rd,apart_runs p ord data.hb data.hd (by omega) (!s) data.rb data.rd⟩
  have capAC := q6TwoComponents a c pairAC
  have capBD := q6TwoComponents b d pairBD
  by_cases h26 : a+c=26 ∨ b+d=26
  · exact total26_blocked axis w ordered a b c d shape capAC capBD h26
  by_cases h25 : a+c=25 ∨ b+d=25
  · exact lower25 axis w ordered a b c d shape (by omega) (by omega) h25
  · exact lower24 axis w ordered a b c d shape (by omega) (by omega) (by omega)
#print axioms total26_blocked
#print axioms three_of_24
end Q7Extend
