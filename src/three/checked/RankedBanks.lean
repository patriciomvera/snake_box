import Cross3Assembly
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings SnakeCrossingCaps
open SnakeCross3Completion

namespace C3Banks
abbrev P := Fin 52 → Bool × Word 6
abbrev Good (p : P) := Ordered (productAdj (@wordAdj 6)) p

theorem reverse_windows {p : P} {a b c d : Nat} (r : WindowData p a b c d) :
    WindowData (fun i => p i.rev) d c b a := by
  have total := r.total
  have ha : 0+d ≤ 51 := by omega
  have hb : 0+d+1+c ≤ 51 := by omega
  have hc : 0+d+1+c+1+b ≤ 51 := by omega
  have hd : 0+d+1+c+1+b+1+a ≤ 51 := by omega
  have start : (p (0 : Fin 52).rev).1 = !(p 0).1 := by
    have eq : (0 : Fin 52).rev = atRun (0+a+1+b+1+c+1) d r.hd (0 : Fin (d+1)).rev :=
      Fin.ext (by simp [atRun]; omega)
    rw [eq]
    exact r.rd _
  refine ⟨by omega,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · intro i
    have eq : (atRun 0 d ha i).rev = atRun (0+a+1+b+1+c+1) d r.hd i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rd i.rev
  · intro i
    have eq : (atRun (0+d+1) c hb i).rev = atRun (0+a+1+b+1) c r.hc i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.rc i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1) b hc i).rev = atRun (0+a+1) b r.hb i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rb i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1+b+1) a hd i).rev = atRun 0 a r.ha i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.ra i.rev

def Ranked (n short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=n → min a c=short → (n=24 → min a c ≤ min b d) → False

theorem lower {n : Nat} (hn : n=24 ∨ n=25)
    (all : ∀ i, i ≤ 12 → Ranked n i) : LowerTotalBlocked n := by
  intro axis w good a b c d shape ac bd hit
  let p : P := fun i => splitWord (swapWord axis (w i))
  have g : Good p := SnakeCross3.cut_order axis w good
  have r : WindowData p a b c d := windows p a b c d shape
  have len := r.total
  by_cases dir : a+c=n ∧ (n=24 → min a c ≤ min b d)
  · exact all (min a c) (by omega) p g r dir.1 rfl dir.2
  · exact all (min d b) (by omega) _ (reverse_ordered g) (reverse_windows r)
      (by omega) rfl (by omega)
end C3Banks

namespace SnakeCross3LowerCoverage
def RankedHeavy24Exclusion (short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : Fin 52 → Bool × Word 6)
    (ordered : Ordered (productAdj (@wordAdj 6)) p) (data : WindowData p a b c d),
    a+c=24 → min a c=short → min a c ≤ min b d → False

theorem lower24_of_ranked (bank : ∀ i, i ≤ 12 → RankedHeavy24Exclusion i) :
    LowerTotalBlocked 24 := by
  apply C3Banks.lower (Or.inl rfl)
  intro i hi a b c d p g r e k rank
  exact bank i hi p g r e k (rank rfl)
end SnakeCross3LowerCoverage

namespace C3Banks
def Heavy25Exclusion (i : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=25 → min a c=i → False

theorem lower25_of_ranked (bank : ∀ i, i ≤ 12 → Heavy25Exclusion i) :
    LowerTotalBlocked 25 := by
  apply lower (Or.inr rfl)
  intro i hi a b c d p g r e k _
  exact bank i hi p g r e k

theorem rank5_of_no_pair (no : Separate (@wordAdj 6) 20 5 → False) :
    Heavy25Exclusion 5 := by
  intro a b c d p g r e k
  have pair : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra, same_run p g r.hc _ r.rc,
      apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  have cases : (a=20 ∧ c=5) ∨ (a=5 ∧ c=20) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no pair
  · exact (SnakeForestCert.separated_symmetric pair).elim no
end C3Banks
