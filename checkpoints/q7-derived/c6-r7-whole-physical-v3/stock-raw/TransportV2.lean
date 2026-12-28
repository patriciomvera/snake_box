import Lean
open scoped Classical
def hitCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
noncomputable def rankCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : hitCompact z n then (Classical.choose h).val else 0
def ACompact (z : Fin 52 → Bool × Fin 64) (w d : List Nat) (n : Nat) : Prop :=
  if n≤128 then hitCompact z n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rankCompact z (n-980)/2%2=1
  else if n≤1492 then hitCompact z ((n-1109)%128+1)∧rankCompact z ((n-1109)%128+1)%3=(n-1109)/128
  else hitCompact z ((n-1493)%128+1)∧rankCompact z ((n-1493)%128+1)%5=(n-1493)/128


def idAt (z : Fin 52 → Bool × Fin 64) (i : Fin 52) : Nat :=
  1+(z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)
noncomputable def rankOrig (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : ∃ i, idAt z i = n then (Classical.choose h).val else 0
theorem idAtZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    idAt z i = (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1 := by unfold idAt; omega

theorem chooseAgree (P Q : Fin 52 → Prop) (dP : Decidable (∃ i, P i)) (dQ : Decidable (∃ i, Q i))
    (e : P = Q) :
    @dite Nat (∃ i, P i) dP (fun h => (Classical.choose h).val) (fun _ => 0) =
    @dite Nat (∃ i, Q i) dQ (fun h => (Classical.choose h).val) (fun _ => 0) := by
  subst Q
  have ds : dP = dQ := Subsingleton.elim _ _
  subst dQ
  rfl
theorem rankCompactEq (z : Fin 52 → Bool × Fin 64) (n : Nat) :
    rankOrig z n = rankCompact z n := by
  unfold rankOrig rankCompact hitCompact
  apply chooseAgree
  funext i
  rw [idAtZ]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem linkTest (z : Fin 52 → Bool × Fin 64) (w d : List Nat) :
 let hit := fun n : Nat => ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
 let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
 let A := fun n : Nat =>
  if n≤128 then hit n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rk (n-980)/2%2=1
  else if n≤1492 then hit ((n-1109)%128+1)∧rk ((n-1109)%128+1)%3=(n-1109)/128
  else hit ((n-1493)%128+1)∧rk ((n-1493)%128+1)%5=(n-1493)/128
 ∀ f : Nat → Bool, (∀ n,0<n → (f n=true ↔ A n)) →
 ∀ n,0<n → (f n=true ↔ ACompact z w d n) := by
  classical
  dsimp only
  intro f link n hn

  have e := link n hn
  simp only [ACompact,hitCompact,rankCompact]
  by_cases h128 : n≤128
  · simp only [if_pos h128] at e ⊢
    exact e
  simp only [if_neg h128] at e ⊢
  by_cases h192 : n≤192
  · simp only [if_pos h192] at e ⊢
    exact e
  simp only [if_neg h192] at e ⊢
  by_cases h256 : n≤256
  · simp only [if_pos h256] at e ⊢
    exact e
  simp only [if_neg h256] at e ⊢
  by_cases h320 : n≤320
  · simp only [if_pos h320] at e ⊢
    exact e
  simp only [if_neg h320] at e ⊢
  by_cases h980 : n≤980
  · simp only [if_pos h980] at e ⊢
    exact e
  simp only [if_neg h980] at e ⊢
  by_cases h1108 : n≤1108
  · simp only [if_pos h1108] at e ⊢
    by_cases hh : ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n-980
    · simp only [dif_pos hh] at e ⊢
      exact e
    · simp only [dif_neg hh] at e ⊢
      exact e
  simp only [if_neg h1108] at e ⊢
  by_cases h1492 : n≤1492
  · simp only [if_pos h1492] at e ⊢
    by_cases hh : ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1109)%128+1
    · simp only [dif_pos hh] at e ⊢
      exact e
    · simp only [dif_neg hh] at e ⊢
      exact e
  simp only [if_neg h1492] at e ⊢
  by_cases hh : ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1493)%128+1
  · simp only [dif_pos hh] at e ⊢
    exact e
  · simp only [dif_neg hh] at e ⊢
    exact e
#print axioms chooseAgree
#print axioms rankCompactEq
#print axioms linkTest
