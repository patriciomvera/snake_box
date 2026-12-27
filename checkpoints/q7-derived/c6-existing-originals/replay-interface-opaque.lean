import Lean
set_option maxHeartbeats 64000000 in
theorem replayCorrect :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  ∀ {f : Nat → Bool} {x y : Nat}, Sat f x → Sat f y → ∀ k : Nat, Sat f (merge x y k) := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  change ∀ {f : Nat → Bool} {x y : Nat}, Sat f x → Sat f y → ∀ k : Nat, Sat f (merge x y k)
  intro f x y a b k
  obtain ⟨i,h,e⟩:= a
  obtain ⟨j,g,d⟩:= b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
theorem replayRefute :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  ∀ {f : Nat → Bool}, Sat f 0 → False := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  change ∀ {f : Nat → Bool}, Sat f 0 → False
  intro f h
  obtain ⟨i,a,_⟩:= h
  simp at a
set_option maxHeartbeats 64000000 in
theorem replayGrow :
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  ∀ {f : Nat → Prop} (x : Nat) {m : Nat}, (Reject f x → Holds f m) → Holds f (2^x ||| m) := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  change ∀ {f : Nat → Prop} (x : Nat) {m : Nat}, (Reject f x → Holds f m) → Holds f (2^x ||| m)
  intro f x m h
  by_cases a : Reject f x
  · obtain ⟨i,t,b⟩:= h a
    exact ⟨i,by simp [Nat.testBit_or,t],b⟩
  refine ⟨x,by simp [Nat.testBit_or],?_⟩
  unfold Reject at a
  split at a
  · rename_i e
    rw [e]
    exact @decide_eq_true (f (x/2)) (Classical.propDecidable _) (Classical.byContradiction a)
  · rename_i e
    have eq:= Bool.eq_false_iff.mpr e
    rw [eq]
    exact @decide_eq_false (f (x/2)) (Classical.propDecidable _) a
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem replayInterface : True := by
  let Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
  let merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
  have correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k):= @replayCorrect f x y a b k
  have refute {f : Nat → Bool} (h : Sat f 0) : False:= @replayRefute f h
  let Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
  let Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
  have grow {f : Nat → Prop} (x : Nat) {m : Nat} (h : Reject f x → Holds f m) : Holds f (2^x ||| m):= @replayGrow f x m h
  have R {f : Nat → Prop} {x y : Nat} (a : Holds f x) (b : Holds f y) (k : Nat) : Holds f (merge x y k):= @correct (fun n => @decide (f n) (Classical.propDecidable _)) x y a b k
  have finish {f : Nat → Prop} (h : Holds f 0) : False:= @refute (fun n => @decide (f n) (Classical.propDecidable _)) h
  have L2 (f : Nat → Prop) (a0 a1 : Nat) (h : Reject f a0 → Reject f a1 → False) : Holds f (2^a0 ||| (2^a1 ||| (0))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => False.elim (h u0 u1)))
  have L3 (f : Nat → Prop) (a0 a1 a2 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (0)))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => False.elim (h u0 u1 u2))))
  have L4 (f : Nat → Prop) (a0 a1 a2 a3 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (0))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => False.elim (h u0 u1 u2 u3)))))
  have L5 (f : Nat → Prop) (a0 a1 a2 a3 a4 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (0)))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => False.elim (h u0 u1 u2 u3 u4))))))
  have L6 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (0))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => False.elim (h u0 u1 u2 u3 u4 u5)))))))
  have L7 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (0)))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => False.elim (h u0 u1 u2 u3 u4 u5 u6))))))))
  have L8 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → Reject f a7 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (2^a7 ||| (0))))))))) :=
    grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => grow a7 (fun u7 => False.elim (h u0 u1 u2 u3 u4 u5 u6 u7)))))))))
  have demo (f : Nat → Prop) (a : Holds f 4) (b : Holds f 8) : False := by
    have x : Holds f 0 := R a b 1
    exact finish x
  have demo2 (f : Nat → Prop) (a : Reject f 2 → Reject f 3 → False) : Holds f (2^2 ||| 2^3) := L2 f 2 3 a
  exact True.intro
#print axioms replayCorrect
#print axioms replayRefute
#print axioms replayGrow
#print axioms replayInterface
