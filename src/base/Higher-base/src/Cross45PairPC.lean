
import Cross3PortGeometry

namespace SnakeCross45Parallel
open SnakeForestSearch SnakePairProgram SnakePairParity SnakePairSecond SnakePairTail
  SnakePairLiteral SnakePairPrunedFirst SnakePairUnfoldedRight SnakeInteriorFast
  SnakeFixedPortFast LeftToSolvePilot
open SnakeCross3Ports (unroot unroot_fit allowed unblocked)

-- Exhaust first route exactly; for each completed route test the second,
-- excluding its root and all neighbors of vertices in the first route.
def twoThrough (c : Config) (target root finish r : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0,x,_,av => x == target && av.testBit root &&
      reaches c finish r root (unroot c av root)
  | k+1,x,p,av =>
    if SnakeFixedPortFast.guard c target (k+1) x p then
      (nextRight c x p).any (fun t => twoThrough c target root finish r
        k t.1 t.2 (excludeSite c t.1 av))
    else false

theorem twoThrough_sound {r x p av : Nat} {xs : List Nat}
    (path : Tail x p xs) (ind : InducedSuffix x xs)
    (nd : (x::xs).Nodup) (o : OtherPath r) (fit : Fits o av)
    (apart : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    twoThrough cfg (xs.getLastD x) o.root (o.suffix.getLastD o.root) r
      xs.length x p av = true := by
  induction path generalizing av with
  | nil =>
    have hr := fit o.root (by simp)
    have tail := suffix_has_trace hr.1 o.induced (List.nodup_cons.mp o.nodup).2 (unroot_fit o fit)
    have accept := reaches_sound tail o.induced o.nodup
    rw [o.length] at accept
    simp only [List.getLastD_nil,List.length_nil,twoThrough,BEq.rfl,hr.2,Bool.and_self,Bool.true_and]
    exact accept
  | @cons x p z l i bound hx step good rest ih =>
    have ok := budget_sound x p (z::l) good.1 good.2.1 good.2.2
    have hasTarget := (good.2.1 _ (SnakeCenterExtend.last_mem_head z l)).2
    let k : OtherPath (z::l).length := ⟨x,z::l,rfl,ind,nd⟩
    have ff : Fits k (oneBit x ||| p) := by
      intro v hv
      change v ∈ x::z::l at hv
      rcases List.mem_cons.mp hv with e | h
      · subst v
        exact ⟨hx,by simp [Nat.testBit_or,oneBitTest]⟩
      · obtain ⟨hv,hb⟩ := good.2.1 v h
        exact ⟨hv,by simp [Nat.testBit_or,hb]⟩
    have interior := enoughFast_sound k ff
    change parityBudget cfg x p (l.length+1)=true at ok
    have gd : SnakeFixedPortFast.guard cfg (l.getLastD z) (l.length+1) x p = true := by
      simp only [SnakeFixedPortFast.guard,hasTarget,ok,Bool.and_self,Bool.true_and]
      split
      · exact interior
      · rfl
    have newFit : Fits o (excludeSite cfg z av) := by
      intro v hv
      obtain ⟨bd,bit⟩ := fit v hv
      obtain ⟨ne,noadj⟩ := apart z (by simp) v hv
      exact ⟨bd,excludeSite_preserves (good.2.1 z (by simp)).1 bd bit ne noadj⟩
    simp only [List.length_cons,twoThrough,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2 newFit
      (fun u hu => apart u (by simp [hu]))⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩

def passes (m x y z w k r : Nat) : Bool :=
  twoThrough literal6 y z w r k x
    (unroot literal6 (unblocked literal6 m (oneBit y)) x)
    (excludeSite literal6 x (unblocked literal6 m (oneBit z ||| oneBit w)))

theorem passes_sound {m k r : Nat} (a : OtherPath k) (b : OtherPath r)
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root ∨ v = b.suffix.getLastD b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    passes m a.root (a.suffix.getLastD a.root) b.root
      (b.suffix.getLastD b.root) k r = true := by
  let av := unblocked cfg m (oneBit (a.suffix.getLastD a.root))
  have fit : ∀ v ∈ a.suffix, v < 64 ∧ (unroot cfg av a.root).testBit v = true := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedA v hv
    have hit := allowed bd good
    have miss : (oneBit a.root).testBit v = false := by
      rw [oneBitTest]
      exact decide_eq_false (fun eq => (List.nodup_cons.mp a.nodup).1 (eq ▸ hv))
    have pos : cfg.all.testBit v = true := by
      change (2^64-1).testBit v = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bd
    have hit' : av.testBit v = true := hit
    exact ⟨bd,by simp only [unroot,Nat.testBit_and,Nat.testBit_xor,hit',pos,miss]; decide⟩
  have path := suffix_has_trace rootBound a.induced (List.nodup_cons.mp a.nodup).2 fit
  have host : Fits b (excludeSite cfg a.root
      (unblocked cfg m (oneBit b.root ||| oneBit (b.suffix.getLastD b.root)))) := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedB v hv
    obtain ⟨neq,noadj⟩ := apart a.root (by simp) v hv
    apply And.intro bd
    apply excludeSite_preserves rootBound bd _ neq noadj
    simp only [unblocked,Nat.testBit_or,Nat.testBit_xor,oneBitTest]
    have pos : cfg.all.testBit v = true := by
      change (2^64-1).testBit v = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bd
    rcases good with h | h | h <;> simp [pos,h]
  have v := twoThrough_sound path a.induced a.nodup b host
    (fun u hu => apart u (by simp [hu]))
  rw [a.length] at v
  simp only [av] at v
  rw [show cfg = literal6 from configure6_exact] at v
  simpa only [passes] using v

def endpointParity (x y k : Nat) : Bool :=
  color y == (if k % 2 = 0 then color x else !(color x))

def passesGuarded (m x y z w k r : Nat) : Bool :=
  endpointParity x y k && endpointParity z w r && passes m x y z w k r

theorem passesGuarded_sound {m k r : Nat} (a : OtherPath k) (b : OtherPath r)
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root ∨ v = b.suffix.getLastD b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    passesGuarded m a.root (a.suffix.getLastD a.root) b.root
      (b.suffix.getLastD b.root) k r = true := by
  have pa := SnakeCross3Ports.portColor a.induced rootBound
    (fun v h => (allowedA v h).1)
  have pb := SnakeCross3Ports.portColor b.induced (allowedB b.root (by simp)).1
    (fun v h => (allowedB v (by simp [h])).1)
  rw [a.length] at pa
  rw [b.length] at pb
  simp only [passesGuarded,endpointParity,pa,pb,BEq.rfl,Bool.true_and]
  exact passes_sound a b allowedA allowedB rootBound apart

def excludesTotal (m x y z w total : Nat) : Bool :=
  (List.range (total+1)).all (fun k => !passesGuarded m x y z w k (total-k))

theorem excludesTotal_sound {m k r : Nat} (a : OtherPath k) (b : OtherPath r)
    (checked : excludesTotal m a.root (a.suffix.getLastD a.root)
      b.root (b.suffix.getLastD b.root) (k+r) = true)
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root ∨ v = b.suffix.getLastD b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) : False := by
  unfold excludesTotal at checked
  have no := (List.all_eq_true.mp checked) k (List.mem_range.mpr (by omega))
  have yes := passesGuarded_sound a b allowedA allowedB rootBound apart
  rw [show k+r-k=r by omega, yes] at no
  contradiction

-- Two interior routes cut from independent 50-edge witnesses.
theorem four_control :
    passesGuarded 6353901916915782795 62 47 7 22 12 12 = true := by decide +kernel
theorem five_control :
    passesGuarded 13879077210233504971 6 10 40 46 6 6 = true := by decide +kernel

-- Certify ALL splits of each fixed odd total, before entering the DFS.
theorem four_fixed_total_25 :
    excludesTotal 6353901916915782795 62 47 7 22 25 = true := by decide +kernel
theorem five_fixed_internal_total_13 :
    excludesTotal 13879077210233504971 6 10 40 46 13 = true := by decide +kernel
#print axioms passesGuarded_sound
#print axioms four_control
#print axioms five_control
#print axioms excludesTotal_sound
#print axioms four_fixed_total_25
#print axioms five_fixed_internal_total_13
end SnakeCross45Parallel

