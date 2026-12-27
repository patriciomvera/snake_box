import ForestExtremalFast
import FixedPortFast
namespace SnakeCross3Ports
open SnakeForestSearch SnakeForestExtremalFast SnakePairProgram SnakePairParity
  SnakePairSecond SnakePairTail SnakePairPrunedFirst SnakePairLiteral SnakePairUnfoldedRight
  SnakeInteriorFast SnakePairFastSecond LeftToSolvePilot

def unroot (c : Config) (a x : Nat) := a &&& (c.all ^^^ oneBit x)

theorem unroot_fit {r a : Nat} (o : OtherPath r) (h : Fits o a) :
    ∀ v ∈ o.suffix, v < 64 ∧ (unroot cfg a o.root).testBit v = true := by
  intro v hv
  obtain ⟨bd,hit⟩ := h v (by simp [hv])
  have miss : (oneBit o.root).testBit v = false := by
    rw [oneBitTest]
    exact decide_eq_false (fun eq => (List.nodup_cons.mp o.nodup).1 (eq ▸ hv))
  have inside : cfg.all.testBit v = true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bd
  exact ⟨bd,by simp [unroot,Nat.testBit_and,Nat.testBit_xor,hit,inside,miss]⟩

def paired (c : Config) (target root r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,x,_,av =>
    x == target && av.testBit root && enoughFast c r av && safeSecondOn c r root (unroot c av root)
  | k+1,x,p,av =>
    if SnakeFixedPortFast.guard c target (k+1) x p then
      (nextRight c x p).any (fun t => paired c target root r k t.1 t.2 (excludeSite c t.1 av))
    else false

theorem paired_sound {r x p av : Nat} {xs : List Nat} (path : Tail x p xs)
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup) (o : OtherPath r)
    (fit : Fits o av)
    (apart : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v ≠ u ∧ singleFlip 6 u v = false) :
    paired cfg (xs.getLastD x) o.root r xs.length x p av = true := by
  induction path generalizing av with
  | nil =>
    have hr := fit o.root (by simp)
    have dest := enoughFast_sound o fit
    have yes := safeSecond_accepts_induced hr.1 o.induced (List.nodup_cons.mp o.nodup).2 (unroot_fit o fit)
    simp only [List.getLastD_nil,List.length_nil,paired,BEq.rfl,hr.2,dest,Bool.and_self,Bool.true_and]
    rw [SnakePairFastSecond.on_cfg]
    rw [o.length] at yes
    exact yes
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
    simp only [List.length_cons,paired,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2 newFit
      (fun u hu => apart u (by simp [hu]))⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩

def unblocked (c : Config) (occupied ports : Nat) := (c.all ^^^ occupied) ||| ports

def passes (m x y z k : Nat) : Bool :=
  paired literal6 y z (22-k) k x
    (unroot literal6 (unblocked literal6 m (oneBit y)) x)
    (excludeSite literal6 x (unblocked literal6 m (oneBit z)))

def excludes (m x y z : Nat) : Bool :=
  (List.range 23).all (fun k => !passes m x y z k)

#print axioms paired_sound
end SnakeCross3Ports
