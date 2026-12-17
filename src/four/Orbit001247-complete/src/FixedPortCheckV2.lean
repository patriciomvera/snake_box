import CenterExtend

namespace SnakeFixedPort
open SnakeCenterExtend SnakePairProgram SnakePairSecond SnakePairPrunedFirst
  SnakePairUnfoldedRight SnakePairTail SnakePairLiteral

def reaches (c : Config) (target : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x == target
  | k+1,x,p =>
    if p.testBit target && permit c (k+1) x p then
      (nextRight c x p).any (fun t => reaches c target k t.1 t.2)
    else false

theorem reaches_sound {x free : Nat} {xs : List Nat} (path : Tail x free xs) :
    reaches cfg (xs.getLastD x) xs.length x free = true := by
  induction path with
  | nil => simp [reaches]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := stays (Tail.cons i bound hx step good rest) good (sel:=0) (used:=0)
    change permit cfg (l.length+1) x p=true at ok
    have hasTarget := (good.2.1 _ (last_mem_head z l)).2
    simp only [List.length_cons,reaches,ok,if_true,List.getLastD_cons,hasTarget,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih⟩
    apply List.mem_filterMap.mpr
    refine ⟨i,List.mem_range.mpr bound,?_⟩
    simp [step.symm,trim,(good.2.1 z (by simp)).2]

def portReject (len mask x y : Nat) : Bool :=
  !reaches literal6 y len x ((literal6.all ^^^ mask) ||| oneBit y)

theorem port_exclusion {len mask x y : Nat} {xs : List Nat}
    (fixed : portReject len mask x y=true) (size : xs.length=len) (last : xs.getLastD x=y)
    (hx : x<64) (route : InducedSuffix x xs) (nd : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ (((cfg.all ^^^ mask) ||| oneBit y).testBit v=true)) : False := by
  have tr := suffix_has_trace hx route nd fit
  have yes := reaches_sound tr
  rw [last,size] at yes
  change reaches (configure 6) y len x (((configure 6).all ^^^ mask) ||| oneBit y) = true at yes
  rw [configure6_exact] at yes
  unfold portReject at fixed
  rw [yes] at fixed
  cases fixed

#print axioms reaches_sound
#print axioms port_exclusion
end SnakeFixedPort
