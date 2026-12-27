import RankFront
namespace C3Low
open SnakeForestExtremalFast SnakeForestSearch SnakePairProgram SnakePairLiteral SnakeForestCert SnakeForestJointBudget
def collect : Nat → State → Nat → List Nat
| 0,s,av => extremalMasks literal6 0 25 0 s av
| k+1,s,av =>
  let front := if k+1 ≤ 8 then extremalMasks literal6 (k+1) 25 0 s av else []
  if jointBudget literal6 25 (s.selected ||| s.free) then
    front ++ (next literal6 s).flatMap (fun t => collect k t (excludeSite literal6 t.x av))
  else front

open C3Rank12 C3Rows

theorem collects {r n : Nat} (hr : r ≤ 8) (s : State) (a m : Nat)
    (h : m ∈ extremalMasks literal6 r 25 n s a) : m ∈ collect (r+n) s a := by
  induction n generalizing s a with
  | zero =>
    rw [Nat.add_zero]
    cases r with
    | zero => exact h
    | succ r =>
      rw [collect,if_pos hr]
      split
      · exact List.mem_append_left _ h
      · exact h
  | succ n ih =>
    rw [extremalMasks] at h
    split at h
    · rename_i ok
      have budget := (Bool.and_eq_true_iff.mp ok).2
      obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
      rw [Nat.add_succ,collect,if_pos budget]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,ih t _ hm⟩)
    · simp at h

theorem descend {r n : Nat} (hr : r ≤ 8) (v : C3Rank12.Node) (m : Nat) (k : Nat)
    (h : m ∈ extremalMasks literal6 r 25 (n+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ collect (r+n) w.1 w.2 := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,collects hr _ _ _ h⟩
  | succ k ih =>
    rw [Nat.add_succ,extremalMasks] at h
    split at h
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,hit⟩ := ih (t,excludeSite literal6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at h

theorem low_front {r m : Nat} (hr : r ≤ 8) (h : m ∈ masks 25 r) :
    ∃ w ∈ stems, m ∈ collect 18 w.1 w.2 := by
  unfold masks at h
  rw [show 25-r=18-r+7 by omega] at h
  have u := descend (n:=18-r) hr (starting literal6,startAvailable literal6) m 7 h
  rw [show r+(18-r)=18 by omega] at u
  exact u

theorem children {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next literal6 s,
      (collect 17 t (excludeSite literal6 t.x a)).all l.contains = true) :
    (collect 18 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [collect,if_neg (by decide : ¬ 17+1 ≤ 8)] at mem
  split at mem
  · rw [List.nil_append] at mem
    obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Low
