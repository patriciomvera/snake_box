import Profiles
open SnakeCut SnakeAllCrossings SnakeCrossingCaps SnakeOneCrossing
namespace Higher
def generate (k : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0,s,_ => if s=0 then [[]] else []
  | n+1,s,m => ((List.range (min s m + 1)).filter (· ≥ k)).flatMap fun a =>
      if n*k ≤ s-a ∧ s-a ≤ n*a then
        (generate k n (s-a) a).map (a :: ·)
      else []

theorem bounded (l : List Nat) (k m : Nat) (lo : ∀ a ∈ l, k ≤ a) (hi : ∀ a ∈ l, a ≤ m) :
    l.length*k ≤ l.sum ∧ l.sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.forall_mem_cons] at lo hi
    have := ih lo.2 hi.2
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega
theorem enumerate (k m : Nat) (l : List Nat) (ord : l.Pairwise (· ≥ ·))
    (lo : ∀ a ∈ l, k ≤ a) (hi : ∀ a ∈ l, a ≤ m) :
    l ∈ generate k l.length l.sum m := by
  induction l generalizing m with
  | nil => simp [generate]
  | cons a t ih =>
    simp only [List.forall_mem_cons,List.pairwise_cons] at lo hi ord
    have b := bounded t k a lo.2 ord.1
    simp only [List.length_cons,List.sum_cons,generate,List.mem_flatMap]
    refine ⟨a,by simp; omega,?_⟩
    rw [Nat.add_sub_cancel_left,if_pos b]
    exact List.mem_map.mpr ⟨t,ih a ord.2 lo.2 ord.1,rfl⟩
def profiles (k : Nat) := generate k 7 51 51
theorem covered {k} {w : Snake} (g : Ordered (@wordAdj 7) w) (mk : Minimum k w) :
    profile w ∈ profiles k := by
  obtain ⟨len,s,ord,lo⟩ := valid g mk
  have e := enumerate k 51 (profile w) ord lo (by
    intro x hx
    have t := (List.perm_cons_erase hx).sum_nat
    rw [List.sum_cons,s] at t
    omega)
  rwa [len,s] at e
#eval (profiles 5).length
#eval (profiles 6).length
#eval (profiles 7).length
#print axioms covered
