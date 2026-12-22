import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/- Any violation contains a prefix with exactly 27 edges. Translate
   the prefix to the origin, move a least-used axis to zero, and count
   the changes on all six axes. The least count is at most four.
   Each subproblem retains the endpoint forced by all six parities. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 ≤ 1)

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 2)

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 3)

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ¬ ∃ x : Fin 28 → Fin 6 → Bool, ord 27 x ∧ (∀ a, x 0 a = false) ∧
    (let c := fun a : Fin 6 => (List.ofFn fun i : Fin 27 => (x i.castSucc, x i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧
     (∀ a, c a % 2 = if x (Fin.last 27) a = false then 0 else 1) ∧
     c 0 = 4)

private theorem smallest (c : Fin 6 → Nat) : ∃ a, ∀ b, c a ≤ c b := by
  have aux (n : Nat) : ∃ a, ∀ b, b.val ≤ n → c a ≤ c b := by
    induction n with
    | zero =>
      refine ⟨0, fun b h => ?_⟩
      have e : b = 0 := Fin.ext (by omega)
      subst b; exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      by_cases hn : n+1 < 6
      · let i : Fin 6 := ⟨n+1,hn⟩
        have hi : i.val = n+1 := rfl
        rcases Nat.le_total (c a) (c i) with h|h
        · refine ⟨a,fun b hb => ?_⟩
          by_cases e : b = i
          · exact e.symm ▸ h
          exact ha b (by omega)
        · refine ⟨i,fun b hb => ?_⟩
          by_cases e : b = i
          · subst b; exact Nat.le_refl _
          exact Nat.le_trans h (ha b (by omega))
      exact ⟨a,fun b _ => ha b (by omega)⟩
  obtain ⟨a,h⟩ := aux 5
  exact ⟨a,fun b => h b (by omega)⟩

theorem incidence (l : List ((Fin 6 → Bool) × (Fin 6 → Bool)))
    (h : ∀ t ∈ l, ∃ a, t.1 a ≠ t.2 a ∧ ∀ b, b ≠ a → t.1 b = t.2 b) :
    l.countP (fun t => t.1 0 != t.2 0) +
    l.countP (fun t => t.1 1 != t.2 1) +
    l.countP (fun t => t.1 2 != t.2 2) +
    l.countP (fun t => t.1 3 != t.2 3) +
    l.countP (fun t => t.1 4 != t.2 4) +
    l.countP (fun t => t.1 5 != t.2 5) = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, ne, eq⟩ := h t (by simp)
    specialize ih (fun u hu => h u (by simp [hu]))
    simp only [List.countP_cons, List.length_cons]
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ne, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 4 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 5 (by decide)]
      omega
    · simp [ne, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide)]
      omega

theorem flipParity {n : Nat} (p : Fin (n+1) → Fin 6 → Bool) (a : Fin 6) :
    ((List.ofFn fun i : Fin n => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)) % 2 =
      if p 0 a = p (Fin.last n) a then 0 else 1 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    have step (x y z : Bool) (m : Nat) (h : m % 2 = if y = z then 0 else 1) :
        (m + if (x != y) then 1 else 0) % 2 = if x = z then 0 else 1 := by
      cases x <;> cases y <;> cases z <;> simp at h ⊢ <;> omega
    rw [List.ofFn_succ, List.countP_cons]
    exact step (p 0 a) (p (Fin.succ 0) a) (p (Fin.last (n+1)) a) _ (ih (fun i => p i.succ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro low two three four n x hx
  by_cases small : n ≤ 26
  · exact small
  let f : Fin 28 → Fin (n+1) := fun i => ⟨i.val,by omega⟩
  let p := fun i => x (f i)
  have inj : Function.Injective p := by
    intro i j h
    have e := congrArg Fin.val (show f i = f j from hx.1 h)
    exact Fin.ext e
  have adj (i j) : (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := hx.2 (f i) (f j)
  let c (x : Fin 6) := (List.ofFn fun i : Fin 27 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 x != t.2 x)
  obtain ⟨a,ha⟩ := smallest c
  let s := fun b : Fin 6 => if b = 0 then a else if b = a then 0 else b
  have inv (b) : s (s b) = b := by
    by_cases e : b = 0
    · subst b; by_cases h : a = 0 <;> simp [s,h]
    by_cases h : b = a
    · subst b; simp [s,e]
    simp [s,e,h]
  let q := fun (i : Fin 28) (b : Fin 6) => p i (s b) != p 0 (s b)
  have eq (i j b) : q i b = q j b ↔ p i (s b) = p j (s b) := by
    dsimp [q]
    cases p i (s b) <;> cases p j (s b) <;> cases p 0 (s b) <;> decide
  have good : Function.Injective q ∧
      ∀ i j, (∃ a, q i a ≠ q j a ∧ ∀ b, b ≠ a → q i b = q j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    constructor
    · intro i j h
      apply inj
      funext b
      simpa only [inv] using (eq i j (s b)).mp (congrFun h _)
    intro i j
    rw [← adj]
    constructor
    · rintro ⟨x,h,g⟩
      refine ⟨s x,mt (eq i j x).mpr h,fun y hy => ?_⟩
      have z : s y ≠ x := fun e => hy (by rw [← e,inv])
      simpa only [inv] using (eq i j (s y)).mp (g _ z)
    · rintro ⟨x,h,g⟩
      refine ⟨s x,fun e => h ?_,fun y hy => (eq i j y).mpr (g _ ?_)⟩
      · simpa only [inv] using (eq i j (s x)).mp e
      exact fun e => hy (by rw [← e,inv])
  have start (b) : q 0 b = false := by simp [q]
  let l := List.ofFn fun i : Fin 27 => (q i.castSucc, q i.succ)
  let d := fun b : Fin 6 => l.countP (fun t => t.1 b != t.2 b)
  have transport (b) : d b = c (s b) := by
    let f := fun t : (Fin 6 → Bool) × (Fin 6 → Bool) =>
      ((fun x => t.1 (s x) != p 0 (s x)), (fun x => t.2 (s x) != p 0 (s x)))
    let r := List.ofFn fun i : Fin 27 => (p i.castSucc, p i.succ)
    have hl : l = r.map f := by rw [show r = _ from rfl, List.map_ofFn]; rfl
    change l.countP _ = r.countP _
    rw [hl,List.countP_map]
    apply congrArg (fun g => r.countP g)
    funext t
    dsimp [Function.comp,f]
    cases t.1 (s b) <;> cases t.2 (s b) <;> cases p 0 (s b) <;> decide
  have least (b) : d 0 ≤ d b := by
    rw [transport,transport,show s 0 = a by simp [s]]
    exact ha _
  have total := incidence l (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (good.2 i.castSucc i.succ).mpr (.inl rfl))
  rw [show l.length = 27 from List.length_ofFn] at total
  change d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 27 at total
  have last (b) : d b % 2 = if q (Fin.last 27) b = false then 0 else 1 := by
    have e := flipParity (n:=27) q b
    rw [start] at e
    simpa only [eq_comm (a:=q (Fin.last 27) b)] using e
  exfalso
  have bound : d 0 ≤ 4 := by
    have := least 1
    have := least 2
    have := least 3
    have := least 4
    have := least 5
    omega
  rcases (show d 0 ≤ 1 ∨ d 0 = 2 ∨ d 0 = 3 ∨ d 0 = 4 by omega) with h | h | h | h
  · exact low ⟨q,good,start,least,last,h⟩
  · exact two ⟨q,good,start,least,last,h⟩
  · exact three ⟨q,good,start,least,last,h⟩
  · exact four ⟨q,good,start,least,last,h⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
