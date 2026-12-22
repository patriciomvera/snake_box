import Class
namespace Cert26

def mask (b : Bool) (x y z : Nat) := (1 <<< x) ||| (1 <<< y) ||| (if b then 1 <<< z else 0)
theorem marked (b : Bool) (x y z i : Nat) :
    (mask b x y z).testBit i = true ↔ i = x ∨ i = y ∨ (b ∧ i = z) := by
  cases b <;> simp only [mask, Bool.false_eq_true, if_false, if_true, Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Nat.zero_testBit,Bool.or_eq_true,decide_eq_true_eq] <;> grind

abbrev Action := Nat × Nat × Nat × Nat × Nat
def action (targets : List (Nat × Nat)) (a : Action) : Bool :=
  let (h,w,m,t,r) := a
  targets.contains (h,m) && (if t = 0 then m == w else
    CheckMap t h h && CheckMap r h h && InvMap t r &&
    (List.range 64).all (fun i => m.testBit (act t i) == w.testBit i))

def covers (b : Bool) (xs : List Action) (h : Nat) : Bool :=
  let s := tips h
  s.all fun x => s.all fun y => s.all fun z =>
    x == y || y == z || x == z ||
      xs.any (fun a => a.1 == h && a.2.1 == mask b x y z)

def HasMenu (b : Bool) (targets : List (Nat × Nat)) := ∀ h ∈ donors,
    ∀ x ∈ tips h, ∀ y ∈ tips h, ∀ z ∈ tips h, x ≠ y → y ≠ z → x ≠ z →
    ∃ m, (h,m) ∈ targets ∧ ∃ f, Move f h h ∧
      ∀ i, i < 64 → (m.testBit (f i) = true ↔ i=x ∨ i=y ∨ (b ∧ i=z))

theorem buildMenu (b : Bool) (targets : List (Nat × Nat)) (xs : List Action)
    (ok : xs.all (action targets)) (cv : donors.all (covers b xs)) :
    HasMenu b targets := by
  intro h hh x hx y hy z hz xy yz xz
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cv _ hh) _ hx) _ hy) _ hz
  simp only [Bool.or_eq_true,beq_iff_eq,xy,yz,xz,false_or] at q
  obtain ⟨⟨a,w,m,t,r⟩,mem,e⟩ := List.any_eq_true.mp q
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨rfl,rfl⟩
  obtain ⟨tar,valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
  refine ⟨m,List.contains_iff_mem.mp tar,?_⟩
  dsimp only at valid
  split at valid
  · have eq := beq_iff_eq.mp valid
    subst m
    let f := fun i : Nat => i%64
    have e (i : Nat) (hi : i < 64) : f i = i := Nat.mod_eq_of_lt hi
    refine ⟨f,⟨fun _ => Nat.mod_lt _ (by decide),?_,?_,?_⟩,?_⟩
    · intro i j hi hj; rw [e i hi,e j hj]; exact id
    · intro i j hi hj; rw [e i hi,e j hj]
    · intro i hi; rw [e i hi]
    · intro i hi; rw [e i hi,marked]
  · simp only [Bool.and_eq_true] at valid
    refine ⟨_,moveOf valid.1.1.1 valid.1.1.2 valid.1.2,?_⟩
    intro i hi
    rw [beq_iff_eq.mp (List.all_eq_true.mp valid.2 i (List.mem_range.mpr hi)),marked]
#print axioms buildMenu
end Cert26
