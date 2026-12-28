import Lean
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)
def cube := List.range 64
def shade (b : Bool) (x : Nat) := odd6 x == b
def side (b : Bool) := cube.filter (shade b)
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)
def slot (x s : Nat) := 1+x+64*s
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
set_option maxRecDepth 12000 in
theorem supportMultFin : ∀ x : Fin 64, x.val ∈ side true →
    mult [0,40,48] x.val = mult [0,40,48,25] x.val := by decide +kernel
theorem supportLitEq (x a : Nat) (hx : x∈side true) :
    lit [0,40,48] x a = lit [0,40,48,25] x a := by
  have hr : x ∈ cube := (List.mem_filter.mp hx).1
  have hb : x < 64 := List.mem_range.mp hr
  have eq := supportMultFin ⟨x,hb⟩ hx
  unfold lit
  rw [eq]
#print axioms supportMultFin
#print axioms supportLitEq

inductive Rule where
  | loss1 (x a : Nat)
  | loss2 (x a y b : Nat)
  | loss3 (x a y b z c : Nat)
  | other (n : Nat)
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
def Rule.good (support : List Nat) (k : Nat) : Rule → Prop
  | .loss1 x a => x ∈ side true ∧ a<2 ∧ k < cost support x
  | .loss2 x a y b => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost support x + cost support y
  | .loss3 x a y b z c => x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧ x≠y ∧ x≠z ∧ y≠z ∧ k < cost support x + cost support y + cost support z
  | .other _ => True
def Rule.val (support : List Nat) : Rule → Nat
  | .loss1 x a => lit support x a
  | .loss2 x a y b => lit support x a ||| lit support y b
  | .loss3 x a y b z c => lit support x a ||| (lit support y b ||| lit support z c)
  | .other n => n
theorem valEq (r : Rule) (h : r.good [0,40,48] 2) :
    r.val [0,40,48] = r.val [0,40,48,25] := by
  cases r <;> try rfl
  case loss1 x a =>
    simp only [Rule.val]
    exact supportLitEq x a h.1
  case loss2 x a y b =>
    simp only [Rule.val]
    rw [supportLitEq x a h.1, supportLitEq y b h.2.2.1]
  case loss3 x a y b z c =>
    simp only [Rule.val]
    rw [supportLitEq x a h.1, supportLitEq y b h.2.2.1, supportLitEq z c h.2.2.2.2.1]
#print axioms valEq
