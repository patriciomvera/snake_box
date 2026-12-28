
import Lean
namespace Probe
theorem inputBank : ∃ b : Nat→Nat, b=(fun i => if i=0 then 4 else 8) ∧ b 0=4 ∧ b 1=8 := by refine ⟨_,rfl,?_⟩; decide
theorem c6RefBank : ∃ b : Nat→Nat, b=(fun i=>if i=0 then 0 else if i=1 then 2 else 1) := ⟨_,rfl⟩
theorem c6FreshBank : ∃ b : Nat→Nat, b=(fun _=>4) := ⟨_,rfl⟩
theorem c6MidBank : ∃ b : Nat→Nat, b=(fun i=>let r:=Classical.choose c6RefBank i; if r%2=0 then (if r/2<2 then Classical.choose inputBank (r/2) else 16) else Classical.choose c6FreshBank (r/2)) ∧ b 0=4 ∧ b 1=8 := by
  refine ⟨_,rfl,?_⟩
  rw [Classical.choose_spec c6RefBank,Classical.choose_spec c6FreshBank,(Classical.choose_spec inputBank).1]
  decide +kernel
theorem c6RefPg0 : ∀ i : Fin 3, if Classical.choose c6RefBank (0+i.val)%2=0 then Classical.choose c6RefBank (0+i.val)/2<3 else Classical.choose c6RefBank (0+i.val)/2<1 := by
  rw [Classical.choose_spec c6RefBank]
  decide +kernel
theorem c6RefBound (i : Nat) (hi : i<3) : if Classical.choose c6RefBank i%2=0 then Classical.choose c6RefBank i/2<3 else Classical.choose c6RefBank i/2<1 := by
  have h := c6RefPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
theorem c6MidValid (f : Nat→Bool)
  (old : ∀ i<3, ∃ k, (if i<2 then Classical.choose inputBank i else 16 : Nat).testBit k ∧ f (k/2) = (k%2==0))
  (new : ∀ i<1, ∃ k, (Classical.choose c6FreshBank i : Nat).testBit k ∧ f (k/2)=(k%2==0)) :
  ∀ i<3, ∃ k, (Classical.choose c6MidBank i : Nat).testBit k ∧ f (k/2)=(k%2==0) := by
  intro i hi
  have rr := c6RefBound i hi
  rw [(Classical.choose_spec c6MidBank).1]
  dsimp only
  by_cases e : Classical.choose c6RefBank i%2=0
  · rw [if_pos e] at rr ⊢
    exact old _ rr
  · rw [if_neg e] at rr ⊢
    exact new _ rr
theorem c6Resolve (f : Nat → Bool) (a b i : Nat)
    (u : ∃ k, (a : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) (v : ∃ k, (b : Nat).testBit k ∧ f (k/2) = (k%2 == 0)) :
    ∃ k, ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1)) : Nat).testBit k ∧ f (k/2) = (k%2 == 0) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow,h,hx],ex⟩

theorem c6Middle (f : Nat→Bool) (h : ∀ i<3, ∃ k, (Classical.choose c6MidBank i : Nat).testBit k ∧ f (k/2)=(k%2==0)) :
  ∀ i<4, ∃ k, (if i<3 then Classical.choose c6MidBank i else 0 : Nat).testBit k ∧ f (k/2)=(k%2==0) := by
  intro i hi
  split
  · exact h i (by assumption)
  · have a := h 0 (by decide)
    have b := h 1 (by decide)
    rw [(Classical.choose_spec c6MidBank).2.1] at a
    rw [(Classical.choose_spec c6MidBank).2.2] at b
    have z := c6Resolve f 4 8 1 a b
    have eq : ((4 : Nat) ^^^ 2^(2*1)) ||| ((8 : Nat) ^^^ 2^(2*1+1)) = 0 := by decide +kernel
    rwa [eq] at z
def H1 : Prop := ∀ f : Nat→Bool, (∀ i<3, ∃ k, (if i<2 then Classical.choose inputBank i else 16 : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<1, ∃ k, (Classical.choose c6FreshBank i : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat→Bool, (∀ i<4, ∃ k, (if i<3 then Classical.choose c6MidBank i else 0 : Nat).testBit k ∧ f (k/2)=(k%2==0)) → False
theorem main : H1 → H2 → ∀ f : Nat→Bool, (∀ i<3, ∃ k, (if i<2 then Classical.choose inputBank i else 16 : Nat).testBit k ∧ f (k/2)=(k%2==0)) → False := by
  intro h1 h2 f h
  exact h2 f (c6Middle f (c6MidValid f h (h1 f h)))
#print axioms c6MidValid
#print axioms c6Middle
#print axioms main

noncomputable def rootMask (i : Nat) : Nat := if i<3 then Classical.choose c6MidBank i else 0
def rawSeed (i : Nat) : Nat := if i=0 then 4 else if i=1 then 8 else if i=2 then 4 else 0
theorem nestedSeed : ∀ i : Fin 4, rawSeed i.val=rootMask i.val := by
  unfold rootMask
  rw [(Classical.choose_spec c6MidBank).1,Classical.choose_spec c6RefBank,Classical.choose_spec c6FreshBank,(Classical.choose_spec inputBank).1]
  decide +kernel
theorem outputBank : ∃ b : Nat→Nat, b=(fun i=>if i=0 then 4 else 0) ∧ b 0=4 := by refine ⟨_,rfl,?_⟩;decide
theorem c6OutRefBank : ∃ b : Nat→Nat, b=fun i=>if i=0 then 0 else 6 := ⟨_,rfl⟩
noncomputable def outRef (i : Nat) : Nat := Classical.choose c6OutRefBank i
noncomputable def wantedMask (i : Nat) : Nat := Classical.choose outputBank i
theorem nestedOld : ∀ i : Fin 2, outRef i.val%2=0 → outRef i.val/2<4 ∧ wantedMask i.val=rootMask (outRef i.val/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec c6OutRefBank,(Classical.choose_spec c6MidBank).1,Classical.choose_spec c6RefBank,Classical.choose_spec c6FreshBank,(Classical.choose_spec inputBank).1,(Classical.choose_spec outputBank).1]
  decide +kernel
theorem exactOld : ∀ f : Nat→Bool, (∀ i<4, ∃ k,(rootMask i).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<2, outRef i%2=0 → ∃ k,(wantedMask i).testBit k ∧ f (k/2)=(k%2==0) := by
  intro f h i hi e
  have hh := nestedOld ⟨i,hi⟩ e
  rw [hh.2]
  exact h _ hh.1
#print axioms nestedSeed
#print axioms nestedOld
#print axioms exactOld
end Probe
