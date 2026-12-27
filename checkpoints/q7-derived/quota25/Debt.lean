import Sweep
namespace Cert26.L.Pair25
def tint (c : Bool) : Nat := if c then 7608434000728254870 else 10838310072981296745
theorem tint_ok (i : Nat) (hi : i < 64) (c : Bool) : (tint c).testBit i ↔ shade i = c := by
  have t : ∀ i : Fin 64, ∀ c, (tint c).testBit i.val ↔ shade i.val = c := by decide +kernel
  exact t ⟨i,hi⟩ c

def owing (m l h : Nat) := dropBits l (reached m (counts h))
def needy (m l h : Nat) := dropBits l (over m (counts h))
def bill (q : Nat) (c : Bool) := q &&& tint c
def once (q : Nat) := q &&& (q-1) == 0
def urgent (m l h : Nat) :=
  let a := owing m l h
  let r := (if bill a true == 0 then 0 else tint true) |||
           (if bill a false == 0 then 0 else tint false)
  needy m l h &&& r
def grow (m l h : Nat) := l ||| ((h &&& mask) &&& (counts (urgent m l h)).1)
variable {m l h b z : Nat} {v : Nat → Bool}

theorem existsBit {q : Nat} (ne : q ≠ 0) : ∃ i, q.testBit i := by
  by_contra! e
  apply ne
  exact Nat.eq_of_testBit_eq (fun i => by simp [e i])

theorem boundDrop {x y i : Nat} (e : (dropBits x y).testBit i) : i < 64 := by
  have t := (Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ e : ((x &&& mask).testBit i && (mask ^^^ y).testBit i) = true)).1
  change (x &&& (2^64-1)).testBit i = true at t
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one] at t
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp t).2

theorem owing_ok {i : Nat} {c : Bool} (hit : (bill (owing m l h) c).testBit i) :
    l.testBit i ∧ deg h i < budget m i ∧ shade i = c := by
  rw [bill,Nat.testBit_and,Bool.and_eq_true] at hit
  have hi := boundDrop hit.1
  rw [owing,drops hi,reached_ok m h i hi,tint_ok i hi,not_le] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2⟩

theorem oneDebt (p : ValidPair m v b z) (fit : Fits v l h) (c : Bool) :
    once (bill (owing m l h) c) := by
  generalize eq : bill (owing m l h) c = q
  by_cases e : q = 0
  · simp [once,e]
  obtain ⟨i,hi⟩ := existsBit e
  have be := owing_ok (eq.symm ▸ hi : (bill (owing m l h) c).testBit i)
  have qe : q = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases ij : i = j
    · subst j; simp [hi]
    have hj : ¬ q.testBit j := by
      intro hj
      have r := owing_ok (eq.symm ▸ hj : (bill (owing m l h) c).testBit j)
      exact ij (deficit p fit be.1 r.1 (be.2.2.trans r.2.2.symm) be.2.1 r.2.1)
    simp [ij,hj]
  rw [qe,once,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases eq : i = j <;> simp [eq]

theorem urgent_ok {j : Nat} (hj : (urgent m l h).testBit j) :
    l.testBit j ∧ deg h j ≤ budget m j ∧ ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
  unfold urgent at hj
  dsimp only at hj
  rw [Nat.testBit_and,Bool.and_eq_true] at hj
  have lt := boundDrop hj.1
  rw [needy,drops lt,over_ok m h j lt,not_lt,Nat.testBit_or,Bool.or_eq_true] at hj
  refine ⟨hj.1.1,hj.1.2,?_⟩
  have f (c : Bool) (e : (if bill (owing m l h) c == 0 then 0 else tint c).testBit j) :
      ∃ i, l.testBit i ∧ shade i = shade j ∧ deg h i < budget m i := by
    split at e
    · simp at e
    next n =>
      obtain ⟨i,h⟩ := existsBit (mt (beq_iff_eq.mpr) n)
      have r := owing_ok h
      exact ⟨i,r.1,r.2.2.trans ((tint_ok j lt c).mp e).symm,r.2.1⟩
  exact hj.2.elim (f true) (f false)

theorem grow_ok (p : ValidPair m v b z) (fit : Fits v l h) :
    Fits v (grow m l h) h := by
  refine ⟨?_,fit.2⟩
  intro k hit
  rw [grow,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hit
  rcases hit with a|⟨hh,near⟩
  · exact fit.1 _ a
  change (h &&& (2^64-1)).testBit k = true at hh
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true] at hh
  have kt : k < 64 := of_decide_eq_true hh.2
  have hk := hh.1
  rw [(counts_ok _ k kt).1] at near
  obtain ⟨j,t⟩ := List.exists_mem_of_length_pos near
  obtain ⟨kj,must⟩ := List.mem_filter.mp t
  obtain ⟨jl,degj,i,il,col,lowi⟩ := urgent_ok must
  have jb := p.bd j (fit.1 _ jl)
  have sym : ∀ a b : Fin 64, b.val ∈ adj a.val → a.val ∈ adj b.val := by decide +kernel
  have aj := sym ⟨_,kt⟩ ⟨_,jb⟩ kj
  by_cases eq : i = j
  · subst i
    have diff : b ≠ z := by
      intro e
      have w := p.ends
      rw [e] at w
      cases shade z <;> simp_all
    have low := p.lower j (fit.1 _ jl)
    have nd : ∀ x : Fin 64, (adj x.val).Nodup := by decide +kernel
    have ge : deg h j ≤ ((adj j).filter v).length := by split_ifs at low <;> omega
    exact sameFull (nd ⟨_,jb⟩) fit.2 ge aj hk
  exact forceNeighbor p fit il jl col eq lowi degj aj hk
#print axioms oneDebt
#print axioms grow_ok
end Cert26.L.Pair25
