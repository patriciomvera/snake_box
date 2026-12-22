import Combined


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

abbrev Word := Fin 6 → Bool
abbrev X := Fin 28 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 28) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

def q (x : X) (i : Fin 28) : W := fun a => x i a.succ
def wt (x : X) (i : Fin 28) : ℤ := if x i 0 then -1 else 1

def last (u : Nat) (i : Fin 28) : ℤ :=
  (if i = 0 then 1 else 0) + (if i.val = u then 1 else 0) +
  (if i.val = u+1 then 1 else 0) + (if i = 27 then 1 else 0)

def push (x : X) (f : Fin 28 → ℤ) (v : W) : ℤ :=
  ∑ i, if q x i = v then f i else 0

def mass (x : X) := push x (fun _ => 1)
def spin (x : X) := push x (wt x)
def occ (x : X) (v : W) : ℤ := if ∃ i, q x i = v then 1 else 0
def hole (x : X) (v : W) : ℤ := 1 - occ x v
def doubl (x : X) (v : W) : ℤ := mass x v - occ x v

def flips (u : Nat) (x : X) (a : Fin 6) : ℤ :=
  ∑ i : Fin 27, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then 1 else 0
def count (u : Nat) (x : X) : ℤ := flips u x 0

end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem adjPush (x : X) (f : Fin 28 → ℤ) (u : W) :
    A (push x f) u = ∑ i, if edge u (q x i) then f i else 0 := by
  unfold A push
  calc
    _ = ∑ v, ∑ i, if q x i = v then (if edge u v then f i else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro v _
      by_cases h : edge u v <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem adj (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) :
    seq u i j ↔
      (x i 0 = x j 0 ∧ edge (q x i) (q x j)) ∨
      (x i 0 ≠ x j 0 ∧ q x i = q x j) := by
  rw [← hx.2]
  constructor
  · rintro ⟨a,ne,r⟩
    cases a using Fin.cases with
    | zero => exact .inr ⟨ne,funext fun b => r _ (Fin.succ_ne_zero b)⟩
    | succ a =>
      exact .inl ⟨r 0 (Ne.symm (Fin.succ_ne_zero a)), a, ne,
        fun b hb => r b.succ (fun e => hb (Fin.succ_inj.mp e))⟩
  · rintro (⟨h,a,ne,r⟩|⟨ne,e⟩)
    · refine ⟨a.succ,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun _ => h
      | succ b => exact fun hb => r b (fun e => hb (congrArg Fin.succ e))
    · refine ⟨0,ne,?_⟩
      intro b
      cases b using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ b => exact fun _ => congrFun e b

theorem degree (u : Nat) (hu : 14 ≤ u ∧ u ≤ 25) (i : Fin 28) :
    (∑ j, if seq u i j then (1 : ℤ) else 0) = 2 - last u i := by
  have prev : (∑ j : Fin 28, if j.val+1=i.val ∧ j.val ≠ u then (1:ℤ) else 0) =
      if i = 0 ∨ i.val = u+1 then 0 else 1 := by
    by_cases z : i = 0 ∨ i.val = u+1
    · have no (j : Fin 28) : ¬(j.val+1=i.val ∧ j.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val-1,by omega⟩
      have e (j : Fin 28) : j.val+1=i.val ∧ j.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have next : (∑ j : Fin 28, if i.val+1=j.val ∧ i.val ≠ u then (1:ℤ) else 0) =
      if i = 27 ∨ i.val = u then 0 else 1 := by
    by_cases z : i = 27 ∨ i.val = u
    · have no (j : Fin 28) : ¬(i.val+1=j.val ∧ i.val ≠ u) := by omega
      rw [if_pos z]; simp [no]
    · let p : Fin 28 := ⟨i.val+1,by omega⟩
      have e (j : Fin 28) : i.val+1=j.val ∧ i.val ≠ u ↔ j=p := by
        rw [Fin.ext_iff]; dsimp [p]; omega
      rw [if_neg z]; simp only [e,Fintype.sum_ite_eq']
  have split (j : Fin 28) : (if seq u i j then (1:ℤ) else 0) =
      (if i.val+1=j.val ∧ i.val ≠ u then 1 else 0) +
      (if j.val+1=i.val ∧ j.val ≠ u then 1 else 0) := by
    unfold seq
    split <;> split <;> split <;> omega
  simp only [split,Finset.sum_add_distrib,prev,next]
  unfold last
  split <;> split <;> split <;> split <;> try omega

theorem atMostTwo (u : Nat) (x : X) (hx : ordered u x) (i j : Fin 28) (e : q x i = q x j) :
    i = j ∨ seq u i j := by
  by_cases z : x i 0 = x j 0
  · exact .inl (hx.1 (funext fun k => Fin.cases z (fun t => congrFun e t) k))
  · exact .inr ((adj u x hx i j).mpr (.inr ⟨z,e⟩))


theorem crossing (u : Nat) (x : X) (hx : ordered u x) (i : Fin 27) :
    q x i.castSucc = q x i.succ ↔ i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  have a : i.castSucc.val = i.val := rfl
  have b : i.succ.val = i.val+1 := rfl
  constructor
  · intro same
    have s := atMostTwo u x hx _ _ same
    unfold seq at s
    refine ⟨by omega,fun h => ?_⟩
    have eq := hx.1 (show x i.castSucc = x i.succ from
      funext fun k => Fin.cases h (fun t => congrFun same t) k)
    omega
  · rintro ⟨h,e⟩
    exact ((adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,h⟩) |>.resolve_left fun g => e g.1).2

theorem columnTypes (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    (occ x v = 0 ∧ mass x v = 0 ∧ spin x v = 0 ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 1 ∧ (spin x v = -1 ∨ spin x v = 1) ∧ doubl x v = 0) ∨
    (occ x v = 1 ∧ mass x v = 2 ∧ spin x v = 0 ∧ doubl x v = 1) := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · right; right
    obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 28 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 28) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have ne := ((crossing u x hx i).mp (hi.trans hj.symm)).2
    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin; rw [pushTwo]; unfold wt
    cases h : x i.castSucc 0 <;> cases e : x i.succ 0 <;>
      simp only [e,h] at ne <;> first | contradiction | decide
  have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
  by_cases yes : ∃ i, q x i = v
  · right; left
    obtain ⟨i,hi⟩ := yes
    have unique (j) : q x j = v ↔ j=i := by
      refine ⟨?_, fun h => h.symm ▸ hi⟩
      intro h
      rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
      · exact eq
      · let k : Fin 27 := ⟨j.val,by omega⟩
        have a : k.castSucc = j := Fin.ext rfl
        have b : k.succ = i := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
      · let k : Fin 27 := ⟨i.val,by omega⟩
        have a : k.castSucc = i := Fin.ext rfl
        have b : k.succ = j := Fin.ext e.1
        exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))
    have singleton (f) : push x f v = f i := by simp only [push,unique,Fintype.sum_ite_eq']
    have me : mass x v = 1 := singleton _
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    refine ⟨oe,me,?_,by unfold doubl; rw [me,oe]; decide⟩
    unfold spin
    rw [singleton]
    unfold wt; split <;> simp
  · left
    have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
    have me : mass x v = 0 := by simp [mass,push,never]
    have oe : occ x v = 0 := if_neg yes
    exact ⟨oe,me,by simp [spin,push,never],by unfold doubl; rw [me,oe]; decide⟩

#print axioms columnTypes
#print axioms degree
end Q6TwoAxis.Pair26
end


namespace Q6TwoAxis.Pair26

def segment (k : Nat) (v : Fin (k+1) → Word) :=
  Function.Injective v ∧ ∀ i j, edge6 (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem glue (u v : Nat) (huv : u + v = 26) (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) : ∃ x : X, ordered u x := by
  let x := fun i : Fin 28 =>
    if h : i.val ≤ u then a ⟨i.val,by omega⟩ else b ⟨i.val - (u+1),by omega⟩
  have both (i j : Fin 28) : (x i = x j → i = j) ∧ (edge6 (x i) (x j) ↔ seq u i j) := by
    dsimp only [x,seq]
    by_cases hi : i.val ≤ u <;> by_cases hj : j.val ≤ u
    · rw [dif_pos hi,dif_pos hj,ha.2]
      refine ⟨fun e => Fin.ext (congrArg (@Fin.val (u+1)) (ha.1 e)),?_⟩
      dsimp; omega
    · rw [dif_pos hi,dif_neg hj]
      have h := sep ⟨i.val,by omega⟩ ⟨j.val-(u+1),by omega⟩
      exact ⟨fun e => False.elim (h.1 e),⟨fun e => False.elim (h.2 e),by omega⟩⟩
    · rw [dif_neg hi,dif_pos hj]
      have h := sep ⟨j.val,by omega⟩ ⟨i.val-(u+1),by omega⟩
      refine ⟨fun e => False.elim (h.1 e.symm),⟨?_,by omega⟩⟩
      rintro ⟨k,n,e⟩
      exact False.elim (h.2 ⟨k,n.symm,fun d l => (e d l).symm⟩)
    · rw [dif_neg hi,dif_neg hj,hb.2]
      constructor
      · intro e
        have h := congrArg Fin.val (hb.1 e)
        dsimp only at h; omega
      · dsimp; omega
  exact ⟨x,fun {i j} => (both i j).1,fun i j => (both i j).2⟩

#print axioms glue
end Q6TwoAxis.Pair26


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem allFlips (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
    (∑ i, flips u x i) = 26 := by
  have uniq (i : Fin 27) :
      (∑ a, if i.val ≠ u ∧ x i.castSucc a ≠ x i.succ a then (1:ℤ) else 0) =
      1 - (if (⟨u,by omega⟩ : Fin 27) = i then 1 else 0) := by
    by_cases h : i.val = u
    · simp [h,show (⟨u,by omega⟩ : Fin 27) = i from Fin.ext h.symm]
    obtain ⟨a,n,same⟩ := (hx.2 i.castSucc i.succ).mpr (.inl ⟨rfl,h⟩)
    have e (j : Fin 6) : (i.val ≠ u ∧ x i.castSucc j ≠ x i.succ j) ↔ a = j :=
      ⟨fun t => Classical.byContradiction (fun ne => t.2 (same j (Ne.symm ne))),
       fun d => ⟨h,d ▸ n⟩⟩
    have d : (⟨u,by omega⟩ : Fin 27) ≠ i := fun a => h (congrArg Fin.val a.symm)
    simp only [e,Fintype.sum_ite_eq,if_neg d,Int.sub_zero]
  unfold flips
  rw [Finset.sum_comm]
  simp only [uniq,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem positive (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    1 ≤ count u x := by
  by_contra h
  let f (j : Fin 27) : ℤ := if j.val ≠ u ∧ x j.castSucc 0 ≠ x j.succ 0 then 1 else 0
  have top : ∑ j, f j ≤ ∑ _ : Fin 27, (0:ℤ) := by
    rw [Finset.sum_const_zero]
    change count u x ≤ 0
    omega
  have zero := sharpZ (fun _ : Fin 27 => 0) f (by intro i; unfold f; split <;> omega) top
  have fixed (n : Nat) (hn : n ≤ 14) : x ⟨n,by omega⟩ 0 = x 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 27 := ⟨n,by omega⟩
      have e : x i.castSucc 0 = x i.succ 0 := by
        by_contra d
        have z := zero i
        unfold f at z
        rw [if_pos ⟨show i.val ≠ u from by dsimp [i]; omega,d⟩] at z
        omega
      exact e.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 28 := ⟨i.val, by omega⟩
  let z := fun i => q x (pos i)
  have same (i j) : x (pos i) 0 = x (pos j) 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  apply cap z
  · intro i j e
    have t := hx.1 (show x (pos i) = x (pos j) from
      funext fun k => Fin.cases (same i j) (fun a => congrFun e a) k)
    exact Fin.ext (show (pos i).val = (pos j).val from congrArg Fin.val t)
  · intro i j
    have e := adj u x hx (pos i) (pos j)
    have f : seq u (pos i) (pos j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      dsimp only [seq,pos]; omega
    rw [← f,e]
    simp [same i j,z]

theorem minimum (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ y, ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧ (∀ a, count u y ≤ flips u y a) := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ (flips u x) Finset.univ_nonempty
  have b := monotoneZ (fun _ => flips u x a) (flips u x) (fun i => h i (Finset.mem_univ i))
  rw [allFlips u x hu hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  let p := Equiv.swap (0:Fin 6) a
  let y : X := fun i j => x i (p j)
  have hy : ordered u y := by
    constructor
    · intro i j eq
      apply hx.1
      funext k
      obtain ⟨l,rfl⟩ := p.surjective k
      exact congrFun eq l
    · intro i j
      rw [← hx.2]
      constructor
      · rintro ⟨k,d,g⟩
        refine ⟨p k,d,fun b ne => ?_⟩
        obtain ⟨l,rfl⟩ := p.surjective b
        exact g l (fun e => ne (congrArg p e))
      · rintro ⟨k,d,g⟩
        obtain ⟨l,rfl⟩ := p.surjective k
        exact ⟨l,d,fun b ne => g _ (fun h => ne (p.injective h))⟩
  refine ⟨y,hy,positive u y hu hy cap,?_⟩
  have eq : count u y = flips u x a := by simp only [count,flips,y,p,Equiv.swap_apply_left]
  exact ⟨by omega,fun i => eq.symm ▸ h (p i) (Finset.mem_univ _)⟩

#print axioms minimum
end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem endSignThrough5 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (h : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4 ∨ count u x = 5) :
    wt x 0 * wt x ⟨u,by omega⟩ * wt x ⟨u+1,by omega⟩ * wt x 27 =
        if count u x = 2 ∨ count u x = 4 then 1 else -1 := by
  let t : Fin 27 := ⟨u,by omega⟩
  let r (i : Fin 27) := if i.val ≠ u ∧ x i.castSucc 0 = true ∧ x i.succ 0 = false
    then (1:ℤ) else 0
  have step (i : Fin 27) :
      wt x i.castSucc - wt x i.succ =
        2 * (if i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 then 1 else 0) -
        4 * r i + (if i = t then wt x i.castSucc - wt x i.succ else 0) := by
    by_cases e : i = t
    · subst i
      have l : t.val = u := rfl
      simp [r,l]
    have n : i.val ≠ u := fun q => e (Fin.ext q)
    cases a : x i.castSucc 0 <;> cases b : x i.succ 0 <;>
      simp [r,wt,e,n,a,b]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => step i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← sumL,← sumL,Fintype.sum_ite_eq'] at s
  change _ = 2 * count u x - 4 * ∑ i, r i + _ at s
  have e := (finE (wt x)).symm.trans (finS (wt x))
  rw [show Fin.last 27 = 27 from rfl] at e
  have a : wt x 0 - wt x t.castSucc + wt x t.succ - wt x 27 =
      2 * count u x - 4 * ∑ i, r i := by omega
  have b (i : Fin 28) : wt x i = 1 ∨ wt x i = -1 := by unfold wt; split <;> simp
  change wt x 0 * wt x t.castSucc * wt x t.succ * wt x 27 = _
  rcases b 0 with w|w <;> rcases b t.castSucc with l|l <;>
    rcases b t.succ with j|j <;> rcases b 27 with d|d <;>
      rw [w,l,j,d] <;> split <;> omega

theorem endSign (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (h : count u x = 1 ∨ count u x = 2 ∨ count u x = 3 ∨ count u x = 4) :
    wt x 0 * wt x ⟨u,by omega⟩ * wt x ⟨u+1,by omega⟩ * wt x 27 =
        if count u x = 2 ∨ count u x = 4 then 1 else -1 := by
  exact endSignThrough5 u x hu (by omega)

#print axioms endSign
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26


theorem dblSteps (u : Nat) (x : X) (hx : ordered u x) (v : W) :
    doubl x v = ∑ i : Fin 27, if q x i.castSucc = v ∧ q x i.succ = v then 1 else 0 := by
  by_cases two : ∃ i : Fin 27, q x i.castSucc = v ∧ q x i.succ = v
  · obtain ⟨i,hi,hj⟩ := two
    have sites (j : Fin 28) : q x j = v ↔ j = i.castSucc ∨ j = i.succ := by
      constructor
      · intro h
        have l := atMostTwo u x hx j i.castSucc (h.trans hi.symm)
        have r := atMostTwo u x hx j i.succ (h.trans hj.symm)
        unfold seq at l r
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        omega
      · rintro (rfl|rfl) <;> assumption
    have pushTwo (f : Fin 28 → ℤ) : push x f v = f i.castSucc + f i.succ := by
      unfold push
      have eq (j : Fin 28) : (if q x j = v then f j else 0) =
        (if j = i.castSucc then f j else 0) + (if j = i.succ then f j else 0) := by
        have c : i.castSucc.val + 1 = i.succ.val := rfl
        have e := sites j
        by_cases l : j = i.castSucc
        · have r : j ≠ i.succ := by omega
          rw [if_pos (e.mpr (.inl l)), if_pos l, if_neg r, add_zero]
        by_cases r : j = i.succ
        · rw [if_pos (e.mpr (.inr r)),if_neg l,if_pos r,zero_add]
        rw [if_neg (fun h => (e.mp h).elim l r),if_neg l,if_neg r,zero_add]
      simp only [eq,Finset.sum_add_distrib,Fintype.sum_ite_eq']

    have row (j : Fin 27) : q x j.castSucc = v ∧ q x j.succ = v ↔ j=i := by
      have a : i.castSucc.val = i.val := rfl
      have b : j.castSucc.val = j.val := rfl
      have c : i.succ.val = i.val + 1 := rfl
      have d : j.succ.val = j.val + 1 := rfl
      rw [sites,sites]; omega

    have me : mass x v = 2 := by unfold mass; rw [pushTwo]; rfl
    have oe : occ x v = 1 := if_pos ⟨_,hi⟩
    simp only [doubl,me,oe,row,Fintype.sum_ite_eq']
    decide
  have no (i : Fin 27) : ¬(q x i.castSucc = v ∧ q x i.succ = v) :=
    fun h => two ⟨i,h⟩
  have z : doubl x v = 0 := by
    have notBoth (i : Fin 27) : ¬ (q x i.castSucc = v ∧ q x i.succ = v) := fun t => two ⟨_,t⟩
    by_cases yes : ∃ i, q x i = v
    · obtain ⟨i,hi⟩ := yes
      have unique (j) : q x j = v ↔ j=i := by
        refine ⟨?_, fun h => h.symm ▸ hi⟩
        intro h
        rcases atMostTwo u x hx j i (h.trans hi.symm) with eq | e | e
        · exact eq
        · let k : Fin 27 := ⟨j.val,by omega⟩
          have a : k.castSucc = j := Fin.ext rfl
          have b : k.succ = i := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨h,hi⟩))
        · let k : Fin 27 := ⟨i.val,by omega⟩
          have a : k.castSucc = i := Fin.ext rfl
          have b : k.succ = j := Fin.ext e.1
          exact False.elim (notBoth k (by rw [a,b]; exact ⟨hi,h⟩))

      have me : mass x v = 1 := by simp only [mass,push,unique,Fintype.sum_ite_eq']
      have oe : occ x v = 1 := if_pos ⟨_,hi⟩
      unfold doubl; rw [me,oe]; decide
    · have never (i) : q x i ≠ v := fun e => yes ⟨i,e⟩
      simp [doubl,mass,push,never,occ]
  simp [no,z]

def crossed (x : X) (i : Fin 27) : Prop := q x i.castSucc = q x i.succ

theorem sumDoubl (u : Nat) (x : X) (hx : ordered u x) (f : W → ℤ) :
    ∑ v, doubl x v * f v =
      ∑ i : Fin 27, if crossed x i then f (q x i.castSucc) else 0 := by
  have dist (v : W) : doubl x v * f v =
      ∑ i : Fin 27, if q x i.castSucc = v then
        (if crossed x i then f (q x i.castSucc) else 0) else 0 := by
    rw [dblSteps u x hx v]
    rw [Int.mul_comm, sumL]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold crossed
    by_cases h : q x i.castSucc = v
    · rw [h]; by_cases e : q x i.succ = v
      · simp [e]
      · simp [e,Ne.symm e]
    · simp [h]
  simp only [dist]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Fintype.sum_ite_eq (q x i.castSucc) (fun _ => _))

theorem sumPush (x : X) (g : Fin 28 → ℤ) (f : W → ℤ) :
    ∑ v, push x g v * f v = ∑ i, g i * f (q x i) := by
  simp only [push,Int.mul_comm (∑ _ : Fin 28, _),sumL,mul_ite,Int.mul_zero]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,Int.mul_comm]

theorem massEq (x : X) (v : W) : mass x v = occ x v + doubl x v := by
  unfold doubl; omega

theorem total (u : Nat) (x : X) (hx : ordered u x) :
    (∑ v, doubl x v) = count u x ∧ (∑ v, hole x v) = 4 + count u x := by
  have d := sumDoubl u x hx (fun _ => 1)
  simp only [Int.mul_one,crossed,crossing u x hx] at d
  have a := sumPush x (fun _ => 1) (fun _ => 1)
  change (∑ v, mass x v * 1) = _ at a
  simp only [Int.mul_one,massEq, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  refine ⟨d,?_⟩
  unfold hole
  change (∑ v, doubl x v) = count u x at d
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← d]
  have card : Fintype.card W = 32 := by unfold W; rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; rfl
  rw [card,nsmul_eq_mul]
  omega

theorem charge (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
    tone (q x 0) + tone (q x ⟨u,by omega⟩) + tone (q x ⟨u+1,by omega⟩) + tone (q x 27)
      = -2 * ∑ v, hole x v * tone v := by
  let j : Fin 27 := ⟨u,by omega⟩
  have alt (i : Fin 27) : tone (q x i.castSucc) + tone (q x i.succ) =
      2 * (if crossed x i then tone (q x i.castSucc) else 0) +
      if i = j then tone (q x i.castSucc) + tone (q x i.succ) else 0 := by
    by_cases h : i = j
    · subst i
      have no : ¬crossed x j := fun e => ((crossing u x hx j).mp e).1 rfl
      simp [no]
    · have ne : i.val ≠ u := fun e => h (Fin.ext e)
      rw [if_neg h]
      rcases (adj u x hx i.castSucc i.succ).mp (.inl ⟨rfl,ne⟩) with ⟨_,ed⟩|⟨_,eq⟩
      · have no : ¬crossed x i := by
          intro e
          obtain ⟨k,d,_⟩ := ed
          exact d (congrFun e k)
        rw [toneFlip ed,if_neg no]; omega
      · rw [if_pos (show crossed x i from eq),eq]; omega
  have a := sumPush x (fun _ => 1) tone
  change (∑ v, mass x v * tone v) = ∑ i, 1 * tone (q x i) at a
  simp only [Int.one_mul,massEq,Int.add_mul,Finset.sum_add_distrib,sumDoubl u x hx tone] at a
  have b := finS (fun i : Fin 28 => tone (q x i))
  have c := finE (fun i : Fin 28 => tone (q x i))
  rw [show Fin.last 27 = 27 from rfl] at c
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin 27) _ => alt i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← sumL,Fintype.sum_ite_eq'] at d
  have e : 2 * (∑ i : Fin 28, tone (q x i)) =
      2 * (∑ i : Fin 27, if crossed x i then tone (q x i.castSucc) else 0) +
      (tone (q x j.castSucc) + tone (q x j.succ)) + tone (q x 0) + tone (q x 27) := by
    rw [← d, show ∀ n : ℤ, 2*n=n+n from fun n => by omega]
    refine (congrArg₂ (· + ·) b c).trans ?_
    exact (show ∀ a b c d : ℤ, (a+b)+(d+c)=c+b+a+d by intros; omega) _ _ _ _
  change tone (q x 0) + tone (q x j.castSucc) + tone (q x j.succ) + tone (q x 27) = _
  simp only [hole,Int.sub_mul,Int.one_mul,Finset.sum_sub_distrib,tonesSum]
  omega

#print axioms total
#print axioms charge
end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem massNear (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    A (mass x) u ≤ 2 := by
  obtain ⟨a,h₁,h₂⟩ : ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
    by_contra h
    have z (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) := fun w => h ⟨a,w⟩
    rw [dblSteps n x hx u] at hu; simp [z] at hu
  let i := a.castSucc
  let j := a.succ
  have ii : q x i = u := h₁
  have jj : q x j = u := h₂
  have pair := (crossing n x hx a).mp (ii.trans jj.symm)
  have diff : x i 0 ≠ x j 0 := pair.2
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq n i j := .inl ⟨rfl,pair.1⟩
  have ji : seq n j i := .inr ⟨rfl,pair.1⟩
  have no : ¬edge u u := by rintro ⟨l,n,_⟩; exact n rfl
  have bound := monotoneZ
    (fun k : Fin 28 => (if edge u (q x k) then 1 else 0) +
      (if i = k then 1 else 0) + (if j = k then 1 else 0))
    (fun k => (if seq n i k then 1 else 0) + (if seq n j k then 1 else 0)) (by
    intro k
    by_cases s : i = k
    · subst k; simp [ii,no,distinct.symm,ji]; split <;> omega
    by_cases t : j = k
    · subst k; simp [jj,no,distinct,ij]; split <;> omega
    rw [if_neg s, if_neg t]
    by_cases link : edge u (q x k)
    · rw [if_pos link]
      by_cases p : x i 0 = x k 0
      · have e := (adj n x hx i k).mpr (.inl ⟨p,ii.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
      · have r : x j 0 = x k 0 := by
          cases h : x i 0 <;> cases b : x j 0 <;> cases c : x k 0 <;> simp_all
        have e := (adj n x hx j k).mpr (.inl ⟨r,jj.symm ▸ link⟩)
        rw [if_pos e]; split <;> omega
    · rw [if_neg link]; split <;> split <;> omega)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree n hn] at bound
  unfold mass
  rw [adjPush]
  have pos (i : Fin 28) : 0 ≤ last n i := by unfold last; split <;> split <;> split <;> split <;> omega
  have gi := pos i
  have gj := pos j
  omega

theorem need3 (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    5 ≤ A (mass x) u + A (hole x) u ∧ 3 ≤ A (hole x) u := by
  have b := massNear n x hn hx u hu
  suffices h : 5 ≤ A (mass x) u + A (hole x) u by omega
  rw [← five u]
  unfold A
  rw [← Finset.sum_add_distrib]
  apply monotoneZ
  intro v
  have ht := columnTypes n x hx v
  unfold hole
  by_cases e : edge u v
  · rw [if_pos e,if_pos e,if_pos e]
    dsimp only
    omega
  · rw [if_neg e,if_neg e,if_neg e]; decide

theorem stepOfDouble (n : Nat) (x : X) (_hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u : W) (hu : doubl x u = 1) :
    ∃ a : Fin 27, q x a.castSucc = u ∧ q x a.succ = u := by
  by_contra h
  have no (a : Fin 27) : ¬(q x a.castSucc = u ∧ q x a.succ = u) :=
    fun w => h ⟨a,w⟩
  rw [dblSteps n x hx u] at hu; simp [no] at hu

theorem independent (n : Nat) (x : X) (hn : 14 ≤ n ∧ n ≤ 25) (hx : ordered n x) (u v : W)
    (hu : doubl x u = 1) (hv : doubl x v = 1) : ¬edge u v := by
  obtain ⟨a,ha,ha'⟩ := stepOfDouble n x hn hx u hu
  obtain ⟨b,hb,hb'⟩ := stepOfDouble n x hn hx v hv
  intro e
  have ne : u ≠ v := by
    rintro rfl
    obtain ⟨i,n,_⟩ := e
    exact n rfl
  have dis (i j : Fin 28) (h : q x i = u) (g : q x j = v) : i ≠ j :=
    fun eq => ne (h.symm.trans ((congrArg (q x) eq).trans g))
  have dis0 := dis _ _ ha hb
  have dis1 := dis _ _ ha hb'
  have dis2 := dis _ _ ha' hb
  have av : a.castSucc.val = a.val := rfl
  have au : a.succ.val = a.val + 1 := rfl
  have bv : b.castSucc.val = b.val := rfl
  have bu : b.succ.val = b.val + 1 := rfl
  have sides := ((crossing n x hx b).mp (hb.trans hb'.symm)).2
  have around (i : Fin 28) (h : q x i = u) : seq n i b.castSucc ∨ seq n i b.succ := by
    by_cases he : x i 0 = x b.castSucc 0
    · exact .inl ((adj n x hx _ _).mpr (.inl ⟨he,by rwa [h,hb]⟩))
    · have hh := (Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr sides.symm).symm
      exact .inr ((adj n x hx _ _).mpr (.inl ⟨hh,by rwa [h,hb']⟩))
  have s := around _ ha
  have t := around _ ha'
  unfold seq at s t
  omega

#print axioms independent
#print axioms need3
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem colorEq (u : Nat) (x : X) (hx : ordered u x) (c : Bool) :
    2 * (∑ y, if color y = c then hole x y else 0) =
      4 + count u x + (if c then -1 else 1) * (∑ y, hole x y * tone y) := by
  have b (v : W) :
      2 * (if color v = c then hole x v else 0) =
      hole x v + (if c then -1 else 1) * (hole x v * tone v) := by
    unfold tone
    cases color v <;> cases c <;> simp <;> omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => b v)
  rw [← sumL, Finset.sum_add_distrib, ← sumL, (total u x hx).2] at eq
  exact eq

theorem toneBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x) :
    -2 ≤ (∑ v, hole x v * tone v) ∧ (∑ v, hole x v * tone v) ≤ 2 := by
  have l (y : W) : -1 ≤ tone y ∧ tone y ≤ 1 := by unfold tone; split <;> omega
  have q0 := l (q x 0)
  have q1 := l (q x ⟨u,by omega⟩)
  have q2 := l (q x ⟨u+1,by omega⟩)
  have q3 := l (q x 27)
  have h := charge u x hu hx
  omega

theorem capBound (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (hi : count u x ≤ 4) (c : Bool) :
    (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := by
  have b := toneBound u x hu hx
  have h := colorEq u x hx c
  cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at h <;>
    split <;> omega

theorem bounds (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (hi : count u x ≤ 4) :
    (∀ y, 0 ≤ doubl x y ∧ doubl x y ≤ 1) ∧
    (∀ y, 0 ≤ hole x y ∧ hole x y ≤ 1) ∧
    (∑ y, doubl x y) = count u x ∧ (∑ y, hole x y) = 4 + count u x ∧
    (∀ c : Bool, (∑ y, if color y = c then hole x y else 0) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5)) ∧
    (∀ y, doubl x y = 1 → 3 ≤ A (hole x) y) ∧
    (∀ y z, doubl x y = 1 → doubl x z = 1 → ¬edge y z) := by
  obtain ⟨d,h⟩ := total u x hx
  exact ⟨fun y => by have := columnTypes u x hx y; omega,
    fun y => by have := columnTypes u x hx y; unfold hole; omega,
    d,h,capBound u x hu hx hi,fun y e => (need3 u x hu hx y e).2,independent u x hu hx⟩

#print axioms bounds
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

private theorem windowChange (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (r : Nat) (hr : r + 14 ≤ u) :
    ∃ i : Fin 27, r ≤ i.val ∧ i.val < r+14 ∧ x i.castSucc 0 ≠ x i.succ 0 := by
  by_contra no
  have fixed (n : Nat) (hn : n ≤ 14) :
      x ⟨r+n,by omega⟩ 0 = x ⟨r,by omega⟩ 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin 27 := ⟨r+n,by omega⟩
      have eq : x i.castSucc 0 = x i.succ 0 :=
        Classical.byContradiction (fun h => no ⟨i,by dsimp [i]; omega,by dsimp [i]; omega,h⟩)
      exact eq.symm.trans (ih (by omega))
  let pos (i : Fin 15) : Fin 28 := ⟨r + i.val, by omega⟩
  let z := fun i => q x (pos i)
  have same (i j) : x (pos i) 0 = x (pos j) 0 :=
    (fixed i.val (by omega)).trans (fixed j.val (by omega)).symm
  apply cap z
  · intro i j e
    have t := hx.1 (show x (pos i) = x (pos j) from
      funext fun k => Fin.cases (same i j) (fun a => congrFun e a) k)
    exact Fin.ext (Nat.add_left_cancel (show r + i.val = r + j.val from congrArg Fin.val t))
  · intro i j
    have e := adj u x hx (pos i) (pos j)
    have f : seq u (pos i) (pos j) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
      dsimp only [seq,pos]; omega
    rw [← f,e]
    simp [same i j,z]

private theorem oneChange (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (hk : count u x = 1)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ a : Fin 27, a.val < 14 ∧ u ≤ a.val+14 ∧
      (∀ i : Fin 28, i.val ≤ a.val → x i 0 = x 0 0) ∧
      (∀ i : Fin 28, a.val < i.val → i.val ≤ u → x i 0 ≠ x 0 0) ∧
      (∀ i : Fin 28, u < i.val → x i 0 = x 27 0) := by
  obtain ⟨a,_,ha,diff⟩ := windowChange u x hu hx cap 0 (by omega)
  let f (i : Fin 27) := if i.val ≠ u ∧ x i.castSucc 0 ≠ x i.succ 0 then (1:ℤ) else 0
  have eq := sharpZ (fun i => if a = i then 1 else 0) f (by
    intro i
    by_cases e : a = i
    · subst i; unfold f; rw [if_pos rfl,if_pos ⟨by omega,diff⟩]
    · rw [if_neg e]; unfold f; split <;> omega) (by
      rw [Fintype.sum_ite_eq]; exact hk.le)
  have constant (i : Fin 27) (h : i.val ≠ u) (ne : a ≠ i) :
      x i.castSucc 0 = x i.succ 0 := by
    by_contra c
    have t := eq i
    unfold f at t
    rw [if_neg ne, if_pos ⟨h,c⟩] at t
    omega
  have interval (i j : Fin 28) (le : i.val ≤ j.val)
      (g : ∀ z : Fin 27, i.val ≤ z.val → z.val < j.val → z.val ≠ u ∧ a ≠ z) :
      x i 0 = x j 0 := by
    suffices gen : ∀ (n : Nat) (h : i.val+n ≤ j.val), x i 0 = x ⟨i.val+n,by omega⟩ 0 by
      have z := gen (j.val-i.val) (by omega)
      rwa [show (⟨i.val+(j.val-i.val),by omega⟩ : Fin 28) = j by apply Fin.ext; simp; omega] at z
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      let l : Fin 27 := ⟨i.val+n,by omega⟩
      obtain ⟨left,right⟩ := g l (by dsimp [l]; omega) (by dsimp [l]; omega)
      exact (ih (by omega)).trans (constant l left right)
  have f0 (i : Fin 28) (h : i.val ≤ a.val) : x i 0 = x 0 0 :=
    (interval 0 i (by omega) (by intros; constructor <;> omega)).symm
  have av : a.castSucc.val = a.val := rfl
  have bv : a.succ.val = a.val+1 := rfl
  refine ⟨a,ha,?_,f0,?_,?_⟩
  · obtain ⟨j,hj,lt,d⟩ := windowChange u x hu hx cap (u-14) (by omega)
    by_contra h
    exact d (constant j (by omega) (by omega))
  · intro i l r e
    have t := interval a.succ i (by omega) (by intros; constructor <;> omega)
    exact diff ((f0 a.castSucc av.le).trans (e.symm.trans t.symm))
  · intro i l
    exact interval i 27 (by omega) (by intros; constructor <;> omega)

private theorem margin (x : X) (r : Nat) (hr : r ≤ 14)
    (small : ∀ i : Fin 28, x i 0 ≠ x 27 0 → r ≤ i.val ∧ i.val < r+14) :
    0 ≤ wt x 27 * (∑ i, wt x i) := by
  let atPos (j : Fin 14) : Fin 28 := ⟨r+j.val, by omega⟩
  let mask (i : Fin 28) := ∑ j : Fin 14, if atPos j = i then (1:ℤ) else 0
  have mass14 : ∑ i, mask i = 14 := by
    unfold mask
    rw [Finset.sum_comm]
    simp
  have point (i : Fin 28) : 1 - 2 * mask i ≤ wt x 27 * wt x i := by
    by_cases h : x i 0 = x 27 0
    · have nz := monotoneZ (fun _ : Fin 14 => 0)
        (fun j => if atPos j = i then 1 else 0) (by intro j; split <;> omega)
      rw [Finset.sum_const_zero] at nz
      change 0 ≤ mask i at nz
      unfold wt; rw [h]; split <;> omega
    · obtain ⟨a,b⟩ := small i h
      let k : Fin 14 := ⟨i.val-r,by omega⟩
      have left : 1 ≤ mask i := by
        have bd := monotoneZ (fun j => if k = j then 1 else 0)
          (fun j => if atPos j = i then 1 else 0) (by
          intro j
          by_cases g : k = j
          · subst j
            have eq : atPos k = i := by apply Fin.ext; dsimp only [atPos,k]; omega
            rw [if_pos rfl,if_pos eq]
          · rw [if_neg g]; split <;> omega)
        rw [Fintype.sum_ite_eq] at bd
        exact bd
      unfold wt; split <;> split <;> omega
  have sum := monotoneZ _ _ point
  rw [Finset.sum_sub_distrib,← sumL,← sumL,mass14,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  omega

theorem mass_one (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (hk : count u x = 1)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False)
    (E : N ≃ W) :
    (wt x 0 + wt x ⟨u,by omega⟩ + wt x ⟨u+1,by omega⟩ + wt x 27) *
      (∑ z, spin x (E z)) ≥ 0 := by
  obtain ⟨a,ha,b,front,back,trailing⟩ := oneChange u x hu hx hk cap
  have m : 0 ≤ wt x 27 * (∑ i, wt x i) := by
    by_cases e : x 0 0 = x 27 0
    · apply margin x (a.val+1) (by omega)
      intro i d
      have left : a.val < i.val := by
        by_contra l
        exact d ((front i (by omega)).trans e)
      have right : i.val ≤ u := by
        by_contra r
        exact d (trailing i (by omega))
      omega
    · apply margin x 0 (by omega)
      intro i d
      have right : i.val ≤ u := by
        by_contra r
        exact d (trailing i (by omega))
      have l : i.val ≤ a.val := by
        by_contra g
        have n := back i (by omega) right
        exact e ((Bool.eq_not_iff.mpr (Ne.symm n)).trans
          (Bool.eq_not_iff.mpr (Ne.symm d)).symm)
      omega
  have z := sumPush x (wt x) (fun _ => 1)
  simp only [Int.mul_one] at z
  have opp := back ⟨u,by omega⟩ (by simp; omega) (by simp)
  have same := trailing ⟨u+1,by omega⟩ (by simp)
  have s : wt x 0 + wt x ⟨u,by omega⟩ = 0 := by
    unfold wt
    rw [Bool.eq_not_iff.mpr opp]
    cases x 0 0 <;> decide
  have t : wt x ⟨u+1,by omega⟩ = wt x 27 := by unfold wt; rw [same]
  rw [s,t,zero_add,E.sum_comp,spin,z,Int.add_mul]
  omega

#print axioms mass_one
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

def rotateAxis (x : X) (a : Fin 6) : X := fun i j => x i (Equiv.swap (0:Fin 6) a j)

private theorem rotate_ok (u : Nat) (x : X) (hx : ordered u x) (a : Fin 6) :
    ordered u (rotateAxis x a) := by
  let p := Equiv.swap (0:Fin 6) a
  constructor
  · intro i j eq
    apply hx.1
    funext k
    obtain ⟨l,rfl⟩ := p.surjective k
    exact congrFun eq l
  · intro i j
    rw [← hx.2]
    constructor
    · rintro ⟨k,d,g⟩
      refine ⟨p k,d,fun b ne => ?_⟩
      obtain ⟨l,rfl⟩ := p.surjective b
      exact g l (fun e => ne (congrArg p e))
    · rintro ⟨k,d,g⟩
      obtain ⟨l,rfl⟩ := p.surjective k
      exact ⟨l,d,fun b ne => g _ (fun h => ne (p.injective h))⟩

private theorem rotate_count (u : Nat) (x : X) (a : Fin 6) :
    count u (rotateAxis x a) = flips u x a := by
  simp only [count,flips,rotateAxis,Equiv.swap_apply_left]

private theorem rotate_tone (x : X) (a : Fin 6) (i : Fin 28) :
    tone (q (rotateAxis x a) i) =
      if x i 0 = x i a then tone (q x i) else -tone (q x i) := by
  cases a using Fin.cases with
  | zero =>
    have e : rotateAxis x 0 = x := by funext k l; simp [rotateAxis]
    rw [e,if_pos rfl]
  | succ b =>
    have same (j : Fin 5) (e : j ≠ b) : q x i j = q (rotateAxis x b.succ) i j := by
      have ne : j.succ ≠ b.succ := fun h => e (Fin.succ_inj.mp h)
      simp only [q,rotateAxis,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) ne]
    have diff : q (rotateAxis x b.succ) i b = x i 0 := by simp [q,rotateAxis]
    split
    next h =>
      suffices g : q (rotateAxis x b.succ) i = q x i by rw [g]
      funext j
      by_cases d : j=b
      · subst j; exact diff.trans h
      exact (same j d).symm
    next h =>
      apply toneFlip
      exact ⟨b,fun e => h (diff.symm.trans e.symm),same⟩

def evenly (x : X) : Prop :=
  ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) = 4

private theorem uniform (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (bad : ¬evenly x) :
    ∀ i, 1 ≤ last u i → tone (q x i) = tone (q x 0) := by
  have d : ∃ c : Bool, (∑ z, if color z = c then hole x z else 0) ≠ 4 := by
    by_contra n
    exact bad (fun c => Classical.byContradiction (fun e => n ⟨c,e⟩))
  obtain ⟨c,n⟩ := d
  have eq := colorEq u x hx c
  have ch := charge u x hu hx
  let l : Fin 28 := ⟨u,by omega⟩
  let r : Fin 28 := ⟨u+1,by omega⟩
  have ts (i : Fin 28) : tone (q x i) = -1 ∨ tone (q x i) = 1 := by
    unfold tone; split <;> omega
  have a := ts 0
  have b := ts l
  have e := ts r
  have f := ts 27
  have all : tone (q x l) = tone (q x 0) ∧ tone (q x r) = tone (q x 0) ∧
      tone (q x 27) = tone (q x 0) := by
    have run (A B C D m t : ℤ)
        (ha : A = -1 ∨ A = 1) (hb : B = -1 ∨ B = 1)
        (hc : C = -1 ∨ C = 1) (hd : D = -1 ∨ D = 1)
        (h : A+B+C+D = -2*t) (hn : m ≠ 4)
        (he : 2*m = 4+count u x+(if c then -1 else 1)*t) :
        B=A ∧ C=A ∧ D=A := by
      cases c <;> simp only [Bool.false_eq_true,if_true,if_false,Int.neg_mul,Int.one_mul] at he <;>
        omega
    exact run _ _ _ _ _ _ a b e f ch n eq
  intro i h
  have mem : i = 0 ∨ i = l ∨ i = r ∨ i = 27 := by
    unfold last at h
    rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
    dsimp only [l,r]
    split_ifs at h <;> omega
  rcases mem with rfl|rfl|rfl|rfl
  · rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2


private theorem pairDiff (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (low : ∀ a, 4 ≤ flips u x a)
    (bad : ∀ a, flips u x a = 4 → ¬evenly (rotateAxis x a))
    (i j : Fin 28) (hi : 1 ≤ last u i) (hj : 1 ≤ last u j)
    (d : i ≠ j) (e : x i 0 = x j 0) :
    ∀ a, (if x i a ≠ x j a then (1:ℤ) else 0) = flips u x a - 4 := by
  have bad0 := bad 0 hk
  have bad' : ¬evenly x := by
    have eq : rotateAxis x 0 = x := by funext k l; simp [rotateAxis]
    rwa [eq] at bad0
  have eq := (uniform u x hu hx hk bad' i hi).trans (uniform u x hu hx hk bad' j hj).symm
  have ts : tone (q x j) ≠ -tone (q x j) := by unfold tone; split <;> omega
  have agree (a : Fin 6) (ha : flips u x a = 4) : x i a = x j a := by
    have same := uniform u _ hu (rotate_ok u x hx a) ((rotate_count u x a).trans ha) (bad a ha)
    have t := (same i hi).trans (same j hj).symm
    rw [rotate_tone,rotate_tone,e,eq] at t
    by_cases s : x j 0 = x i a
    · rw [if_pos s] at t
      by_cases p : x j 0 = x j a
      · exact s.symm.trans p
      rw [if_neg p] at t
      exact False.elim (ts t)
    · rw [if_neg s] at t
      by_cases p : x j 0 = x j a
      · rw [if_pos p] at t; exact False.elim (ts t.symm)
      exact (Bool.eq_not_iff.mpr (Ne.symm s)).trans (Bool.eq_not_iff.mpr (Ne.symm p)).symm
  obtain ⟨r,hr⟩ : ∃ r, x i r ≠ x j r := by
    by_contra no
    exact d (hx.1 (funext fun a => Classical.byContradiction (fun h => no ⟨a,h⟩)))
  obtain ⟨s,ne,hs⟩ : ∃ s, s ≠ r ∧ x i s ≠ x j s := by
    by_contra no
    have one : edge6 (x i) (x j) :=
      ⟨r,hr,fun a h => Classical.byContradiction (fun n => no ⟨a,h,n⟩)⟩
    have ed := (adj u x hx i j).mp ((hx.2 i j).mp one)
    exact ts (by rw [← eq]; exact eq.trans (toneFlip (ed.resolve_right (fun h => h.1 e)).2))
  let f := fun a => if x i a ≠ x j a then (1:ℤ) else 0
  have lower := monotoneZ
    (fun a => (if r = a then 1 else 0) + (if s = a then 1 else 0)) f (by
      intro a
      by_cases b : r = a
      · subst a; simp [ne,f,hr]
      by_cases c : s = a
      · subst a; simp [b,f,hs]
      rw [if_neg b,if_neg c]; unfold f; split <;> omega)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq] at lower
  apply sharpZ f (fun a => flips u x a - 4)
  · intro a
    have z := low a
    by_cases t : flips u x a = 4
    · simp [f,t,agree a t]
    unfold f; split <;> omega
  · rw [Finset.sum_sub_distrib,allFlips u x hu hx,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega

private theorem odd3 (a b c d : Bool)
    (h : (if a then (-1:ℤ) else 1) * (if b then -1 else 1) *
      (if c then -1 else 1) * (if d then -1 else 1) = -1) :
    (a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=c ∧ a=d) ∨ (b=c ∧ b=d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem two3 (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  by_cases e : a=b
  · exact .inl e
  by_cases f : a=c
  · exact .inr (.inl f)
  exact .inr (.inr ((Bool.eq_not_iff.mpr (Ne.symm e)).trans (Bool.eq_not_iff.mpr (Ne.symm f)).symm))

private theorem exist_balanced (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hk : count u x = 4) (low : ∀ a, 4 ≤ flips u x a) :
    ∃ a, flips u x a = 4 ∧ evenly (rotateAxis x a) := by
  by_contra none
  have bad : ∀ a, flips u x a = 4 → ¬evenly (rotateAxis x a) :=
    fun a e h => none ⟨a,e,h⟩
  have diff := pairDiff u x hu hx hk low bad
  let l : Fin 28 := ⟨u,by omega⟩
  let r : Fin 28 := ⟨u+1,by omega⟩
  have a : 1 ≤ last u 0 := by unfold last; split_ifs <;> omega
  have b : 1 ≤ last u l := by unfold last; dsimp only [l]; split_ifs <;> omega
  have c : 1 ≤ last u r := by unfold last; dsimp only [r]; split_ifs <;> omega
  have d : 1 ≤ last u 27 := by unfold last; split_ifs <;> omega
  have lv : l.val = u := rfl
  have rv : r.val = u+1 := rfl
  have upper (z : Fin 6) : flips u x z ≤ 5 := by
    rcases two3 (x 0 0) (x l 0) (x r 0) with e|e|e
    · have t := diff 0 l a b (by omega) e z; split at t <;> omega
    · have t := diff 0 r a c (by omega) e z; split at t <;> omega
    · have t := diff l r b c (by omega) e z; split at t <;> omega
  obtain ⟨z,hz⟩ : ∃ z, flips u x z = 5 := by
    by_contra no
    have eq (z) : flips u x z = 4 := by
      have h : flips u x z ≠ 5 := fun h => no ⟨z,h⟩
      have lo := low z
      have hi := upper z
      omega
    have total := allFlips u x hu hx
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    omega
  have no3 (i j k : Fin 28) (hi : 1 ≤ last u i) (hj : 1 ≤ last u j) (ht : 1 ≤ last u k)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (g : x i z = x j z ∧ x i z = x k z) : False := by
    rcases two3 (x i 0) (x j 0) (x k 0) with e|e|e
    · have h := diff i j hi hj ij e z
      rw [if_neg (not_not.mpr g.1)] at h; omega
    · have h := diff i k hi ht ik e z
      rw [if_neg (not_not.mpr g.2)] at h; omega
    · have h := diff j k hj ht jk e z
      rw [if_neg (not_not.mpr (g.1.symm.trans g.2))] at h; omega
  have hz' : count u (rotateAxis x z) = 5 := (rotate_count u x z).trans hz
  have parity := endSignThrough5 u (rotateAxis x z) hu (by omega)
  rw [if_neg (by omega)] at parity
  simp only [wt,rotateAxis,Equiv.swap_apply_left] at parity
  rcases odd3 _ _ _ _ parity with h|h|h|h
  · exact no3 0 l r a b c (by omega) (by omega) (by omega) h
  · exact no3 0 l 27 a b d (by omega) (by omega) (by omega) h
  · exact no3 0 r 27 a c d (by omega) (by omega) (by omega) h
  · exact no3 l r 27 b c d (by omega) (by omega) (by omega) h

theorem minimumBalanced (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25) (hx : ordered u x)
    (cap : ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False) :
    ∃ y, ordered u y ∧ 1 ≤ count u y ∧ count u y ≤ 4 ∧
      (∀ a, count u y ≤ flips u y a) ∧ (count u y = 4 → evenly y) := by
  obtain ⟨y,hy,lo,hi,min⟩ := minimum u x hu hx cap
  by_cases h : count u y = 4
  · obtain ⟨a,ha,eq⟩ := exist_balanced u y hu hy h (h ▸ min)
    have e := (rotate_count u y a).trans ha
    refine ⟨rotateAxis y a,rotate_ok u y hy a,by omega,e.le,?_,fun _ => eq⟩
    intro z
    rw [e,← h]
    exact min (Equiv.swap 0 a z)
  · exact ⟨y,hy,lo,hi,min,fun t => False.elim (h t)⟩

#print axioms minimumBalanced
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

theorem double_demand (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (v : W) (hv : doubl x v = 1) :
    A (hole x) v = 3 + push x (last u) v := by
  obtain ⟨a,ii,jj⟩ := stepOfDouble u x hu hx v hv
  let i := a.castSucc
  let j := a.succ
  have h : q x i = v := ii
  have g : q x j = v := jj
  have pair := (crossing u x hx a).mp (h.trans g.symm)
  have diff : x i 0 ≠ x j 0 := pair.2
  have distinct : i ≠ j := by intro e; exact diff (by rw [e])
  have ij : seq u i j := .inl ⟨rfl,pair.1⟩
  have ji : seq u j i := .inr ⟨rfl,pair.1⟩
  have no : ¬edge v v := by rintro ⟨l,n,_⟩; exact n rfl
  have other (k : Fin 28) (s : i ≠ k) (t : j ≠ k) : q x k ≠ v := by
    intro b
    have l := atMostTwo u x hx i k (h.trans b.symm)
    have r := atMostTwo u x hx j k (g.trans b.symm)
    have c : i.val+1 = j.val := rfl
    unfold seq at l r
    omega
  have ends : push x (last u) v = last u i + last u j := by
    have eq (k : Fin 28) : (if q x k = v then last u k else 0) =
        (if i = k then last u k else 0) + (if j = k then last u k else 0) := by
      by_cases s : i = k
      · subst k; simp [h,distinct.symm]
      by_cases t : j = k
      · subst k; simp [g,distinct]
      simp [other k s t,s,t]
    simp only [push,eq,Finset.sum_add_distrib,Fintype.sum_ite_eq]
  have sum (k : Fin 28) :
      (if edge v (q x k) then (1:ℤ) else 0) +
        (if i = k then 1 else 0) + (if j = k then 1 else 0) =
      (if seq u i k then 1 else 0) + (if seq u j k then 1 else 0) := by
    have irr (l : Fin 28) : ¬seq u l l := by unfold seq; omega
    by_cases s : i = k
    · subst k; simp [h,no,distinct.symm,ji,irr]
    by_cases t : j = k
    · subst k; simp [g,no,distinct,ij,irr]
    have ne := Ne.symm (other k s t)
    rw [if_neg s, if_neg t, adj u x hx, adj u x hx,h,g]
    by_cases p : x i 0 = x k 0
    · have b : x j 0 ≠ x k 0 := fun e => diff (p.trans e.symm)
      simp [ne,p,b]
    · have b := (Bool.eq_not_iff.mpr diff.symm).trans (Bool.eq_not_iff.mpr (Ne.symm p)).symm
      simp [ne,p,b]
  have tally := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => sum k)
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,degree u hu] at tally
  have bound : A (mass x) v = 2 - (last u i + last u j) := by
    unfold mass
    rw [adjPush]; omega
  have each (z : W) :
      (if edge v z then (1:ℤ) else 0) =
        (if edge v z then mass x z else 0) + (if edge v z then hole x z else 0) := by
    by_cases e : edge v z
    · have nd : doubl x z ≠ 1 := fun d => independent u x hu hx v z hv d e
      have := columnTypes u x hx z
      rw [if_pos e, if_pos e, if_pos e]
      unfold hole; omega
    · simp [e]
  have acc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => each z)
  rw [Finset.sum_add_distrib] at acc
  change A (fun _ => 1) v = A (mass x) v + A (hole x) v at acc
  rw [five,bound] at acc
  omega

theorem cap4 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (c : Bool) : (∑ z, if color z = c then hole x z else 0) ≤ 4 := by
  by_cases e : count u x = 4
  · exact (good e c).le
  have h := capBound u x hu hx hi c
  split_ifs at h <;> omega

theorem near4 (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (v : W) : A (hole x) v ≤ 4 := by
  refine le_trans ?_ (cap4 u x hu hx hi good (!(color v)))
  unfold A; apply monotoneZ
  intro z
  by_cases b : edge v z
  · rw [if_pos b,if_pos (oddStep b)]
  · have := columnTypes u x hx z
    rw [if_neg b]
    unfold hole; split <;> omega


theorem projected_distinct (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (i j : Fin 28) (ei : 1 ≤ last u i) (ej : 1 ≤ last u j) (ne : i ≠ j) :
    q x i ≠ q x j := by
  intro e
  have both (f : Fin 28 → ℤ) (nz : ∀ k, 0 ≤ f k) (fi : 1 ≤ f i) (fj : 1 ≤ f j) :
      2 ≤ push x f (q x j) := by
    have p := monotoneZ
      (fun k => (if i = k then 1 else 0)+(if j = k then 1 else 0))
      (fun k => if q x k = q x j then f k else 0) (by
        intro k
        by_cases a : i = k
        · subst k; simp [e,ne.symm,fi]
        by_cases b : j = k
        · subst k; simp [ne,fj]
        rw [if_neg a,if_neg b,Int.add_zero]; split
        · exact nz k
        · exact le_rfl)
    rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq] at p
    exact p
  have m : 2 ≤ mass x (q x j) := both _ (fun _ => by decide) le_rfl le_rfl
  have d : doubl x (q x j) = 1 := by have := columnTypes u x hx (q x j); omega
  have lower := both (last u) (fun k => by unfold last; split_ifs <;> omega) ei ej
  have eq := double_demand u x hu hx _ d
  have b := near4 u x hu hx hi good (q x j)
  omega

theorem double_endpoint (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (v : W) (hv : doubl x v = 1) :
    A (hole x) v = 4 ↔ ∃ i, 1 ≤ last u i ∧ q x i = v := by
  have eq := double_demand u x hu hx v hv
  have b := near4 u x hu hx hi good v
  have nz (i : Fin 28) : 0 ≤ last u i := by unfold last; split_ifs <;> omega
  constructor
  · intro h
    by_contra no
    have each (i) : (if q x i = v then last u i else 0) = 0 := by
      split
      next e =>
        have z : ¬1 ≤ last u i := fun l => no ⟨i,l,e⟩
        have := nz i
        omega
      rfl
    have t : push x (last u) v = 0 := by simp only [push,each,Finset.sum_const_zero]
    omega
  · rintro ⟨i,l,vv⟩
    have p := monotoneZ (fun j => if i = j then 1 else 0)
      (fun j => if q x j = v then last u j else 0) (by
        intro j
        by_cases a : i = j
        · subst j; simp [vv,l]
        rw [if_neg a]; split
        · exact nz j
        · exact le_rfl)
    rw [Fintype.sum_ite_eq] at p
    change 1 ≤ push x (last u) v at p
    omega

#print axioms double_demand
#print axioms cap4
#print axioms near4
#print axioms projected_distinct
#print axioms double_endpoint
end Q6TwoAxis.Pair26
end


noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
namespace Duo26

private def group (f : W → ℤ) (c : Bool) := ∑ y, if color y = c then f y else 0
private theorem splitGroup (f : W → ℤ) (c : Bool) : group f c + group f (!c) = ∑ y, f y := by
  unfold group
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (by intro y _; cases c <;> cases color y <;> simp)

private theorem point (f : W → ℤ) (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (c : Bool) (pos : 1 ≤ group f c) : ∃ y, f y = 1 ∧ color y = c := by
  by_contra no
  have bad := monotoneZ (fun y => if color y = c then f y else 0) (fun _ => 0) (by
    intro y
    split
    next h =>
      have := fb y
      have : f y ≠ 1 := fun q => no ⟨y,q,h⟩
      omega
    next => omega)
  rw [Finset.sum_const_zero] at bad
  unfold group at pos
  omega

private theorem other (f : W → ℤ) (fb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (c : Bool) (u : W) (two : 2 ≤ group f c) :
    ∃ y, f y = 1 ∧ color y = c ∧ u ≠ y := by
  by_contra no
  have bad := monotoneZ (fun y => if color y = c then f y else 0)
    (fun y => if u = y then 1 else 0) (by
      intro y
      have := fb y
      by_cases same : u=y
      · rw [if_pos same]; split <;> omega
      rw [if_neg same]
      split
      next h =>
        have : f y ≠ 1 := fun q => no ⟨y,q,h,same⟩
        omega
      next => omega)
  rw [Fintype.sum_ite_eq] at bad
  unfold group at two
  omega

private theorem bound (h : W → ℤ) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (u : W) :
    A h u ≤ group h (!(color u)) := by
  refine monotoneZ _ _ ?_
  intro y
  by_cases e : edge u y
  · rw [if_pos e,if_pos (oddStep e)]
  rw [if_neg e]
  have := hb y
  split <;> omega

private theorem together (h : W → ℤ) (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (u v : W)
    (diff : u ≠ v) (same : color u = color v) :
    A h u + A h v ≤ group h (!(color u)) + 2 := by
  have pay := monotoneZ
    (fun y => (if edge u y then h y else 0) + (if edge v y then h y else 0))
    (fun y => (if color y = !(color u) then h y else 0) +
      (if edge u y ∧ edge v y then h y else 0)) (by
      intro y
      by_cases eu : edge u y
      · rw [if_pos eu, if_pos (oddStep eu)]
        simp [eu]
      rw [if_neg eu, if_neg (show ¬(edge u y ∧ edge v y) from fun z => eu z.1)]
      by_cases ev : edge v y
      · rw [if_pos ev, if_pos ((oddStep ev).trans (congrArg Bool.not same.symm))]
        omega
      rw [if_neg ev]
      have := hb y
      split <;> omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at pay
  exact pay.trans (Int.add_le_add_left (common u v diff h hb) _)

end Duo26
open Duo26

theorem exception (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x ≤ 4) (good : count u x = 4 → evenly x)
    (v : W) (_hv : doubl x v = 1) (demand : A (hole x) v = 4) :
    count u x = 4 ∧
    ∀ w, doubl x w = 1 → v ≠ w → color v ≠ color w ∧ A (hole x) w = 3 := by
  obtain ⟨fb,hb,tot,ct,cap,need,_⟩ := bounds u x hu hx hi
  let c := color v
  have vpay : 4 ≤ group (hole x) (!c) := demand ▸ bound _ hb v
  have tiny : group (doubl x) c ≤ 1 := by
    by_contra h
    obtain ⟨w,hw,co,ne⟩ := other _ fb c v (by omega)
    have pay := together _ hb v w ne co.symm
    have top : group (hole x) (!c) ≤ 4 := cap4 u x hu hx hi good _
    have := need w hw
    change A (hole x) v + A (hole x) w ≤ group (hole x) (!c) + 2 at pay
    omega
  have low : 2 ≤ count u x := by
    have t : group (hole x) (!c) ≤ (if count u x ≤ 1 then 3 else if count u x ≤ 3 then 4 else 5) := cap _
    split_ifs at t <;> omega
  have fs := (splitGroup (doubl x) c).trans tot
  have hs := (splitGroup (hole x) c).trans ct
  have pair (w) (hw : doubl x w = 1) (co : color w = !c) :
      3 ≤ group (hole x) c ∧
      (3 ≤ count u x → A (hole x) w = 3 ∧ 4 ≤ group (hole x) c) := by
    have z := bound _ hb w
    rw [co,Bool.not_not] at z
    have req := need w hw
    refine ⟨req.trans z,fun h => ?_⟩
    obtain ⟨t,ht,ct',ne⟩ := other _ fb (!c) w (by omega)
    have pay := together _ hb w t ne (co.trans ct'.symm)
    rw [co,Bool.not_not] at pay
    have top : group (hole x) c ≤ 4 := cap4 u x hu hx hi good _
    have := need t ht
    omega
  have k : count u x = 4 := by
    obtain ⟨w,hw,cw⟩ := point _ fb (!c) (by omega)
    have p := pair w hw cw
    have q := p.2 (by omega)
    omega
  refine ⟨k,?_⟩
  intro w hw ne
  have d : color v ≠ color w := by
    intro e
    have pay := together _ hb v w ne e
    have top : group (hole x) (!(color v)) ≤ 4 := cap4 u x hu hx hi good _
    have := need w hw
    omega
  exact ⟨d,((pair w hw (Bool.eq_not_iff.mpr d.symm)).2 (by omega)).1⟩

theorem saturated_below_four (u : Nat) (x : X) (hu : 14 ≤ u ∧ u ≤ 25)
    (hx : ordered u x) (hi : count u x < 4) (v : W) (hv : doubl x v = 1) :
    A (hole x) v = 3 := by
  have good : count u x = 4 → evenly x := by intro h; omega
  have req := (need3 u x hu hx v hv).2
  have top := near4 u x hu hx hi.le good v
  have not4 : A (hole x) v ≠ 4 := fun e => hi.ne (exception u x hu hx hi.le good v hv e).1
  omega

#print axioms exception
#print axioms saturated_below_four
end Q6TwoAxis.Pair26
end

noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

def stuck (u : Nat) (x : X) : Prop :=
  ∀ e, 1 ≤ last u e → ∀ w : Word, (∀ j, w ≠ x j ∧ (edge6 w (x j) ↔ j=e)) → False

private theorem sym {a b : Word} (h : edge6 a b) : edge6 b a := by
  rcases h with ⟨j,diff,others⟩
  exact ⟨j,Ne.symm diff,fun t ne => (others t ne).symm⟩

-- The extension proof is shared with the C3.H1 parent.
private theorem grow (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
    (y : Fin (v+1) → Fin 6 → Bool) (hx : segment u x)
    (sep : ∀ i j, x i ≠ y j ∧ ¬ edge6 (x i) (y j))
    (e : Fin (u+1)) (endpt : e.val = 0 ∨ e.val = u) (w : Fin 6 → Bool)
    (fresh : ∀ i, w ≠ x i ∧ (edge6 w (x i) ↔ i = e))
    (other : ∀ j, w ≠ y j ∧ ¬ edge6 w (y j)) :
    let z : Fin (u+1+1) → Fin 6 → Bool :=
      Fin.cases w (fun i => x (if e.val = 0 then i else i.rev))
    segment (u+1) z ∧ (∀ i j, z i ≠ y j ∧ ¬ edge6 (z i) (y j)) := by
  let orient := fun i : Fin (u+1) => if e.val = 0 then i else i.rev
  have hit (i) : orient i = e ↔ i.val = 0 := by
    dsimp [orient]
    split <;> simp only [Fin.ext_iff, Fin.val_rev] <;> omega
  have inj : Function.Injective orient := by
    intro i j
    by_cases h : e.val = 0
    · simp [orient,h]
    simp [orient,h]
  have step (i j) : edge6 (x (orient i)) (x (orient j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val := by
    rw [hx.2]
    by_cases h : e.val = 0
    · simp [orient,h]
    simp only [orient,if_neg h,Fin.val_rev]
    omega
  let z : Fin (u+1+1) → Fin 6 → Bool := Fin.cases w (fun i => x (orient i))
  have zero : z 0 = w := rfl
  have succ (i : Fin (u+1)) : z i.succ = x (orient i) := by simp [z]
  have hz : segment (u+1) z := by
    constructor
    · intro i
      refine Fin.cases ?_ (fun s => ?_) i
      · intro j
        refine Fin.cases (fun _ => rfl) (fun t eq => ?_) j
        rw [zero,succ] at eq
        exact ((fresh _).1 eq).elim
      · intro j
        refine Fin.cases (fun eq => ?_) (fun t eq => ?_) j
        · rw [zero,succ] at eq
          exact ((fresh _).1 eq.symm).elim
        · rw [succ,succ] at eq
          exact congrArg Fin.succ (inj (hx.1 eq))
    · intro i j
      refine Fin.cases ?_ (fun s => ?_) i
      · refine Fin.cases ?_ (fun t => ?_) j
        · simp only [Fin.val_zero,zero]
          constructor
          · rintro ⟨k,bad,_⟩
            exact (bad rfl).elim
          · omega
        · rw [zero,succ,(fresh _).2,hit]
          simp only [Fin.val_zero,Fin.val_succ]
          omega
      · refine Fin.cases ?_ (fun t => ?_) j
        · rw [zero,succ,show edge6 (x (orient s)) w ↔ edge6 w (x (orient s)) from ⟨sym,sym⟩,
            (fresh _).2,hit]
          simp only [Fin.val_zero,Fin.val_succ]
          omega
        · rw [succ,succ,step]
          simp only [Fin.val_succ]
          omega
  have splitZ (i j) : z i ≠ y j ∧ ¬ edge6 (z i) (y j) := by
    refine Fin.cases ?_ (fun s => ?_) i
    · rw [zero]
      exact other j
    · rw [succ]
      exact sep _ j
  exact ⟨hz,splitZ⟩


set_option maxHeartbeats 2000000 in
theorem blocked (bound : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13)
    (u v : Nat) (total : u+v=26) (hu : 14 ≤ u ∧ u ≤ 25)
    (x : X) (hx : ordered u x) : stuck u x := by
  let a := fun i : Fin (u+1) => (⟨i.val,by omega⟩ : Fin 28)
  let b := fun i : Fin (v+1) => (⟨u+1+i.val,by omega⟩ : Fin 28)
  have ha : segment u (x ∘ a) := by
    constructor
    · intro i j e
      have h := congrArg Fin.val (hx.1 e)
      exact Fin.ext h
    · intro i j
      simp only [Function.comp_apply,hx.2,seq,a]
      omega
  have hb : segment v (x ∘ b) := by
    constructor
    · intro i j e
      have h := congrArg Fin.val (hx.1 e)
      simp only [b] at h
      omega
    · intro i j
      simp only [Function.comp_apply,hx.2,seq,b]
      omega
  have sep (i j) : x (a i) ≠ x (b j) ∧ ¬edge6 (x (a i)) (x (b j)) := by
    rw [hx.2]
    refine ⟨fun h => ?_,?_⟩
    · have t := congrArg Fin.val (hx.1 h)
      simp only [a,b] at t
      omega
    · simp only [seq,a,b]; omega
  intro e he w h
  have he' : e.val=0 ∨ e.val=u ∨ e.val=u+1 ∨ e.val=27 := by
    unfold last at he
    split_ifs at he <;> omega
  have cap := Pair27.from_cap bound
  by_cases left : e.val ≤ u
  · let p : Fin (u+1) := ⟨e.val,by omega⟩
    have l (i) : w ≠ x (a i) ∧ (edge6 w (x (a i)) ↔ i=p) := by
      refine ⟨(h _).1,?_⟩
      rw [(h _).2]
      simp only [Fin.ext_iff,a,p]
    have r (j) : w ≠ x (b j) ∧ ¬edge6 w (x (b j)) := by
      refine ⟨(h _).1,?_⟩
      rw [(h _).2]
      simp only [Fin.ext_iff,b]
      omega
    obtain ⟨hz,hsep⟩ := grow u v (x ∘ a) (x ∘ b) ha sep p (by dsimp [p]; omega) w l r
    exact Pair27.closed Pair27.noModel27 cap (u+1) v (by omega) (by omega) _ _ hz hb hsep
  · let p : Fin (v+1) := ⟨e.val-(u+1),by omega⟩
    have l (i) : w ≠ x (a i) ∧ ¬edge6 w (x (a i)) := by
      refine ⟨(h _).1,?_⟩
      rw [(h _).2]
      simp only [Fin.ext_iff,a]
      omega
    have r (j) : w ≠ x (b j) ∧ (edge6 w (x (b j)) ↔ j=p) := by
      refine ⟨(h _).1,?_⟩
      rw [(h _).2]
      simp only [Fin.ext_iff,b,p]
      omega
    obtain ⟨hz,hsep⟩ := grow v u (x ∘ b) (x ∘ a) hb
      (fun i j => ⟨(sep j i).1.symm,fun h' => (sep j i).2 (sym h')⟩)
      p (by dsimp [p]; omega) w r l
    exact Pair27.closed Pair27.noModel27 cap u (v+1) (by omega) hu.1 _ _ ha hz
      (fun i j => ⟨(hsep j i).1.symm,fun h' => (hsep j i).2 (sym h')⟩)

end Q6TwoAxis.Pair26
end
#print axioms Q6TwoAxis.Pair26.blocked

namespace Q6TwoAxis.Pair26

-- Consequences of negating the common 26-edge statement.
structure Required (u : Nat) (x : X) : Prop where
  range : 14 ≤ u ∧ u ≤ 25
  valid : ordered u x
  tight : stuck u x
  low : 1 ≤ count u x
  high : count u x ≤ 4
  small : ∀ a, count u x ≤ flips u x a
  doubles : (∑ z, doubl x z) = count u x
  vacant : (∑ z, hole x z) = 4 + count u x
  capacity : ∀ c : Bool, (∑ z, if color z = c then hole x z else 0) ≤ 4
  balance : count u x = 4 → evenly x
  apart : ∀ i j : Fin 28, 1 ≤ last u i → 1 ≤ last u j → i ≠ j → q x i ≠ q x j
  independent : ∀ v w, doubl x v = 1 → doubl x w = 1 → ¬edge v w
  incidence : ∀ v, doubl x v = 1 → A (hole x) v = 3 + push x (last u) v
  saturated : count u x < 4 → ∀ v, doubl x v = 1 → A (hole x) v = 3
  special : ∀ v, doubl x v = 1 → A (hole x) v = 4 → count u x = 4 ∧
    ∀ w, doubl x w = 1 → v ≠ w → color v ≠ color w ∧ A (hole x) w = 3

theorem required (bound : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13)
    (u v : Nat) (total : u+v=26) (r : 1 ≤ v ∧ v ≤ 12)
    (a : Fin (u+1) → Word) (b : Fin (v+1) → Word)
    (ha : segment u a) (hb : segment v b)
    (sep : ∀ i j, a i ≠ b j ∧ ¬edge6 (a i) (b j)) :
    ∃ x, Required u x := by
  have hu : 14 ≤ u ∧ u ≤ 25 := by omega
  obtain ⟨z,hz⟩ := glue u v total a b ha hb sep
  obtain ⟨x,hx,lo,hi,mn,bal⟩ := minimumBalanced u z hu hz (Pair27.from_cap bound)
  obtain ⟨_,_,tot,ct,_,_,indep⟩ := bounds u x hu hx hi
  exact ⟨x,hu,hx,blocked bound u v total hu x hx,lo,hi,mn,tot,ct,
    cap4 u x hu hx hi bal,bal,projected_distinct u x hu hx hi bal,indep,
    double_demand u x hu hx,saturated_below_four u x hu hx,exception u x hu hx hi bal⟩

def target : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (u v : Nat), u + v = 26 → 1 ≤ v ∧ v ≤ 12 →
    ¬ ∃ (x : Fin (u+1) → Fin 6 → Bool) (y : Fin (v+1) → Fin 6 → Bool),
      (∀ k, x 0 k = false) ∧ ord u x ∧ ord v y ∧
      (∀ i j, x i ≠ y j ∧ ¬ edge (x i) (y j))

theorem consequence (bound : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13)
    (bad : ¬target) : ∃ u x, Required u x := by
  by_contra no
  apply bad
  intro u v total r
  rintro ⟨a,b,_,ha,hb,sep⟩
  exact no ⟨u,required bound u v total r a b ha hb sep⟩

#print axioms consequence
end Q6TwoAxis.Pair26
