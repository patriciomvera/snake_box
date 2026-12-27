import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2368193 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 11745452199) (lf 1761367) (lf 16980549861)) (node (node (lf 927837191354318982) (lf 15301738596) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622825) (lf 16980353243) (lf 3260675)) (node (lf 7969822190145161576596) (lf 112713432342723) (lf 9003074083391570215076) (lf 3318163)) (node (lf 125906229436579) (lf 5436465223) (lf 130307900350669) (lf 1089648))) (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 3959840803) (lf 48934106505241) (lf 136905574121688)) (node (lf 14161191059) (lf 1126003273486450842) (lf 1827035) (lf 3244303)) (node (lf 10537361557) (lf 118210990497987) (lf 66528037642341) (lf 3539313)) (node (lf 1433767) (lf 62127843434569) (lf 62129722499121) (lf 13422362631))) (node (node (node (lf 110512261243017) (lf 125356808634426) (lf 110512261243017) (lf 110512261243017)) (lf 93091568007182266614972436) (lf 14564368585) (lf 2056427)) (node (lf 99516339658901) (lf 16980091061) (lf 122060287901856) (lf 3309867)) (node (lf 999887088878043286) (lf 8560226109437932765320) (lf 128108474212521) (lf 3219847)) (node (lf 58827831877675) (lf 14698586323) (lf 1007699) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 128657088397396) (lf 918828892453732484) (lf 918828892453732484)) (lf 101167016493206) (lf 122610379350227) (lf 1139548161054572732)) (node (lf 14429659287) (lf 13356277955) (lf 1876069) (lf 3457353)) (node (lf 11476967587) (lf 6241787981) (lf 68727060930667) (lf 11275378728)) (node (lf 7315234853) (lf 102762974726248130400632852) (lf 1126034062429536434) (lf 14630469649)))) (node (node (node (node (lf 1204357) (lf 128653061865496) (lf 1204357) (lf 1204357)) (lf 62125695688749) (lf 103367511432038939215052822) (lf 16443547829)) (node (node (lf 401425) (lf 136355146301546) (lf 401425) (lf 401425)) (lf 16711622837) (lf 14832804045) (lf 3482023)) (node (lf 50031738724379) (lf 125908377182403) (lf 15638225063) (lf 3424613)) (node (lf 125906229502117) (lf 7449862223) (lf 139104127590605) (lf 16912523388))) (node (node (node (lf 1351813) (lf 116560312827956) (lf 1351813) (lf 1351813)) (lf 12550840499) (lf 66526426865689) (lf 136904768684216)) (node (lf 1220629) (lf 33539064504349) (lf 1827023) (lf 3408153)) (node (lf 14832378013) (lf 13893165251) (lf 66527500738601) (lf 3473779)) (node (lf 89464347790445215167578120) (lf 14027432137) (lf 111225898279995991730552880) (lf 14362001415))) (node (node (node (lf 368657) (lf 138550948364346) (lf 368657) (lf 368657)) (lf 103916265447589) (lf 119311307448473) (lf 2072701)) (node (lf 6641530511650192507012) (lf 139100905971869) (lf 6778806339) (lf 3375413)) (node (lf 10805829785) (lf 1663051) (lf 59930565173291) (lf 3441021)) (node (lf 96218878664867) (lf 14430134467) (lf 679987) (lf 11274616849))) (node (node (node (lf 253959) (lf 119861129461846) (lf 253959) (lf 253959)) (lf 31339638497305) (lf 8191345281055680184474) (lf 16846282975)) (node (lf 7895918115861830975622) (lf 13624729795) (lf 107598678076773038304280612) (lf 3375445)) (node (lf 29139809902627) (lf 100344827939109294114947140) (lf 59930565189709) (lf 12483338298)) (node (lf 12684992683) (lf 121510330785989) (lf 8121131093) (lf 15704342545)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 11879702701) (lf 972895731106496662) (lf 2039929)) (node (node (lf 1450129) (lf 138555109113976) (lf 1450129) (lf 1450129)) (lf 12416524441) (lf 16980353181) (lf 3178765)) (node (lf 981871590655615122) (lf 125908377247941) (lf 15235342503) (lf 3359083)) (node (lf 11342766243) (lf 16040730831) (lf 1957999) (lf 10200743943))) (node (node (node (lf 188423) (lf 128654940913716) (lf 188423) (lf 188423)) (lf 1466531) (lf 136903762043093) (lf 8389615675)) (node (lf 29139004497941) (lf 68723570810925) (lf 14967038159) (lf 3211553)) (node (lf 8117414157133615939732) (lf 1646665) (lf 62129453998121) (lf 3375481)) (node (lf 101716168335525) (lf 6107603027) (lf 958563) (lf 15301640199))) (node (node (node (lf 1417361) (lf 125357748158536) (lf 1417361) (lf 1417361)) (lf 6936804533563976614036) (lf 16711884953) (lf 114852675792889672658419772)) (node (lf 17044108140563) (lf 12617973920) (lf 1876195) (lf 3506485)) (node (lf 1319069) (lf 12175328513094859710530) (lf 109411845445267746617638954) (lf 57349)) (node (lf 1053944579064430763) (lf 8043744303020015894674) (lf 2007251) (lf 12482723857))) (node (node (node (lf 1433745) (lf 136353804124246) (lf 1433745) (lf 1433745)) (lf 1515701) (lf 1810525) (lf 1949918)) (node (lf 84628054252200188107210772) (lf 55530236715075) (lf 107598678076773038304034852) (lf 3490133)) (node (lf 55528894308389) (lf 15906480331) (lf 68727060930661) (lf 14362001413)) (node (lf 12684992677) (lf 134705007239381) (lf 8389566517) (lf 16643981329)))) (node (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 48934106603593) (lf 113643749955258445950812216)) (node (lf 82814444134824463330082835) (lf 34638576115755) (lf 1826911) (lf 3293453)) (node (lf 4093878293) (lf 1630279) (lf 127558517047462) (lf 3408241)) (node (lf 1384615) (lf 14966972615) (lf 16040943823) (lf 12080021511))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 29140480991253) (lf 14564384921) (lf 2072827)) (node (lf 83418980732527781374738436) (lf 16980091067) (lf 122060556402896) (lf 3408169)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 15638241449) (lf 3473785)) (node (lf 8560118005452542083208) (lf 5839151171) (lf 974947) (lf 917511))) (node (node (node (lf 1679493) (lf 138551887888456) (lf 1679493) (lf 1679493)) (lf 9002857884217955877012) (lf 51133398212635) (lf 139104664527037)) (node (lf 10268893331) (lf 4765294659) (lf 1925347) (lf 3350935)) (node (lf 6644080675) (lf 1053955576194228418) (lf 9224444023324234498250) (lf 1187845)) (node (lf 4094009387) (lf 51133264076869) (lf 2056371) (lf 14227767313))) (node (node (node (lf 1695879) (lf 14630649946) (lf 1695879) (lf 1695879)) (lf 1515689) (lf 68725718605901) (lf 3187075)) (node (lf 101715094462613) (lf 55531042054213) (lf 9003074085041039229124) (lf 3490135)) (node (lf 99517145063587) (lf 14832738501) (lf 68727060930605) (lf 15301910628)) (node (lf 3288719399) (lf 9003002018649834406036) (lf 16980582645) (lf 92369177608216))))) (node (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 16040452267) (lf 103367511432038939215151174) (lf 16980549845)) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 139103053766869) (lf 3326211)) (node (lf 7969822186296669536392) (lf 117111478853827) (lf 9003074085041038983332) (lf 3514795)) (node (lf 99517413531813) (lf 6376005711) (lf 130307900350637) (lf 16643981317))) (node (node (node (lf 565253) (lf 138549740404776) (lf 565253) (lf 565253)) (lf 3959840787) (lf 66526426882073) (lf 136905574121656)) (node (lf 10403111059) (lf 1126002723126591642) (lf 14967038159) (lf 3490067)) (node (lf 12684861595) (lf 13490512067) (lf 62129454227529) (lf 3359091)) (node (lf 1384489) (lf 62127843418185) (lf 70926083956785) (lf 13422878792))) (node (node (node (lf 6198790635083801870468) (lf 128655343566906) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 93091568025198314593222676) (lf 16711885013) (lf 2056411)) (node (lf 117108525703317) (lf 16980091053) (lf 120960776274080) (lf 3457325)) (node (lf 1318945) (lf 8560262138234951729288) (lf 136904835670185) (lf 3375485)) (node (lf 58827831894059) (lf 14295916739) (lf 1007667) (lf 16912539772))) (node (node (node (lf 253969) (lf 14227996756) (lf 253969) (lf 253969)) (lf 12349390998) (lf 122610379350171) (lf 1139548160517701820)) (node (lf 10671546515) (lf 13624713411) (lf 59930162520101) (lf 3244363)) (node (lf 12013838499) (lf 6241755205) (lf 62129722712141) (lf 12080021509)) (node (lf 7315365933) (lf 102762974708232082422267924) (lf 2007157) (lf 14630920282)))) (node (node (node (node (lf 1335429) (lf 10201464856) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 122609976533143) (lf 16443416757)) (node (node (lf 663569) (lf 138554169589866) (lf 663569) (lf 663569)) (lf 101716973658265) (lf 16980353237) (lf 3514795)) (node (lf 50031738740763) (lf 117111747322053) (lf 16040927431) (lf 3457381)) (node (lf 6641602578041397330052) (lf 100949364644900102929465414) (lf 139104127590573) (lf 1187847))) (node (node (node (lf 1613957) (lf 117659824472116) (lf 1613957) (lf 1613957)) (lf 12148170915) (lf 66526426767385) (lf 2056315)) (node (lf 29138736029715) (lf 68723570860085) (lf 1826975) (lf 3490073)) (node (lf 12684861589) (lf 14430036163) (lf 57731139051561) (lf 3506547)) (node (lf 89464347826474012186542088) (lf 941365585509941392) (lf 111225898279994892218925104) (lf 14362402902))) (node (node (node (lf 630801) (lf 116561655005256) (lf 630801) (lf 630801)) (lf 103916265447573) (lf 136903762026649) (lf 70926889492573)) (node (lf 7822122132367603810436) (lf 9298010295745849426076) (lf 6778806307) (lf 3391797)) (node (lf 1319071) (lf 58829979623499) (lf 61030076801067) (lf 3473789)) (node (lf 129204227498147) (lf 14430134419) (lf 111830139851395718072385586) (lf 11275477032))) (node (node (node (lf 385055) (lf 125358687682646) (lf 385055) (lf 385055)) (lf 66524279119913) (lf 9224371956933029675162) (lf 16779165918)) (node (lf 1253401) (lf 14161600707) (lf 107598382910851810972958756) (lf 3391829)) (node (lf 55528894275619) (lf 14027432139) (lf 59930565189677) (lf 13422862408)) (node (lf 15906218155) (lf 121510330785941) (lf 8121131061) (lf 15704662122)))) (node (node (node (node (lf 1597575) (lf 102265856147496) (lf 1597575) (lf 1597575)) (lf 11879702697) (lf 999917878962077846) (lf 70926621024345)) (node (lf 1712273) (lf 16711622825) (lf 139103053717709) (lf 3195149)) (node (lf 4093878299) (lf 7822338331541218279556) (lf 16040648871) (lf 3391851)) (node (lf 11342766243) (lf 13893198023) (lf 62129856929871) (lf 10201653272))) (node (node (node (lf 319495) (lf 12080513076) (lf 319495) (lf 319495)) (lf 1466515) (lf 119311441764505) (lf 8255266907)) (node (lf 46731190542357) (lf 68723570810909) (lf 14967038111) (lf 3277089)) (node (lf 1302559) (lf 44535120437257) (lf 66527500509225) (lf 3408249)) (node (lf 128104984289447) (lf 5704933443) (lf 958547) (lf 15301927012))) (node (node (node (lf 1679505) (lf 128656283091016) (lf 1679505) (lf 1679505)) (lf 9002857885867424759972) (lf 136903761928345) (lf 114852675792889672658288700)) (node (lf 47830433718291) (lf 12617908384) (lf 15772459235) (lf 3522869)) (node (lf 1319065) (lf 113813212455107) (lf 109412288176133265261412394) (lf 1105925)) (node (lf 1053944579064422562) (lf 1744981) (lf 2007219) (lf 12483436602))) (node (node (node (lf 1695889) (lf 138552827412566) (lf 1695889) (lf 1695889)) (lf 12416622761) (lf 51133398294605) (lf 16779165918)) (node (lf 84628054252196339615170568) (lf 55531042021443) (lf 130307766132933) (lf 3539285)) (node (lf 55528894341157) (lf 14027432133) (lf 62129722662989) (lf 14362386518)) (node (lf 15906218149) (lf 121510330671253) (lf 7852564565) (lf 16644186232)))) (node (node (node (node (lf 873787397950718084) (lf 119858042454056) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959857203) (lf 66526426882133) (lf 113643491687329514818043960)) (node (lf 10134659219) (lf 94905178124558541550665754) (lf 52232909938767) (lf 3326221)) (node (lf 6241361941) (lf 47833655337027) (lf 130857454583974) (lf 3441009)) (node (lf 11745419427) (lf 16040714439) (lf 16040943791) (lf 12080701492))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 93089501971846011145191444) (lf 136903762043081) (lf 16980599019)) (node (lf 99516071190675) (lf 139100906021045) (lf 999920078052524192) (lf 3424553)) (node (lf 10671579287) (lf 128107132035269) (lf 16712016073) (lf 3506553)) (node (lf 8560118009301034123400) (lf 6107586627) (lf 974931) (lf 1106032))) (node (node (node (lf 1417373) (lf 117661971955796) (lf 1417373) (lf 1417373)) (lf 9002857885867424645268) (lf 104576584825608357357961290) (lf 139104127525053)) (node (lf 118207768879251) (lf 5570601027) (lf 1859779) (lf 3227973)) (node (lf 3422904355) (lf 1053962173398221003) (lf 9224444023324234498218) (lf 1089553)) (node (lf 3288703013) (lf 51132995510293) (lf 1859795) (lf 14228267092))) (node (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (lf 1515673) (lf 68725718605853) (lf 3195139)) (node (lf 119307817394327) (lf 55531042086981) (lf 9003074085041039229092) (lf 3359067)) (node (lf 125905424130211) (lf 15906480325) (lf 68726792429645) (lf 15704342533)) (node (lf 4228243499) (lf 9002984002601856041108) (lf 16712114405) (lf 98966247473176))))) (node (node (node (node (node (lf 548883) (lf 119856968712216) (lf 548883) (lf 548883)) (lf 16040452263) (lf 103367511432038939215151126) (lf 16980549813)) (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 12416622761) (lf 139103053766861) (lf 3416479)) (node (lf 7969822190145161576584) (lf 125907571876035) (lf 16040927459) (lf 3375461)) (node (lf 125905692598437) (lf 6375989323) (lf 139104127639757) (lf 16644087928))) (node (node (node (lf 1122437) (lf 102266661453876) (lf 1122437) (lf 1122437)) (lf 11289668610479358230546) (lf 66526426865737) (lf 136905573990584)) (node (lf 14161207443) (lf 1548349) (lf 1827031) (lf 3277077)) (node (lf 10805813397) (lf 13893181639) (lf 62129454227497) (lf 3391859)) (node (lf 89462576903014139050622984) (lf 114912858317001) (lf 111225898279995991999184976) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 12483166266) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916265447603) (lf 14564368537) (lf 2056379)) (node (lf 117110136316053) (lf 16980091037) (lf 1859683) (lf 3211569)) (node (lf 1297054836638056464) (lf 8560262142083443769480) (lf 1117020815994978472) (lf 3391869)) (node (lf 58827831861283) (lf 14295916691) (lf 811091) (lf 10200743953))) (node (node (node (lf 385041) (lf 136353669906516) (lf 385041) (lf 385041)) (lf 11946737814) (lf 121510733373595) (lf 9335178535360133824700)) (node (lf 14429642899) (lf 14161584323) (lf 57731139018789) (lf 3457357)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 62129722712109) (lf 12080685108)) (node (lf 90673421238059478307651620) (lf 102762974726248130400518164) (lf 8389599349) (lf 15301640209)))) (node (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (lf 62125695672361) (lf 999917878962176198) (lf 9298276040562678857908)) (node (node (lf 1187977) (lf 16643981424) (lf 1187977) (lf 1187977)) (lf 136901614280873) (lf 14832803997) (lf 3547567)) (node (lf 50031738707987) (lf 125907840344261) (lf 16040927399) (lf 3506533)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 1067481769849749676) (lf 1105937))) (node (node (node (lf 1105927) (lf 119858847760436) (lf 1105927) (lf 1105927)) (lf 12148170899) (lf 14564384981) (lf 8389615723)) (node (lf 46730922074131) (lf 68723570860077) (lf 14967070935) (lf 3490079)) (node (lf 14832345237) (lf 14430101703) (lf 66528037642313) (lf 3539315)) (node (lf 89464347826477860678582280) (lf 1728595) (lf 974965) (lf 14630469639))) (node (node (node (lf 9887797121271134814212) (lf 117661166649416) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716973625493) (lf 16711885001) (lf 68726792364093)) (node (lf 7822230220957683957892) (lf 12685090977) (lf 7181459523) (lf 3424565)) (node (lf 10805813401) (lf 58829979639883) (lf 109412288176133265261609034) (lf 3506557)) (node (lf 129205167022243) (lf 14698569923) (lf 2056437) (lf 12080021521))) (node (node (node (lf 9961593105864873607174) (lf 128657222615126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524279119897) (lf 9224371956933029609626) (lf 2048238)) (node (lf 13745439023113) (lf 8338874188302428700867) (lf 107598678058756990325784612) (lf 3424597)) (node (lf 29140078370853) (lf 13758980293) (lf 68726792478797) (lf 14227767301)) (node (lf 11879686309) (lf 117112149942421) (lf 8389566565) (lf 917521)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 11879686313) (lf 999917328870719638) (lf 113643749955258445950943320)) (node (lf 1812111379) (lf 16711622809) (lf 139103053717661) (lf 3244301)) (node (lf 2214830101) (lf 8412634141899923931268) (lf 130857454813382) (lf 3457387)) (node (lf 11745435815) (lf 14966972619) (lf 62129856929839) (lf 11274616839))) (node (node (node (lf 581639) (lf 136351522422836) (lf 581639) (lf 581639)) (lf 1482805) (lf 14564384969) (lf 8255266875)) (node (lf 46732801155093) (lf 11658900734477227884572) (lf 14967087321) (lf 3457315)) (node (lf 86441664369572614550798358) (lf 99135754527523827993837576) (lf 16712016101) (lf 3424633)) (node (lf 128105521160359) (lf 5704933395) (lf 958515) (lf 15704342535))) (node (node (node (lf 1286277) (lf 13422690376) (lf 1286277) (lf 1286277)) (lf 9002857885867424759956) (lf 9150562459341049888920) (lf 114852565098911132447113276)) (node (lf 47830836387863) (lf 12349472928) (lf 15369789635) (lf 3391803)) (node (lf 2885984291) (lf 129207314784459) (lf 109412288167125515646877738) (lf 1089543)) (node (lf 1417261) (lf 48933972369429) (lf 2056419) (lf 13422362641))) (node (node (node (lf 1302663) (lf 125358956118106) (lf 1302663) (lf 1302663)) (lf 12416622745) (lf 68725718605909) (lf 70926889590897)) (node (lf 84628054252200188107210760) (lf 46734412161093) (lf 130307766132901) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 62129722662957) (lf 14630821978)) (node (lf 15906349229) (lf 9003002018649834406084) (lf 7852564533) (lf 16912449553)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 3557187619) (lf 48934106603545) (lf 113643749955258445145505848)) (node (lf 10403094675) (lf 94905178115550791936065562) (lf 52232909938719) (lf 3162383)) (node (lf 6241624093) (lf 47834058006599) (lf 130857051930790) (lf 3457393)) (node (lf 11745419427) (lf 16040845519) (lf 1958095) (lf 12482723847))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 93091568025198314593337380) (lf 119311441666201) (lf 16980599003)) (node (lf 117108257235091) (lf 12685058221) (lf 122060556402848) (lf 3457321)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 16712016041) (lf 3539321)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 974899) (lf 16643981319))) (node (node (node (lf 1679517) (lf 119860995244116) (lf 1679517) (lf 1679517)) (lf 12349489318) (lf 104576584825608357357961242) (lf 1139548161054703836)) (node (lf 10671562903) (lf 6644342851) (lf 1859747) (lf 3342661)) (node (lf 87650737709102135901454371) (lf 5167996997) (lf 1941613) (lf 1187973)) (node (lf 4094042157) (lf 102762974726248130400632900) (lf 1859763) (lf 14362001425))) (node (node (node (lf 1695903) (lf 138553095848026) (lf 1695903) (lf 1695903)) (lf 2039993) (lf 12839352759550854397980) (lf 3219847)) (node (lf 6789122479188201341064) (lf 97926090784102505085681668) (lf 8707908163813707907236) (lf 3391835)) (node (lf 99517413499043) (lf 15906611405) (lf 68726792429613) (lf 15704563818)) (node (lf 11879702695) (lf 9003002017000365523092) (lf 16712114389) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 103367511405016791359471638) (lf 16443547861)) (node (node (lf 270353) (lf 15704391786) (lf 270353) (lf 270353)) (lf 12416622745) (lf 139103053766813) (lf 3449251)) (node (lf 7969822190145161560200) (lf 125907840311491) (lf 15638225095) (lf 3391845)) (node (lf 125906229469349) (lf 7449731143) (lf 139104127639725) (lf 16912449541))) (node (node (node (lf 1220741) (lf 109963242962996) (lf 1220741) (lf 1220741)) (lf 1482931) (lf 48933972287513) (lf 1121530463204868280)) (node (lf 14161240211) (lf 33539064504365) (lf 14967038111) (lf 3375385)) (node (lf 12684894365) (lf 14430052551) (lf 66527500738633) (lf 3424627)) (node (lf 89464347826477860678582308) (lf 14027448521) (lf 111225898279995991999184944) (lf 14228185172))) (node (node (node (lf 237585) (lf 136351925076026) (lf 237585) (lf 237585)) (lf 101716973740197) (lf 136903762026697) (lf 16846250203)) (node (lf 117110136348821) (lf 139100905971885) (lf 7181475939) (lf 3277107)) (node (lf 10805829785) (lf 8560262142083443753096) (lf 1925227) (lf 3416479)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 811059) (lf 10201735192))) (node (node (node (lf 647185) (lf 138552693194836) (lf 647185) (lf 647185)) (lf 1515577) (lf 9224371956933029675210) (lf 1139544861982818492)) (node (lf 14429708439) (lf 15235326147) (lf 107598678076773038304280644) (lf 3539279)) (node (lf 1351717) (lf 7315628109) (lf 68726792478821) (lf 12482723845)) (node (lf 11611234469) (lf 119311307530389) (lf 8121131109) (lf 15302008932)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 999917878962176150) (lf 8121147479)) (node (node (lf 1319057) (lf 16912449648) (lf 1319057) (lf 1319057)) (lf 136901614280857) (lf 16980353229) (lf 3383707)) (node (lf 837756402579759250) (lf 125908377215173) (lf 15637995687) (lf 3539301)) (node (lf 1368103) (lf 14966989007) (lf 1135037413930401964) (lf 1187975))) (node (node (node (lf 73735) (lf 125356405981236) (lf 73735) (lf 73735)) (lf 1532083) (lf 119311441764553) (lf 8389615707)) (node (lf 46732801122323) (lf 68723570860061) (lf 14967070927) (lf 3178785)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 66528037642281) (lf 3252619)) (node (lf 89464347826477860678565896) (lf 5839167571) (lf 1007733) (lf 14630838362))) (node (node (node (lf 1286289) (lf 119860189937736) (lf 1286289) (lf 1286289)) (lf 103915996881045) (lf 14564270233) (lf 114852675792889672658419804)) (node (lf 1237015) (lf 103366442483872) (lf 7181459491) (lf 3473717)) (node (lf 10805813401) (lf 58829979607107) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 1053937981860438178) (lf 14698569875) (lf 2007267) (lf 12080783412))) (node (node (node (lf 1302673) (lf 14362214486) (lf 1302673) (lf 1302673)) (lf 66524279021593) (lf 9224362949183415074970) (lf 2048222)) (node (lf 84626873552489231146975240) (lf 1613893) (lf 107598678076771388835266596) (lf 3473749)) (node (lf 55528357437477) (lf 14832738507) (lf 68726792478765) (lf 14228168788)) (node (lf 12685025453) (lf 121510599237829) (lf 8389566549) (lf 1187952)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 797232803100295312) (lf 1777753) (lf 113643749955258445950943288)) (node (lf 3422773267) (lf 1531963) (lf 9298154428528259072156) (lf 3260685)) (node (lf 6241394717) (lf 8412670172895966150788) (lf 130857454813350) (lf 3285391)) (node (lf 11745435815) (lf 16040714443) (lf 1958123) (lf 11275395112))) (node (node (node (lf 1122439) (lf 138550545711156) (lf 1122439) (lf 1122439)) (lf 33538661834789) (lf 16711885015) (lf 8255135803)) (node (lf 46732801187861) (lf 12685107381) (lf 14966988961) (lf 3227941)) (node (lf 10805829787) (lf 99135754527527676485877768) (lf 15638241481) (lf 3449251)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 1007735) (lf 15704580202))) (node (node (node (lf 1417349) (lf 136352864600136) (lf 1417349) (lf 1417349)) (lf 9002839869819446395028) (lf 51133398278171) (lf 114852675792886373586534460)) (node (lf 87421443301523) (lf 103366442483872) (lf 15369789603) (lf 3277117)) (node (lf 3422855203) (lf 129207314768067) (lf 131407546245347) (lf 1106053)) (node (lf 3020251173) (lf 46734814781461) (lf 2056403) (lf 13422960712))) (node (node (node (lf 1433735) (lf 128657491050586) (lf 1433735) (lf 1433735)) (lf 16711622837) (lf 51133398294557) (lf 3162371)) (node (lf 84628054252200188107194376) (lf 55530505183301) (lf 130307497435301) (lf 3408215)) (node (lf 95119098552483) (lf 15906513101) (lf 68727060930637) (lf 15301640197)) (node (lf 1433647) (lf 8117540287063797563540) (lf 7852433461) (lf 16912621692)))) (node (node (node (node (lf 172037) (lf 11275206696) (lf 172037) (lf 172037)) (lf 3557187603) (lf 66526426882121) (lf 113643749955257345633878072)) (node (lf 12013707411) (lf 1126003273486450858) (lf 14967070935) (lf 3211535)) (node (lf 10805813403) (lf 113812943986883) (lf 1908841) (lf 3482023)) (node (lf 1368227) (lf 1712209) (lf 1958063) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 119859250413626) (lf 40134926082057) (lf 40134926082057)) (lf 93091568025198314593337364) (lf 136903762043033) (lf 16980598971)) (node (lf 117110136283283) (lf 12685058205) (lf 122060556337312) (lf 3522857)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 15638012073) (lf 3187075)) (node (lf 1400875) (lf 14430150867) (lf 1007715) (lf 16644104312))) (node (node (node (lf 1679533) (lf 125358553464916) (lf 1679533) (lf 1679533)) (lf 12349489302) (lf 104576584816600607743361050) (lf 1139548161054703804)) (node (lf 118208171548823) (lf 6644359235) (lf 15772442787) (lf 3408201)) (node (lf 11208532131) (lf 5436448837) (lf 62129722712165) (lf 10201636888)) (node (lf 4094009381) (lf 102762089264516544363790356) (lf 1728691) (lf 14362484822))) (node (node (node (lf 1695919) (lf 128658162139236) (lf 1695919) (lf 1695919)) (lf 12416524441) (lf 14832853205) (lf 3227907)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 9003056068993060733092) (lf 3277149)) (node (lf 125905692565667) (lf 5436465227) (lf 139104127639781) (lf 917509)) (node (lf 16040468655) (lf 9003002018649834291348) (lf 16712114357) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2368193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x244047827105ad1d060b38091011e1d043e581710f9e09c416a499185ee139a4c7c2c10f9d262e160898a931b089c12b498b8bce1fac3fb862d130e262633a87ee930f159c3284985845608b400d4569898e15a417d84e6930711343eb497f88861f6a4bec5e7098e157c29084e692eb157c3f74741812202340cc8279036d19ee3a0867a8d271a4c036496f8122023c16a46cb816208fa0abc21b0fa502b605686030fb618043f386050f9e17e43f9841711320a9415c87d312f6055a348c6910099055e2f181570e661a1436541578bc61734048808f05aa19bc133861b0c1e055a365c21b0122023c36582d504ce08fc45080b502e21f1c14887ca92d7126425f495d92ba1f2a44cc091011e0b4a39ac8990e6925a60cc895892c70ebc05a83e092c314fc13787ca8e9b149c33cc2f909cd02b63fb85e3082e1fac05687f30bfa17fc2fd8437089a11443ed87cf0fce1f7c3eb87c70fde131c2b382f9075e148c05a80b391d2139a056c0ad0126023c25f8157016625f430387db075e02cc4be86070fb602b4049808f097e1fdc20b84a10fc611d43a687c7089e19de4bb87d6816702b4049808f097e12643f587f70c5a178c20b878b0eb2020c05987db0c0e10b4305844508821f9c3ef87cf0f8e1f5c26385670c1e09b446487310e661a3c34286f50e0e1d1427384e912de0bc40b5817309421f8c1db8961080a1a4406983f18cf219da059c0ad0126023c25f87eb0fee02cc0efc47509421f8a059c0b302af12943ef40b38c5a178c20b80b30f8e113c3eb89670fce25a44ba40b38c1e0ebc31685e30ba625cc4c087cf0e66182434287e70dd61c1c3a284c70ace0f8427486550152059c152827104a102b63f587f70c5a178c20b878b0eb2020c23883f10fb612d44b187f312d61f5c21a844f0fbe1f1c1d7860f0e9a25cc3e786090fce131c2b3897f07ba0f8417d82f3016602b44c087310e661a3c34287230e0e1d142e584e90caa055c0ef88a89303024404789710c3525fe048808f0dd61bb434286870e661d2430d865504ce0a9416b497392e602d44bcc9790e751d363f587f70c5a178c4be86090f9e25a43a6497d8fce25ee29087ee8e9b25bc05a874d12f323ac1f0496b92d625de29687ee92d71fac31685e3082e25ac4b389750fcd258e1f887db129e0ebc4b149758bc6105c2fd86090fe61f3c4b787450e921a1434387330dda25cc2dd860f07c21f7c05a84390f8d25ce048808f119225c613382d492df0244047865512db0a94169496b8fd625a62b087ee92cf18b4048808f098e159c17c84e70e0e1c2438586850d0e1a2439987490dde19541ee82a50b76186c4b2c26705ad258e1f887db0bc6105c3f584710bf217ec3fb87e7089a159c26387ef0fae148c17c84e711ce0f724b0c47908f601320e2c1c1038a117422d8109021a0d3c1a588a892bf16f42d680b502e209a4120495d84f2256e0cc81ba91db0b14476495984f209724abc8830a460c9c42b495392a6255624785890cb9254e481895082a3054424884bc92a3197432f849111d91a7e34f8951102a149442849518a62148c40e494f811e024c3ef843709811a7e34f8880929b134427f494b84d2252601f80f68d3f2154295881e890f121c34f49478c7219ba4a2c2911287054c08249418582095249fc3250a2924f645a86149277064413049398bbe097a370c71f0dc124de4708732926b1a2c39d49338bfe0a3c31249318e9e1bd248dc3c712351cf616086608d7f1cf40d5868d8d1a1afa35dc7370d7524be47488c4925b0c3c27c461f8c3e1b32278c61f0dd913ae27585b109e124ae0cc8516921b08bc486492992321ae2493c4b1124b167433548f98042007c2f588f892470c9c28a49218bfe247e1448624923b1d1c365491b893e103a48cc7470e0d245e39d89158e061aaa489c48906160fd2488c6870e690f7e1ef85b307c9243e2f28618921b1914150490b8bd61862484c22f05720a82483c22f04bd241630786188d7b1a2435e49038b160182480c53d0526188a47fc73311fb1d1c3a248fb886e1882467c023003e233a47cc21b048123de144862291eb18f423548f3844e09c412f48f1877e10b4252840e91b3236435e48ef88fe11aa369c68d0da523b6161806091d71a2c37848e987c6239e385871f0ddd239637888e38e061b42470c7470dd5237e45786ce91bb1cd439b871a91b71b8446cc71f0e7116d611982310035090e13e8622847708ec2da824291af09f431248cd864e233246ac30f068d234e193851891a317a430d48cf87620f8a466c3bf085e1042465c4d10a6e1462459c8b30d9523262f5861a918f086c155823c918b17cc17c84ec91731144312436f86de22e2461c4ff09f60dec18948c18b3e0e6c04048bf8bd2185245ec4c70abe153a388c74f0e2122ee26e801a91730dc432e48b78c02135c2f048b58e0e22ce3a387329163059c28048af8d121c2a455c40507c222ac37a48ad89b21782455c68f0dd1229e0038173114d0f3e1e783cd00351a7e24280608d271a7c33ec04d0cfa1a4a33bc677000d22a600388a7809a19dc39f8690914b148427445878b0e161403048a38c061992450c5eb0479227e2ee8894913b0c9c206489b8d3e01b244cc64f0c3f1a1c3a4461d8c3e16b430e489781c2104244ac1990a31224e2f385210c2d) (ReplayFast.packedGroup 6 0x165c33541cd8bd2185439987470e8a024404781630f9e25cc2e0896d0ca5058e11386090bc1029605089a3078e103c07087c701ca033c20689a90fee19d42f289bd0c221d743c78471064e0cac05287d7003610ac0cf823102c61874399873b0e8e1c0c38386eb0e8a1aac4b087eb0c8e17844c287cf12661f4c0e6816508fe1f3c3ed860d016a05ec079803f0f9526162f289850c161f9c3ed82f90ae20f742e2874c82c7099c0b1826f0f9e1f2c0bc8994930b1d743c78609130a17824dec52d137a1f5a4dfc42b0c3926f6049808d0a3e0c9c1a2471d8e3e1c724ddc8bf126e0f724d1c9a3137302844dbc093011e13024d8c3bf0819268e050804f00a6268c3ef842d1361238e26881870a7213fa378c6f111c608fa4dac5970fde1fac3a085231367157c4d649a393461fcc029804f088626a424b43d1802a00641e849a38142013c02989a31363251c24b49af8e8226b626384e88d431a84036495d8a3e25724d1c9a3082e0284238844109161fdc4c489ac8e6b1cd430a49ad8fae183c33887ef1356165c3f549ab8a5a258447f8614932709b44c9495d8a5e25724d4c0a1128d268e2f285e90fee122c3ed490b84da242a4c5c26f13461f2a4b8c3bf1139258631685610c9d22ee2af84e891330c2427c850b05d9028605086e98fe61a16048808f04fa0b52050c47111321fdc45d85e50dd21ccc342874501420244047847f0fc60b4c3178935854a194a499c6310556194a374c8990fee179425287df0fde22ec05084610c1e024c04689051126185c20b841f0fce147c37448bb91321fdc45d88d593121fca45dc0a1115717f413e84430c49226624580a08deb179444985710e691ba646a87d68d1702a4345468f817e0962345c2ef07f5028625280a08d13024c04683270a7610ec1a2467781c2196e13d810485af17a421480b512f2186a0b1c08f011a099c13687c701c204120abc0510eba058c0c540a78a3e1a22052c78f0eba136c45d40a1896a1f6c3ef80a70fe6106c2f480a1093211c4048808f00a6013c05287c70942118424b82d70f9e02d44d286f10d161b4416982a50572055c11f4505934a02d447987ce88c302440478970814b106c30785e9075e024c047808d020a03fc143829104ce02a43e787cb134a1ba4375868f0d0a1bd4399840311920c6428f85330149029e13e8053009e18942fc84a1092d028606787db0fbe0ebc24c84710126023c04680a70f9e17dc05087f30c1e106c20284610dea02a405a868f0f8e1ba4398810707ba099c17788c90a3e0d1c33b40a18fb611c424c80a7014201bc3c78053009e196c07482330942125c31c85f90c421784282866c8cb7023c046804f0eba036414180cd020d029e32d80a712421fca053c0cf0fbe0ebc2f4860f0836101437a868f0dd21cc41ee82ef0fbe106c30785e9113208b406c87c7115624cc3eb82f90fce182412b81870f9609bc05349338fbe183c049808d068e147c4b0861a9157024c046826704e6186c3e5851f0a660d1c3eb4899811e0234037878f135203a232dc0cf0fbe02a449087f3083611861d785e90c1e22aa050c0a11131073e4988730814f14cc30d40a188c2029c029804f096a125c4c585df0bae1f6c3ef849908e20244047865b01421f1c0e782d4849717dc4b141cf8cda0a944c7841d0bee02d44d288e5039d029e037804f014e04420e7c07100a2099c11f821b0fa60a8c2cb81ce814b0d143eb40a18bb617443ed87df075e024c047808d0f1e01443ae824b0f9e028407f8107019e0294133801b04fe0a0c17582e503161fcc19f85010c1e106c3eb87e7080a149c37c89351191092e3ef808f011a24cc3f985e90c1e106c12589a984ea041a125c3af011e023405489a504961ba4082868f019e26a2050c04f0eba028406649a98dea10124c5c019002a118425283d08e17105c049808f089a12fc3eb847105f20f72344c9830fd6131c3a0898b0fee159c274870b0d121bbc20b8093011e110c3ed83af05f20f744cfc47108ea1f8c4cdc4a1097d262e3a087eb098e262c4ba84e893171c2c34486ef0c721384056841700a601442c6865d08e2113422187d70fb60be44bfc3af07b913be22684ee92b70244046828112b5259618c834089df1d043f584170fae25fc26384ee8d0f1d043f584c7082e02a434387c7088a1f6c2f98965087e114c3ef87d709df0ebc17c83e30dde1a24385897509dd25963f587410d0e1f1c22287db0be602a426384170fe610e422787df0fae0ebc29382f9125d1a1e05487410fd6131c20b86871316267c4b2899b0fe5269e1468622934b0ebc1f049658fee26242f68964927b24f427449a381220234133895a92cb1fac263897b0122023c27487070d0a1ccc4b2861c934322d4274499f89c21a1c31c80ad00a601442c6865e933b147c1a0499b886e110c4cd87de914b179c452498b92ea1faa343c7eb12ea1a1a384c6390cb91a1e4ce87f30bce0a9405487410fd6131c34387cf04da08ec36786890e1625ec27446878bce0a943f584c7049e092c4cf84e90e121a1c3a4898a933f0244046851f0a5206f43e5499d932e1fac4ba80a90e821fac26384431337266c2f987da9337105c22684430fae1f6c1d782f911d213ba4ccc6450cd9265e21b87de932b02440468199036d25be3e5827912dd264e3e782d78582)) (q (ReplayFast.packedGroup 6 0x1eea4bcc9790c31280621f862493e309ac10d89f087af09042e283d709d927fe46f8240876b14d44a643b387660ed41f8410181c204024fec3bd0cfd254630189508d17246448e84ed0d160902219c3bf086627ee070840e93f313341dd86e493ef09ac30c49f589fe13e40f9818a93e7038412f49f1854e05b445049ef803e008412049ed87360cba4f5c3c306120bb24f3c10d1151112e2fe844b13cd27a629d862092a318ec4f184950926161c4a846e38fc6004c00780110df5001e17f80070db90d46371835093cf0a5431249e58d861c440e2854e93c718ec32e8661058a161a4f0c59710d9277e25884b3002527761c783990689276e30580c7057e09524ecc13d022126ae137803f035d261e18885009133080c102816490ff067428e47c3807a00e420847bf8c5e18b443b47bb827a043a343c6870fcd1ede39387070f67131c273479b8f36221c2b388808e4b00a439247af8052009c12b44df89be08ac2f047ab827e03a23d3c30b067d1e8e26d85148f3f149429788828f3715842b8887e8f2f1e143f980608f270fec09683f48f1f039412f478d8c5e18c441f4789855618c42b887530c3e19423bac0390076098a3aec029004e096a3abc03d007614723a9c171118d1d3e33a89aa8e8f181c44c47378c5a261a00dc78100351cbe3b9872e8e5b1dbc396472b8f121caa394c7850e511c9e3be87268e471dac391471f8eca1c7a38bc75f0e2d1c1e3bc87068e071d8438146fd8ed21bf237dc7750df502063ae80808df31d7437c46e78eb61b9a01bc025006d00b63aa802c8db3007436c4043804a010a022c025008902063ab80808027004c040401180220202007c00f0101006e3dd801a8e5f1eac00d472d8f4e006a395c7c300351ca63df801a8e4f1edc00d47238f46006a38fc79b00351c5e3c9801a8e0f1ecc00d47038f2e006a37ec79f00351bee3d7801a8df31e3c00d46e78f1a006a03bc077003501d603a801a807b00f400d403b8076006a01bc037003500b6016801a8db31d4c00d407980f2006a01cc0390035013636c804c800f1b6400346838e2e1a0a340c7170d0119fe397867e8d6f1cbc35b46a38e6e1a8a372c7470e0d1b563a386fc8d8f1d1c36a469b8e9e1a6a361c74f0df504d6381813481331c0c04c46b58e061be21b4c71f06d1079638f81e482bb1c7c0ae45cb8e5a172a356c72b0b951a8e39385ca8d371c8c2e546978e52172a1c5c6e707150da63728368844b1b1c11241e58d8607920aec6b502b904d6356813481331a8c04c404d8d36013234ac69500991a0e34b804c800f1a0c00346818d02001a33fc67f000d071631a81c4935717944d549bb8bd226ea44cc4db11310f3e2f983ce8deb19d437a42d784da0b5a4e4c5f113911d362f9874c930f17b44c3473d8c0a1cf24b9c23112e5239e13d88e6926717c4499460d8c8218322b4c5f30ad1242631f8908918f17c446348c1807a2302107c089041d051604381448173007c05c4175804205d217fc02305fd0bf601182fc92b7190445648e38c12238a1d5c53d12b50cbe01e832e86db024c1d540c9804e0322065c0270195033601380cc842f024410b4043806e010a022c037008903a601c80e8862f00ac18b431580560c520c6c0290319062e014818a85c70db417148c38c86230a4ebc5d108190416020810493ab054c26149d38a42218a38ac71f0e29140e281861893a3010408346cd8e6e1b32389c7470e25047e08f82d08a07140c399469d8c0a197a036c69d00d9273e2548670939b129433749cb8566194a4e4c0b1056608fa380c11b047d1a6602687010d31271e09684ba938b18b44a9c5610ca119ee33d80068db71cbc36d47458c02254a281c7470e8a194227ec4fd0b9e140a4e1c3a9097527062eb840e937b09e44dcc22f1309150e2a18628932b0c3427c49898aba16aa4c2c19904b925ce0cf826492e3017402d858c92db119c0fa812306de0182459c5b70b86186445988a092cf12542498060929f123c248806087030e0420148e781ba097a461c645107d1cfe4618725805613fa385c2190bc11c1e39285ca8ddb009c01583fa8dd717dc2fa885e8d3b1cfc34e46ab91be08f2171c2e306b116ee013802b07f90f964d487f7014e1fcc4c486ab1346190c4d487f7014e1fcc3f380a50c1e0284238847f0fb6106c2dd862d07c91aae3f380a712f61fca2ddc5e70c2a1ccc3a387450c9e15c43f743ef843608f21e7c3dd11ce13b2189c62d0ace193a053c0a71346191c050860c848f193c27883dc83631cdc37640a79372268c24080a1014e175426887e7014a1fdc2f684430fb60ebc1e7866a814f02944d487f7036214d43f385ed014d06c64d487f7015a268c050805100a6188c2c786430cd606c42f685ef0fce1f6c1f784f88363268c32180a5014201443ae878f00a6110c3ed83af089a0f3c3f384f909f60c4c123801905c2062c0d88518879f11343eb89b511ce1c2a123c24703020f3c2f040a5814a1fcc050894e814b02943ef45b5885e25c2052c7ef134611fc4d18481014907363ae878f0b6902963ed80a5082e268c1e380a108e21fdc21a84390fae1f1c321852d0bd207343e781630fce259c1f2c60d0fd5058e2688162839b14b433a85e904da02d430e87330e8e1bac3a283e107ca25842dd82f90fd61f9c26c81cc8c1b) (ReplayFast.packedGroup 6 0x34004826705261ca400d86750bca1bcc0138025044e284c38f861504da1d7c20b8a6894ff167c0404a7b928e1caa522c2ab0a0523ee006800b00120a4c39485df0ba600ac0138417085223ea509c00b00120034113871f05261ca4135876104da1d7c133860f0e5e066407082629413065413149ff8ebe278e013802514d11bce006800b0012006c14987290ba6177428f85210de51c96006800b0012006c14987290bbe174c2ee802b004e00a444987250ef2105c27f83fb0a3e1dbc2f48616935b003400580090036174c2ee802b005229ea3aec75d0ec923ee1fd872c87ab14a41ea4725801a002c00482930e52174c2ee86190c3a179c28f86f38e4a1de21eac26b0bd605c426384e90e0a1c3c457869b0da61ce412083d511911bbe25580808d572a2c397462194ba1dca149c2930b7511ae23586fa87bf10dc49043dd82e21d6c3aa801d148a2a04462429387ba174c47d86ef07ba174c1498267086e1892149c53b0ed60f744d6876f0802174c5048427016a0be428f800900160034149872b04320f7c54685a185f217dc46282410b8a278a1efc5f70bb208642e9870d0e1e23ac369823f14260f7a149c00d001600243108a8507ba26b43b78a7f0ef20be454385a10c42147c2fb84010432174c006800b001218943558a09052602d421387030de605c432689ff09d51aae1ee89ad0ede29fc3bc82f90b42188428f85f7043200340058009003615c429e870302e21aac23746f38bee0be41ef86f30da60904546c1710a7a1d82545c027004a2872543c43707b92a0e2b887809503132426588a88c43174c47d83dd94fe1de43c08a870012002c00683dd0e5615c4113871f15021dbc5418717016a17bc2d082190ba624043108703089a05c4292876b04820be436788af08dd2a1e004800b001a0f7439582270e3e2a043b78a830e2e1dcc2f785a104322a1c1558a89845e1bf2543c00d0016002437882f9150b14ec3914a83852a11442e986249503177c2e984430dd916862d085bb844e1d922d0c2670ba6168445c875e8b43174c54043dd8ee6176410c85df0ba60034005800907ba16ec330876f054a09f4311862508a2113438b876b044e1c7c2d08a8184d224043b045a18bee1bc417c86ee87bb174c006800b00120f7439184b5889a27a21eec5d307ba188425a85d90cdd0f763b9848b0ede10642d08a7f0ef211c41ee82830ebd29fe2e985dd005600a429a84fe8b431dcc245876f0012003400584710ba6188c3128451089a1c5c3b585a10ddf14d43bc45a18ba6189420b862307bb0ebc2f982f907ba1bbc37086bd115e147c006800b001214f4113870300361c7c01f87bb04d205c423785a1035d29f617d82f3115129ee2ae85710a021de253cc027004a051c06e80fc935b177c2e984310dd923d621688f48b0705cc4d645818b0616040304a77858e0b2403046f1875e107405a86f107c5298e2d288dd0c2d0cee304818709f50b3626285db14c6139a093c48b0bfa197433081f5024e01841bb82cd0985049e093812b0675294e52984e6914f05ac4534a758bda0ac42be865094e7132c10e86e491cb17dc1558475047e23941f043b987720c6c2034a7183320a040dc4a6f8156087c11f4a6d8a52185a535c011002600e2534c153020d299e013802b07fd2996215842110e1298e17783f48673022c04283390fa92986245848f0902268c3b788ec94bf026c0644151893e054252ec41b140d296e0aa81d7038d2966290881c82eb05640ba410182a609ec080438f82a612f219dc5f909160ffc26184bd071e0dcc310833b06d9295e29289b28923124433049b382e226ca4f1c8e507c50b0e4f184910585295625384a31409294e457869694a300bc01987b102e206aa2d4c08b011216a2052c08f0126029425f49038b12240a527ca0d02e21f924dbc15304f60b4248dc91b136d2926013802b0ede122c1ff491b811e024c05084c291eb0efc1fc467782a610e433b415182a212041e38a49123623d2161c9e314060b0c4a7491b8296043c051891a949b0ec410d80af021a0262501c63b1405292e01a8031080d2926240849f0979291e23988a8948b0bec2b9846e94871acc0a24a41888211fc1e08a1a913b10d444e4a3f8a5e185a51ec2ad0af315e43284a3b861e181c27c492d8a6e24b251cc4cd0cfd28d618d8a348c3f187c11f4a37861e0fea51ac3b90805083610685790b4d28ce13486cb054e19f2518c6e5075a1a2a517c3a30ac61692516c03f066904860d0851c813b048404e80c88e03086c380493981c224e44fd4a2b899613241b388a88e030aa438046cb84360aa43654a29863a0cda513c7cf001e004c008871e925b13444964a25861e253237fc3bf07f511f623e86830dfd288e0088702944300443944a1f84fa17f43124a1d81c2040a50dc607061e0fd250cc3ef054e285e0b488a892db0c241fa4387870e100a1b7c6030c7a120c32e866107820dbc4b64a15898e20c2509c471054a1982243c63d0cc2197c2c5848694230bbc27f4a0f81c210f41938410941b021404481ae94170b743724a098ee61d7c500c29514010a9e153816d07dd281e1d78404940b004c007803a89a7134c2c185008f7700fc19c446f82e213aa1b7c2c511da0dbc1bd846f0f760ff24b6c63d0cc219744b6846a9407161c32f47bb813a))) (q (q (ReplayFast.packedGroup 6 0x3ec2ae85730ae215d439586030906044c17884c909d9044e004800d00161bec393872b0c761c7c02c87790bce1d5400e81dd0232090411d85c30b92087c10e8113023a117422f867f070a0d4208cc055001a002c004811901620fbc3af86fd14f2044448441dd8012002c006871f0eb6007434882f703ba228217bc755003a087c10e83f083bb0024005800d0e560a9432f40fb801a002c00480590ef2149c00d85e706b21874399891907ba1cb42ad871f02e2068c39c86bd0e3a247447e875b003a13ac27482f105ee16fc2dc85c709962284120811901f61cac530869103ba06bc19985aa94c301643bc8171123213a42e38a8e81f70464152800b001200342ad871f003601643bc82930eb61d5402b801d055629d437a86fd0d2211c448383f10dfe097405581a10ebe085c07d82ce87bb0d6402c87790a4e187439988fd11c224642f38293004e0034005800900520be41ee846f0eca29a4128872b054a29221eec0590ef20be4006800b001215c42ba872b14d21c7c0b888c50b8a0f8c05780b707b929262f9874d0b7e1942377c2930c8a266412e866f040a1bba493c7ab0cdd112e1ac80590ef20a4c30e8529130a1d821acc267001a002c00483590e5a112c394855b0e3e09ac3b0826d0ebe1114548455b8526009c014860b04ad112e133800d00160024486871f089629221acc3590e9224442ad8926887f10fc545435986b2249e3c28a8904ce002c004800d121a1c7c38b8269124e1d82524c71704d2283e3c08760940f0a4c12f80570c4618a42e680fb0cda1d7416a49d9873a020249ac5f90c45249e1498267130924361498027005217fc12b4781804a00a429e8a708ab701643bc8267052600340058009130a097c381852904de22fc3af860f01c21cba257c29313090d663c080590ef217cc1338293004e0034005800900522614381826b06b10ed61d7840686b31d9453482510e560a9415b8571153e1da202cc00d001600241da86090bf61c7c3948a0700b209ac0cc876080b300340058009076a17ec39486070ede174402c84250852106c391875f141e1cba02cc00b001a00241da85e30bf61ca4300872b003619d449386190e6623f44708a070c0e1dbc304871f0b9a173c149805912c224cc39386fd095e0d6404088e70e2e258c4e6872e86b30024006800b076a182438f85fb0e521804395801b0cea016449986fd0bc6258439385cd00aa16641ac86730df627643178935121912be2cd82010ab50d662cc84af0ce501661da86070ede0024005800d0c021cac2e885cd00b211c423a86fb094219cc23383970b2e0d62503c3b5052609741338265019e249c006800b001217ec39486010e56006c33a86070ede17342f18a490ee6106c47d87311262281c24c866e94930ed414982650b9a173c5244927801a002c00483b50bf61ca42e685cf0526183c397892704ca29260738a670a3a102c33949278012003400583b50bf61ca4307872f0b9a249c2e881a1010212cc07386730a27144c20a48fb883624121dac00d0016002447d83b50e5226b439586750f0126b614980090c72251c37784ab094a19b4102825d04ca09ec07448fb91f61e141dac02b00520ed24adc0fb086e03a247dc95b005600a426885010aba253429b876b001a002c004801b151a1c0c549829300ae016455385910a1a1d7412e826511f6165c2c748fb819e23ec006800b001226b430e87390e761c7448a85a5073e2a7413d871f0e2e00fc07a80f3028602d4169872d1492298421687ab097d256e26882930bc218e4015802909a21404149805700b2256c2c74aa78bae19b2552c27b1547054c1674aa18c7219b254fc6310ca129162f58a44953b0a4c013802904e2095a47dc29304ce09ac47d4a9b882e1dcc2118a910ebd2a36015802915192a662f482f90e9a17141f1496b828625aa377c4a90ddd2a5e2f784750c5e194a53fc3b108ea0f82533c59d14fd285e0b68a1694571d6c3aa801d12fe13ac51584ec8dff00ac0138a66886310c437f4a958c7e198237fc02b004e17f437f4a8988a22a222d0c1710a56168230fc5f10c3e19423dbc779001a002c004877d0ace1eda549c02b0052147c4a64a8f82e21d5400e8919123a11bc274824105ba132c1f880ab015e2a3c3af457b8af611bc1b1864e8af30ac42bc4a918522278a356c90f0b97073c20344e58bd61ab42e586e511d61b4c39983e30482139446444838c0600ac01384830daf0f041fe42b5816a10a42f5875b003a0b5c1f1811d06c60ad434186d6951f0024006800b0e5a180c2228a48951b14e44a64a698c0a29a2376c3bf0dd92a2614a89e294cf299c2e883f6950b0ec45424a87852a22e232bc5d70cd5156e14f855b054a157432b4a85816a2392540c2b9053d29a614980270052284e1608258935b105c2128a4891f71ebc3b242938526251c39284a9095629fa3aec1ff042d1c962ec866c8c43033c070862086bf0d7c1b0897e8de7047408c89a48527003400580090e560a4c54445bb894219ba149c00d001600241498729003619d437985df0eba16ec3a489110c3a1c9420b88fb0c1e1d7c39784a513f516ee31889ad001a002c00482930e52006c33a85e50ca20aac2dd475d8c6226b4006800b00120a4c394801b0cea17942e9826714261ccc47e8651054a0aac3ae4a138016) (ReplayFast.packedGroup 6 0x2400d801d0f0a09f4486802508020a4c02b80550012097c37782cb05a226dc09c80e8804b003400580090e5e00942e689cc804b002c004800d003600743c2843711ad007600e800d0016002433a89ad0e550076006800b0012007420b80290eca009413b82750e521c5c21484230e5a1cbc30586ec804b00a43b2801d082e009c012800d00160024486855b0e521dbc214841b0ebe28743974029803a105c014826713fe01643b9802b0f0a00340058009083a22ac396405980561e141338417001a002c0048431087e1dbc38b811b04d21c8c2a187608057099c20b8027004a09ac13687610ebe287454d4029803a105c0158027004a003400580090052016439484250852106c391875f0e5e038407f8327082612dc19f4059941e01643bc85f5003a105c006800b001209f431285f90e56006c3c486ef0df9046e20b800d0016002421384190d561d7a014c01d082e003400580090e5a00a450f878480530024005800d003a1cb4014872b082e1bfc23f86fb0c5e11c402c877900361bd4307872f094a10cc2da871708561daa014c41709161bfa00ec029003a09ec3af401d8052007413887648233165c336401d801a002c00481190e5a007408d874900b21de40b985f500520d64006800b001209f413c87290e0614a430e87330e72247435e89f10dfa04dc3958a75056222ca09bc29300aa002424182b91212044409d813704ca063c0d3820705a5046e014835900b21de4006800b0012244413e82790e521c0c294861c810304ec074401d8012003400581190e5a01643bc85f500520d6413e82790e521c0c29481710c3a1ccc48c891d003a08f41f785c70dfa13a42ae8a8300160034004872b0572046a00ec359001a002c004802904fa1ca402c877904f21c0c294861d0e721af4399891d123205c408c872d0bea0a4c3ad801d0366090405880ab01020eb42e284e909da0d9416d867d0d2a1b1436d82fd007e26ac0d581f9041e26cc2b887270e56136431d81dd8c061782040c2a506b200340058009005209f439480590ef209e438185290c3a1ccc36a891903ba1cac30182010aba020432f420180120034005872b09061bec02c877902e217d43ad8755003a11bc27485bf0996132433f869506c60d7422d8499128d07761ac800d00160024014827d0e5201643bc82790e0614a430e873311fa24640b885f50eb61d5400e81dd09d216fc26584c90af622a20eec05915061de20d9c2a506b200340058009005209f439480590ef209e438185290c3a1ccc48c817102321cb42fa85c7043613a437e855d1506046e005800d00121cac301863f0cbd046602c87790bea00a41ac800d0016002405a827d04f21ca4381852902e21874399891911c224744af82410476171c2e4821b09d20f840f1864d0569044e2fa852b05f223a408940fb81ce0992040c0590ef2003400580090c8218e43be85670e5500a61ac80590ef20a4c006800b001200a4040825f095e1c0c07d872908961ccc48e81190b9a19143d787690ea61c7a08cc66d0cde04fc53340fb8a760a4c12f8009140e18a4311843b0b9a249a040c00d001600243958293128e020409f825e81030a4c4a3863904ba19b410289d8805302043b7800d0016002408c872906b203ec28f861d03661dcc30787311262009c01281dd02a603f4310849914f6002c004800d00b21de43b582f90e52179c1ac851f0c3a1ccc470897f14f21cc4498860f004e00940a980fd0c42126401489b70c9201643bc85e706b2187439988e105f20ebc1f1800b0012003438f80af12fe046c47e891900ae015415282cb149226e42be870302e228aa014c47105260154013800d001600240148a6904ae094415b872b0b9a1744087847508d50776040876f00b21de43b582f9001a002c00481190e52179c1ac80fb0a3e187439988e103661dcc1d783e311fa2464149802700521c5c05a876514d2094439582a5150629220d9c0590ef21dac040876f06b203ec28f800d0016002408c87290c3a1ccc2f380590ef20be448c851f00b200340058009094a27344a386410f6e1caa040c35901f6147c006800b00120464394861d0e6623f40d9842d077e002c004800d0ab61c7c02c87790e52179c149802b004e1bfc1fd84710c061cac49986fd120e097407380810c5e1bec25682f681030024005800d0056009c1df83fb0c061cac2e685cf0dfe11c402c877905260154329864f054a15742b382a1053e1c9c088846308ca08044d88559073602020d9c1b3088a278a0d9c00d0016002408c872906b203ec28f861d0e6624740ee82f101d21eac09c81b305ef191433741b380160024006855b0e3e0d6402c877900ae01543b489470e560b2c3a982cf03661d82178c29304bd046607d835902310776149825c823301643bc800b00120034486871f0bea1dac544871711561dbc17c80b502321c3438788eb0da60f8c2e4824102e2283a08cc00d0012002c5448717121a1c7c455876f016a01643bc851f141e044e0b885a10b8e231207dc0fb0f0a0024005800d126a1cac02c8779121a1c7c3c087030bea0d64149805700361e2437e890704ba068410b80090c520b5409c895a81f7009401480fb0ec206640dc40fb8ed60d6402c87790a4e187439986d5123a24642f3800d0016002400d83dd0e5a156c38f81711366)) (q (ReplayFast.packedGroup 6 0x2b62b885210e6902361c183890b49013e1ab8466804b14b430a400781661fcc056855d0126023c4d484bf0932246c20b878b010601c4037875900e6013c05286390dc6183c01286610bc6180c30086050fb61f9c513897b08c2232400387330e621f5c48c88e112620be43a682fd09d625fc51a84cb015e02dc0b98a46804b029405987f3015a157448d802508c21f9c4bd85e70c1e105c30d8733123204644d787ea804b02b432c80a500de01c403989a9009e1b8c1db80b30fe6183c31c8093011e12fc24c891b082e015c029857f0fde0d6c012844508821f1c3eb899312ee0b0451381b3119227ac3988931080a033c0e68973087d00ae29c8894804b02b42bf87eb0fde02cc3f980a50c1e01bc03880731352013c3718093011e12fc2ae84991236105c3ed85e9004a113c3eb897700561ad439d898080570edc3078a5d080628d423080cf12ee17a4152860f0f16023c046808300e201bc3ac80730c361ccc48e82c1144e00ac05480af016e03f40ab827f0f96286415c87d282af1ccc470873906be0d2c23982f506d100963ed8025131d02ce05689a91236105c2fc84370886113422887c7009e18e433081b5054a18e42fc80570fde02cc0ab87e70a6a0914311415780a2014c27081190b1902ce3ed87df075e1f5c2ae807100de01cc51385f7016a055c3f382f90a4602ca0abc7db00e601c40378a270bee1f7c2fc80570a6a188c133815709fe1cfc17782e50e161bc20abc5350bf213dc0ab41b5854a18e43e387db0fbe17e402b807100de01cc2d885c7036a1f9c29a862304ce091451386f105de25340abc3ab00ae27d40ab83d1116d0916124824509fe1cfc17285e0836b131c08c87ea815b26a405687f30bf21c22056c6110126023c4d484bf0932246c20b8057011a01c403780730e12013c05285e30c06180430280ad0dc6183c1db87db0fce289c4bd846111921fbc3998731000e00940d989310fae1014201802b019e02a42cb80fd0a3a14540da8544851b199c2e6866280af246c26887e70e82105c02b87f30bce0f3c262828d0fbe183c1f2897b12790f9626c87eb09a225d43f3428d88020292123c5e70c2a22d427640a78ace13a202bc05709a21f9a048c5610bde091a02bc7ef09c2246c0498091011a014c02b851f0a4614943eb87cb09b21a2422984470fbe1f1c3ed844b0be60d042778511016a06ec14687ce80af11543e784e11236029c1e785dd0baa173c262805100a6136426e87eb0b1a1a1c1f280570fb60a942f9845f115e1d2c39b865d0fed115626285f508aa136422fc7eb0e8222ea22ac91b1306246c22a84510f8d115602980a71236138422a83e50fb60be438688eb0bea105c05a83e3075e265a1f2c5db0b9e111c1f283fc88ab138448d84d90d0d112e173831686df17cc291836e87cb0b9c18a43cf879e1fdc2ea85cf00a2014c26889a90cba16342ab866c879f235426883e50fce173c262807100de01cc480891b08861134052804f082e1d043ed87d70d3e1b8c1d782f908ea0f3a052c7df094a029221fc5e1078a1be2112c681044910ee30580c507f110c627685c704810466320811887df157c2a6438584ae094c095838487bb182411584d704ae094c27d84ff02560dec1c2c1f500c1092e20e824a86df157c33c436586fa04bc030435d877627f21acc3b1084a1b9439988c886a318ec01382c90cc10cce31c83318b3e19b212dc63313c9094612d85d304a10bf62128a9885f70314305825485ef145c28a8323033e00f2179c7c70022004c007871685e319bc3d582648013002453b42d980122952161c00914d50ad60048902856300242c042a18012280a149c00912a1049e004812684ef0024243423b8012281210ec00906dd01de004807680eb002403a4039801200e203cc00900f100ee004803a841f00243e1403d801200f2100c0090ead07e6004896683c700244a7416d80121d12050c00911d901860048060804f00242c3400792361cec48a873112621ccc47083af0836118430785eb0126023c046807100de01cc22787c7016a258c1f1847105de013c25f80270dc612640698403000e2592015c8e1134a0ebc1f1836305b20bbc238891d05f21f9c01587e3009f024c047899a80571344238878b01061d6453f84770fee18e43008661054a08fc11d821f043a059c33f84ff0d2a14e40b687ca804b0f4c0298051009e1e5c0d9807300de01c437183b70142126423084170c1e17ac2008093011a11543e380b503c6100c20280d3000e0d0417783e311c21ccc30d852f12dd001e05a8331076e118431c860f0bd61e2c04187590a3e186c16b873308e611dc48c88e1123a0f8c16c8007054a198430087e7004a14fc3e540078f16020c3ac823f04760874015800683c7024c04686f70d6a238439d83e30c360bbc4ce41b380e601bc03886e3076e126423084170c1e17ac048808d0632100c35a873b12ba186a0d3c441143504de00485dd007600f428f8518823700243ba41138c72198207fc6e50e66186a078c5d904a9016626c851c80af095412c828d0319015600482c280570bec17988a6805318e439e4027880a25ac0784025875e0f8c0b8802505e6090411d85c7043e1bcc274867f03c61a52012c16b043a090200ec27904c500264d68008801b24dc1f1400b816a044a004c00d0016) (q (ReplayFast.packedGroup 6 0x17542ec851d081609923b5c1990eaa09942ec89cc8ed321bc0cc867510e618e44a3801d0cda12ac37847618e161d823b2c0dd04c51d860cc860f0b7a00744de8969107a176433689e10de221bc09f80dd128e200c43980b50ac2023a385c70b046225a2385c70b04661d6c3afc32b00791d6e2ef85dd033214743aa84a508291d5607386f08e17066407dc0fb04ca14ac378870b0eaa00e23acc429084a1ffa3abc4650a3100ae268802a8eab0cac28e47478986128c1b640e581ca1c2a1a4c2ef06920bb235bc6b70d291bf637e8745044e23cc138813904ba0b4415e81fd05a91d16113827313091bf637e88f28e83004c00780110e5d1cd60d081610b3a273a241c22704e6120a38bc717025a156406547178e2e032c394c06106220fd238bc05d024a0db425d470b89ba136c01c46ff84de00fc30e891701e51bf637d822704e21bcc25484a08df71bc433846f9888a15641fc46ed8c12060412b42c391e60374376822704ea1bcc16186f1139d1bce0d0825c8de316742cf84a08ddf18144a045878b0e0f2420a46ed81b223ca374c83b137a205a36dc6070aad07f60fe82168d8b14cc46845cb88360ebc2e585428d5b030412a426183320982355c22713e50afe15f82bd00c10a0e1bd806085030a0c14080428227122c30181128d1718e44e6468984e6089c1c2465d8cbe197424980088d0f118446f875283d307a40e841498bb209720a0c14901ba0502342c5e50cea14bc531417b82f613fa33cc51713da1462335c1810a010bc61df83c507861cbc2ef85d7033e0bc412e46678cea21ba331c19f02c9196628e85170a6e0cba310c659058e0b2431046598bbe175c2e882590c9a0fac15a86648c9b177c2e880c704b118fe29b81cc8c530d2c34946218ba2176c03082b5130d16862eb84a912490bc613d82f086cb17b42f8882e800f001c1b24385800e0e121eec00707b9015600380548013001c00442d9800e0b62161c00705850ad600382b48563001c15842a1800e0a82149c0070525049e003812684ef001c13b421d800e0872008c0070021003e003800e8027001c0094587800e277a0fcc00703f1078e00381e282db001c0b640a1800e02822c1c0071181010e003804280c3001c0304027800e009a2c0c3250a3515fe0038161001e004c008803d0a35150e20d88be814f131c0534045800e06dc2a180448afb07cc12c457b800e004c51045798be202ac11f45758cda1194132456b800e07e42c7433b800e061c304833b09fe0dec1c24025884a00921bac4bd09820dd41b6456783ea07cc128455b800e004c5114559800e1224246806086a3001c1a8865c8aaf001c1878a1b09f213fc3c9837d03e601822a1c53f11a514ae07282648a4b05ec44c4511802e03a2282c59f0ce5043e09d810e8a07158441844ef8ba2173447744ed8a6e145a275c36d0971132e0ca89588327064c0dc44c9886e103225bc1a10a2d12be19389d6821f028c08744a1800e003c161448781b603340834483832a0972237c4b10b3219aa235c59b0cd90c5e1a1834506e60c5a0dec04103791196102816088c7039c2074161800e0582056c5ed015910fe1d8843e875715ac1d544618bea295a22fc2330f1d11562fa868a86b317dc1ac40918c5a0242218c5f5086102b633a80ac88a718c452244518c1e1ab2225c5e50a0510fe10d88e4880717a44bc43ef84362a121f2c4c707dd0f462f88578879f18c451e43ab8bea160a1c4c5f514e50e1e2f589f6870718cc4fc436f87861d1a039c63100e50c4e2f6831286d3131c1b7435f8c8a2a021abc5ef14fd0bf62f488fa8573137443f40598b2e0162122c279141108ee303892c83bf0d0c1c68346839b24fc0da4081814602020dac007001e004c0088200831b06644104161802208ea0abc2b915290326138825c8167089c070827504c1029600a80c88127180432e408f8c620aac30f4083818a0a2c12b40738be20aac328407182c20632037c0150199015e00b80c880a717b42b384c70e6e13a4152816704a501462f38a6c800f055c049808f097e128405287db123610b43ef84430fe6183c00387f70bca11043eb84450f8e024c0478157097e126420b81b50f16020c038806f0eb201cc37183b70fde02cc29687390e621af44988405080628d406780d501a60c74028818f03321f2c137803f035606b410588f31136289c0b4867a80a302943ed891b085a024c0478157097e01cc03784450f8e105c3ef80710dc60edc24c80070fee110c3f985e5036a183c05987311262100c18c84410fae101406787331232015c02880530a3a165c4da82650b1e0d6c3f385df0e8e07320dac0a50fb6001c3fb891b088623520abc0a50fb611fc4d140a582ae001c3fb85ef1236029420b8451089e0ebc3f987d70c1e06d43f786750a5a1d3c30a87eb0e6623f436a8641000e1fdc02b807100de01cc2cb866b09321284371862f08b6193c1a4855d0ab106d600387f70126023c4cf4157800e1fdc0ab868511a9055e05281570c1e1ba20abc7c7014a107400387f70bde055c34287f308c224120d9c5350c45055e0ab84990126023c0d941578e6224c439980a5075e1f1c20e8093011e10140678157036712fc4d186430cdd055e47087c7014a107400387f70bde077c28240b38c2a147c05940fd87120e1a059c98b1209) (ReplayFast.packedGroup 6 0x1a3e305868e8923086c2484141895605020b6c60102d913b626884ec8c3b09e430e465d8c0a1972080c43902010d2625283488ad70df42b5452589ae1492237c64108dd150e047854286a318141a84051811e01421c3c08f070d1ffe047890a8f9f023c4644789811e243a30dc08f0c35186604786188c2f023c30b4615811e18523bcc08f1125024e304809282ff135c0bf472184e21de2376c6110f111b2611586ec800f07d400341bd852206f20e3c095038d13c611f86350d910f760c083dc849724cc278824a8c7b1a34390427783021cfa065c5ff11ed002e134800a812718f413b80930011027e0f9856704a6027c06547b78556195210ec00f0439095617c825504a602a40b3892e8b13089c3db4053923223f402944858836218a049c589090a024a3cbc8450cea21223c7c8870cea222a0bfc6010b1605fc2804363830e1e3a0f3c36303cd1e2e3cb878b0f9d1c1e10a82ce8c6b18d43ff44ef8b2219c2273c867083621ca10ec01100261c1a06dc0db007107c63018157043906de0f881ef036d0a2e227828b0182053e0a789d087b70f6c273409d89de054c04e443b889210ea3ffc21b0d350f5e48c891d07ae1b923e9c4170782182c3e947f785222a8a3f9c0090cc1156e007855a8fdf1814004866483cf0d9c273407183ce01c23f5c171014d1f9e21683f48eb31d64400842b10951f8e3ed881081b3036401c47df923a23f403988c70aba22c23edc26b04de1fea3ebc3c108fe190a307c2870c1d15ee007857a8fa711fc1fa474f80361c8c3a787268f8700f401c84128dd71bac41485f3105d1dd63ba87d310c91ebe2ec84ca8eb71d6c41142b794721a82114c229056e0bea087c10f081d1eae3d5877c81f3097407c82648f131ebc53284231099190e222843a8b7715842d340a3814600e2281c50310650a6e0f782ca83f707ec4388865083a20320fdc78910b6108c40041c7853a0a6c0fd81c6892318c43e1411f8246047a15cc6430b7508062488767112106d60da82b90401026e04d80388fa7179c42f417782ee06da3e7c845126620ca3e5c59f032e147231fc1830c7d1f1e44185f510691f0e155829c8f6f097c12e8039033612823d7c803083e1ffa3adc171106d12b6256875a89bf178426f822d00e91eae115822d041d1e5e499883312c220c23c7c27313191e2e4b088428eab089c3aa47898852106c401478584ea2632333c667110617b444847818bd6179c417468f857e08b434745ef8bde219c2fb88368bdf17c42f7882888d3107c20d884a821f043c234477d857e09623b3c5e90bca219a1b2c8f90ecd0cbe1b288850bea20da170c2e1065d1de611386ee8eeb17cc2f488828ee71e6c32847698ed21dc62f285f110691da644885eb106d1d862ea87608ecb1e6c3b28884814f17b405347659116157c44744918bca17bc432446d892222142f9886688d311a42eb846c8ec317640b2400d917e17a4006475b878e10323aac2bf0e5f09c4129470b907a0ebc41d46ad8c2a199e2f285e7110918fe305825285f70a1c17d4247898e091a248c5ed0bde217a1e6c2f11435013e32383cd009d05b6248816c8c3b084c16a460f80c20afc356419382f2064a2dec44108bd16de116822b0ebd161e0c182508a8b1034207832d01be128228dc51d0a3613442a2455789a214e428b45138212279a285c5b5119a12cc25884a086ff134431f408f86fe023c336437f811e0dfc337445f8c0e134429b855686ff183c07d859f0b3a12ac3a0411b895619ba047c0fb0c1e18e443986670c1e03ec437837f0cd2183c37e80fb1056191441e863910e60aac320886d0bae17342ea811b103209ac2de85ad0b6e14bc343856112a621ac04787490152244430e841708be14dc4268425095212ac42d873507f61474184832e88bf19a42ea851709561cd21bfc0fb0c1e19044368645107a18e443985d90bae173408d88190dfa20ac13585bd0ce216742cf874110de14bc34385610cea239c4358073011e200c3a480a9016a244442d861d137e105c51b884c81f727342eb85d901f60dbe33887550a26099207dc5d5096612c433481b5096612c41b781a101f61774118875f0a3903ee0d0826501f6102c15c436f8466003c0d0852a8693038421c89c113990b1616282b485d303840ecc27b04c5046e4b485d90692046c2c1866c823725a4118811b08be1c2c30782330e5e0d240cc886f0e3e2134296822f107a17642e9885b0ed216b40998587100609b44df87330e72246448e87130e3a1b2c0ec823d895619ca0ecc2e105d214b430787a90fba1dc42de85b90b5a16dc2c889e10a1628bc3ad886b06de25342ae81670a9e15342d2823d03b20dfa3adc55f117a0f941d585a506ff070c1bf86928693046c22f870b0c1e06644b485dd10de08c4119872f0e3e2134296885b05e21da42dc85b70056016428e886b10da16442ce859f0abe1d042c3880304da26fc39989190e2625f41a4854c8e3f14fc191889e8b0f09fc3b245818a7e16020eec63903b9117e0cc86fd0c1e20ac4b485dd046608c438f832b0a3a167c3aa858682371bf408d860f0e1620aa08dc60f0ec2099c13681990236200c00e89590eca1764378866c823706644ac845f04621d6c195811a8edf28441f1476b81c609922c0c59d0b011d860cc860f0ec21da43b586710cda))))) (q (q (q (ReplayFast.packedGroup 6 0x182c27d84f903120c44030421d8c16031c24683f8841f182c1138480841b182c1e283c3077e01d437681811449082e08f813703f607341e583c900ea175c2ed84a50826067c28e811b0de107661bb858c839b07ec09b8417036b1294206416187320e5a09bc1fb064e047e3ac880d10ca109c42b409f90ea148443c407792e2027c2c6407580ea01da03cc28513b60afc18a407780f201dc007411d82a6113c08240e390ca11d443d40ad864e1f2c285405987ee17441ff403d8d7e186a01bc2d105aa047c14d402d806e147c01e892b0a2e00b4304805911e609c4311818d102a0bdc071837e80b300dc28f803d005a14c4297805910ae0bdc1bf80e311e5016630488f6806f147c01e892b005a1a7c17b81cd046600dc071827d04bd00f6016851f0b9e175426d831f09a200dc01e89010d3e113433986270502277201ec02d0baa08f40074037806e148c3cf81990b021dac0074037911a22042948037103e003c0cc876a806f14a4293881f0b022152016c51f096e1754336401393a6217a008c4230f11003e20e821d0022004c007801b0e56007631c816c8037107410e8013001e004401e84d108ca14dc39181b50b22006c14a82b90dc6058402c87270c66098c00e855b041e15ec04780370dce1b6401684a10cea04dc2b080ad0d0a112c39c8731023a11d41b083a10e3a24c4396820d0b7623c433e820b0e82226c1db849d080a03540ec82f2883b0044007801300360a5401e816100b21c9c131801d0ab6083c2bd80370942179c30d8733123211844798a2684c712840b0826704c5009e0138664803b12840b0801c852b083c2bd80110026003c01e81610a3e148410e84d10a31026610d83b7021a034c0558a6f01321b42107c4a102c209f41314037852a1c8c13080370bfa105c0098011001e083c3a08421150e0bca107c3bf041d0a5613080370bfa105c4f44037882e0044009800f006e128439685510e82107417989430022003c00982610e5a15443a0841d052a0bca2a8c013082e003c008855084c3105c0098011001e09842a8c4a50f850e1e1d487a684c315ec008800f0026105c01b84a10e82108c17981530cb504de2f287890c2a099c0098011001e12841c38703026e09821c3c013001e0e1c2c48a26882710d419384128a5720dc33a88328a4b04bc24b437986e60de425f440b888a0c921cdc48913850cee113833a827f102c09f8396868b0e641cb813f0821039e2e485b304da08fa01dc02b0656066429c84d1073622cc295803b046225cc29280e6864b181c4b6432385721f8218fc4dd113e154403c857e862b18fc03042e786560c52003c0070cb905363008061056a265206bc44f01ad03c62e680f081af035c0208944828f0c7c19f40d7889e0a44020853f0326161c06b84a1064a05341a28343018a026c1c8830505ce24aa06bc53f052201040c9844f01ae051c03a89d1064603041a2834306e60afc38380608b0f065c10981ba859f084c167414d852201044e88345068605341b982b3857e161c03042378bb22612053c919014e05ac1d588fd098e0c4c39b81e7046e0acc372869506ba11f2460c4d10a6e13e245fc391073a130245dc2c10d3900e620780df007122e641f80731059120626885e083e312040f848b7831213ea393c013001e004439345a5841601b21c0c41f0c29023604683810b491dee29e877a8073003c01c40ad802602b21b1c60906c522ce0cc8556876b00d401883b50f5116060cc8580902b14b4297881490a31e7c44688b311011e7e3cf8a5910411966291888d1102149c42a45238cb2148c42b46598a4221421b4c83906d221021e3c4d10cb102b600780110e4e18b401e8161015a0f1c465821c916b131c31a419b833608c413240838c16020a459c529103d15f6003857c82f715040bd45538a6e13443bb4105852204121b8c3710aa509062f582409163137428b48a99116131c44245bf86460bb22cdc8330a4220ba2a8c4db09ba01da1c9c59b0ce10e3e222838e86e316fc2a842e389a20e4c17184f911260dc2428c52d10a1229e39986188a47148c44148a1911e1484442489f89b6137403a4447888e27a2040c08104c90b3648c88fd059a11c4189477b8bfe269a3abc839108a14c4409439987320e7428a44c9865a132201dc03b007a146201cc013002200e2232c75703690e5e28c84650a290e4e1cb83930a290e6e28b839b0a310a3e14788b8871b0e3426043718eee13e41b880608eef13fc0f984f88d271dec3da87e90d2510563bb87b10fca1a4a18bc37d0b1d00e601e80390829039e07384a085cf0d0c1738316830b061427d489581c224ea449c05d00b6163a43fc26304ba08cc0744723801e004c0088722837b08540c281bc87c302dc1f046ff88561bfa362c08f0d8900962f480248ed708cc3b5474f8c8211aa1a8c63b06a114ae119852a82db18040b6895501410f5e2fa83d689cb023c27243c7811e1d3a1acc08f06b1043e1e3810e87ab023c1ea42cd8b9e0b32093c443024d16261388588848f023c12346ff8a661bfa342c08f0d090036047800c88a7023c229444b811e112a201c08f0805212e04789ba8d5b023c356400b884e002a362c4250d89172e04785ca8d5709d43554025811e00922bcc21f0af102b604780ac9007023c51f46f5811e1bd216bc08f05ad) (ReplayFast.packedGroup 6 0x2104104884900aa0b0439e88430bb2131c12a400b87a6209412585350a7a14ec087870b0732002a087c24b0a7614d429e882508e210dc1ad8151109211d441f849f099212e4094836d06d6043a0a8c43707a617e40a88a01107e0ec4005424b849617e4121424b9092082623a82b9107d079619384ac83ab135403a40078542001c1a840ad82d602b41c441c5866607120e6c15304f60b520e2c63904ed06c6270883906d20be420c870d11d625fa0c6c84905721e320aec22d04b104de14d80b3083a065416c410d8c420604066410b8ba6173413e82770cda081412e40ad8b8217142e483d68123136c26e809a805b024401685d5111a042c32c80ad0f3d042e28f802d0122042c42b844d1119042e2eb85d5021310bc36d4091805a223431c88910c8222242b082b910f611b4315807701c6193c3a587430122222443283b10c561b0c22d834d06960d3c22e810d02161fc43de8783038a1c5444688910ac2147c2e685d5021219fc28986a103aa0ab4104859503ca22f40b38883129a13ec1bd858e82131fc43de878310ca0ec436181c50a3e17342ea8221099e096c2c885150a2e248c1c28957031e1cfc0b3815c8123024401640f186e215542ca8593056d024624c85d90bae0dba016c639112209cc15c887b0a3e11b401681a3026d00b6446863911221904444856104e601dc31582b901c6193c3a186c30e921b34432818d10f621c41db846d0f061ef43f885d9104214c442b802d106a092c155880d0122117422d810d02120d3c1a58a1904ce239c12f86f30de20dfa048c2b90932113c0a984bd09820ea424b852500b619c43ae82d2805b2234410853110ae18e44488641111209cc15c80e310ca063443d8871076e147c2eb85cd0baa03c40e6809105de23043bb8317005903c64468531031a18e42e686410a3e0b8c42b81b104e622342ec828707ba0a040c4860f061a230418b80f08363175c2ea83050b7d03c614388570c72224432088890ac201dc31582b901c6193c3a481b110ca21ec2eb835701e20afc1bb8200805b2234410853110ae18e44488641111209cc15c80e310ca063443d8871076e147c2eb85cd0baa0734021809105de1ddc2c78377068200b43348583029612fa016c02d11190d5e05480bb039a0d5a139c18d111a175c24088210a6216f442b418d911a12043cf413790ca17540c682370a32099c13f8273026e20341f78834886b175c2ea8327086a072a240c279046d11b6322884688cb11141fc832501791136298803b1041107621c89fa878b14240cf80cd0bc1029e2fa80a684ab17cc12a42cd8bda0b3217ac42505e90d161188894845708ac20e420d87920832192c3c3064908ce38f80be819b0f0c11940bf8462033203ac0bf00e902f605e8074817702ec03a4233878a01d2066c23300e9005e00b80cc8223005c0884015802a0442074c01501d10bd61d8847305ea212a092c48d11ea04941a24421818612341878058883b06040b244138f1a193a1ffc153089e12ea1fbc639018a00a4143865d0ace07e21e5c4bd098612a41b642a18cc212541504399950e0e5e2e68395866209da0d9c5fb03650e1619587a286c31efc1b0888a801720ec3fe88391026002c420407d80fa052c253837486c318cc43e435b8bae27321a2c74709790c7e1a68628824f17e422181270c490a3e50a882e83fb0e7409f412986ea017409484ea83df204413682670ff205260a982d505a207bc3ae81fd029219b213bc66f023609da0ffc639128e046c33684a903fe003a100c153089e130a0f1c0770bc6175c1f58664804f18ec0134077851e17a403b85f7106a078c10040cb85820a3203bc0cb08da178c02a807684ef12a400740198032135c13b422d845608b403a41e38eea178c18f82c705920ad40f1431f8c720c7a0f1c1e30e110a3e14787670c720a3c308877502da1d9a18fc69d0cc2162c0f143158b1622da17bc4a905ed0a3e432811900ee032c43240778bc611b43758639051e0a24160802900ee22ea065c535019600742f742f78956003a09cc13904c90bce3a489110c2d0a6e1e583c900e901de2478076852b12cc007428189a2253427d837b070905ee1e283c300ea17442ed830f02f508f6405842310dd083e26e819d1132145a106c4db0656072e1a2840c827f104409f840c83931bb4438880d0842215a0dac20b0c16072440681b5078a0f0c1df807514ca060442b8537144906d60e4880d09a2082c305841708be215c10e8a6504c6083c02f81890bb2072c0da83fb0a021f4c05f823c836b082c18481c9101a105c22f885714ca083c305821d04c6062402f84d10369072e20b820b041e1764305821d04c6062402f84d103950726268820b0c16105c10685370dda0efc107821d0bb2098c02f81890392072e26983090d1e01d40e5866284c7156439441c984c6105c105820d0a6e1bb41df820f09a2182c02f81890a020c240dac7ab00be176410583bf082e02fc1f980750cc607240da832d06da003c25389c1027212ea131c4170416083429b86ed077e083c2ec84d10c1613cc27a826307ea1f4c05f856b06fa08f60f5866300ea1d7c176840d072a0d6a106c4d10416182c20b820d08be1bb410785d9043a08f41588263017e1294206875f065a060438b894d00be0fcc27542638c160fe42be856a847b)) (q (ReplayFast.packedGroup 6 0xb7420b861103460794021820b0c160b7e1c3875483cb07943f085e50092019c0258065008e018c08c86930c5a03143ec84750fda14bc2b082f282831094215814085bb0b7419687f485bb1814160872e8427084c163c32d05b5084e1098119058e0b6e3fa82d18c0a284a163c04900ce012c032804700c61a4c2f286170e66246447e82c70597096415289c50fd90b1e02480670096019402380630d26182430584150f361f643d983d906250afe3cd852905e50a5e15f8489061601620b0c4d9041a0c9c1df85b5086a137c0b0422d8bca02240458322842714bc3f6417382e6185a0bac089011614bc0ba880302ce1ce427d871d13110846182880283ef09ac40141e184e61fc20bac52f100605ce46c8a0c82b31f7420d87d882ab108c20d81418fb203143e24121810a022c19b88db0f9d039e212841f05e21f62046c5a7011a1692071c5e5002209ac399861680f308b403c404f885202d420140378c8e0f040278467045a0d5403c4011872e004200dc46b003500461398003111a18c41558297006e004413382b911fa17c432482350ac219541ca847101c6175c2ec80e7101a054c1c7844505ee0fe416a82d10186084416540e784ce09a44c28820806f09cc001888d0572247447e8631055617c410d823f0152039c25281210caa15844448393006d048623888f501c5039e48e82ab0be2086c11f80a904e6000c44682b911fa18c407385610caa11c407183950bae0fe41fe844101da273c1ca85d505c2048405140ed8b3e19a42ce800f029612fc1bc836c81cf000c139801182322222001c00305ee1834008401b8c8219b408d8599003500de320846f0236003a008c00305ee247415585f1043618c447e803702e608fc05488c702ce27bc04782b904e6039c36386490f1e221c43b87b50ee601cc32983d106ce11c438082dd02821a5430382c7071e15e40aa88f510a60724372886d0a5a1e240ac87390e6219fc370893101d9000e48e82ab0be2086c31888fd006e05cc11f80a9118e059c4f7808f0572039c363864903ee1d3c3c7888710ee1ed43b980730ca60f4454b836708e21c0416e86830d321a5430382c70d4a1b040aa88f510a6296c00186e510da107c14e815902ea0044289803f0e720b7c16d831682e717c411a826704d609b40f7812f0cea194c0b982f704260b540a9874f101105ce13682b90c1a050623882dd071e2022097c119110d00de47e82ab0be2192411a8297029205cc133826b04da207c4058153039a00dc168861d042a050416582f70036028c0978391097d05ce15c85f1055623f40a488790efe023c07387130d8e2474318821b118e08fc0f0865508f211ec18e869513e205cc0eb881f11020a7422c83710b2222ca18ec2b910f211d443184710efe1ee40548167043617c41c186c711fa18c415581550dca133c263867f110202ac163880b02a611144ea83cb06e601620f0c08f0be20aac47e81490efe1ee415c8879123a231c10d823f0152059c1c1854701ce18c4324855d0ada1d940f086e5075a0edc1de83b110de218c252842d0c0e0b1c144866f02a6175440584fb0d96285c29c881e83c318c4267856f0d8e0e0c2a481e082ab115c1ae815509210786289829c82eb078435b817481cf0c743ec80e711561fc2073c04b008e0194033804900c6039c20a88fd065a01cc2b887ec864715c418640e786460c743ec8607123a23f431882ab0be2086c19283b70fba1fb433a865308e223d4054842d075a08fc073826b0f8a071c3e4432591fa0c941968072864b023c2f8863104361b94262831d0fb2157419984710c960c9418e87d90c0e247415585f10436231c11f87df02ce02a4177830f09f623d43ea851f0fba185c20f83398e721b8419c432584d609b43e487c5088a0c9405f8968862f1b8418b433391fa0cb4499431d91fa0c7449982730fe20cb633a87ec863b11d4191417589c605d2163c607061e11041fd80590bb611c41638500862f14cc19a42db85b6282a02dc05f00b6125a179c2f30c9d015e181805707f50c3630a830591ba16aa171c4d50175001e302863b000d0b7643b847510c10b4e1d4830d068d0b1e2ae8654857b136c26e807484f709a434341b78ba6177c1fa4195801e1c1c0ca81b6838f03840fe8433048a128c00741498cea271205cc27b0291000e05c8003038d03b618d82dd077203b419a42b789361274350417f83f20b1c0bf41d589ae07520bfc60b092a07e415a818902fe09642ee822d061214020bfc1f90312125415a860b07e614040bf81d485430ad41464137868a04da14ac3a10b260c741a6849b07150a26252840d071a0dd213ec59f05ed09ce13e83950bb21734311825d0de609ca10bc14b05a20b5415e821684e71434051425b838a223a12ac1c510e5092e322839480a7089c0294209876e127406a840483fb129c23140bd817a040a09dc4b10529044623d89ca81ff023c1db841f01fd028e17b8670802b028c09d80148147028c09d8110836710b4196840c8363107c41e410b8b9e248c19385d103fa12ba005c10b096a2114455883b00ee002c08c8395108617342eb85d902a220f40d88841031714d41214151894a0dba005c00b115620ea094c5fd088d043e0af818a8017002c2ff84b5001617fc1e98471107224841ef8289082e1dec38581b30eae) (ReplayFast.packedGroup 6 0x286a006c0510f92020c01d804700a21f2403c87cd001a1f54015831901120482024c15304f2113c2a0811d008227440de80dd05a60184095812d059e003c1d389dd07fd00ee01d87dd008e01443e484170846106c20f87c50fb21f54210817b0c0e15040de8262807700ec023c0790f9a17ac006808f00ce0194031804b008e012420a809b0ba6176411787d100ae02cc3e787330e6200443fa80550d26131c31a80bb139a1f7205dc3b7075e1f840f887d8816701443e4852704661f5202bc0790ba6177c05f8057082e08c402887c9016602ec3ee4057882e1f14214842b0fb21f54181879300ad02ee13c80e112720ba412282d88167105c05f85df0ba601443e482790846106c20f87c50fb21f540a9830301ee1e4c24480c8811302243f6409b80a225a43e4403b80a200ec3e4408b894606ca006c00d0f8a09b43e6807980a21d143e440198996028a006c07904ce01443e4800d0f9a17ac0a980190fda022430a87390e3a16a42c8861d0145022602887c90a5a1f54041c23312d100661338018801b003400cc1530fda19d43fa81ff05a9003602887c9026e089c00685db003202cc041844f0a7e01040c980bb05ca0bac1a140838fba01443e480e70fca022419d4019810605e4066400d80a21f2409b87dd044e026c059800d01ce1f94304808900320b8c19d408980a214e43e4400d80a21f24113809b016602a409b87dd0fb20ebc03b80c10c2a003439982ef11c22694238853f0092012c031806500ce011c02887c9089e010408184150112022c1a387ed07520c34116855d0abe1fd43f7863b0fd1040e2a0860905a6061c34484fc818301443e487ed0a421f9411b816281671f6402887c9026e1f74033806500c6012c023804906c6105407380c10f0a18143fa80b30a421fb2073c7d900ee1f54293838105f20ce2060c18302f2113c020828b0206018406780d907520c041a3833f0a3e0c642e5409b818a182c04181830df101e620b80510f92026c3ee80790faa039c21584250f8a071c3ec407981361f7402887c9018201e43e28101808219da03cc09b082e01443e4826d08521f343ec807905e2182c48940c181361f7420b861100a21f241e4832103fa225c20687c5094609b413084830f99026e20b826700a21f24211841b083e1f143ec87d50082054c08e810701860374080809b018215640ca83a7028d026e080809b032204a403083a90a7e0d1a094c21502ed0406185830300c2026c10a819102ed03de05f8303036d03060a980510f92010408380c30182032602887c900c2085416a40c187520802049c29705f5021e11380c8810b02d4213894a80a31fb404987cd01ee1fc42f5808500a21764024806700960194023806302321a4c2978087018205b43fa40f781261f3404280510ba60124033804b00ca011c03181190d2603dc3f6818b010d03de02885d30fda14c425a87d48127089c028408580a2078413582270f990146024806700960194023806302321a4c0d1805102ce021420a84c704e61fc429487ed0abe2294387868d141a09bc05c87c4810b078404281010fd9021604287d50a6613440288167012605cc03b85e50bd61fd43e6810d03b9024e028809309a2099c135826f0f9a1f140c4818111e61bcc473860f01b2003c1a9830706521684176408580a203dc29b809302ce021412187f0810b1fb429b84d10a5e040404480850a3214540c78591035218f42d440f780a2059c19387dd0fda04a43ec82730fe214bc08085430e721af407b4129828204a43f84141847615743f6805102ce0224045852f01ee1aec38d85ab020319d400e87f481ef02240428a0d0352099c0c7825c812717ec30086090fe21fd408087cc80a30124033804b00ca011c03181190d2601443e682730fe209ac2f5809301ee1fd2080c04900ce012c032804700c60464349826b0bd603de3f680c18112022c29785610cea0842049c2730fe201443e687ed04d60124033804b00ca011c03181190d2614bc00e808780ce0194031804b008e012420a8a4f12521182028c1e1010e1fd419680490096018c0328067008e024c20a8529010e1fd402880b3845a1fb2049c0870fea1794028804900ce012c032804700c6046434984d10c120cb4049828104ce05d43f640938bca0224045851f0fda15841864087816602a40288085010e181406082c104a60a1c3e280f70d522454470873b01de1f9426880930fc2040403b87d90c360ec428f876e8203031c0bf82a081df179c294861a8183181413382c104a502ce16d82c701661f1413780510092019c0258065008e018c08c8693010a021c2f287890e661cec48c891501ee0304304860b082a1e6c15f87d90a52131c1ed40c18f121ccc47e85e50092019c0258065008e018c165869281670144024806700960194023806302321a4c14386ef04ae09443fa85e30c120a9420a8529065a185447f873680a30144133826f0f8a02cc12b81010c160562059c1550d561f72028c6110092019c0258065008e018c0448085010e084c05481550fba0b740a087d503ca1fd406084150a52014439c873b0d7a24540d680b30f8a082c07780cf119902ce0c7815501661f72060c60509a206d429b80c1062a053215fc5e50092019c0258065008e018c349862d057e10520f2c21302aa1f740a087d5064e))) (q (q (ReplayFast.packedGroup 6 0x24021c7c702da1da2004c0770196002426e84db00ea1c82004c227019601dc2f185e1019a010c070800904b219340f1806103d6198a070c0770bc61784066819f00ee178c2f080cd0086083c06581650cba01dc02f858503a20aec089404381c201dc2f185e1077e0f0c06680cb02f2057c0be867903f2039c02c80c5018e093c021806103c60ddc1a340e7888201da070c0770bc617841df83c3019a032c1f480e102be19e418587f281c301dc1f682d10197199c268822700ee178c2f080cd01c20fb40c083110ef9011e03b817f008e032a014c0290c221bf43b440e180ee178c06bc5db019a060427f40a180ee178c2ed866b0199011e03b817f056a0b24023402980ee044c01482c50c7201dc2f187090cbe124c0504047856a01dc2f1810d018e011a014c077091600a43c040cb80ee1fbc1888077021a05fc2f183fd03aa1404127828c808f011c27b83fc819310b443940478c1219340638046811b201c211886a801b018c01d40038006003404640c18006003415b40bf801a000c07840bb801a000c18f40b3801a000c50b40a78006003453e409d801a000c053409b80060034289409380060d72044c003076501e60068a3280db000c3404067800619ea032c0030cfd018e00183f080af000c006889a80ab000c00686a080a70034001806c809b00340264045801a1a5201ec00d0cf900ee0068690806f000c112403580aa0632019c48510dd00c603b80311032200c437403180ee0bf430b88170a5e218a017c4a50979000e018802f04e61ef4001879104de02ca001c031044e000c01b8449018a024a018c02f006e09cc3de879904d6020c3ca402f80ae1cc449887390d7a1ccc47e803704e61ef401e87c10bca000c0478033005e00c401a844100761e5402984d10c0e08ec1878537008a117c520855d09fe0eb43d68167080e18bc0d581a50c26108c32882070f220a94552405380761e5402b87390d7a000c13987bd006600bc3d8809b0a521e640d5860b02ce0194033806300a6177c3c880c5050e095a032c7b1007a1f042b887b880c7015c39c86bd00761e5404d87990e6623f401b82730f7a00f43e085e50006014c3c8843b04521f5c238841280a700ec3ca87b100ae1ce435e802f006609cc3de8529035605bc0b3800301361e643058037088203ac02180530f520c9c16f4053801a015c39d89150e66246413987bd007a1f042f2800307a6023c01780310ea2108c03180f501e617042e283b7022a0bcc0f3847c807700dc001844100ae1cec48a873112621ccc01e87c104e61ef4047802f006200d429f87b90cea00ec3d885710a42014c3cc80d7050a1e44044821d00ca1ea4211840901ea03cc24c814301520e6c15940658006182c01b8441007a1f04193816103960b343da403b806e00ec0014057806e09cc3de803d0f82179400180650f7219d4290861900ae1ec2032c2730f7a00f43e085e500ca185a034c0110e65014e13987bd007a1f042f280bb0c2d00de3d082730f7a00f43e085e50006023c0178031006a1ee433a852d017e1ea420f83810e661ce4398873b11fa24743708931122a0cd419b840708120bbc1cf83a30b820eb42e483b709321eb423f809d088a1e4403487990c161b5c05486ff01e61e5413388e3006e1ec402987b480d3003401e87c104e61ef433a802f00d200c43a883d104da272403c80f4813b000c23f83f50182016404e84ba8183000c30582730f7a14b4017803507ea190c177879108560cd205fc00300fb10b447884a500fa1bea05dc733002226f43ce408b877e022a022c00305e21ea42688537021100f600e80030c06122c022803d0e1101163d882730f7a14843dc403d8aba000c301848b02ae1e7405d8799043600f43ca81f10f5a0a4c3da82730f7a1ec42f380bf0e660304064837b008a07cc2c640c98332000c0db8958808b00f43ca80030c061ec424582930f6a07c43d6863301761e640ab879d0436157413c8199098e09cc3de85e7011e0bbc1bd8a53014216341db8661042a1ea42ea87f70089030600182730f7a105c222861b04da1e4205fc4c70c6609cc3de85e70006023c48c86e50f660eb41db82ef0fce1ea205dc03d01671d143ca403d8006180c24581570f3a1ec414987b5098e02cc3c8803d00521e6201ec2730f7a09bc3d885290bce000c019802f043605c404d803d0d72105c21182f108a902ce3d882730f7a14a400186030916055c3ce82930f6a131c0f887ad0c66179c047844501661e64135821b02e2026c51886b88167000c245844502a6130c14980cb018a0a1c2b381d881371ec413987bd0a52294202bc30f00ad022600182730f7a00c401a83ad05e2108c22840798d06290a001c00301f61ea2025c4a50872103c02580db0b3e065c458400388021e9413987bd011e106c1da86b50e76000c17e806784e61ef41ca86390f82019633a87b880071e94133840104e61ef4047841b076a1bdc1ca85d90c721914379896904be1f043ce82f70df6000c10b879880c7186c0e78a4a80af105c29b80570f52106c3d286070b7a25340bd80cd0f2a06043dc81f70f31015e29b84d1064e248c0858519067a25340af8391053604fa02ac78d0c6e21f2028c469109a109442d404b82761512006c00d03c1011e0bf83fd06220c24004815c807705ec22f402b82f6) (ReplayFast.packedGroup 6 0x24c4147803d0412002404040159066005400e810b000e029401b882b00aa185430d810d04ce18e455081ff04ee046c0e6820510fd015605284230ff6054c05c861d003209da01bc10b000e029434589cd0692043424087e30c2d00ae00a810d106e1ccc47e8007079e02943b1801b022a2584157847108ea11e401d803d1052181c0158037069223c447a805d14bd00de39c801b002a20dc08683950bb20294413852d0ac21cc4498871d011e20ac1db841f12d202e440887fb0007082400480028057028422081a70056175c06680b904ee046c074819a802b18e40b68639006e049c412866d0cde0e744848015027a003a01bc037023220c201bc9470c7219b41ce8591093217242e382190b8620bc08587330e261b5448c873b0e62001c052808f0ec6006c2af854f07ca13a40df815b03ae0d341a7803706be1174412822301020a640e18065022e015409a8133019e15d2093c01b0c6e1ccc00380a5011e046414786e5076e1a2c4154019882e17643d788e7001e054c45f8018824b086c27841238e8601ca002c6330009048632480350de9001600f8004813b18b404e40278c66009a076c0ed072901ee03d821680b718b402d40478892011a08fc5e505e5036606c878a804b09bc0124075803e01d2059c0210165029e01180a681431004050405f8892017a08ac5e50291044e1e1840a811b023404a4013802602ba087c3650195043629580a48217166c05241099142030a081c4e7018503f63cb800a81f71e3c06340f983de035a038c27300e103de1398850805b09cc01640f584e61962078c273039103be139811e81d709cc29140e784e61e7a072c2730ccd038613981fa81b309cc3b840d784e62082065c2730f05031e1398888818b09cc44640c384e6224205dc27310ad02de1398870815f09cc43240a584e620d204bc27310190256139888280ff108c407406980d2185a00ac07b00fe08bc32282b9133215d41018014806b00d415c8360806b165c15c8999006900de04b834f069600da021c8330086221a00dc2b90035009e2a780270a99002e0058846801b0d3c1a5800c80b715bc156844a804b10ac4a44015845e0a7c00a82a28037009413e801a804b21e400d827310f61bf441685eb0b3a167c1ca8597001e18ac2eb8639118621dc0a5887d043600441558561004a19d430f8733089602a43bc88030c2e105c43a881b0a3e12f41ba80af086a016c04a401b803621e204fc0ef0a5205c44d0401b80362a8443e401b803621dc2b0827310f619d437e882d0bd6028c04f873311fa266445c409f84e621ec33a8025013e200c0cb881a813f09cc43d88790cea200c30b881b0aae027a030c06d028901362ec87250662046c2ce800e804b0094139887b044e013413789691035013640282c3004b20b4012827310f609b4402826b1036099c05b81530e66013430e82f6809b0294139887b0bca02ec434827310f60664026884f017a21e2026c44502a6010429f805f0736013403040bd8a5a0e0205dc445077e071a012c85d04e621ec135881b014a21e405d8733004a020c42740bb84ce09cc43d826b103602de00889b9107d0296139887b0cea21e204ac27310f621a43c482fd082e107c42e884f0ab200aa036c06d0d65006e320801a80b316f404a84410c0e0c3c2a9855900b102560bd8607061e154c29b894d012a043c2ef80f90a6e134451d817b0c0e0c3c2a9894d012a043c27683eb019a175c052812b0cc2165c44940958c120c3c06b405d80ba10b409240818c661b941118080801303f42ca8056800b117422d8095069e0d2c0594001800a0004004402f8872054c01740af8c0e28da050c42f0799024641880b51011005e00b80da8013002417f4037813600da040c7110d3615342a7822100ef0d3c1a581c100190056091801480eb02bc05b800c80e31e043e3405f81860a440a74047808209fc023806103be0c0c026819101b202f2026c1b903da06ea023c30b074a0d1a021c75311be1faa014c07f0b3e0f1a003c273000e18e43b440278386070405d4009809a1b72003c0090052001c0214009801214d4003832f024e01da003c077000e110c0038077004e011c1f38720808f01dc2f18047057a089c2f040478e42009e33381630cce001c03b80cd07ce09c436440078142001c1fb8076800f0384004802900ee178c0038871077e009c208822701ca1782013c5070195001e05085e3000e0aec330848b00ed001e050840100ee122c3a280a1044e002403b85e3078a009c132825d008e01ec09c800700be176c0668165049a09240be8059114604c4141405f80ee178c2f0809107f1011e03b85e301d21444066807507f1009e1138080800f011c038822700ee178c0038259018e009c03081eb03c622b42f084dd03a5009e03b85e300be124c01381d0800f001c0f440a181c200a403b85e30cce031440681b501d6177c06681810142039c3be40a1805201dc1df88710cce03342ef80090a6e215c29c8821007e13442f180a9018e0fb4050855d056222241e2822b037e03d4078826704b903d6067826481e316cc2d885ad0b5e03cc35486a70e2624c42a784070b220c6428d40eb81c2058c33340c581c2199c062807681cf01dc188805906fa0282062c0c502c609d436480cc81c3178c48f40cb8b6e1782004c2730052)) (q (ReplayFast.packedGroup 6 0x1cc439d84cd099e2474389871d1262245404e801f13e202e402182090d96008c0558063001a00ec2a58a2e80430e54322800300320054009811900be096c035800f09c2175c00d808f000e129444e803900fa14b4020861700fe0ec417a84250e66247404e801f13e2000403a8043080611c40174003801e0e5432280150232006c0038003007a008401a87330c3200c40248050806b23f401a847501b1008600380e10c32026c39982ab004200d201ec003072a19142eb80150232006c252889d009600f40a98439051100f604880ef0ac2114c41d8021809e1ff2001c00f072a19142eb80150232006c047800700b2012c03e8069076e027402a861700421ccc39c873111fa2474008871d126201e404580d9021e024c0238813007a00ec2388561011a000c3fe408d872a175c1c7808d02260bdc0ce8028813b01344b4406f81f20282034c84d107a14b4034404b800e211442a80110e66186430b841f0856147c02a886f101601bc0254017894a054c21c8017013a0a2200bc059002d02761ba88bf0cad013e1d8804e802f0a440a9801701bd016e3ed805b0149026e00388a711fa2a5c01a409190c22024214884310c2024421f404f88ea013a01ac0351051024e0d88838811b181c23240358082004441d400d806a0032045c0350221022601a80fe810b071407e4083838a03ea03fc03506b101e601a83d080ef00d43514071838a163a035c1c50f0d017e0e2888a808707144074041838a219a01cc1c510b1009601a8654803f07144114019838a2122009c1c504360332007c1c50032003c44286751101003e08c81c5006a005400d801901ca003c33a801301f60e5426385d70c8a211410d80110e66020c07a88550f9e10ac07f84171016007c4374013838a00640078675103e03dc1ca80430c8a03f2007c035038a005400d8019011e004c0728787115200e44478765021200941ca87cf0bae191420b80fd0436003c42c80ff085621cc407801f82a60a22007c1c5002614fc02f800f003d00e60e2888b1152005400d8019011e004c07288230eb6223c3b28461013e0e54382870f082e17342eb86450da603f410d863504820edc054887307f60fe4252805f09120b9c206401f80fe21ca00cc1c5003e005400980e5110200e402087330c2e03ac02f801880830714442801100f100e60e2888501ce20740718078803f0054047801307a6010429087790e66246448e801f0072004404e8119008f092c4214039808214843bc87331232247400f8015011e004c023806b023200960e287330d8e247448c801b01ca22a444584e90756059c0b58025075a17241db83bb012621cc06484a5011623c402f840d10b201dc02280cd006a071419584a50036026c15486cb053a203c0df804b0072036c282850f0ec100960e28025111501ae0e281190ec9011e0e280151046118408c888a8083071412d80150036023c00980e5008e03d4020805f10de0edc08c824b108a0234091405f894a16d2023c015011e0f4c30b87331232247400f809d025d010608c879a804b1cc431a80cc804300d42bb8479023d00660e280e50c2e01c428f80f5001f004c148805f023a01042c380dd008e003a009c1c50026031405280950186046402680c7049625a400580d7017209ec04b4013838a0084433885f1052218c33a8013004a01ac067826b0dd2004439986ad00320e52012c1c510ce20a433a876d011e1de4399809d02322182010c021038a22144408675003611d400a839502320134322876501b21d24488806d038a00d444288810cea047c17e802510d5008600a804d004201b61338985019d00860e2803502321d941ca864500360ec400a808f01ca008407e80fb0436131c1ea86970d3601b445787430e621d3404284750f6d02160e2810910b2208c40787cf0202040a010c1c5072a191408c801b0762005404780e5004211d409080d9011a1d0a010c1c501ca0424010888a8103086c040407984962102010c1c50036185c39980210852040c1a4880e806b071401a406d885202d42724001843602d421483b105ae186c23b84730e661cec470891d070624541f189f1048201e405986b1149a00040688145010901ae400826d10510176431842510a90036031800d00ba02fa012c51f086a03d2011c03f004a03cc0a280d300d90086470806b119e18cc48c802107562384263808f015a0224372821f014e0f8c11c8246804315a4074401f8046007c01084310ec503a61d5803a80d70ec423b83e0804f01ac2ca8026811b211445a888680ef15cc4c8407180e201dc3bc808d0c3101de419880b047a1ffa00ec6330a8e0074065854d00ee153a06fc43d0082121c0824039887204ec01c401781d210f4020810501be041c007801702560b3a06fc0df020b10f408240f9842a07d43fb40e9808215041d3844f13a227744e3406f8872083200bc06f002d033e11a826b01f103361258848806f0714061401d806e00ac00e80c280eb133426780748143134429c81848103092c005405d8aca158c01d405b84d2025a02ac815103e14cc42a4037818e03142af80948057031c2b080c4802b001c052808f0ec6006c08c88310c6620cc00a8837021a092c2818825009a0e544b485d7017220440a887fb0a5e1f6c4158617023e0edc02a87330e6200ac23c847b00b6) (q (ReplayFast.packedGroup 5 0x60008003009a25a406b80b900b5000e00080a5006e001c00d8119072a00ac04085d50b9a191400582ab001e000c0578475004a1d2436688c7047e059c05a8097000a14e403784fb129a0dec038400580020e5400180af014a046404080370c8a002c15580070056006c23a80250e921b3411f80b50172025a001c00f000200dc05283950c8a002c15581190102031c015804d0036001c02c807d016e0edc00185b912d2035c05c80970132002401287490e961d0c36687150d86231c11f89c9000a05a424c84ef0039002600083950c8a002c00d800f00b201f405b8007014a00dc1558003009a25a405c809701e2035c2dc80bb00221aa42eb85cd02320204063802b018a032c238847b001202a41fe830901da0052004c03f047e03cc4a586cf0da603540a28715052a1abc01380528007006c000800f00b201f405b83b7006e02941ca86450016004437b82ab02320204063802b009a03140658007001200943a4874b0e861b3403b87150d86231c11f84cd099e02a4009809700060264058896900ca035c1538005001a070c0604013872a175c2e686f900de02e2004c01b0002003c02c807d016e0edc05d8037014a0e54322800b00221bdc36f86b90d520aac2eb85cd02320204063802b009a0314065800708e211ec23c808d012e03c40018099001225a406b8531007e004c05483fd05de28b43dd831b0b4602cc0d74015814606840144013824a252c26684cf00c1002601b80a500221c6437b80c50196001c01680730e921b3403b88c7099a133c0338063001200ec0ed85ba801f000401b80a5072a19140058119018e013406280950d0e25a406b4003816e025c078820880030054026806d072a191400a81190036023c003800f09c2000c0418085002601ac12d80170082027400040178026096c0358015072a1914001808504360464041800f0036023c0038059007201f429682550112107c26684cf0c361ccc39c87310e76247438986e11262245404e801f13e202e4021803f04121b2c01180ab00ca019c006804503860e8c5148056802700541ca86450006021400d86750026005c431803307de202c04e80b8802f000c33a801310de0e543228085002a0044399800f009a001c02c8855083e186c4b4805480270e543228003010a005400887330cea003c2eb801b094a227403e885510c6017436283ef103e005c4054003801e13841ca8645009a005408c801b011e001c001806b04b6017c00c8013008225a4000c0b9003e010c29780008027000c0108255072a191400c80150026046402f825b00d6003c00d808f000e016401c852d017a107c04487330e72) (ReplayFast.packedGroup 0 0x268969000209c4043807b0e69))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368193 : (runProg 6 (evenMask 217) (s2368193,get4 s2368193 0) p2368193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h91 h96 h112 h115 h120 h127
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u95 := (R u127 (R u96 (R u91 Z1567 91) 96) 127)
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368193 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1148 71),Z2170,(R u121 Z2977 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4149 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1410 91),(R u112 Z2358 112),Z3323⟩,⟨Z576,Z1720,Z2592,Z3756⟩,⟨Z880,(R u7 Z1965 7),Z2785,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4045,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1234 57),Z2232,(R (R Z3099 u123 123) u128 128)⟩,⟨(R u65 Z403 65),(R Z1477 u95 95),(R u127 (R u112 Z2411 112) 127),Z3385⟩,⟨(R u70 Z664 70),Z1774,Z2658,Z3832⟩,⟨(R u115 (R u91 Z942 91) 115),Z2017,Z2875,Z3955⟩⟩,⟨⟨⟨Z187,Z4083,Z187,Z187⟩,Z1293,(R u112 Z2260 112),(R u127 (R u121 Z3142 121) 127)⟩,⟨Z459,(R u96 Z1520 96),(R (R u112 Z2486 112) u128 128),Z3524⟩,⟨(R Z735 u95 95),Z1848,Z2689,Z3868⟩,⟨Z1013,(R u121 Z2096 121),(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4118,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u91 Z1372 91) u123 123),Z2303,(R Z3207 u128 128)⟩,⟨(R u91 Z510 91),(R u65 Z1670 65),Z2541,Z3656⟩,⟨(R u65 Z824 65),(R u6 Z1920 6),Z2755,Z3906⟩,⟨(R u6 Z1076 6),Z2140,(R (R u121 Z2945 121) u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1167,Z2195,(R u121 Z2981 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4159,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1414 96),(R u112 Z2366 112),Z3335⟩,⟨Z590,Z1727,(R u115 Z2624 115),Z3778⟩,⟨Z889,(R u7 Z1978 7),Z2796,Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1249 121),Z2239,(R (R Z3103 u123 123) u128 128)⟩,⟨Z421,Z1487,(R u127 (R u112 Z2416 112) 127),Z3433⟩,⟨(R u70 Z674 70),(R u115 Z1784 115),Z2662,Z3839⟩,⟨Z974,(R u112 Z2048 112),Z2884,Z3959⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4088,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1306,Z2264,Z3158⟩,⟨Z468,Z1526,(R u57 Z2496 57),Z3563⟩,⟨(R u112 Z772 112),Z1852,Z2707,Z3876⟩,⟨Z1031,(R u121 Z2104 121),(R u57 Z2928 57),Z3981⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4123,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1389,Z2324,(R u127 Z3251 127)⟩,⟨Z522,(R u65 Z1679 65),Z2563,Z3707⟩,⟨Z847,Z1926,Z2759,Z3912⟩,⟨(R u70 Z1091 70),Z2148,(R u57 Z2949 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1191 96),(R Z2220 u123 123),Z3052⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4165,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1418 96),(R u112 Z2371 112),Z3372⟩,⟨(R Z628 u69 69),Z1736,(R u115 Z2636 115),Z3801⟩,⟨(R u91 Z926 91),(R u71 Z1994 71),Z2806,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 (R u91 Z1257 91) 121),Z2252,(R u57 Z3112 57)⟩,⟨Z433,Z1499,(R u127 Z2425 127),Z3470⟩,⟨Z682,Z1799,Z2666,Z3858⟩,⟨Z979,(R u57 Z2070 57),(R u57 Z2916 57),Z3965⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4106,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1316,(R u112 Z2268 112),Z3180⟩,⟨Z475,(R (R u96 (R Z1636 u95 95) 96) u128 128),(R u121 (R u115 Z2516 115) 121),Z3569⟩,⟨(R u112 (R u96 Z781 96) 112),(R Z1875 u5 5),Z2723,Z3895⟩,⟨(R Z1054 u69 69),Z2112,(R u121 Z2933 121),Z3987⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4129,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 (R u91 Z1402 91) 96),Z2329,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨Z550,Z1696,Z2567,Z3713⟩,⟨Z860,(R u70 Z1941 70),Z2764,Z3919⟩,⟨(R u70 Z1100 70),Z2155,(R u57 Z2953 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1216,Z2225,Z3075⟩,⟨Z391,Z1439,Z2382,Z3378⟩,⟨(R u6 Z650 6),Z1746,(R (R u115 Z2644 115) u123 123),Z3827⟩,⟨(R u115 (R u91 Z933 91) 115),(R u71 Z2002 71),(R u127 Z2846 127),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1277,(R u112 Z2256 112),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z443,(R u96 Z1511 96),(R (R u112 Z2482 112) u128 128),Z3509⟩,⟨(R u71 Z717 71),Z1825,(R u115 Z2677 115),Z3862⟩,⟨Z1001,(R u57 Z2078 57),(R u57 Z2920 57),(R Z3971 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4111,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1320,Z2285,Z3202⟩,⟨(R u91 Z503 91),(R u1 Z1644 1),(R u121 (R u115 Z2525 115) 121),Z3613⟩,⟨(R u1 Z802 1),(R Z1901 u69 69),Z2747,Z3900⟩,⟨(R u6 Z1065 6),Z2128,(R u121 Z2941 121),Z3993⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4136 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u91 Z1406 91) 96),Z2337,Z3318⟩,⟨Z556,Z1707,Z2588,Z3722⟩,⟨Z873,(R u70 Z1949 70),Z2768,Z3926⟩,⟨(R u7 Z1116 7),Z2166,(R u121 Z2973 121),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1152 71),Z2191,(R u121 Z2978 121)⟩,⟨⟨Z315,Z4150,Z315,Z315⟩,(R u91 Z1411 91),Z2361,Z3327⟩,⟨Z577,Z1721,Z2593,Z3763⟩,⟨Z882,(R u7 Z1967 7),Z2786,Z3933⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4046,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1235 57),Z2233,(R (R Z3100 u123 123) u128 128)⟩,⟨(R u65 Z405 65),(R Z1480 u95 95),(R u112 Z2413 112),Z3408⟩,⟨(R u70 Z667 70),(R u115 Z1775 115),Z2659,Z3833⟩,⟨Z951,Z2023,Z2879,Z3956⟩⟩,⟨⟨⟨Z188,Z4085,Z188,Z188⟩,Z1295,(R u112 Z2261 112),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z460,(R u96 Z1522 96),(R (R u112 Z2487 112) u128 128),Z3531⟩,⟨Z739,Z1849,Z2693,Z3873⟩,⟨Z1019,(R u121 Z2098 121),(R u57 Z2925 57),Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4119 u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2306,(R Z3208 u128 128)⟩,⟨(R u91 Z512 91),(R u65 Z1673 65),Z2548,Z3665⟩,⟨(R u65 Z826 65),(R u6 Z1923 6),Z2756,Z3907⟩,⟨(R u6 Z1077 6),Z2141,Z2946,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1170,Z2214,(R u121 Z2982 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4160,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1415,(R u112 Z2367 112),Z3337⟩,⟨Z596,Z1730,(R u115 Z2626 115),Z3780⟩,⟨Z892,Z1979,Z2797,Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4053,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1251 121),Z2243,Z3105⟩,⟨Z424,Z1488,(R u127 (R u112 Z2418 112) 127),Z3437⟩,⟨(R u70 Z676 70),(R u115 Z1786 115),Z2663,Z3840⟩,⟨Z975,(R Z2060 u120 120),Z2885,Z3960⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4102,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1307,Z2265,Z3172⟩,⟨Z469,Z1532,(R u57 Z2497 57),Z3564⟩,⟨(R u112 (R u96 Z775 96) 112),Z1860,Z2713,Z3877⟩,⟨Z1037,(R u121 Z2106 121),(R u57 Z2929 57),Z3982⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4125,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1390,Z2325,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z527,(R u65 Z1681 65),Z2564,Z3708⟩,⟨Z854,(R u70 Z1935 70),Z2760,Z3916⟩,⟨(R u70 Z1093 70),Z2150,(R u57 Z2950 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1194 96),(R Z2221 u123 123),Z3069⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1419 96),Z2372,Z3373⟩,⟨(R u6 Z641 6),Z1741,(R u115 Z2639 115),Z3803⟩,⟨(R u115 Z928 115),(R u71 Z1997 71),Z2809,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 (R u91 Z1258 91) 121),Z2253,(R u57 Z3122 57)⟩,⟨Z434,Z1500,(R u127 Z2427 127),Z3472⟩,⟨Z686,Z1812,Z2667,Z3859⟩,⟨Z984,(R u57 Z2072 57),(R u57 Z2917 57),Z3966⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4108,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1317,Z2269,Z3181⟩,⟨Z478,(R (R u96 (R Z1637 u95 95) 96) u128 128),(R u121 Z2519 121),Z3570⟩,⟨(R u112 (R u96 Z784 96) 112),Z1879,Z2724,Z3896⟩,⟨(R Z1056 u69 69),Z2117,(R u121 Z2934 121),Z3988⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4130,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1403 91),Z2334,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨Z551,Z1701,Z2579,Z3715⟩,⟨Z863,(R u70 Z1944 70),Z2765,Z3920⟩,⟨(R u70 Z1102 70),Z2161,(R u57 Z2954 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1223 57),Z2226,Z3076⟩,⟨(R u65 Z396 65),Z1451,Z2393,Z3380⟩,⟨(R u6 Z651 6),Z1748,(R (R u115 Z2645 115) u123 123),Z3828⟩,⟨(R u91 Z935 91),(R u71 Z2003 71),(R u127 Z2847 127),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1290,Z2257,(R u121 Z3136 121)⟩,⟨Z450,Z1514,(R u112 Z2483 112),Z3510⟩,⟨(R u71 Z723 71),Z1837,(R u115 Z2681 115),Z3863⟩,⟨Z1002,(R u57 Z2081 57),(R u57 Z2921 57),(R Z3972 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4113,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1321,Z2297,Z3204⟩,⟨Z504,(R u1 Z1649 1),(R u121 (R u115 Z2528 115) 121),Z3635⟩,⟨(R u1 Z809 1),(R Z1902 u69 69),Z2748,Z3901⟩,⟨(R u6 Z1069 6),Z2135,(R u121 Z2942 121),Z3994⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4137,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 (R u91 Z1407 91) 96),Z2339,Z3319⟩,⟨Z560,Z1710,Z2589,Z3733⟩,⟨Z875,(R u70 Z1950 70),Z2770,Z3929⟩,⟨(R u7 Z1124 7),Z2167,(R u121 Z2974 121),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),Z2193,(R u121 Z2979 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4151,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1412 96),Z2363,Z3331⟩,⟨Z578,Z1722,(R u115 Z2621 115),Z3775⟩,⟨Z884,(R u7 Z1973 7),Z2787,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4049,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1237 u27 27),Z2237,(R (R Z3101 u123 123) u128 128)⟩,⟨(R u65 Z409 65),Z1481,(R u127 (R u112 Z2414 112) 127),Z3417⟩,⟨(R u70 Z670 70),(R u115 Z1778 115),Z2660,Z3835⟩,⟨Z972,Z2038,Z2880,Z3957⟩⟩,⟨⟨⟨Z189,(R Z4086 u120 120),Z189,Z189⟩,Z1296,(R u112 Z2262 112),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z463,(R u96 Z1523 96),Z2488,Z3546⟩,⟨(R (R Z763 u32 32) u48 48),Z1850,(R Z2699 u120 120),Z3874⟩,⟨Z1022,(R u121 Z2100 121),(R u57 Z2926 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4120,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R u91 Z1374 91) u95 95) u123 123),Z2311,Z3209⟩,⟨(R u91 Z516 91),(R u65 Z1675 65),Z2557,Z3675⟩,⟨Z840,(R u6 Z1924 6),Z2757,Z3908⟩,⟨Z1079,Z2143,(R u57 Z2947 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1176,(R Z2217 u123 123),Z2998⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4162 u120 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1416,(R u112 Z2368 112),Z3339⟩,⟨Z599,Z1731,(R u115 Z2627 115),Z3782⟩,⟨Z894,(R u71 Z1991 71),(R Z2802 u120 120),Z3941⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,(R u121 Z1252 121),(R u112 Z2250 112),(R u57 Z3110 57)⟩,⟨Z425,Z1490,(R u127 Z2420 127),Z3465⟩,⟨(R u70 Z677 70),(R u115 Z1789 115),Z2664,Z3841⟩,⟨Z976,Z2064,(R u57 Z2914 57),Z3961⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4103,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1309,(R u112 Z2266 112),Z3178⟩,⟨Z472,(R u96 Z1625 96),(R u57 Z2505 57),Z3566⟩,⟨(R u96 Z777 96),Z1866,Z2721,Z3878⟩,⟨Z1048,(R u121 Z2107 121),(R u121 Z2931 121),Z3983⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4127,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1391,Z2326,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨Z529,Z1687,Z2565,Z3710⟩,⟨Z856,(R u70 Z1938 70),Z2761,Z3917⟩,⟨(R u70 Z1095 70),Z2152,(R u57 Z2951 57),(R Z4007 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1200 96),(R Z2222 u123 123),Z3073⟩,⟨(R u1 Z373 1),(R u96 Z1420 96),Z2374,Z3375⟩,⟨(R u6 Z644 6),Z1742,(R (R u115 Z2641 115) u123 123),Z3806⟩,⟨(R u91 Z929 91),(R u71 Z1999 71),Z2810,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1269,(R u112 Z2254 112),(R u57 Z3123 57)⟩,⟨Z437,(R Z1505 u32 32),(R u112 Z2462 112),Z3483⟩,⟨Z709,Z1823,(R u115 Z2675 115),Z3860⟩,⟨Z986,(R u57 Z2074 57),(R u57 Z2918 57),Z3969⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4109 u120 120),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1318,Z2273,Z3183⟩,⟨Z481,(R (R u96 (R Z1638 u95 95) 96) u128 128),(R u121 Z2522 121),Z3591⟩,⟨(R u1 Z798 1),Z1886,Z2725,Z3897⟩,⟨Z1057,Z2121,(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4133,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1404 91),Z2335,Z3275⟩,⟨Z552,Z1704,Z2580,Z3716⟩,⟨Z868,(R u70 Z1946 70),Z2766,Z3922⟩,⟨(R u70 Z1103 70),Z2164,(R u57 Z2955 57),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R u57 Z1225 57),Z2227,Z3077⟩,⟨(R u65 Z399 65),Z1453,Z2395,Z3382⟩,⟨(R u6 Z653 6),Z1751,(R (R u115 Z2646 115) u123 123),Z3829⟩,⟨(R u115 Z937 115),(R u71 Z2004 71),(R u127 (R u115 Z2849 115) 127),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1291,Z2258,(R u121 Z3137 121)⟩,⟨Z451,(R u96 Z1518 96),(R (R u112 Z2484 112) u128 128),Z3512⟩,⟨(R u71 Z727 71),Z1846,(R u115 Z2682 115),Z3864⟩,⟨Z1003,(R u57 Z2083 57),(R u57 Z2922 57),Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4114,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R u91 Z1370 91) u95 95) u123 123),Z2299,(R Z3205 u128 128)⟩,⟨(R u91 Z506 91),(R u1 Z1650 1),(R u121 (R u115 Z2529 115) 121),Z3641⟩,⟨Z814,(R u6 Z1912 6),Z2753,Z3902⟩,⟨(R u6 Z1071 6),Z2138,(R u121 Z2943 121),Z3995⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4138,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 (R u91 Z1408 91) 96),(R Z2351 u48 48),Z3320⟩,⟨Z574,Z1715,Z2590,Z3735⟩,⟨Z876,(R u70 Z1951 70),Z2771,Z3930⟩,⟨(R u71 Z1142 71),Z2168,(R u121 Z2975 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1163,Z2194,(R u121 Z2980 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4158 u120 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1413 96),Z2365,Z3333⟩,⟨Z579,Z1725,(R u115 Z2623 115),Z3776⟩,⟨Z886,(R u7 Z1977 7),Z2788,Z3935⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4051,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 (R u91 Z1246 91) 121),Z2238,(R Z3102 u123 123)⟩,⟨(R u65 Z412 65),Z1486,(R u112 Z2415 112),Z3432⟩,⟨(R u70 Z673 70),(R u115 Z1780 115),Z2661,Z3837⟩,⟨Z973,(R u112 Z2042 112),Z2881,Z3958⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4087,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1297,Z2263,(R u121 Z3148 121)⟩,⟨Z466,Z1525,(R u57 Z2493 57),Z3559⟩,⟨(R u96 Z771 96),Z1851,Z2700,Z3875⟩,⟨(R Z1027 u5 5),(R u121 Z2102 121),(R u57 Z2927 57),Z3980⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4121,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1375,Z2323,(R Z3210 u128 128)⟩,⟨(R u91 Z519 91),(R u65 Z1676 65),Z2562,Z3688⟩,⟨Z845,(R u6 Z1925 6),Z2758,Z3911⟩,⟨(R u70 Z1089 70),Z2147,(R u57 Z2948 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1187 u32 32),(R Z2219 u123 123),(R u57 Z3002 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4163 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1417,(R u112 Z2369 112),Z3341⟩,⟨(R Z627 u69 69),Z1733,(R u115 Z2630 115),Z3783⟩,⟨Z898,(R u71 Z1993 71),(R Z2803 u120 120),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 (R u91 Z1255 91) 121),Z2251,(R u57 Z3111 57)⟩,⟨Z431,Z1491,(R u127 Z2422 127),Z3469⟩,⟨(R u70 Z679 70),Z1794,Z2665,Z3854⟩,⟨Z977,(R u57 Z2067 57),(R u57 Z2915 57),Z3962⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4104,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1312,(R u112 Z2267 112),Z3179⟩,⟨Z474,(R u96 (R Z1634 u95 95) 96),(R u57 Z2506 57),Z3568⟩,⟨(R u112 Z778 112),Z1869,Z2722,Z3881⟩,⟨(R Z1053 u69 69),(R u121 Z2109 121),(R u121 Z2932 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4128 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1395,Z2327,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨Z548,Z1693,Z2566,Z3712⟩,⟨Z858,(R u70 Z1940 70),Z2762,Z3918⟩,⟨(R u70 Z1097 70),Z2154,(R u57 Z2952 57),(R Z4008 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1212 u120 120),Z2223,Z3074⟩,⟨(R u1 Z385 1),Z1428,Z2380,Z3376⟩,⟨(R u6 Z648 6),Z1744,(R (R u115 Z2642 115) u123 123),Z3823⟩,⟨(R u115 Z931 115),(R u71 Z2000 71),(R u127 (R u115 Z2843 115) 127),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4061,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1274,(R u112 Z2255 112),(R u57 Z3124 57)⟩,⟨Z440,(R u96 Z1508 96),(R u112 Z2470 112),Z3491⟩,⟨(R u71 Z714 71),Z1824,(R u115 Z2676 115),Z3861⟩,⟨Z998,(R u57 Z2076 57),(R u57 Z2919 57),Z3970⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4110,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1319,Z2283,Z3184⟩,⟨Z501,(R (R u96 Z1639 96) u128 128),(R u121 Z2523 121),Z3602⟩,⟨(R u1 Z800 1),Z1895,Z2727,Z3898⟩,⟨(R u6 Z1063 6),Z2126,(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4135,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u91 Z1405 91),Z2336,Z3317⟩,⟨Z553,Z1705,Z2586,Z3718⟩,⟨Z872,(R u70 Z1947 70),Z2767,Z3925⟩,⟨Z1110,Z2165,(R u57 Z2956 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4044 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1226 57),Z2231,Z3078⟩,⟨(R u65 Z402 65),(R Z1476 u95 95),(R u112 Z2409 112),Z3384⟩,⟨(R u70 Z661 70),Z1773,Z2647,Z3830⟩,⟨(R u115 (R u91 Z939 91) 115),Z2011,(R u127 (R u115 Z2850 115) 127),Z3952⟩⟩,⟨⟨⟨Z161,Z4081,Z161,Z161⟩,Z1292,Z2259,(R u121 Z3138 121)⟩,⟨Z457,(R u96 Z1519 96),(R (R u112 Z2485 112) u128 128),Z3515⟩,⟨(R u71 Z730 71),Z1847,(R u115 Z2683 115),Z3866⟩,⟨Z1004,(R u121 Z2093 121),(R u57 Z2923 57),Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4116,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u91 Z1371 91) u95 95) u123 123),Z2301,(R Z3206 u128 128)⟩,⟨Z507,(R u1 Z1656 1),(R u121 Z2532 121),Z3653⟩,⟨(R u65 Z821 65),(R u6 Z1918 6),Z2754,Z3904⟩,⟨(R u6 Z1074 6),Z2139,(R u121 Z2944 121),Z3996⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4148,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1409 91),(R u112 Z2356 112),Z3321⟩,⟨Z575,Z1716,Z2591,Z3746⟩,⟨Z878,(R u7 Z1962 7),Z2784,(R Z3931 u120 120)⟩,⟨(R u71 Z1146 71),Z2169,(R u121 Z2976 121),Z4020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368193 ok2368193)
