import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2642016 : Store4 := (node (node (node (node (node (lf 286725) (lf 1679555) (lf 1597620) (lf 286725)) (node (lf 12416458903) (lf 6510321755) (lf 12416458903) (lf 12416458903)) (node (lf 12685025453) (lf 16980484269) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138605) (lf 141304224555201) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 13221601413) (lf 14027448463) (lf 14228652096) (lf 13221601413)) (node (lf 1319057) (lf 53332690001999) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 1153052362329948336) (lf 1450033) (lf 1450033)) (node (lf 140200686117039) (lf 9663963152) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1384585) (lf 15101206673) (lf 15435874371) (lf 1384585)) (node (lf 125905424130181) (lf 53332488618016) (lf 125905424130181) (lf 125905424130181)) (node (lf 12550856883) (lf 16577781975) (lf 12550856883) (lf 12550856883)) (node (lf 9445602264933595545760) (lf 1597475) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 14295408773) (lf 5839044630) (lf 16913186902) (lf 14295408773)) (node (lf 92919941079177) (lf 1908841) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076653868811560468630) (lf 2089087) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 56630687948871) (lf 17046683683) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335429) (lf 1925339) (lf 1867956) (lf 1335429)) (node (lf 972878685320429716) (lf 139103053766869) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15906218149) (lf 13503516619794991923246) (lf 15906218149) (lf 15906218149)) (node (lf 1135012671898730668) (lf 3309867) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 10134560903) (lf 1712209) (lf 126456722931776) (lf 10134560903)) (node (lf 15100813457) (lf 15101321435) (lf 15100813457) (lf 15100813457)) (node (lf 35737416572945) (lf 2023651) (lf 35737416572945) (lf 35737416572945)) (node (lf 17114325179) (lf 117657408552976) (lf 17114325179) (lf 17114325179))) (node (node (lf 13892968591) (lf 14698602707) (lf 17046683715) (lf 13892968591)) (node (lf 8412490009117514285188) (lf 15504023779) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 846777897163571348) (lf 16980599003) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 581699) (lf 1736867) (lf 581699) (lf 581699))) (node (node (lf 47832446984199) (lf 14564384981) (lf 16913268832) (lf 47832446984199)) (node (lf 8560118009301034123428) (lf 1908967) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953526455) (lf 69826371108926) (lf 12953526455) (lf 12953526455)) (node (lf 14430036103) (lf 105564391079976) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 1335443) (lf 14832738501) (lf 12214362166) (lf 1335443)) (node (lf 14698111123) (lf 139103053717709) (lf 14698111123) (lf 14698111123)) (node (lf 11879702695) (lf 16040911023) (lf 11879702695) (lf 11879702695)) (node (lf 35738356211759) (lf 3293515) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1188959098322862084) (lf 15101206735) (lf 1736771) (lf 1188959098322862084)) (node (lf 1351843) (lf 17114587355) (lf 1351843) (lf 1351843)) (node (lf 11879702673) (lf 2056403) (lf 11879702673) (lf 11879702673)) (node (lf 17114325167) (lf 11274616867) (lf 17114325167) (lf 17114325167))) (node (node (lf 7674638256168252833928) (lf 990910679573217428) (lf 1867988) (lf 7674638256168252833928)) (node (lf 96218610196615) (lf 1044961022799544484) (lf 96218610196615) (lf 96218610196615)) (node (lf 1499191) (lf 141304224653533) (lf 1499191) (lf 1499191)) (node (lf 1859779) (lf 15033720928) (lf 1859779) (lf 1859779))) (node (node (lf 14429642899) (lf 15101272277) (lf 17047519358) (lf 14429642899)) (node (lf 385059) (lf 1908905) (lf 385059) (lf 385059)) (node (lf 12953526441) (lf 9445881518900173848766) (lf 12953526441) (lf 12953526441)) (node (lf 972891882010476680) (lf 117659019165736) (lf 972891882010476680) (lf 972891882010476680)))) (node (node (node (lf 10000343173) (lf 7449731143) (lf 123157516910646) (lf 10000343173)) (node (lf 4362346513) (lf 1135030266232471756) (lf 4362346513) (lf 4362346513)) (node (lf 11745419407) (lf 17248886961) (lf 11745419407) (lf 11745419407)) (node (lf 140200686117051) (lf 3244399) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 9731907717) (lf 15101206733) (lf 15033172035) (lf 9731907717)) (node (lf 1351717) (lf 1843297) (lf 1351717) (lf 1351717)) (node (lf 12953460905) (lf 1728691) (lf 12953460905) (lf 12953460905)) (node (lf 35738154827808) (lf 12214255651) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 12147925139) (lf 1761367) (lf 2064596) (lf 12147925139)) (node (lf 8486322024707295297670) (lf 60480119693350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076653869361651925158) (lf 1153060609606910140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295801989) (lf 1925155) (lf 14295801989) (lf 14295801989))) (node (node (lf 12282159239) (lf 6376104027) (lf 17047715966) (lf 12282159239)) (node (lf 1532077) (lf 2056427) (lf 1532077) (lf 1532077)) (node (lf 4362575917) (lf 17249067233) (lf 4362575917) (lf 4362575917)) (node (lf 1044953874766004360) (lf 139649252048936) (lf 1044953874766004360) (lf 1044953874766004360))))) (node (node (node (node (lf 286727) (lf 1794253) (lf 1736884) (lf 286727)) (node (lf 12416376969) (lf 6510321741) (lf 12416376969) (lf 12416376969)) (node (lf 15906250925) (lf 139104127590605) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472885) (lf 1157564759124213952) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 11074183301) (lf 13893165199) (lf 117660629778496) (lf 11074183301)) (node (lf 1581217) (lf 69825498701911) (lf 1581217) (lf 1581217)) (node (lf 35737416622121) (lf 1153052362061512880) (lf 35737416622121) (lf 35737416622121)) (node (lf 17114341567) (lf 10939924496) (lf 17114341567) (lf 17114341567))) (node (node (lf 112161729912964) (lf 14430150867) (lf 1925187) (lf 112161729912964)) (node (lf 125906229502117) (lf 8302034753247350751392) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916265447589) (lf 16577781943) (lf 103916265447589) (lf 103916265447589)) (node (lf 9445602264933327044768) (lf 1335363) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 14295670933) (lf 8191327264458147414166) (lf 15302656096) (lf 14295670933)) (node (lf 97318121808009) (lf 7047274537) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288719541) (lf 8523726942) (lf 106115288719541) (lf 106115288719541)) (node (lf 12027736546106338197510) (lf 17046986878) (lf 12027736546106338197510) (lf 12027736546106338197510)))) (node (node (node (lf 1597573) (lf 1053962173398220994) (lf 2064564) (lf 1597573)) (node (lf 972878684649324680) (lf 123709890928845) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15906349229) (lf 13503584176538449985582) (lf 15906349229) (lf 15906349229)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735))) (node (node (lf 11208302727) (lf 53331750412305) (lf 15772155968) (lf 11208302727)) (node (lf 1335331) (lf 15101321423) (lf 1335331) (lf 1335331)) (node (lf 106114751783081) (lf 2023635) (lf 106114751783081) (lf 106114751783081)) (node (lf 12819292335) (lf 123154966773776) (lf 12819292335) (lf 12819292335))) (node (node (lf 7674638247921714299016) (lf 14430134419) (lf 17047249022) (lf 7674638247921714299016)) (node (lf 1368103) (lf 130307497435301) (lf 1368103) (lf 1368103)) (node (lf 828761849185206420) (lf 16980598971) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1614019) (lf 14362001443) (lf 1614019) (lf 1614019))) (node (node (lf 1252030384766599174) (lf 14564384981) (lf 139653010145376) (lf 1252030384766599174)) (node (lf 8560118005452542083208) (lf 1908965) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12416639145) (lf 9445881521099734106302) (lf 12416639145) (lf 12416639145)) (node (lf 15503777927) (lf 11274838056) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 1597587) (lf 13758931085) (lf 13087719478) (lf 1597587)) (node (lf 14698373275) (lf 1008927827197329612) (lf 14698373275) (lf 14698373275)) (node (lf 12819243183) (lf 17114718415) (lf 12819243183) (lf 12819243183)) (node (lf 69823350956087) (lf 3178833) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 11342520455) (lf 1712335) (lf 1736899) (lf 11342520455)) (node (lf 1368227) (lf 14967038159) (lf 1368227) (lf 1368227)) (node (lf 106114751766697) (lf 2056371) (lf 106114751766697) (lf 106114751766697)) (node (lf 35738289143856) (lf 11275624488) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 10134659219) (lf 972894631594852500) (lf 15436775526) (lf 10134659219)) (node (lf 100616656707719) (lf 1062975421309026468) (lf 100616656707719) (lf 100616656707719)) (node (lf 4161200166) (lf 141304224522429) (lf 4161200166) (lf 4161200166)) (node (lf 14295867589) (lf 1867811) (lf 14295867589) (lf 14295867589))) (node (node (lf 1237127) (lf 15101272277) (lf 16913317990) (lf 1237127)) (node (lf 10994736881380318609442) (lf 909419) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 12819341499) (lf 17249067261) (lf 12819341499) (lf 12819341499)) (node (lf 1044949476048404616) (lf 123156577386536) (lf 1044949476048404616) (lf 1044949476048404616)))) (node (node (node (lf 11074084997) (lf 14027448519) (lf 15302311990) (lf 11074084997)) (node (lf 6509830161) (lf 1826911) (lf 6509830161) (lf 6509830161)) (node (lf 16040452263) (lf 1153052362330144976) (lf 16040452263) (lf 16040452263)) (node (lf 12953575607) (lf 3342703) (lf 12953575607) (lf 12953575607))) (node (node (lf 11342520453) (lf 1712333) (lf 15033983072) (lf 11342520453)) (node (lf 99517413531813) (lf 53332622934096) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282405043) (lf 17114783975) (lf 12282405043) (lf 12282405043)) (node (lf 106115557171377) (lf 12215148598) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 14295408787) (lf 52232641372183) (lf 17047388286) (lf 14295408787)) (node (lf 1384489) (lf 57181517430822) (lf 1384489) (lf 1384489)) (node (lf 9076653869361651925142) (lf 1153060609606779068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125908377247941) (lf 1925283) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 14429905047) (lf 14967087323) (lf 14429905047) (lf 14429905047)) (node (lf 1532067) (lf 16980484325) (lf 1532067) (lf 1532067)) (node (lf 106115557187765) (lf 17249067201) (lf 106115557187765) (lf 106115557187765)) (node (lf 647235) (lf 12215287862) (lf 647235) (lf 647235))))) (node (node (node (node (lf 548871) (lf 1695939) (lf 14362771542) (lf 548871)) (node (lf 828750302433935496) (lf 123709890978005) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992677) (lf 139104127590573) (lf 12684992677) (lf 12684992677)) (node (lf 139101174472877) (lf 3326217) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 13221666949) (lf 16040845519) (lf 123158187999296) (lf 13221666949)) (node (lf 1843361) (lf 69825498701903) (lf 1843361) (lf 1843361)) (node (lf 35737416605737) (lf 1153051262549885104) (lf 35737416605737) (lf 35737416605737)) (node (lf 12819325111) (lf 105562780467216) (lf 12819325111) (lf 12819325111))) (node (node (lf 11745239183) (lf 14698586323) (lf 2064451) (lf 11745239183)) (node (lf 125906229436549) (lf 9445746397715736690848) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996881045) (lf 16577650871) (lf 103915996881045) (lf 103915996881045)) (node (lf 9445602263833815416992) (lf 1597603) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 117110136283269) (lf 9076798002144061571222) (lf 126458870415456) (lf 117110136283269)) (node (lf 128104447385737) (lf 15638257893) (lf 128104447385737) (lf 128104447385737)) (node (lf 101717107974313) (lf 8523726910) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430101703) (lf 12080971816) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 1335431) (lf 6241787981) (lf 17047126142) (lf 1335431)) (node (lf 972878685320429704) (lf 139103322218709) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1433647) (lf 17114718439) (lf 1433647) (lf 1433647)) (node (lf 35738356244535) (lf 3227975) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 7305658333200028598407) (lf 53331750395921) (lf 16913006656) (lf 7305658333200028598407)) (node (lf 303139) (lf 17114603743) (lf 303139) (lf 303139)) (node (lf 11879702697) (lf 2023603) (lf 11879702697) (lf 11879702697)) (node (lf 140200551833775) (lf 16912613392) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 7674638256168252850316) (lf 121510330671253) (lf 14363033686) (lf 7674638256168252850316)) (node (lf 56628540153895) (lf 1062977070778040516) (lf 56628540153895) (lf 56628540153895)) (node (lf 846776247694688404) (lf 17114816699) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630403) (lf 14362632278) (lf 1630403) (lf 1630403))) (node (node (lf 1237139) (lf 15101272279) (lf 1867883) (lf 1237139)) (node (lf 8560118009301034123400) (lf 15638241449) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953526453) (lf 9445881521099733975230) (lf 12953526453) (lf 12953526453)) (node (lf 8486466157489704943750) (lf 13087604776) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 873787397950718084) (lf 14832738445) (lf 14228570166) (lf 873787397950718084)) (node (lf 999903581619536014) (lf 1135030266232520916) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 16040468655) (lf 17114718383) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956079) (lf 3244383) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1122439) (lf 15101206735) (lf 14362001475) (lf 1122439)) (node (lf 1466531) (lf 17114587351) (lf 1466531) (lf 1466531)) (node (lf 11879686313) (lf 1859795) (lf 11879686313) (lf 11879686313)) (node (lf 35738289143840) (lf 1474595) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 10403094675) (lf 990909030104334484) (lf 1736811) (lf 10403094675)) (node (lf 100617059360903) (lf 1062977070777794724) (lf 100617059360903) (lf 100617059360903)) (node (lf 3691298838) (lf 139104127525053) (lf 3691298838) (lf 3691298838)) (node (lf 15369609413) (lf 1867939) (lf 15369609413) (lf 15369609413))) (node (node (lf 1499287) (lf 1777877) (lf 2064491) (lf 1499287)) (node (lf 1433773) (lf 1941739) (lf 1433773) (lf 1433773)) (node (lf 1548349) (lf 141304359002337) (lf 1548349) (lf 1548349)) (node (lf 1044953874094915720) (lf 15302197288) (lf 1044953874094915720) (lf 1044953874094915720)))) (node (node (node (lf 13221568645) (lf 14966989007) (lf 16912924726) (lf 13221568645)) (node (lf 6510092321) (lf 53332690034775) (lf 6510092321) (lf 6510092321)) (node (lf 12819226767) (lf 1153052362330144944) (lf 12819226767) (lf 12819226767)) (node (lf 140200686117047) (lf 3252619) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1122437) (lf 1843409) (lf 1867843) (lf 1122437)) (node (lf 99517145063557) (lf 53332622934048) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550840499) (lf 17114783959) (lf 12550840499) (lf 12550840499)) (node (lf 106115557105825) (lf 12885426211) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 117110136283283) (lf 6308945990) (lf 123159664394326) (lf 117110136283283)) (node (lf 468400752277372964) (lf 8781695141208057757862) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 9076626847213796245654) (lf 1139548160517701820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 125908377182341) (lf 2064419) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 14429642899) (lf 9224371956933029675162) (lf 14429642899) (lf 14429642899)) (node (lf 1053944579064430754) (lf 15906676941) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 139101174472891) (lf 17249050849) (lf 139101174472891) (lf 139101174472891)) (node (lf 745539) (lf 12886376512) (lf 745539) (lf 745539))))) (node (node (node (node (lf 548883) (lf 1794243) (lf 15033860192) (lf 548883)) (node (lf 972865490509791368) (lf 139103322218715) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11611185293) (lf 1957999) (lf 11611185293) (lf 11611185293)) (node (lf 139100905971885) (lf 3227927) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 13221798021) (lf 14966972559) (lf 15302393920) (lf 13221798021)) (node (lf 12953329809) (lf 12913288357932669026382) (lf 12953329809) (lf 12953329809)) (node (lf 35737416605713) (lf 2056439) (lf 35737416605713) (lf 35737416605713)) (node (lf 140200551866551) (lf 13087408144) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 13892722831) (lf 14295916691) (lf 2064579) (lf 13892722831)) (node (lf 6641602578041397330052) (lf 9445746396616225063072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 846777897163571364) (lf 17114833147) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1597507) (lf 1736739) (lf 1597507) (lf 1597507))) (node (node (lf 1237015) (lf 9076798002144061472918) (lf 15772418144) (lf 1237015)) (node (lf 6789194545579406164104) (lf 15638257893) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12416639157) (lf 8523595838) (lf 12416639157) (lf 12416639157)) (node (lf 13893165191) (lf 100066832859176) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 1597575) (lf 14832771277) (lf 105565330604086) (lf 1597575)) (node (lf 972878685320413320) (lf 139103322218701) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7449468967) (lf 16040911055) (lf 7449468967) (lf 7449468967)) (node (lf 69823350956091) (lf 3162443) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1122313) (lf 1513254010252525584) (lf 139650862661696) (lf 1122313)) (node (lf 319523) (lf 14967070935) (lf 319523) (lf 319523)) (node (lf 12953460911) (lf 2056419) (lf 12953460911) (lf 12953460911)) (node (lf 17114325175) (lf 139647641436176) (lf 17114325175) (lf 17114325175))) (node (node (lf 7674638256168252850312) (lf 990910679573217476) (lf 15034122336) (lf 7674638256168252850312)) (node (lf 100617059377319) (lf 1062977070778040484) (lf 100617059377319) (lf 100617059377319)) (node (lf 846777897163456660) (lf 16846119099) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728707) (lf 15033172003) (lf 1728707) (lf 1728707))) (node (node (lf 12282159251) (lf 1777879) (lf 1925348) (lf 12282159251)) (node (lf 8560118009301034107016) (lf 15638241449) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416622761) (lf 9445881521099197104318) (lf 12416622761) (lf 12416622761)) (node (lf 1044953874766020804) (lf 14228455464) (lf 1044953874766020804) (lf 1044953874766020804)))) (node (node (node (lf 9463472261) (lf 7449747535) (lf 117659958689846) (lf 9463472261)) (node (lf 1318945) (lf 1135030266232520908) (lf 1318945) (lf 1318945)) (node (lf 12819226791) (lf 16040714415) (lf 12819226791) (lf 12819226791)) (node (lf 12953575611) (lf 3318163) (lf 12953575611) (lf 12953575611))) (node (node (lf 9731907717) (lf 14027448465) (lf 14362894422) (lf 9731907717)) (node (lf 1859747) (lf 17114587343) (lf 1859747) (lf 1859747)) (node (lf 12953460909) (lf 1859763) (lf 12953460909) (lf 12953460909)) (node (lf 35738289045536) (lf 1474723) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 7748434236364146507923) (lf 990910679573102740) (lf 1925332) (lf 7748434236364146507923)) (node (lf 127005875364007) (lf 61029808136231) (lf 127005875364007) (lf 127005875364007)) (node (lf 7010591510958326464662) (lf 1153060609606910172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369674949) (lf 15435874339) (lf 15369674949) (lf 15369674949))) (node (node (lf 1761431) (lf 1843417) (lf 17047576702) (lf 1761431)) (node (lf 1417379) (lf 1925347) (lf 1417379) (lf 1417379)) (node (lf 4362575931) (lf 141304359002305) (lf 4362575931) (lf 4362575931)) (node (lf 1044953874766020744) (lf 16912810024) (lf 1044953874766020744) (lf 1044953874766020744)))) (node (node (node (lf 11074117765) (lf 16040730831) (lf 13087801408) (lf 11074117765)) (node (lf 53330676293649) (lf 69825498701915) (lf 53330676293649) (lf 53330676293649)) (node (lf 8781505959783715618958) (lf 1071986469257216176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12953575599) (lf 3187075) (lf 12953575599) (lf 12953575599))) (node (node (lf 1187977) (lf 1712273) (lf 1867971) (lf 1187977)) (node (lf 125906229469349) (lf 53332622835744) (lf 125906229469349) (lf 125906229469349)) (node (lf 12148170899) (lf 17114783927) (lf 12148170899) (lf 12148170899)) (node (lf 9445602264933595545776) (lf 12886237248) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 12147925125) (lf 6308945942) (lf 15302574166) (lf 12147925125)) (node (lf 468396903785332744) (lf 9076870068535266164902) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 9076653869361651826838) (lf 1153060608667254972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630279) (lf 2064547) (lf 1630279) (lf 1630279))) (node (node (lf 14429642887) (lf 1810525) (lf 14429642887) (lf 14429642887)) (node (lf 11879686309) (lf 16980484301) (lf 11879686309) (lf 11879686309)) (node (lf 139100906021045) (lf 17249050817) (lf 139100906021045) (lf 139100906021045)) (node (lf 12175328519692063703106) (lf 1474627) (lf 12175328519692063703106) (lf 12175328519692063703106))))))
set_option maxRecDepth 65536 in
private def p2642016 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55e0ab832d02bd 0x3f20afc13b02b5 0xd5a0ccc1990342 0xcf413241a1868e) (w 0x1cc00a447b80ee 0xcac133447d80da 0x764129426384c6 0x294046426780ca)) (q (w 0x5bc0b683e888ff 0x65c0cf80fc8903 0xd1c1bb835a832f 0x120e0318250833f) (w 0xfdc1fa82fb0341 0xd1c1ad43f587f2 0x121e0c1819e890b 0x122619f81af02b5))) (q (q (w 0x122e0eb82fb0599 0x103a246c2750841 0xf9a247c3e902d6 0x5a6247816902e2) (w 0xd620e9c1d3049d 0x11bc07e448f868e 0x98a248c0bb017e 0x4cc07e449383d2)) (q (w 0x125e11e82c6892b 0x12661f7806307c9 0xf9224dc2fb06bd 0x127624083fd02e2) (w 0x127e206806308b5 0x7fc1c483970721 0x68c0e144a181e6 0xcfc0ad44a38146)))) (q (q (q (w 0x11ee15a847a82b7 0xfee1f2816b07f5 0xfec0b7816707cd 0xe1c1ce839487f7) (w 0xe5607f80fc870f 0x3aa0d3c1a701f9 0xc6a252c0b10166 0xbc425244a785f6)) (q (w 0x3ce1c480f28953 0xab605282ad0589 0x1dc1e6843708f9 0xbc409c80ec8713) (w 0x12ae01f808688fb 0xb42256c19302a5 0x61c07e44af83ae 0xa8c12e44b182fe))) (q (q (w 0x12d618182cc8967 0x3f225bc13f00ad 0x52c0a481a5020a 0x3f225cc13b02be) (w 0xd3407e41418282 0x12ee11482c0869b 0x3f225ec13b028d 0x4140a444bf82f6)) (q (w 0x130e18282ce8983 0xdaa17cc2f90699 0x774168434d868e 0xfc415183f8898b) (w 0x13261218264898f 0x12fa265c1290371 0x3fc0a344bf8302 0x3fe08183590666))))) (q (q (q (q (w 0x3e409e80c9028d 0x23c00d814a81f3 0x8d4162410380be 0x47e022811e846b) (w 0x53a06bc0d702b1 0xd6200cc0190036 0x44c1ca415985f6 0x5240a7813d072b)) (q (w 0x18c12944cd838a 0x134619b8146899f 0x133a19bc3370295 0x6b40d344d38486) (w 0x57c08b815c834f 0xd2c07e815d8276 0x13040a541ad864e 0x12e60ae84b88983))) (q (q (w 0x52c12981d70191 0x8f417481f689ab 0x6140be80fc89af 0x7600e825289b3) (w 0x122226bc1eb09ad 0xb4a244c13b00ea 0xdb226dc357065e 0xbe617c80fd0352)) (q (w 0x133419982f506b1 0x13360c181c10292 0xdbe1b7832706e1 0x2c400f81070191) (w 0x41e0e681ec803f 0x32206cc0b301b1 0x2c406340c98162 0x7b60b38488818f)))) (q (q (q (w 0xe521b8c26b09a5 0x7240f143958162 0xc2e179830a83c7 0x3fa184c2f30611) (w 0x3ec07c40ff830e 0xe3e1c781fe81f3 0xe3a0ffc39103fd 0xe741c6438f873e)) (q (w 0x7fe1cb81fe871b 0x521c2c38b0709 0x73c00a4205840a 0x72e0e58014839f) (w 0x521c5c3c10029 0x73400a41c7838e 0x7460e88014839b 0x52100c2010029))) (q (q (w 0xfb400a4207840e 0xe5e21f80148723 0x521cec4330029 0x111c00a439f883e) (w 0xfb622580148783 0x5220fc4370029 0x10ec00a44138826 0x100620080148867)) (q (w 0x82a00ac3a70029 0xf1410540138026 0x2e005820a874f 0xe9a007c00f0415) (w 0x2ac1c5420b87b6 0x71e1e181c68717 0xe420e8c0b703a1 0xf541cb43918766)))))) (q (q (q (q (q (w 0xe761e4839c872f 0xf021cfc3bf073d 0xf8c1f643a787be 0xf0e1e6841e8783) (w 0x10ca1ddc3bb0825 0xedc20043c587a2 0x561d18014879b 0x7e21d1c03509ad)) (q (w 0x72a1edc2eb03ae 0xd6a1f6c07900de 0x69c0ad410b8216 0x100605e814a82b7) (w 0x3e409e8023028d 0x3fc08980fd01f3 0x3fe26681c50382 0x3fa1b6c34706d9))) (q (q (w 0x3e40a440ff8306 0x2b406e40f9827a 0xa7c15e4413815e 0xcf415a836c853f) (w 0xcf61a5835a856b 0x10a14fc281053d 0x5e40dc42138426 0x107e06682da86b7)) (q (w 0xe7a0e9c29103a5 0x10ce005800f0026 0x11dc005800f0781 0x1fe03f8492886f) (w 0x98a21dc26904a1 0xe3c1c9443f8566 0x58c0a4422f845e 0x6ac08f41638276)))) (q (q (q (w 0x2bc05680de823f 0xe4e0c18162871f 0xd8a21dc2430875 0x63c1b342f385e6) (w 0xdcc1bf842e86cf 0x10b41bd8478888f 0x85c1b1437b888e 0x72a10bc2a5057e)) (q (w 0x3c1cb42a5804e 0xa92223c00b0026 0x10ac21942a58162 0x94c10882968857) (w 0x61c180848e8423 0x112e1b984848867 0x3ca242c0130399 0x6da244c123024a))) (q (q (w 0xdcc2194493832a 0x17426084d48867 0x128202ec267027e 0xd2c1ac44cd86ce) (w 0x12c4180835889a7 0x3c15244d581fa 0x11dc009843689af 0xabc159842a886f)) (q (w 0x137613f82bc88ef 0x4de09b812f01f9 0x137e05a80b1028d 0x1212270c137037d) (w 0x6820f4c1e503d2 0x132242c2ff0522 0xdaa022c131008a 0x35a271c3150362))))) (q (q (q (q (w 0x9340a640d78356 0x138607c84e089cb 0xa52273c0af02a9 0x322101c2990406) (w 0x5c021429583ae 0x8d200bc04d009e 0xbec1ab40438556 0x8d601a81ce809b)) (q (w 0xa660448029011d 0x32214ac1d90529 0xb2416744e98982 0x13b6121824e89d7) (w 0x13be13881d7049d 0x942278c0af02a5 0xa92279c24f004a 0xa960a78149027e))) (q (q (w 0xdba27ac09d0579 0x75c21e44f7862a 0x13ee024809489f3 0x11ea27ec1c90965) (w 0x71a23dc24304d6 0xab227fc0130016 0x75c12942ad86f2 0x42608480c686f3)) (q (w 0x22a280c0a3011d 0x72420f45038082 0xaae15584fa883f 0x13ee18982b706dd) (w 0x12aa282c34709c5 0x84412845078142 0x94609481b68423 0xb32284c2fb059d)))) (q (q (q (w 0xd4c0a4450b83ae 0x18c26782570672 0x9a40e9435384ea 0xacc03f450d8486) (w 0x144604c81b68a1f 0x144e03181d704ad 0xbc4220841f07d5 0x92c02b42e985d2)) (q (w 0x15e0388059027e 0x13fa038c34b026d 0xbec269424b801e 0x92e221824a8697) (w 0x6ca1f5c24706f1 0x87c1b7441f8326 0x16c0e34441843a 0x110e1198322838f))) (q (q (w 0x87e192821f0639 0x7ba269c3730a09 0x79411982eb03ae 0xb8417444ff84d6) (w 0x71c1bc42e98822 0x7e419a81e70036 0x75c16682d503de 0x10f411982fb04ea)) (q (w 0xa44144824b05d2 0x1104190401b888a 0x6e00d8430838f 0x10c40f7c2750a25) (w 0x6e1ff801b087a 0x13b2125c0630875 0x8ec0fc42e983ae 0x92415782648823))))))) (q (q (q (q (q (q (w 0x110619a82cc84cb 0xcd416881090599 0x13b611e81f88213 0x141600d816707fd) (w 0x6c15181ed0891 0x16e02d83ea83db 0xfae03c80350119 0x133c12b83550881)) (q (w 0xffc09d80630292 0x141400d84450862 0x9bc21a435585d6 0xa9c1c3806a8a0b) (w 0x7f4003800503f6 0x98412e801b02a2 0x9b421a83610392 0xffa002c3550872))) (q (q (w 0xd52002c00503da 0x1412e400784de 0x160e48007086a 0x11241aa84fd0a09) (w 0x9dc21c4005800a 0xd5a002c355000a 0x1e1a382fb06e6 0x52a002c0050879)) (q (w 0xd14264401b80c6 0x1627c800480d7 0x52a0e4c13b0295 0x10c20f6c0bf00b2) (w 0xbac2534005800a 0x5220fdc23d06fa 0x2fc0e441fd82ca 0xe40f8426d82ca)))) (q (q (q (w 0x2c009839c8073 0xe72153c457001e 0x51a1aac05900be 0x12520a3c0bf027a) (w 0x9c063412b8256 0x3bc08880ea86c3 0xffe2588145070f 0x8c61188239001d)) (q (w 0x10411cc275011d 0xfe01f80848863 0xf4a12fc2a304bd 0xb8c1d8826d84da) (w 0x1960328400886b 0x35a21cc2eb07a5 0x1bc1c540d78686 0x6941ca444980f2))) (q (q (w 0xcc0ab80ed01d6 0x16402f838b01a6 0x9b40b2843907b2 0x112402f840084db) (w 0x9b60b2813b04da 0xe5602c805f0715 0xf720cdc19b0779 0x47c1d043938726)) (q (w 0xb640908129060e 0x2bc1c983bd0826 0xf5c21a826d0762 0xb2c00f411f8686) (w 0x8fc025831f03e6 0x4a401781df0742 0x2bc20980df05b6 0xef200fc3b1015a))))) (q (q (q (q (w 0x9b421c801f0726 0x46c08c8111086a 0xd0c1eb813b0296 0x9d4133401f823e) (w 0x7c03a815c8097 0x35e09d80d6803f 0xb6c01781df0059 0xe2c0ab811d01be)) (q (w 0x2bc02c805f0892 0xf5c171801f015a 0xb613683b101ae 0x7c01680d50729) (w 0xb61c68398803f 0xf1a00fc167003d 0xb2421c83dd0916 0xec417183d707a6))) (q (q (w 0x2a402740d584da 0x18c1e3404f8482 0x6d40ba814881af 0x29e04b80a7077a) (w 0x29c1d081290335 0x57c0c580d7010a 0x37c01784130276 0xec406a80ad015e)) (q (w 0x58a042c16704da 0xf6405584bf01ae 0xbec1e9401f803e 0x7dc13b8383014f) (w 0xe8411f8323063e 0xc1c00f83bd0252 0xf5c16d82d903be 0x10e4042833f0686)))) (q (q (q (w 0x37c01784130242 0xec406a80ad015e 0xf7200fc07504da 0x2bc2564085814e) (w 0x35625683e0814f 0x11fa06bc3390295 0xbc1c7411980ce 0x46e1d884e70232)) (q (w 0x7c1dc82e105e2 0x7c08d83b8823b 0x2941ca80888237 0x46603381190066) (w 0x46400f84e70771 0x1041ff41198236 0xbec167833709a2 0xf4c05f83d90156))) (q (q (w 0xa9208fc11d0237 0xe5416683110962 0xb241d182fb0636 0xb8c1eb83d3047a) (w 0x47408c811f0762 0xef208cc3d90156 0xe041ba80d581aa 0x7c1dc80af0232)) (q (w 0x3c009838a8233 0x89c10a827b0016 0x13c02882c5058e 0x4a41d080a90482) (w 0xe3c209802f0242 0x3f2028c37d07b2 0x50c06183110696 0xb2417d82cf0636)))))) (q (q (q (q (q (w 0xb8c1eb83d3047a 0xef41be805105c2 0x4640b7816d0762 0x14613b83d90156) (w 0xd32054c0a30381 0xc208cc30d0676 0xc2c094839b070a 0xb6c0f080df0826)) (q (w 0xf5c018c2e305b2 0xf8415a83cb0232 0xef427884ad0316 0x2bc0b7816d0762) (w 0x3c405680030002 0xc208ec01f0772 0x2b40018001015e 0x27c1d0400181e2))) (q (q (w 0xe114823f057e 0xbc400180850635 0xb6416d830704b6 0xb8408d4003815e) (w 0xf2c00083b10006 0x47402883cf056a 0xee40aa818b07c2 0x1382000c0af003e)) (q (w 0x60c0df81590272 0xe08e83d90156 0x62c00180010779 0xee427883e1068e) (w 0x62c2784001803e 0x41eb81190063 0x600f83b907c2 0x2ac0018071037d)))) (q (q (q (w 0xc40c1811d07b2 0xef2001c01f0772 0xee40008003014e 0xdcc06a4001803e) (w 0x7c1dc80af06fe 0xa6c1b740018002 0x7e123805c8007 0x110a000c00107b9)) (q (w 0x9dc24b40318626 0x1760b880a880a3 0xd52000c0010769 0x9a4174407180c6) (w 0x16e13a805a810b 0x7a053c16f03d9 0xca416f401f8022 0x4fc05340a985ba))) (q (q (w 0x2ae00984d6814f 0xd7a056c46f088d 0x6a057c301030e 0x12a06ac06309d2) (w 0x5b403280f18672 0x72c14b82548233 0x39a08dc201040e 0x38c04740e781a2)) (q (w 0x10407640e3837a 0x18c0b6827501c6 0x4ac07380fc81c7 0x84408d82090066) (w 0x5ec05a8339027e 0x53c0a581810306 0x9d408c816d00c6 0x18c070850081cf))))) (q (q (q (q (w 0x386073827502da 0x94c0e580a30531 0x18c0a48339027e 0x2c413a811902da) (w 0x394280411981ce 0x39c070811901c6 0x3860b6806304ea 0xe2071c13b03f9)) (q (w 0x83415e403983b2 0x407940e5857e 0x3ce00084cc81cf 0x122208cc0010941) (w 0x49c08c40018002 0x3c1e2411b845e 0x47623380130016 0x47e17f823b0635))) (q (q (w 0x6d40dc818d0001 0x50e0b3815c824f 0x12f2035c07b00d5 0x9bc255415582ca) (w 0x56c067814082bb 0x9d412b414182ae 0x23a0adc1d900c2 0x142a029c08d00a6)) (q (w 0xbac22b82f705ea 0x58e17582cc811b 0xb32046c08d08dd 0x3520b2c2cf06c2) (w 0x12b206ac13b02ce 0x8c063417b819a 0x6540c780e68047 0x63613b80888303)))) (q (q (q (w 0x3920c7c27707d5 0x62c0014195813a 0x66e04f82508007 0x6dc0dc81790301) (w 0xd41d340018002 0x6b604681ac8303 0x69a0dec1670839 0x676046819d077e)) (q (w 0x102a092c12506b5 0x69e2068409000e 0x6fe1be837f0849 0x11aa03cc0790789) (w 0x6320f0c37306fa 0x31a0c6c075014a 0x2340cc41ed860a 0x3f604680fc8333))) (q (q (w 0x12e20cbc08d032d 0x23426c41f3811a 0x82604684b083fb 0x2a106c08d05f1) (w 0x23407f400b811a 0x3e046800e81ff 0x1352009c08d0025 0x23409b4215811a)) (q (w 0x7a604681e8826f 0x8c2095c08d0255 0x2340554227811a 0x23604681408157) (w 0xe9a037c06f00f1 0x2c1e6407980da 0x8be00983a68283 0x506009800f0281)))))))) (q (q (q (q (q (q (q (w 0x7040e281330331 0x2360d7808c8333 0x128c0cc817d0255 0x5c41bb83b70146) (w 0x2c00983908333 0x4ae09581c2835f 0x13da0e0c4e30419 0x8fe10482318362)) (q (w 0x10cc0e0832d0292 0x134c10641c1868e 0x5240a7832d0176 0x2c007822e841b) (w 0x7061b981c0845f 0x94605a80b10295 0x8fe1b9823f0895 0x95e096813501f9))) (q (q (w 0x3f20aac0bf02a9 0x8220d2c1ab034a 0x47c1ac8325022a 0x10aa08ac2ff0476) (w 0x6ba08fc2b1056e 0x4cc0cb41af801e 0xe1a02ec05d038a 0xc5c190413385e2)) (q (w 0x9b61be804c84b7 0xa5e17d82ed059d 0x51c26884c301f9 0x3ac07781110412) (w 0x2fc02082ef028f 0xa9603683ba8533 0x51e05f84a5028d 0x5240a7813d0921)))) (q (q (q (w 0xec01981d0827b 0x29c1768147052e 0x75416a40a7817e 0x45c1b7414785fa) (w 0x82412b831501da 0x45e0b7820d02fe 0x1e20e8c1a904ad 0xc1c054407980e6)) (q (w 0x83603982a48153 0x2a206cc11101b1 0x65c09540a983be 0x28c02e818502fa) (w 0x446058829680bb 0xd1c1b5822506d9 0x31e08280c68257 0x41616681ed05a1))) (q (q (w 0x4dc0ea821f0155 0xcbc16782cd0692 0x2ae17d81590696 0x2aa02ec17100b9) (w 0x7b623180ab85d6 0x12d210fc34b026d 0x8cc18d422583aa 0xefc2408298852f)) (q (w 0x32c054429987d2 0xa9617284ea8153 0x5961ab832f02c9 0x1aa010c0210425) (w 0x1d4106406b84d6 0x51e1758146841b 0x29a088c0b70221 0x137c09e40a782de))))) (q (q (q (q (w 0x84e0d48214827b 0x6c61a383d50362 0xdba021c0a50085 0xc6189803103a2) (w 0x3e2016c02d0611 0x9ec1b741d182fe 0x45418e82930226 0xc5402682fb05d6)) (q (w 0xdcc1a381590412 0x95c06780ec822b 0x33e071817f0412 0x1192071c2090279) (w 0xda2076c3f305c6 0xa8c25981530152 0x82418a831a8153 0xdcc08a8159047a))) (q (q (w 0x73208ac2fb068e 0x24c13e413d83d6 0x2360b5808c8127 0x736104833d01f9) (w 0x7ae1448291035d 0x42e1a3810b0341 0xa9a0d0c1230925 0x12ba12bc287051e)) (q (w 0xb4a135c2c905ce 0x3f2143c30303b6 0x30426241138226 0x5e407340c18592) (w 0x4c0e540e782ee 0x7740ed820b001e 0xa24148814083b7 0xdf41468050851f)))) (q (q (q (w 0x3d40644051814a 0xccc19c82150096 0x2ac0a7814903a2 0x326070818302da) (w 0x75c175844106f1 0x914127414f85f6 0xa2405641d18512 0x12141a3819f02b2)) (q (w 0xa4e1198320833f 0x42c27983ed0119 0x236144824503a2 0x42e0b8804108f9) (w 0x5c61d782370641 0x50407e82b10461 0x60c0c2817d076e 0x13ec0cf81a309f6))) (q (q (w 0x3220cfc1a3090a 0xae41f1840d093e 0x68e27282d28193 0x5b407f42b58186) (w 0x67c06440ff8146 0x10ac0d484fa8193 0xbac0b241a9842a 0xa4a0b2c18505f6)) (q (w 0xa24148811d062e 0xbec0dd81fd02ca 0x5961e881ed07a2 0x6140cb80a30385) (w 0x65e1e8817d026e 0x65c10f80a30389 0x9520b2c3d102ca 0x96a011c2d30046)))))) (q (q (q (q (q (w 0x5f60be81fd026e 0x65e1e8818303d9 0xeaa0ddc2b70461 0x4840948321046e) (w 0xa24148811c8387 0x74e13a81d2823b 0x7320e7c20b039d 0xac411f41cd815e)) (q (w 0x6c427d80ad0512 0x32421740ad8812 0x5e09880168193 0x39c09340f581ea) (w 0x64409181b6824f 0x7fc0004123824e 0x39c0dc4001853e 0x3240cf83fc81cf))) (q (q (w 0xefc08f823e824f 0x6a20d8c485090e 0x6c4144811f0462 0x67c1df8485068e) (w 0x352064c0c9023f 0xf5407f419f82b6 0x84a07fc4270812 0x6a61a384fb0376)) (q (w 0x43c10c802d03c5 0xda40a984b305ae 0xa8c12f819300d2 0xf5424280ac805b) (w 0xb40cf841a80d3 0x11c415184dd0812 0x118c07f809d00d2 0x60c0eb802280d3)))) (q (q (q (w 0x126c1978331030a 0x49a011c2fb009a 0x8dc0ed40ad8192 0x18c09882550642) (w 0xc6a064c09b074a 0xafc07fc22905d6 0xefc1fe81cd0192 0xd241b183070046)) (q (w 0xa8c17d804d0662 0x5f40a04023815a 0xeda064c183076e 0xc8410f80b10346) (w 0xcbc1998363060e 0xa2417d80c902b2 0xad407e40c98522 0x5641a5832f0666))) (q (q (w 0xe9402380f50412 0xefc1fe842b0136 0xaec04b82290192 0x9fc1448291057a) (w 0x2b415182fb0046 0x484190402380d2 0x11e15f81b90452 0x88410e820d0129)) (q (w 0x136c0a28254812b 0x48409481708137 0x26c0ed83170372 0x10341f181cd013a) (w 0xcc400382fb07ea 0x126c0ba804d0692 0xc1c04e8046815b 0x126c0ba82fb06c6))))) (q (q (q (q (w 0x13d2056c0ad0546 0x62c0e340c98546 0xc4c0dc81b50242 0x5d417d840d0282) (w 0x6d40018046821f 0x10dc1058209062a 0x822001c17505f6 0x11e18b831307c6)) (q (w 0x6e409084bb0641 0xbec0878003008e 0x5d4148828904fe 0x3fc1604003815a) (w 0x68c06180fd062e 0xccc1f18437081a 0x5641a5848f065e 0x9fc17d809d0006))) (q (q (w 0x32405682910512 0x1a401180ad04fe 0x1a40cb81648007 0xf440d440238006) (w 0x1a4003811d080e 0x1141d540078006 0x25c04c818b012a 0x70c0dc841f0366)) (q (w 0x840ee81db062e 0x101c05782090136 0xbec02683310692 0x10941f983d100d2) (w 0xc003846b0046 0xb8414b402182ea 0xeac11b80f4808b 0x1240dc80970132)))) (q (q (q (w 0x101c10483170386 0x5d40108291023a 0xfcc1e8806905f6 0x860018023084a) (w 0x116076830f0089 0x64c20c806f02c1 0x8dc00b40478316 0x6dc04b80990756)) (q (w 0x3740658049008e 0x30c07e83170386 0x101c0d180b9018a 0xccc148811d008a) (w 0xd2c24d8327065e 0x1c235802102b2 0xf441f98023084a 0xe03482fb0006))) (q (q (w 0x4aa003c275049d 0x1a00bc33f033a 0x137c1db400783ae 0x8e13a83788043) (w 0x18c0b3807503e5 0xc1bf83e8808b 0xdcc1fc40478572 0x112024c2b90006)) (q (w 0x6c01382550656 0x12641fd813b01aa 0xb41f383b307ca 0x131a013c0470092) (w 0x9c13f82bd06e6 0x27415c800304b2 0xdfc2134027808e 0x2022c2b90006))))))) (q (q (q (q (q (q (w 0x2741518367042e 0x10f42368045004e 0xae4001837308e2 0x415181948003) (w 0xae4001837308e2 0x56c0824001808a 0xff2013c1d703de 0xdfc246814f00c6)) (q (w 0x11600082b90006 0x11e14e82810579 0x1c0f782eb0211 0x75c15e827f02b6) (w 0x9d424f814e800f 0xc00382a306e6 0x11404e80010572 0x1e1bf805c8003))) (q (q (w 0xdfc02e80b30215 0x77c12e40458002 0x9d402082f103ee 0xafc11480010093) (w 0x17604e842e809b 0x17404e811f07f9 0x17404e837a80bb 0x109a02ec045009a)) (q (w 0xb602e8045005a 0x10ac00b843307f9 0x12342078485011a 0x41df842f06f6) (w 0xafc1148048802f 0x1140008017013a 0x18c0674017805a 0x103c1fe804105e2)))) (q (q (q (w 0x12606d83fb077e 0x38c086811b01cd 0x7fc204806304a2 0x85c1798005053e) (w 0x36c1fd82bf01ca 0x114016804906ce 0xe7a00bc0170002 0x10c41f5805300c2)) (q (w 0x5a4246840f0082 0x5c04b809d01b6 0x5e0228001005a 0x400b8111000d) (w 0x9d417781f8800f 0xff2016c04103ae 0x5c00080a7000e 0x140a003c04d013a))) (q (q (w 0x664206401784ea 0xcd4112404581c2 0xefc03181c08093 0xae4022849d07fa) (w 0xa8c14d800101b6 0x120c0d34045800e 0x6d40c5836d0656 0x9d41b9844b02ea)) (q (w 0x45c0188140809b 0xc6178804106e6 0xc41db816f0951 0xb0411481f9049a) (w 0xbc4026827f0512 0xdcc24282750082 0x1c151829b0002 0xc6022809d008a))))) (q (q (q (q (w 0x1cc1e080bd0265 0x5bc071808b00da 0x9d4020840d093e 0xa8c000803107c6) (w 0xbbc2574001800e 0x75c09e81f4800f 0x30413a804100b6 0x74a018c26b0162)) (q (w 0x86c083800f0092 0x10401681d103ea 0x782016c1d704ea 0xc1f9841902f6) (w 0xc0df800108ca 0x101a022c0510002 0x130414a40498002 0x59c031801b06a6))) (q (q (w 0x11400180490276 0x31c1ae404580a2 0x79c0078303050e 0xf3401a822703e2) (w 0x75c0e8815b03de 0x91c19a833104e2 0x118a01ac28d09de 0x2a000c0510002)) (q (w 0xb2024c2330476 0x4022825905de 0x9c1a88002805b 0xb240eb82cd006a) (w 0x401682e70062 0xe04f84ca8003 0xa14161402782ea 0x41ce402d8552)))) (q (q (q (w 0x57409480148063 0xe7c0ba809d0372 0x132c00a403580ee 0x5d401a80970142) (w 0x561c883c3073e 0xd620280010805 0xd92022c2fb0549 0xc41ef404d8326)) (q (w 0xc60048011001a 0x2c405a816f0035 0x14e17584ae80a3 0x541e8828d0311) (w 0x1c41258051029a 0x2d407b839d076e 0x441e180fb0162 0x26018800d0012))) (q (q (w 0x2dc05882fb05a5 0x2dc0588052801b 0x5b400d83c88023 0x2d405883b70012) (w 0xedc0c180208013 0x52200ac3b702da 0xa840ff401b80c6 0x7a40f2800a8043)) (q (w 0x4bc0fe821e8063 0x13fc147405186fe 0xd62018035010a 0x1022029c03d0469) (w 0x18400e4035806a 0xd601a840a803b 0x1760b981010225 0x18617d82eb059d)))))) (q (q (q (q (q (w 0x10a034c28d04ad 0xdfc055404384ee 0x1be175811480db 0x1ce0c981290a21) (w 0xfba042c00108a5 0x1162046c3f70002 0x28411c409584e6 0x6a04dc05f08b2)) (q (w 0x6e40ba845901e2 0x254052808e8037 0xeb4094801a813f 0x6e20583f70136) (w 0x23c04a809d08d1 0x102c02f801b012e 0x6401383ac8037 0x661fb801b006e))) (q (q (w 0x99a00dc03d0301 0x5c03c80650672 0x9e0b7845904ea 0x1e400e83390205) (w 0x141a01bc08f003b 0x13a01ec063012a 0x13b411180430632 0xa2c0ec8039045e)) (q (w 0xb403c808302b6 0x29404a8241007a 0xab40398478805b 0xb41d68095047a) (w 0xfdc0b6842d037a 0x222016c46902de 0x18c052809f003a 0x76016846904e6)))) (q (q (q (w 0xb603180370111 0x91c25b80910421 0xae403180870036 0x1240f84037803a) (w 0x1184122826103be 0x1e403b81d90096 0xb401b80670106 0x5c00f801a805b)) (q (w 0x6200bc0630116 0x18c0408079004e 0xb4051842d003a 0x9e414180208033) (w 0x46200dc2c1057e 0x6c116822b008e 0x5dc0cd81230322 0x111423a81b902f2))) (q (q (w 0xfdc0948097003a 0x28c2168063004e 0x6e01680a1075a 0x6400d81bd002d) (w 0x5e00c80168037 0x5c0b7817b07ed 0x1ac1a0841d08e6 0x84423c827b04ca)) (q (w 0x1184125824308f6 0x28c21680190036 0x7415c8063005a 0x4da00bc45904ea) (w 0x4e40c1805101f2 0x6e0c180348033 0x71200ec00108a1 0x55a00cc1830032))))) (q (q (q (q (w 0xd200fc02b0052 0x1dc21f4021842a 0x3c00581ce804f 0x9f402a81ca8053) (w 0x24a016c24f09e6 0x9a01bc249055e 0x9a01cc1e504de 0x2341f8402783ca)) (q (w 0x9e1f78275004e 0xd24157807f0059 0x9a4286843b035e 0x2340f583f10486) (w 0x9c1f783b307ee 0xb603e8262804f 0xd201ec13f0069 0x2ec01a404382da))) (q (q (w 0x12e0a580348093 0xd2027c15f0069 0x18c01a40518292 0x16602c803480ab) (w 0xd202fc16f0069 0x5fc01a406382ce 0x19e05f803480cb 0xd2035c0c30069)) (q (w 0x61c01a4073818a 0x1f625e803480f3 0xd2040c4cf0069 0x82401a408386e2) (w 0x22e2688034810f 0xd2046c3370069 0x15c01a408f83de 0x1c6038803480af)))) (q (q (q (w 0xd2049c1c90069 0x6b401a40958286 0x27e0aa80348137 0xd2053c2990069) (w 0x5c01a406f80de 0x2ae06b8034802f 0x13a00cc0190069 0x394079403580c6)) (q (w 0x1b600d806c809f 0x2b60ea82fd02c5 0x15402883390045 0x2be211804300a3) (w 0x108c057801b08c1 0x117400183a88037 0x15404480a50142 0x9d402881750036))) (q (q (w 0x8a001c0730712 0xe02a80030156 0xfc4033808d000d 0xe22680550006) (w 0x44029827507b5 0x8cc014400780b6 0x914003808f041e 0x75c13a808100b6)) (q (w 0x4604f8026800f 0x6e0018063082d 0x9a011c0ef004d 0xf4025402980ce) (w 0xdfc00c403d80b2 0x5c05180150086 0x6603d8094802b 0x9a019c033004d))))))))) (q (q (q (q (q (w 0x25c0c7404381d6 0x1c40c6404b80c6 0xfa025c0630096 0x1d404c83ab00c6) (w 0x113a01fc04b012e 0x274025803f00aa 0x12e00481ca807f 0xe9c025800d072d)) (q (w 0x20c00083c2801b 0x81c15383a70096 0x600682050402 0xda006c2f1004d) (w 0x1c0374037869e 0x14609a80268097 0x9a024c049004d 0x4b4013405385da))) (q (q (w 0x106020802680b7 0x9a01dc03b004d 0x344013406782d6 0x206069802680df) (w 0x9a02fc05f004d 0x1c210402781d2 0x16c07e4083884e 0x340fb405180a2)) (q (w 0xbac208400d8082 0x364021408983aa 0xa4049408f8046 0x3f402480228127) (w 0x2015c06f0056 0x2e005800f0026 0x3e029802905a9 0xa009c02b004d)))) (q (q (q (w 0x16c011400380be 0x11e04e80468057 0x103a024c0150841 0x1ec01a406f802a) (w 0x240258450806b 0xa24005404b88b2 0x256132800a80f7 0x82043c009010d)) (q (w 0x2401840218012 0x25e004809a8063 0x17204cc0090349 0x24036405d8012) (w 0x146004805080db 0x32004c0090025 0x36137823303ca 0x142009c1ab0555))) (q (q (w 0x1ea01bc00b006e 0x12c22d40518522 0x143c016800080f7 0x1440ec80310566) (w 0x9a421d82530512 0x252016c50d0486 0xc613780770072 0x1461648341015a)) (q (w 0x7a03bc0650695 0x19c013804300ba 0x164000401f8102 0x194012805b0012) (w 0x3c045808d010e 0x14c01482fb0a12 0x51c01b80228013 0x14c014800d0082))))) (q (q (q (q (w 0x401d808e801b 0x1c101800c801f 0x17c00482b9001b 0x5ec22940098006) (w 0xca4018402388b6 0x8a012c061028e 0x1c20a8051000e 0x26003804b0012)) (q (w 0x2600480070899 0xae4006806d014d 0x15a001c003093a 0x11dc03f80010122) (w 0x37c01780890016 0xe401280b900e6 0x9bc21482e3019a 0xc00b801500a2))) (q (q (w 0x54211400180de 0x21a000c0090002 0x3c04580330056 0xf402980450a12) (w 0xe02f80170052 0x64c0bd80a90109 0x1054003845905d6 0x1c001807b000e)) (q (w 0x1c02440018002 0x7ec00b40018002 0x113c03d804d060e 0x1c00a84210002) (w 0x400384148003 0xe00a80828003 0xa40388053003d 0x403380930022)))) (q (q (q (w 0x21c035807c8013 0x18c01a80190132 0x6c0008345002e 0x13a005c00102a2) (w 0x361518217008e 0x9b4010801300d1 0x3e1be80770002 0x25c035807900f9)) (q (w 0x3422780a5001e 0x2c01f81a1024a 0x1d4031800908aa 0x1ec22c8001000e) (w 0x60018005000e 0xe00b80550059 0x117c001800108a1 0x400e40038002))) (w 0x3002e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2642016 : (runProg 5 (evenMask 217) (s2642016,get4 s2642016 0) p2642016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h76 h79 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2642016 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z1890 101),(R Z4037 u26 26),(R u1 Z6 1)⟩,⟨(R u76 Z597 76),(R u14 Z2333 14),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u85 Z1104 85),(R u120 Z2794 120),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1537,Z3306,Z1537,Z1537⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1988 101),(R Z4068 u42 42),(R u65 Z68 65)⟩,⟨(R u79 (R u76 Z808 76) 79),Z2387,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1182,(R u120 Z2909 120),Z1182,Z1182⟩,⟨Z1588,Z3898,Z1588,Z1588⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u120 Z2057 120),Z4089,(R u100 (R u76 Z187 76) 100)⟩,⟨Z925,(R (R (R Z2461 u44 44) u64 64) u176 176),Z925,Z925⟩,⟨(R u121 Z1274 121),(R u121 Z3039 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1655,Z3990,Z1655,Z1655⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z4131 u62 62),(R u76 Z500 76)⟩,⟨Z1018,Z2647,Z1018,Z1018⟩,⟨Z1393,Z3211,Z1393,Z1393⟩,⟨Z1782,Z4015,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1901 101),(R (R Z4042 u26 26) u50 50),(R u65 Z22 65)⟩,⟨(R u76 Z614 76),Z2361,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u85 Z1109 85),(R Z2829 u56 56),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1550 u78 78),Z3524,(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u65 Z116 65),Z2011,Z4072,(R u65 Z116 65)⟩,⟨(R u76 Z821 76),(R u79 Z2412 79),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1199,(R u121 Z2936 121),Z1199,Z1199⟩,⟨(R u79 Z1595 79),Z3908,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u79 Z346 79),(R u121 Z2102 121),Z4101,(R u79 Z346 79)⟩,⟨Z932,(R u121 Z2516 121),Z932,Z932⟩,⟨(R Z1337 u122 122),(R u121 Z3137 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3996 u42 42),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z532,(R u100 Z2251 100),(R Z4139 u62 62),Z532⟩,⟨Z1037,(R u120 (R u100 Z2679 100) 120),Z1037,Z1037⟩,⟨(R u76 Z1426 76),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u100 Z1800 100),Z4019,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1936 101),Z4051,(R u65 Z31 65)⟩,⟨(R u79 Z657 79),Z2372,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u85 Z1156 85),(R u120 Z2839 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1558,Z3668,Z1558,Z1558⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u100 Z2042 100),(R Z4081 u42 42),(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z2424 79),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1218 120),(R u121 Z2940 121),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u79 Z1599 79),Z3981,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨Z405,(R Z2166 u122 122),(R (R Z4116 u42 42) u50 50),Z405⟩,⟨Z968,(R Z2591 u122 122),Z968,Z968⟩,⟨Z1341,Z3198,Z1341,Z1341⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4000,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u76 Z542 76),(R u100 Z2260 100),(R Z4147 u50 50),(R u76 Z542 76)⟩,⟨(R u21 Z1049 21),(R u120 (R u100 Z2692 100) 120),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u76 Z1437 76),Z3262,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u100 Z1866 100),Z4024,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1970 37),Z4056,(R u65 Z63 65)⟩,⟨(R u14 Z791 14),(R Z2381 u78 78),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u85 Z1167 85),(R u120 Z2903 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1583,Z3821,Z1583,Z1583⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z2048 100),Z4085,(R u100 Z180 100)⟩,⟨Z883,Z2435,Z883,Z883⟩,⟨(R u120 Z1226 120),(R u121 Z2944 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3985,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z488 76),Z2170,(R (R Z4122 u42 42) u62 62),(R u76 Z488 76)⟩,⟨Z988,(R (R (R Z2616 u49 49) u59 59) u179 179),Z988,Z988⟩,⟨Z1389,(R Z3206 u122 122),Z1389,Z1389⟩,⟨(R u100 Z1753 100),Z4006,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u76 Z546 76),(R u37 Z2278 37),(R Z4167 u62 62),(R u76 Z546 76)⟩,⟨(R u85 Z1062 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u14 Z1514 14),(R u120 Z3298 120),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u100 Z1870 100),Z4033,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u101 Z1891 101),(R (R Z4039 u26 26) u42 42),(R u1 Z10 1)⟩,⟨(R u76 Z599 76),(R u14 Z2344 14),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u85 Z1106 85),Z2796,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1539,(R Z3313 u124 124),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1997 101),Z4069,(R u65 Z69 65)⟩,⟨(R u79 (R u76 Z809 76) 79),Z2388,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1187,(R u120 Z2910 120),Z1187,Z1187⟩,⟨(R u79 Z1589 79),Z3899,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z2093 121),Z4092,(R (R Z298 u69 69) u78 78)⟩,⟨Z927,Z2483,Z927,Z927⟩,⟨Z1325,(R u121 Z3040 121),Z1325,Z1325⟩,⟨Z1657,Z3991,Z1657,Z1657⟩⟩,⟨⟨(R u76 Z501 76),Z2218,(R Z4133 u50 50),(R u76 Z501 76)⟩,⟨Z1027,(R u60 Z2656 60),Z1027,Z1027⟩,⟨Z1421,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1421,Z1421⟩,⟨(R Z1788 u36 36),Z4016,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R Z1904 u69 69) 101),(R (R Z4048 u26 26) u62 62),(R u65 Z23 65)⟩,⟨(R u76 Z615 76),Z2366,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u85 Z1111 85),(R Z2830 u56 56),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1553,Z3613,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z117 65),Z2020,Z4074,(R u65 Z117 65)⟩,⟨Z830,(R u79 Z2417 79),Z830,Z830⟩,⟨Z1213,(R u121 Z2937 121),Z1213,Z1213⟩,⟨(R u79 Z1596 79),Z3909,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨Z402,(R u121 Z2106 121),Z4102,Z402⟩,⟨Z936,Z2586,Z936,Z936⟩,⟨(R Z1338 u122 122),(R u121 Z3138 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3997,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u76 Z2253 76),Z4140,(R (R Z533 u12 12) u15 15)⟩,⟨Z1039,(R u120 (R u100 Z2685 100) 120),Z1039,Z1039⟩,⟨(R u76 Z1428 76),Z3259,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u100 Z1801 100),Z4020,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1938 101),Z4052,(R u65 Z32 65)⟩,⟨(R u79 Z660 79),(R Z2377 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u85 Z1157 85),(R u120 Z2840 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1560,Z3689,Z1560,Z1560⟩⟩,⟨⟨(R u76 Z175 76),(R u120 (R u100 Z2043 100) 120),(R Z4082 u42 42),(R u76 Z175 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z2426 79),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1219,(R u121 Z2941 121),Z1219,Z1219⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3982,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2167 u122 122),(R Z4117 u42 42),(R u65 Z434 65)⟩,⟨Z970,(R Z2592 u122 122),Z970,Z970⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z3200,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1749 100),(R Z4001 u50 50),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u76 Z2262 76),(R Z4152 u62 62),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2716 21) 37),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1475 85),(R u120 Z3292 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u100 Z1867 100),Z4025,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1985 101),(R Z4057 u50 50),(R u65 Z64 65)⟩,⟨(R u14 Z792 14),Z2382,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u85 Z1168 85),(R u120 Z2906 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u79 Z1585 79),Z3825,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u76 Z181 76),(R u120 (R u100 Z2049 100) 120),Z4086,(R u76 Z181 76)⟩,⟨Z920,(R (R (R Z2456 u44 44) u64 64) u176 176),Z920,Z920⟩,⟨(R u121 Z1265 121),(R u121 Z3036 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1643,Z3986,Z1643,Z1643⟩⟩,⟨⟨(R u76 Z489 76),Z2188,(R Z4123 u42 42),(R u76 Z489 76)⟩,⟨Z989,(R (R (R Z2618 u49 49) u59 59) u179 179),Z989,Z989⟩,⟨Z1390,(R Z3207 u122 122),Z1390,Z1390⟩,⟨Z1755,Z4008,Z1755,Z1755⟩⟩,⟨⟨(R u76 Z548 76),(R u101 Z2304 101),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u85 Z1069 85),(R u120 Z2790 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1527,(R u120 Z3299 120),Z1527,Z1527⟩,⟨(R u37 Z1878 37),(R Z4034 u26 26),(R u37 Z1878 37),(R u37 Z1878 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u101 Z1894 101),(R Z4040 u26 26),(R u1 Z11 1)⟩,⟨(R u76 Z612 76),Z2356,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u85 Z1107 85),Z2797,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1541,Z3359,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1998 101),Z4070,(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z810 76) 79),Z2390,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1193,(R u120 Z2911 120),Z1193,Z1193⟩,⟨(R u79 Z1591 79),Z3903,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u79 Z334 79),(R u121 Z2096 121),(R Z4099 u62 62),(R u79 Z334 79)⟩,⟨Z929,Z2486,Z929,Z929⟩,⟨Z1331,(R u121 Z3041 121),Z1331,Z1331⟩,⟨Z1658,Z3992,Z1658,Z1658⟩⟩,⟨⟨Z505,Z2219,Z4134,Z505⟩,⟨Z1031,(R u120 Z2674 120),Z1031,Z1031⟩,⟨Z1422,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1422,Z1422⟩,⟨(R u100 Z1796 100),(R Z4017 u26 26),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1907 37),(R Z4049 u26 26),(R u65 Z26 65)⟩,⟨(R u76 Z616 76),Z2367,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1129,(R u120 Z2837 120),Z1129,Z1129⟩,⟨Z1554,Z3645,Z1554,Z1554⟩⟩,⟨⟨Z139,Z2026,(R Z4077 u62 62),Z139⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z2418 79),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1215 120),(R u121 Z2938 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1597,(R Z3916 u62 62),Z1597,Z1597⟩⟩,⟨⟨Z403,Z2161,(R Z4114 u42 42),Z403⟩,⟨Z945,(R Z2588 u122 122),Z945,Z945⟩,⟨(R Z1339 u122 122),(R u121 Z3144 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3998,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R u76 Z2256 76),(R Z4142 u50 50),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1040,(R u120 Z2686 120),Z1040,Z1040⟩,⟨(R u76 Z1432 76),Z3260,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z1817,Z4021,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1940 101),(R Z4054 u42 42),(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 Z775 79),(R Z2378 u78 78),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u85 Z1159 85),(R u120 Z2841 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1562,Z3753,Z1562,Z1562⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u120 Z2045 120),Z4083,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z2427 79),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u120 Z1221 120),(R u121 Z2942 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z3983 u26 26),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2168 u122 122),(R Z4118 u42 42),(R u65 Z437 65)⟩,⟨Z979,(R Z2593 u122 122),Z979,Z979⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z3204,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1750 100),(R Z4002 u50 50),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u100 (R u76 Z2264 76) 100),(R Z4158 u62 62),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u85 Z1060 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1500,Z3293,Z1500,Z1500⟩,⟨(R u100 Z1868 100),(R Z4026 u50 50),(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1986 101),(R Z4063 u62 62),(R u65 Z65 65)⟩,⟨(R u14 Z793 14),Z2383,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u85 Z1169 85),(R u120 Z2907 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1586,Z3854,Z1586,Z1586⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u120 (R u100 Z2054 100) 120),(R Z4087 u50 50),(R u100 (R u76 Z182 76) 100)⟩,⟨Z923,(R (R (R Z2458 u44 44) u64 64) u176 176),Z923,Z923⟩,⟨(R u121 Z1268 121),(R u121 Z3037 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1646,Z3987,Z1646,Z1646⟩⟩,⟨⟨Z495,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4124,Z495⟩,⟨(R (R Z1011 u28 28) u148 148),Z2643,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1391,(R Z3209 u122 122),Z1391,Z1391⟩,⟨Z1758,(R Z4013 u62 62),Z1758,Z1758⟩⟩,⟨⟨(R u79 Z551 79),Z2325,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2791 120),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1530,(R u120 Z3304 120),Z1530,Z1530⟩,⟨(R u37 Z1882 37),(R Z4035 u26 26),(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u101 Z1898 101),(R Z4041 u26 26),(R u1 Z16 1)⟩,⟨(R u76 Z613 76),Z2358,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u85 Z1108 85),Z2806,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1544,Z3425,Z1544,Z1544⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1999 101),(R Z4071 u50 50),(R u65 Z71 65)⟩,⟨(R u76 Z820 76),(R Z2406 u15 15),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1196,(R u121 Z2935 121),Z1196,Z1196⟩,⟨Z1592,Z3905,Z1592,Z1592⟩⟩,⟨⟨(R u79 Z335 79),(R u121 Z2100 121),(R Z4100 u62 62),(R u79 Z335 79)⟩,⟨Z930,Z2487,Z930,Z930⟩,⟨(R Z1336 u122 122),(R u121 Z3132 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1659,(R Z3995 u42 42),Z1659,Z1659⟩⟩,⟨⟨Z512,Z2221,Z4136,Z512⟩,⟨Z1036,(R u100 Z2676 100),Z1036,Z1036⟩,⟨(R u76 Z1423 76),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u100 Z1798 100),Z4018,(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1933 101),Z4050,(R u65 Z27 65)⟩,⟨(R u76 Z617 76),Z2369,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u21 Z1142 21),(R u120 Z2838 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1557,Z3661,Z1557,Z1557⟩⟩,⟨⟨Z141,(R (R Z2034 u36 36) u56 56),Z4078,Z141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z2421 79),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1217 120),(R u121 Z2939 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u79 Z1598 79),Z3917,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z404,(R Z2164 u122 122),(R Z4115 u42 42),Z404⟩,⟨Z967,(R Z2589 u122 122),Z967,Z967⟩,⟨(R Z1340 u122 122),(R u121 Z3150 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3999,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u76 Z541 76),(R u100 (R u76 Z2258 76) 100),(R Z4143 u50 50),(R u76 Z541 76)⟩,⟨Z1041,(R u100 Z2689 100),Z1041,Z1041⟩,⟨(R u76 Z1434 76),Z3261,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u100 Z1865 100),(R Z4023 u42 42),(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z1961 37),Z4055,(R u65 Z62 65)⟩,⟨Z777,(R Z2379 u78 78),Z777,Z777⟩,⟨(R u85 Z1166 85),(R u120 Z2842 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u79 Z1582 79),Z3756,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z2047 120),Z4084,(R u76 Z178 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z2428 79),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u120 Z1223 120),(R u121 Z2943 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3984 u26 26),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z455,(R Z2169 u122 122),(R Z4119 u42 42),Z455⟩,⟨Z980,Z2613,Z980,Z980⟩,⟨Z1388,(R Z3205 u122 122),Z1388,Z1388⟩,⟨(R u100 Z1752 100),Z4003,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u100 (R u76 Z2267 76) 100),Z4161,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u85 Z1061 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R u14 Z1503 14),Z3294,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u100 Z1869 100),(R Z4032 u62 62),(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1987 101),Z4066,(R u65 Z67 65)⟩,⟨Z797,Z2385,Z797,Z797⟩,⟨Z1180,(R u120 Z2908 120),Z1180,Z1180⟩,⟨(R u79 Z1587 79),Z3866,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u120 (R u100 Z2056 100) 120),(R Z4088 u50 50),(R u100 (R u76 Z185 76) 100)⟩,⟨Z924,(R (R (R Z2460 u44 44) u64 64) u176 176),Z924,Z924⟩,⟨(R u121 Z1271 121),(R u121 Z3038 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1654,Z3988,Z1654,Z1654⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z4125 u50 50),(R u76 Z499 76)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2645,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1392,(R Z3210 u122 122),Z1392,Z1392⟩,⟨Z1765,(R Z4014 u62 62),Z1765,Z1765⟩⟩,⟨⟨(R u79 Z556 79),Z2329,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1103 85),(R u120 Z2793 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1533,(R u120 Z3305 120),Z1533,Z1533⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4036 u26 26),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2642016 ok2642016)
