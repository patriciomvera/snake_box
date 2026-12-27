import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 5033730115) (lf 9371954918371161129118)) (node (node (lf 810733705035423890) (lf 102264782405656) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446953) (lf 1663051) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 123709085573321) (lf 131407411994799)) (node (node (lf 2886000675) (lf 2031736) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 51683154018330) (lf 8523726942))) (node (node (node (lf 13423149193) (lf 3309863) (lf 13423149193) (lf 13423149193)) (lf 129205167055019) (lf 112713432342723) (lf 141302345375905)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026328744) (lf 1053962173263995074) (lf 62129722712109)) (node (node (lf 1286293) (lf 138551351017536) (lf 1286293) (lf 1286293)) (lf 136901614297269) (lf 5839151171) (lf 132507192107185)) (node (node (lf 99517413499043) (lf 139654620758136) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 16980386005) (lf 141304359002305))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 56630687948871) (lf 468430992672604198)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (lf 252230719546621972) (lf 1941709) (lf 1080994218401956012)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 1761367) (lf 9445818463007429755056)) (node (lf 96218610196643) (lf 105015911309471) (lf 53332690001951) (lf 9482770506747171569856))) (node (node (node (lf 46730922074131) (lf 3211615) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 44535120453701) (lf 66527500509225)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 16040714443) (lf 61030076833839)) (node (node (lf 10625756967207516225564) (lf 1785946) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12752216218) (lf 119311441666201) (lf 2039929)) (node (lf 97318121824421) (lf 292768064666533920) (lf 123710025195679) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 5570617411) (lf 6510329936)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 11216124835161333661736) (lf 12175328513094859710530) (lf 486447590205374506)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (lf 66524816023605) (lf 132505178579145) (lf 9372026984762366017710)) (node (node (lf 3615787041520735256611) (lf 131956831289446) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1564735) (lf 14698504347) (lf 69826371108926))) (node (node (node (lf 147339658756124) (lf 3178801) (lf 147339658756124) (lf 147339658756124)) (lf 1053944579064422562) (lf 954875284611965122) (lf 6913024035)) (node (node (lf 118208171532435) (lf 119858042454056) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 5436448837) (lf 68727060930605)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 102157552558725185994768402) (lf 132507191877809)) (node (lf 98967590576290) (lf 69823216672799) (lf 16980287693) (lf 141304224751857))) (node (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 118210990497987) (lf 16040911015)) (node (node (lf 88520954912905) (lf 1474612) (lf 88520954912905) (lf 88520954912905)) (lf 101167217803412) (lf 7449747535) (lf 1957999)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 52232641372183) (lf 6577340466)) (node (lf 127005338443943) (lf 140200551833775) (lf 69825364451415) (lf 3187075))) (node (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 50031738707987) (lf 128655075131446) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 123708011454623) (lf 138553095848026) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 119311307448473) (lf 16712016057)) (node (lf 101716168335497) (lf 141300197744825) (lf 140202833862863) (lf 3162383)))) (node (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 13624713411) (lf 6510215200)) (node (node (lf 47832447000599) (lf 128653061865496) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 2214830101) (lf 117660629778496) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 1080978823360118984) (lf 1974385)) (node (node (lf 93469629776035) (lf 131957099724906) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956091) (lf 16980386011) (lf 141304358887615))) (node (node (node (lf 13691617436) (lf 3178809) (lf 13691617436) (lf 13691617436)) (lf 4094009387) (lf 116561924391109) (lf 1892455)) (node (node (lf 963870386419859607) (lf 128654135607336) (lf 963870386419859607) (lf 963870386419859607)) (lf 3959840803) (lf 13758980293) (lf 132507057873101)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 5704925204) (lf 141303419314385)) (node (lf 30239724216359) (lf 106115691405487) (lf 1135030265628426396) (lf 141304224686273))) (node (node (node (lf 5570224147) (lf 3195211) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 127008023060679) (lf 66528037642343)) (node (node (lf 101715631349897) (lf 136351522422836) (lf 101715631349897) (lf 101715631349897)) (lf 34638441930775) (lf 7449731143) (lf 62129856929839)) (node (node (lf 53328528793625) (lf 1753174) (lf 53328528793625) (lf 53328528793625)) (lf 33539064422427) (lf 51682885550102) (lf 2039991)) (node (lf 1035927981531652258) (lf 9371810785588751548574) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 128107668906181) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 139650191573046) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 53331750395977) (lf 132507192090831)) (node (node (lf 123708011454617) (lf 128657893703776) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 136904298930329) (lf 1024108)) (node (lf 128104984289445) (lf 141300197630113) (lf 122610245099679) (lf 3293455)))) (node (node (node (node (lf 145140367032329) (lf 3227941) (lf 145140367032329) (lf 145140367032329)) (lf 129204227498147) (lf 46734143692867) (lf 17248821465)) (node (node (lf 10256777031044749778962) (lf 139648178307096) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030833321) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 10537361557) (lf 126456722931776) (lf 10537361557) (lf 10537361557)) (lf 94298575369917379513745432) (lf 6107603027) (lf 508967238281003088)) (node (node (lf 1315075283132653602) (lf 136355548954736) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 69823350956079) (lf 14698586269) (lf 17114587327))) (node (node (node (lf 148439304618014) (lf 3277117) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 47834058006599) (lf 56631493189671)) (node (node (lf 252219172996694036) (lf 139649252048936) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834773) (lf 1712333) (lf 139104396091597)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 14564368581) (lf 9445818464107210014896)) (node (lf 56628540137507) (lf 106115691372703) (lf 69825498701915) (lf 141303956119745))) (node (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 1035945575462789314) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 105565330604086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945638) (lf 14966989007) (lf 69826572574799)) (node (node (lf 53330676293661) (lf 136353804124246) (lf 53330676293661) (lf 53330676293661)) (lf 270248416591036442) (lf 119311441764505) (lf 1892567)) (node (lf 3837174995301750325284) (lf 1581121) (lf 105785658223678075989245982) (lf 3211529))) (node (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 102815008776339) (lf 117660227125306) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 12396644407632502292552) (lf 132507192058031)) (node (node (lf 1008911880453062808) (lf 139653010145376) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860061) (lf 9150593986187843141784) (lf 17249050861)) (node (lf 128105521160329) (lf 1153027620231053472) (lf 140202699579551) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 5570601027) (lf 9371954918370892693662)) (node (node (lf 954848893111279762) (lf 105563317338136) (lf 954848893111279762) (lf 954848893111279762)) (lf 11215908654132681343016) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 981871590655615122) (lf 128655343566906) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 132505178595529) (lf 140203773485263)) (node (node (lf 3422871587) (lf 2064508) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 50033282596890) (lf 8523726910))) (node (node (node (lf 368669) (lf 3162411) (lf 368669) (lf 368669)) (lf 129205167022243) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 109962437656616) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 1679437) (lf 68726792478797)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 5839151123) (lf 141303419363561)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 15101239453) (lf 141304358904033))) (node (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 12027664488512367419458) (lf 495453140528185382)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 101716973625493) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 52232641470535) (lf 811091)) (node (lf 100616656707747) (lf 140200551866551) (lf 69825498701903) (lf 9482770504547611443392))) (node (node (node (lf 46732801122323) (lf 3277151) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 468418346611163204) (lf 132506789404873)) (node (node (lf 50031738724379) (lf 123157516910646) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 14966972615) (lf 69826438324303)) (node (node (lf 106113677910173) (lf 126458467762266) (lf 106113677910173) (lf 106113677910173)) (lf 104466155389082) (lf 136904298930389) (lf 17249018089)) (node (lf 101716168335525) (lf 292768064398032928) (lf 123710025162959) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 6644359235) (lf 6510329888)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 113813212455107) (lf 495454789460115498)) (node (node (lf 2214830107) (lf 139650460008506) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 122060489179290) (lf 17249067247))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 112163609419970) (lf 7181459523)) (node (node (lf 819742003801809042) (lf 123156577386536) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959873587) (lf 7315529805) (lf 13429734148749316948012)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 1744981) (lf 141303419347177)) (node (lf 1368103) (lf 96111964126363120197550110) (lf 16980287645) (lf 141304224751841))) (node (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 1062946280693907620) (lf 127007083520195) (lf 15503777959)) (node (node (lf 101715631349909) (lf 126455917625396) (lf 101715631349909) (lf 101715631349909)) (lf 12148048020) (lf 6375989323) (lf 62129856929895)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 51682885648454) (lf 2089209)) (node (lf 819750800968704162) (lf 140200551833759) (lf 52232909938719) (lf 3195139))) (node (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 10404224882845128286226) (lf 131953610063926) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292327) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 106113677893785) (lf 139652607492186) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 136903762026649) (lf 141303956185273)) (node (lf 128105521160359) (lf 106115691323553) (lf 140202833862815) (lf 3211535)))) (node (node (node (node (lf 40134926082057) (lf 3293473) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 13624729795) (lf 123710025113761)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 4093911069) (lf 119859653066816) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 1080987069898670284) (lf 62129856946281)) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 15101288605) (lf 141304358756543))) (node (node (node (lf 385055) (lf 3309881) (lf 385055) (lf 385055)) (lf 7315234859) (lf 1630279) (lf 57731273482279)) (node (node (lf 963870386419851410) (lf 131952670539816) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959840787) (lf 1679563) (lf 132507057873069)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 46734747664404) (lf 141303419314353)) (node (lf 56628003282983) (lf 106115691405471) (lf 1826911) (lf 141304224555201))) (node (node (node (lf 3025491222364862709779) (lf 3244363) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 118211393151171) (lf 62129454243913)) (node (node (lf 119309428072601) (lf 138550545711156) (lf 119309428072601) (lf 119309428072601)) (lf 34638307680295) (lf 7449862223) (lf 69826572574823)) (node (node (lf 53330676293663) (lf 126458199326806) (lf 53330676293663) (lf 53330676293663)) (lf 2287666513556575436826) (lf 14967038151) (lf 2089191)) (node (lf 1384489) (lf 9371810785588751483038) (lf 69825364418591) (lf 3326211))) (node (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 128106595131529) (lf 1117024664621465800)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 62127843418185) (lf 132507192090799)) (node (node (lf 864779649745649816) (lf 131956428636256) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504349) (lf 136903761928345) (lf 8389492796)) (node (lf 128105521160357) (lf 869299194036617376) (lf 140202699612367) (lf 3326223)))) (node (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 46734412128323) (lf 17248821457)) (node (node (lf 87421443301523) (lf 98967321215016) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1286299) (lf 128655746220096) (lf 1286299) (lf 1286299)) (lf 106115288719541) (lf 5704933443) (lf 508967238281003056)) (node (node (lf 1315079681447600162) (lf 138554572243056) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 69823350956063) (lf 16980336845) (lf 1153061708313116862))) (node (node (node (lf 1433759) (lf 3211583) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 252219172996694024) (lf 100067638165556) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661720085) (lf 15906513101) (lf 139104396091565)) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 14564368533) (lf 8892402629997261095088)) (node (lf 56628540203047) (lf 140200686117039) (lf 53332690034719) (lf 141303419248833))) (node (node (node (lf 84672462880915) (lf 3342673) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 1035945575865450695) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 109963377180726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945622) (lf 16040730831) (lf 69826572574767)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 279255615845777434) (lf 123709622509769) (lf 1892535)) (node (lf 3837174991453258285064) (lf 35738356260897) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 8560262138234951729288) (lf 61030211084363)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 12396716465226540220488) (lf 140203907735759)) (node (node (lf 2617548835) (lf 1884262) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 1794139) (lf 17181941996)) (node (lf 6789194545579406164104) (lf 9445602264933327044768) (lf 9371954918371161194702) (lf 3277077))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 6644342851) (lf 9371950412022486253726)) (node (node (lf 954862087519248530) (lf 109961363914776) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124826914795126824) (lf 58829979607107) (lf 495455339820105770)) (node (node (lf 981886983952629915) (lf 131953878499386) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 132506252353743) (lf 140203773485231)) (node (node (lf 6644097059) (lf 2080894) (lf 6644097059) (lf 6644097059)) (lf 95507501207548606221221916) (lf 14967070923) (lf 8523595838))) (node (node (node (lf 630813) (lf 3195179) (lf 630813) (lf 630813)) (lf 837765199746654370) (lf 117111747289283) (lf 7181492323)) (node (node (lf 118209782161559) (lf 116559507521576) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 5167996997) (lf 68726792478765)) (node (node (lf 2214846491) (lf 116561655005256) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 6107586627) (lf 132507192074449)) (node (lf 94569275629730) (lf 69823216705567) (lf 16980385997) (lf 141304358904001))) (node (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 12027736546106405347394) (lf 495452590436827174)) (node (node (lf 88520954929289) (lf 117659824472116) (lf 88520954929289) (lf 88520954929289)) (lf 12349513892) (lf 5436465223) (lf 1135037413930401964)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 52232641470487) (lf 811059)) (node (lf 127004935774371) (lf 140200551866543) (lf 69825498701855) (lf 9482761497348356702400))) (node (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 468418346611163144) (lf 132506789404841)) (node (node (lf 32437673615379) (lf 1490998) (lf 32437673615379) (lf 32437673615379)) (lf 12819308727) (lf 16040714439) (lf 69826438324271)) (node (node (lf 106113677910169) (lf 131956025983066) (lf 106113677910169) (lf 106113677910169)) (lf 12550750362) (lf 123709622493337) (lf 17249018041)) (node (lf 128104447402149) (lf 292766964886405152) (lf 140202833862871) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 5570650179) (lf 53332622835744)) (node (node (lf 30238650343447) (lf 1245208) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 1946378261) (lf 109964048269376) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 132506252353737) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 138553901154406) (lf 11476967587) (lf 11476967587)) (lf 35738356244527) (lf 15101288661) (lf 17249067231))) (node (node (node (lf 1679517) (lf 3309873) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 116561655931074) (lf 7181459491)) (node (node (lf 963857191877664914) (lf 1376296) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691405347) (lf 7315497029) (lf 13429788193594314162220)) (node (node (lf 2080595991) (lf 1638472) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 46734814781461) (lf 132507057856721)) (node (lf 30239321546787) (lf 96114251527134608856825886) (lf 1008926177527169180) (lf 141304224751809))) (node (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 128654940913716) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 7449731147) (lf 69826572574827)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399027) (lf 51682885648406) (lf 2040039)) (node (lf 1035927981128999074) (lf 7084410014100092207262) (lf 69825364451407) (lf 3219847))) (node (node (node (lf 10182836931263069331474) (lf 3309933) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452267) (lf 119310502125705) (lf 136905372803241)) (node (node (lf 10404368998033204142098) (lf 136351656640566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 53331750412361) (lf 132507192090855)) (node (node (lf 123705863938201) (lf 1835104) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 136904298930377) (lf 1153058409375531192)) (node (lf 128104447402121) (lf 141300197744817) (lf 122610245099727) (lf 3244303)))) (node (node (node (node (lf 145138219417609) (lf 3178789) (lf 145138219417609) (lf 145138219417609)) (lf 129204361732267) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 123158187999296) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 1080987069898653896) (lf 62129856946257)) (node (node (lf 29139809902627) (lf 138554169589866) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211743) (lf 14698586317) (lf 17114718431))) (node (node (node (lf 647199) (lf 3178813) (lf 647199) (lf 647199)) (lf 4094042157) (lf 47833655337027) (lf 61029808365639)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 15906480331) (lf 139104127639757)) (node (node (lf 6375596055) (lf 138551887888456) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 46734747664404) (lf 132506789224625)) (node (lf 56628540153895) (lf 140200686117051) (lf 53332690034775) (lf 141303956250849))) (node (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 6789122479188201341064) (lf 139650057355316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 14027448523) (lf 62129856897103)) (node (node (lf 35736342732825) (lf 128657222615126) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205636650) (lf 999917878962077846) (lf 2089175)) (node (lf 57727649128485) (lf 9371810785588483047582) (lf 105784551419033653416149022) (lf 3350935))) (node (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 8560262142083443769540) (lf 1117024664621465768)) (node (node (lf 120407060603027) (lf 109963645616186) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 1008894837821505688) (lf 136354475212896) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860085) (lf 9150593986187843240088) (lf 1024060)) (node (lf 101716705222793) (lf 1153027620231119024) (lf 140202699612319) (lf 3178773)))) (node (node (node (node (lf 11275534473) (lf 3211559) (lf 11275534473) (lf 11275534473)) (lf 102816082649251) (lf 46734412161093) (lf 15101206689)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 5704933395) (lf 508967238012370992)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 16980336797) (lf 141304359002353))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 56630687899719) (lf 495453140528414790)) (node (node (lf 252219172996677640) (lf 102266661453876) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524986916) (lf 1679557) (lf 1135039063399416012)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 14295802005) (lf 9445818464107209818288)) (node (lf 10846928735012546469922) (lf 140200686117023) (lf 53332690001999) (lf 9482770506747171700960))) (node (node (node (lf 1220629) (lf 3277139) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1035945575865442498) (lf 66528037642313)) (node (node (lf 7969822190145161576584) (lf 116560447045686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252231819058266134) (lf 13893198023) (lf 69826438324327)) (node (node (lf 10625612834976808796184) (lf 139652339056726) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105015911211163) (lf 136904298930391) (lf 1761463)) (node (lf 3837174995301750325256) (lf 35738356162593) (lf 123710025195727) (lf 3178765))) (node (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 114912858317001) (lf 140203907735727)) (node (node (lf 2885984291) (lf 1917034) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 51683154083914) (lf 2089087)) (node (lf 8560118009301034123428) (lf 1153027619828400288) (lf 8265145767599913156766) (lf 3326229))))) (node (node (node (node (node (lf 141841429446674) (lf 3195163) (lf 141841429446674) (lf 141841429446674)) (lf 1400875) (lf 5033746499) (lf 1843297)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 11216124835161333678124) (lf 12175256455500821782594) (lf 495455339819909162)) (node (node (lf 981886983818403986) (lf 136351925076026) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542169) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 6644129827) (lf 128658296356966) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 14967070875) (lf 69826371108926))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (lf 1053937981860438178) (lf 117111747322053) (lf 6913024067)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 7315497035) (lf 68727060930637)) (node (node (lf 2214846487) (lf 117661166649416) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 6107586579) (lf 132507192074417)) (node (lf 98967322140834) (lf 69823216672815) (lf 16980385949) (lf 141304358772929))) (node (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 113812943986883) (lf 16040927463)) (node (node (lf 101715631349911) (lf 123157382692916) (lf 101715631349911) (lf 101715631349911)) (lf 12349513876) (lf 6376005711) (lf 1135039063399170220)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 47834326425623) (lf 679987)) (node (lf 100617059377319) (lf 140200551866527) (lf 52232909938767) (lf 3162371))) (node (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 468418346611146760) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (lf 12416639143) (lf 16040845519) (lf 69826438291535)) (node (node (lf 123705863954585) (lf 136354072559706) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 136903762026697) (lf 16712016089)) (node (lf 128104984289447) (lf 106115691389105) (lf 123710025162911) (lf 3326221)))) (node (node (node (node (lf 13020446866) (lf 3211553) (lf 13020446866) (lf 13020446866)) (lf 10994736874783114616866) (lf 13356277955) (lf 53332622835744)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 4093878299) (lf 116561118134336) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 1008921229322191048) (lf 9372022478413690945710)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 15101288653) (lf 17249067199))) (node (node (node (lf 1679533) (lf 3195187) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 116561924366530) (lf 13060772241828601151522)) (node (node (lf 963870386017198226) (lf 126455112319016) (lf 963870386017198226) (lf 963870386017198226)) (lf 3691405331) (lf 14027432139) (lf 139104396091627)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 5704925252) (lf 132507057856689)) (node (lf 56627600613411) (lf 106115691405495) (lf 1135026967093543068) (lf 141304224686305))) (node (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 127007486189767) (lf 1908841)) (node (node (lf 119309428007061) (lf 131953475846196) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 6375989319) (lf 62129856929871)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 47834259308566) (lf 2040023)) (node (lf 1035927981531660455) (lf 9371810785588751548590) (lf 69825364451359) (lf 3227907))) (node (node (node (lf 10182981046451145187346) (lf 3342701) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226791) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 62128917192783) (lf 140203907735787)) (node (node (lf 123708011454621) (lf 126458870415456) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 123709622395033) (lf 2072701)) (node (lf 97318121808009) (lf 141300197744801) (lf 140202699612375) (lf 3260687)))) (node (node (node (node (lf 145140366901257) (lf 3195173) (lf 145140366901257) (lf 145140366901257)) (lf 102815948431523) (lf 1613893) (lf 15101272273)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 106114751766697) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 10805813403) (lf 1572928) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 5839167571) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 139653681234026) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 16980336853) (lf 17114718399))) (node (node (node (lf 647215) (lf 3195197) (lf 647215) (lf 647215)) (lf 7315267629) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 14027432133) (lf 139104127639725)) (node (node (lf 6375858207) (lf 139651399532616) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5704810516) (lf 9445818464107210014928)) (node (lf 56628003266595) (lf 106115691372719) (lf 53332690034767) (lf 141303956250817))) (node (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 14027448519) (lf 62129856897071)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636634) (lf 119311441764553) (lf 2089143)) (node (lf 2066251531580122365960) (lf 9371806279240076607646) (lf 105785658228184424664121374) (lf 3178761))) (node (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 7969930299079227113608) (lf 1117020816129196200)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 1008911880453079196) (lf 138553498501216) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 9150562459341049888920) (lf 8389492796)) (node (lf 128105521225897) (lf 1153027620231119008) (lf 140202699579599) (lf 3195157)))) (node (node (node (node (lf 13423018121) (lf 3227943) (lf 13423018121) (lf 13423018121)) (lf 129204361715875) (lf 1459208065542299714) (lf 123709622460577)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912544936) (lf 1053962173398221003) (lf 62129722712141)) (node (node (lf 1319069) (lf 136352327729216) (lf 1319069) (lf 1319069)) (lf 101717107974297) (lf 6107619411) (lf 508966138500743216)) (node (node (lf 99517145063587) (lf 138555109113976) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 15101239501) (lf 141304359002337))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 56630687883331) (lf 495453140528414758)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986900) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 14966595743) (lf 1736788) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 118761551593620) (lf 9445818464106941382832)) (node (lf 10847144907794660253730) (lf 105015911309487) (lf 69825498701911) (lf 9482770506747171700928))) (node (node (node (lf 29138736029715) (lf 3162463) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1646665) (lf 66528037642281)) (node (node (lf 7969822190145161560200) (lf 117659958689846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913847318) (lf 14966972619) (lf 61030076833871)) (node (node (lf 10625756950164884652056) (lf 123159932829786) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12752216234) (lf 123709622509721) (lf 1144050660230742198)) (node (lf 3837174995301750308872) (lf 292768064666533936) (lf 140202833862875) (lf 3195149))) (node (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 8560262142083443753096) (lf 59930565173323)) (node (node (lf 120409073868947) (lf 1523770) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 132505178595533) (lf 131407411994831)) (node (node (lf 6644080675) (lf 1966192) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 51683154083866) (lf 69826438225983)) (node (lf 8560081976655523119240) (lf 4765294659) (lf 9371954918371161194654) (lf 3162391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26044bd865112fd 0xbdc17e88be934b 0x25043288944934f 0x2364189889c9353) (w 0x26b618488d89357 0x3724d7c07d0a7d 0x104434849b18652 0x26d63f580389367)) (q (w 0xe43e588790fd5 0x6e40dd89b7800e 0x26ee24984149373 0x1e0a4dec37b0ee5) (w 0x1ad401849bf8742 0x21dc3ee46b58d6e 0x270600380290f8e 0x126434b49c380d6))) (q (q (w 0x1f1e3e38006938b 0x18fa4e3c7c900c6 0x1f343ef49c98d96 0x1fac4e5c0290f9b) (w 0x273e3818040939b 0x9bc0c849d18e0a 0x27562cd803093a7 0x17d44ebc5f30081)) (q (w 0x276e0da82d893b3 0x5324eec09105b5 0x17429849df82f2 0x25404989b893c3) (w 0xf1c1e2804093c7 0x279e109836293cb 0x12d625a82430061 0x1a624f4c2730081)))) (q (q (q (w 0x1bdc02049eb8dda 0x27be111869893db 0x1dea4f4c4e513d1 0x11042a549f18f42) (w 0x21322e3c51f0b8e 0x134c31e484d90ea 0x207a4f9c4410a96 0x10ec31e481f90ea)) (q (w 0x27de1b4835493eb 0x1e124fcc29d07f9 0xed41b049fb8b72 0x27fe24b858a93fb) (w 0xdbc3ba4a018bda 0x281628b85329407 0x281e37d85050e79 0x1e02504c29d07f5))) (q (q (w 0x13443c04a0b8db2 0x21e44034a0d8a96 0xe407687eb100f 0x1e142698782941f) (w 0x284e0a583d49423 0x1912402c8771009 0x1b4c3c14a158dba 0x286635d8030942f)) (q (w 0x183c264c4c90f01 0x9bc0204a1b8b86 0x287e2df8784943b 0x2862510c3c306c1) (w 0x1b9c3c046b98d72 0x288e15182c09433 0x15fa512c0ff0b15 0x1fca513c51f0b6a))))) (q (q (q (q (w 0x219c3eac0390faa 0xcb414e83f28fe7 0x217e43b885e9453 0x28224fcc32d13f1) (w 0x131c2644a2b865a 0x28b621e863c8993 0x20da517c6250ca2 0x21c441e483790f2)) (q (w 0xe41d5883d8fde 0x28ce1cb87849463 0xe5c3c14a358b7e 0x28e61d08a1e946f) (w 0x80251dc5b50c15 0x9c41014a3d8382 0x290608f86b8947f 0x188a4f6c6f913d9))) (q (q (w 0x5c406e4a438ade 0x140c39f4a458672 0x16744ea4a478df6 0x4ec0a383f893ab) (w 0x292e00980bc9493 0x1dec526c6bb13a9 0x294625e842e949f 0x15764b6855d12a1)) (q (w 0x1b12214c4bd0851 0x294e26080310b4e 0x1dec52ac5ab0d71 0x10ba52cc7b114af) (w 0x270252dc4110962 0x21ca241c4850906 0xe437587f110ca 0x21ce03482be8dd7)))) (q (q (q (w 0x152a52ec37b0ee9 0xe241fc4a5f887a 0x1f1e3e487c694c3 0x145c3e4c0690a61) (w 0x1f763ee802894c7 0xc2415283690579 0x299e29d82ca94cb 0xafa502c0691409)) (q (w 0xe541f14a6980ca 0x129c2434a6b82a6 0xb6a536c68b0d0a 0x2442a74a6f8546) (w 0x27364e6803894e3 0x20743e5c8790f95 0xe5c16c4a73800e 0x2441c582da94eb))) (q (q (w 0x29e629087c694ef 0x18fa53dc31b07f9 0xaac16d4a7d8dba 0x2a0628b853094ff) (w 0x18f2541c5bf0f01 0x1e743bd4a858dba 0x2a2624e858a950f 0x1e02545c6c90f01)) (q (w 0x16d43044a8d8d9a 0x2a4628b852e951f 0x1532549c6c90e75 0x56c3054a958122) (w 0x6d414081dc952f 0x29419280dc9533 0x2a7627b86089537 0xb0254fc1b50c7d)))))) (q (q (q (q (q (w 0x105c23b4aa180d2 0xd0c03e83489547 0xf6e1ed860a954b 0x18f2553c0770595) (w 0x2aae3658aa98c4a 0x1dd2556c6d30f01 0x147c54a4aaf86ea 0x2c07f8a889563)) (q (w 0x2ace34e87709513 0xe255ac43d0a9d 0x278c16c47ed8fda 0xb5c3214ab785b6) (w 0x2aee1c887829573 0xfca55ec51f14bd 0x15242324abf8672 0x37c02a80b29583))) (q (q (w 0x21c44014ac381ba 0x200e01c80970fde 0x1fa2562c4110939 0xeec02047e990ee) (w 0xa9415188d6958f 0x2b2e1de80409593 0x2b3614986fd0e7d 0xb62567c5190e91)) (q (w 0x2b4e1558ad18716 0x246a56ac4bb0a1d 0x2a5a56bc90306de 0x169c0184ad98b72) (w 0x16a401845a58b4a 0xf044f44adb8b56 0x2b762e9878493d3 0x44c3054adf8752)))) (q (q (q (w 0x1542571c77515c3 0xec1e74ae5887a 0xac36043cf87a2 0xe4446c43d1805a) (w 0x2ba64df878315cf 0x2bae15583a106ad 0x20a2424c8771091 0x1afa576c0390fd2)) (q (w 0x1a4a35ec6bd005e 0x143439f46bf8d36 0x1d0c2a74aef8f76 0x2bce28f893a95e3) (w 0x18f257ac4950829 0x3f40a64af195e2 0x45c0ba4af782d2 0x62c0d44af98272))) (q (q (w 0x2bf6273804095f7 0x1e0257fc22306bd 0x1b743c04b018b72 0xe441e83ac9607) (w 0x18fa1d6c6d50dae 0x5d241ec1b90c52 0x9041af4b05827e 0x2c260c7835e960f)) (q (w 0x1932585c18d0351 0x1b243bf85510866 0x2c3e110835e961b 0x93e128824f05b1) (w 0x20aa422c8751089 0x1f3614180290f9a 0x6a23e5c7cb000d 0x47c0184b11838a))))) (q (q (q (q (w 0xfd41fb82470982 0x12ec39f4b138ef6 0x187c3a04b158e72 0x3e607c800e962f) (w 0x2c662e4851f0a95 0x1f9601488650fc9 0xafa58dc0f906c1 0x1e12032c0650706)) (q (w 0x2c7e1d48b1d8b8a 0x2c8612f825d05b1 0x1842591c3830ee9 0x10f45544b25829e) (w 0x2bc621e8af09553 0x1a42593c243044d 0x1fa401c4b29891a 0x2cae10d835e8fd3))) (q (q (w 0x2cb635886b30061 0x1dea597c21b0061 0x1bc40204a419482 0x147c49c4b318de6) (w 0x2cd60a283609667 0x1dc435286a30051 0xe43f588790fbe 0xfda3efcb230dc6)) (q (w 0x5a40204117822e 0x37a59bc3f70fd7 0xbd44ee4b398036 0x2cf624b84e89677) (w 0x2cfe39c84db0e81 0x2d0627384d90e7d 0x1a425a1c16b07f9 0x1abc3bd4b45892e)))) (q (q (q (w 0x80c1248afa968f 0x68c0184afb840a 0x2d2e52083fc9693 0x8145a6c18b03a1) (w 0x11da5a7c01f0406 0x125c34b4b5189fa 0x2d5600d80dc96a7 0x2d5e0ad830707c1)) (q (w 0x2d660cf81a3044d 0xb12562c4b11589 0x1eb43bd4b5b8662 0x2c2e1208b0a96bb) (w 0x28ba50ac6251429 0x1ec45274a2f8d96 0xeb636983ac96bf 0x1a3e7c7cf000d))) (q (q (w 0x1f4c00347d18fa2 0x1f4e3f18028800f 0xa23f0c7e10051 0x1fbc01c40298fce) (w 0xe63f880388fc7 0x14a215ac82f0569 0x21a4317452990ba 0x1f9e43b87fe8c5f)) (q (w 0x1fda3f7c8771045 0x21e440b47f190f2 0x1ffe43c88248fef 0xad240bc87910a1) (w 0x21e431742b590f2 0x1f6e43a87da8c5f 0x20023fcc8750ff1 0x21d440c480190ea))))))) (q (q (q (q (q (q (w 0x1f3e43a87ce9033 0x1f4a3e8c8710fa1 0x21c43f147d390e2 0x204e43288128fc7) (w 0x1ff201cc8650071 0x210400347fd9082 0xa64208028800f 0x276a411c7b11695)) (q (w 0x2096155838b05f2 0x20be34882430d31 0xf7a420c4990829 0xb1a428c38b05f2) (w 0x20bc018485d80ee 0x1b1a432c5850b32 0xb72434c691105e 0x1d2432085478a8e))) (q (q (w 0x232243ac1b510e3 0x10944344877955e 0x8fc34948798822 0x21962ca88649697) (w 0x25f25b0c1210a7d 0xbe443f469d8d3a 0xbec43d4b638622 0x26025b1cb63113a)) (q (w 0x1cac3484b658cbe 0xf42fd4b678e46 0xec30145fb8bfe 0x2da6273870d0bff) (w 0x25fa5b5c3a10f09 0x28cc46b469d8d3a 0x2a344744b6d91e6 0x2b9a5b7cb6b11d6)))) (q (q (q (w 0x2362573c78516d6 0x2db25b8c3910742 0x189453e4ae795ce 0x2db60a480b094fb) (w 0x137c34c882f0449 0x2cb434844df807e 0x88c596869296e7 0x241c5b589a096eb)) (q (w 0x4c0ef49a191da 0xc0443d4b77862e 0xc5c43f4b798606 0x15425bccb79113a) (w 0x1fc1634b7b8122 0x13d427789cc96fb 0x55c5c0c15116ff 0x266444a860b0c12))) (q (q (w 0xdbc1ef4b8392ea 0x138c23e4b858716 0x85434a4b8789b2 0x2e2e15582d89713) (w 0x25e44ae85b512d5 0x16e42df894c971b 0x257c2e4894e971f 0x22725c6cb8d171e)) (q (w 0x22ea5c7c89b05ee 0x2e3e5c78301061a 0x1e145c8c391122d 0x228418688be9727) (w 0xc4c184889a972b 0x205c2444b95972a 0x42c2bf4b97936a 0x13243f1881102ba))))) (q (q (q (q (w 0x2e6628c86090c16 0x25425cdc80d02b9 0x2e764b0896d0b6a 0x5745cfc7d31021) (w 0x2e8e3a888e49743 0x20043f64ba596d6 0x2ea61d18802974f 0x21243e386290889)) (q (w 0x3aa5d5c41f1086 0x2eb6093804d0216 0x1d225d7c7cf1011 0x12a45d54bb1854a) (w 0x14c4297806308c2 0x25ea205c40b098a 0x1c42344618ea6 0x1ad43bd4007883e))) (q (q (w 0x1f825d9c5ab1757 0x3a44e04bb58ff2 0xe941d189cc9383 0x2ee63a6897a976f) (w 0x1d225ddca9511d5 0xe8416d4bbd8c4a 0x2f0619e876c977f 0x2f0e140830507bd)) (q (w 0x107c03687fd108d 0x2f160da8a7c8ffb 0x2f1e1b881970579 0x26625e4c28107bd) (w 0xf7a5e5c8b51786 0xfe20eaca6503aa 0x13c43044bcd829e 0x6cc0d789b6979f)))) (q (q (q (w 0x82c0ca818897a3 0x18fc37087ed0f9e 0x1d24293852517a2 0x18420c4c2a50c4a) (w 0x14943a44bd382ba 0x245a5ebc62b17ab 0x2a341c8897f14b2 0x19844964bd98f0a)) (q (w 0x2f763ac897a97b7 0x2f645efc5b912c1 0x1e125ecc9851306 0x2ecc4be4be18722) (w 0x2f665ec898317c7 0x25b25f2c5270f9d 0x14743e34bd997b2 0x14643e44be78a36))) (q (q (w 0x2fae36989be97d3 0xe945cccbe91731 0x25843c283910746 0xa945e34bed927e) (w 0x2fb25f7c30d178f 0x1c725eccbd917be 0x2f644c24bed84ee 0x25bc369897297b3)) (q (w 0x2fce36689be97e3 0x26da5eccbd912d9 0x2fde3138bf58c52 0x1fb25eccbd91191) (w 0x42c13c806f0ff2 0xf7c5ab83e1008e 0x283a085c2bf06ae 0x165c49f4a0f84b2)))))) (q (q (q (q (q (w 0x26025fccbd91306 0xda40854bfb861a 0x1832085c2a50722 0x4c233460d82ba) (w 0x1a14253868a88cf 0x2ffe00981dc97fb 0xa941b9806b057d 0xda40a983e09803)) (q (w 0x301628b854c9807 0x2542603c2190d25 0x302e2df8c098e9e 0x1b3448e4c0d8f02) (w 0x1b344be4c0f9236 0x2d7c35a8c1192fe 0x2462609c77b0b3a 0x302c5c94c158da6))) (q (q (w 0x1822606cc0d1826 0x20343f48c138992 0xd5c5078354982f 0x15ec60082bf00c6) (w 0x30661b48391054a 0xb6c5908ba70131 0xa9415f80631837 0xe4460c8782983b)) (q (w 0x2e4e5c985c50b86 0x106e28d841b0a5d 0x306628e80630a61 0x1f3a5c9cb93122d) (w 0x1fb43ee841b1832 0x170c1d18c1f8fd2 0x30043c087830b8a 0x3b412c835a9843)))) (q (q (q (w 0x1f443e7880b0fda 0x309620287489847 0x3064611851b0a5e 0x1e0c6008195054a) (w 0x308e3c285c30b8a 0xe941d18c13183d 0x30046108c230efe 0x65e2bd8195032e)) (q (w 0x309e129825d03b1 0x2d7c4c586d31331 0x11240074c298eb2 0x30b63ed80169857) (w 0x76407686611012 0x96412e81d706b6 0xa1c0eb480984a6 0x13c427a8181002e))) (q (q (w 0x574076861106b6 0x203441487dd100e 0x307c3f489b50fae 0x1e142e285c31012) (w 0x18c5e38c010f06 0x75e15282c100d2 0xa1e60b815d0c15 0x2544278c75d11c9)) (q (w 0xe8c14385bf1013 0x1a40eb83a50742 0x65c4c08c010582 0x15ec5c983d9115a) (w 0x2fea0cbcc0d054a 0x65e4568197181a 0x2e4e491838b11e1 0x2d5a5fdc51712b9))))) (q (q (q (q (w 0x65c4c24b5786d2 0x30362ce8baa832f 0x65e5fc819717b1 0xe941d1877f050d) (w 0x30040ca8c231842 0x308c5324bd9978e 0x305e1db804097f3 0x8925d4c3a51751)) (q (w 0x106c3ee4c1f831e 0x30863f487ed0f9e 0x30be28d851d0f95 0x25c20cbc1971305) (w 0x25c2618c9730d9a 0x65c4b64c338dba 0x30d62df8c04832f 0x1843ee841b0f95))) (q (q (w 0x30bc2984c3780ce 0x1fa44da8c371873 0x30ee617852e986f 0x30f646786d31195) (w 0x232261fcb7f0c11 0x170c6094197832e 0x31063ae89589827 0x310e2df875d114d)) (q (w 0x152a622c5d11431 0x17445064c4789a2 0x65e5578196941b 0xafc624c06301d9) (w 0x83a625c2a51802 0x20143ee46838d06 0x26d4264860c989b 0x14294460d901e)))) (q (q (q (w 0x170c306480f8002 0x18365e389cb136a 0x313e291804d0a99 0xe441d183a50c19) (w 0x31463ae89508c1b 0x314e3f2886d0d55 0x1d0262ac4910a1d 0x304c4da4c578536)) (q (w 0x148c2a64c599396 0x14404b4c5b808a 0x26d22a8c5510a96 0x2ea62ec1370b7a) (w 0x2ea62fc1330252 0x1340764c618026 0x1fa44064c63825a 0x1d6c4bd4c6582ba))) (q (q (w 0x37a634c8e518cf 0x4445cd4c6b823e 0x56c1f04b9b8fd2 0x12bc2874c6d86de) (w 0xddc25589cc98df 0x1dd43b886091826 0x31c63c283a3074a 0x31b20cbc1971191)) (q (w 0xaac5df4c6d8722 0x13242688464977f 0xe941d189b498e7 0x1dcc119835498eb) (w 0x20345e9423386ee 0x1ec43f4895716fe 0x17143ae895b1222 0xe441d185bf0b86)))))))) (q (q (q (q (q (q (q (w 0x2564186860c98ef 0x16fc63b80270eba 0x31e61868c0098ef 0x310663b85bf1882) (w 0x75e1868bd903ad 0x16fc2bd875d12b2 0x26d44038c4a97b3 0xc141ef835704f2)) (q (w 0x15ec1528bd906d2 0x65c62085c30b8a 0x31e41434279927e 0x1e141c883a3074a) (w 0x1b4c3ad898a97b3 0x310648f87b11332 0x1e141c88bd9133e 0x1d6c4a04c4b8f02))) (q (q (w 0x1ec44a28c778da6 0xe446258949121e 0x65c13c87850f02 0x1b4c3ad88ae84f3) (w 0xe4445087b11166 0x22dc62187850f02 0x30da13cc19704f2 0xa945f782c1032a)) (q (w 0x260461bc0690616 0x310e2e285c30746 0xc2c1528c230581 0x312e2bd8c2380d2) (w 0xdcc5344c439886 0x310c49f4373854a 0x304c61b4a69915a 0x2f1c05a8b829887)))) (q (q (q (w 0x310c4cf891f0f62 0x1e141c883a3074a 0xdcc61f4b838616 0x243c5f787b1128a) (w 0xc2c5c18949128e 0xe441d183a51707 0xdc45bf4c3f8f0a 0x22cc60082bf0c12)) (q (w 0x228418780690f62 0x30fc45b88b5114a 0x1e141d283a30722 0xa940cb827914d2) (w 0x203427a8bd284f3 0x1ec43f4860d11d6 0xe8c1c88b7111de 0xc342e185c50742))) (q (q (w 0xc345fc81d686e3 0xdc663c837103af 0x30741b48c29123d 0x25641d082f3137e) (w 0x15ec1b8899f11da 0x24fc2df85c30b8a 0x30dc1d18c2286e3 0x312a306c5c30b8a)) (q (w 0x15ec30688ed0742 0x2f4e107835a94d3 0x201c3ff86cd01da 0x2240d689b5128a) (w 0xb6c5c58b210f62 0x26fc085890f06e6 0x251c46e8bef0742 0xdc41858a691292))))) (q (q (q (q (w 0x170c2e2857b054a 0xb040bd8c2e8217 0x2c8403487c9136a 0x26fc60c8c1b1716) (w 0x229444e8b8f0742 0x170c2df810b116a 0x2f62085c2a50b8a 0x268444e88dd187e)) (q (w 0xd2c13c810b16d6 0x2dfc308410b832e 0x20443d8815d12ca 0xe8c1c887e31226) (w 0x18345f78c7903ae 0x22a44b4893b12ce 0x75e2dc85c50b86 0x2f644cf8c4111d9))) (q (q (w 0x1e141c8878116d6 0x237463b878084f3 0x243c3d8894516d6 0x1e141c882791292) (w 0xe441d183a51706 0x2e6445242798f0a 0xe8c1c882791152 0x42c0eb8785074a)) (q (w 0x1074222410b832e 0x153c3a4852f0c52 0x213443185d50a2e 0x1fb43f189cb000a) (w 0xe9463a8ba91842 0x283a0ebc3a30742 0xd5c1aa80630262 0x25b213cc2a5057e)))) (q (q (q (w 0x1d74488410b8216 0x18363d8891686e3 0x6d444ec7591319 0x2e2a452c3a11716) (w 0x26861d08967836a 0x16e4507c59712c1 0x3d607a800e94d3 0x42e4c18a690215)) (q (w 0x1e141c8860d12fd 0x29a63698c688c1b 0x65c3c08b6b0c1a 0x2dac534410b8216) (w 0x4c639460d8f02 0x42c4c14b838cc2 0x2e66071857e8217 0x2772085c10b12d9))) (q (q (w 0xda40ea4ba98742 0x2d5e1c88b5683ab 0x49c0ae84f5173d 0x42a5cfc60b0c12) (w 0xc34456410b955e 0x103c234842a97b3 0x307626b851297f3 0xc2c1b98bc71395)) (q (w 0xe441b48bc29847 0x1ea44bf89171787 0x145c2a54c298f5a 0x65c6148982986f) (w 0x25ea085c8ad0216 0x2abc08541978da6 0x30a6290854a8217 0x77261fc6a70e31)))))) (q (q (q (q (q (w 0x11404c4c4184a2 0x42e08589849887 0x14ba625c4351851 0x12b438c4c738a32) (w 0x4ac3084c7589ea 0x42c4644c778c12 0x1044258842a8217 0x18a40d7863e8963)) (q (w 0x31ee1dc8c1698f3 0x306c28e80450a61 0x1dca63ec2ab05b6 0x1aa43b94c7f8476) (w 0x1f72641c3771903 0x1c7a642cae3179e 0x1dd2643c6a904fa 0x1a9c3b84c8986f2))) (q (q (w 0x323664487dd1917 0x1afc38f4c8f9906 0x18f43a1854a8e3f 0x324e3d989829923) (w 0x247264ac391122e 0x2f2a0eac99903aa 0x7525e5c91f06d2 0x1e120eac30d0cbe)) (q (w 0x30640eb4c95992a 0x17242e882a51802 0x3b40c28bd283af 0xa9415d806303b6) (w 0x300413c87491502 0x2fbc18682a50a2e 0x9e64da87ff100e 0x2f2215dc597121d)))) (q (q (q (w 0x325e48b8bc986d2 0xc2e4bf8b910616 0x17240eb82bb1225 0xaee1b883910c0e) (w 0x2dc448f830d17de 0x30b413c43718722 0x2f2448782798fda 0x25842cb8bcb03aa)) (q (w 0xdc422f86cd0db6 0x17442e9897f0616 0xc2c1b887830b92 0x30b63ac891083ab) (w 0x1e0c3698bc91232 0x25fc185837103aa 0xc34182891e83ab 0x324c3df81d5060b))) (q (q (w 0x26320eac10b192a 0x1e0436988ef0eb6 0x119a185c99b16d6 0x2edc2798719095a) (w 0x2b0405d43718efe 0x2044611816109e6 0x1e0c36d87e3136a 0x2f1c2e985d106e2)) (q (w 0x119205dc3730026 0x2272233c4c9099e 0x256c2338371142e 0x181c00983730176) (w 0x13261868bc70cbe 0x181c0eb858d1291 0xd6a44ec5c912d2 0x18c31780ed030e))))) (q (q (q (q (w 0x10742318533086a 0x30043a489cb09e6 0x202c2c689490a2e 0x1b3436d87e3136a) (w 0x25a444e8783142e 0xa942e985d10b92 0x2f1c4cd865f126a 0x1345e94187861a)) (q (w 0x1b3401c8c1b104e 0x6b4508813504ba 0xe8416d8b8b137e 0x256c2af8a9b11de) (w 0x132444b8171030e 0x24d41868bc70616 0xf643d9899f1336 0x247221ac021054a))) (q (q (w 0xe445e4446397c2 0x1b4c3ad891889e7 0x118c279878115ce 0x3b2231c3050696) (w 0x209c405820f17ae 0xe43f189b50f96 0x4c4023810d04b2 0xd545088783032a)) (q (w 0x2f1c53282bf06ae 0x266448e839106d2 0xdc20cac305054a 0xe44486801308ce) (w 0x2ec61642598cbe 0x2f24369890d1232 0x2f1c1b982590f06 0x2f2a05dc6070cbe)))) (q (q (q (w 0xc1405d891f0722 0xaec5b840bb832a 0x107429742598722 0x175428c89cb0577) (w 0xdc63f189b510c6 0x2ec5e38259192d 0x2ee1828463032a 0x42c0ea84350f7e)) (q (w 0x756531893e832b 0x13e412cc02910b5 0x10d6306897e86e7 0x5a231ca0f127d) (w 0x1b6c13c462f8fae 0x2fbc32f81d70f06 0x17242e885d3061a 0x1efe366878284f3))) (q (q (w 0xc345f781d704f2 0x181c2e4846314c6 0x173c0c4427988be 0x283c5f1897b0b9a) (w 0x197c49f89510eb2 0x18944df8c688313 0x1d245d5897d0d9a 0x169c2c889610a32)) (q (w 0x42c13c8189054a 0x10d44bf89811306 0x13cc4904189832a 0x157c54d42799336) (w 0x30344b0443582e2 0x5c419283f688c7 0x24fc0ea81d689e7 0x25f42e4846283af))))))) (q (q (q (q (q (q (w 0x25842cb81d68faf 0x17243eb86cd0f06 0x75e1868bef0c0e 0xe8c3ebc6db0f05) (w 0x2276600837090c7 0x24fa54dc59112c1 0x134c54d85cf113a 0x2f8c4318bef0c0e)) (q (w 0x10d4472489d861a 0x119c009888d12a2 0xc343038c0106e2 0x26fc1d2893f17de) (w 0x2f8c496889d0f06 0x20221b8c65f10c6 0x75c1b886cd137e 0x42c30689810042))) (q (q (w 0x10d445288ee83af 0x132444b818712b6 0x267c49a830b061a 0x42c1ec897f03ae) (w 0x61e0c48021032a 0x61c18280bb04f1 0x10205dc10b0312 0x2eaa0c3c5e70bc6)) (q (w 0x2ec45641898b4e 0x2a3436989868177 0x2dac47241958f02 0x9e65d280ba83af) (w 0x25f2182c59111c1 0xc2e4df86cd0312 0xc121b8c62b136d 0x1752182c5c90616)))) (q (q (q (w 0xc14604430b8fe6 0x260c4bf87b90ea2 0x17245e18912860b 0x10d64bf85911812) (w 0x10d44cd8bc31241 0x2ec0858279060a 0x9e613d83de8177 0x2ee55780bb1159)) (q (w 0xc161aa867d0f05 0x83a0bfc17f0331 0x8be1aa817d045e 0x15fa21ac29b0e79) (w 0x1ae43bd44678a32 0x260c264c7af0b4e 0x2394279888c8bcf 0x179c08544f3922e))) (q (q (w 0x17244a845e78176 0x19f62e687808c1b 0x1f2a2f3caaf0bcd 0x173450c47af8a42) (w 0x227631289c88fe7 0xafa452c01b08f5 0xb724e4c05f0552 0x26d2560c2db04b6)) (q (w 0x2f0e2678ba5826e 0xb12055c1410155 0x2344dc4bc7865e 0xb6c16c86270112) (w 0x272c5e14bc98e92 0x2f4e3a282bc9797 0x2f8e1bf815507c9 0x2fbe140865f0e39))))) (q (q (q (q (w 0xd841b2826b164d 0x9540c0820c9847 0x9562de8b7a841b 0x11f2616c40f08b9) (w 0x1a42994c698a1a 0x10fc22089b69927 0x325e335847e992b 0x1b1264cc43d14e1)) (q (w 0xb1a64dc02d0056 0x24c3e74c9d80fa 0x327e0da862705ba 0x11fa650c5171529) (w 0x1a4260ec47b183a 0x145c52f4ca38d5e 0x36c09d8176994b 0x10f45554ca781be))) (q (q (w 0x214614088509953 0x762655c6d30e35 0x51c06a4cad8502 0x52c0a28362995f) (w 0x13ec0ab86109963 0x32d611086929967 0x32de1d38b210f05 0x32e60e383b705d9)) (q (w 0x282a65dc5b51539 0x170c3c04a0b8ba2 0xf743084cbd8db2 0x45454043dd8e3a) (w 0xf840888a80997f 0x12a45484cc1997e 0x3316127871c9987 0x21ca663c5190a61)))) (q (q (q (w 0xe9458e4cc9861e 0x300e1c78c029997 0x20e63e988390709 0x121a666c0950a99) (w 0x3841b04ccf8802 0x1e14668c57f0712 0x6ac5864cd38b72 0x23416d4b0d85ba)) (q (w 0xe04640408d8752 0x335e02380ea99ab 0xea416d81350f09 0x336e37187e899b3) (w 0x33763db866b0ed9 0x337e3c28a110615 0x152a09dc13b0165 0xb6a21cc5d10872))) (q (q (w 0xa8c1788395012a 0x338e2e48a3299c3 0x339611083c506cd 0x18f2673c27307a9) (w 0x8841b34ce9899e 0x33b60ac83e099d7 0x1c72539ca73037d 0x131c27d4cef89ee)) (q (w 0x14743a44cf18c22 0x5ec15e4cf3855e 0xaa43a44cf58306 0x4a4095878499ef) (w 0x33e627386908257 0x153267dc5170e91 0x1e1267ec51f0b6a 0xe6c4e64cff8b92)))))) (q (q (q (q (q (w 0x340e28287369a03 0x1cea682c5c90a99 0x1e0a683c4eb04ee 0x147c6824d098dba) (w 0xfcc39987bc9a0b 0xdfc3ba4d0b87ee 0x343e2758b249a1b 0x344628f85b50a95)) (q (w 0x5040564d13887a 0x1c063808cb4815b 0x337268ac66d0ed9 0x24405c4d178ada) (w 0x346e19182ec9a33 0x18fa68ec7b30311 0x1532613c1b3184e 0x182268fc54f099e))) (q (q (w 0x6040df4d218b7e 0x2e962638ba49a47 0x349617b82a30579 0xfe2693c11f02e9) (w 0x13043604d29823a 0x34b612082ca9a57 0x11da697c2410449 0x4842d6853d0a76)) (q (w 0x34ce2b480d69a63 0x10aa69ac5c90f01 0xffc6144d37897e 0x34e623884289853) (w 0x34ee4a9896711f1 0x348269ec1590c15 0x1fc0814d3f89ea 0x12b46294d4180ee)))) (q (q (q (w 0x33cc15687ce9a87 0x242456888ee9a8b 0x44c4e64d479242 0x2f3c304860b09da) (w 0x1bdc2f184e889db 0x14962928be49a93 0x1f5a5f2c01d08f1 0x274c1af425184a2)) (q (w 0x134422249d38492 0x13462df87810a96 0x20a6a5c2230d2d 0x10a609084290016) (w 0x235c4858bc51205 0x151e3a385469a9b 0xb1a6a7c29d0e71 0x4641b04d518636))) (q (q (w 0x6f26a9c3af1aa2 0x1a42410c0391042 0x11fa6aac45d0826 0x72a6abc47d185a) (w 0x7440ff41cb9612 0x96612c84fa9ab3 0xf7a6adc0ff06c9 0x5443054d5d846e)) (q (w 0x357e3668aba82a3 0x131e26384d30e31 0x1dca6b0c0830595 0x1ba43c14d6386de) (w 0x311e2698c469acb 0x175a640c37d1901 0x1e0a6b3c7d510ce 0x1a426b4c6db074e))))) (q (q (q (q (w 0x1c6a6b5c4810d36 0xf926b6c6a904fe 0x35be1be8777046e 0x1e146b8c1330a99) (w 0x35d62e48a5e9ae7 0x7440fd4d778a3e 0x35ee36d871c9af3 0x18426bec5b91465)) (q (w 0x8f41f24d7f8956 0x30b423e4d81846e 0xa8c59d4d83992e 0x1fa422082549677) (w 0x15a403e8b3884ab 0xe2c53f4d858666 0x361e03e82ca94ff 0x11da6c4c2230d25))) (q (q (w 0x6340d24d8b8ad2 0x363e3db8bc09b1b 0x364611c823503b1 0xb226c9c3750ee5) (w 0x365e03e8d958666 0xafa6ccc5c31431 0x14c26cdc06905ea 0x16fc5464d9d8e86)) (q (w 0x35ee1288d7a9b3f 0x13b26d0c5b90c11 0x17416344ed8256 0x36961d08b8a9b47) (w 0x2b26d3c07300b5 0x135c23f40ad80b2 0x16405544d788f6 0x34be0c68d2e8157)))) (q (q (q (w 0x261260fc269183d 0xc8c65c4da98e96 0x36ae3298ca89973 0x2dda542c6251509) (w 0x139c26f4b778cc2 0x2ee15b80ba89bf 0x179a6d6c659153d 0x1d146a245e783a6)) (q (w 0x1c1c01f87089a8b 0x2ee3be80ba8e0f 0x102a2f3c2b70bcd 0x6c101440b8e86) (w 0x36be00d82048e13 0x11ec23e84b7085d 0x16c26d9c45d1b63 0x296c2c5811b097a))) (q (q (w 0x135425785129b6b 0x36e625c85b09b6f 0x36ee6db858b0236 0x16c26dec0590201) (w 0x46c0804dbf8056 0x51c1e64dc18b16 0x3716259849c9b87 0x371e45e82ab1175)) (q (w 0x3726335856d08e9 0x325c23e840f14a1 0x337419e833b003a 0x372e335850d0ada) (w 0x15f412f84cd0dd5 0x1026e6c7850f02 0x274c0074dcf8bba 0x124407b80ff0062))))))))) (q (q (q (q (q (q (q (q (w 0x138c50e49d38932 0x374e0e282009ba3 0x184c0b78b2d0e79 0x375e11f829e9bab) (w 0x13546374dd98e72 0x7d60fa801c98df 0x13ac3044d839b06 0x37760a3805a9bb7)) (q (w 0x1cf26efc3bd158d 0x81c1254de1851e 0x379633787409bc7 0x160c2be813119ad) (w 0x379e0b8862299af 0x2b3a098c13106b5 0x19bc3844acf8556 0x37a636e88cc8e13))) (q (q (w 0x272a6f5c0f706c9 0x14146a44ded822a 0x5046de445788ae 0x3424a82269a93) (w 0x1374209849a9b7b 0xcec3db8d149bdf 0x6d432d86409a2b 0x37ce3d68c0c9be3)) (q (w 0x2ada6fac26b0449 0x1a426fbc38b05fa 0x9b41124df98f2e 0x1e1a6fdc6970d22) (w 0x35143f04dfd872e 0x167c2d180309bff 0x380e01781a89c03 0x1a4a59ac14b1669)))) (q (q (q (w 0xcbc1634e058d6a 0xb32704c0791c0f 0x12e42884e0b8492 0x6d44b745118c46) (w 0x1d1416e4e0d91c6 0xe5c48e4e0f9be2 0x2b6c3614e11933a 0x384e12482ca8d87)) (q (w 0xc1c4e44e158ef6 0x27262ac853e860f 0x385e2cc85950061 0x193270cc6af0d29) (w 0x386e33186f7089e 0xc270ec4ad0fc1 0xd8410d8e1f81ee 0x14744dc4e2186be))) (q (q (w 0x8f441c4e238a36 0x22b432c897a9c4b 0x50c10b835e9c4f 0x3572714c1030062) (w 0x28443754d5d847a 0x2a941654e2b8f06 0x50c0814aa5858a 0x18945d84e2d86ca)) (q (w 0x87e10f80409c5f 0x173c646c7e91919 0x218c64187851422 0x32366418c8c9c63) (w 0x1b6433e4e33874a 0x218c7188e330cfb 0x38ce0cf82c49c63 0x2eca71ac5a31659))))) (q (q (q (q (w 0x9246954e378f5a 0x2362695c2c50ef6 0x21fa71cc3150606 0x38e671c888305fa) (w 0x92a71dc1b509e1 0x287a399c7330e56 0xf6e2df877507b6 0x153a71ec079058d)) (q (w 0x1b9466d4e3f8a2e 0xc408d836099b7 0xd7a720c4c1048e 0x47c0188e438486) (w 0x13043d68e4107f2 0x254428c854a9c83 0xb32722c961127e 0x11342aa4e47834a))) (q (q (w 0x392e12282a09c93 0x76e18b801303b5 0x2442726c1210105 0x12646fd4e4f86de) (w 0x1bd43d2879a9ca3 0x395640c87e09ca7 0x1cfc39b8247053d 0x3966132873c9caf)) (q (w 0x10272dc3af06c1 0x7ea72ec3bf0782 0x2d840404e5f8522 0x201407540818a7e) (w 0x22ac32f89729cc3 0x2f6e5ed88ac9cc7 0x270252bc79d14ad 0x1f44e440e381c6)))) (q (q (q (w 0x39960d182cc9383 0x290a733c2b30e91 0x67c6e94a438a1a 0x39a671e80309ba7) (w 0x108423c84af0829 0x39b635d877a9cd7 0x39be14e86650405 0x39c60d986e10c7d)) (q (w 0x39ce1ce839f1369 0x2ca6f3c7bb1bcd 0xf5202cc14100b2 0x37ac596414184de) (w 0x12445b94e758d26 0x13043484e778062 0x39ee2f880409cf3 0x389273ec23d1399))) (q (q (w 0xe9c5fb4e7f8956 0x276a5fbcbc90e92 0x145c4a84e818546 0x3a163c289849d07) (w 0xb1416583330105 0x3a262df896c9d0f 0xe247424e8b930a 0x2542747c5b31d1b)) (q (w 0xe24745ce851d16 0x3a4e74489509d23 0x26664cc8ab31325 0x3a564be862512f5) (w 0x256c4ca8dab1319 0x255c2df89729b57 0x16fc4a94e97933a 0x16fc4bb4e9992de)))))) (q (q (q (q (q (w 0x261274dc9a312b6 0x266a0cac97f032a 0x38ca6d5c9351b56 0xbac3af4e9d866a) (w 0x14bc4a542eb8322 0x25f436e897a9d3f 0x2614751c7831d43 0x3272753c3891d4b)) (q (w 0x16cc7424ea9865e 0x24b421e8a849d57 0x3ab64be895112f6 0x3abe47c851711ed) (w 0x22aa758c31b0589 0x18946d64e0d9c1a 0x263475ac6cb1d67 0x266c4ca88b711de))) (q (q (w 0x18944a04eb7933e 0x145c4ab4eb99286 0x189431f4ebb928a 0x6443ab81ce9d7b) (w 0x3b060cf81909d7f 0x402761c10b1211 0x42c47f4ec58232 0x3b263dd873c9d8f)) (q (w 0x3b2e139826b0d25 0x1e0c74b86d31d31 0x1a744c14ecd8f0a 0x3b4614089169d9f) (w 0x26344ad8a2f1335 0x92a769c935132a 0xdec4644ed58342 0x12dc218437b922e)))) (q (q (q (w 0x26644cf4ed788de 0x3b6628b8bbc9333 0x15c7624edb8556 0x26b64d389ac9d8b) (w 0x26b447682f1123d 0x3b760da889c935b 0x92a76fc0ff001d 0x12dc2874ee1834e)) (q (w 0xccc1634ee388de 0x260c34e8d929dcb 0x26126c9c8c911fe 0x1dc0074ee79d5a) (w 0x232417b88e49dd3 0x3bb602a800e9dd7 0x232a777c5050081 0xc6c7634de99bd2))) (q (q (w 0x3bce76689849de3 0x1d343b184350329 0x139c26c84250062 0x3bd62d98603001e) (w 0x3bde48d8d091231 0x25c44718edd1155 0x229a77cc97312de 0x227a69dc8df1a76)) (q (w 0x232a6a6c9011a9a 0x22ec46688c31db6 0x2ef44804efb917a 0x2b2405d89031d5e) (w 0x3bf477d88c49dfb 0x25741528ed89df7 0x265c4a588d5131e 0x9cc34849979216))))) (q (q (q (q (w 0x2394181888c9db3 0x3bfe24b80409dfb 0x1c32780c4df0081 0x50c0804f038c8e) (w 0x1dc44c14f058236 0x3c143cc858a9e0f 0x3b3c3b84f098016 0x2524548895a9e17)) (q (w 0x3c3e782858a9e1b 0x294452d8f118016 0x3c5678589829e27 0xe247848eab1e25) (w 0x24fa784ca5114b6 0x3c664a88f179522 0x364c78dc1a30495 0x1d4c3a5873d0cea))) (q (q (w 0x9cc13582650f1e 0x3c242378e170b2e 0x50c562858a8f1f 0x3c760208d93807a) (w 0x10d278fc7570799 0x3c7c78a87a50df6 0x10ac237878f1e3a 0x364c70b8597097a)) (q (w 0x1044787478f9e12 0x1e3e3cc878f0016 0x35262aa8d490b15 0x51c787c03f07ad) (w 0x35243ae8555158a 0x3c7e2df89509e3b 0x1e0a790c7b70869 0xb2c7634f238d92)))) (q (q (q (w 0x3c8c39e82450532 0x3c742c68e909e4b 0x2fe478485990a72 0x3a748c78f097a) (w 0x3c442154f0980b6 0x3962788c4bd0962 0xf4c3e08e5984e6 0x16cc3c78e8c87a7)) (q (w 0x14e46a4478f9d22 0x12f421884b10b32 0x3a4676583d69d1b 0x11c43ae8555028e) (w 0x1e3c25e8bf91d1a 0x17b476c80409d1b 0x1e3c746814b0b0a 0x280c48b4e8d8eaa))) (q (q (w 0x22da793c8ff1e3b 0x2424477898d12ce 0x2e545b1891e92cf 0x3ca63d2843496c7) (w 0x273e4e78b3d0081 0x3c221e4c3cb0792 0x37e476585891b86 0xdbc45f43cb980e)) (q (w 0x1e5c1e548bf86ea 0x273a1e4c3c91c2e 0x2fe41e483bd0776 0x108c29e846f097a) (w 0xf263c78f111e26 0xf2e0a381431e11 0x301c1e58c1707a5 0x68476349cf967a))))))) (q (q (q (q (q (q (w 0xf4c1e5821905d6 0xbac1dc804085d7 0x1d7c4e786f30de2 0x163433586630cde) (w 0x3bca175ce170b2e 0x1021e9c3890eb6 0x301a4e7c21916a6 0xf401d83cb1e06)) (q (w 0x2d4e43b88fe8797 0xf4c70b83cb1d21 0x14f421183c905d6 0x3c442378f130b1a) (w 0x3a343c784bd17f2 0x29440068f0085d7 0xf2e0a589d68793 0xba455381fb1d8d))) (q (q (w 0x16c697823f05c6 0xf5c00784e70d2a 0x10ac23983cb0c06 0x16342c38e8d097a) (w 0xf2470b89cf0a7a 0xbac2c28ed90296 0x2bf44d942e38f1e 0x52c2c28ed905c6)) (q (w 0x2202171c78f05d6 0xb22175c8f90122 0xf478743c9863a 0xf4e09082ca8797) (w 0x2abc4678ab31199 0x275e2c980308f1f 0x276a60bc10b1215 0x27fc0204dc38602)))) (q (q (q (w 0x3a3654188f893ff 0x1c3269cc5391a71 0x3a462c2869109ce 0x162a76cc21b0495) (w 0x125c3864ef386ba 0x3b2c10d86930d2e 0x22b474088c89e03 0x2d8e5b188e512f6)) (q (w 0x2d8a77fceff0d29 0x198c337834301be 0x3c0e76f836496c7 0x2cf62f987031679) (w 0x3c4678a8f0f8082 0xf141c482cb16c6 0x3c4e1e183c7076a 0xd941a480591a65))) (q (q (w 0x3c443378b63058e 0x11bc3aa8f130482 0xe245fc842b08e6 0x165c29e8d39097a) (w 0x5dc1e183c51c2e 0xb8c1da8599078e 0x3c0a1e1ca510b1a 0x2d8e16582410342)) (q (w 0xf540a3814b0aa9 0x125c34a4f118eba 0x3a9410d80411662 0x3c443af83890782) (w 0x34e417187c11cb2 0x294470b85970b1a 0x198c2378bf90786 0x3b82788c4bd0856))))) (q (q (q (q (w 0x2d8c752821b139e 0x3c441d883b30536 0x12f41c4842b0cc6 0xf0c70b853d05c6) (w 0x3b8c72c4ee194a2 0x191c3494f11807e 0x3b8433a8f150436 0xb8c5288e170b2e)) (q (w 0x364e0a58d929dc3 0x3c52789c66f0855 0x19a42cb8e171e02 0x3b8478982e30856) (w 0xf0e52883c3097a 0x1042f986fb09d1 0x3a3c770c3c5078e 0xf0c208840f1dae))) (q (q (w 0x13a40204e8f85c6 0x92c72c87271e57 0x271475347338e66 0x3b84747858b06ba) (w 0xf0c208840f1dae 0x12f4218866305c6 0x3a3e10d86969cb3 0x245c796ca5d1191)) (q (w 0x68c798c9831e5f 0x162c33b835d0496 0x10439a84d90ea6 0x3b861e283b51dc2) (w 0x3a2a799ce931d09 0x364c77083890eb2 0x103c2c68e170846 0x165c17183c30822)))) (q (q (q (w 0x3b847534e8b9cb2 0x104420785971b26 0xf0c2118e8b05c6 0x385c7478e591c2e) (w 0xf0c20882e31cb2 0x3a2e3aa8f189cb3 0x3044770c7831309 0x105c7458389130a)) (q (w 0x1d6478c4f359cb2 0x162c0a58afc9e6f 0x1a5c76589b306ba 0x165c78a4afd8822) (w 0x2bf472c8f351e73 0x1cca1e1c2e30786 0x162c1ae824b0e6a 0x9ac132824a86bb))) (q (q (w 0x3966335842a8e67 0xf0c72c8f39085d 0xf1c7874f35897a 0x28940074f0f878a) (w 0x199c7878f00944b 0x10bc2158e1708de 0xf0c72c82e317f2 0x13a2787cf35097a)) (q (w 0x1d2c7534f358bba 0xf0c25e84310cce 0x3a9e1718f0f15fa 0xd72788c7631e21) (w 0x1664006800b1dea 0x163478883d50e9e 0x364c208840f0e96 0xf0c787875115fa)))))) (q (q (q (q (q (w 0xd767538e1705c6 0x69c77ac331058d 0x1d2c78883d506ba 0x2bf46c9800d0cda) (w 0x3a9c3a8853d0b1a 0xd7617183c31e1e 0x1d343b8874f1b55 0x165c211835d1d9e)) (q (w 0x3c3c57e83c31d4e 0x1b744c842e385c6 0x1b344c3435d9312 0x245a1aec35d0da6) (w 0xf0e47f88e50716 0x10aa57ec78d0e79 0xe2c4b34ea7897a 0x22dc47789210602))) (q (q (w 0x3c9c787c909133e 0x294279dc7531e23 0x2be41fc4f3d8b1a 0x34cc1a34f3f9d52) (w 0x3cfc020813907f6 0x2b1429e858b00b2 0x1e6c37e86fb0e4e 0x1d5433784731b6a)) (q (w 0xa5439e43478f4a 0xd1c4ec86fd1e7f 0x19bc1718f3b0f4a 0x3a9c2378f3d0eae) (w 0x3cee2cb8a50868f 0xe4448d4347868e 0x1b7455d4f419206 0x24241c889209e87)))) (q (q (q (w 0x14f470b8f251e4e 0x11bc1a387c1130a 0x23fa792cea71b6a 0x3cf47924b919722) (w 0x1d242a28d3a9e4b 0xaac1d08b6b177e 0x3d165bc8d4d11ca 0x3b1c18d853d058d)) (q (w 0x2efc4724f479b6a 0x32745c74f499a9a 0x21c7a482ef16f2 0x261423484710aaa) (w 0x3a547a24f498c9e 0x4ec06d4f459302 0xcbc09dc0df10ba 0x26047a48ec71e8a))) (q (q (w 0x36d47a3853d130a 0x3a9c23984710c9e 0x3a9c331866f1e7a 0x23fa239c3471e4a) (w 0x3c9674288e50742 0x3a843c04f45930a 0x269c4d688ba9e8f 0x3d265c88784934f)) (q (w 0x10b621585950859 0x3d2e2d98f471309 0xd1c2168f4d8cc6 0xa54764434788e6) (w 0x2e44742442d8df2 0x1be614a804088e7 0xd1a742c3a111b9 0x3d0450f43479e76))))) (q (q (q (q (w 0x3a927a7c95512e2 0x371a752c9851722 0x8540204ac99592 0x3d46603800e9b8f) (w 0x3c4c788c7571e21 0x11bc79484bd0ea6 0x12f45288e170856 0x37ea794c3470dde)) (q (w 0x1bb43484f538012 0xc27aac4b10cee 0x2a0c48a4f519ea2 0x1a427abc9231222) (w 0x15543af4f5994b6 0x3c407d8f509eb7 0x8fc1478efe81e3 0x3bfe3e08b310e7a))) (q (q (w 0x1f047a8cb4b0e79 0x3d7e10c86969ebb 0x3ec2c5814900b5 0x73a7b0cf5f001e) (w 0x6840c882c905ce 0x29c04d834885cf 0xb9c007805b058e 0x3d842c4868f1d8e)) (q (w 0x198c77f803b1eba 0x3cf42158f1308de 0x12f4528853d1c2e 0x1a4a053cf29068e) (w 0xdd445d421f843e 0x3bfe69782ca85cf 0x3c227aecb890d2a 0x371c3494f618162)))) (q (q (q (w 0x385c29e8f5d092e 0xcbc6934f5d94a2 0x3d7439183f907ea 0xa6c79e834705c6) (w 0x22b27aeca511c2e 0x3a6447f88e51342 0x2a41778f45130a 0x3c02d885d1aa2)) (q (w 0x217676380f1180e 0xfd409f831b1eb5 0x217439183f91492 0xa6c3318ec71eba) (w 0x3cf45fc842b1e26 0x34e4528853d1c2e 0xb8c79480a7097a 0xe5c46b40a7868e))) (q (q (w 0x3cec053434791e6 0x21762f08dce814f 0x3c52524c4e11589 0x26b44644d39814e) (w 0x373e0d182c4935b 0x3b1c3238d2d0d25 0x14f470b87530cea 0x34e4053867514a2)) (q (w 0x3c4e3348ea69a5b 0x1a4a794cf271305 0xb2a7adc705042a 0x2d4c4c14f5d8346) (w 0x14f470b8f5d1ec7 0x1c327b2cd2d1b6a 0xce40bb4f678076 0x268a699cd3301b6)))))))) (q (q (q (q (q (q (q (w 0x6427b4c90915d2 0x1b4c5414f6b833a 0x232417b82be9edb 0x7040c84f6f91ca) (w 0x1043828b889ee3 0x17d470b8f738b0a 0x11a42378b3d14a2 0x34b478986731eca)) (q (w 0x102234c0a71a72 0x3dc40074f759eb6 0x85434b4f71842a 0x1045288e170b0a) (w 0x2dac4734f778bda 0x2dac4824f799202 0x3de436988eb1ef7 0x34e47bb8f649efb))) (q (q (w 0x2da45a286029eef 0x3c4c7b284691eee 0x2d160538d391a5a 0x346c7a4cf491309) (w 0x301c3498c1f0ebe 0x8943494f778b66 0xfe47a44f7f8076 0x1ef42d98693047e)) (q (w 0x4fc3868f771efe 0xf401d85f10292 0x3c4c7b28469168a 0x34e405382e31a5a) (w 0x11a64df88e4814f 0x34b64c28b4591fe 0x34e6348826d0d2d 0xb1a053cf3d014d)))) (q (q (q (w 0x2dbc47f4f138692 0x3d2615588e496df 0x32527b2c38b121d 0x3cec0534f778126) (w 0x3b4676888ac814f 0x2be279dcf6511b9 0x3d961fa83f90672 0x239a7bfc2ab0e91)) (q (w 0x34ea7c0c8db14be 0x23e446f89110716 0x3e1621e8df09f07 0xc27c3c6ef0f35) (w 0x95c1074f899eb6 0x1c627c5c35906ae 0x223a11bc71d046e 0x248a7c6c953152a))) (q (q (w 0xc741624f8f9406 0x305660a891c9f23 0x3e4e47e85bf11f1 0x125c67c4f958722) (w 0xa36146824a99f3 0x7dc1fc4f97842a 0x3a3447e41f79a16 0x1e02746cf571576)) (q (w 0x2fec4a54f7d9efa 0x24041c8891897f7 0x3a7e5fd8e9e8723 0x233a5c9cb931215) (w 0x268a7ccc9050176 0xb127cdc90b1f1e 0x1b741c84f9d865a 0xfea1c8c7851e82))))) (q (q (q (q (w 0x3d0c48a47358e6a 0x24727a0c96f11fa 0x23ca7a1c9051406 0x1dd445f88bd14ba) (w 0xb1419b80829f3f 0xe2c4734fa18596 0x1d2c0534fa39232 0x248c41288f09f4b)) (q (w 0x3e9e485898f1172 0x3a8a7d4c2ff13b9 0x3eae47f88e50742 0x261447f80bb1191) (w 0x1da63b482c68177 0x3b1c0538a510a7a 0x29c3388fa51e7a 0xaac7d440a79d4e))) (q (q (w 0x17fe01f85fe9f4b 0x3ea63488d390e19 0x39da6a5cd4b001d 0x2f1c6b04e778dde) (w 0x3eb638080409ac3 0x33e16580cf0589 0x245a7d7c217001d 0x3ece4728fb1872e)) (q (w 0x239448b83971d45 0x2c1e58382ca9f6b 0x239a7dbc22306cd 0x23aa7dcc919072e) (w 0xa8c4724e119c22 0x7960f282749f77 0x6427decfb51309 0x148c3d74fbf842e)))) (q (q (q (w 0x19947aa47af936a 0x1e9479f4fc18cc6 0xa3c57e4f3f8dfa 0x3f0e1ae878095fb) (w 0x27327e2c1c104e9 0x2a7c4564fc78dc2 0x28cc4744fc991ca 0x84c1af4fcb9236)) (q (w 0x3f3e11f835e9f9b 0x22827e8c26106bd 0x26ac7e9c2fd0602 0x84c0f2824a9357) (w 0x28ce51988e483cb 0x84c1464fd5922e 0x3f2c5468e10851b 0xe443c04fd78f0a))) (q (q (w 0xfcc0f582748723 0xc8c7a241eb8522 0x3d1633b829d07e6 0x1eec2ee86f907f1) (w 0x26147788f249fb3 0x342c7a286651de3 0x3c943378ef09e4b 0x342e2d98fd91a16)) (q (w 0x3aae4c28b911d55 0x3f2a778cb911e65 0x3ef2799c7810dba 0x33ec4a84f458ea2) (w 0xa541fc4fcb927e 0xd7c13083f49fb3 0x6527eec3311fb7 0x1b344bf4fdf8e9a)))))) (q (q (q (q (q (w 0x39ee2f68e7a9fc3 0x25247f1c2ab19f5 0x3f96484895b11de 0xd827f3c21706cd) (w 0xb8c0538fe98b0e 0x3fb63c089a29fd7 0x3e3c4854fef9f3e 0x3fbc7f683c915ce)) (q (w 0xb8c5b38f5507f2 0x4fc4d986c90b66 0x8fc10d84230a7a 0x165c4e28e170482) (w 0x34e467c80410bea 0x3ea209fcfeb0b0a 0x17d44d9813f0c8e 0x161469c8cf90082))) (q (q (w 0x1e0474f413f9fd6 0x10409f85f50b66 0x33e469c86c91cf6 0x3fac2c284171366) (w 0x161c1718360827f 0x3c947548b048c8f 0x3d2c75586651d8e 0x2bf274fc4230b66)) (q (w 0x17cc4ec8ee30dfa 0x385c2cc82e31d3e 0x165c3238feb0b1a 0x4fc2cb8f15027e) (w 0x105c2ed8f188c8f 0x105c78c4afd8c8e 0x11ca755c6471d3f 0x17c44c283611a16)))) (q (q (q (w 0x16cc1718eab0bde 0x2bf42d8811f0b0e 0x4fc78a84bd0c8e 0x10437e8de088e7) (w 0x17cc2fa879d1dc6 0x11ce239859113aa 0x191c25e8f4d0861 0x652239c13f08e6)) (q (w 0x17bc23987590b66 0x243209fc13f1d56 0x228c49788db104a 0x1da4763447391ea) (w 0x19b42c382e306c2 0x19ac218858d0a7a 0x4fc3a5813f097a 0x34e433381948c8f))) (q (q (w 0x12f42c6885d0862 0x191c09f85850b66 0x1a5410d80a6832b 0x2da477385851366) (w 0x3fac21186470c9e 0xfca451c1951c2e 0x228a3b5c3f90ed6 0x3f7a451c13f0e9a)) (q (w 0x228c21886671d22 0x16cc25e81950bfe 0x4fc3a58647027e 0x10c209fc13f0e9e) (w 0xa6c12541958cd6 0x191e2c483608bff 0x69c2ff46678d2e 0x3eba451c21b15fe))))) (q (q (q (q (w 0x29c1b0835f01fe 0x3d9257ece1705c6 0x19dc773829b16ce 0x2bf420884230b16) (w 0x385c09f82e30c9e 0x86c3334b698b1a 0x3a4c7a346679c2e 0xb8c0538667130a)) (q (w 0x3a344d14d0b8b1a 0xdbc4854de19f3e 0x3da47468f570eea 0x1b241208de10792) (w 0x10444d989c51d1e 0x342c21186771dce 0x385c29e864f16d2 0x3caa1e4c5970b1a))) (q (q (w 0x1cc43918b698426 0x3ef414c8f6506be 0x3524747867701fa 0x2bf420884230b16) (w 0xb8c1e48bf90eba 0x166429c813f097a 0x3daa1e4c58d1c2e 0x13a402082170382)) (q (w 0x3fc2c480fd001e 0x29c333870706c2 0x19cc33a846f0846 0x12f417183c917f2) (w 0x13a21e4ce17027e 0x11be37d879b0e62 0x260a685c0911121 0x1bf40f24de18eea)))) (q (q (q (w 0xa642c580fd0082 0x11bc70b84230cee 0x12f45fc8afd0822 0x11be171813f0792) (w 0x19dc14c87a507f1 0x40409c8f5d1e62 0x108c2c5867708de 0xb8c57e800b0822)) (q (w 0x385c29e8599027e 0x3c521e4c3c90b2e 0x108c053846f8cce 0x165c17183c90ce6) (w 0xb2c7cf8ec28793 0x90402081390ed6 0x34e474786f10e4e 0x14f417189b3138a))) (q (q (w 0x39642c685971c2e 0x4fc2c584bd0cda 0x199e1e4866b0962 0xfe41fa833d15f1) (w 0x1d447de87b70536 0x385c171858b0cce 0x4fc33584b10b1a 0xb8c23746678792)) (q (w 0x3b9a237c6670b2e 0x162c080803d1f52 0x29c00584110846 0x199c2cc864f08de) (w 0x1d2c1e4813f0e9e 0x141479a43c98792 0x190c21e893088df 0x6d475e46679d7a))))))) (q (q (q (q (q (q (w 0x229c4a9895511be 0x1dae5b88b928e4f 0x14463b387630a21 0x162c0558de71f79) (w 0x2fe43ae85551e2a 0x3a3c21884711dae 0x4fc6da85930062 0x3c6425e83c914b6)) (q (w 0x3c62055c3c9082e 0x2fe420b80ab1a92 0x164c52d843108e2 0x12f41e4813f1b6a) (w 0x2ac3aa8e9e8157 0x3a3c78a40ab8792 0x1c8c5b4835e95fb 0x3b5c5fc82e30ef6))) (q (q (w 0x2ac2c580fd13aa 0xf2452d84bd027e 0x10414581e48e47 0x1c8c33a870709d2) (w 0x2fe41718e8f01fa 0x2ac2c589d51dae 0xf2452d84bd027e 0x11c46a48e9e83cb)) (q (w 0x16740f28bf90862 0x296c25e813f0156 0xf2420b8e8b0792 0x27547478f4483cb) (w 0x7940558b5d14b6 0x3ea4752428b8792 0x2c1458101007a 0x65452d858b0b3a)))) (q (q (q (w 0x4fc1e484bd085e 0x1d2c05581e516ba 0x3a3c78540ab83ca 0x36d478685930062) (w 0x296c21886630eb2 0x12f4055813f082e 0x7967498fd4832b 0xfe40a7861112d9)) (q (w 0x1bdc27484eb0e62 0x79414d828d0082 0x3a9c006875b034e 0x2c1c3318665130a) (w 0x16341718e170a7a 0x2ac25e8bf90eb2 0x65409f858b01fa 0x191c0ca8e1715fa))) (q (q (w 0x3a4c792419585c6 0x108c4c28f151de2 0x1d6409c8e9f0b1a 0x162c08d800b0202) (w 0x3a347cd41a78822 0x3a7c2c687bd07f2 0x27147e086c9047e 0x4e43ac81a71366)) (q (w 0x162c08d81010062 0x654053800b0822 0x2ac09f84bd05c6 0x2ac20b8f36814f) (w 0x162a053c0a70b2e 0x29a09fc04101fa 0x2ac3a680ab0ea6 0x234c1898e80814f))))) (q (q (q (q (w 0x22dc4cf892111de 0x29744ca4195931a 0x342452e898c834f 0x3bdc3c18de9034e) (w 0x79621a8030834f 0xd841b2826b044d 0xb8e0178dbe8517 0x13b21e4c4930081)) (q (w 0x385c3ba860b0456 0x11c63c2878104be 0x3f62276c3810ee9 0x1bc434846478762) (w 0x157c6f34723892e 0x267e2c789d68e63 0x32d24d9cecb161d 0x145c55a49d78de6))) (q (q (w 0x2bf61978e6894b7 0x16c2584cb091f7d 0x3fc1b04b698966 0x2fe6224841496e3) (w 0x105434884e51f51 0x1bec39e4cb58932 0x36fe20a800e9a93 0x3ee272cc35d0f05)) (q (w 0x1e143c08e110da6 0x39a634683649c23 0x3a2e44f830111ad 0x3102251c4a30061) (w 0x2ae45784c418366 0xa0c38e4ab9887a 0x3a3608d858a95e3 0x3a74fc6270c79)))) (q (q (q (w 0x15a44d7409d813a 0x176c2ad8554935f 0xc4c18a887a9d4b 0x23241548c9490f7) (w 0xc2c2a187490306 0x1e0412d84cf026e 0x15ec36e8a7d150a 0x69c74a860712f6)) (q (w 0x3a4a0d3c64f12fa 0x25ec36e87810eba 0x69e4be8fb5034e 0x25ec74a86dd1f91) (w 0x2a1421f8bd09d4f 0xaa450685d314fa 0x254467d85170f02 0x1b7445688c9127e))) (q (q (w 0x3b0e21a899e9d57 0x28c2771c7bb0a1a 0x342426781370bce 0x1e045428e710bcf) (w 0x3a5436e88ad1192 0x25f44bd8ea7059e 0x69e0d383d90c9e 0x3a547da875d1d55)) (q (w 0x3aae106868a9d4f 0x69c32785971d4d 0x39c45e285e6834f 0x22b44648781150a) (w 0x193c0d383d90dba 0x33da0d3c97b1d2a 0x4dc5e18bd1185e 0x18fc3c08783099e)))))) (q (q (q (q (q (w 0x25f22f3cc790c7a 0x2a0422141a7834e 0x2f4649f80030092 0x2f4415a834d0ee9) (w 0x30bc3f68749109a 0x34242678bc3026e 0x2a147388bc518f2 0x260c36e8e950f02)) (q (w 0x5c452142b5927e 0xad25e2c7bb069b 0x3a4a15ac2b708be 0x1e047e4875d0b1a) (w 0x3a5433b864f056a 0x69e45686dd034e 0x1a2c5fe8407090d 0x2e4440b835f040e))) (q (q (w 0x342426783891786 0x2d7c7a38a851ce2 0x193c2bd88ad034e 0x110a0d3c6dd1d2a) (w 0xad626785430812 0x110c24388171095 0x25ea243cbfd080e 0x110c32041a7834e)) (q (w 0x1dd20d7c005035e 0x26d44e58543997e 0x21c2aa4bd18ba6 0x6d432082df0866) (w 0x33de6868d0097fb 0x183a680c2411b19 0x216c4da84fb0256 0x25f2753c0291396)))) (q (q (q (w 0x10fc18541a7834e 0x18f40d985e7099e 0x179e3bf81370c7e 0x3b8c778c6b3133d) (w 0x1e0c77bc6c91dc7 0x181c52e89170bce 0x6cc61045e78af6 0x6ba786cc790c7e)) (q (w 0x1ba43f68c21109a 0x30643ba83811e1a 0x2c8c2df85c30b8a 0x24fc22f85e712da) (w 0x254471d86428bcf 0xe0470e4f0d899e 0x30643ba852f0f9e 0x189c3148b230ee2))) (q (q (w 0x193c46485e70e86 0x2a022f3c983127e 0x30bc64a87490092 0x6cc2678bc30616) (w 0x4dc63c863f0c7a 0x12b43b84e1d8efe 0x24fc5e88f171e4b 0x156c5fe84f097a3)) (q (w 0x267a5fec5b312a2 0x28445fe8bd10456 0x181c70e87830dd2 0x2ff62bd864f127e) (w 0x245c446856f1bcd 0x14345fe8313062e 0x38ec31f4bfd8b66 0x6bc2568c3a9c3b))))) (q (q (q (q (w 0x26d4436884d0d56 0x387437480390fda 0x17143b88775047a 0x25b474985bf0b86) (w 0x117c388864f17fa 0x35ba0d7c93f0cf2 0x15bc6f389170626 0x14cc030888d02be)) (q (w 0x20440118027083e 0x1f8c5e888450f9e 0x16cc22f830b0fda 0x8e2868607127e) (w 0x254431b82e109e1 0x4dc2e981350f06 0x134c78648458e8a 0x1c8c0204bfd988a))) (q (q (w 0xd846a980fd165a 0xe9c47f891711ca 0x1e0c1c483a30732 0x8a61dc24d0dd2) (w 0x1d0c2bd884517fa 0x8e61d86290c4e 0x26d411e84ad1bd9 0x1dc43ba852f0a62)) (q (w 0x8c4b685c30b8a 0x193c0d787431876 0x8e4c185e7127e 0x275c1b281430081) (w 0x356c0078aff0e46 0x1abc4ea821b138a 0x245c41284f0835f 0x3a4c0d788ff16be)))) (q (q (q (w 0x25ec45680230b22 0x272a011c1a70cee 0x170c2e289b51a1a 0x21163ae88e28bcf) (w 0x32ca27dc4fb0c21 0x2cb40f24bfd90ae 0x30ee77b878083cb 0x23fc3c283891c41)) (q (w 0x245a6f6cbe11967 0x30ee2c78ded1876 0x8f437484ab1d4d 0x1dd43c08a190c12) (w 0x30ec4b68ae30ee2 0x19dc22f87111306 0xd9261dc023034e 0x38845c84ded8b12))) (q (q (w 0x166c3c28b5f0712 0x8c0d38c3b1c3b 0x1cc007402392f6 0x86c6f686949877) (w 0x86c3494e3b9c2e 0x1e0c3648e3a9d4f 0x38841c481a70046 0x165448b8c6d11fe)) (q (w 0x223418b896d1306 0x29c33b89af115a 0x31b60d380230b1a 0x3b5277bc49917f1) (w 0xa6c77b800f0432 0x155c29f8e1700ee 0x31c447f4ed59d26 0x2b8c3c283891c42)))))))))) (q (q (q (q (q (w 0x19dc2ca8c6d1daa 0x16344b68983014e 0x245a636c1a70046 0x3c364c18ed594ba) (w 0x385a78bcc6d1e61 0x1b243c183891146 0x42c47f8f171c76 0x31b40d380230b1a)) (q (w 0x385a451c0230b2e 0x8c4518c6d8d66 0xecc0204023834e 0xe6467b41a78762) (w 0x33de07e83609147 0x8c4c04e3b8082 0xa6410d8f1a8047 0xc2795c99f1e2f))) (q (q (w 0x12446a54f379bd6 0x3d2e79b8d5b1a97 0x126439189d7027d 0x3cdc24886969e9b) (w 0x2dc46ee80409eab 0x162c24b800f1bbb 0xc27abc12101ee 0x37742488f5d8242)) (q (w 0x3c07f858b1402 0x3a4c7a582230442 0x16cc7a68f171e56 0x356c0ce800e9403) (w 0x86c52e89170bfe 0x260c4cf8f4d0bff 0x356c6a585b09e57 0x12442c54d4b9bd6)))) (q (q (q (w 0x3c7ab80ff0b62 0x3cac6a582230442 0x16cc7a68a011192 0x17fc4644a018046) (w 0x260c5008e171e2e 0x17fe2d980231e9a 0x260c500c69b0ee1 0x27e22ffc5ff1a97)) (q (w 0x24626f5c7bb02d2 0x20ba795c9011406 0x5c41fe4f4b8932 0x2cc47644f4d8672) (w 0x92a7abc1690c3a 0x231a7b4c19d0432 0x27e27b5c8fd155e 0xa6479387bb1eae))) (q (q (w 0x35e27c7c8ff10ee 0x3da47cb8f91065a 0x270400f81a31e4e 0x3e3c74982e310ee) (w 0x19bc14c898311fe 0x35e605385ff0046 0x87a7c7c7bb13f1 0x3a1a7cdc0410de6)) (q (w 0x347284faf833e 0xf4c0f982c69ca3 0x1c8c7cd41f38242 0xb340908fae9f37) (w 0x3efe728800f033e 0x3d4c24881f30061 0x260c793832d1f7e 0x21dc2ff8d790046))))) (q (q (w 0x385c2ff88ff1306 0x3a1a2ffcd4b1af2 0x8c43bb48778346 0x6f41d0820d0d4a) (w 0x205c40f8a6d0302 0x10dc09b87ed0ffe 0x342412d84cf1786 0x25f44c18a7d150a)) (q (w 0x3a544bd8ea1125a 0x74c327857b0bfe 0xb320c0c0230cde 0x1acc78b41bd8106) (w 0xbff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2804229396314603143186),(17,628948502250169395357303505023),(20,224855228514332),(28,222656339492894),(44,117659959255191),(50,4611938249146934468633),(64,7969952814327376576658),(70,4685725226541284319257),(78,873798943896707223),(83,129758010237125),(85,1062977620600905925),(86,117658147291287),(93,1144046259231162536),(103,119309159661721),(113,27505866598602031528951835),(120,589330793994154389098380648603),(122,986394981894955163),(124,873801142920011931),(133,1144037462735388731),(139,9445602264933326889115),(149,8523096095),(152,3505160629620660584479),(157,4381530377107664070383040023658632),(159,8191340770308690239662),(160,9371810785588482990238),(168,53332622434329),(191,1315105519970877477),(192,5152356036069617315556859533320287),(195,123710025162926),(196,140754468823265),(202,5111781307900025492770638806351934),(203,126452360945775),(211,113262651236539),(215,1139543212648259771),(222,64079857656636174352187538),(229,7010605021207184343207),(234,116554071449625),(235,100064081723451),(237,36573843294895179458445337),(242,633898146676455121517207363740),(245,589329885750132555601174405280),(249,128105252724893),(250,101716705083529),(251,42540448221153377255048924869594259616),(262,1342104577746755623),(271,8781713157804248031390),(279,737844302235972945069583220773),(281,562984042241605677),(283,508967238012370989),(295,252231819058356271),(296,69826572066863),(298,963148483982941124279658594329),(300,33852911673072115048087580),(316,4169256928723025199151),(323,314466089897888386106192527384),(325,1053945128685944986),(326,8707732500335073534116),(346,1468225710895726663),(349,46734747738185),(369,138553499222189),(371,6715425559486774337590),(373,7896044216645155479575),(386,38387416644891793995292722),(387,292766964684890131),(389,29017724957496355705962526),(419,7084387493899240202298),(422,77380144799411770624581785),(430,1080992568865448047),(440,32342418481323986898894866),(441,29017208394613598349262876),(445,105565196886077),(456,8634112159975964926046),(470,34156250045203587925491742),(481,105565600006207),(484,986399931912011934),(485,1144028117624897718),(487,1144019871287689398),(488,131957302050973),(489,12148048029),(493,572025878663061569),(494,34156213156237183216525375),(517,445903097790259253),(525,5704884291),(532,954873085387014293),(534,72846488535439421625344175),(538,77380144857966262831554733),(540,572004986935435337),(555,8892371098751414689994),(560,2089062),(561,140754468823130),(563,51683154108442),(564,100064081854523),(567,72846562295390820097409222),(568,66196547508902226247270473),(569,69520614190264056617959496),(577,32342123319906909152313362),(579,18279055402533635685229875156897816618),(593,11544002637),(600,13624737989),(602,130305752391836),(611,508966138500866127),(612,16980517089),(616,807175292772413391745388707906),(619,8560262141533687939208),(623,1058468521871622306),(630,8389042221),(632,1761334),(633,9445746380113348837400),(637,101553901355193411524165664),(648,616566683710492424974672396448),(658,218259165700130),(660,120895902762751938202714130),(673,68725315903517),(675,3210107306630955065382),(680,84023812842954239150112792),(686,136903761068118),(722,16980385964),(739,56630956449871),(755,314474552489445781036144640044),(765,1144037465621479638),(767,8892389092256921264297),(774,117656267776091),(791,213310087823369),(803,9445818439364909588640),(819,70729539640538431069282342),(830,69826572410959),(833,90069069184355891866329122),(846,131957099831405),(858,139104127639708),(860,139104396091548),(862,138554573168874),(863,130857655681133),(865,8855504637149427892396),(885,33854018603831621241389086),(892,1085480772847411358),(896,1062978720179380399),(899,1144046262788374758),(900,72845197051658138817970329),(911,71939757002459145424207920),(913,1085497268340744399),(915,579425459516212020876564824150),(920,72846082666531905810735257),(921,1062954527165358244),(922,633898146491870578942523408544),(948,136904835506324),(949,9371810782839703068731),(967,1080992565509988411),(983,3210107310478574501918),(991,69826572542014),(995,213859441066002),(996,46734747541529),(997,216058464321554),(998,22971951976621062603735068),(999,218257487577106),(1000,220456510832658),(1001,220457182003228),(1002,224855362748446),(1003,69826572173359),(1005,3252489),(1006,213310356422684),(1007,38388006958741289752182814),(1008,217708402933788),(1009,220457316237342),(1010,222656205258780),(1011,3186967),(1012,213860246470686),(1013,1013423178809458849),(1014,217708537167902),(1015,3186987),(1016,3219733),(1017,69825901322319),(1019,3219749),(1020,3252501),(1022,1541641414099589639752234892959762),(1023,3219755),(1024,3252503),(1025,23576045938027306682605586),(1026,3186971),(1027,3219739),(1028,704566),(1031,14757800630218742456355),(1033,3318049),(1035,3219787),(1036,3252517),(1039,3252519),(1040,23576045938032805247467550),(1041,1139543209829400752),(1042,463906499706937385),(1047,130857655943341),(1051,3219773),(1052,22971952030670855738851356),(1054,495453140528062499),(1056,1058466322244468931),(1058,123159731503158),(1060,3187015),(1062,3252551),(1064,4169256927623446454313),(1070,123710025195694),(1071,3187039),(1073,69826572148783),(1074,1071985918897512661),(1076,9298240007917838893258),(1080,257522661627167856284936847398),(1081,3136216739298148761625),(1082,257522661627167856284936847401),(1083,7822234733904502423698),(1084,76171182144862936817508547),(1085,756688308402659385),(1102,508965588745117734),(1105,38388006810105460424171564),(1106,70125667436420724566597785),(1119,864790092890742843),(1203,623991299897468042646137585720),(1227,628944270603886796242842714238),(1228,1135043461647253624),(1231,15101288620),(1232,4685936897923196837929),(1234,136355549855849),(1235,9150449851756031451193),(1236,8855473099851233566804),(1237,864791195288543289),(1238,1116998272919437369),(1239,959377234703327385),(1240,65288746528717261354745992),(1241,129758144192687),(1242,215509513912350),(1243,2877989338365145890834),(1244,31132717844420014532444178),(1245,986402131136774339),(1246,68726725025845),(1247,69826370822199),(1248,968391031027835033),(1249,210472778704296257388619669522),(1250,1062978719374139562),(1251,14351949731601798414357),(1252,968391031027605652),(1253,216059135492124),(1254,2878034374362090684444),(1255,71335294313361752313847966),(1256,140203773485214),(1257,586854611093760847591421329563),(1258,16980336812),(1259,1085497268340482223),(1260,140202699612334),(1261,3800308533151081578537),(1262,3210012722792375926809),(1263,4543809454630866704214562509619350),(1264,9999917138),(1265,31133049939862585220587543),(1266,140201558532283),(1267,855786745283059866),(1268,1076469725167837367),(1269,1085496718316355754),(1270,132507192058014),(1271,1071985917487964323),(1272,140204713017537),(1273,3837386691975114801231),(1274,4058752127208774033481),(1275,2398355985198288879658),(1276,9445818439364506886304),(1277,69825498669118),(1278,140200686084250),(1279,8670969634168966987930),(1280,1941629),(1281,8389140539),(1282,391859901389250585),(1283,77380661380311126722076848),(1284,77380144655278989221634208),(1285,69826572378191),(1286,69824827506767),(1287,16980287578),(1288,8523472958),(1289,9371950397727291392174),(1290,572015983460925478),(1291,69826572509246),(1292,69825901346895),(1293,69825498570784),(1294,113262516822174),(1295,69825498636350),(1296,140200283398298),(1297,252231819259576340),(1298,8191340768109130113186),(1299,53332421566490),(1300,8892199942721839112352),(1301,77380144655278989020307616),(1302,4058752127208774099017),(1303,4464621031426389368905),(1304,23576414949485369715179550),(1305,100064081723457),(1306,572010484829003831),(1307,69826370871351),(1308,572010484828954679),(1309,53332421566496),(1310,70124486727690471777525896),(1311,72241877839983394625495176),(1312,140754468872353),(1313,77380144799411770624311449),(1314,68010047216050380687458440),(1315,77380661380308926490812592),(1316,131407344656581),(1317,2693476858882863341588),(1318,139104396091611),(1319,140754468872411),(1320,14228693186),(1321,130307833209004),(1322,139104396091605),(1323,140204713058517),(1324,139104395894977),(1325,463918596079820822),(1326,8389140533),(1327,463922444504809545),(1328,1153027619291398207),(1329,47834460495897),(1330,544971292999589924),(1331,119311307284644),(1332,69826572574774),(1333,3578961115065449054239),(1334,817073675336435017756311044138),(1335,279253966913970198),(1336,391858252256043033),(1337,30830043577578349324943378),(1338,4685765759488022167590),(1339,26296534919090934823403545),(1340,1751948089373245458),(1341,9445602261084835020960),(1342,572015983528304678),(1343,292766415130648598),(1344,5839167508),(1345,69826371133527),(1346,572015983528304710),(1347,140204713058540),(1348,70730351788226115544768659),(1349,16040058974),(1350,69826572542046),(1351,53332421566544),(1352,5839167556),(1353,8892393620597372223599),(1354,423386199232012313),(1355,53332622712857),(1356,279805884750127966435708051464),(1357,16980385882),(1358,62128917299273),(1359,4058752127208773836841),(1360,3136198723250170396697),(1361,7969930299079226622021),(1362,74961259993873605262114980),(1363,117110136406163),(1364,4058765638557747568713),(1365,508965588745117766),(1366,69826572509278),(1367,8389091381),(1368,423388398590812185),(1369,8389533803),(1370,463918595878494230),(1371,255041945107354301976484962354),(1372,33249297426088229165588535),(1373,69826370871355),(1374,463922444773285961),(1375,7121298993149453271193),(1376,252231819058339862),(1377,534854781291855223646099546248),(1378,128656686538949),(1379,1148531167630712990),(1380,102266796671027),(1381,1148531167630713006),(1382,77380661380308926557708457),(1383,441402796966109239),(1384,2398342472750273544230),(1385,292766415130648614),(1386,1067476271016558792),(1387,8633941019887496151101),(1388,572010485097439257),(1389,16980287660),(1390,69824827342879),(1391,69824827285535),(1392,53332622680093),(1393,68725987065885),(1394,463922444504735766),(1395,864793395251372126),(1396,864791192536989755),(1397,571990141984759834),(1398,167680758104094),(1399,72846562326919315621159088),(1400,6166132327208283627314883133276200),(1401,981901272838471763),(1402,1058459725174702275),(1403,557140121141952939102823506070),(1404,123156108107928),(1405,71637414930178279128506504),(1406,918840439003775129),(1407,129205368479907),(1408,69826371133531),(1409,69826169856094),(1410,1008928922883293336),(1411,855786745685713044),(1412,855786745148768419),(1413,12080996517),(1414,38552297428851324730076458739156008982),(1415,129205368479919),(1416,8523206504556082290853),(1417,1153060605781328056),(1418,9445818464106941358256),(1419,633898146602654643770208157857),(1420,69825095983174),(1421,873802793865199775),(1422,69825498431519),(1423,69825498374175),(1424,499930348655099951),(1425,8389042205),(1426,10805321808),(1427,1067481766225600674),(1428,1071986469458534605),(1429,129205368479917),(1430,132507057873052),(1431,1058458075168858268),(1432,132507192090782),(1433,963886874597425235),(1434,14966808735),(1435,77379554418017075342016686),(1436,65289410679062857581273236),(1437,391847256133115929),(1438,9408897943914786971846),(1439,9445818463007429746864),(1440,9445818460807802511536),(1441,9445602261634255134873),(1442,102266796236910),(1443,140754468872427),(1444,918833841128644764),(1445,1071986469458288813),(1446,1035927981531652261),(1447,4706088540918339015584700628803736),(1448,65289632134584929007206536),(1449,12483723389),(1450,65289410679062857581273238),(1451,4685909879624168808473),(1452,8633891473697612832933),(1453,136902151151780),(1454,139104932954305),(1455,139104395944129),(1456,118761551593629),(1457,8080547705428978802836),(1458,136347026006057),(1459,1157557611157856458),(1460,1135030265628418204),(1461,69825297080375),(1462,1004420376862851223),(1463,8855491099960185708638),(1464,120409275457683),(1465,1085498367852232860),(1466,8892402629444485013660),(1467,4464440855001540362265),(1468,819747501359702073),(1469,423386198426705945),(1470,117110337872029),(1471,34155733437280435375947804),(1472,279803768318201326599965736985),(1473,38387859384773308255117337),(1474,4611978784842518552624),(1475,8560293671679284551816),(1476,8781713157803979694253),(1477,279255616248537126),(1478,1144037465285902431),(1479,819754099503210553),(1480,105565599555647),(1481,9371810782839703584831),(1482,864790095776915513),(1483,32039412254177979615526942),(1484,423388398255300637),(1485,23576414872910430543740949),(1486,123159933796447),(1487,279803768797897737309371170839),(1488,22971951954095916701679640),(1489,2039862),(1490,1765463286167887918),(1491,153387106943006),(1492,38386604771976469790736409),(1493,140754468823196),(1494,1270046982970499095),(1495,155585324793874),(1496,53881573171253),(1497,140754468823253),(1498,152287461081116),(1499,38386272807148185243189276),(1500,2039910),(1501,72542264296175421910302745),(1502,58830784970802),(1503,571989592027619350),(1504,9445854489604351598745),(1505,1765463285496799278),(1506,8892344075503443386521),(1507,106115020128409),(1508,255040433950061765992905064473),(1509,28714792440736857998065692),(1510,1153027620231053345),(1511,53332622811209),(1512,524924964663887909259504369708),(1513,445889352217042980),(1514,53882177216562),(1515,58829979541554),(1516,92367097372725),(1517,109962438058089),(1518,1761382),(1519,119855291048031),(1520,69825297129531),(1521,4611978783192714027033),(1522,70125372288515545213763736),(1523,213860716535842),(1524,50033483751449),(1525,572019281995718711),(1526,797199263834374224),(1527,4464621033074113126441),(1528,8855473106448706035808),(1529,572019282264154167),(1530,31133492661720353645772818),(1531,21103583724320458166969515725975396370),(1532,968384984049549507),(1533,1144031967324389459),(1534,960675323987423975795474014233),(1535,31434764786843090300485657),(1536,382838407678042141),(1537,3578961116714783645727),(1538,51682885672982),(1539,1071986469458256035),(1540,2039894),(1541,136897721278559),(1542,140754468823259),(1543,8855491103255029473344),(1544,131957099847791),(1545,8523620431),(1546,8855473088856519991360),(1547,9371954898027645567102),(1548,5704687635),(1549,18444782921879008325203193786251018258),(1550,594281344819634415148780257416),(1551,102266125508775),(1552,210473382429295763860352106514),(1553,1067481767097942170),(1554,45084607799346),(1555,31435871780643095672332324),(1556,51682885541955),(1557,968384434159239314),(1558,1035945575865442501),(1559,216059739791394),(1560,8855491120847215517792),(1561,8634085102639039438944),(1562,572010484829167638),(1563,51682885673030),(1564,216059739389972),(1565,959373384130699413),(1566,8855473082259450224692),(1567,4612194985665400275021),(1568,31435871623017108714364936),(1569,10256777031044749778965),(1570,69825901289551),(1571,61028734484559),(1572,698225386124081004004965048341),(1573,51682885574723),(1574,155585995964444),(1575,51682885197843),(1576,1499222),(1577,4132561623149539852316),(1578,71032657030107717078442184),(1579,77380144848956864553558189),(1580,38386973783413639350566940),(1581,51682885148691),(1582,14462684255184784711726),(1583,283757564930498568),(1584,2693476858882863341590),(1585,1270064574820999191),(1586,23576414872910430543773720),(1587,1499238),(1588,72846340934460285912662152),(1589,7969822188495894118536),(1590,1085497818096558293),(1591,123159329726664),(1592,4686035998008270086172),(1593,6107603012),(1594,4169459613798484254789),(1595,6510215199),(1596,495453140527947811),(1597,113262651236535),(1598,18444782939215004799855922734774337560),(1599,68723503636517),(1600,68727060570157),(1601,68727060521005),(1602,14315236404484656144428),(1603,4612194982365254492201),(1604,8389091357),(1605,8389533773),(1606,4612194968070194053150),(1607,213313645322299),(1608,4058752127208505663558),(1609,382851052867067929),(1610,31133049908326391303356434),(1611,75264524574546076341141640),(1612,3800421137436625002521),(1613,138554371817629),(1614,117110337872025),(1615,8052371658221929967806404574388258),(1616,423386199433338905),(1617,1139543212849717450),(1618,463922444504834121),(1619,554662426678488025538321612936),(1620,4169446103000004878409),(1621,4685981960860727042096),(1622,34155991619645370628620324),(1623,57732997009081030029770888),(1624,122608097247391),(1625,8670956115120593027130),(1626,628946084214071732561113546947),(1627,571987942693027887),(1628,869295345141883030),(1629,508960090314432585),(1630,69826572460111),(1631,47834460561437),(1632,3210116310532077584413),(1633,47834460725325),(1634,279807698175818430521299845167),(1635,6107602964),(1636,4464494904794943995929),(1637,69825498406943),(1638,423386199232012319),(1639,12175256455500821782597),(1640,842224813472366655),(1641,842242955816951890),(1642,68727060471853),(1643,85232627959588627222331413),(1644,571987942693027871),(1645,1751970081485447198),(1646,9187564034978299257016),(1647,38386936952997878155296798),(1648,391848905400557599),(1649,572007186294120503),(1650,1148547110146531482),(1651,9372022455321329320094),(1652,4058752127208774164559),(1653,1058450378587496602),(1654,3578961118364319547421),(1655,4169459613798484222000),(1656,101553901355202757373001760),(1657,53881774465043),(1658,270246767524896803),(1659,120409275457695),(1660,1062978719642771663),(1661,53881908928562),(1662,53332421566486),(1663,69825095983166),(1664,11476992165),(1665,77380144857966264442429647),(1666,69825095983126),(1667,8892402629997260054577),(1668,69826169856062),(1669,8633760831919385665559),(1670,8389140509),(1671,14027071585),(1672,53332421566534),(1673,463924094040727625),(1674,1121528812863496361),(1675,9187564039926101582008),(1676,3209985700643312181268),(1677,7121298996997744017558),(1678,139103993340097),(1679,47834259382294),(1680,69825498636368),(1681,10847144907794861588519),(1682,544968543952085028),(1683,123156108132504),(1684,9445602264932790018197),(1685,9445872508402115477685),(1686,139650460467310),(1687,102266259726501),(1688,554663031731783739946193559688),(1689,304928894237698004548296326711805285138568),(1690,69826371084375),(1691,130305551278274),(1692,129758144315567),(1693,569517102465632852031327158328),(1694,53332622712861),(1695,572019281593294925),(1696,8043739782374401204373),(1697,4132561623149070090268),(1698,1787975785739903027),(1699,623979815102181679475158564902),(1700,77380661380311125581226160),(1701,2064621),(1702,628944270603760678959393341498),(1703,77380144857966264442167465),(1704,106115154485396),(1705,869297544702107805),(1706,71939794188745597435625671),(1707,574473699433001613256558190728),(1708,4706088535477877643381044008992904),(1709,120409073991827),(1710,490928097672495149),(1711,572019282264203323),(1712,7822288781497741836434),(1713,68726725025851),(1714,69825901084719),(1715,38084705520614419095470110),(1716,69826572116015),(1717,130857655181387),(1718,4612194985665400152109),(1719,562985691307679776),(1720,423386199232077855),(1721,572008835561701407),(1722,4685936915517463478345),(1723,572013783632502857),(1725,572019282062999599),(1726,572010485097439287),(1727,59929893904416),(1728,490928097269751840),(1729,2776770847971051732626157993881245964991602840),(1730,7859218298442515480729),(1731,117110136406169),(1732,1071986469458370723),(1733,64382974645346056633786504),(1734,94569476980901),(1735,9187564043775398912153),(1736,3837197517698202148902),(1737,1053962722549948575),(1738,815244452293714068),(1739,959366237774971033),(1740,69825901371471),(1741,3136216738748392947737),(1742,6644473876),(1743,572019282264465495),(1744,69825498669136),(1745,12349513749),(1746,571989592027619366),(1747,959351393294139539),(1748,2039934),(1749,76171182126845789596090492),(1750,4464607518428148195369),(1751,70125113957525223174865049),(1752,70125667485961969869537416),(1753,4706088545755149233812123208401032),(1754,9298167941526634266821),(1755,131956429430987),(1756,1135030265628467356),(1757,76171182081805395611517137),(1758,7637866384454172639403),(1759,909835989534654610),(1760,8191340768108593004690),(1761,4464575970687882510377),(1762,128656686538946),(1763,1058459173740961950),(1764,75264524615078472987492548),(1765,9187564039926839845057),(1766,314470623812604961912840142878),(1767,101167217877161),(1768,1004412131129745566),(1769,70126220762172394527023240),(1770,5192893617573520432040601749684385),(1771,864788446912536744),(1772,5192893617573557357036902855041192),(1773,14026547294),(1774,66196289524728113816305811),(1775,140201558548671),(1776,2064444),(1777,1062946280693858347),(1778,77380144848943669944123561),(1779,72846082666532455566549145),(1780,8634112153374935605300),(1781,8892344059559182409887),(1782,120410147872938),(1783,119860459299015),(1784,3800470672084522426409),(1785,1139547610694770881),(1786,860289794953273506),(1787,2454426603986959475601243359338546),(1788,1148547663123792063),(1789,8707921659766498492578),(1790,572017632124346423),(1791,25692477869177889213480988),(1792,15101239468),(1793,112712022794402),(1794,1139541563380416668),(1795,106115020038292),(1796,106115020071065),(1797,1067454278904684692),(1798,8486511180289757937703),(1799,255037713571792705749449490454),(1800,76775645018617812804952158),(1801,130304276013204),(1802,1153060604975882388),(1803,14698586284),(1804,9335137999664885350570),(1805,1085494517682479270),(1806,9335137998014543552606),(1807,986400481130938523),(1808,1058466322647072955),(1809,31132976175410885589000222),(1810,32946032777861764011687964),(1811,126455112474729),(1812,65893984282842114504745106),(1813,38387527320874626991898654),(1814,8043640706481939251346),(1815,481941790480883765),(1816,572025879736836155),(1817,101167217844387),(1818,1085497818096607445),(1819,1139547610694721729),(1820,864791194214801465),(1821,986401580844015790),(1822,101167217746073),(1823,47834460635158),(1824,9335174027909329830075),(1825,130304880107693),(1826,981902380738789446),(1827,6789217065226944659604),(1828,8191327264457946112150),(1829,1080961229026295973),(1830,116558434312338),(1831,7896071223401391824955),(1832,8707921669112951423148),(1833,9408924972110560370878),(1834,161083554103324),(1835,633898146676441610717519790248),(1836,1080992568865447998),(1837,106115422937242),(1838,113262516986039),(1839,58337459986447837458366600),(1840,14351828114618972332050),(1841,8855446054064213532768),(1842,828761848849703060),(1843,53881573171219),(1844,1067482317927702682),(1845,8560212598639050645640),(1846,140754468872365),(1847,72846303896839356083912840),(1848,3948071662766516461609),(1849,1765453939111059511),(1850,8892402629446632693930),(1851,9408924974309382127772),(1852,130857655967946),(1853,122610245099694),(1854,32946106618881253572853788),(1855,32946217245302501107204124),(1856,3800308533151081603113),(1857,14361993299),(1858,7822239212209657339963),(1860,123153825914967),(1861,6863008542919232012345),(1862,122060489179293),(1863,1062978718233223341),(1864,628946084214071732561382170798),(1865,123159664648287),(1866,15705358435),(1867,9372026976514685665375),(1868,8486511197879192567903),(1869,9372081019710214209631),(1870,136901345747107),(1871,495453140528185411),(1872,128658296529007),(1873,128658296528958),(1874,8302021239698682855574),(1875,1071986469458370733),(1876,117110941851801),(1877,737845512822170671365331714087),(1878,8634112172071532355688),(1879,963886880972759098),(1880,106115154485412),(1881,4464607520627506995241),(1882,4464621031426389106729),(1883,623996742056138889707432247420),(1884,1053968770869780564),(1885,1080981572541087827),(1886,495454789863006246),(1887,77077507286426321207722147),(1888,815245002385178787),(1889,633898146676459634463690326209),(1890,102265185853589),(1891,1144037463138140328),(1892,72846562344933714600403120),(1893,129758144225455),(1894,76775645018635407138480190),(1895,138554573144173),(1896,105564391481393),(1897,623994323983120708371173310585),(1898,12885925941),(1899,128107333427397),(1900,8707921651519490203812),(1901,3948067150369923751991),(1902,4169446103000004616233),(1903,986394983572717723),(1904,17046552638),(1905,72846562340430115711295681),(1906,99517144965268),(1907,9371999958215457046632),(1908,959373385405841557),(1909,100067638714425),(1910,106663500767381),(1911,1085491219281592478),(1912,1085497818096607451),(1913,8191340768108928786603),(1914,136902151151764),(1915,8670956121172873871555),(1916,594281949503941168048057942112),(1917,39881586526911834102874981430835085439),(1918,100065759666233),(1919,837769048171569300),(1920,5152326321881675633140641840980141),(1921,986394983572783266),(1922,105015843971218),(1923,2064492),(1924,873787398487720084),(1925,138554573144189),(1926,16913006645),(1927,623996741687014832859635843196),(1928,77078319276464923813036200),(1929,74960485185585962558881940),(1930,16913400042),(1932,14363033668),(1933,8707678451092096893097),(1934,12885925947),(1935,117656267792479),(1936,75264524673640661775818925),(1937,16040058942),(1938,8389238853),(1939,12886425725),(1940,16913006778),(1941,1035933479894753382),(1942,12080619585),(1943,12886376573),(1944,16913006772),(1945,8633941017688607088734),(1946,71939388288306286689861830),(1947,986400481130938538),(1948,131957100601557),(1949,7822284278442500808763),(1950,123709756580034),(1951,9408924974858399916207),(1952,69521499633979590984949856),(1953,1080969476168458352),(1954,1144051210255122624),(1955,128658296528990),(1956,12214296627),(1957,1071985918628880557),(1958,9445746381770133414041),(1959,70730425552676714456277098),(1960,77380144857966264643616941),(1962,8707921669112414437546),(1963,72846488553453819128053921),(1964,1071986469458575557),(1965,1148547663123570861),(1966,13691617429),(1967,1062978718233108643),(1968,529896976431738580013463830676),(1969,16912957620),(1970,77379517465980482560008347),(1971,9372026984762097385631),(1972,8707921645471974891683),(1973,1008908583192993888),(1974,572019281996030039),(1975,6715425557287683899412),(1976,71031550027285117208395922),(1977,631420755329875341090602983582),(1978,9408902456310372868254),(1979,255041944849050336551080542231),(1980,8486340043501166444638),(1981,8855274894737781014583),(1982,8855473085561676226654),(1983,53881573171255),(1984,69520614145177476433330230),(1985,569517102687011803016435777592),(1986,3800470679781305147433),(1987,9445881516151193452734),(1988,9408902456310238666908),(1989,737844302162181460226912567322),(1990,69521130518907949995933751),(1991,8892344059559182409888),(1992,100617462030500),(1993,8265105217605241397306),(1994,67707741942622137526788159),(1995,8707921654817957978276),(1996,8855274923878597517424),(1997,8892393622247377756318),(1998,106115020169380),(1999,105565599989885),(2000,9187433411345168695442),(2001,8486367065097252626491),(2002,3210012724441643294745),(2003,76775275912596254239293566),(2004,76775645045663053291045066),(2005,1053968769125630079),(2006,8707921675710759395486),(2007,7822234731705076514962),(2008,105561639608375),(2009,105565331120191),(2010,1053968769528283263),(2011,1058450378587398298),(2012,8486367065098930667583),(2013,12214247475),(2014,1144042963649167542),(2017,1080992568865448030),(2018,71938096822548198619160739),(2019,274855031287409714097526390812),(2020,6715371508047794724962),(2021,117661972054066),(2022,104466155430061),(2023,104466155446445),(2024,104466155446447),(2025,864783495552507959),(2026,105565331120222),(2027,76775645036632211314434142),(2028,9445818439365110915232),(2029,9445602264933528436911),(2030,77380439803184168775884975),(2032,131949919068267),(2033,441400597942853687),(2034,76170222797050573493338210),(2035,855786745148760218),(2036,122610244894907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7419687bb07e9 0x126450086909af3 0xe2457f8b71001e 0x260c3c087850d92) (w 0x2dac65288089d0f 0x3a1c496893f11fe 0x604011866f12f6 0x1634238896c9013)) (q (w 0x8c337892d1306 0x3d1a238c8090302 0x31f20c0c4710302 0xaac53a8e231792) (w 0xb1448b88e505de 0x27540d18b5f1f22 0xda418483de88e3 0x20245af89169013))) (q (q (w 0x20b414284711192 0x1c443bf86e90072 0x25b42e285c303a6 0x2d12238c9d50456) (w 0x15042388a758eba 0x25ec2c881af11fe 0x6bc2c88e92835f 0x6042cb8023127e)) (q (w 0x38740c041af9302 0xa1453541af835e 0x205c1068a6c88e3 0x10dc5e1820d8ffe) (w 0x18f458185c304b6 0x25f44b687831d7a 0xd2c4bd8ea1125a 0x1d747d54bc99d2a)))) (q (q (q (w 0x16441158bc91d5a 0x19bc327857b13aa 0x8e0d781810046 0x60619681a303f5) (w 0x20a0d7c0690a6d 0xec41fc4bc98012 0x2cb43798b8898fb 0x387628b88dc9713)) (q (w 0x28740b781810061 0x163c6bc8f8f1bd6 0x1bcc6ea4deb853a 0x9ac1b04dd5852a) (w 0x3a1e0d3836084d7 0xd541ac838f01d9 0x21640a984fa86b3 0xe3e3ee89cb0fd2))) (q (q (w 0x13ee0d2818d1ea9 0x21665f38e670f8d 0x267a011c0231309 0x3dc0414e678346) (w 0x23941cb8a169e2f 0x245c4bf8e671f22 0x225a7a9c0230cea 0x3d5644088831406)) (q (w 0x25ea7d5ca0311fd 0x179a7a9cf311ea6 0x35b43c183991916 0x1e04369896d1306) (w 0x25fc4bd89170da6 0x35b6011864f1ea6 0x29ba7a9c2230321 0x9dc0c04fbf85ee))))) (q (q (q (q (w 0x13ac283871d0062 0x6c06f847700f2 0x20827e0c32d02e2 0x1e0c3a4825b0306) (w 0x3f062b78fc09043 0x3b1272fc1c11cbd 0x6c06f83f30762 0x102762c29102e2)) (q (w 0xd841858ec50986 0x23945a280a31ad2 0x5c400d875d01ba 0x156c2a086070af6) (w 0x1e0c09b8389065a 0x2dc478b82cc9d8b 0x29d41968e6706c2 0x1b4c3c183891d8a))) (q (q (w 0x3b162c6897b12fe 0xfcc26182910081 0x35a466c83890616 0x3bac05182a30f06) (w 0x6c3ae80dd11ca 0x181c2bd833902e2 0x156e464855b0a82 0x131c40d86a70fc9)) (q (w 0x35a4550830b0332 0x4dc18782a3107a 0x24fa40dc6d30f06 0xa8c032881b0b1a) (w 0xc3c66a875d11ca 0x3b14464855b111a 0x181c0e9864f0af6 0x260c4bd897f0da6)))) (q (q (q (w 0x25fc36987810a82 0x79c1f9406592f6 0x10cc3c18fc10712 0x21c2998e3f082e) (w 0x37c06e851700ba 0x5c42b7801b127e 0x79e196864f0b1a 0x384157806100a5)) (q (w 0x35a41b08e3f192a 0x23945a28091107a 0x145c36987830712 0x399c5b881bc80a7) (w 0x2f420dec32d1aa6 0x6f447f88631906 0x174c2e8893f00a6 0x254444687830712))) (q (q (w 0x25ec4bf86d31306 0x1b4c32781e70b1a 0x1944a8897b12fe 0x19d433989811ada) (w 0x164c04240538046 0x37c06e80550b1a 0xce42b7801b02e2 0x22342c681d480ab)) (q (w 0x254402988c900aa 0x19cc4c08d6d00ca 0x1b4c3c080230cea 0x14e011897f12f6) (w 0x389408a8c391369 0x35a441e89bf0d4e 0x24fc47287710eea 0x1b4c1ec8ea90eba)))))) (q (q (q (q (q (w 0x1564b68cbd056e 0x2d141b08af903ed 0x17141c480550eba 0x19d432787810f06) (w 0x14c4b687bd1ada 0x8c4bf897b0da6 0x20b457840559306 0x13c2032c03916fe)) (q (w 0x171403280df9ad2 0x33545918781197a 0x1b4c1ec81d30c9e 0x23244c1897f12f6) (w 0x35b4011867500aa 0x1e0202ac05312da 0x25ec36980551d26 0x14e011805312fe))) (q (q (w 0x261202ac82f1c2d 0xe241af405380a6 0xcb46e789d480cb 0x756270870c837b) (w 0x2e7a0f3c9e31f7d 0x30d4540860b0222 0x63c0e841118b7e 0xa5c1fa418f84d2)) (q (w 0x356a0fbc9d50ef2 0x3da4007855b8436 0x136c348481b852e 0x206a416cdb70a26) (w 0x2ada40dc21b138a 0x3032578c2fd072a 0x156c53a4b7f8f86 0x4444a88ef7001e)))) (q (q (q (w 0x1adc14b8f69014e 0x165c4ea893f0456 0x25b45bf83d9016a 0x25fc4bd86d30b22) (w 0x8c33a867300a6 0x30340de87c28223 0x1e0c6008bb694eb 0x14dc47f8c75197a)) (q (w 0x8ac35b80691036 0xc3c2cb89d5127e 0x29d45bf888d1192 0x25fc369864f0222) (w 0x26042c8896d12f6 0x446011867500a6 0xad43a482d31041 0x171412d87d5109e))) (q (q (w 0x22745818d09197a 0x44474a897d150a 0x25ec369859112da 0x19d40e9864f12fe) (w 0x14c011867308be 0x1c5463b89b48047 0x8c4c240538dae 0xd54727895a8047)) (q (w 0x14c43a385171d5e 0x86c12082cb00ba 0x81c1c48591133e 0x243c50188f68223) (w 0x44410d881b9292 0x1e6c2c88693133e 0x1e8c37785df0eaa 0xb140fc8dea8223))))) (q (q (q (q (w 0xed47718d2f0cee 0x1c8c76586930222 0x177c3d1879b1de2 0x39da088c0230dde) (w 0x1c4007482185c6 0x2dfe0d283d294eb 0x4843498d8d0595 0x2f4617186ef1042)) (q (w 0x300648a8a0311f9 0x19bc0888bd10045 0x30d62ba847697a3 0x208261cc09f001d) (w 0x8c5e8867703e6 0x1e7460641118222 0x44601181111043 0x24445e8ca0311f1))) (q (q (w 0x17d43cd4c7792b6 0x1e41a44d53877a 0x28846c682c50596 0x1acc59680f71e6e) (w 0x20847884a218d62 0x288601181111442 0x3b926b6c1f31659 0x35b45104d8d80f2)) (q (w 0xed47104a218222 0xe243b889669adb 0xff41fc8a7b05de 0x20866b68821023e) (w 0xcb44fc811d058d 0x1ac4510882112cf 0x1a6c395872f165a 0x2a92088c0230222)))) (q (q (q (w 0x1bbc3ab86930482 0xfe2410c0230222 0x10d40ba8503158e 0x20843d28d530536) (w 0x16344d78e170056 0x44401186ef0cee 0x12647744821814e 0x68c60386910596)) (q (w 0x39da510c0310dde 0x8c5108a7b805e 0x35b60158e169443 0x31b408888211442) (w 0x14347a841118222 0x19dc17186ef0f46 0x20860118a870046 0x2794510c4b31c41))) (q (q (w 0x8c37787230d22 0x31b4788802298db 0x37ae7cf89829b6f 0x208641089d51b6d) (w 0x1bbc1da8a210d21 0x140c7ba4a218046 0x1bbc3d28d53086a 0x393e3048f6a9b6f)) (q (w 0x393c4a48c0512b5 0x13ac694805b010e 0xa5400785b30bbe 0x89407a879b1e7e) (w 0x3e6c3aa86931bea 0x39dc72886ef1aa6 0x28845af8db70f4a 0x44401186771042))))))) (q (q (q (q (q (q (w 0x20865b8800e81eb 0x8c5438c6d1e51 0x281c6ef879a9443 0x281e37787a50bbe) (w 0x1e6c6fc872318a9 0xb453d4c558dde 0x31542f9850e94f7 0x1cf453d8a0718ab)) (q (w 0x19bc51087a5053a 0x3d601186ef01ea 0x102503cf9f1e1d 0x2b1c3cd4c6d8526) (w 0x31542818f731aa6 0x16342cc8e1703ca 0x1e9453d86ef1aa6 0x3d651080f50046))) (q (q (w 0x79645e89bd11e5 0x260c0f288bf0ee5 0x3d4357869b0222 0xf1457f800e8223) (w 0x2764734858a83cb 0x44459680f719ca 0x27fa088c02301ea 0x354c3cd83bb0236)) (q (w 0x47c6ef83f8917b 0x27fe19c83fa917f 0x8c45e85f3117d 0x1cac3978b2d0222) (w 0x3d601186ef01ea 0x2392088c15b1a31 0x33d43d7472f8eae 0xc241b48c030e92)))) (q (q (q (w 0xf343cd47af854a 0xf3601e803f0df6 0x25ec49f8ca512a1 0x22fe3aa8022917b) (w 0x225a510c79d1e61 0x25dc477895b0222 0x44444648979242 0x245c4b6895111ca)) (q (w 0xccc53dc05d0223 0x373c1658f9105de 0x385c45f8a210346 0x22fe33b80230f46) (w 0x16f43b8823d1f8d 0x343420e8a2d0b82 0x3c644a888bd0eea 0x260c49f891712da))) (q (q (w 0x25f43aa897b125a 0x3d474a864f117e 0x22fe011879d0f46 0x288632082d50e91) (w 0x239421e851714b6 0x25ec496893f12a2 0x239415188749807 0x25ec45689511192)) (q (w 0x1d5c5ca8e950eaa 0x19bc01180f50c9e 0x29ec1634875917e 0x26bc1a48b790eaa) (w 0x1d5c39580a70f46 0x1a8c1c7472b8cde 0x311c6c88d0d172b 0x6d428b87750ee2))))) (q (q (q (q (w 0x3f2447283131ce2 0x24fc48b896d12a2 0x25f44bd88ad1306 0x19bc43a872b0eaa) (w 0x193c3ab88bf08be 0x1e8c07a8e950e22 0x24b2395c0230f3a 0x1aec5434875917a)) (q (w 0x1d5c60148bf93aa 0x1d5407a8e950c9e 0x3d44be4c558046 0x20ac23889b499eb) (w 0x1dc411e86a31396 0x239417e8d0d0eea 0x2aa437086df0eae 0x260c48b896d12a2))) (q (q (w 0x19dc0e9897b125a 0x3252238c0230c9e 0xabc16f8d19812a 0x1e6c5de8389055a) (w 0x2a7c32086c90a8e 0x23941898e71036a 0x25ec456891712a2 0x193c238866f0eae)) (q (w 0x1d5407a8e950e22 0x33d4011872b0b2e 0x34a64f1872e88e3 0x2b9462586df0c82) (w 0x24b44a88aa9087a 0x3646011864f12f6 0x346615682af1a31 0x19042a38bbd0a9a)))) (q (q (q (w 0x3f4c0da8e711b6f 0x23944bd88ad12a2 0x16cc6c8866f0eae 0x3a543278cf508e2) (w 0x1634011875501ea 0x2e5262acc5508e3 0x1dd43b88d0d047a 0x3f244c18e710dbe)) (q (w 0x25ec456891712da 0x3a543888757149e 0x193c011872b01ea 0x33d462a866f08be) (w 0x1a8c21f8dfe972b 0x6d43b8822b0c82 0x300c33788ad133e 0x23944c18cfb1a1a))) (q (q (w 0x25ec49f891712a2 0x293c5ca875719ea 0x193c395875508e2 0x11c607a8e950046) (w 0x1e6c477838903cd 0x312c4f141e78eae 0x1704572472b95ca 0x148429189e31372)) (q (w 0x1cbc5cac2ab0e92 0x2aa421e86df0c82 0x6d415588709897 0x22b439788718602) (w 0x193c625892d0cde 0x16cc39588e49897 0x1b7c320879b0eae 0x1e94554843d0d92)))))) (q (q (q (q (q (w 0x1e6c3648fc88e57 0x6d46db4c558eae 0x16cc3978e710602 0x24b433788ad18aa) (w 0x312c47f83b50e56 0x25443d2864f12da 0x33d44bd858d0e57 0x11c43aa80f51d2a)) (q (w 0xed462a472f8046 0x300c155866f11fe 0x2ef42ef875711ca 0x25444be85170e56) (w 0x1d54397897b127e 0x3d474a84710f4a 0x1c8a07ac0230c9e 0x3d44c04471965a))) (q (q (w 0x1c8e3578a8681eb 0x11c202ac49700a9 0x162a395c4971d1a 0x47c5b4472f8966) (w 0xfd41978af90b16 0x4e40204a8787f2 0x20861e3882096d3 0x300e37e83bb0f35)) (q (w 0x125c01187030d21 0x312c26088689897 0x3d40118703092e 0x1f12625c0f51e2a) (w 0x7b46c54c559bbe 0x1040f582751a4e 0x385c14b8f750486 0x2aa0f5c5950a26)))) (q (q (q (w 0x126422e81eb1402 0x2d4a055ce17105e 0x1a4c0078d2f154e 0x280414b803b1ed2) (w 0x2ac70b882f0932 0xfca055c7550f16 0x315405541eb852e 0x19d43398c4b0f8a)) (q (w 0x16344c1802301ea 0xb12055c0f51e16 0x2ac4c141ed83e2 0x312e2488e788157) (w 0x312c2d881f316a5 0x3aec7bf88ea83e7 0x7ce0f9867498ab 0xb1a055c0f50156))) (q (q (w 0x2ac4c14cf5865a 0x3d478580230f16 0x51c06e40ab9306 0x1e9c7934d8b827a) (w 0x175a055c0230156 0xaac6fb45d79a3e 0x2ae05589829b23 0x21a26dbc43f13c5)) (q (w 0x3c2c3818df5892e 0x377c7934df78b2a 0x3d46fb80ab0f36 0x7b41fa4df78046) (w 0x19d47938b53065a 0x3d46fb87970156 0x7cc78541ed8046 0xb2a0f9c0f503da))))) (q (q (q (q (w 0x2a04543805d03e2 0x2abc4a8893f1192 0x7cc3cb8f2711fe 0x19d4011875503da) (w 0x7b64c180ab01ea 0x7b4785858f1be9 0x354c56341f381ea 0x2ac3cd81f31e4e)) (q (w 0x1c0c78541f38046 0x2b1e1398aca950f 0x5a44cf829707f1 0x2b1c78587050082) (w 0x19d40f98a871e4e 0x8c07a80ab03da 0x125c41740ab9306 0x325462e854a83db))) (q (q (w 0x7ce31386290f96 0x23d447c8a2f1205 0x1c2a543c901120a 0x36fa563c03d0076) (w 0x3e42565c4e509c2 0x1d5c0114b538346 0x3d6c0f6804098bb 0x1c40fc8c349b7f)) (q (w 0x210400782cb058a 0x36fc01e85131aaa 0x1de40d180a7180e 0x303401189d50b36) (w 0x30d60e08ec083f3 0x378a0fcc75503f1 0x20240c9835504ee 0x23241528a6506d2)))) (q (q (q (w 0xf0c4ea86b7122e 0x7e40558c5d11fe 0x2ac2cb80f50ce6 0xc2448b41f98046) (w 0x1e8460643099192 0x2ac01181f91aab 0x7e43c5802283f3 0x7e6055859d1756)) (q (w 0xaac16589e111b9 0x31346314bab8e8e 0x2ac2c881f8989b 0x162a0fcc0f50cea) (w 0xf400584930202 0x124e2208aaa8203 0x2aaa5d7cbaf01d9 0x4944a08939192a))) (q (q (w 0xd5c296804b0416 0x25f45d88c5506aa 0x4961f08e95057e 0x14b64618cfb1189) (w 0x23aa092c3690249 0x2024092827b049e 0x3a544d3852d122e 0x2adc46e41259e32)) (q (w 0x492127c9411272 0x93a092cac90786 0x3a0c4a089390926 0x2eac1e187490806) (w 0x3a5447f897d18aa 0x23dc7578530849f 0x14b6741893e8927 0x93e12782ef0589)))))))) (q (q (q (q (q (q (q (w 0x20264a986cb12ad 0x1d224d3cf4919f5 0x14b45d84bab9e92 0x49609288fe8a5b) (w 0x3c6409281a3049d 0x193c2cb89d50eaa 0x7e433a80ab0046 0x2322092cc5d01ea)) (q (w 0x6f474a88ff0a5a 0x8c09287550b2e 0x3d433a81f90156 0x23ac41288b28157) (w 0x1272092c989123a 0x2ac4c041bd89c2 0x7e631387ce8157 0x354a127c2f311a1))) (q (q (w 0x1b24516449d958e 0x234612283f88a5b 0x2612563cf4911fd 0xaac47f4c5d9d42) (w 0x378e74288f69b7f 0x22f26fbc74f0155 0x19ac4968df71d26 0x28e445348bd8156)) (q (w 0x2b0c0a383f69bef 0x37e60b8857101ba 0x188c56181470e69 0xcf40b8857101ba) (w 0x1ed4335866d0042 0x1cd441289168e6b 0x1d444728a71111a 0x24b421e866d115a)))) (q (q (q (w 0x24fc4a885170cd6 0x2ac45e874f11fe 0x1da603e8768917b 0x239444683a11f49) (w 0x254408587510ed2 0x1d2c33688ff115a 0x2ac45e874f0b1a 0xcdc2b5813a917b)) (q (w 0x22f44c2413b80fa 0x22f64bd80ab0e96 0x1d446ffce9303ad 0x25b46cf89509c9f) (w 0x182a728c97f12fa 0x1d445a24e67824e 0x25fc05589850da6 0x2ae055874b117a))) (q (q (w 0x261245ec74f1dcd 0x13043634e698da6 0x3c0ce8f709cef 0x3a0e01e8f669cf3) (w 0x268a734ce6912fd 0x742742c99b0da6 0x3bec4cb4e8d84de 0x26147348b44932f)) (q (w 0x2ae055897a968b 0x28ca527c7a9149d 0x28ce48b89851d26 0x34aa760c2490589) (w 0x3b1652787ad0662 0x2232771c74f1465 0x23244c2896d16ae 0x28725abc91711fe))))) (q (q (q (q (w 0x3bde1fe83cb027a 0x3bee4ea82490ef5 0x6f600581bd0b15 0x22b2787ca8112a1) (w 0x484163465b8cb6 0x3c5e78e89829e23 0x27863a389e1058d 0x3c7602b81190105)) (q (w 0x23fc727ce4f1309 0x326279bc74b0e9e 0x2394446892d0a2e 0x181c49f897b0aba) (w 0x1ed43b685710ada 0x15763a88f370156 0x9bc39f861f07f5 0x8140c581d104e2))) (q (q (w 0x2c5a138c29d0406 0x62c0d483fd0492 0x187e14e8203040a 0x1d0439f86b30e1d) (w 0xf401d8d83162f 0x188c08f899f02e6 0x3cf26c1c7b50a1a 0x325c207c47d081e)) (q (w 0x1ed42868a4301a2 0x25444ee888c9e6f 0x209445649dd85de 0xe2c15589dd067e) (w 0x25ec2ae891711ca 0xc8479749dd91fe 0x27763a7855d13ba 0x2324446837510e5)))) (q (q (q (w 0xcc419e8ac911fe 0xbbc49f89dd064e 0x13ac23a43278aba 0xbec53b455d8866) (w 0x103c23f48738556 0x15c45e0440f8c36 0x1d2c5a2461b8f72 0xc9e193897b0ea2)) (q (w 0x15b43b68f371b05 0xc9c4c149dd8f6a 0x34e46978696864f 0x2f0619f876c94ef) (w 0x360e2b883370ed9 0x29e25e0c5711781 0x293c1934a798a46 0x1d0459f850e9e6f))) (q (q (w 0x1ea63d4877a9e7b 0x7f25abc74b16ad 0x92419d81f71dee 0x3bde4ea8b5d048e) (w 0xc9c0558b570176 0x3b8a05dc74b1e6e 0xc9c3a580bb1d8a 0x2ba657488fe8177)) (q (w 0x265a5abc98506ba 0x265e5ab874f1dee 0xcdc77d80cf0ed9 0x1d2c05580bb132e) (w 0x16443a883271e6e 0x1d2c5ab40bb864e 0xc9c05d87ad1e6e 0x3e3447340bb8ea2)))))) (q (q (q (q (q (w 0x224c74b8bba819f 0x1d224cbcebb12ae 0x1dac7664b579d2a 0x1b4c2df8dfc9777) (w 0x23f447c88f311ae 0x25fc3a88bbb1202 0x36a43a58df31e6e 0x16443a783270176)) (q (w 0x6ec75e40bb864e 0x18d467d43278dc2 0x1b544da46358f02 0x1b5c0db863e91e7) (w 0x2eee0a9860a836f 0x31d420f4df38b82 0x36be19c8dae98eb 0x1f744da81b70f8d))) (q (q (w 0x14f42144ebd9396 0x12962528cce8853 0x300a667c03f1b79 0xd2c3b54c038f4a) (w 0x36f62868dc88ed7 0x602361c4c10d85 0xac5c44181852e 0x37263128e709713)) (q (w 0x1caa738c3b11fb9 0x18546ea472b8be6 0x6de31481b68c2b 0x274a6eac1b51c1d) (w 0xec47ed49d38d1a 0x1cd639a861a9c1f 0x41a207c619081d 0x15a469946199c52)))) (q (q (q (w 0x377607f8ddc9a67 0x21c2714c77d1fad 0x1eec30f48718cb2 0x3b1628c85828c3f) (w 0x2d7276ec6551db9 0x19840ed4b5d9c82 0x1866004861883b7 0x34ca720c77d1d99)) (q (w 0x195c55c4d338036 0x327e3148c9e9573 0x7ca3efc6e50fbd 0x1ac29841f38e86) (w 0x3b36336873880d7 0x337225dc4bb0a25 0x1ce22b9c33d0ae6 0x3b3256ac73f15aa))) (q (q (w 0x187c68a4ecd8526 0x746ab461f8676 0x1db43a883409dc7 0xcec338876c8683) (w 0x3cde4f087489def 0x23927a8c9e31139 0x28ca7b3c88d152a 0x393a519c7510e96)) (q (w 0x25b2727c8ff0e96 0x3dc647289851472 0x742727ce4f1301 0x98e102820104c6) (w 0x3dce04987c7191d 0x263a7bac5711585 0x2547bb4f799ef2 0x75e0eb89849eef))))) (q (q (q (q (w 0x2ec3a885df0b66 0x1e141c48afe8177 0x293e5278f309f1b 0x8840f284990d31) (w 0x126409f41e58e0a 0xec2fa88211f4b 0x3f4e07e8fb71f83 0x7960f280ff19c9)) (q (w 0x33964f28fd30082 0x1047e9c3c71fa5 0x55e0ab860a9faf 0x3a4c7348dfd1745) (w 0x1d2c4c2897b122e 0x3dc1b34a4f949e 0x3a7e21f8e9e9bfb 0xa2a677c65319dd))) (q (q (w 0x27527edc03101ee 0x3c045954fdd8346 0x3f747efc1a50492 0x3f743b282c49fbb) (w 0x3a446da4fdd981a 0x39dc24c8cb51a72 0x12447ae82c6996b 0x180a6dac0ff0b16)) (q (w 0x39dc6da8cf9166a 0xcd40d18cb5001e 0x393c7ef87611c9e 0x312c0184cf98ec2) (w 0xf4007870d00ea 0x86c11083d5196a 0xcdc78e836506c2 0x3f7467c82c50596)))) (q (q (q (w 0x1d847278a4f0ea2 0x3e8478084fa996b 0x3a741b280f70d6a 0x33e6111800906be) (w 0x67c0d08e7709f5 0x393c5278cb519f2 0x17454044fb8ec2 0x33e649f83350592)) (q (w 0x1d440e7826f06bd 0x88c27d819119f2 0x1d847278a4f196a 0xb471041cf8e96) (w 0x11c602083d508e2 0x11c401e8b35027d 0x12640e787611c9e 0x1bcc1108e7488e3))) (q (q (w 0x293e51a88dc89f7 0x13ec3a88471001d 0x11c63b08e4f039e 0x32d6038809b00b5) (w 0x33e607f83d506c1 0x24f44878a4f1295 0xf46ee805d1502 0x13ec3a8847119f2)) (q (w 0x11c63b08e4f039e 0x1bc402080fd06c9 0x293e11184fb1cea 0x73c527874b08e1) (w 0x73e7a287611c9e 0x25b44c28c5d1505 0x33e6650888c88e3 0x73e4a8874b039d))))))) (q (q (q (q (q (q (w 0x26144bd8f6d12fd 0x2a0a6dac74b12da 0x21d273ac9851cd2 0x16fc650888d0ae6) (w 0x24fc4b688e5130a 0x1d2c0e78db50ea2 0x36d65ac8d00839f 0x2542748cd0106bd)) (q (w 0x12fc21841cf839e 0x73e3a781ce9d3b 0x226a537c2f114dd 0x162a178c2f105f2) (w 0x29bc461489b9b8a 0x4944824a6f921e 0x11ec25b8512824b 0x211c20f4dc588fa))) (q (q (w 0x3ee43c24f458052 0x99c14f4f339e66 0xd927aec7410e6e 0x2094455426b84d6) (w 0x209647e891511c6 0x80a795cf2b1319 0xbd45504f6d838e 0xec01e8fa485eb)) (q (w 0x2dc47db800e9f4b 0xd927dbcfa501fa 0x260c7858fdd8436 0x73c2c880fd133e) (w 0x2104565845a9fbf 0x12642c7843110d2 0x274c4344431801e 0x339c1ea8f011fba)))) (q (q (q (w 0x3c2c2c7899f1c42 0x16447ef87511306 0xa8c6cd4869839e 0x156c57f843093a7) (w 0x1b247704431933e 0xec402083891bea 0x16442c784310766 0x237a218c869039e)) (q (w 0x10c478a48699c3a 0x3032218c1cf0b22 0xcf46fc47ab8f56 0x5c47ba4acb8f72) (w 0x2ec47f4d9b867a 0x10c60e784310177 0x25744788ca11131 0x99439f4df59296))) (q (q (w 0x3f47ee899e9bf3 0x90c1b24e1d839e 0x267c14c87391dc3 0x1c3c07e866d0f6a) (w 0x10c40e7803d1c3a 0xa647218b3e9c3b 0x38741ea8041133e 0x10c43da866d0ea2)) (q (w 0x9b41af4e1d839e 0x3dc7e6803084db 0x19b41368b1506c2 0x38740e787b50526) (w 0x9244cf4f758862 0x339c0a08ecd03fe 0x2f0400f87511eea 0xec0e787b50cda))))) (q (q (q (q (w 0x5062188e1d0526 0x38ea0d4c2490351 0x1c3a149ce570a0a 0x267a70ec03d1f6e) (w 0x38740208b3f1c86 0x3f3c14f42938526 0x2a22149c2931d9b 0x164c4cf80850ab6)) (q (w 0x59c0a380d70b1e 0x1d4414983d5007a 0x10c40e787b50ae2 0xd92042c1410042) (w 0x185c72b870f0d1e 0xf5401e80fd0b16 0x2141a087510526 0x50421881cf0f6a))) (q (q (w 0x59e1248fa0810b 0x1ce471086c51936 0x20c5834293962a 0x2cfc3788c9b133e) (w 0x3b341498e1d0082 0x360c0a084c916e2 0x73c21887b5010a 0x3764121899e8107)) (q (w 0x156c4cf408586ca 0x1c3c7d28a4f001e 0xf5401e80fd010a 0x73c3da87510106) (w 0x11ba041c1410862 0x12d4006804108b2 0x21664d835f164e 0x73c3da873d1de2)))) (q (q (q (w 0x33dc76681cf1dde 0x73c21884c90282 0x1043788fb48283 0x50470e8751130a) (w 0x5060e7843110ba 0x1ed439e8ef11f69 0x3ed2149c985039e 0x2614396899f1d4e)) (q (w 0x73c42e80830ea2 0x8fc1b243418862 0x3f41a08293133e 0x73c218875107aa) (w 0x1d9c31142938282 0x1c943a883d5027a 0x20c3da81410526 0x20e0e7843110ba))) (q (q (w 0x8843498dfd1659 0xa4e32d897a8283 0x20c3a884fb1f79 0x9c468a40838862) (w 0x7a138c7b50676 0x1ed4336861f1782 0x11be14d899e8683 0x388225ac5050e7e)) (q (w 0x17846cd44fb8b1e 0x3c844cf46178e6a 0x104042861f8a0a 0x21745b880af15ee) (w 0x843a884fb0c2e 0x73c26480830682 0x3e1445640858862 0x2544496897b11ca)))))) (q (q (q (q (q (w 0x1a14103835e8c2f 0x11bc59f869b12fa 0x1043788e950d92 0x20c3da885d1c3a) (w 0x11be21881cf010a 0x3a544a88a2d12f5 0x11bc327865b925a 0x217470e80410de2)) (q (w 0x10c40e780850d92 0x1cfc30e8c7c810b 0x9d2237c2950f6a 0x504773461d840e) (w 0x2140e7846f0c9e 0x24b20a0c4310106 0x1bcc32d82938526 0x2141a081410d92))) (q (q (w 0x21621881cf0106 0x187a0a0c2931dcd 0x1040a086f11de2 0x2141d983b10682) (w 0x2160418431039e 0xd841fb81711e39 0x2b2c33680208283 0x19b413843418c36)) (q (w 0x7c78e83651a02 0xb1c0a083af0682 0x20c0428b5b0662 0x2ec0e784310f6a) (w 0x13ec0e74083839e 0x111c1e48f34810b 0x3ec43c141418a02 0xd06472835d04e3)))) (q (q (q (w 0x3b3c1a087711345 0x73c2c88751010a 0x355c3108ac28683 0x19c400d8bc1067e) (w 0x2cec46443c98ada 0x2394218c88d1f62 0x39644c2446f92a2 0xf5401f83c889f7)) (q (w 0x15b400d833f1b16 0x235459d8898867f 0x3a021e4c95d11e2 0x23bc46988b705e2) (w 0xf22178c98d1242 0x1d441a0838908de 0x86c35f87708793 0xf5401e870d133e))) (q (q (w 0x187e34d8eca88df 0x1e0c61e89bd1829 0xbc44c2846f0c3e 0xf2419f83890f56) (w 0x73c04183410ea2 0xbc61a0838909f6 0xb1a19fcf01133d 0x156c0b343c99e3a)) (q (w 0xcfc2c786c70056 0xd047de81cf0f56 0x27720b3c2f10ea2 0x20c0b3866b1fd2) (w 0x37e41ea42f1839e 0xbc44ee85e119ce 0x19ac3da87510a1a 0x59e0e7808302ce))))) (q (q (q (q (w 0xa3400781410081 0x3dc58580311612 0x163c1b0835f01fa 0x21435e870716e2) (w 0x59c0e7808316ba 0x3bdc30d8ee2810b 0x3b3a0a0c7b90ada 0x267c783869b1e02)) (q (w 0x2160e78591010a 0x34040b88f1d06c9 0x39c472583fd058e 0x3bdc0428b5b0662) (w 0x59c3dc80830ada 0x20c0b38dcb039e 0x20e0e780bb039e 0x137423a40858e9e))) (q (q (w 0x1ed43368bc08177 0x2163a5808482cf 0xa364be8fe11309 0x2612178cc3112f1) (w 0x3eec464433f9ca2 0x24cc6cf89308683 0x26ea237c9271256 0x2bc4ef445588aa)) (q (w 0x187e3a680848ab7 0xd92310c72f1511 0x3fc310465b842e 0x86c35986928c43) (w 0x239459d888c8d0b 0x144a35ec8c912a2 0x46c08046bf8972 0x2a5444041018b16)))) (q (q (q (w 0x1c1e47c8eaf11ae 0x29c2392c4991b81 0x1cb67c2843d0e86 0x239447f887312a1) (w 0x1cc29f472f911a 0x1eae01e8fc08ecf 0x10442ec70300a9 0x1eae3d581e511ab)) (q (w 0x156a4d1cc2d1b89 0x16a2adc3c701fa 0x208405889bb8a76 0x245a410c00b01fe) (w 0x9041b2472f8e5e 0xdec7b749dd8596 0x59455f49df9306 0x2a261e28fe8949f))) (q (q (w 0x24d222ac4550081 0x1dc44cd8977153a 0x239255fc5971d9e 0x2bde4568acb8602) (w 0xa5c1f981e30495 0x2d7632e892c83c7 0x2afa5e0c0fb1135 0x1cea55fc5df0b66)) (q (w 0x305614c82050492 0x17d46368e950c2d 0x1e5456a87570bde 0x1d4c3a580f50f1a) (w 0x185e55f85f30bbe 0x24b23cac6df0f5d 0x1dc46d547af8cae 0x165c3a98abf9d9e))))))))) (q (q (q (q (q (q (q (q (w 0x26543d78aa89863 0x30f64c6895b126a 0x85c00f8d591549 0x1f41098241047e) (w 0x1d5c7988b0706be 0x31b63a9874b01ea 0x37cc55484c31f8d 0x24b44b680410d46)) (q (w 0x1dd43b8837f12a2 0x25ec3d7897d122e 0xf141e3822b1306 0x385c3a98c3118da) (w 0x8fc6ad4c318b2e 0x6f42c584d50e76 0x1d020dec0ff0c42 0x1e6c37d850f1c86))) (q (q (w 0xed407a87a50536 0x31b42cb8abe98db 0x185c70b85951862 0x3b4a618c74b0ea6) (w 0x1d4c6188a870f1e 0x1b843ca478f8b2e 0x195c21e8aa90c82 0x248446989090c4a)) (q (w 0x25dc4ad8935132a 0x19023cacf9f131a 0x1d24261852103ce 0x195c312852d15aa) (w 0x24d44ca88d3087a 0x79e3d2898d12b6 0x2b240f38a011e79 0x1e543d2829b0eae)))) (q (q (q (w 0x2ac2ca8e170f1e 0x165c61887530c2e 0x2e543ab88ee83cf 0x25dc51686410dbe) (w 0x195c4ad843d1212 0x13ac549452d8c4a 0x24d429689948dbf 0x1d4c2cb8c31131a)) (q (w 0xa640d182048a5b 0x30c4793852c8f1f 0x354c26a8dc08a5b 0x1e563d2873f15aa) (w 0x1e5436487711879 0x3cf434d8249154e 0x385c55f87a50536 0x30c43a986170156))) (q (q (w 0x79c2ca852d0b2e 0x1d2c4c041e78eaa 0x38ea0f3c1e70a5b 0xed430bc79b0df6) (w 0x234e3d28c030f2b 0x24ca1cac3951371 0x79a543c6510cae 0x1c1443241e78b1a)) (q (w 0x2a4e0f3886593b2 0x1a54554c23f0e75 0x2e563d08bb2957f 0x3d6c34d85971e0d) (w 0x102618c1e71c2e 0x2a4c3cd83c700aa 0x1c0c7eb405583ce 0x1d2c3e281e700aa))))) (q (q (q (q (w 0x1eaa02ac5971862 0x79c02a83b515fe 0x116428a8b3c80ab 0x1d4c24b81010b2a) (w 0x260a22cca9303ce 0x6ec32147ab8b2e 0x16f447287e90dae 0x323c4a8843d153a)) (q (w 0x1f164bf88ff12da 0x2441818ac104a9 0x11843e2892c84ab 0x1eac02087570246) (w 0x269402a8c3108b2 0x1563aa87530e96 0x79422cc85d1fad 0x1047ad81e68f57))) (q (q (w 0x79c2cc8e17165a 0x79c02a872b00aa 0x143c55486928e57 0x166470b8595165a) (w 0x1d2c07a872b007a 0x79c02a86ef0ea6 0x79e03b8efe80ab 0x125c080800f0d2a)) (q (w 0x152080cc07007e 0x1c143cd40558b1a 0x19d45f2472b8776 0x2a4e3a98e948f8b) (w 0x25da554c44b0829 0x12a43044b3d8c12 0x30c654b892097cb 0x208261ec3c719ed)))) (q (q (q (w 0x1542ab85690012 0x31b61e28fcc9043 0x226a5aac33916a9 0x3ce226ec4dd0826) (w 0x954647486590ca 0x23fc44688e512a2 0x117212ac97f12da 0x11d403987250eaa)) (q (w 0x2ac02a85690a7e 0xeec1a281fc80e7 0x91c3e28fc50382 0x155c10f845d0492) (w 0x1d2c3928081001e 0x2ac10a870500aa 0xfc01d81e500e6 0x26ec23a489b9e72))) (q (q (w 0x20bc058845d0b12 0x1cc44d800b0eaa 0x1c1428980ab0eae 0x15401f803b03ca) (w 0x3ce43a985951c2e 0x226e22c8f3880e7 0x26ee01e84971b81 0x3ce4432807308b1)) (q (w 0x1cc2cb8f6280e7 0x1d9e2b4876680e7 0x226e79c81e51135 0x1c9422e8e790f89) (w 0x299c23a47258076 0x3d2c007845d0342 0x1d1412a4a679c2e 0x9564c1897b0c7a)))))) (q (q (q (q (q (w 0x86416481e90321 0x11e43e2800f0346 0x9544c041919082 0x7a64d284330eae) (w 0x7a423a853b0321 0x1040918a670d92 0x2ac4dd85130e4a 0x165470b874b1136)) (q (w 0x3ce443287530b2e 0x1d5402a8073135e 0x79442e8ddc8323 0x9560d18aa683d3) (w 0xb26289845d0f89 0x95416487030201 0x14fc2ab81e91c26 0x26bc0c8800b00ee))) (q (q (w 0x385c2ca875300e6 0x3ce402a874b10ca 0x2b2416e88e480e7 0x7a67ad8e168323) (w 0x3d8a164c09b1b4d 0x11762cb8f390f56 0xb2a289c249154d 0x87c36382490a7a)) (q (w 0x217401d8705001e 0x15421184270b2e 0x235479c421f9e72 0x1c16039845d043e) (w 0x68475f8f9d1e51 0x3f4c0078e170432 0x21742cb821f0e0a 0x1d4c22e84231e72)))) (q (q (q (w 0x1b1a10fc05500e6 0x165c0f485138a26 0x109c22e821f1e72 0x385a0f4c05500e6) (w 0x40602087030202 0x2a44d182550039 0x385c65a805b0a72 0x7a4080803d01f6)) (q (w 0x165c3d580ab0a26 0x21943a9821f00ee 0x154039842708ba 0x277a039c58d1e72) (w 0xd0c06c40a98682 0x165c79840fb9a66 0x34c065853e8203 0xeec1fa83f9160a))) (q (q (w 0x385c14781010f4a 0x34e4ec80730b32 0x7f2080c3c51fcd 0xa3c33781c1033a) (w 0x3d46a58738833b 0x40479487530f4a 0x3c70b8587051e 0x1d2c03985970dfa)) (q (w 0x276402a80d30846 0x3c9c618897681a7 0x3c9c59e41019eaa 0x1e941dd83f883d3) (w 0x385c1478a890202 0x5d42d980730b2e 0x35b42fa8055135e 0x17d42f9804101a6))))) (q (q (q (q (w 0x385c0d082ca843f 0x108c069800f0a7a 0x402069c055043e 0x16cc2cb80550ece) (w 0x17d406980411512 0x1d9c58241018be6 0x4043d283bb07f2 0x1542cc8e17051e)) (q (w 0x17cc2fa80d30082 0x3e7c59e410180e6 0x95633180f4843f 0x1e3439f84eb043d) (w 0x1bf42d9874b04aa 0x2a2470b828f00aa 0x165c2f985f50082 0x31c582421f80e6))) (q (q (w 0xeec1fc83f500b6 0x14f4147821f0f4a 0x1042cc8e170b0e 0x1cc2f985f501a6) (w 0x13ac0f4405b8202 0x2a241478e130e76 0x1bf42d982551c2e 0x1542f985f50082)) (q (w 0x1dc3a580730b2e 0x1ce2063c0d300b6 0x31c1478e130f4a 0x1bf402d80771c2e) (w 0x17cc2fa80d30082 0x1d2c02a807304aa 0x2a6054898080b7 0x2292063cc6d1c2d)))) (q (q (q (w 0x165c6f540d38ad2 0x16c0638c030203 0x15a407d40c780e6 0x140c05d40fb82ee) (w 0x17405980d88177 0x6c05487550686 0x5dc020850308fe 0x1d5c2cc85970ad2)) (q (w 0x1543a58255018e 0x2ec2c540a980e6 0x2a205dc62101fe 0x9542b480bb187a) (w 0x16c3a5805500e6 0x90c6f684e88153 0xa6460a873b08da 0xe240ca40ff8a06))) (q (q (w 0x6566f0837b06be 0x113c223800f042e 0x2020f4c01d08f2 0x10428181e901fe) (w 0x2061a28e1704aa 0x1cc02a88210175 0x165c61e80808177 0x1d5c05d80a9018e)) (q (w 0x154039825500b6 0x156c02040818e96 0x1d5405d80810df6 0x95405485990eae) (w 0x16c3a5805500e6 0x1e943ca4081818e 0x31c02d80730102 0x2a62cb8deb0103))))))) (q (q (q (q (q (q (w 0x10205dc5971e51 0x291c02040ff9782 0x1546a98e170536 0xfe20f4c0730f4a) (w 0x3dac34d87411a1e 0x95410fc9830ee2 0x385c14d8041077a 0x2a43d281e90df6)) (q (w 0x9542cb80c70102 0x2063a5805500e6 0x1640598ee10379 0x2a63ab80730eaa) (w 0x3c0ce82110329 0x30540ca40c7868a 0x3c274821708d6 0x1d4c06380410a06))) (q (q (w 0x165c5b883610b12 0x385c211807304aa 0x1d2c1a28055187a 0xe2435e40c78eae) (w 0x2a407d8755018e 0x166470b853d187a 0x1cc02d82550eae 0x15404084270e96)) (q (w 0x1bf437d813e8153 0x16c03980a91492 0x1ca054c1010102 0xa6c36240c791a6) (w 0x2b142818a470e6e 0x87a07dc7a51492 0xa6c52380411b26 0x300c3d280c71c2e)))) (q (q (q (w 0x9542cb80810152 0x16c3a5805500e6 0x1a6c3b888968103 0x373c14c82ef0e76) (w 0x17429d847f003a 0x384c122873a8153 0x10428180a90596 0x1d5402086fb18da)) (q (w 0x165c3ab8c3d18da 0x385c3a5807304aa 0x3ca402a8081135e 0x2d8c05d40a98b2e) (w 0x15405484230a7a 0xfe2054c0811c2e 0xed461e80bb9a4e 0x22ac43888fc8203))) (q (q (w 0x1c9c308896f11c6 0x11e427589811c4e 0x162c00e8a9309ba 0xfd40a78139065a) (w 0x1b2437a83bd07f2 0x291c08081e90082 0x26bc3aa8e170536 0x2043a5805504aa)) (q (w 0x2a43d287571806 0xfe2040c05b00e6 0x291c07f8b691e0a 0x3ec2c58e170536) (w 0x2042118427018e 0x16c0548c030f4a 0x165c02a874b04aa 0x32c1fa405b80e6))))) (q (q (q (q (w 0x2cb47c4408187f2 0x31e14d87388153 0x16c2ca85990151 0x125c55f40a980e6) (w 0x166459680410a06 0x95405486ef1c2e 0x16c3a5805500e6 0xd140fe8a068197)) (q (w 0x744697823f0592 0x3c43a987570d26 0x165c3d580cb001e 0x1d2c02a82550b2a) (w 0x2cb46038f4b0152 0x1cc02d86ef0b32 0x2a422c40cb9c2e 0x79c34940f180b6))) (q (q (w 0x2a406580f1001e 0x16645968c071e96 0x385c039805b0dde 0x2a43d280c68153) (w 0x9542cc8e17165a 0x16c37780550e96 0x253a02ac58d00e6 0x250202dc93d1502)) (q (w 0x24e44a289251952 0x27542c389e680e7 0x24bc32e89888153 0x30dc4a840c7950e) (w 0x3c63678bee8197 0x2274220843f1a51 0x25444bd8c37180a 0x26944bf897d127e)))) (q (q (q (w 0x3fe13b861c81f7 0x1d4c02a85b301f5 0x15449f40fb8bde 0x235c4f98f508203) (w 0xe5455b413f9202 0x656291874705fa 0x6764f98db71139 0x23c0368c750a65)) (q (w 0x1f1c64a87f51086 0x145c3a482b30562 0x256a0dec43f0d96 0x1d2c07d41e79566) (w 0x7a661b8c7681f7 0x25ea108c3c50151 0x10fc3e3421f8f5e 0xd0e1be89cc8593))) (q (q (w 0x2a443ba8df317ca 0xd1648b896d1a1a 0x30dc4c1897b0882 0x1d4c2d9893f049a) (w 0x17bc4a880550422 0xe5645f80fa8423 0x148c53c820b06b1 0xb22105c8050e8e)) (q (w 0x1d242a582b30562 0x1a9435187dd0416 0x25241b78ae31ac6 0x3ae4487894111ee) (w 0x25da105c93d1286 0x1d5c7f242c99802 0x34f46f9834286b3 0x49c05b8c648687)))))) (q (q (q (q (q (w 0xd0c5718a8108b3 0x2a44305877517ca 0x93431282c906b2 0x280c4ca42c98882) (w 0x3014164891b1206 0xe5410581e91e56 0x15410885b30af6 0x31da0f4c7530bde)) (q (w 0x17bc10881e9117e 0xeec05440fb81f6 0x240421f813e8153 0xcb40fb877a827f) (w 0xeec65c87491592 0x32520f4c0870f42 0xaac15888e71cce 0x3be409f87490566))) (q (q (w 0x9342d9813f83d2 0x1d5c0548e95134a 0x145c4be80fb0ea6 0x16cc0808c05186e) (w 0x7de62a890483d3 0x3a54054875703d2 0x3ec02a85ef0ea6 0x26340ce88ee83d3)) (q (w 0x2acc4c686250eae 0x6766028c370a2e 0x6743288ab31319 0x11040938b9a833b) (w 0x301461b860b016e 0x6744b889871502 0x1164305419d87b2 0x2b8c54089f3180a)))) (q (q (q (w 0x262431289a50a2e 0x6744b989911336 0x9342d9810103d2 0x6763a980fb07b2) (w 0x2ef20f4cbcd0c1d 0x7a44b788e31a32 0x7a628b8c05186e 0x24fc0f4860912e1)) (q (w 0x3d43ab873f09d6 0x67437e87a5052a 0x3ec1dd824d0b66 0x17bc4a8875300aa) (w 0x390c70f8e86833b 0xa5407a8b150e72 0x2a44cc86fd0f4a 0x17bc3a9819d1c9e))) (q (q (w 0x2a607d83bb0be6 0x15405487530109 0x1b542908d908153 0x25464a8c910a96) (w 0x2e2c16d81b90126 0x237479d82fd0556 0xab467d40fb921e 0x24c04a8c950c52)) (q (w 0x23e446b854b0a9a 0x32a0ceceaf1202 0x2392065c5b30bde 0x7a6220843f1b22) (w 0x794727819d12f6 0x16cc2f7824d0152 0x32c2f7895100aa 0x4043a98757122e))))) (q (q (q (q (w 0x82e50188ee8197 0x24744828a031335 0x30dc7bb8c048423 0xb2628b87490c52) (w 0x263448488ef0556 0x182c26284588687 0x2a0461b8c050c12 0x9341a1835995c6)) (q (w 0x16cc4b6834387b2 0x7943a980cb1aaa 0x17bc4a881010152 0xdf45da40a98eae) (w 0x316c304806d0952 0x14c45718a910eea 0x32e28b8a9714ba 0x2992054c0a913b1))) (q (q (w 0x14c4610806d02f6 0x9e3f187fb004e 0xdac1ef822d06a5 0x21cc01387dc845b) (w 0x23fc1558b8b045a 0x1f8c3f4880b01da 0x170428b82fd1982 0x1e743cd40278b7a)) (q (w 0x278c2a643538dfa 0x65621f8441032a 0x36421cacc6d13a9 0x293439c44599d3e) (w 0x31d4548445d84ca 0x11b62e087d5108e 0x67223cc75718a9 0x1d5c28b854b03d2)))) (q (q (q (w 0x15043a981011c9e 0x9a0cec24d00aa 0x16f41c58d910006 0x67447f88e5004f) (w 0x393c3ab896d12f6 0x15043a98101072a 0x3c20cec57b049a 0x20744da81bf09de)) (q (w 0x254315862d0f96 0x2b4416d87490126 0x3c617e838b0556 0x11b42a68d3d0379) (w 0x38bc55589f31d3e 0x194431286cb145e 0x15423c41bd8a2e 0x6fe4c889890c4a))) (q (q (w 0x3d43ce845d06a5 0x2b243a441e98dfa 0xd4e74a85170eae 0x23f43ab8f7f11c5) (w 0x239c1558b5688bb 0x12a6480875708f3 0x245c2a68757027d 0x28bc5558e9f08da)) (q (w 0x117425489f30d96 0x145c2a08e4f049a 0xcb4458413f9d2a 0x23a469586c91b5a) (w 0xeec3d087570f36 0xd4c09f891b130e 0x150472780a91d2a 0x4fc6aa8916827f)))))))) (q (q (q (q (q (q (w 0x2a40f489a5033a 0x4fe3a98101072a 0x24744828d55037d 0x2a40f4819d027e) (w 0x4fe3a98541072a 0x19020cec5c11999 0x7a62a781bf85aa 0x26244c68ab3130d)) (q (w 0x25bc328897285ab 0x4fc0f28f1486a7 0xdf435189cc872b 0x25b42e087750ee2) (w 0x9344c183451a1a 0x25ec4f980a91806 0x245c28b81e51d2a 0x7944be80a91806))) (q (q (w 0x106c1be838e868b 0x26d43e587751a1a 0x16f42e082af055a 0x23941c7c0cb19f6) (w 0x195c48b898312da 0x93474a834512f6 0x1d5c601871103ca 0x4fc08083950152)) (q (w 0x16f43f441e58ea6 0x23946478343033a 0x25b44bf88ff1e4e 0x4fc12687571306) (w 0x40428b875303ca 0xd1617e89168687 0x300c794439591ca 0x2a40f2813f0686)))) (q (q (q (w 0x26543128fe4827f 0xd0e631822c83cb 0x1d544a8813f1301 0x25540f38956827f) (w 0x11763aa89508837 0x1a941ab8c4d05b5 0xbf468687770d46 0x243c46e836f0556)) (q (w 0x12a64a488f71286 0x260209fc74b027d 0x22b226ec97f16ba 0x14e64bf851396ca) (w 0x25422adc15b1109 0xe2c47f45878a9e 0x23f47f188e28bdf 0xbf447245f3929e))) (q (q (w 0x183e2de8c368beb 0x1fa43e380931a3d 0x188661e80408c3b 0x188235ec2a319f5) (w 0x11b40ca46c7827e 0x227474f8aab0376 0x25ec51788e50d96 0x24fc36384c312da)) (q (w 0x26943a9891700aa 0x6564a887110ea6 0x116401b85bd01f5 0x243c46e89a90d96) (w 0x1c4449e894111ee 0x25bc31285f281f7 0x145c23c89008be7 0x278c2368c0488f3))))) (q (q (q (q (w 0x3a7c44e8a2f0376 0x1b2c28b862513e6 0x29b410481bc88db 0xacc15887cf10a6) (w 0x11b446c88d70e92 0x1b2c3128e9f13e6 0x6f628b85f308f2 0x33041ad8093175d)) (q (w 0x3c401982091582 0xbf467d862b0c5a 0x24644738fa30556 0x6f432883531202) (w 0x254438880fb0a2e 0x1d4c02a857b032a 0x3ee220860e81e3 0x25fa078c0f112f9))) (q (q (w 0x10fc6a24195917e 0x6520dec64505b2 0x89a078c98101e2 0x1d5c07841958482) (w 0x1dec72189d481e3 0x24f2113c7a1076a 0x11b447243538be6 0x25ec4be8353127e)) (q (w 0x1c444d282271c9e 0x1543a980f10eae 0x3a540fb435392a2 0x1d5c113835316be) (w 0x3c602a875301e2 0x25f4559846d11dd 0x1c444b6893f05aa 0x89e02a80f10ea6)))) (q (q (q (w 0x3c411381e712a9 0x1c4432882d483cf 0x79e078875303ce 0x6ec1c986e10379) (w 0x30840dec6a30fc2 0x1dd4686877106fa 0x16f42e082af055a 0x189417e80cb19f6)) (q (w 0x264447589891336 0x25144b98957123a 0xab41be8c208197 0xc9c3ba8cf31a1a) (w 0x25b40ce897d177a 0x6f2113c51713e6 0xe3c686877106fa 0x195c4be896d0eea))) (q (q (w 0x3a5417e8983044e 0x40448b88e512f6 0x6f63a980f103ce 0x54c5358d070c21) (w 0x2a5c04c82de82a7 0x1fa42ec83930376 0x10426186fb02a6 0x1f744008867187a)) (q (w 0x1a6c35187e10052 0x1dd4686877106fa 0x254c17e862519e6 0x256c46f891112aa) (w 0x15ec0de8939129e 0x32c07a813f0efa 0x1d4c02a80f103ce 0x23dc79d84a88197)))))) (q (q (q (q (q (w 0x3c40658f2882a7 0x2b02065c9810eae 0x1f743e7861d0126 0xbdc46241bd8fc2) (w 0x1e9430b41e791be 0xb561a08748844f 0xe3e28b83539d2a 0xd7c07b8db51ac1)) (q (w 0xed402a838f06c2 0x24fc1da8b71027e 0xe3e02a80cb0ea6 0xed41c782270835) (w 0x32c078813f0152 0x3c60f2898c8197 0x79674a8ac70e91 0x792113cb4d1b5d))) (q (q (w 0x1d4c06581010a2e 0x102065c75712a2 0x2a40658fb7027e 0x1c0c6258e2083cb) (w 0x27940f2c0cb03ca 0x125c7798698871f 0x2a40f28797071e 0x3b411641e58196)) (q (w 0x24c3e881bd1016 0x30da076c2ab05b6 0x11640dd863b004e 0xbf407d85ef1716) (w 0x26944bd896d11fe 0x32c3a98723127e 0x245c2bd805503ca 0x1d5c47280cb1aaa)))) (q (q (q (w 0xd0c610402792a2 0x6e44da8093100e 0x2b4466082db0376 0x3ec0ce82ab0716) (w 0x23fc2fa85170416 0x3cac4b689171036 0x1e947c3420b98ee 0xd0e0138982845b)) (q (w 0x6ec74f8f7305c1 0x14c0db82ab1ce6 0x272c4da897f11ca 0x48c3b88377095a) (w 0x10454887751912 0x25b407d88ff0686 0x8b44d2897b0202 0x15ec09f81e50416))) (q (q (w 0x15401380a90196 0x82c6ef89510ea6 0x9c0f2857b0ea6 0xb82013c75700aa) (w 0x1f1c0dd839d0126 0x20f474f8a790c3a 0x2411240fb8556 0x125c0f686991376)) (q (w 0x2a401387030417 0x26040f280cb027e 0x2a6412896e804f 0x9a065ce2305b1) (w 0x29bc46e40278eaa 0x9e3a58026827f 0x260a0f2c16513fd 0x3c2a112c0270f3e))))) (q (q (q (w 0x89401387a30f3e 0x6f401a8af0844b 0x145c67d86270c52 0x189455981f685c3) (w 0xd0e501891a83ef 0x3c479581f71206 0x7de2c8802681e3 0x9b43cd438f9306)) (q (w 0x89401385df078a 0xf16559838e84db 0x3ec107839f0261 0x320c64786290fde) (w 0x145c32882c90e92 0x23a44aa89870556 0x1b241e289431206 0x1c4407883bb0f36))) (q (w 0x177c1128753049a 0x9b402a876f004e 0x1a6c3bb4131871e 0x9941b7820f8e72) (w 0x1bf4601879b1232 0x54a164c9011312 0x1e2c9451806 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2804229396314603143186),(17,1144050660432199899),(19,17114595547),(20,224855228514332),(28,222656339492894),(41,118478899786353806414717006),(42,17114554581),(44,117659959255191),(45,1008923978503028756),(50,12550750271),(53,46734747541533),(57,594280739987771709756160147540),(64,9445602264932789985429),(65,9372067512210203263188),(66,136904634491092),(70,4685725226541284319257),(78,873798943896707223),(83,129758010237125),(84,69521499633979594676437088),(85,1049465171914481850),(86,117658147291287),(93,77379517465980482559918232),(99,1080990367828877417),(101,2089298664070889296646320712728606),(103,69521130654043427144712274),(105,70125556755956282309288089),(111,118206023737391),(113,27505866598602031528951835),(118,8221916904027710351830141491197929069506157854748),(120,5111761502069724842983253394014390),(122,1117025214377279707),(124,873801142920011931),(125,963150599861451942099744645150),(127,8781505959233354866731),(128,17114554452),(133,1144037462735388731),(136,67707741969673975685906452),(139,9445602264933326889115),(146,72544035543945052127821936),(149,8523096095),(152,631420150276629170677617729649),(157,75263528436841002149552264),(159,64080152809053744592830486),(160,5050894465009030978569448900337857),(168,53332622434329),(169,5111746640138759331872605211410516),(171,53332622417945),(179,1121528813467279513),(191,1315105519970877477),(192,7121258459103539544200),(195,123710025162926),(196,140754468823265),(199,126456052408487),(200,6863008549511939538966),(202,1053937981793280162),(203,126452360945775),(206,436896998114123807),(211,113262651236539),(212,130304208838818),(215,46733808017433),(219,508963939410108451),(222,118431889817069935562655091481990396100636),(223,31435871780650792790679575),(229,7010605021207184343207),(231,1121522766086627540),(234,9372026984762097361070),(235,139650191310907),(237,4464440851153048338457),(241,584366036224037859825062043808),(242,77378373754329416634458265),(243,7896026217644036898873),(244,257522661627167870579594682419),(245,7121298997547768291488),(246,1071985918628978861),(249,255045572585883996806231343122),(250,101716705083529),(251,17114833115),(252,1787985683558973458),(261,71939757236704607076827310),(262,65300556622939184350563343603536855079),(263,77380144857964061660258364),(264,1135039060379123824),(271,126457259958377),(274,141304358846683),(275,38552277329681633377334761016601665689),(278,9408924974309583626430),(279,737844302235972945069583220773),(281,562984042241605677),(283,508967238012370989),(295,9150395774467387613225),(296,69826572066863),(298,1117025214377189577),(300,33852911673072115048087580),(305,574473698252265855907775398024),(309,12550791322),(310,1148546562538299567),(312,105561639993399),(316,4169256928723025199151),(323,314466089897888386106192527384),(325,1053945128685944986),(326,139654084771951),(329,126457260343401),(346,1468225710895726663),(349,46734747738185),(356,42540468454039938763116355682176991334),(362,100067638526034),(368,164713781164960055404499689682376256225308),(369,138553499222189),(371,6715425559486774337590),(373,7896044216645155479575),(376,9372026982012914884704),(378,3136194219650543026201),(386,38387416644891793995292722),(387,292766964684890131),(388,105565196853305),(389,29017724957496355705962526),(403,481942341645951023),(415,1144046262452748502),(416,12215287859),(417,1053947874310438971),(418,105561236906039),(419,7084387493899240202298),(422,77380144799411770624581785),(425,1053968768857178194),(428,37782510954693660795994158),(430,1080992568865448047),(440,32342418481323986898894866),(441,29017208394613598349262876),(445,105565196886077),(455,17114554492),(456,8634112159975964926046),(458,105565331071033),(470,34156250045203587925491742),(481,105565600006207),(482,2843688056322932853100573537653786224244768852),(484,954864288220274840),(485,1144028117624897718),(486,633902378027445689815859151030),(487,1144019871287689398),(488,131957302050973),(489,12148048029),(493,572025878663061569),(494,34156213156237183216525375),(517,445903097790259253),(519,9482671412710016098440),(532,109964384469141),(534,72846488535439421625344175),(536,7084360455808801759287),(538,77380144857966262831554733),(540,572004986935435337),(554,8523382158137434161310),(555,8892371098751414689994),(558,2089046),(560,2089062),(561,140754468823130),(563,51683154108442),(564,100064081854523),(567,72544183262028224250503240),(568,1144042963649429591),(569,69520614190264056617959496),(572,70730646787499306208911445),(577,32342123319906909152313362),(579,18279055402533635685229875156897816618),(585,963886880972554260),(590,633902377990606257510164209823),(593,11544002637),(594,1486237360290619461),(600,13624737989),(602,633898146676441620065180836033),(605,1080994217730908366),(611,508966138500866127),(612,16980517089),(616,807175292772413391745388707906),(619,8560262141533687939208),(622,136355549610089),(623,1058468521871622306),(630,8389042221),(632,1761334),(633,9445746380113348837400),(637,1144046262452797502),(648,616566683710492424974672396448),(649,136350717059177),(658,218259165700130),(660,120895902762751938202714130),(662,2089080),(668,136355549347945),(673,68725315903517),(675,3210107306630955065382),(680,84023812842954239150112792),(685,7379382229958327279649),(686,8560262138234816569415),(697,1121528811856863385),(707,117653247672342),(722,16980385964),(739,56630956449871),(747,7099155351185709521707718259490838),(755,314474552489445781036144640044),(765,1144037465621479638),(767,8892389092256921264297),(774,117656267776091),(778,72846451614928575923609761),(780,981896879892824219),(781,1121523865665151129),(783,16711901396),(784,1148538315328676014),(791,213310087823369),(794,38387195225429859898023986),(803,9445818439364909588640),(813,102815948365978),(819,70729539640538431069282342),(830,69826572410959),(833,90069069184355891866329122),(834,1085498367852109997),(846,131957099831405),(858,139104127639708),(860,139104396091548),(862,441400597942820917),(863,131956429430990),(865,1080994218402029740),(879,8892393620595224207441),(885,33854018603831621241389086),(892,1085480772847411358),(896,1062978720179380399),(899,64685353606639510147022906),(900,72845197051658138817970329),(911,71939757002459145424207920),(913,140204713058539),(915,579425459516212020876564824150),(917,9445881512851785916591),(918,3800421132487614603289),(919,963875885857292440),(920,72846082666531905810735257),(921,1062954527165358244),(922,616566985646785908254812061849),(948,1121524414615560345),(949,1144019870682701883),(967,72846340749793457857699976),(980,139104932995308),(983,109959283810407),(991,69826572542014),(995,213859441066002),(996,46734747541529),(997,216058464321554),(998,22971951976621062603735068),(999,218257487577106),(1001,220457182003228),(1002,224855362748446),(1003,69826572173359),(1005,3252489),(1006,213310356422684),(1007,4686036005705723846686),(1008,217708402933788),(1009,220457316237342),(1010,222656205258780),(1011,3186967),(1012,213860246470686),(1013,1013423178809458849),(1014,217708537167902),(1015,3186987),(1016,3219733),(1017,69825901322319),(1019,3219749),(1020,3252501),(1022,1541641414099589639752234892959762),(1023,3219755),(1024,3252503),(1025,23576045938027306682605586),(1026,3186971),(1027,3219739),(1028,8855473100950074122326),(1031,14757800630218742456355),(1033,3318049),(1035,3219787),(1036,3252517),(1039,3252519),(1041,1139543209829400752),(1046,8855500134100294574284),(1047,130857655943341),(1051,3219773),(1052,22971952030670855738851356),(1054,495453140528062499),(1056,1058466322244468931),(1058,123159731503158),(1060,3187015),(1062,3252551),(1064,4169256927623446454313),(1068,14352008288843187314722),(1071,3187039),(1073,69826572148783),(1076,963886880704323638),(1080,36573806514022312900485161),(1081,391848905669009433),(1082,1035945576268103774),(1083,7822234733904502423698),(1084,76171182144862936817508547),(1085,756688308402659385),(1102,508965588745117734),(1105,38388006810105460424171564),(1118,9372067514409964601448),(1128,9445602264932588757152),(1145,14462756321575989264414),(1203,9445818439364506886301),(1227,628946083771255289301821489264),(1231,15101288620),(1232,4685936897923196837929),(1234,136355549855849),(1235,819709014090358843),(1237,864791195288543289),(1238,1116998272919437369),(1240,65288746528717261354745992),(1241,129758144192687),(1242,215509513912350),(1243,2877989338365145890834),(1244,31132717844420014532444178),(1246,68726725025845),(1247,69826370822199),(1248,968391031027835033),(1249,210472778704296257388619669522),(1250,1062978719374139562),(1251,14351949731601798414357),(1252,968391031027605652),(1253,216059135492124),(1254,2878034374362090684444),(1255,71335294313361752313847966),(1256,140203773485214),(1257,382838957366747161),(1258,16980336812),(1259,1085497268340482223),(1261,3800308533151081578537),(1262,842272647731691668),(1264,101167217156147),(1265,31133049939862585220587543),(1266,140201558532283),(1268,1076469725167837367),(1269,1085496718316355754),(1270,132507192058014),(1271,1071985917487964323),(1272,140204713017537),(1273,3837386691975114801231),(1274,4058752127208774033481),(1275,2398355985198288879658),(1276,9445818439364506886304),(1277,69825498669118),(1278,140200686084250),(1280,1941629),(1281,8389140539),(1282,391859901389250585),(1284,77380144655278989221634208),(1285,69826572378191),(1286,69824827506767),(1287,16980287578),(1288,8523472958),(1289,9371950397727291392174),(1290,572015983460925478),(1291,69826572509246),(1292,69825901346895),(1293,69825498570784),(1294,113262516822174),(1295,69825498636350),(1296,31435871780657390867111959),(1297,252231819259576340),(1298,8191340768109130113186),(1299,53332421566490),(1300,8892199942721839112352),(1301,77380144655278989020307616),(1302,4058752127208774099017),(1304,23576414949485369715179550),(1305,136904231796928),(1306,572010484829003831),(1307,69826370871351),(1308,572010484828954679),(1309,53332421566496),(1310,70124486727690471777525896),(1311,72241877839983394625495176),(1312,140754468872353),(1313,77380144799411770624311449),(1314,68010047216050380687458440),(1317,2693476858882863341588),(1319,7121298993149453263001),(1320,14228693186),(1321,130307833209004),(1322,139104396091605),(1323,140204713058517),(1324,139104395894977),(1325,463918596079820822),(1326,8389140533),(1327,463922444504809545),(1328,1153027619291398207),(1329,47834460495897),(1330,544971292999589924),(1332,69826572574774),(1334,817073675336435017756311044138),(1336,391858252256043033),(1337,30830043577578349324943378),(1338,873797844385079445),(1339,1062978718233215141),(1341,67707741969673975686668344),(1342,572015983528304678),(1343,292766415130648598),(1344,5839167508),(1345,69826371133527),(1346,572015983528304710),(1349,16040058974),(1350,69826572542046),(1351,53332421566544),(1352,5839167556),(1353,17114677347),(1354,423386199232012313),(1355,53332622712857),(1356,279805884750127966435708051464),(1357,16980385882),(1358,62128917299273),(1359,4058752127208773836841),(1360,3136198723250170396697),(1361,7969930299079226622021),(1362,74961259993873605262114980),(1364,1040442578087477443),(1365,508965588745117766),(1366,69826572509278),(1367,8389091381),(1368,423388398590812185),(1369,8389533803),(1370,463918595878494230),(1371,255041945107354301976484962354),(1372,36574064790957343910649911),(1373,69826370871355),(1374,463922444773285961),(1377,534854781291855223646099546248),(1380,102266796671027),(1381,100063678767145),(1382,77380661380308926557708457),(1383,441402796966109239),(1385,292766415130648614),(1386,633898146676441619514552549552),(1387,8633941019887496151101),(1388,572010485097439257),(1389,16980287660),(1390,69824827342879),(1391,69824827285535),(1392,53332622680093),(1393,68725987065885),(1394,463922444504735766),(1395,864793395251372126),(1396,864793395251372142),(1397,571990141984759834),(1398,167680758104094),(1399,72846562326919315621159088),(1401,981901272838471763),(1402,1058459725174702275),(1403,100066833408057),(1404,123156108107928),(1405,71637414930178279128506504),(1406,918840439003775129),(1407,129205368479907),(1408,69826371133531),(1409,69826169856094),(1411,855786745685713044),(1412,855786745148768419),(1413,12080996517),(1414,38552297428851324730076458739156008982),(1415,129205368479919),(1416,8523206504556082290853),(1417,1153060605781328056),(1419,42540448193913860576739585414705561773),(1420,69825095983174),(1421,873802793865199775),(1422,69825498431519),(1423,69825498374175),(1424,499930348655099951),(1425,8389042205),(1426,10805321808),(1427,1067481766225600674),(1428,1071986469458534605),(1429,129205368479917),(1430,132507057873052),(1431,1058458075168858268),(1432,132507192090782),(1433,963886874597425235),(1434,14966808735),(1435,77379554418017075342016686),(1436,65289410679062857581273236),(1437,391847256133115929),(1439,9445818463007429746864),(1440,9445818460807802511536),(1441,9445602261634255134873),(1442,1144046259231178855),(1443,140754468872427),(1444,918833841128644764),(1445,1071986469458288813),(1447,4706088540918339015584700628803736),(1448,65289632134584929007206536),(1449,100617462063273),(1450,65289410719595254227607702),(1452,8633891473697612832933),(1453,136902151151780),(1455,139104395944129),(1456,118761551593629),(1459,1157557611157856458),(1461,69825297080375),(1462,1004420376862851223),(1463,8855491099960185708638),(1465,1085498367852232860),(1466,8892402629444485013660),(1467,4464440855001540362265),(1468,819747501359702073),(1469,423386198426705945),(1470,117110337872029),(1471,815246101829664925),(1472,279803768318201326599965736985),(1473,38387859384773308255117337),(1474,4611978784842518552624),(1475,8560293671679284551816),(1476,1085496716369977517),(1477,279255616248537126),(1478,1144037465285902431),(1479,819754099503210553),(1480,105565599555647),(1481,9371810782839703584831),(1482,1148557008972718273),(1483,32039412254177979615526942),(1484,423388398255300637),(1486,123159933796447),(1487,279803768797897737309371170839),(1488,22971951954095916701679640),(1489,2039862),(1490,1765463286167887918),(1491,153387106943006),(1492,38386604771976469790736409),(1493,100062135468091),(1494,1270046982970499095),(1496,53881573171253),(1497,140754468823253),(1499,38386272807148185243189276),(1500,2039910),(1501,53332622712863),(1502,58830784970802),(1503,571989592027619350),(1505,1765463285496799278),(1506,8892344075503443386521),(1507,106115020128409),(1508,954852741670437013),(1509,28714792440736857998065692),(1511,53332622811209),(1512,963872583227981889),(1513,445889352217042980),(1514,53882177216562),(1515,58829979541554),(1516,92367097372725),(1517,109962438058089),(1518,1761382),(1519,119855291048031),(1520,69825297129531),(1521,4611978783192714027033),(1522,53332622811205),(1523,213860716535842),(1524,50033483751449),(1525,572019281995718711),(1526,797199263834374224),(1528,8855473106448706035808),(1529,572019282264154167),(1530,31133492661720353645772818),(1531,21103583724320458166969515725975396370),(1532,968384984049549507),(1533,1144031967324389459),(1534,960675323987423975795474014233),(1535,31434764786843090300485657),(1537,1148550411030372527),(1538,51682885672982),(1540,2039894),(1541,136897721278559),(1542,140754468823259),(1543,8855491103255029473344),(1544,131957099847791),(1545,8523620431),(1547,9371954898027645567102),(1548,5704687635),(1549,18444782921879008325203193786251018258),(1550,594281344819634415148780257416),(1551,102266125508775),(1553,1067481767097942170),(1554,45084607799346),(1555,31435871780643095672332324),(1556,51682885541955),(1557,968384434159239314),(1558,1035945575865442501),(1559,216059739791394),(1561,8634085102639039438944),(1562,815247751231381667),(1563,51682885673030),(1564,968380583385440407),(1565,959373384130699413),(1567,4612194985665400275021),(1568,31435871623017108714364936),(1569,10256777031044749778965),(1570,69825901289551),(1571,61028734484559),(1572,698225386124081004004965048341),(1575,51682885197843),(1576,1499222),(1577,4132561623149539852316),(1579,77380144848956864553558189),(1580,38386973783413639350566940),(1581,51682885148691),(1582,139653682085999),(1583,283757564930498568),(1584,2693476858882863341590),(1585,1270064574820999191),(1586,23576414872910430543773720),(1587,1499238),(1588,72846340934460285912662152),(1589,7969822188495894118536),(1590,140200283332781),(1591,123159329726664),(1592,4686035998008270086172),(1593,6107603012),(1596,495453140527947811),(1597,113262651236535),(1598,9445602263283522724000),(1599,68723503636517),(1600,68727060570157),(1601,68727060521005),(1602,14315236404484656144428),(1603,4612194982365254492201),(1604,8389091357),(1605,8389533773),(1606,4612194968070194053150),(1607,213313645322299),(1608,4058752127208505663558),(1609,382851052867067929),(1610,31133049908326391303356434),(1611,75264524574546076341141640),(1612,3800421137436625002521),(1613,138554371817629),(1614,117110337872025),(1615,982955524685294185523242745897),(1616,423386199433338905),(1617,1139543212849717450),(1618,463922444504834121),(1619,554662426678488025538321612936),(1621,4685981960860727042096),(1622,34155991619645370628620324),(1623,57732997009081030029770888),(1624,122608097247391),(1625,8670956115120593027130),(1627,571987942693027887),(1628,869295345141883030),(1629,508960090314432585),(1630,69826572460111),(1631,47834460561437),(1632,3210116310532077584413),(1633,47834460725325),(1634,279807698175818430521299845167),(1635,6107602964),(1636,4464494904794943995929),(1637,69825498406943),(1639,932356736383549611),(1640,842224813472366655),(1641,842242955816951890),(1642,68727060471853),(1643,85232627959588627222331413),(1644,571987942693027871),(1645,1751970081485447198),(1646,9187564034978299257016),(1647,38386936952997878155296798),(1648,391848905400557599),(1649,572007186294120503),(1650,1148547112294269115),(1651,9372022455321329320094),(1652,4058752127208774164559),(1653,1058450378587496602),(1654,3578961118364319547421),(1655,4169459613248728408112),(1656,101553901355202757373001760),(1657,53881774465043),(1658,106115020169364),(1659,120409275457695),(1660,684598826245988407),(1661,53881908928562),(1662,53332421566486),(1663,69825095983166),(1664,11476992165),(1665,77380144857966264442429647),(1666,69825095983126),(1668,69826169856062),(1669,8633760831919385665559),(1670,8389140509),(1672,53332421566534),(1673,463924094040727625),(1674,1121528812863496361),(1675,9187564039926101582008),(1677,7121298996997744017558),(1678,139103993340097),(1680,69825498636368),(1681,10847144907794861588519),(1682,544968543952085028),(1683,123156108132504),(1686,139650460467310),(1688,554663031731783739946193559688),(1690,69826371084375),(1691,130305551278274),(1692,129758144315567),(1693,569517102465632852031327158328),(1694,53332622712861),(1695,572019281593294925),(1696,8043739782374401204373),(1697,4132561623149070090268),(1698,1787975785739903027),(1699,623979815102181679475158564902),(1700,77380661380311125581226160),(1702,628944270603760678959393341498),(1703,77380144857966264442167465),(1704,106115154485396),(1705,9445881514500852031647),(1707,574473699433001613256558190728),(1710,490928097672495149),(1711,572019282264203323),(1713,68726725025851),(1714,69825901084719),(1715,38084705520614419095470110),(1716,69826572116015),(1717,130857655181387),(1719,562985691307679776),(1720,423386199232077855),(1721,572008835561701407),(1722,4685936915517463478345),(1723,572013783632502857),(1724,8892344059559786487977),(1725,572019282062999599),(1726,572010485097439287),(1727,59929893904416),(1728,490928097269751840),(1729,9445854489604955480217),(1730,7859218298442515480729),(1731,117110136406169),(1732,1071986469458370723),(1733,7969853728537095381128),(1734,99517144998041),(1735,9187564043775398912153),(1738,815244452293714068),(1739,959366237774971033),(1740,69825901371471),(1741,616562149537548458132774264968),(1742,6644473876),(1743,572019282264465495),(1744,69825498669136),(1745,12349513749),(1746,571989592027619366),(1748,2039934),(1750,4464607518428148195369),(1751,70125113998057619821199513),(1752,70125667485961969869537416),(1753,4706088545755149233812123208401032),(1756,1135030265628467356),(1757,76171182081805395611517137),(1758,9187564039926101622980),(1759,12482699315),(1761,4464575970687882510377),(1762,594281344819634416248291901576),(1763,1058459173740961950),(1764,481942341645885481),(1766,314470623812604961912840142878),(1767,101167217877161),(1768,1004412131129745566),(1769,70126220762172394527023240),(1770,31132533394994226776055830),(1771,864788446912536744),(1773,14026547294),(1775,140201558548671),(1777,7822257256847622438975),(1778,77380144848943669944123561),(1779,72846082666532455566549145),(1780,8634112153374935605300),(1783,119860459299015),(1784,3800470672084522426409),(1786,76774685706855687044186206),(1787,64683730027401910205997096),(1789,8707921659766498492578),(1791,1008923976490016827),(1792,15101239468),(1793,112712022794402),(1794,1139541563380416668),(1795,106115020038292),(1796,106115020071065),(1797,1067454278904684692),(1798,8486511180289757937703),(1799,1153027620029792431),(1800,76775645018617812804952158),(1801,130304276013204),(1802,1153060604975882388),(1803,14698586284),(1804,9335137999664885350570),(1805,1085494517682479270),(1808,1058466322647072955),(1809,31132976175410885589000222),(1810,32946032777861764011687964),(1811,126455112474729),(1812,8855491103258720591966),(1813,38387527320874626991898654),(1814,8043640706481939251346),(1816,572025879736836155),(1817,101167217844387),(1818,1085497818096607445),(1819,1139547610694721729),(1820,864791194214801465),(1822,101167217746073),(1823,47834460635158),(1824,8855473106454544638014),(1825,130304880107693),(1826,981902380738789446),(1827,6789217065226944659604),(1828,8191327264457946112150),(1829,1080961229026295973),(1830,116558434312338),(1833,9408924972110560370878),(1834,161083554103324),(1835,633898146676441610717519790248),(1836,1080992568865447998),(1837,106115422937242),(1838,113262516986039),(1839,58337459986447837324140680),(1840,14351828114618972332050),(1841,8855446054064213532768),(1842,828761848849703060),(1844,139654083764327),(1845,8560212598639050645640),(1846,140754468872365),(1847,72846303896839356083912840),(1848,9445854468161928601775),(1850,1144046253660446807),(1851,138554573168812),(1853,122610245099694),(1854,32946106618881253572853788),(1855,32946217245302501107204124),(1857,1144046262788341919),(1858,9372081028500267327591),(1859,113262651203738),(1860,123153825914967),(1861,6863008542919232012345),(1862,1035932929870848162),(1863,1062978718233223341),(1864,104466155372709),(1865,123159664648287),(1866,15705358435),(1867,9372026976514685665375),(1868,8486511197879192567903),(1869,9372081019710214209631),(1870,130306356609221),(1871,495453140528324675),(1872,128658296529007),(1873,128658296528958),(1874,8302021239698682855574),(1876,117110941851801),(1877,737845512822170671365331714087),(1878,8634112172071532355688),(1879,963886880972759098),(1880,106115154485412),(1881,4464607520627506995241),(1882,4464621031426389106729),(1883,623996742056138889707432247420),(1885,1080981572541087827),(1886,153824911901540238392472745097629421240338),(1887,77077507286426321207722147),(1888,130304477405357),(1889,633898146676459634463690326209),(1890,50033483923482),(1891,1144037463138140328),(1892,72846562344933714600403120),(1893,129758144225455),(1894,7084405511049885106344),(1895,138554573144173),(1896,105564391481393),(1898,12885925941),(1899,128107333427397),(1900,8707921651519490203812),(1901,3948067150369923751991),(1902,508965588677615657),(1903,986394983572717723),(1906,99517144965268),(1908,959373385405841557),(1909,100067638714425),(1910,106663500767381),(1914,136902151151764),(1915,9445854480807251943593),(1916,594281949503941168048057942112),(1917,140754468692133),(1918,100065759666233),(1921,986394983572783266),(1923,2064492),(1924,873787398487720084),(1925,138554573144189),(1926,16913006645),(1927,14361993236),(1928,12349513885),(1929,74960485185585962558881940),(1931,16913006651),(1932,14363033668),(1933,8707678451092096893097),(1934,116558635663509),(1935,117656267792479),(1937,16040058942),(1938,8389238853),(1939,12886425725),(1942,12080619585),(1943,12886376573),(1944,16913006772),(1945,8634112159975696490590),(1947,828761843815850066),(1951,9408924974858399916207),(1952,69521499633979590984949856),(1953,1080969476168458352),(1954,2804229396314603225116),(1955,128658296528990),(1956,12214296627),(1957,1071985918628880557),(1958,9445746381770133414041),(1959,70730425552676714456277098),(1961,1058448727910678691),(1963,72846488553453819128053921),(1964,1071986469458575557),(1966,633898146602654634422681567400),(1967,1062978718233108643),(1968,529896976431738580013463830676),(1970,77379517465980482560008347),(1971,819738701374087250),(1972,8707921645471974891683),(1974,70124486763723117825433736),(1976,1144037462868942907),(1980,9371981919625543467102),(1981,8855274894737781014583),(1982,8855473085561676226654),(1984,69520614145177476433330230),(1985,569517102687011803016435777592),(1986,3800470679781305147433),(1989,737844302162181460226912567322),(1990,1058448727709048926),(1991,8892344059559182409888),(1992,100617462030500),(1993,8265105217605241397306),(1994,67707741942622137526788159),(1995,8707921654817957978276),(1996,8855274923878597517424),(1997,8892393622247377756318),(1998,106115020169380),(2003,76775275912596254239293566),(2004,76775645045663053291045066),(2005,12483272769),(2006,8707921675710759395486),(2007,7822234731705076514962),(2008,105561639608375),(2009,105565331120191),(2010,1053968769528283263),(2012,8486367065098930667583),(2014,1144042963649167542),(2015,544969643463712790),(2017,1080992568865448030),(2020,6715371508047794724962),(2021,117661972054066),(2023,104466155446445),(2024,104466155446447),(2026,105565331120222),(2028,9445818439365110915232),(2029,8634062626977201094818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c21e81bf14b5 0x18945de82ab11ea 0x358c46b41bf8a2e 0x23e20dfc1bf11b2) (w 0x14340df89111ac6 0x99439c873f0d36 0x1dbc07886fd0f36 0x6fc601897e837f)) (q (w 0x2ac09883c50592 0xe3c3b7826d0ea6 0x15401385df044a 0x99410741bf8af6) (w 0x1bf4601879b15ae 0x2ac09881bf1322 0x9c2ef82250ea6 0x241a098c38f04da))) (q (q (w 0x25644c588ed1db6 0x9b409889471326 0x1d5c3a9875500aa 0x6fe0af83e28263) (w 0x35143a2843f03d1 0x343428b87e105c2 0x228418b888283d3 0x1a8c35287e0841f)) (q (w 0x1cfc123899e84db 0x3d428286fb0e6e 0x4c431040f5804e 0xb2407a897e8593) (w 0xe3c1128ab30ea6 0xbf464581e881eb 0x3d44be41e98ca2 0xb26501890081eb)))) (q (q (q (w 0x145c1648dbf1779 0xf642bd815311ca 0x1d5c5e880550ede 0x54e1c780f50ea6) (w 0x23fc23c8625134d 0x3d43a987570202 0xef414e83f88593 0xb86020802702d2)) (q (w 0x1b241708dad114d 0x2444312849d1aa6 0xb24020895311be 0x4c40a987570ea6) (w 0x298c4484153844a 0xa7451581e5119a 0x5a41de80551286 0x9c3a98d530e16))) (q (q (w 0xd3468542c98082 0x6d432c866705ba 0xaac2ef82c91162 0x354c38586c911d2) (w 0x1d5c1a18753130e 0xb2602080271206 0xc041fd829d1161 0x1d4c38582c905de)) (q (w 0xd0c1de81691aa6 0x104481875711d2 0x4c4013815312aa 0x1d541c780f5044a) (w 0x1dbc1e680f08263 0x1d4c1c780550eae 0x9c2ef82250262 0x1dbc78540f181ea))))) (q (q (q (q (w 0x1bec25a4153871e 0x1d4c05580f102a6 0x9c2ef82250262 0x3c64c0875501ea) (w 0x2a4207acc8103d1 0x3a7c0768131895a 0x30dc6b38c47098e 0x6e404a8093192a)) (q (w 0x33046a382db0376 0x145c1c582fd0556 0x24844a489090ca2 0x3b6477898d12b6) (w 0x318c62780e50bad 0x189c31487c71f16 0x217c3f788050e92 0x1df479380ec81cb))) (q (q (w 0x15ec3aa80ed8c0e 0x9c3d3879f19ca 0x33943a9821100aa 0x1e7c3d387a301e2) (w 0x4c438c4153804e 0x39464741b99986 0x54a072cc830a2e 0x3d2c76f41538eae)) (q (w 0x177c4f7899f0b16 0x82c24b8703004e 0x54c0f4c03f0e06 0x54e07880270bbe) (w 0x1f740de82af0f8d 0xa5c1fd41b98372 0x150c0dc82ef1d16 0x1b241158e9f107a)))) (q (q (q (w 0xef40b48d53133e 0x235c32880410246 0x23dc47c8eaf1202 0x1d5c076872b071e) (w 0x1d4c67281f70eaa 0x9c2ef857b00aa 0x6f66a980408373 0x1d543ab80ed0e56)) (q (w 0x1543a98ce503ee 0x82e01385df0af6 0x27147768f1d0299 0x91c165832f1d7e) (w 0xfdc14b8245047e 0x1cac3a9805507f2 0x9c2ef899f02d2 0x39407d82e68423))) (q (q (w 0x1df42bd8543191e 0x48c33c80270c0e 0x39632886c91592 0x20143f78c491f15) (w 0x20f41ba82bf1646 0x237c0f388c5191e 0x1b2433c857b01ca 0x25ec3288ac90246)) (q (w 0x1044cf822b0422 0x6e410587970202 0x15ec1c780ed0e56 0x1d4c3aa875719ca) (w 0x1540fb80270bbe 0x1ce202ac0f102a6 0x267c072c6b31696 0x33940558f430dde)))))) (q (q (q (q (q (w 0xe3c01385df0ea6 0x2ae078815300aa 0x1cac4bf86ef0379 0x15401385df0156) (w 0x177c0f480f102a6 0x9e4c080f1004e 0x9a02ac2fb1129 0x6ac32640278e96)) (q (w 0x3b606085548157 0x168447d85b911f9 0x92401840f18b2e 0x3ee16382c500fe) (w 0x40626d84e70c45 0xb1a0a9c5270e91 0x70c10041b98672 0x6f600780b3033e))) (q (q (w 0x12dc0f3ce650061 0x2ce423e847b02d6 0xfca0f4c3390036 0xec1488203143a) (w 0xba40e841f7807e 0x7de0fb820307e6 0x2542061c0c30371 0x82e4b0896d19fa)) (q (w 0x7260e482910405 0x12dc108c1eb0061 0x112c03c847d08f6 0x51c0b2800f1672) (w 0x6c6e980c30136 0x2ca04dc6690672 0x7a4038875b0eb2 0x72404d8041089e)))) (q (q (q (w 0x30c19c801b0cd2 0xc414b81f68137 0x36c20f4ceed0842 0x28f402081bd089a) (w 0x3db20dec00d033e 0x112402080b30522 0x3bb40f4847b088e 0x1c403c80bf037a)) (q (w 0x30c19c801b00fa 0xc2059c1b90136 0x98c0d181bd8972 0x28400d803d1aae) (w 0x2ce403c80a30136 0x30c19c80b302ca 0x7a40068db283d3 0xf405181651b0a))) (q (q (w 0x26c061801b0166 0x146428b894c8167 0x7de0068a5083d3 0x11da112c1e90a61) (w 0x8440fb82c98972 0x108416441f7828e 0x8440fb8eed0593 0x38fc4a841f7828e)) (q (w 0x7dc170c433127e 0x6c0b28b3900f2 0x7de06180870672 0x3012173c0270045) (w 0xba649f8951171a 0x2b0c17dc1710415 0x21c19c801b03ee 0x2cc33882e70186))))) (q (q (q (q (w 0x1f467a41f78136 0x2ce20fbc1f70687 0x30c043833905f6 0x26c059867105ce) (w 0x21c3ab82e885f7 0x26c059867105ce 0x11da174c1f70686 0x30c1a1808705c2)) (q (w 0xedc10842e18036 0x84628085070082 0x105c49f81e90a65 0x2fc174821105c2) (w 0xd0c17d805d00f2 0xb9c19c81f70142 0x7de04d80b30ce2 0x127a108c1810061))) (q (q (w 0x3b5c20a84af09aa 0xba60b58b3885c3 0x2d4217dc33900f2 0x88c018800f0842) (w 0xf5c22683650436 0x123c5fc43438082 0x67c018800f0842 0xa4413781fb0302)) (q (w 0xce400d87550686 0x30c17d8103014a 0x26c059867105ce 0x2960fb80a3013e) (w 0x11da137c4c10b59 0xfcc21080a505c2 0x2fc0d181f10062 0x3c22482c7058a)))) (q (q (q (w 0x3aa404f82fb1f5e 0x2cc33882e703ee 0xce400d80c30136 0x12ec5518f188137) (w 0x92c00d81d1007e 0x19a40e882690cde 0x60414b8eb11b5e 0x155416480310346)) (q (w 0xbec7d7800f148a 0x26c06d807100fa 0x1d7a04fc01b0672 0x112c04087a10f5a) (w 0x10465c82910892 0x3ebc0078165088e 0x36c038807d05f6 0x26c5aa801b0672))) (q (q (w 0xeec5c68e448103 0x11242198a450102 0x2d540b284470082 0x1f417d8faf001e) (w 0x6c19c80db00e2 0x68c13140818136 0x73c4ea8023014b 0x10465c8081004e)) (q (w 0x291404f844b088e 0x3ebc0078b5502ca 0x36c038807d05f6 0x20600d83390136) (w 0x27e2fe80270c05 0xc2059c449088e 0x20405982c910ee 0xbec5228faf001e))))))) (q (q (q (q (q (q (w 0xce406d807100fa 0x26c5aa81650036 0x98c7358b488103 0x1d543a786010046) (w 0x340208cb90eb2 0x29d406d4023813e 0x2ce00d83390136 0x30e0cf8e5f0081)) (q (w 0x291417d80230165 0x26c5aa81650186 0x30c615801b0672 0x36c0388a45013e) (w 0x2d540b2801b0672 0x14644b040238136 0x11dc20b893f0a66 0x1364334867105ce))) (q (q (w 0x1740118b8709c6 0x6c19c80db00fa 0x152468840238136 0x182c11289391276) (w 0x291404fc20b12da 0xce406d807d00ba 0x26c5aa814f0036 0x68c14b8dae8167)) (q (w 0x113c23e84fd0062 0x60617d801b0cd2 0x68c2238e6b0061 0x80c6d7818b001e) (w 0x73c173807105f6 0x291419c80db00fa 0x7de0c0809b0036 0xc427e84bd08fd)))) (q (q (q (w 0x73c17381f7052e 0x1f417d8a450166 0x6c19c809b01b6 0x8c04d8e490302) (w 0x60661585548167 0x73c1738db91aad 0x53c02e809e83ef 0x604007844b03ee)) (q (w 0x8c05981650186 0x291417d807d0102 0x6c19c80db00e2 0xc2040c09b16aa) (w 0x11ec6e284b70f1e 0x72402041f79aae 0x59400d83390cd2 0x82e059809b16aa))) (q (q (w 0x27c0e782e703ed 0x30c0c080810416 0x53c0b280230166 0x2d5402e807d00e2) (w 0x6c06d8a4505f6 0x80a011c09b0672 0x1c619c801b044e 0x15842b48f0f127d)) (q (w 0x182c4b640238046 0x8c02e81b88103 0x256c51d89688047 0x27e1dc82ec8137) (w 0x36ba059cb4512f5 0xa7419c8e6f1622 0x16c2061c01b0046 0x362c3d887bb0ad2))))) (q (q (q (q (w 0x92412081e307fa 0x59470180c30056 0x39bc6d781c50082 0xce40e48023053a) (w 0xa3469640c38036 0x6e631687488303 0x1aaa0e4c2a70d56 0xffc22141cf8c56)) (q (w 0x10dc21d89b683c7 0x82e0488cfc83ef 0x2392113cdcf0061 0x16e454e4263872e) (w 0x238c2dc88e084d3 0x10ec36a86428523 0x2a5c48842c9836a 0x2bca170c889129e))) (q (q (w 0x1dac1a342ed83d2 0x7a449c42fb9726 0x2fec01381e985da 0x253c28b893c85db) (w 0x222c43988fc8687 0x26121a3c91511c6 0x9c4b0438f8b72 0x3721e2c985076f)) (q (w 0x1b4c58043ff8292 0x56408783e48837 0x23c401388e08843 0x122221dc5bf0b6a) (w 0x3b1423384418996 0x1f1a227c003008e 0x14bc2568c190392 0x1d2433f8ec488b3)))) (q (q (q (w 0x11640368049008e 0x14bc25684190d56 0xc20f446d8a32 0x11640e7874888f3) (w 0x11b423c806d0572 0xa43fd884710de 0x45425687dd0fa6 0x1dd43b8852f047a)) (q (w 0xcb46e741cf8a32 0x1ee42b68ef688b3 0x1f4298894a88db 0x47c0b9447980ba) (w 0x355c01e8b870c46 0x366c01e851082e7 0x1d4430d81710e6a 0xc3c15f449d8e9e))) (q (q (w 0x1b5c5fa44a98e8e 0x1d2225ac6430c82 0x12d225bc7cf0c52 0x1d2225ac09313c6) (w 0x2d1a25dc5210c56 0x86c70244c78f62 0x35ac2be44d58056 0x5b406b44d98ee2)) (q (w 0x19ac63444db80f6 0x19bc57744e78ada 0x172c25a4507853a 0x147c52f843d156a) (w 0x11f225ac5c70ca2 0x1222288c50d0cde 0x17242be854b080e 0x129c3b845218a3e)))))) (q (q (q (q (q (w 0x18bc62045498b06 0x2440498c950f8e 0x189c3218c791572 0x1d1416e82d90266) (w 0x6d418086590c7e 0x21c464f87ec8b7b 0xe741cf82ab0b8e 0xe7618081b51716)) (q (w 0x370a1cfc79f0ef5 0x1d0c32c8a9f0efe 0xc044d045c18e8e 0x17665f2852e8baf) (w 0x18422efc5b917c1 0x2e1c6e245ef82b6 0x17d6716835e8be7 0x1dea2feca8b0d21))) (q (q (w 0x165c30f46038982 0x185e28f857e8c1f 0xf5230dca971131 0x3d9c4a8461d807e) (w 0x18963b48d828c43 0x18ae19887b90ed9 0x2822316c5191ae9 0x97c3c2462f8672)) (q (w 0x9c489463b8f02 0x6c28846459246 0x15145df45118ade 0xaac46f454596d6) (w 0xc84310464d91f2 0x188611f82a08643 0x19b42b58751169d 0x5c42b78b548ccf)))) (q (q (q (w 0x1b1e1d983f88cff 0x1ac439d84af0d21 0x2df411344af8dda 0xa740fe4227865a) (w 0x130411346cb8cca 0x1b0676086c08dc3 0x1d412484c10061 0x1b02381c2c7058a)) (q (w 0x1b8472646c18982 0xcb4381832d058e 0x1b0619686c08e07 0x1c163d889670d71) (w 0x1c143608d8d0d69 0xecc1af46c18e06 0x3e741248e768e07 0x16e45b547058d82))) (q (q (w 0x1c6621184748e17 0x189c5ea47258896 0x238c5b588fc8e57 0x1ba41d187828e6b) (w 0x1d9e11183648747 0xbd23b4c5c51919 0x46c01842f58546 0x25b23b5c3611c86)) (q (w 0x13dc2f747778b72 0xf461e8877a8bdf 0x355a3c6c6d31a69 0x50c1ea46bf8d7e) (w 0x33aa3c7c36506be 0x138434b43bf877e 0xe243c147958d26 0x187601e861c8f2f))))) (q (q (q (q (w 0xa822f5c5eb0081 0x1eae1fb83fd04ca 0x17aa19bc3371c79 0x1d400745eb8bd2) (w 0x156e2ad890c80eb 0x1dea3d6c07918d5 0x2e04304426f84de 0x60c32047c58c16)) (q (w 0xa820c1c6290e92 0x1f461f98fcf1fa2 0xfea3b5c4c10ed5 0xff23fdc2950776) (w 0x17d240dc1710f76 0xb2c1b280570232 0x18363068960903b 0x208617d86c90f11))) (q (q (w 0xc8619b8321058d 0x3f2a19bc3bd07f1 0x1d441908e950682 0x7a435c81210e9a) (w 0x27543a78b8d15b6 0x1ea435786bb14a6 0xec38743218e96 0x146449f47a9807a)) (q (w 0x378c4a5482592c2 0x23847c2896290a7 0x1d0c28f89291152 0x25ec62e8fc890bb) (w 0x21962dc8b0290bf 0x349a433c6a91955 0x21c61fe83f5027a 0x10ee471843b11bd)))) (q (q (q (w 0x260a3efc7df0f01 0x163430f48778c1e 0x183c78588769107 0x199c01f8ad48c1f) (w 0x34543db829d0ace 0x25e244ac66d0676 0x329a44bc96f1866 0x73c112489b80fa)) (q (w 0x8964a289651336 0x732452c3b507ed 0x392c1fe418b8316 0x1a420e6c2c51ce2) (w 0x21e625888791a6e 0x22c6010874f0275 0x127245fc02712c9 0xcf40b88d9b07fe))) (q (q (w 0xddc5d043ff8e9e 0x1dd40ce8bcf0c16 0x16d424ec51f15c6 0x10cc212841491a7) (w 0x238659087ec91ab 0x1d0c3a28c9f188e 0x16f46ea8df1012a 0x382c56d48e78602)) (q (w 0x241e03e832f0ef6 0x392a1acc63b06b1 0x2124222426584ca 0x30a40ae84c5101a) (w 0x30dc548860b0c12 0xe9c5908786898b 0x14ce20f8532901b 0x181c2da88bf1d2d)))))))) (q (q (q (q (q (q (q (w 0x1b0c2d648498a82 0x92435a84c114a6 0x1b0e3bd81211df6 0x17d245fc7470a61) (w 0x2b6c2cb80770482 0x145c50640778242 0x170c43187688beb 0x9941fb4769955a)) (q (w 0x16e44b1426587fa 0x297c0488884921b 0x244e0678f810a9a 0x256a48cc05d198d) (w 0x246e4b489770b6a 0x11d2490c01b1361 0x1552280c501089a 0x32b2494c44d0ac2))) (q (q (w 0x2408143118622 0x2be00580ae8013 0x41a081c00b0205 0x10c007400b8016) (w 0x15e02b800e8087 0x20a007c0f3001d 0xaac5d44083804e 0x41e2a0891281e7)) (q (w 0x3842489c745193d 0x18d461b49478efa 0x1b4436783708c6b 0xb021b8c6870d12) (w 0x331a367c2a900c6 0x17140a841cf839e 0x1714095860a82a3 0x25661cc8782929b)))) (q (q (q (w 0xe6c56e49678db6 0x25663748958930f 0x14c24c5cf251521 0xd4244499180ce) (w 0x15fc2be844f01d6 0x94c3f440358a32 0xc941fd444f89a6 0x18e416e432582e2)) (q (w 0x841ff49938e8a 0x26562b18d150ae6 0x18ba2b5c56b1b1d 0x1e124ccc1710f76) (w 0x31ba4d0c5cf0736 0xa746a7873b0f76 0x1b9c4fa49a38cca 0xbdc1518cd8934f))) (q (q (w 0x58609581609353 0x26be50c86e719d1 0x17aa14cc2991bc9 0x5a419b49b19e7e) (w 0x198c2818736866f 0x27662f5879a9377 0xfd40b7829b0061 0x22324efc7bb07ee)) (q (w 0x26045d188ad05fe 0x278e456888d062e 0xbe44f3cba31301 0xbe645689170626) (w 0x279a189cb9d10e9 0x22b446482f3061a 0x1d34042831285e7 0xc4e2b883fe861b))))) (q (q (q (q (w 0x843a888b1061a 0x278c76785730e9e 0x35ca17cc2f305f2 0x145c79b430d8ba6) (w 0x32744a88e95127e 0x23944f182ef0eba 0x22b417c89810602 0xc04472875b05e6)) (q (w 0xbce45682f91302 0xbe63dd85051d85 0x25f41ffc6a51399 0x23945728c668ae3) (w 0x1e142b883a90266 0x1b8c4be48758c76 0x2f3c60988749163 0x21d6744896d15c6))) (q (q (w 0x23924f1c29d0e75 0x27b439d49e78eb6 0x27d625c850e93df 0x6e2365c19f0d95) (w 0xa5439c41b9855a 0x394a4ffc9ed0082 0xe9c4f34a07877a 0xc342b88cdb0f06)) (q (w 0x1a944c887dd0bea 0x261428b897d0d46 0x27fa504c9510ea6 0x27fe3dd89ed1a06) (w 0xcbc03c8caf07ed 0x12ec4e382be9433 0x15c21bac375054a 0x13cc21c82a3196e)))) (q (q (q (w 0x23fc3a983b3130a 0x286446481c906ea 0x1c4428b8a09111a 0x5a409187bb07b2) (w 0x1dbc17987dd0042 0x254434e850d125a 0x1a8c08487e510da 0x24fa0e4c97d0d4a)) (q (w 0xa6c01881c90b46 0x142c3dd8d4f0e72 0x1d6434d869d13fe 0xdd614d8e008393) (w 0x2eb404b836f11a5 0x15fc40287e7189e 0x182c0938c850eea 0x25f43528cfd0a3e))) (q (q (w 0x1d343a58470812f 0x3ed2238c74f12a2 0x1d2c4c28471132a 0x11c634e874d0ea2) (w 0x15cc496862d1811 0x258449f869d1f6a 0x25ec4c08471010a 0x1d843a889811b52)) (q (w 0x1cda25dc74d08e3 0x1434273814109ca 0x2544396892d0cd6 0x25ec3db869b0e9e) (w 0x22b43a888e5111a 0x1a742b18d15003a 0x29c45d1414188e2 0x254468b892d087a)))))) (q (q (q (q (q (w 0x25ec34e874f0662 0x2144128471111a 0x1d4416a44718282 0x504042882508e2) (w 0x22320a0c74d1d2a 0x2cfc38744718976 0x220c44a44bb8e72 0x4842d844f38c3e)) (q (w 0x352230fc22719ea 0x4ac2b8462d8f4a 0x16e4571863b0c16 0xa7434d8ec912da) (w 0xfb439d412b8d3a 0x209631d85708f6f 0x25f2436c8b10ae1 0x24463046a38d46))) (q (q (w 0xfe4197814f111a 0x1eec59188c913be 0x31f2458c69d10ea 0x1b8c446890302e2) (w 0xa545b587811706 0x15c42e8869d0f76 0x2b7c216850b1162 0x2394351869b10ea)) (q (w 0x198c49688ad0eb6 0x19941798295049a 0x2542216c76f0d3a 0x261421685d18eb2) (w 0x322447f442d8ea6 0x1e1435185c50ae2 0xc1471548b19422 0xaac66c857106f2)))) (q (q (q (w 0xeec4c28a1111fe 0x93421683890762 0x239431886a30e22 0x1a7433282f30eb6) (w 0xde41ff442d8ede 0x48c1828a11196e 0xaac1c4877d07ae 0x38c1bc835687af)) (q (w 0x2e2c0d881ad07fe 0x38e35282ab17ae 0xd6c09a86810b01 0x130c07180e705b6) (w 0x9c1de89610082 0xe2435183d7130a 0x25f447288ff0556 0x1dbc179842d0eb6))) (q (q (w 0x38e34e8665115a 0xbe4073c7591d25 0xe243c2869b026b 0x26141d9804113da) (w 0x1a7421680e30ea6 0xbe63ac860c81c7 0x1d4c4c2878501c6 0x115c4a840e38712)) (q (w 0x16042bf84810a3e 0xea42b88775021e 0x261417c863b0f0a 0x239435187bb13b2) (w 0x2584071842d0eb6 0xbe634e86f70986 0xf5e3518b1f1049 0x25e4a88ab1012d))))) (q (q (q (q (w 0xf5c4c28e530bee 0x38c3ad88e515c6 0x198c49689610986 0x115e17c896d0d3a) (w 0x16cc2dc8e531309 0x1a7417c896d08ae 0x25f217cc96101c6 0xe9c3c184578dca)) (q (w 0xcbc525888c8bef 0x1dd4089811507ee 0x17dc2b88b231192 0x17344b687bb02d2) (w 0x16cc72989850b72 0x24b43ad88e50d46 0x199445682f30cc6 0x1dbc4b080e30d3a))) (q (q (w 0x10b417c80410246 0x133433d8b968d03 0x43c2c0857f081a 0x1e04436840d8eea) (w 0x48c4b086a30c76 0x1a0421682f90082 0x17e404b896c8b03 0x1bd43d28e5313b2)) (q (w 0x1043408581130a 0x1d6c472896105f2 0x1a74331892d085a 0x2b8c4b6409781c6) (w 0x3b7c58480310b1e 0xd7c07e8d0108aa 0x1b8c4e6810906c2 0xea447f897d0d4a)))) (q (q (q (w 0x1a8c3c0878516d6 0x17dc34d80a701c6 0x10b404b8027130a 0x1d6c472869d0cca) (w 0x27b409a8040814f 0x25c01389850d36 0x29e053869d085a 0xe8415583790609)) (q (w 0x9c4c28cf711fe 0x1b8c67b8d2c826b 0x29c09181350ae2 0x26142fb80e30d46) (w 0x1d6c4728097004e 0x6f439d409792fa 0x29e02082950426 0x72a071c8751309))) (q (q (w 0x24b470d850313c6 0x2544053803f01c6 0xd841af80f70eb2 0x25c4ff89ed0eb6) (w 0x29e013869b0d3a 0x24b428187b71375 0x1043ac895101c6 0x27fc4f680a70762)) (q (w 0x9c34d869d012e 0x25b465b88b0814f 0x239447f82ab0742 0x3dc42e840e38eb6) (w 0x29c0dec8ff026b 0x25c4ff875b004e 0x4d2053c69b0d3a 0x1a7404b89ff0efa))))))) (q (q (q (q (q (q (w 0x368209ac75b0d36 0x258414a873b09d6 0x25b43a98985014e 0x27b434d809713fe) (w 0xfb40e542f98d3a 0x26ec70d873b0256 0x254443a892d0a06 0xbe402084c30eb2)) (q (w 0x1d4c4c2813511fe 0x27b44ff80a712c2 0x1d6c351869d0d36 0x304c1eb40a7812e) (w 0x24fa095c5b915c6 0x4ac4724135839e 0x30c4fa41cb8eb6 0xc0c14e888d0e76))) (q (q (w 0x239434e869b05e6 0xf404b876f0eb6 0xecc67b42f9814e 0x29c17c80e3060b) (w 0x38e0e589610c0e 0x281c39b85b31bb5 0x1a6c07189850f4a 0x38e05380970d3a)) (q (w 0x25b43dd81c90e6d 0x25c34e869b01c6 0x1eec39486c681c7 0x4542b841c982d2) (w 0x24fc4b08cc70b9a 0xa6c3ba8e01133e 0x23fc1d381c90e82 0x1a6c4df87810f06)))) (q (q (q (w 0x1eec36481230d46 0x25c3ad88e50d3a 0x38c37a8985014e 0xe2467b40978d3a) (w 0x25844df878311fe 0x29c3ad88e50256 0x38c37a89850d92 0x25e04b896d0d3a)) (q (w 0x1a8c2b889870ba1 0x25c48b8fb31422 0x3ecc3c184570eb6 0x2582053c0970eb6) (w 0x343405340e38b1a 0x261204bc097122e 0x260204bc0970ea6 0x254204bc0970e9a))) (q (q (w 0x141431640a78416 0x143433b87388257 0x9b20e4cf3f0dfa 0xae4036897d0ff2) (w 0x331c3a481150092 0x3a544b087750a32 0x2d44cf81cb812e 0x23fc192846884db)) (q (w 0x1ce463e86c904e6 0xb9c136829b0976 0x1a6c0e58027130a 0x1a743dd8761012e) (w 0x15c20e5c171016a 0x15f409784cd081a 0x1e043c2863b08ce 0x1e12097c5190d46))))) (q (q (q (q (w 0x5c42d9862f0712 0x9b64c2869d0f76 0xc4020814909b5 0x8439c829b052a) (w 0x142c28685050cee 0x38020a4c5650f76 0x1b240a482f9886a 0x1d844c2826d0f02)) (q (w 0x1eec2d981cb127e 0x52634d869d012e 0xa541dd862f0391 0x25c34d81490bd6) (w 0x5c434e87bb0ec2 0x72619b80408293 0x1414700829b1806 0x1eec0a485651bce))) (q (q (w 0x9b60e5893f0d3a 0x1ce425d827307f1 0x1d8434e869b0cee 0xa6c1368f4d012e) (w 0x24fc0a4834d1c02 0x1a743dd81710396 0x261404b8ea28293 0x1eec1fc81cb8712)) (q (w 0x15c2136c69d053a 0x239446483a70706 0x1dd41fa8323065a 0x25842e685cf0f06) (w 0x1d0436482e70f02 0x25c351869b1d92 0xa744c287bb0ec2 0x25c4bd43258d3a)))) (q (q (q (w 0x2a145918bca87af 0x9344be8b031a12 0x10411588c9043e 0x143428280311af2) (w 0x25c35183250a16 0x5a434e898507ae 0x3792136c26d02de 0x72c13643258a1a)) (q (w 0x232418d89de8397 0x4dc47285711646 0x9cc3c08783153e 0x12ec28586c9049a) (w 0x1a8c34d87410e72 0xf5c4d7869d0f76 0x9b604b8e95130a 0x10408481231399))) (q (q (w 0x8ec28585050062 0x28c41598152881b 0x18f409b81f70616 0x1b243c08783145a) (w 0x6d40d9840d0e6e 0xa545bb81dd02f6 0x19dc13682770536 0x1a8c34d845f0026)) (q (w 0x1eec303876107b2 0x22b40a4888d0d3a 0x3a544c283d7135e 0x25c713876f05e6) (w 0x9b62c7896082a7 0x4240188067198e 0x25f2033ce01127e 0xf5c35185711b92)))))) (q (q (q (q (q (w 0x1b2417387368213 0x173c3c182b392c2 0x10363b0869b026e 0x10343c0812f0565) (w 0x380449f80670212 0x22343dd87610d36 0xf5c4d788ad0292 0x25c7138e95130a)) (q (w 0x72c0a9892d0a1a 0x3224518412f8d3a 0x2a7c20681b30212 0x1b243c087830c7e) (w 0x24b4286812f086a 0x22b471389af02a6 0x3a5434d89850396 0x1eec1ec83d7012e))) (q (q (w 0xa7419241098d3a 0x4ac0e4412f8f76 0x38920e5cc030f76 0x1d243ab88e50556) (w 0x1dd428c80670f92 0x72c14d8e01127e 0x25c74a86a30d36 0x524446869d07b2)) (q (w 0x19e084802712c2 0x17944b08abd12a1 0x5262d983d7004e 0x1a6c764861307f1) (w 0x1e04364869d0f76 0x5244c287850712 0xa7403385b3125a 0x1a74496814902a6)))) (q (q (q (w 0x26c4084415380ce 0x1a6c03381530a1a 0xd3c73040678d3a 0x15fc093804f0fba) (w 0x1534570860b0e92 0x16d43ba823d0a3e 0x9c4b0875512a2 0x25c084ce950d46)) (q (w 0x54e033896d024f 0x72e1eb8b0312f9 0x19c0a989851d12 0xad416987488567) (w 0x1f54644884f1462 0x2a142e2825b1796 0x1a945818a7d1a12 0x3a543518d9912fa))) (q (q (w 0x25b41ec83d7012e 0x54c4c2845f00ce 0x112421180d285a7 0xc9661d80da81a7) (w 0x23945918cb707fd 0x1d744648eeb0682 0xacc4a886a30046 0x17146cc80971c4e)) (q (w 0xf5c169897d1606 0x19c4b68153130a 0x15c43f48bfc85a7 0xffe351869d0e22) (w 0x95c50a84870d15 0xb4c44683ff04b6 0x2c0c68485b90b8a 0xacc4be8c5d1b32))))) (q (q (q (q (w 0x3a5422f8153130a 0x19c4b683d7012e 0x2f0c644820c82a7 0x2c0412d84371796) (w 0x29f45428b031a12 0x3a5435189a71d42 0x25f435283d7012e 0x8340938984841b)) (q (w 0x54c49683d70f5e 0x14b40a9c06712da 0x5060a0896c841b 0x26041068c0b1309) (w 0x54c4c0814102a6 0x54c4c08da90396 0x54e3ab89848283 0x33fa0e5cd1307ad))) (q (q (w 0x29c4446420d9f66 0xf5c21e869d02ce 0x25b428f875111ca 0x37c445641678396) (w 0x10f404b8e9502ce 0x59e3a888e507ae 0x26144418a3512d9 0x23940b38961004e)) (q (w 0x30240a089170ea2 0x72e3aa898482cf 0x273212bc31f1939 0x336465b8d0d1aba) (w 0x3a543518fb3134e 0x239417e874707ae 0x260422f8097043e 0x72c0a0891702ce)))) (q (q (q (w 0x317451641cb8eba 0x254428f8961004e 0x260410f83d71d2a 0x72c22f809702ce) (w 0x190412e863c8397 0x55418a83e08567 0x15c4401838906fe 0x288402785cb0f36)) (q (w 0x2ad452f81490d92 0x1d2451689f30566 0x1e8c3aa8951087a 0x9c4b0812712da) (w 0xf5c74a86a30d3a 0x260410f8141122e 0x72c22f809702ce 0x1a8c6868570809f))) (q (q (w 0x25c10f8e95134e 0x13c4c2895908be 0x50448b81671302 0xe6c751412787ae) (w 0x25c0a08917024e 0x1c62027c04f130a 0x343448b41278892 0x3aac50a41498282)) (q (w 0x15c45e587ef0996 0x2aec1cd81490fba 0x3a843528d091606 0x25c74a86a312fa) (w 0xf5c0a0891712b2 0x59e1cd8b1c82ab 0xb2a0e5c3331135 0x3c9c1e3835f16b2))))))))) (q (q (q (q (q (q (q (q (w 0x2974464853100ba 0x3804020893f0a32 0x2b3414c87370df6 0x245c34d850d0f46) (w 0x261401389610282 0x13c496866f02aa 0x360412c42998d3a 0x56c54b85b70c22)) (q (w 0x1a8c34e8711062a 0x5240a08917009e 0x5544c2802712c2 0xe6e688895085a7) (w 0xccc0e78c9d127d 0x297446482d3111a 0x50448b869d0e22 0x9c4b0829912da))) (q (q (w 0x261214cc155130a 0x42604b81550212 0x1b240ec82770e79 0x64c4728a9f036a) (w 0x3a5434d82cb04ae 0x389c17988ad07ae 0x24b428680970532 0x4244b687a3009e)) (q (w 0x1dbc0aa89850d3a 0x50448b8f2d00fa 0x1c4444681cf127e 0x261401389610d3a) (w 0x23c2a6410982aa 0x2a92169c51f0b96 0x15c461381930eae 0x1d544a885c705a6)))) (q (q (q (w 0x3a543518a5d1192 0x9c4b0876107ae 0x389c17988ad0292 0x25c0a089170532) (w 0x4243b78155130a 0x335c200841e8213 0x1f740148805108e 0x280c2978531047a)) (q (w 0x42449f85190eea 0x261401389610292 0x50448b86a302aa 0x7d40b94109809e) (w 0x14342b687410eda 0x28d447241498cd6 0x25444b681558ea2 0x25c34d874f0292))) (q (q (w 0x261405a8141122e 0x1a74027892d0e96 0x2542027c1091302 0x50448b898502aa) (w 0x1d2c02787b512da 0x1d3c08489810d3a 0x260423881091302 0x158c3b6404f8212)) (q (w 0x194c03940978f6a 0x1ce4a08943124a 0x3242084c6d711e5 0x19120a0c653087a) (w 0x2f4a0a4c5b50b7e 0x3c220aac38118fe 0x1bb434941f580ea 0x26144df88fe8533))))) (q (q (q (q (w 0xffe742898c87af 0x103656d824710e1 0x23e047808b136d 0x743a6874f02e5) (w 0x14343da866b0ada 0xfc2728e5682e7 0x8fc34b442d985a 0x126c58b870f0e42)) (q (w 0x1812080ce570202 0x188c080803f0076 0x139c068858d1c02 0x1d2c2118427085a) (w 0x5cc2b6876d0a1a 0x1ed4335874f0e9a 0x14fc0668c968203 0x1ed43b6850d0202))) (q (q (w 0x3360b9856d0cd6 0x1b241b082fb0f11 0xec0a581451cae 0x1d3c0428da90c0a) (w 0x334195874b0e9a 0x34431184e30b66 0x19ac3b68173192e 0x36f43da850d0ada)) (q (w 0x395c410898481a3 0x16cc302803b166a 0x2d0430e8ecc8203 0x40400684df007e) (w 0xac7ae842f1936 0x2142d7816d0c46 0xc843a5874d0e9e 0x1db40b9832b0a1a)))) (q (q (q (w 0x3342b6866b0f6a 0x12fc7ae40cd81a2 0x143406880cd005e 0x355a066c66b0f6a) (w 0x3462b6874d0e9e 0x126a080ce5d06bd 0x5b6349869709c2 0x5c478e858d1a81)) (q (w 0x340477a83650e06 0x5ce1988b5b039a 0x1c320e6c1690d8d 0x10cc23d432b9366) (w 0x18242ae8c36885b 0x35a217ca91082e 0x21cc4ab443588d6 0x10de449891d11d6))) (q (q (w 0x11564b285b912e5 0x2e3422bcaad12f5 0x1d3c3a6808512fe 0x18340eb4469930a) (w 0x1d44042817311fe 0x11a43a787b90e9a 0x28dc4724085930a 0x21448b86d30ea2)) (q (w 0x5ce4bf897b130a 0x22344728ca112a1 0x1d340b941d78c1a 0x11a6006816c82e7) (w 0x2f608981150179 0x202c3e7840119ad 0x1d22235c7d30fc2 0x16ec5dd42b18562)))))) (q (q (q (q (q (w 0x11fc22882e688e3 0xb7223dc56108ee 0x16dc3044487835a 0xae445f44cb89de) (w 0x23c418088b88573 0x1c401f86be899b 0x14d226dc6710036 0xac2d744df99ae)) (q (w 0xa5440d402b805e 0x13ae3d98bb289c7 0x353a201c4031849 0x39540bf44ef8cca) (w 0x1fec2f5452d8476 0x3642b780208a6b 0x3a3c4cf40d581aa 0xcbc40d455d8932))) (q (q (w 0x15b6678860a8acb 0x3f0a2b8c2510505 0x68c70045818b72 0xc22f2cd970b97) (w 0x1dac3bd400f801e 0x17de19c87088bd7 0x51c700829703c9 0xce40b8867f1586)) (q (w 0xa742fb41e58036 0xa7437d81c88bef 0x19bc2868acd0a0e 0x17e653087828393) (w 0x6a658581a90d25 0x10ee4df843b0f01 0x1e3a302c66f1a9d 0x184e01d803d0202)))) (q (q (q (w 0x3e4077848f0061 0x1dea07cc2230436 0x3e435a86910f16 0xf1c1af836101de) (w 0x223453888e481df 0x1dd4484462d92a2 0x129c0878c528c5f 0x1dd42be857f047a)) (q (w 0x8c45646418ee2 0x194e36489be8c8b 0x14346f384e3030d 0x19c601587aa830f) (w 0x19ee1fe82470f55 0x2b2c322467f8ef6 0x1a06264867e8c8b 0x1e9c0b885350699))) (q (q (w 0xcbc0b88680869b 0x321c4e545358046 0x1a2e65f8e248d03 0xec41af826107e5) (w 0x197c16b81dc8d3b 0x23dc4828277180a 0x1a741f988f9113e 0x7765b587850712)) (q (w 0x23943228023130a 0x2b0c00885b30b1a 0x104271856f02e2 0xb5e19785dd0bc2) (w 0xe243bf8bed07e5 0x9dc130871e89c7 0xfcc5008eca8d47 0x1efc36489030d46))))) (q (q (q (q (w 0x216c27c84e30f06 0x17d44c5865f0faa 0x227c47b890515be 0x138e126890911f2) (w 0xd541ad810f18c5 0x61411586830d47 0x202c41387490062 0x1f8c01c854500f2)) (q (w 0x21c5088cdf01b2 0xe844df8cd9030b 0x138c1558bbf1b4a 0x1a74126857b03ba) (w 0x8c22f8985065e 0x163c5e2858d0c0e 0x2b0c00881710ade 0x2394322832f0076))) (q (q (w 0x15bc0b882d70b22 0x36940c289be83bb 0x26145df8cb70742 0x6162bd832f0556) (w 0x216c27c85430d01 0x262c32f87d5136a 0x23dc4828d690bea 0x242448588f9113e)) (q (w 0x48c1828185830a 0x273c2ae8a2489c7 0x1dc434d8067092e 0xd92033c99f0082) (w 0xb3406c8d0100b2 0x256c54089488a8b 0xcbc2a2805d00ce 0x163c5e2859109c6)))) (q (q (q (w 0x191447286070b1a 0x15bc0ee845f0046 0x3362033c17105ae 0x261456f81dd8c9a) (w 0x8c22f8067030a 0x163430388e50c8a 0xb5c2c78591178a 0x362033c56f02e2)) (q (w 0x258468280871232 0xcbc4c28951127e 0x15bc754806702e2 0x6163d9853480cf) (w 0x1f5469f88550a41 0x23e41d486d90d9a 0x18ec39a890511f6 0xb5e5b587850f02))) (q (q (w 0x2e640ce839d0989 0x252c4ae890b073b 0xb5c45c897912d6 0x19216bc1e9171a) (w 0xb1c23c87851a02 0xf640f482d7178e 0x3aa45c6832f016a 0x19c472802308be)) (q (w 0x18ec571828680cb 0x24f40e7895e850f 0x319223cc28705af 0x2834663809b021a) (w 0x256c4a4897708ce 0x18ec1d4847912d2 0x26e0f48b8d0f0a 0xcbc3c283891625))))))) (q (q (q (q (q (q (w 0x1ec4704826e88f3 0x26c3d88478898b 0x1c445c680b507b2 0x23940328ea9130a) (w 0x367c49c406580ce 0x368c298805b128a 0x1944c28b5f065e 0x81c536405b80ce)) (q (w 0x3abc28d885506be 0x2fcc49c87d50712 0x367c65e86cd0f7e 0xd0c75d8cd9196e) (w 0x16c2bd87430e8e 0x2d7c03388e5130a 0x16e4be864500ca 0x86c0d089c51e05))) (q (q (w 0x213c222409b978e 0x1f54614854b0c6a 0x23f4506852f0b7e 0x1a8a222ceaf11f2) (w 0x1f8c349880b040e 0x26fc5df8a110d92 0x336465b84450742 0x11162bd832f13c2)) (q (w 0x24e449e8a3911ed 0x1de44ea809b088a 0x261422f805b181a 0x1914472806700ca) (w 0x2b7c2df828680b7 0x19649c893d1292 0x2a442028cc3083d 0x1fa44218cfb1a42)))) (q (q (q (w 0x26e65b8cd91826 0x14bc20184ad083d 0x30bc04c84868807 0x256c3b884030a3a) (w 0x210c400809b114e 0x304c3f487ed136a 0x39f204cccb719b2 0x262c3ba87710a86)) (q (w 0x2644a789770bea 0x1944f08cd9196e 0x261402d83d908be 0x1914011832f016a) (w 0x16e754806711ca 0x1e9c1a680270ce1 0x3aa4011832f02e2 0x25241ce897680cb))) (q (q (w 0x7a44b488b712b6 0x18bc3ba891b00cf 0x211c201893c8133 0x15343538029173e) (w 0xa442384028137 0x26c1cec939069b 0x1dc464183790d4e 0x26415581e900ce)) (q (w 0x16d449e409b8696 0xe741a684039276 0x1dc464183790d4e 0xaac04c809b1236) (w 0x1a2a04dc1e90696 0x100c3ba87711916 0xd3601382b707b2 0x1dc408a8c8b1c49))))) (q (q (q (q (w 0xd3449c85310eea 0x7a415b83d91236 0x984310434d804e 0xfcc0a78080873b) (w 0x23fc1da835f073a 0xf64112809b069a 0x29d47234081804e 0x59414d81030012)) (q (w 0xed4452811707ea 0x1e94013832f13fa 0x19c30582d68137 0x1bec3cd85b311fe) (w 0x53c0b282950082 0x1e9438883f707ea 0x19e1ec80b5004e 0x45e0d881bb115d))) (q (q (w 0x1b430585310805 0x6c63f487f518ca 0x6c401281130ad9 0x24c08b87e910ae) (w 0x386c7068d3b033a 0xaac5c582db0356 0x130c38881e908be 0xeec1de804111fe)) (q (w 0x26c04c80670712 0xf6422f80650102 0x8c19780b5056e 0x239402d8ea9004e) (w 0x5ac33d40658c8a 0x1e84262826f0ef6 0x3aa4032818500cf 0x8c197805b004e)))) (q (q (q (w 0x196197806680b7 0x11d4033c7590ce9 0x3f0a040c561089a 0x2667d4898517be) (w 0x25bc4b882f11d65 0x1d647d480991156 0x12e425e84b30102 0x1d8416380790b5a)) (q (w 0x3aa403288e5065e 0x19fa040c02300b6 0x204011832f0ef2 0x9d436483d68103) (w 0x29d40c6809986be 0x11241f783f10316 0x1042aa826f08a2 0x1942b088e50c02))) (q (q (w 0x5ac011805b1d52 0xb1c05f82c502ca 0x2e1a032c081065e 0x2fc032892900ce) (w 0xcbc3b082c70192 0x20402d85610046 0x13ea032cea9098a 0x29d41c489c50eb2)) (q (w 0x1de412281a107e6 0x2d7c33f802713aa 0xcbc16280231a02 0x19e19782c700b6) (w 0x2062b085530be5 0xfbc1f88d010131 0xb1402086c30316 0x1d6417380811252)))))) (q (q (q (q (q (w 0x59416380c9017e 0x1940138b5f00ce 0x2394011832f0ec2 0x1d647be406580b6) (w 0x383c013898500cf 0x1943b087bd065e 0x16c73d85b3004e 0x32241198c588103)) (q (w 0xe841ff87711afe 0x23fc69685c50556 0x9344c28f7d12da 0x53c228844d0082) (w 0x1940b2802711ca 0x31423e409980b6 0x15843ac855505ce 0x2647078040818b))) (q (q (w 0x2046dd80c5089a 0x3aa419787610f7a 0x59402d802700ca 0xd7c10e8ede8103) (w 0x113402083b104d6 0x32473540998892 0x8747ed8e471dbe 0x9ac1af82130442)) (q (w 0x45e011832f0762 0x39ec02085030189 0x3160b28099022e 0x45e0b58ea90b61) (w 0x142423e80c9058d 0x9542b0832f022e 0xc40d082c4822f 0x1cec3298d4c829f)))) (q (q (q (w 0x142423d84bf1f36 0x29d47138985029e 0x10414a8e070192 0x45c2288449089a) (w 0x5940408255018a 0x2394011832f02d6 0x1943b0802700b6 0xd6c11886828103)) (q (w 0x134413874915d6 0x134c60d803900a2 0xe845df8cb719b2 0xe615589bf16d6) (w 0x134c000c0011835 0x2dac1d0803919b2 0x261447f82ab137e 0x1914062c0b500a3))) (q (q (w 0x9c02d854111ca 0x26425e84748193 0x95428480c9060a 0x32602d85610ec2) (w 0xbc06487bd0f55 0x1d840138023065e 0x262040c08100ca 0x191405a8051060a)) (q (w 0x9c02d854111ca 0x3aa41718afc8133 0x206040806580ca 0x142064cf0b1d6d) (w 0x45e2a080b50e06 0x241b285410189 0x16c4728645022e 0x1d54032802d0102))))) (q (q (q (q (w 0x362040c18d00b6 0x692062c1650146 0x19401780230102 0x19c2032c32f058a) (w 0x5c47548023065e 0x1e9c0284081830a 0x239432280b50102 0x14602d80650a82)) (q (w 0x32208bc561030d 0x3d6428040c98ec2 0xecc3c180410d92 0x26cc15083f30712) (w 0x19d44c28e770192 0x14404087a70056 0x3aa42b080230ec2 0x19408b818502e2))) (q (q (w 0x992015c32f00b6 0xb1c16280c1081e 0xac17380991d4a 0x45c0b880230ec2) (w 0x1d64197805b00ca 0x26fc47d402b80b6 0x1463c08b010522 0x14414889bf11f9)) (q (w 0x10f447340518f02 0x1962c6808280b7 0xa7437985670ccd 0x20644a8d150676) (w 0x2e8c2ca8a391965 0x16fc3a7874d0106 0x1d3c4a8874b130a 0x28fa04cc60f12da)))) (q (q (q (w 0xa742b58667003e 0x19b468a84f30676 0x1d2c3a688bc8183 0xa4c0608f328193) (w 0x1d3c04187510192 0x26142df874d0132 0x306604896d0e96 0x8fc39e87630e75)) (q (w 0x1acc417869318de 0x1d3c3a680831c2e 0x20a064c0c10132 0x45e3a7874d1c2e) (w 0x1b245d1874b07ad 0x1e5c1b3414f8192 0x2614347814f01fa 0x32459886c90e96))) (q (q (w 0x7f20a7c0990182 0x61633687410eca 0xb2c21488411dd1 0x614010810b0276) (w 0x23fc53b818f047e 0x53c74786971ebe 0x45c01786b30a1e 0x30406486f108b6)) (q (w 0x20c3a587510132 0x244204cc74f0e9a 0x1dc2060c9150292 0x45e43b80c9809e) (w 0x3df41c48e9116b5 0x1d3c3a8874d1c82 0x25b43a589850b7e 0x159c1988cdd12a2)))))))) (q (q (q (q (q (q (w 0x1d343a780830132 0x1d340418595044e 0xe2459d413b8e9e 0x22345b588ff1c42) (w 0x16fc70b829709b6 0x204464895112da 0x2e8c3a589850ea2 0x2642b38595022e)) (q (w 0x4ec3a7874d0106 0x385c79181ec8103 0xec40208389130a 0x42c47f83051c42) (w 0x165409d874b0102 0x45c3a7874d0106 0x20e51a89508103 0x194040874f1465))) (q (q (w 0xb7a032c74f0e9a 0x2612040c09105fe 0x1d2c734874b0f02 0x1d3c3a6860d12f6) (w 0x2663a58065130a 0x261208bc06512c1 0x30245d1874b0862 0x2bbc27280d08277)) (q (w 0x346335850d09ce 0x22b40a4c72d1259 0x74068814f911a 0x302409d8d150536) (w 0x380404c85631746 0x3cc2068c74d12f6 0xc843a880d1132a 0x52444640d18132)))) (q (q (q (w 0x18945d1874f12a2 0x26406687b501a2 0x229c67188a8819b 0x26143a780cd1142) (w 0x3360328ba30e96 0x25e3368335012d 0x1d3442e8c991119 0x25445d180650ea2)) (q (w 0x19ac3da86250e9e 0x25c06685630c56 0x19ac496809901a2 0x25c2b180cd0c56) (w 0x261204bc09901a2 0x1944b1874b1a0a 0x223c3a789530122 0x25c5d187b50c4a))) (q (q (w 0x25e3a6809901a2 0x26140328cff12c1 0x3ec43a789510e96 0x2665d1874b130a) (w 0xcc42368d1702e5 0x34604b893e819b 0x2544496860d1949 0x334032874f130a)) (q (w 0x3443a580970132 0xc4a066c74d12f6 0x2ee209dc0990ea2 0x1d2c4c285c9194a) (w 0x5263a78951125a 0x2640a4846d1159 0x25c49f806512c2 0x5ce67c89508293))))) (q (q (q (q (w 0x1d2c4c2874f0c1a 0x6160688ba300ca 0xcf40b885730ce1 0x2643dc8097030a) (w 0x6160a481d300ca 0x61e3a78a6312a1 0x3440c3814f1111 0x6140e980210276)) (q (w 0x1d3c5d18bb90292 0x230464c887c81a3 0x8409d80d1118a 0x2ee40a481d3030a) (w 0x25c0f48ba3019a 0x19ea066c74f00ca 0x1ee419e81711e9a 0x91c4bf807303ae))) (q (q (w 0x26143a885a50ef6 0x1d3c03280970e96 0x33468e83210f72 0xd02039c74d0132) (w 0x11b43a580850ea2 0xc8404b809900e6 0x347474a8749019a 0x25c0f48099019a)) (q (w 0x196032874f0e9a 0x253a039c5ef1111 0x8640184085868e 0x1d2c6698984812f) (w 0x261438588ff0a3e 0x45c4b68ba30e96 0x1963a7895100ca 0xc042de891311c1)))) (q (q (q (w 0xed42f540998e8a 0x93c47640cd8f42 0xb1a068cb8f116a 0x45e0d0831f14ea) (w 0x223209dc19f1f39 0x21c20a4c96d152e 0x255a0a7cadb0536 0xccc73241859092)) (q (w 0x62e6588600830f 0x276a0cec14b1ba1 0x114c7d441b185fe 0x1b644da41d78826) (w 0x14140e6804083d3 0x2c3c4ec41cd9d92 0x109c27e847e83db 0x80412282028427))) (q (q (w 0x70c04e83248403 0xc426b84230402 0x27600d83290426 0x11fa109c0a11241) (w 0x80401884270972 0xca404e8041038e 0x1eb40e5409d8036 0xba20e3c01b0666)) (q (w 0x86423441cb8672 0x8062d48adb0b2e 0x2b6c2cb86190cb5 0x1ec0e5421d8b52) (w 0x2e54275810a80f7 0x30ec2248d308397 0x36c2118c38844b 0x80441682251392)))))) (q (q (q (w 0x30e406d42258b52 0x1ad411240db9876 0x72c19c801b00f6 0x3c220e5c59709d6) (w 0x63c0fe42259872 0x1a5c53b87590ce6 0x41411284110eba 0xa5c19c89c9018a)) (q (w 0x8c62298af4844b 0x52c2aa875903ad 0x15520a5c0a3149e 0x34e40f58def017e) (w 0x52c02086011d96 0x89429e8c3b0462 0x2b6c2d48201052e 0x2e542758e370b56))) (w 0x5fc3390b2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18444782921879008325203193786586611736),(3,2804229396314603143186),(4,981874339568910491),(5,981891933634003099),(7,7527145383217088184475),(17,905329640121639065),(19,2089179),(20,224855228514332),(21,7416460412427028340857),(26,449219581772658368276835742474102397698069),(28,38386567878488322371502104),(33,13020446739),(39,15704498285),(40,8265123232007442129006),(41,118478899786353806414717006),(42,9150269673678358126647),(43,106663500800149),(44,117659959255191),(45,4464575984432985858089),(50,249),(51,8855405531567265669214),(53,46734747541533),(56,4706088541220902511881684694409369),(57,64683139668541158529245249),(58,873797844385112213),(59,9335011870834148286613),(61,65289853477495015019356313),(64,3210012722241680490521),(65,963840145755742263),(66,67707741969676176723214432),(70,4685725226541284319257),(71,26297014565956549695709207),(75,1058458074095050908),(76,299612622999764285873554006046),(77,77077913200373682459181209),(78,4706053882526875132482804658700441),(79,7121271975399778410646),(82,4706088536082561945644639861358728),(83,963823652678590489),(84,69521499633979594676437088),(85,1071984270166769703),(86,117658147291287),(87,963877534856052887),(89,1144046262184001718),(93,77379517465980482559918232),(94,274750365541539848),(95,2821370977903360705096154187627454625972822169),(96,1008923977160843328),(97,596757225156414555084433989785),(98,65289927228437564365152404),(99,1080990367828877417),(100,1917053),(101,2089298664070889296646320712728606),(102,140204712665275),(103,69521130654043427144712274),(104,1116992775226982457),(105,70125630596977421876273305),(106,68008866511834724789567636),(109,534855084593275339968483631240),(111,118206023737391),(113,15101239386),(114,9445818464107142906029),(115,127008626434143),(118,67103352950434543527174281),(119,1148557008972505247),(120,9335011870280768020538),(121,4685864840329158909977),(122,309521583996816490511754338359),(124,8670884048183659585691),(125,1067470223366881461),(127,8781505959233354866731),(128,113262248517802),(129,981891931754954907),(131,69520614145209362740338770),(132,1765473183786131486),(133,1144037462735388731),(136,67707741969673975685906452),(139,7158160958848528326809),(146,72544035543945052127821936),(147,70125667499479366492561603),(149,77077913394049358902075568),(151,8892393616748611903657),(152,59929222881357),(154,954831847996219416),(157,106115020169379),(159,64080152809053744592830486),(160,4169459613248527196233),(164,123155503628353),(167,633901773564544892999128514712),(168,69825498177561),(169,1499262),(170,563004383005417517),(171,53332622417945),(176,10625896596390231154716),(179,69825498456095),(182,8707921668563799654570),(185,963853889449926711),(191,1315105519970877477),(192,1144046262452437174),(193,468430991598862371),(194,1080981565830078559),(195,815246651652513940),(196,140754468823265),(197,76775054691296551969972394),(199,126456052408487),(200,6863008549511939538966),(202,1053937981793280162),(203,126452360945775),(206,122608902725799),(211,113262651236539),(212,1071985916011389090),(215,46733808017433),(216,3800308532600990146585),(219,508963939410108451),(220,58829375463459),(222,1144041313979023542),(223,5841571669986556092340422500909080),(227,554662427453327857620876599449),(228,77380661380305077797396649),(229,344405636930764384443858073430476778053691),(230,5192893617573557325512256091717806),(231,563011532180070424),(234,9372026984762097361070),(237,4464440851153048338457),(238,529894558579941685179160387615),(241,12027664488512367419461),(242,42539859942132911920619180518236561561),(243,7527100343922078220436),(244,14462819373070820950046),(246,77380661366799778084012219),(249,255045572585883996806231343122),(250,7158151941202839290006),(251,31132533399492327435911186),(252,1787985683558973458),(256,1139540463869141155),(261,436899197472923673),(262,864791192536834135),(263,7084306412612870471737),(264,61662338058802992224895112),(265,65289410674559257953951897),(270,1139527816263786652),(271,126457259958377),(275,959378883769442473),(278,9408924974309583626430),(279,737844302235972945069583220773),(280,1058464123825193155),(281,562984042241605677),(283,508967238012370989),(296,69826572066863),(299,117110270763161),(300,33852911673072115048087580),(305,100064081485887),(308,572019281593327689),(309,12550791322),(310,15101173850),(312,105561639993399),(316,4169256928723025199151),(323,38388006895683748881481752),(325,1053945128685944986),(326,139654084771951),(332,1085497268340842666),(344,53881573171235),(345,468430992672604207),(346,1468225710895726663),(348,46733338255411),(349,46734747738185),(356,34155991790794803000041513),(361,50033617788953),(362,100067638526034),(368,8265105220905453994070),(369,138553499222189),(373,7896044216645155479575),(374,117661972283475),(376,9372026982012914884704),(377,1135035760232996921),(378,382836208453320729),(380,633898146676459634463287673025),(381,1144019870952112191),(387,292766964684890131),(388,105565196853305),(389,29017724957496355705962526),(390,69824827506719),(392,34155991619637124090069017),(403,481942341645951023),(405,628946084324756703352515575995),(411,9445881507352281481375),(415,1144046262452748502),(416,12215287859),(417,1008923978503028819),(418,105561236906039),(425,1053968768857178194),(428,38388006895683750425436224),(430,1080992568865448047),(440,279807093823562058353214734354),(441,29017208394613598349262876),(442,1085491219550183601),(445,105565196886077),(455,139644487065691),(456,8634112159975964926046),(458,105565331071033),(461,117654254477382),(462,131953275003048),(463,140204713017569),(465,69825901060143),(470,34156250045203587925491742),(475,2089050),(479,1058448729051619482),(481,105565600006207),(482,1032282),(484,954864288220274840),(485,1144028117624897718),(486,633902378027445689815859151030),(487,1144019871287689398),(488,1153060608935805085),(489,12148048029),(493,572025878663061569),(494,34156213156237183216525375),(517,445903097790259253),(518,633901773416970940409452101784),(525,572019281996030043),(528,3578961115064979136539),(532,109964384469141),(534,8560262138234817019975),(535,70125667436365192383619157),(538,534850852836411352306643288212),(539,72543445248132492385189947),(540,572004986935435337),(541,8265105215406218264635),(544,12175328522440708546626),(551,1751961284318208030),(554,8855446081552406937695),(555,126452360945758),(556,106115020202153),(558,2089046),(560,2089062),(561,140754468823130),(563,51683154108442),(565,15121631797828659573042212750714118162),(567,72544183262028224250503240),(568,53332421386271),(569,69520614190264056617959496),(577,32342123319906909152313362),(585,963886880972554260),(590,20771155060631098384263099481607036952),(593,11544002637),(594,1486237360290619461),(596,4464485897595689050132),(599,8892389116999288594608),(600,13624737989),(602,299615645461905294383687155767),(603,14647178710371409477650),(605,5192925804921273150664215358734510),(611,139104396075201),(612,16980517089),(613,62128917274703),(614,9371765736944067092537),(616,807175292772413391745388707906),(618,1139541563380555949),(620,8781708593723964350546),(622,136355549610089),(623,698225688355666536243392888860),(629,1139539913442238657),(630,8389042221),(631,77380144857966264375058601),(632,1761334),(643,8892402623947866644649),(648,8892344063958369771673),(649,136350717059177),(658,218259165700130),(660,120895902762751938202714130),(662,4021836106215918444572),(665,97926127704614449493590036),(668,136355549347945),(673,68725315903517),(675,3210107306630955065382),(676,562999986703933466),(680,84023812842954239150112792),(685,7379562404181669642273),(690,8892344059559182467225),(696,91883048272648485057429544),(704,8855491124145750286427),(707,117653247672342),(722,16980385964),(734,4464607518427409997865),(736,38387859348753308000378921),(739,56630956449871),(741,1013427026294808741),(744,1892438),(747,4686017986905946644521),(748,436900846606368845),(751,572010485097439291),(754,1013427026294808729),(755,314474552489445781036144640044),(757,140754468454587),(759,508960089106292761),(762,69824827531343),(763,8892235973167320187033),(764,9445602257235134636142),(765,1144037465621479638),(766,1062978718232731742),(767,8892389092256921264297),(769,17181941965),(770,77380144857966262361792681),(777,1144019871019122847),(778,72846451614928575923609761),(779,51683154124826),(781,9371630605863555416129),(782,1144028117692047542),(783,9298167931629284532393),(790,963870386016632902),(797,8523595823),(800,4612190479866078650450),(803,9445818439364909588640),(813,102815948365978),(830,69826572410959),(831,77380587588807590004719776),(834,1085498367852109997),(837,269897225837078319403329077300),(849,85232590976020240381853719),(858,139104127639708),(860,139104396091548),(862,441400597942820917),(864,1139541010806120617),(865,1153060608935239829),(867,9445602263283522601119),(869,596756921522908011636685324451),(871,382836758209134611),(879,8892393620595224207441),(880,1067470222628659369),(885,33854018603831621241389086),(892,1085480772847411358),(896,1062978720179380399),(897,106115422830751),(898,1080994215650304169),(899,64685353606639510147022906),(901,572010485097390135),(913,140204713058539),(914,70126220906305177406480579),(915,579425459516212020876564824150),(917,56630956286002),(919,963875885857292440),(920,72846082666531905810735257),(921,1062954527165358244),(922,8264979114616651776094),(947,129205166956698),(948,4686036006804967399483),(955,123153825914971),(966,572019281995980887),(967,9371810783389459792042),(970,129758144356522),(980,1144045712696983711),(983,109959283810407),(991,69826572542014),(994,34155733495827230531747865),(995,213859441066002),(996,46734747541529),(997,216058464321554),(998,22971951976621062603735068),(999,218257487577106),(1000,72542670475876948256293024),(1001,220457182003228),(1002,224855362748446),(1003,69826572173359),(1005,3252489),(1006,213310356422684),(1007,4686036003505828175902),(1008,217708402933788),(1009,220457316237342),(1010,222656205258780),(1011,3186967),(1012,213860246470686),(1013,1013423178809458849),(1014,217708537167902),(1016,3219733),(1017,69825901322319),(1019,3219749),(1022,1541641414099589639752234892959762),(1023,3219755),(1025,23576045938027306682605586),(1027,3219739),(1028,8855473100950074122326),(1030,4685896363877215911983),(1031,14757800630218742456355),(1033,3318049),(1035,3219787),(1036,3252517),(1037,8892344059559383793817),(1038,981887535252062372),(1039,3252519),(1041,1139543209829400752),(1046,8855500134100294574284),(1051,3219773),(1052,22971952030670855738851356),(1054,495453140528062499),(1058,123159731503158),(1062,3252551),(1064,4169256927623446454313),(1065,9371900854832250650687),(1068,14352008288843187314722),(1071,76775423657683429792481378),(1073,69826572148783),(1074,572015983461146715),(1075,38388006967746843094941741),(1076,963886880704323638),(1084,76171182144862936817533125),(1085,756688308402659385),(1099,9371999958216127406176),(1102,508965588745117734),(1105,38388006810105460424171564),(1119,5704671252),(1128,9445602264932588757152),(1130,959379434129350727),(1155,9445872493555957014681),(1158,8486484128450994774111),(1161,119989688071935325381255209),(1187,8855473088860211109982),(1190,8523620383),(1196,69825901109295),(1203,69826572197935),(1219,69824827367455),(1221,68725315903565),(1224,46734747344921),(1225,3800475174583698645014),(1227,628946083771255289301821489264),(1228,8892344059559786389657),(1232,69825095802911),(1233,596759038729724008855957414057),(1234,136355549855849),(1236,572023676820955167),(1237,864791195288543289),(1238,1116998272919437369),(1241,129758144192687),(1242,215509513912350),(1243,2877989338365145890834),(1244,31132717844420014532444178),(1246,68726725025845),(1247,69826370822199),(1248,968391031027835033),(1249,210472778704296257388619669522),(1252,968391031027605652),(1253,216059135492124),(1254,2878034374362090684444),(1256,140203773485214),(1257,382838957366747161),(1259,1085497268340482223),(1260,9445881514501254660270),(1262,842272647731691668),(1263,8892344065607301841080),(1266,140201558532283),(1267,1892406),(1268,1076469725167837367),(1269,1085496718316355754),(1270,132507192058014),(1271,72846488539946319787458718),(1272,140204713017537),(1275,2398355985198288879658),(1276,9445818439364506886304),(1277,69825498669118),(1278,140200686084250),(1280,1941629),(1282,391859901389250585),(1285,69826572378191),(1286,69824827506767),(1287,16980287578),(1288,8523472958),(1289,9371950397727291392174),(1291,69826572509246),(1293,69825498570784),(1294,113262516822174),(1295,69825498636350),(1297,252231819259576340),(1299,53332421566490),(1300,8892199942721839112352),(1304,23576414949485369715179550),(1307,69826370871351),(1308,572010484828954679),(1309,53332421566496),(1312,140754468872353),(1313,77380144799411770624311449),(1319,7121298993149453263001),(1321,130307833209004),(1322,139104396091605),(1323,140204713058517),(1324,139104395894977),(1325,463918596079820822),(1326,8389140533),(1327,463922444504809545),(1329,47834460495897),(1330,544971292999589924),(1332,69826572574774),(1337,30830043577578349324943378),(1338,873797844385079445),(1339,1062978718233215141),(1341,67707741969673975686668344),(1342,572015983528304678),(1343,292766415130648598),(1344,5839167508),(1345,69826371133527),(1350,69826572542046),(1351,53332421566544),(1352,5839167556),(1353,17114677347),(1354,423386199232012313),(1356,279805884750127966435708051464),(1357,16980385882),(1358,62128917299273),(1360,3136198723250170396697),(1362,74961259993873605262114980),(1364,1040442578087477443),(1365,508965588745117766),(1366,69826572509278),(1367,8389091381),(1368,423388398590812185),(1369,8389533803),(1371,255041945107354301976484962354),(1373,69826370871355),(1380,102266796671027),(1381,100063678767145),(1383,441402796966109239),(1385,292766415130648614),(1388,572010485097439257),(1389,16980287660),(1391,69824827285535),(1393,68725987065885),(1394,463922444504735766),(1395,864793395251372126),(1396,864793395251372142),(1398,167680758104094),(1403,100066833408057),(1404,123156108107928),(1405,71637414930178279128506504),(1406,918840439003775129),(1407,129205368479907),(1408,69826371133531),(1411,855786745685713044),(1413,12080996517),(1414,38552297428851324730076458739156008982),(1415,129205368479919),(1420,69825095983174),(1421,873802793865199775),(1423,69825498374175),(1424,499930348655099951),(1425,8389042205),(1426,10805321808),(1427,1067481766225600674),(1428,1071986469458534605),(1429,129205368479917),(1430,132507057873052),(1431,1058458075168858268),(1432,132507192090782),(1433,963886874597425235),(1434,14966808735),(1435,77379554418017075342016686),(1441,9445602261634255134873),(1449,100617462063273),(1456,118761551593629),(1459,1157557611157856458),(1461,69825297080375),(1462,1004420376862851223),(1463,8855491099960185708638),(1465,1085498367852232860),(1466,8892402629444485013660),(1467,4464440855001540362265),(1468,819747501359702073),(1469,423386198426705945),(1470,117110337872029),(1471,815246101829664925),(1474,4611978784842518552624),(1476,1085496716369977517),(1477,279255616248537126),(1480,105565599555647),(1482,1148557008972718273),(1483,32039412254177979615526942),(1484,423388398255300637),(1486,123159933796447),(1487,279803768797897737309371170839),(1490,1765463286167887918),(1491,153387106943006),(1493,100062135468091),(1494,1270046982970499095),(1496,53881573171253),(1497,140754468823253),(1499,38386272807148185243189276),(1502,58830784970802),(1503,571989592027619350),(1505,1765463285496799278),(1506,8892344075503443386521),(1508,954852741670437013),(1511,53332622811209),(1515,58829979541554),(1516,92367097372725),(1517,109962438058089),(1518,1761382),(1520,69825297129531),(1521,4611978783192714027033),(1523,213860716535842),(1524,50033483751449),(1525,572019281995718711),(1528,8855473106448706035808),(1531,21103583724320458166969515725975396370),(1535,31434764786843090300485657),(1538,51682885672982),(1543,8855491103255029473344),(1544,131957099847791),(1545,8523620431),(1547,9371954898027645567102),(1548,5704687635),(1549,18444782921879008325203193786251018258),(1550,594281344819634415148780257416),(1551,102266125508775),(1553,1067481767097942170),(1556,51682885541955),(1562,815247751231381667),(1563,51682885673030),(1564,968380583385440407),(1565,959373384130699413),(1567,4612194985665400275021),(1569,10256777031044749778965),(1570,69825901289551),(1576,1499222),(1577,4132561623149539852316),(1579,77380144848956864553558189),(1580,38386973783413639350566940),(1581,51682885148691),(1582,139653682085999),(1583,283757564930498568),(1586,23576414872910430543773720),(1587,1499238),(1590,140200283332781),(1591,123159329726664),(1592,4686035998008270086172),(1593,6107603012),(1596,495453140527947811),(1597,113262651236535),(1599,68723503636517),(1600,68727060570157),(1601,68727060521005),(1604,8389091357),(1605,8389533773),(1606,4612194968070194053150),(1608,4058752127208505663558),(1609,382851052867067929),(1610,31133049908326391303356434),(1614,117110337872025),(1617,1139543212849717450),(1627,571987942693027887),(1629,508960090314432585),(1630,69826572460111),(1634,279807698175818430521299845167),(1635,6107602964),(1636,4464494904794943995929),(1637,69825498406943),(1639,932356736383549611),(1640,842224813472366655),(1641,842242955816951890),(1642,68727060471853),(1643,85232627959588627222331413),(1644,571987942693027871),(1647,38386936952997878155296798),(1648,391848905400557599),(1651,9372022455321329320094),(1654,3578961118364319547421),(1655,4169459613248728408112),(1657,53881774465043),(1658,106115020169364),(1662,53332421566486),(1663,69825095983166),(1664,11476992165),(1666,69825095983126),(1670,8389140509),(1673,463924094040727625),(1677,7121298996997744017558),(1678,139103993340097),(1681,10847144907794861588519),(1682,544968543952085028),(1686,139650460467310),(1690,69826371084375),(1694,53332622712861),(1697,4132561623149070090268),(1703,77380144857966264442167465),(1704,106115154485396),(1707,574473699433001613256558190728),(1710,490928097672495149),(1711,572019282264203323),(1714,69825901084719),(1716,69826572116015),(1719,562985691307679776),(1720,423386199232077855),(1723,572013783632502857),(1724,8892344059559786487977),(1725,572019282062999599),(1726,572010485097439287),(1727,59929893904416),(1731,117110136406169),(1732,1071986469458370723),(1734,99517144998041),(1738,815244452293714068),(1740,69825901371471),(1742,6644473876),(1743,572019282264465495),(1744,69825498669136),(1745,12349513749),(1746,571989592027619366),(1761,4464575970687882510377),(1763,1058459173740961950),(1766,314470623812604961912840142878),(1767,101167217877161),(1769,70126220762172394527023240),(1770,31132533394994226776055830),(1771,864788446912536744),(1775,140201558548671),(1780,8634112153374935605300),(1786,76774685706855687044186206),(1787,64683730027401910205997096),(1789,8707921659766498492578),(1791,1008923976490016827),(1792,15101239468),(1794,1139541563380416668),(1796,106115020071065),(1801,130304276013204),(1802,1153060604975882388),(1804,9335137999664885350570),(1809,31132976175410885589000222),(1810,32946032777861764011687964),(1811,126455112474729),(1812,8855491103258720591966),(1813,38387527320874626991898654),(1816,572025879736836155),(1817,101167217844387),(1818,1085497818096607445),(1820,864791194214801465),(1823,47834460635158),(1827,6789217065226944659604),(1836,1080992568865447998),(1837,106115422937242),(1841,8855446054064213532768),(1844,139654083764327),(1845,8560212598639050645640),(1846,140754468872365),(1847,72846303896839356083912840),(1850,1144046253660446807),(1855,32946217245302501107204124),(1857,1144046262788341919),(1859,113262651203738),(1862,1035932929870848162),(1863,1062978718233223341),(1865,123159664648287),(1866,15705358435),(1868,8486511197879192567903),(1869,9372081019710214209631),(1870,130306356609221),(1871,495453140528324675),(1872,128658296529007),(1876,117110941851801),(1878,8634112172071532355688),(1880,106115154485412),(1882,4464621031426389106729),(1886,153824911901540238392472745097629421240338),(1888,130304477405357),(1891,1144037463138140328),(1893,129758144225455),(1895,138554573144173),(1896,105564391481393),(1898,12885925941),(1900,8707921651519490203812),(1902,508965588677615657),(1903,986394983572717723),(1906,99517144965268),(1908,959373385405841557),(1909,100067638714425),(1910,106663500767381),(1916,594281949503941168048057942112),(1918,100065759666233),(1923,2064492),(1924,873787398487720084),(1926,16913006645),(1928,12349513885),(1929,74960485185585962558881940),(1931,16913006651),(1933,8707678451092096893097),(1934,116558635663509),(1935,117656267792479),(1939,12886425725),(1943,12886376573),(1944,16913006772),(1945,8634112159975696490590),(1952,69521499633979590984949856),(1954,2804229396314603225116),(1955,128658296528990),(1956,12214296627),(1958,9445746381770133414041),(1959,70730425552676714456277098),(1961,1058448727910678691),(1963,72846488553453819128053921),(1968,529896976431738580013463830676),(1970,77379517465980482560008347),(1971,819738701374087250),(1972,8707921645471974891683),(1980,9371981919625543467102),(1981,8855274894737781014583),(1982,8855473085561676226654),(1985,569517102687011803016435777592),(1990,1058448727709048926),(1991,8892344059559182409888),(1992,100617462030500),(1993,8265105217605241397306),(1994,67707741942622137526788159),(1995,8707921654817957978276),(1996,8855274923878597517424),(1998,106115020169380),(2003,76775275912596254239293566),(2005,12483272769),(2006,8707921675710759395486),(2012,8486367065098930667583),(2014,1144042963649167542),(2015,544969643463712790),(2020,6715371508047794724962),(2026,105565331120222),(2028,9445818439365110915232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52e2ac81cb11fd 0x20b40c580ed08ed 0x108c22482311392 0xfa406c40ed8ab2) (w 0x30ec61c835f07de 0x165c100821b01da 0x13ac0a58adb0b52 0x2ecc2ac8779172a)) (q (w 0x12543ac832a81b3 0x86c74784d502da 0x23f40788a9c81db 0x305c7cc810b11ea) (w 0x16a42cb80ed017e 0x15643bc80d915b6 0x2fe5d98b9509d6 0x25cc4b28b011339))) (q (q (w 0x3b6369890c81b3 0x2542078cb951309 0x3a4a0a0c6d30282 0x25ec496814109d6) (w 0x25aa0a0ca59017e 0x263c4ae8d130b2e 0x25fc0a08979126e 0x2e542758a59017e)) (q (w 0x506580896c817f 0x52e495841b125d 0x1fcc0ab86e91399 0x259406c8bcf02a2) (w 0x25cc449898908aa 0x9a40a540d99266 0x2b6c11580d912c2 0x2e5405f80f10b2e)))) (q (q (q (w 0x13ac4b68a5909d6 0xfa403b82c6817f 0x2b6c10d8b2b103a 0x75206ccbb30b2e) (w 0x296434986971d96 0xb0c1f940f1972a 0x5d40208f9704ce 0x1a4c34b8e8309c2)) (q (w 0x1b2402889848297 0x35442cb80d90d26 0x2b6c75480f10296 0x29642758b950b56) (w 0x3b422a40f1817e 0x26147be805117e2 0x2b6c07882411d62 0x2e542758a590b2e))) (q (q (w 0x2ecc3bc80bf01b2 0x2fe3958ab680a3 0x25ca06cc0631385 0x1cc49340ed830a) (w 0x3c60e18f5280e7 0x52e4d0863b1369 0x5e20b6c51f12a1 0xde45db411d823a)) (q (w 0x61652e88d882eb 0x436023810d01d5 0x62e61b840b151d 0x52c2bf880701d5) (w 0x1cc2075c5c9141a 0x70e02085050bc6 0x72e3498dd70e79 0x219a022c04505b5))))) (q (q (q (q (w 0x1fcc3f441d584fe 0xa747a641d79342 0x141463d89de83d7 0x2d0a112c31b0a16) (w 0x1eec3e842458672 0x5c418f83af07ee 0x93618b8bfe848f 0x8420afc15f07c9)) (q (w 0x27e409e816f143a 0x141428587bb1af2 0xf7c09483e48423 0x42638b81090253) (w 0x93e0dd839305b1 0x3d1212ac23d1a85 0x21ec10742658006 0x99e403810c841f))) (q (q (w 0x39fa137c74309b1 0x18243b8877518e2 0x4f44f6427595c6 0xa741fa89f91a9e) (w 0x9fe4a68286827b 0xa1e4a68c131461 0x2732148c6ed0e75 0x3012149ca0d1316)) (q (w 0xb0e04a82db026e 0xb5e1c08c7f0579 0x206a16dc1151071 0x59410942e7853a) (w 0x1ee2b4807b013a 0x2760118569038d 0x89a0e3c8631919 0x92452942138b3e)))) (q (q (q (w 0x9263d98d1d0ef6 0xfd2174cf1d1cb5 0x3a17fc29d065a 0x3e4020848d199e) (w 0x32da007c2210436 0x2244dc40f98546 0x1d22182cbbf011a 0x6ac07f43138a46)) (q (w 0xdbc5698b8506aa 0x3c7416540ff8556 0x3fe1c580fe8643 0x69210ec5ab0439) (w 0x69616582c7065a 0x21ac1c280250d55 0x3592192c23d106a 0x2245fb4329874e))) (q (q (w 0xcc627a8c3e8657 0x1cea029c6d500a5 0xcee348833598de 0x110a19ec25b1461) (w 0xd1e31f86430c4e 0x1f3a1a6cd230d45 0x264c2a743558552 0xd9e2598b7286b7)) (q (w 0xdbe1af821b15b5 0x77a1bcc07d1dc9 0x401c41df8cbe 0x306a000ca110556) (w 0xe629888bf0a3a 0x1fa4621825d05bd 0x124022425d8fce 0x1b408a8cec808b)))))) (q (q (q (q (q (w 0x12612e87f5008a 0xc4a036cd7f0ee1 0x40212ecc950552 0x1a5c349878f09c2) (w 0x34d44a842df9366 0x3840b6857e8627 0xe2e3f9814a870b 0x339a1c9cb290061)) (q (w 0x32ec49643bb93a2 0x13dc2ad43bd92a2 0x6521ebc6090c16 0x1e8c0f6418d831a) (w 0x1a4c0078690832b 0xf96032898083db 0x276411686151fb1 0x15da1f7c7a30dde))) (q (q (w 0x5bc3118e0103d6 0xa740958b2d0d66 0x1e8c3cc87550392 0x1941f78ddf0a0a) (w 0x1d2431c85868257 0x15dc06a80870322 0x48456480d105da 0xfac78886231c02)) (q (w 0x1cfc0728b2d07ce 0x1d5c3be86770e6e 0x1e8c3cc83b50eaa 0x25ec6ef85050dde) (w 0x19409583ef0ea6 0x22b415581b081a3 0xe2447f888d11ca 0x2f1409583b50eae)))) (q (q (q (w 0x1e643a9897b01a2 0xd9c2d740d187de 0x260a06ac6ef004e 0x365405a813f039e) (w 0x72c04380b103e2 0x1a34784873d0e6e 0x9c4b08711092a 0x4843aa803f007a)) (q (w 0x35408d83650ece 0x132437786851c02 0x1e8c0688757079a 0x2542058c5050bd2) (w 0x23ba05fc2a3017e 0x26b446480bf030a 0x3b945bf412b80ca 0x19409085770256))) (q (q (w 0x290c2238f608257 0x1d9c05884e90256 0x48408f811b0c46 0x9c4b08e0101aa) (w 0x1414261803d0eaa 0x17a41e686850992 0x1bbc06887570f46 0x23b402a891e8163)) (q (w 0xf9202ac0651c72 0x3c5a06ac8e5068a 0x23fc3d180d10312 0x11841c480b113ca) (w 0x4ae3d181888163 0x276417e80ff11fd 0x2c40ca88e50f46 0x260c1f286ef0eae))))) (q (q (q (q (w 0x2c606889170256 0x9bc3ba834f0e91 0x1bbc01389610afe 0x1d540138983173a) (w 0x9c4b0816d0162 0x2cb2068c8ff0eaa 0x27f40d281ed0232 0x1bbc34283b515fe)) (q (w 0x466058896c81ff 0x297c2e382590c11 0x2b8c276857d094e 0x25ec4c189510ee2) (w 0x2324013896102da 0xed407f822d0b66 0x34438887550ea6 0x1c8c78340d18232))) (q (q (w 0x147c2be40ff8d36 0x25845ce89510233 0x1bbc3488481004e 0x9e3aa80ff0162) (w 0x19da058c0651349 0x19433a40ff80ca 0x4fe03286728257 0x15e20c2c0650ebd)) (q (w 0x1943e0419180ca 0x6c603287bc832b 0x1f0a0e5c0650ae9 0x1944ba41f180ca) (w 0x9660328348845b 0x144a137c0651549 0x19426e434580ca 0xd9e0328f128693)))) (q (q (q (w 0x692032c0650a71 0x223a03ac03100ea 0x2ab44c643cd8606 0x194431f43e79336) (w 0x1b9c3748ba687d7 0x195c21e8c910aa2 0xfc62c5896087df 0xf92116ce630459)) (q (w 0x9c4c243ff9dd6 0x5fe11d817e8807 0x79a007c223001d 0x1e8448341e7865a) (w 0x49e2ab8126880b 0x72219bc7a7066d 0x195416441c98f4a 0x30e33480c28593))) (q (q (w 0x932207c7030c25 0x1de4206424d8cc2 0x5d61bb8174881b 0x792116c22d1df1) (w 0xcb409e41e58ad2 0x3e617b80f8827b 0x2582208c7110161 0x12644b044138922)) (q (w 0x107e2f689608837 0x2582218c49712c1 0x176c4b044458b26 0x11362ee8960888f) (w 0x2582228c5e112c1 0x166c4b044538be2 0x3f607e896088ab 0x258207bc0f712c1))))))) (q (q (q (q (q (q (w 0x16744b044618b12 0x11b62cc896088d3 0x258223ac59512c1 0x3b7c4b044778b0a) (w 0x11ee2bd85fa88f3 0x126a082c57b0209 0x15ec24f447f8af6 0x12362bd84a0890f)) (q (w 0x22081c57b0205 0x15ec00540098af6 0x12462bd85ac8017 0x180a24bc57b0b5d) (w 0x36240f644998f42 0x10362d0840c83db 0x4f21acc5bf06b1 0x15c4144413d8cca))) (q (q (w 0x62e2da818a8513 0x126e38d84ab0e39 0x1ff224fc0950131 0x6dc3ea44a198b6) (w 0x110c425884f0f96 0x5160a281048887 0x10225fc7b10ef5 0x103a20fc453083e)) (q (w 0x632229c03b031a 0x29d20c6c36504d6 0xc2261c1030012 0x16e413a44c588aa) (w 0x1a8434f87dc89a7 0x136678e818c89af 0x1e3a262c4690989 0xd82147c23f051e)))) (q (q (q (w 0x40c02b44db81fa 0x13760b489ec80af 0x11f623e84e51aad 0x138613684450061) (w 0x2a6a158c2b110b1 0x16fc54e44e3998e 0x140c4f7807089cb 0x139e337829d007e)) (q (w 0x147426785c50885 0x1d24556851b0a2e 0x110e36986510c7a 0xa22275c5b904fd) (w 0x1c7411b825115da 0x8de2e285c30efe 0xfd2279c4310d21 0x19bc57d44f5834e))) (q (q (w 0x1ec412244fb8036 0x1822122c29d0d72 0x26d227ec7810dbe 0xc2280c5f515be) (w 0x1a44342850b8826 0x32246328d7e8a27 0x1dc411e83250d56 0x14763ea886f0fd2)) (q (w 0x30e061803d09cd 0x13ca273c50b0d21 0x7a43c044f38dfe 0x7a2290cd69163e) (w 0x2c6c02041e98db6 0x1a44218841b034e 0x1752291c7011b12 0x21841418033006e))))) (q (q (q (q (w 0x2e943c140339056 0x7da141cd690f02 0x20f431f863d0376 0x7de41e81f90377) (w 0x3a3c0d3846106c5 0x1a420fcc7950436 0x268c34843638836 0xd8c5ba84788a6b)) (q (w 0x136c020453981ee 0x136e2798701034e 0x1a5a0f6c1ed06c1 0x38cc77445458826) (w 0x7f4337801e8a97 0x3d5c1fe41fb83f6 0x7f6270829b0d66 0x2aa2246c4b30919))) (q (q (w 0x16ec4da454d8846 0x154609b8d708a9f 0x8122a9c4530205 0x83a102c01f027e) (w 0xb1403f80310346 0x3541778257058e 0xc5444640d587ca 0x16a406a4315922e)) (q (w 0x156e5988e1881ab 0x17fc137807706cd 0x63c0ff455d95b6 0x225c574418f827e) (w 0x15864c282fb13f6 0x158e4fd8cff129d 0xe5c3df4567930a 0x255446f89570ad7)))) (q (q (q (w 0x15be2e48e288adb 0x15b221bc4371209 0x2c9c20745718ade 0x3461181030076) (w 0xee6af88f8801b 0x1e022b9cb910ac5 0x2aea2bacbe1181e 0x24522bbc8fd05e2)) (q (w 0xe422bccc0f1602 0x344c4bd457b8b72 0x15fe4b6892d12a2 0x15c64c285710af1) (w 0x192c32483350829 0x3ba4137866503fe 0x168410e828f00ee 0x2572147ca5515b6))) (q (q (w 0x41a19ac5b50b72 0x25b419a82e10a3e 0x14fc147872e8af3 0x15e42b88191003e) (w 0xd9a2b8c5a1141e 0x14f41b3c2cb0346 0x15c656d85710af3 0x16e4178827111c5)) (q (w 0x238a138c9851c52 0x25e448a8897146e 0x161e30d89228b0b 0xa3c2c2838f1e66) (w 0x16845078271003e 0x9c43ac856084e3 0xd9c2d08a0f0ae2 0x9c656d857915b6)))))) (q (q (q (q (q (w 0x9c2147c75b0afd 0x9c4507828f0eba 0xcd430b42718b42 0xe242b1897912ba) (w 0xa3e4ee8b0701c2 0xa3c2b0c2fb0acd 0xb2c2a989dc851f 0xbec4fd89848aa7)) (q (w 0x2704215855312da 0x9c403e8257051e 0x16ac56d8a0f0b42 0xf1c08142718b52) (w 0x7fc11f836506be 0x1d4c137813f03a2 0x87463680771dd2 0x295c2d58adb141e))) (q (q (w 0x16d403980c0847f 0x8fc21b808507ae 0x295c2d0801f141e 0x25b42f7897e80e7) (w 0x16844468917125a 0xe6a11fc27114ae 0x40c24684e90866 0x27941e387910f26)) (q (w 0xa3e4ee8b071c2a 0x4947c18cbb08e5 0x3544b6828f0ea6 0x168428a85ab141e) (w 0x2b6c0c382570b52 0x9c452b823f00fa 0x371a11fc2710eaa 0x2cc45b98e05092a)))) (q (q (q (w 0xf3c005814c84e3 0x9c40bc855d015e 0x2b6c2d58bb303e2 0x2e2d08a0f08f6) (w 0x1054240811905c1 0xcd4005875b08b6 0xf42148a0f12da 0x1adc1008ee904e2)) (q (w 0x16ac5d985a103e2 0x27ec2c3400b95b6 0x157417d896d071e 0x16845d981f1141e) (w 0x2be3ae823f007b 0xb2a005c23f0016 0x14fc2588e8f14ee 0x2b6c35b85a10322))) (q (q (w 0x2e11f800b015e 0x1874081847f0ab5 0x2cac10d89dd081e 0x12c453b8d86815f) (w 0x95c05785611382 0x16840f8800b00fa 0x2ecc2d485ab141e 0x2e56d823f0d6e)) (q (w 0x2c3ab875500e5 0x4661b38ada80e7 0x1ce005875700e6 0x8fc07789d109a9) (w 0x2a20bccadb0016 0x11cc0928f831976 0x95c507875302f2 0x1cc3aa807d030e))))) (q (q (q (q (w 0x2c52b85a115b6 0x140c243400b81aa 0x2442039c7250a9a 0x4964c2856f0ada) (w 0x9bc33780730309 0x2c10e80771dd2 0x283c092853b0b52 0xcd42b1858680e7)) (q (w 0x283c039808505f6 0x3e5406040738b42 0x4aa042c3910ac6 0xb82060cc1d0eb6) (w 0x3342092c94f066a 0x49428f85630b92 0x283c0c8c98502f3 0x10b458c42018b42))) (q (q (w 0x80404281250cc6 0x2d4c00e80c1130a 0x2b6c2d4853d0a76 0x2c2d08073141e) (w 0x196c207800880e7 0x3d044b84085842e 0x2c042c240c18af6 0x8064c2875906ba)) (q (w 0x49c28184870829 0x9bc774866f0892 0x283c2d4821d00ee 0x1d6406040778a7a) (w 0x283c1008077130a 0x1d7400585a100e6 0x16e44a7407380e6 0x2e4203bcd350f02)))) (q (q (q (w 0x16844c2856302f2 0x1d741b340c1941e 0x1ce0398adb0182 0x3061c4835f05f5) (w 0x3042b387591f79 0xde46c38d01141e 0x1ce03982570b42 0x1d5c2d080d514f5)) (q (w 0x464039875500e6 0x120a08cc0730eae 0x764210857d035a 0x3b4428f8a270b6a) (w 0x2544472897f115a 0x25b4032891712fa 0x14fc21180430eaa 0x64c56d822b0342))) (q (q (w 0x95c2b4809d1b0e 0x295c2d0811900fa 0x2c06a8073076e 0x44201ec03d00e7) (w 0x35402e803d0eaa 0x82c47c403d8b42 0xf41b3409d9102 0x1204651403d95b6)) (q (w 0x172403b857d0d92 0x1d7409289850a3e 0xf45d98a0f03e2 0xf43ab85a100e6) (w 0x4462b18fa6807b 0x4142aa81390869 0x44461c8f09028a 0x14fc05784230532)))))))) (q (q (q (q (q (q (q (w 0x16a43bc81f10342 0x16845078adb0b56 0x15a412b8bb30182 0x1cc03e82cb1a02) (w 0x2be01e800b06f2 0x25fc4568ed103bd 0x5dc02c80d70022 0x289a008c0ef06ca)) (q (w 0x33f40438f0901c2 0xedc00880a91f06 0x14fc3a984230eaa 0x168456d85ab0342) (w 0x64c68080af14ae 0x95c2b482cb06f2 0x2c039803d00fa 0x2c2005c3e501aa))) (q (q (w 0x3f459840118eb2 0x123c348403d8a72 0xe241c2836080b3 0x168403b85630efe) (w 0xdba039c985141e 0x2a62b180878712 0x283c03985a10ae5 0x1ddc5074073930a)) (q (w 0x1d747ea85a1015f 0x15f2039c98500e6 0x18c475040c1880e 0x1fb442680c109a2) (w 0x147c58c8551141a 0x3564a8825f0efe 0x1532043c0870f09 0x56451d40d78836)))) (q (q (q (w 0x4163a9807281df 0x24c05f81f30e91 0x23941a0824f19c2 0x25ec3ab85c70a3e) (w 0xedc67e8105122e 0x1cc464830912da 0xf944a885a10016 0x9e2005c0730eaa)) (q (w 0x35dc4a74073871a 0x4161538354817f 0x17e02f80890171 0x240c44f8eb511ad) (w 0x15ac47240899202 0x245c4be898512fe 0x2f2478e8c228173 0x466005893e8223))) (q (q (w 0x496026812d06e1 0x4b61618b210dd5 0x301209cc6b509cd 0x2a6a04ac5d3012a) (w 0x7720a2c95119fe 0x261c46f4177812a 0x5e417e817682f3 0x5143698bdc82ef)) (q (w 0xdcc38e414592fe 0x5160a2878282f3 0x2a6a0c9c4510081 0xe5c53489511a6a) (w 0x25fc0a2839709e2 0xbf45694145922e 0x5160a289848343 0x2140068a750221))))) (q (q (q (q (w 0x362d28a9b1c26 0x13c2042c75b0171 0x1af419e40b9946e 0x44628b8783061a) (w 0xd6a0bcc49b02f1 0x1cac31487cf0126 0x5120d6c2a30d7a 0x27dc46141458992)) (q (w 0xda446b41dd91ee 0x94c65b83df1176 0xffc0ee81770dd6 0x4b446c41779592) (w 0x28440bb890f1222 0x4b656483ff15d2 0x34d2035c51900d5 0x1f720bbc95118ba))) (q (q (w 0x77620e84190562 0xa941b4822f14c9 0x7ce10d82de83bf 0xe246088e930f0d) (w 0x5144c2824306be 0x11a422a877b0062 0x1da100c14503e2 0x8040a28985051a)) (q (w 0x15d448242018eb2 0x367c01d421781da 0x26142bb8f4f042e 0x5141008759122e) (w 0x8060a2833e8077 0x2aac15a81e30a5d 0x213c1ee84f712f6 0x59c4b38cbd0faa)))) (q (q (q (w 0x4644be8783151a 0x25fc100854112da 0x261401d835d0162 0x25b201dc917028a) (w 0x20c47241e3828a 0x20e3ac898503c6 0x331c23382670295 0x118c0b385df0b72)) (q (w 0x20c3188c668403 0xe5c4224083922e 0x26145f880770f06 0x7c401d84630106) (w 0x304c1004083828a 0x26140058083127e 0x245c01d814503e2 0x20e73684c48077))) (q (q (w 0x1d640f8cf1f03c5 0x7c462e80b88403 0x3f5205cc9170402 0x80605c81f18eb6) (w 0x2e610080b91e8d 0x436298810d08cd 0x43205cc0b91309 0x806403810d8a32)) (q (w 0x85e2dc838b1342 0x29d4776811d0299 0x8541e782cb0082 0x4e428982190482) (w 0x1a4c234847708c2 0x1bb42798ca306c6 0xec05c86af028a 0x11a422a8b2e823b)))))) (q (q (q (q (q (w 0x536357803d06ca 0x85631b81a111c9 0xa141f1815b0001 0x20a42df82fd1b86) (w 0x17142e189590fd2 0x11a4018822b11ca 0x23fc5748f4908aa 0x53417d896d12f6)) (q (w 0xec388811d0172 0x2e40a68ae7028a 0x144a08ec9170076 0x1abc376821988d2) (w 0x4b210ec0b90076 0x81c10e82fb0eb2 0x1c4431886ed0d26 0xec05c86af0cf2))) (q (q (w 0x862096c00b023a 0x98c35787830d92 0x81e48b80b90076 0x77c3a480cb1175) (w 0x26d447f87ff042a 0x59c508897b0dd2 0xc244b68ac915d2 0x81c17d893f122e)) (q (w 0x514005811d025a 0xf82065c0b90cf2 0x261208ec15906da 0x287c62840cb8196) (w 0x5345c881e30196 0xf944c2803b0172 0x4b63bb8fd48197 0x14644a682171b99)))) (q (q (q (w 0x10045cb414d8b72 0x14bc2be863b0fe6 0x14644a68dcd0bb2 0x53449f41df8b72) (w 0x53633c87110bbe 0x25b40a681df121d 0xec05c86790e22 0x261400581450196)) (q (w 0xf1c00480568077 0x90c709835f06ca 0x261cf83b70b4a 0x21441ab80e914e5) (w 0x49202bc2ab00e6 0x114241858306a2 0x15c1b6836b09c6 0x6e45eb81a114fe))) (q (q (w 0xf0c17e82ab177a 0x245c4bf897d11ca 0x1a6c1db81190a32 0xf4400488ff073e) (w 0x1d5c01d84c90f3e 0xec3cf81890076 0x384513845c80e7 0x14c402e82cb031a)) (q (w 0x1a1a05cc3b70a32 0x135c24186d10412 0x1f2c3e3836b136a 0xaac5de8bd700ae) (w 0x23fc08e8b8b008a 0x11c426580b90786 0x146417e85310372 0x25fc49f897d11ca))))) (q (q (q (q (w 0xedc005891712da 0x632022c0730076 0x1dec35c83d30236 0x2e6549874880af) (w 0x239428c80cb8556 0x1e7402b88ff127e 0xec1db800b008a 0x1282022c03b0eae)) (q (w 0x82c0778c290bb2 0xef44a8845f0b6a 0x14642978917198e 0x25fc49f88e50eaa) (w 0xadc1db800b12da 0x1cc01d8045004e 0x1161f2803b0eae 0xc82039c5b70a9d))) (q (q (w 0x22074c767033e 0x263cf84c907a2 0xd4a077c7530075 0xec3be800b05da) (w 0xec3aa80ef008a 0x3bc3cf818881df 0x46601d87570076 0x12da08ec18b12d9)) (q (w 0x30643f681258e56 0x25ec23884cb049e 0x25b41a088e512fe 0x1d4c49f8519122e) (w 0x9c18488c9076e 0x46401d800b01de 0xf9401d8757008a 0x23e41758d048017)))) (q (q (q (w 0x343bd403b91ae 0x169c0058d1d0f66 0x3ac2006c5a10302 0x146459940458492) (w 0x25442e48a8c81df 0x2c68e897f12fa 0x2a08cc9851536 0x8e41c341459a3a)) (q (w 0x1dbc03186cf057e 0x1f2a031c00b07b2 0x18c28c8bd70372 0x173403589b5106e) (w 0x2a341d383a91536 0xa344be89bf0f06 0x24fc47288c90682 0x16844bf800d07fe))) (q (q (w 0x114005400d930a 0x1d6c0064045801a 0xc2c28c8bb080c7 0x1efc12d81371462) (w 0x18f455684cf113a 0x18c0588e9512f6 0xa344be80451192 0x2c1ec893f12fe)) (q (w 0x4642a085a10c0e 0x5144c2800d059e 0x11612d824c801b 0x18e005832f0cfd) (w 0x24c2035c6cd0281 0x283c035897104d2 0x283a08cc97f001a 0x3dea0a6c00d0152))))))) (q (q (q (q (q (q (w 0x2720c5c8eb01da 0x1dfc39a88e516d6 0x283c04ec0770ac6 0x1443ac800d029a) (w 0x285a028c00b0232 0x2cac4b789730712 0x2b6c04387590b72 0x340548087801a)) (q (w 0x25ca08cca0f0153 0x1d642c0897100d6 0x354178406b801a 0x117c03580770ac6) (w 0x14408c8a0f001a 0x1d643bb8f7c80a3 0x3404e800d00a2 0x2c3447c405180a2))) (q (q (w 0x283a035cb6b05d6 0x9a4460405180a2 0x221203bc8c7119e 0x2fa4449888b04d2) (w 0x7e203bc93f00ee 0x115435a80310436 0x7fa04ec00b08d2 0x369436481ab0352)) (q (w 0xffc47f88e5137e 0x3da400f809d027e 0x11a401886b5052e 0x34028807708aa) (w 0x1c1a06ac7590016 0x2394749811996d6 0x14406a8077013a 0x3e4c38340d5801a)))) (q (q (q (w 0x4fc7468202829b 0x1d642b184da831b 0xe241f6818d0d82 0xb1c78e86c306c2) (w 0x14400f82c501d2 0x2c06a832d001a 0x2dac54e88da81d3 0x16e442981df0e6a)) (q (w 0x14447f896d13f6 0x6360748679001a 0x79c0188bc90149 0x1d6409f846908aa) (w 0x3541968051003e 0x4e2052c18d0016 0x2c19684691b9e 0x4e60a6843b0d92))) (q (q (w 0x354074818d014a 0x2542052c00d00a2 0x25b44cb846f09ca 0xd7c585818e81ab) (w 0xc414b8e590712 0x3543ac846908aa 0x14403b80a5003e 0x2940c0800b001a)) (q (w 0xb1426c82c680ef 0x68c3ac820481ab 0x11a422a8031052e 0x2dbc2dc85bf12a2) (w 0x25b403b832d01aa 0x34028800b014a 0x1e0440381e880ef 0x16e44a681df021a))))) (q (q (q (q (w 0xd2c49f809d12da 0x29633c8051001a 0x1d644bf81971a59 0x30a426840e9814a) (w 0x21fc46f8869140a 0x3a4c08c88dd1176 0x32f436987ed109a 0x534431843b1996)) (q (w 0x2944b680e9132e 0x144006807708be 0x55c11c87c4814b 0xa8c4068cc91542) (w 0x2a344748891119a 0x25ea074c97f07fe 0x3a541a0813f8886 0x25b403b845f0eb2))) (q (q (w 0x3402880a5127e 0x25b4074897f1d26 0x294028800d127e 0x1d6450b896e814b) (w 0x16e42e48973129e 0xd841c4809d0f0a 0x14406a82c71e3a 0x2c052832d001a)) (q (w 0x19a421788de81ab 0x19c7be81cb0232 0x1dc06a893f0e6a 0x25ba033c00d00a2) (w 0x23f44a78beb0eb2 0x1de2dc85c911c6 0x238c47e8beb12dd 0xaac1d0834c81d3)))) (q (q (q (w 0x23945f58da5177e 0x1fb43f1881f1016 0x170c2e288ff10c6 0x2fac1e640e981d2) (w 0x1d6407488ff11ca 0x354033807703a6 0x14403b8139001a 0x19c06a80a5001a)) (q (w 0x3540c0405192fe 0x2ac44a7405180a2 0x2232033c8e31116 0xb4c5184077814e) (w 0x19c03b887f11be 0x19f43c2863b010e 0x34005834b07b2 0x82c043895680ef))) (q (q (w 0x1dc475889312e6 0x2f7203bc00d141e 0x1b4c7e44087955a 0x21c0b940a592f6) (w 0x1de03b88e5127e 0x2cac1b283e90791 0x11a422a80310436 0x25fa043c00b08c6)) (q (w 0x34057407780ee 0x2be49f80a780ee 0x1d644bd85c10f91 0x2bc44688c9115a) (w 0x34749807700a2 0x21a057c8e500ee 0x1dc05380af0eee 0x39c4bd4077801a)))))) (q (q (q (q (q (w 0x25f44568edd151a 0x239403b8051001a 0x804290407792fe 0x39c5b54087963e) (w 0xe84053ca1712f6 0x1dc00688e511fe 0x370c3ac8988815f 0x241415583a10316)) (q (w 0x3405788eb1166 0x21a028c07700a2 0x1e540d340778b72 0x2a403b893e810f) (w 0x3404e896d0696 0x3a5409f407791ca 0x13dc11b409d8eb2 0x3a4c04e865d0153))) (q (q (w 0x283c49f8783151a 0x2c1ec81d30282 0x25f4006896d051a 0x3a4c76e8bdc813b) (w 0xd0404e88ad0f02 0x25f4472800d051a 0x2c941f9409d80ee 0x1c743c182770712)) (q (w 0xcbc1a4892d09ee 0xa344b6809d0056 0x2c028800d00ee 0x3a4c5b5405192fe) (w 0xe8400680a680ef 0x25fc472805111fe 0x3a4c5568c6680a3 0x25fc028800d0eba)))) (q (q (q (w 0x943568688801b 0x21541c3817d094a 0x1f5441a886b0f9e 0x1d0c28d87e90fda) (w 0x1f2460c8c130a6e 0x2fa400583d90ede 0x2612028c23900d2 0x994003400d801a)) (q (w 0x2763a9800c800f 0xedc3a4851f08b9 0x2740668ac91d2a 0x29e006800b172a) (w 0x24fc4a8811d0e91 0x1d5417680cd1592 0x2c46483b70efa 0xbb416a40af801a))) (q (q (w 0x51474a877d0eaa 0x29c04e800d015e 0x3204ec00d0eae 0x1f2444640a78eaa) (w 0x101420640af927e 0x3c4206ac00b13e2 0x3a6005809d065a 0xcb40748ec10061)) (q (w 0x3404e849913e2 0x202439340e98016 0x2445cf411992aa 0x16d467e8b9911ca) (w 0x8b404481190a3e 0x3344bf8065076e 0x8ac18d80a70ea6 0xf645ca8adb01aa))))) (q (q (q (q (w 0x3a4005800d013a 0x41c2da896c8113 0x14bc4a88417183a 0x1d4c09581cb127e) (w 0xbb400e81211aa2 0x47c03180a70efa 0x12641db80890922 0x3a4005800d0f42)) (q (w 0xbb45d5401d813a 0x3a5475888ff014e 0x9240c480090b42 0x1e8404e801d0ea6) (w 0x26005800d0efa 0x69c1fc400d87ca 0x239438588fe803b 0x2264c2806392da))) (q (q (w 0x29e0b483b907f5 0x2a6c49f851905a9 0x1d743ac81451d2a 0x356005800d14b2) (w 0x24fc28c80af1191 0x2c263800c815f 0xc9c4df805081d3 0x3a8417a89d3011a)) (q (w 0x23944be888d0682 0x34388896d12f6 0x1d6410f83ff01aa 0x33cc58f81ba80a3) (w 0x230445d88cb1bd2 0x3a5406a8051118e 0x1d7449f8759043e 0x1d544c280e907ca)))) (q (q (q (w 0x3a6263800a80a3 0x12ec3d482730175 0xa7433787b10c0a 0x2bc26240bb8016) (w 0x14407480bb0d76 0x343aa875901aa 0x2c12284be80a3 0x3452c800d00a2)) (q (w 0x29044fc40518016 0x144057c00b0f62 0x1ec40414051801a 0x208c00540bb8016) (w 0x340058323053a 0x3a605d800c81ab 0x3a2083cdff11fd 0x1402031c0d500c6))) (q (q (w 0x18ec0868287100e 0x4362e48cff129a 0x296449f896d12a2 0xf6407480630696) (w 0x18e00680510016 0x3d9c00587b103d5 0x147c006806301aa 0x1444a880e90b92)) (q (w 0x2612074c3c500c7 0x2b2405c411980c6 0x2c08c80cd0173 0x35407484030a3e) (w 0x2bc4a8800d00c6 0x23da028c00d00a2 0xf6408588f9021a 0x3b1a031c0510016))))))))) (q (q (q (q (q (q (q (q (w 0x17aa057c75700a2 0x343d880af075e 0x3aa40a740af8016 0x124206ac00b0f62) (w 0x20c25f8f110982 0xc6c06a800b0f62 0x20e006800b015e 0x6e40238485136d)) (q (w 0xa1c233857d129a 0x18ec4fd8519198e 0x24fc2dc87810dc6 0x250a057c00b07b2) (w 0x27438880af03be 0x23fc0078360815f 0x2bc3578ca30d26 0x27ec3c083890d92))) (q (q (w 0x1d5402885b90216 0x1d544c2896d013a 0xd2c26380ae80a3 0x14404e800b00c6) (w 0x2e2031c98512da 0x3bc03180cd004e 0x274041800b00a2 0x18e74a885e80a3)) (q (w 0x296402880bb0139 0x1461f2809d0016 0x2c26387b100ad 0x15c04480ba80af) (w 0x27604180510012 0xbb447280cb11fd 0x15c04e87550efa 0x144004800b098e)))) (q (q (q (w 0x22028c3e50106 0xf94028800b14b2 0x2e0d38b368013 0x2600684c90011) (w 0x1d6c1ff400d9306 0x15e186829280a3 0x150c0aa80f91399 0x262c35e80950bea)) (q (w 0x1d6c4c2895111ca 0x1d644648051001a 0xf94041c753127e 0x2cc40b185f8813b) (w 0xa742838b2d0d92 0x7aa057c7bb025e 0x6744cc40b98f76 0x2f645e285110bee))) (q (q (w 0x200c71f40bb8612 0xaa415386bd04ba 0x18fa065c5170e92 0x32c4ac86e90222) (w 0x2abc4bd8c4514c6 0x2428b8983061a 0x262c0aa8006819b 0x2c8c28b830f1926)) (q (w 0x3644238532800f 0x2ec4c581550052 0x189c3148007111a 0x25ec28b8b23019a) (w 0x1e004845f1306 0x14dc11586791a85 0x331c27087710192 0x2c8c388888d00d2))))) (q (q (q (q (w 0x3b5205dc0091306 0x2d40e78447178a 0x244c187110176 0x245a003c00712a2) (w 0x260c52e80c9015e 0x26140038e270012 0xaca003c09d1192 0x1f1c04787dd02aa)) (q (w 0xc3c649808b0832 0xaec52d843d1646 0xacc065408f8a2e 0x32e62987708177) (w 0x2c8c3888bd902aa 0x23c18680bb0576 0x145c622843d0306 0x1eec0f580091306))) (q (q (w 0x10f40c1808f111a 0x244c18517188a 0x254475686791daa 0x87c4c1892d12f6) (w 0x10740d7408f8012 0x5ec53e80ca8177 0x2a841c087dd17ce 0xc3c4c187470952)) (q (w 0xf2065c00900d2 0x1f22066c0f7165a 0x25ec38880bb0196 0x260c10f892d1646) (w 0x234412540bb8012 0x1384596821b0536 0x2e41c48063088a 0x245c66f87bb02e2)))) (q (q (q (w 0x239452e83291352 0x2ec44681cf0eba 0x2abc47f808f0a82 0x26144bd8007043e) (w 0x181c38888c91306 0x260a003c009013a 0x1c01380638192 0x4cc57240078012)) (q (w 0x24fa047c5d30f0a 0xce427d4007800e 0x1c1f2409d853a 0x2ee3768522800f) (w 0x25ec632832911c9 0xf43ac80691cb6 0x253460989510a6e 0x262c2568d7f1b42))) (q (q (w 0x1a6c62984ab130a 0x1dc41c0867901a2 0x2c8c48b87750192 0x25b455788ff14ba) (w 0x1c38888c91306 0x30a003c93f0012 0x174201ec75b013a 0x322c6b489cb0a02)) (q (w 0x2c8c004898319aa 0x25fc4c2875b11ca 0x2446480071306 0xdc128817880d3) (w 0x1fcc0da8032806f 0x273428086430e3a 0xdc1d58bc3174a 0x272c3c081371076)))))) (q (q (q (q (q (w 0x33546458e69142e 0x26144bd8aaf1646 0x181c22f898312fe 0x1a405888c907b2) (w 0x190a019c009000e 0x96c38e83eb0816 0x17a01bc78304a2 0x1194164801505ee)) (q (w 0x2f0c5d289cd03ee 0x20440b080370756 0x272c09b87db107e 0x1e0c3f087e50fa6) (w 0x2c8c5578cd51916 0x26144bd8e69155a 0xcc4c1892d12fe 0x1c46480690162))) (q (q (w 0x5600483d90c0e 0x1f844a881ad11c9 0x1aa41c187550eae 0x14643b887750d4e) (w 0xce0048983076e 0xcc01bc75707fd 0x23244bf875312f6 0x3c3200ac007002a)) (q (w 0x54019c8c90012 0x33bc1a34015927e 0x273412d825100bf 0x39d44a68a17197a) (w 0x272c029884b130a 0x244bf89830ee2 0x1a628c812480a7 0x14a04ec75d07fd)))) (q (q (q (w 0xae43f08069076e 0x2c8c60c87751916 0x23244bf897b19aa 0x2c400a898312da) (w 0x24fc00480070106 0x198c39b400787ca 0x97c37540158a1a 0x33fc69a830d0872)) (q (w 0x44c71240538a3e 0x14140b7801c80d3 0x143462b8e00803b 0x1742041c7bb0cc6) (w 0x18c4041892d00a6 0x13c33c869b12fe 0x1742041c0091306 0x25b42dc86410a3e))) (q (q (w 0x260c02786790106 0x260c0038ed50012 0x2478340838012 0x23244c280830187) (w 0xc3431d86ea8107 0x147c2e48d35141a 0x1dc434d84fc8197 0x1a6c05d804e81a3)) (q (w 0xc3450689cc8177 0x36605d80c281ab 0x25fc071810b11fe 0x2400380831306) (w 0x287c01e806a81d3 0x2b2446b850f1506 0xa4447e88f91f26 0x13c05d84af09e6))))) (q (q (q (q (w 0x1d6c14e86650d36 0x1ae0718006807b 0x260c6ff803d0ee1 0x244bf806b0eb6) (w 0xf604180e90eb2 0x39439c8261053d 0x13cc7d640bb8d26 0x1d6474981f081cb)) (q (w 0x2614041803d00d6 0x20e2e48ab0807b 0x147c2e4863b01a9 0x232466a8b230ba2) (w 0x35601e800d1916 0x392074c00701c6 0xd8207cc9cd0246 0x1e147c6838908f2))) (q (q (w 0x3e206bc0d701ce 0x1742073c69b0d4e 0x1c444b6828d1506 0x35ec073877081f3) (w 0x32f406b892d09ee 0x2abc66a8b2311fe 0x1c4c3b840d792da 0x35c3ac89511506)) (q (w 0x3407480f912da 0xf4464800701aa 0x1e94277403d930a 0x1d4c01e40d58dea) (w 0x35e28682f8807b 0x35c7ab86c71661 0x35e70086b30536 0x39e0eb8d0d0fb9)))) (q (q (q (w 0x1cdc39c85050df1 0x3a607f87bb1662 0x73207cce35025d 0xe247df410b961e) (w 0x2dc3bf8fbe821b 0xfc4110841e8223 0x1b24021841b0d32 0x36a089c7811f1a)) (q (w 0xfc2038c0710382 0x69c20f80db8862 0x466066836104d6 0x106c08ec5b307e1) (w 0x48e2e08608823f 0x18246bf81110c79 0x12c03785290812 0x12ac09181991446))) (q (q (w 0x1fc459189cd0ee2 0x1f8c40789b50fee 0x1d246cc832919b2 0x3492088c0091306) (w 0x4441c087730476 0x1c29588e50682 0x260c01e897b1192 0x33472d41118012)) (q (w 0x18e00480628247 0x1f2c021811f0225 0x33643138629136a 0x23941a081110652) (w 0x18c06681230ece 0x232455788ff0a82 0x260c01e897b1b32 0x3682021c009130a))))))) (q (q (q (q (q (q (w 0x13b44328c530956 0x232459180430ee2 0x2614388803d12f6 0xd82021c0091306) (w 0x1bc6bf80b7021a 0x6643b88a230096 0x27343f887f7101e 0xca466c89b50fc6)) (q (w 0x244c18b231b32 0x23941a0874905ae 0x2abc47f80cd0246 0x25ec46480070a56) (w 0x244b68983007a 0x1ec06980708097 0xa7400d83390bee 0xcac16e401b8aae))) (q (q (w 0x1d1431988e5011a 0x18c02581230e86 0x23fc44686590a82 0x6c6cc88c9155e) (w 0x10c3278e270f5e 0xf44bd896d000e 0x6e00489851306 0xa7400d85b901a1)) (q (w 0xf4021864f1c4e 0x244b68983130a 0x10e06683608037 0xe24021851f0c81) (w 0x1b7455788ff0f0a 0x3a4c4a88a831d42 0xf44bd88c90036 0x25b44c189850e22)))) (q (q (q (w 0x244c18f2f0012 0x42a021c06b0037 0x1b241c483750f76 0x12e71a87810f0a) (w 0x26e40fb877f05b1 0x264c6ea817e80df 0x1dc4023804d0582 0x1d240aa89cd0a92)) (q (w 0x1fb43fb806f0a4e 0xd04194872b136a 0x12c2e7875d11ca 0x23fc3f980d7125a) (w 0x23240038aaf1646 0x260c4c2803d12f6 0x24021801b0f76 0x389c07c87ae808f))) (q (q (w 0xf44bd8007008e 0x244c180c90036 0xb3c1868a30808f 0x1d22025c95107b2) (w 0x23941a08adf0132 0x24b405788ad0096 0x1b9c3748cff1aee 0x6c01e897b0f02)) (q (w 0x254428f89850b92 0x23245578043008e 0x11c0bb80091306 0x3cc44c2803d0086) (w 0x9c064401b8012 0x244c1801b0087 0x96c426805e8037 0xcc44e687e104a2))))) (q (q (q (q (w 0x33546cc8a831646 0x285c4c18781026e 0x37c4e640478012 0x38c6458b230cfa) (w 0x260c3c0813719aa 0x39a4023896d142e 0x25ec4bf80b1130a 0x1e34071404b8012)) (q (w 0x11c4b6804b12a2 0x25fc05889851cd2 0xf400d800712f6 0x2eb451340479192) (w 0x2544025ccfd1476 0x202c557896d0eaa 0x232466a8b230fa6 0x25fc02383b71916))) (q (q (w 0x17e00489830036 0x24b44c981e50c59 0x244c25a8093115a 0xd043a4872b024a) (w 0x2c8c3f0800711ca 0x147c3d38cd51916 0x25fc02f875512a2 0x232401e897b0036)) (q (w 0x2402383b71306 0x11a037c0470eae 0x4a40af40718eaa 0x49429683070502) (w 0x3a7c0828749057a 0x42403889510a3e 0x1bc48b837b137a 0x272c408805f0c0e)))) (q (q (q (w 0x322c59187e10fa6 0x2c466a8047076e 0x23244bd801b12fe 0x6e004803d1306) (w 0x22da01ec0091211 0x2436240478012 0x1c600485b080bf 0x24d2046c00912b5)) (q (w 0x244bb40938012 0x2be004898c8133 0x23ba05bc0091335 0x240ca40d18012) (w 0x37e00481b081a7 0x3a6a07cc0091d9d 0x2417141058012 0x42e00488788213))) (q (q (w 0x187a086c00905e5 0x241f341118012 0x2600484968227 0x1e1208fc01b07c9) (w 0x7459641298b9e 0xa7433284ef0e7e 0xd7a00ec6ed0f76 0x1bc40e6412b875e)) (q (w 0x1a141c9412f807e 0x11b423a80308267 0x27ec31d8286826f 0x11b401841398b72) (w 0xf41ac88f8827f 0x10c4743403d91ee 0x9d20a0c0cd07e2 0x253460986eb0fbe)))))) (q (q (q (q (q (w 0x5162dc87810c76 0x244205dc6ed0175 0x5d43ba414d86b2 0x53e4c58cff188a) (w 0x5a43dd83750d8d 0x129c40384de82ab 0x39e07389b5095a 0x22320abc09d023d)) (q (w 0x1ea0afc11f061e 0x23c1f7407b8cde 0x23e47c988f5011f 0x4e405f892a82c3) (w 0xf6416781610246 0x24bc0298122817f 0x2abc05f890112a6 0x24a029c6790e22))) (q (q (w 0x41404680af011e 0x2bc0298eac815f 0x261410f830f059e 0x14c03d888c80a7) (w 0x55c18483ff000e 0x232408f8bd9061e 0x2e4446400787ca 0x47c1878bd90612)) (q (w 0x1e1f288c9000e 0x1440038037023d 0x16fc13f4007823e 0x25b4006875d12a2) (w 0x1d5c4c280b507b2 0x1f34141871c806f 0xffc00d40539396 0xde464815f006e)))) (q (q (q (w 0x1ee2e983a50f09 0x14a003c00712fd 0x14e32886d31ad2 0x1dca05cc21b09c1) (w 0x2fe354871b046a 0x7dc2c180030911 0x1c743ba84f9021e 0x322c55980530512)) (q (w 0x205c3f6883d0a4a 0x1fa442b8829136a 0x1ac01b40038652 0x14e04e801a806f) (w 0xdc02986d30625 0x6c1ff8153000e 0x127c16e400792f6 0x6d42de87490daa))) (q (q (w 0xde64589cc8037 0x32f401b40538cfa 0x237c1ac88dc806f 0x1c028806e80d7) (w 0x1465908cc4800f 0xd2037cc5f0f09 0x8e45bb40358882 0x276354827d0ee6)) (q (w 0x23aa082c54300ad 0x47e4ab88930106 0x112037c5d300dd 0x7a44da878304a2) (w 0x4c645806f1396 0x2f43ba40459416 0x4e04e8013008a 0xf92022c3a50251))))) (q (q (q (q (w 0x2f8c0bc4007800e 0x1c01940138026 0x25b2019c2b7000f 0x1be019898509a6) (w 0x89a04ec5e70c15 0x224091c00708ea 0x4a67d5875d122e 0x25ec45685d711c9)) (q (w 0x4a404488ff078a 0x226071875d001a 0x3694000872b0609 0x239469682ab0742) (w 0x25ec000c0450fe6 0x1d7447f80890a82 0x172c0034045930a 0x13c598873c8113))) (q (q (w 0x1eec18d80a70d36 0xc2a053c007044a 0x388c195412999b2 0x2efc36e87750a3a) (w 0x1da46cc82ab1b4a 0x34b449f83a3163e 0x26144b688ff11ca 0xf643ae804512f6)) (q (w 0xb6c66340458066 0x7f209cc0330eea 0x1c3dd804f065a 0x32dc508812882a7) (w 0x4a61d082ab16d6 0x261447f88e50002 0x1504022860712f6 0x60068f270eba)))) (q (q (q (w 0x253c49e83430209 0x25b47498274808b 0x38c0198001130a 0x9d44b6410587b2) (w 0x55e01989510b92 0x2cb43dd822505f1 0x1e043648ea11cd2 0x55c2e4831b16fa)) (q (w 0x26144bd895107b2 0x4160008105000e 0xe8c02b822b09c1 0x53c28b896d1912) (w 0x2544082893f06b2 0x44bd898511fe 0x3a647bc410587b2 0x4a609488de829f))) (q (q (w 0x1eec0798f4d1119 0x285c456897f053a 0x37fc15583a11b86 0x261447f895111ca) (w 0x34000810512f6 0x2fa000c00d1e4e 0xcc26940bf8da6 0x55e28f801a820b)) (q (w 0x24fa0afc7570055 0x58e47f88e5159e 0x221a0b4c0430001 0x5a40064173839e) (w 0x1c0118f2682d3 0x3244e8810a82eb 0x1f42ac89c1018a 0x14403940c5800e)))))))) (q (q (q (q (q (q (w 0x13dc4e588e50e8a 0xaec29781dd153a 0x24fc1bb8519039e 0x41db87751912) (w 0x314496805192da 0xedc3ab88ff0afe 0x31c19980b50002 0x3c9c003816902ea)) (q (w 0x31e0af800680e7 0x31c19780c50afd 0x40b483b71e4e 0x1d5c02840c5800e) (w 0x3c9c063892d018a 0x2d40008e2711fe 0x73c4a2405180e6 0x146028800c80e7))) (q (q (w 0xd3c25581250fc1 0x289c02680cf0c12 0x254428f8cfd0b6a 0x1dc43ba823d0eaa) (w 0x1d5c1db88ff1912 0x136000805112da 0x32028c16912fd 0xaac0ab404d809a)) (q (w 0x89c4728951115a 0xedc3aa80070b3e 0x1343ab805111fe 0x136793897b0002) (w 0x254431680911325 0x25ec44688e502c6 0x31c3ab875505da 0x13400083b70efa)))) (q (q (q (w 0x106425a897a80a3 0x14bc4a888e5125a 0x25fc3aa82ed127e 0x41db877d0eae) (w 0x3c9c0288169009a 0xd6c3a44001801a 0x10cc0558546809b 0x1e0454a8b7b0d92)) (q (w 0x22047c988d711f2 0x28e444440519216 0x2ae44c888b10fe 0x2612062c9e70001) (w 0x2ac4a880c501e6 0x1d6c015875900a2 0x14600380010cc6 0x238a055c7590001))) (q (q (w 0x2035c8f100d6 0x14479340c58eb6 0x280400a40518086 0x3e3a00ac7bb0dda) (w 0x31e003850709ba 0x402880150191 0x31401540159e4e 0x41c4c24051800e)) (q (w 0x41e0de8000819f 0x3ce44980f311d5 0x3cc085ca0b038d 0x23fc4c2812900f6) (w 0x31408386070eb2 0x3ce0288001002a 0xea083c213000d 0x1d644c2811f1c62))))) (q (q (q (q (w 0x31402880150002 0x38c44b9401581e6 0xee4c2810511fa 0x5600a87530001) (w 0x22344a8820b11c9 0x54793405192da 0x32dc66c8e2a802b 0x14d2062c2ab0742)) (q (w 0x3ce00386ed0dc2 0xb2c03f80971dd1 0x11d434983631a02 0x11b45964097800e) (w 0x25e37680f3012e 0x1a079c6ed0a69 0x106c03a41259b1a 0x39bc6e98c1f13d6))) (q (q (w 0x2cb43598125003e 0x199414e84af01e6 0x1c00a8001065a 0x237454088de80eb) (w 0x43188493018a 0x3404165805d130a 0xedc33c86930eb6 0x25c03a86ed0e22)) (q (w 0x1c05580150002 0x79a00acf271402 0x31447540759e3a 0x4a403d810b012f) (w 0x33c30388ff130a 0x19e400086310eb6 0x5605583b7002a 0x18c44c280cb12a1)))) (q (q (q (w 0x1d4c38880150cf2 0x25a055c0ab0002 0x18c44c288ff1c62 0x2ac00a86790002) (w 0x43a980010eb6 0x5675480068003 0x1a000c0010191 0x1b8406a4097844e)) (q (w 0x1e146fa40ab800e 0x47c4ce40c58712 0x15e28b80568197 0x2702000c0010019) (w 0x33e0038227097a 0x2dca06ac9fb1279 0x33d2085c3f10236 0x47e003841b14ea))) (q (q (w 0x3c440848b2d1bf5 0xbbc7198007023e 0x32400381230002 0x47e18188e48213) (w 0x33c4c2885301a9 0x3bf405a8109039e 0x3563ae87110002 0xc4596829b0675)) (q (w 0x1b240858e090826 0x9fc2d980c91a5a 0x3fc05a83d9130a 0x1d740008b790056) (w 0x3fe4b6800701aa 0x426455830111c5 0x133408484eb01fd 0x1d7406a8b79016a)))))) (q (q (q (q (q (w 0x25ea06ac3d90002 0x57450d87e90746 0x48c01e8ccb1912 0xc6441888331026) (w 0xb3c1ec8001016a 0x9d201ec03303a6 0xcc038811b023a 0x44400340ff87b2)) (q (w 0x29dc60f81fa8217 0xbc14e86b10a8a 0xbbc08580c90826 0x261406a803d0002) (w 0x95c003410b92da 0xb1408b8afc8223 0x3fe00380ff0836 0x2cc460f80a1013d))) (q (q (w 0x1ac42098b730a8a 0x32407f802d005e 0x25b4088800105de 0x223418b88ac805b) (w 0x4085802d005f 0xcd413a402d930a 0x35401683d912da 0x2b92016c9850066)) (q (w 0x58447a878505a2 0x27e0008f9311f2 0x316415583a10465 0x3194418806d0632) (w 0x32241d18ccb0fd2 0x405a802b013e 0xcc0a78d9907b2 0x3bf4000409f800e)))) (q (q (q (w 0x27e04f896c8143 0x3540e980a1130a 0x2b2c04f40a1805a 0x28400084cd16f2) (w 0x1dc2016c0d5005a 0x5ca04fc02d02a6 0x27c1738107023e 0x1c4400082ef0eba)) (q (w 0xa541fe40a1805a 0x8406e80a30386 0x2de4015855f02e2 0x417780a10eba) (w 0x86003802d0f76 0xb414e80a70ee1 0xf2c13987ea8143 0x28e0038d791f1e))) (q (q (w 0x1e140e785c91271 0x26641c480d5930a 0xb438880b51d52 0x3bf4003809f0042) (w 0x64a04fc0010142 0xa6c2b240a1889a 0xb4017800709c2 0x138206ec001013e)) (q (w 0x41e40d80ff8536 0x1e43ca8d010599 0x3aa44ef800918f6 0x12cc2fe4009800e) (w 0xbbc34d810d0012 0x290c2d980010ee2 0x27c4c281710f76 0x23a004c0dd005a))))) (q (q (q (w 0x250449c89250b92 0xb63888985039e 0x250449c8d771249 0x24016408f839e) (w 0x37401080b51d52 0x2004c007059e 0x26004809f005e 0x2d40158ea9011d)) (q (w 0x3740048b79099a 0x1c440008021013e 0x1a004c00d000e 0x24793402186f2) (w 0xb63ad8009801a 0x23e0e781051279 0x1b2a04fc7110269 0x2206ec007038a))) (q (w 0x13fc39d41058eb2 0xc04068410b8dee 0x7d40034047808e 0x40168efc81a3) (w 0x436003802d0056 0x1c0798d8d1659 0x22f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12483239992),(1,778601281918526991992999123228543222728672432362359160862),(3,180),(4,1144046811939815545),(5,77379554418017075140690094),(6,124),(7,1058457525413044379),(8,16107888745),(9,778601281918526991992998981229389146971277493676840132633),(10,14295769241),(13,2454451367623780575111230779703337),(14,72846451641951273199558825),(16,14295572633),(17,905329640121639065),(19,17114734827),(20,224855228514332),(21,7416460412427028340857),(22,1144046808987000953),(23,92369178271801),(25,53),(26,449219581772650938822879254873582841593877),(27,314474553079750582100021198876),(28,18444782939215004799842411384458641428),(29,76775644991592912680345664),(30,2564877011608504364235844034125333815886618714),(33,17114734717),(34,554661822953191258947099934764),(35,819747499480653881),(36,1237823402367598052066932141075186686647009301),(37,1270068427340046394),(38,31133049957871486172020758),(39,15704498285),(40,1008923976490221659),(41,314474553079723560502256975900),(42,105565331324985),(43,38388006850642803597606940),(44,1071986469458518211),(45,4464575984432985858089),(47,130307833036972),(49,234),(50,16107503721),(51,67707741924621482979999835),(52,32946032777861764011687969),(53,628941247699032925615176548406),(54,68725986926624),(55,1144037459043770432),(56,123159531061404),(57,8855391987228580995096),(58,524948238995060039548782469272),(59,1008923972798472247),(61,69824827318303),(64,3210012722241680490521),(65,572007186294038553),(66,1144046262452805824),(67,8707921654819031834794),(68,123709353697445),(70,14362312790),(71,554661215354325944755473088536),(73,13422788680),(74,572004987136565279),(75,117111680147625),(76,15033401440),(77,77077913200373682459181209),(78,314474552489360206594635563040),(79,1085484066818187288),(80,123710024826970),(81,628946386556162044321211007145),(82,69519949999358571793154146),(83,72846082535909922282905709),(84,2576145825548291045996187380867112),(85,9408924972109956391081),(86,117658147291287),(87,42207654375041741359362782661689393176),(88,16108011625),(89,1144046262184001718),(91,16107143280),(92,1058469620040949850),(93,633898146602668158418320621736),(94,274750365541539848),(95,4686036006805034557485),(96,423388398255398979),(97,108),(98,76774685706860636859990110),(99,8892371098750475051177),(100,1917053),(101,76775644946554719195496539),(102,1085496715363180634),(103,968391030826410137),(104,873787398689079446),(105,141304291655872),(106,628938225310305061094631653400),(107,633898146565729623827254091963),(108,8892371081157348925530),(109,1058467972115546202),(110,8892371081157147959459),(111,141304291786976),(113,15101239386),(114,8707921675709484089434),(115,95044101662877103809107916626414080118450841987563548),(116,4888645093211473689714290628821150),(117,2576091351048074218463469100040210),(118,1080987070233444447),(119,117661971996755),(120,8670811988390464225443),(121,72846488553457118132838569),(122,309521583996816490511754338359),(123,102814874558554),(124,16108044397),(125,1067470223366881461),(126,102815008776282),(127,1085491218207875162),(128,113262248517802),(129,878288799226093659),(130,1144046810933182585),(131,8892344059559383605338),(132,8264961092521158246457),(133,72846488539946319720587440),(134,9372031467468520636537),(136,14295687321),(137,1080990362929954910),(139,72846451641937529304064153),(140,8892389107650889474138),(145,117110941753434),(147,8560257641233065255107),(149,106115422937258),(150,1008911881862111323),(151,5192893616969057522224491069399216),(152,59929222881357),(153,72846562344939212091383964),(154,954831847996219416),(155,14295597146),(156,37782289553226330911752236),(157,106115020169379),(158,77380144848956313791013033),(159,117111679975514),(160,8892389111499180171354),(162,38388006963242143553642560),(164,123155503628353),(165,14462819362624118571073),(166,64684615471132843977646144),(168,69825498177561),(170,8892344070555104141471),(179,69825498456095),(182,14362042451),(194,139653413519542),(195,815246651652513940),(200,76775054650749860397121627),(206,122608902725799),(210,869294245428871316),(211,113262651236539),(219,508963939410108451),(223,5841571669986556092340422500909080),(225,72846082634994611509248153),(227,4686036006803289366558),(228,9408924968810616201385),(231,563011532180070424),(234,38388006967746843095081005),(237,4464440851153048338457),(246,1071986469458395323),(249,9372008968162014355629),(262,864791192536834135),(263,864783497633407033),(264,72846082607973014214877320),(271,126457259958377),(275,959378883769442473),(280,1058464123825193155),(291,68009198638809090744451225),(298,4132561623149070229532),(300,864792845495894168),(309,12550791322),(310,15101173850),(311,7859177766596430332068),(314,4686035998008270127156),(325,1053945128685944986),(329,2576175530970856381341202032869404),(361,50033617788953),(367,9372008968162014355626),(371,8892344059559383736473),(372,7822288784797551755413),(383,9445818439365110964393),(392,34155991619637124090069017),(394,105563317805113),(402,960675324430271927756261900340),(404,69825901027375),(411,1148541612991053983),(418,11275214953),(419,807170154911494026913974386726),(420,16107765865),(428,4686035998007800537152),(458,105565331071033),(462,131953275003048),(470,34156250045203587925491742),(475,2089050),(477,8818602118711533289630),(479,1058448729051619482),(485,1144028117624897718),(493,572025878663061569),(498,120),(504,122059347935322),(513,16175161470),(519,139650527477919),(520,15435964521),(521,129206375243866),(525,129206240960602),(536,129206509461594),(546,15100780634),(551,1751961284318208030),(553,1144042960763265183),(555,126452360945758),(556,106115020202153),(565,15121631797828659573042212750714118162),(566,14295474266),(570,14295867482),(574,591805464962424588981524570248),(575,927853687049044059),(590,20771155060631098384263099481607036952),(593,11544002637),(609,54709723211336026663592027),(614,9371765736944067092537),(620,8634031092432484106389),(621,8707921675709886980186),(624,15100903514),(629,4686035998008068800536),(632,1761334),(634,9445660813377951695024),(640,14462819358775425032238),(645,1058457524406288474),(649,72846562344939210748952666),(673,68725315903517),(677,7859186774895196709013),(678,1040448625468580035),(690,8892344059559182467225),(703,1035951073960460379),(734,4464607518427409997865),(736,38387859348753308000378921),(739,56630956449871),(754,1013427026294808729),(762,69824827531343),(767,8892389092256921264297),(782,1144028117692047542),(790,963870386016632902),(800,4612190479866078650450),(803,9445818439364909588640),(830,69826572410959),(834,1085498367852109997),(837,269897225837078319403329077300),(880,1067470222628659369),(896,1062978720179380399),(898,1080994215650304169),(921,1062954527165358244),(947,129205166956698),(966,572019281995980887),(967,9371810783389459792042),(1001,220457182003228),(1002,224855362748446),(1003,69826572173359),(1005,3252489),(1006,213310356422684),(1008,217708402933788),(1010,222656205258780),(1012,213860246470686),(1014,217708537167902),(1017,69825901322319),(1019,3219749),(1035,3219787),(1036,3252517),(1073,69826572148783),(1105,38388006810105460424171564),(1130,959379434129350727),(1187,8855473088860211109982),(1190,8523620383),(1196,69825901109295),(1203,69826572197935),(1219,69824827367455),(1221,68725315903565),(1224,46734747344921),(1225,3800475174583698645014),(1227,628946083771255289301821489264),(1232,69825095802911),(1237,864791195288543289),(1241,129758144192687),(1247,69826370822199),(1253,216059135492124),(1254,2878034374362090684444),(1259,1085497268340482223),(1262,842272647731691668),(1267,1892406),(1268,1076469725167837367),(1270,132507192058014),(1276,9445818439364506886304),(1278,140200686084250),(1280,1941629),(1285,69826572378191),(1286,69824827506767),(1288,8523472958),(1289,9371950397727291392174),(1291,69826572509246),(1299,53332421566490),(1300,8892199942721839112352),(1319,7121298993149453263001),(1344,5839167508),(1352,5839167556),(1356,279805884750127966435708051464),(1364,1040442578087477443),(1388,572010485097439257),(1403,100066833408057),(1404,123156108107928),(1407,129205368479907),(1408,69826371133531),(1411,855786745685713044),(1415,129205368479919),(1420,69825095983174),(1429,129205368479917),(1430,132507057873052),(1431,1058458075168858268),(1434,14966808735),(1456,118761551593629),(1459,1157557611157856458),(1462,1004420376862851223),(1468,819747501359702073),(1470,117110337872029),(1476,1085496716369977517),(1517,109962438058089),(1521,4611978783192714027033),(1545,8523620431),(1562,815247751231381667),(1570,69825901289551),(1577,4132561623149539852316),(1593,6107603012),(1596,495453140527947811),(1600,68727060570157),(1601,68727060521005),(1604,8389091357),(1605,8389533773),(1610,31133049908326391303356434),(1614,117110337872025),(1629,508960090314432585),(1630,69826572460111),(1635,6107602964),(1641,842242955816951890),(1643,85232627959588627222331413),(1664,11476992165),(1666,69825095983126),(1670,8389140509),(1677,7121298996997744017558),(1694,53332622712861),(1697,4132561623149070090268),(1704,106115154485396),(1710,490928097672495149),(1716,69826572116015),(1719,562985691307679776),(1726,572010485097439287),(1732,1071986469458370723),(1742,6644473876),(1745,12349513749),(1767,101167217877161),(1787,64683730027401910205997096),(1792,15101239468),(1801,130304276013204),(1810,32946032777861764011687964),(1811,126455112474729),(1827,6789217065226944659604),(1837,106115422937242),(1844,139654083764327),(1845,8560212598639050645640),(1847,72846303896839356083912840),(1850,1144046253660446807),(1865,123159664648287),(1870,130306356609221),(1876,117110941851801),(1880,106115154485412),(1886,153824911901540238392472745097629421240338),(1896,105564391481393),(1900,8707921651519490203812),(1908,959373385405841557),(1918,100065759666233),(1933,8707678451092096893097),(1961,1058448727910678691),(1970,77379517465980482560008347),(1992,100617462030500),(1998,106115020169380),(2012,8486367065098930667583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x28a40b58f1b0061 0x143c01f83cb0452 0xfe003829d0e76 0x199401f8dcf00bd) (w 0x4177811701ba 0x1c004802d021a 0x199425c873a807f 0x130401f829d0012)) (q (w 0xe24527403f807e 0xfc36489ed0f06 0x3bf4004829d130a 0x1cfa01fc001005a) (w 0x31c00f82110146 0xa7401f87bb05ce 0x2400082ef0cca 0x37da004c007005a))) (q (q (w 0x1334023806b0602 0x4141ec80150212 0xb40008b7911fe 0x27c08340158012) (w 0x3aa402380b505de 0x40048b79002a 0xb41ca8007005a 0x13ac01e40098002)) (q (w 0x26141ec896d015e 0x1d741678023016a 0x240594015800e 0x25fa00ac015005b) (w 0x9d4089403d838e 0x25b43ae89510b7e 0xcc004898507b2 0x5600080151dfa)))) (q (q (q (w 0x1d6400a403f8eb6 0x23fc03b806a802b 0x48a02fc00d130a 0x17c00680090076) (w 0x167c1ec803f002a 0xfc200ac007044e 0x10c4222826d00ea 0x1ec01e403b800e)) (q (w 0xf600689850bea 0xfe49f875d12a2 0x17e00488ff002a 0x26fa03ac5e5000d) (w 0x23944bd89851cd2 0x1d6402f802c80ef 0xc642808950805b 0x32243f289cb1066))) (q (q (w 0x320c431893f1916 0x261404fc03312fe 0x34004800111fe 0x74c1ec80b5005a) (w 0x402f8efd002a 0x41778c9c802b 0x54000802f000e 0x16fc1ac8112805b)) (q (w 0x26144b68951127e 0xf601e893e80bf 0xf44a8875d00ed 0xf6016800911fe) (w 0x1d6401e40778eb6 0x282c03d81c6807b 0x27c18088eb11be 0x23fc2668047007a))))) (q (q (q (q (w 0xf6400080b500ee 0xbc0048015005a 0x23fa00ac0150002 0xe540888009007e) (w 0x5418a8001002a 0x563ab80098002 0x8c03a80cf0afd 0x3bf40038009076e)) (q (w 0x1272016c0150002 0x23ac4b9895701da 0x25b2017c009076e 0x24b401789511976) (w 0xbe00483b711fe 0x2340498cbb0131 0x1d4067802f016e 0xf641db80b50046))) (q (q (w 0x2401680ab002a 0x540008efd000e 0x24fc6d18cc6805b 0x241db800105de) (w 0x2bda016c007005a 0xb400480010eae 0x2400a83948013 0x16cc0a040018002)) (q (w 0xd844c283890f0a 0x73c004c001019a 0x5649f87110192 0x27f41da87a51ec9) (w 0x54006402d853a 0xcbc05a82e7005a 0x5600380011d52 0x240e7808f1295)))) (q (q (q (w 0x2638883d90192 0xecc0e180d501fd 0x159432383f70712 0x2d400481710f76) (w 0x26c3888ea9065e 0x340038001002a 0x466984028013 0x1c1426d40158a32)) (q (w 0xca43f4402f800e 0x41a58989064a 0x25ea01ec0331826 0x239401e80a9142e) (w 0x9d44a6875d0eea 0x24b44b6805f0ee2 0x32433c898503a6 0x3aa401180090692))) (q (q (w 0xfe003803307b2 0x32401f806f005d 0xbe004800107b2 0x1c1978dcf09c1) (w 0x1aa43b8402f805e 0x14bc496841d0272 0xfe28c80010696 0x2d4017804780e6)) (q (w 0x8c754893f07b2 0xeda017c0070012 0xf6405a802f008e 0x3aa449f80230012) (w 0x4aa011c00d000e 0xcbc1d783f5073a 0x1a4308402f800e 0x1dc427b87751916)))))) (q (q (q (q (q (w 0x41a5896d12fe 0xac49680478066 0x41ec80df005e 0xbe00380090046) (w 0x136c08a8d9d0149 0x1dc4064869b1c4a 0x26144bf8c8b0eea 0x3aa41ec834b127e)) (q (w 0xbc123800900ca 0xcc00380230002 0x1cc01f893e80d3 0xbc123802b00d2) (w 0x475483d9016a 0xae00380090046 0xfcc03c81650985 0xd7c680839d059a))) (q (q (w 0xcbc1db89fd076a 0xac006402f800e 0x40048023005e 0x1042d980da8013) (w 0xd841c483c10f0a 0x144a011c001019a 0xae20d868d01a2 0xf541f881470d1e)) (q (w 0xd9413583611426 0x1d9c017c001019a 0x8a01fc001019a 0x8e00080cd077e) (w 0x106003819f01e1 0x2614034c0230191 0x51c364802a80ef 0x284c1ea878307e2)))) (q (q (q (w 0xd9413583610712 0x1d9a015c001019a 0x40158079819a 0x261403dc0c90057) (w 0x3403bc00900ee 0x1c4405a8134811b 0x24e004812c811f 0x1c4405a81110269)) (q (w 0x2452046c08d0133 0x1a403d409b829a 0x26404940698012 0xd92034c98500d2) (w 0x11fa049c0cd0172 0xd9430e8b890206 0x86c1af878f081e 0x38042d1859f0192))) (q (q (w 0x23403b80690002 0x3403b808f0012 0x3ee43f980e680d3 0x1464000834b0732) (w 0x26843b88775047a 0x10c03440779a1a 0xc7c0034069801a 0x23e18e8006811b)) (q (w 0x1a04cc32d000d 0x68c003409f833e 0x29616380068147 0x1a054c0330335) (w 0x1fc003407d80fa 0x2ae4fc800680ff 0x1a057ca29000d 0x2df400340b3858a))))) (q (q (q (q (w 0x2e60198e24816f 0x1a067c26f000d 0x3e4400340d58596 0x39e583800681b7) (w 0x1a076c5ff000d 0x384c00340f193ba 0x3ee07d800681ff 0x1a082c459000d)) (q (w 0x3ba400341078dc2 0x43675880068213 0x1a089cf9d000d 0xcc34541179c8e) (w 0x47e6a88006823b 0x1a092c187000d 0xcc13a41298276 0x4ee09e8006826b))) (q (q (w 0x1a09ec1a5000d 0xcc024414d85fe 0x12661a80068067 0xb7a003c54b000d) (w 0x3e406a87551a02 0x1f401087710d36 0x8600480690002 0xe5c3c180330071)) (q (w 0x304c27880b505fa 0x24fc4b68917129a 0x150400483b7130a 0x1aa402940338042) (w 0x1cc4a687710732 0x245c2dc87851a7a 0x2405a898512da 0x84019875500d2)))) (q (q (q (w 0x15f425387d28043 0x147c087880b047a 0x289c02587750b6a 0x41a589510ee2) (w 0x25441ed89168067 0x244c2802112da 0xcc4b64039876e 0x3e2010c0390042)) (q (w 0x1a4a019c69b01ca 0x3c407381430776 0x444680877101f2 0x1d470080ff01aa) (w 0x1a4004800100fa 0x7cc27040398042 0x12e1db869b01f2 0x1a401080d58ee2))) (q (q (w 0x14a072c0010012 0x8f44d080731ad2 0x2d448b8d0d0eea 0x1a43ae88e50012) (w 0x1d544c280e50072 0x17409240398ee2 0x844a884e11502 0x115c0e740538072)) (q (w 0x2d44a889850b92 0x1d5c02ec93f0072 0x8403a893f00a6 0x113c40881be80a7) (w 0x1e0c6ae87dd0fa6 0x34343c2898b012a 0x261448b839705fa 0x2405a895111ca))))))) (q (q (q (q (q (q (w 0x1d449f80390c0e 0x73a039c0530042 0x3d44bd4095816a 0x25448b895111ca) (w 0x24fc0298073076e 0xe4010800900ea 0x1aa44b3829280a7 0x245c686898712fe)) (q (w 0x254449f89850a2e 0x2403483b701c6 0x292010c0390042 0x172403e8947011a) (w 0x244a8898500ba 0x17601080690072 0xab43ec87f70151 0x6d400d801703b2))) (q (q (w 0x22b428f805b1532 0x245c4a888e512f6 0x26ac4bf86a91da2 0xe40048069016a) (w 0x1743ab802100a6 0x6e03480b0802f 0x5e00d80170ee1 0x8344a8401b8eb6)) (q (w 0x1d4c029c9850043 0x39400b80390012 0x4da004c00d0036 0x25fc00bc00101da) (w 0x2d9c101401b809e 0x11240d3801f029a 0x123c20a81d10462 0x1c3ae89d7084a)))) (q (q (q (w 0xa740948097027a 0x407680090132 0x173c1d487848073 0x314c2d184a280b7) (w 0x35f46868d5d12da 0x13c33c88e5072e 0x1d740768917130a 0x1a6c01c8001009e)) (q (w 0x2ba02ec04f0036 0x396c053806995f2 0x16420a818513d2 0x4f40038425091e) (w 0x26414e8129012e 0x4076869b0012 0x17243204073809e 0x19e44c289510a3e))) (q (q (w 0x6e00d805d009e 0x2401c875d00a9 0x154039831480ab 0x13c34d80090036) (w 0x41409e401b92fe 0x6c013897e80ab 0x2c04001401b809e 0xea448b81230cfa)) (q (w 0x26147348a17072e 0x74c3ae875511ca 0x6c4bd86a90e22 0x1e34071896c8007) (w 0x25ec38889851cea 0x18b400788d480bb 0x1543ab835f000e 0x4a404b89fd076a))))) (q (q (q (q (w 0x147c00080090132 0x2f8a003c951076e 0xabc75e8c9504f6 0x264c21f804d055a) (w 0x1d5c472862d0122 0x171c0038315122e 0x1741db851f05a6 0x22344bd800312a2)) (q (w 0x2400d86a70d52 0x1ac401c4003809e 0x22457c4007812e 0x2b468d81e107e6) (w 0x44c00483af1cb6 0x30a007c0010132 0xf43ba40038006 0x3b6200dc96d02a2))) (q (q (w 0x2f201cc0a3052e 0x11c05c87db0032 0x1dd43538d690fda 0x25b400d8151197a) (w 0x22344728efd09c2 0x241a58119130a 0x1d7433c83d903a6 0x66000869b0072)) (q (w 0x14bc11e84ad0271 0x1464000834b0eea 0x24fc1ec80190037 0xec458740198006) (w 0x6600c87708073 0x2c0b78b2d025d 0x322005c0ab053a 0x16cc06240198032)))) (q (q (q (w 0x3340a08e5b06c2 0x1dc2023c0010012 0x69c595401b8036 0x17c05084e10076) (w 0x24fc1ec801b008e 0xe400480030032 0xba00cc0c90002 0x400c80790eba)) (q (w 0x31cc6868d428077 0x1dd43b8823d0036 0xc388803b127e 0x1c54308403b8cf2) (w 0x25b43c1815b12fe 0x26140258917072e 0x2394004888d0002 0x1d7400c803b0ee2))) (q (q (w 0x142448cd68077 0x11ac42a880b1422 0x12b401487d300ee 0x2644030837d130a) (w 0x6c3ba877118e6 0x1d7401d8519198e 0x41a5888d127e 0x19e400c80030012)) (q (w 0xee0118984800b 0xdf42978d430ee1 0x245c07787751a1a 0x1e401d802e8097) (w 0x4388893f0096 0x6400180050cf2 0x15c3eb897e8033 0x2e411e8a0d1146)))))) (q (q (q (q (q (w 0x1dc43ba89850262 0x150c28b80010696 0x1400c8951127e 0x24fa002c0c90006) (w 0x100401a40038006 0x1f4c42a880b19ae 0x331c3b884ad0052 0x1dd4297837f06fa)) (q (w 0x1464000834b0036 0xedc33c80030033 0x432001c0c9000a 0x35a002c12b1a02) (w 0x1bc0aa80e90f76 0xf6408c87710d36 0x25e2014c0030002 0x24033894f0b92))) (q (q (w 0x140148184805f 0x4fa014c0030002 0x11d406683650436 0x1e3c68080ce806b) (w 0x43b8869b1366 0x12e3ae803b8006 0xb94059404d8052 0xd941b08d01019e)) (q (w 0x644000404f819a 0x5b42c140578012 0x1bc407086950902 0x380410d810106ca) (w 0x13c02b87710d36 0x4014804d0006 0x15e35880fa809b 0xa6014804d0075)))) (q (q (q (w 0xa401dc019127d 0x13600081190cf2 0x8e4c2802300f5 0xa433c803b009a) (w 0x25740da8080809b 0x1ac45c898f1132 0x16cc05083890f0a 0xe40a08e5b06c2)) (q (w 0xa4026800307b2 0x8c00080cd0012 0xa633c80290076 0x136595821b010d) (w 0x11d434d846d0062 0x27202ec0010ee2 0x259c4c4405f80da 0x56c6b7805f12b2))) (q (q (w 0x24446896d130a 0x83c0718061922e 0xa4001800900ba 0x25ec2e0899080bb) (w 0xf46b488ad006e 0x1d740a8813511ca 0x8f41ec888d12da 0xf60048771130a)) (q (w 0x1a6c01e804d09c1 0x433c87750ee2 0xa4001805d127e 0x83c06a8060807b) (w 0xa40008003007a 0x140c2403d8012 0xa040ea8012809b 0x3114456897f1cd2))))) (q (q (q (q (w 0x245c10780610c0e 0xf44a88001009a 0xa40018009111a 0x76a009c98512f6) (w 0x2fc63c83470152 0x22b44bf8e69036a 0x1fa43ea8815109e 0x25ec02d87f30652)) (q (w 0x142a088e5111a 0x4c00180090002 0x20201ec9850052 0x263c2de81b5075a) (w 0x32c04182d31172 0x14472803d12a2 0x4001834b07b2 0x4c0048029111a))) (q (q (w 0x3aa01ec04b0053 0x15f440b8489004a 0x2834045814b0182 0xd2c68285c91632) (w 0x2614169851f0002 0xa448b803d12a2 0x4c004888d0cf2 0x32433c80130076)) (q (w 0x142012c0430027 0x4240818755066e 0x2cac09e82a100fe 0xed401c800515fe) (w 0x400983b713fa 0x160018009004a 0x6cc40c80a90621 0x2f8c4e687e1036e)))) (q (q (q (w 0x320464582d30b8e 0x245c4bf89511da2 0x1d5444688ad12f6 0x83c0128013076e) (w 0xec0018009000a 0x32400983b70cf2 0x4f403f81328007 0x1a140f68d89034e)) (q (w 0x400186ed1402 0x1eec0348360800b 0x41c085813b034e 0x243328097053a) (w 0x1406440138002 0x6408c8046800b 0x19e40028001127e 0x5c02740058192))) (q (q (w 0x8420140178002 0xc3ac80198eb6 0x15a012c005002e 0x198c3ad80bb04b2) (w 0x1a1470040298012 0x1d6c015403d8dda 0x1401d80030806 0x1606480250cf2)) (q (w 0x11d423681f30061 0x963b8869b09b6 0x279a015c0010006 0x261444689510106) (w 0xc3ac80030012 0x1d6c001402b8056 0xae01580c8808f 0x4025ca0109b5)))))))) (q (q (q (q (q (q (w 0x24fc00d80c9009b 0x6e001802b07b2 0x13e04f81c51ea5 0x104c20d80d100e1) (w 0x86c1f8814709c2 0x3f43c78b3506c2 0x1d6c34d80330e02 0x13c00d80050056)) (q (w 0xec3b880010006 0x212028c02b0cf2 0x14028801b8036 0x12c00140518006) (w 0x484285404b8002 0x1d9c10d811707e2 0x1c0407e878f166a 0xc000869b0066))) (q (q (w 0x24002804704b2 0xec3b880510096 0x6a015c02b0cf2 0x16001802b000a) (w 0xe00287530005 0x612002c0350001 0x1e0138007001e 0x2a001c0030019)) (q (w 0x2e3dd80390132 0x2e2007c5191321 0xba408f401b895a 0x2cba013c0010012) (w 0xae1b0835f01ee 0xda019c09b121d 0x1140b3805f02b2 0x265c01989671902)))) (q (q (q (w 0x40c23a40358012 0x424089828b08a6 0x38040168097027a 0x26405b81050252) (w 0x2c471380070002 0x49c08440078006 0x155c21385090a7e 0xf540a380d0806f)) (q (w 0x2d8413583610846 0x401b80310236 0xde2ab80030c9e 0xdc11180490f1d) (w 0xde00080ed0eba 0x1d0429d81ef08f9 0x2cb401880590a12 0x36c052807f0212))) (q (q (w 0x23c0208e0101a6 0xdc00080ed0c9e 0x2c4713821f000e 0x2c401b81850006) (w 0x1c001821f1c4e 0xc05880430192 0xf640378118800f 0xc71380b10016)) (q (w 0x472005c00d0002 0x2a443ba8771095a 0x41a5800b12a2 0xf640068007127e) (w 0x724016400b80c6 0x389c05880010016 0xfa005c003043e 0xc058875d025a))))) (q (q (q (q (w 0x314a005c9850016 0x8f44a8898b0a86 0x1dd43b886790016 0x1c49f84110192) (w 0x952005c00d0006 0x31cc3ba8771001e 0x433c8093039e 0x2c400580c9001f)) (q (w 0x34003893f0822 0x2c400680430006 0x2e00980078006 0x4e00580170191) (w 0x1d640058019000d 0x24446400b800e 0x4c00580c8802f 0x4e02680068017))) (q (q (w 0x2405984d90149 0x36400340198002 0x514017402d8002 0x1d64017c0070c62) (w 0x32438880070806 0x1d6c1ec80c7005a 0x1054068402d800e 0x3a743468b6d033a)) (q (w 0x5041b08365165a 0x1d6c08c80cd01e6 0x1c00f8e6f01ba 0x6400480990002) (w 0x544b6401f8132 0x3240038001003a 0x2c49f802d003e 0x760648023002b)))) (q (q (q (w 0x5c56c800f12d9 0x1c442018917127e 0x32400e80150016 0x1a005c0070ea6) (w 0x2aa200ac001004a 0x1542138109091e 0x4003804f012e 0x1d6c3ac801500a6)) (q (w 0x1c00580030692 0x31cc08a801a802b 0x4c66387750ee2 0x5e000834b07b2) (w 0x28c34d87330f1d 0x13843b8802b0436 0x2c3ac803504da 0x6e003875b0002))) (q (q (w 0x261400d80110041 0x1d6c00a893f002e 0x460058003000e 0x39ac24581ef09e9) (w 0x42406f844b0a9a 0x44c04b80551c02 0x408281290132 0xc1a480070c9e)) (q (w 0x540428006802b 0x6200ac0110016 0x21400a80110132 0x2e00580070022) (w 0x2e0058753000d 0xbc1ec80d30051 0x43ad8005007a 0x1c3ac8985068a)))))) (q (q (w 0x2c001806517b6 0x3c01780128003 0x26141a283d9004e 0x24fc00380650eb2) (w 0x1600580030002 0x3c0198e930291 0x1d64000893f000a 0xd1403280070012)) (w 0x3240058003130a 0xf9400680070ea6 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h94 h110 h114 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R u1 Z1647 1),Z2432⟩,⟨⟨(R Z468 u66 66),Z4018,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1181,Z1852,Z2710⟩,⟨⟨(R Z627 u69 69),Z4084,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2042,Z2845⟩,⟨⟨(R u1 Z804 1),(R (R Z4150 u50 50) u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,(R (R (R Z2300 u46 46) u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3505,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1045,Z1720,Z2481⟩,⟨⟨Z506,Z4035,Z506,Z506⟩,(R Z1212 u72 72),(R Z1903 u69 69),Z2757⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4100,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1405,(R u57 Z2078 57),Z2889⟩,⟨⟨Z876,Z4166,Z876,Z876⟩,Z1547,(R u110 Z2367 110),Z3294⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3613,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),Z1763,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,(R (R Z1293 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z723 71),Z4117,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,Z2170,Z2911⟩,⟨Z925,Z1572,Z2389,Z3313⟩⟩,⟨⟨⟨Z425,Z3752,Z425,Z425⟩,(R u71 Z1139 71),Z1800,Z2667⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2000 71),Z2819⟩,⟨⟨(R Z763 u8 8),(R (R Z4133 u50 50) u114 114),(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2258,Z3052⟩,⟨Z978,(R (R Z1610 u64 64) u160 160),Z2412,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u1 Z1655 1),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z477,Z4022,Z477,Z477⟩,(R Z1189 u8 8),(R Z1875 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z633,Z4088,Z633,Z633⟩,Z1388,Z2049,Z2854⟩,⟨⟨(R Z814 u145 145),Z4154,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1534,(R u110 Z2311 110),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3545,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1056 u69 69),(R Z1741 u66 66),(R u57 Z2503 57)⟩,⟨⟨Z513,Z4039,Z513,Z513⟩,(R u57 Z1226 57),(R u6 Z1918 6),Z2768⟩,⟨⟨(R u7 Z694 7),Z4104,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z2086,Z2895⟩,⟨(R (R Z896 u66 66) u114 114),Z1553,(R u110 Z2372 110),Z3301⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),Z1774,(R u123 Z2638 123)⟩,⟨⟨Z564,(R (R Z4056 u50 50) u114 114),Z564,Z564⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2806⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,Z2188,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z931,Z1578,Z2394,Z3318⟩⟩,⟨⟨⟨Z437,Z3767,Z437,Z437⟩,(R u71 Z1148 71),Z1828,Z2683⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,Z1365,Z2005,Z2824⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,Z1482,Z2264,(R u123 Z3087 123)⟩,⟨Z985,Z1620,Z2416,Z3382⟩⟩⟩,⟨⟨⟨⟨Z141,Z3472,Z141,Z141⟩,Z1031,(R u65 Z1673 65),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,Z1194,Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4092,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R Z2060 u72 72),Z2859⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4158,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1538,(R u110 Z2358 110),Z3246⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3581,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1065 6),(R (R Z1745 u66 66) u114 114),Z2594⟩,⟨⟨(R Z525 u67 67),Z4043,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1234 57),(R u70 Z1938 70),Z2782⟩,⟨⟨(R u7 Z701 7),Z4108,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2902⟩,⟨Z903,Z1562,(R u110 Z2381 110),Z3305⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3663,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),Z1780,Z2652⟩,⟨⟨Z570,Z4060,Z570,Z570⟩,Z1328,(R u7 Z1977 7),Z2810⟩,⟨⟨Z746,(R (R Z4125 u50 50) u114 114),Z746,Z746⟩,Z1436,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z950 u67 67),Z1583,Z2399,Z3323⟩⟩,⟨⟨⟨Z450,Z3823,Z450,Z450⟩,(R u71 Z1155 71),Z1839,Z2693⟩,⟨⟨Z610,Z4076,Z610,Z610⟩,Z1376,Z2022,Z2835⟩,⟨⟨Z784,Z4142,Z784,Z784⟩,Z1486,Z2268,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z990,Z1633,Z2421,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3491,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1037,Z1695,(R u110 Z2473 110)⟩,⟨⟨(R Z496 u3 3),Z4031,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1202,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4096,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1396,(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4162,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1543,(R u110 Z2362 110),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3602,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),Z1751,Z2610⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4047,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1275,(R u110 (R u70 Z1946 70) 110),Z2793⟩,⟨⟨(R u71 Z714 71),Z4113,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u110 Z2154 110),Z2907⟩,⟨Z913,Z1566,Z2385,Z3309⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R Z1796 u67 67),Z2656⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1993 71),Z2814⟩,⟨⟨Z755,Z4129,Z755,Z755⟩,(R (R Z1453 u61 61) u157 157),Z2253,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z973 u148 148),Z1587,Z2408,Z3352⟩⟩,⟨⟨⟨Z459,Z3868,Z459,Z459⟩,Z1168,Z1848,Z2700⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,Z1380,(R Z2033 u8 8),Z2839⟩,⟨⟨(R Z791 u72 72),Z4146,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1491,Z2274,(R u110 Z3198 110)⟩,⟨Z997,(R Z1637 u94 94),Z2427,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,(R u1 Z1649 1),Z2433⟩,⟨⟨(R Z469 u66 66),Z4019,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1184 u8 8),Z1860,Z2713⟩,⟨⟨(R Z628 u69 69),Z4085,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,Z2043,Z2846⟩,⟨⟨(R u1 Z806 1),(R (R Z4151 u50 50) u114 114),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3517,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1048,Z1721,Z2486⟩,⟨⟨Z507,Z4036,Z507,Z507⟩,(R u57 Z1220 57),Z1905,Z2761⟩,⟨⟨Z686,Z4101,Z686,Z686⟩,Z1406,(R u57 Z2080 57),Z2890⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,Z1549,(R u110 Z2368 110),Z3298⟩⟩,⟨⟨⟨Z368,Z3632,Z368,Z368⟩,(R u70 Z1093 70),(R Z1768 u3 3),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1309,Z1958,Z2803⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2181,(R u57 Z2926 57)⟩,⟨Z926,Z1573,Z2390,Z3315⟩⟩,⟨⟨⟨Z431,Z3754,Z431,Z431⟩,(R u71 Z1142 71),(R (R Z1820 u44 44) u164 164),Z2679⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,Z1354,(R u71 Z2002 71),Z2820⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,(R (R Z1478 u94 94) u125 125),Z2261,(R u123 Z3083 123)⟩,⟨Z979,(R (R Z1612 u64 64) u160 160),Z2413,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u1 Z1656 1),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,Z1190,Z1879,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z635 6),Z4089,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,Z2051,Z2855⟩,⟨⟨(R u65 Z821 65),Z4155,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,(R (R Z2328 u105 105) u125 125),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R (R Z1742 u66 66) u114 114),(R u57 Z2505 57)⟩,⟨⟨(R Z521 u67 67),Z4040,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1229 57),(R u6 Z1921 6),(R Z2776 u50 50)⟩,⟨⟨(R u7 Z695 7),Z4105,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,Z2117,Z2896⟩,⟨Z898,Z1555,(R u110 Z2374 110),Z3302⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1105 u94 94),Z1775,(R u123 Z2640 123)⟩,⟨⟨Z565,Z4057,Z565,Z565⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u7 Z1973 7),Z2807⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R Z945 u67 67),Z1579,Z2395,Z3319⟩⟩,⟨⟨⟨Z440,Z3810,Z440,Z440⟩,(R u71 Z1150 71),Z1829,Z2690⟩,⟨⟨(R Z601 u5 5),Z4073,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1366 123),Z2011,Z2829⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,Z1483,Z2265,Z3096⟩,⟨Z986,Z1621,Z2418,Z3384⟩⟩⟩,⟨⟨⟨⟨Z161,Z3473,Z161,Z161⟩,Z1032,(R u65 Z1679 65),Z2470⟩,⟨⟨Z490,Z4028,Z490,Z490⟩,Z1196,Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4093,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R Z2061 u72 72),Z2860⟩,⟨⟨Z845,Z4159,Z845,Z845⟩,Z1539,(R u110 Z2359 110),Z3247⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3586,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1067 6),Z1746,Z2598⟩,⟨⟨(R Z526 u67 67),Z4044,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1235 57),(R u110 (R u70 Z1940 70) 110),Z2783⟩,⟨⟨(R u7 Z703 7),Z4109,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2903⟩,⟨Z905,Z1563,Z2382,Z3306⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3665,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1120 7),Z1783,Z2653⟩,⟨⟨Z572,Z4061,Z572,Z572⟩,Z1333,(R u7 Z1978 7),Z2811⟩,⟨⟨Z749,Z4126,Z749,Z749⟩,(R Z1449 u157 157),(R u123 Z2213 123),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z951,Z1584,Z2401,Z3327⟩⟩,⟨⟨⟨Z451,Z3824,Z451,Z451⟩,(R u71 Z1156 71),Z1841,(R Z2694 u114 114)⟩,⟨⟨Z612,Z4077,Z612,Z612⟩,Z1377,Z2023,Z2836⟩,⟨⟨(R Z786 u72 72),Z4143,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1487,Z2269,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z992,(R Z1634 u94 94),Z2422,Z3390⟩⟩⟩,⟨⟨⟨⟨Z187,Z3495,Z187,Z187⟩,Z1039,Z1698,(R u110 Z2475 110)⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,Z1204,(R Z1900 u69 69),Z2753⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4097,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1402,(R u57 Z2072 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4163,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1544,(R u110 Z2363 110),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3608,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),Z1752,Z2613⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4048,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1286,(R u70 Z1947 70),Z2794⟩,⟨⟨(R u71 Z717 71),Z4114,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R u110 Z2156 110),Z2908⟩,⟨Z916,Z1569,Z2386,Z3310⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3696,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R Z1797 u67 67),Z2657⟩,⟨⟨Z577,Z4065,Z577,Z577⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1994 71),Z2815⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,(R (R Z1454 u61 61) u157 157),Z2254,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R Z975 u148 148),Z1590,Z2409,Z3353⟩⟩,⟨⟨⟨Z460,Z4015,Z460,Z460⟩,Z1172,Z1849,Z2703⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1381,(R Z2034 u8 8),Z2840⟩,⟨⟨(R u1 Z795 1),(R (R Z4147 u50 50) u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2276,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z998,Z1638,Z2429,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,(R u1 Z1650 1),Z2434⟩,⟨⟨(R Z472 u66 66),Z4020,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1186 u8 8),Z1869,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z630 u69 69),Z4086,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1386,Z2045,Z2847⟩,⟨⟨(R u1 Z808 1),(R (R Z4152 u50 50) u114 114),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1502,(R u110 Z2304 110),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3519,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1051 u69 69),Z1724,(R u57 Z2499 57)⟩,⟨⟨Z510,Z4037,Z510,Z510⟩,(R u57 Z1223 57),(R u6 Z1912 6),Z2762⟩,⟨⟨(R u7 Z688 7),Z4102,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,(R u57 Z2081 57),Z2891⟩,⟨(R (R Z894 u66 66) u114 114),Z1550,(R u110 Z2369 110),Z3299⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3635,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),(R Z1769 u3 3),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z558,Z4053,Z558,Z558⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u7 Z1965 7),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z2183,(R u57 Z2927 57)⟩,⟨Z928,Z1575,Z2392,Z3316⟩⟩,⟨⟨⟨Z433,Z3756,Z433,Z433⟩,(R u71 Z1144 71),(R (R Z1824 u44 44) u164 164),Z2680⟩,⟨⟨Z592,(R (R Z4070 u50 50) u114 114),Z592,Z592⟩,(R u123 Z1355 123),(R u71 Z2003 71),Z2821⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2262,(R u123 Z3085 123)⟩,⟨Z981,(R (R Z1613 u64 64) u160 160),Z2414,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R u1 Z1658 1),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z480,(R (R Z4025 u50 50) u114 114),Z480,Z480⟩,Z1191,Z1881,Z2736⟩,⟨⟨(R u6 Z638 6),Z4090,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,Z2054,Z2857⟩,⟨⟨(R u65 Z824 65),Z4156,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1536,(R u110 Z2356 110),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3550,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),(R (R Z1743 u66 66) u114 114),(R u57 Z2506 57)⟩,⟨⟨(R Z522 u67 67),(R (R Z4041 u50 50) u114 114),(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1231 57),(R u6 Z1924 6),(R Z2779 u50 50)⟩,⟨⟨(R u7 Z697 7),(R (R Z4106 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,Z2126,Z2897⟩,⟨Z900,Z1558,(R u110 Z2377 110),Z3303⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,Z1777,(R Z2643 u113 113)⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,(R (R Z1321 u94 94) u122 122),(R u7 Z1974 7),Z2808⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1429,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R Z948 u67 67),Z1581,Z2396,Z3320⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3816,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1152 71),Z1834,Z2691⟩,⟨⟨(R Z602 u5 5),Z4074,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1369 u89 89),Z2016,Z2833⟩,⟨⟨Z778,(R (R Z4140 u50 50) u114 114),Z778,Z778⟩,Z1484,Z2266,(R Z3104 u122 122)⟩,⟨Z987,Z1622,Z2419,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3488,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1034,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,Z1198,Z1890,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4094,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,(R Z2063 u72 72),Z2862⟩,⟨⟨Z847,Z4160,Z847,Z847⟩,Z1540,(R u110 Z2360 110),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3598,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1748,Z2606⟩,⟨⟨Z527,Z4045,Z527,Z527⟩,Z1237,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u7 Z704 7),Z4111,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2904⟩,⟨Z907,Z1564,Z2383,Z3307⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3670,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1784,Z2654⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,Z1336,(R u71 Z1988 71),Z2812⟩,⟨⟨Z751,Z4127,Z751,Z751⟩,(R (R Z1450 u61 61) u157 157),(R Z2218 u105 105),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z964,Z1585,Z2404,Z3328⟩⟩,⟨⟨⟨Z453,Z3854,Z453,Z453⟩,Z1158,Z1846,(R Z2695 u114 114)⟩,⟨⟨Z613,Z4078,Z613,Z613⟩,Z1378,Z2025,Z2837⟩,⟨⟨(R Z787 u72 72),Z4144,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1488,Z2272,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z994,(R Z1635 u94 94),Z2424,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3500,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1041,Z1704,(R u110 Z2476 110)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,Z1207,(R Z1901 u69 69),Z2755⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z872,Z4164,Z872,Z872⟩,Z1545,(R u110 Z2365 110),Z3292⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1754,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4049,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u110 (R u70 Z1949 70) 110),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z720 71),Z4115,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u110 Z2161 110),Z2909⟩,⟨(R Z919 u3 3),Z1570,Z2387,Z3311⟩⟩,⟨⟨⟨Z421,Z3703,Z421,Z421⟩,(R u7 Z1129 7),(R Z1798 u67 67),Z2664⟩,⟨⟨Z578,Z4066,Z578,Z578⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),Z2817⟩,⟨⟨(R Z760 u8 8),Z4131,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1468,Z2255,(R u123 (R u121 Z3041 121) 123)⟩,⟨(R Z976 u148 148),Z1595,Z2410,Z3372⟩⟩,⟨⟨⟨Z463,Z4016,Z463,Z463⟩,Z1176,Z1850,Z2704⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1382,Z2038,Z2841⟩,⟨⟨(R u1 Z798 1),(R (R Z4148 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3211⟩,⟨Z999,(R Z1639 u94 94),Z2430,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3443,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1004,(R u1 Z1653 1),Z2435⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R Z1187 u8 8),(R Z1874 u5 5),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z631 u69 69),Z4087,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1387,Z2048,Z2853⟩,⟨⟨(R u1 Z811 1),Z4153,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,(R u110 Z2306 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1053 u69 69),Z1730,(R u57 Z2502 57)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,(R u57 Z1225 57),(R u6 Z1915 6),Z2767⟩,⟨⟨(R u7 Z691 7),Z4103,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u57 Z2083 57),Z2892⟩,⟨(R (R Z895 u66 66) u114 114),Z1552,(R u110 Z2371 110),Z3300⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1773,(R u123 Z2625 123)⟩,⟨⟨Z559,Z4055,Z559,Z559⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u7 Z1967 7),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,Z2185,(R u57 Z2928 57)⟩,⟨Z929,Z1576,Z2393,Z3317⟩⟩,⟨⟨⟨Z434,Z3757,Z434,Z434⟩,(R u71 Z1146 71),(R (R Z1825 u44 44) u164 164),Z2681⟩,⟨⟨Z596,Z4071,Z596,Z596⟩,(R u123 Z1357 123),(R u71 Z2004 71),Z2823⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2263,(R u123 Z3086 123)⟩,⟨Z984,Z1618,Z2415,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3470,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1027 u5 5),(R u65 Z1670 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,Z1193,Z1884,Z2742⟩,⟨⟨(R u6 Z641 6),Z4091,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R Z2059 u72 72),Z2858⟩,⟨⟨(R u65 Z830 65),Z4157,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R u110 Z2357 110),(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3555,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),(R (R Z1744 u66 66) u114 114),(R Z2511 u50 50)⟩,⟨⟨(R Z524 u67 67),Z4042,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1232 57),(R u70 Z1935 70),Z2781⟩,⟨⟨(R u7 Z700 7),Z4107,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2898⟩,⟨Z902,Z1561,(R u110 Z2380 110),Z3304⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3651,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1116 7),Z1778,Z2647⟩,⟨⟨Z569,Z4059,Z569,Z569⟩,Z1322,(R u7 Z1976 7),Z2809⟩,⟨⟨Z739,Z4124,Z739,Z739⟩,Z1434,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u123 (R u121 Z3028 121) 123)⟩,⟨(R Z949 u67 67),Z1582,Z2398,Z3321⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3817,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1153 71),Z1837,Z2692⟩,⟨⟨Z609,Z4075,Z609,Z609⟩,Z1375,Z2019,Z2834⟩,⟨⟨Z781,Z4141,Z781,Z781⟩,Z1485,Z2267,Z3158⟩,⟨Z989,Z1623,Z2420,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3489,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1035,Z1693,(R u110 Z2472 110)⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1200,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),(R (R Z4095 u50 50) u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u57 Z2067 57),Z2863⟩,⟨⟨Z856,Z4161,Z856,Z856⟩,Z1541,(R u110 Z2361 110),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3599,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),Z1749,Z2607⟩,⟨⟨Z528,Z4046,Z528,Z528⟩,Z1269,(R u70 Z1944 70),Z2788⟩,⟨⟨(R u7 Z706 7),Z4112,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2906⟩,⟨Z911,Z1565,Z2384,Z3308⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3689,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1789,Z2655⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1339,(R u71 Z1991 71),Z2813⟩,⟨⟨Z752,Z4128,Z752,Z752⟩,(R (R Z1451 u61 61) u157 157),Z2251,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z972 u148 148),Z1586,Z2406,Z3351⟩⟩,⟨⟨⟨Z457,Z3866,Z457,Z457⟩,Z1163,Z1847,(R Z2697 u114 114)⟩,⟨⟨Z616,Z4079,Z616,Z616⟩,Z1379,Z2028,Z2838⟩,⟨⟨(R Z789 u72 72),Z4145,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,Z2273,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z995,(R Z1636 u94 94),Z2425,Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3501,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1043,(R (R Z1716 u2 2) u50 50),Z2479⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R Z1210 u72 72),(R Z1902 u69 69),Z2756⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4099,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1404,(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z873,Z4165,Z873,Z873⟩,Z1546,(R u110 Z2366 110),Z3293⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1760,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z721 71),(R (R Z4116 u50 50) u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2910⟩,⟨(R Z921 u3 3),Z1571,Z2388,Z3312⟩⟩,⟨⟨⟨Z424,Z3750,Z424,Z424⟩,(R u7 Z1130 7),Z1799,Z2665⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),Z2818⟩,⟨⟨(R Z761 u8 8),Z4132,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2256,(R u123 Z3050 123)⟩,⟨(R Z977 u148 148),(R (R Z1609 u64 64) u160 160),Z2411,Z3373⟩⟩,⟨⟨⟨Z466,Z4017,Z466,Z466⟩,Z1178,Z1851,Z2706⟩,⟨⟨Z625,(R (R Z4083 u50 50) u114 114),Z625,Z625⟩,Z1383,Z2040,Z2844⟩,⟨⟨(R u1 Z802 1),(R (R Z4149 u50 50) u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3231⟩,⟨Z1000,(R u1 Z1644 1),Z2431,Z3422⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
