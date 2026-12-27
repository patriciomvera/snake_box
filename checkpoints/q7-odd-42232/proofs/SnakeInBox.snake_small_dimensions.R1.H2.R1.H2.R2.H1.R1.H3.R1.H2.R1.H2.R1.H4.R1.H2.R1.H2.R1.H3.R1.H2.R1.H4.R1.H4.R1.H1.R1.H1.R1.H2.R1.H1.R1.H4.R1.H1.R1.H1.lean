import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2440891 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779568176) (lf 6644342821)) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 126457663250626) (lf 110016824881924623630434348)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 13893198023) (lf 141303419347153)) (node (node (lf 810742502202319010) (lf 136351925076026) (lf 810742502202319010) (lf 810742502202319010)) (lf 95507501207548606221221916) (lf 12765570287405265141786) (lf 141304358772929))) (node (node (node (lf 630829) (lf 3195187) (lf 630829) (lf 630829)) (lf 4094042157) (lf 141300197728433) (lf 16040911015)) (node (node (lf 84626873552489231146975240) (lf 3424615) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959857203) (lf 1044949476249747592) (lf 69826572574823)) (node (node (lf 12819095703) (lf 102265856147496) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 123709085556937) (lf 2089209)) (node (node (lf 100616656707747) (lf 119860189937736) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 68725987057741) (lf 9482761497348356702400))) (node (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 97322144410151951708749891) (lf 1117020816129196200)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 1053955576194228418) (lf 132507192090799)) (node (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 9150418326558640242840) (lf 51132995625029) (lf 208915598770268)) (node (node (lf 31339370061861) (lf 139652204838996) (lf 31339370061861) (lf 31339370061861)) (lf 69823350956063) (lf 140202833862863) (lf 3227913))) (node (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 117111747322053) (lf 130857655943338)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 105015642742935) (lf 1062963875027697860) (lf 62129856946257)) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 6510256153) (lf 1720444884026638398)) (node (node (lf 128105521225897) (lf 126458870415456) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 140752589668560) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 11806208974138999439392) (lf 195719646969892)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 5436416069) (lf 139104127639757)) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 16040714439) (lf 132506789224625)) (node (node (lf 98967590600869) (lf 116561118134336) (lf 98967590600869) (lf 98967590600869)) (lf 106115557187741) (lf 14899962010) (lf 141304224686305))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 7121298999747529801888) (lf 132506789404873)) (node (node (lf 88520954929289) (lf 3441003) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 50033081278531) (lf 69826572574767)) (node (node (lf 1318945) (lf 1376296) (lf 1318945) (lf 1318945)) (lf 106115288703129) (lf 1008921229322191048) (lf 2089143)) (node (node (lf 100617059360931) (lf 131954818023496) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697948) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 111063963566275) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524836) (lf 7315497035) (lf 140203907735759)) (node (node (lf 1008894837821505688) (lf 126455917625396) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638576115739) (lf 6241820693) (lf 141304224653501)) (node (node (lf 10920724719606218145800) (lf 1917034) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216672815) (lf 1008928926708908190) (lf 3260685))) (node (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 116561924391109) (lf 8389501035)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 6376005711) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 136351656640566) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 8120967241) (lf 141304358887647)) (node (node (lf 8560118009301034123428) (lf 138553498501216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 1153045214564843680) (lf 3490073)))) (node (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 106115691389105) (lf 56631493189671)) (node (node (lf 100065759912082) (lf 3514795) (lf 100065759912082) (lf 100065759912082)) (lf 132504104607917) (lf 128107132035269) (lf 1135039063399416012)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 66524816023577) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 56628003282983) (lf 126456722931776) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 53332555817045) (lf 141303956250817))) (node (node (node (lf 647215) (lf 3408183) (lf 647215) (lf 647215)) (lf 15906218155) (lf 9445602264933327044768) (lf 128108608430249)) (node (node (lf 101715631349897) (lf 3309933) (lf 101715631349897) (lf 101715631349897)) (lf 92484965266054652776169490) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 10625612834976808796184) (lf 128654135607336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136901614280857) (lf 5704933443) (lf 25233924152)) (node (node (lf 1035923583082487970) (lf 1736788) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1564735) (lf 69825498701903) (lf 3326211))) (node (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 5704818755) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 3408249) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 7315497029) (lf 140203773485263)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (lf 11584834533905444192282) (lf 1745092) (lf 16980476092)) (node (node (lf 128104447402149) (lf 2080894) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405495) (lf 6510338141) (lf 3211535))) (node (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 1468216364308684866) (lf 68726792478765)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 7449731147) (lf 141303419363565)) (node (node (lf 3020234789) (lf 109963645616186) (lf 3020234789) (lf 3020234789)) (lf 68723570860061) (lf 1549304248150851608) (lf 17114587327)) (node (node (lf 8560118009301034107016) (lf 136354877866086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 811075) (lf 3277083)))) (node (node (node (node (lf 13423018121) (lf 3178801) (lf 13423018121) (lf 13423018121)) (lf 3020251173) (lf 141300197744801) (lf 1612349146650951718)) (node (node (lf 18143619768341) (lf 3457381) (lf 18143619768341) (lf 18143619768341)) (lf 1080969475564880044) (lf 1044949476249747652) (lf 1135039063399170220)) (node (node (lf 14966595743) (lf 138548666662936) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 114912858317001) (lf 811091)) (node (node (lf 10846928735012546469922) (lf 138551351017536) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557138589) (lf 68725718605909) (lf 9482770506747171700928))) (node (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 5570601027) (lf 136904835670185)) (node (node (lf 828750302635278472) (lf 3375473) (lf 828750302635278472) (lf 828750302635278472)) (lf 33538930286629) (lf 120410416439491) (lf 110620845065368920025317422)) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 12470404363979179180050) (lf 141303956185273)) (node (node (lf 1384489) (lf 128657088397396) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 12913153249393756454942) (lf 3482023))) (node (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 11953868503918762827842) (lf 130857723322570)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437233557518980268054) (lf 15906480331) (lf 8855513644349823500462)) (node (node (lf 3422871587) (lf 109963377180726) (lf 3422871587) (lf 3422871587)) (lf 104466222637226) (lf 14295793812) (lf 210015244632158)) (node (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372719) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 127007486189767) (lf 68727060930637)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 14027448523) (lf 132507192074417)) (node (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 51133398278171) (lf 141304359002337)) (node (node (lf 58827831861283) (lf 136355146301546) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588483047582) (lf 6913024035) (lf 3178789))))) (node (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568160) (lf 7315431461)) (node (node (lf 30238247673875) (lf 3391835) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 1646665) (lf 139104396091627)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 14966972619) (lf 141303419347121)) (node (node (lf 94569275629730) (lf 138550948364346) (lf 94569275629730) (lf 94569275629730)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 141304224751857))) (node (node (node (lf 147339658756124) (lf 3227955) (lf 147339658756124) (lf 147339658756124)) (lf 7315267629) (lf 141300197728417) (lf 15503777959)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 1044949476249731208) (lf 62129856897103)) (node (node (lf 14966579351) (lf 105564391079976) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 132505178579145) (lf 2040039)) (node (node (lf 127004935774371) (lf 123158724870216) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 13356277955) (lf 1117024664621220008)) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608667668) (lf 1679437) (lf 140203907735783)) (node (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405433495704) (lf 51132995624981) (lf 208915598770236)) (node (node (lf 10920724719606218145828) (lf 1785946) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705591) (lf 140202833862815) (lf 3178765))) (node (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 112163609419970) (lf 1941613)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 12819292327) (lf 1695823) (lf 62129856946225)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 8120868937) (lf 1720444884026638398)) (node (node (lf 128104984289417) (lf 128657893703776) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309487) (lf 123709957996704) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 106115691421873) (lf 1603340847549022244)) (node (node (lf 100615582834835) (lf 3342687) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 44535120437257) (lf 139104127639725)) (node (node (lf 6375596059) (lf 1245208) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 16040845519) (lf 141303419117745)) (node (node (lf 1368103) (lf 1572928) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 122060489179290) (lf 141304224686273))) (node (node (node (lf 13691617436) (lf 3473717) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 9445602264933595545776) (lf 132506789404841)) (node (node (lf 88520954912905) (lf 3457387) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 12175256455500821782594) (lf 69826438324327)) (node (node (lf 53330676293663) (lf 119858042454056) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 1080978823360118984) (lf 1892535)) (node (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 105181121531399715324264476) (lf 3227907))) (node (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 1613893) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 3539315) (lf 120407060603027) (lf 120407060603027)) (lf 103366442524820) (lf 5436448837) (lf 140203907735727)) (node (node (lf 1008911880453079196) (lf 128654940913716) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11584834534455804051498) (lf 5704818709) (lf 17181941996)) (node (node (lf 10920724719606218129416) (lf 1966192) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216672799) (lf 1144037465621381278) (lf 3293453))) (node (node (node (lf 117108257235091) (lf 3293515) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 1630279) (lf 7315742797)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 7449747535) (lf 1657386792661942320)) (node (node (lf 2751766563) (lf 138550679928886) (lf 2751766563) (lf 2751766563)) (lf 33539064504349) (lf 6510157849) (lf 141304358756543)) (node (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 140752589553824) (lf 3162395)))) (node (node (node (node (lf 145140366901257) (lf 3244331) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 106115691389089) (lf 1612349146651181126)) (node (node (lf 100066162573463) (lf 3375461) (lf 100066162573463) (lf 100066162573463)) (lf 132504104607913) (lf 114912455598217) (lf 1135039063399415980)) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 56628540153895) (lf 128655746220096) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 53332555817037) (lf 141303956119745))) (node (node (node (lf 148439304618014) (lf 3424567) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 9445602263833815416992) (lf 136905372803273)) (node (node (lf 720660063086346376) (lf 3342701) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482805) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 10625756950164884652056) (lf 131952670539816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288604825) (lf 5704933395) (lf 17249018089)) (node (node (lf 1035927981128999074) (lf 119860995244116) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356244535) (lf 69825498701855) (lf 3350935))) (node (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 5167980613) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3424633) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 7315628109) (lf 140203773485231)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 14295793812) (lf 140754468831420)) (node (node (lf 128104984289447) (lf 123159932829786) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 53332690051153) (lf 3244303))) (node (node (node (lf 99516339658901) (lf 3342673) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 1468229558850879559) (lf 8389533805)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 6375989319) (lf 132507192107217)) (node (node (lf 3557105701) (lf 116560715481146) (lf 3557105701) (lf 3557105701)) (lf 35738221977645) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 811043) (lf 3211553)))) (node (node (node (node (lf 13423149193) (lf 3211569) (lf 13423149193) (lf 13423149193)) (lf 4094009387) (lf 106115557171361) (lf 16040927463)) (node (node (lf 13745439023113) (lf 3539301) (lf 13745439023113) (lf 13745439023113)) (lf 1080969475564880040) (lf 936859236700815496) (lf 1957999)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 123709085573321) (lf 811059)) (node (node (lf 10847144907794660253730) (lf 139650862661696) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139101174472885) (lf 68725718605901) (lf 9482770506747171569856))) (node (node (node (lf 13825851550) (lf 3391803) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 5033746499) (lf 1117024664621465800)) (node (node (lf 828750302635262088) (lf 3408241) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608782372) (lf 129207314800843) (lf 132507192090855)) (node (node (lf 123705863954585) (lf 100067638165556) (lf 123705863954585) (lf 123705863954585)) (lf 7084382990303170461848) (lf 1744981) (lf 140754200363192)) (node (node (lf 26940786663461) (lf 131955623329876) (lf 26940786663461) (lf 26940786663461)) (lf 35738356211743) (lf 123710025195727) (lf 3547567))) (node (node (node (lf 29139004465171) (lf 3195205) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 112713432342723) (lf 130857723322538)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 11437260579666835849238) (lf 14027432133) (lf 9372026984762097385646)) (node (node (lf 6644129827) (lf 116560447045686) (lf 6644129827) (lf 6644129827)) (lf 104466222637210) (lf 14295793812) (lf 210015244632126)) (node (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 123710025113761) (lf 3391763))) (node (node (node (lf 810733705035423890) (lf 3424597) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 113263121064130) (lf 68727060930605)) (node (node (lf 846764701413228692) (lf 3539327) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772715033) (lf 14027448519) (lf 141303419347177)) (node (node (lf 99517145063587) (lf 126456320278586) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 12765570287955625001034) (lf 141304359002305)) (node (node (lf 10994520702001000833058) (lf 138554169589866) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 7181459523) (lf 3227941))))) (node (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779502624) (lf 195720318304324)) (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 6375612447) (lf 105563317338136) (lf 6375612447) (lf 6375612447)) (lf 66524816023605) (lf 16040714443) (lf 141303419314385)) (node (node (lf 98967322140834) (lf 139650460008506) (lf 98967322140834) (lf 98967322140834)) (lf 106115557187765) (lf 14899962058) (lf 141304224751841))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 106115288670369) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 3359083) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 1663051) (lf 62129856897071)) (node (node (lf 14966841503) (lf 109962437656616) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 132506252353741) (lf 2039991)) (node (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 5570207763) (lf 3309885) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 13624713411) (lf 1925227)) (node (node (lf 10404224882845128286226) (lf 3391859) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 5436448843) (lf 132507192058063)) (node (node (lf 123708011454617) (lf 1474612) (lf 123708011454617) (lf 123708011454617)) (lf 1531963) (lf 46734814781461) (lf 208915598639164)) (node (node (lf 10920688686960707141640) (lf 1835104) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705583) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 10182981046451145187346) (lf 3342663) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 116561655931074) (lf 7584194667)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 12819292311) (lf 5436465227) (lf 1657386792662171728)) (node (node (lf 93469629776035) (lf 128655075131446) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026805) (lf 5704851481) (lf 17249067247)) (node (node (lf 128105521160329) (lf 131956428636256) (lf 128105521160329) (lf 128105521160329)) (lf 105015911309471) (lf 140752589668512) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 106115691421857) (lf 195720318058532)) (node (node (lf 100615985504407) (lf 3375457) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 128106595147973) (lf 139104396091597)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 30239321546787) (lf 119859653066816) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 14698496154) (lf 141304224555201))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (lf 11611234469) (lf 9445602264933595545760) (lf 136904835915977)) (node (node (lf 101715631349909) (lf 3178861) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 12175328513094859710530) (lf 61030076833871)) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (lf 101716973658265) (lf 1080987069898670284) (lf 139654621610166)) (node (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 9298010295745849426076) (lf 1826911) (lf 3260675))) (node (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243499) (lf 4899512387) (lf 13355938164705535475754)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 101167217803412) (lf 6241787981) (lf 131407411994831)) (node (node (lf 1008911880453079192) (lf 131953475846196) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11584834534455804051482) (lf 51132995510293) (lf 140754468831420)) (node (node (lf 97318121824421) (lf 2031736) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 1144036915530023070) (lf 3326221))) (node (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 56629748359235) (lf 7315742765)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 5302214727) (lf 1657386792527724592)) (node (node (lf 3557072931) (lf 139650191573046) (lf 3557072931) (lf 3557072931)) (lf 68723570860085) (lf 8120967193) (lf 17114718431)) (node (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 843875) (lf 3195163)))) (node (node (node (node (lf 110512261243017) (lf 3260715) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 141300197744825) (lf 1612349146651181094)) (node (node (lf 100066162565266) (lf 3391845) (lf 100066162565266) (lf 100066162565266)) (lf 864788446912544936) (lf 128106595131529) (lf 1080994218401956012)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 12396644407632502292552) (lf 9445818464106941382832)) (node (node (lf 56628540137507) (lf 131954281152576) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 68725987057755) (lf 141303419248833))) (node (node (node (lf 1433759) (lf 3473719) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 4765294659) (lf 136905372803241)) (node (node (lf 828750302635278484) (lf 3285391) (lf 828750302635278484) (lf 828750302635278484)) (lf 33538661834789) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 106113677910173) (lf 136350717116456) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184553) (lf 6107586627) (lf 17249018041)) (node (node (lf 1035927981531660455) (lf 123159530176596) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356244511) (lf 69825364451407) (lf 3416479))) (node (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (lf 7449600047) (lf 5704851525) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835947558) (lf 14027432139) (lf 9372026984762366017742)) (node (node (lf 3422855203) (lf 102266795671606) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 1745044) (lf 2089087)) (node (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 6510338129) (lf 3260687))) (node (node (node (lf 117108525703317) (lf 3227987) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 113812943986883) (lf 7584194637)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 7449731143) (lf 141303419363561)) (node (node (lf 3557138469) (lf 1523770) (lf 3557138469) (lf 3557138469)) (lf 35738221977629) (lf 52233044189259) (lf 141304359002361)) (node (node (lf 32438613270563) (lf 139653412798566) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588751548574) (lf 7181492323) (lf 3277089)))) (node (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (lf 7315234859) (lf 141300197728441) (lf 15638257831)) (node (node (lf 1677910037) (lf 3359079) (lf 1677910037) (lf 1677910037)) (lf 1080969475564863656) (lf 8560226109437932765320) (lf 62129856929895)) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 132505178595529) (lf 679987)) (node (node (lf 10847144912193109418018) (lf 116561655005256) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 139101174472877) (lf 68725718605853) (lf 9482770506746634698944))) (node (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 5570617411) (lf 1117024664621465768)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 129207314768067) (lf 140203907735787)) (node (node (lf 123708011454623) (lf 102266661453876) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594024) (lf 5704933445) (lf 2072701)) (node (node (lf 31338833174565) (lf 136353669906516) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956087) (lf 140202833862875) (lf 3383707))) (node (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 117111478853827) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 11437260579116744491030) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 87650737709102135901454371) (lf 1490998) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 6510256201) (lf 210015244501054)) (node (node (lf 128104447385737) (lf 138553095848026) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117047) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 954848893111279762) (lf 3178841) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124835161333678124) (lf 126457260597442) (lf 8389501005)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 14966989007) (lf 132507057856721)) (node (node (lf 99517413499043) (lf 128655343566906) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 12765570287955625000986) (lf 141304358904033)) (node (node (lf 10994736874783114616866) (lf 139653681234026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 7181459491) (lf 3309861))))) (node (node (node (node (node (lf 141841429446674) (lf 3408169) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238511067168) (lf 195720318304292)) (node (node (lf 1252017190694215698) (lf 3277149) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783081) (lf 5436416071) (lf 132507057873069)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 14966972615) (lf 141303419314353)) (node (node (lf 98967590576290) (lf 109964048269376) (lf 98967590576290) (lf 98967590576290)) (lf 106115557187757) (lf 122060489179290) (lf 141304224751809))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 141300197630113) (lf 136905372803303)) (node (node (lf 101715094462613) (lf 3391851) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 58829040083011) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703145) (lf 132506252353737) (lf 2089191)) (node (node (lf 127005338443943) (lf 128656283091016) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697964) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 13624729795) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 3424627) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 5167996997) (lf 132507192058031)) (node (node (lf 864779649745649816) (lf 123157382692916) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638576115755) (lf 6241820741) (lf 1711436585126035516)) (node (node (lf 10920724715757726105608) (lf 1884262) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705567) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 116561924366530) (lf 68727060930667)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 12282290327) (lf 5436465223) (lf 1657386792662171696)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 8120868889) (lf 17249067231)) (node (node (lf 6789194545579406164104) (lf 136354475212896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 1153045214564843680) (lf 3277079)))) (node (node (node (node (lf 13020446866) (lf 3162411) (lf 13020446866) (lf 13020446866)) (lf 129205167055019) (lf 141300197744829) (lf 1892455)) (node (node (lf 86871620378770) (lf 3490145) (lf 86871620378770) (lf 86871620378770)) (lf 132503030833321) (lf 110514274869385) (lf 139104396091565)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 66524816023593) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 56627600613411) (lf 123158187999296) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 122060489179290) (lf 141303956250849))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (lf 12684992683) (lf 9445602264933595480224) (lf 136904835915945)) (node (node (lf 101715094446217) (lf 3195245) (lf 101715094446217) (lf 101715094446217)) (lf 3959840787) (lf 120410416455883) (lf 61030076833839)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280873) (lf 6107603027) (lf 2039929)) (node (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 5167947843) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3375481) (lf 102815008776339) (lf 102815008776339)) (lf 103366241058964) (lf 6241755205) (lf 131407411994799)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 11584825526706189451290) (lf 12544200348022960848916) (lf 17181941948)) (node (node (lf 101716168335525) (lf 2064508) (lf 101716168335525) (lf 101716168335525)) (lf 96114251527134608856825886) (lf 1843297) (lf 3162383))) (node (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 56630151028807) (lf 68726792478797)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 6375989323) (lf 132507192107241)) (node (node (lf 29140078370853) (lf 105565599039546) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 8120770585) (lf 17114718399)) (node (node (lf 8560118009301034123400) (lf 131956831289446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 876643) (lf 3244315)))) (node (node (node (node (lf 11275534473) (lf 3309867) (lf 11275534473) (lf 11275534473)) (lf 1417261) (lf 106115691323553) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (lf 1080961229026328744) (lf 128107132035209) (lf 1135037413930401964)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 12396716465226540220488) (lf 9445818463007429755056)) (node (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 51133398294605) (lf 9482770506747171700960))) (node (node (node (lf 1695903) (lf 3277113) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 5033730115) (lf 132506789159081)) (node (node (lf 828746454143238280) (lf 3309935) (lf 828746454143238280) (lf 828746454143238280)) (lf 29140480991253) (lf 129207314784459) (lf 69826438291503)) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184537) (lf 6107586579) (lf 16712016057)) (node (node (lf 1035927981531652258) (lf 126458065109076) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823350956091) (lf 69825364451359) (lf 3449251))) (node (node (node (lf 1220629) (lf 3391811) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 5704884293) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835947542) (lf 13758980293) (lf 9372026984762366017710)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 14295793812) (lf 69826438225983)) (node (node (lf 128104447402121) (lf 128657491050586) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3293455))) (node (node (node (lf 117110136316053) (lf 3277139) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 127007083520195) (lf 7584194605)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 7449862223) (lf 132507192074449)) (node (node (lf 10773132750418941878306) (lf 119859250413626) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723839311925) (lf 52233044189211) (lf 141304359002353)) (node (node (lf 58827831894059) (lf 131957099724906) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751483038) (lf 6913024067) (lf 3424547)))) (node (node (node (node (lf 630813) (lf 3162419) (lf 630813) (lf 630813)) (lf 3288703013) (lf 106115557105825) (lf 16040911047)) (node (node (lf 3825410069) (lf 3408231) (lf 3825410069) (lf 3825410069)) (lf 3691421747) (lf 1044945627757707400) (lf 69826572574827)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 132506252353743) (lf 203416228479026)) (node (node (lf 96218610196643) (lf 1638472) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 68725987057749) (lf 9482770504547611443392))) (node (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 6644392003) (lf 1080992019110232232)) (node (node (lf 50031738724379) (lf 3457393) (lf 50031738724379) (lf 50031738724379)) (lf 11363446580124630417428) (lf 981897982156300482) (lf 132507192090831)) (node (node (lf 106113677893785) (lf 105565196386356) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594008) (lf 5704933397) (lf 68726792364093)) (node (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956079) (lf 123710025195679) (lf 3211529))) (node (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 117111747289283) (lf 129758144315562)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 12819308727) (lf 15906480325) (lf 1974385)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (lf 103366643761306) (lf 8120967253) (lf 1720444884026638398)) (node (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 141302345375905) (lf 3195157))) (node (node (node (lf 954862087519248530) (lf 3277145) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124835161333661736) (lf 126457663258823) (lf 8389500973)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 16040730831) (lf 132507057856689)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 12765561280206010400794) (lf 141304358904001)) (node (node (lf 10994736881380318609451) (lf 136355548954736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356260913) (lf 7315677221) (lf 3326245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2712505c0f10055 0x283e4d88a0d8abe 0xbe449f4a11939a 0xc1449d4a1385e6) (w 0x267a50aca1312ae 0x247a50bc9c50ad2 0x255a50cc957061e 0x1dc2ab4a1b860a)) (q (w 0x287e19280b8943b 0x233a510c4450cb1 0x1c7c39888c311e2 0x28963db88e69447) (w 0x1f440194a278e82 0x1e9c46f87d09453 0x65c515c0070066 0x12e42244197832a))) (q (q (w 0x28be1bb8742945b 0xf0c3ad4a318ce6 0x28d61c2835a9467 0x12ec51bc5c50b09) (w 0x1a2c344802a9473 0x28f60b386069477 0x233c51fc8f1105d 0x1f0a521c2d51483)) (q (w 0x291601187a311ba 0x12f432f4a47800e 0x1e8e3d180069493 0x1f12525c69d0c29) (w 0x293e0118a4d8f52 0x12dc0154a518fa2 0x8f426c802a94a7 0x28ea52ac65b0cc2)))) (q (q (q (w 0x5d45224a57872a 0x64c16a4a45800e 0x22663dc889894b3 0x297646b8a5b8c0a) (w 0x162252fc3d506b5 0x4942c44a6181aa 0x23044514a6386b6 0x234241ac8351147)) (q (w 0x299e44a8a6591ca 0x1d2a534c44b0c11 0x13642c64a6b89b2 0x1364118802a94db) (w 0x29c62f7865094df 0x2292539c2670075 0x192c47088a591e2 0x29d62f78669145e))) (q (q (w 0x29de2f786690c95 0x29e62f786650c99 0x29ca53dc2110cc1 0x17c40034a738a12) (w 0x1c7a3d4c7a90f4e 0x17b43034a7d8a5e 0x2a0622a860894ff 0xaea541c8f11139)) (q (w 0x2052542c2a106da 0x2a1e3f88815916a 0x218a532ca65104d 0x235447a4863919a) (w 0x2a2e3bd874a9513 0xd2c41cc7bd1071 0x200e4668802951b 0x2254547c5ed0c11))))) (q (q (q (q (w 0x1d12548c8d10f6a 0x235445e4a938b2a 0x2a0c4674a9591a6 0x2a6647888ee952f) (w 0x2a763ad8a9b919e 0x21e254fc8991055 0x209c15f487991ca 0xaa550c8d111ca)) (q (w 0x1eec416439d873a 0x10ca551c2bf105b 0x149c2f44aa58526 0x2aa61eb8a34954f) (w 0x2344555c8e511c5 0x2abe22f8550955b 0x1c7c41288f11185 0x1ee63dc880a9563))) (q (q (w 0x1852405c3670e89 0x1b9a559c8d71146 0x2ad647787bd1172 0x10c255bc39106b5) (w 0x23bc3ae4ab98526 0x2a6c3ae4abb8f7a 0x2afe55d8824957b 0x1fb2560c67314fd)) (q (w 0x31c3e887ed91be 0x13dc3ad4ac38066 0x4941fc4ac58eba 0x1edc4698730958f) (w 0x234c46a88509593 0x2b3646787309597 0x1d6c567c8ef0f7a 0x1fae46e87ea95a3)))) (q (q (q (w 0x234a569cacf0eb9 0x23c44264ad58f6e 0x11842a8482f905e 0x2b66544875a95af) (w 0x2a7639886a11539 0xaa3f4c8910fd1 0x239444a4adb8d1e 0x2b7e567875895bb)) (q (w 0x1cc2570c8e5104d 0x21041c14aa19542 0x2b8e27587589083 0x184a572cae1109d) (w 0x98c01d4ae788d6 0x1d6454c888c95d3 0x2bae56e8806911b 0x2bb62f686a10c29))) (q (q (w 0x184a577c5ed0c2d 0x2bce3508af18bda 0x2b6a57aca251051 0x2bd43a24adb8d1a) (w 0x2be654c889295ef 0x1d62404c8d51011 0x1eec4064afb8d6a 0x2bf61cd874e901b)) (q (w 0x2b343de889d15dd 0x2bfe14f82be959b 0xd32580caf90eb1 0x1ecc3ec4b0386da) (w 0xa4c21447b38066 0xe1416447d9864e 0x2a961938aa4960b 0x1d0a571c4e915c5)))))) (q (q (q (q (q (w 0x2c261b38b078ce6 0x211e3ea88b5108d 0x224a585c033079a 0x1dc2aa4b0d9506) (w 0x2c461de875c961f 0x1d04589ca9911c1 0x2c5e4688730962b 0xef43ad4b198f6a)) (q (w 0x209e58c88269637 0x2c6638b825d0e19 0xb2a58ec8d70e61 0x51405c4b1f8736) (w 0x147438a4b218666 0xe7c3a74b238d92 0x1a3c346802b164b 0x50c2f24b278e96))) (q (q (w 0xe761cf839c9653 0xe9a593c78b164d 0x119a1d3c3a9004a 0x219a1d4c44509ae) (w 0xedc3af486791ba 0x1f5c44488b68ebf 0x225a595c0330d72 0x2cbe3028b2d944e)) (q (w 0x18415e4b3188aa 0x2cd61bb87449667 0x10ba59bc6690e81 0x1e8a59cc3b106c6) (w 0x1e9615287a38f4a 0x8a469ca2711a5 0x16b42c447c38f86 0xa841b282ba944f)))) (q (q (q (w 0xd942014b3b860a 0x2cfe02f82bc967b 0x28ba5a0c6ab1635 0xa7c16b4b438cd2) (w 0x29465288032968b 0x18123d3c8df0f4d 0x2d262f78b478cca 0x2d2e16a8ad91065)) (q (w 0x19a43a14b4d877a 0x19ac22b8604969f 0x64c30b4b518bde 0x2d56331875096a7) (w 0x1d025abc44b0ab1 0xecc16b4b598b3e 0x2d76334874696b7 0x18125afc5ad0b09))) (q (q (w 0x1aac30a4b6188a6 0x2d9628986e496c7 0x1b9a512ca25112d 0x28945a74b678376) (w 0x2dae355861296d3 0x23bc3de88930c0d 0x1eee3dd885296db 0x1ddc3a548538806)) (q (w 0x2dc63bb874c96df 0x181a5b9c5ef0c0d 0x1ed646887b5112a 0x1d6244ac3630ea1) (w 0x9dc3734b758d3e 0x2de60b982be96ef 0x112c5bdc173151d 0x2dfe0b982c296fb))))) (q (q (q (q (w 0x230e3de88c30e3d 0x2e062f681950c29 0x5cc15d8a9f1501 0x2e1646a88a09707) (w 0x23544194b8791ea 0xb545c4c8f51067 0x2e360c986149717 0x1d625c7c6630c09)) (q (w 0x22843db8b9191ea 0x2e4e0b98a7e8f6f 0x2e5619e80770685 0x2d5a5cbc071059d) (w 0xa7c15d4b9980ae 0x2e760b982ba9737 0x1d145cfcac911cd 0x2e8e46987309743))) (q (q (w 0x1d045d2cb130eb1 0x2ea65898744974f 0x22e25d5c6db0cb1 0x23be4778bad91e2) (w 0x234e398867311a5 0x22743de88e10e81 0x1db63b686588f7b 0x1d125d7c3050e61)) (q (w 0x2bdc15d4bb186da 0x2ece339860495ef 0x2ed62ab844b0c09 0x223a5dbc0570aad) (w 0x2e2416b488f9122 0x22461e182a70eba 0x2dca3e9c7d30065 0xedc3ad4bb98cca)))) (q (q (q (w 0x22fe46088be9777 0x1c7c3ac8a89118d 0x2ef634d865a9513 0x1b9259ccb390eb5) (w 0x20cc16b4bbf8ce6 0x1ef45794bc191ce 0xbb45e047bd8ce6 0x2f0e1de829f166a)) (q (w 0x21ea44bc8d5112d 0x9dc376487b91aa 0x2f1e15082ba978b 0x2b6a5e4c0f90aa9) (w 0x2c343024bcb81f2 0x11142604bcd8c26 0x2f4654f82ba979f 0x1f3a52dca5b1191))) (q (q (w 0x2bac0e347cf91ba 0x17b42f789ec95d7 0x2f5639089cc97a7 0x2f460b98bd11725) (w 0x296e22a8a5b14f9 0x29f6150829f12a9 0x2f5e14486cb0e29 0xb52462c8c50e3d)) (q (w 0x2f6e1538bd98766 0xd9c4c94bdd85ea 0x3e403e4bdf92fa 0x1b925f0c2cd0592) (w 0x2f8e289869d0cce 0x2f9601380290749 0x29ca5f3ca650575 0xedc2004a7387ca))))))) (q (q (q (q (q (q (w 0x27944f5897904ee 0x2b644504be9925a 0xfd401a83f295b3 0x3cc535802a87e7) (w 0xfd62c48585047a 0x9434a4beb8e9e 0xedc4ab4bed804e 0x2fc6519875b17df)) (q (w 0x2fce15383c30699 0x228646a88a10c29 0x181c30685f108b1 0x217e46e885e97eb) (w 0x1a4634880290d25 0xd841ac80f314a9 0x1d0c55588ba8d27 0x18525fcc6e717ef))) (q (q (w 0x149c38a4bfb8bda 0x19cc4dd4bfd8f2a 0x22765d6889c97ff 0x2c825d6c67317f1) (w 0x34c0934c01802a 0x3bc0a44c03827a 0x62c0f34c058226 0x1b9c30a816704d6)) (q (w 0x4fc05d4c078c0e 0x302e2b689b49813 0x10aa606c3850859 0x16b43ac4c0f86c6) (w 0x304e10883589823 0x1d6260ac4b70b09 0x211c1e74c178d56 0xf3e35186a50066)))) (q (q (q (w 0x1d0a423c5210bc5 0x16543a04c199626 0x307600a80b89837 0x12820b1c16306b1) (w 0x1fa60fc50f08d6 0x2842610c05101e2 0x18e439d4c238c72 0x309e0a28a10984b)) (q (w 0x216a614c38b0e99 0x83c1ac485b91be 0x2176466885c9857 0x30b601184590f8e) (w 0x29360118a4d1035 0x24223d3c7a7000d 0x2fdc3724c0b9816 0x30be1c5874e97ef))) (q (q (w 0x1c52618c1190861 0x26ca619c70f09ba 0x15a44da4c358b2a 0x199c3a1499d933a) (w 0x23944718b06986f 0x8c44487ca91c7 0x30e607582bc8f97 0x17e02f837f0579)) (q (w 0xf2c61dc5b30eb9 0x95412982d4987b 0xdf42d08022987f 0x31063a1874106fe) (w 0x168c621c37f0e89 0x311e1188214988b 0xd623e7c7cf0065 0x1a1c0154c498412))))) (q (q (q (q (w 0x47c1ad4c4b8d0a 0x313e1008268989b 0x3104338866f0045 0xcc3e888df0f8a) (w 0x10b23e2cc450d62 0x239445347d181de 0x20a646a8828914f 0x2ea620c6550b19)) (q (w 0x23044554c51802a 0x230625d850c9157 0x1962629c0150941 0x1b9262ac4bb0d9a) (w 0x13fc38b4485890a 0x13f438a4c578e1e 0x12ec32c4c598a16 0x3176477875a98b7))) (q (q (w 0x1cea62fc1450bd5 0x1cb2630c7910c6a 0x12ec2c24c6387a2 0x319e01483ae98cb) (w 0x31a609783030805 0x85214cc22b0531 0x2f3a635c17b02fe 0xcac5824bcf89ae)) (q (w 0x31be19c8c1c98db 0x2f32638c3391849 0x1a841e74bcd8bda 0x1eae3d58006879f) (w 0x1a3d6c7ad000d 0x1ec400347af8f5e 0x1ec63e48022800f 0x8a3e3c7c70045)))) (q (q (q (w 0x1f5401940238f9a 0xce3eb80328f93 0x572026c7db0099 0x208c158415d8fee) (w 0x1f5640f82b08f9b 0x1102158c8210561 0x21d429c444190ae 0x14e643b85388faf)) (q (w 0x1c7a3edc8c90e3d 0x232c38f47f7918e 0x207e42a883e8e3f 0x20ea410c8f11101) (w 0x2394441482391ca 0x136472804c9077 0x2312220c8e50881 0x23540ae483f91ca))) (q (q (w 0x1fde46a87f682bb 0x1f52407c8dd101d 0x237c3ef47d591ba 0x204646f88108fbf) (w 0x22ba42ac8df10d1 0x237c158485791be 0x1f0646687c08563 0x1f923f0c8cd0fc1)) (q (w 0x23343fd47e5919a 0x1eae46687aa8ff7 0x1f5a3e6c8cd0f99 0x22d43d647d7919a) (w 0x1ec645a87b08f5b 0x21aa3e4c8b50f91 0x22243d748699112 0xce44480328f5f)))))) (q (q (q (q (q (w 0x1a3ffc84b0ffd 0x212c01140079096 0xa6612b82988047 0x1002425c17114fd) (w 0xbd40c982d5105e 0x602417c2a70766 0xc342044181845a 0x8c4330486b825e)) (q (w 0x12f422448758cb2 0xa841808b9c90ef 0x12dc23185509103 0x8e40c14883897a) (w 0x1c4444c2cd0596 0x22d60b98a84915f 0x1a620c0c1610301 0x35a462c65910ea))) (q (q (w 0x2bd43a148c7804e 0xdb433988b51193 0x22be00488ae9197 0x196a466c56d1215) (w 0x23344e248d58456 0x2604465894e919b 0xbd448048dd926a 0xbdc47e48df861a)) (q (w 0x25246fc8df123e 0x23344e648e58246 0x2e76230849a91e3 0x279c48b856b1355) (w 0x268c2b6890698e7 0x15a42b7890e98eb 0x23a639cc7318ea 0xd42e54c758246)))) (q (q (q (w 0x31e628586db18ef 0x27da63dc3c30eb9 0x181263ec6730cd2 0x2c444aa4c7f8bde) (w 0x19a43024c8192de 0x27f2642cbd31907 0x47c06b4c8798fe 0x322e34e864a9913)) (q (w 0x31ec4b38b7512c9 0x323e33489fc991b 0x31ec5f74c87990e 0xf0c4ab4bef8eba) (w 0x2fbc6404c91876e 0x2d8e2fa8b629903 0x175a649c5070901 0x48c0494c95825e))) (q (q (w 0x198443a8212992f 0x196243ac0390a06 0x312c32d4c999896 0x31ec5034c9b8422) (w 0x59264ec9691302 0x52264fc26104ca 0x16544ef4ca18232 0x440e54ca393d6)) (q (w 0x19a44b24ca58626 0xbfc17e88fc994f 0x247c18989009953 0xe641654ca99952) (w 0x8443494cab80f2 0xecc1b38400995b 0x13f428384a0995f 0x279c2ca89da9963))))) (q (q (q (q (w 0x1976101865c9967 0x270a65ac2a705a9 0x32de4e889c50b5e 0x247a440c3651101) (w 0x24ea65cc91d05e6 0x32e665c82fd0612 0x23d456a8cbb8e62 0x248c184893e997b)) (q (w 0xc3c182891c997f 0x17cc5154cbf997e 0xedc55f88809983 0x33062f88cc0957f) (w 0x26da661c5ed138d 0x331e41f8cc58bda 0x23ca664c00710c9 0x17b4665cc7b107e))) (q (q (w 0x1c8c39289c712ba 0x14bc1508cb713a2 0x1f943e94ccd9386 0x33461cf8a3a999f) (w 0x26c2669c74b0e9e 0x1c844ba8945199a 0xa8441f4ccd9422 0x20be13b882e99ab)) (q (w 0x1f1a66bc0470b01 0x1c8c4974cd98fc2 0x33760618a4699b7 0x264266fc72312c5) (w 0x1c944af4ce18e46 0x338e392895c92bf 0x2740324ce598f6 0x6341b587a30fba)))) (q (q (q (w 0xb5416b8bc7057e 0x1c944ae83c305de 0x20cc3fb85370a6a 0x17bc67288f51052) (w 0xa844c58cd31392 0x270c4a28abf02e6 0x32dc4e889cf1252 0xc24398409d8a76)) (q (w 0xf1c1e28a5099cb 0x28a43358a4e99cf 0xf142f786b10c0e 0x27241b58369078e) (w 0x334c15d875d0eb2 0x262c56e8ae11532 0x2afc15088d1119e 0x25141848ce502e6))) (q (q (w 0x32dc4e689d11252 0xd14666809d139e 0x33364798758813b 0x2a262fa86ab1511) (w 0x1fba674c3c305ad 0x33ae06380650fc2 0x100c06e804101fe 0x33b615e834d18d2)) (q (w 0x1002677c3370e75 0x32d2678c2770602 0xf0c17781931712 0x1eec47d4b8998f6) (w 0x33d643387c299e7 0xaea67bc19316c5 0x33ee1b48cf982de 0x27fa67ec2770801)))))))) (q (q (q (q (q (q (q (w 0x28aa67fc93519e2 0x20fa680c191031e 0x34162fd8d038a6a 0x2b843048b99057d) (w 0x341e0b98b9995ba 0x22ca684ccbf0e61 0x1552459c6810046 0xc3c5694d0b80ae)) (q (w 0x14dc3d54ad3876e 0x14c429987a29a1b 0x131427284ac9a1f 0x1fcc43681310bae) (w 0x17bc2f987a7000e 0x30c060843f157e 0x15842be857b017e 0x10fe2358af2800f))) (q (q (w 0x1fdc41d888f000d 0x1e47a88f311f2 0x131638c85450c11 0xa8467d4d11857e) (w 0x28ca689c30919f7 0x1446444d158d3e 0x3e40158a6b0b1a 0x1d2c11e8beb0aaa)) (q (w 0x140c5e74beb8e9e 0x34661a28bea9a2f 0x1d2a675c04119d5 0x2b0a1fac74f07ea) (w 0x34644d84d1b849e 0x1c8c5c489f29a33 0x25aa68ec72512d6 0xd946764d1f8e4a)))) (q (q (q (w 0x23d441482a1076e 0x23ec3dd88f31046 0x27468c89ce99db 0x348668582bc9a33) (w 0x5cc5e34d239052 0x349e0b9860c9a4b 0x209e0b98827178d 0x1932694c5ad07e9)) (q (w 0x34b62f78d2b8cd6 0xc243a78363104d 0xd3c02080c69a5f 0x34c63f6881103fa) (w 0x34ce15e80df0699 0xdac69ac0630579 0x4ac2014d378542 0x81c32d4d3986ca))) (q (q (w 0xaf269eca3b1a77 0x2b960308c6915ca 0x34fe29885fb0fed 0x23d444b854b0c19) (w 0x1d340b982bf0cc6 0x1d6447a88290542 0xd8c6924d419252 0x1d6447a88291a82)) (q (w 0x17bc4e44d259252 0x34966948d249a83 0x350e4c9869f1329 0x2a1e0638a8703f9) (w 0x32026a2c6a11321 0x209454c8d478e4a 0xd143a68363178e 0x2f1c1b1874e9a93))))) (q (q (q (q (w 0x28ec6a14d4b9052 0x2f446704d4d95b6 0x1d741db86630542 0xd8c4948d4b11ea) (w 0x24a40b98d490e9e 0xd3405e85889a93 0x20f43a783631a9f 0x35242d687571a96)) (q (w 0x24a469281730542 0x272c34f89c89a93 0x2c945938d519476 0x34966928d490e96) (w 0x25926a4c72512ad 0x181c2f78a3b0e4a 0x225c0b98663164a 0xbbc3a5875911ea))) (q (q (w 0x35443a54d299a52 0x35245928d29164e 0x24a469282ef0602 0x349669f81fc964b) (w 0x1fbc3f887ab102a 0x30fc66780869a53 0x2f41a64ccf85ae 0x92412981c29a7f)) (q (w 0x354e29d8a109aa3 0x354a6aac19d0385 0xecc4b64b25964a 0xd945724d579336) (w 0x27459289d095cb 0x14cc3d3409d9a32 0x2744e74b258a62 0x1ecc44585b8813b)))) (q (q (q (w 0x42c12784f70b73 0xd341a5875b0eba 0xa8441288391532 0x222e4408365076e) (w 0x1ea268ccd2311e9 0x157c4a347a98be6 0x253435089489a47 0x27604e89449ab3)) (q (w 0x22d26adc1fd069d 0x357e4738d5d9052 0xf0c6714d619762 0x35963928c909ac7) (w 0x25826b3c5ed1705 0x358c6a94d698e4a 0xaf402e80c69ac7 0xb026b5c2a11a6e))) (q (q (w 0x35be0b98d6d80c6 0x20546b8c64903f9 0x5a429f87f10fee 0x2f1c67d82bd1ad6) (w 0x205612788290542 0xdb440a82ef19c5 0x354c49488e70ae6 0xd2c3ad875d0b66)) (q (w 0x238441c8a99069a 0xa841b6859f1762 0x354e1848826902b 0x20a441c8d6b0699) (w 0x35ce15088e711c2 0x33ec10e8a8d1049 0x16942d387c3151b 0x1fc46b98bb10e86)))))) (q (q (q (q (q (w 0xa841b687c90f9e 0x35d602e82c09ae7 0x7f400e816f018e 0xd341a5815b0c92) (w 0x238441487f71072 0x20f26bbc2a111ce 0xdb4127834b1aba 0xbbc6b44d798542)) (q (w 0x358c40a89c49ad3 0x70a40ac9d1013a 0x88c0ce882b0f72 0x1457d816f19f6) (w 0x200c3eb87c90f62 0x12c06387ef0fe2 0x1f5e1e283c3078e 0x7f400080050a71))) (q (q (w 0x8743e587b1102e 0x1d643e287d7069e 0xf141e382a10ba2 0x16841b68743188a) (w 0x14e647a883d1762 0x1ec402087f1018d 0x1f5e1508cfb057a 0x9f400081731aa9)) (q (w 0x1fc457d86a7018e 0x1ec4400881b1452 0x20ac3dc867f149e 0xf0c1e3836d0fae) (w 0x35563ac83b7078a 0x7f40ad8ab11169 0xd3c10e87cb102e 0x17443ac87c51aaa)))) (q (q (q (w 0xf1c2b982a10a72 0xdb43a18c45078a 0x23d441e8bb10b42 0x19241a745399aba) (w 0x19402280410fee 0x1f2451487e31a62 0x14e66af85388c93 0x7f23e2c72512b5)) (q (w 0x17ec3254ab18c8e 0x293c69884a70cde 0x1d5c3e98a290f56 0xf1c150836d0b62) (w 0x1c9466f44a7878a 0x337e0b782c08bf7 0x2bec6aac72b13e1 0x1f8c00080649ac7))) (q (q (w 0xb02324c7c90c92 0x342c1604d7b82e6 0x20a46bfc1731afb 0x360e18489cc9b03) (w 0x338c04e88150a72 0x19229cc9290786 0xa845464cd999b2 0x208c3eb834c951b)) (q (w 0x1d6c47a88f31052 0x2a345278a291af2 0xdb45d887430b42 0x36162d885b30542) (w 0xd2c3ad80591a35 0x20e454c82bd069a 0x361447388e11052 0x16c42d982a106da))))) (q (q (q (q (w 0x311457a805e9b0f 0x20a441c8d3295eb 0x34ce62288e711c2 0x34ca6c4c5d11761) (w 0x1d72699c2a106da 0xa841b68d891a32 0x362e4d88d5f1b13 0xbbc1848ce31399)) (q (w 0x27429c89291b16 0xdb44134539902a 0x221e3d888869b17 0x1c944f345a98b52) (w 0xf0c4b08d8b1b1b 0x363c1848d8c9b1f 0x20f26c8c3c312c2 0xd346c9c2bd1052))) (q (q (w 0x2a342d480e301d6 0xdb45d8874309a6 0x42c5614d958542 0x2b1406f80411af2) (w 0xaf41a6875b0eba 0x238441488391532 0xa841b68d9511ce 0xc246c689609587)) (q (w 0x24b46c88ac305de 0x20542b9809d0a72 0x363608487d68a73 0x27d26c8c2a11a41) (w 0x1544225872316f6 0x364441588991382 0x24e46c58a0706da 0x205429c809d1382)))) (q (q (q (w 0x41c02380c6902b 0x25b43928a06820f 0x20545bdc2ef0612 0x26f229cc5391272) (w 0x16546b04815904e 0x2ec4589875c9b23 0x276a6cbc5950b5e 0x257a6c8cd911b16)) (q (w 0x20b44768bb10b2a 0x36461e18d91116a 0x2a644768d850eb9 0x365c45a8825105a) (w 0x14e404e8d911a66 0xd342bb875c9b0b 0x234446788231532 0x1d742bb8bb09b23))) (q (q (w 0x20e454c88ed069a 0x363c45a8825105a 0x2741b68d8513a6 0x361649485390542) (w 0x361261ac59f1869 0x36141778ce31b06 0x328c6b04d859252 0x361449c8b7b1272)) (q (w 0x1fda04ec09d0a72 0x30c1a484f11982 0x2384410857d0af6 0x290c398434991ce) (w 0x19fc3a145398326 0x25125bdc36f1487 0x15b447f409d813a 0x33061538ce89947))))))) (q (q (q (q (q (q (w 0x28a2674c67f1095 0xd2a6b0c3c7078a 0x36161b78743043a 0x196a5bcc05716f1) (w 0x1cac4db4d8f83e6 0x2b926ccc9bb0d42 0xdac59f4ae58542 0x5a415f4b3f8542)) (q (w 0x367640881fc9b37 0x30e26cfc4d3149d 0x1a846aa4c3986d6 0x35564cb878b13fe) (w 0xd2c02e810b1a35 0x346e15082bd069a 0x155261cc2a11871 0x28ec3a84b7996f2))) (q (q (w 0xdc1b184c11b43 0x35c22284d7057a 0x161402b80f100a2 0x32dc2a885550b12) (w 0xa841a288d115c2 0x24a418487310b5a 0x1cc45208cb49b47 0x368c4e74a418326)) (q (w 0x208c4274da39422 0xa841b28c69069a 0x368e6d189cc9b4b 0x369e078805100f5) (w 0x4c43fac7c90fe9 0x2b841508b789b53 0x2844184873111a2 0x36b608f858c9b57)))) (q (q (q (w 0x16026d5cdab1251 0x355464e4daf895a 0x1d641db8dab140a 0x2741a28da30eba) (w 0x349c1b18b54993b 0x368e6d385549aab 0x24a447a8ad519c9 0x33b61808cec9b57)) (q (w 0x27c45becb7d0aa1 0x23d444b872b1b63 0x36ce64e8dab126a 0x36cc4b482ef16f1) (w 0x20a41508dab126a 0x31a25bccc9d11ea 0x32761db8c6986ca 0x28426d5c80f03f9))) (q (q (w 0x2de64948d8b16f2 0x2de46d9c3091251 0xa846bf4b79939a 0x16126bfc8f51052) (w 0x1e1c68f4dad9b5a 0x36de28084c09b6b 0xedc1e18db51315 0x347e1e18d1e9b6b)) (q (w 0xda6150836919bd 0x337e5bc8db50139 0x36943ae80bd144d 0x289e2b9853b19da) (w 0x289c4ca86a119c1 0x2745bc87830f0e 0x3c69e8bce944f 0x1ac50580d7006e))))) (q (q (q (q (w 0x135c2228da700ea 0x16142c485550aa2 0x2252670c75d0b5a 0x15c03a82bd1a9a) (w 0x24144ab82ef0aaa 0x338447a8ced1052 0xd1434d8a270e4a 0x1e1c2b9853b0542)) (q (w 0xb0244ac09d16f2 0x15c22581731aaa 0x225c41485550aa2 0xa8444a875b11ea) (w 0x31a44ac9cf19be 0x1fc459f82bd00b2 0x1aa442887c91052 0x27641b28c9d1b4a))) (q (q (w 0x2b142d785b3131a 0x3594150875d0eb6 0x289e18387830f0e 0x23ec3dd8c9d1315) (w 0x2745bc8787144e 0x32761db875c944f 0xd144c685af1a8d 0x337e04e8b790f0e)) (q (w 0x337c1db8cb70eb9 0x1e8c68281fc99bf 0x5a403287dd101e 0x33ec096826d0082) (w 0xaf45e3834d0696 0xd9418084030802 0xa844ec8995076e 0x17b43fb47dd9046)))) (q (q (q (w 0x33b6332899299c3 0x33c269ec7871315 0x34f4678c3b706ca 0x23ec41487bb0fba) (w 0x289c66f88f511e6 0x2de404e87870f06 0x16bc68e47dd8a76 0x2de444a87dd13ba)) (q (w 0x22566b2875c8fbb 0x10406f8169150d 0xaf45e3834d0696 0x213c414882319f6) (w 0x1004354869f10a2 0xd9418082770eb6 0x22542d9898b076e 0x289e2b982a11396))) (q (q (w 0x1040b48d291ad5 0xd341a58cfb04da 0x34e420082bd178e 0x26541db83650602) (w 0x9b641482a11376 0x262a66fc2ef1a91 0x208c3dd826d19e2 0x289c47a88f311f6)) (q (w 0x16bc55f426d8ae6 0x2252513c9d9132a 0x14bc2c880070b5e 0xa844c4898d0b5e) (w 0x1a7c6988a28800f 0x5a408585af0d52 0x1d743ad8ac501be 0xaf45e38cfb069a)))))) (q (q (q (q (q (w 0x213441488231532 0x9dc2008851109e 0x1c1db83650602 0x1e1c3c1826d144e) (w 0x62c57640078542 0x1f7400389ce84db 0x1e4948b79013a 0x259a3eec30315c9)) (q (w 0x289e63d88958e4a 0x2743c883071196 0xc1c68c8b79000e 0x2b96003836d0542) (w 0x293a583c36d160d 0x16842aa805706d2 0x175c289857099e3 0x14ec6d48cf10ae3))) (q (q (w 0x7f268cc7cf10fa 0xb04694c34f02d2 0x7415080e501ba 0x34642d1857101bb) (w 0x35843e7881110fa 0xf141e3853b06da 0x23ac4148839111e 0x1a9c58388e711c2)) (q (w 0xff43978a2716ea 0x21f63ae87590f22 0x1aa40fe87cb102d 0x2b946bf887c944f) (w 0x2de404e800706da 0x2b961e1889490fb 0x20442b880dd1b51 0x3763e48d6110fe)))) (q (q (q (w 0x19ec41588bf0dd1 0x35846738cf104e6 0x168c2d087570b62 0x2e4c4e345718ba6) (w 0x239c44b86730e46 0x15c64e585711762 0x4020836903f9 0x7f40b482c090ff)) (q (w 0x21fc063801d01be 0xcc3e488170fe2 0xd2c3ad86a90d3e 0x20a441c8a99069a) (w 0x17445d888e711c2 0x16cc2d7836d0542 0x1e442b889cb0b62 0x2de4003809d10fa))) (q (q (w 0x1d746c088f48ae3 0x21f61b682a11aca 0xc1c57a85af1b0d 0xc044c5487f8542) (w 0xaf4675834c99e3 0x239c47088291072 0x21fc6788d331b12 0x21f42d785b31aca)) (q (w 0x2de4150853b0ae2 0x34a22b8c00706da 0x208c43eca851b1a 0x1d6447a88f31052) (w 0x339c3e586a7102e 0x16544dd86670cf6 0x2ec43a185a10b3e 0xc1c57a83c506da))))) (q (q (q (q (w 0x21fe1838d5f0542 0x2ec43a1859f17fd 0x1a9c4dd4af586da 0x168c2d0859f19ce) (w 0x33ae6cc895a97ff 0x34663ac8cf18786 0x358409884eb0bad 0x14fc3fb87a90fe6)) (q (w 0xf1c0b982c100ba 0xa841b68829076e 0x2ffc68c8d6f0eb2 0xa841b688e71052) (w 0x223c4708a990eb2 0x33aa098caf511d6 0x27ba5ffc3c30b3e 0x1a9c35a89670e56))) (q (q (w 0x7d40ce81c499d7 0x145c1a786a104e6 0x200c2eb80c70026 0x36a43f688730f82) (w 0x33ac6b087b30fa6 0x2ffc678805d0aba 0x74010816f06d2 0xf1c1b682a10262)) (q (w 0x20241db83c50786 0x1d6441c88e71052 0x23ac44788e11532 0x1a9c06e413195ea) (w 0xf141e389bb16ea 0x3763ac8829076e 0x1cbc06e852f0691 0x223c41c83c5078e)))) (q (q (q (w 0x2a643ac88e711d6 0x2bd4098859511c2 0x1f1206ec36d10fe 0x14fc3fb41318b3e) (w 0x23a445584a702b6 0x174063834f11ce 0x16c46b087ed0b5e 0x20e41b683c700c6)) (q (w 0x5be1508bb111c2 0x19ec13985d50dd1 0x22fc3ab8d7b02de 0x2ec4473882911d2) (w 0xf0c44a82a106da 0x1e4406e81310f8a 0xc1c59940dd8786 0x37606e8d648263))) (q (q (w 0x2c9406381691ad9 0x205c3f88d770a66 0x20a401987c91452 0xd2c127834d11ce) (w 0x42c15088e11072 0xd343ae8ac50eb6 0x2ec447088391532 0x3746cb89b10b3e)) (q (w 0x2de4150809d0ae2 0x23ca003c00706da 0x5be1b680dd91c6 0x3672003c0071251) (w 0x42c1278a290d3e 0x7d6562875b02d2 0x2f1c1a6834b0eba 0x20a44118a9919f6))))))))) (q (q (q (q (q (q (q (q (w 0x2fa4428884f109a 0x27941db83650602 0xd143c38783131e 0x21f21b4c92d0542) (w 0x1f2c40b836d0542 0x5cc6ba87a8894f 0x37606e875c8ae3 0x20a415e45d586da)) (q (w 0xd3402b8d928dd3 0x1f1615085770aaa 0x2ac243ecd691195 0x16646b9487f82b6) (w 0x23b41a68bb10216 0x4c4412882d1072 0x22ae1b682a1060e 0x27a4496887d13c9))) (q (q (w 0x1c04e8b7906d2 0x239c414888090fb 0x2afc56187c51762 0xc041db836d0a76) (w 0x169407f87d691c7 0x2ec41a684030b32 0x2aac41187bb1a6e 0x23d447988fb1052)) (q (w 0x1f5e180836d0542 0x222e5d885991115 0x100c08587f50265 0x20e43dd8d37069a) (w 0x239c47088ed1052 0x1d6c6bc88ab1116 0x26d43eb875d158a 0x263c1db830111c6)))) (q (q (q (w 0x27a41b6887d0f22 0x2de4003892d06d2 0x27d2003c2a1013a 0xd94413409d8bda) (w 0x1f5e00389d086d3 0x2fd23fac36d1aa5 0x21f642d8a4f02e2 0x118a3ebc7d71289)) (q (w 0x22ae222888b89ae 0x63c30a48e38aa2 0x64c65a45f98bf2 0x88c1b7874291d7) (w 0x94c0e44ab184fa 0x2d9c53f41c98492 0x1d0a129caed0ce6 0xdbe1b7867b8cf6))) (q (q (w 0x2b0e2d183710e89 0x2bd64cb836519fd 0x273a5b3c15703f9 0xda44ca4b798f1a) (w 0x33f21b4c9ff0612 0x7d41a54be986ca 0x2a6467d8bc7069a 0x213c42688291046)) (q (w 0xedc4c541f590a2 0x1cc44408996909b 0x2bd63988af497ff 0x236c3dd8be91315) (w 0xda61b4884d17fe 0x2ffe1848301132d 0x2b8446d884f15e9 0x21345ff8369105a))))) (q (q (q (q (w 0x1d721b4c7d716f2 0x21361db8be919e6 0x35b257ac5671375 0x21ca1b5c2a106d6) (w 0x27325bcc5150046 0x17d441f4ceb9a5e 0x71c122827c99e3 0x1efc40d80130396)) (q (w 0x33fe34f875a99fb 0x34660a283210859 0x1d6a694c4551691 0x34c61e28d2f8d52) (w 0x273a699c8990fb5 0x2fa21b4c36919d6 0x2be45ba41f583ea 0x24ba675cb4917d3))) (q (q (w 0xda44944d378e56 0x2dd435089ec86d3 0x2e244b24d398eb2 0x225c303866513da) (w 0x334c69c8bd311ea 0x1e4c391872502e6 0x2ee60b98bb89713 0x1f5c4e58b891a39)) (q (w 0x2afc4ca4b8986d2 0x2136180884c957f 0x255c47a82ef1a95 0xd140b987251902) (w 0x2afe55f884d0f0a 0x11ee223850108f5 0x2afc500884d1331 0x21361b487d71712)))) (q (q (q (w 0x1d3c2f084dd0739 0x273c3c985ad0e96 0x2e2611e83a4957f 0x17943a5874f01ee) (w 0x34763c285ad068a 0xedc1b2830103e9 0x2afc68e8a011332 0xda415087d7109a)) (q (w 0xda61818b3283eb 0x24a2426c1450bc9 0x1fd44ff41f583ea 0x30c05f80648feb) (w 0x236c39888dc957f 0x23b2599c345105a 0x16746734d1d903e 0x19e46734d3d8b36))) (q (q (w 0x2aac5d887431872 0x33ec1b6873111a2 0x1d641a288dd0d4e 0x15544de48dd9666) (w 0x19e433384a70b32 0x1cc45d887431872 0x23cc56a8aab1046 0x33ec02b88dd11ea)) (q (w 0xdb41508b33057a 0x1fd406e8d83078a 0x356a46ec1f506da 0x1f0c253880f0aee) (w 0x129e61c82a106da 0x129c1a58a270eb5 0x30e433c866702d2 0x1d0c1b782bb1a62)))))) (q (q (q (q (q (w 0x2b844118a991762 0x1cc446888cf1556 0x129e1b682a10612 0x207c51488fb1a61) (w 0x166c2ce834d149e 0xa845d8836f0aee 0x15de2db85b506da 0x23743fa84a71399)) (q (w 0x8d414b44a783ea 0x207e17788948feb 0x2b943ae88f51aba 0x1bb424581c4912b) (w 0x1924010827308b2 0x1ea4401805b033a 0x202451487d310b6 0x349c41482a10582))) (q (q (w 0x5cc30385f10be6 0x133c6d741c5912e 0x1f7c42a8349157e 0x23a445f8a29038a) (w 0xb0447088211072 0x1c6469388290542 0x225c0b986070be2 0xf1c1b6867311ce)) (q (w 0x232c18383c50786 0x1d6435386a116ea 0x181a0e2c8e11532 0x28a40b986730ae2) (w 0x20a444b83c5078e 0x1a9c150836d11ce 0x7144708a990eb2 0x225406e8895160e)))) (q (q (q (w 0x1f146ca40dd86da 0x357c4dd836d1762 0x28a20e2c81f0b9e 0x1d6c562810b049e) (w 0x20e454c834b069a 0x2a3452788b5104a 0x2ec43a185a50b4e 0x34921a4c36d0542)) (q (w 0x1f4c01987ab102e 0x5a402e810b049e 0xd2c1a6875b158a 0x2a6454282bd19f6) (w 0x239c47088291072 0x207c1b682a10692 0x5a606e8ae5038a 0x3584527805b0f51))) (q (q (w 0xb043728ae30996 0x22fc54c86071a4e 0x238413988971052 0x1d0c5fc88e711d2) (w 0xdb415081730ce6 0x16e0b480dd0eae 0x19e40e2c0e30b51 0x1d0c1b78577069a)) (q (w 0xa8455588231762 0x104515424f86da 0xd340ad85f10216 0x20e430382c10696) (w 0x239c47088971052 0x2b140b986730e86 0x173c12788f31a62 0xb020adc36d0542))))) (q (q (q (q (w 0x225c414860d0a96 0x5cc339874311ce 0x16c0ad836d0542 0x1f5c25380dd02d2) (w 0x2e7c583405b83ea 0x56e583893281bb 0x24cc3ac86a11a6d 0x247c0ad88e11532)) (q (w 0x19cc499415b8786 0x24cc2f1850f17ee 0x37418588fd028a 0xedc491893306da) (w 0x24d40ad87570b5a 0x3761e1891f0e4a 0x24bc398872b1971 0x1d6c12786a111a2))) (q (q (w 0x56e2e7816f0eba 0x5a60a9821903f9 0x23cc3ad86a119b5 0x56c49a85d5049e) (w 0x299415e415b8b9e 0x14bc3d487f6849f 0xb041b5805d018e 0x28a43f8881702d2)) (q (w 0xd3408587c90066 0x238441488390696 0x2b1434f8b0711ce 0x5bc3ae8d310eb6) (w 0x3741b682a102b6 0x1f5c0fa805b1266 0x56e534855281bb 0xd8c4e787890e9d)))) (q (q (q (w 0x56e02b815a82df 0x209a0fac2910e25 0xc2406e87d702de 0xd26593898882df) (w 0x5bc5028b27132d 0x15f20b7c3b701ba 0x14942f5436b8a5e 0x2ec293801a894f)) (q (w 0x8d41d680f90bd6 0x152e0a283210862 0x35922b8c5b50eb1 0x112c2a84577964e) (w 0x5bc2bb8d1e8bab 0x15bc4e6416f81ba 0x10b40a289168aef 0x245a324c2eb0612))) (q (q (w 0x22d23e2c9691a32 0x1cc46d847c9860e 0x1a6c331870d0c52 0x23b446d87590e86) (w 0x209441688991532 0x17842d687c91056 0x149c183879506da 0x38c5b3834e8f93)) (q (w 0x206440d880f149e 0x19fc0e381cb1562 0x26ac0088173169e 0x2ec43a184d31b16) (w 0x20b43dc883911da 0xdb4150882b104a 0x1f2445a8809860e 0xf1436f8307102a))))))) (q (q (q (q (q (q (w 0x3740b7836d076e 0x209c3e247c98fae 0xf0c1d887c90c92 0x1f5c3ca816f06da) (w 0x209c4cb464981ba 0xdb41db864917fe 0x354c48b464982de 0x265c3ca87c4902b)) (q (w 0x339c2d68d628f8b 0x16942d3867f0bc2 0x23b42938bb10e86 0x20b440487951532) (w 0x4c44b48997104a 0xf0c36f82a10ace 0x4c61b683b7078a 0x1f5c0988d530f89))) (q (q (w 0xedc1e183b101ba 0xf16324816f06da 0x2ea324c5b515f5 0x152c40a47c5828a) (w 0x1f5c09887c88a97 0x1cf41e283a701ba 0x25a42a5816f068a 0xdb41e183b11aa6)) (q (w 0x1cf41e283a70f2a 0x3743eb834502de 0x5be2fa8a4a8263 0x13cc1e2c1111451) (w 0x1f261948b048a97 0x91c576889d0dcd 0x2026350867304a2 0x3b44048a4f0a95)))) (q (q (q (w 0x1d0c3ad822508a6 0x2a6453f86050e82 0x22ec45c88971556 0x1a842f68673117a) (w 0x114c24386e488a7 0x1812229c6a10ce6 0x23dc44b88bf090a 0x19cc229875911ea)) (q (w 0x5da229c6a10bda 0x206c3fe8279145e 0x9140768a4f0f96 0x1b9c1128151099e) (w 0x2bb412987410e86 0x2aac45f8a7f0c0a 0x23cc47b8897170a 0x1a842f6867311ea))) (q (q (w 0x13cc21a847084a7 0x13342e98514890b 0x181444c88e90e82 0x1ecc4378865090a) (w 0x17b433986e50f9e 0x114c3ad88090222 0x1a84129875909e6 0x216c2a38458890b)) (q (w 0x21842384487899e 0x18143a08435090e 0x22f445d88971556 0x19cc22984f3090a) (w 0x1a8412987590bda 0x21cc244851488a7 0x8940118ae30ba6 0x29fc3a186e501da))))) (q (q (q (q (w 0x133c56e8aab117a 0x2f343de889f170a 0x94c3ac84530c26 0x94e33985ed0d42) (w 0x114e2f982a3107d 0x2912242c37d1485 0x34cc302448782da 0x1ef626384588ba7)) (q (w 0x106c404c119028d 0xac26e85e10bd6 0x1d2c3a7823d1792 0x1d7c4778b76902b) (w 0x369c441858c903f 0x1c6c15d48278aaa 0x20a441cc6071057 0x13345bc4895912e))) (q (q (w 0x1d0c3a0837b06f2 0x145443e88709173 0x22f656e88ba90fb 0x1a7c30288dd96ee) (w 0x2f0451748ef8bde 0x2252513c3bd053e 0x290e1bb830102e6 0x2916125815703f5)) (q (w 0x1cc2525c1130bc5 0x20ba532c6e5152a 0x4341e74a6986ce 0x28fc30a82d905aa) (w 0x64c44983771506 0xa7c2f68b9317a2 0xd6c1178360879f 0xd8411783ae951b)))) (q (q (q (w 0x8c41af4ab186b6 0x2b9644b8604957f 0x1202599c5270bd5 0x149c2504b678886) (w 0x336e066858c9783 0xe5467dc4df0055 0x34663a7874b0726 0xe8c0154beb97d6)) (q (w 0x18cc2514d1f8742 0x9c01286969a4b 0x34de03b82ca9a67 0x5d45b94d478662) (w 0x352608c814a96e7 0x23826a5c5030b19 0x11445234d4d9186 0x4540a54d5588ae))) (q (q (w 0xaf26adc0bb016e 0x17cc3d148c99192 0x1fe40bb4d5d8be2 0x1ed439847f99a1e) (w 0x128a6afc1730f6b 0xef416a4d638a4e 0x35ae107865a9acb 0x30fe1e48c3f0eb5)) (q (w 0x35b60d283d905d1 0x2c426b7c78d0e9d 0x30ea6b9c8cf1532 0xe141ac4c3b878e) (w 0xbf455987309aeb 0x171c2c24ab38326 0x1ec442183809aef 0x35e620985e48703)))))) (q (q (q (q (q (w 0x1d026bdc4370955 0x1ec44214d7f8b4a 0x21416b48438706 0xdf433d4d818796) (w 0x360e02080c48cf7 0x349c6c3c4cf0e81 0x43c3ae4d898cfa 0x16026c5c3cb05ae)) (q (w 0x1ac43e74d8d89e2 0x1e44319873a8d63 0x1d7456285b89b27 0x45608a80949b2b) (w 0x2cf617683b31679 0x100269ac3751a69 0xb540dd8d9786ee 0x20a441987bb0576))) (q (q (w 0xa7c17688f511f6 0xd826ccc377077a 0xfe26cec20f07d2 0x13cc3094da584ce) (w 0x36be10783609b53 0x10026d8c59f1761 0xdcc15d8db5843e 0x36ee1f483589b73)) (q (w 0x1d1267cc37319f1 0xe441674dbd8b32 0x370606985889b7f 0x370e1558533107d) (w 0x91612882450801 0x213a6e2c2a5107d 0xddc5fc4dc79556 0x4143ae4bf984ee)))) (q (q (q (w 0x142c32c41058206 0xf045284dc98b0a 0x373628f870c9b97 0x1822566c46b1599) (w 0x1d6a226c44d0be2 0x1c1c3cb4dcf8d56 0x1d726e8c42d0852 0xa845e84dd38b6e)) (q (w 0x5d41614dd586ca 0x1bcc2f34dd786e6 0x19fc1bc87428de7 0x376e3678d6a9bb3) (w 0x37760b682a3057d 0x5c40b5c16b148d 0x37863c68cd29bbf 0x378e0c88d510c29))) (q (q (w 0x28a40e18223149d 0x212c0b54de59a02 0x378c6f2416b94fe 0x5ae2f68ddf02d6) (w 0x121e22b8451090d 0x60a6f2c7790e95 0x379e16582cf065e 0x1cc21e2c4e90789)) (q (w 0x2f9e179829f17ce 0x84a6f4c0f5085d 0x1e243a54deb845a 0x37be07980d69bdb) (w 0x118a6f8c4d7097d 0x167c6164df389be 0x1d0462284390b42 0xf3a21ccaab107e))))) (q (q (q (q (w 0x9d452843cf85de 0x271c47589748b43 0xa7c17682d491d7 0x352e6a58588985b) (w 0x37d63988a671691 0x1eaa6fbc5ff1055 0x17aa6fccdc30552 0x28a26fdc5270f2a)) (q (w 0x1d6c56281050492 0x2d8633e8b608493 0x18226fec5270bc1 0x37fe44b88291056) (w 0x380651d83a30e9d 0x1d3c3a5839515b5 0x14d629a8d0c9c07 0x9dc3988a950dcd))) (q (q (w 0x34362ff883e952b 0x38161978331002d 0x1d1433c83710f85 0x91c6974e078e82) (w 0x382611e802a9a5f 0x382e1c6838f0055 0x3e47044e0d8592 0x197a704c2cd0592)) (q (w 0x33dc4be4e0f8422 0x222a708c955130a 0x1994325488b9442 0x38561c883589c27) (w 0x255270bc2930e1d 0xc5c1654e1986ce 0x12845b384a29c37 0x182438d82be9c3b)))) (q (q (q (w 0x2e402780949c3f 0xa8c6cd4e218176 0x2cc62cf8b309b37 0x115437288bd0c09) (w 0x3542c645138a26 0x38966e384029c47 0x389e44c88e91461 0x1d02714c3630585)) (q (w 0x19cc5974e2b8b32 0x38be33486069c5b 0x1822718c0d506bd 0xd8c2004e3394ce) (w 0x1b8e33186e30ea2 0x100271ac7790e9d 0xe445aa4e378446 0x38e625e858496ab))) (q (q (w 0x1b9271dc69f1775 0xb3a71ec4e909ee 0xd9c3a14e3f80fa 0x390e3398e2a9c83) (w 0x1d6a722c6b70eb5 0x239a723c6a90792 0x1682521ca2f1486 0x169c3a2426f84de)) (q (w 0x293a724c37b0b43 0x16a2725c59d0b36 0xa7c15e4e4d81d6 0x394607384029c9f) (w 0x2b461de82f915a1 0x2c42729c6830e95 0x64c4504e558b5e 0x1a7c62e8b769143)))))))) (q (q (q (q (q (q (q (w 0x64c56c861498bb 0x1f0a72bc3bd0bda 0xc3c3984e598cee 0xd8c0b382c89cb7) (w 0x19a42f78b4f0c0e 0x397e0c481649cbb 0x9ea730c3c10eb9 0x110c2334e638442)) (q (w 0x2ea65d4875a9ccb 0x1812733cb870ec1 0x39a646885ed15ba 0x1adc3ad825117f5) (w 0x17cc0a886069cd7 0x209451f8cb482a3 0x38b62cf8e2c9cdb 0x1542737c29f05b1))) (q (q (w 0x1dec57e4e7188ba 0x39d62ea86049ce7 0x91c13d4e778bda 0x23c2204c4030812) (w 0x19cc1e74e798e42 0xcb403b8c50879f 0x39f644c8b1c9cf7 0x196a73fc077059d)) (q (w 0x2b9c24d4e818422 0x3a161c887509d07 0x3a1e0b383910591 0x2f1a744c1610305) (w 0xbbc0b98d27153e 0x2cc62f68b309d17 0x70a746c79119dd 0x30b2747c2250442)))) (q (q (q (w 0xdb43a14c2d877a 0x3a4e19682cc9d23 0xbc415e4e9580ee 0x2403d4e9780c2) (w 0x2e6e1768b9a9d33 0x128a74dc3c31969 0x37aa27dc49f09f6 0x87443f4deb82c2)) (q (w 0x21fe39089d0843b 0x35b23dec4370f79 0x17d45b54d6d863e 0x21d6285887496d7) (w 0x375267cc30119f1 0x17bc7094dd58602 0x357e1848d5e9c27 0x1a513c2ed144d))) (q (q (w 0xacc06e40078eaa 0x16e3aa805a81bb 0x37e2098c1b90261 0xe436b4df98e36) (w 0x19b45b946d58daa 0x2dce3228c848daf 0x372003c2b3000d 0x199447740dd8eaa)) (q (w 0x16e0dc805a91df 0xea098c2b30261 0x540f74c8584ca 0x3a7e00a81f09d3b) (w 0x3a86331865918f9 0x127c25084db08cd 0x3e41d74ea38902 0x3a9e1d485849d4b))))) (q (q (q (q (w 0x3aa627c84d50a59 0x30d44da859913a5 0x3ab62f686049d57 0x25fa757c05301ad) (w 0x19cc4ca4eb18ce6 0x3ad60b989209d67 0x24844bd83cf12a9 0x35343a04eb792fe)) (q (w 0x24f4153893a9a9b 0x320e2f78c829d73 0x15ec12a84f11655 0x2a64410875d0eb2) (w 0x3af63558e569d77 0x390475fcb131939 0x1f0c40781fa9d83 0x3b1611c83589d87))) (q (q (w 0x29da763c50715d1 0x2e9459b4ec9894a 0x20fc4798762974b 0x2f3622a8bcc9d97) (w 0x3902766c1a303d9 0x1c4a767cbbb1626 0x3b462ed81431896 0x2532769c22b0529)) (q (w 0x2c4c5884ed584a6 0x4f42f24ed78e82 0x3b6e044800e9db3 0x5a76ec33918a1) (w 0x159c47f4edf83be 0x3b8e00a849a9dc3 0x360a772c6370e2d 0x360e2bf857b0216)))) (q (q (q (w 0x1f0c12281571b55 0xd2c26980e30cce 0x39041b78cb5069a 0x2aac1b382a71016) (w 0x233c51f88d11046 0x17a2122c8db0f76 0x284c3984cb5828a 0xde413a84009b57)) (q (w 0x3ba65cf8e409dcf 0x388270bc7951c2d 0x18dc74e4eeb802a 0x3bbe355894a9ddb) (w 0x1622778c0cd06bd 0x3bd60928ef3823a 0x1c062f287010bc5 0x1622757c11b1d5d))) (q (q (w 0x12dc77bc02b0192 0x318619a8c609df3 0x1d2a77dc78719a5 0x97c1094e019c02) (w 0x1dbe3b786589dfb 0x197c32c82610425 0x3bfe1de87608427 0x399e3508e6715d9)) (q (w 0x3c063b08b8717f5 0x16b42e28e671411 0x3a43e788409ccf 0x13d4086822107fe) (w 0x378c0e182bb057e 0x2fec30b82d505b2 0x2a0c51f880d105a 0x5cc30488931136)))))) (q (q (q (q (q (w 0xffe17781930bda 0x313227acaeb151d 0x1bc43794841824a 0x1bce51d865a8de3) (w 0x1fca575c59f166d 0x371c7204c4d8fbe 0x8f411d82d09e07 0xbe412287309e0b)) (q (w 0x25840c989e0848b 0x280c1de89949e0f 0x17142e3803a9e13 0x3c3611c81869e17) (w 0x288a717c5ef1c5d 0xaea787c2a1060a 0x3c460ba8a7f0452 0x540a283331c41))) (q (q (w 0x28342b3899f1216 0x14cc0cb4a0d8ac6 0x8a41c041978a62 0x3c5603585549e27) (w 0x1afc78bc6c10075 0xbac1668cb89e33 0x3c7610283589e37 0x38da6dac2251b69)) (q (w 0x2b145954e378452 0xc3c4c54b2b8eb6 0x380a790c9291e3f 0x2e541674f238f12) (w 0xe4c0154f258592 0xaa794c3951e4f 0x362795c389070e 0x1792796c35f023a)))) (q (q (q (w 0x17d45114f2f8e0a 0x3cce106803a9e63 0x1d0a79acbaf1289 0xecc1224f37973e) (w 0x3ce600b849a848b 0x3cc64e38f311391 0x1f3c5148e4b1c0d 0xdbc3ae8ac50b6e)) (q (w 0x2a6469888d11556 0x1f3c7034e4b919e 0x34f61e3836f1a7a 0x392c69e86a70ae1) (w 0x233c5558a991a62 0x1a3468f4d3191a2 0xb22346c74f0e96 0x19944e44d3d82f6))) (q (q (w 0x272c35089c69c0f 0x1aac3db8b629c97 0xfbc04681268f6f 0x2a7c45a43ef8276) (w 0x17ac40485e0953f 0xc4417f89569013 0x241417c89009e77 0xe4c6244f3b9e76)) (q (w 0x9240738d9e9e7b 0x100c5178b350446 0x214447388f51b2e 0x334529422386ee) (w 0xaa124c5890b0a 0x8fa529c399072e 0x8fa6cbc7070df6 0x365c14d8d9f8d22))))) (q (q (q (q (w 0xdc01580d90976 0x1acc3584f3f8072 0x3d0611883588d63 0x1c42446c88d0bad) (w 0x3d163608f438512 0xa5a77cc5bf1df1 0x2d3c4d34f478466 0x3dc0a34f49935a)) (q (w 0x1b0c3bf87729e97 0x3d3e3fd87c69e9b 0x1c5438682370529 0x3d4e12d87129ea3) (w 0x17aa7aac3651309 0xf441ad4f578a56 0x3d6e04682e89eb3 0xba27aec28703cd))) (q (q (w 0x28c42044f5f834a 0xd327b0c12f06ee 0x199446e4f639a3a 0x199c5fc4bb99772) (w 0x337605f8cdc97f3 0x230a7b2c17f05a1 0x2e7c5184f67855e 0x5ec7664b9f860a)) (q (w 0x3264625888a9d9b 0x352c5e7858c9117 0xa4c31581ee9ed3 0xa1c1ec84309ed7) (w 0x3dbe26d85ea9edb 0x1852253c795094d 0x1cc27b8c1910d5e 0x32d254bcbfb152e)))) (q (q (q (w 0xa41d64f738f2a 0x14c04a4f75804e 0x98c1fc4f778236 0x3bc67058ef09ef3) (w 0x3dee32d86851896 0x3df601584b71931 0xaa7bfc4cd0b51 0x1ccc3cc4f81872a)) (q (w 0x3e0e2c483530ea2 0x25344a58a131be9 0x5927c2c94f1276 0x74e0bc823f03a6) (w 0x11841ab80cd0056 0x18f431d8ea71a96 0x352a7c3c5c50e4e 0x1d427c3cf8706a6))) (q (q (w 0x15844854f899e52 0x3e364e289b11f17 0x27227c3c7211f0d 0x27927c7c9cb1692) (w 0x37d44f34f918abe 0x33ac4dd4f9393c6 0x27ea7cac9c11372 0x3e5e5008a0919d6)) (q (w 0xb24167832d00f9 0x3e6e2dd8a109f33 0x31f43064f9d8b0a 0x1d2c1c5879e9f3f) (w 0xea47ce4fa18ea2 0x27e467f8a069f3b 0x3e7c4498a99142e 0x285c5024f9f9396))))))) (q (q (q (q (q (q (w 0x68c0b281671f3e 0x18127cfc63b0c86 0x3e963ae8fa395f2 0x3e9e0be861d02c9) (w 0x104420b88e50171 0x59411f81ad0536 0x225c3064fa98012 0x3eb63ae8fab91ea)) (q (w 0x3ea40b38faf93a2 0x16b41d8863111e2 0x74c31e4fa998fa 0xec47cf8fa903a7) (w 0x1254230802b1f2e 0x16142d685bb1f3e 0xe41d8844b1c1e 0x1d4406683571f0e))) (q (q (w 0x3e7e7ce8d4b06a6 0x25347d4c5ef1abd 0x3ec64fb893313fe 0x104420b81ad1c41) (w 0xdc11f81650536 0x174446941ad8072 0x3eb44e68cb91f26 0x27440d681670e56)) (q (w 0xec463e8fb111e2 0x24dc3328fa8835b 0x280450289fb12a2 0x74c3188fa7035a) (w 0x125425d87510896 0x12bc23180cd0056 0xd5c1a98f9f001a 0x3e0a0d6cf871a96)))) (q (q (q (w 0x6b42f085e30832 0x352c7cf858309f2 0x1b5428641ad9f0e 0x34e44e841d39c1e) (w 0x27ec3db89f29f07 0xb8c0da4f939412 0x3eba7cfc03902ca 0x64c7334fa998fa)) (q (w 0x28044f9893712d6 0x62474287251f52 0x16341ab8f9f02ce 0x74c2d68e0f0762) (w 0x136c246862d0c72 0x119c1d484650052 0x6b47c3800d0896 0x399e0da816483a7))) (q (q (w 0x280c4f787b713ed 0x31b4710807a9f3f 0xa6c208841707a2 0x1ee01c8037047e) (w 0x27d44a983cf12d9 0x94c4e3429b9272 0x272c4e7829b079f 0x1aac0c98f009f53)) (q (w 0x27bc4fb893312ce 0x3eac69c4f019406 0xffa7d6cc7d0536 0x24dc4b58951053e) (w 0x3eb478043ff93e6 0x5f43928fa89e03 0x125431c855500f6 0x161425784630056))))) (q (q (q (q (w 0x3e1c1a2800d0012 0xd4c3a880cd06ae 0x6b40e987231a96 0x321c45e8be29f53) (w 0x27ac4d789fd13ea 0x2f8e19782c8917b 0x272c45e8fa31a71 0x34f269ccbd318fa)) (q (w 0x34e44e74fad865e 0x3ebe0c987b69a73 0x5f43928f0107fd 0x1554015807b02ce) (w 0x34e424a863908c2 0x16b428185bb1c1e 0x241d8844b1f52 0x3341ab8f87068a))) (q (q (w 0x1c8c6a583530ea2 0x254a03dc1ad03a6 0x281c49c8c8f1abe 0x594171872c835b) (w 0xa543cd871283a7 0x6b60d68a0885c7 0x1192780c8970c11 0x1ec0068f9d0c66)) (q (w 0x369c0be8e0c9f0f 0x52c2aa8b951c42 0xf9e1f3802b07ae 0xf9c7cec77d0bc1) (w 0x13e423184950c6e 0x342e28a37095e 0xf9e6a580cd006e 0x321a7d4ce330e61)))) (q (q (q (w 0x2be45b94fb194ce 0x27e44f88a051b9e 0x3ed603b88f09f67 0x5cc4918223126d) (w 0x234456a8add0c12 0x3ed465f89450e62 0x318c4e88bd31f66 0x318e3a883b10aaa)) (q (w 0x19a46af4fb58896 0x32fc5e98fa89f6f 0x5f45e981ad1f66 0x17843ca8f3f02ce) (w 0xac31486371f6a 0x12bc25d84f908c6 0x241d8844b0b0a 0xf9c0668357001a))) (q (q (w 0x3e1c6a583530ea2 0xca469b4f3f80f6 0x118c3148c629f53 0x3422582e30052) (w 0x1c4a631c7510072 0x2812208c4150822 0x32ea7dac9f91906 0x2b544e688f11a6e)) (q (w 0xf44208875d11ea 0x142c2d683b118c6 0xf9c2dd89d109fa 0x3cfc2818e0f00f6) (w 0x318e7c38d4b06a6 0x18dc3158a171f65 0x16ec70789d118c6 0x112c1f38f3f0a06)))))) (q (q (q (q (q (w 0xd4c3a8807b0762 0x24c21f3cf871a96 0x18245b9894b02e6 0x273c79fcbd318c7) (w 0x3ee647a88971f0f 0x1ce416489d10eba 0xe41d882950e26 0x3cfa7ddc6270c6a)) (q (w 0x23d43ae4fbd912e 0x27447e0cfbd1f7f 0x3f0e1e88c6d07fe 0x1d441a283b11f76) (w 0x383c31a8d4b06a6 0x1614313850b0b5a 0x3efc5e98f009f77 0x3efe0b38f0193a2))) (q (q (w 0x28dc2c285ad1f76 0xa426b84db1c1e 0xf9c319862708c6 0x1ec00683b10896) (w 0xf9e06b858c80f7 0x2423383a9004e 0x3eee03d8037001a 0x294c7e2c3170591)) (q (w 0x3f261ce87509f8f 0x2aca783cf071259 0x26da7e5c69d0bea 0x18527e6c9b90bea) (w 0x1ca40da4fcf8bea 0xdb47454fd182ca 0x3a4469389209d17 0x2d244fd4fd398fa)))) (q (q (q (w 0x2c0e1508b029fab 0x18127ebcadd1e7d 0x3f545004fd998fa 0x3c42aa4fd59fb2) (w 0x246a58fd981ae 0x1ee7dd807b006e 0x373a7ddc17b02c9 0x285c4e64fdb9532)) (q (w 0x3f7e3eb89829fbb 0xaa7f0c0f101ad 0x3f1e7e3807902fa 0x26144bd825312fd) (w 0x3f7e7ef8fe38fae 0x260c4908fb712f9 0x241f34007800e 0x49408e858687cf))) (q (q (w 0x281a1f3c3e71f6f 0x2a6446b875d0e62 0x281a7f2c8931132 0x1d7449c899b1cb6) (w 0x224c44c8a9911ae 0x3f9e5e985ad0c12 0x27427d9cfb3140d 0x18244498a990eba)) (q (w 0x1e543894fe98b5a 0x3fb65e98fe89fd7 0x9dc34e83671759 0x26144fe899b1406) (w 0x2eb649c8a0913ea 0x119c1d4802707cd 0x16c4a743e7801a 0x99c12f865a9fdf))))) (q (q (q (q (w 0x3fce725875a9fe3 0x3fd63eb8cbb1301 0x3fde49c8e5b1335 0x3fe64948e5b1315) (w 0x26dc493869f1cad 0x26e44ad89891376 0x224c541816e9ff7 0x280c4b68c870326)) (q (w 0x24e450489f513fa 0x27b447789909ffb 0x373c4fb48ef93de 0x23bc4974fff84a6) (w 0x224c54c8fff11df 0x2e1c67b4fff8c12 0x27ec7ed89f2a003 0x2f4c3048fff1126))) (q (q (w 0x27f42f78fe89fb7 0x400e44b8f8e9fff 0x3ffc802c75d11ea 0x16b4314816502ce) (w 0x3ec47fb4fff8416 0x59c0b24fb19412 0x3fde1d88e0f1fce 0x280c4b682f91be9)) (q (w 0x3fa2803c9fd1336 0xbac0f38fe982ce 0x1d7447a8ad50e62 0x3ecc7fb8637200e) (w 0x383c5e985ad0762 0x401e8038a069fef 0x1cc2719cbd31c65 0x38cc4e690099e76)))) (q (q (q (w 0x6240ed8095016e 0x3a1403f816502ce 0x2ba470780091fee 0x96c1f483d30416) (w 0x76e092803b07c6 0x31f44fd86651401 0x23d444b8fd49c67 0x2f4c7fe8fd58eba)) (q (w 0x397a805c5ad1fef 0x18e4319900b1d0a 0xfa41f18fff03b6 0x49401d8ae90416) (w 0xa470784950b0a 0x119c1d48465004e 0x1ec00683b10896 0xfac01d41db87ce))) (q (q (w 0x82c0b243e787d2 0x3da27ffc2631cbf 0xd40ed80091fb2 0x33ac5004fd99fe2) (w 0x514710500d93f6 0x27ac2b6891aa01f 0x25b41798df4a023 0xea809c9fd1406)) (q (w 0x3f6603d8ef51fb2 0x27e43ae8af91c5d 0x2af48045015940e 0x273c80a8fb1157b) (w 0x62480bc55500ee 0x59c2d683b10c56 0x1d747508faaa033 0x40640b39007201a)))))))))) (q (q (q (q (w 0xec422584630052 0xf8c1e98267001a 0x1d445e785850b5a 0x3ffc1f48f6906a6) (w 0x1ec0ed8ef50076 0x32f480a4ea19fb2 0x401c7d3900d0eba 0x118431486310056)) (q (w 0x112c7ff81671d42 0x3341f1825f0762 0xf4c5e785850b5a 0xfa47b483530ea2) (w 0x1ec0ed8ef50076 0x2aec6434cbd9fb2 0x3cec8048fe5119e 0x2aec55e8a089577))) (q (q (w 0x257456a8daa9577 0x16b44e8875d11ea 0x2b3a55ec44b1f66 0x2c3c55e4dab85f2) (w 0x112c65e8fb31576 0xf8c1f483d30762 0x16142d68ef50076 0xd4c3a8807b179e)) (q (w 0x2af67ec81db1ed2 0x18cc38984db08c5 0x3a860be823e997b 0x3eb431f84610056) (w 0x1c8c0068733197a 0xbbc1bb8bd09f4f 0x27d44cd8c8f053e 0x3f044a9896d1272)))) (w 0xfab87fe 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,5111746643765315348692578358542389),(17,224855228514332),(25,222656339492894),(38,126033542186047456325828627),(45,8855247873136459685929),(47,93091900048575593386844185),(61,71335220526403601028341923),(78,139653412798563),(110,1080956278068961333),(130,210015244001311),(131,1270064574820999191),(138,100066363891858),(152,76775939702581303783628841),(168,195720317820963),(173,1603398571909218325),(174,127243058301481241373081635),(177,855787295844130979),(180,1342130966160039973),(181,3992318001811002084079546990054010034137038866),(183,1612350796187099174),(192,98967523492005),(203,31132976175410885589000222),(214,628949711434247903126825713762),(226,29017651170518961221894171),(228,10920972421984172711944),(233,76775940166522441596960931),(237,71335220526406349807411363),(250,77380144857966262831554733),(265,8707921659766498492578),(270,1342132618984276011),(273,126941897095516477280682037),(290,4612231016109069262903),(292,1058467972921122988),(295,13909115278344526905364),(297,69827377897575),(310,1612380484343308391),(311,34155032438498081972142108),(332,131954281685163),(333,5152301546758361939615233331830842),(344,118779101842672837326028818),(369,2832537686050201964323873003097296572324872360),(420,1139543211103649856),(436,93090424349585941761245209),(437,12765570287955625025562),(439,1711436585461309485),(448,22971952030670855738851356),(462,139101912703165),(467,1135012671898730676),(468,14228742341),(482,1765463286167887918),(487,126452361044081),(499,140201558532283),(503,77077323035165512447508633),(505,1144019871287689398),(506,140754468716763),(511,623991299749885082857206480954),(516,6491123774564741343056225133461536),(520,72846562344924367744917689),(540,69288544848913867081129281626046873644),(543,1612398076529352807),(544,126034132625999394608021571),(550,195717969240100),(553,229253677752355),(573,13624737991),(578,208915598319661),(579,3136257270044453732370),(595,1085491219013312672),(610,1603328202158407701),(634,31132348864494847419252744),(637,1044948926493917320),(649,34156213174252132622835785),(666,218259165700130),(668,36573806351875683616440361),(677,1765463285496799278),(696,1720444884026613839),(699,16643596313),(720,1711436583582269469),(724,29017651170518961221894172),(732,3542202753600092225566),(745,486442641329258546),(746,1744965),(764,1612349146650714147),(765,16710942774),(804,1720444883556851791),(814,8781713157803979694253),(829,1711436585461260333),(838,140754468872373),(840,138554573168874),(841,1071985916682657962),(856,1751970081485447198),(874,1144046262788374758),(875,195720250826797),(881,792358093870198121375482757176),(884,15532428756830967447572),(888,8892407134146174632096),(889,1139541563380416668),(896,1085497817425494176),(911,237501088940082),(943,14093884489946221781051),(950,1148547663123964106),(951,1148547663123792063),(977,213859441066002),(978,1751936542488027170),(979,216058464321554),(980,26374594578),(981,218257487577106),(982,220456510832658),(983,222655534088210),(984,220457182003228),(985,224855362748446),(986,544994935116857380),(987,572015983461122086),(988,3481897),(989,3547457),(990,1459212463790161989),(992,3252489),(993,213310356422684),(994,8301904129062719357064),(995,217708402933788),(996,869297544567750809),(997,222656205258780),(998,119988027662287466500734994),(999,213860246470686),(1000,77378373754336014710841499),(1001,217708537167902),(1002,117570176023058208151322642),(1003,1144037462735388731),(1004,72844901930781155104465056),(1005,233103042428978),(1006,29319587364915352709799961),(1007,3219733),(1008,3252501),(1010,3252503),(1012,3514649),(1013,3186971),(1014,3219739),(1018,1080967826297438376),(1019,231453774987314),(1020,25692736060538478311809058),(1021,3252517),(1023,3350821),(1025,3252519),(1028,9445746390017544257688),(1029,1711436584052072507),(1030,3547433),(1031,3186987),(1032,3219755),(1034,9445872500154368991384),(1039,314470926191660839755829436457),(1040,3383643),(1041,3416379),(1043,8670956120073295003800),(1044,3449141),(1045,11363640238757300838436),(1046,3547445),(1047,34155954726159423440871465),(1049,3449143),(1050,2941239),(1052,107605761626473150496022564),(1053,3416411),(1055,229254751731762),(1056,122608164495519),(1057,37479504601416623416770588),(1059,1013431975708008608),(1061,1603340847884378153),(1062,1153045214564720793),(1065,15975173135897138233376),(1066,3219787),(1067,3219821),(1069,3219781),(1070,3252549),(1071,3187015),(1073,3252551),(1075,3187019),(1076,3318091),(1077,96717644530287597978984473),(1082,1058468521871622306),(1083,1058466322244468931),(1084,3416405),(1085,3449173),(1086,59152836550375828698353982977071194140),(1087,2039934),(1088,1387144423317872681),(1089,1058466323251159240),(1091,191869879681052),(1092,828761848514101396),(1093,8892402629445357707420),(1094,38387453493361539474391072),(1095,3514721),(1096,4685896365526550503446),(1098,15532644931812305838116),(1099,3449189),(1100,3481957),(1102,3023207),(1104,15532653962653879164969),(1105,3481959),(1106,3383659),(1107,3416427),(1109,13624737989),(1111,959367887847751827),(1113,37480832969676653955743772),(1114,11363757331797856657449),(1116,940872212773681076105990701121),(1118,5152311464787409515626657137696836),(1119,3481969),(1120,71939757236704607144108230),(1121,227055728476210),(1122,9298240007917838893258),(1123,923340188796805266),(1124,37782916629923850497703956),(1125,4612194957624632320041),(1126,15033630841),(1129,563016481458847800),(1130,1071986469458288813),(1134,13171484235866900537385),(1135,819747501359243321),(1137,14295851208),(1138,122607761547410),(1141,93700237360111286743392297),(1143,594281949503797045160649211972),(1144,16644833432),(1199,136903828127798),(1230,1008922878186299476),(1285,112161730027669),(1286,7121262960503405092949),(1287,15034122361),(1288,16644833492),(1289,864790092622274615),(1290,864791196093849657),(1291,15034024057),(1292,7084369471803746623542),(1293,7084369445960928378933),(1294,117111143178393),(1295,6752269527285920612488),(1296,1071986469458452675),(1297,544989436484976690),(1298,3121509),(1299,38388006945207401260163094),(1300,215509513912350),(1301,2877989338365145890834),(1302,986402131136774339),(1303,1711436585125814325),(1304,1711436585461358645),(1305,1720444884026351671),(1306,869299194237984922),(1307,140202431078602),(1308,140203504918735),(1309,139104127639708),(1310,195724143591522),(1311,3383607),(1312,36573806351877332951031849),(1313,563009331411722281),(1314,1342104577746755623),(1315,2804202360970796040210),(1316,1062978719374139562),(1317,1013431975908991131),(1318,167680623869980),(1319,216059135492124),(1320,2878034374362090684444),(1321,112163139592373),(1322,1071985916615409820),(1323,1139541013624758459),(1324,93695551328666912121307177),(1325,3984938122718229372978),(1326,207265190395972),(1327,869298094726176922),(1328,122060489056403),(1329,986391685037809818),(1330,4464621033075992297528),(1331,3088741),(1332,37783101291024319775170601),(1333,140754468577483),(1334,130306826412186),(1335,130305752391836),(1336,1630363545428901930),(1337,1076469725167837367),(1338,4612181473215237333045),(1339,1630371791967707210),(1340,1630365194897940522),(1341,1071985917487964323),(1342,102266795630643),(1343,195720318345252),(1344,1603335349118509092),(1345,3383655),(1346,11363757331797856657444),(1347,17614096474918247351157474233877225490),(1348,4685954936513512489010),(1349,140204713017537),(1350,104466155413658),(1351,195719982514212),(1352,207264854605860),(1353,1711436584387829820),(1354,36574175502958527894716457),(1355,544996034964029478),(1356,3383679),(1357,3137913),(1358,4686017992406457630776),(1359,13171538251021392715817),(1360,4464364296557258113044),(1361,15975132598552018321428),(1362,77380144655277889508679840),(1363,9445818456959444656288),(1364,1148524020402397338),(1365,3416445),(1366,3121529),(1367,14295867587),(1368,76169411041232688092774554),(1369,4464607518428148195369),(1370,1724940787072729136),(1371,1139515171880214682),(1372,77380144655278989221634208),(1373,345768760504157699407939535139347228033086),(1374,614089594743031565090266013859),(1375,1067456478330593434),(1376,1603350194404778020),(1377,1711436584387567645),(1378,210015244378174),(1379,9371950397727291392174),(1380,28253823032),(1381,3088705),(1382,896282853212880934),(1383,25703686200),(1384,572023680512041015),(1385,4686017981958547005481),(1386,3449209),(1387,14295867593),(1388,197370860912702),(1389,139104396091548),(1390,3416421),(1391,572023680512278584),(1392,3416373),(1393,210015244394575),(1394,231454446207044),(1395,1612398075388420194),(1396,113262516822174),(1397,1711436585058967637),(1398,1612358493171146790),(1399,196819494158374),(1400,196819964190790),(1401,1612358493171146822),(1402,1080980466922553369),(1403,37782326334113491792052260),(1404,3137893),(1405,1720444883556876367),(1406,140754468479157),(1407,11363446581224343371796),(1408,196271349284958),(1409,11585118262331840045082),(1410,869297544769216676),(1411,1711436585461309493),(1412,1711436585461358651),(1413,23576414949485369715179550),(1414,2941285),(1415,14295670937),(1416,1720444882952658999),(1417,3137917),(1418,210564866211932),(1419,27918278712),(1420,9445818463007429755055),(1421,1720444884026400823),(1422,28455149624),(1423,1139516820946329748),(1424,8301904120816382165128),(1425,77380661380308926490812592),(1426,216059739791394),(1427,16980517057),(1428,1153045214564720797),(1429,945824577541351404649922805790),(1430,196271215050844),(1431,563009333626634308),(1432,4612172463818503004233),(1433,1153054010859135136),(1434,1711436584052072501),(1435,208915598762076),(1436,945863568387721800245870182461),(1437,11363739320698083385380),(1438,11806208973589176557600),(1439,11363460092572981239833),(1440,14093884488297558319159),(1441,1711436585058705461),(1442,11437260579666835972118),(1443,1603343596932317252),(1444,195720653922372),(1445,38387453335714659312222246),(1446,38387453349225458194333734),(1447,208915598762044),(1448,195720251088973),(1449,13208332681418425950249),(1450,139100771754093),(1451,14295400517),(1452,1711436585126076501),(1453,93694149362606511313272854),(1454,1711436585058926652),(1455,14698496095),(1456,1603350193397932105),(1457,1612358492768493606),(1458,13577312605488510935113),(1459,126457663250629),(1460,196271215042620),(1461,1612358492768493638),(1462,210563725279268),(1463,140204713058540),(1464,1148557009375559868),(1465,1603407919570575428),(1466,1720444884228071518),(1467,13577312605488510672937),(1468,29017208394613598349262876),(1469,208915598368813),(1470,1603398572244901929),(1471,11363464596172608708628),(1472,1612349146650828835),(1473,242661940067096226279310377001),(1474,3449191),(1475,3137895),(1476,8744621485983115149468),(1477,14130485214428430483494),(1478,13208364209366475661353),(1479,195728975347780),(1480,230905965559902),(1481,1603340847884443689),(1482,74961259993875254596665493),(1483,959370086870974611),(1484,126038375449184045097173028),(1485,11363487116369903132708),(1486,7859249836836194402440),(1487,563016481458626613),(1488,563016480049299512),(1489,563016481123303480),(1490,4686036005155968368732),(1491,4686036005156035477596),(1492,4686036005154961473596),(1493,628946084214071732560241180846),(1494,5152356033651507408378877432889470),(1495,206716306726965),(1496,1711436584052023349),(1497,1603350194404737092),(1498,1603398575265251426),(1499,14295793685),(1500,4169459615445604016169),(1501,1720444884026400827),(1502,129758144053359),(1503,1657393389933281360),(1504,8892375602350102462600),(1505,38388006873149807222235158),(1506,13577312604387119996969),(1507,11363464597822077575204),(1508,14295736477),(1509,1139543212782231701),(1510,4058770141606411051078),(1511,128656686538949),(1512,32644797429120939409686569),(1513,15705358435),(1514,2089080),(1515,77380661380308926557708457),(1516,93694149362606511313272870),(1517,11437274092115052650534),(1518,11437274092114985426982),(1519,8633941019887496151101),(1520,7822248249101095469202),(1521,1121499673456353444),(1522,923343489412317364),(1523,544968543952085028),(1524,1607854893543809118),(1525,1153060607526346949),(1526,131957302050973),(1527,14094177263506634293307),(1528,14094177263506634424379),(1529,11585127268431583174682),(1530,107606351922296704683540516),(1531,4612194985665668710460),(1532,37783101322572607313584169),(1533,196819964190758),(1534,72846562326919315621159088),(1535,1116998264529788969),(1536,8301940162808614428822),(1537,557140121141952939102823506070),(1538,123156108107928),(1539,500955134281426225119985460445264598589538),(1540,7121271961105254744200),(1541,1008922874965074004),(1542,77378373754335464955224224),(1543,9445602264933327044669),(1544,210021687222382),(1545,1058450378654703779),(1546,129207516225741),(1547,1720444883825385566),(1548,210564866211900),(1549,1711436585126076507),(1550,7416419872882147139734),(1551,1044945623596015687),(1552,116560313409685),(1553,1049461872708362409),(1554,1153058407294894249),(1555,1117009268773757081),(1556,1153060608667033787),(1557,1058450378654703791),(1558,11437553318590417379366),(1559,140754468479163),(1560,77379480572492335677833375),(1561,9445818464106941358256),(1562,981901275388715101),(1563,1711436585461702716),(1564,11363613216609780801565),(1565,1720444883153936415),(1566,1720444883153903647),(1567,115463853326510728799469615),(1568,1067482319001313434),(1569,1711436584051974173),(1570,1711436584387518493),(1571,1067481766225600674),(1572,1058450378654703789),(1573,132507057873052),(1574,2367765),(1575,71938096872088344611627174),(1576,7416419872882147139732),(1577,8560226109437932544153),(1578,1062978720179642575),(1579,9445818463007429746864),(1580,9445818460807802511536),(1581,1071986469458632911),(1582,38387564223372722646269993),(1583,1153045213625196697),(1584,136905372475561),(1585,881484038617951225741583335492),(1586,129207516225743),(1587,9298082356639026282652),(1588,96717644530288698228908057),(1589,8633891473697612832933),(1590,1121502422638174372),(1591,9187383865151929393302),(1592,1153058407294771353),(1593,136354475868312),(1594,122605748281490),(1595,1144037465621381295),(1596,9372026984762097533151),(1597,1720444882952609847),(1598,131957099831405),(1599,195720318378052),(1600,14094177265709348806750),(1601,195721459228740),(1602,131405465313438),(1603,13135225823437870047300),(1604,1004404981955256466),(1605,109411956125732189210689610),(1606,115461271264294843655635003),(1607,1144042956669296749),(1608,864791192536604731),(1609,126458804101314),(1610,106389051217826614904102937),(1611,122607761555607),(1612,1085498367852232860),(1613,8892402629444485013660),(1614,1720444882952659003),(1615,131403384914083),(1616,1008928922883293336),(1617,810731503931367476),(1618,89464975092337560468619289),(1619,1053942376752324662),(1620,819747501359702073),(1621,959372835851509917),(1622,1071985916682657955),(1623,96718677547955176495046704),(1624,1044957722989633672),(1625,9150593986731625611357),(1626,9445746397715199697049),(1627,139653010899039),(1628,819754099503210553),(1629,1693453527530406009),(1630,5192913425520954092845508001808560),(1631,864790095776915513),(1632,11437553315291949621270),(1633,1884259),(1634,126458065084500),(1635,15385620501941931622450),(1636,179774580604946),(1637,38387010757986372278476850),(1638,228706942304350),(1639,51509836377268881955445993092006739986),(1640,1139541013624791229),(1641,140754468823233),(1642,1878054926186668085),(1643,104575551794423932041486355),(1644,25390246315180194898550802),(1645,120410080764061),(1646,27505866598602031528951835),(1647,9187343275024009568297),(1648,231454110531634),(1649,2039862),(1650,206716306628649),(1651,38386272807148185243189276),(1652,1603350193733214249),(1653,572019282264440900),(1654,1053947873505157184),(1655,1153058409375342745),(1656,1878059875398467634),(1657,3137857),(1658,181974275031068),(1659,13208440772759499759657),(1660,11363487112521276825641),(1661,130305349746844),(1662,65138175664023890492845746448629006360),(1663,1720444884228071486),(1664,31132717844412317951049746),(1665,1878054926790713394),(1666,1878059874593038386),(1667,126038375449184045097173033),(1668,1693459025088544889),(1669,1744917),(1670,1878060973500547109),(1671,213860716535842),(1672,881506398395621404264207106084),(1673,11363739317399145783337),(1674,14093884491596361588791),(1675,128657827389637),(1676,140754468511931),(1677,28685404098480700806685072708070102317776863928348),(1678,3121467),(1679,139101912670389),(1680,11364153649114821074994),(1681,1008905280698359860),(1682,9187564030580252770440),(1683,1603340845535633449),(1684,1603343596932210761),(1685,13355938164155175510058),(1686,1630363545428926506),(1687,1720444884227596335),(1688,13909417057456738754619),(1689,138554371817629),(1690,93090424349583742737989661),(1691,959370087072440473),(1692,5152356033651507408396470557851716),(1693,1071986469458256035),(1694,846777897163497635),(1695,11585253370320728318002),(1696,1917027),(1697,8855491103255029473344),(1698,8486367034861421453376),(1699,1121513417821560985),(1700,1008928924963709084),(1701,14698537114),(1702,4612172461069388365874),(1703,94908868180439524536967218),(1704,10920972421984172711972),(1705,544968544220520489),(1706,3136257265096450080786),(1707,9371810780636921716795),(1708,8855473082259450224692),(1709,67706930276891641863372936),(1710,26106159122),(1711,544994935116832809),(1712,1765480878152605755),(1713,8892375602350102446216),(1714,93696436785893249061896230),(1715,255041340459950029028301619241),(1716,9187487407804271468585),(1717,1071986469458370735),(1718,869295345141883030),(1719,139103321989308),(1720,90069069184355891866329122),(1721,1697926884815806519),(1722,869299194237984938),(1723,140202431037599),(1724,9445746397714193047737),(1725,12175256455500821782597),(1726,11364153649114619723812),(1727,1711436585125978189),(1728,93696436745360302324047897),(1729,7018411948854286449054533474811925),(1730,114859537981652103437107245),(1731,1711436585125912645),(1732,14021128846211247677481),(1733,115463853326510728799469599),(1734,104576178997238185388007450),(1735,130857723322411),(1736,933445176447453751115191377970),(1737,1121528811856863416),(1738,115457101678586854822494238),(1739,77682376290325531360313508),(1740,115759333264081156944863273),(1741,11363446580124026429460),(1742,1148547110146531482),(1743,623994323982931536294291259556),(1744,139103993036956),(1745,117110069223576),(1746,9372022455321329320094),(1747,98966449619093),(1748,13208364209366475989071),(1749,210564597424183),(1750,14698496159),(1751,1058450378587496602),(1752,14020088499304699224117),(1753,92367097372725),(1754,11806208975238511042597),(1755,1053954476615459010),(1756,792374714829109685930913316909),(1757,1148521271623278762),(1758,1711436583985127484),(1759,1139513522209980564),(1760,122060489056415),(1761,1878054926387961875),(1762,1878054926186618899),(1763,3121473),(1764,1062978719374237898),(1765,314460346836166942910618894364),(1766,77380144857966264442429647),(1767,1720444883825385534),(1768,42208100647479886865194521586801508512),(1769,1720444882751307807),(1770,3984960626420970070057),(1771,11363487114170745593876),(1772,208915598417965),(1773,1062978720179380399),(1774,1387139475112747028),(1775,2804202359321729925138),(1776,139103993340097),(1777,886454532439454422123831173156),(1778,140204713017569),(1779,9187325324954648723604),(1780,77378373754336014173970581),(1781,102266259726501),(1782,139104396083425),(1783,851282594758877330),(1784,981897982089142466),(1785,130305551278274),(1786,544997684500004920),(1787,11363685296194319745077),(1788,15386372533259505950771),(1789,1085491218744877216),(1790,1153054010859307209),(1791,15532464787827211018276),(1792,140754468823221),(1793,140754468872379),(1794,136901614280841),(1795,15704399981),(1796,1067465274222354596),(1797,112162871140533),(1798,918837140670292132),(1799,1062978718233223331),(1800,886441843551791801869598670889),(1801,1630365194897940554),(1802,1139515171880214698),(1803,72846562344937564031951017),(1804,6863008519275973943350),(1805,869298094457921684),(1806,8560325192478562525320),(1807,107605761446326966176481300),(1808,6789221562228831101064),(1809,120410080764051),(1810,14056711752231344865312),(1811,1607853794031837237),(1812,11364045560524539461652),(1813,1711436585126027349),(1814,4612194979067860787268),(1815,195721459228708),(1816,986391685037899923),(1817,138554573144173),(1818,140204712927420),(1819,11806407135271785529389),(1820,129207516225731),(1821,14093884491596361637947),(1822,1657386792527847503),(1823,64080005230588764028600466),(1824,1711436585125814331),(1825,1711436585461571669),(1826,1720444883556614191),(1827,1720444884227645487),(1828,1711436583582310429),(1829,131956831412335),(1830,29017651170518961221894165),(1831,11363464596172743024660),(1832,96717496956336108619628573),(1833,140754468872427),(1834,14093884482799194873911),(1835,4685968447310448222249),(1836,1747458785142210588),(1837,206716306726953),(1838,14021128878653820608619),(1839,842269348727128227),(1840,1720444882952658975),(1841,11216124833512066236456),(1842,116561924382917),(1843,69519950026403812748853411),(1844,207265190436932),(1845,1720571878760570927),(1846,11400367093168751435814),(1847,11437233557519181594646),(1848,14295834819),(1849,140204712665269),(1850,195727364816994),(1851,195727364816999),(1852,17114595480),(1853,7859218298442515480729),(1854,23958855736),(1855,959370086870974617),(1856,1071986469458370723),(1857,886427939687426135477235540066),(1858,139104060137653),(1859,1139513522411446309),(1860,94569476980901),(1861,37782916665954296918351913),(1862,1121528813937238169),(1863,10920747242002669969446),(1864,1711436585125765173),(1865,815244452293714068),(1866,959366237774971033),(1867,93090424327065194845323289),(1868,810737553594581141),(1869,11437553315291949621286),(1870,70125113957525223174881433),(1871,70125113957525223174865049),(1872,71333560148283137287602339),(1873,70126183994798782717378696),(1874,9298023808193998979221),(1875,122060489261253),(1876,131956429430987),(1877,1008926177526521949),(1878,195720318345284),(1879,102265051635863),(1880,1080966173539803194),(1881,1080969472074686528),(1882,837761893560393765),(1883,594280738954618916048625680437),(1884,837769598329061427),(1885,68623971425746554798507030023783464990),(1886,4685954936511566110761),(1887,1715941283325288507),(1888,4686036004055584088123),(1889,22971730602180279628218396),(1890,855786745148817573),(1891,1004412131129745566),(1892,1630414673927848043),(1893,38387453497865138430525490),(1894,70126220762172394527023240),(1895,4686036005156035239995),(1896,5192893617573520432040601749684385),(1897,864788446912536744),(1898,8855247873140889280564),(1899,38388006945223346661892151),(1900,1153045214564720799),(1901,873787398823288983),(1902,9187383865151929393300),(1903,101716705083529),(1904,810731503931269172),(1905,7674750867053080813721),(1906,77380144848943669944123561),(1907,96718677764131257546375213),(1908,4612231013360290193464),(1909,60755311657202292796670105),(1910,72845197051658138817970329),(1911,8633886944255435137076),(1912,8080592741425252483229),(1913,122060489089183),(1914,14698406047),(1915,999919527491109023),(1916,8670983144969795371167),(1917,139104932946113),(1918,860289794953273506),(1919,14093884489946221781047),(1920,76775423657635044569628708),(1921,1445724207110955067),(1922,1067454278904684692),(1923,8486511180289757937703),(1924,9372026958915654115383),(1925,140202699612334),(1926,103915929772194),(1927,4464553463685533098037),(1928,107605761603952953134563373),(1929,32946032777861764011687964),(1930,14295441555),(1931,1085498917608079518),(1932,132507192090782),(1933,6715371537737561612345),(1934,855787295844180131),(1935,105561236906025),(1936,105564391546937),(1937,139104395993275),(1938,614082641869839596455638401188),(1939,1139522868595875996),(1940,139101912670395),(1941,112163139592379),(1942,65893504672012992762839186),(1943,8892380105951139209376),(1944,8634112120936322236466),(1945,1058459173606678686),(1946,206720266608705),(1947,563016481123041336),(1948,7674750867053080805528),(1949,864791194214801465),(1950,1139539911093215405),(1951,107603032057855374236033092),(1952,1067457577909444781),(1953,72846562344937562890952873),(1954,72846488553457668425375913),(1955,1080961229026295973),(1956,14020660531781639405628),(1957,864795043109781656),(1958,9408924972110560370878),(1959,161083554103324),(1960,633898146676441610717519790248),(1961,77380144857966262831538351),(1962,9371783728248738258997),(1963,77380107905914827313840288),(1964,869298094726373530),(1965,7010591510957521100953),(1966,58337459986447837458366600),(1967,7010591510958125162646),(1968,517282373005819894938024164142446939537433),(1969,14056698240332883968026),(1970,6936804533563641110676),(1971,1860040527677186067),(1972,128657558904986),(1973,72846303896839356083912840),(1974,77378373727311667563667616),(1975,1153045213423902880),(1976,13208350698567593484329),(1977,8892344075503913148569),(1978,1135019818724311220),(1979,12215083159),(1980,9371810785588482990238),(1981,72846562340426815028764842),(1982,8892402629446632571036),(1983,29017651170518961557438492),(1984,1139522868595876012),(1985,14094456515277745954910),(1986,614090803668666511792611557428),(1987,107603696158683914885726276),(1988,139104060276923),(1989,10201342037),(1990,15034122392),(1991,195729177788484),(1992,1080987063992320085),(1993,76776087758510867172016166),(1994,76775645036643200524779588),(1995,76776087785534663959494724),(1996,64080005230591513344573586),(1997,1117015317832958159),(1998,1148550411231936720),(1999,76775645036653097337471014),(2000,76776124715054914449703099),(2001,210563725279300),(2002,4685959437364360675390),(2003,2776766765247323519053086416421121648311427228),(2004,959372836119945369),(2005,2832537683723829751287824320827511657772597306),(2006,1121499673456353443),(2007,4685954936513512267817),(2008,628949710917549911278720327748),(2009,628949711434247930611394707518),(2010,13135216823942444417092),(2011,120410080796831),(2012,115763945441082661814992964),(2013,815245002385178787),(2014,127248076626593098325008452),(2015,76775423657674078977294398),(2017,190088386359158544159234949503655705478225953676574778),(2018,869298094457921700),(2019,64382827035356422594650261),(2020,139104060276929),(2021,4464621031426389106729),(2022,1053968770869780564),(2023,1612349146919657510),(2024,77077507286426321207722147),(2025,7708197135239789042721828274470965),(2026,623994323982656773830765740094),(2027,126039150806978469150302276),(2028,71335220526398103067508899),(2029,41875550224955185101863878434893578276),(2030,16644833480),(2031,628949711139082007739427618984),(2032,837756402512601234),(2033,628946083992661239888824565885),(2034,13172119319279722545208),(2035,42208019483178244427259463279011414052),(2036,9371950382877642358846),(2037,72846562344933714600403120),(2038,76775423657705963069620260),(2039,74962256063980149385158697),(2040,129758144225455),(2041,1720507014486941758),(2042,931007685482745464820000522408),(2043,42208100627673148689394718033385652286),(2044,206721072300153),(2045,4868357730335843371835618782863444),(2046,5152356033651507408373378666446916),(2047,860290344910356643),(2048,14130777976444977340457),(2049,231463305691204),(2050,8855491067518686625854),(2051,628948502213280389916307472452),(2052,1693459025222631545),(2053,42208100627673148689579373319655292990),(2055,68009198625297740562899080),(2056,1144037460855996537),(2057,628946084140046008304842342453),(2058,628948501991428529084084764708),(2059,23204148724122090910075664330518050362470051594276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440891,get4 s2440891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280c4cd8e27190d 0x31f47d28e2792a6 0x1d743328fa29f4b 0x3e9450489fb1402) (w 0x3e9c5e98fab0c6a 0xec42258abd0e46 0xf4c12d825f04ce 0x16b4066834507c6)) (q (w 0xd4c3a88bcf0b0a 0x3bd401d83e91ed2 0x3fc47ec807b03b6 0x1ee03d8ef50076) (w 0x76e246844308c9 0x2af601380290755 0xb227d2c4db0e25 0x190424884111fd2))) (q (q (w 0x10465e983b10896 0x3e9e24884db08d1 0x1194234800b118d 0x26644408936918f) (w 0x2b8479f898312a2 0x32fc39888d115ba 0x321c5044fab9f66 0x269c2b189b89f83)) (q (w 0x26fc2af89e89fb3 0x403612989fe9fd3 0x27d46478b3113d5 0x323e4e089af1412) (w 0x1d0a80cc5611205 0x2d1c5004c7d98fa 0x3f546474b4793f6 0x104c2f54c8f97a6)))) (q (q (q (w 0x23c7f080ba8827 0x1445f0405380a6 0xbac02980b91112 0x59c47a8ad50e62) (w 0x1e6c7f3875d0bba 0x3ecc2d68fab1f62 0x24f2029c3b10ed6 0x10440d687d7000e)) (q (w 0x3ecc0298feb081e 0x18a431b863317a6 0xec422587130ed6 0x125412d82671f4e) (w 0x3902029c035118e 0x181444c897511d2 0x14416f80b6881f 0x3bc0a380d71d5e))) (q (q (w 0x3e9c3cc85cb0bd6 0x163446384950b0a 0xfca208c3f30752 0xd401c84110e4a) (w 0x10461d485850ee2 0x104a5f0c0511fc1 0x404c4a94413882a 0x3f4c4a74fab940e)) (q (w 0x225c56a8aab1976 0x3eac3ae88f511e6 0xf645f083b11112 0x231c318844b1f2e) (w 0x59c0f34fd3806a 0x104c7e9863d1fda 0x3e9c1d8844b0b96 0x16b412d82630072))))) (q (q (q (q (w 0x104e01a88c7092a 0x18b47e9c6391fed 0x1dc420883d90826 0x16b41d8844b00a6) (w 0x1ec2c688c70b0a 0x1d2a029c0350752 0x1e242e544118ed6 0x40144e844138e26)) (q (w 0xec422584130ed7 0x96c13380391f4e 0x14c2c284110b5a 0x1c4a029c0350752) (w 0x10342f544118f16 0x104e3eb8972881b 0x3f564b9855f12f1 0xea47f0ca370075))) (q (q (w 0x3fde1d4858c9fdb 0x18e44e788891fc5 0x3e6c19186330c5a 0x2f8401d85850b76) (w 0xfec1fb8ff7118e 0x3f8e1d48fb71fda 0x3f861d48fb71fc1 0x1e2c208840b0ea5)) (q (w 0x10461d8876a8817 0x10427f6c7870e95 0x16142d6850b0816 0x3f8c7f083f70076) (w 0x3e9c03d844b00a6 0x3ed2029c3a91f6e 0x1d7447a8ad50e62 0x265a1fbcfe51f82)))) (q (q (q (w 0x6c71088df1576 0x158c4cf440b85d6 0x262417c895a8823 0x102c3158fb30822) (w 0x1ccc3cd85dd07ee 0x1dac205c5ad0e26 0x18dc7f348df8b5a 0x1daa55dc6330c52)) (q (w 0x8fc0b38abb0b5a 0x112c46f845b0056 0x284c50d476b9f4e 0x25a4176899691bf) (w 0x1d443b548df91be 0x3541a980cd001e 0x96c1f1858d0b0a 0x99c1e983e904be))) (q (q (w 0xea47db807b0762 0x64c0b7476b80a6 0x2aee7cd803a9437 0x3ed61d48fb70b0a) (w 0x1ccc3898fc30529 0x161428581830b5a 0x189c234803b0052 0xec422586330c6a)) (q (w 0xd141d48fb71f4e 0x14c3b58fb51fc2 0x15744e24fc380f6 0x3f963928fb49fc7) (w 0x16ec3918fd3191d 0x3a9c2d68fe50076 0x112c7f08fb51f86 0x1dac1d48fb70762)))))) (q (q (q (q (q (w 0x1d441a9858c8ed7 0x14e1d480530ed6 0x4743b5cbe10aa9 0x14a2647c0531ed2) (w 0xb2a294c49109b6 0x1aac4f94fb5865a 0x3da27e9c9fb1f87 0x22ac2c24fe18ed6)) (q (w 0x25b417989529fcb 0x3bbe77789489fcf 0x281a75aceb51279 0x3fde4f589af0ad2) (w 0x22f650488bd1405 0x3f72802c445001d 0x406e007901388ba 0x16ec01d501d8e4a))) (q (q (w 0x40761f1901d203f 0x612810c7710b09 0x16b43158167202e 0x3e1446f83f6a02f) (w 0x3c0480b864302fe 0x3efa780c1670b5a 0xac11f8f010e46 0x96c007845d08be)) (q (w 0x112c80e902107f2 0x3341ab8ef50762 0x16142d683530ea2 0x1ec7b480d5200a) (w 0x406a780c053191e 0x7d469c4fbfa03e 0x117c01587230e66 0x3c28584fd08ba)))) (q (q (q (w 0x407c2d6844b0b96 0x3c041e983d71f7e 0x3343a890050b0a 0x323c7b480d506a6) (w 0x14e03d80531dea 0x323e4c98dcf1321 0x3c064fe86671405 0x251280bcb8716d5)) (q (w 0xd3280dc97501ba 0x40764c0894f0542 0x23ae4ae88eb1251 0x282449b805b12a1) (w 0x10546bc405b9306 0x281c7f789349af3 0x38444904fef9302 0x33dc49b4e1192f6))) (q (q (w 0x40864fd896b13e6 0x408e01d85031c45 0x401653090050b09 0x1612812c2670cb1) (w 0x3edc812803b10ea 0x40344f850258752 0x93a806ca07140a 0x26144a987310542)) (q (w 0xa8437488f4a04f 0x281c4cb894f193a 0x1e4c20650299302 0x40ae7f88052881b) (w 0x3a816c76b0b11 0x1dac6a5502f88ba 0x14c8128ef50076 0x3a812d02b00f6))))) (q (q (q (q (w 0xea510c2671442 0x161451086590a16 0x1ec1d48fb71c46 0x1cc2510d02500a6) (w 0x29840074fb785f2 0x14c03d8e392063 0xa6c5015033a04a 0x16341ab865e8537)) (q (w 0x14c03d902f1156 0x4094819902b2046 0x2cba029ca211dea 0x19a44e4407b9c66) (w 0x2cbe3938bd29443 0x7d21fdc03907f5 0x294c16550258f22 0x3d4e1338f52a057))) (q (q (w 0x27cc5028a41126d 0x24fa520c98312d6 0xb32817c36d06ce 0x1e0465a50338636) (w 0x40d62b3890a996b 0xfea81bc165001d 0xc6c03e43fb806e 0x14e281cc2cf0592)) (q (w 0x12ec36d453985fa 0x3fc4104865b0cbe 0x3f5e7eb88d0a077 0x1cc281ec7270c79) (w 0x230281fce3314ba 0x118a460c5c50da2 0x2ecc50450418c6e 0x2c3467b4bb39406)))) (q (q (q (w 0x41162af892ca087 0x411e12f825b047d 0x1432824c63308c5 0x1aac4fb504b8b76) (w 0x1a7c4f6504d93de 0x2f7a826d04d0d42 0x3f72827c745166e 0x22ac2c290518b7a)) (q (w 0x26e42af89e2a0a7 0x16f4508505593f2 0x41661d4858520af 0x16148168037179d) (w 0xbf41d98a40a0b7 0x281449b896b1332 0x416c7534a419306 0x171c7f08a10a0bb))) (q (q (w 0x16f47ce505fa0ba 0x418614587129f3b 0x414c2488f9d20bd 0x418e0b98950a0bf) (w 0x26044b483c31f65 0x25f41db8992a0cb 0x265c1db8fb2a0cf 0x2c3c4784fb39302)) (q (w 0x260c1db8998a0d3 0x1f5c0038980a0d7 0x329c63f506d928a 0x320c4be4ca792ca) (w 0x25ac3558a329907 0x41be4c189f313f6 0x6b2838c4910bc1 0x45405b5073a0da))))))) (q (q (q (q (q (q (w 0x320a08ac0bb115e 0x25aa641cca70786 0x25e283ac9830786 0x1f5c4c089710ad2) (w 0x41bc641875c92e3 0x23444678add1532 0x284c46f893aa0ef 0x1aac5b989f29427)) (q (w 0x32a43985079a0ce 0x41f6832907720f7 0x404683e9011140d 0x329c5b982fd1261) (w 0xba418b9072a0ff 0xe428581b105c6 0x3abc08f80090b96 0x163401380291912))) (q (q (w 0x6c65e984670752 0x1d64777831720f1 0x23444678add1532 0xb8e17583f70e62) (w 0xb3403c8c891ed1 0x3c63a82e902be 0x22be4e8906d115e 0x1e5e9800705c5)) (q (w 0x26047d983170fad 0x2c3c8364007800e 0x6c44e88007115e 0x1e5e985ad0896) (w 0x1cc402882eb016d 0x419483b8c891d5e 0xea44e880270b1a 0x112c2d6901108ce)))) (q (q (q (w 0x41dc5878ff48363 0x1c80881b113a2 0x125424886290c6e 0x417c029844b1fba) (w 0x1632003d05d0b5a 0x16ec5e785bf0ed6 0x234456e8c828363 0xb8e1fb873120ea)) (q (w 0x19a463d8af918fd 0x26044fc8a0512d2 0x1c0d88464915f 0xa2c60741b1a0ba) (w 0x3ec45a783170f2a 0x28244fe8a07035a 0xec7e0889911d2 0x3f0c3ac4c7597a6))) (q (q (w 0x233c56e8a9916e6 0xfdc398906711a2 0x23d41758ac89907 0xbac1688cbe9593) (w 0x3f0655e8c839906 0x32143ac8ac905d1 0x1e5414587130d36 0xec00481831f82)) (q (w 0x16b46448eaf17c2 0x37ea564c029004e 0x2b242c64fc1828a 0x16ec63a8bcf08ce) (w 0x16fc7f0844b0b7e 0x2dcc3558b009593 0x2b244fc8a0513e2 0x16fc2dd8c750b5a))))) (q (q (q (q (w 0x225c83f4ac98896 0x5146408a4111ea 0xb8c83e82eb1c42 0x410c5b94b0193a2) (w 0x24d4502896913e2 0x2b244e88b0113f2 0x125424886290c6e 0x16b400385bf0362)) (q (w 0x417c029844b20ba 0x6c60288554800f 0x1554564c11f17c1 0x41745088b019ed2) (w 0x3f861e1895a98eb 0x1e0038ded18e9 0xb3a75cca7d1d71 0x34ec0074ff597c2))) (q (q (w 0x162450580512087 0x1c4c12b8ed2a0bf 0xea42aa905f0ece 0x1af432c865b096e) (w 0x414c31b8491000e 0x419e145803aa0cb 0x1dfc3b987130b8e 0x28e4829849120ca)) (q (w 0x414e00386bd00a6 0x3224832c0090425 0xa42c2906d8b1a 0x41ce23383a9004e) (w 0x22ac32086bb0cb1 0x1614564858ca0ef 0x410e821802aa0f3 0x3a83ec07900e2)))) (q (q (q (w 0x4206015907f80de 0x3ccc84082030075 0x12ec2308f170cb6 0x41dc839855520f2) (w 0x2a443984f17800e 0x3ad44bd8cbf1523 0x16fc83e87d71302 0x25d2841c44b20be)) (q (w 0x41c483490858fae 0x422665f8adea10f 0x41a43eb8981130a 0x1bd484385ad0b7e) (w 0x155478b90830d36 0x41dc314907308c2 0x410a83bd053000e 0x3f92841c0c901a2))) (q (q (w 0x9c01484d720da 0x1c83b90410c6e 0x421e0918054a0ef 0xd3a845cf330cb5) (w 0x41e42aa508d86da 0x18dc26b8465211f 0x2a4278bcf172082 0x3ad449e897b0612)) (q (w 0x2a463eb89811242 0x16242aa85bf20fa 0xea4829844b2106 0x22ac31484b72082) (w 0x41f60038f171b5a 0x294c0158ea1001d 0x37ea750c07900e2 0x3a842aa5091827a)))))) (q (q (q (q (q (w 0x1be432b90911522 0x22ac820862920fa 0x3c5c6d684b70752 0x41dc82980070896) (w 0x25bc1de8954800f 0x3a8603588f08df3 0x3da42aa85c717c1 0x1c81e4f17a0b6)) (q (w 0x414e2df901ea07b 0xb8a83bd01b13a1 0x60c4e888af1e36 0x16b464480090e56) (w 0xa42c2858d20f2 0x112c23383a9004e 0x14145e74f1b8c7a 0x416e580905aa0fb))) (q (q (w 0x3c6e003903d1e36 0x1d6278bcf1720b1 0xba27d1d04d1f46 0x6943cc8809064a) (w 0x16ec01d872d1ada 0x16346d68eaf1422 0xea401386310b0a 0x3c5c23384651f4e)) (q (w 0x3e1646f8f849e2f 0x259a81ec2531329 0x5fc164509384a6 0x3c6c82d8f16a12b) (w 0x3a4278bc00700a6 0x44c06b4f1b944a 0x84a2c5c58b0bc6 0xa432f8dad1e66)))) (q (q (q (w 0x425e62a84670752 0x3ac430683091cf9 0x3fbc4908eb5127a 0x410a02dc05b0fae) (w 0x155403880790c36 0x1184225872700b6 0x1c321863d212e 0x47c01d405b9e2e)) (q (w 0x3f9432c858d0d9e 0x39f63188c551156 0x5940ea80b911e1 0x46c32b800f02f2) (w 0x417c50580510226 0x118424a8555205a 0x39f4003863b1d4e 0x3c5c2c4858500b6))) (q (q (w 0x27bc58389489d4f 0x3440074fef92f6 0x1b4c101865aa087 0x426e01a86daa133) (w 0x12ec2aa902d20be 0xccc0a5509d8b0a 0x59284fc0b3016e 0x422c00750a182f2)) (q (w 0x429603a88f0a147 0x259c4a682f30579 0xec0cf8164a14f 0x3c540078f3302f2) (w 0x1554852802b11e2 0x3a9c2e38a1108c2 0x18ec24684911182 0x1c78b805b1cfa))))) (q (q (q (q (w 0x9c014906c891b 0x2eca460c4670752 0x5e40f3409d813a 0x2a643ac809c9767) (w 0x27646888cf15ba 0x41b64bd8c7b12c5 0x1a844b38c7b12fd 0x316c2e5506da0da)) (q (w 0x39f4753848d18f2 0x42a60038f1700b6 0x34ec01590a50aa9 0x3a842aa50a588c2) (w 0xd436d90a5001e 0x123446090a9006e 0x16c73e863b1d4e 0x40b202dcf17000e))) (q (q (w 0x12441d485e30226 0x16f47f285850b12 0xbcc1858900891b 0x161481683a89183) (w 0x80c84085549d43 0xec367908b0cb6 0x39f432184611d4f 0x3a842dd8007212e)) (q (w 0x197a73ecf1700b6 0x4202852c65904c2 0x12dc845865b0406 0x10a43cc50a9a14a) (w 0x42ae07a80f90bd6 0x3c02782e90e59 0x79c855802b02f2 0x97404e873105d6)))) (q (q (q (w 0x1554854869b04ca 0xec85284b7201a 0xec22590a50752 0x18ec31e84950922) (w 0x3a842d685bb1cfa 0x3c5c02d848d00a6 0x1244525409d800e 0x2742df8fe50b12)) (q (w 0x16fc2c5405b80b6 0x25946758966813b 0x3a861a188889cfb 0x1e342ee83a50166) (w 0x243a587510e56 0x125431880d71d5e 0x119c23280270052 0xe9418c8f5e9e2f))) (q (q (w 0x1d2c3a8878d0e5a 0x9c014863d1d5e 0x2c04233803b1e2e 0x16ec5e7858d20f2) (w 0x14c82e8c750b7a 0x172a63ac05b000e 0x315484b902d0e4e 0x13c0074eaf98ea)) (q (w 0x3f243b3879e809f 0x41cc230874b205a 0x16c0038eaf0c76 0x2fbc4e84eaf98ea) (w 0x402278bca9912ea 0x3c5e4e68f17119e 0xa42c6906501ad 0x31d423383a9004e)))))))) (q (q (q (q (q (q (q (w 0x12dc2dd8ea69ebf 0x3abc816855520f2 0x409a753cf5f18ea 0x79c175902915be) (w 0x18f4379869b190a 0x8d411c822f1d4e 0x22ac0158d1f092a 0x15c83c80f9096e)) (q (w 0xd8c2d685bb0aaa 0x3d7c3a8902d1bc2 0x1c63a8eaf091a 0x93c398448d80b6) (w 0x171c3b2905e849f 0x1d2c01b8bcf096e 0x12346d683a90aaa 0x292c2c44c7580b6))) (q (q (w 0x1d2c63a879f0b7e 0x22ac3a8839d0922 0xdc6d68bcf096e 0x1e02d8007091a) (w 0x1dca02dcf4f02ed 0x12365e7907d0b8a 0x26c23b6c76d0b09 0x2ca63ac9c50b3e)) (q (w 0x3e46f44ea7827e 0x262c1d988ea9bd3 0x1f42475c97512ba 0x1af43b947d181e6) (w 0x3d3e1bb896e9d5f 0xec06590990055 0x2f3c35e90829ebf 0xdc6bb858909ae)))) (q (q (q (w 0x31d45d850278b8e 0x9340fe502992ea 0x26c20fec34f069a 0x417e4e69035a06a) (w 0x2f3a832c109018d 0x41ce2c4858d0b8a 0x40de32d8c85206d 0x425e25d85bb0b09)) (q (w 0xeb2854cc790b09 0xc6416450ab846a 0x35166a28994a15b 0x42be4a983051335) (w 0x8fa81bcf33206d 0x12ec6e450b18506 0x42ce03a85549b93 0x42d66e881e1085d))) (q (q (w 0x25fa85bcbbb12e9 0x46c2c350b996ea 0xedc4c850bb8246 0x167c4b950bd92f6) (w 0x261285fc98312f2 0x3744a64d579aae 0xc144c550c192fe 0x25f2862cadf2187)) (q (w 0xb22646cc8d2172 0x267a85cca53064e 0x17922bbc90b0aee 0x1c2421850c78b5a) (w 0x40845c3906ea193 0x32746a28758a043 0x40bc7a7893c9a8b 0x2f760c98bdc9e9f))))) (q (q (q (q (w 0x1f275fcebf1015 0x41be16782c90662 0x432e500859f13c9 0x26c263acc75139d) (w 0x37527f1c99f1fc6 0x22044a44dd58ce6 0x3a2a866c92f1322 0x3adc49e4e8b8ce6)) (q (w 0x433e39080069d6f 0x25b2868d079059d 0x280c49c899b14d2 0x2eaa534c98513ea) (w 0x24ea5d5d0a51b92 0x252448e893f17ba 0x1a845fc50d381ba 0x25fc49e896f12fa))) (q (q (w 0x2fe6490897b130a 0x3da45e7803717c1 0x20bc49d50d5a0f2 0x25344a4891d127e) (w 0x29a45fc80dd205e 0x24745c6893a905f 0xf0c5c58a3294d3 0x24ec0c986a105f6)) (q (w 0x25344a4891d11fe 0xbbc5c54bf981ba 0x41d40c986a11466 0x280449b895112d6) (w 0x2e2e75c898313e6 0x1b542dd82690075 0x2432f809d0b16 0x43440c1816102be)))) (q (q (q (w 0xa40138abd053a 0x322204ec3a908ce 0x41e42c688890012 0x18e4195879320e2) (w 0x3e9c8678053013a 0x18cc23380270752 0x1c232862d0c72 0x1ec64890be813b)) (q (w 0x2f4c5d690211fb6 0x59c0c181610cbe 0xa455e872521a2 0x27ac2f68e2c80f7) (w 0x28244fa8a031382 0x329c5198e108b17 0x238444b8b851532 0x4084826874311ce))) (q (q (w 0x22261b18bab1c66 0x162c44490790595 0xea403d87250656 0x119c867809d0896) (w 0x119431686390c66 0x20bc810407b800e 0x320204ec725175a 0x2722c5c7f711ea)) (q (w 0x18cc1d490cf1756 0x1c232862d0c72 0x2fe475b409d80f6 0x2744417ceb91716) (w 0x1e4c2f581450e4a 0x18cc7d390cf013a 0x1c232862d0c72 0x18b403d8fdf00f6)))))) (q (q (q (q (q (w 0x1c23286330c72 0x1ccc404407ba19e 0x1e45878491013b 0x2226003807b0aaa) (w 0x1e4c21582330591 0xac444832b14a6 0x1c2aa805300f2 0x266a444c07b08c2)) (q (w 0x280c49c89531baa 0x2af64c28a0913ea 0x23d441990d31d6d 0x16b43928c811716) (w 0x2af403d8461213a 0x433c00386391112 0x2af603d855521aa 0x24e44a98e8b12d9))) (q (q (w 0x20bc4c28a091406 0x1e4c39285eb028a 0x124431c8889157a 0x20be00390cf0896) (w 0x20bc444c8ab20f1 0x2222417c07b0aaa 0x1ec2aa882f0c66 0x20be0038723000e)) (q (w 0x42740078c791a75 0xac038882f219e 0x1ec230855500f2 0x222603d855521aa) (w 0x25ac55ec6a11cad 0x27cc50089371332 0x20bc4448fde9717 0x20be0038639219e)))) (q (q (q (w 0x272a444c8ab211d 0x22f41e7c9cf079e 0x1ec4178888917b 0x22263198888905f) (w 0x20ba5d6c03918ed 0x1ee003807b1112 0x1ea047d0bb011d 0x1d2a03dc0070e46)) (q (w 0x1c03d882f8e66 0x27c47db8990800f 0x239c5c28ad502de 0x429436d407b986e) (w 0x383c007416f8cb2 0x2fe635e8f7c9113 0x1f261c287c91c7d 0xea63bc30f15bd))) (q (q (w 0x1a7c4b34dd59cbe 0x38b62de85849c23 0x38fe6ea819f0075 0x397e06985bf0b0d) (w 0x5ec36a904b1c7d 0x18f4716800f1c1e 0x397c0ed8fa71c46 0x281a0edc0070752)) (q (w 0x3af44ad4e2d9f62 0x26dc49389891372 0x272475e895c9c7f 0x3a2e4e389291316) (w 0x3a2a75bce6b14a1 0x3c01d8dd50352 0x388c71685850b76 0x1b7275ecf9d1cbe))))) (q (q (q (q (w 0xb442128feb04c2 0x41c41ac807d0b76 0x37ec3ca8385028a 0x3e7444480271d7a) (w 0x76c23286371f4e 0xea47428e2308ce 0x3af6225800700a6 0x27e44c98e5b1261)) (q (w 0x1aac5a789f29f63 0x16142d687591f62 0x226454c88d711d2 0xe1471686091126) (w 0x60c0b0835906c6 0x222475e8bd302ce 0x112c0ed86371f3a 0x119402983a91c46))) (q (q (w 0xa40038e851f4e 0x37520edca1108ce 0x1c4a444c03b0352 0xec6ea8c9f04b2) (w 0x26643558c769d7b 0x31de502893713e6 0x9a25b4cb6916e5 0x6ac1058fb18c36)) (q (w 0x16ec0078fdb8076 0x18a414e879920e2 0x5843e4429d8c62 0x3c1c283591c46) (w 0x388c72f9059053a 0x1c74280530752 0x76c2338029004e 0x59c30641db88ca)))) (q (q (q (w 0x76e0ed8a10853b 0x41ba7efcaab18f9 0x2dda810c35902c2 0x28044fd89990d3a) (w 0x22ec63e893713e6 0x181444c8add11d2 0xd8c1c28bd31c66 0x18b40078e0f2042)) (q (w 0x9c0ed86330c72 0x3a14225846708ca 0x1c02983a91c46 0xd64102800e83b7) (w 0x118445dce0b0056 0x1c403c863b11d3 0x1c403c88e8a043 0x79a84ec55520eb))) (q (q (w 0x67c1448359058a 0x3c0bd803b0416 0x647f28dad0b76 0x408484e88ab0c82) (w 0xb162aa8071161e 0x3c0bd81a31ba9 0x190c7f28dad0b76 0x1554038909d1156)) (q (w 0x14c00381db058a 0x1c1c1458808a043 0x3c2dd8fdb0076 0x118c7f28dad09b6) (w 0xb1481086291156 0x1e4587800700a6 0xb160ed855500e2 0xb1445d846118e5))))))) (q (q (q (q (q (q (w 0x2c3c2aa807900e2 0xb1600381db00a6 0x27245dc3851f51 0xec1058359070a) (w 0x36b426d85bb001e 0x23a445584631fca 0x1e40298b0f000e 0x76c162855500e2)) (q (w 0x32f46068294813b 0x142c31a87330e6e 0xa46d685cb0072 0x34e403c8ca108c6) (w 0x16b445587211c1e 0x14c2aa90751fca 0x76c742809d161e 0x3c162844b000e))) (q (q (w 0x1c8c0ed855500e2 0x8441b0409d858a 0xb161bb8c3683b7 0x258a474d0cb1375) (w 0x1782606c991077a 0x3c244b34c738f2a 0x34e60ec8268997b 0x9a2784d063126d)) (q (w 0x37fc5c841d183a2 0x2ffe0b98bff0d56 0xea6ffc20502c9 0x3e6c7edcdd50356) (w 0x36b42c28189001e 0xea401486311c46 0x1c04e846708ca 0x8e430e8dfe88cf)))) (q (q (q (w 0x1184015820506b2 0x40867b480cd0c86 0x3f6c10581d91f61 0x418e0d185bb0076) (w 0x2ad65ba869f1569 0x18c47f290631fb9 0x34c06a800f2042 0x1c02984671ed2)) (q (w 0x25940b98be688cf 0x40864fc894b1262 0x3f72831c6691e11 0x6247ed90758b76) (w 0x388c00784630052 0x22ac6d6809d0c56 0x1c23386291fca 0x4276711800e88cf))) (q (q (w 0xac2aa80f906b5 0x135c1d485830412 0x40c430d909d0cb6 0x42ee233800700a6) (w 0xd82865c3930ea1 0x42ec108803b01a6 0x14c2338c551bb6 0x1ec5024467800e)) (q (w 0x264a03dc9f913fe 0x25a285dc965077a 0x334015407b80f6 0x433e2c2858909ae) (w 0x2f3c10280391fa1 0x3af2868c585219e 0x17142de87670a52 0x14a6003902721a2))))) (q (q (q (q (w 0x4014813cd172139 0x40fc03d50d1800e 0xd8c1c983871f0a 0x5e46ff83590316) (w 0x112c8678729040a 0x2da4502407b97a6 0xbac81f90d393f2 0xac0bc828103ce)) (q (w 0x2f4c225905908c2 0xd641b1819f019a 0x1ec2e2803b0416 0x284282cd07301a6) (w 0x41641c9802b08c2 0x16f401d820b06b2 0x18ec24a807b0b8a 0x119c04e80530c7a))) (q (q (w 0x41cc06680d321a2 0x3b14294407b800e 0x1c02990cf040a 0x1b2c3bf90608a53) (w 0xffc5b49020a0b3 0xebc14282690352 0x82c1ac836320b2 0xd142258f0b0d96)) (q (w 0x14a45b79073019a 0x27402986410922 0x1ec00390d108ce 0x67c14482688a53) (w 0x28dc01d86cb0416 0x1ec29486371156 0x1c029907301a6 0x3e1481f407ba1a2)))) (q (q (q (w 0xe1c80690a10342 0x433c10283590726 0x14a631e8bd30896 0x321c51bd04d0eb1) (w 0x239c47088971532 0x321e2308f9a96df 0x814105802b0076 0x2dbc63e836306b2)) (q (w 0x3e162d6844b1f2e 0x1cb40cf8d391111 0xd547d085bb0076 0x3347c286d50c7a) (w 0x14a468b8dad0b1a 0x119c868807b0c76 0x1d440298007013a 0x16346d680cd1f0a))) (q (q (w 0x27402985291a2e 0x18ec03d800721a2 0x3cfc4f9452988ce 0x27c43558a748dab) (w 0x253c4fc8a05132e 0x234456e8f8694eb 0x6b453a8d399a12 0x8141ac8393070e)) (q (w 0x16148678637094a 0x274029844b1fca 0x1ec00390d117a6 0x22220d6c52908ce) (w 0x11843968a110b76 0x36b41c381890056 0x222668b858d019a 0x222453acd3921a5)))))) (q (q (q (q (q (w 0xaa444c44b06c6 0x6041028dd5190e 0x1904444835902c6 0x36b423390d100a6) (w 0x6b468b858d019a 0x60603d809d000e 0x22264fe8b691411 0xbac21881450aed)) (q (w 0x1e547f5869b15be 0x434c4448fdd190f 0x112c1b183af0526 0x3342d6846700a6) (w 0x1c0d68d170b1a 0xa431b807b013a 0x14a40c0904109b6 0x3e1e83a803a9f0b))) (q (q (w 0x18dc7c283590416 0x14a486880530302 0x1c0d68d171b5a 0x24bc35589308303) (w 0x4224777860902e6 0x34244688add17a6 0x24d45ff89f09f0b 0x27447c2894f13f2)) (q (w 0x16b422583630716 0x119c03d809d0ea2 0x1ee0c08007035a 0x1ec31b8f231fb9) (w 0x1ee29480070302 0x3c6568c9f0075 0x14c1ac8a610472 0x162406985850976)))) (q (q (q (w 0x1ec00382490412 0x3546ce90228303 0xd5432f41ad8b8e 0x421c81144678b1a) (w 0x83c01580f9001e 0x160c0ed83610412 0x160c1ad452988ce 0x383c2c181da97ff)) (q (w 0x1c5ff8180993f 0x60464f909d00a6 0x327e029800700f6 0x327c23384d70a51) (w 0x1ec00380530302 0x304c5ff909c80f7 0x9220c0c053000e 0x1c02981811892))) (q (q (w 0x155407c8ab08303 0x135c2c183a91e56 0x119c0298007013a 0x1ec4178181000e) (w 0x12ec81b800e88cf 0x162412480d30472 0x6042338a610b0a 0x1aac4e44181800e)) (q (w 0x3ef447a875908cf 0xbbc551452993a2 0x258c0b9889b053e 0x14a449789490daa) (w 0x1c941ff855500ae 0x18cc31a862708ca 0x11962d683450896 0x318c4498a991f05))))) (q (q (q (q (w 0x273c5b7874111d2 0x22f45e9863908c2 0xec2dd87231c66 0xd64102820b0056) (w 0x16b42258465204e 0x345c2c680cd1b5a 0x3c7486744658e42 0x14c3a88465200a)) (q (w 0x60403d8007013a 0x14a63c88ebc88cb 0xe436ac7251ccd 0x136c1d781890a52) (w 0x18d431390490052 0x16341aa80cd1b5a 0x1ec23290271a2e 0x2760c08007013a))) (q (q (w 0x225c5558c7d168d 0x41343ac88f511e6 0x274294cbd31112 0xd8c39185ad0896) (w 0x1c8403d84650302 0x27603d882f00f6 0xe47f286390da9 0x2f3c1aa87230472)) (q (w 0x16142c49005219e 0x1c0c08465013a 0x429401d400780f6 0xaa03dcdad1b92) (w 0x27610082611f4a 0x6064c98b1112c9 0x233c60686ab1532 0x284c39883f715be)))) (q (q (q (w 0x17aa232c88921a6 0xba40f3808f0152 0x1a6c37b8adf05d6 0x23e14481a504d2) (w 0x119464384db1e55 0x3c348698889011e 0xa2404e835906c6 0x2c029844b0c82)) (q (w 0x1ec2c680cd001a 0x29d2047c007088a 0x8fc054c3631e56 0xac0c28201050a) (w 0xec047845b0c6e 0x16b4006844b0b76 0x16346d6807b019a 0x1c4a047c007088a))) (q (q (w 0xd62174c4fd0a16 0x23a601d86d58402 0xd62047c08f1fb9 0x2a8e1748a758456) (w 0xec1008285047d 0x2a400681851546 0x23c22d86370056 0x1ec06680530896)) (q (w 0x1c222858d1b5a 0x158c5b489be811f 0x23cc5558f491fb2 0x117c389869b0eb2) (w 0x382c869888909b6 0xa2404e835906c6 0x112c32090750076 0xea054c5ad00a6))))))))) (q (q (q (q (q (q (q (q (w 0xd64100822b05d2 0x2a422d802b1c16 0x1ec0668053011e 0x1c222858d1b5a) (w 0x2a6551803a811f 0x2a4142809d047d 0x3410a8358968f 0x2ffe12b835896df)) (q (w 0x136c5b786c70e26 0x340c28b470056 0x187630e8268968f 0x1b1c1aa802b046a) (w 0x14c5a390750076 0x33403d86290c56 0x1c2228dad0b1a 0x41841d74b6f811e))) (q (q (w 0x1b1c5b7802909b6 0x14c5a390750076 0x16346d6807b019a 0x18ac3148007088a) (w 0x2a410a4b47811e 0x95c04e40a9801a 0x2a61ac80a9013b 0x329c5b7c3bd1315)) (q (w 0x321e39888d115ba 0x321c4cc8b1112d5 0xfdc39888cf1532 0xbe417e8922990f) (w 0x38b46438a199432 0xef417a83f6990f 0x321c49a899712d2 0x2a41c28e2d0e56)))) (q (q (q (w 0x112c047862b168e 0x3346d685ad00a6 0x1c222807b0b1a 0x2a60b98934811f) (w 0x365c1fbc2011575 0x61422d845d0056 0x8fa5a3c00d0c82 0x252a0e8c20103a2)) (q (w 0x172a64fc95116d2 0x2da47e14ca78f2a 0x327e64f90c51b93 0x1aac4f983771321) (w 0x225c5b94ebd9dde 0x1d6486288f512a2 0x27347ec8c9f1d7a 0x274464fc5ad194e))) (q (q (w 0xec0e8802b08be 0x112c5a3863720ea 0x74638386f500a6 0x2aea5a3d0b90c81) (w 0x16ec3cd8b4708ba 0xac100822d0076 0x157c2b189a2968f 0x329e20889b09347)) (q (w 0xd645a3845b08be 0x224c452864c968f 0x27c45b986690d56 0x112c5a38a0513f2) (w 0x27441ac81f317a6 0x9a20e8c05303a2 0x16ec01d8b47834a 0x16b43cd8d3908ca))))) (q (q (q (q (w 0x41d464f4465a1a6 0x1194795845b08be 0x222438386f500a6 0x3e4a232c44b06c6) (w 0x3f64134818b16d2 0x116c22f90750076 0xd5486984651c16 0x14c22581d106c6)) (q (w 0x1c1c37a80cd0b5a 0x8fc1008fbe83a3 0x614005802b08d2 0x418c3044465801a) (w 0x2b747ec85ef18fe 0x1d625b4ccbb11a2 0xdfc54c87c30d62 0x2e0c44983cb06fa))) (q (q (w 0x17bc1778e2f202a 0x24d44b48173053e 0x28144fc89ab137a 0x27443958b69129e) (w 0x112c23284c308be 0x8047c344658b5a 0x19a44e74b698056 0x2b7454c818118fe)) (q (w 0x274439888d1119e 0x25a41de8996993f 0xbac2058c9f1a73 0x1cac16487c913a2) (w 0x2da4014845f0306 0x14c225846506b2 0x3342d6800d0016 0x18a438386f50e0a)))) (q (q (q (w 0xea232c1d10c56 0x3cac3cd85bb0c3a 0x11142c683551b5a 0xebc3ca8fdc8c3b) (w 0x1bd4066861d0052 0x11142c686290e0e 0x102c6438d388c3b 0x16ec01d8269035e)) (q (w 0xe1422f879b1c5a 0x11941aa861d1c16 0x1c1c0e886290c56 0x112c04787050dea) (w 0x36b42c685ad00a6 0x23e003844500f6 0xac1b183f706b1 0x18ec22d845d0a52))) (q (q (w 0x36b42d680530896 0x111403d858d019a 0x42c20d7c08f000e 0x2dd465e41d18402) (w 0x7421fbc75d0302 0xfdc55d840b870e 0x16b465d88cf1532 0x74480f89e688cb)) (q (w 0x2e9c4cb859f070e 0x199c5ba869f1b32 0x26f449a896913fe 0x11944a78a0513f2) (w 0x41d447444658b5a 0x27fc5f48c7e8c3b 0x14c30e470593f2 0x33422f802b08ba)))))) (q (q (q (q (q (w 0x2a6439583f68c3b 0x3cac3a18e2711c2 0x38cc30e83631c16 0x117c22585ad1f2e) (w 0x614395846487ef 0x10443824465801a 0xac22d89d10c3b 0x3e5471980530daa)) (q (w 0xfdc7cd803b0b5a 0x3ec23cdc44b019a 0x116c32181a7050e 0x14c3cd83551e56) (w 0x1e6e1fb8f9b0076 0x38b42328e0b06b1 0xac23482010c62 0x112c7cd803b00a6))) (q (q (w 0x1cac30e900688cb 0x3e543cd846508b6 0x23c0d78e3307ee 0x3346d685ad0896) (w 0x1c222807b0b1a 0x6be8098a10811f 0x23e003808f0b7a 0x33404790cb0055)) (q (w 0xfde00384450b1a 0x117c7cd8f230b95 0x11140478dad07ee 0x117c7934465800e) (w 0x1994382461d8ea2 0x249a382c9f913fe 0x242a3cdc94302e6 0x7840f185670176)))) (q (q (q (w 0x1d2c2ee861b04d2 0x1c1431d8643034e 0x16ec01d89d10b5a 0x3a14005807f1b5a) (w 0x112c2d6861d1f2a 0x116c232875106aa 0x1ec1fb858d019a 0x23c0298007088a)) (q (w 0x334047861d1422 0x415c00384450b1a 0x1634066808f0c3a 0x41ea047c007088a) (w 0x3ddc47a8ea715aa 0xb8c45741e1991a 0xbac18f8ff703c7 0xa4c21784290f2a))) (q (q (w 0x419c21743558c82 0x25c21fbc7950b76 0x3fdc17582e3062e 0x31fc54f894e85c7) (w 0x24d44578669062e 0xb8c4c08a0513f2 0xbac1aa862b1fee 0xca480842e39ba2)) (q (w 0x18a431b8a91062e 0x16b41fb8dd105c6 0x22241b3899a85c7 0x11a21aac9851412) (w 0x2c644802720b6 0x23c222807b0b1a 0x320c7d943f7800e 0x18a431b83550306))))) (q (q (q (q (w 0x3422582e307ee 0x36b46f790790b5a 0x2c64480ef004a 0x23c222807b0b1a) (w 0x3eaa171c053000e 0xbac193831f03c6 0x16ec01d82870852 0x1e5c85a41e38b5a)) (q (w 0xc5c16841e383c6 0x2744382907703c2 0x78c3218183092a 0x37bc2d6800d0896) (w 0x2c64480ef004a 0x3f742dd8f5683c3 0x17ac50841e38f32 0x1e640f1849108ba))) (q (q (w 0x36b402982e303c2 0x3bc013807b20f2 0x1634047800b1912 0x1a0f0c007088a) (w 0x6be0f085bd035e 0x256a0f0c9a31339 0x37bc3a841e385fa 0x23c0d7858d1b5a)) (q (w 0x23e00384450016 0x8fc6cb87090bcd 0xb8e79785e2835f 0x16121aacdef1fe9) (w 0x23e0038445011e 0x6cc38486f7189d 0x117c39285eb0056 0x1e3c3138635001a)))) (q (q (q (w 0x1d64355818087ef 0xfdc7d385ea88cb 0x16fc2dd803b0f1e 0xfde222858d019a) (w 0x2e4230dcf2b06b1 0x2c3c1ff89d11f7a 0x1c4c34d861b028e 0x1c9401582850402)) (q (w 0xd143c7844b08be 0x1a6c7dc87588c87 0xa2c636871313a2 0x3a2c44447058f1e) (w 0x1c14392835906c6 0x190c23480290306 0x3422583f70bb6 0x189c31a86330b5a))) (q (q (w 0x2740298721214a 0x1e3c222858d019a 0x16fc2dd803b011e 0xa7c5e8409d800e) (w 0x190e2b2890a87ef 0x1632382c445211d 0x11143828799918e 0x23c04e85bf0c66)) (q (w 0x23c3c7874b000e 0xa4439b842a813b 0x1c1601587911e56 0x1d640c08ebd1b91) (w 0x6061ff8fbd11ea 0x60470587331545 0x189c31a85ad0b96 0x1c144e88755068a))))))) (q (q (q (q (q (q (w 0x1ec04e80530896 0x23c3928dad0e42 0x1634066845f0056 0x18cc7f18007088a) (w 0x10b204ec09d011e 0x1e0c3a54181980a 0x276047809d0c4f 0x1632382c7d11911)) (q (w 0x222623480271912 0x111403d809d20b5 0x18cc0058889000e 0x1c222809d011e) (w 0x186c100802a813b 0x744015488988be 0x18fc294845b06c6 0x340c287230896))) (q (q (w 0x8b40c141d18b5a 0x7441c287c906b2 0x10aa0e8c00d0016 0x24c231fc35904ae) (w 0x7423e4cc7f1a4e 0x303c29441d19112 0x7443178335050e 0x7462d6844b0f26)) (q (w 0x2e2c294c2531979 0x22267fe88ef2016 0x1f263e48c7f1295 0x112c39287231111) (w 0x3e8c4e848af8e42 0x22bc3178e3317a6 0x2742d6844b03a2 0x23c390858d019a)))) (q (q (q (w 0x16ec01d807b00a6 0x14e00384451b5a 0x7461c2832b0c7d 0x225c7198bd30c09) (w 0x3ff42258a3711ea 0x18fe392844b0e46 0x18fc31c862f1179 0x1ec04785ad0896)) (q (w 0x14c0038445013a 0x18be31c8fe280a7 0x14e047872100a5 0x414c82d862f0c7d) (w 0x3bc2f5463f8b5a 0x2b92457c7931912 0xd43cc48bd97a6 0x22bc39288888f33))) (q (q (w 0x1e6431c862d0b1a 0x1114005844b1f4e 0xd42e5905b0c7e 0x1ec047863f0072) (w 0x14c04e8007088a 0x20bc2c2808f0e42 0x1e0038445011e 0x271c4a2866517a1)) (q (w 0x14e4e489cb1252 0x27bc4b381931f3d 0x20d45ee408f9266 0x266c4b689851436) (w 0x2764fa893913fa 0x412a316c19f2141 0x2cd44c9463f8a3e 0x64c4ad47999296))))) (q (q (q (q (w 0x382c837482f924e 0x25740c98fce9113 0x22be49489c71392 0x253a463cc911aad) (w 0x1dca474c99706ee 0x32d482f49718d96 0xec069858e933b 0x27c45b589f89347)) (q (w 0x2a7e11c83ae9523 0x27ca551c22313f5 0x3bbc5518dcf0446 0xaa551cc8f0eb6) (w 0x2a645514ae583ea 0x32fc68488cf15aa 0x12e625c803a9547 0x2da63e7881904f9))) (q (q (w 0x19625c8c37d0e89 0x30aa5d3c4bb0d7e 0x1b046b54be99fe2 0xe1c0b18dfe981f) (w 0x320e2528584989f 0x161406684b30055 0x5142f14c878b12 0x323e641864a9913)) (q (w 0xd6a58acb150eb5 0x34c01d4c919c16 0xea64fc36104d2 0x9a21f2c3e507c6) (w 0xeba693c6cb0516 0x34e45034d6b819a 0x36661c38f409a73 0x30326e4d04d0eb5)))) (q (q (q (w 0x1d743ac8cbd0d42 0x163432a835e9ba3 0x3cac7ac4def9e56 0x358642a8d609c4f) (w 0x38b6184831311fd 0x3a9e1b682a10695 0xd2c3ad81f31779 0x23c241ec83d11ea)) (q (w 0x3a5deca11143a 0x16fc2c44ebd8116 0x25fc51989669e3b 0xc3c18888fc9e4f) (w 0x3b2676485849e5f 0x229c35590890b5a 0x26427a0cd0911a2 0x3d047a4c9491686))) (q (q (w 0x3d0668488d11556 0xddc0b9854d0585 0x24c44dc879918c6 0x3d045e989931296) (w 0x2aac65f8add15c2 0x3b222a6cd0911a2 0x2edc1614799914e 0x318c1bb81730896)) (q (w 0x3d044c9894b1262 0x2b7465f8bd30a9a 0x153668488d115c2 0x10d452284ab14e1) (w 0x1824335881110aa 0x357c279866b8a96 0x3c241a283bf0dae 0x3f4c4a88b6316d6)))))) (q (q (q (q (q (w 0x41ac4cc893718ee 0x228c2a689f313f6 0x234446b8add114e 0x2f4c2b98aa31a12) (w 0x2a8e1e883588a9b 0x16e25dbc5271ee5 0x4c45854c778abe 0x2c2e6e784f30222)) (q (w 0x3b415a84390b51 0x38bc59b8b4f099e 0x2b7455586d718c6 0x357c4a244398cd2) (w 0x3b265e986691252 0x9f40e5856d0025 0x1f2c3e3881d0f82 0x10d442d84589e83))) (q (q (w 0x2b7c309875b0a96 0x233c54c88d71146 0x3b244e4485b8e62 0x2a645858b6a9d93) (w 0x233c0c881931146 0x1cc456f8a9711ae 0x24dc7e989510612 0xff476489f313f6)) (q (w 0x5cc335454d8a9a 0x94427981311abe 0x37740cc41318dae 0x2d443e1880500c6) (w 0x249c3e78033077a 0x13cc36b81311246 0x2912098c2510222 0x12ac32586510cda)))) (q (q (q (w 0x20fc158c2b10006 0x2d444088855164a 0x152c67b85f9076e 0x4c448e893f1286) (w 0x2b7465f8bd30ae6 0x13cc46888a715c2 0x944355908916d6 0x2d8c4678a991b9e)) (q (w 0x4c668488d71146 0x1bec335c0070aa1 0x16b409883f5148b 0x2c9c355854d2112) (w 0x1e246fe41318a9a 0x44c07781469617 0x1d4402b8e2896a3 0x4c44e34e298ab2))) (q (q (w 0x34045928dc48263 0x1d6c27981110a96 0x233c54c88d115be 0x228c2fc86130c2a) (w 0x378c184873111ae 0x114446b88a30f72 0x1cc44688add0c12 0x100a2fcc1730612)) (q (w 0x1f3c3e5810506ea 0x38dc34088ad1162 0x3c44152816a964b 0x1f3c4568681003a) (w 0xf04592416b8612 0x2b842fc86b502d6 0x236c3dd88cf1532 0x235c45187b91bc6))))) (q (q (q (q (w 0x18242288d5f09a2 0xc2439888d115ba 0x1e9415f416b82e6 0x22c43e580631b36) (w 0x17e61848681115a 0x17e46898c2912f9 0x11440b589930f16 0x182471484d11372)) (q (w 0x1c4688add15c2 0x5cc18486630e62 0x27b44a589311abe 0x1b7c2a6873d0262) (w 0x514553413197a6 0x17e626f80068a9b 0xac642a88110561 0xd1c680843b14e1))) (q (q (w 0x10f4238478b855e 0x7ec69647a589e6 0x20fa010c2b10042 0x218c1e687a50f16) (w 0x64401987d31092 0x44427988a70326 0x1e94010883e8563 0xac440888631776)) (q (w 0x644355854b0fa6 0x13cc453818f0326 0x2a645b58dcf0222 0x234446b88cf1146) (w 0x15cc3988a9715be 0x3972010c6ab0566 0x273a158cadd1556 0x2d8c0de854b9c5e)))) (q (q (q (w 0x10ec1a386508f17 0xf343d284710fb6 0xcc3e9884910c6 0x21821a3c4f30222) (w 0x10ec23884ab10aa 0xd1c1268a711a56 0x3b42d4434789e6 0x133c2e88547079b)) (q (w 0x2dcc6748b37169e 0x15cc56e8aab139e 0x226445283468877 0x2dac6e7878b1126) (w 0x15cc21d889f11e6 0xc3c3558bd30906 0x225c2a5434785fa 0x1d643db88f5037a))) (q (q (w 0x262a0dec3470d56 0x8418781bd164e 0x20fa010cbd30906 0x218c0cc87a502b2) (w 0x44401987d3100a 0x373c5a084f3077e 0x233c4518a9916d6 0x1cc454b88d111ae)) (q (w 0x33d46bd41598d56 0x133c11280ed09da 0x38bc5b98b4f14ee 0x2aac47a8897174a) (w 0x6f63ac88f3114e 0x4c432080211251 0x4c62778d7a8043 0x31da010c021138d)))))))) (q (q (q (q (q (q (w 0xb6e0c982db021e 0xd1e22b867d0c09 0x140c784710c2d 0x10ee71b884a831f) (w 0x3a22276ce491b95 0x4b42eb44ef845a 0x152e52785170b46 0x17462258b8f000d)) (q (w 0x844e446518aa2 0x16861bf85a08043 0x9223c5c4b709c1 0x88c4c4879503ea) (w 0x25cc42d869b0eae 0x22d46c486090cc6 0x250c3cd83091abe 0x149c2f685ad0906))) (q (q (w 0x2b745708aab15aa 0x235c4518e6b11a2 0x16e23d2c8cf1532 0x1d5c088861309e6) (w 0x2a6446b88a31cd6 0x1eaa424c5ed119e 0x21840c78d0f1b8a 0x293c3e187c708a2)) (q (w 0x2aac0b985a10c12 0xd1c67488d71146 0x212e2f688d115ba 0x21245628483128a) (w 0x233c54c85730b9e 0x3ab23d2c9cf0f4a 0x2aac56e867d1b0e 0xdec728874490b7)))) (q (q (q (w 0x236c3dd88d11556 0x22b6342878a90c7 0x34ec458ca49001d 0x5041714a718412) (w 0x25d44858a710056 0x6fc30380a10cc6 0xc23886170376 0x20fc3ea8043007a)) (q (w 0xd9c430818f1a1e 0x101c2018a4f0f86 0x17b455584831c92 0xaa050cadd19d2) (w 0x2ca4015418f8412 0x6ec34381f48377 0x262a0ddc5270f2a 0x28fc2b982db0142))) (q (q (w 0x1eec46c87e9119e 0x234446b88a311b6 0x3c7c2d681bb021e 0x1a6c2dc81050376) (w 0x15cc424875b158a 0x228c73585cf0b5a 0x216c4678a9911ae 0x149c45689b111a2)) (q (w 0x6fe26986048143 0x1eec4688add0875 0x282c16742db91b6 0x304c1ad82090306) (w 0xec48358e0b06b2 0x64435b8bfa8877 0xacc05089ce8323 0x234456e85d10f4a))))) (q (q (q (q (w 0x28632085ed0042 0x1b042dcc13d0075 0x1e540dd85e90d7e 0x31cc7fc46178a4e) (w 0x16b432085270142 0x168c1bd87448143 0x16c42d98a29149e 0x24a40508a0e8f4b)) (q (w 0x1a1400388ac8143 0x91c12881c28fab 0x271a123cd510eb6 0x3a144bc40a18142) (w 0x2c9c4c74251876e 0x16b45858a108fd3 0x157c12889469093 0x2186822892684a3))) (q (q (w 0x28632088490141 0x2126555885b09d9 0x22b621d816b12a1 0x191457d875d1092) (w 0x17b446888cf1532 0xff446b88a30322 0x149c3ea86df1093 0x22b416d4a0f8e62)) (q (w 0x191436f8a0f19d2 0x234456e85270faa 0xb6e1fe85ed0e62 0x2a3410480d51161) (w 0x36c625802b1a76 0xec41e08a29149e 0x2b7c57d875d0d36 0x26fc4b9885b19d2)))) (q (q (q (w 0x2b7429387d505b6 0x235c451819111a2 0x1cc44678a99193a 0xd64066818e85b7) (w 0x22c6705818f86b6 0x283e34d81bb1315 0xb6c29387d515be 0xb6e01086410142)) (q (w 0x1d744248ce91159 0x2b744678a990c8a 0x1cc41fe85ed11a2 0x2512424c6df1362) (w 0x10bc4e7884b14a6 0xec3ca828b1da2 0x1d7434d83b11316 0x233c54c8adf15f6))) (q (q (w 0x312c572484b8e62 0xf2c713895a915b 0x293c4b98a29019a 0x1e5445680db19ce) (w 0x26fc4c4885b19d2 0x2bec3ae884b0d36 0x16fc2dd884915be 0x228c54c819105b6)) (q (w 0x234446b88cf15ba 0x1f5405084830e62 0xb6e01086410a4e 0x149c3ea86171ff1) (w 0x1f5450787588c2f 0x185c4678a990a4e 0xf64529842c8c2f 0x25744a2803b028a)))))) (q (q (q (q (w 0x16ec4c5879520be 0xbf418486170b7e 0x1f5416d82eb061e 0x28401086410a4e) (w 0x185e2af898e85b7 0x145a424cf2b1855 0xb6c508484b90de 0x283e5618ce685b7)) (q (w 0x394a16dc2db1251 0x347c3a84a718f12 0x63c79e8f8094ef 0x12dc29184e095cb) (w 0x1b7c0b582509617 0x17b4341873d0c8a 0x157c3f4416b8eba 0x1fa63418b0a84a3))) (q (q (w 0x396c4678a9902d5 0xec4572416b84a2 0x233c4b98a990eba 0x5ac1a48e5b15a6) (w 0x139c309416b8fd2 0xdd426888b284a3 0x2b8415d8cf9151e 0xc3c72d88d115ba)) (q (w 0x5aa1a4c5ed1abe 0x21845388683000e 0x8432082db14e2 0x3a050c9c70142) (w 0x82432d416b80d6 0x1c2a880a085b7 0x1fa62b689048c27 0x1552430c56d1205)))) (q (q (w 0x184c34385891416 0x11842704a718b5a 0x2c2e34284b70a46 0x190401080a114e2) (w 0x2b4c430897894e3 0x263c507896e90c3 0x22c442d8ce910c2 0x2bec3ae83b10876)) (q (w 0x233c56e8aab1532 0x1fa44c7443b91a2 0x10ee50e843b1cb6 0x1d140b980eb0585) (w 0x293c2a5837b128e 0x2aac56e885b19d2 0x54b95c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,129758010237125),(16,42208019500510614272180448061062897785),(17,224855228514332),(25,222656339492894),(38,126033542186047456325828627),(39,106663500767381),(41,594281949503743001960624095282),(45,22971509232241996432949276),(47,93091900048575593386844185),(61,129758144454858),(71,628946084140262211876436181086),(78,5152311464786228860986334154571889),(80,42208019500510311929995536517320138873),(84,1116985074618114085),(110,1080956278068961333),(130,210015244001311),(131,1270064574820999191),(138,527418074038704356781139853448),(152,12175278980096028401733),(168,195720317820963),(172,21103948869597883197385410227470794792),(173,1603398571909218325),(174,127243058301481241373081635),(177,855787295844130979),(180,1342130966160039973),(181,959373384130699413),(183,76775645045663053291045066),(192,633893007081312119729664778392),(199,8670956115124821655739),(200,1612358492499599401),(203,31132976175410885589000222),(214,9408897946114548261011),(215,40047780598635121040988910812470214816),(216,14295457939),(221,596759038692803509556403052737),(222,569490806078229164146473779271),(223,1603335349655412804),(226,29017651170518961221894171),(228,10920972421984172711944),(232,77380439803184168775884975),(233,76775940166522441596960931),(237,1058450378587398298),(240,123159531028601),(241,7822239208911122407465),(250,77380144857966262831554733),(254,6369414459848786694579663816376346),(265,8707921659766498492578),(270,1342132618984276011),(273,126941897095516477280682037),(290,4612231016109069262903),(291,115463336817676664395079716),(292,1058467972921122988),(295,4464382312605236477972),(296,13208364209366475874383),(297,69827377897575),(310,1612380484343308391),(311,34155032438498081972142108),(332,131954281685163),(333,5152326320066331323638861588832314),(334,195724143591492),(344,1878102211830980715),(354,14020088508102268690485),(365,1071986469458370733),(369,1085495618402238624),(372,9445818463006825767088),(419,1603350193397997645),(420,20605488383558847016597318602645119012),(426,6863004037123065208978),(436,93090424349585941761245209),(437,12765570287955625025562),(439,1711436585461309485),(448,22971952030670855738851356),(462,139101912703165),(467,1135012671898730676),(468,14228742341),(482,1765463286167887918),(486,29017651170518961222033452),(487,138554573111423),(498,113262516986039),(499,140201558532283),(503,77077323035165512447508633),(505,1144019871287689398),(506,140754468716763),(507,32644797429120939543928873),(509,1144028117624897718),(511,623991299749885082857206480954),(516,6491123774564741343056225133461536),(517,8707732500335073534116),(518,9187491972985677930685),(519,6862751804753579638849),(520,13422764117),(521,76775054641739362137866324),(540,4650023916408029051942623704935866546136875061),(541,1544931373533284767650687935171962125898648633275390345257),(543,1612398076529352807),(544,126034132625999394608021571),(550,195717969240100),(553,229253677752355),(562,115461049714214774791528542),(563,128651384184935),(573,13624737991),(578,208915598319661),(579,3136257270044453732370),(582,77380661348776582005170366),(595,1085491219013312672),(604,986399931912011934),(610,1603328202158407701),(630,63140905975313870098120941067699601452),(631,11476992165),(634,31132348864494847419252744),(637,1044948926493917320),(649,34156213174252132622835785),(660,628946082590519506663264542783),(666,218259165700130),(668,4464575970687882510377),(677,2556496671834542642099440385747413907199077676709136760873),(678,77380144799411770624581785),(696,1720444884026613839),(699,16644636824),(709,475425196851384959683219046450),(720,1711436583582212125),(724,29017651170518961221894172),(732,1013423178809458849),(744,1603409575146987618),(745,486442641329258546),(746,1744965),(764,128107803156677),(765,16710942774),(777,42208019500511218735090255375650250873),(779,1008911877768126528),(781,918840439607877802),(782,76473265913203121821540508),(787,139104932995308),(790,788225053955530915),(791,1121524415354011817),(799,72846562295390820097409222),(801,10201243721),(804,1720444883556851791),(808,1603409575147118690),(814,8781713157803979694253),(821,129758010237141),(829,1711436585461260333),(838,140754468872373),(840,138554573168874),(841,1071985916682657962),(856,1751970081485447198),(874,855787295844196525),(875,195720250826797),(881,792358093870198121375482757176),(884,15532428756830967447572),(888,8892407134146174632096),(889,1139541563380416668),(892,7084387493899240202298),(896,1085497817425494176),(898,633892704849857214972859474066),(911,237501088940082),(943,14093884489946221781051),(949,117110471901339),(950,1148547663123931338),(951,1148547663123792063),(965,8707921669113823994052),(972,15385584476995955048555),(973,954862088324022309),(977,213859441066002),(978,7707630123940124206880991633326124),(979,216058464321554),(980,26374594578),(981,218257487577106),(982,220456510832658),(983,222655534088210),(984,220457182003228),(985,224855362748446),(986,544994935116857380),(987,572015983461122086),(988,3481897),(989,3547457),(990,1459212463790161989),(992,3252489),(993,213310356422684),(994,8301904129062719357064),(995,217708402933788),(996,13135135721761327120452),(997,222656205258780),(998,119988027662287466500734994),(999,213860246470686),(1000,9445602264933326889115),(1001,217708537167902),(1002,8892389117548239126733),(1003,1144037462735388731),(1004,72844901930781155104465056),(1005,233103042428978),(1006,29319587364915352709799961),(1007,3219733),(1008,3252501),(1010,3252503),(1013,3186971),(1014,3219739),(1018,1080967826297438376),(1019,231453774987314),(1020,25692736060538478311809058),(1021,3252517),(1023,3350821),(1025,3252519),(1028,9445746390017544257688),(1029,1711436584052072507),(1030,3547433),(1031,3186987),(1032,3219755),(1034,9445872500154368991384),(1039,314470926191660839755829436457),(1040,3383643),(1041,3416379),(1043,8670956120073295003800),(1044,3449141),(1045,11363640238757300838436),(1046,3547445),(1047,7822239234750920949799),(1049,3449143),(1050,2941239),(1052,107605761626473150496022564),(1053,3416411),(1054,1039940968293618399921624801330),(1055,229254751731762),(1056,122608164495519),(1057,37479504601416623416770588),(1059,1013431975708008608),(1060,8670888555083097137327),(1061,14315177848892333588552),(1062,1153045214564720793),(1065,15975173135897138233376),(1066,3219787),(1067,3219821),(1069,229256563843149),(1070,3252549),(1071,3187015),(1073,13909408017268712341533),(1075,3187019),(1076,3318091),(1077,96717644530287597978984473),(1082,1058468521871622306),(1083,1058466322244468931),(1084,3416405),(1085,3449173),(1086,59152836550375828698353982977071194140),(1087,2039934),(1088,1387144423317872681),(1089,1058466323251159240),(1091,191869879681052),(1092,616558220159672806966648078482),(1093,8892402629445357707420),(1094,38387453493361539474391072),(1095,3514721),(1096,4685896365526550503446),(1098,15532644931812305838116),(1099,3449189),(1100,3481957),(1102,3023207),(1104,15532653962653879164969),(1105,3481959),(1106,3383659),(1107,3416427),(1109,13624737989),(1110,633898146676455121517207363740),(1111,13208922725544896036974),(1113,37480832969676653955743772),(1114,11363757331797856657449),(1116,940872212773681076105990701121),(1117,959372836052836505),(1118,1896144101419352132),(1119,3481969),(1120,819738703185780789),(1121,227055728476210),(1122,9298240007917838893258),(1123,9371810782839703068731),(1124,37782916629923850497703956),(1125,4612194957624632320041),(1126,15033630841),(1129,563016481458847800),(1130,1071986469458288813),(1134,13171484235866900537385),(1135,9150449851756030926901),(1137,14295851208),(1138,122607761547410),(1140,9150449850652828827709),(1141,93700237387201062685179960),(1143,594281949503797045160649211972),(1144,16644833432),(1199,136903828127798),(1208,9445881516150320775343),(1230,77078171598925146002948289),(1233,8191340770308690239662),(1285,112161730027669),(1286,7121262960503405092949),(1288,16644833492),(1289,9150449851756031451193),(1290,864791196093849657),(1291,15034024057),(1292,864791195288543289),(1293,13208377722364716572713),(1294,117111143178393),(1295,6752269527285920612488),(1296,15704498285),(1297,544989436484976690),(1298,3121509),(1299,38388006945207401260163094),(1300,215509513912350),(1301,2877989338365145890834),(1302,986402131136774339),(1303,1711436585125814325),(1304,1711436585461358645),(1305,1720444884026351671),(1306,869299194237984922),(1307,14094393464882962882654),(1308,140203504918735),(1309,139104127639708),(1310,195724143591522),(1311,3383607),(1312,623996741687014832859635843196),(1313,563009331411722281),(1314,1157557611023524053),(1315,2804202360970796040210),(1316,1062978719374139562),(1317,1013431975908991131),(1318,167680623869980),(1319,216059135492124),(1320,2878034374362090684444),(1321,112163139592373),(1322,1071985916615409820),(1323,1139541013624758459),(1324,93695551328666912121307177),(1325,3984938122718229372978),(1326,207265190395972),(1327,869298094726176922),(1328,122060489056403),(1329,986391685037809818),(1330,4464621033075992297528),(1331,3088741),(1332,886420080894709274208111444020),(1333,140754468577483),(1334,130306826412186),(1335,130305752391836),(1336,42208019500510311929995512325312815199),(1337,1076469725167837367),(1338,855787295844212909),(1339,139104060276917),(1340,1630365194897940522),(1341,1071985917487964323),(1342,102266795630643),(1343,195720318345252),(1344,1603335349118509092),(1345,3383655),(1346,11363757331797856657444),(1347,17614096474918247351157474233877225490),(1348,4685954936513512489010),(1349,140204713017537),(1350,104466155413658),(1351,195719982514212),(1352,108208011494538636239503430),(1353,1711436584387829820),(1354,36574175502958527894716457),(1355,544996034964029478),(1356,3383679),(1357,3137913),(1358,4686017992406457630776),(1359,9298023808193998921884),(1360,4464364296557258113044),(1361,869298094726373546),(1362,77380144655277889508679840),(1363,9445818456959444656288),(1364,1148524020402397338),(1365,3416445),(1366,3121529),(1367,14295867587),(1368,76169411041232688092774554),(1369,4464607518428148195369),(1370,4685981960860928294960),(1371,1139515171880214682),(1372,77380144655278989221634208),(1373,9150589483687592968350),(1374,4685981958109330333737),(1375,1067456478330593434),(1376,1603350194404778020),(1377,1711436584387567645),(1378,210015244378174),(1379,9371950397727291392174),(1380,122608030015637),(1381,3088705),(1382,896282853212880934),(1383,25703686200),(1384,572023680512041015),(1386,3449209),(1387,14295867593),(1388,197370860912702),(1389,139104396091548),(1390,3416421),(1391,572023680512278584),(1392,3416373),(1393,210015244394575),(1394,9335110967619680190651),(1395,1612398075388420194),(1396,113262516822174),(1397,1711436585058967637),(1398,1612358493171146790),(1399,196819494158374),(1400,196819964190790),(1401,1612358493171146822),(1402,1080980466922553369),(1403,37782326334113491792052260),(1404,3137893),(1405,1720444883556876367),(1406,140754468479157),(1407,11363446581224343371796),(1408,8634080649623792820410),(1409,11585118262331840045082),(1410,869297544769216676),(1411,1711436585461309493),(1412,1711436585461358651),(1413,8892389109851255054537),(1414,2941285),(1415,14295670937),(1416,1720444882952658999),(1417,3137917),(1418,4686036005156035461182),(1419,27918278712),(1420,9445818463007429755055),(1421,1720444884026400823),(1422,28455149624),(1423,1139516820946329748),(1424,8301904120816382165128),(1425,77380661380308926490812592),(1427,16980517057),(1429,945824577541351404649922805790),(1430,196271215050844),(1431,17114677347),(1432,4612172463818503004233),(1433,1153054010859135136),(1434,1711436584052072501),(1435,208915598762076),(1436,945863568387721800245870182461),(1437,11363739320698083385380),(1438,11806208973589176557600),(1439,11363460092572981239833),(1441,1711436585058705461),(1442,11437260579666835972118),(1443,71938096854073946102120617),(1444,195720653922372),(1445,38387453335714659312222246),(1446,38387453349225458194333734),(1447,208915598762044),(1448,105563922063512),(1449,13208332681418425950249),(1450,139100771754093),(1451,14295400517),(1452,1711436585126076501),(1453,93694149362606511313272854),(1454,1711436585058926652),(1455,14698496095),(1456,1603350193397932105),(1457,1612358492768493606),(1458,13577312605488510935113),(1459,126457663250629),(1460,33852800929542432855785502),(1462,210563725279268),(1463,105561639608375),(1464,1148557009375559868),(1465,1603407919570575428),(1466,1720444884228071518),(1467,13577312605488510672937),(1468,29017208394613598349262876),(1469,208915598368813),(1470,1603398572244901929),(1471,11363464596172608708628),(1472,1612349146650828835),(1473,242661940067096226279310377001),(1474,3449191),(1475,3137895),(1476,8744621485983115149468),(1477,623994323835375601401323315324),(1478,13208364209366475661353),(1480,1711436584051974189),(1481,1603340847884443689),(1482,74961259993875254596665493),(1483,959370086870974611),(1484,126038375449184045097173028),(1485,11363487116369903132708),(1486,7859249836836194402440),(1487,563016481458626613),(1488,563016480049299512),(1489,563016481123303480),(1491,1085497268340744399),(1492,4686036005154961473596),(1493,76775645045663053291151562),(1494,139653010940079),(1495,206716306726965),(1496,1711436584052023349),(1497,55617081735402543207702664),(1498,1603398575265251426),(1499,8892344075503443386521),(1500,4169459615445604016169),(1501,1720444884026400827),(1502,136354475835573),(1503,1657393389933281360),(1504,8892375602350102462600),(1505,38388006873149807222235158),(1506,13577312604387119996969),(1507,11363464597822077575204),(1508,14295736477),(1509,1139543212782231701),(1510,4058770141606411051078),(1511,128656686538949),(1512,32644797429120939409686569),(1513,15705358435),(1514,2089080),(1515,77380661380308926557708457),(1516,93694149362606511313272870),(1517,11437274092115052650534),(1518,11437445232199628939305),(1519,8633941019887496151101),(1520,102265185853589),(1521,1121499673456353444),(1522,923343489412317364),(1523,544968543952085028),(1524,1062978717293699247),(1525,1153060607526346949),(1526,131957302050973),(1527,14094177263506634293307),(1528,14094177263506634424379),(1529,11585127268431583174682),(1530,107606351922296704683540516),(1531,4612194985665668710460),(1532,9408924974309382127772),(1533,196819964190758),(1534,72846562326919315621159088),(1535,855787295844212911),(1536,8301940162808614428822),(1537,557140121141952939102823506070),(1538,123156108107928),(1539,500955134281426225119985460445264598589538),(1540,7121271961105254744200),(1541,1008922874965074004),(1542,8486367065098930667583),(1543,1085497268340482223),(1544,210021687222382),(1545,1058450378654703779),(1546,129207516225741),(1547,1720444883825385566),(1548,210564866211900),(1549,1711436585126076507),(1550,7416419872882147139734),(1551,1044945623596015687),(1552,116560313409685),(1553,1049461872708362409),(1554,1153058407294894249),(1555,1117009268773757081),(1558,11437553318590417379366),(1559,140754468479163),(1560,77379480572492335677833375),(1561,9445818464106941358256),(1562,981901275388715101),(1563,1711436585461702716),(1564,11363613216609780801565),(1565,1720444883153936415),(1566,1720444883153903647),(1567,115463853326510728799469615),(1568,1067482319001313434),(1569,1711436584051974173),(1570,1711436584387518493),(1571,1067481766225600674),(1572,1058450378654703789),(1573,132507057873052),(1574,2367765),(1575,7121298999197035692195),(1576,7416419872882147139732),(1577,8560226109437932544153),(1578,1062978720179642575),(1579,9445818463007429746864),(1580,9445818460807802511536),(1581,1071986469458632911),(1582,38387564223372722646269993),(1583,1153045213625196697),(1584,136905372475561),(1585,881484038617951225741583335492),(1586,129207516225743),(1587,9298082356639026282652),(1588,96717644530288698228908057),(1589,8633891473697612832933),(1590,1121502422638174372),(1591,9187383865151929393302),(1592,1153058407294771353),(1593,1085491220154286273),(1594,138553499222109),(1596,9372026984762097533151),(1597,1720444882952609847),(1598,1711499815500619836),(1599,195720318378052),(1600,14094177265709348806750),(1601,14899961931),(1602,131405465313438),(1603,999919526887252140),(1604,1013431975909269657),(1605,109411956125732189210689610),(1606,115461271264297046370148446),(1607,109415978015841466134126690),(1608,918838790139060378),(1609,126458804101314),(1610,106389051217826614904102937),(1611,122607761555607),(1612,1085498367852232860),(1613,8892402629444485013660),(1614,1720444882952659003),(1615,589325654989379256912983703718),(1616,1008928922883293336),(1617,810731503931367476),(1618,89464975092337560468619289),(1619,14228717689),(1620,819747501359702073),(1621,959372835851509917),(1622,1071985916682657955),(1623,96718677547955176495046704),(1624,1044957722989633672),(1625,9150593986731625611357),(1626,9408852909567780593817),(1627,139653010899039),(1628,819754099503210553),(1629,1693453527530406009),(1630,9372026958920352137279),(1631,864790095776915513),(1632,11437553315291949621270),(1633,1884259),(1634,126458065084500),(1635,15385620501941931622450),(1636,179774580604946),(1637,38387010757986372278476850),(1638,228706942304350),(1639,51509836377268881955445993092006739986),(1640,1139541013624791229),(1641,140754468823233),(1642,1878054926186668085),(1643,104575551794423932041486355),(1644,25390246315180194898550802),(1645,120410080764061),(1646,27505866598602031528951835),(1647,9187343275024009568297),(1648,231454110531634),(1649,2039862),(1650,206716306628649),(1651,38386272807148185243189276),(1652,1603350193733214249),(1653,572019282264440900),(1654,1053947873505157184),(1655,1153058409375342745),(1656,1878059875398467634),(1657,3137857),(1659,13208440772759499759657),(1661,130305349746844),(1662,65138175664023890492845746448629006360),(1663,1720444884228071486),(1665,1878054926790713394),(1666,1878059874593038386),(1667,126038375449184045097173033),(1668,1693459025088544889),(1669,1744917),(1670,1878060973500547109),(1671,213860716535842),(1672,881506398395621404264207106084),(1674,14093884491596361588791),(1675,128657827389637),(1676,140754468511931),(1677,28685404098480700806685072708070102317776863928348),(1678,3121467),(1679,139101912670389),(1680,11364153649114821074994),(1681,1008905280698359860),(1682,9187564030580252770440),(1683,77077913200375331323986086),(1684,1603343596932210761),(1687,1720444884227596335),(1688,13909417057456738754619),(1689,138554371817629),(1690,93090424349583742737989661),(1691,959370087072440473),(1692,9372062987717371166783),(1693,1071986469458256035),(1694,846777897163497635),(1695,11585253370320728318002),(1696,1917027),(1697,8855491103255029473344),(1698,115461271246285942704291899),(1699,1121513417821560985),(1700,1008928924963709084),(1701,14698537114),(1702,4612172461069388365874),(1703,94908868180439524536967218),(1705,544968544220520489),(1706,3136257265096450080786),(1707,9371810782839703584831),(1708,8855473082259450224692),(1709,67706930276891641863372936),(1710,26106159122),(1711,544994935116832809),(1712,1490761300883005499),(1713,8892375602350102446216),(1714,93696436785893249061896230),(1715,255041340459950029028301619241),(1716,9187487407804271468585),(1717,623987975572856566946932818075),(1718,869295345141883030),(1719,139103321989308),(1720,90069069184355891866329122),(1721,1697926884815806519),(1722,869299194237984938),(1723,140202431037599),(1724,1013431974902620345),(1725,12175256455500821782597),(1726,11364153649114619723812),(1727,1711436585125978189),(1728,93696436745360302324047897),(1729,7018411948854286449054533474811925),(1730,114859537981652103437107245),(1732,14021128846211247677481),(1733,115463853326510728799469599),(1734,104576178997238185388007450),(1735,130857723322411),(1736,933445176447453751115191377970),(1737,1121528811856863416),(1738,115457101678586854822494238),(1739,77682376290325531360313508),(1740,1067459227311104173),(1742,1148547110146531482),(1743,623994323982931536294291259556),(1744,139103993036956),(1745,117110069223576),(1746,9372022455321329320094),(1747,98966449619093),(1748,13208364209366475989071),(1749,210564597424183),(1750,14698496159),(1751,1058450378587496602),(1752,14020088499304699224117),(1753,92367097372725),(1754,11806208975238511042597),(1755,1053954476615459010),(1756,792374714829109685930913316909),(1757,1148521271623278762),(1758,1711436583985127484),(1759,1139513522209980564),(1760,122060489056415),(1761,1878054926387961875),(1763,3121473),(1764,14094393464882962882622),(1766,77380144857966264442429647),(1767,1720444883825385534),(1768,945862965659049147835735859294),(1769,1720444882751307807),(1770,7600900822769125843102),(1771,11363487114170745593876),(1772,208915598417965),(1773,1062978720179380399),(1774,1387139475112747028),(1775,2804202359321729925138),(1776,139103993340097),(1778,140204713017569),(1779,9187325324954648723604),(1780,9445602264932790018197),(1781,102266259726501),(1782,139104396083425),(1783,71637525768281903624315034),(1784,981897982089142466),(1785,130305551278274),(1786,544997684500004920),(1787,11363685296194319745077),(1788,15386372533259505950771),(1789,1085491218744877216),(1790,1153054010859307209),(1791,842268249215500451),(1792,140754468823221),(1793,140754468872379),(1794,136901614280841),(1795,15704399981),(1796,1067465274222354596),(1797,112162871140533),(1798,918837140670292132),(1799,1062978718233223331),(1800,8855256880339204530230),(1801,1630365194897940554),(1802,1139515171880214698),(1803,72846562344937564031951017),(1804,6863008519275973943350),(1805,869298094457921684),(1806,8560325192478562525320),(1807,107605761446326966176481300),(1808,6789221562228831101064),(1809,120410080764051),(1810,14056711752231344865312),(1813,1711436585126027349),(1814,810731503931039785),(1815,195721459228708),(1816,986391685037899923),(1817,138554573144173),(1818,140204712927420),(1819,11806407135271785529389),(1820,129207516225731),(1821,14093884491596361637947),(1822,1657386792527847503),(1823,579425459442470088278474219604),(1824,1711436585125814331),(1825,1711436585461571669),(1826,1720444883556614191),(1827,1720444884227645487),(1828,1711436583582310429),(1829,131956831412335),(1830,29017651170518961221894165),(1831,11363464596172743024660),(1833,140754468872427),(1834,14093884482799194873911),(1835,4685968447310448222249),(1836,1747458785142210588),(1837,206716306726953),(1839,1013430326239125663),(1840,1720444882952658975),(1841,11216124833512066236456),(1842,116561924382917),(1843,69519950026403812748853411),(1844,207265190436932),(1845,1720571878760570927),(1846,11400367093168751435814),(1847,11437233557519181594646),(1848,14295834819),(1849,140204712665269),(1850,195727364816994),(1851,195727364816999),(1852,17114595480),(1853,7859218298442515480729),(1854,72544183072829204031111222),(1855,959370086870974617),(1856,1071986469458370723),(1857,886427939687426135477235540066),(1858,139104060137653),(1859,1139513522411446309),(1861,8634112159975696826495),(1862,1121528813937238169),(1863,10920747242002669969446),(1864,1711436585125765173),(1865,815244452293714068),(1866,959366237774971033),(1867,93090424327065194845323289),(1868,810737553594581141),(1869,11437553315291949621286),(1870,70125113957525223174881433),(1871,70125113957525223174865049),(1872,614076294640320205283031974036),(1873,70126183994798782717378696),(1874,9298023808193998979221),(1875,11585118262331840045098),(1876,131956429430987),(1877,1008926177526521949),(1878,195720318345284),(1879,9445881516151193452734),(1880,1080966173539803194),(1881,1080969472074686528),(1882,837768498012176421),(1883,7748766872050261587590893558546460),(1884,102266796671027),(1885,68623971425746554798507030023783464990),(1886,873798943896707223),(1887,4686035996358868475963),(1888,4686036004055584088123),(1889,22971730602180279628218396),(1890,855786745148817573),(1891,1004412131129745566),(1893,38387453497865138430525490),(1894,70126220762172394527023240),(1895,4686036005156035239995),(1896,5192893617573520432040601749684385),(1897,864788446912536744),(1898,8855247873140889280564),(1899,38388006945223346661892151),(1900,1153045214564720799),(1901,873787398823288983),(1902,9187383865151929393300),(1903,101716705083529),(1904,810731503931269172),(1905,7674750867053080813721),(1906,77380144848943669944123561),(1907,96718677764131257546375213),(1908,4612231013360290193464),(1909,60755311657202292796670105),(1910,72845197051658138817970329),(1911,8634112153374935605300),(1912,8080592741425252483229),(1913,122060489089183),(1914,14698406047),(1915,999919527491109023),(1916,8670983144969795371167),(1917,139104932946113),(1918,860289794953273506),(1919,14093884489946221781047),(1920,9372026982006338330733),(1921,1445724207110955067),(1922,1067454278904684692),(1923,8486511180289757937703),(1924,1135006073419169829),(1925,140202699612334),(1926,103915929772194),(1927,4464553463685533098037),(1929,32946032777861764011687964),(1930,14295441555),(1931,76775939995382907783020638),(1932,132507192090782),(1933,1607853793696243765),(1934,123709756268698),(1936,105564391546937),(1937,139104395993275),(1938,614082641869839596455638401188),(1939,115461271048122061541998702),(1940,139101912670395),(1941,112163139592379),(1942,65893504672012992762839186),(1943,756688308402659385),(1944,8634112120936322236466),(1945,1058459173606678686),(1946,206720266608705),(1947,563016481123041336),(1948,7674750867053080805528),(1949,864791194214801465),(1950,1139539911093215405),(1951,107603032057855374236033092),(1952,27039129638168833901138968640820917219217625088028),(1953,72846562344937562890952873),(1954,72846488553457668425375913),(1955,1080961229026295973),(1956,114856439230453770881949798),(1957,864795043109781656),(1958,9408924972110560370878),(1959,864793395117137981),(1960,633898146676441610717519790248),(1961,9445818463005819003055),(1962,9371783728248738258997),(1963,77380107905914827313840288),(1964,869298094726373530),(1965,7010591510957521100953),(1966,58337459986447837458366600),(1967,5172598827662191161713734290989203),(1968,517282373005819894938024164142446939537433),(1969,14056698240332883968026),(1970,6936804533563641110676),(1971,1860040527677186067),(1972,128657558904986),(1973,72846303896839356083912840),(1974,77378373727311667563667616),(1975,1153045213423902880),(1976,13208350698567593484329),(1978,1135019818724311220),(1979,12215083159),(1980,9371810785588482990238),(1981,72846562340426815028764842),(1982,8892402629446632571036),(1983,29017651170518961557438492),(1988,139104060276923),(1989,10201342037),(1990,15034122392),(1991,195729177788484),(1992,1080987063992320085),(1993,76776087758510867172016166),(1996,64080005230591513344573586),(1998,1148550411231912144),(2000,76776124715054914449703099),(2003,128107333427397),(2004,959372836119945369),(2006,1121499673456353443),(2007,4685954936513512267817),(2010,846776247090618516),(2011,206716306726967),(2013,815245002385178787),(2014,127248076626593098325008452),(2016,1085491218744877209),(2018,869298094457921700),(2019,64382827035356422594650261),(2020,139104060276929),(2021,4464621031426389106729),(2022,1053968770869780564),(2024,77077507286426321207722147),(2026,1008922877246775354),(2027,113949892610832177403240516),(2029,8523323606392395554974),(2030,16644833480),(2031,1878133001713328188),(2032,7822239212209657339963),(2033,15034122440),(2034,122060489162949),(2035,9371765743541136859193),(2036,1135030265627771001),(2037,72846562344933714600403120),(2038,139104932954305),(2039,114856808336475333139079270),(2040,129758144225455),(2041,1720507014486941758),(2044,206721072300153),(2045,4868357730335843371835618782863444),(2047,860290344910356643),(2048,14130777976444977340457),(2049,231463305691204),(2050,999919527021469858),(2051,628948502213280389916307472452),(2052,1693459025222631545),(2054,9372081032906099441784),(2055,68009198625297740562899080),(2059,1724948483452756038),(2060,837753100084879418),(2061,1080966177231274111),(2062,777501304935034428973220593690),(2064,74962034712087604405026876),(2066,75264524673640661775818925),(2068,14020534418896506036277),(2069,918840439205175444),(2070,999919528095203486),(2071,864790092890742843),(2072,999919526820143266),(2073,824258248618221716),(2074,14228324473),(2076,64080005239605309669081234),(2077,5152326321881675633140641840980141),(2078,8855301916336417726528),(2081,986394981894971547),(2083,8707723493685574607012),(2086,1080992568865448047),(2087,14020579443897663463516),(2088,1148554259388391624),(2089,123710025195694),(2090,1117021365482455146),(2091,1148554259388391636),(2092,9408924974858399916207),(2093,1053962723623739578),(2094,1053964373293834426),(2095,16644735128),(2098,10404369016175146000402),(2099,1085480772847411358),(2100,136354475974837),(2102,945858734049547451274579796062),(2103,75263454537274165730443410),(2104,9445782428162425692357),(2108,120410080755861),(2110,131407344656581),(2111,959373384130732181),(2112,7859231816388424515733),(2113,589330793994154389098380648603),(2114,1144037463138140328),(2116,58035080926043300332159070),(2117,8781713157804248031390),(2118,94905288791508336031121434),(2119,120410819084474),(2120,1085491218744877215),(2121,8855256880340144021558),(2122,846777897163530409),(2123,129207717552335),(2124,1148547663123570861),(2125,9372026984762097385631),(2127,554648220545602854194234163336),(2128,779216205366214819),(2129,71939794188732401953521810),(2130,129758144315567),(2131,6247576424156337638436999453360148),(2132,76775645059171102991540426),(2133,9298010295745849467036),(2134,846777347407683748),(2135,9371810779537410564153),(2137,14295474329),(2139,1720477320760639553),(2141,8633941017688607113279),(2142,8486367067297953923135),(2143,9298167936026860560442),(2144,8855274923878597517424),(2145,105561236906037),(2147,140752589160543),(2148,633898146491870578942523408544),(2149,139104060137645),(2150,93095774477390448622878779),(2151,999919527021469868),(2154,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c46eb886b00c9 0x63c3408363003a 0x2a3c1a484d1054a 0x260c4a88f091abe) (w 0x215c437854b13d2 0xf0451487cf0fbe 0x2b8456e85ed0c8a 0x3d0200ec75d0762)) (q (w 0x5cc6228d89090a 0x744c7893f1332 0x1ee454c888f0f76 0x1ad435b8add1556) (w 0x235c46788d911b6 0x342465f908911a2 0x14ec241843b0fae 0x37646228a50803b))) (q (q (w 0x88c555885b0782 0x234456a86b50d6e 0x342465f9089123a 0x248c2b688fd143a) (w 0x7600e8937125a 0x72a138cf2b031d 0x15b448843498026 0x152e07a85548877)) (q (w 0x1e42aa46818bd6 0x1fa60668dee8fbf 0x215e49e8d5f1241 0x746848a670ba1) (w 0x198c2f688570fd2 0x7632087df0fae 0x25ec52187e91321 0x7449789f31292)))) (q (q (q (w 0x312c34087df0fae 0x184c33186fb0dfa 0x28458586df14e2 0x19aa00ec6410042) (w 0x84050801d0d06 0x33a45128dd8803b 0x2865128b588043 0x175a309c67d068e)) (q (w 0x1fa651485170256 0x286674867f0141 0x13b200ec01d1399 0x239c11184ed877e) (w 0xec09e85e890c3 0x22c62358a9090d7 0x8fa3f4c8710fd1 0xe34147820902fe))) (q (q (w 0x2896778802a941f 0x197a2c7c0cd0b1d 0xd82538ca25096e 0x12dc7074ad38762) (w 0x2c9634382489617 0x2ca63ca813d1549 0x745a0c637194d 0xccc0a2843296d7)) (q (w 0x5e4103823e971f 0x30a631b8fdc974b 0x1e545524c2b803a 0xec360908a98ef) (w 0x12143e14cf5974e 0x3406455855899f3 0x1542689c38d2129 0x7431b8d2b9fca))))) (q (q (q (q (w 0x35465b585ad1a5b 0x1782507c687141d 0x35444e64d878dfa 0x35866b084aa9aa3) (w 0x10aa3eac5250fa9 0xa4c193879514a6 0xea6e2c7d51b37 0x8e428f81e7034a)) (q (w 0x51401588ad0032 0x10c42158143027a 0xa4c31b87d50f2a 0x2dac4e648ad863e) (w 0x22ac66d8c4a96d7 0x7431b8551000e 0x22b44ae4cdb96d6 0x25d464e8c7b1316))) (q (q (w 0x1d741d887590d36 0x30ac66d8d51003a 0x271c2f68650803b 0x2dac00e88f5112e) (w 0x1d640de9016803b 0x10220dec9c90d56 0x6f44e340e781ce 0x15cc6a8801d139e)) (q (w 0x25d415089448813 0x22b65228e028ca3 0x1542522cd2d16d5 0x2dac52288ad1602) (w 0x79a00ec409003a 0x20fa204c32702fe 0x22b656e8ae11a22 0x291679583d3085d)))) (q (q (q (w 0x15625b5c1451e71 0x2b6c5e580f31ed2 0x30ae3a78e530e96 0x2ba40a184090055) (w 0x1f546e28c771652 0x1bbc2864b298526 0xa2c3608ed08a1b 0x12bc28684e08ddf)) (q (w 0x336e12f835a8a1b 0xbbc67b88ad113d 0x344614f85ed02e6 0x3b0a696cc4b19e9) (w 0x62c54b4d5182a6 0xabc15687a29b8b 0xabe2288541107e 0x29c60c1816114e1))) (q (q (w 0x281c6e5c56f135d 0x37be3428b0a9bc7 0x343e6878f670f45 0x19200ec01d13a1) (w 0x2f2c3a54e27808a 0x272c12989ce9c53 0x26ec12989be9ca3 0x3a2629085e09cbb)) (q (w 0x3b0e4e3801d1ca1 0x154403c84911011 0x592764cb0f0aaa 0x159c48a4ef18422) (w 0x3c7e1798b449e23 0x154279cc19f1eb9 0x2782248c5e30922 0xabc3e1443b8876)))))) (q (q (q (q (q (w 0x1d0411285a70702 0x5da157caab0e86 0xde43e381550ff6 0x2aac3a18e49107e) (w 0x1fee76189d082ab 0x2b7a761cf111375 0x27dc188815982b2 0x41344f78995122a)) (q (w 0x3ed40398a3a9e23 0x14843c54f418ea2 0x380468f87490f17 0x1cc0a08c509ebb) (w 0x3d743a84f67865a 0x271a7aeca3b000e 0x2a0c24d89cb087e 0x181c01588930a42))) (q (q (w 0x33ec7b9c16702fe 0x1d4433182c902fe 0x12bc259848099f7 0x3dcc83c8e928967) (w 0x126c25984e10cc6 0x14841c88f67002a 0x33ec68f85f91a3e 0x547b38f5d17a6)) (q (w 0x97c82944b3865a 0x945728a250492 0x19540b245f9804e 0x1b4078800f0b0e) (w 0xe8c16482cf03aa 0x16b471c802714ee 0x161e1d190ad1e2e 0x18ec31e84b320bd)))) (q (q (q (w 0x4022259c7fb003a 0x1744856889911ae 0x1d2434a8bd302fe 0x1e400384611eba) (w 0x2c3c76485550aa2 0x7431d863d0966 0x137c5de44b38ff6 0x1d2c3a78d1f15cb)) (q (w 0x1fec00e84b30f3e 0x28ec0398c088967 0xc9c1cd80150ea2 0x3346208a249813) (w 0x41e425e800e944b 0x28ec3458a2500da 0x2c7c1cd87510d12 0xb22036c32702f6))) (q (q (w 0x1b6193806d0736 0x1fec259801d0c7a 0x5fc572802a963f 0xc9c3a88bed0592) (w 0x12cc58f839b1ade 0x12ce3fd801d0c7a 0x38043cf8f671eb9 0x2a0c458849a95cb)) (q (w 0xac449852109be 0x17b40b3817f0c0e 0x2fb416488b193e2 0xcb43a787510f3e) (w 0x27fc4fc8665002a 0x2e1445f8c06963f 0x2eec47a88f7112e 0x199458f83911302))))) (q (q (q (q (w 0x1fec4cb8ae513f2 0x27c44ff86a10bda 0x18f400a832d0966 0x28da572c01d0c76) (w 0x224c26c8a9916be 0x59c0bf86070056 0x28de33189f10bda 0x1d4458fcbed0592)) (q (w 0xcb4572839b1812 0x743fd863b0c7a 0x59c2c34ae58966 0x2eec47a88970c0e) (w 0x17e453b89810cc6 0x38043cf8f5d004e 0x17b43fd863b0c7a 0x27c400e89ff0d42))) (q (q (w 0x161e259899715ca 0x17e64de856113cd 0x18ec31e81dd1161 0x2fb44ff89f90cca) (w 0x77600e87fb0ea2 0x35ec3fec8690ff9 0x132c6da84e702ee 0x2a445c0864b0dca)) (q (w 0x22fc3dd86050c0e 0x23ec44b8b85114e 0x373c47a88f311ee 0x17b44b48d3905ee) (w 0x19944cb89f10d42 0x77485648b193f2 0xb320eec01d0c7a 0x59c2528a91a0f2)))) (q (q (q (w 0x225c45386070c96 0x26045dd88f511e6 0x1a842f681dd0722 0x27e4332899713e2) (w 0x161c45883190ff6 0x12cc4ff8ae5122e 0x18f42b981b90566 0x28dc54841dd803a)) (q (w 0xe4468f83a309b2 0x7743cf874f0e96 0x15cc2c388b10632 0x1fec159863d0372) (w 0x2b9448b801d13fe 0x1b458f41dd8966 0x7741cd83270ea2 0x1fec00e863d0966))) (q (q (w 0xd94150883c80db 0x157c4dd41dd876e 0x2552259c9e50747 0x161e5f8896f1636) (w 0x388401d83e3031d 0x1a842e88e82907b 0x2a646e848b18bda 0xbac1928731119e)) (q (w 0x16b42dd85bf107a 0x9401380150492 0x143c458483d8282 0x22fc4518a378dca) (w 0x1a8446888d715ba 0x25145d7898a9523 0x540368a9115cb 0x2c7e00e863b0c7a))))))) (q (q (q (q (q (q (w 0x15c4118d3f01f5 0xa84398824f11a2 0x42f44bd830506ca 0x2c7c5afc9911292) (w 0x5043a88663107a 0x18ec31e89cb1b42 0x20f603687fb003a 0x1d3a603c3bd1e3d)) (q (w 0x7441e8c098f3e 0x7744bf483d8ff6 0x7764ca878b1e52 0x25fc2f285ad1a89) (w 0x1d2451d8a570282 0x156425941dd83ba 0x1e7c3a58a3b01f2 0x2b7454c85d103ba))) (q (q (w 0x1cc446888cf15aa 0x26544a685ed060a 0x1fec00e863b13de 0x161a0eec83d00da) (w 0x2bb40c581e7064a 0x235c46788a31532 0x2b9435082350472 0x1d745628d1a8967)) (q (w 0x2b844118a991776 0x93c46888cf00c6 0x25ec18282a10e62 0x26444a489b7217a) (w 0x24f460389548e93 0x2a6451f8bf112de 0xc940408731119e 0x3e405d80b305d6)))) (q (q (q (w 0x1a8425983a50282 0x1e2c79485510e92 0x1b43fd8573000e 0x20f41b1863d002a) (w 0x20600e863b03ba 0x295c8598b1f0e91 0x204259c6631476 0xd8c03687fb0ae6)) (q (w 0x79a040c1dd107a 0x1fea3a4c239046a 0x2045f8c79f0e96 0xd8c0ee84b3003a) (w 0x1b43fd8573107a 0x7763a887fa8103 0x225c5c288bf146d 0x2e6a259c8f511ee))) (q (q (w 0x201440b819902d2 0x12c0ab824b0f5e 0x2bcc21e901d0696 0x2e143fb882315da) (w 0x2eec47a88f31052 0x253c4c083b70542 0x2732125c6a10bda 0xc140ac40818102)) (q (w 0x27bc4ca894d13ee 0x6840f34159a09a 0x2f4c58f81588f5f 0x6e4241806d0102) (w 0x198c00e863b0c7a 0x21bc4338d7a907b 0x13a445385150c96 0x299456f88d10996))))) (q (q (q (q (w 0xc14274cdf50e62 0x20f44c8894913da 0x15cc2e781dd0cc6 0x2045e98159209a) (w 0x6e431d848300da 0x250a41ec01d0c7a 0x185c4c44a379a46 0x185c5488bae8c2f)) (q (w 0x1fec41e8c088c2f 0x3ca44be483d803a 0x2a644588bbb0a42 0x235c4678add1146) (w 0x264c4a58baf11a2 0x543fd8b1f0cca 0x2045e98159209a 0x18f40dc848300da))) (q (q (w 0x22c600e863b107a 0x27b4182866509d1 0x173c45889911292 0x2f4c0ac904d0ae6) (w 0x18ec241806d0102 0x13a600e863d0372 0x2fc2458c551146d 0x185a51bc01d09d2)) (q (w 0xac26f88b10aa2 0x28dc331823d17da 0x2045e98159002a 0x6e431d848300da) (w 0x74274883d0c7a 0xea040c9cd138e 0x16ec2df8e211eda 0x543c681450bca)))) (q (q (q (w 0x1d41d141598666 0x1d4451d813f0176 0x5644f28333002a 0x138428c816e8747) (w 0xe7466884b7000e 0x36621d1c3a302df 0x373c003802b0762 0x43542e888931532)) (q (w 0x15542a8807508c2 0x17b40ac8f911376 0x1fec04083a313ee 0xe8e00e863d0c76) (w 0x4fc05d80751421 0xccc00a81dd1476 0x18ec3fd808102b2 0x2040b7801d0c7a))) (q (q (w 0x5be00e863b0ff6 0x5640eec5511421 0x18ec3fd8081000e 0x79a270c01d0c7a) (w 0xa3411d8a8304da 0x11842e886951126 0xccc00a8a110aa2 0x5bc27085ed02b2)) (q (w 0x18ec3fd80810746 0x2064e3801d0c7a 0x27320acccd51999 0x82471840818102) (w 0x9b6651894682df 0x417a1d1c55f121d 0x138604080070aa2 0xe8e60585670745)))))) (q (q (q (q (q (w 0x2de2274cee11285 0xc44398461789ce 0x378424a893f1522 0x9b42b389430aa2) (w 0x2bd2136c94d11fe 0x234456e85d10aa2 0x17b448a830b0e62 0x5d42658616907b)) (q (w 0x29fc75686e515e6 0x235c56e88bf1146 0x241230bc6a111a2 0x1cc45d7830b1bc2) (w 0x120c2e7883d0c2e 0x198c51d80db04da 0x1fec036808109c2 0x204466801d0c76))) (q (q (w 0x15446d38f6884db 0x13a6274883d8aaa 0x15542a88c2f21a9 0x3c44761878d1163) (w 0x11c251bc5ed0906 0x145421a886f10be 0x3ab43728af309ce 0x2b7445f88a3003e)) (q (w 0x185e46888d70c2e 0x24143c688b120bd 0x185c3988baf0616 0x198c0dc85cf146e) (w 0x1384136904d09d2 0x1b4040863d0906 0x13a600e863b0ff6 0x9b4274883d0745)))) (q (q (q (w 0x76a136c06d0102 0x3c32a816703a6 0x11742c68b5f0c1a 0x3e407a806f0896) (w 0x15542a88de11b4e 0x2b743318567136e 0x2444185873111a2 0x20421d8a3b1292)) (q (w 0x74270863b00da 0xf120e9c7fb04da 0x2b8c6978d7b10aa 0x384c5ba875b0996) (w 0x27b43028a650dce 0x2a640e98bd3209a 0x233c56e88a7117e 0xc2c39888d111ae))) (q (q (w 0x9b44f789491222 0x742b984e10cc6 0x265a0e9c08100da 0x37841b18f290496) (w 0x1c3c586450ea2 0x1b431e81b90c76 0x74c4f8801d13fe 0xec40ed424b8ff6)) (q (w 0x16b45dd87611302 0x265c2c4800f0966 0x369c037849508ba 0x417c2aa85511bc2) (w 0x18ec12586631476 0x1a8403680810ff6 0x74c4f8801d13fe 0x1bc00e8bf080df))))) (q (q (q (q (w 0x245c03785f88497 0x41e2136c08103a6 0x15647d08fc9096e 0x74003824b04da) (w 0x1d3a125c06f0ff6 0x30442c4426d94ae 0x155424a8da70966 0x15844de86a10aa2)) (q (w 0x1bc4f3824b0cc6 0x20448b806d0c76 0x74c4f8801d13fe 0x1be040905e803b) (w 0x1ba0e9c8691039 0x74040806d107a 0x1b66648470803b 0x4ca037d0790ab1))) (q (q (w 0x744e840818202 0x92e02e8486803b 0x1624841835707e1 0x3fc432d84bd0747) (w 0x16f439487730ede 0x2ca21e2c77d0d7a 0x37ac32082c903ca 0xf141eb8a530376)) (q (w 0x361c5d38ff10cb6 0x16f43be87d50ee6 0xe8a0ddc01d0d7a 0x28420f2c7710e52) (w 0x171c3b941bb8376 0x349a1e2c3e10747 0x1f7c015443b87be 0x1c2a881ba88e3)))) (q (q (q (w 0x12cc3ef8c4a8967 0x1af416d41bb8376 0x420c01d42db803a 0x1d9c5d38e390b12) (w 0xa46cb82030d7a 0xe9c35e8d3b030a 0xea0c2c01d05b6 0x426425e81e50746)) (q (w 0xa43b68ba70cb6 0x61600e81850d7a 0x1af4379822f16e1 0x61600e8185004a) (w 0x303c2c485c71575 0x61400e8bf9019a 0x1ca447541858376 0x32fc68488cf147e))) (q (q (w 0x6160dd8185003a 0x2fe425b8389031d 0x1af41eb82db0cb2 0x426401d418f803a) (w 0x1dfc1e281f50a3a 0x415c3b941e58d7a 0xf1467a865b1dfa 0x63c0f2877f0d7a)) (q (w 0x2d0400e8641030a 0x1ee25e807a830b 0x3f720c7cbe10ab1 0x16220f2c01d0efa) (w 0x19ac0c2418f831e 0x1624064902c830b 0xb6e817874283eb 0xe8e4bd85ed10ad)))))))) (q (q (q (q (q (q (q (w 0xe8c16d87291481 0x18dc68488d11556 0x6ec0fa85bd1fba 0x312c00e86830cc6) (w 0x361a0ddca11030a 0x1bec00e81bb0b7a 0x32b400741bb830a 0x12f401d83a387d2)) (q (w 0x28e42c685c7035a 0x7435e86870492 0x61462581bb019a 0x6ee0fa8a10835b) (w 0x28440facde90aa9 0x6ec2e2803b07be 0x179a0ddc01d078a 0x9c2259c5bd0286))) (q (q (w 0x6b425981bb07ae 0x1bfc37e8c4b0d0a 0x7435e81850df6 0x6b66148d08830b) (w 0x252c4f18db11371 0x413c85f82db0cd2 0x234455585511fd2 0x1c3be8185035a)) (q (w 0x6b600e87770df6 0x1bec003877d1779 0x6b600e81ad0377 0x12ce49e843912f9) (w 0x19a43018bc71295 0x318c25982db205e 0x32fc4688ae115ba 0x3f7424186371a12)))) (q (q (q (w 0x287468442db97a6 0x12ce4668fdd0c6e 0x137c03b8f050d2d 0x132e46682eb000e) (w 0xb6c270cb0f1199 0x6142b988d11556 0x132c68442db8a76 0x18dc16d87310966)) (q (w 0x28444e781851fba 0x12ce6fe8d2a85b7 0x7416d85bd035a 0x149c7ce44cb994e) (w 0x7416d84cb09d3 0x1b241f8877285b7 0x2842265c0370072 0x17e60d682db1856))) (q (q (w 0xb6c2fc85bd07e9 0x40820d6c01d035a 0x27ec4a5899306ee 0x2aac59b89ce85b7) (w 0x35422fccd0911a2 0x3b432782250d5e 0x19a47178799099e 0x2f4c6318f49169e)) (q (w 0x23444538aab15ba 0x273c2c284a51a12 0x1ca416d83450bf2 0x6b43bb81e50c6e) (w 0x740dd801d030a 0x2f4c21c89448377 0x6ea0f2c9c9139e 0x34aa0ddc01d0ece))))) (q (q (q (q (w 0xb6e00e8fdd0b7a 0x14ec0c2857303c9 0x234424181bb1856 0x79616d86371a12) (w 0x79450842db994e 0x79600e82db09d2 0x5fc0d742db89c2 0x1dcc705802b06ae)) (q (w 0x179c37e86f709aa 0x34c0668641028e 0x16246fe8b0f0b0a 0x6b400e82db0b7a) (w 0x28440d6c1e50376 0x16a42a08154835f 0x133c11280ed0702 0x6b60d68b4082ab))) (q (q (w 0x6bc0d684e90c81 0xc2445a41ad803a 0x6ee0c289c8835f 0x1e6434d83c5031d) (w 0x3284056855883cb 0xa2c0fa842b085e 0xec00e877f07be 0xd8c0fac5c50b8e)) (q (w 0x2aac0dd8b4f03ca 0x6145e98add0ba2 0x273c00e81ad0efe 0x740d6877f1856) (w 0x2c3c3948cba83cb 0x79416dc8d1119a 0x1dca0f2cc29003a 0xd8c0fa87990d36)))) (q (q (q (w 0x741eb877f169e 0x2b742e889cf1556 0x1dfc615818517a6 0x6b400e81e50376) (w 0x61600e8c2905b6 0x1dfc0c285bd0965 0x1dca0c2c01d035a 0x61450841bb8762)) (q (w 0x329c293899c83cb 0x6b40f285bd030a 0x2e9a0c2c9cd003a 0x137c2a841ad9896) (w 0x7d60898be083cb 0xb6e5ee883516a5 0xd5e36583df0ee5 0x63a21cceeb1199))) (q (q (w 0x31943488007006e 0x135650884b3830a 0x1a744bf8e411329 0x229c3a18bdf0c96) (w 0x3b8c82f44e19556 0x18f42c285010ba3 0x12cc6328691000e 0x61431d84d50a36)) (q (w 0x105420c84388967 0x10563d083e10e52 0x10a20ebc1d70935 0x4284146823d03aa) (w 0x3c0159083040e 0x44c06880c9096e 0x40b471c85891b5a 0x1c0eb90a083ab)))))) (q (q (q (q (q (w 0x194c32b800f0056 0x3440648ea9096e 0x38e42c48d770902 0x7560ea86d30076) (w 0x7520ebc28d0851 0x18ec25987a1082a 0x75600e81850c7a 0x162481681130921)) (q (w 0x7560c2863b03aa 0x6140ea86910cd5 0x40aa20aca1103ab 0x74c13c4419864e) (w 0x19cc1b3899483a7 0x10e63a087451d62 0x2b043a181551d59 0x2aac56e897f1d62))) (q (q (w 0x25fc4b78a310bda 0x26220aacaab0872 0x390474884cf055e 0x272c3398ac11d5a) (w 0x48405c415582aa 0xfb401d42af822e 0x10e21f6c2af1c42 0x2aac56e85ed02aa)) (q (w 0x8bc1d5415591a2 0x305401543ab94aa 0x3d9c1d582c902fe 0x1cc480482eb1426) (w 0x6e42b9872902aa 0x7540c2863b0c7a 0x7420a87810b9e 0x262c7db895c83ab)))) (q (q (q (w 0x743b281d48757 0x234464184e083ab 0xeaa248cbd3138e 0x75471984910e52) (w 0x10543c08185138e 0x23120eac9cf003a 0xdc81643ab8976 0x1dcc779902c882b)) (q (w 0x19aa248c01d03aa 0x12ce24885850ca6 0x12cc36c80352059 0x28440c284150922) (w 0x12461b2824e882b 0x41c42f28113031d 0x26741f844b38b12 0x12cc01b80390a36))) (q (q (w 0x1dcc0c2863b082a 0xfc600e81d50e52 0x5541e283df0075 0x1d2416444d58ae6) (w 0x2ba40158ae502fe 0xfb41578141028a 0x417c1758e89002a 0xfc44e384d50e62)) (q (w 0x173c31e81b90ee6 0x18ec0ea84150966 0x17421f6c01d030a 0x13fc2848691000e) (w 0x271a1f8c4b30da2 0x5562e7857302aa 0x2f4c7198c8f1391 0x138676c803a89ab))))) (q (q (q (q (w 0x229c0aa84d50da6 0x1a6c25981b911a2 0x1d240bf8d9e82ab 0xac369826104ba) (w 0x5140a08ae50076 0x1cc41758c851c42 0x135409d85e489ab 0x417c74480150e52)) (q (w 0x18f41f683f102aa 0x18ec0ea84150966 0x5564e7801d030a 0x25120eac5f51915) (w 0x5042f143eda052 0x105677c858487e3 0x1b62259c6d118b5 0x420a26ac037006a))) (q (q (w 0x161406484b71476 0x17e62c4902d1c72 0x3eea301c17f2159 0x17e45084617833e) (w 0x25741d9898a8bf3 0x17e40aa465792ea 0x6fe26781be8bf3 0x2a1a357c77b19a5)) (q (w 0x1004201824301fe 0x100632b834c81ff 0x17e40aa876507e9 0x1de41fa45f9803a) (w 0x55400e85f90caf 0x208c75c84008bf3 0x284c7ea873111a2 0x25141b2898a8803)))) (q (q (q (w 0x1544394840112ea 0xfd42c4877b017a 0x17e40aa801d20ba 0x271c34e89ca8803) (w 0x1b664e58e130da3 0x1bee4c982f912c9 0x17e4200905d1779 0x259c5ee89328803)) (q (w 0x195c20045f9932a 0x3d8a0aac01d02aa 0xa9c1b38e410766 0x5560aa89cc8803) (w 0x1bfe1ef83e10075 0x1622125c0630495 0xf123b6ce392086 0x45c2f443c589aa))) (q (q (w 0x1dbe3198fe289ab 0x26ba3c5c72102a9 0x254a3d0c9a70d56 0x119c4e847fb9dde) (w 0x215e7f0897288cf 0x162417181f50aa9 0x2a0c39288ae83eb 0x119c22a8b731126)) (q (w 0x267c4e789c91362 0x18d431981f5138e 0x3cfa42fc78b02aa 0x227c457486988aa) (w 0x1f5c19582b10e4a 0x1e2c42f89750d56 0x262a42fc1550c6a 0x1aac4ba885f1d9e))))))) (q (q (q (q (q (q (w 0x1e2c4e889c90cd2 0x5523c5c9c7139e 0x484216485f8ede 0x22c60a280b91c42) (w 0x190e4cf86431361 0xcac52987251162 0xb8a466c78f0036 0xc1c5c142e3828a)) (q (w 0x2514150836d133b 0xb8c49489b11216 0x4322171c5ed0c6a 0x2e42f48e210242) (w 0x18d400d8337028a 0x267a509c78f0c66 0x1f5431a88cd05c6 0xb8e4ba81550c66))) (q (q (w 0x370c5408e491bbd 0x19f456e88cd9556 0x2f74207846d1062 0x262c4ae845505b6) (w 0x267c2f689291362 0x217c319872505c6 0x25d40aa86350f16 0xc041508b8285b7)) (q (w 0xb8e494898b128a 0x2714207c56b1215 0x1c8431a87d7161e 0x25d40aa82db03ea) (w 0x7d60aa8633133e 0x45603b83310229 0x39444e381f5139d 0x2e320fac15510fe)))) (q (q (q (w 0x274216dcb77113a 0x5523c5c9cb04a6 0x4004793485f8e4a 0x28de4fb893312ce) (w 0x2906826869d13f9 0x282252ac0372135 0x280a52bca010d42 0xbbc4654a81a182)) (q (w 0x2a1e3c589ce9197 0x2a4617783071201 0x1a320fac1f5138d 0x2af44ae4abb8f06) (w 0x2af64c5892913a2 0x2aec77d89cb0e4a 0x3172572c15503ea 0x19945bb4af58cca))) (q (q (w 0x280c8268a36963f 0x2ca63c38afc946f 0x2b9442f8a37157a 0x217e0aa81f51576) (w 0x1d2c68f84d90b09 0x271a51bc7850e9e 0x55451b862f10be 0x4134289485f83ea)) (q (w 0x1e1c669866317a6 0x421251bc6df1fda 0x18be0aa862f10be 0x1d3c1ce8a6b0b09) (w 0xe9407b85e494d7 0x1d3c3a5823d14d6 0x7d442f862f0f0a 0x5560aa872102aa))))) (q (q (q (q (w 0x18be48e8b77127d 0x272242fc6651295 0x25144c589291772 0x262c3ee890a94d7) (w 0x1f764ba89b1138a 0x3c40038a3b21a9 0x5542aa85890aa2 0xcac39d415583ea)) (q (w 0x406255ec15503eb 0x2e0a209c4130fae 0x55439d4ae586da 0x144078807c9683) (w 0x2af63c88abc80fb 0x39b25a9c7911681 0x258478388b50786 0x25e44f58947125a))) (q (q (w 0xc8c19b841313d2 0x2af45a982eb066a 0x202c68e8bf28827 0x25d44ae898b06ce) (w 0x1c942c480bd13a2 0xc413d44138826 0x273c63a84128063 0x1ba637482228827)) (q (w 0x88a4a3c30300c2 0x104c54349798fee 0xd32209c721138e 0x24120e2cd85038a) (w 0x24a255ec2ed05e2 0x1e3c5a0499d933a 0x1e3c6fe4b418826 0x2d4c2b2899e96a7)))) (q (q (q (w 0xb8c4cf4b5f9216 0x2d7c198833916a6 0x26c42f6898b06ce 0x27d2171c4131682) (w 0xb8c4e34b5f8e42 0x2b9449442e392ea 0x25d42f6899f128a 0xcac19a8eb9138e)) (q (w 0x26c417183231bfa 0x104c3c78b4105d6 0x111c280848085c7 0x21fa191c3a90932) (w 0xb8e4e382e31ca2 0x5463785df0945 0x16142c483a91eee 0x2b963c98cee8827))) (q (q (w 0x273a5a0ce5d1381 0x37ac32f42e385c6 0xbdc47f4b79a14a 0xce439d4b83957a) (w 0x2e6e198873a971b 0xfd23eec7dd1289 0x144a5d3c2e30f06 0x3fec4e045138cca)) (q (w 0x2f7e1fa82e2975f 0x1a523eec3b70fb9 0x3aa41914bf189b2 0x1e147f183238b0a) (w 0x5541718ba717be 0x2e9e5e9883e85c7 0x7f23eec7dd1315 0x9ec2024bdf8082)))))) (q (q (q (q (q (w 0x10163518a2884f7 0x37c2603c3331d3d 0x131c6bd4445888a 0x302e39785769813) (w 0x4c246fc2b311bd 0x16f432b4131898e 0xd5e3bf83569823 0x231a5c1c3fd1705)) (q (w 0xc7c7b648c7868a 0xfbe2e183ee982b 0x2902614c2a12119 0xa342044a418c1e) (w 0xe8e36983a28813 0x742620c5f51ee1 0x177437741d187a6 0x316e3c88dfc8ddf))) (q (q (w 0x2b922eec5dd1da1 0x176c5b54a139426 0x12ce2598f5e96d7 0x1542512ca250055) (w 0xc0c7b04c5da0b6 0x290636f8a4098c7 0x2a5240ac7851029 0x3442594a95861e)) (q (w 0x12ce00a909e81a3 0x29fa4a3c377128d 0x2732645c67702ea 0x149c6294c8f85c6) (w 0x328e31a870e9943 0x31d44e88ebf1315 0x13742964cbf8e7a 0x333634e89b89993)))) (q (q (q (w 0x334617683031201 0x2742289c69d0a25 0x31ba3eec2b30fba 0x32c42e581230232) (w 0x3f8c66ac0150c72 0x1c843eb87dd19df 0x1f764ba8c8f0566 0x3f8c67ac3371b25)) (q (w 0x139c0364cfb9f1a 0x2bb457986e502a2 0x273c7f68663146e 0x2e1455588bf07da) (w 0x23dc2998531112e 0x1d640ac88f511e6 0x26c44e289cb0d42 0x33ec390897513a2))) (q (q (w 0x323c2d682b30fba 0x494618406d938e 0xcd41498c590b96 0x330c03641598f22) (w 0x2aac41181c480db 0x3b0464e84d311e6 0x26fc1b28ebf076e 0x71615089891382)) (q (w 0x2c621f6c2891945 0x139e3c786330a4e 0x1eaa3eec2eb17a1 0xd2c16087c702a6) (w 0x14cc29885431b0a 0x20a43fb8aab1046 0x169c64e88f511e6 0x3afc1db83650b4a))))) (q (q (q (q (w 0x7144e8898b139e 0x71615085cf0ae6 0x364c33187dd1251 0x2672273c4e718c2) (w 0x242c273899f18c2 0x139e1b682a10076 0x1fc14583d91bd1 0x2ec05c808b0076)) (q (w 0x33d431a801b1c42 0x1e4c5728145066e 0x1f7600b8e1c8177 0x139a4cec52718c2) (w 0xacc0e289b10176 0x16ec2de85ad0f16 0x323c03689cf0b7e 0x1d8c45e88f4838b))) (q (q (w 0x267c23383b708aa 0x26c459989d11316 0xe9407b86630d06 0x1d3c159874b047a) (w 0x1c9419d44e78f0a 0xda4485433b8e76 0x37447a8edd1052 0x272c4c586a10ebe)) (q (w 0x3d5c4d882a113a2 0xe9407b80f909ce 0x8f41b182b317ca 0x139e3c2874b0e9e) (w 0x1634240800b0e09 0x106c39d863916d6 0x10362dd85eb081a 0x22943b18d610db1)))) (q (q (q (w 0x174c21e846f1532 0x34a422a8bcd1126 0x267c4e584671392 0x13744d8840d13a2) (w 0xe745f884c309be 0x8f42738efb164e 0x1e143a5874f0cc6 0x16b42b982a1038a)) (q (w 0x323c03685bd0b76 0x18d45c6406d92ea 0x1b603689c6838b 0x3092206c0cb01f5) (w 0x330c0364335866a 0x273a20dc9cd00db 0x251221ec5ad197e 0xb8c390843d1576))) (q (q (w 0x24a46778f8c887b 0x374447a883317ba 0x16b44e8898b12ba 0x106c21e872105c6) (w 0x10f64e389750e4a 0x139e3b7879103e9 0x139c2e9cb29150d 0x106c4e389450e42)) (q (w 0x6da20dca11087a 0x9660f881ed04b2 0x257221ec2a71995 0xfb4392892917ba) (w 0x1e3c4e488330d82 0x3944331866911ea 0x273c01d8ec1193a 0x16fc2d689d11316))))))))) (q (q (q (q (q (q (q (q (w 0x139e17185bd0b76 0x29fc5c082750ff1 0x225c5c28a89156a 0x257447a881f054e) (w 0x1d8c4c589cb1392 0x27448268725118e 0x1e143a58e010cc6 0x16b44d884e71576)) (q (w 0x271c4a282e30b7a 0x1cec7028e1c84eb 0x25d2273c78f0a4e 0x1f54619427584ea) (w 0x1b04377843314a6 0x273c01d81bd0516 0x16fc2d6857313a2 0x2ca42de832b0f26))) (q (q (w 0x6f64e382e30b76 0x271a382d09312d5 0xb8c2de81bd0ba6 0x12ec2c781ac837b) (w 0xef41768978835b 0x1a6c65642e3853e 0x2b140248cce8b1f 0xb8c61e82d70eb6)) (q (w 0x338c14f83bd05da 0x23844198a990ac2 0x262c59a85ed11ce 0x31d44d889c7138a) (w 0x25144e7872113a2 0xb8c3c18e0285c7 0x2742171c72f0836 0x12f433045d3879e)))) (q (q (q (w 0xe8e369820f0746 0x40c43afc4bd1345 0x34c0ed80350b8e 0xe8c06a8d9c8edf) (w 0xfae1f5876e8747 0xb8c3b7c7210ba5 0x29ac6388f8c8f17 0x272428986d1133e)) (q (w 0x2f4c3ba89c71396 0x9b417189c51362 0x1cbc20d87750e96 0x23745c945138f16) (w 0x3e3466a83228f17 0x338a191c99f0c72 0x1a8419189291cae 0x272c4e3851313a2))) (q (q (w 0x26c44e2855d05c6 0x1eec20342e39316 0x20bc14f8d648647 0x144e493830112b6) (w 0x2dda3fcc0cd06c1 0x3c045208a1b113a 0x280c4fe896d1272 0x289240fc99b1412)) (q (w 0x22760bf8e850d12 0x60c11d903b1e79 0x1cd4164489d913a 0x22761c88e01113a) (w 0x28ec837903b14e1 0x38547d6835f019a 0x237610880090722 0x26da4bccb8b1411))))) (q (q (q (q (w 0x8e471849a39682 0xea512c4ef0306 0x3dea51bc3a307d6 0x382a535c6c1041e) (w 0xec069835f1bde 0x8445358f7b0d7e 0x29fe826876094e3 0x27d2543ca991b91)) (q (w 0xaac3d5481f903e 0x227455d88dc9513 0xdec13d489d9576 0x293c40e87bb025a) (w 0x1e94514803311da 0x2b1461e8b110d6e 0x21a13dc3bd0eb6 0x57417b81ff005a))) (q (q (w 0x1eac0ca82dd1aca 0x20cc1de871d0a62 0x11446fc415d8fca 0x59c0ae854f0fee) (w 0x379c164880f00ae 0x39241b187c70f86 0x21ec5558dc30e8a 0x19fc13d88f511e6)) (q (w 0x57612985ed0cfa 0xb746b282f7010d 0xef438e8533032e 0x9640b3860a832f) (w 0x3e343d5801508a2 0x65c3fb82ab0552 0x1d6c35b87d30fca 0x16c444b88331532)))) (q (q (q (w 0x267c47388e10b66 0x5745988b591dae 0x6e41978a0f0c6a 0x26c432289c5068a) (w 0x25741de89c70bda 0x4b41bd885282bb 0x28a43d28a4f11da 0x65e1de8c3d1622)) (q (w 0x1e94527855d0fd1 0x23e4555888f1c92 0x1ad435b819711e6 0x8472b82f50c26) (w 0x1c944ae815d1252 0x39442f6825314e2 0x106c44e8c75139e 0x271c4d882e30e5e))) (q (q (w 0x5764e8898b138a 0x29e41d881f31c29 0x181c44988a5150e 0x17d418e82c902ce) (w 0x2db20cbc6650722 0xef45f18dcf02ce 0x19940cb895d1d16 0xb8c55d83911396)) (q (w 0x27444c5872f0836 0x5744e485f508ce 0xef46714197938e 0x2bac4708a990eb6) (w 0x27242338197139e 0x271c4d889d102ba 0x576390898b138a 0xea0cbc787185d)))))) (q (q (q (q (q (w 0x162434380d3181e 0x18d40ac81ad0492 0x6b663584ee82b3 0x1cbc20d81971ca1) (w 0x7fe4e889c702ba 0x64461e86b516d1 0x227c47981c317f6 0xbbc0c988ad100e)) (q (w 0x56449481730142 0x106c392895d053e 0x17b44d883fd0e5e 0x2c9c4e786df138e) (w 0x27144e8815d03fe 0x267c67a8f8a8143 0x2844e486691662 0x2c9c4e789c71362))) (q (q (w 0x2864e2815d03fe 0x13bc0c186871491 0x29c40ac8a25001e 0x33d44cf415998da) (w 0x19a41af8b3100fa 0xb2c0ac89c9035a 0x31b41c2832b03a2 0x2c9c4e780a1128a)) (q (w 0x1cbc20d81ff0f22 0x27144e389b102ba 0x9b43a540a18e42 0x57626f846882b3) (w 0x264a0d6c23d075d 0x7464c889231f5e 0x303453f8c172175 0xbb45a241ff94fe)))) (q (q (q (w 0x9ee42f894c84db 0x255c4b38bb9123d 0x264a16ec93b12ca 0x264449f89231a22) (w 0xbb417a891c85c7 0x27b472b8930863b 0xa7c69a84868837 0x1994317860718fe)) (q (w 0x23d44148897011e 0x106c6e188f7117e 0xb745e981ff11e6 0x2c7c497408fa09a) (w 0xc74047448793de 0x23e82682dd03a2 0x2bc44c8848713d9 0x23d447b8b85117e))) (q (q (w 0x1d820e8d04d03fe 0x14c68368bef0df2 0x2552299c53f0579 0x14fe4b789211cae) (w 0x128424f84db0a59 0x16c614f89468abb 0x11962328c0d0eb9 0xffa2d9cb0d16c5)) (q (w 0x184e4df89ad08aa 0x25623b0c29f1acd 0x26943d089251cae 0x1c3412e82948f43) (w 0x336c1af47a58e2e 0x1fa60d281ee8fcb 0x6dc0f7480f8512 0x25ac0c98f9290a7))))) (q (q (q (q (w 0x1a6242fc9f3126e 0x254243dc027004a 0x22764a489531daa 0x1d2c79484dd0bc1) (w 0x1d7a452c7850e9e 0x3a3afc035006e 0x1d7c0698a6103b6 0x25b438289628ebf)) (q (w 0x23760698f1c8e0b 0x100a476d04d1635 0x40f44c84947820a 0x14a62948c0c944b) (w 0x292648882531229 0x174a53fc29f1d2d 0x2132543c0a1114a 0x1e140ac4abb8f26))) (q (q (w 0x2bce05085d315d7 0x27244e58d29133d 0x7fa586c9b1112e 0x27443928b0d11ea) (w 0x7fe54385ad15e6 0x22c63c983371161 0x174a543c337201d 0x2840ff8793185e)) (q (w 0xa0e1418a4483ff 0x1b413a81bd1289 0x28439781ff00db 0x7fe643800e837b) (w 0x806530820b0402 0x9d62f38b510b11 0x2ac2579c25b0e29 0x29840488127026e)))) (q (q (q (w 0x25142d8890a826f 0x237405045b19316 0x2c660d68358961b 0x2c3401d851f04e9) (w 0x6f43c78635171a 0xcbc39d42758142 0x7ac0668a9e961b 0x984642836106b2)) (q (w 0x1b5254fc0350072 0x1b56066802b035a 0x2a7c1f68c330b12 0x6479182890c6a) (w 0x2843c78635171a 0x1a5a58dc1bd04ea 0x30cc0f5823b0492 0x2c6c6d28f7907da))) (q (q (w 0x2e3400c87251e46 0xd4050878f0c6a 0x2c6e0de82750512 0x67c0bf8a6103fd) (w 0x2c6c19781ef03e2 0x2e3400c82750512 0x2840de878f0c6a 0xd841078d3283ff)) (q (w 0xfb461986d51562 0x1e3c1448635153e 0x16c44e742759e46 0xec44e889b112ba) (w 0x16fc01d801904ea 0x18d45c681ff0b76 0x284791878f0e4a 0x1e3c31a8b0d037a))))))) (q (q (q (q (q (q (w 0x1b720ffc1bd0142 0x178213ac0370ebe 0x16c601d83ed8a3e 0xa54115823506b1) (w 0x26b42b28918852b 0x1e844c346d5937e 0x18fe23e863e8dbb 0x311c537800d0076)) (q (w 0xddc18e87608f43 0x266c4b689531272 0x1d864fa89c1135e 0x21a44498a83115d) (w 0x2a7e36e89b1130f 0x1782444c23b1111 0x237401d4ab18f1e 0x6f48298ab10a3e))) (q (q (w 0x21dc00748dd8142 0x58c0d94b1b995a 0xa143878269035a 0x8042c480cd0056) (w 0x14943928f230f1e 0x37520b1c0a11562 0x21dc343800f0312 0x1d6a0c4c0350072)) (q (w 0x23d44738a2f0ff6 0xb8e22a8fbd05c6 0x257459286dd1362 0x96c38784558cc6) (w 0x184c3b081630762 0x3c8c1a2878f0e4a 0x23740ff81bd0142 0x1fee44b886882c7)))) (q (q (q (w 0x24fc4c98d1112ad 0x161243bc9911246 0x9a40d9800d0982 0x2c6c39280390402) (w 0x2ac438485251f4e 0x7fc0de80a114c2 0x58c46e803908fe 0xec422a8f528e13)) (q (w 0x252a22ac3e30ec2 0x19f418e8ac510c2 0x21dc47a867f0cd2 0x1b744d887fb05c6) (w 0x115437e895d0cb6 0xf8c12f86130ec2 0x1e3c0b187090762 0x6f40508f23068a))) (q (q (w 0x312a0b1c8dd03fe 0x34cc58c42e38ff2 0x83c171865a88ab 0x11943fd88f485c7) (w 0x184c3b086dd1362 0x3c8c1a282e30e4a 0x23740ff81bd0142 0x1a4a37ec1630b5a)) (q (w 0x3e43f24709841e 0x23940598c2100fe 0x1fe660c875c80ff 0xcec03f8e3106c6) (w 0x1c5438785db0cc6 0x184c2d6801b0f1e 0x1fe1a280a11e46 0x6263ea84690311))))) (q (q (q (q (w 0x62436e88691361 0x198c3a183631c62 0x6263b0803908fe 0x26dc4c485131285) (w 0x196c3fd86dc88d3 0x20cc555818908d2 0x1d7447a88f3112e 0x97c309876100fe)) (q (w 0xec41f1825b04c6 0xd140b185ad0dfa 0x7fc0de80a11e46 0x2a7c3b0407f91ba) (w 0x1a6c36087250c26 0x284791834500fe 0x1fe46e81ff037a 0x33406a84ef20dd))) (q (q (w 0x11920b1c35b06b2 0x27420c4c8bd11ea 0x1c9446e8a6b1d16 0x1fe0de81ff00fe) (w 0xec28f8b250e19 0x18fa0ffd0530ebe 0x1a5c234cc87095e 0x147c38a870d0522)) (q (w 0x7fc0488c030076 0x2b94392905314c2 0x7fe0508f230f1e 0x2a1a289c7d504e1) (w 0xaa2edca130b7e 0x179c23e81430a1a 0x1e3c8128007190e 0xa4234447d8a3e)))) (q (q (q (w 0x269c688892488d3 0x186a286c9a512b2 0x11f469987a108d2 0x29840488c030076) (w 0x1c9428985db20a6 0x1fc630801b03fe 0x7fe0de80a11e46 0x1fec234c50d1281)) (q (w 0xec28285848a1b 0x2840ff905304ea 0x22a4334864c83ff 0x21a213acbd30a1a) (w 0x11a44e489c70b66 0x144e35589c68a1b 0x62c2d9c1f304d1 0x2724289850d04ea))) (q (q (w 0x1b5414582e313a2 0x2ec79187251362 0x2846308039006a 0x9d60de807f03fe) (w 0x2744171c98708d1 0x26c413a869b0d82 0x2ec63086d50e4a 0x1fc0ff8039006a)) (q (w 0x2ee0de80a11e46 0x16ec38a84170bcd 0x144c4e441ff8a3e 0x7fa13ac9d105c6) (w 0x9d435f8b2508fa 0x184c01d90531362 0xf541e883d318c2 0x3c8c1a2878f0176)))))) (q (q (q (q (q (w 0x2ee03f81bd0142 0x28d4216814500f9 0x18d400d4275870a 0x13ba171cae51162) (w 0xb8c03e835f18c2 0xcac165827507a2 0x1fc05d8c6d070a 0x1b405081bd0f1e)) (q (w 0x1d7a03fc0a10e5e 0x148440440bb8b7e 0x1e143a783951e52 0x9d682988a4837b) (w 0x18e45c690530825 0xf3c14d42e38142 0xb8c209c979079f 0xd1403f80a104ea))) (q (q (w 0x34c09b42758e4a 0x178a09bc1bd0b7e 0x2d442f142e39e96 0x16ec28d82e306b6) (w 0x9d439281370076 0x2eba09bc0a100fe 0xc741fb408f811e 0x266c4b689531272)) (q (w 0xd8c331808f13ea 0x1d2c0ac8c710b5a 0x1fc3c288a50e9e 0x3882047c7250142) (w 0x2e3419c8e1d0bbe 0x104c13ac639002a 0xd1403f80a1011e 0x4dc01a80390e4a)))) (q (q (q (w 0x4de0de85d2811f 0x23e050807f011e 0x26644a8878b126d 0x25320dec9f31402) (w 0x1d0c51283770c5e 0x23cc47b8aab117e 0x38cc82681bd0eb6 0xfe401c8274837b)) (q (w 0x9d600a8339055e 0xc7414f81931695 0x25ac4a8893714ae 0xb8e4f98a091332) (w 0x4de03f81370141 0xd1457583cf05c5 0x1c9409b82750762 0xf3e050807f011e))) (q (q (w 0x1d2c794835314d9 0xa6a1a9c7850e9e 0xf3c1a982e3037a 0xec4392813704ea) (w 0xd1403f80a1011e 0x4de29487f8811f 0x40ec1fc85bf0491 0x1e142e941bd9fe2)) (q (w 0x1fc31c832f0e76 0x286a13ac08f0142 0x25ac4fd88ed170e 0x28245008999126e) (w 0x17d4326429b93e6 0x2c2c03d800e85c7 0x1d6a1a9c4b71c46 0x321c54c800f0b1e))))) (q (q (q (q (w 0x4dc3a185ad11c2 0x1c2482941378a52 0x1a6c656800f1c72 0x266c49c85ed05b6) (w 0x198c09b89f51406 0x1c1425b8e2306a6 0x23b4512413792f2 0x31f44708a99103e)) (q (w 0xe343828979026e 0x58c1b183911c16 0x1c9413a808f0142 0xfe412f8660826f) (w 0x58e25b8e5f1b4a 0x1a64012816f1111 0x2bac0de81631c16 0xe443a741638142))) (q (q (w 0x24ca0dec78502df 0x22fc24382531cae 0x372451288f70836 0xa6c40f8705209a) (w 0x4dc1d88163037a 0x28404782750e4a 0xec3608714811f 0x2cca09bc63303be)) (q (w 0x4dc0b1c33b0162 0x2ec5a985bb1c3a 0x18cc3c7873b0a4e 0x2ee050807f011e) (w 0x4de6d28af307f1 0x149c05d8b530b7e 0x23c319878f0e4a 0x115205dc0a100fe)))) (q (q (q (w 0xec38a871704c2 0x38740b1863303be 0x149c5a985bb0b7e 0x18cc3c7873b1e46) (w 0x2ec050807f011e 0x4dc2df84d48177 0x139c2dd8b52826f 0x149c39281370176)) (q (w 0x1fc047878f0c66 0x292448c408f8142 0x23c0cb85d28177 0xcd457287dc826f) (w 0x146c2f041638f26 0x16ec62d41bd8b76 0x4dc67a8633133a 0x1b4050807f011e))) (q (q (w 0x35aa036c0a10e5e 0x327c1ac8361046a 0x23e3c781c480ff 0x28631c83391d39) (w 0xb7209bc72100d9 0x8141af41df9c22 0x9d60138c6684bf 0x250c4a58d291281)) (q (w 0x1a1c32d429b929a 0x1c8c09b42db8412 0x26641de896a85bb 0xd4e36786608677) (w 0x25ea1c6cbeb0aa1 0x1ac2ab43cfa19a 0xfde6d1858880d7 0x52a209c69d17ed)))))))) (q (q (q (q (q (q (w 0x198c75644178a96 0x11565b3855c8837 0x100a20bc4171c41 0x69c3124469825a) (w 0x121e7b4855088fb 0x253c18e88e91191 0x281226ac969140a 0x3f72273c9f90cd2)) (q (w 0x232c4a7450d8e42 0x281449a898112d2 0x14a63bb8c2a8a27 0xa3421481cf047d) (w 0x265c2008968839f 0x24da11fca051302 0x41422a5c9511abe 0x2fb45c4458f8e42))) (q (q (w 0x10b485584308bb7 0x82c1f383588bbf 0x1dec1fa46138076 0xa3c0bf81f08c37) (w 0x143432b89ce8c5f 0x184c007463f8b1e 0xebc01584af0d3b 0x393485344af990e)) (q (w 0xddc162829f0cde 0x262c4a28a2f166a 0x1cc44688aab15c2 0x12bc10b8a1512ba) (w 0x3542e7853b0ae6 0x1ca431f8657019a 0x14342c4858501a6 0x25c210bc9c90b1e)))) (q (q (q (w 0x147c26084b907d2 0x16143be8f9d0a4a 0x302a162c58901a6 0x14341628217161e) (w 0x43542a842178b1e 0xb162c785851a02 0x85e39089cd042e 0x16141eb848d0aa1)) (q (w 0x163c10b82c50f02 0x371c77342178a1a 0x10044b142c586de 0x10064c889f312f6) (w 0x432a246d065069d 0xb6c12444af8d16 0x63e7f2818e8973 0x12dc0648c4b2105))) (q (q (w 0x18fe71c85850b12 0x28e436ac3a30075 0x2f8468046dd842e 0x163c2c285890dba) (w 0x12dc29585891496 0x143451c858f0b0a 0x12e40c7450d842e 0x85c28686bd0c7e)) (q (w 0x1b4c3b9418f8b1e 0x388c34e421787be 0x39c456b84c11e52 0x1a442e385c5031e) (w 0x1d4456b8f288973 0x39d225cc4b9031e 0x1cc44688add17a6 0x12e47198729142a))))) (q (q (q (q (w 0x108c71044b98e4e 0x39c4007450d883a 0x17142e38f2b0c26 0x2b5c0c7452b831e) (w 0x14ac06a835a8b1f 0xfa425c858f1e56 0x14ae39090688973 0x171c2e2803b0972)) (q (w 0x3fbc4f944b998ba 0x59c56e860a8b1f 0x1c845de460b91a2 0x1b7670586128d3b) (w 0x12e639084b91399 0x28044a6836d12fd 0x1cc43318a5c8dfb 0x186c7948a150ea2))) (q (q (w 0x2cbc394844b15ae 0x3f423afc18f0aa2 0x38cc5978cbb0c16 0x182c62988f08c17) (w 0x1c9c3af8691000e 0x81401c85010e52 0x112c80290cf179e 0x3aa40c787210aa2)) (q (w 0x12e65ea84b90b0a 0x12e2100c2011b75 0xccc60e44b98a56 0x154425c905a8a57) (w 0x51c05585548973 0x178c250878101de 0xdc28d85010bc2 0x1a442a88bcf000e)))) (q (q (q (w 0x16f42c486570b0a 0x428a0a3c18f0972 0x944628699097a 0x80c31644b9804e) (w 0xe8c06b460b801e 0x144c4ff462d806a 0x1ae03588f08a27 0x28ec3a587692145)) (q (w 0x11742e385c52166 0x1544478818f028e 0xe8c785475f8e42 0x22641758b1c8ec3) (w 0xec0cf8ead03ce 0x3ab23b4c00f138e 0x260450289f11e36 0x8dc3b48777929e))) (q (q (w 0x125431e86630476 0x1d842e385c5000e 0x112c22e87270ebe 0x42cc0158721028e) (w 0x12560c7855108c2 0x2b745558ead0b1d 0x426465d866311a2 0x5401d87290a26)) (q (w 0xac24a876988aa 0x171c2e284612166 0x63c393875f0ec2 0x1c840a385510896) (w 0x12bc06b44959cf2 0x42cc1fb40d78056 0x63c230814701ae 0x35e24a85890aa2)))))) (q (q (q (q (q (w 0x32451d87652105 0x51c1fa858901ae 0x154424a846108ba 0x5543b440d7831e) (w 0x1c9c22581470daa 0xac39080d7092a 0x63c2a884612166 0x106c69d43f79cf2)) (q (w 0x3ad41b68f088837 0x17b45348609049e 0x234456e8cb91d72 0x342c65d88d71146) (w 0x2aac2c7841b0d36 0x144c65d88d115ba 0x42cc22a802b002a 0x11560aa84610896))) (q (q (w 0x27fc50286730eed 0x1c9c39084548a27 0x1ca406b83eb092a 0x154422e83f7001e) (w 0x1c844788147031e 0x3c540a3849518ca 0x387206bc72111e2 0x3442c443f7802a)) (q (w 0x11563b38e0081a3 0xb3c0a4842f1729 0x1dc47048b0f0c16 0x8f411d84b90ece) (w 0x422c3948699046e 0x171439086d3001e 0x118406b84550b8e 0x51c0c7855108ba)))) (q (q (q (w 0x103451d44559e16 0x29dc68f8f15029a 0x2e5a0a6c0710d5e 0x1974206c23d0476) (w 0x1542c180cb0056 0x1b4c3948f15192e 0x171c22a80710076 0x154423081470b8a)) (q (w 0xd0a065c0d7031e 0x1ca416782cb02f6 0x2c3c51d800f00f2 0x1c8430d8a771a3e) (w 0x8ec1aa858888ab 0x1b4c007908b0d32 0x115463280350746 0x51c0c7845d08c2))) (q (q (w 0x51c632803a86ab 0x154406b80cb06aa 0x3f4474a88f088ab 0x3c77b820702fa) (w 0x11740a3835508aa 0x32c39380d708c2 0xd56390818f0aa2 0x536004876d0299)) (q (w 0x534068840d0d31 0x35c1aa81470196 0x32e0c7855108c2 0xd436984b90c59) (w 0x1bac37e90a681a3 0x1a6c3298ba504d6 0x2b8445f858f0836 0x234446b8add1556))))) (q (q (w 0x285405c8731067a 0x1ca402b8da71d72 0x46c20a85850aaa 0x178c28787210a26) (w 0x44c2f28781074e 0x51c51c83eb0b12 0x124c06585bd0cae 0x3c08987270bc6)) (w 0x3442a8844b0076 0x63c32b8a391c72 0x51c06585bd0b12 0x1af))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,129758010237125),(14,1144050660432199899),(16,563006582632587305),(17,224855228514332),(24,11216124843407670870056),(25,222656339492894),(38,126033542186047456325828627),(39,106663500767381),(41,594281949503743001960624095282),(45,22971509232241996432949276),(47,93091900048575593386844185),(53,1117015867185987731),(54,1144051209986597076),(55,986405429940093114),(61,129758144454851),(62,116558635663509),(63,41875509622990523065143046703037104294),(64,10625756950164750401559),(71,1121528813467279513),(78,5152311464786228860986334154571889),(80,9187383869000824176793),(84,1116985074618114085),(93,9298240003514221715480),(101,1148549861408989397),(104,5172638443255195922759072045293714),(107,9408920461913259147410),(110,1080956278068961333),(115,53175285961242823747539360430483111965),(127,29231214808626033813761762493379106538569716686866),(130,210015244001311),(131,1270064574820999191),(138,75263491403740715653734536),(152,1486240109874995269),(155,136904634491092),(163,1148549862080078037),(168,195720317820963),(170,1049465171914481850),(172,140754468823227),(173,1603398571909218325),(174,130306356609221),(177,616564265748172723577484288193),(180,1342130966160039973),(181,959373384130699413),(183,140754468430005),(192,633893007081312119729664778392),(194,1117025214377279707),(196,579425458704555259093221883972),(199,140202431127752),(200,1612358492499599401),(203,139104932602043),(214,9298226471827102138524),(215,11363757365882918445097),(216,14295457939),(221,1153061708313116735),(222,1153045214363508937),(223,195719647174733),(226,1153058409979125913),(228,10920972421984172711944),(231,4787126568747871563520468321624224),(232,4868357730335105457028974793965638),(233,12212032834112997130280),(234,13355951675504417628234),(235,58337681405931763935813792),(237,1058450378587398298),(238,16644833476),(239,4868357718849941226801324188590134),(240,123159531028601),(241,7822239208911122407465),(242,15906545869),(250,1153058409375342773),(254,6369414459848786694579663816376346),(255,5192893617573409751573961408782527),(256,9408839397118288814255),(265,8707921659766498492578),(267,9445881512851785916591),(270,1342132618984276011),(273,126941897095516477280682037),(287,623996740285035259456761200666),(290,4612231016109069262903),(291,115463336817676664395079716),(292,1058467972921122988),(293,382843905034723349),(295,4464382312605236477972),(296,13208364209366475874383),(297,69827377897575),(300,574473698252265855907775398024),(303,846779545894019226),(310,11437274093764252966934),(311,34155032438498081972142108),(312,8670956115125022998715),(314,1135019818925662388),(317,1080992565509857332),(321,77378779596215884843425952),(330,7084405511049885106344),(332,131954281685163),(333,107603253436816251594113076),(334,195724143591492),(343,860288694569083016),(344,1878102211830980715),(354,37783101119885884667658285),(365,1085498367852109997),(366,16711901396),(369,13355938164705535516714),(372,9445818463006825767088),(398,810740296265965623),(401,15975173135896869732384),(410,1153058407294967977),(413,9298023804342151118911),(419,1603350193397997645),(420,732940295017623062850151153688),(425,1058472919582498986),(427,1148550411030372527),(436,93090424349585941761245209),(437,12765570287955625025562),(439,1711436585461309485),(448,22971952030670855738851356),(454,140754468692181),(462,139101912703165),(465,1148547112294113455),(468,14228742341),(469,76171182144862937220243660),(482,633902377990606257510164209823),(486,29017651170518961222033452),(487,93095774477393747963609190),(498,113262516986039),(499,140201558532283),(501,9408897943914652590239),(502,1153054010859307215),(503,9408852888124015198361),(504,1013431975908974745),(505,1144019871287689398),(506,140754468716763),(507,70126183976784384207691929),(509,1144028117624897718),(511,623991299749885082857206480954),(512,623991300118846993624669667354),(514,14462756321575989264414),(516,7121258459103539544200),(517,8707732500335073534116),(519,10201342025),(520,13422764117),(521,37783101313565410609201212),(523,554661519984123328860427329672),(524,918840439003750548),(540,14020606465495427686492),(541,9408924951216685138086),(542,4685914399168258334775),(543,1612398076529352807),(544,126034132625999394608021571),(546,119860593516741),(550,195717969240100),(553,229253677752355),(562,115461049885357061880930398),(563,139653681111143),(564,96717644530288698296041501),(568,117111680049324),(573,13624737991),(574,8781695141206178521257),(578,208915598319661),(579,128657559036058),(582,52177918696914427649436388845980712978),(584,36572404385815282674188308),(595,1085491219013312672),(599,139103993028781),(601,554657892357997149697965473940),(610,1603328202158407701),(613,633902378027445689815859151030),(618,343045835818848612046422751286439121928212),(624,9445746397715065479342),(627,1135043461243666541),(628,1148550411231912137),(630,7707630123939681408462028938928172),(631,11476992165),(634,31132348864494847419252744),(637,1044948926493917320),(646,77680605204732772097400968),(660,1148557009375420629),(661,7416460405278793474198),(664,945858734049574475075058393182),(665,93090424430650735255265330),(666,218259165700130),(668,4464575970687882510377),(671,475425196851569623211933753402),(677,76168968220261088685293666),(678,77380144799411770624581785),(686,72544109475047531433476232),(696,1720444884026613839),(699,16644636824),(707,14094177265709348806766),(709,475425196851384959683219046450),(720,1711436583582212125),(724,29017651170518961221894172),(728,9445818456959444435102),(729,8781505959783715618859),(732,1013423178809458849),(744,74961223172453498382483625),(745,139654890127590),(746,1744965),(749,72544293987516567415898292),(750,596759038692803510105420464289),(751,5192920838652308857113610638590108),(764,767595366990482119991082410043),(765,16710942774),(769,846777347407716521),(777,9408767322481753350302),(779,815247751231381667),(782,76473265913203121821540508),(787,139104932995308),(791,72846340749793457857699976),(799,8892402629446834282655),(801,14228717720),(804,1720444883556851791),(808,12483723315),(811,1148557008301703387),(821,129758010237141),(829,1711436585461260333),(832,1153045213960863901),(838,140754468872373),(840,138554573168874),(841,1071985916682657962),(846,140202766532789),(856,1751970081485447198),(872,131956831281259),(875,195720250826797),(876,1630435021939368010),(878,77076621977828118691602590),(881,792358093870198121375482757176),(884,2576175524320915724159657292742676),(887,72846451614928575923609761),(888,8892407134146174632096),(889,1139541563380416668),(892,7084387493899240202298),(893,8633941017688204460089),(895,140201558548671),(896,1085497817425494176),(898,9372081028507381448758),(900,1071985916682657967),(911,237501088940082),(932,6973698017312745242760),(949,117110471901339),(951,138555177173222),(972,15385584476995955048555),(973,954862088324022309),(977,213859441066002),(978,633898146602654634422681567400),(979,216058464321554),(980,26374594578),(981,218257487577106),(982,220456510832658),(983,55617340003330373889319048),(984,220457182003228),(985,224855362748446),(986,544994935116857380),(987,572015983461122086),(988,3481897),(989,3547457),(990,1459212463790161989),(992,3252489),(993,213310356422684),(994,8301904129062719357064),(995,217708402933788),(996,13135135721761327120452),(997,222656205258780),(998,119988027662287466500734994),(999,213860246470686),(1000,9445602264933326889115),(1001,217708537167902),(1003,1144037462735388731),(1004,72844901930781155104465056),(1005,233103042428978),(1007,14295670941),(1008,3252501),(1010,103366643802266),(1012,70124486763723117825433736),(1013,3186971),(1014,3219739),(1018,1080967826297438376),(1019,231453774987314),(1020,4686036004055584063548),(1022,2711845),(1023,3350821),(1025,3252519),(1028,9445746390017544257688),(1029,1711436584052072507),(1030,3547433),(1031,72846340749794557503545480),(1032,3219755),(1034,9335174021313602199704),(1040,3383643),(1041,3416379),(1043,8670956120073295003800),(1044,3449141),(1045,11363640238757300838436),(1046,3547445),(1047,7822239234750920949799),(1049,3449143),(1050,2941239),(1052,107605761626473150496022564),(1053,3416411),(1054,1053962723623600280),(1055,229254751731762),(1056,122608164495519),(1057,37479504601416623416770588),(1059,1013431975708008608),(1060,8670888555083097137327),(1061,14315177848892333588552),(1062,1153045214564720793),(1065,4706088536082561923127191480320136),(1066,3219787),(1067,7822257256847622438975),(1069,229256563843149),(1070,3252549),(1071,628949710917721055763960397918),(1072,69787045954238449462639976368631619628),(1073,13909408017268712341533),(1075,3187019),(1077,77379554490082916790968494),(1082,1058468521871622306),(1084,3416405),(1085,138554573168797),(1086,59152836550375828698353982977071194140),(1087,2039934),(1088,1387144423317872681),(1089,1058466323251159240),(1091,191869879681052),(1093,8892402629445357707420),(1094,38387453493361539474391072),(1095,3514721),(1096,4685896365526550503446),(1098,15532644931812305838116),(1099,3449189),(1102,9372081028507381432372),(1104,15532653962653879164969),(1105,3481959),(1107,3416427),(1109,13624737989),(1110,126034132639500296744484900),(1111,13208922725544896036974),(1113,37480832969676653955743772),(1114,11363757331797856657449),(1116,940872212773681076105990701121),(1117,959372836052836505),(1118,1896144101419352132),(1119,3481969),(1120,819738703185780789),(1121,227055728476210),(1122,9298240007917838893258),(1123,1144019870682701883),(1124,37782916629923850497703956),(1126,567650141205481648209889702846793349783593),(1129,563016481458847800),(1130,1071986469458288813),(1135,1116998272918429749),(1137,14295851208),(1141,93700237387201062685179960),(1143,594281949503797045160649211972),(1144,16644833432),(1187,945882908765365463143800045599),(1199,136903828127798),(1233,9372081028507381694548),(1285,112161730027669),(1286,7121262960503405092949),(1287,8892389092256921264297),(1288,16644833492),(1290,864791196093849657),(1291,15034024057),(1292,864791195288543289),(1294,117111143178393),(1295,6752269527285920612488),(1296,15704498285),(1297,544989436484976690),(1299,38388006945207401260163094),(1300,215509513912350),(1301,2877989338365145890834),(1302,986402131136774339),(1303,1711436585125814325),(1304,1711436585461358645),(1305,1720444884026351671),(1307,1148547112294269115),(1308,140203504918735),(1309,139104127639708),(1310,195724143591522),(1311,3383607),(1312,1144042955796766823),(1313,563009331411722281),(1314,77378779596215884910551200),(1315,2804202360970796040210),(1316,8855473066866287550488),(1318,167680623869980),(1319,216059135492124),(1320,2878034374362090684444),(1321,112163139592373),(1322,1144046262788341919),(1324,93695551328666912121307177),(1325,3984938122718229372978),(1327,869298094726176922),(1329,986391685037809818),(1330,4464621033075992297528),(1331,3088741),(1335,130305752391836),(1336,8892389109849510027427),(1337,1076469725167837367),(1338,855787295844212909),(1339,139104060276917),(1340,1630365194897940522),(1341,1071985917487964323),(1342,102266795630643),(1343,11363577188362450542617),(1344,9372026955621683495024),(1345,3383655),(1346,11363757331797856657444),(1347,75263934175138629668774024),(1348,1787965339641208866),(1349,140204713017537),(1350,104466155413658),(1351,195719982514212),(1352,819738698890780713),(1353,1711436584387829820),(1354,4464621033075992174633),(1355,544996034964029478),(1356,3383679),(1357,3137913),(1358,4686017992406457630776),(1360,4464364296557258113044),(1361,869298094726373546),(1362,77380144655277889508679840),(1363,9445818456959444656288),(1364,1148524020402397338),(1365,3416445),(1366,3121529),(1367,14295867587),(1369,4464607518428148195369),(1370,4685981960860928294960),(1371,1139515171880214682),(1372,77380144655278989221634208),(1373,1121520017173127321),(1374,864774695164502069),(1375,1067456478330593434),(1376,1603350194404778020),(1377,1711436584387567645),(1378,210015244378174),(1379,9371950397727291392174),(1380,122608030015637),(1381,3088705),(1382,896282853212880934),(1383,25703686200),(1384,572023680512041015),(1385,102815746965567),(1386,3449209),(1387,14295867593),(1388,197370860912702),(1389,139104396091548),(1390,3416421),(1391,572023680512278584),(1392,3416373),(1393,210015244394575),(1394,1121523865665151129),(1395,1612398075388420194),(1396,113262516822174),(1398,1612358493171146790),(1399,196819494158374),(1400,196819964190790),(1402,4685981960308353646633),(1403,37782326334113491792052260),(1404,3137893),(1405,1720444883556876367),(1406,140754468479157),(1407,11363446581224343371796),(1408,8634080649623792820410),(1409,11585118262331840045082),(1410,869297544769216676),(1411,1711436585461309493),(1412,1711436585461358651),(1414,1153058409375244457),(1415,14295670937),(1416,1720444882952658999),(1417,3137917),(1418,4686036005156035461182),(1419,27918278712),(1424,8301904120816382165128),(1425,77380661380308926490812592),(1427,16980517057),(1428,139104932602037),(1429,945824577541351404649922805790),(1430,196271215050844),(1433,1153054010859135136),(1434,1711436584052072501),(1435,208915598762076),(1436,945863568387721800245870182461),(1437,11363739320698083385380),(1438,11806208973589176557600),(1439,11363460092572981239833),(1441,1711436585058705461),(1443,71938096854073946102120617),(1444,195720653922372),(1445,38387453335714659312222246),(1446,38387453349225458194333734),(1447,208915598762044),(1448,105563922063512),(1450,139100771754093),(1451,14295400517),(1453,93694149362606511313272854),(1454,1711436585058926652),(1455,136904633729126),(1456,1603350193397932105),(1458,13577312605488510935113),(1459,126457663250629),(1460,33852800929542432855785502),(1463,105561639608375),(1464,1148557009375559868),(1465,1603407919570575428),(1466,1720444884228071518),(1467,13577312605488510672937),(1468,1062978718233215141),(1469,208915598368813),(1470,1603398572244901929),(1471,11363464596172608708628),(1472,1612349146650828835),(1473,810731500172943415),(1474,3449191),(1476,8744621485983115149468),(1479,77379554359467530467483801),(1480,1711436584051974189),(1481,1603340847884443689),(1484,126038375449184045097173028),(1485,1153058409375244441),(1486,7859249836836194402440),(1487,563016481458626613),(1488,563016480049299512),(1489,563016481123303480),(1491,1878129702909657138),(1492,4686036005154961473596),(1493,76775645045663053291151562),(1494,139653010940079),(1496,1711436584052023349),(1497,55617081735402543207702664),(1498,1603398575265251426),(1499,8892344075503443386521),(1501,1720444884026400827),(1503,1657393389933281360),(1504,8892375602350102462600),(1505,38388006873149807222235158),(1506,13577312604387119996969),(1507,11363464597822077575204),(1508,14295736477),(1509,1139543212782231701),(1511,128656686538949),(1513,15705358435),(1514,2089080),(1515,77380661380308926557708457),(1516,93694149362606511313272870),(1517,11437274092115052650534),(1519,52178243255081260601996605983754985491),(1520,102265185853589),(1521,1121499673456353444),(1523,544968543952085028),(1524,1062978717293699247),(1528,1080994218401947820),(1529,11585127268431583174682),(1530,107606351922296704683540516),(1532,9408924974309382127772),(1534,72846562326919315621159088),(1535,855787295844212911),(1536,8301940162808614428822),(1538,123156108107928),(1539,70125113998057619821199513),(1540,1486237360290619461),(1541,13423018105),(1542,8486367065098930667583),(1544,140204712927451),(1545,1058450378654703779),(1546,9445602261084432310432),(1547,1720444883825385566),(1549,1711436585126076507),(1551,1044945623596015687),(1552,116560313409685),(1553,1049461872708362409),(1555,1117009268773757081),(1556,11585118260682169860122),(1558,11437553318590417379366),(1559,140754468479163),(1561,9445818464106941358256),(1562,981901275388715101),(1563,1711436585461702716),(1564,11363613216609780801565),(1565,1720444883153936415),(1567,115463853326510728799469615),(1568,1612347497383321641),(1569,1711436584051974173),(1570,1711436584387518493),(1572,1058450378654703789),(1573,132507057873052),(1574,2367765),(1575,7121298999197035692195),(1576,7416419872882147139732),(1578,1062978720179642575),(1579,9445818463007429746864),(1580,9445818460807802511536),(1583,1153045213625196697),(1584,136905372475561),(1585,63144820923561998893801776199548338201),(1586,129207516225743),(1588,96717644530288698228908057),(1591,9187383865151929393302),(1592,1153058407294771353),(1593,1085491220154286273),(1595,72846082535912671397879968),(1596,9372026984762097533151),(1597,1720444882952609847),(1598,1711499815500619836),(1599,195720318378052),(1600,14094177265709348806750),(1601,14899961931),(1602,131405465313438),(1604,1013431975909269657),(1605,1603343596663513133),(1606,115461271264297046370148446),(1608,918838790139060378),(1609,126458804101314),(1610,106389051217826614904102937),(1612,1085498367852232860),(1613,8892402629444485013660),(1616,72846340934452039373889689),(1618,89464975092337560468619289),(1619,14228717689),(1620,819747501359702073),(1621,959372835851509917),(1623,96718677547955176495046704),(1624,1044957722989633672),(1625,9150593986731625611357),(1626,9408852909567780593817),(1627,139653010899039),(1629,1693453527530406009),(1630,9372026958920352137279),(1632,11437553315291949621270),(1633,1884259),(1634,126458065084500),(1635,15385620501941931622450),(1636,1080994217730908366),(1638,8634031051746929598548),(1639,51509836377268881955445993092006739986),(1640,819738699427684405),(1641,140754468823233),(1643,104575551794423932041486355),(1644,25390246315180194898550802),(1646,27505866598602031528951835),(1647,9187343275024009568297),(1648,231454110531634),(1649,2039862),(1650,206716306628649),(1651,38386272807148185243189276),(1652,1603350193733214249),(1653,572019282264440900),(1654,1053947873505157184),(1656,1878059875398467634),(1657,3137857),(1658,1121528811856863385),(1659,13208440772759499759657),(1660,14316384837781590286364),(1662,65138175664023890492845746448629006360),(1663,1720444884228071486),(1665,1878054926790713394),(1666,1878059874593038386),(1667,126038375449184045097173033),(1669,1744917),(1670,1878060973500547109),(1671,124835942883499305475727394),(1672,38387342839913744695730217),(1673,842274297536159913),(1674,14093884491596361588791),(1675,128657827389637),(1676,140754468511931),(1679,139101912670389),(1680,11364153649114821074994),(1682,9187564030580252770440),(1684,1603343596932210761),(1686,8892389109847899226268),(1687,1720444884227596335),(1688,13909417057456738754619),(1689,138554371817629),(1690,93090424349583742737989661),(1691,959370087072440473),(1692,9372062987717371166783),(1693,1071986469458256035),(1694,846777897163497635),(1696,1917027),(1697,8855491103255029473344),(1699,1121513417821560985),(1700,1008928924963709084),(1701,14698537114),(1702,4612172461069388365874),(1703,94908868180439524536967218),(1705,544968544220520489),(1706,3136257265096450080786),(1707,9371810782839703584831),(1708,8855473082259450224692),(1709,67706930276891641863372936),(1710,26106159122),(1711,544994935116832809),(1713,8892375602350102446216),(1716,9187487407804271468585),(1718,869295345141883030),(1719,139103321989308),(1720,90069069184355891866329122),(1721,1697926884815806519),(1722,869299194237984938),(1724,1013431974902620345),(1726,11364153649114619723812),(1727,1711436585125978189),(1728,93696436745360302324047897),(1729,7018411948854286449054533474811925),(1730,114859537981652103437107245),(1732,14021128846211247677481),(1733,115463853326510728799469599),(1734,104576178997238185388007450),(1735,130857723322411),(1736,933445176447453751115191377970),(1737,1121528811856863416),(1738,115457101678586854822494238),(1740,1067459227311104173),(1741,72846082585455016682102953),(1744,139103993036956),(1746,9372022455321329320094),(1747,98966449619093),(1748,13208364209366475989071),(1749,210564597424183),(1750,14698496159),(1751,1058450378587496602),(1752,14020088499304699224117),(1753,92367097372725),(1755,1053954476615459010),(1756,792374714829109685930913316909),(1758,1711436583985127484),(1759,1139513522209980564),(1760,122060489056415),(1762,752167665607172152),(1764,14094393464882962882622),(1765,1144024264971591705),(1766,77380144857966264442429647),(1767,1720444883825385534),(1768,945862965659049147835735859294),(1769,1720444882751307807),(1771,11363487114170745593876),(1772,208915598417965),(1773,1062978720179380399),(1774,1387139475112747028),(1775,2804202359321729925138),(1776,139103993340097),(1777,1144050658216755225),(1778,140204713017569),(1780,9445602264932790018197),(1782,139104396083425),(1785,130305551278274),(1786,544997684500004920),(1787,11363685296194319745077),(1789,1085491218744877216),(1790,1153054010859307209),(1791,842268249215500451),(1792,140754468823221),(1793,140754468872379),(1794,136901614280841),(1795,15704399981),(1796,1067465274222354596),(1797,112162871140533),(1798,918837140670292132),(1799,1062978718233223331),(1801,1630365194897940554),(1802,1139515171880214698),(1803,72846562344937564031951017),(1804,6863008519275973943350),(1805,869298094457921684),(1806,8560325192478562525320),(1807,107605761446326966176481300),(1808,6789221562228831101064),(1809,120410080764051),(1810,14056711752231344865312),(1811,10182981076687983411221),(1812,1153060609002545301),(1813,1711436585126027349),(1814,810731503931039785),(1815,195721459228708),(1817,138554573144173),(1818,140204712927420),(1819,11806407135271785529389),(1820,129207516225731),(1821,14093884491596361637947),(1822,1657386792527847503),(1823,579425459442470088278474219604),(1824,1711436585125814331),(1825,1711436585461571669),(1826,1720444883556614191),(1827,1720444884227645487),(1828,1711436583582310429),(1829,131956831412335),(1831,11363464596172743024660),(1832,138554572267623),(1833,140754468872427),(1834,14093884482799194873911),(1835,4685968447310448222249),(1836,1747458785142210588),(1837,206716306726953),(1840,1720444882952658975),(1841,11216124833512066236456),(1842,116561924382917),(1843,69519950026403812748853411),(1844,207265190436932),(1845,1720571878760570927),(1847,11437233557519181594646),(1848,14295834819),(1849,140204712665269),(1850,195727364816994),(1851,195727364816999),(1853,7859218298442515480729),(1854,72544183072829204031111222),(1855,959370086870974617),(1856,1071986469458370723),(1858,139104060137653),(1859,1139513522411446309),(1861,8634112159975696826495),(1862,1121528813937238169),(1863,10920747242002669969446),(1864,1711436585125765173),(1868,810737553594581141),(1869,11437553315291949621286),(1872,614076294640320205283031974036),(1873,70126183994798782717378696),(1874,9298023808193998979221),(1875,11585118262331840045098),(1877,1008926177526521949),(1878,195720318345284),(1879,9445881516151193452734),(1880,1080966173539803194),(1881,1080969472074686528),(1883,7748766872050261587590893558546460),(1884,102266796671027),(1885,68623971425746554798507030023783464990),(1886,873798943896707223),(1890,855786745148817573),(1891,1004412131129745566),(1893,38387453497865138430525490),(1894,70126220762172394527023240),(1897,864788446912536744),(1901,873787398823288983),(1903,101716705083529),(1906,77380144848943669944123561),(1907,96718677764131257546375213),(1908,4612231013360290193464),(1910,72845197051658138817970329),(1912,1058448727910678691),(1914,14698406047),(1917,139104932946113),(1919,14093884489946221781047),(1921,1445724207110955067),(1924,1135006073419169829),(1925,140202699612334),(1926,103915929772194),(1927,4464553463685533098037),(1929,32946032777861764011687964),(1930,14295441555),(1932,132507192090782),(1936,105564391546937),(1938,614082641869839596455638401188),(1940,139101912670395),(1941,112163139592379),(1942,65893504672012992762839186),(1943,756688308402659385),(1944,8634112120936322236466),(1945,1058459173606678686),(1946,206720266608705),(1947,563016481123041336),(1948,58337459986447837324140680),(1949,864791194214801465),(1952,9335110950575706284185),(1953,72846562344937562890952873),(1954,72846488553457668425375913),(1955,1080961229026295973),(1958,9408924972110560370878),(1959,864793395117137981),(1960,633898146676441610717519790248),(1962,9371783728248738258997),(1964,869298094726373530),(1965,7010591510957521100953),(1970,6936804533563641110676),(1971,8301940156211544694937),(1972,128657558904986),(1973,72846303896839356083912840),(1975,1153045213423902880),(1978,1135019818724311220),(1979,12215083159),(1982,8892402629446632571036),(1983,29017651170518961557438492),(1988,139104060276923),(1990,15034122392),(1991,195729177788484),(1996,64080005230591513344573586),(2004,959372836119945369),(2006,1121499673456353443),(2010,846776247090618516),(2011,206716306726967),(2016,1085491218744877209),(2018,869298094457921700),(2019,64382827035356422594650261),(2021,4464621031426389106729),(2022,1053968770869780564),(2026,1008922877246775354),(2027,113949892610832177403240516),(2029,8523323606392395554974),(2031,1878133001713328188),(2033,15034122440),(2035,9371765743541136859193),(2037,72846562344933714600403120),(2041,1720507014486941758),(2044,206721072300153),(2047,860290344910356643),(2049,231463305691204),(2050,999919527021469858),(2051,628948502213280389916307472452),(2052,1693459025222631545),(2054,9372081032906099441784),(2061,1080966177231274111),(2062,777501304935034428973220593690),(2073,824258248618221716),(2074,14228324473),(2076,64080005239605309669081234),(2083,8707723493685574607012),(2086,1080992568865448047),(2089,123710025195694),(2090,1117021365482455146),(2092,9408924974858399916207),(2093,1053962723623739578),(2095,16644735128),(2099,1085480772847411358),(2100,136354475974837),(2110,131407344656581),(2111,959373384130732181),(2112,7859231816388424515733),(2113,589330793994154389098380648603),(2119,120410819084474),(2120,1085491218744877215),(2122,846777897163530409),(2123,129207717552335),(2128,779216205366214819),(2130,129758144315567),(2132,76775645059171102991540426),(2133,9298010295745849467036),(2135,9371810779537410564153),(2137,14295474329),(2139,1720477320760639553),(2141,8633941017688607113279),(2145,105561236906037),(2147,140752589160543),(2154,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4022068c0d10075 0x100411f811b9cd2 0x1d943c090830cc6 0x44c39487270bca) (w 0x154422580d107d6 0x38e451c80d7161e 0x1c8432b8589017a 0x32c2de8585096e)) (q (w 0x16f42c481b1028e 0x13544cb40cb8196 0x35e1448b4681a3 0x44e259833d0169) (w 0x1c4419e84931c41 0x1c14281a9033e 0x6b41d78d4900fe 0xfa430980cd0416))) (q (q (w 0x171c2e285290e42 0x423c0c780cb0d96 0x63c22e800f1a2e 0x1c8447885511ed2) (w 0x1a5c6cc908e80ff 0xa2c1ef81850e1e 0x1c8403f87270efe 0x345c0c784610a52)) (q (w 0x3c2c06586cb0aa2 0x2c020a3c69d00ff 0x118422e800f0dba 0x1fc2e285c7031e) (w 0x416413a407f828e 0xd6c260852309b2 0x63c06a8e2307d2 0x51e00580cb0a52)))) (q (q (q (w 0x1ae03f872100d5 0xec03581471601 0x1ae2e285c700fe 0x7aa03fc6290309) (w 0x1aa0a3c1a7002a 0x1ae39088f1161e 0x1cc2089c14b0225 0x3420a6ca151fae)) (q (w 0x253c2738969053e 0x15c00a83ff029a 0x3ddc47881130942 0x1c9c06980cd0a3a) (w 0x16142c48bcf0a02 0x1c84065852900fe 0xd140c785510896 0x154482d806b0e52))) (q (q (w 0x1c34148869681a3 0x41f45e7851d1646 0x118406885850efe 0x32c03f85290aa2) (w 0x41a40358721031e 0x2b4215406b8e42 0x34b4007407f885e 0x1c844788f152166)) (q (w 0x154422e85c700d6 0x196a068c0cb031e 0x1daa089c70304ae 0x162403583a3006a) (w 0x18fc01d414d81a2 0x53406880cb0d7a 0x32c274806b1472 0x176c3a5406b831e))))) (q (q (q (q (w 0x18c423e40cb8e9e 0x53613585b281a3 0xeb20c2c3651aa5 0x3cac529823d01ee) (w 0xd220c7c42b0862 0x1ac508419f84ee 0x6b61b38d4e8353 0x3edc4ad41b19046)) (q (w 0x3edc4c7420b9312 0x8fe105855f12c2 0x36fa0d4c7210351 0x193a13ac16700ae) (w 0x8b410a428583f6 0x25741798944867b 0x57e0af81b68693 0x25721aac77f1d5d))) (q (q (w 0xd8c1004245848a 0x8060d485bd186e 0x8021d1c24b049d 0x25747db88d11556) (w 0x272c4e4898b139e 0x6a43bc87810efa 0x262c12289ce8403 0x804122c9751396)) (q (w 0x6a43bc87810efa 0x2342100c729139a 0x6a21d3c7311fbe 0xebe4e783ad9822) (w 0x199c209850f0bc1 0x27241b181a90b7a 0x9841ac8727138e 0x6a42de83e90ee6)))) (q (q (q (w 0x1dcc36583af1396 0x8040d485bd07d2 0x75664181d484c3 0x7521f4c06b1361) (w 0x199c0d485bd114e 0x227c50688ae83ab 0xd44e383e903aa 0x9141ef87730d36)) (q (w 0xebc39e82610dbe 0x8040d485bd0e4e 0x149c20841d59392 0x1b2c3b9825b0e2a) (w 0x272a1f4c73d048a 0x7544d883e906ae 0xebc130872702aa 0x1ac0d485bd0402))) (q (q (w 0x37020eac729139a 0x9860d482018b7a 0x6a40ea82010075 0xd5e45c8bc48403) (w 0x29943988aad1171 0xbe4394895c87d3 0x272c2b1866707d2 0x173c4d886d11316)) (q (w 0x1e043be806b075e 0x1c9c10084e30352 0xfa633c8d7e8403 0x912100c2011391) (w 0x1df439e83eb8e52 0x8041d781a90f02 0x248c18989048403 0x1006395895c87ff)))))) (q (q (q (q (q (w 0x1046398840d85f2 0x104e4dd85631351 0x16f42c284f90bc1 0x986130803b0352) (w 0x105633786710f8d 0x9860ea820104c1 0x6c60d485bd0361 0x4a42b18aa7133d)) (q (w 0x6c417c884f0806 0x25741b382a70766 0xff41f589b112ea 0x1ac0d485bd0e7a) (w 0xebc13082010e52 0x40d42a6899e8363 0xec4c583c50ac6 0x16f40d887271362))) (q (q (w 0x80403581d50352 0x1cf426582448363 0x8040d883af0e52 0x75613081a90b7a) (w 0x7fe36481ff0ee5 0x1b445598a0d1251 0x17d403589b1006e 0x25740d88727138e)) (q (w 0x7540ff81d50e52 0x8040d8872702aa 0x272413081a90b7a 0x11c07f406b939a) (w 0x218c1a5834d02ae 0xecc1628bd916b6 0x2344411897506ce 0x236c3dd88cf147e)))) (q (q (q (w 0x25d207fc2f90e62 0x25744c580ff054e 0x15cc07fc645139e 0x6a43c08779146e) (w 0x6a43be806b1396 0x55e0358a390e52 0x1ca407f821709c1 0x6a42de8573146e)) (q (w 0x3fe0358157075a 0x6c611b823d085d 0x75634388d50e1d 0x2fe42c480ef0bc9) (w 0x5544e586bd03aa 0x6a42de8727146e 0x3194035815701fe 0x1ae03581a90b7a))) (q (q (w 0x2f52077c2f7122d 0x2dd2035c72100d6 0x27ec4b589991b56 0x3eda07fca09140a) (w 0x1a7c4fc81559ae6 0x55e8038e7d1a86 0x264c7db8a9b1dfd 0x39f40ab8ceb13f2)) (q (w 0x15442258157a00e 0x259a0d4c5ad00d6 0x280c4ff899502aa 0x5562d6806b0352) (w 0x25b44a9824b1c9d 0x2b8454c8b751382 0x1cc43da88d1119e 0xaf20d4c5ef142a))))) (q (q (q (q (w 0x23cc41f88290a8a 0x2dd414f88df11ea 0x26f45038969129e 0xe8a0d4c5ef0352) (w 0x1bec4a58be7053e 0x6a44dc89f912ca 0x1d3c1b181570353 0x198c3a783910f3e)) (q (w 0x1ac3cf85ad0e96 0x266c7aa895282af 0x233c0d48a99191a 0x199450a87311bea) (w 0x33ac1b281a883ab 0x281c4cb894f1302 0x6a682a866503aa 0x12aa0eac06b13a1))) (q (q (w 0x7e427281770ffa 0x7047ea84c7086e 0x192c32686e5043e 0x225c45388bf0c0e) (w 0x23d447988f715be 0x323434f8ceb156a 0x17bc2d6857303aa 0x14f421e41f98cca)) (q (w 0x281c4b4898119d6 0x41542f781f9137a 0x1ac2d681a90566 0x3a1c303415782ae) (w 0x2b7c44b82eb142a 0x7545ba869f11ea 0x27242d685ef0cca 0x1ffc43941a9939a)))) (q (q (q (w 0x1224272851502ee 0x70410f84c702a6 0x181c325864d0dca 0x225c45388bf11be) (w 0x23d447988f715be 0x323434f8ceb156a 0x16b42f7866503aa 0x173c0d489cd1392)) (q (w 0x1ac07f815502ae 0x74a07fc9cb0b5a 0x87c2728c090486 0x384c53c86e50382) (w 0x225c45388bf0c0e 0x23d447988f7156a 0x33ac2f7866515be 0x15cc4e4869f16ea))) (q (q (w 0x3fc2d681d507fa 0xb5a07fc9cd1396 0x24ea080c1030202 0xaa081c9551d22) (w 0xb2c70680790476 0x55e3c2874a82ab 0x5de27f850b0bd1 0x20fc3e385350b51)) (q (w 0x2d3c0df82b506fe 0x1b5c55585ef166e 0x6a656e8e2f02da 0x1574240800b0129) (w 0x6dc01c82651866 0x146425041c185ce 0x7040d386230076 0x4e421180b7002a))))))) (q (q (q (q (q (q (w 0xb2c20c8015028a 0xccc16681cd02f6 0x31420e0c33318a2 0xb2c0e081ef083e) (w 0x7b20e0c333002a 0x2540e6c17b0342 0x294c7b2802a83a7 0x128424f813f09b6)) (q (w 0x7e6199801518a2 0xa1c0f78ae90851 0x6da0ffc039006a 0x7fc0f7842905c2) (w 0x69c14381ee836f 0x294c0eb802a83ff 0x128424f84db0403 0x3c628847700e6))) (q (q (w 0x3b3404481210272 0x2263188333002a 0x7e4034872b0129 0x7fc044803b08f2) (w 0x22619980150c62 0x294c015828d036d 0x1fa20dbc04f08b6 0xec04a81f9850e)) (q (w 0x13c0db849f08ea 0x1a403980a303a6 0x7040448333002a 0x6de3b78a10809f) (w 0x1f6429084dd0ea2 0x9640bf82c70056 0x5401b8e1d0242 0x1cc73d8089011a)))) (q (q (q (w 0xccc027813918a2 0x7040068ea28383 0x13c01b81391cf6 0x3e62027c089002a) (w 0x270a0e0c17b0736 0x211c50841d38a5e 0x48410081230c72 0xccc09c8c5100e6)) (q (w 0x1ac00e4201809e 0x8046138e20803b 0x13c31c8333002a 0x309c6284201961e) (w 0x2c3c02786390666 0x7641728428842f 0x174a0ecc39b2072 0x76431b80890e52))) (q (q (w 0x2c3c10b80730146 0xccc02782010116 0x226204802a809f 0xccc039813f18a1) (w 0x146466487508117 0x116c24f849b0c6e 0xa346118c068147 0x2c84051802b02fe)) (q (w 0x22c0e0800f0736 0x13c05b806900ee 0x2842051c0150666 0xe6c590807f0f0e) (w 0x4e423a803b050e 0x1dc04581c1001e 0x5419980b700d2 0x284203fc04f0a56))))) (q (q (q (q (w 0x2c8403f8ae90142 0x4e423a803b050e 0x22c0e0800f0a56 0xccc05b806900ee) (w 0x1fe051804f002a 0x2862e4806b0b95 0x28e0bd8f390075 0x2dc03b8b211421)) (q (w 0x4fe02780150666 0x14342138fad10a5 0x4fc31c872518e2 0x14ac09c8333002a) (w 0x301a09fc039009e 0x1464015817f051a 0x5431884790942 0x6da09fc13f0116))) (q (q (w 0x9640bf802b0a46 0x11dc01d8d6d1c3a 0x4fc09c80a3001e 0x2c84045807700fe) (w 0x5419980b700d2 0x2c84611804f0a56 0x5419980b700ee 0x18bc015407f809e)) (q (w 0x387424f855d09b6 0x7fc01d40a39846 0x4e400a83330c62 0x28c09f804f0a56) (w 0x22c03b813f00fe 0xccc00a80b71642 0x68c0c3404f809e 0xa4c1998f6b180e)))) (q (q (q (w 0x73a03fc015009e 0x8ec1168239055e 0x301c01d813900fe 0xccc0ff82931ed6) (w 0x48c050407f802a 0x28e230855a8117 0xddc374413f9a3e 0x1e8c1ba87c2836f)) (q (w 0x20fc22982c3054a 0x16444df41c195c2 0x73e75589dd13d2 0x39bc0e3809b057d) (w 0x226c51f880d105a 0x28aa04dc29f1126 0x22520e3c46d08de 0x39620ecc1730ce6))) (q (q (w 0x33cc63441ff8cea 0x85e84a802a8403 0x1d1426480e11e25 0x118450e421f8e82) (w 0x2a34752835a8487 0x26642cc8988848b 0x355c46386f88497 0x9860e989b084b3)) (q (w 0xd7c1ac811d1b49 0x255c70c896a84cb 0x27440358260858b 0x273c2ca89c2859b) (w 0x48c05c42e1938a 0xb9e26f839c85cb 0xcd21d1c3271a25 0x142425043358f26)))))) (q (q (q (q (q (w 0x387465885e0875b 0xf167818cae875f 0x1c2c776815f03e1 0x105c01b80351c3a) (w 0x57e00a8c710672 0xfae01282090de5 0x2b943c981f51b4d 0x10262908b9c83eb)) (q (w 0x105e03a81410165 0x6da20cc6331781 0x106e1de82ed053e 0x2282211c52f1185) (w 0x2d2c213c8f50e36 0x2ff222ac1930eb6 0x1282237c2930c6e 0x7aa23ec5270c6e))) (q (q (w 0xc1411144818456 0x5b429a883e8913 0x1ad427986188927 0x64c74d449595f6) (w 0x8a4421449b85fa 0x12ae15f82bb01d2 0x1d021f4c3e9149d 0x306a259c5a50cde)) (q (w 0x13bc16444b98ce6 0xe447968e148983 0x1f941fc835a898f 0x1c8c36d44cb81b2) (w 0xdc3c184b50cb2 0x85451d800f0056 0x1dd439284cb006a 0xb240b0822d0f0e)))) (q (q (q (w 0x34dc16e8069098e 0xe4419882cb00e6 0x55210ac3910e9e 0x5bc1c880290e6a) (w 0x137c505422d9d0a 0x28ea263c5510aaa 0x79434a44cb8fbe 0x5bc74287830996)) (q (w 0x1e1410a8f8d045a 0x2bd4494421582de 0xe41fc422d9392 0xac0f2875089ab) (w 0x22fc37285f889c3 0x23d447b853f1066 0x13963078531209a 0x139204ec09d1405))) (q (q (w 0x32dc04e81d1183e 0x352c39c86630d16 0xcac307874f0ea2 0x3eb400b817d0592) (w 0x351c10a8e71001e 0x155403c84e100e2 0x381439b8e1c813b 0x1e427080290a5a)) (q (w 0x38720e8c60f0aaa 0x8ec00b874d0e66 0x14b40e882c9212a 0x1e427080291a8e) (w 0x2720e8c60f0aaa 0x15540e8803717c2 0x26ea04ec721042a 0x1e1472941d1999a))))) (q (q (q (q (w 0x1e14700894489c3 0x1d2c03a8b8889cb 0x20542aa8b0f0e9e 0x13a63c281591bc2) (w 0x16b43fb88f51ba1 0x8f41d280f70bca 0x3784390874f0e96 0x1c9453e82b304c2)) (q (w 0x13a409b84e510fe 0x1e140ac84e10e46 0x2634440892a89c3 0x108e2f6842289cb) (w 0x4dc53e897b12ee 0x2742274c53b0e46 0x1382279c72101ba 0x13cc31c873b1986))) (q (q (w 0x13a472987850e46 0x56453e8369104a 0x13863c2874f06c6 0x108e4d084231349) (w 0x13a61b48a7f12ad 0x29f409b85650845 0x13a441287230a76 0x1d3c1b1815914fa)) (q (w 0x1c7a211cde10f0a 0x26444c685ed0a5e 0x108c39184e1026e 0xd8c6f084e9105a) (w 0x1e140ac8a7d0e9e 0x1e4c39d44238a76 0xccc55c44e18656 0x1d6412a875c89d3)))) (q (q (q (w 0xaec0748cd884ab 0x13ce0b680011bba 0x126e67b88350935 0x11f227cc52f1a99) (w 0xa9c4ae447d802a 0x8ac14b450192ea 0x10c43e890aa8a17 0x108c6a0450d885a)) (q (w 0x98453e858a8847 0x108c39189108a27 0x2f12211c5130bda 0x1b1401d4513899a) (w 0x16644ed45238d8e 0x16644ef4529937a 0xf54217452b9382 0x3242c6452d9e56))) (q (q (w 0x14c626f85588193 0x25d44e58d311385 0x85a29ec9cf13a2 0x14fe1938cab14a6) (w 0xbfc4b6454583ca 0x151482f455b9236 0x13c7f1455d8e46 0x15142ae8afd0f1a)) (q (w 0x2d609080b48abb 0xea2afc3d50075 0xd622b2c6cd0d9e 0x12c401d458387aa) (w 0x3ccc36782688963 0x12620d5c03b0356 0x4282134c47708ba 0x340a240c1790902)))))))) (q (q (q (q (q (q (q (w 0x28c529458b8bee 0x2844051cfa900ee 0x1646108835e8b1f 0xd7c1ac811d07f1) (w 0xade15b854e823b 0x26a44d682531349 0x27456b8d1e8b67 0x16f61f18dae813b)) (q (w 0x196c33084d9097d 0x1e9c2278a4e89b3 0x135601b84d4889f 0x239c7738e4907d1) (w 0x17cc0cd43e990a2 0x94437245c58bda 0x1c740e042518d46 0x375c15f84d108a2))) (q (q (w 0x2b745708b930c12 0x70618081730bda 0x1bd42f581190bc1 0xc947ad45c78dee) (w 0x141c091803a8b93 0x176e2e1803a8b97 0x10b4219825b052d 0x176e2e085da8beb)) (q (w 0x17de039831b0595 0x1d4a2fcc5050889 0x2ffc14b460b8f1a 0x10c2309c42914ea) (w 0x10ca30dc28b07be 0x275a311c1450f2a 0x25944c989e31caa 0x278472a89d48c5b)))) (q (q (q (w 0x18b435589910bf6 0x32dc39287230ec6 0x34444e445fb8e42 0x26c449489c712ba) (w 0x3a316c9d1128a 0x16b4211405580aa 0x26c42fd8701128a 0xe7c12c80f713a2)) (q (w 0x9843fb88f515b6 0x15543918bd300da 0x1c9475c874f1796 0x1e0c70187210d1a) (w 0x1e0c0e286270d06 0x1c8c390862c80db 0x1a3434185550e4a 0x189c3c1874f1796))) (q (q (w 0x14d43e3406d80da 0x25741008b10838b 0x271448589451316 0x1552100c25912ea) (w 0x27021cfc74f1c52 0x1edc4e4442390ae 0x14bc49345fb938e 0x1f5c49046279256)) (q (w 0x2e0c55e893e8c5b 0x243452d89068c7f 0x2ee05d891a8c97 0x28c41bb81d911cd) (w 0xef422a41d98602 0x24fc48e89531ab2 0x1a845a643018c1e 0x98e13181b488ab))))) (q (q (q (q (w 0x3882326c38d05b9 0x65c066814b0e4a 0x29c326878501a6 0x15447b48da7014a) (w 0x3722052c555042a 0x23bc1de8ead15f2 0x33aa053c66503be 0x31bc45585850b5a)) (q (w 0x1c8c0528725014e 0x3340698da70296 0x15442aa844b1ed2 0x1e140cb821500da) (w 0x272a052c1d50c9a 0x262c4e480a500da 0xe92052d05b032e 0x29e07c8239058e))) (q (q (w 0x29616e80a50aa1 0x240449d830312ad 0xbc44b041d58c7e 0x2944e741df921e) (w 0xc0e39185d2858f 0x20f231fc06b014a 0x1cec16e8339065e 0x193631f86350f1e)) (q (w 0x282a327c0771ab5 0x15442aa8f6908c2 0x155403a8da08ca7 0xbc35c4657814a) (w 0x1c84501402f805a 0x199e58781368cbb 0x2da2060c0c114a1 0x70c6c58191092a)))) (q (q (q (w 0x201c418889f11e6 0xbbc68344958326 0x40ca177c29f0bda 0x6c08a466f80ee) (w 0x1a0e859802a822b 0x51454382e51575 0x96c7a342e5866e 0xe6c2ae874c84b7)) (q (w 0x1d042a086048abb 0x96c21645418e32 0x14bc4c4425b8866 0xcec5044687931a) (w 0x1a3600a8a1e8677 0x249a34ec24b1319 0x2462351c92b0b32 0x1aae484890d1b7a))) (q (q (w 0x24204ac0090129 0x2406c40918012 0x2e00580d88013 0x3a01ec03d001d) (w 0x354007405180a2 0x1a6034800e81ab 0x3a033c067001d 0x1c400740cf819e)) (q (w 0x1c677d80a4801f 0x2eaa06cc25d0225 0x17b4128411380d6 0x9763aa8dd084a3) (w 0x57a04dc2fb0135 0x1d54100415f99ea 0x1abe3c08c5e8403 0x42e08581112039)))))) (q (q (q (q (q (w 0x181c302816d089d 0x1c7445646b98f52 0x17415f46c58e32 0xefc3ad46c7854a) (w 0x20e2369c6a90da3 0xdce33b837302ea 0x37f233bc85b1d6d 0x1ac43ad46d58b5a)) (q (w 0x392425987c309da 0x1b5e07c8a3a8967 0x10c236dc63717ad 0x114a36ec1450642) (w 0xb62362c16d0d8a 0x22aa308c71b0c22 0x1c11a81f1002a 0x423c51d80a7074a))) (q (q (w 0x29432b85510aaa 0x106a003d0b30672 0x1e3c39d43399a16 0x1d3c173874a8caf) (w 0x1ba63c282e78aa2 0x318467a801b05c9 0x5143ca84e88dd7 0x2b0415a87428de7)) (q (w 0x17b456e8aab107e 0x1bd62db8e60856b 0x362a37cc3bd0911 0x7237dc2f3053e) (w 0x1ad46d446fd8c62 0x2c3c49e470195f6 0x24844c1896f1486 0x1c2e2ed87728e07)))) (q (q (q (w 0x10ac0a182910055 0x1cce3ca8a53085a 0x1cd61ec83db0075 0x148c01d828b0e1d) (w 0x1ce61f08f4c8e6f 0x1e542918dcd0e6d 0x1d3628e84a08e6f 0x18923a9c1230bd1)) (q (w 0x91a3afc52315d2 0x170c39c476182e6 0x149c320870e8e73 0x310a365d0590d96) (w 0x149c77247658b3a 0x2da3b3c7950526 0xbbc24a476982d6 0x4523b5c29f02e6))) (q (q (w 0x4563928e8d0c6a 0x1d123b6c2ef1061 0xc6c69b47719c4a 0x1dde1e089468eeb) (w 0x110c0348ebd016d 0x7342938ca10946 0xcb43274783802a 0x1e2e76f83ae8c9f)) (q (w 0x18cc29387170e76 0x1e8642c87bc8e2f 0x247a3dbcadd1ce9 0xbec49d47bd98c2) (w 0x15423eaca9111fe 0x136e01585e109b6 0xc02202c6a50809 0x24fc4a4893b063a))))) (q (q (q (q (w 0x16545c843018eaa 0x1a9c2da8ade863b 0x1940008bde8bc3 0x1f3c35885708d4b) (w 0x96c16445718dea 0x34c53147dd8736 0x1634281803a8fd3 0x1fa63f487e50b12)) (q (w 0x196a3fdc4510c11 0x413432e47fd8d76 0x1ffe3908a408cbb 0x19743ff904d16bd) (w 0x26342ca89988cbb 0x1976391865c8fff 0x1d3c0ab84df1a3d 0x32a406c7850aa2))) (q (q (w 0x1e1437485511a32 0x1ba675689f48197 0x18cc00b8723075d 0x3d421d7c5270f1e) (w 0x20565b380390a12 0x207e01c80350b99 0x205420c80af0aa9 0x1c8c1d7873b0a4e)) (q (w 0x349240ac78f0c66 0x149c40a8557015e 0xebc319878f0e76 0x349405885ea815f) (w 0x149c319873b075e 0x399420c45578f1e 0x1e3c39d8b330162 0x155c05783af0c66)))) (q (q (q (w 0xa426f87a4815f 0x1e3c2938557015e 0x1c8c70e40af8c66 0xebe1f283588163) (w 0x12fa1c6c38d026d 0xf9632d865f0a0a 0x17ac3e284970035 0x3dd411a802b01f2)) (q (w 0xcdc0a28431085a 0x4f4296455795ca 0x1d451d861c8a5b 0xc0a30ec5550aa2) (w 0x2cb41a347a59652 0xefc56c43478cfa 0x3df20c8c1910d6e 0x80e360865b0406))) (q (q (w 0x1521f2c00d07c9 0x32607c80c9097a 0x21143e0819f0705 0x230a0cfc7cb0f8e) (w 0x2842c242ad855a 0x18ac00e43839b5a 0x1f060698a5e8d83 0xea40acddb0075)) (q (w 0x112402a4825948a 0x13446c1854e906b 0x2e8241cca4f0992 0x15e441f483d8b3a) (w 0x21165558b069087 0x272a427ca311395 0x2aac42748518ce6 0x214e3228a20909f))))))) (q (q (q (q (q (q (w 0x13944e9808f0d55 0x2b84555836d0e7a 0x13943fe813689cb 0x14ec6d883691b7a) (w 0x2b84555836d0542 0x334415e436987fa 0x1116222855089cb 0x288432d865f0d7e)) (q (w 0xedc75381f3109e 0x2aac51786631046 0x15c0af84e48ffb 0x3c642df85551106) (w 0xdb415087250cb6 0x213c3918ae10c6a 0x16343318ea703e6 0xa840d68b03017a))) (q (q (w 0x2aac5178a210ffa 0x18b20d6c3b71046 0x15cc0d685a90b9e 0x1d5415983450ffa) (w 0x2c0c07184d31b0a 0x28841b48ae11102 0xedc75381f3109e 0x2cd451786631046)) (q (w 0x26ca0d6c2a11556 0x26dc09b85ed1086 0x28841b48723035a 0x3a9c58181f3109e) (w 0x28bc1db8b350cc6 0x6b64118aab0542 0x155c5e383071211 0x31841d8879b0d46)))) (q (q (q (w 0xd140e78579069a 0xdb439e82a10566 0x1e44297882315c2 0x2aac29789bb1762) (w 0x5cc26282c0860f 0x189a1b4cae115ba 0x26cc4ec836918c2 0x17b441f8687060e)) (q (w 0x6b41b682a104a6 0x26dc6de89d4860f 0x1c8c555836d060e 0xb406342dd85ba) (w 0x272a1b4c169060f 0x2242262caab160e 0x1ef44ab44e585e2 0x3a9c02583688c4f))) (q (q (w 0x189a1b4c3c3087a 0x16242d683690e4a 0x205c3f881fd017a 0x5b42ff87cb0f62) (w 0x6b441182a102e6 0x19142698c451526 0x3a441b68745090a 0x2b841508d7d1556)) (q (w 0x28841b684c505ba 0x257a1b4caab1d22 0x2f1c16086a505e2 0x208c570836d0542) (w 0x3184495443d8a76 0x205c3f1843d02e6 0xda44c687cb0f62 0x131416e81ad090a))))) (q (q (q (q (w 0x1d142698c451526 0x3a44510864506da 0x318449643699556 0x3a340ef443d82e6) (w 0x35a449686350e4a 0xda44c7843d178e 0x6b4570836d098a 0x247c17888fc83bf)) (q (w 0x1bac69082b30faa 0xdb4150872518c2 0xda60ef82dd15c2 0x23c39281d51a41) (w 0x337c45a41d58566 0xdb415081d51246 0xb740d6836915c2 0x2c1c4ca41d583be))) (q (q (w 0x6b60ea81ad1556 0x196c2a8866b0bf1 0x3a4463e86630cbe 0x1c141e18ea703e6) (w 0x1cf4175873b0e46 0x1d544118aab06da 0x1e4c16e872503aa 0xa8469081df035a)) (q (w 0x21fc16e8ae106da 0x279454989d8835b 0x2aac1b68e910ce6 0x77e6fb849283ab) (w 0x1ca44b082f317ce 0x77c59d42dd95c2 0x2b841b682a1060a 0x167416e87c683bf)))) (q (q (q (w 0x121454984d31966 0xdb41508e910e8a 0xb7603581ad1556 0x11121b4ccdd069d) (w 0x10f603587730a06 0xec4249cd8f1d4d 0x208c32c843d0a07 0xdb43a28c350cc6)) (q (w 0x274c7488a210d7a 0x1ac0ea8aab05ba 0x1cc45658c62887b 0x1ffc18282bd0d4a) (w 0x205c3f0843d0efe 0x293c3e587c71036 0x12145a784d30b3e 0x6bc6228e910e8a))) (q (q (w 0x75416e89db13a6 0x2aac1b6873d0542 0x1ac0d6882315c2 0x14d40a98c2883ab) (w 0x191c1b442dd8af2 0x3021b4c8231a0a 0x3a9c58181f7017e 0xf7427440bf9046)) (q (w 0xc2c49489651226 0x3064fc830905e6 0x30418581451225 0x186a060c77d13f2) (w 0x1df41aa870b0dde 0xccc2bb41f78d7a 0xa2c29386cb087b 0x1c9c38581f720b2)))))) (q (q (q (q (q (w 0x6b441186bd0a06 0x1cda0fbc1d50efa 0xb745d3862b0e72 0x166c2ce81750f8e) (w 0x6bc3a38a851262 0x27e451089d70182 0x2aac1b682a103ee 0x1ac0d6882315c2)) (q (w 0xecc24940c183aa 0x7de0d6882312d2 0x63e2158f75031d 0x124e2d482dd0f8d) (w 0xc1459d8c39044e 0x3a44269882315c2 0x2734555836d0e8a 0x14ec0ea85cf035a))) (q (q (w 0x89c2a1849289d3 0xc1459d82bd1872 0x2b8415084e90a52 0x173c03581ad1046) (w 0x1d1474884d303aa 0x124e4c58aab06da 0x1b0c4c98cf11321 0x19c41b444e98d7a)) (q (w 0x170422243698bfa 0x264c32c873d0d3a 0x1ac4c6883f06d2 0x124c274874509a6) (w 0x7545558e910cc6 0xd2a222c2a106da 0x196c0f984450376 0x20fc27483691326)))) (q (q (q (w 0x1ac41182a1131a 0x134c33181d50efa 0x2aac1b687451d22 0x37dc41f41bb8926) (w 0x3a4457082a1060a 0x6ec2498aab06da 0x1af439481f6888b 0x6ec5558e910cc6)) (q (w 0x2aac7488a21088a 0x7de30d85da8377 0xa841b482dd107d 0xda6269882306da) (w 0x198c0dd88530181 0x1052060caab1d22 0x3a443a2859d06d2 0x2b845428aab06da))) (q (q (w 0xdb45558c3713b2 0x179a0ddc06b0182 0x176c01d870b09fe 0x5142868c1507de) (w 0x24cc4b3891507ba 0xbac18482f30616 0xacc1a28c370376 0x304555836d0e7a)) (q (w 0x23020ddc1d50f02 0xda63c08729109a 0x10c40a287291181 0xda42ed83df050e) (w 0x1e0417583091252 0x25c2aa905e850f 0x6b44118dbd0d4a 0x1ec43f182bd00ae))))) (q (q (q (q (w 0xa8461c87cb102e 0x1d1474884d315c2 0x270c555867b06da 0x6ec14389cb00d6) (w 0x27320ddc1d50182 0x27fa0ddc1bb035a 0x3040d68e910ce6 0xc1475942879556)) (q (w 0x9340b443699d22 0xdb4150834d1852 0x21140ef899487bb 0x1f1c2e7853b0b52) (w 0x3a442698a85044e 0xda41b687451872 0x75406081bb050e 0x26ea0eacae11556))) (q (q (w 0x3a9a0efc9d91b7a 0xb41da816982d2 0x31c2bc8d0c876b 0x30dc1ee8041076a) (w 0x205c0ea869d03be 0x89c3d887cb0fe2 0xda454282bd1872 0x3a443a284d3050e)) (q (w 0xa8403580c10376 0x2b84555836d0e7a 0xb7468640c19046 0x1d1474888230542) (w 0x8720ddcaab06da 0x4247538b03060e 0x150c02e883f018e 0x1d1474888230542)))) (q (q (q (w 0x166455585a106da 0x1f8c40b86a503fa 0x114c3d887cb0fe2 0x134c41182a1090a) (w 0xdb43a280eb1d22 0x2b841b682c11556 0x2aac7488a210c8a 0x357467c41d58542)) (q (w 0x134c41f81d500b2 0x2aac3a280eb1d22 0x2b84150836d0582 0x1f8c24287b080b3) (w 0xdb43a28e9109a6 0x352c05041d59556 0x276c2e780fd0b12 0x2f42bc85a9018e))) (q (q (w 0x1920efc7b10fe2 0x150c02281d5013e 0x1d140758bc700b2 0xa841b682c11556) (w 0x1e5436e404595c2 0x230204fc29300b3 0xbcc4b089570de6 0x1bc20eac3091252)) (q (w 0x147c62b871518b2 0xec00c880e843b 0x10c40c7813d0ece 0x8720c7c2930e6a) (w 0x1afc510421d828a 0x2aac74886630e1a 0x2882143c51f0f2a 0x76331801d18aa))))))))) (q (q (q (q (q (q (q (q (w 0x26cc160cce71b21 0xc2c2b3805f0e62 0x2b8439e82a10d56 0x89c1b6874509a6) (w 0xb760228aab1d22 0x17c39882c10b51 0x134c57082a10616 0x3a44113836d0e8a)) (q (w 0x1f1a160c0451556 0xda62ce83078376 0xb7429d82c1121a 0x1d142698227003a) (w 0x6b4555836d1d22 0x24d2160c4e3008a 0x3c640b987130526 0x167467380bf13f2))) (q (q (w 0x134c113801d13b6 0xdb474887450cc6 0x138c01b80451556 0xa1c2e782c1035a) (w 0x2a200ec7950a3e 0x5cc02240a98d82 0x7f42ce8b5c817f 0x14d466e88130f8e)) (q (w 0x162c2f6883f16c2 0x26ac4f8817502da 0x2fc49a86370c56 0xdb415080a913b6) (w 0x6b44118aab15ba 0xc1c2d440bf808a 0xa84185856700be 0xdb43a284d315c2)))) (q (q (q (w 0x1145558e91044e 0x1d142698368850f 0x2aac748822706da 0x1b0448642c1808a) (w 0x6b414388fd0582 0x173c57080bf035e 0xa1e57081ae817f 0xaf42a182c10b51)) (q (w 0x20fc11385cf15c2 0x1d1474884d30bfe 0xa840228aab06da 0x23040c7892885bb) (w 0xc1e3ca82b305d6 0xa1c1838c3905b9 0xdb439e83450e8a 0x2fc00e8ae11556))) (q (q (w 0x18468589bc860f 0xc1c5708917057a 0xda61b682a1035a 0x63e3ca831f031d) (w 0x63c4b482f106d1 0x1cf41598345126a 0xc1c48b80bf003a 0x760228173035a)) (q (w 0x31c083810b09c9 0xacc1a28bf30096 0x1ec43f881ad1046 0xdb43a284d3044e) (w 0x2fe0228aab1d22 0x1ec0fe803d03bd 0x684273816d169e 0x2fc4b4831f03d2))))) (q (q (q (q (w 0x24d42ff8293107e 0x31143e5881702e6 0x279c2b980a91b62 0x208c15089171966) (w 0x114113866302ce 0x3a441b6874509a6 0x2aac0d6873d003a 0x17c2b685a880f7)) (q (w 0x89c57082a10616 0xdb43a284d3008a 0x242c02fcaab1d22 0x2a629d807b0ae6) (w 0x243a05fc05f1211 0x2a405f859f0ace 0x2aac1b6801d0e8a 0x2432054c57300f6))) (q (q (w 0x1d140e7853b00be 0xb04555836d0e7a 0x7600e807b0152 0x2454160856700bd) (w 0x21140d6801d13fe 0xb40848168803b 0x2d3c0fe804b018e 0x1ec43f888230542)) (q (w 0x1d1426987cb102e 0x2aac748822706da 0xf1c063402d808a 0x40a9834b069e) (w 0x17fc41f82c1005a 0x208c15087b10fe2 0x1d142698045044e 0x12e5558e9106da)))) (q (q (q (w 0xa4c0ea80591389 0xa1c1a689290762 0x12c2d180e31872 0xdb41508745098a) (w 0xff44118ae11556 0xec42ef4059803a 0xd341758795028a 0x168c0718c3913ce)) (q (w 0xa84159834501b6 0x208c570836d0e7a 0x17e0d6884513fe 0xaf441f85431c4d) (w 0xf0c0b985ff062a 0x25c1fe8ae10542 0x17c3d888370fc6 0x134c113801d00b2))) (q (q (w 0x2aac748836d0e8a 0xb441f407b808a 0x1f1c15085ff0376 0x1d142698045044e) (w 0x54c5558e9106da 0x1d1402f807b1d4e 0x1144118aab06da 0xb200ec059003a)) (q (w 0x17fc41f80598af2 0x3a9c581815301c6 0x208c1508997076e 0x3a441b68745008a) (w 0x17e55581ad003a 0x3a9c581815300b1 0xdb43a280451046 0x430c61c40599556)))))) (q (q (q (q (q (w 0x743a28ae10096 0x7602f8aab06da 0x3f9c1d8809f1235 0x27ac1a6830b215e) (w 0x1d1456180e31872 0x2aac1b682a10566 0x6b4503882315c2 0x304422801d1406)) (q (w 0x37ec6f1891a8097 0x162c5b08a4680bf 0x17a03dc9f50bda 0x1ec4d7405f8de6) (w 0x1b0431b862b13be 0x372c48d407b95ba 0x3ab2054c3b10de6 0x198c29189f516ae))) (q (q (w 0x4f4054876708de 0x246c03089c100be 0x2b741a683b10de6 0x280c0d68a071046) (w 0x15c0608845003a 0x2b841b682a1057a 0x112c29186e880bf 0x1844e085532122)) (q (w 0x11bc3318c071236 0x15c14987670c6e 0x2b740b38a071b96 0x280c570836d057a) (w 0x304022801d108a 0x2ba2030c2a1035a 0x1bcc10e81e9016a 0x18448d81450666)))) (q (q (q (w 0x12c0ba816d00f6 0x10402b87950526 0x2b8415082bd00be 0x59c0d688451406) (w 0x30400e836d008a 0x277c061807a80bf 0x2c0c36081530432 0x1cd41d8821d1d4e)) (q (w 0xc2c7f3891b013e 0xa84159879500be 0x6b450380451046 0x7450182930096) (w 0x123202fc0c1108a 0x164016800102a6 0x1ec42ff87f1107e 0x3a443a2822709a6))) (q (q (w 0xdb415089eb1526 0x7402288231556 0xb72016c04b0182 0x12c016805f215e) (w 0x6b400e8a070566 0x6bc49c402d8182 0x30400e8a07005a 0x2f8a00ecae1035a)) (q (w 0x181c3a1816706c6 0xaa016c89311c2 0x3343f4404595ae 0xdec33e87ca8097) (w 0x1f2a02cc7450e82 0x16602c859d0b36 0x155202fc3271609 0x34bc13c4061801e))))) (q (q (q (q (w 0x27e1958d9280f7 0x2a614681a11765 0x131a05ac28d1765 0x1e3461740bf8462) (w 0x30e1998eec8183 0x30a063c69b08dd 0x1b2443540c38526 0x149c5eb85db08de)) (q (w 0x2ce43a140e38c6e 0x23444678aab1532 0x7c40d18f0c820f 0x472084c42103de) (w 0xde01a8037075e 0x14bc41d88791071 0x2cdc256410b8fda 0x3842a7857f086e))) (q (q (w 0x2154085801f01d2 0x14bc41d88791452 0x38ac6de82290b32 0x16dc39888d11556) (w 0x19a4256410b8b6a 0x2a220a9c43710aa 0x58c40441698552 0x149c59981bd01ea)) (q (w 0x63e3c781370aaa 0x1c520d6c7850719 0x1f720d7c73b0f16 0x13c194878d1bf6) (w 0x13c49441bb828a 0x10cc11b85f4837b 0x5140fb854c839f 0xbf44ae41d58f02)))) (q (q (q (w 0x95c21441bd837a 0x25d40efc3d306b2 0xe14758874283e3 0x2a6463d81f106c6) (w 0x1cc446888cf1556 0x16b44ae81bd13a2 0x16fc01d8fc1028a 0x273a0f8c3290b76)) (q (w 0x3f040f880ff1bc2 0x362c6ca40ff8e5e 0x15cc4ba82a70786 0x1cc44678a3f1532) (w 0xca452981df0482 0x51442385cf13a2 0x77e07f895d037a 0x274461f83c31b29))) (q (q (w 0x28fc54c8573054e 0x1f0439888cf12ea 0x362a0f8ca5301fa 0x146c2f141f78a02) (w 0x6f40ef81f10076 0x3fc42385cf12ba 0x166446940ff828a 0x272c72189ce83bf)) (q (w 0x234455589b11386 0x5140de8dfb0e62 0x7c65298fa901fe 0x7c40fec52118bd) (w 0x42c1b542198376 0x272c7898e4701c2 0x1d044d88ba11386 0x234441d8aab13a2))))))) (q (q (q (q (q (q (w 0x42e39888cf1532 0x42c1d8875d0a55 0xd141c289cf0852 0x1cc4467853d1532) (w 0x2c3c19482b307fa 0x32242d6881f052e 0x130c29082190f2a 0x3fc0dd81f10052)) (q (w 0x25740de804f028a 0x3fc397858e81ff 0x411c2ed85e481ff 0x17d412d81cf085a) (w 0x294c29086ae8217 0x5143c081d50216 0x142a085c04f0652 0x42c50841bb84ae))) (q (q (w 0x3fc085c0a30e5e 0xd4410d8d7081ff 0x11c40b883f17e6 0x13dc66780330092) (w 0xf0c6608c3f1b16 0x208c1538a3318f6 0x1263bf861a808f 0x2e40dec6f70ea5)) (q (w 0x4ec3c783311736 0x2e40de873a839f 0x23aa0dec13b0f1e 0x9643b188f51066) (w 0x48c08f80b3048a 0x4ec4e885ad024a 0x1794396801b05ca 0x4ec0e781bd05d6)))) (q (q (q (w 0x1e3c03687210d36 0x33d405741bd8036 0x3ffc1ac41cf811e 0x7563908725023a) (w 0x3c620f8c88b0aa1 0x6f63928723037a 0x37ca10cc1cf0e2d 0x12bc015421b801a)) (q (w 0x12e1ca804a843b 0x44c2c6868b098d 0x1b405285511156 0x42a2113c723026e) (w 0xf5401d83ab0976 0x1c84391827107a6 0x156451680508483 0x31e428384df14f6))) (q (q (w 0x163412481130706 0x1c841208029096e 0x1dba089c723026e 0x92611382418e46) (w 0x47212bcda70fd1 0x2eb41b18f4f03e6 0x31840168b4f05c6 0x24a455588a70f32)) (q (w 0x305c0c988f31532 0x338c4e887250bf6 0x119c4e48bd30492 0x89c4e78a210e42) (w 0x2dba016c723138e 0x23cc457875b18c2 0xb42d68799113e 0x271c4e489cf08ce))))) (q (q (q (q (w 0x338c39089d10e4a 0xb612482270e46 0x3df40668bc90fd1 0x7ce391813705b6) (w 0x89e39188e3026d 0x1964037821b10e9 0x7cc11383830b0a 0xb41248723026e)) (q (w 0x1afc113838280df 0xb6124802d00de 0x1552037cbcf0705 0x1d0c1b18f4f04ae) (w 0x2ed46d385888437 0x225c54c84650b5a 0x1c9410d88e711c2 0x28845e9872113a2))) (q (q (w 0x86e3918137058e 0xec28e83ad0e29 0x3cac3e081490506 0x318400b87d712ea) (w 0x1c8410d82910f22 0x4dc32980250052 0xb431f86330e46 0x1c4411d8dfe8293)) (q (w 0x147423a850901aa 0x8147628dfe8437 0x86c24c845d01aa 0x13540da8295151a) (w 0x1c8439280390a3a 0xe63198723026e 0x1c0c01c806f0aa1 0x5240af8cf50fae)))) (q (q (q (w 0x194c05287210e4a 0xb1c510863f0c66 0xe63918137005a 0x382c102817d03a9) (w 0x3da422e90d500a2 0x194c01485510aaa 0xb401c8723026e 0xb431f8039013e)) (q (w 0x24bc12989328073 0xcac6c985d280a3 0x1c840388723005a 0x27e63085d280df) (w 0x1c8403880a58e46 0x1fa467a8da68293 0x25d479585550226 0x1c403781490fae))) (q (q (w 0xb456b80390e42 0x912037c723026e 0x7cc78c80d31dea 0x1c8403687d712ea) (w 0x4dc2aa806f0072 0x12c10e40718e46 0xf3c177862c8097 0x1c8c47a88f31052)) (q (w 0x3fcc1808ce30e42 0x1c42e9804b04b2 0xe439089d10e4a 0x1c8c09b802d15ae) (w 0xce44e8407180de 0x273c4c58ce30e42 0x1c8c09b806f128a 0x16242d682008227)))))) (q (q (q (q (q (w 0x155402580071b4e 0x274439280710226 0xb456b80390e42 0x1e0378723026e) (w 0x242a025c4cb14ed 0xa9c5a5898b05ee 0x25d412c869b0316 0x81c5388d3b2142)) (q (w 0x1e4007802b1896 0x338c2a8855508ba 0x1e744e887250cce 0x1bc01c8ad70096) (w 0x1c197873b0e42 0x1c8c09b802d0c72 0x5f41018e6680df 0x3c0158c4b040e))) (q (q (w 0x15442aa845d00f2 0x1c025806f0ba6 0x1c94016803915ae 0x1e39181370e42) (w 0x1f7c6d68f191931 0x5c20c88271156 0x4dc2a8909716ce 0x6f4445402d8e46)) (q (w 0x154401690b3039e 0x209a016c723026e 0x18d432b818f065e 0x1c8c09b802d011e) (w 0xe60d68240805b 0xb6003802d0e46 0xe63918039000d 0x217c47a8a211179)))) (q (q (q (w 0x22ac2c285ad08ca 0x7d43268039015e 0x1c844e887250cd6 0x3da42258555035a) (w 0x4dc0038551005a 0xf4c0c440398e46 0x37fc80290530b5a 0x112c4e8864d04c6)) (q (w 0x8ec11883590aa2 0xe433184c7047a 0x15440168f6921aa 0x1c8439280070aaa) (w 0x3822003c723026e 0x20c0e3402d8476 0x2d2c6c086110792 0x1c6c4cf890b05f6))) (q (q (w 0x2e1430a8b810c32 0x64c3ac88f51066 0x1d3c36b80ca8073 0x15543c2880d0e96) (w 0x1be0f2802a8097 0x1c84391804b0ba5 0x273c20d89448097 0x2a3a065c06d00e3)) (q (w 0x24a40c981730136 0x25143758c611216 0x15c06589c71316 0x1c8c2a885550896) (w 0x1c8467189d10e4a 0x1dac494409b8096 0x1b7c4e883fd18c2 0x32e67182f10e42))))) (q (q (q (q (w 0x2f0c1bb80990ee1 0x32c4c583bd00e2 0x273c4a2890b05e2 0x1b43908ce313a2) (w 0x2ff428480b08197 0x2c631985270832 0x395c745869b03e1 0x338c39089d11316)) (q (w 0x2bc392809b0fbe 0x44e49487230096 0x4de31a832f0cad 0x526025809b1252) (w 0x4f420f82e90b99 0xe5c25384db00de 0x1e3c003872114a6 0x13d20afc7df0096))) (q (q (w 0x242c00882fb0baa 0x338c0a48193161e 0xcac0af82c902ce 0x12c04d81370226) (w 0x44c2708633133e 0x271c025809b026e 0x109c3ad40118e46 0x24a40c982f508aa)) (q (w 0x271c4c583bd0d42 0x395c494404b9396 0x392437a8a508137 0x227c4518aab11ee) (w 0x1fdc4738e488227 0x1f4c5148169149e 0x23cc44b88cc826f 0x11b409b86f511ea)))) (q (q (q (w 0x841a3811315de 0x26c44cf85990bda 0x26c35b86b51386 0x1c494819304c2) (w 0x262c671872113a2 0x12c4e3806d139e 0x338c39089d10e46 0x1c8c4e3404b8022)) (q (w 0x1fdc0ac85008137 0x1e1469485ed1392 0x1d6c47a88970ba6 0x26c44c5899f077a) (w 0x23c4e5809b0d42 0x274439287230096 0x441308ce30e42 0x44321404b800e))) (q (q (w 0x2722025c04b011f 0x1fdc47a89cb1a2a 0x38044ba8bd3054e 0x9846718723042a) (w 0x1c844e880070022 0x2512089c78500da 0x2f4c3fb8137853e 0x1a843ad88f504c2)) (q (w 0x56475c8ce08293 0x1a843ad88f50292 0x98467187250e46 0x274404d80070022) (w 0x272c08987850e42 0x1e3c10c411380da 0x2ea43318377113a 0x6ba0a4c9d1162a)))))))) (q (q (q (q (q (q (w 0x1e3c3198527039e 0x52434d86a11396 0x1c844e887230b32 0x273c089809b0096) (w 0x2c3405741498226 0x524728878f0c66 0x274404d804b0226 0x27445b7898b0e42)) (q (w 0x1c4e18ce30e42 0xc0a025c0111362 0x12a04dc32b1b26 0x87a052c721014a) (w 0x23d42be857b18f6 0xb92057c88511ce 0x6c047804b0e4a 0x12c04d80a50037))) (q (q (w 0x27c494408f8e42 0x26e02587210e46 0x58c28384250bd1 0x149c6c984190162) (w 0x5c2e987930c66 0x6e402587210e46 0x6ec1b0409f8136 0xabc61085570862)) (q (w 0x443928a870f8a 0x26c0dc808f0f26 0x27c67a8145066e 0x125c62f408f8096) (w 0x1e4c04f8ae5011e 0x6e400d408f8096 0x192a00dc09b011e 0x26c44a28abb14fe)))) (q (q (q (w 0x1c7c765882d0b5a 0x198c4ba8eb90786 0x55c0cb8afd06c6 0x1c844e887251ade) (w 0x1c008826119c6 0x2f4c036865d0f26 0x1c8c025801b1bc2 0x1c940608eb8811f)) (q (w 0x1b402587210f4a 0x228c457409b8036 0x23c19a809b0fb6 0x1b46f0865d17a6) (w 0x44130804b0036 0x4600387250e46 0x1e1c3918cd317a5 0x4465b89d11d96))) (q (q (w 0x25d200dc721000e 0x1c844e883c3185e 0x1972025c78719c6 0x1e1c036801b19a6) (w 0x2d943d0401b8096 0x33ac33286d90f46 0x27242c585371702 0x272c4e289c3138e)) (q (w 0x23dc5c288a7117e 0x19743b188f511e6 0x12c00d81d31df6 0x32dc67189d10e46) (w 0x1b439080070022 0x12e1ba84688037 0x223464a812b010d 0x12c3e185110b26))))) (q (q (q (q (w 0x36e43d187ad0fce 0x9b417686a1032a 0x162c29b83bd185a 0x270c4e3898b1396) (w 0x20a44798945138a 0x23e444788f51066 0x12e12e88fb0f76 0x338c0258cc30fed)) (q (w 0x2744391825d11ea 0x1c840038011196e 0x12e392806d0036 0x1b400887250139) (w 0x21c207899e810f 0x12c4e389c5161e 0x330a025c0110e46 0x12c13087f70e46))) (q (q (w 0x1c8c00d825d11ea 0x4465b89d10e4a 0x6e0368721000e 0xa9c4ba8215026d) (w 0x125200dcce30036 0x24a40b98af706fa 0x338c14f82e107fa 0x32dc47987590d42)) (q (w 0x1c00d89cf0022 0x1c8c4e3872113a2 0x1d6435089cb18c2 0x1c8c4e38cb711e6) (w 0x1c844e880070022 0x26c406585d28097 0x12c5558561063a 0x270c67182b305e2)))) (q (q (q (w 0x1c1708723138e 0x273c3908011138a 0x196a025c90b0036 0x1d1433183630982) (w 0xe42fd869b0e82 0x31846c989290326 0x1c8c4e38cb719c6 0x2744008800705c2)) (q (w 0xcac00d89cf0e42 0xe6555804b128a 0xd6a036c01b0481 0x25d41d883850302) (w 0xe44798c7b0eba 0x2514195806d0f22 0x1c65b8ce30096 0xe639089d10022))) (q (q (w 0x4e464c84b10055 0x1c241ad842d0fa2 0x982025c6930412 0x135c410857b0aa2) (w 0x1d1464c88e1094a 0x12c1b18f2b0712 0x1a6c35089cb0f22 0x1d644ba83b11392)) (q (w 0x23cc63d875d182e 0x271c4e18cb719c6 0x4400382e10e46 0x6c4e7872113a2) (w 0x24a2025c039066e 0x271c6718c6105de 0x4544a2804b0e46 0xe40088cf51fc6)))))) (w 0x1c8400d87230ba6 0x73 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,2040027),(4,981874339568910491),(5,981891931754954907),(7,959373385405841557),(8,2040033),(13,2072825),(14,229256563482677),(16,563006582632587305),(17,224855228514332),(22,1067465274222354605),(23,13503521126143666995231),(24,11216124843407670870056),(25,222656339492894),(27,9371810783939551117471),(28,2040001),(30,13020446739),(34,117111478648988),(35,8458710684609197356187678014717976),(36,9408924951217289158816),(38,126033542186047456325828627),(39,905329640121639065),(40,8855473075662380572712),(41,594281949503743001960624095282),(42,873787398487720084),(44,14943574136288721772588),(45,22971509232241996432949276),(47,869297544567791780),(48,117111008960674),(51,873787398689071253),(52,873797844385079445),(53,2089179),(54,2040048),(55,130306423488668),(56,9297969730905891594260),(61,945878073062303178507988336680),(62,116558635663509),(63,596757225156414555084433989785),(64,10625756950164750401559),(68,61662338058802992224895112),(69,123160269275287),(72,100066498117783),(74,100066498166935),(80,123160269275294),(81,959377234502000793),(83,864795044787560597),(84,58337460022478833701904520),(87,69787045954241170062310506688938434612),(90,58337459977440638203617416),(93,9372081028507381202968),(95,130306423480475),(96,139103321989307),(97,8892235973167320187033),(99,8892344063958034227311),(100,581898014126351560573459841174),(103,873801142920011931),(104,8781690621113876734121),(106,986394983572717723),(107,72846562137745039782396073),(108,1157557611157397679),(110,1080956278068961333),(113,77380661380305077797396649),(115,53175285961242823747539360430483111965),(119,9150269673678358126647),(127,7416460412427028340857),(128,11437233557518980227103),(129,114854815871939288167710774),(130,210015244001311),(131,7647102304213958635494433285324908),(132,5213153742139295092640780224110728),(133,9408744807231992832121),(141,58035154640958701725081668),(142,76773873942032803559751850),(152,1486240109874995269),(159,9335011878531266683028),(163,574474001110883039772300050585),(166,8781505959233354866731),(168,195720317820963),(169,118781573954090989240541253),(170,71636714043979869497786549),(172,140754468823227),(173,1603398571909218325),(174,130306356609221),(180,218257487749171),(181,959373384130699413),(183,140754468430005),(187,1153052911347556512),(194,544971292999589929),(200,572013781887344681),(207,27039163090644271860111624485225753635324315271192),(212,15385147566257502584885),(213,71032915225967506482290846),(216,9445800424966601416864),(219,314474551308705530535108558868),(221,131953275003048),(223,195719647174733),(224,126034317106945981642252308),(226,3357681261968605069340),(228,10920972421984172711944),(230,70124486763725866201800840),(232,8855491114249071943764),(235,58337681405931763935813792),(236,563012080190791721),(237,1058450378587398298),(238,16644833476),(239,4612231016110814306360),(240,123159531028601),(241,7822239208911122407465),(242,15906545869),(251,945879888628059184158852177951),(252,70124818809623892515430536),(254,9445746388368881098905),(255,213312839983132),(261,13872906412115916431444),(265,8707921659766498492578),(267,7527118359970660556956),(273,126941897095516477280682037),(278,8633832901060040597566),(287,13872960466307232743545),(289,959379434062127257),(291,115463336817676664395079716),(293,9298113881829974696000),(295,4464382312605236477972),(296,13578415989046484197455),(297,69827377897575),(298,210015244501039),(300,1144019870952112191),(303,846779545894019226),(304,14631469139),(306,76775607953990680858509482),(308,8560329698827103183043),(310,11437274093764252966934),(311,34155032438498081972142108),(314,1139513522208940053),(317,1080992565509857332),(322,60153611234756722313895573175625154594),(332,131954281685163),(333,107603253436816251594113076),(334,195724143591492),(342,1860040527677186083),(343,860288694569083016),(344,1878102211830980715),(346,126035128889809657284673589),(347,841827035144225548489443401765),(354,9298023806544864845878),(358,14228111443),(365,1085498367852109997),(368,138553499271261),(371,140754468643009),(401,15975173135896869732384),(413,9372081002115880681535),(414,1053937981793280162),(420,100067638714425),(425,1058472919582498986),(426,9408924974309583626430),(427,63145794036036813738325138322032697385),(439,1711436585461309485),(441,107605761648993897411944493),(448,22971952030670855738851356),(462,139101912703165),(463,140754468872405),(465,869297544567824553),(467,8855491066420986871864),(468,14228742341),(471,927844889882189994),(482,37782916652443498103365680),(486,29017651170518961222033452),(498,8707921668563799457955),(499,140201558532283),(500,1039988414573691540150566764600),(501,1139541563380555949),(502,1153054010859307215),(504,1013431975908974745),(505,1144019871287689398),(506,140754468716763),(507,70126183976784384207691929),(509,1144028117624897718),(511,7084306412612870471737),(512,1892406),(514,1765473183786131486),(516,8301994212603360493704),(517,8707732500335073534116),(518,127001713713209),(520,206723689160769),(521,1080980472224227440),(523,8301994186211859808392),(529,9371900854832250650687),(540,14020606465495427686492),(541,9408924951216685138086),(542,1117002671704187049),(543,1612398076529352807),(544,126034132625999394608021571),(550,195717969240100),(551,14499451614501533876242),(553,229253677752355),(567,8892402623947866644649),(568,117111680049324),(573,13624737991),(574,8892344063958369771673),(576,8560068465856640999560),(578,208915598319661),(579,128657559036058),(580,126941897095547263807635509),(584,36572404385815282674188308),(589,38387859366772102945759273),(595,1085491219013312672),(597,51177793126404014430159200165374083108),(601,63478344428853673424253514697448718366),(604,1711436585461620827),(620,8781708644858772078762),(630,7707630123939681408462028938928172),(631,11476992165),(633,6247190154822971281194417232568344),(636,37782916801080430097506354),(637,1044948926493917320),(640,12483739699),(649,111225344855146434646253609),(657,132507192058014),(662,77379554409009875885883551),(664,130306423758996),(665,93090424430650735255265330),(666,218259165700130),(668,4464575970687882510377),(671,959378883769442473),(672,14021128846213328314451),(674,1067470222628659369),(677,76168968220261088685293666),(685,9371765728147974070329),(686,9445872503451561664681),(687,927847638929727662),(690,131407411994782),(696,117582129842010983993188398),(699,16644636824),(705,869298094726267039),(707,14094177265709348806766),(712,1058449279075770522),(720,1711436583582212125),(724,29017651170518961221894172),(728,9445818456959444435102),(729,9298240003517442941000),(732,1013423178809458849),(734,1058448729051619482),(738,1324112719359836199),(739,1085498917474017439),(740,7010586999661312336025),(741,122608902586519),(744,74961223172453498382483625),(745,139654890127590),(746,1744965),(749,140202833862830),(750,596759038692803510105420464289),(752,4686017992405652463672),(763,846777347407585433),(769,846777347407716521),(773,1139540463197888700),(777,594269556538388465365521072288),(779,815247751231381667),(782,9335110964320541302937),(785,72846082535912671599263897),(791,72846340749793457857699976),(804,1720444883556851791),(807,554661519984109810914585419912),(808,12483723315),(823,959367338091905177),(827,69293758047160790948467864244087668764),(829,1711436585461260333),(832,1153045213960863901),(833,117111679975577),(838,7416415369282519769238),(840,138554573168874),(856,1751970081485447198),(860,118790096345335697382801426),(866,1878047777616207907),(867,11363577186163292930067),(872,1720444884026400815),(873,1720444884227727407),(874,1153054010859135071),(877,77380661380295731948413097),(881,792358093870198121375482757176),(887,72846451614928575923609761),(889,8892344059559786389657),(890,1720444882751332383),(892,126941897095547263807578165),(893,115463853326546462927396895),(894,1117020815391006889),(895,140201558548671),(896,14094924830806597451855),(898,9372081028507381448758),(900,1071985916682657967),(901,9445881514501254660270),(921,72846082585455016682127541),(922,113262651236535),(932,6973698017312745242760),(934,8892375592454497812616),(943,72846340961476385917362334),(944,115463336817676664797782057),(946,1711436583984865309),(947,8892393616748611903657),(948,64382458059931005006037128),(950,11474834137196511273001),(954,959370087005331609),(955,115464222261397151128420383),(961,4888635186667774761822311968743577),(979,216058464321554),(980,26374594578),(981,218257487577106),(983,55617340003330373889319048),(984,220457182003228),(985,224855362748446),(986,544994935116857380),(987,229262469464162),(988,3481897),(989,3547457),(993,213310356422684),(995,217708402933788),(996,13135135721761327120452),(997,222656205258780),(998,119988027662287466500734994),(999,213860246470686),(1001,217708537167902),(1003,1144037462735388731),(1004,72844901930781155104465056),(1006,633901773527511777319536885920),(1007,14295670941),(1010,103366643802266),(1013,3186971),(1018,1080967826297438376),(1020,4686036004055584063548),(1021,1603335349118459940),(1025,3252519),(1028,9445746390017544257688),(1029,1711436584052072507),(1032,3219755),(1034,8707921675710759395486),(1041,3416379),(1042,633887567320965733768578203806),(1045,11363640238757300838436),(1046,3547445),(1047,7822239234750920949799),(1049,3449143),(1050,61058059683986560047562900),(1053,3416411),(1054,4612231004014105788445),(1055,229254751731762),(1056,122608164495519),(1060,8670888555083097137327),(1061,14315177848892333588552),(1062,1153045214564720793),(1064,16107151469),(1066,3219787),(1069,229256563843149),(1070,3252549),(1072,69787045954238449462639976368631619628),(1073,13909408017268712341533),(1075,3187019),(1084,3416405),(1085,138554573168797),(1086,59152836550375828698353982977071194140),(1088,1387144423317872681),(1091,191869879681052),(1095,3514721),(1099,3449189),(1105,3481959),(1107,3416427),(1109,13624737989),(1111,13208922725544896036974),(1113,37480832969676653955743772),(1117,959372836052836505),(1119,3481969),(1122,9298240007917838893258),(1124,37782916629923850497703956),(1129,563016481458847800),(1137,14295851208),(1144,16644833432),(1233,9372081028507381694548),(1285,112161730027669),(1287,8892389092256921264297),(1288,16644833492),(1291,15034024057),(1292,864791195288543289),(1296,15704498285),(1297,544989436484976690),(1299,38388006945207401260163094),(1300,215509513912350),(1301,2877989338365145890834),(1303,1711436585125814325),(1305,1720444884026351671),(1309,139104127639708),(1310,195724143591522),(1311,3383607),(1315,2804202360970796040210),(1316,8855473066866287550488),(1318,167680623869980),(1319,216059135492124),(1320,2878034374362090684444),(1321,112163139592373),(1322,1144046262788341919),(1324,93695551328666912121307177),(1330,4464621033075992297528),(1331,3088741),(1335,130305752391836),(1337,1076469725167837367),(1340,1630365194897940522),(1344,9372026955621683495024),(1345,3383655),(1349,140204713017537),(1350,104466155413658),(1351,195719982514212),(1354,4464621033075992174633),(1355,544996034964029478),(1356,3383679),(1357,3137913),(1358,4686017992406457630776),(1360,4464364296557258113044),(1361,869298094726373546),(1362,77380144655277889508679840),(1364,1148524020402397338),(1365,3416445),(1367,14295867587),(1369,4464607518428148195369),(1371,1139515171880214682),(1375,1067456478330593434),(1376,1603350194404778020),(1377,1711436584387567645),(1378,210015244378174),(1379,9371950397727291392174),(1380,122608030015637),(1382,896282853212880934),(1383,25703686200),(1384,572023680512041015),(1385,102815746965567),(1386,3449209),(1387,14295867593),(1389,139104396091548),(1390,3416421),(1391,572023680512278584),(1392,3416373),(1393,210015244394575),(1395,1612398075388420194),(1396,113262516822174),(1398,1612358493171146790),(1399,196819494158374),(1400,196819964190790),(1402,4685981960308353646633),(1407,11363446581224343371796),(1410,869297544769216676),(1412,1711436585461358651),(1415,14295670937),(1416,1720444882952658999),(1417,3137917),(1419,27918278712),(1427,16980517057),(1429,945824577541351404649922805790),(1434,1711436584052072501),(1438,11806208973589176557600),(1439,11363460092572981239833),(1441,1711436585058705461),(1444,195720653922372),(1447,208915598762044),(1448,105563922063512),(1450,139100771754093),(1460,33852800929542432855785502),(1464,1148557009375559868),(1465,1603407919570575428),(1466,1720444884228071518),(1467,13577312605488510672937),(1468,1062978718233215141),(1469,208915598368813),(1470,1603398572244901929),(1471,11363464596172608708628),(1472,1612349146650828835),(1474,3449191),(1479,77379554359467530467483801),(1481,1603340847884443689),(1484,126038375449184045097173028),(1487,563016481458626613),(1488,563016480049299512),(1489,563016481123303480),(1499,8892344075503443386521),(1501,1720444884026400827),(1503,1657393389933281360),(1504,8892375602350102462600),(1506,13577312604387119996969),(1513,15705358435),(1517,11437274092115052650534),(1523,544968543952085028),(1524,1062978717293699247),(1528,1080994218401947820),(1530,107606351922296704683540516),(1534,72846562326919315621159088),(1536,8301940162808614428822),(1538,123156108107928),(1539,70125113998057619821199513),(1541,13423018105),(1542,8486367065098930667583),(1545,1058450378654703779),(1549,1711436585126076507),(1558,11437553318590417379366),(1559,140754468479163),(1561,9445818464106941358256),(1565,1720444883153936415),(1567,115463853326510728799469615),(1568,1612347497383321641),(1570,1711436584387518493),(1572,1058450378654703789),(1573,132507057873052),(1574,2367765),(1575,7121298999197035692195),(1576,7416419872882147139732),(1583,1153045213625196697),(1591,9187383865151929393302),(1593,1085491220154286273),(1595,72846082535912671397879968),(1598,1711499815500619836),(1599,195720318378052),(1600,14094177265709348806750),(1602,131405465313438),(1605,1603343596663513133),(1606,115461271264297046370148446),(1608,918838790139060378),(1609,126458804101314),(1610,106389051217826614904102937),(1612,1085498367852232860),(1613,8892402629444485013660),(1618,89464975092337560468619289),(1619,14228717689),(1620,819747501359702073),(1621,959372835851509917),(1623,96718677547955176495046704),(1624,1044957722989633672),(1626,9408852909567780593817),(1627,139653010899039),(1629,1693453527530406009),(1630,9372026958920352137279),(1633,1884259),(1634,126458065084500),(1635,15385620501941931622450),(1639,51509836377268881955445993092006739986),(1643,104575551794423932041486355),(1646,27505866598602031528951835),(1649,2039862),(1650,206716306628649),(1651,38386272807148185243189276),(1652,1603350193733214249),(1654,1053947873505157184),(1662,65138175664023890492845746448629006360),(1663,1720444884228071486),(1669,1744917),(1671,124835942883499305475727394),(1674,14093884491596361588791),(1679,139101912670389),(1688,13909417057456738754619),(1689,138554371817629),(1690,93090424349583742737989661),(1692,9372062987717371166783),(1694,846777897163497635),(1696,1917027),(1706,3136257265096450080786),(1709,67706930276891641863372936),(1710,26106159122),(1711,544994935116832809),(1713,8892375602350102446216),(1719,139103321989308),(1722,869299194237984938),(1724,1013431974902620345),(1729,7018411948854286449054533474811925),(1732,14021128846211247677481),(1733,115463853326510728799469599),(1734,104576178997238185388007450),(1738,115457101678586854822494238),(1740,1067459227311104173),(1741,72846082585455016682102953),(1744,139103993036956),(1747,98966449619093),(1750,14698496159),(1753,92367097372725),(1755,1053954476615459010),(1759,1139513522209980564),(1762,752167665607172152),(1767,1720444883825385534),(1769,1720444882751307807),(1772,208915598417965),(1773,1062978720179380399),(1775,2804202359321729925138),(1776,139103993340097),(1778,140204713017569),(1780,9445602264932790018197),(1782,139104396083425),(1786,544997684500004920),(1787,11363685296194319745077),(1789,1085491218744877216),(1790,1153054010859307209),(1791,842268249215500451),(1792,140754468823221),(1795,15704399981),(1797,112162871140533),(1798,918837140670292132),(1799,1062978718233223331),(1802,1139515171880214698),(1803,72846562344937564031951017),(1805,869298094457921684),(1806,8560325192478562525320),(1807,107605761446326966176481300),(1808,6789221562228831101064),(1814,810731503931039785),(1815,195721459228708),(1817,138554573144173),(1818,140204712927420),(1819,11806407135271785529389),(1821,14093884491596361637947),(1822,1657386792527847503),(1823,579425459442470088278474219604),(1824,1711436585125814331),(1826,1720444883556614191),(1827,1720444884227645487),(1829,131956831412335),(1833,140754468872427),(1835,4685968447310448222249),(1837,206716306726953),(1841,11216124833512066236456),(1845,1720571878760570927),(1848,14295834819),(1849,140204712665269),(1851,195727364816999),(1855,959370086870974617),(1856,1071986469458370723),(1858,139104060137653),(1863,10920747242002669969446),(1868,810737553594581141),(1869,11437553315291949621286),(1872,614076294640320205283031974036),(1878,195720318345284),(1880,1080966173539803194),(1884,102266796671027),(1885,68623971425746554798507030023783464990),(1886,873798943896707223),(1891,1004412131129745566),(1894,70126220762172394527023240),(1897,864788446912536744),(1901,873787398823288983),(1908,4612231013360290193464),(1912,1058448727910678691),(1924,1135006073419169829),(1927,4464553463685533098037),(1932,132507192090782),(1936,105564391546937),(1938,614082641869839596455638401188),(1940,139101912670395),(1941,112163139592379),(1943,756688308402659385),(1944,8634112120936322236466),(1945,1058459173606678686),(1946,206720266608705),(1947,563016481123041336),(1949,864791194214801465),(1952,9335110950575706284185),(1953,72846562344937562890952873),(1954,72846488553457668425375913),(1959,864793395117137981),(1964,869298094726373530),(1971,8301940156211544694937),(1975,1153045213423902880),(1983,29017651170518961557438492),(1988,139104060276923),(1990,15034122392),(1991,195729177788484),(2004,959372836119945369),(2010,846776247090618516),(2011,206716306726967),(2016,1085491218744877209),(2018,869298094457921700),(2019,64382827035356422594650261),(2021,4464621031426389106729),(2022,1053968770869780564),(2029,8523323606392395554974),(2033,15034122440),(2037,72846562344933714600403120),(2044,206721072300153),(2049,231463305691204),(2052,1693459025222631545),(2054,9372081032906099441784),(2061,1080966177231274111),(2086,1080992568865448047),(2092,9408924974858399916207),(2095,16644735128),(2099,1085480772847411358),(2111,959373384130732181),(2112,7859231816388424515733),(2120,1085491218744877215),(2130,129758144315567),(2137,14295474329),(2139,1720477320760639553),(2141,8633941017688607113279),(2145,105561236906037),(2147,140752589160543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2440891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c7f18c6f09dd 0xd7c16483f90242 0xd8c05e835b0fca 0x202c3a2857d12ea) (w 0x20ec4e1872504c2 0x2aac59a89450662 0x27446718b1111e6 0x262c00882e1196e)) (q (w 0x273c39080070072 0x2cd44a28b0f0036 0x338c58888f31556 0x441708cb713a2) (w 0x1c8400380391316 0xc2025c01b139e 0x21c434d85171cae 0x198c40e8a4f0e22))) (q (q (w 0x18cc3a080590cfa 0x267c135822106f6 0x1b7c20384030a1e 0xbdc0978c950ad6) (w 0x1eec025890b00da 0x23e447d8aab111e 0x273c1de8b1111e6 0x270c4e382e11316)) (q (w 0x338c4e88723138a 0x6c01c8007196e 0x30ba003c0110e42 0x32401540118ef6) (w 0xd6c54684b703b6 0x34c243401b81a6 0x48c00d8dac8063 0x34c2c48031024a)))) (q (q (q (w 0xc651087408037 0x17a01cce0b0fc9 0x6843a4404b82f6 0x1b61cd8d6e80bf) (w 0x28ea043c22d1315 0x494763408fa166 0x2761ce860a8137 0x27e09d8edb0165)) (q (w 0x2963e988030331 0xea058c6a71451 0x3fac28f85250a5a 0x2f6384870a8167) (w 0x3142064c6370f05 0x17c3a840cb864a 0x117456d802b02d6 0x1544859879f08c2))) (q (q (w 0x5419283f50aaa 0x28408c80b880bf 0x6da045ccb10116 0x251432889cf060a) (w 0x193c02f83b700ae 0x4e44ba80b71316 0x2844859801b011a 0x1bf4045806b13a2)) (q (w 0x1cbc4788325002a 0x7e40a5401b942e 0x54192801b0076 0x1bf450888f12166) (w 0x11200dc72f142e 0x17e0d281ef0502 0x22e23085190945 0x2860f6823303dd))))) (q (q (q (q (w 0x2840d08ebd0ed1 0x22c01584fb08ba 0x1a32045c015064a 0x22c00d803b011a) (w 0x284485986fd00be 0x23c450b8015064a 0x2b3424f401b8e5e 0x262c4a2845d060a)) (q (w 0x68409c807702d6 0x2e405b89c70316 0xabc046872b0b92 0x285c00a83251422) (w 0xea046c72f11e2 0x54192808b00be 0x23c48598a1080bf 0x23402f408b8e5e))) (q (q (w 0x1cbc50888f1142e 0x2a475e405f8116 0x23619280b71ab6 0xc14050cdf51391) (w 0x8dc4c583e50153 0x5e40f380b50456 0x1dc0b589450342 0x118422e802b011a)) (q (w 0x541928a110896 0x22c00d872f11e2 0x285c02f86371396 0x6c39781dc8037) (w 0x67c33a8d5e8037 0xafc161871b06ea 0x7640b9888106e6 0x284402b8077128a)))) (q (q (q (w 0x23c404b8a170906 0x2b8456e830f0e5e 0x396c46b87b911a2 0x22e587894480bf) (w 0x17e508805f0aa9 0x19cc39387d70955 0x18344e3871b0cea 0x15442258a8f0c12)) (q (w 0x2b840b982b307fa 0xc2439888d115ba 0x272c00d8a111252 0x28c4a2408d8e5e) (w 0x28444788a17011a 0x1cbc02f408d8e5e 0x6c494808d1316 0x20ac0ad405f9396))) (q (q (w 0x33f2046c3770586 0xa8c1528c45089e 0x330c6748a8f1732 0x1ee4046872b138e) (w 0x235c56e8aab15c2 0x27144e7873111a2 0x2a3a051c1730612 0x5cc39589c70baa)) (q (w 0x2c9c7fc88d115ba 0x17c36f89290146 0x120c00d8b0f128a 0x28444788097142e) (w 0x5cc550401b8e5e 0x2dc2051c92900bf 0x30b44e789d10d1e 0x7ac4c5818b06ee)))))) (q (q (q (q (q (w 0x28fc15f8167180e 0x2344467836315c2 0xbcc14f8731049e 0x273a05ac28f002a) (w 0x12e433180b78ea2 0xd8c56e8aab1d5a 0x270c398824f11a2 0x18c437e89cb138e)) (q (w 0xbcc14f872f0c6e 0x19cc05b40b98896 0xd8c56e8ead0cc6 0x272c398824f11a2) (w 0x2de14f82f30896 0x118405b80b50d05 0x1d3205ac9c50172 0x68c24040b788f2))) (q (q (w 0x42cc015855502d6 0x2e400a845d08c2 0x257405a89c7138a 0x2d62a8855500ae) (w 0xbcc05a8d0b0145 0x6c045895d053e 0x1cbc4788a11142e 0x1cc4533860c8037)) (q (w 0x28e56e8b7c8117 0x272a02fc30900bd 0x6c3a787890142 0x3ccc26c40a18896) (w 0x178c2c481270a36 0x32042c385ad0d36 0x1cac1f9809113a2 0x2b7454c8ead138e)))) (q (q (q (w 0x164439888d1119e 0x1d483f80f101ea 0x112c22e80a11476 0x1d3c3c686631c6a) (w 0x3e3a048c5510036 0x1cc44688add0baa 0x1d46d08adb0143 0x1cbc3a880910aee)) (q (w 0x3e411e806e8123 0x1740318a46816b 0x2e64088a2880c7 0x2962078c7f50859) (w 0x182207ac29f0eda 0x1f3c425411388b2 0x4666ae8608822b 0x28a208acae30229))) (q (q (w 0xd6a090c6f504aa 0x4542eb40cf819e 0x10406f80c4822b 0x4ae1078ad2824f) (w 0x1f3a097c03f05ad 0x2e3a09bc6f50c92 0x1cd439941498526 0x52e18b85250a3e)) (q (w 0x26920abc0331039 0x176c2d8415b8ade 0x184a0afc3df07c2 0xe141e8842d0f2a) (w 0x1f0a0b1c1450636 0x13ac3a187cf06f2 0x19e428941818dc2 0x50c57480888313))))) (q (q (q (q (w 0x366c5298aa5022e 0x22628f85250f2a 0x28fc1dd81010805 0x40646d87bb119e) (w 0x18a08bcf2f07fd 0x114456e81c11916 0x5ac04f406388ae 0x7ac0a381a30076)) (q (w 0x1184840418f802a 0x32120cbc5510aaa 0x197c32d8a550a0a 0x67e03589c28333) (w 0x66a0d2c01d162d 0xaa416a41ad82a2 0xeec514415182a2 0x6d61498622835f))) (q (q (w 0x6de30382b90e85 0x6f62f687010ced 0x5142538a531f51 0x71e55780608383) (w 0x1bc2a884d70cbd 0x50c625406f8052 0x19f452741438166 0x74e1e9855e839f)) (q (w 0x33fa0eac29f187d 0x62c0a641d98762 0xd9c5ed8caf0696 0x1764388414d854e) (w 0x76e14486630e1e 0x36fa0eec61d02d5 0x7ae18d8ab700fa 0x38d46f280b50aa9)))) (q (q (q (w 0x208c1d9814c83e3 0x1eec4678a3f11a2 0x39c4030414d91b6 0x65e738819680c3) (w 0xfc09986b90fe5 0x100c15e81010132 0x1eec4688ae115ba 0x28fc136829f11b6)) (q (w 0x18742314099919e 0x9e01380750aa6 0x181a080c69b1b89 0x101a099c16716aa) (w 0xc9c0c141f3820a 0x7d61c282cf0596 0x1eaa0fcc3c91c89 0x46674201854a))) (q (q (w 0x656282a7008e 0x11e68f85f7042d 0xeba097c043025d 0x197c32d811d0a0a) (w 0x7742aa411d97d2 0x556705815483bb 0x7ea038c0711315 0x58419e40b98172)) (q (w 0x3c6078843082c3 0x35e10783e301ad 0x2e8a05ec77d0179 0x148424e41fb8b32) (w 0x82600389cc8407 0x1c3c293843d0c81 0x1c145877d20b2 0x85e0718576842b))))))) (q (q (q (q (q (q (w 0x10ec00681b30666 0x8543428655097e 0x1704393872900d6 0x1c2c1aa86ef0092) (w 0x1ae003877d0d7a 0x38c049847f1069 0x27320d9c77d0666 0x6cc1a08fc1194e)) (q (w 0x5720d9c0070ab2 0xd020aecfc10aaa 0x3cc0d9815d042e 0x326410683991bd2) (w 0x10bc03586610cb2 0x17042e1828b0092 0x1ca41aa870b0dde 0x1c3be86bd0e4e))) (q (q (w 0xfb2035c77d02be 0x15da079c77d0b82 0x3bc4cb415d800e 0x3be0038f3b12d2) (w 0x8240afc2f91315 0x140451141b392ba 0x2c3c0d28944841b 0x83416689cf12ea)) (q (w 0x6cc4e6815d0bda 0xfda0d2c0070eaa 0x1b6c2ed41b38c6e 0x14e4494820d9bfa) (w 0x694293895d0a02 0xec407983e71ca6 0x2734394877d00d6 0x3ce39389c7000e)))) (q (q (q (w 0x25d20d2c77d1ca5 0x1c2c17c8fb7029a 0x3cc05e895d0efa 0x273c10486bd0e52) (w 0x6c035898b034a 0x24da035c007139a 0x1c5028983030a 0x3ce0038a10817b)) (q (w 0x18ea0a6c0070c79 0x1c3964185800e 0x8560038916834b 0x281210bc0071379) (w 0x1c3cb4219800e 0x87600389fe8437 0x27e210fc007067d 0x1c4cb4227800e))) (q (q (w 0x8b600389348457 0x3c92120c0070685 0x1c82f4245800e 0x95e003900c8493) (w 0x174212dc0071a71 0x1c750425d800e 0x9861a48208800f 0x732131c06b13a1)) (q (w 0x1dfc07141cd8632 0x2de31480b681c7 0x822023c31b008d 0x18c40a342719ff2) (w 0x1fe318807e828f 0xda064c31b0191 0x13440a940378b06 0x8662a5821882a7))))) (q (q (q (q (w 0xe7a105c20b042d 0xc141b942178f12 0x42620e81088503 0x75205ac0b51c69) (w 0x12dc4e141d585e6 0xa1e25e89c28507 0x270a148c4bb1385 0x16fc4e142958b76)) (q (w 0x34e06989c2852f 0x270a066c0cd1385 0x16244e140d581aa 0xaa62c289c28543) (w 0x2a15cc58d1385 0x15cc004400b8ae6 0xaf62b985cc8013 0x13ca05ac0b51bc9))) (q (q (w 0x1ec13f42bf8546 0x5ac04f852280f7 0x63c11d81790e22 0x542938269051e) (w 0x51a0bcc47d08f2 0x172c04a8289030e 0x1d406585e30246 0x5e40158141082e)) (q (w 0x5458784a308c2 0x7448c409588fa 0x23fa065c30b12ea 0x33b44ca41478ade) (w 0x61e395825a82f3 0x63e1548ac90571 0xb2c167831909dd 0xe4470a8ab700fa)))) (q (q (q (w 0xd7c3f2816084b7 0x2c004806882c3 0x15606a80548017 0x36da05cc24d0171) (w 0x34c1ad424d888e 0x9fe09e852284d3 0xb0625085091c39 0xa82156c2ad1a1d)) (q (w 0xc2c48542c781aa 0x33415c42d78412 0xb863c685ea85bb 0xaa2171c5ad1919) (w 0x1962172c291052a 0x8f45c742e98522 0xa1c15c42ed851a 0x3342c880fb00ce))) (q (q (w 0x1a5426e82e080cf 0x1a6207dc78d05da 0x178c084852103ae 0xabc09186310bca) (w 0x540a28c011c42 0x2b7455581b68213 0x51407d86908247 0x6de354827881f7)) (q (w 0x75e01d8f3306a5 0x18342f9822500b5 0x3dbc04e42798c0a 0xa0c015409d8aa2) (w 0xb8632c82db055f 0xba2157c2af0cb1 0x1aa405842e98d9a 0xec79580ce8163)))))) (q (q (q (q (q (w 0xa44143828303a6 0x33e6ed8e810cb2 0xbb601d82970551 0x19c01542efa14a) (w 0x51417782831e56 0xaa408f81d680cf 0xba414182130572 0x317c290839c823f)) (q (w 0x19620ebc78d0c16 0x326c06a4213850e 0xea177c0cd0426 0xba46ed81d304d2) (w 0x166427c42f1870a 0xbd669e800e85e7 0x79c0f486370031 0xbde14882a883d3))) (q (q (w 0xd7217dc8e30551 0x129a180c2b914de 0x3e43a84303828a 0xc1e34a802b0aaa) (w 0x6ba0bcc1790c09 0x4bc03241af8772 0x4be58780ee80cb 0xaa184cb0f02b9)) (q (w 0xe843014315838e 0xc9609f82ca863b 0xc7419280790089 0xc76184812f05d6) (w 0x85403b813f0ee9 0xc2418e822d061a 0x45a03bc22b025e 0xb2403c802b02fe)))) (q (q (q (w 0xbac68f87750596 0x1d2a09fc077025e 0x79c39581850e0e 0x7940d0817b039a) (w 0xa620f2c019038e 0x79e0f681e70c6e 0x45c09f8ad703c9 0xbac0978077161e)) (q (w 0x4be3db88d080ef 0x25744e583bd19fd 0x38ec4ba413f9392 0x7964c589c91396) (w 0x2420f6c71d0afd 0x262a03bc20900ee 0xdc0044215827e 0x1552004c20504be))) (q (q (w 0x2b5c0ae403780ee 0xde58780371a3e 0x274203bc0b914f1 0x2e64678a99042a) (w 0x940cb4205a012 0x65a012cda10b22 0x9407c83931d32 0x3e62aa80259b4e)) (q (w 0x1b8c1b28b3f0131 0x262c4ae89750502 0x272c2c3890b128a 0x9842e780f904b2) (w 0x2b8456e820502ba 0x236c3dd8a9911a2 0x274401b9009119e 0xc1c55f87508133))))) (q (q (q (q (w 0x26410440f99e52 0x149c34088088133 0x2660ae80990f12 0xdc13080b90e61) (w 0x65e707816a8173 0x3ca40ee821100dd 0x25d2037c0271b42 0xbec2db895d0002)) (q (w 0x964640875b0b5a 0x2e404c809700de 0x233c51f8a9911a2 0x1be01b82610e62) (w 0x36841b18d0b049d 0x31340324027804e 0x2cf412780e50102 0x9644c2826d06ca))) (q (q (w 0x266c4b6829f004e 0x28fc3dd806f12a6 0x14ec39888cf11b6 0x25c01b82610b9e) (w 0x197a013c0b90132 0x28ec1d2822f1156 0x9c10440659b42 0x1be1b1824e804f)) (q (w 0x242013c217004d 0x9842aa8ad71e52 0x792040c037004e 0x9840408091959e) (w 0xdc4a24081806e 0x2b5c0478f888173 0x1d40378da083bb 0x77475c855500ae)))) (q (q (q (w 0xdc13080810172 0x8244e880270132 0x50456d8dec80df 0x1bc3c485270bd6) (w 0x9e0f88099004e 0xb5c4c5849112e9 0xeba037c651128a 0x272a040c751017e)) (q (w 0x2664a2898b0152 0x264047861d032d 0x22ac2258555006e 0x2742047c15d0aa2) (w 0x19480188f503ca 0x154403a844b011e 0x8240ae80370aaa 0x946d380f880cb))) (q (q (w 0x532012c55108c2 0x2b405584a10f5e 0xa5415485e3049a 0x2411d82370a36) (w 0x1cac07c83070102 0x940ee807502d6 0x11842aa8f290ea2 0x1ba004c55108ba)) (q (w 0x962aa803700ae 0x1be4a5827b18fd 0x2f4c398830502f1 0x225c56a806f0e56) (w 0x112c4e881e511ea 0x154401380370012 0x6640b2406f80ca 0x368451d8207014e)))))))) (q (q (q (q (q (q (q (w 0x5ac022806f0e56 0x11742aa802500ea 0x9c03280090aa2 0x2502004c209006e) (w 0x85c0044025828e 0x1892004c0270e52 0x3c62013c62b0346 0xae401bc2ef01a6)) (q (w 0x12d432c40658506 0x824004801a80df 0x1d602b805e8013 0x2552040c2a30401) (w 0x25ec4be89211f96 0x38f40888076811f 0x1de5ba8cff0d3e 0x2a6416481d903d5))) (q (q (w 0x1cc43da88cf02ce 0x1da04cc5ef0722 0x5b445388bf1532 0x234446b88cf02ea) (w 0x1de86187310f6a 0xac16380cd0b21 0xaa414182871e52 0x2a651d82ae814f)) (q (w 0x2ae4ae82f903ed 0x1bb2056c009194d 0x2e60ff851504de 0xa8205fc5cf1b29) (w 0x1b3407cc03b01a6 0xfac05341118d9e 0xa5c01d41418222 0x5362de803a828f)))) (q (q (q (w 0x44636681470221 0x17dc6d0416b8d9e 0x1f920bac39104b6 0x2a401d8395019a) (w 0x5ac14b829507d6 0x2b410440a98282 0x11dc22d82028283 0x58411d80691416)) (q (w 0x3ed400a82c91d9a 0x4fa0b0c631065a 0x58480488cf1532 0x2e209fc3910e56) (w 0x4fc04340b990de 0x2a52043c1411396 0x32f485d891f0d3e 0x385427782c903d6))) (q (q (w 0x4fc04383b1077a 0x2433183910282 0x922043c9d11316 0xe4457a822d02c2) (w 0x274410e8187044e 0x50400480870456 0x2a0c21f40879d0a 0x224c29084df04ba)) (q (w 0x24a44858133008e 0xbac18783110592 0x271c568895d0132 0x2f4c1c889cb1392) (w 0x244c5904d0cc6 0x3a144e880870282 0x1dc4a240878412 0x27444e489cb1a82))))) (q (q (q (q (w 0x272a03bc3450412 0x21c03b80999c0e 0x262c568840080ef 0x8244e589c90d3e) (w 0x4fe82690b6810f 0x271c2878ae704b9 0x2d24372844b1252 0x23dc44b8b85117e)) (q (w 0x244187813f11ea 0x41344e58bd30cca 0x8244c589c90012 0x274403b8141010e) (w 0x210414a803a80ef 0x1a2c06680a70fca 0x21e1c88e851b42 0x153a048c0091361))) (q (q (w 0x115c2cb808b04ea 0x235c43c88bf0172 0x29e297873111a2 0xc4416580731215) (w 0x1bd43e780a705d6 0x36c1c886a90d4e 0x9c47a0890a814f 0x29c47a8ad50ace)) (q (w 0x3a141c886631476 0x21c0a084830b9e 0x21e4e5809100ee 0x1cac0cd8c2d12b9) (w 0x1fec3d340a78372 0x24a40b986c70f52 0x2b842298a3f014e 0x1cc446888cf15ba)))) (q (q (q (w 0xcc40289452186 0x2a429786f50162 0x271c35486a70d42 0x3cd44678a990d42) (w 0x272c03b80870122 0xef40ba895c810f 0x4ca053c75b0762 0x2574164872b1986)) (q (w 0xe443988fb705d6 0x29c47a889715aa 0x29e04380770012 0x11043048575056d) (w 0x2b7441f808108a2 0x153a05cc52f10f2 0x17452786010b2e 0x1c6c3d48d350d8e))) (q (q (w 0x1f4c43284730172 0x14bc2f08a290f66 0xa0443c860f0152 0x2a3a02ecadd15c2) (w 0x1c04052817300c6 0x1744e38cc3152e 0x1b4c36283c1077a 0x430c56e87590eb6)) (q (w 0x233c4518a99128a 0x120c79a88d111ae 0x21c4e580770282 0x8244c580a70122) (w 0x18e39580aa80bb 0x18c2b380010801 0x1cc446888cf147e 0x1cc454d8975076e)))))) (q (q (q (q (q (w 0x17400489b1081a 0x1042000c98b1c96 0x25d45dd88f515aa 0x2de40f3865e80c7) (w 0x1484344825d0752 0x54023846b0316 0x242c4ae8af115da 0xbe45c289451252)) (q (w 0xbac182830f0622 0xedc5dd8a9d11ea 0x18c4e58975138e 0x504000898b0012) (w 0x2744104805d00ee 0x101c73184028003 0x34c14b82a0808f 0x2b6c07b85ea80bb))) (q (q (w 0x149c3c4874f0e96 0x1de5a882a080c7 0x2043c5ef1371 0x610480ad00c6) (w 0x20fa031c0c9194d 0x3ca048cae10a66 0x600080a58012 0x17bc33681710c0d)) (q (w 0x2a656a823e814f 0x2055c77902dd 0x350451140ad8e52 0xbe40558975054e) (w 0x3cc4ae898b059a 0x2ae00087550012 0x249c7e681d11565 0x1de470040b9936e)))) (q (q (q (w 0x400480ab01e6 0x1c9c00040ab815a 0x2ae0558208815b 0x3cc207bc77902b1) (w 0x24166895d053e 0x44a290c30eaa 0x3c3a099c0ad0156 0x262c16689751986)) (q (w 0x24056813301ee 0x405589450eaa 0x29410480010e52 0xe740c785308003) (w 0x1d2c3a7823d17e2 0x43c68c2f1bc2 0x29668a895c8013 0x26c2036c06d0001))) (q (q (w 0x378400040ab8a5e 0x3de07d81d6815b 0x33fa099c0c10001 0x25d209fc9b90846) (w 0x25fa052c9c9014a 0x126c499408f811e 0x5064b389f713de 0x566000878d0ab9)) (q (w 0x586000878d05cd 0x30bc1308acf0149 0x272c0ac80010f1a 0x329c07b824882b3) (w 0x3ec30540f78002 0x2b3c09f416b8002 0x46f08158827f 0xe6c7d48ca882b3))))) (q (q (q (q (w 0x23d456a8cbb0e62 0x1e3461789cb014a 0x74c0d840a58002 0x7f462f86950a36) (w 0xe2c0a2878d0c16 0xb8c2f2416f8002 0x32ec4678a9902de 0x329c124814501fe)) (q (w 0x296000878d014a 0x5be19481450fb9 0x46f081590149 0x244c68a8900814b) (w 0x233c2b38a991206 0x3040acc731027e 0x9840b089cb0002 0x24409f40c180da))) (q (q (w 0xd8c1c5829b1d72 0x30407d816b03ae 0x272c39888d115ba 0x2f4c000806d04c2) (w 0x562048c161014a 0x23c0a0816f1952 0x294000878d0266 0x2402047c09102c2)) (q (w 0x159c48888fd1566 0x2b7a060cbd31362 0x9840608145218e 0x41340b08091011e) (w 0x378405280010f1a 0x3ec04e408f8002 0x246000878d028a 0x1b405082d71289)))) (q (q (q (w 0x38b449440918122 0x3c2036c06d0142 0x13f439a82bd006a 0x514190884d0bd6) (w 0x1e34004809100da 0x406a004c08f0002 0x51419087dd185e 0x3dc000878d0492)) (q (w 0x46f0808f0012 0x3e2004c01b13a2 0x2e44ad403585ee 0x137c05a855280db) (w 0x2a2c00d874f073a 0x23e00480010ef6 0x23c00d80ad01ed 0x3ae41b18052811f))) (q (q (w 0x36cc3bd80110e9e 0x1c9c056808f128a 0x1ca400080090036 0x40048e730012) (w 0x4f41ed84308013 0x659380008023 0x2742004c0090411 0x400440538e52)) (q (w 0x2600d82088003 0x23e7c680ff03c1 0x982048cfc1194d 0xbcc6ca409d8e56) (w 0xa7c37d81d5077a 0x20cc54c872b12ba 0x262c51788e711c2 0x24a400a80b700fe))))))) (q (q (q (q (q (q (w 0x27446a086691abe 0x173c65389c9139e 0x1fe12489450002 0x2964c586f912b9) (w 0x2b60ea8761123d 0x1b1c3e18d550231 0x1b1424285a11b12 0x234456e8aab15c2)) (q (w 0x2e8205ac17319ca 0x262c03883770a92 0x24a4395846f12ba 0x329c4e789d1016a) (w 0x251404e807f0d76 0x82439389b10002 0x3c6409a810680e3 0x11bc3318c4b0d36))) (q (q (w 0x1fe3ca87670526 0x273a05cc5470c09 0x5dc0d940c18002 0x24a43ca814508de) (w 0x216c38088611316 0x121405a89c70bda 0x2b5455588a31532 0x1cc446888d7119e)) (q (w 0x1bca078c9d10a4e 0x2edc23e80c30136 0x30204dd0c31b66 0x92404d807101e2) (w 0xda038cca7128a 0x2e8a01bc0cd1896 0x28844a282490136 0x3040cf859900d6)))) (q (q (q (w 0x93a038cca700e2 0x26e1bf8ba101d6 0x3cc10480711361 0xba4146806680e3) (w 0x59c603872b0212 0x3e3c318833312ea 0x24a456e801d0116 0x2d446885990a8e)) (q (w 0x272c339873111a6 0x251403889cf0492 0x174c653809d0002 0x272a033c00100e2) (w 0x3040cf859911a6 0x19a05ac07100ce 0x19e05a82610e52 0x3044e58b9f1315))) (q (q (w 0x19e0388067128a 0x12b402085b70b01 0x19c4d8407180be 0x2efa033c20901e6) (w 0x2d651480b115c6 0x30e14f8d8b1c8e 0x33629386290e19 0x148c05b906717f9)) (q (w 0x18a47e09091002e 0x6fc11285a881e3 0x21f207bc0ed0c0e 0x183437681cb0916) (w 0x234456e822504e6 0x1cc446b87b9117e 0x1b4c37a87ce81f3 0x166c07c83810f86))))) (q (q (q (q (w 0x2a642f08d310972 0x2aac3a180ed119e 0x234c339873111a2 0x9542b4811481f3) (w 0x30fc0a8819a81f7 0x200415383c31d36 0x234456e8a4f0702 0x1cc44678a3f1532)) (q (w 0x37ec13f846e820f 0x149c31580948213 0xb643ab8cd6812b 0x200c25685c505aa) (w 0x2d43e988550f52 0x1c6438d85f11b16 0x88471787b50dce 0x20ec56e8673044a))) (q (q (w 0x28fc46b88bf11a2 0x1cc44678a991c8e 0x2d208ac8d30b36 0x45452781070dea) (w 0x235c45f85e10b36 0x3b44678a991c8e 0x1cc44688aab0e86 0x16aa05ac8d30ce6)) (q (w 0x3b41614107910e 0x18a46b140eb81d6 0x17cc6528112822b 0x70c0ce8005057e) (w 0x160b9824704fa 0x28a429a85b51d75 0x2f9c37d818d0e7e 0x2b740b980050386)))) (q (q (q (w 0x2a6446b87b915c2 0x293c33488cf147e 0x9f43e3885d100a 0x1d9433e87cb103a) (w 0x19fc39888d11556 0x30405689290227 0x233c3dc8a99147e 0xff4398872b11ae)) (q (w 0x251430780670a76 0x41e0758106815b 0x1f0c35886d10ae1 0x28aa08cc6f51166) (w 0x15f421b83bf0b6a 0x1c7415181ed0806 0x182402180df01ca 0xdd46fb8b7f0576))) (q (q (w 0x2b8456e81070232 0x236c3dd88d11076 0x1cc44678a990dea 0x1fbc02087aa8087) (w 0x17cc2f88d830afe 0x13243048e1f0e32 0x7e00f84d109a6 0x266471b872b0675)) (q (w 0x16bc07d40df8002 0x464021812d01d6 0x1eec37a801f01be 0x2b8441d8a99111e) (w 0x236446d834515ba 0x1cc405e88d1119e 0x14ec49b8f091332 0x4056894500ce)))))) (q (q (q (q (q (w 0x140ea8112803f 0x1ee45708add1246 0x233c51f8a9911ae 0x21743e5881d100a) (w 0x234455587650f8e 0x10e33f867d0e62 0xaec093871d0b01 0x13c4494817316fe)) (q (w 0xefc51485b515be 0x10c1bb82230dea 0x1d9452787c30fd6 0x2b8441d801d1532) (w 0x23444678ad51556 0x19f433f860f0e62 0x19c29d80ad003e 0x154c033401f928a))) (q (q (w 0x1c6c225805f00ae 0x24dc78482190116 0x10e000801f128a 0x1042da8d8d15bd) (w 0x357437d8aff1452 0x357c00282470e32 0x1ee441d8ae102e6 0x233c51f8a9911ae)) (q (w 0x20143e18a4f145e 0x1f1c42e87cb103a 0x2b742cd8aab090a 0x2e8c2ce873111a2) (w 0x10c307853b1252 0x27444a28067003e 0x288435d8e16800b 0x57200fc62b0cc6)))) (q (q (q (w 0x1d0c1b18109171e 0x272c1498795003e 0x1400d88d11556 0x1cac05240058182) (w 0x3044a28ad5000a 0x4240a4815c800b 0x1063ca874306c6 0x2342002c0050e61)) (q (w 0x10e2e787310352 0x27f450480670a76 0x402fc94504c6 0x160028a030036) (w 0x1cac2ac8eb900e9 0x196406788ab1242 0x19c3318a210d76 0xf346c4892880eb))) (q (q (w 0x121403a87410e86 0x2b7455580c1003a 0x14ec078873111a2 0x44203ac0670b9e) (w 0x16a2045c0cf1bb6 0x22c331874101d6 0x6a42428d8913ee 0x234456e8aab15c2)) (q (w 0x2a04499873102e6 0x173c4a2853b1402 0x1d40008067000a 0x1d600d8005128a) (w 0x296331808b1441 0x1cc44688aab0081 0x1982020c0c1003e 0x159406a80ad850e))))) (q (q (q (q (w 0x9a460983010462 0x22c1d8887b0d32 0x183c0d489f71656 0x1d0c1e684c306c6) (w 0x744bf80a50e82 0x455584850b9e 0x259c14f8c3f0df6 0x233c54c8a3f0e56)) (q (w 0x19c29d873111a2 0x251400d80410182 0xb1a020c075000a 0x84c6ed8e81028e) (w 0x3b4a03ac6bb05d2 0x149c066871101b2 0x29635d865b0c52 0x3ae45d0809b0b51))) (q (q (w 0x19f403a8f4f0e56 0x14ec3318a210cfe 0xf3204dc0670b9e 0x12143a189231b12) (w 0x234456e8aab145e 0x26c05ec7311746 0x2514033853b0182 0x14020801b0b9e)) (q (w 0x2b74570808c8137 0x2654398817311a2 0x19c04d8a011266 0x26e0008041128a) (w 0x288203bc0770bc5 0x1fe401d86631e8a 0x1dc2d68297052a 0x254293872b04b2)))) (q (q (q (w 0x288479b40cd8c56 0x1fe40ed803a819f 0xbec2d68297052a 0x33c39586bb04b2) (w 0x18ac0338f4f019a 0x7bc2478550819b 0xa24068872b043e 0x1dc14a803b034e)) (q (w 0x148c31580950a4e 0x333a03bc06700ba 0x2c443ad8ac5021e 0xfc4198a99077a) (w 0x289c46488e711c2 0x25c4c58377145e 0x28844ae815d053e 0xec3af8708807f))) (q (q (w 0x312c16e829108f6 0x1dc395803f00ea 0x2514066805d0a46 0x14060801b0c56) (w 0x205201fc09b0082 0x198c02e807585d2 0x743a18c7d12fe 0x1439888d11556)) (q (w 0x2514020899506ee 0xfc00d80011402 0x1402f8a02800b 0x6da002c01b0002) (w 0x2fd45df86ed02e6 0x2074438885d0a2a 0x166c3e58a4f0f8e 0x17845cf867311a6))))))))) (q (q (q (q (q (q (q (q (w 0x1d9446b88bf15ba 0x1cc44688aab0cf6 0x357403887ce807f 0x91c22687190e36) (w 0x1ee441d81731abe 0x2b744678a9911ae 0x24a4433873111a2 0xfc2cd81a90f86)) (q (w 0x173c29d867311a6 0x2aac33d87650bc2 0x2e8a01fc73111a2 0x19a020c6790b36) (w 0x3040028945007e 0x17e3958964807f 0x1b9c05886fb0801 0x19cc527881b00f6))) (q (q (w 0x2a6446b88bf173e 0x19ec3b288cf147e 0x251439888d11556 0x6e400280c10082) (w 0x30c4b0403f807e 0x28fc33d8a4f0e56 0x233c55588bf1532 0x16542ce88d111ae)) (q (w 0x30446987310082 0xfe0028945007e 0xc41e684cf0f91 0x19c29d8e3318fa) (w 0x2aac33d8add0dbe 0x1c6000873111a2 0x1a6414881d31b31 0x248434d808b118a)))) (q (q (q (w 0x130c2668d8914ca 0x234c05e8743079a 0x2b7436f80dd0ce6 0x1cc44688aab0cf6) (w 0x173c03880010b9e 0xfc00289450a76 0x1c600d80c100ce 0x1a9c03d8d8b02ad)) (q (w 0x2efc376805f0d52 0xf340d4871b099a 0x28fc33d8c7d01ee 0x2b7455588bf1532) (w 0x1cc446888d7119e 0x38cc0dc8b9f11a6 0x19c29d80010dbe 0x30401f8005128a))) (q (q (w 0x40a02fc5cf00e2 0x3f6c0d58f4f07b2 0x3f437d803d0076 0xa1c14887cf1aba) (w 0x1ec0b388c51032 0x1a6c35486a704d6 0x133c5df86ed0c1a 0xdfc1e68f7f0986)) (q (w 0x28fc33d874301ee 0x2b7455588bf1532 0x1cc446888d7119e 0x14ec5cf867311a6) (w 0x1436f894500ce 0x173c03881b90182 0x6c000803f00be 0x20f2002c72713a2))))) (q (q (q (q (w 0x2a6409b87c306f6 0x271a01ec731119e 0x24a439888d10146 0xfe4a2800500ce) (w 0x14ec4a4804313d9 0x10e060800500ce 0x1cc44688add1ced 0x2884033804300bf)) (q (w 0xc0c79540438182 0x56a038c7950292 0x1c4488873100fe 0x10c01f801d12f6) (w 0x30400289f51292 0xa54141882480ef 0x3c6415082b90bba 0x234203dc05d006e))) (q (q (w 0x374a03bc73100ee 0x1c0442d867719ce 0x22e5558b7b0bda 0x234404583711079) (w 0x233c54c88d71146 0x894303408b8e62 0x9204ac67f0e86 0x1cc403f893d00e2)) (q (w 0x50c21840258116 0x25d44ae831f01ae 0x2122038c2930f2a 0x1fe7f580b30a4a) (w 0x3c643ae83b100e1 0x19dc07e85b70df6 0x28fc04580250eca 0x2a6446b88a30e02)))) (q (q (q (w 0x2b745558095119e 0x962f6873111a2 0x251400e807b12e9 0x30439888d1004a) (w 0x10c01f82930f2a 0x1602012c9d100ee 0x2a6406281210952 0x1cc456f88cf005e)) (q (w 0x294415280810b6a 0x14d43bb83bf107e 0x5b454c87bb0912 0x23446788db15aa) (w 0x7441d8add0e62 0x2b841bb8df7169e 0x16445b87c7149e 0x19f43b287b10fe2))) (q (q (w 0x19c5558485145e 0x144a489910dbe 0x36c78c82e0805f 0x19f401785a900ba) (w 0x2cd44bd89ed0cc6 0x745a78485145e 0x173c033853b1556 0x144a4899106ee)) (q (w 0x30400289f5162e 0xf44c5402f804a 0x216c56e8aab012a 0x228c2f68e6b11a2) (w 0x1cc44678a9911ae 0x20740738ba08087 0x39ac0de803306f6 0x11a019c5ed0e02)))))) (q (q (q (q (q (w 0x4141e08863149a 0x25446d87bb0066 0x216c2f68add1556 0x235c4518e6b11a2) (w 0xce39888cf1532 0xa543ae812b0075 0x17401b82a10b5a 0x740d4896f1326)) (q (w 0x14ec0218033127e 0x234436f81b90b9e 0x274439888cf1532 0xfc0338025005e) (w 0x42e9401d8182 0x3b40e283cc804b 0x2b043a181bf02da 0x2b7433988d3056a))) (q (q (w 0x1cc44688aab090a 0x74012402f8bda 0x15bc488401d800a 0x2e4c494403f934a) (w 0x4345b4404395ba 0xaec74782d90386 0xa7c07a81930d5a 0x226c4ae88af105a)) (q (w 0x5cc5c98c410e52 0x1ac36f89291392 0x227c418880707fa 0x1ac51089c70086) (w 0x176c28f8cb48087 0xccc37980490dfe 0x10c071815d028a 0x19c00289450182)))) (q (q (q (w 0x149c1064043803a 0x262c5a189c8808f 0x1ac4a28b171556 0x7600e80430182) (w 0x173c29d802f1395 0x19c0028945138e 0x1600d80c1003a 0x1fa00ec68500c9)) (q (w 0x19fc0e7402f8f2a 0x12600089368087 0x1a5a02cc0010d21 0x448c40658002) (w 0x1de000896a80e3 0x34ca03dc0010435 0x412b407f8002 0x23600089a28103))) (q (q (w 0xb1204dc0010e09 0x412540a38002 0x2f600085b28167 0x21ea05dc0010175) (w 0x406540c38002 0x6b41e582d48003 0x822058c6a90162 0x74c38440c5800a)) (q (w 0x17417285650076 0xdc172814c8197 0x28cc4ba40cd80ba 0x30ec0de40cf92ba) (w 0x17aa068caab1586 0x1bcc0a287350a3e 0x3563ca80c504c2 0x23cc60580c70eb1))))) (q (q (q (q (w 0x198c78c802e818f 0x6a409183d11226 0xa4c00885cf0002 0x1c417587951b66) (w 0x1b5460540018616 0x14ec2f68001018e 0x3543ca826100ce 0x246c0628db32186)) (q (w 0x36cc86180d51222 0x251400480c50616 0x31413087290412 0x1012000c0c5013a) (w 0x6545c082d9010a 0xbe00089ca8013 0x19e02e82e50075 0x9840298253005d))) (q (q (w 0xbe06089c7000a 0x14e2f0804114a1 0x26d2017c72b005d 0x21660d87410b32) (w 0x16002802f04c1 0x202017c3871891 0x31413080010e52 0x314130872b000a)) (q (w 0x2002c2b30003 0x19cc73b4081961e 0x5fc0bd8314813b 0x150415640c58002) (w 0xdc41e684510f86 0x233c5d187431d5a 0x2b742f68aab012a 0x1c4a063c73111a2)))) (q (q (q (w 0x443318a211e32 0x40a58795062e 0x1d742d682f68023 0xbb206ac3b10e6a) (w 0x44399828b0506 0x451082e5062e 0x94c00d80d51396 0x228c06880c71442)) (q (w 0x17b4555809511ae 0x22c42d88cf1532 0x25d439888d115ba 0x3f0400d40c793a2) (w 0x31e06389c681ab 0x69206bc0610001 0x2fa063c0c1018e 0x27141b383b70eee))) (q (q (w 0x25d404580d11316 0x2aac04a88db0f76 0x228c73588d115ba 0x233c54c85ed11ae) (w 0x27444e380c70e62 0x2541c0408b8182 0x288402f40bf800a 0x271c02fc08b00d6)) (q (w 0x7840858f8c818f 0x34600080c70116 0x31c06880910491 0x4158897c8123) (w 0x2e8c72080b2818f 0x28840cf831b018e 0x20fa063c0011556 0x67c06380ab0a02))))))) (q (q (q (q (q (q (w 0x22c035809117a6 0x17c1248b1700be 0x25ec774899080bf 0x22c0358a2100be) (w 0x42c000405f8122 0x11e3be80468123 0x272c02fc05f0181 0x1d0c2ce80be818f)) (q (w 0x25ec75885ed11a6 0x1cc44688add1556 0x17c045819f0082 0x234456e809c81a3) (w 0x13206cc731018e 0xb3c66e808300ae 0x288c0b385f11aba 0x53c42e853517ea))) (q (q (w 0xd8c06b87c30f8e 0x234c15387430b3a 0x36448889630ce6 0x31c02080d106de) (w 0x14ec0cf848301fe 0x2aac045872907fa 0x439888d115ba 0x20406c803e8083)) (q (w 0x2c24482403f8082 0x136394808a8083 0x15e4bd85d50235 0x242f685351445) (w 0xa9c52787c71322 0x15c1b780411612 0x272c33987430146 0x166c2ce804d0102)))) (q (q (q (w 0x2aac4518a3f0872 0x1cc446888d7119e 0x17c01f808b033e 0x22c04882488013) (w 0xa9c663403f8012 0x234416681df12b6 0x1ca420980d10e62 0x24045819f0eaa)) (q (w 0xfe01f83fd00be 0x2cc4b98b091375 0x234455584390b32 0x22c0cf803f0e62) (w 0x26060800900be 0x15143b3403f8e56 0x13600080f10083 0x4237827f18ed))) (q (q (w 0x3fc026824880af 0x4004801b007e 0x20e2cc89b080bf 0x2b5c0b2820708e1) (w 0x35c00081a302f6 0x148c7a1803a8117 0x25d4720898a8077 0x28e02f88f31556)) (q (w 0x1202063c58713a1 0x2b5c2a88471091e 0x18a406b81a3004e 0x28c063869b0002) (w 0x17c01f808b1442 0x312c05240278012 0x912051c0010fbe 0x2063c2350466))))) (q (q (q (q (w 0x31e00080c708e2 0x1184063861f0e21 0x20400b81151782 0xfc01385270c52) (w 0x31e004801b00be 0x34600082430055 0x34411d823d1cfd 0xb403240d98002)) (q (w 0x5c120811508c2 0x28c063807f01b2 0x17c00d8009004e 0x27a013c001007e) (w 0x2dc23b803b00d2 0xcb400a847d1d9a 0xb600085270c52 0x9c00d80090492))) (q (q (w 0x312c7b382488077 0x401d80270036 0x128c26f806480d3 0x149c19680150c5e) (w 0x1a412480658002 0x6c00486290076 0xf144ba403b804e 0x1a6291871104d6)) (q (w 0x4ec034407f852e 0x262c4ae807f0bc6 0x20c5d140698012 0x1fc510806880ff) (w 0xfc29386291442 0x17c01d80a5004e 0x9c12480090036 0x239c56a8270804f)))) (q (q (q (w 0x198c4c589751c82 0x9e02f803b004e 0xee4c58ee912e9 0x9e0048727004d) (w 0x17e000803f01fd 0x592034c029023d 0x81c0be865b0c42 0x24034847100c2)) (q (w 0x1a602f82490002 0x27444e58d3112e9 0x1a603480270e62 0x92403480270141) (w 0x3a6c4e8405f80be 0x5940c5897512ba 0x35c022820702fa 0x1cc439588cf147e))) (q (q (w 0x9c00480c300b2 0x92202fc00100be 0x402f803f01fe 0x272a004c0090e4e) (w 0x2401d4027804e 0x2433980268013 0x9e040815c8013 0x260048ca70012)) (q (w 0x14a01dc7df0001 0x24060403f8dea 0x24e4189891a8013 0x17e0e08ca680a7) (w 0x1a6000801b009e 0x203fc0ff00bd 0x1a460540418082 0xfec13385b8813f)))))) (q (q (q (q (q (w 0x45298d9b18ee 0x27c02082488143 0x51a020c01b00d2 0x1fc6544069852a) (w 0x70406a8ca680ff 0x386a04fc0010036 0x324c2048a531f8e 0x1e546fe80d7001a)) (q (w 0x5c00d82490002 0x27c0ae8041013e 0x2400d804100fe 0xa3c0f4400d8002) (w 0x18402280c50342 0x4587815d0076 0x18600482eb0083 0x403080630035))) (q (q (w 0x249a030c0610492 0x3c82031c98b061e 0x186006800900c2 0x2403fc15f12b9) (w 0x1c2006c00d00c2 0x32024c0490626 0xbfc03840618e56 0x2c4c067407180ee)) (q (w 0x28e29f800080ef 0x30cc291812518e5 0x1bcc0da8a530a4a 0x43ca82930c56) (w 0x1a6c03b8742816f 0x7c02b846f06c6 0x28409e84a6803f 0x6404487150a46)))) (q (q (q (w 0x2dc2ad8071003e 0x18ac149801b0f2a 0x184006800905d6 0x17c00d400d8002) (w 0x240068ca901fe 0x192006c00100c2 0x18ac7b3802d1896 0x18403f401f8002)) (q (w 0x2ea006c009001a 0x329a016c09b05fe 0x40278057961e 0x640e681c680bf) (w 0x14fc0148045030a 0x3402f82eb1956 0x23200cc0010012 0x17c05d80190ace))) (q (q (w 0x2040164019801a 0xa600c800d0012 0x13c2b180bd135d 0x34004802d011a) (w 0x1cac00080290032 0x20417f890a8033 0x64014c95d0012 0x640278ca68033)) (q (w 0x6600c82490002 0x124524831300a1 0x32a4029800d0e56 0x6600c80090102) (w 0x36395800d0049 0x6400680ff194d 0x6600c82490002 0x2562016c1e3124d))))) (q (q (q (q (w 0x1fa024c92505fa 0x360048019001a 0x1140ae40198e52 0xa600c802880a3) (w 0x13e000804f194e 0xa602780290491 0x24401685630091 0x3400480810e52)) (q (w 0x1ca4654402d8052 0x24014802d001a 0x3400c807e801b 0x22ec65340098012) (w 0x10ac0dd8aa2801b 0x4194838507a2 0x2445d807b011e 0x66000809f00be))) (q (q (w 0x17c0b180ff0019 0x3600c80010012 0x10a403981390015 0x35d427781bb05a2) (w 0xe140cf8aa907ae 0x17c00680010652 0x3ca005c009013e 0xe2006c001161e)) (q (w 0xdc15c80670506 0xa604380f68033 0x236c094826b0645 0x1cc42f183bd0e22) (w 0x262c649895d0582 0x7c064800b00fe 0x128c26f847d0886 0x18bc7b3802b0a4e)))) (q (q (q (w 0x431b832d002a 0x2006c00d13a2 0xa12006c00d00ae 0x2b4409881510d66) (w 0x21b440b83bd1622 0x25401187cb0702 0x241a28c7f037e 0x142f7874101da)) (q (w 0xde41e084b2802b 0x1d0c3808dcf0052 0x3345108bd31392 0x7e4e385cf0012) (w 0x2a6400f80cd0061 0x233c56e8aab1146 0x2439888d111ae 0x3c844c5872b13a2))) (q (q (w 0x20400d800d0016 0x2f4c05c8e3e803f 0x6600080191442 0xd8c01b87e500cd) (w 0x2aac00c87450062 0x2439888d115ba 0x544e440199432 0x1cfc13587111896)) (q (w 0xfc40948403080e 0x1d6c2d6869b0bc6 0x2a6451f87bb1622 0x236c56e8aab114e) (w 0x149c39888d1119e 0x56005898b077a 0x2e8c33180a51441 0x18a44ae80150047)))))))) (q (q (q (q (q (q (w 0x2c50c80810032 0x6c006801f13a2 0x8e41c780d0802b 0x66000866f0eea) (w 0x26dc01081910079 0x2cc2cd892700c6 0x1bd40de401f8b32 0x233c11488a31532)) (q (w 0x2e841bd88d111ae 0x262c4e387311746 0x2744005801f1e42 0x34004872b0032) (w 0x54c5144019802a 0x3842db854f0afe 0x7e432480af01d2 0x26444ab83810a5e))) (q (q (w 0x8a400483451312 0x7243ad4021800a 0x30344978b2b0026 0xdec02181bd0f7e) (w 0x25c33e80210dea 0x2e84114883b10f2 0x2884322800b1432 0x2e8c3dc88a31532)) (q (w 0x234446b88cf15aa 0x2c50c8731003e 0x4c04180228027 0x2c50c84830dbe) (w 0x5400c808113a2 0x329a006c01b001a 0x3040068013804e 0x21405488e6801b)))) (q (q (q (w 0x1ca40cf80811442 0x304006806b0016 0x2040238ca6802b 0x377a00ac00d002a) (w 0x2dcc1558aef086a 0x26dc4dc882f1c5e 0x20fc451892712b6 0x16642cd859d15ba)) (q (w 0x1cc45d188d111ae 0x286400cca2117a6 0x1ca40cf800b002a 0x204166872700d6) (w 0x36060800d0eaa 0x200ac3190001 0x5ec000401f864e 0x8e0be80008043))) (q (q (w 0x2013c3850001 0xb240004029859e 0xb603c80008057 0x2018c7d90001) (w 0x32ac0004039960a 0x10e00287cc807b 0x2023ce0d0001 0x91400040499c16)) (q (w 0x14e5078000809f 0xe0202bc2b10001 0x1402d405f800a 0x1860aa800080b7) (w 0x2032cc910001 0x3c00040718746 0x1ce5548000801f 0x203bcfc50001))))) (q (q (q (q (w 0x12c0004007800e 0x1e60fa80008097 0x203dc1c70001 0xbd400040858c2e) (w 0x61788000810f 0x2d2044c00504f1 0x1407c408d800a 0x198c03a8098800b)) (q (w 0x2c50c8ba280eb 0x16c0d78150811f 0x28fc04a8251149e 0x2b7455588bf1146) (w 0x234446b88cf0f6a 0x82c66289b705f2 0x167405989bb12b6 0x3400585990b36))) (q (q (w 0x233c54c803e80b7 0x344e5403f8e62 0x9204bc6730123 0x9204cc00d033e) (w 0x26e394800d801a 0x26402d807f1745 0x2c0dc80810136 0x20c047405b812e)) (q (w 0x25c04c800d0e52 0x1cac006c08100b6 0x1fe228816880b7 0x2c2041c0811361) (w 0x200404487c700fe 0xfa43a18dd90eb6 0x2b745558a99147e 0x23444678ad50b4a)))) (q (q (q (w 0xef47db8ba310c6 0x2c4c5895d05f2 0x20c4e8800d0c1e 0x6e40cf80970122) (w 0x6241e6400d80b6 0x2aac45f87431bb2 0x1cc45d188d111ae 0x2c4c48063124e)) (q (w 0x3400d80810b9e 0x13b40f940638122 0x2f1436986a70302 0x2a643dd8dd916ee) (w 0x16942d38aab117e 0x234446b88cf11b6 0x3c8449488d304ee 0x34005898b04e2))) (q (q (w 0x19cc4e880630122 0x7ea006c19f0122 0x262c4ae89b105f2 0x16c04b800d0016) (w 0xc2005c0c10102 0x29cc7ac8011180a 0x12d40378449034a 0x28c03c808708be)) (q (w 0x9c00f82930096 0x2402986630016 0xcc4e8400d9442 0x344e3898b0023) (w 0xc4448540318372 0x2c018800d1316 0x1ac4e5400d9396 0x363398a21001a)))))) (q (q (q (q (w 0x142018c12f0e61 0x7c01e80710016 0x54020401f8012 0x3bc00889c6802b) (w 0x2c36f898b002a 0x46012801f0372 0x2c0778cc30061 0x4400f800d0e52)) (q (w 0x460058248801b 0x13bc03b400d801a 0x69400ac0271546 0xaa00fc00d0012) (w 0xd6c277804f05be 0x7401b804906be 0x3a040808ef0803b 0x3ab4304866302ce))) (q (q (w 0x20fc021800308b2 0x2543e3885d0a6a 0x120c06b85ed029e 0x2c004834502ba) (w 0x166c5558add0a76 0x171c16040038b3a 0x149c06b8e811e32 0x271c00188d08057)) (q (w 0x7400581170e62 0xb4c004801f001a 0x198c01580128007 0x6c00b80031746) (w 0x7c006800b022e 0x1a1403040038012 0x904009802b003b 0x5c00f801b0006)))) (w 0x924004800b001a 0x1c0250016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8707921675709886980186),(1,1144043513404432505),(2,314474553374970569615108145193),(3,7084369471806498865300),(4,1523833),(5,1253497),(6,126455179616377),(7,117111008805013),(8,1736825),(9,1638521),(10,106115422937256),(12,38884584355859218147096591812065378360),(13,1835129),(14,8892398125846602670264),(16,11342749859),(17,11611185315),(19,12953559227),(20,12617810068),(22,14295474325),(23,1058452028056363181),(24,959333248331956280),(26,1058467970773532762),(28,106115422945444),(29,1745053),(31,21104030033901640960217256468465156124),(34,117111478648988),(35,112162736898212),(37,106115422822563),(38,8892371098751280423105),(39,7859177769895032324260),(42,7158178962800133701722),(43,229260523446379),(44,16108069098),(46,123707608784986),(47,2804193363119000879132),(48,1067470223366906040),(50,112162938249370),(51,1058469620040974426),(52,123710024826970),(53,17114734827),(54,594281949503887124852529635412),(57,140200686084250),(58,8855477589709448650842),(60,869297543963754644),(61,14295867554),(62,116558635663509),(66,96218677321891),(69,1058472920320909481),(70,2576175541247758955830410117308456),(74,1711563579859943469),(78,1603398573721788519),(81,117111680147625),(83,195720250761257),(85,14227824723),(86,1071985917018062938),(89,954868680360681536),(95,7708197100478153718960052593180700),(96,124),(101,8671010169865423511642),(105,102815008776282),(107,14295834786),(119,105565331324985),(139,864783497633407033),(142,76775497467183221668536490),(174,1638552),(207,2089050),(260,120),(288,864792845495894168),(292,1736856),(296,13578415989046484197455),(306,76775607953990680858509482),(321,129206375243866),(334,195724143591492),(348,13557252186),(365,1085498367852109997),(427,63145794036036813738325138322032697385),(467,8855491066420986871864),(517,8707732500335073534116),(631,11476992165),(690,131407411994782),(873,1720444884227727407),(1064,16107151469),(1105,3481959),(1119,3481969),(1285,112161730027669),(1296,15704498285),(1310,195724143591522),(1356,3383679),(1365,3416445),(1379,9371950397727291392174),(1390,3416421),(1489,563016481123303480),(1513,15705358435),(1541,13423018105),(1545,1058450378654703779),(1549,1711436585126076507),(1575,7121298999197035692195),(1620,819747501359702073),(1724,1013431974902620345),(1773,1062978720179380399),(1791,842268249215500451),(1856,1071986469458370723),(2052,1693459025222631545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2440891 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2c00a8ca90061 0xc5e98a21001a 0x45c01840158012 0x2884006800b002a) (w 0xe008800317a6 0x241a283fd017d 0x460358a210e86 0x2f4c0088a3d009d)) (q (w 0x67c5d1859d0b36 0x2aac3a1836315ba 0x1ca4654873111a2 0x1ac510800d0016) (w 0x2ac00c40118006 0x1ac3948ca90022 0xc0cf800d0016 0x1e403d8a0a8023))) (q (q (w 0x1cc1eb8c13005e 0x271a00ac009004e 0x234456e89cb013a 0x5408b80178e62) (w 0x3400880030016 0xbc6098078802b 0x9c03983d700fa 0xd5a00cc0090016)) (q (w 0x26dc49382510ade 0x166405989bb1212 0x228c4288ba31836 0x234446b8aab117e) (w 0x5400c81170e62 0xc0cf800d0016 0x5c03640158022 0x2c6548ba30b32)))) (q (q (q (w 0x1ca4008819f1442 0xe00680150006 0x572006c0a700bd 0xc005801b009a) (w 0x572008c00b0492 0x56001800b0116 0x60c00784b5008d 0x2432c8e81000e)) (q (w 0x90400e800b0482 0x4400580150e56 0x2400186bb05b6 0xc2003c00b0492) (w 0x2c07789c90bde 0xb402240159442 0x68c1b180291bfe 0x2aac06b87430042))) (q (q (w 0x24395900911a2 0xc0058c0b0016 0x5e0038a210022 0x112c395829d009d) (w 0xd8c56e80030aa2 0x1cc44688aab0e86 0x440058017022e 0x264a003c0071442)) (q (w 0x922006c923001a 0x192003c00b000e 0xd415c8ac70506 0x1d40008ddb01a6) (w 0x152000c72b0cc6 0x83c04280ad001e 0x17403385650126 0x1cac004800b0036))))) (q (q (q (q (w 0xa0c030400f8006 0x13bc132811d0cc2 0x240058241009e 0x44065801a8023) (w 0x2344555874306c6 0x40078ca90e62 0xc003800b0e56 0x1c42840018012)) (q (w 0x12c03d80a2801f 0x5e369803e8023 0x272c4c5837913a2 0x2aac54c859d0e86) (w 0x3bc46888cf1746 0x3c008872b2012 0x2400180070016 0x23448f400f8002))) (q (q (w 0x272c0058ca9000a 0x1600380030c1e 0x4007872b13a2 0x52000c53b0006) (w 0x4004872b0022 0x1cac001400f8006 0xe40348d788023 0x114011840b189e)) (q (w 0x2400980d70076 0x400380590036 0x90402b89c88027 0x32a439888d10026) (w 0x4005800f0022 0x2a6400b89ca8023 0x2b74006837913a2 0x2344467859d0b36)))) (q (q (w 0x45c3988ba3074e 0x1c0058009068a 0x3c00880011442 0x2b745558094801b) (w 0x16742cd85ef00be 0x2e8c1d389fd11a2 0x1cac65480050e62 0x44007800d07fa)) (q (w 0xd1429d80011442 0x1c001800b0012 0xa000c00b0492 0x82406080010e4e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h114 h123
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2440891 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z4163,Z1032,Z1032⟩,(R Z1609 u64 64),(R u50 Z2551 50)⟩,⟨⟨Z474,Z3733,Z474,Z474⟩,Z1190,(R (R Z1798 u67 67) u107 107),Z2777⟩,⟨⟨(R u7 Z691 7),Z4017,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u71 Z1997 71),Z2899⟩,⟨⟨(R Z892 u66 66),Z4087,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1502,(R Z2302 u61 61),Z3300⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3555,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1628,(R u123 Z2638 123)⟩,⟨⟨Z548,Z3787,Z548,Z548⟩,(R u57 Z1223 57),(R Z1850 u108 108),Z2811⟩,⟨⟨(R u71 Z729 71),Z4034,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,Z2048,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z926,Z4104,Z926,Z926⟩,Z1525,Z2343,Z3316⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3598,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1661,(R Z2697 u114 114)⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,(R Z1294 u58 58),(R Z1901 u69 69),Z2836⟩,⟨⟨Z778,Z4051,Z778,Z778⟩,Z1425,Z2122,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z962,Z4122,Z962,Z962⟩,Z1544,Z2416,Z3353⟩⟩,⟨⟨⟨Z437,Z3644,Z437,Z437⟩,(R u71 Z1152 71),Z1730,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1365,(R Z1952 u110 110),Z2862⟩,⟨⟨(R u65 Z824 65),Z4069,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2236 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z995,Z4141,Z995,Z995⟩,Z1570,(R (R Z2482 u108 108) u110 110),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1039,Z4167,Z1039,Z1039⟩,(R Z1613 u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,Z1196,(R u44 Z1810 44),Z2787⟩,⟨⟨(R u7 Z700 7),Z4021,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R u71 Z2003 71),Z2904⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4091,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1510,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3304⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1634,Z2679⟩,⟨⟨Z558,Z3805,Z558,Z558⟩,(R u57 Z1231 57),Z1863,Z2815⟩,⟨⟨Z739,(R (R Z4038 u43 43) u107 107),Z739,Z739⟩,Z1413,(R Z2059 u72 72),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z935,Z4109,Z935,Z935⟩,Z1530,Z2351,Z3320⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R (R Z1687 u105 105) u113 113),Z2713⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1915 6),Z2840⟩,⟨⟨(R Z787 u72 72),Z4057,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1440,(R u44 Z2130 44),Z3199⟩,⟨⟨(R Z976 u52 52),(R (R Z4127 u43 43) u107 107),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1552,(R Z2430 u107 107),Z3376⟩⟩,⟨⟨⟨Z450,Z3663,Z450,Z450⟩,Z1158,(R (R Z1745 u66 66) u114 114),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1369 u89 89),(R u7 Z1967 7),(R Z2883 u64 64)⟩,⟨⟨Z847,Z4074,Z847,Z847⟩,Z1486,(R u44 Z2240 44),Z3245⟩,⟨⟨Z999,Z4145,Z999,Z999⟩,Z1575,(R Z2486 u108 108),Z3437⟩⟩⟩,⟨⟨⟨⟨Z161,Z3519,Z161,Z161⟩,Z1048,Z1618,Z2610⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3763,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1204,Z1837,(R Z2800 u114 114)⟩,⟨⟨(R u7 Z706 7),Z4026,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1394,Z2025,Z2908⟩,⟨⟨Z905,Z4096,Z905,Z905⟩,Z1514,Z2330,Z3308⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3574,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1638,Z2683⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,Z1237,Z1881,Z2820⟩,⟨⟨(R Z760 u8 8),Z4043,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1417,(R u57 Z2072 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z947 u67 67),(R (R Z4113 u43 43) u107 107),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1534,Z2390,Z3327⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R u50 Z1701 50),(R Z2726 u61 61)⟩,⟨⟨Z619,Z3859,Z619,Z619⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2846⟩,⟨⟨(R u1 Z795 1),Z4061,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1454 u61 61),(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z981,(R (R Z4131 u43 43) u107 107),Z981,Z981⟩,Z1561,(R u44 Z2436 44),Z3384⟩⟩,⟨⟨⟨Z457,Z3690,Z457,Z457⟩,Z1174,(R (R Z1768 u3 3) u43 43),Z2762⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u7 Z1974 7),Z2887⟩,⟨⟨(R u50 Z858 50),Z4078,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1491,(R u44 (R Z2247 u43 43) 44),(R u123 Z3256 123)⟩,⟨⟨Z1003,Z4155,Z1003,Z1003⟩,Z1581,(R u57 (R u50 Z2496 50) 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3545,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1623,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z528,Z3780,Z528,Z528⟩,(R Z1213 u72 72),(R Z1846 u108 108),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z721 71),Z4030,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,Z2038,(R u57 Z2926 57)⟩,⟨⟨(R Z919 u3 3),Z4100,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1519,Z2335,Z3312⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u1 Z1649 1),Z2693⟩,⟨⟨(R Z578 u108 108),Z3826,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1280,Z1889,Z2829⟩,⟨⟨Z771,Z4047,Z771,Z771⟩,Z1421,(R Z2086 u43 43),Z3096⟩,⟨⟨Z951,Z4118,Z951,Z951⟩,Z1539,(R Z2404 u43 43),Z3335⟩⟩,⟨⟨⟨Z424,Z3632,Z424,Z424⟩,(R u71 Z1142 71),(R Z1715 u2 2),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1346 u59 59),(R u70 Z1941 70),Z2855⟩,⟨⟨(R u1 Z806 1),Z4065,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z990,Z4136,Z990,Z990⟩,Z1565,Z2469,Z3390⟩⟩,⟨⟨⟨Z466,Z3708,Z466,Z466⟩,(R Z1184 u8 8),Z1778,Z2767⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,(R u71 Z1988 71),Z2892⟩,⟨⟨Z872,Z4082,Z872,Z872⟩,Z1496,Z2283,Z3293⟩,⟨⟨Z1022,Z4159,Z1022,Z1022⟩,Z1585,(R u57 Z2503 57),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1034,Z4164,Z1034,Z1034⟩,(R Z1610 u64 64),(R u50 Z2560 50)⟩,⟨⟨Z477,Z3735,Z477,Z477⟩,Z1191,Z1799,Z2781⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,(R u71 Z1999 71),Z2900⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4088,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1505,Z2317,Z3301⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3557,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1073 6),Z1629,(R u123 Z2640 123)⟩,⟨⟨Z554,Z3789,Z554,Z554⟩,(R u57 Z1225 57),(R Z1851 u108 108),Z2812⟩,⟨⟨(R u71 Z730 71),Z4035,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,Z2049,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z928,Z4105,Z928,Z928⟩,Z1526,Z2345,Z3317⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R u65 Z1670 65),(R Z2699 u114 114)⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,(R Z1295 u58 58),Z1905,Z2837⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,Z1426,Z2124,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z973 u52 52),(R (R Z4123 u43 43) u107 107),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1547,Z2418,Z3372⟩⟩,⟨⟨⟨Z440,Z3645,Z440,Z440⟩,(R u71 Z1153 71),(R (R Z1742 u66 66) u114 114),Z2753⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u123 Z1366 123),Z1958,Z2863⟩,⟨⟨(R u65 Z830 65),Z4071,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R u44 Z2237 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z996,Z4142,Z996,Z996⟩,Z1571,(R (R Z2483 u108 108) u110 110),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1615,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z503,Z3757,Z503,Z503⟩,Z1198,Z1812,Z2788⟩,⟨⟨(R u7 Z701 7),(R (R Z4022 u43 43) u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,(R u71 Z2004 71),Z2905⟩,⟨⟨Z898,(R (R Z4092 u43 43) u107 107),Z898,Z898⟩,Z1511,(R (R Z2326 u110 110) u125 125),Z3305⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3568,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),Z1635,Z2680⟩,⟨⟨Z564,Z3806,Z564,Z564⟩,(R u57 Z1232 57),(R Z1874 u5 5),Z2817⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,Z1414,(R Z2060 u72 72),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z937,Z4110,Z937,Z937⟩,Z1531,Z2355,Z3321⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3613,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),Z1693,(R Z2721 u61 61)⟩,⟨⟨Z613,Z3841,Z613,Z613⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1918 6),Z2841⟩,⟨⟨(R Z789 u72 72),Z4058,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1450 u61 61),(R u44 Z2132 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z977 u52 52),(R (R Z4128 u43 43) u107 107),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1553,(R Z2433 u107 107),Z3378⟩⟩,⟨⟨⟨Z451,Z3668,Z451,Z451⟩,Z1163,Z1746,(R u50 Z2759 50)⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u7 Z1968 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4075,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1487,(R u44 Z2241 44),Z3247⟩,⟨⟨Z1000,Z4146,Z1000,Z1000⟩,Z1576,(R (R Z2487 u108 108) u110 110),Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3521,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1619,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3775,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1207,Z1838,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z714 71),Z4027,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2028,Z2909⟩,⟨⟨Z907,Z4097,Z907,Z907⟩,Z1516,Z2331,Z3309⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3575,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),Z1639,Z2690⟩,⟨⟨(R Z575 u108 108),Z3817,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1269,Z1883,Z2821⟩,⟨⟨(R Z761 u8 8),Z4044,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1418,(R u57 Z2074 57),(R u123 Z3083 123)⟩,⟨⟨(R Z948 u67 67),Z4114,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1535,Z2392,Z3328⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),(R u50 Z1705 50),Z2729⟩,⟨⟨Z622,Z3860,Z622,Z622⟩,Z1322,(R u6 Z1925 6),Z2847⟩,⟨⟨(R u1 Z798 1),Z4062,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R (R (R Z2165 u105 105) u108 108) u110 110),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z984,Z4132,Z984,Z984⟩,Z1562,Z2437,Z3385⟩⟩,⟨⟨⟨Z459,Z3696,Z459,Z459⟩,Z1176,(R (R Z1771 u3 3) u43 43),(R u50 Z2764 50)⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u7 Z1976 7),Z2888⟩,⟨⟨(R u50 Z860 50),Z4079,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1492,Z2276,(R Z3261 u125 125)⟩,⟨⟨Z1004,Z4156,Z1004,Z1004⟩,Z1582,(R u57 (R u50 Z2497 50) 57),Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3546,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),Z1625,(R u123 Z2625 123)⟩,⟨⟨Z529,Z3783,Z529,Z529⟩,(R Z1214 u72 72),(R Z1847 u108 108),Z2806⟩,⟨⟨(R u71 Z723 71),Z4031,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,Z2042,(R u57 Z2927 57)⟩,⟨⟨(R Z921 u3 3),Z4101,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1520,Z2337,Z3313⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3591,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),(R u1 Z1653 1),(R Z2694 u114 114)⟩,⟨⟨(R Z579 u108 108),Z3827,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1291 u58 58),Z1892,Z2833⟩,⟨⟨Z772,Z4048,Z772,Z772⟩,Z1422,Z2117,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z952,Z4119,Z952,Z952⟩,Z1540,Z2410,Z3339⟩⟩,⟨⟨⟨Z427,Z3633,Z427,Z427⟩,(R u71 Z1144 71),Z1720,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,(R Z1347 u59 59),(R u70 Z1944 70),Z2857⟩,⟨⟨(R u1 Z811 1),Z4066,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z992,Z4137,Z992,Z992⟩,Z1566,Z2470,Z3403⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3710,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),(R (R Z1794 u67 67) u107 107),Z2768⟩,⟨⟨(R Z682 u110 110),Z3886,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1383,(R u71 Z1991 71),Z2896⟩,⟨⟨Z873,Z4084,Z873,Z873⟩,Z1497,(R Z2297 u61 61),Z3294⟩,⟨⟨(R Z1025 u5 5),Z4160,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,(R u57 Z2505 57),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1035,Z4165,Z1035,Z1035⟩,(R Z1611 u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z480,Z3737,Z480,Z480⟩,Z1193,Z1800,Z2782⟩,⟨⟨(R u7 Z695 7),Z4019,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1388,(R u71 Z2000 71),Z2902⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4089,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1508,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3302⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1630,(R Z2643 u113 113)⟩,⟨⟨Z555,Z3801,Z555,Z555⟩,(R u57 Z1226 57),Z1852,Z2813⟩,⟨⟨(R u71 Z732 71),Z4036,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,Z2051,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z929,Z4107,Z929,Z929⟩,Z1528,Z2346,Z3318⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3603,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R u65 Z1673 65),Z2700⟩,⟨⟨(R Z601 u5 5),Z3835,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u6 Z1909 6),Z2838⟩,⟨⟨Z784,(R (R Z4053 u43 43) u107 107),Z784,Z784⟩,Z1428,Z2126,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z974 u52 52),(R (R Z4124 u43 43) u107 107),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1549,Z2422,Z3373⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3651,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),(R (R Z1743 u66 66) u114 114),(R u50 Z2754 50)⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 Z1367 123),(R u7 Z1962 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4072,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1482,(R u44 Z2238 44),(R u123 Z3242 123)⟩,⟨⟨Z997,Z4143,Z997,Z997⟩,Z1572,(R (R Z2484 u108 108) u110 110),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,Z1616,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,Z1200,Z1828,Z2793⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,Z2005,Z2906⟩,⟨⟨Z900,Z4093,Z900,Z900⟩,Z1512,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3306⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1636,Z2681⟩,⟨⟨Z565,Z3810,Z565,Z565⟩,(R u57 Z1234 57),(R Z1875 u5 5),Z2818⟩,⟨⟨Z755,Z4040,Z755,Z755⟩,Z1415,(R Z2061 u72 72),(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨Z939,Z4111,Z939,Z939⟩,Z1532,Z2382,Z3323⟩⟩,⟨⟨⟨Z391,Z3614,Z391,Z391⟩,(R u7 Z1124 7),(R u50 Z1696 50),(R Z2722 u61 61)⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1920 6),Z2844⟩,⟨⟨(R Z790 u72 72),Z4059,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1451 u61 61),Z2135,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z978,(R (R Z4129 u43 43) u107 107),Z978,Z978⟩,Z1555,(R Z2434 u107 107),Z3380⟩⟩,⟨⟨⟨Z453,Z3670,Z453,Z453⟩,Z1168,Z1749,(R u50 Z2760 50)⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u50 Z854 50),Z4076,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1488,(R u44 Z2242 44),(R u123 Z3254 123)⟩,⟨⟨Z1001,Z4153,Z1001,Z1001⟩,Z1578,(R u57 (R u50 Z2490 50) 57),Z3443⟩⟩⟩,⟨⟨⟨⟨Z187,Z3522,Z187,Z187⟩,(R Z1053 u69 69),Z1620,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3776,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1210 u72 72),Z1841,(R Z2802 u114 114)⟩,⟨⟨(R u71 Z717 71),Z4028,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,(R Z2033 u8 8),Z2910⟩,⟨⟨Z913,Z4098,Z913,Z913⟩,Z1517,Z2332,Z3310⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3577,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R u1 Z1644 1),Z2691⟩,⟨⟨(R Z576 u108 108),Z3823,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1274,Z1884,Z2823⟩,⟨⟨Z768,Z4045,Z768,Z768⟩,Z1419,(R u57 Z2081 57),(R u123 Z3085 123)⟩,⟨⟨(R Z949 u67 67),Z4115,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1537,Z2396,Z3331⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3620,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1130 7),(R u50 Z1707 50),Z2736⟩,⟨⟨Z625,Z3861,Z625,Z625⟩,(R Z1344 u59 59),(R u70 Z1935 70),Z2853⟩,⟨⟨(R u1 Z800 1),Z4063,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3211⟩,⟨⟨Z986,Z4134,Z986,Z986⟩,Z1563,(R u44 Z2440 44),Z3386⟩⟩,⟨⟨⟨Z460,Z3701,Z460,Z460⟩,Z1178,Z1773,(R u50 Z2765 50)⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u7 Z1977 7),Z2890⟩,⟨⟨(R u50 Z863 50),(R (R Z4080 u43 43) u107 107),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1493,Z2278,Z3291⟩,⟨⟨Z1009,Z4157,Z1009,Z1009⟩,Z1583,(R u57 Z2499 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),Z1626,(R u123 Z2629 123)⟩,⟨⟨(R u44 Z531 44),Z3784,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1215 u72 72),Z1848,Z2807⟩,⟨⟨(R u71 Z726 71),Z4032,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,Z2043,(R u57 Z2928 57)⟩,⟨⟨(R Z924 u3 3),Z4102,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1522,Z2339,Z3314⟩⟩,⟨⟨⟨Z368,Z3593,Z368,Z368⟩,(R u70 Z1103 70),(R u1 Z1655 1),(R Z2695 u114 114)⟩,⟨⟨Z580,Z3828,Z580,Z580⟩,(R Z1292 u58 58),Z1895,Z2834⟩,⟨⟨Z775,Z4049,Z775,Z775⟩,Z1423,(R u44 Z2119 44),Z3158⟩,⟨⟨Z953,Z4120,Z953,Z953⟩,Z1541,Z2411,Z3341⟩⟩,⟨⟨⟨Z431,Z3635,Z431,Z431⟩,(R u71 Z1146 71),Z1721,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1348 u59 59),(R u70 Z1947 70),Z2858⟩,⟨⟨Z814,(R (R Z4067 u43 43) u107 107),Z814,Z814⟩,(R Z1478 u125 125),(R u44 Z2234 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z993,Z4138,Z993,Z993⟩,Z1567,Z2471,Z3412⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3725,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1187 u8 8),(R (R Z1796 u67 67) u107 107),(R u50 Z2770 50)⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,Z1384,(R u71 Z1993 71),Z2897⟩,⟨⟨Z876,Z4085,Z876,Z876⟩,Z1499,(R Z2299 u61 61),Z3298⟩,⟨⟨(R Z1027 u5 5),Z4161,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,(R u57 Z2506 57),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3509,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,(R Z1612 u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3746,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1194,(R u44 Z1804 44),Z2783⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u71 Z2002 71),Z2903⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4090,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1509,(R (R Z2324 u105 105) u110 110),Z3303⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1633,Z2678⟩,⟨⟨Z556,Z3803,Z556,Z556⟩,(R u57 Z1229 57),Z1858,Z2814⟩,⟨⟨Z735,Z4037,Z735,Z735⟩,Z1412,Z2054,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z931,Z4108,Z931,Z931⟩,Z1529,Z2348,Z3319⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u65 Z1679 65),Z2707⟩,⟨⟨(R Z602 u5 5),Z3837,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u6 Z1912 6),Z2839⟩,⟨⟨(R Z786 u72 72),Z4055,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1439,(R u44 Z2128 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z975 u52 52),(R (R Z4126 u43 43) u107 107),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1550,Z2424,Z3375⟩⟩,⟨⟨⟨Z448,Z3661,Z448,Z448⟩,(R u71 Z1156 71),(R (R Z1744 u66 66) u114 114),Z2755⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u123 Z1368 123),(R u7 Z1965 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z845,Z4073,Z845,Z845⟩,Z1485,(R u44 Z2239 44),(R u123 Z3243 123)⟩,⟨⟨Z998,Z4144,Z998,Z998⟩,Z1573,(R Z2485 u110 110),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3517,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1045,Z1617,Z2594⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3762,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1202,Z1829,Z2794⟩,⟨⟨(R u7 Z704 7),Z4024,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1393,Z2011,Z2907⟩,⟨⟨Z902,Z4094,Z902,Z902⟩,Z1513,(R (R Z2328 u105 105) u125 125),Z3307⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1637,Z2682⟩,⟨⟨Z567,Z3811,Z567,Z567⟩,(R u57 Z1235 57),Z1880,Z2819⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1416,(R u57 Z2070 57),Z3052⟩,⟨⟨Z942,Z4112,Z942,Z942⟩,Z1533,Z2385,Z3325⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R u50 Z1699 50),(R Z2725 u61 61)⟩,⟨⟨Z618,Z3858,Z618,Z618⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1923 6),Z2845⟩,⟨⟨Z792,Z4060,Z792,Z792⟩,(R Z1453 u61 61),(R Z2142 u58 58),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z979,(R (R Z4130 u43 43) u107 107),Z979,Z979⟩,Z1558,Z2435,Z3382⟩⟩,⟨⟨⟨Z454,Z3689,Z454,Z454⟩,Z1172,Z1752,Z2761⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u7 Z1973 7),Z2886⟩,⟨⟨Z856,Z4077,Z856,Z856⟩,Z1490,(R u44 Z2243 44),(R u123 Z3255 123)⟩,⟨⟨Z1002,Z4154,Z1002,Z1002⟩,Z1579,(R u57 (R u50 Z2493 50) 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3524,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1057,Z1621,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3778,Z527,Z527⟩,(R Z1212 u72 72),Z1844,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z720 71),Z4029,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R Z2034 u8 8),Z2911⟩,⟨⟨Z916,Z4099,Z916,Z916⟩,Z1518,Z2334,Z3311⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3585,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R u1 Z1647 1),Z2692⟩,⟨⟨(R Z577 u108 108),Z3824,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1277,Z1886,Z2824⟩,⟨⟨Z769,Z4046,Z769,Z769⟩,Z1420,(R u57 Z2083 57),(R u123 Z3087 123)⟩,⟨⟨(R Z950 u67 67),Z4117,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1538,Z2398,Z3333⟩⟩,⟨⟨⟨Z421,Z3623,Z421,Z421⟩,(R u71 Z1139 71),(R u50 Z1710 50),Z2742⟩,⟨⟨(R Z627 u69 69),Z3862,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1345 u59 59),(R u70 Z1938 70),Z2854⟩,⟨⟨(R u1 Z804 1),Z4064,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3231⟩,⟨⟨Z987,Z4135,Z987,Z987⟩,Z1564,(R Z2459 u64 64),Z3388⟩⟩,⟨⟨⟨Z463,Z3703,Z463,Z463⟩,Z1181,Z1775,(R u50 Z2766 50)⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u7 Z1978 7),Z2891⟩,⟨⟨(R Z866 u2 2),Z4081,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1494,Z2280,Z3292⟩,⟨⟨Z1019,Z4158,Z1019,Z1019⟩,Z1584,(R u57 Z2502 57),Z3481⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3553,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),Z1627,(R u123 Z2637 123)⟩,⟨⟨(R u44 Z543 44),Z3786,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1220 57),(R Z1849 u108 108),Z2808⟩,⟨⟨(R u71 Z727 71),Z4033,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z925,(R (R Z4103 u43 43) u107 107),Z925,Z925⟩,Z1523,Z2341,Z3315⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R u1 Z1659 1),(R Z2696 u114 114)⟩,⟨⟨Z590,Z3829,Z590,Z590⟩,(R Z1293 u58 58),(R Z1900 u69 69),Z2835⟩,⟨⟨Z777,Z4050,Z777,Z777⟩,Z1424,(R u44 Z2121 44),Z3178⟩,⟨⟨Z957,Z4121,Z957,Z957⟩,Z1543,Z2412,Z3352⟩⟩,⟨⟨⟨Z433,Z3642,Z433,Z433⟩,(R u71 Z1150 71),Z1724,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 Z1355 123),(R u70 Z1950 70),Z2859⟩,⟨⟨(R u65 Z821 65),Z4068,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2235 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z994,Z4139,Z994,Z994⟩,Z1569,Z2481,Z3413⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3729,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1189 u8 8),(R (R Z1797 u67 67) u107 107),(R u50 Z2771 50)⟩,⟨⟨(R u7 Z688 7),Z4016,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R u71 Z1994 71),Z2898⟩,⟨⟨Z882,Z4086,Z882,Z882⟩,Z1500,(R Z2301 u61 61),Z3299⟩,⟨⟨(R Z1028 u5 5),Z4162,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1589,(R u50 Z2548 50),Z3496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
