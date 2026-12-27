import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 14161600707) (lf 6913024067)) (node (node (lf 10256632915856673923090) (lf 3457383) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1080969475564863656) (lf 7315628109) (lf 109411845445267746617638954)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 14698569875) (lf 131407411994799)) (node (node (lf 98967322140834) (lf 123158724870216) (lf 98967322140834) (lf 98967322140834)) (lf 9298023808194401697964) (lf 68725718605901) (lf 1720444884832075838))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 6912794691) (lf 13208364209366475784230)) (node (node (lf 101715631349909) (lf 3457393) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524836) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433495704) (lf 778263) (lf 13577312605488510795824)) (node (node (lf 127005338443943) (lf 139652204838996) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 121510733455517) (lf 17114734817))) (node (node (node (lf 5570207763) (lf 3473719) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 114912455614601) (lf 62129454243913)) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 1712209) (lf 1135039063399415980)) (node (node (lf 123705863938201) (lf 1490998) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 8120868889) (lf 1666398938913718322)) (node (node (lf 57728185999397) (lf 1917034) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866527) (lf 69825498701855) (lf 1144052859925168320))) (node (node (node (lf 10182981046451145187346) (lf 3178833) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62126769446953) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 1080987069898670284) (lf 69826438324303)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 121510733439131) (lf 8255266875)) (node (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575613) (lf 1144037465621381278) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 8338874188302428700867) (lf 15772475619)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 15906480331) (lf 131407546245291)) (node (node (lf 2080595991) (lf 123156577386536) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 12544200348022960848916) (lf 140203773452463)) (node (node (lf 30239321546787) (lf 131954818023496) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808193998979228) (lf 53332555767837) (lf 14093884496544365527102))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (lf 15906349229) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 828750302635278484) (lf 3424627) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163456660) (lf 7449862223) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 696393) (lf 16175194345)) (node (node (lf 127005875298467) (lf 131956025983066) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 139103322218709) (lf 16980582625))) (node (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 12396644407632502292552) (lf 1957999)) (node (node (lf 1008911880453079196) (lf 136351656640566) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860085) (lf 8120770585) (lf 8121032761)) (node (node (lf 97318121824421) (lf 2080894) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 8523604047) (lf 3187075))) (node (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 120410416439491) (lf 1117024664621465800)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 6107603027) (lf 110620845065368920025317422)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 122610245001371) (lf 1711436586065690716)) (node (lf 10994520702001000833058) (lf 12953575585) (lf 6510338129) (lf 3244301)))) (node (node (node (node (lf 145140366901257) (lf 3211553) (lf 145140366901257) (lf 145140366901257)) (lf 7315267629) (lf 117111747289283) (lf 15772442787)) (node (node (lf 100066162565266) (lf 3309933) (lf 100066162565266) (lf 100066162565266)) (lf 1482805) (lf 14832738501) (lf 131407411962059)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 121510330671253) (lf 9372026984762365821102)) (node (node (lf 56628540137507) (lf 119860995244116) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 68725718556701) (lf 140203706269886))) (node (node (node (lf 1433759) (lf 3326257) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 126457260597442) (lf 131407143297191)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 16040730831) (lf 139104396091627)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 991329) (lf 16175177905)) (node (node (lf 1035927981128999074) (lf 1835104) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691372703) (lf 8265136760400524181660) (lf 16980385985))) (node (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 1044949476249747592) (lf 66527500509225)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 132505178595533) (lf 62129856929839)) (node (node (lf 6644080675) (lf 109963645616186) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 104576584825608357357961290) (lf 8523849851)) (node (node (lf 128105521160359) (lf 138553901154406) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 981897982156300482) (lf 1117024664621220008)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 680003) (lf 132507192090799)) (node (node (lf 1315075283132653602) (lf 126456722931776) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 106115557138605) (lf 999920078253801626) (lf 14020088513050138345532)) (node (lf 102815948431523) (lf 7121298999747529801888) (lf 15101321425) (lf 3162383)))) (node (node (node (node (lf 13423149193) (lf 3227941) (lf 13423149193) (lf 13423149193)) (lf 11611234469) (lf 116561924366530) (lf 13208364209916567371846)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608667668) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 117112082825364) (lf 62129856946281)) (node (node (lf 96218610196643) (lf 128657088397396) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 139103322218715) (lf 17114833089))) (node (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 5436416071) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 3539321) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 14966972615) (lf 139104127639725)) (node (node (lf 123705863954589) (lf 109963377180726) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 991257) (lf 1007715)) (node (node (lf 26940786663461) (lf 136354475212896) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 6510338139) (lf 16175079617))) (node (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 58829979639883) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 6644129827) (lf 1523770) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 104576584825607806998102042) (lf 8523833451)) (node (node (lf 128105521225897) (lf 138554169589866) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238779568176) (lf 140202699612319) (lf 3449251))) (node (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 6241755211) (lf 59930565173291)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 14698586323) (lf 140203907735759)) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 53332555817045) (lf 16980353213)) (node (lf 129204361715875) (lf 13624713411) (lf 15101206689) (lf 3293455))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (lf 1053944579064422562) (lf 15235342531) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3211625) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 14027432139) (lf 109412288176133265261412394)) (node (node (lf 2214846487) (lf 109962437656616) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 981901281160872082) (lf 140203773485263)) (node (node (lf 98967590576290) (lf 1638472) (lf 98967590576290) (lf 98967590576290)) (lf 9298023808194401697948) (lf 68725718605853) (lf 1720444884831944766))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 6912860231) (lf 131407277777123)) (node (node (lf 101715094446217) (lf 3482023) (lf 101715094446217) (lf 101715094446217)) (lf 103366442524820) (lf 7449731147) (lf 1941613)) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 6376022087) (lf 13577312605488242360368)) (node (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 139103053766861) (lf 17114734785))) (node (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 62128917192783) (lf 1080994218401956012)) (node (node (lf 123708011454617) (lf 126456051843126) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 8120967241) (lf 1859795)) (node (node (lf 89464347826477860678582308) (lf 1966192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833775) (lf 8523604059) (lf 1144050660901912768))) (node (node (node (lf 99516071190675) (lf 3211601) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681343016) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 6241394717) (lf 105563317338136) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 1080987069898653896) (lf 69826438324271)) (node (node (lf 15235080355) (lf 138550948364346) (lf 15235080355) (lf 15235080355)) (lf 106115557187741) (lf 121510733373595) (lf 8255135803)) (node (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 1144036915530023070) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 1459208065542299714) (lf 15504007363)) (node (node (lf 86871620378770) (lf 3457387) (lf 86871620378770) (lf 86871620378770)) (lf 3959873587) (lf 14027432133) (lf 130307900334283)) (node (node (lf 4228112411) (lf 1376296) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 121510330785989) (lf 9372026984762366017742)) (node (node (lf 56627600613411) (lf 136352864600136) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 68725987057741) (lf 17114718431))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 127007486189767) (lf 131407143526599)) (node (node (lf 828746454143238280) (lf 3539315) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 14027448523) (lf 68727060930637)) (node (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 991317) (lf 132507192074417)) (node (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 123709890928797) (lf 16980582593))) (node (node (node (lf 14161191059) (lf 3277117) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 1044949476249747652) (lf 66528037642313)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 12396716465226540220488) (lf 62129856929895)) (node (node (lf 1008911880453062808) (lf 138550679928886) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723570860077) (lf 1794139) (lf 206716307046456)) (node (node (lf 101716168335525) (lf 128658296356966) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 8523603999) (lf 3195139))) (node (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 129206509461699) (lf 1117024664621465768)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 5704933443) (lf 132507192090855)) (node (node (lf 29139809902627) (lf 119859653066816) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 120410684874907) (lf 1711436586065690684)) (node (lf 10994736874783114616866) (lf 12953559225) (lf 6510321745) (lf 3260685)))) (node (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 117111747322053) (lf 1053968771877191842)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 15906480325) (lf 131407411962027)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 120960574963908) (lf 9372026984762097385646)) (node (node (lf 56628540203047) (lf 123159530176596) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 105180088500219139439820828) (lf 17114833145))) (node (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 126457663258823) (lf 1071984270166999238)) (node (node (lf 50029725442067) (lf 3424633) (lf 50029725442067) (lf 50029725442067)) (lf 11437233557518980268054) (lf 13893198023) (lf 132507057873101)) (node (node (lf 53330676293657) (lf 139650057355316) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 794649) (lf 16175145169)) (node (node (lf 1035927981531660455) (lf 126458870415456) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117047) (lf 9298167940976811278492) (lf 16712081633))) (node (node (node (lf 945840594210685075) (lf 3408193) (lf 945840594210685075) (lf 945840594210685075)) (lf 16040583343) (lf 1044949476249731208) (lf 13282160193960348811304)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 123709085573321) (lf 69826572574823)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 104576584825608357357961242) (lf 8389615723)) (node (node (lf 101716168319113) (lf 139653412798566) (lf 101716168319113) (lf 101716168319113)) (lf 1581121) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 810733705035423890) (lf 3277149) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833321) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 679955) (lf 140203907735783)) (node (node (lf 1315079681447600162) (lf 128655746220096) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 106115557138589) (lf 990912328639266970) (lf 1711436585126035516)) (node (lf 129204227498147) (lf 6644342851) (lf 15101321377) (lf 3211535)))) (node (node (node (node (lf 368669) (lf 3309861) (lf 368669) (lf 368669)) (lf 12684992683) (lf 116561924391109) (lf 13208364209916567371814)) (node (node (lf 101715094462613) (lf 3375473) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447589) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 7084382990303170461848) (lf 990909030104334484) (lf 62129856946225)) (node (node (lf 100616656707747) (lf 131955623329876) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 123709890977949) (lf 17114800369))) (node (node (node (lf 1543675923) (lf 3359031) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 114912455614661) (lf 1071983720075411622)) (node (node (lf 10404224882845128286226) (lf 3187075) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 16040714439) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 116560447045686) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 6510256201) (lf 1007667)) (node (node (lf 31339370061863) (lf 138553498501216) (lf 31339370061863) (lf 31339370061863)) (lf 105015911309471) (lf 69825498701915) (lf 1144052860462170336))) (node (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 4093878299) (lf 92369177608216) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 122610379350227) (lf 8523833435)) (node (node (lf 6789194545579406164104) (lf 139653681234026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 1144037465621479630) (lf 3482023))) (node (node (node (lf 3691192343) (lf 3359079) (lf 3691192343) (lf 3691192343)) (lf 1080961229026328744) (lf 7315497035) (lf 61030076801099)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 14295916739) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 68725987057755) (lf 139104060407996)) (node (lf 129205167055019) (lf 14161584323) (lf 1013431976714698912) (lf 3326223))))) (node (node (node (node (node (lf 141841429446674) (lf 3211543) (lf 141841429446674) (lf 141841429446674)) (lf 1417261) (lf 14161633475) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3359083) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 1744981) (lf 140203773485231)) (node (node (lf 98967590600869) (lf 126457259802696) (lf 98967590600869) (lf 98967590600869)) (lf 9298023808194401632412) (lf 53332555767885) (lf 14093884496544365527102))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 12027736546106405347394) (lf 128108608643239)) (node (node (lf 101715631349897) (lf 3359091) (lf 101715631349897) (lf 101715631349897)) (lf 101167217803412) (lf 6375989319) (lf 68727060930667)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 1540282755110715414) (lf 13577312604388730732592)) (node (node (lf 100617059360931) (lf 1785946) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 139103053766813) (lf 17114603713))) (node (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 128107132035269) (lf 66527500755017)) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 62128917192781) (lf 1135037413930401964)) (node (node (lf 864779649745649816) (lf 128655075131446) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504365) (lf 6510157849) (lf 1851602)) (node (node (lf 89464347826477860678582280) (lf 2031736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 69825364451407) (lf 1135043461647171776))) (node (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (lf 11216124826914795126824) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 6241361941) (lf 109961363914776) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 1728595) (lf 69826438291535)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (lf 139101174472891) (lf 122610245066955) (lf 2072701)) (node (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575609) (lf 1843297) (lf 3178765)))) (node (node (node (node (lf 13020446866) (lf 3277083) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 112713432342723) (lf 15504007331)) (node (node (lf 100065759912082) (lf 3178861) (lf 100065759912082) (lf 100065759912082)) (lf 3691405347) (lf 14832771277) (lf 130307900334251)) (node (node (lf 6375596059) (lf 126455112319016) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 121510330785941) (lf 9372026984762366017710)) (node (node (lf 56628003282983) (lf 138551887888456) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244535) (lf 68725987057693) (lf 17114718399))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (lf 1433647) (lf 127007486173379) (lf 131407143526567)) (node (node (lf 828750302635278472) (lf 3252619) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638441930791) (lf 14027448519) (lf 68727060930605)) (node (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559979) (lf 696345) (lf 16175194321)) (node (node (lf 819750800968704162) (lf 138553095848026) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200686117051) (lf 139103053717709) (lf 16980517089))) (node (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 936859236700815496) (lf 66528037642281)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 114912858317001) (lf 69826572574827)) (node (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 52233044189211) (lf 16712016057)) (node (node (lf 101716705222823) (lf 131956831289446) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 117108525703317) (lf 3359067) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 129207314800843) (lf 1080992019110232232)) (node (node (lf 12684861595) (lf 1245208) (lf 12684861595) (lf 12684861595)) (lf 66524816023593) (lf 5704933395) (lf 140203907735787)) (node (node (lf 29140078338083) (lf 123158187999296) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021037) (lf 999920078253867210) (lf 1711436586065559612)) (node (lf 102816082665643) (lf 12953559217) (lf 12986944728738600452128) (lf 3293453)))) (node (node (node (node (lf 11275534473) (lf 3178789) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 112163609419970) (lf 1892455)) (node (node (lf 18143619768341) (lf 3162479) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 15906611405) (lf 131407411765419)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 990909030104334484) (lf 9372022478413690945710)) (node (node (lf 10846928735012546469922) (lf 1736788) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823350956087) (lf 123709890978005) (lf 17114833137))) (node (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 126457663250626) (lf 1071984270166999206)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835849238) (lf 14966972619) (lf 132507057873069)) (node (node (lf 10625612834976808796184) (lf 102266795671606) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 104466222637226) (lf 991305) (lf 16175145137)) (node (node (lf 1035927981531652258) (lf 128657893703776) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200686117039) (lf 9298167940976408625308) (lf 16712081601))) (node (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 1663051) (lf 136905372803303)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558553) (lf 132505178595529) (lf 62129856897103)) (node (node (lf 3422871587) (lf 119859250413626) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 104576584825608357357895706) (lf 8389615707)) (node (node (lf 128105521160357) (lf 131957099724906) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260913) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 954848893111279762) (lf 3318163) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607917) (lf 1679437) (lf 61030211084363)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 6107586627) (lf 132507192058063)) (node (node (lf 95119098552483) (lf 131954281152576) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 999919527894007962) (lf 16980484317)) (node (lf 129205167038635) (lf 6644392003) (lf 15101305041) (lf 3244303)))) (node (node (node (node (lf 630813) (lf 3162407) (lf 630813) (lf 630813)) (lf 15906218155) (lf 1630279) (lf 13208337187768711561254)) (node (node (lf 101715094462601) (lf 3408241) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447573) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 120960574849172) (lf 13577312605488510992464)) (node (node (lf 127004935774371) (lf 136353669906516) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 121510733455565) (lf 17114800353))) (node (node (node (lf 1812111379) (lf 3408183) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 128106595147973) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 3219847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 16040845519) (lf 139104396091565)) (node (node (lf 123705863954585) (lf 119858981978166) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 6510256153) (lf 811059)) (node (node (lf 31339370061861) (lf 139653010145376) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866551) (lf 8523620447) (lf 1144052860462170304))) (node (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 6241361947) (lf 98966247473176) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 1008921229322191048) (lf 69826438324327)) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 122610379350219) (lf 8523833403)) (node (node (lf 8560118009301034123428) (lf 136355548954736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238511067168) (lf 1008928926708908190) (lf 3547567))) (node (node (node (lf 3691175955) (lf 3408231) (lf 3691175955) (lf 3691175955)) (lf 1080969475564880044) (lf 6241787981) (lf 109412288176133265261609034)) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 14295916691) (lf 140203773485287)) (node (node (lf 810742502202319010) (lf 116561655005256) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971869) (lf 53332555816989) (lf 2089087)) (node (lf 129205167022243) (lf 15235326147) (lf 1859683) (lf 3178773))))) (node (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 15235375299) (lf 7181459491)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 14832738507) (lf 131407546245323)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 68725987057749) (lf 1720444884026638398))) (node (node (node (lf 13691617436) (lf 3195179) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 113812943986883) (lf 131407277777063)) (node (node (lf 720660063086346376) (lf 3391859) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 7449731143) (lf 68726792478797)) (node (node (lf 14966841503) (lf 1474612) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 794709) (lf 16175194349)) (node (node (lf 127005338427555) (lf 128657491050586) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 123709890928845) (lf 16980582641))) (node (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 114912455598217) (lf 66527500754985)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 62128917192777) (lf 1135039063399170220)) (node (node (lf 1008894837821505688) (lf 131953610063926) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064504349) (lf 8120967193) (lf 2039929)) (node (node (lf 89464347826477860678565896) (lf 2064508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (lf 11216124835161333661736) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 696403) (lf 69826438291503)) (node (node (lf 1017906985415508131) (lf 109964048269376) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 103916399665325) (lf 122610245066907) (lf 68726792364093)) (node (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 53332690051105) (lf 3195149)))) (node (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 117111478853827) (lf 15772442819)) (node (node (lf 100066162573463) (lf 3195245) (lf 100066162573463) (lf 100066162573463)) (lf 3691405331) (lf 15906513101) (lf 130307900137643)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 117112149942421) (lf 8855513644349823500462)) (node (node (lf 56628540153895) (lf 139651399532616) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 68725718556749) (lf 17114587327))) (node (node (node (lf 148439304618014) (lf 3211569) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 113263121064130) (lf 127008828350631)) (node (node (lf 828750302635262088) (lf 3375481) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 14966989007) (lf 13429734148749316948012)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 794697) (lf 16175177961)) (node (node (lf 1035923583082487970) (lf 139652607492186) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691372719) (lf 139103053717661) (lf 16980517057))) (node (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 1044945627757707400) (lf 62129453998121)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 123709085573325) (lf 62129856929871)) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 51133398278171) (lf 16712007864)) (node (node (lf 101716168335497) (lf 136354877866086) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588483047582) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 117110136316053) (lf 3391835) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 129207314768067) (lf 1117020816129196200)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 66524816023577) (lf 745555) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 1572928) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 999920078253867162) (lf 14020088513050138345532)) (node (lf 129204361732267) (lf 12953559201) (lf 15101321437) (lf 3326221)))) (node (node (node (node (lf 13423018121) (lf 3195173) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 116561655931074) (lf 61029808365607)) (node (node (lf 2214797333) (lf 3285391) (lf 2214797333) (lf 2214797333)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 120960574963860) (lf 1974385)) (node (node (lf 10847144907794660253730) (lf 126458065109076) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823350956079) (lf 123709890977997) (lf 17114833121))) (node (node (node (lf 13825851550) (lf 3424565) (lf 13825851550) (lf 13825851550)) (lf 4228243499) (lf 1646665) (lf 1044962122311188646)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 16040714443) (lf 139104127639757)) (node (node (lf 10625756950164884652056) (lf 105565330604086) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 104466222637210) (lf 598041) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 1826911) (lf 16711950529))) (node (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 58829979623499) (lf 132506789404873)) (node (node (lf 2214830107) (lf 3506559) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 6644097059) (lf 123157785346106) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 104576584816600607743361050) (lf 8389615675)) (node (node (lf 128104447385737) (lf 136355146301546) (lf 128104447385737) (lf 128104447385737)) (lf 35738222010417) (lf 140202699612367) (lf 3416479))) (node (node (node (lf 954862087519248530) (lf 3490145) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 5436448843) (lf 61030211084331)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 6107586579) (lf 132507192058031)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 1810525) (lf 16980484285)) (node (lf 102816082649251) (lf 13356277955) (lf 15101304993) (lf 3260687)))) (node (node (node (node (lf 147339658756124) (lf 3227943) (lf 147339658756124) (lf 147339658756124)) (lf 11879686309) (lf 6912811079) (lf 13208364209916567142438)) (node (node (lf 88520954912905) (lf 3441009) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 5302214727) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594008) (lf 778311) (lf 13577312605488510992432)) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 139103053766869) (lf 17114800321))) (node (node (node (lf 3422724115) (lf 3424567) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 110514274869385) (lf 66528037642343)) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 8781650092566125297862) (lf 1135039063399416012)) (node (node (lf 106113677893785) (lf 123157516910646) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 8120868937) (lf 679987)) (node (node (lf 57727649128485) (lf 1884262) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866543) (lf 69825498701903) (lf 1144052860462039232))) (node (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446957) (lf 120410416455883) (lf 128108608430249)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 1080978823360118984) (lf 61030076833839)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 122610379350171) (lf 8255266907)) (node (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208974138999439392) (lf 1144037465621479582) (lf 3383707))) (node (node (node (lf 3691241495) (lf 3424615) (lf 3691241495) (lf 3691241495)) (lf 1080969475564880040) (lf 7315529805) (lf 109412288176133265261609002)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 14698569923) (lf 131407411994831)) (node (node (lf 94569275629730) (lf 119860189937736) (lf 94569275629730) (lf 94569275629730)) (lf 7084401006900703232156) (lf 68725718605909) (lf 1720444884832075870)) (node (lf 837765199746654370) (lf 13624729795) (lf 7181492323) (lf 3195157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26e24f4c0eb004d 0x264a4f5c99d0a4e 0x27ac4f6c52b0a62 0x27be29889b093d7) (w 0x27144df863f1385 0xb4416b891c93e3 0x24dc171891893e7 0x14d449c49f593e6)) (q (w 0x14c429a898093ef 0x24dc17688fc93f3 0x27f6171893693f7 0xa924ffc06f0a31) (w 0x280e0068a0182ee 0x1a62502c63f0e95 0x2312503c3fd07f2 0x282e3b48a098fb2))) (q (q (w 0x1fca506c7f3005d 0x1401787cb117a 0x28462348408941f 0x1e02509c3530ed5) (w 0xd7c19b4a158736 0x11b42eb856c942f 0x1ae435b80269433 0x287643d86189437)) (q (w 0x22bc50fc8cf1075 0x1f92511c2af1443 0x1400f87c71176 0x289e308800c944b) (w 0x11bc34f4a298c1e 0x1f1c0024a2b8c1e 0x28b6365861a8f8f 0x1f3600f87cd0fcd)))) (q (q (q (w 0x1c0c01b47e78fe6 0x9a517c7050fe7 0x12240134a3188ce 0x28ce34d86a10452) (w 0xdbc51ac36d004d 0x28e61b78a1a946f 0x322d1c5a3004d 0x15cc51dc50109fe)) (q (w 0x28fe3048744947b 0x1f5e3eb88350529 0x1764520c5d7006d 0x29160c782ae9487) (w 0x15ba523c07b0561 0x49c2b74a49819e 0x3ec19b4a4b866e 0x22064518880949b))) (q (q (w 0x230c4584a4f9082 0xf041df803694a3 0x2956066803694a7 0x295e244821d004d) (w 0x11bc52cc1fd0019 0x2976129803694b7 0x221645f88cf1109 0x18da52fc6f5006d)) (q (w 0x1a82530c19d0cba 0x12ec52e4a6383fa 0xf6c04a82b094bb 0x20cc428883f052a) (w 0x233446987df0fb2 0xdc401340958506 0x299e034851694cb 0x16cc24384950d3d))))) (q (q (q (q (w 0xd241494a6981f6 0xbe41614a6b850a 0x2946528883494db 0x210a537c8b511a5) (w 0x210e19387df8fbe 0x1db240fc8ad103d 0x22d444f4a718af6 0x233c4664a739166)) (q (w 0x1e0453bc8af14eb 0x29ee187874e94f3 0x20e21bbc377004d 0x16542b748398fba) (w 0xbcc1604a7d89f2 0x2a061d68a1694ff 0x22c4541c8c31181 0x144a543c76d150b))) (q (q (w 0x11b42ba4a898822 0x1f6e3ed88229517 0xb02411c3430ed9 0xdac19b4a8d85f2) (w 0x2a4636c877e951f 0x2022549ca770f05 0x12a43c04809917a 0x49c1e74a958f06)) (q (w 0x2a663338a7a952f 0x22ca403c8bb100d 0x233c42847d98fb2 0x104c289483b9076) (w 0x188636e86209537 0x29e2537ca6f0f01 0x9a53cca050da6 0x230c41a46bd8d7a)))) (q (q (q (w 0xda54ec853106b 0x16f43c14a9f849e 0x2a8e1de83369543 0xb02552c1a30c69) (w 0x282441b4aa7874e 0x2aa61d98a7e9413 0x1db235ec6bb0d79 0x1b943bf4aab9412)) (q (w 0x2abe067833c955b 0x15d2558c2f90e9d 0xd241944ab3819e 0xbc3ea87fa956b) (w 0x1fee1af82a08fab 0x125a55bc41f0c31 0x225c42644cf899e 0xe9601783a50fee))) (q (q (w 0x1e0a426c8b510d5 0x2ae62de886b872a 0x1da455dca75117d 0x2afe3048632957b) (w 0x2b062fe81870c69 0x297a561c3950f01 0x10ac3194a5f8dee 0x2b1e1ba82a2958b)) (q (w 0x2b2618981430159 0x242a2d1c5a50b45 0x16964e189830c9e 0x6b2565c4910831) (w 0x2b3631986370dee 0x18d2567c2fb057d 0xdda568c6f7034e 0x68c0f1437786f2)))))) (q (q (q (q (q (w 0x2b4e27c856e86f3 0xe061c180210701 0xe0e1fc84850831 0x22623c2c3910f09) (w 0xbc37487f910ea 0x2b5602e82949133 0x1f1a56bc3530ed9 0x282c45947c78f92)) (q (w 0x1f963f2801e8f93 0xa4a459c65f0c65 0x282e17182850682 0xf7256cc34107b5) (w 0x2b0a56dc12f0726 0xac2561c7590dba 0x233c50e4add8506 0x107c263871d1136))) (q (q (w 0x1f9e3f3802e943b 0x20fa3e5c8bd0f95 0xac2537c2af14de 0x2b8603d8adf871a) (w 0x186a571c4f10f8d 0x131c38e4ae58dba 0x2ba617c82a095cf 0x1dfa575c28b0561)) (q (w 0x1b7430c4aed8b7a 0x1f763ee885695df 0x2bc646c885787b6 0x15d2579c6130e89) (w 0x6a431b4af588e6 0x2be60d4863a95ef 0x15b257dc3030585 0x14040684afd8b3e)))) (q (q (q (w 0x2c06366877e95ff 0x1cda581c15f0e89 0x98438f4b058d92 0x2c2602880d2960f) (w 0x712585c41d0899 0x184a586c18f04c2 0x1a62587c0070012 0x22d443f4b118c12)) (q (w 0x20fa589c8d310ff 0x2c56469883f916a 0x2c5e1ca886b055e 0x2c0258cc18f0c35) (w 0x1a4c19e4b018eb2 0x2c7658787449637 0x2c7e18e806f0641 0xa4a590c069054d))) (q (q (w 0x17fc30c4b238506 0x1f243a54b258d96 0x2c9e55d877e8f93 0x2aec3b64b298ed2) (w 0x2cb603780ae9657 0x226a597c7130d31 0x2336466889b919e 0x1d5c4114b318e3a)) (q (w 0x1d5c1a4876c9047 0x2216442867e9667 0x2bd600480cf15e9 0x2cd63a986a50ed1) (w 0xba43bc87910ed 0x2c28147f58fea 0xe443c04503800e 0x228645188a0966f))))) (q (q (q (q (w 0x1dfa59cc19d0c69 0x29dc3bf4b3b9626 0x2cfe34b833c967b 0xac25a0c7590f01) (w 0x184a5a1c8c5107e 0xb2c5a14b4582be 0x15d25a3c28315ae 0x22d44334b498d2e)) (q (w 0x2d2e2bb882290cf 0x2bb25a6c7510ed1 0x11c0484aed8ea2 0xa4a5a7c0ad015e) (w 0x22ec44a4b51850a 0x1e441d687c4912b 0x2d561fc847296a7 0x11ca3f8c8bb0fe1))) (q (q (w 0x2d5e2b78571080a 0x24d25acc3b5006d 0xda5adc2850506 0x8841bf4b5d8786) (w 0x2d8654f863896bf 0xaba453c8a70e81 0x2d8e169828b071a 0x2d964ae834312e5)) (q (w 0x2d9e1d880870581 0xa9415080f700e9 0x1904352871c96d3 0xf325b5c4c70d96) (w 0x941bf4b6d824e 0x74c2294b6f8046 0x16b40134b7183aa 0x9341004b738b5e)))) (q (q (q (w 0x12b425d873696eb 0xeec5844b77885e 0x2c263a283350676 0x1e0a57bc60d15ed) (w 0xc41e44b798b96 0x8436143c98796 0x6a416343cb8046 0x2df61c8893696f7)) (q (w 0xca25bfca150f02 0xafa5c0c28b0736 0x1fc44164b838346 0x14458e482d805e) (w 0x1afc01286c0970b 0xcd40768a328d7f 0x2a0c44e46c1867a 0x2e2638f876b170f))) (q (q (w 0xda5c5c4ef1321 0x226c43d4b8d824a 0x51a44dc71d10f7 0x60a0a3c11501d2) (w 0x12f401b4b8f82b6 0x2e4e0fe83349723 0x17ea5cac6dd0efd 0x86419a4b9789ae)) (q (w 0x230c460876a9733 0x2e6e2bd87689183 0x4c0564b9d8eaa 0x2e86466871e973f) (w 0x60a5d1c1610669 0x22f442d4ba582ba 0x1f2e3e5800490b7 0x60a5d3c7510ed5))))))) (q (q (q (q (q (q (w 0x2aec59a4ba9833a 0x2bb25d6cb011757 0x2642598c4c71662 0x1a943b54baf8af6) (w 0x325d9c7531763 0x21d43f64bb58192 0xffc21747ed803e 0x2ee60728294976f)) (q (w 0x16e02d835b0529 0xaba5ddc5c10f05 0x1db211ec23f047a 0x2efe2c68bbd86b6) (w 0xba5e0c21d0401 0x7d419a47f18fe2 0x1acc35a80269787 0x1bc43778036978b))) (q (q (w 0x2f260908336978f 0x221a460c8c11161 0x170c4c848879186 0x20de45a88369797) (w 0x1a3c2b94bcd8526 0x2f4600980ae979f 0x291a445c8a31115 0x11b425f48a3859e)) (q (w 0x2f56009845097a7 0x11b430486ff0d31 0x78c1138b8e97af 0x56c0da4b8f83ca) (w 0x2f6e236869e97b3 0xe225eec013169d 0xb841ed4bdf804a 0x12145aa4be18266)))) (q (q (q (w 0x1fee18587fa96ab 0x1e025d2c2191749 0x1d445094be38ea2 0x29863068a6097cb) (w 0x2b4250ac75d1429 0xbf45b34ad18c1a 0x2f9e18c8b9e96cf 0x1e12310c5ff0c41)) (q (w 0x140457a47858eba 0x256167809495eb 0x12531c61114c5 0x1f4400247cf8f9e) (w 0x163e980048fa3 0x7a3e9c7eb003d 0x1fbc00f47e98fd2 0x1fae3fb802e803f))) (q (q (w 0x1d02017c7f9005d 0x22a43a047ef914a 0x1d0645587408fef 0x21223fcc87910e1) (w 0x233c436484990b2 0x1fbe46787ee90b3 0x21ba422c8c31089 0x230c453486d9186)) (q (w 0x1fde45a87f690df 0x209240ec8bb1039 0x22f43ff48259176 0x205e45e88168fff) (w 0x217a413c8bd104d 0x22f4447485f917a 0x2006456880090e3 0x1f3a40cc8ad1031))))) (q (q (q (q (w 0x225c3e847cf915a 0x1f4e44b87d28fa3 0x123f5c8970fd5 0x21d4017400590ea) (w 0x20c64278830805f 0x255200fc84f003d 0xf62427c9570af6 0xb4c0c782af1076)) (q (w 0x5f243ac28b071a 0xbac1ef417d8432 0x87435048798266 0x11bc204488f8d32) (w 0xe3416983d8912f 0x229e32d874e914b 0x213c4aa87550ed1 0x157420a8512909f))) (q (q (w 0x22a627c846f08ce 0xa94151822502fd 0x9a456c0691157 0x22d62ae85a1111e) (w 0x22ee4a0830511d9 0x5f245ec64d0e95 0x223c363417d82ba 0x8c06848c38d32)) (q (w 0x2494298892e919f 0x26e429988f497d3 0x2fb6599892697d7 0x230a456c0071159) (w 0x2a25f7c3f90822 0x1d5c4aa4bf180de 0x15ec49149558eaa 0x2fb43b58349124a)))) (q (q (q (w 0x22d62ce88b49247 0x144a5f9c4fd0e89 0x144a5fac51901f2 0x213a5fbcbf50b66) (w 0x23aa427c9551246 0xda491c5310a72 0x15ec4d24bf98492 0x2ff65f68bfb9362)) (q (w 0x237a5ffc6a51381 0x236a600c2eb05a6 0x300660088fd05aa 0x300e3a2815f0541) (w 0x18ca602c64d1389 0x248c5f54c078c16 0x3026209844c97d7 0x26e447a85451315))) (q (q (w 0x26042a388e49373 0x150c2a488ea9817 0x22a4dcc9b91816 0x183c3a24c0b824a) (w 0x2592607c4fb181b 0x1a62608c7570ea2 0x176a609c7290e5e 0x1d122edc5df0066)) (q (w 0xc42f045df8c22 0x305e25e8713182b 0x270a60cc39b0f05 0x21ac49a4bff97fe) (w 0x182c0064c1b929e 0x34260fc60d183b 0x1b2c33e4c218242 0x1e0c60c8b7c9847)))))) (q (q (q (q (q (w 0xe441cd893696fb 0x2df65be8c1a984b 0x10d2572c5ff15c9 0x4cc2f64c1b8972) (w 0x30a6092808e984f 0x30ae3ab875312b9 0x7fa616c6570c65 0xd425a86a1111e)) (q (w 0x7f45e2869a985f 0x30ce0d3863a9863 0x30d6126825102cd 0x30de16e82db11b5) (w 0x30dc47e82f111bd 0x1c41b982a2986f 0x131426187e69873 0x1b060fe86c08987))) (q (q (w 0x30ee1c6834307b1 0x30f625784b908a1 0xaba61fc1ef0d39 0x16e44d74c418516) (w 0x170c4d14c43937a 0x2df2621cc430b7a 0xb4447e4c458eba 0xb9c48c48fd91f6)) (q (w 0x25ba47ec8fd05b6 0xb9c48e4c478722 0xb8c47d4c499202 0x26c2624cc4905da) (w 0x2342625c9a50b72 0x313e60c8c4d90de 0x2654628c5271361 0x3156142886e98a7)))) (q (q (q (w 0x289243ac26110e9 0xe743f34c578172 0x96c3914c59873e 0x316e29988ec84b7) (w 0x1dfa62ec4bb085d 0x1b744378c5f91a2 0xe6c1584c618bfe 0x184400880a98c7)) (q (w 0x35c01e8101017a 0xa541948be107b6 0x98416f83d88203 0x319e3ee88d898cb) (w 0x25f2634caa117c2 0x2602635c5270a5e 0x31b663589930a52 0x31be4ea84c7130d))) (q (q (w 0x21e2638c18f15c9 0x5bc1494c7384c2 0xf6263bc34518eb 0x31944ee4c7984c2) (w 0x6fc1ec4c7b9226 0x2cf43a54c7d9416 0x31fe27a886e967b 0x19444c14c818c0a)) (q (w 0x13de27b87ce8ca3 0x320e27584ed0f8d 0x31da1f9c3f30815 0x16143e6440b850a) (w 0x212446c45858b12 0x31de37586328b13 0x321627c859f0a2d 0x2d522c4c5890651))))) (q (q (q (q (w 0xd040804c87896a 0x234c41b82850722 0x23643ee88d1108a 0xa5402a85168203) (w 0x2712644c8d3106e 0x4d42f64c8b85ce 0xcac01e80bc991b 0x323e404882703d6)) (q (w 0x324614a80d90651 0xa52649c81902e1 0x3256142834700be 0x1a6a64bc07b11b5) (w 0xa5264cc61103e6 0x326e02e8be1153a 0x327618b82ff11bd 0x327e4e186cd1381))) (q (q (w 0x2532650c6d312e1 0x326a651c97b071a 0xebc01b4c9b8682 0x329e0b081fe994b) (w 0x13ae27584ed0f95 0x13b64db86cd1369 0x24a2654c6dd1369 0xcaa655c92d0da6)) (q (w 0x16405e4cad83d6 0x32be1428c95052a 0x22fc41b87df0652 0x20ca658c285118a) (w 0x210e205820b1086 0x1dac2c785910fca 0x1fc44068cb11666 0x32c614283490fd6)))) (q (q (q (w 0x163c65788070fc9 0x32542058b330652 0x234441b8a83108a 0xd246588a9511a6) (w 0x20ac0f54c95850a 0x203405e4caf8fda 0x102c14a87d3007a 0x5ac5124cb3850a)) (q (w 0x32de29889c4996b 0x32e63f688910d5d 0x1a6a65dc67903d5 0x5bc14b4bf997f2) (w 0x210e1428842997b 0x32fe37186db0d5d 0x20dc4228cb30651 0x32fc3c088d311a2))) (q (q (w 0x1f343f68a0d1122 0x2ccc3b5858b1086 0x16fc2e082850692 0x2efc504805a997f) (w 0x20dc3ef8c9080b7 0xd245df88c5117e 0x1e0a648ccbf050a 0x2ccc2bb8c911912)) (q (w 0x1fa2644c2850692 0x1f4c4394c919926 0x20dc4234cbf8b26 0x3740728329052a) (w 0x1dac2408843197e 0x210e14283491666 0x2f2423c10b1965 0x203a660c1090086)))))))) (q (q (q (q (q (q (q (w 0x1e0a09ac1350fe2 0x16ec5998cc39576 0x3d40574cc58af6 0xca42a68782998f) (w 0x22c4457884514ea 0x2ebe2c38bae9993 0xf6a665cabb1665 0x1d2a666c3430266)) (q (w 0x288e323818f1446 0x318a667c3911999 0xe745064c638516 0x1b6c12d4cd1873e) (w 0x1dac105832684b7 0xa1464d4cd38696 0x335641381ea9937 0x2ee266bc4810f99))) (q (q (w 0x1dea1a3c285068e 0xcfc2398bb99436 0xfe424282950066 0x154075804901a2) (w 0x144c28b8ad30ada 0x310266cc4f90b3e 0x191c0c7874b1442 0x336e1bb877a9443)) (q (w 0x3376075804900e5 0x2afe4df8abf1381 0x18ea66fc1a5057d 0x130c6464ce18356) (w 0x338e0908572991b 0x1562672c12100a5 0x10942924ce790da 0xe03080030076)))) (q (q (q (w 0x32212c40f0019 0x2d42a94ce98352 0x33b6380803699d7 0x33c631d8cef8dfe) (w 0x291a679c5df0019 0x19460f4cf58736 0x1d7416f810099ef 0x31f61a08c7c8203)) (q (w 0x33aa67cc34117c1 0x20940f5457d8afa 0x33ee280874499d7 0x26c267ec5fd0c35) (w 0xb9c4854cb7996e 0x338e671856c99ff 0x1052680c4b308e5 0x25ba681c3f7087a))) (q (q (w 0xcfc14a4d058f56 0xa141a28cbc9a0f 0x32f66108572868b 0x32080c10112dd) (w 0x12b42704d0989fa 0x34361c887829a17 0x3232632c34118c9 0x28343f585851026)) (q (w 0x1b346478a0c8b0b 0x5ac08685bb0db6 0x1e0c3c08a9501b2 0xa545a8840b0652) (w 0x214441b884514ea 0x9841ec885510a6 0x25bc1c8834105be 0xa143d587a71386))))) (q (q (q (q (w 0x242c65b89c70eba 0x323e1708c9a991b 0x26fa64dc6d3137d 0x14bc4c14d0f914e) (w 0x344e3698d0f1a23 0x32743da89c30efe 0x7aa68ac75d1832 0xa5c68bc32b02d6)) (q (w 0x6c14280df01ae 0x32741cd8c889a33 0x1c8a68dc75d0592 0x6f426181c11a26) (w 0x145c02a8295052e 0xe7c27c8349050a 0x2ccc2bb8bbf073a 0x1d741a4876b0d5a))) (q (q (w 0x32be36d8cae8987 0x5ac65785eb0e45 0x15dc28b8055052e 0xa5c0e081bd09f2) (w 0x3224193851700aa 0x13e42a582850986 0x2ccc2c58577177e 0xd243b586ad0d4a)) (q (w 0x22844e18d1b0eba 0x235441b8a83108a 0x14cc68a88d311a2 0x1ed4646854b09f2) (w 0x2a0c5fe41bd996e 0x15ec59941c191a2 0x32dc3da89c28987 0xe6c66288e897fb)))) (q (q (q (w 0x32263ae8c9d062e 0x213c2c586ad18b1 0x1d741928b33177e 0x343c297897e909f) (w 0x1172657c57b193b 0x13bc3fb855107ea 0x4d222ec5ed098a 0x209c42f845d1a32)) (q (w 0x21dc6578c9d19a2 0x232441b87df10b2 0xa1442788c5117e 0x14cc64483d30692) (w 0x2c0465b8c8d037a 0x1b643c1839d073e 0x2ff43ae877f0da6 0x6f664681bd0382))) (q (q (w 0x6f20e0c63d0e9d 0x4043c141bd8b7a 0x14143ae8c47198a 0x117627c8c428203) (w 0x32340de85bd0201 0x29ac4238d168203 0x234441b8845037b 0x1b64415877f11a6)) (q (w 0x1a943568c590fda 0x162c2c3857b1336 0xe741a48b330ed6 0x1d7414282e500b6) (w 0xa5402e899480b7 0xb9402d88c5106e 0x265202dc349050a 0x266a413cb330b0e)))))) (q (q (q (q (q (w 0x162c2c38c590db2 0x213e36c89c2908f 0x270a423c58d108d 0xe741cf884f0b0a) (w 0x16163ae877f0722 0x13ac3fb83f30a11 0x33421f9c86710b6 0x5ac29d83f3109e)) (q (w 0x161400e805f052e 0x231441b8847132a 0x29d43bf82850692 0x232443b875d117e) (w 0x14bc001401d904e 0x1ffc42e806109e6 0x1b643698cd10faa 0xe741cf85871336))) (q (q (w 0x131c279800280bf 0x1ffc42e85ed00c2 0x1b4c66887d5026a 0xe741cf899b0db2) (w 0xd1402f85270722 0x213441b801d0036 0x22fc53a877f118a 0x209c46488770eba)) (q (w 0x282414a400380b6 0x1ed42de8002803b 0x16e1728ad48007 0x259c02fc6610e9d) (w 0x16c47183050a76 0x161c59988c5106e 0xc3e08969184a 0xd243b282850722)))) (q (q (q (w 0x16e5048b328007 0x1e0c4688a83104d 0x40400185bd0eba 0xe4858c8d196e) (w 0x3352080ca831079 0x8e409aca0d0d9a 0x2a543c0816b021a 0xe00189b08473)) (q (w 0x20ac1a482850379 0x20dc14a41bd8fda 0x5660ac8cba85cb 0x27220e2c2310389) (w 0x10521a2c9270006 0x13ae1fc83f3890a 0x62c30d45098a26 0x63c620418b8c06))) (q (q (w 0x16161d88ca48a77 0x1f56175813307b9 0xd2c413c6ad0ed5 0x16341a6876c8697) (w 0x162c3558768908f 0x211e1a588470fca 0x1d3a427c2eb199d 0x1ec44e3485b8caa)) (q (w 0x217e1c8896f10bb 0x278c4ef82e71179 0x277463e897490cf 0x25dc1a08c7a95ab) (w 0xb9c3268ad497fb 0x1ec45fe82e70e96 0x20dc3ec87dd10ce 0x217c3c188d311b2))))) (q (q (q (q (w 0x33644b4485f8eba 0x2b561a08c7890cf 0x2d441948239064d 0x20dc4228a750816) (w 0x8e642a885310a2 0x170c295886712d5 0xe442db8285064a 0x19343a588b1106a)) (q (w 0x219e1c8897705ce 0x2b5463dc52b12d1 0x31f645c87dd17fa 0x31f4644c8bd1389) (w 0xa1419289a519b2 0x170c4e188670b6e 0x2ff645e8bfc98fb 0x323617382df12ed))) (q (q (w 0x20d445c885317f9 0x219c6468c7d1072 0x217c42e87bd1386 0x119c26f485d868a) (w 0x2b54633878290bf 0x259a433c75d0722 0x43409a4bfd8a6a 0x31f62958994826b)) (q (w 0x3236264801f10c9 0x4264ec5ff10dd 0x14d44c147e18fc2 0x32ee36d8780995f) (w 0x2712662c75d073a 0x8e456a4cd1995e 0x2b5643084c88473 0x272a42ec85d1215)))) (q (q (q (w 0x33563bf8b010da6 0x336642e87b70689 0x25bc433c2df10cd 0x12cc2174d0f9386) (w 0x33646874d1387fe 0x13e42ca851699b3 0xd0416f82389a1f 0x1ea44ef89790722)) (q (w 0xa141a28cd90f6e 0x8e6485885d0eba 0x217605c80b500c1 0x20e641c88b91911) (w 0x154266cc8491195 0x330268ac8bf10b2 0x160c62c4d17900e 0x1aac62c4d198b02))) (q (q (w 0x2a0c599876b068e 0xd243ae88bd1162 0x322262cc6d90816 0x1e0c46987d91916) (w 0x29d462c877e9913 0x27143ae88bd115e 0x270c6448c8b1072 0x32b241cc2390eba)) (q (w 0x1f940de88250a9a 0xd1c14283490eba 0x33240868cb2837b 0x1a940b581bd0652) (w 0xa4c66283470d56 0x29d4599876b0696 0x22bc5418835108a 0xa1417388bd1162))))))) (q (q (q (q (q (q (w 0x270c4e283490eba 0x2a540868cb0837b 0x1f7c53a8329198a 0x4361a4875d050a) (w 0x325465985891989 0x16261a4875d050a 0x212450688d91989 0x16042c183290f9a)) (q (w 0xa14599834b0a9a 0x171c2e283490eba 0x8e40de88389093 0x20e6017882a837b) (w 0x219c62cc7b712dd 0x1edc62348679386 0x2a5455d88429913 0x210a645c75d0b8a))) (q (q (w 0x4d2421c75d1092 0xca4662878102d6 0x29d4535840b064e 0x231445f88370fbe) (w 0x17946458843026b 0x102e1a4875d050a 0xac01685c51929 0x172c2c448438eba)) (q (w 0x2ccc2c8858f0afe 0x15fc08645898816 0x20cc2c4410d9666 0x210c09a840b021a) (w 0x102c1a4875d050a 0x4d606e8cbe821b 0x322408682df18b1 0xd140de88671386)))) (q (q (q (w 0x5440b8410d8472 0x53c10381ea837b 0x102e52882948473 0x1d2a2c4c10d1215) (w 0x170c4d248439162 0x219e2e2877e9093 0x2712528c74b1389 0x1ee41a24c898a72)) (q (w 0x322e1c8896f0b12 0x2ab264ac6eb0c69 0x17fc5164cad8b8a 0x32c661c8a64945b) (w 0x15e02b82890529 0x32ce0d1830303c1 0x3326158823b0565 0x129468dc1131419))) (q (q (w 0x347e43d871e9a3b 0xafa68ec7cd1a39 0x182463b4d2185f2 0x348e1e2808a98ef) (w 0x22a692c3bd0669 0x29b415f80470776 0x22a42b94d2785f2 0x343c2ca8cdd0ade)) (q (w 0x4c41ef4d2989f2 0x2d0c5f2413186ae 0x2f025a1c3950506 0x34ae19b833b0496) (w 0x34b611a815303d1 0x1d2a697c1150bf5 0x21d2539c71d14e6 0x86c19e4d318686))))) (q (q (q (q (w 0x1f5c41e4d33866e 0x34d610e833a8faf 0x114269bc3f70869 0xdf40134d3989b6) (w 0x108c5074d3b86f6 0x12b421a4d3d8842 0x843624d3f8802 0x1bc1514d418046)) (q (w 0x1f3a6a2c3111a87 0x63c30082b300fa 0x46e08d81489a8f 0x22fa6a4c4b50ae5) (w 0x199c3a74d4b8fde 0x18ec32d842e9a9b 0x342c2294d4f8c6a 0x45c0a44d0b889e))) (q (q (w 0x2c926a8c0af0156 0x9844524d53883e 0x1d443698b88914b 0x355e0c781c29aab) (w 0xce26acc27703c9 0x35760938d5b8242 0x2cda6afc75115ad 0xe541574b378eba)) (q (w 0x358e0fd869a9ac3 0xe861d0823d0f01 0x1dfa6b2c6c90f0d 0xf626b3c6d90b7e) (w 0xcd2070c3dd01c2 0x10e430c4d6986be 0xd9419a4d6b8e3a 0x1fbc4574d6d875a)))) (q (q (q (w 0x211a6b7c74b0fdf 0x17642b648478eae 0x1f4c425835c9ae3 0x212e2c7876886bb) (w 0x209a6b9c4f90a35 0x4443c1482786b2 0x18ea088c3a30562 0x1b843f843a38966)) (q (w 0x35de0d6863a9aeb 0x1d3a6bcc01d0ed5 0x45c0484d7b8cba 0x35fe3668b409afb) (w 0x2b66165838d15b1 0xac265ac16f1969 0xa0c165839300fe 0x360e100833a9b03))) (q (q (w 0x6e46c2c35307b1 0x1f7414982af1b0f 0x234c46c8837107e 0xd4c1ca82830596) (w 0x7ec1df833c9b13 0x363612983ce9b17 0x2b5a6c7c2490d35 0x18626c8c8531506)) (q (w 0x7ec19e4d93894a 0x365e32c86349b2b 0xf626ccc5871665 0x8361a78293041a) (w 0x1c8a1a7c34f18e9 0x1db263ac261098e 0x28926cdc57f0eaa 0x8bc1ec4a258076)))))) (q (q (q (q (q (w 0x5540a682929b3b 0x367611d8d9c9b3f 0xfc26d0c7570ed5 0x214a6d1c2fd0286) (w 0xd4c5c44da59506 0x9440d74da784c2 0x36ae12781ae9b53 0x1e426d6c0310115)) (q (w 0x91413e4daf8e52 0x41408387829b63 0x1c0c2eb8790820f 0x15b425e86989b67) (w 0x180430187ce9b6b 0x32ce32e8cb29b6f 0x1d6c6dcc5c30f05 0x36f612b87369b77))) (q (q (w 0x363a6dfc6dd1681 0x2ab26c7c1af04a2 0x160c3b64dc18b92 0x15dc56b4dc386ae) (w 0x371e32c8aa49b8b 0x22a6e4c5c31601 0x1c046b14dcb823a 0x16c5354d638c12)) (q (w 0xbec1d38b8280b7 0x373e1a987729b9b 0x5fa6e8c6090c75 0x374e15182a7061e) (w 0x34a68dc49d1a35 0x8640ff4dd581de 0x376607680d09baf 0x1dfa6edc48508e1)))) (q (q (q (w 0x10526eec75b0b86 0x3bc19c4ddf8926 0x21d448d4de181f6 0x24a448c892d123a) (w 0x1ec4774de391f6 0x379615782b1031e 0x113a6f3c0f700e5 0x22a69fc4531a7e)) (q (w 0x37a615f82c30246 0x37ae14182cb055d 0x2b4a6f6c04f1815 0x34a6a4c4f91a92) (w 0x33a26f7c06900e2 0x33a631a86330852 0x2a5408382331419 0x68431a42338f02))) (q (q (w 0x13da6f9c6591be3 0x3ec01344f589ea 0x1fe446b44f7892a 0xc3c188801491af) (w 0x1aac1a687e49beb 0x29ea1a6c7690eda 0x8c465d4a7b8cba 0xefc38287908463)) (q (w 0x37de11480269977 0x37e61b38369004d 0x3dc6fb4dfb8542 0x1a7a6fbc2a50542) (w 0x2403a4dfd83fa 0xb0c6d582c09bff 0x380e3ee83d89c03 0x24d44b28c7112b9))))) (q (q (q (q (w 0xfce50383f29c0b 0xfc2703c36b0669 0x584074817f0392 0xaa415f8335066e) (w 0x72601083a705e6 0xe9c0e480eb142d 0xbc41081948393 0x114469b84529c13)) (q (w 0x38360ce81de9c17 0x36ea707c06f0a2d 0x291a708c4ef189a 0x377a709c86f107a) (w 0xff420a4e1587fa 0x386606785729c2f 0x2bb270dc3fd0831 0xa5270ec88111aa))) (q (q (w 0x19d43bf4e1f86a6 0x33c19d46758aa2 0xb1c0e882c09c43 0x388e10883d883a3) (w 0x3896152804716d1 0x287c3c1873b148d 0x11bc2b64e2794ea 0x1274254871c9c53)) (q (w 0x1d5c1a1876a893b 0x29262808a488953 0x1d12715c2fb1705 0x58419e4e2d89fe) (w 0x97c38f4e2f879e 0xb5c15a4e318d5a 0x38ce182874e856b 0xf7a71acd8910d5)))) (q (q (q (w 0x16443b64e378fba 0x1f3271dc3571c73 0x32fa71ec5830b02 0x33c5694e3f81ca) (w 0x390e14182949c83 0x5fa722c0e307b5 0xc140454e4782b6 0x392e0c281669c93)) (q (w 0x3936108821507bd 0x1ca727cb2b0f01 0xa0c4514e518012 0x145c27d84149147) (w 0xa0c1594e538a3a 0x1c0ad8b689cab 0x396633384529caf 0x396e186806f17a1))) (q (q (w 0xafa575c38d15d5 0x1bc1534e5d8336 0x39860fe869a9cbf 0x5fa731c36b0ef5) (w 0xe546f54e6582ba 0x39a61a4876a9ccf 0x39ae037830d0549 0x2292736c5bf1559)) (q (w 0xd246bc4e6f8686 0x1f3468d4e718eae 0x2ae63a88ab89a37 0xafa739c00700e5) (w 0x16f45804e75877a 0x39e620284709cef 0x37aa73dc28900c1 0x2c8a73ec395031e))))))))) (q (q (q (q (q (q (q (q (w 0x267a591c3530596 0x1346e54e7f8a4e 0x2b1656280369b97 0x3a0622784ad08a5) (w 0x329a6ebc15d1bad 0x82c0ac4ca78492 0x3a0e37e8dd082b3 0x2e02742c6111bf9)) (q (w 0x1d7460c4b818eba 0x30ce3068c329833 0x37ca656c75b1959 0x19046a94df38dee) (w 0x39a63ab8e689aa7 0x30ba577c5ff15dd 0x1d7c6404c2f897a 0x15f63b1857c9903))) (q (q (w 0xd3a1a5c7570695 0x1d74686434f85be 0x2dfe3ae8b7e9a1b 0x2fba622c3251889) (w 0xb2c5a14bef87fa 0x31863ac8c609687 0x334a001c77d0005 0xa442c44cd38eae)) (q (w 0x4363be810c8b13 0x1c32645c1b71915 0xa385c70b006a 0x1df42c440038522) (w 0x4360db810c8b13 0xda386c2911915 0x4c0f14c8b84a2 0x3a2600981e49d0f)))) (q (q (q (w 0x29725aec3c516b9 0x1a645ff4e8b8246 0x122c20c4e8d8d46 0x10d4747c44f08a2) (w 0x1f5e3eb8a469d23 0xc0c19e8161035d 0x3a5607b83889d27 0x16d274bc19f057d)) (q (w 0x15d42b680ef0922 0x7dc19a4e998706 0x264c2bf89a29d37 0xe346664baf975e) (w 0x237448d8e9d85aa 0x34274fc91d1232 0x842da4ea1809a 0x3a9609183c69d47))) (q (q (w 0x247448d83431bc5 0x352e6a587689bc7 0x11ca56fc2cb15bd 0xa2c48c4ea7890e) (w 0x128c44c4ea99236 0x1e0c3bf8551047e 0x3432755ca7510b2 0x3abe2548ead9576)) (q (w 0x18d2758c5cd006d 0x6740f04eb38356 0x2cdc55d84a89d6b 0x2b3e0cf8ace9d6f) (w 0x2ca275cc21704f1 0x20c0064b298ea2 0xe6c14582b69d77 0x3af60d38036856f))))) (q (q (q (q (w 0x11325acc3b716b1 0x54c6754ebf8026 0x37435287e51b3a 0x310419483270902) (w 0xa2c41184a90696 0x211454187570686 0x1f744578a1f1162 0x97c1ec4ceb9172)) (q (w 0x207440a425f86aa 0x50c5ee891e902b 0x2f764978be90a6a 0x24aa743c6651d0d) (w 0x49c01b4ec18dba 0x91439b4ec384a6 0x3b1e063833a9d8b 0x3a82764c0f10289))) (q (q (w 0x1c243c84ea1823a 0x3b36004808a9d97 0x802767c65d0c69 0x11c2768c00b08d6) (w 0x3392769c4b307fe 0x1872672c743024a 0x7fa30ec18f0c92 0x1a743088ed58496)) (q (w 0x9340ff4ed78d32 0x278276cc69f0d32 0x26b276dc9df0ea2 0x26ba4d6c7510eb6) (w 0x26b64d689e70eaa 0x15ca76ec3950f0d 0x11c4554edf8b3a 0x3b860038a6d05f2)))) (q (q (q (w 0x3b8e2d385ab004d 0x3a825e4c1271791 0x2e1c38e4ee581de 0x18dc74586349dcf) (w 0x286c34d4e8b8586 0x3bae32d844a9dd3 0x12a2776c7ff1021 0x89c1544da59b4a)) (q (w 0x3ec1c24eef8452 0xa946588ef1844a 0x33ac3a54cb19a86 0xe544ba4ceb85ae) (w 0x125428d4ef393c2 0xa9a77ac7430926 0xb8402b4ef7844e 0x3be6112818280af))) (q (q (w 0x3bee17b806f1961 0x28123f7c7ef1409 0x3cc6a14efd85c6 0x13ec27e8a029dff) (w 0x16842ce80269407 0x3c0e21586389e03 0x9a782c6570dea 0xcdc0fa8f07818e)) (q (w 0x47c6ea4f09866a 0x3c2e19d83351bab 0x26fa1aec21506b9 0x145a786c90b0c8e) (w 0x25545384f0f80ca 0x1bc401b49558a96 0xb2415288fc94e3 0x3c4e0f883349e23)))))) (q (q (q (q (q (w 0x34c013811f06da 0xa340c48d609e2b 0x8547114f1785a6 0x1e0454a88989c47) (w 0x3c661d382be9133 0x1c1c3c884b90c75 0x2c7c1534f1b8e86 0x12243634f1d8542)) (q (w 0x298c34d8a390452 0x115c3f34f1f8e86 0xd8c1b080269e43 0x3c8e03882a686c7) (w 0x3c9619d811f01a5 0xa9a3f7c5ff0fdd 0xda793c17906f6 0xe346754f2983f2))) (q (q (w 0x283471e834c99d7 0x1e0c54a85c70fe2 0x22c4541834b0ec6 0x38f64578a75198a) (w 0x1d8c68c87f10699 0x219a68cc39f0696 0x331471e8d190db2 0x22c44578a8314ea)) (q (w 0x317431b4cc58ec6 0x5dc1504c5d8c6a 0x1f5613087d49a33 0x2cee36e8b3b15c9) (w 0x289271ec3c31d95 0xa546cf80e50902 0xac456b8a13041a 0x20fc54187dd055e)))) (q (q (q (w 0x234c46888d9106e 0xd4c16582830f02 0xbbc16e8936944b 0x238c16b88de9e57) (w 0xc0c3a74f2b9e56 0x2f0a797c6671e5b 0xc0c00a4bc386da 0x2a741494f31860a)) (q (w 0x223c6534a9d87b2 0x335a799c7430d42 0x2b5c108823301c6 0x234c6c283db17ca) (w 0xd4c3a88855118a 0x185c3008a248423 0x5c2119c751072a 0x6e430bc197102a))) (q (q (w 0x36741ec8293041a 0x145c4ca41b986a6 0x15dc3a084e50a0e 0x214c54187dd15ae) (w 0x215441b829500aa 0x83614183530596 0x1d062b680c71461 0x15ba40ac4f915a6)) (q (w 0xdcc53247418e82 0x1cd4397822a86e7 0x9fc35f822a944b 0x9c069846d144a) (w 0xb0a518c0350066 0xbf45534a658346 0x35d63718d7499af 0x1a7434c816503fd))))) (q (q (q (q (w 0x8d410386169b3b 0x9bc39b414d829a 0x1e4211ac6f1040f 0xf0c15f4617877a) (w 0x3b8c28b4f358356 0x3ce6256842e9e6f 0x3cee31a81ab1589 0x5fa79eca831739)) (q (w 0x3cfe5b480750042 0x1e427a0c2f51d2d 0x87c13e4f438e06 0x299213ec1e303c2) (w 0x3cc0a24f4585ea 0x3d261308b889e8f 0x232a7a5c2f51705 0x20643f44e039c06))) (q (q (w 0x3b0e25e8ec29e9b 0xcda7a7ce8b1c55 0xbec5324f51874e 0x3d561dd80369ea7) (w 0xd4c1ed4f578772 0x365e3798d969eb3 0x197c781c7071e05 0x3d762f785129eb7)) (q (w 0x3d7e28c8bf500e5 0xb1a7b0c3c5006d 0x33641944f63833e 0x1946328890a99b3) (w 0x1e427b2c6a51b4d 0xc8a7b3c3c50baa 0xbb463c4f69810a 0x2d605a8c569ed7)))) (q (q (q (w 0x1e4262bc17b0551 0x5dc75a4f6d8dfa 0x3dbe5aa85729d6b 0x78a7b8c4f91a92) (w 0x186a7b9c2770cb2 0x21f236fc18d0dbe 0x13fc7144f75910e 0x47402680909c53)) (q (w 0x3de612783ce9eef 0x3dee091811d0679 0x17ea763cdf91d8d 0x136c3dc8d0f1d92) (w 0x11f465f4f7d8b2a 0x3e061078cbe9eff 0x28c27c1c4f90831 0x1ef4333874502be))) (q (q (w 0xccc19780c70ef6 0x2c0038f830ade 0xb8c1ee4f8388be 0x17f44b78941041a) (w 0x3e163a989c0841b 0x271449389c7041a 0x57c095822b04ae 0x17ec76489e900de)) (q (w 0x13e468783330e8a 0x11b425583831a92 0xef4019838b08be 0x8361d687c50bae) (w 0x105c245843d097d 0x3b262b684f90832 0x175c005878d041a 0x15c46a48382841b))))))) (q (q (q (q (q (q (w 0x8362eb820d065e 0x1dea7c3c4f90e89 0x1dea7c4c571065e 0x3e2422f8f8b946e) (w 0x3e362c389b09f13 0x3e3e293852d11d5 0x3e3c47385331325 0xe0c3c68ec89f1f)) (q (w 0x28c27c8c00b0bae 0x117c0af8e170cce 0xcbc063856d0e8a 0x3e446a484f90666) (w 0x3e2410683ad000e 0x1d443c1420d8bae 0x27aa7c8ca751392 0x16f44d84f938b9a))) (q (q (w 0x1ef27cbc9c91f2b 0x3e244f585fb07d2 0x83400584190916 0x1dec1b287c29f13) (w 0x3e267c98f889f33 0x27927cdc60d0e89 0x32da7cec9bd0a62 0x13e42b68f9f8b9a)) (q (w 0xfa47c14fa19f12 0x12ac20a8cb70bf6 0x35247d0845f0ad2 0x3e0e106800b1f12) (w 0x3e26742870b097d 0x3e864de85271341 0x3e8e3a8875313b5 0x25027d2c3a70f81)))) (q (q (q (w 0x27044df890b18e2 0x3e843c188d310fe 0x3e967d1838b1f4a 0xcbc2db877b138e) (w 0x3e9e2e68e850ae6 0x3ea64e085ff137d 0x3e962db87651f49 0x26fc7d5c7591675)) (q (w 0x61c7d6c9c91382 0x1dec0c2832d02ce 0x1d0c7d289c71cc6 0x3e242db85cd1f4e) (w 0x3a1421e865b0cce 0xe0c20b80250916 0x834005863d0832 0x107c4c44fa59f06))) (q (q (w 0x2cec4ea4fa7939a 0x26ea7d7c9e1139a 0x2d3c0394fb18a5e 0xf8c1f383a70ff6) (w 0xd4019822b04fe 0x27842de89b680e7 0xf9e2de89b287c7 0x1fee4f385bd1375)) (q (w 0x145c039cb0300e5 0x105401384490cce 0x2c003856d08be 0x352419780c70666) (w 0x2c0e7c18fa509f2 0x3ece4df8d531305 0x3354469887f1382 0x3ed67d189c31392))))) (q (q (q (q (w 0x34624c6cfb11319 0x3ed44c64d19861e 0x145c03980269f63 0x3ec422486670826) (w 0x16dc25a85cd1d0a 0xccc10680071606 0x3524197877b018e 0x3e0c7d284f91f36)) (q (w 0x175c37c8ec880e7 0x2c0e7d18780841b 0x1cc1c187291d91 0x105a764cf930016) (w 0x1cc0058ec90cc2 0x33740bc8dfa9d93 0x52428b8b1f169e 0x1e841de8027075a))) (q (q (w 0x117c20a84490cca 0x13e4019800b041a 0x26fa58fcd49018e 0x2f8c7c1c9c10dba) (w 0x29d47c18b029f4b 0x31244e3874b115e 0x5e4581c9c9138a 0x199465b87b91462)) (q (w 0x11b420a80270cae 0xe2c31e856d08be 0xccc27c800b000e 0xcbc3bd8b1f018e) (w 0x28c60398ec91a92 0x276258fc3091a85 0x1d2a7d8c7510eb2 0x3e7c5184fb791fa)))) (q (q (q (w 0x3e7e4fc89c49463 0x26fc4c1841f15dd 0x3eee43f8fb99382 0x3ec43c18fbd91a6) (w 0x19841c5863d1392 0x3524197877b0caa 0x13e42b685b71d0a 0x198420a8485041a)) (q (w 0x3b24039800b1462 0x8367c9857080e7 0x832518c5d70ae1 0x2c20c802301a2) (w 0x1cc0198383000e 0x3b267c68994841b 0x23445418f8d8ed2 0x30445ff8fa10f06))) (q (q (w 0x12f476b87ab138e 0x19842b885b70b9a 0x34451883cd041a 0xe0c20b8023004a) (w 0x2c003838b0832 0x83603980350066 0xa827d0c4e712a5 0x265a7dfc37305e6)) (q (w 0x1f1259dc9991676 0x17fc4cb4fc18766 0x17fc30d4fc39332 0x2b407880769f8b) (w 0x354c48f4fc78156 0x2daa7e4c9291256 0xa1455a487b90f6 0x2494297891e956b)))))) (q (q (q (q (q (w 0x3f2e07580d096d7 0x3efc0388179004d 0x3f3e1a289589f9b 0x35247e8cfcb0a2d) (w 0x83401984f9000e 0x47c2b8407380e6 0x2c20b420d824e 0x3443c785709fa7)) (q (w 0x14ac4e24fd5800e 0x3ec44f34fd7932a 0x2ec27eccc111f63 0x271c4b789c30686) (w 0x234454189591382 0xe2c1d789c90f06 0x1edc1e487a91fb2 0x3f542f08fd70cc2))) (q (q (w 0x94c2b886990b6e 0x8c003803701a2 0x2c20c8383041a 0x25327e9c0731fa6) (w 0x245c4e989e51446 0x245c4f2893305ce 0x3f56086892e9447 0x3f66129824b0d35)) (q (w 0x1e041f186d307cd 0x1d744b14fdb8f06 0x3edc4b04fdd9822 0x32f42b64fdf868a) (w 0x1d0c20c83830046 0x32f600580071fa6 0x31c27d8cfa31f61 0x27044a08dbf1626)))) (q (q (q (w 0x27247e9c90b137e 0x3f5c7f1c6671fc3 0x3f961df83b91866 0x15c4066803704a6) (w 0x3f9e742838b0c7a 0x23d27f4cf2b0e95 0x3f9401b4feb8a5a 0x10f47f381271d86)) (q (w 0x18f41c184171d0a 0x32f4039800b0716 0x3f960fb8166997b 0x13e40038fd11ee1) (w 0x3f627e8c031197a 0x3f467e88fe78c22 0x213a7f6cbff138d 0xebc3e04fef98ce))) (q (q (w 0x3fce130896e9fe3 0x3fd6093811f15a5 0x32f47fa8fd1006d 0x2a4c7f44fd180e6) (w 0x13e47cd4a939392 0x3ec45494ff7997a 0x1f644f9874a9527 0x27243c188d313ee)) (q (w 0x3fe64e28fb10b6e 0x3fe431e86651605 0x5d41154b038c7a 0x3f843348413004e) (w 0x27145498e0f1606 0x92c1c5863d1fee 0xee41df83a9048a 0x16dc0638ff5006e))))) (q (q (q (q (w 0x13e40398b550ada 0x32f47b8832f0ef6 0x1d346014a939fa2 0x3fde0bc822a9607) (w 0x3fe64b78353124d 0x3fee4688a830ed6 0x3ff65ff89c90f06 0x18f47f08663138e)) (q (w 0x2a4c7cd8b031f62 0x16dc1dc83a90716 0x1dec27c8b550ada 0xdc1df8f71065e) (w 0x3f440398cbd1fea 0x32f47fa80371fce 0xfdc20b407380e6 0x941c24a93887a))) (q (q (w 0x14ac4cc4b038046 0x1114245841a997b 0x106c00488ce9fa3 0x2ffc3b548cf882e) (w 0x22c7e580ae9fcf 0x19847eb4fff809a 0x2652800c031119e 0x1d844ec50038a4e)) (q (w 0x314a802cc2b12c6 0xff43a250078b9e 0x3ffa805c00d2013 0x3b84151808b0132) (w 0x3ff419f82f914da 0x234454189c71fce 0x199c4e490050f06 0x93c1c583c90f7a)))) (q (q (q (w 0xc446784490b6e 0x28ec2b9856d200e 0x1247e54ffd8706 0x3f5c32d8fe29f97) (w 0x40048038ffd075e 0x233c2b6838b0c7a 0xe0c0398a3b0ae6 0x1d844ed4fe38062)) (q (w 0x1d644ae4ffd92ca 0x1dea7fecffd0eba 0x3f5c32d8b851bb2 0x15cc7f18031119e) (w 0x3f8e1c180731476 0x15b27ffc2f31155 0xdc800c5d71476 0xe0c51e500d8706))) (q (q (w 0x199c4558fcea01f 0x15b42e68f9305fe 0x233c7e580371476 0x40341e883cd201e) (w 0x1cc7f18383041a 0x234c3ec8a50919f 0x29467d889c90f06 0x25da4fec9f313f9)) (q (w 0x27f64fe89490596 0x28ec2b980cf2015 0x233c7f1c38300e6 0x40360c78a2c919f) (w 0x15cc807c0cf0019 0x19746bb50119476 0x404e3ac89c09aef 0x8aa80ac1810455)))))))) (q (q (q (q (q (q (q (w 0x19943d181810702 0x13e428b47358e6a 0x233c7b8811f1f96 0x406618682a2a02f) (w 0x260c80dc53711d9 0x407e7e58516a03b 0x10ba810c04d0115 0x3fbc686502387ee)) (q (w 0x272448589b111da 0x343a7f7c95912de 0x1782812cf711f96 0x10f48115027806a) (w 0x40ae034800ca053 0xb444a0502d8a2e 0x11c006502f924e 0x25341688932a063))) (q (q (w 0x3b067608928a067 0x380281ac2f31f9d 0x3281bc00d008e 0x103c7cf503987f2) (w 0x33c27c900aa077 0x233c80b80731ee2 0x402e01a83c6919f 0x405e4b98dbf12e1)) (q (w 0x40f605382bb015d 0x259c4b88d5312e9 0x410629c88e0a07f 0x410e4ed86a513c1) (w 0x19c1c0822b004d 0x4034484504580d2 0x26dc4d989b5127e 0xa947e58570a08f)))) (q (q (q (w 0x3efe7df82f3090a 0x41264ad86d312bd 0x25f629a852b12f9 0x25844f28fd51225) (w 0x25341458a229fab 0x381447f4a2392ca 0x31c448a4e0592b6 0x31c64ec894b13a2)) (q (w 0x6e2825c3731641 0x140470c41b99b3e 0x386601b84b51b3f 0x40e652490390ad9) (w 0x3b5a826cb131b7d 0x3b5a827c253187e 0x30bc25e8e1b004a 0x413c01b8a3b0ada))) (q (q (w 0xc8a76bc383041a 0xebc161904503aa 0x1a4122824b049e 0xb7447641d5808e) (w 0x1f643a590519282 0x27247ee8782a0a7 0x7544e2905311a6 0x102a0eac38b0c7a)) (q (w 0x27844998a05050a 0x246a829c96513a6 0x1cec3ae9055852a 0x22bc41a8a750f06) (w 0x415e829874b1162 0xa1482cc2e511a5 0x27944bb892f1a1a 0xb2482b905b92c2))))) (q (q (q (q (w 0x1eb419f83c90586 0x18f40ea877b19b6 0x1a402a824f0716 0x75627c8517008e) (w 0x6043db87a92089 0x1e3c2f081d50cce 0x3f2c0348ad30b6e 0x119c0068f0f0a2e)) (q (w 0x413c50383f30c12 0x94c12582451fb2 0x3b5c7fa84f9006a 0x15ba0eac073119e) (w 0x35221f9c4f9203e 0x3fd427c8037203e 0x75403988cf1dae 0x3b5e236803683ab))) (q (q (w 0x15ba617cc2f006d 0x407e08f800d0a02 0x41761298a070019 0x1a743a183330ae5) (w 0x196c389505f8d32 0x3b0c82f50618cc2 0x3f8e7f181d4a0c7 0x32832c2d70e95)) (q (w 0x41a671490679492 0x41ae0ea88cf00e6 0x3e467f48f91115d 0x25dc4a487511c69) (w 0x3e444f2892f1226 0x18f43de8665138e 0x249c6c4890a9c6b 0x1d443c1894112de)))) (q (q (q (w 0x38d433389c71392 0x145c033802706da 0x13ac19d8f0f1bf2 0x417482f80cf08ce) (w 0xea41df824b0772 0x233c039838b04a6 0x16dc7f184f903aa 0x13ac8314e35a0d6)) (q (w 0x38644678073084a 0x3fd40ea906b1c6a 0x37e415340739fc6 0x3bc08f80d083ab) (w 0x2a0c3b489c6919f 0x13fc80385749c6b 0x27227c8c009119e 0x1da445f8a751f4a))) (q (q (w 0x278a7f1cfed1f4b 0x15d27fac99f0a56 0x41760049007919e 0x417e56584ff0706) (w 0x17bc2f0506380e6 0x271a835c035024e 0x3e4c330865b1fc6 0x418c093906b006e)) (q (w 0x15dc1c590051f22 0x124420d8acb0706 0x1eac1e64f9180e6 0x1e3c7eb85e1006a) (w 0x3e442cc8575024e 0x2b2c00484ff119e 0x1f127c8c0730706 0x3445c2865b0cae)))))) (q (q (q (q (q (w 0xc41da8b550aea 0x16842ca84f9006a 0x3e4e0398f910b3e 0xcc08f8b550ae9) (w 0x52481e8bea9fc7 0x38d67f68e34a0c7 0x22c1158a6d0701 0x2c3c0b1816502be)) (q (w 0x9fc81e87450c26 0x196c3cf83c70292 0x3e4c65b86610cce 0x165424884150892) (w 0x3c042cf85110b42 0x3e4427c8fe300e6 0x241fc90069f27 0x3e4427c80731f26))) (q (q (w 0x277c43a89149f27 0x258c4a5897913a2 0x3e4e3c78f929fc7 0x2faa803c8ad1f9d) (w 0x40f60918119014e 0x32835c0530019 0x165465b506d82f2 0x41c60398f9120df)) (q (w 0x13e4275905d0829 0x1cc2488f9120bb 0x41b683682a8a0e7 0x1f041858373115a) (w 0x103c33086671f9e 0x1654248907120e6 0x3e44780859f0a22 0xa8a839cf9300e6)))) (q (q (q (w 0x385c3a2507586e6 0x199c1518fcea0ef 0xf4417f83e120ee 0x41c42f08035079a) (w 0x14447c99073024e 0x12447c884f90b2a 0x417420d4f9180e6 0x14ec4a44f938922)) (q (w 0x1d2c4b08913139e 0x25ba29dc83f0fb2 0x245282ec9591046 0x252c4e889e31442) (w 0x231482e8a2192c6 0x22b4164853b8a76 0x3f64308800d0e6a 0x195c1c5863d0496))) (q (q (w 0x231482e50718cca 0x31246008976a0e7 0xc8400688ad0a76 0xf1c7528119014e) (w 0xe2c31e8b5d20e2 0x1e8c3cd86570cca 0x167c7808bd31932 0x1bb450384190a22)) (q (w 0x11242488d030aee 0x1cc7c88f93088a 0x3a965e980368a77 0xf141e187f38fe6) (w 0xd241a1891ca0e3 0x41ee5f98cf2a0f3 0x41f62cf85950f89 0x34047856300a5))))) (q (q (q (q (w 0xf1c057907fa09e 0xd047f143c78292 0x48c08f906a9fc7 0x32643a683c72103) (w 0x3c042d0859509f2 0x2fce5f9800c878f 0x41c483e878d078d 0xedc1da87f2878f)) (q (w 0x1244681853b078e 0x103c28884450892 0x1cc7c88f9320be 0x420465287be876b) (w 0x42021dbcbd31932 0xec401b43c78bbe 0xedc37886ef0f7e 0x14ee83f83d0876f))) (q (q (w 0x32641f290070019 0x1fce1e485951e02 0x22bc2de82dd1c4d 0x255c49a88e112c2) (w 0x288e1a28a231fbe 0x47c2ba869120f5 0xedc3f986f107a2 0x165427c86610cca)) (q (w 0x418a1dbcf010b3e 0x2f6a3f9cea5075e 0x2f6e0f980370c22 0xbec75080ab17d5) (w 0x2f5c236866b0aea 0x1fcc12983cd006e 0x2f4c7f880368fe7 0x15d475082c2994b)))) (q (q (q (w 0x2f6c23682ff1b56 0x32941299061079a 0xf1c3f986670cb6 0x2fa46658fda878f) (w 0x271c4ac8c111f3a 0x14ec33583131962 0x94c7ec8c990c12 0x13e42bb838b07a2)) (q (w 0xf242ca859f1e02 0x2d3a3f9c595207a 0x326429d831707d2 0x3c0427c83d104a6) (w 0x326483543e98792 0xc4091811f20c2 0xf1c3f983e90066 0x3c0420783b5076e))) (q (q (w 0x16542d085110b3e 0x1124222905f09f2 0x1cc2488d031f26 0x2c61743b59f22) (w 0xede2488acb1c36 0x3f3a1e3c1271481 0xaec15e904b03b6 0x1a740298dd7042e)) (q (w 0xf441e6800d097a 0x105422483c70bc2 0x16542af855b0922 0xedc7808bdb0a22) (w 0xed42ae904f024e 0x281a1dbcf9100e6 0x157482783b71722 0x1cc7c883b5024e))))))) (q (q (q (q (q (q (w 0xede17b82a4876b 0x27744978f6512ed 0x59c00643c79226 0xfa67e4892c87a3) (w 0xa9229dcb3512b9 0x3ec15347f385ea 0x2cd4495491381f2 0x29065998a07925a)) (q (w 0x254c4d085891241 0x2f6e2cd80269723 0x1c4a5f4cde31261 0x30be2ae8699097a) (w 0x251a652c6cb1b4d 0x1c4a665c9450d4a 0x378e34d869f08da 0x1ca713cfd903ea))) (q (q (w 0x3e144e34ea59596 0x175c3818bd29f23 0x3a927cec0371f27 0x41aa752c07320de) (w 0x199420a4fc98c22 0x3e967d289c69fe3 0x1a7a803c4bf006d 0x165481d503d83ea)) (q (w 0x1cc7eb8ea52077 0x360e1dc8d829d4b 0x412e12582450455 0x15d282fc6610829) (w 0x294c11585d7065e 0x418e3a2861303e2 0x9fc8318b450e89 0x3e925a2c3bf075a)))) (q (q (q (w 0x3e967f6838b1f62 0x418e0ea817915e5 0x270c4df87531845 0x3ea4463888b1382) (w 0x1d4c6e78972a0e3 0x11548388769140e 0x3e941d68b45138e 0x199c32d8fed20c6)) (q (w 0x13e4288859f1e02 0xed42bb8419082a 0x1cc2488ea520be 0xefc1e08f9c968b) (w 0x12f4559800c9f4b 0x2ace34e825320c2 0x27243a88b2b1fb5 0x158c19d833f138e))) (q (q (w 0x3e9471386111566 0x3c04222865b03ea 0x105427c85950b3e 0x15dc1c58d030832) (w 0x1244752905f076a 0x12fa039cb4500e6 0xff471643b58b9a 0xa8a039c0731567)) (q (w 0x1b744ea4b458616 0x1b344e54ea5939a 0x2492752cea50da6 0xe344b74e9f9d3e) (w 0x418e4ac89411f4b 0x15b483dc5cf1f3d 0x41f627584150922 0xfcc83fc03316a9))))) (q (q (q (q (w 0xe3451050818ada 0x24544a5897905b6 0x2b2a510c96313c6 0x1e8465b50838b2a) (w 0x421e2cf8acaa10b 0x25ca844c4f91fad 0x2faa845c95d0722 0x12442b6508d9df6)) (q (w 0x4202847c4eb082a 0x19948428fcf211a 0x42368478e990826 0x27247028f8316fd) (w 0x231445f887f14ea 0x18f4840857720ba 0x195c332908d1442 0x2dfe8428e99211e))) (q (q (w 0x383c2b6907f1ef9 0x311e62389589efb 0x21144a090791701 0x15b48408382a0ff) (w 0x2dfe5bf9083211b 0x27644a586dd1429 0xa8a848c96313a2 0xdcc17990810a22)) (q (w 0x423c74c84131f9e 0x22b46be80aaa127 0x2fac1848d7d815e 0x424c84085111f9e) (w 0x1ee484784491d32 0x42145bf908f0cca 0x25041cd895896ff 0x1dfa849ca511d33)))) (q (q (q (w 0x22bc53a90959f06 0x29d474c8782a12f 0x27f448c4e99915e 0x30dc3a5509993e6) (w 0x27247fe89c51d32 0x1efc81a82c4a137 0x1c2f08035035e 0x8c6108ea10242)) (q (w 0x2b2c20c83830ae6 0xb2484b874aa06b 0x30847b850979ffa 0x56c152851100e2) (w 0x22b40068c0b058a 0x425c4e242c59f9e 0x3f3c77d8e0ea12f 0x104c4e49097058a))) (q (q (w 0x2aa162c5b7206a 0x3a843a580490592 0x15cc4e28e991842 0x10641c189c90046) (w 0x16dc84d8ffd1596 0x1bc1648cb09df7 0x3a647ef874b1c1e 0x3bec20989c9138a)) (q (w 0x195c33282c52136 0x1cc31e8f9f0892 0x2dfc2db90851ffa 0x32c60d582c6858b) (w 0x3a662b98ea1006e 0x15cc7508f63006d 0x2d542e88e990cde 0x383c47e4e998b9a)))))) (q (q (q (q (q (w 0x27244e29093186e 0x239247ec5b70c7a 0x2f744f94c378a6a 0xb4416e8c371c1e) (w 0x271484982c913ee 0x8c74c88fd1392 0x1cc31e8415082e 0xb142e890830b6e)) (q (w 0x294216ed08516fe 0xaa462448fd988e 0x1ee458188fd0592 0x30847e5800702fe) (w 0x15cc01280230b6e 0x17344e48b550832 0x174481290830ba2 0xb7433289c52106))) (q (q (w 0x421431e8b7f058a 0x1d1431282c6858b 0x30840248c8485bb 0x105420b85730046) (w 0xb14843908d09d6 0x27ce0908fca91fb 0x2c72528cf71190a 0x15cc0118c210cae)) (q (w 0x23f452884190706 0xb161629087211a 0xda47ec39b1275 0x2dfe15f800d034a) (w 0x2f764e48c471fc1 0xb1c15f82f71bd9 0xb1684482c49d33 0x2dfa5adcb5b1d51)))) (q (q (q (w 0x1b403880670646 0x3aa601184190a2e 0x15cc1248ea1058d 0x3bee1c180370d3a) (w 0x15cc81586970e69 0x104c28b80271f96 0x1d143088ea91df6 0x1e8c83e86651432)) (q (w 0xb146d785d90dda 0x7bc01b473580e6 0x3d8e033800c9df7 0x3f7e01184190a2e) (w 0x15cc0bf8fcb054d 0x10641c180251606 0x2562812d02d1fc3 0x2d3c5f550358eae))) (q (q (w 0x3f7c08d9025063a 0x1e8422487450c22 0x176483e86650e6a 0xc7603982c51b5e) (w 0x12439acc990019 0xc72812c56f13d2 0x30fc01b431d8f46 0x36ba83ec5d90aba)) (q (w 0x2b2c780907d00e6 0x10542228f930dda 0xb1418e84911a06 0x1a7465382c6863b) (w 0x15cc0908ea1178e 0xe0c01180250ada 0x1bac58846ed8832 0x15ca83ec4eb0cde))))) (q (q (q (q (w 0x9a84bc56d13e6 0x1c403487358e6a 0x42767b18026a137 0x3bee34d8f291df6) (w 0x3aa40c08a25004d 0x3bec1c086110d2e 0x11b42098a712136 0x1cc3768517212e)) (q (w 0x3f3a512c2c520fa 0x29c681285d12136 0x104c28b8a250e52 0xb1483e80730dda) (w 0x41fc7d046ed863a 0x2df446988d10fee 0x18447f089c916b6 0x1a642db80b10bfa))) (q (q (w 0x30441c1856d0ae6 0x9ac12a4a219442 0x3f7c01b81b1004e 0x11b477d86110d2e) (w 0x28842098517212e 0x195c18e86ed00e6 0xb145e382c520fa 0x15b42e887be8363)) (q (w 0x29c428b46ed8706 0xc7437684131443 0x1bb60d882c520fa 0x338c512c6910e89) (w 0x6c616281b10dda 0xb1c15f8f690019 0x30c06587348ddb 0x29c684b85168e6b)))) (q (q (q (w 0x3fc43328485082e 0x7cc34f41b18362 0x420c3df4ea98c22 0x17820d8c31d0362) (w 0x7fc01a8efb8f72 0x15b434c869d0c22 0x3da620c8383004a 0x3e863088f290d35)) (q (w 0x145c84b846d1df5 0x6c418e8f6907e6 0x3bee1628bc7058a 0x28827b4c3490655) (w 0x119c7f88383063a 0x28861628efb19c6 0xdcc0138ff70019 0x3f3c28b807100d2))) (q (q (w 0x288439586950f72 0x338c23383831fe2 0x6c418e82c51df6 0xdcc58f8bea8d2b) (w 0x2b2c8418ff11f9e 0xc740d886950922 0x13e41c18c128363 0xb140d8831d8e86)) (q (w 0x338c8138d9c8363 0x10641c180250ada 0xe5449a4695a10e 0xd14511872b929e) (w 0x1940d782c71392 0x17840068031024a 0x3dc1bf846d1932 0x321469d9097204a)))))))))) (q (q (q (q (q (w 0x1ca43d686950826 0x1e5431e87af0ef6 0x195c03981b1210e 0x321234ac2c520fa) (w 0x121420b8935a12e 0xc7434a8ff10cca 0x6c616281b1210e 0xe0c2b685cf13d5)) (q (w 0x17647e542c59596 0xc768408f710a2e 0xc7434ad083196d 0x174475842c5858a) (w 0x27147889092863b 0x1c16e817f1392 0x425c2db8c211d42 0x8c012856d0ae6))) (q (q (w 0x18f456584190706 0x12dc5aa42dd8cd6 0x3dc44f985169443 0xb7434a8a23a102) (w 0xb160d88073058a 0x15cc16ecb851841 0xe0c011865f0ada 0x2562609c419082e)) (q (w 0x5ec1504d9da0f2 0x1a545118c129d63 0x28842b642c5858a 0x68431d46958f22) (w 0xc048104c138e12 0x3bee0cf82bf058e 0x4540684f11806e 0xb127efc5710bf6)))) (q (q (q (w 0x3ca476c42c5a112 0xe0c012869f19c6 0x18245eb8acb0832 0x1e2c5fc8e829fc3) (w 0x3db43048bd70bb2 0x1c04090803697f3 0x105484786991dbe 0x2f5c3048fe109d6)) (q (w 0x33ac4b74ff78cbe 0x33ae4ac89411386 0x2cce4af8b331259 0x1c4a813d0350ed9) (w 0xfcc81290358062 0x41f62b6846d0a2e 0x41fe01887130e69 0xa52840c17502cd))) (q (q (w 0x424e4a3892d05a2 0x7fa84dc705187d 0x178484fc69d006a 0x338c6108007182e) (w 0xe0c01180250ae6 0x1dfa850cacb0832 0x22bc53a89c91fba 0x256c60c8942a147)) (q (w 0x251c60c895ea14b 0x29d44e490a50da6 0x2faa851c8af2146 0xfca852c51700ca) (w 0xe0c2fd90a7822a 0x423c2b6856f088a 0x2502854d0830b9e 0x2724855c959142a))))) (q (q (q (w 0xb4417488dea15b 0x15b41f98382a15f 0x18ea858ccb72106 0x1824380869b0492) (w 0x42ce2e69029006e 0x42d61628cb72162 0x42de34c824d0d3d 0x1d2c857853911b9)) (q (w 0x9a412a819f2146 0x19c3488697004e 0x145c787909700d2 0x18440068c7d0826) (w 0x19ac4e280370e8a 0x16dc2e690b50cd2 0x420c039863d2162 0x6c41628cb72152))) (q (q (w 0x15bc2228d2e80cf 0x420c03385d1211e 0x12f42b84067996e 0x26ca851c0d11e52) (w 0x13e44f550af8b0e 0x42d62e88fdea163 0x1a7c76c90a32162 0xe0c01180250d32)) (w 0x140456584191fa2 0xb14033874309f2 0x42345288fd680cf 0x162c067210e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008898684031033397),(2,222655534088210),(14,14056689230934203318292),(15,224855228514332),(23,222656339492894),(43,11363487116369768685587),(45,4612100382032457539620),(47,136905372541112),(51,623996741908560427471821357242),(57,1062977619862528191),(74,115757045584086491657052185),(90,27505866598602031528951835),(112,11806208975238511067165),(128,3121463),(131,1720444884831445023),(134,8855247873136459685929),(136,945879886451073128450752921631),(141,1008928924963709084),(152,96718677547953526690521113),(154,29017651170518961221894171),(163,123156108107928),(166,459390804176461861),(172,1342132618984276011),(190,98967523492005),(197,13208364209916566904867),(216,614091105974093059671572627642),(220,435612607472192712366031549903601534386215),(222,1315105519970877477),(224,16711614569),(226,732891937652797083806635180040),(228,7121289991998452179101),(232,1049443179064270998),(234,918837140468826260),(259,72846562344937562890952873),(262,990912328102305951),(264,126941897095516477280682037),(280,14093884496544566485039),(281,314474552710824718271183757351),(282,72846488553457668425375913),(284,1342130966160039973),(286,11437481256048577101871),(301,111225861386504544165683241),(303,96718677764131257546375213),(318,594281343638898662748470952072),(346,93696215424967663082061846),(347,11437553315291882373142),(354,5030621960134914581226606414020794),(366,8634112177018395394203),(370,15532428756830967447572),(398,123710025195694),(418,1144037462735388731),(419,11363613216609780801565),(421,1711436585461309485),(422,960756323050554002803826057260),(423,11363487112521276825641),(430,32946032777861764011687964),(433,112163139592379),(441,112163139592373),(443,139101912703165),(444,70126220762173494508462216),(448,1135012671898730676),(449,14228742341),(464,945879886451073128450752921647),(465,8781690634858376290470),(466,23576414949485369715179550),(474,71939388288306286689861830),(475,824258248618221716),(483,337599988720112856326614842418943753019496),(484,1144019871287689398),(485,131957302050973),(488,8338802113114056982674),(497,1144046261780742239),(499,1035951068121186399),(500,108207716346633461786116148),(505,8191345281055881379998),(517,13909115278344526905364),(530,959377234770280594),(558,1144037464950333535),(590,13577312604388730855503),(596,1711436585125814331),(609,14020088499305101877301),(615,71334925383002021839847620),(629,13624737989),(630,8855491120847215517792),(634,218259165700130),(635,130306960498860),(641,119860996235427),(644,990909030104391880),(669,114856586777354525418946618),(702,104575662488404121520398365),(706,113262651236535),(708,1080956278068961333),(721,139103053766828),(722,131954818482281),(749,139653010940122),(751,15772303523),(779,1148548761762881719),(782,108202661326181395658629161),(784,13208440772759499882534),(808,109962438058089),(826,63477654826926242646980453803569668178),(842,631420150387336677060953809086),(862,139104396091548),(863,138554573168874),(864,8781708649255744790691),(879,108202808927172077652664361),(886,5030517960476306921193488325591202),(901,1144046262788374758),(902,9371517981235704406057),(917,7084387493899240202298),(922,589330793994154389098380648603),(928,71032583247640519694049452),(962,14093884489946221781051),(995,213859441066002),(996,37783433413506082359967800),(997,216058464321554),(998,216059135492124),(999,218257487577106),(1000,220456510832658),(1001,220457182003228),(1002,96718234970215894479085593),(1003,153522700824964436900500938772),(1004,3449209),(1005,3481897),(1006,3547457),(1007,3383611),(1008,213310087823369),(1010,213310356422684),(1011,2878034374362090684444),(1012,217708402933788),(1013,220457316237342),(1014,222656205258780),(1015,302093943761122232056760696882),(1016,213860246470686),(1017,824258248953856148),(1018,217708537167902),(1019,1896082519909613618),(1020,3514715),(1021,1144052858850607199),(1023,3219733),(1024,3252501),(1027,3186971),(1028,3219739),(1034,71032583247640519895376044),(1035,3219749),(1036,3252517),(1038,3186983),(1039,3252519),(1041,1711436584052072507),(1042,3186987),(1043,14020088513050473570349),(1046,167680758104094),(1048,3350833),(1050,3416373),(1051,3449141),(1052,164382223220766),(1053,2629943),(1055,3449143),(1057,228706539601976),(1058,3416379),(1059,14316384837784073674811),(1060,14630772831),(1061,14020088513050138288205),(1062,3449175),(1063,792320013149539043741066928153),(1067,15975173135897138233376),(1068,3383643),(1069,136905372786872),(1070,83419239239165634297397269),(1071,72544220132995625156960456),(1075,14093884496544365502543),(1077,14093884496543291547703),(1078,3416411),(1079,1878068121400131634),(1080,3219821),(1082,34155954726159423440871465),(1083,3514721),(1084,96717644530287597978984473),(1085,108505704505396984495743049),(1087,3449191),(1088,3481959),(1090,115154685819302753841463338),(1091,3416427),(1093,3481963),(1095,1071985919098699949),(1098,3187055),(1099,71032730817084561135534275),(1100,7748194942241286634894014892326942),(1101,13245271212161739063376),(1104,3481969),(1105,1396149973036736537),(1106,96718234826097957422948393),(1107,136904701452472),(1108,8670974137771211972808),(1109,828761848514101396),(1110,959367887847751827),(1113,8781690634857973596329),(1114,71939757254721205549359317),(1117,136901613240344),(1118,1693419987928547369),(1120,1697925787183579196),(1121,76171182144862937689981130),(1126,3137905),(1127,995400533492850834),(1131,3137883),(1150,7822239212209657339963),(1161,121508182917277),(1169,15033630841),(1178,76472675644423157979889850),(1194,14020363234275937181756),(1214,14228717689),(1222,138553499123836),(1238,139654889947259),(1244,136354475868312),(1268,112161730027669),(1269,16644833492),(1270,15034122361),(1271,1835129),(1272,136355549855849),(1273,122608030015637),(1274,864791196093849657),(1275,109963377582134),(1276,15034024057),(1277,7084369471803746623542),(1278,9150449851756030926901),(1279,959382182505652377),(1280,828761848581218452),(1281,7859263336088862007444),(1282,1693419987928932408),(1283,114856808354486429422420020),(1284,3121461),(1285,11363739320698083385380),(1286,215509513912350),(1287,2877989338365145890834),(1288,68312389428000567644946627),(1289,14020088513050138124341),(1290,1720444884026351671),(1291,869299194237984922),(1292,9408897944465281007823),(1293,139104127639708),(1294,279807698323500495343442468937),(1295,3383607),(1296,131407344656581),(1297,70730278001253669399994554),(1298,131407411822795),(1299,129207851565202),(1300,15772442770),(1301,1062978719374139562),(1302,13208377722364784074790),(1303,140203773485214),(1304,9408830389920309264538),(1305,8781708649255677542556),(1306,1139522868595875996),(1307,139101912670395),(1308,1139541013624758459),(1309,14698569890),(1310,990912328102068378),(1311,15772475602),(1312,114856808354486429422420027),(1313,140202699612334),(1314,93695551328666912121307177),(1315,11437260579666835947545),(1316,999920078253678739),(1317,66499000698568177783922842),(1318,995399983804162202),(1319,2941239),(1320,626468390267088644108977742010),(1321,140201558532283),(1322,986401580642582683),(1323,130305752391836),(1324,1058452577610719378),(1325,8670956114574864375954),(1326,131404995747998),(1327,132507192058014),(1328,1121523314097201315),(1329,1071985917487964323),(1330,1040432681274646678),(1331,990909030104211603),(1332,623992812530671267157087068330),(1333,11363757331797856657444),(1334,1121496924677259414),(1335,314473646274547786197221392422),(1336,8117553797862679724218),(1337,36574175502958530512158776),(1338,3383679),(1339,3137913),(1340,38387896323316145659035704),(1341,136904701288617),(1342,1013431976647631002),(1343,869299193969549462),(1344,1148524020402397338),(1345,3416445),(1346,3121529),(1347,1697925787183448124),(1348,990909030104408259),(1349,8670969634171383308442),(1350,1121500773102297238),(1351,1139515171880214682),(1352,14093884496544566853711),(1353,128107333345477),(1354,1720444884831821886),(1355,9371950397727291392174),(1356,136902688022697),(1357,990909030104408265),(1358,160950945671164982053787009060),(1359,113262516822174),(1360,1720444884831969342),(1361,1148521271623344282),(1362,8781695141208057634985),(1363,869297544769233046),(1364,1148524020133961878),(1365,1391681012522254396),(1366,14093884496543895765071),(1367,986392784549527699),(1368,136904768413877),(1369,14698455235),(1370,94905289075240060961857562),(1371,13208364209916567371849),(1372,14093884498192760315959),(1373,3137917),(1374,1724947384947802204),(1375,1071984267951423590),(1376,1071984270165958695),(1377,14093884488297558319159),(1378,71939646596776409353797790),(1379,1139516820946329748),(1380,8301904120816382165128),(1381,121510263562434),(1382,596757225156504625426975752354),(1383,869299193969500329),(1384,1085495069048692899),(1385,999920078253891738),(1386,14315105791298295660616),(1387,14020088513049064382517),(1388,11806208973589176557600),(1389,96717644530285399425548319),(1390,11437260579666835972118),(1391,93694149362605961423241238),(1392,93694149362606511313272857),(1393,213860581916690),(1394,13208440772759567261734),(1395,111225344864161882050404425),(1396,1121499673590669476),(1397,11437274092115052650518),(1398,1720444885033402465),(1399,13208440772759567261766),(1400,14130498728526183071776),(1401,1053968770736341154),(1402,70730351788226115544768659),(1403,1044962120432017571),(1404,8781690634857772146851),(1405,1121496923871953046),(1406,9335052420825128517834),(1407,8080624266071344644251),(1408,1720444884228071518),(1409,1135019818925662394),(1410,8892393620597372223599),(1411,111225344864161882050142249),(1412,68312352435422232300568732),(1413,936859236566106183),(1414,6003873048565644573454822088712200),(1415,128658297348243),(1416,1071986469458731210),(1417,3137895),(1418,3137847),(1419,314473645684265486637397852198),(1420,108202919607636519910039593),(1421,8818602137952919707802),(1422,128658297208979),(1423,959372836119945369),(1424,959370086870974611),(1425,11363757335096324431908),(1426,13208377722364784074822),(1427,1715941285204705374),(1428,4686036005156035477596),(1429,1724947384947671100),(1430,7859141737248246145160),(1431,5152326321881675633144491138433198),(1432,314474553079809162984064557129),(1433,114856808138313647308800092),(1434,1711436585461702748),(1435,1720444884026400827),(1436,8781695141208057520291),(1437,4746653363750316616196514336374822),(1438,38387896323314496458965048),(1439,8670992143372084797594),(1440,1720444884026744894),(1441,38388006945207401260163094),(1442,1121502422705283220),(1443,309521885453336992541498056726),(1444,71032767724088456044175514),(1445,1711489362824798267),(1446,1711437685778645084),(1447,6789221562228831101064),(1448,11363464597822077575204),(1449,631425591512845717163984273595),(1450,128656686538949),(1451,70730351792736862132076698),(1452,140201558548671),(1453,102266796671027),(1454,140201558532279),(1455,7084401006900703273116),(1456,71939646596765414036332702),(1457,11437274092114985426982),(1458,8633941019887496151101),(1459,106115154305177),(1460,7822248249101095469202),(1461,123158725558324),(1462,9371950397727291424942),(1463,923343489412317364),(1464,7674750865952830988453),(1465,139103053717676),(1466,1076488965346123938),(1467,72846488539929276753395888),(1468,1720444884831682591),(1469,1040435979809480854),(1470,115459500160690985425125470),(1471,62266837902639098355761298),(1472,11585127268431583174682),(1473,1040435979876753577),(1474,128658296758419),(1475,3121521),(1476,309521886228302930912586727472),(1477,119860995194963),(1478,122609372348567),(1479,71637414930178279128506504),(1480,76775644937549720843518036),(1481,1058450378654703779),(1482,14093884496544164274270),(1483,8302034753246612496544),(1484,855787295844180133),(1485,14020088513050138386523),(1486,1711436585126076507),(1487,7416419872882147139734),(1488,14130714927699797540912),(1489,855787295844130979),(1490,12080996517),(1491,1711437685778645052),(1492,8523206504556082290853),(1493,1724947384343814236),(1494,4686036006805235810396),(1495,1008926177526521949),(1496,14020088513050474012732),(1497,1711436585461702716),(1498,873801142920011931),(1499,113263322398919),(1500,1139539913106489500),(1501,14093884496543492849695),(1502,14020088513049064284189),(1503,14020088513049399828509),(1504,1067481766225600674),(1505,1139539911093215405),(1506,132507057873052),(1507,132507192090782),(1508,122608164495519),(1509,981901275522916436),(1510,15532428756830967447588),(1511,71637525772793750729613466),(1512,7416419872882147139732),(1513,71939757236704607144108230),(1514,8560226109437932544153),(1515,1062978720179642575),(1516,1035927981531652261),(1517,1013431426891743404),(1518,628944270603787702757120868456),(1519,9298082356639026282652),(1520,96717644530288698296016921),(1521,1720444885033402430),(1522,14020097521898660306997),(1523,9187383865151929393302),(1524,5111761500859396944701739247140916),(1525,16644833432),(1526,1711466822836650043),(1527,76171182144862936817508547),(1528,7859141737248246145174),(1529,124259109716130),(1530,117112082825373),(1531,76170591758968490735272132),(1532,77077728922108321519419582),(1533,123159933067357),(1534,109964048670784),(1535,131957099831405),(1536,819747501359243321),(1537,945859288190328995),(1538,136347026006057),(1539,1071984270166769859),(1540,7859249836836194402440),(1541,122605748281490),(1542,15772303555),(1543,15772328131),(1544,139650460000379),(1545,9408879933363896836265),(1546,1144037465621381295),(1547,9372026984762097533151),(1548,1720444882952609847),(1549,126458804101314),(1550,127008828047506),(1551,15504007314),(1552,1004404981955256466),(1553,896305464849564173465694257226),(1554,864791192536604731),(1555,106389051217826614904102937),(1556,122607761555607),(1557,128655343722619),(1558,8892402627248079315142),(1559,42207857228854686786719680753169031342),(1560,72846562340430663319314588),(1561,1071983718196175011),(1562,1076484567500882083),(1563,109961364316184),(1564,959372835851509917),(1565,96718677547955176495046704),(1566,1044957722989633672),(1567,8781713157803979694253),(1568,11437260581316170539046),(1569,139653010899039),(1570,14094177263506634293307),(1571,105565599555647),(1572,864790095776915513),(1573,15034171487),(1574,1724945734069534770),(1575,314473645831970057910187647026),(1576,1835093),(1577,1835220),(1578,15385134050509878419509),(1579,6936804533563641110676),(1580,16711950400),(1581,1245281),(1582,8560329705973391835302),(1583,1873567272162672734),(1584,4685954936513512489010),(1585,11437553315291949621270),(1586,96718234826099056934559785),(1587,3137857),(1588,314473645794945954378525614105),(1589,14228717665),(1590,15034122440),(1591,8855491107651666583633),(1592,7261726630617744612908877915062376),(1593,96718234970215894344867865),(1594,911158025127196119508502192169),(1595,1085496718383702214),(1596,96718234826099057001693225),(1597,116561118437440),(1598,1736825),(1599,15385134050510482464818),(1600,1878059874593038386),(1601,213860716535842),(1602,139102919499924),(1603,128657827389637),(1604,2031641),(1605,131405465313438),(1606,29017208394613598349262876),(1607,29319587364915352709799961),(1608,2804103279580172009500),(1609,1787953244006555682),(1610,8892389116999288766630),(1611,756688303973269527),(1612,1071986469458256035),(1613,126452360945775),(1614,15385134055459090219058),(1615,131957099847791),(1616,8486367034861421453376),(1617,9371810780636921716795),(1618,20771662167918049841610906760758337577),(1619,102266125508775),(1620,8634085102639039438944),(1621,8855473082259450224692),(1622,1720444883556851791),(1623,1638521),(1624,1040435979809579158),(1625,9187518980837935972488),(1626,22972025781609006702493714),(1627,2031840),(1628,4132561623149539852316),(1629,1148547112495440047),(1630,128657088520298),(1631,29017651170518961221894172),(1632,1270064574820999191),(1633,1715941285204574270),(1634,13909417057456738754619),(1635,8154289629232989634696),(1636,11437233557518980341782),(1637,8855491097757337100342),(1638,792319407653467451461401509913),(1639,792320013149539043741067051033),(1640,2031816),(1641,114859537981652103437107245),(1642,115461049885321323726381150),(1643,869297544701878422),(1644,115154685603103580226994202),(1645,1139540462862434497),(1646,98966449619093),(1647,855785096552505507),(1648,8781690634857772146863),(1649,990912328639266975),(1650,1022439721631121555),(1651,126035018123767474849136666),(1652,71939646596776409353871506),(1653,72542633564371649588830312),(1654,1076489519061647518),(1655,131407411994782),(1656,8671010170415514697886),(1657,129206710714514),(1658,93696436758871651297673241),(1659,1040456322787778709),(1660,96717644530288698228908057),(1661,15168397459),(1662,13208891134371571752998),(1663,92367097372725),(1664,1053954476615459010),(1665,128106796474565),(1666,16980582464),(1667,11364045560524539576340),(1668,117112149917858),(1669,72544109475046431921832072),(1670,1720444882952659003),(1671,123709756711060),(1672,1638497),(1673,13624737991),(1674,115154685747236362636640330),(1675,1751949734949642263),(1676,1121499673456353443),(1677,28714976930695593230434332),(1678,28714792440736857998065692),(1679,13245271212161739063344),(1680,1121500773102297254),(1681,9408699765736214814866),(1682,1148521271623344298),(1683,75262532177552482250195093),(1684,71032693923598063117959320),(1685,8744810636617775857818),(1686,1342104577746755623),(1687,8302034753246813479067),(1688,37783101291024319775170601),(1689,104466155413658),(1690,1067456478330593434),(1691,126457663250629),(1692,8892375602350102462600),(1693,139101912670389),(1694,3800349060048760324114),(1695,8560325194127494381704),(1696,138554371817629),(1697,959370087072440473),(1698,1121513417821560985),(1699,8052884166607562656712611015761954),(1700,990912328840634522),(1701,37783433354953788840624178),(1702,136902688047273),(1703,75264413961645524434567334),(1704,67706930276891641863372936),(1705,1612350796187099209),(1706,314474553079800153585719148592),(1707,732891939128536614101915607076),(1708,72846340790327503502999688),(1709,8228103644170304176287),(1710,1004406083547381919),(1711,14020097521897586565173),(1712,93696436785893249061896230),(1713,1062978720179380399),(1714,1720506457818644542),(1715,14093884496544566878287),(1716,869299194237984938),(1717,7464813133368156222544847806677065),(1718,1148557006153932970),(1719,36876702078740270359707698),(1720,9408830389920510591135),(1721,990912328840544404),(1722,1751970081485447198),(1723,5050909321196418182810300444950690),(1724,309521886043610281603397730324),(1725,136904701313193),(1726,527418074038704356781139853448),(1727,1720444884228071486),(1728,1396151622304178207),(1729,579413671530262612657850040474),(1730,96718677547956825762471984),(1731,6490680577825688097965428208623653),(1732,115759333264081156944863273),(1733,1148547110146531482),(1734,9372022455321329320094),(1735,71335294362929935181734050),(1736,11843372712351337291829),(1737,108202919607636519910367311),(1738,1058450378587496602),(1739,9408924972110828609702),(1740,14020088499304699224117),(1741,1711436583985127484),(1742,864793395117137981),(1743,990912328102273171),(1744,1711436585125773371),(1745,68009198652322638539915417),(1746,1445724207110955067),(1747,2535603291982257610035910807035945),(1748,1076486766054400162),(1749,1035932928931324066),(1750,96217469214866),(1751,1148550411768807614),(1752,1080969476504428716),(1753,1148547112294277310),(1754,584378731273521082861757259978),(1755,218259971137554),(1756,1720444884831920190),(1757,210015244476478),(1758,8892402629997261094961),(1759,1720444883825385534),(1760,1720444884832018511),(1761,14020088513048997273629),(1762,14020520860264572657717),(1763,8892402627248079167657),(1764,1720444884228071515),(1765,10403119255),(1766,1040437629345521833),(1767,14020088505352482988085),(1768,1071985919434211494),(1769,9187325324954648723604),(1770,995415377235370130),(1771,102266259726501),(1772,851282594758877330),(1773,981897982089142466),(1774,210015244632155),(1775,130305551278274),(1776,995399983804268701),(1777,5152326321881675633144492010619050),(1778,767592343199653063989620260905),(1779,851279295821291666),(1780,828762947891429522),(1781,11437274093764252966950),(1782,122609707712663),(1783,8043739782374401204373),(1784,8781695141208057569449),(1785,1085494518957334697),(1786,136901614280841),(1787,1067465274222354596),(1788,112162871140533),(1789,918837140670292132),(1790,8707921672961711890595),(1791,954870333856481429),(1792,8486331036854419472534),(1793,14056711752231344865328),(1794,7261731582377901772452075353735226),(1795,1139515171880214698),(1796,23576045938032805247467550),(1797,8560325192478562525320),(1798,70126220726137000102748296),(1799,990909030104211609),(1800,4686022487758942486578),(1801,302086991293758627545447022617),(1802,130307363242181),(1803,124808261599429),(1804,67405731997299143102152851),(1805,124808798503109),(1806,1616862093603881057),(1807,93091900089109639502118932),(1808,986391685037899923),(1809,11806407135271785529389),(1810,7822248249101095469207),(1811,42207857228854686786719678552132247725),(1812,1058467972988494019),(1813,1040437629546848425),(1814,15168397507),(1815,5152207464826607339253062608076954),(1816,111225787599531549473120301),(1817,136904768413849),(1818,15385719596536963219548),(1819,15975173134797358104608),(1820,14020088513048594579485),(1821,14020088513048594620445),(1822,1148544913472151727),(1823,29017651170518961221894165),(1824,8191345281055881388179),(1825,11363464596172743024660),(1826,96717496956336108619628573),(1827,94569275646117),(1828,9187311815254338625682),(1829,68310950410805689481216163),(1830,11806407135271382786080),(1831,38388007008282537538076732),(1832,878300893853974677),(1833,990909029701714068),(1834,11437233557519181594646),(1835,7822248249101296885912),(1836,9187415407943923081352),(1837,7859218298442515480729),(1838,855785096552456355),(1839,959370086870974617),(1840,8781713157805590405283),(1841,1139540462862295221),(1842,94569476980901),(1843,11437553318590417379366),(1844,1711436585125765173),(1845,959366237774971033),(1846,14093884496543895789647),(1847,96718677764131257345040425),(1848,37782916625420250870333460),(1849,810737553594581141),(1850,1148520721666203814),(1851,1720444884228071521),(1852,981900731069595851),(1853,83418980845132615935787029),(1854,93696436957034982704324649),(1855,138552693194849),(1856,1044948926493917320),(1857,1148547113099509926),(1858,1062978718233223331),(1859,72845197051658138817970329),(1860,70125113957525223174865049),(1861,70126220951329077441519782),(1862,8855509136350269907053),(1863,8560244123836442230920),(1864,70126183994798782717378696),(1865,5050889501158213557734320394002586),(1866,9298023808193998979221),(1867,855785096552505513),(1868,8228198220861722239142),(1869,855787295844196515),(1870,96718677692073663307112473),(1871,6490925728341436736077993987776564),(1872,102265051635863),(1873,9298167940976408625325),(1874,1080992568865448047),(1875,1053963822665654466),(1876,1062978718233108643),(1877,562167574122554729435578695285163590041630),(1878,1715941283325288507),(1879,4686036004055584088123),(1880,846777897163530409),(1881,8781695141208057634991),(1882,70126220762172394527023240),(1883,4686036005156035239995),(1884,864788446912536744),(1885,873787398823288983),(1886,1040444774828761246),(1887,7674750867053080813721),(1888,8634112153374935605300),(1889,16040845503),(1890,72846562344937562891083951),(1891,8080592741425252483229),(1892,123159530414173),(1893,1148544913472209071),(1894,107212988154007),(1895,9187550532427431878822),(1896,7637866384454172639403),(1897,119860459299015),(1898,860289794953273506),(1899,1058466322579832990),(1900,71335294344902343740719266),(1901,1144052859924340848),(1902,14093884489946221781047),(1903,8080633286467893411994),(1904,9187302806956243468435),(1905,123709890928812),(1906,121508518387863),(1907,14056927951404959334480),(1908,9335124487216131555484),(1909,9187518994583979081924),(1910,2367765),(1911,1067454278904684692),(1912,9298154414233064259749),(1913,9372026958915654115383),(1914,1067477920552427668),(1915,1067456477927940244),(1916,103915929772194),(1917,7010587002960048537755),(1918,13872496541113814360117),(1919,7859141737248313286809),(1920,121510733455532),(1921,9408884439712907468966),(1922,1085494517682479270),(1923,986400481130938523),(1924,8670956115124821655739),(1925,8154442768665032343698),(1926,126455112474729),(1927,990909030103982227),(1928,7600914342914192294043),(1929,855787295844180131),(1930,626463553862685261213461602450),(1931,11437553318590417281059),(1932,869297544769233062),(1933,9408879925118163730598),(1934,614082641869839596455638401188),(1935,594283158614169680468738654371),(1936,264946674347497482404600463388),(1937,959370086870974621),(1938,65893504672012992762839186),(1939,1139510223138218132),(1940,1058459173606678686),(1941,864791194214801465),(1942,136904768413865),(1943,136902688039081),(1944,136901614297225),(1945,8781708641010212880551),(1946,1148544910922014895),(1947,1013427028240990356),(1948,114912388505794),(1949,71939646596776409353871518),(1950,1878069771338784859),(1951,524942193923181557990164701330),(1952,855784546662473897),(1953,1148547112495603902),(1954,1040432131384615062),(1955,864795043109781656),(1956,2535603291982257610035910807093289),(1957,1040435979809628329),(1958,161083554103324),(1959,574474002033296809600184819878),(1960,869298094726373530),(1961,1040437629076971670),(1962,927846539149631662),(1963,113262516986039),(1964,96718677547956825762471968),(1965,9408879922918737649830),(1966,1013432526000767172),(1967,7859258839086237155474),(1968,1148531167496429742),(1969,959373384130732181),(1970,2535603291982257605532311179665449),(1971,1148548761964175519),(1972,777464128104353065301918957594),(1973,96718530190178667869995049),(1974,1148547113099706558),(1975,70730278001252019864117402),(1976,8634067138824910708890),(1977,72846303896839356083912840),(1978,2974055),(1979,12215083159),(1980,9371810785588482990238),(1981,102815747006615),(1982,328071086194753260266044824241996740206773),(1983,29017651170518961557438492),(1984,237712598388891330330898079772),(1985,128658296529007),(1986,15704498299),(1987,15168397525),(1988,345766766418765212337898976843259012669603),(1989,1139540462862434491),(1990,14020534418892412371052),(1991,15034122392),(1992,16913350779),(1993,9408897943914786971846),(1994,15033426015),(1995,17047486559),(1996,628950013665729859171968057531),(1997,15503868067),(1998,77077691956549934269186206),(1999,16644833480),(2000,8781713157804248031390),(2001,139653681225851),(2002,105557344608311),(2003,1080990367828803655),(2004,15705358435),(2005,4685954937063872380966),(2006,9371999958208074203174),(2007,5152326321277027769445000690778150),(2008,139654890078331),(2009,1612415123858530411),(2010,76775645036653103243305054),(2011,13872771297529086025832),(2012,13208922725546103660648),(2013,15533212478833507164264),(2014,14131259929231581241448),(2015,36890539555421502765467477810773000350),(2016,77078319276470423518699703),(2017,1053968770869780564),(2018,13208364211565901963302),(2019,64079857652126527008161928),(2020,71032767670031512862113940),(2021,102265185853589),(2022,64382827035356422594650261),(2023,1144037463138140328),(2024,128107333427397),(2025,70730646769477212795895870),(2026,76775940211555689762717816),(2027,2031828),(2028,1062978719843868847),(2029,945862965659049165424230875198),(2030,1144052856300494971),(2031,4564091872698069243798861793951890),(2032,4787230568103805060308456460271802),(2033,343044507361609152684004485632458209321013),(2034,8338770590665444458659),(2035,14020606488581078204476),(2036,13872816334623797616744),(2037,136349643374677),(2038,138554573144173),(2039,628941246887259085086875689054),(2040,8892380094404589273257),(2041,105560699969577),(2042,138555109834876),(2043,39216992818861758246901657341600940201),(2044,105565196886077),(2045,14131070750554407780460),(2046,139653681725563),(2047,7121267470700773654676),(2048,9408830389920309264546),(2049,1736801),(2050,138554170097787),(2051,71939277558298949392384158),(2052,14094475459),(2053,7637816842660053696670),(2054,108203030301612311140818985),(2055,986394983572717723),(2056,8117553791814291906722),(2057,15704514683),(2058,584364524697841972512619298978),(2059,115461049885357058189426750),(2060,846776247090618516),(2061,1245257),(2062,1638552),(2063,67103500542399335240056991),(2064,86871821713559),(2065,113263121064133),(2066,39549320105166630977779448929437892757),(2067,1711470121371533372),(2068,128106930692293),(2069,959373385405841557),(2070,8117526774614574145698),(2071,100067638714425),(2072,106663500767381),(2073,9371765743541136859193),(2074,9372026984762097385631),(2075,69520392793304724877361301),(2076,67103500542408131735937186),(2077,9150580476488405524675),(2078,8707921672961711890605),(2079,108207716328602570064748608),(2080,102264782921786),(2081,9372026982006338330733),(2082,343043842402840009338468825077048245657747),(2083,7261696920056801952941164018335840),(2084,8855473085557985108026),(2085,8707723493685574607012),(2086,1616862092395864126),(2087,8707921659766834151599),(2088,100065759666233),(2089,42207857213984595128880014827398299668),(2090,762627285891504443997160882196),(2091,2832521349504711092597559603059164862208213012),(2092,14130476207229041524756),(2093,42208019379177981356527469071903948820),(2094,1711473424000327772),(2095,9187564044324349452482),(2096,76775977100566077822804142),(2097,105565600006207),(2098,1693419987324641335),(2099,8191345281054606319778),(2100,8670969634721742938274),(2101,7748506298356499398804),(2102,58639839055843078614188178),(2103,136354274697429),(2104,115159039809417574506922058),(2105,1891617409095147612),(2106,918840439205175444),(2107,115462412763333),(2108,864790092890742843),(2109,1148554259388391624),(2110,23204014903317512612506493135083507929399015522490),(2111,345766766418777594156549293742387579052187),(2112,8338707537522083545251),(2113,1013431426891686082),(2114,17114792177),(2115,1139532216458059970),(2116,16644792531),(2117,8633941019887630368831),(2118,70730351792736862400454842),(2119,8191340772507579359426),(2120,945862360974778408338099003516),(2121,6247576424156337638436999453360148),(2122,14094366441079263150174),(2123,8117553796212875280533),(2124,9150449851756031451193),(2125,9408902456310104449197),(2126,7859231816388424515733),(2127,589330793994100344802803810466),(2128,23204014903317512612511445801935009657870395916474),(2129,325348993311465744572944013405317602967698),(2130,9150593987837043556499),(2131,67103500542409780264968347),(2132,631419848266557729297615306938),(2133,1720477324451766382),(2134,1720514708115996782),(2135,8486511148949247336533),(2136,136354476024019),(2137,4787230568708710750527483534680222),(2138,4564086920635274791974087624458386),(2139,1062978719843958959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc21e8bf90bc1 0x2f5c7f08ff70ce2 0x19c84381b100e6 0xe344b44bd7858a) (w 0x3e84852800c97f3 0x3f2c3e18d490f16 0x104c64283f319b6 0x6c45eb866913d6)) (q (w 0x2f5e1628067210e 0x4104622853911f1 0x22bc7f44cdb94ea 0x3fac4ce4cdb99b6) (w 0x17cc0538cdb1fd3 0x16dc2e687b11e22 0x15cc84b866b1d42 0x3f8401184490ada))) (q (q (w 0x18f420c84170706 0x19c84381b100e6 0x336e1628bd72152 0xb145eb90b307e5) (w 0x3f86033908719b6 0x1cec3ae883520a9 0x414c3a58b3d1162 0x76c164905b1fd7)) (q (w 0x41227fbc6c91916 0x3fac82b9053184a 0x28a65148f0f1e56 0x24bc62289fd20b1) (w 0x2d6c514896113ca 0x3e84774903103a2 0x86c7f0866b1fee 0x34ec2248221044a)))) (q (q (q (w 0x3dc23384eb004e 0x17346878055212e 0xfcc3d8833f0b6e 0x2f5c8548cdb0ef6) (w 0x6c4039863d058a 0x1d2a0e8c067210e 0x289481242c58816 0xcc5aa84670bb2)) (q (w 0x7446718383190a 0x15ba205c067210e 0x102c3e185d11a5e 0x13ac3bd8377088a) (w 0xcc6718b5508ce 0x19c84381b103a2 0xdc619800c80cf 0x19e84480668363))) (q (q (w 0x242a0e8c7611381 0x102e38f83779fe6 0x28ea4fecbf91275 0x28b44d94a29986a) (w 0x1ec4754bd7936a 0x336e0d282c697f3 0x3da2774c353129d 0x8dc0f54f2b8eae)) (q (w 0x3fa27b4c32b0652 0x38dc45c4fe198fa 0x336c0064e3784c2 0x42c05e4feb806e) (w 0x175c5aa4ff3864e 0xf427fbc56f0ae6 0x15b21e8c69b1916 0x15ba812c46d0b9a))))) (q (q (q (q (w 0x414e81285d120fe 0xf42650cca112e9 0x11b46da50559e52 0x415e03685169b6b) (w 0x15c282cc4e71341 0x410c254505b823a 0x41fe4b289e712f6 0x416a852c395129d)) (q (w 0xe444b8505b824a 0x328c4b250a992b6 0x136026800c9947 0x1c74073847d1f01) (w 0x2ec459a86cd0e3e 0x16244964f818d4a 0x1a9438f50b392be 0x422c36e90a8a173))) (q (q (w 0x38c1ef50bb8f06 0x30de29c8c36a17b 0x42fe15f809b058d 0x2c4e6388b132121) (w 0x1d746868ca10efd 0x319e6338b36a123 0x1a944af882312e9 0x43063b6876916ca)) (q (w 0x2d8a861c087006d 0x14ac4a94b63831e 0x246c6af894ea18b 0x30443b6907912ca) (w 0x208c55d8b36a18f 0x432e608876ca193 0x1d2756cead1045 0x433615382a10622)))) (q (q (q (w 0x25e2857d0af13a1 0x42bc4cb4fe39fc6 0x433e44e871ea15f 0x19c868c79d18a5) (w 0x43562ef902aa1a7 0x13e451190d78a2e 0x436e0af88aaa1b3 0x437617c82a50e8a)) (q (w 0x242c4b78d311281 0x2d8c0808822a1bf 0x24444ba89470203 0x144486e89bf21be) (w 0x13e44ac90d90aee 0xa8a86cc9c70cce 0x1244581830f212e 0x436427584150cda))) (q (q (w 0x1d3470050d989f2 0x437c3a286112062 0x145c4ac89bf1386 0x199c3cd84f91446) (w 0x1e445128a20a1c3 0x1d3415f4a258aba 0x426c75481af21c7 0x25bc65289269d53)) (q (w 0x3aa47f689c11216 0x270c3ab863d21be 0x3c045128959137e 0x1e6c86c84f921c2) (w 0x19c333807321a6 0x12445384a25938e 0x329627c84eb082a 0x434c652879f1449)))))) (q (q (q (q (q (w 0x1e4c0334a2580ce 0x29c627c8a709d53 0x13ac20a84170922 0x19c7548a250cb6) (w 0xa9c2809096944b 0x416c0564ea9a19a 0x426e18583ef169e 0x245c4bd8d311299)) (q (w 0x34c64b289d313c2 0x2cbe85b8db5165d 0x23ec48e8b631231 0x3d92869c5891252) (w 0x246c4a7895d0da6 0x23fc4ad896512be 0x3d960198fca91ff 0x13e484b8f7116aa))) (q (q (w 0x247443a8918a1b3 0x41e4496892911f6 0x23fe69888ff0b12 0x245c4bd88751299) (w 0x34c64b289d313c2 0x1c2c2e68255006d 0x1c34f90b51fbe 0x3aa40bf815d02b6)) (q (w 0x940118b030502 0x3f7e56583830832 0x3f7c754815f02fd 0x289403987b71606) (w 0x8c1c18fd11596 0x199c3308419004a 0x3aa603384170cb6 0x22fc53a8cd51391)))) (q (q (q (w 0x40144e38faf1fce 0x16dc60b833f0d32 0x61c7238fbf0542 0xe0c5468d2120b6) (w 0x426c5b44fbf8616 0x42dc34f85011bae 0x38127efc30b165e 0x21fc53a8941142a)) (q (w 0x3a943b588c5117e 0xcfc7ef8fed1626 0xe6c7e94a159fba 0x57434f89591282) (w 0x272450a82a102fe 0xe0c3e08fbf0616 0x428416e4a15804a 0x28543a1856d0ae6))) (q (q (w 0x2894039863d1d52 0x106401183831596 0x196c33386610892 0x2dfa16ec067082e) (w 0x15c42b985cd0a02 0x1d34160905b1d42 0x140485a90a2942b 0x2cbc34c8ed90d3e)) (q (w 0x272447f8b129c0b 0x23fe802863d142a 0x16dc3fb88d316f9 0x17f43a1856d09ce) (w 0x27247028b911fba 0x1cc50a88ff16b6 0xe0c7e88acb144a 0x198420c80250046))))) (q (q (q (q (w 0x19c20b865b0cce 0x23fe03387b705ba 0x140483080332145 0x2cbc34c8ed90d3e) (w 0x285632d8661216e 0x199c16e88ff1f9d 0xb765128067082e 0x13e48418cf321b1)) (q (w 0x23fe16e8d0f00d2 0x2c4e3a68cdf206d 0x234c41f90d312b1 0x16dc01b8b1316fa) (w 0x1cc83e9053204a 0x104c687908309f2 0x23fc4e48fdd05ba 0x436451280670cce))) (q (q (w 0x1edc16e8d0f2106 0x13ac84b48ff80ce 0x420c27c88ff1627 0x2c4a47fc2dd1a1e) (w 0x420c27c88ff0cc2 0x23fe03382dd1a1e 0x249a597c1ab057d 0x27245c8c9590b12)) (q (w 0x23fc32d8b129c0b 0xb7427c90831a1e 0x305c64c48ff80ce 0x23fc512907d001a) (w 0x145c038802700d2 0x436416e841309f2 0x3aa616e84f90a2e 0x3b6651288ff0f81)))) (q (q (q (w 0x3aa4288906d1e01 0x199c1858373115a 0x3b6416e841300ce 0x289403386671f9e) (w 0x7fc34e4ea991fe 0x1c84f8b849db3 0x338c60b8c210bc2 0x3efe27c856d0ae6)) (q (w 0x27244c68f951f69 0x942488fbe9f6b 0x3aa427584150046 0x3aa647f82dd144a) (w 0x3b6260ac0351829 0x1c5c280350dde 0x15cc6718c210bc2 0x8c01284910ada))) (q (q (w 0x3aa4330905f09d6 0x19c16e84f9144a 0x416c04546ef91fe 0x1bbc32d8ca491ff) (w 0x2f5a16ec06705ba 0x3354469887f0a4e 0x3ff47d789c91676 0x15cc2db8c171e66)) (q (w 0x348475081870ae2 0x311c7e946ef951a 0x34c431e8743142a 0xa9250ac65b0cce) (w 0x28543a2909721b6 0x105c333865b0dde 0x1d3451280730c7a 0xcfc3d587a90f4e))))))) (q (q (q (q (q (q (w 0xdf469d848506f6 0xb7484380670ef6 0xdec27c893486f7 0x421c3bd8d3b090a) (w 0x199c7e7437b85ba 0x1eac1bd8b6f082a 0xb74843877b0f52 0x2522033c067144a)) (q (w 0x3a1400642dd93ee 0x1bbe1768b3c86f7 0xda49ac5351309 0x1b2c7a449f79fca) (w 0x245c4bd89db2086 0x3ec44f389d313c2 0x2cee85b8036942b 0x15c25b7c52b132d))) (q (q (w 0x1bba5ebc0cd0ba2 0x2714485896f1f06 0x30866b180368ddf 0x3f9a652c1610c75) (w 0x186c4e3887d1506 0x3a944df8255030e 0xcfc1af8a150502 0xed401b81f7066a)) (q (w 0x3a147d48fb10e16 0x398c3ce8bd7001a 0x38d486742819b3e 0x3b243a986cb04c2) (w 0x270c485896f1382 0x28567f689bf138e 0x335619a815d2199 0x3a1466a835f1429)))) (q (q (q (w 0x199c32d8281001a 0x8c0128fd70cc2 0x106420b8fd11526 0xe0c6cf8e630c7a) (w 0xa06565806700e6 0x9c19a81f10019 0x1a403884131bf2 0x33561ca896e9597)) (q (w 0x2502698cc1f0e89 0xd7c58f4ea999aa 0x3efe7cd800c9db3 0x3f7627c8e0f2039) (w 0x25044b783951fa5 0x145c5658fdc9fa7 0x19c14084f900e6 0x37e45cc81d49597))) (q (q (w 0x12442888f011733 0x19c03982811596 0x2b2e0fe833c8503 0x19fa7eec3531761) (w 0xe544a14fdf910e 0x3bcc4a34fe592e2 0x3ff614189409de7 0x2ec281bc65b082d)) (q (w 0x22163a986a5110a 0x2e8c2b38f8913ed 0x28525d8c743066e 0x1e7427c863d0f3e) (w 0x199c33090370f26 0x3e2684484f9082e 0x2f5c5d887b70711 0xe0c7e8806700e6))))) (q (q (q (q (w 0x199c0c280231526 0x3420c80250502 0x422481b84170cc2 0x410e7c4850109f2) (w 0x2ec41f780af1f1d 0x3a945934bb189f2 0xcfc2db89c90ed6 0x2ec406683370ae2)) (q (w 0x19c039874d0f82 0x112454983831fa2 0x199c0c2802300ee 0x3fb41408419004a) (w 0x3ec42809037001a 0x19847c49043138e 0x2a4e27c9089082e 0xb045d8cfd31391))) (q (q (w 0x524057808b1fa3 0x416c7e8504380ee 0x1eac3a687a92086 0x1cc31e8f891526) (w 0x8c1c190370a02 0x422420b86670892 0xdec27c84190502 0x19c27c85010706)) (q (w 0x3e260f881669527 0x3af63068ebd13ed 0x3f4625c84bd0c75 0x2e8658086cd1741) (w 0x410e7b880cf1a61 0x414e54980671fae 0x414c3048a930e89 0x416e066833ca0a7)))) (q (q (q (w 0x312459e5061806e 0x15bc2428f06a0db 0x17347cf4f078ada 0x421e6439010a0fb) (w 0x42260338a932072 0x3e444e390711fcd 0xcd419f836d1fda 0x15b4783845503e2)) (q (w 0x1d2c7c888c0a12f 0x2714460cfed138e 0x5d413481db0592 0x31c7eb8413004e) (w 0x7dc19a833f0332 0x33484b85d7006e 0x1504476509b9fee 0x29c7f0509f932a))) (q (q (w 0x3c44851cf772143 0x9c0a4841300ee 0xcd484d836d1ada 0x175c2e7803703ee) (w 0x19ac3348449212e 0x414c14080730c7a 0x31c0669089000e 0x35b60338a931fee)) (q (w 0x425e54980730d29 0x9ac12a81630e89 0x7dc19a87a30712 0x3fdc0638a430df6) (w 0xa0403990970f2a 0x35b40338a932112 0x76c16488c08df7 0x112431e874502c6)))))) (q (q (q (q (q (w 0x271433581750cd2 0xcd419f836d0442 0x1dfa3cacf0703e2 0x29d44e488c19d4a) (w 0x104c7eb4d6d917e 0xcd40f88ff7804e 0x35b47f3833f212f 0x426e2db8fb1138e)) (q (w 0x7647e381452145 0x3c440cc8f7704aa 0x1c03b85cd006e 0x1124385866b1f32) (w 0x9c20983650662 0x19a4671909b06da 0x1e546438573018e 0xa0482990890df6))) (q (q (w 0x1dec0338a9300e6 0x321c2b980c72136 0x422454980730f2a 0x414c33486fb00ce) (w 0x145c0b190be83b3 0x31243a543658e8a 0x5141b28fd28f2b 0xd844e487bf0bf6)) (q (w 0x31c0f8833506da 0x11143328383019a 0x423c2b6856f1e0e 0x422454980730c7a) (w 0x76482986fb00ce 0x31c1b08ff686cb 0x16dc3778c870ae6 0x19bc84b89c91f62)))) (q (q (q (w 0x414c84480730c7a 0xd946438573018e 0xe0e37d80671526 0x31c1c487b91f3d) (w 0x2a4c1b28c870ae6 0x94332828100ce 0x3e660ec83831fe2 0xcd40fb907d006d)) (q (w 0x1cc1c186651f32 0x321c67181d92112 0xe0e549806706ca 0x27243d790130ddd) (w 0x76482986fb0c7a 0xd961c183650b6e 0xd9433287ad1f3d 0xf420ecc1d90706))) (q (q (w 0x3345248225144e 0x11b40fa833503ea 0x1cc2b6856f0e82 0xd960ec8a9300ce) (w 0x1a7a1c1c12500a5 0x38621e8c5730662 0x9c07b800d0706 0x2b2c19e81f503f6)) (q (w 0xcda1c1c3d10ad2 0x15a459f46ef8ad2 0x2b2a3d7d0110df7 0xd922b4ce850ad2) (w 0x404403980670dde 0x19c0ec83650ad2 0x12141c14a2780e6 0x15a451387af07a2))))) (q (q (q (q (w 0x2a4c033807306ca 0x1bbc80841d983b2 0x419c03980671726 0xd9603380731726) (w 0x19c54986fb0e89 0x19c2b4901100e6 0x184482a438380e6 0x334112846d001a)) (q (w 0x29242b6856f0e82 0x2a4c03383650706 0x3eec469909486cb 0x19547d883839392) (w 0xf462db863d0cc2 0x104c4e38d6d1f19 0x173431d8fed1f6a 0x9c01b84b9097a))) (q (q (w 0xcd40f881f702ca 0x3ec41e890871746 0x15cc0638ce30b6e 0x3a6c01b43d1990e) (w 0x338c1e885d7001a 0x3c1a1e8cc871b3e 0x1dec1e890391e26 0x764549806700e6)) (q (w 0x19541c143d186ca 0x7642db863d0cc2 0x271a1c1c3651f62 0x1dfc4688a831fce) (w 0xe0c7d889c91d4a 0xcfc8438f9b0b6e 0x19c54983d106ca 0x943cf83888707)))) (q (q (q (w 0x242a377c4150ad3 0x26fc3d7c9411632 0x3f9c513c8c510fe 0x42fc12a89c70d92) (w 0x145c0138de70442 0x18f437786670826 0x1062377cfa9067e 0x3e443cd86ef0ad2)) (q (w 0x175c01b874502c6 0x1cc8438f9b0706 0x338c6cf81d90502 0x321c2b98331018e) (w 0x19c1e88a9306ca 0x261c29789b48503 0x3a947de877e8707 0x14bc4d845699392))) (q (q (w 0x263a59fc9830ddf 0x15a43ac89b10a5e 0x2ec21c1c4130706 0x18f41c184170cce) (w 0x27221c1c36d004e 0xafc1c145698eb2 0x1d140068f9b02c6 0x1e4c3a687a70f52)) (q (w 0x15cc06382810f56 0x1cc2db8c871b3e 0xd940ec8a9300ce 0x3ec47f3428187a2) (w 0x3fb44e390710d2a 0x12147cd836d20be 0x15b481c8f0708aa 0xd941e8833f0502)))))))) (q (q (q (q (q (q (q (w 0x764549806700e6 0x338c6da8b3a83b3 0x21ac4a2428189fe 0x9cc013436592e6) (w 0xf46764876c8707 0x1a5601b81ad1fa1 0x27ec16b82db1201 0x25bc435894093f7)) (q (w 0x76655981d89527 0x1e0c1b28b011de5 0x2cee0f683349567 0x1dea5d8c2430455) (w 0x104451a4d6d86da 0x42ec3bf4a358ef6 0x379e7d289589b6b 0xd92399c7330bf5))) (q (q (w 0x23921b2c77f0dba 0x25ba74dc5290a5a 0x270c4e089271fba 0x3c4e55989c89e0f) (w 0x31c47f68ec91699 0x234c468887f1506 0x27247d8863d1182 0xff41fb800b1aee)) (q (w 0x35de36689c298e3 0x1c427c6d03f12e5 0x34847e74f91897a 0x31c4636865b035e) (w 0x34cc7804c718016 0x124420c8f998abe 0x40ec0ec807300ce 0x304c5214fa583b2)))) (q (q (q (w 0x3e967d28fd69827 0x1d125d8c2491761 0x12443308e170ab6 0x19a7dac1d91f4a) (w 0x38d44684fbb9a66 0x196c4e48fb11182 0xff418e841b216e 0x12442bb90830b2a)) (q (w 0x3e940ec855d0b6e 0x1cc7dd4fc79f6a 0x2cfa7ddc1d90abe 0x3c047dd8ff1881e) (w 0xfc281dcfc703b2 0x3784638503f8e9a 0x8460b8c2f0402 0x16d400586670cb6))) (q (q (w 0x40ec20c8e1b0836 0x12440398fc7182a 0x3ed47d281d90b6e 0x168c8048fba982f) (w 0x156e0ec855b182e 0x157c6998ff11449 0x3c047d280730f3a 0x285260bc55b03b2)) (q (w 0x196c01b879f216e 0x305c70d841b0cce 0x7642ae84910c7a 0x175c7d2879d1f6a) (w 0x156c3c9855b0bb2 0xd8c19c455b9f4a 0x251c0c78fae8abb 0x1a7a50ac911139a))))) (q (q (q (q (w 0x196c20d4c178436 0x9d41b1822a8837 0x1a7c2b18d32985f 0x6046174c719e02) (w 0x30be1b181f51726 0x31c4308900f1a65 0x762638cf0103ea 0x385c7c34fa5a0de)) (q (w 0x3e940ec84910cc2 0x31c40fa8a2a9f5f 0x3e5c4604c719e02 0x3ec44e48e3511a2) (w 0x167c2bb807318e2 0x31c60ec85951f5e 0x16546388ff100cd 0x5ec152406783b2))) (q (q (w 0x33465d8f9c98e3 0x271c51387729977 0xcd419f82c11f52 0x3fb43a2861303e2) (w 0x5240578cbb2042 0x103c3338d33019a 0x18f483b8449088a 0x14442d084f90aee)) (q (w 0x36bc2ca859f1e02 0x1e44364879f0e9a 0x1244681806700e6 0x1ce7d2855b03b2) (w 0x19c03990091449 0x107c4c3406789f2 0x24ea039cfc50c3e 0x43322adc905031e)))) (q (q (q (w 0x158469947739bf2 0x289e6128ca2944b 0x24ba5d8cbb1035d 0x1d12612c97706a6) (w 0x124420c84ff1c36 0x2ae2033c06703b2 0x3e947eb44199b12 0xdc06685749573)) (q (w 0x167c4f54cbb89fe 0x13e432d90769a07 0x2ae40ec84910836 0x8941c441d980ce) (w 0x2ae610889d88837 0x2ae46df821113a1 0x29d480b87811d82 0x31243ca88af0fb2))) (q (q (w 0x36be0128ea29573 0x3270dc469006d 0x16542894e3588d2 0x2f6e2cb8bda9d47) (w 0x16d2760c3ef0bf5 0x3c045ed80fb090e 0x292469983370aea 0x118c01345b5819e)) (q (w 0x13fc2b7856d018e 0x3ebe780851a9f4b 0x40027dacabd0f01 0x38645244e359c6a) (w 0x3eee7808ad29c33 0x3f161b0821d0669 0x3f927e3cea50f01 0x1e0c3bf8ef30da6)))))) (q (q (q (q (q (w 0x25e43698edc9fe3 0x3b6c3a889d11296 0x1a3c19d4edb9fe2 0xcea800c5710d1f) (w 0x367c2b984ff14b2 0x3d42347c3630d1e 0x16547074a5986c6 0x6340e2500989f2)) (q (w 0xd241428326831b 0x405e0b08d8e838b 0x3ebe27c80711f5d 0x363c80b81a51bc5) (w 0x227c43f8aee9bc7 0x27fa24ec49d094a 0x180430c489f89f2 0x27ac44f8beaa02f))) (q (q (w 0x40ee295899aa043 0x3d22829c0850019 0x163c3f24f498686 0x222c46a506f8b22) (w 0xcc2e88b56a0e3 0x26d4637871c96af 0x2b9c4d94c6f93aa 0x35ca83bc985139a)) (q (w 0x1614160507d80d2 0x249c1448d3ca107 0x44c291886f02aa 0x2b94577906d0476) (w 0x22dc44088b10dba 0x2ae47d489bf0f2a 0x2ae631e89c11f62 0x22047d486dd0f5d)))) (q (q (q (w 0x1ebe4df8fb7116e 0x1294089870d0749 0x29d457786df1b7e 0x2cf445b88af1102) (w 0x242c49382e70e96 0xaac7d88fa90dba 0x18f44e089bf0f5e 0x1a123d7cab907a6)) (q (w 0x76428946859a5a 0x13e42cf872f1573 0x5123d7c7af18fa 0x144a696c11501d2) (w 0x16dc7ca85951efa 0x19a7bec4f9167a 0x2c7c44f83730926 0xbb4178896f11da))) (q (q (w 0x19bc31e8c7d1efa 0x242c36e87590f5e 0x86473247af937e 0x3a8e27c8ea29ccb) (w 0x38e23d7c7af1381 0x119c24b4e3986b6 0xd5c722876c9efb 0x22e43ee88b11506)) (q (w 0x3ede2cb84969c8b 0x7d464c8a2b0019 0x16341ab876ca0db 0x170450687cd210f) (w 0x225a2dfc7510b7e 0x34ec3bd45c18c1e 0x158e2b1833a912f 0x422651b86b10ef5))))) (q (q (q (q (w 0x145484ac0650019 0x4540ec81451f42 0x1cbc39487b901d2 0x29f439990251c52) (w 0x1a72394c4f90b2a 0x158e78081f50ac6 0x1cbe720906d1029 0x39062db8df90ac6)) (q (w 0x158c19f876d0ff5 0x1cbc2db87290aee 0x31f42db87810d92 0xd8c2b147298f5e) (w 0x7d464c90148ac7 0x39042b1881504ea 0x125a13ac3630b6e 0x119c26c84130b3a))) (q (q (w 0x76475144d98d66 0x1cbe1b18f088ac7 0x32663c1838b09b2 0x3c0427c80710a2d) (w 0x1a3e063868e9c83 0x158c0ec889f1245 0x39342df506d98fa 0x357c1cb85e70b16)) (q (w 0x1d444b787291426 0xd144ac89b1138e 0x22c45418c7d0ac6 0x22e43ee88af14ea) (w 0x41b449382e70e96 0x20522f3c63d1216 0xe2c61787299e02 0x179c13a86c917c6)))) (q (q (q (w 0x271c33784d90b6e 0x31f42b1834512b2 0x1d2c4578a750f5e 0x242c836892705ce) (w 0x21e473d42758c7a 0x5bc12e834f0532 0x1ffc438858b0d5e 0x283450983531abe)) (q (w 0x1e0c373896f0732 0x9d459e8c99155a 0x20d453a87dd177e 0x22c445788b91506) (w 0xd1417389590e96 0x1d444d8906d124e 0x1c5c31e89c70ac6 0x14143d786730cde))) (q (q (w 0x9d648589bf18fa 0x1eb444b90891f9d 0x31f426c82750b3e 0x256213ac66f0f5e) (w 0x284c734896f0d1e 0xb9c3a588b11506 0x3c047208751124e 0x1ac435a8bc5138e)) (q (w 0x136448582750d46 0x19bc31e87af18fa 0x132c09785ec84eb 0xeac01b412f941a) (w 0x119c1b143a98752 0x1b02265ce851726 0x34cc7dd44d98c22 0x4ba2f3c037019a))))))) (q (q (q (q (q (q (w 0x9d44e2412f90c6 0x17b6763802684eb 0x19be2f684670d3d 0x35ca347c4671d09) (w 0xd9c75846b589d6 0x9d43328cae8d83 0x13e42894275938a 0x1cbe1d3872e8f5f)) (q (w 0x20561a082e307b1 0xdb4617c1f50675 0x39ee02a82c49933 0x3ef45cac7591729) (w 0x2f143788c3e9d8f 0x3ef67b88d728de3 0x2bfe2b68aff0ae1 0x19ba836c24b066d))) (q (q (w 0x42260bf815f02ba 0x1ef413ac2751391 0x425e0fe81668f7b 0x21bc11d81551c11) (w 0x11f468d41558f02 0x1c745f1820f0462 0x83e07387510e3e 0x23b211dd00918f9)) (q (w 0x271411d8d1b8a72 0x17ec2228ea2a137 0x16dc29589950b2a 0x83c5d350a38286) (w 0x145403386a30ed2 0x13e42ca856f19ba 0x2a0c4508a7518fa 0x1d2c45888b7115e)))) (q (q (q (w 0x249c85188ed05d2 0x1b4c31e85b72136 0x271c3a889bf1386 0x9d433489c50f7a) (w 0xe1c35184ca80cf 0xcfc77c82250ed6 0xebc0cf83f103b6 0x1b4043803704da)) (q (w 0x409481780af015a 0x270480481430026 0x3e0447684f90b2a 0x22842958539132a) (w 0x234446a82c91506 0x1d44033877f167a 0x270c4df89c70da6 0x19ac31e854b0bca))) (q (q (w 0x1ef413a89c50cd2 0x83e3608f0080cf 0x27ba1c3c5311365 0x3c02033c9c500ce) (w 0x223c39444cb9dde 0x19e03389c88f7b 0x1dec80c806b1435 0x3df626b8f7c9f03)) (q (w 0x40962cc8d3b0eee 0xc34035814117a1 0x764812877aa137 0x10d2812c5991436) (w 0x17b2851c45f08c6 0x3c222f6c0c7179e 0x2f3e5a780370772 0x28da490c52b1241))))) (q (q (q (q (w 0x66c0ed50b788ce 0x31563ae8c54a177 0x34867c1f51c41 0x436e1418154a1a7) (w 0x145a870ccdd1ee1 0x2bc46df50e599ba 0x15062a0899495e3 0x8484d8e41213d)) (q (w 0x3df47c54e41a04a 0x25027bec59903b2 0x174476e8bcf0602 0x50480085b70b9a) (w 0x1adc50d8a39018e 0x29d459b89591efa 0x1ec44b78efd115e 0x249c2cc86d30026))) (q (q (w 0x2f3e4e189bf1c82 0x3f439d83d51cf5 0x16dc2f9877f0f0e 0x28e438f80c72002) (w 0x25647be86a31436 0x270c369863d166e 0x23b41748599137e 0xf543d8896e87ab)) (q (w 0x22dc45788a114ea 0x2f3c47682e90e96 0xf5631e8e41124e 0x2b0c1c582bf1281) (w 0x5522ccc96f1b7e 0x2b0c25281130a46 0x29d45778a2d1b7e 0x22dc4578b3d1102)))) (q (q (q (w 0x249c77e82e31162 0x18f43d8896f0476 0x5563ac86d3036e 0x61c4a082f50b31) (w 0x220453a8a2d1586 0xbbc3a588b7115e 0x1fba2ccc7b112de 0x1294089852321b6)) (q (w 0x29d45778a2d1b7e 0x22c445b88af1102 0x249c174874b167a 0x1d640aa88ed0b32) (w 0x18f41ea8fa91382 0x26fc4e186d3036e 0x19a403389c5196e 0x4da033c2750cd6))) (q (q (w 0x19c4e441558206 0x9d6031800c80cf 0x321eac4ff0b81 0x148e35084a58c1e) (w 0x38822ccc0211f5d 0x17063a180cf1692 0xa022f9ca6b1d3d 0x34140c60f08de)) (q (w 0x1fbe7e58d728e77 0x32516d0791b41 0x19a561c3bf09b2 0x12a44ac4b49a10a) (w 0x379c1944bcf92de 0x7444ac4da19282 0x25bc56b892683a3 0x39ee3d08f9e9c83)))))) (q (q (q (q (q (w 0x1ef27bec52b133d 0x1fbc56947bd88da 0x35cc08f8fca8fdf 0x1d5c0e24faf95a6) (w 0x156c620893a838b 0x121c2ba455b92a6 0x400608a8fca9883 0x16d2812c115006d)) (q (w 0xf0400685b58a02 0x2d8c527861ca0f3 0x13e40ec85188c3b 0x76c2248518949f) (w 0xf940da8a4f044e 0x1c13887911f82 0x3c047e580d10f8a 0x28642ba85950b42))) (q (q (w 0xcc334866b09f2 0x11b40338703006a 0x293e296899e87cb 0xed42fb84432141) (w 0x36bc2fa8ea11f96 0x7fc50c85750042 0x1a6434e87430c22 0x1c0c01a80330cd2)) (q (w 0x2d241f2846d00ce 0x3a847e590a0a13f 0x28642ba859b0bee 0xcc3e2846d0e86) (w 0x8c24a8afea143 0x3e4c22190a0a1b7 0xf9433487c509a6 0xcc84f90db1186)))) (q (q (q (w 0x19c23687031692 0x110c3d28dae8887 0x230c36387431432 0x11b41f2909f21b6) (w 0xcc5a480670e06 0x29f47e5851487cb 0x32dc221c4f90b2a 0xf9435f81d90066)) (q (w 0x4c5854f939692 0x2dbc7f08b251617 0x231443f903b197a 0x3f82592c57720ba) (w 0x17ea5b7c4b31d7e 0xcc5188aff01d2 0x271c5928b6f09a6 0x1afc0ec866b0c7a))) (q (q (w 0x134c3d28f9307ca 0x19c5a48669196e 0x28c65ac87c487cb 0x86c2268a2b0869) (w 0x2bc1f885110452 0x248c18980130276 0x3c042ce827109c2 0x2bfe3c88705006e)) (q (w 0x2bfc6b886871571 0x13e43c88705006e 0x2c9613883f095ff 0xf943e28a3115fd) (w 0x19c5a4866b0cd2 0x2d662ca83f295ff 0x2d645b7c11f0f21 0x1a1c2b14b5994fa))))) (q (q (q (q (w 0x2d6427c85950ada 0x1e4257fc06715fe 0x2d241f280671462 0x248c58586189463) (w 0x1384462887f070e 0x18f42bb859d0ed2 0x7647f690051f52 0x1c3c01883f30d7e)) (q (w 0x19a43358a310d92 0x271c5a48aff07ca 0x47c3878790870f 0xe1c53e84430062) (w 0x19c57f86bf03b2 0x41d21c3c3e51692 0x48c05643e5860e 0x86c1c244438232))) (q (q (w 0x14ac49d4a319466 0xe1e1c38c7c9277 0x223a57fcfc10f21 0x14ec599488f88da) (w 0x17fc611453b9482 0x2c2e29a89509483 0x1c3e01980310e1d 0x30c2338a1b0e69)) (q (w 0x15bc1f98e290ada 0x20a239ac4f90b3e 0x1cd44f548299926 0xb8c4b74735870e) (w 0xac25acc9271667 0x340c1c34c239bce 0x7643d789ea9927 0x1cd4649856d0d0e)))) (q (q (q (w 0xe1c03387972162 0x11a406885748d0f 0x1e42234c0330012 0xcc8054735878a) (w 0x3441e5877a9a07 0x34639a8b851bb2 0x2d6c65e87611b41 0x25643a588b1108a)) (q (w 0xd0463d4735a132 0x34439a89591242 0x15bc3cc80b10f5e 0x19c31e8c93211a) (w 0x3465a48687070e 0x344649908d2041 0xfcc63e40d18d0e 0x1a1c068870f1926))) (q (q (w 0xe1c3cb90b11692 0xe3466c40d180ce 0xa2c3ab83430952 0x34606889c4870f) (w 0x1a1e2b68ee50ae9 0x268239ac79b01a1 0x272236ec9990dba 0x14a44ca47619f06)) (q (w 0x248633087999306 0x145a47ec8fd12a5 0x165453e87332002 0x19843cc873389f2) (w 0x3e547634b4981a2 0x198431e89c91382 0x26fc5a4873501a2 0x380430790308e6b))))))))) (q (q (q (q (q (q (q (q (w 0xbe42ef90dd0e8a 0x25bc7ca8eac9693 0x324e0ad800c970b 0x34203bc59b00ed) (w 0x1ed406849219242 0x1bc1888d7c997b 0xd147f78b4919b3 0x1ccc65e89591f2a)) (q (w 0x198c00c892109f2 0x1cd4068879b0cc2 0x3443cd89c9138e 0x3b245d58e768e67) (w 0x1cd64e189c11362 0x48c490cfd90799 0x378c5368d211757 0x35c67738768997b))) (q (q (w 0x250465e87431691 0xd0c7a488750d46 0x18f448587b712de 0x1b4c4ac875701a2) (w 0x21d639989c31392 0x199c294c5291305 0x26543ce80d110ea 0x34243acc5301a2)) (q (w 0x3adc62c4cbd8f3a 0x32f44ac89c90ec2 0x1ccc06888751fda 0xa9a43ac9c718a6) (w 0x22aa62cc21f0442 0x120c26f4cbda062 0x1a46388f009afb 0x423c0068c71a0fa)))) (q (q (q (w 0x177c5a48c0f0cce 0x2cfa6d0c2f909f2 0x376635f81d91d46 0x6bc6904ebf9b42) (w 0x22c01883b11d8f 0x16743e08fcd1c02 0x227c2898519115a 0x7647518ebf1e5e)) (q (w 0xbe427c8da10d7e 0x2d743438a8c9d7f 0x3b963a28469080e 0xa941e2806f0115) (w 0x58c0af8a6d1a42 0x7642cc8ee50c26 0x1d146d086bf161e 0x21d427c87331d7e))) (q (q (w 0x320afc0d105f2 0x146403485df181e 0x2c846794da189f2 0x103c3638229044e) (w 0x13e46d081d90826 0x28526d0c7330cda 0x1b2c4ed43e387c6 0x347c30c4a159d4a)) (q (w 0x40fc12b83e3142a 0xffc2ba8147119e 0x11a4270844d083a 0x1f041b98c03001a) (w 0x3ea4802815f0c7a 0x5475185991fda 0x1a4289859d113e 0x368435f81d90a32))))) (q (q (q (q (w 0x34427c87330cda 0x36845ee830b10ea 0x21d4068815f0c7a 0xf8e86f8958828f) (w 0x51c3cf89c3138e 0x51e0af80d10e66 0x57e1ea84690865 0x16640af8c7119e5)) (q (w 0x344333830f09f2 0x1b1c2888eee82bf 0x423c0ec856d0822 0x13e4399815f09d6) (w 0x3764068830f0cce 0x51c33388750e66 0x17fc30e414781a2 0x26247d3894712ea))) (q (q (w 0x57e4af89d51222 0xf565d8904f058d 0x23da208c6d31391 0xcc81a4433949e) (w 0x104620889c288d3 0x18764ef86d313cd 0x21d639981471c09 0x21d406886670f31)) (q (w 0x21d486880d090eb 0x233e3cf83e290eb 0x270a50acfe312c5 0x13ac6714a4f87c6) (w 0x13e42ca8ea307e6 0x2ae21f9c875167e 0x417473485770d46 0x29f25d8c95909f2)))) (q (q (q (w 0x3a8c22285fb214e 0x11240574bdd8b2a 0x4ac47688bb0a32 0xa541ef887900aa) (w 0xb7c13088370fba 0x2ec44b788c51196 0x242c27c82ab0f3e 0x25641a482850cce)) (q (w 0x270c49389b1119e 0x199c43a8bdd1f9e 0x1ccc0a380d107e6 0x21ec4954147938e) (w 0x24b4492891f07d2 0x51e0a389be87e7 0x51c399c7a918a5 0x16244e440d181a2))) (q (q (w 0x23b41c88c8e90eb 0x249c4e489951362 0x2d7243dc96f12b2 0x286c86c48cf8e06) (w 0x2b4c28980eb03b2 0x34427c859f0a2e 0x192448540d1828e 0xc2c18a8fce828f)) (q (w 0x271c5c289c89763 0x3ab44b84b8592b2 0x256c4e889d307ce 0x156c41d884e87cf) (w 0x27f448288e712d2 0x21ea2adc99f1342 0xc643a7484f8632 0x37a46498b6891cf)))))) (q (q (q (q (q (w 0x2e124fec50109fe 0x2da64e38ec90f6a 0x23425c2c225004d 0x42bc1f34bdd98aa) (w 0xb96172821087cf 0x842601c2e100ba 0x2d8c46d4c558fee 0x20fc3ee8ccf11be)) (q (w 0x25bc41188c51196 0x40448b4c718b0e 0x161c638897b129a 0x161e068874e8203) (w 0xc3c18881010ab5 0x3812080c2c905f2 0x26c44ac8101109e 0x2ec41f389c71762))) (q (q (w 0x237a080cb690b0e 0xf9e1458937199a 0xf8a2adc79b0201 0x14b44768319060a) (w 0x161c4df89951386 0x293c4df43e38ab6 0x1e7c1f189c68ab7 0x4d419441018202)) (q (w 0xb3c471413599a6 0x1ecc08043e38596 0x14b629688ec909f 0x3812527c79b1391) (w 0x2b825b4c30305f2 0x300a570c28b05aa 0xada5d8c343050a 0xc9c66081590326)))) (q (q (q (w 0x20fc1458b810fee 0x25045b4874e9807 0x1fb4406882b1806 0x1ab42c888450fa6) (w 0x432446988d10d56 0x104462387811d6e 0x3442a5879d1392 0x213c4e187570202)) (q (w 0x26fc4ac896f0686 0x4043db899509ce 0x20ec5704101938e 0x2da66818790909f) (w 0xb561f182d511b9 0x1f5a5d8c3911761 0x2b8a02ec05d059e 0x190c48447d789e6))) (q (q (w 0x2624321890295c7 0x1924320891098e3 0x1e4c080464998e2 0x33e441d88a29223) (w 0x323e29988dc98e3 0x1eac43d4ccd924a 0x14f629e88ec999f 0x40267cc3110e9d)) (q (w 0x3f3a667c911199e 0x24440688ccf11ce 0x244467c8f8e9223 0x40608087a901a2) (w 0x2832488c03d1ed1 0xc4c7444ccf8daa 0x13de11484f699f3 0x3b42681c3f91bb5))))) (q (q (q (q (w 0x1d0c5144d1f806a 0x36862cf87ae9453 0x289a16ac3d305a9 0x18446184a27864a) (w 0x376627c8ede9863 0x2ad257cc60d15f1 0xa147954ab58eae 0x2b0e3828ac29bb7)) (q (w 0x2b7a378c0210de1 0xa147384adf8506 0x1b7e2ff86de9bd3 0x407a738c7431f91) (w 0x144486c4e89824e 0x2e660128b989d7f 0x3c7a086c2910219 0x29446d04ed183fa))) (q (q (w 0x3b7e0188efa94a3 0x1c32773c7531fb9 0x3c5406a470d8efa 0x30ae61590c081ab) (w 0x42d21f9c61507e5 0x1df45594efb97ae 0x17b62f680269567 0x144a1a6c7570699)) (q (w 0x1d6c7554a239446 0x7261b481c89d57 0x4032738c60f1ce1 0x17940014f158c86) (w 0x29462cf8a509e3f 0x384202ec28300b9 0x1c06a4e118eb6 0x3cae3be8fda81ab)))) (q (q (q (w 0x288a1a6c34b0699 0x180c6a34a2389f2 0x300e1cd8c029a8f 0xa5414b82df02e1) (w 0x1fa43e3881900b2 0x136c5ea48198fca 0x3d2608089c497ab 0x3da601b8b5d19b5)) (q (w 0x42427c9c48f09c1 0x4d25eec9c917ba 0x12044688a83108a 0x3ab41c88eaf1a1a) (w 0x26844cf83410eba 0x2f7209ac28512d2 0x152c09a84e70f66 0x173c2db87b70bca))) (q (q (w 0x314c3d48f4918a6 0x8cc6b04bdd92b2 0x334c2c788188467 0x25bc5f683491c72) (w 0x1ce414889c7188e 0x211430186010e7a 0x234c46888371506 0x4d43d989c92122)) (q (w 0x152c2db85e50b9e 0x1fb441581589033 0x2a0c4228cd3038a 0x1e0c2c7859111a2) (w 0x8b48548ead1d5e 0xdc4e9897113a2 0x16dc2a581351032 0x173c2e685d10bca))))))) (q (q (q (q (q (q (w 0x1edc3d4873d0e72 0x3d246298bdd12b2 0x32f451d8c0c826b 0x8b67a082c119be) (w 0x7940f082430369 0x1d741458c4e8487 0x272240cc9c91282 0x3a6a5eec1010b9e)) (q (w 0x3465e80851532 0x93c1298a6d1f42 0x15dc351822d0502 0xd0c7568eaf1fce) (w 0x2a0c4b782f9006e 0x2f744e3909111a2 0x17442db87b31032 0x139c08085cf0b9a))) (q (q (w 0x1d744f3422d932a 0x5dc82a48198eae 0x159400689411692 0x209434f80391806) (w 0x1f940f387cf100e 0x211466983270fd2 0x234c46882811506 0x15dc2c785910d46)) (q (w 0x3ab475783911a1a 0x25bc4e389c90686 0x1cf430086031f52 0x152c273822d0bfa) (w 0x26542e685d10b6e 0x1ea408085cf1032 0x4064ac89bf124e 0x38b2116c2831a95)))) (q (q (q (w 0xb2c62a45658c1e 0x163e3a88283072a 0xe2c2c8c6c909b1 0x6ba5eec7830efe) (w 0x300e16082c70606 0x30361608e93058d 0x2b0c307846f0d41 0x32ea382c70503f6)) (q (w 0x199c4734ac388de 0x17645619078989f 0x3345658c558062 0x1c140678d8a9c5b) (w 0x294c71680370e0b 0xdc1e08e2c9b17 0x3a4e5878cfa9c5b 0x131c6a986411135))) (q (q (w 0x2e1c6e7489b8d96 0x1aac262858b0e3a 0xb2c119858e898b 0x31c19e42338506) (w 0x33f60c38cfc970f 0x3b72210c421202d 0x8023fdc9e70ff6 0x226c4b34e9b9a66)) (q (w 0x3d262ec90789e83 0x27227d3c4671bf1 0x1adc2f64fc18ea2 0xdac86985a31cc6) (w 0x25e43fd894a8b47 0x15d22f6c77f0ea2 0x33c3a185c11f4e 0x242c3218fd28b83))))) (q (q (q (q (w 0x1fee4df89c31392 0x327e4c28f0f9d 0x3f6e5248fcd9f4a 0x2e227eec3bd1cb9) (w 0x190c13087530d96 0x25bc48589c71382 0x315401b4fe3937e 0x40062368a3c9fdf)) (q (w 0xe22805c01d0ed9 0x89c0c2500d8452 0x11b41298712a02f 0x378c742869b057e) (w 0x8940c2501f83fa 0x40d614188dca043 0x2b7281fc3cf0669 0xb4c47d4add8596))) (q (q (w 0x4134577504f8596 0x41361dc8e9695df 0x242c58088cd18e9 0x26c44e189c11306) (w 0x3a3a82ac96f0b4a 0x15ba83ac44f07fa 0x2612753c5751d4e 0x19244e6890d0c9e)) (q (w 0x29b454f8a8c8c93 0xac463190a4921b 0x113c24584e0a0f3 0x3f943c1508d88a2) (w 0x1704006436586ca 0x3e9e7d3869c9fcb 0x25e448a8e7d1295 0xcea73ec9d11262)))) (q (q (q (w 0x2c545be506da0da 0x427e0cf81e2a133 0x1b744cb50a184de 0x8c01086c68dbb) (w 0x3fb47f189c2932f 0x34840118388a14b 0x3452d816116ae 0x21c5ed8fa511fe)) (q (w 0xcf469985b5066e 0x33401883bb181a 0x17ec2418b5691ff 0xc40198ac2a14f) (w 0x16d4565800c9587 0x402a854cac3019a 0x17ea857c2830596 0x464019820d10be))) (q (q (w 0x42c6768833a90bf 0x8342b78e8914b6 0x83656180cd1492 0x429e06690a717ad) (w 0x234c3fb8283124d 0x3fac1828dcaa16b 0x11b47ab4feb96fe 0x3406785b50aea)) (q (w 0x1e02860c5650bbe 0xafa7fdc7511ff6 0x7dc0b08c0d1c92 0x13dc81e4e49867a) (w 0x43262378e2917b6 0x27247dac7511f69 0x19f286cc6c921a7 0x14b44ca4f759eea)))))) (q (q (q (q (q (w 0x4d43db8100a1b7 0x7dc0f68fcc8203 0x17447b41359492 0x106a4cfc99f1262) (w 0xcf419a81df018e 0xc401a824d1916 0x437609a833c9f9b 0x3584159807b11c5)) (q (w 0x439e1138182a1bf 0x9e410b82210669 0x393e3a88e4ea1d3 0x163a875c7b318a5) (w 0x43b64b7892709ce 0x40323b9c2270ee5 0x2aec5d350ef818e 0x43ce3a8878321e3))) (q (q (w 0x1a6c876c5fd21d9 0x51e0a389bea1eb 0x31c0678e652199 0x15c287bc337066a) (w 0x37e419784f70912 0x7dc1988a3ca1f3 0x51e0a38982947b 0x5f60be8b870835)) (q (w 0x106e5ed84731479 0x112a51ec5d12151 0x174447f4b87a146 0x428e26985fa91ff) (w 0x31c8068de32149 0x2147248163067e 0xb0447f81af1746 0x3cbc18287a9057e)))) (q (q (q (w 0x58c51287449bc7 0x6bc5d183890bf6 0x303416380c71a5a 0x173426985b50116) (w 0x378c3d488ff006e 0xcfc8524de39e5e 0x3419a85651c93 0xb0466f8249010a)) (q (w 0x337e18287a9057e 0x159419e80cf1fd5 0x3fae018803503f6 0xb1c1248e490669) (w 0x22a724cfeb1e5e 0x1ea47f58e491d26 0x3cbc6f1803119be 0x2af266fcc530f32))) (q (q (w 0x7d411587810d46 0x43242bb8bdb0d92 0x109c3078e2917a6 0x17343a8800d0302) (w 0x5f40b34abd89a6 0x2af45c981fd0c22 0x28f401b85cd0b6a 0x42d47e34abd84fe)) (q (w 0x139c55e8bd39f52 0x271c4e48cd50ea2 0x26544a08c4f0366 0x337c3cc8c530f52) (w 0x43242cb8f089bc7 0x314c2e6860f1c52 0x2b2c8778e849c93 0x16d4724800d1726))))) (q (q (q (q (w 0x28f401b85cd08da 0x2e1a51ecc530f52 0x17e42b88b5716aa 0x16d404681290bee) (w 0x1ea401985d1019a 0x109c70d83b4811b 0xe544cf43b589a6 0x3354727499f92f2)) (q (w 0x267e4a08ea5133e 0x41644f3822d1265 0x3d1c2fd8577133e 0x3fb47d48941067e) (w 0x2f6c2fd422d9f62 0xcdc19a8d2d03e2 0x16d41da800d045a 0x23401b85cd09a6))) (q (q (w 0x1ea466f8a3d0e16 0x23662987991bc6 0x272466a8abd0ff5 0x23433381b3138e) (w 0x1e6462987a91282 0x17e45a7408d99be 0x199c00983191c16 0x184461a84d88367)) (q (w 0x16d4714800d02fa 0x28945158cf282fb 0x7ec0be8bdb09ee 0x5f60fd83350b6a) (w 0x25bc4df8233124d 0x3b6c469822d907e 0x2f4a2fcc941138e 0x139c2fc85b702fa)))) (q (q (q (w 0x271c4e48cd50ea2 0x1ccc4ca89410366 0xd466f879918a6 0x249a046c08d0062) (w 0x26544768cd500ba 0xa0c626417d9282 0x23604690da933f 0x1a8c4e38ffb1391)) (q (w 0x28ec531901f0d92 0x28ae860846d0e86 0x3fb47528ffb138d 0x7f480b8166947b) (w 0x140451d82b906f6 0x43042368a2b0e86 0xee401b838b0aca 0x28f44e44a2b8776))) (q (q (w 0xdc2e68a2b147b 0xeec1dc8f2f0f52 0x2341c58c530f32 0xf3c01a81b29457) (w 0x6ce00983190886 0x24cc47c835300b9 0x2af64d0897b129a 0x2d5e2e88119214d)) (q (w 0x220430d873914dd 0xa0c4208643031e 0x39f448a861d209e 0x277c4bc894b1262) (w 0x5f230ec9d113ce 0x1ea42198abd1ff2 0x28ac046838b18a6 0x279e35190f482fb)))))))) (q (q (q (q (q (q (w 0x2d34116c22d1189 0x15dc5ed81f513ce 0xf3c0198713041a 0x8362db84e71392) (w 0x279e35190ed1fb1 0x32ac650822d1425 0x17e410689e71ff6 0x18744e4875109ce)) (q (w 0xe2c3d48941132a 0x234515817d0366 0x28f20becc530f32 0x2341c5817d0f52) (w 0x3354879408d98a6 0x2f6c2e8874082fb 0x6ce7ec8e27079e 0x8360468a990f31))) (q (q (w 0x103423186bf1f6d 0x173401b8b7f1fd6 0xa9404280990bf6 0x165c26b8e471c4a) (w 0xb0487b8df906ce 0x1e6417c87a9057e 0x2642fd422d98a6 0xa8c0ad856114da)) (q (w 0x7f487c82a10676 0x14044fe8a3b06f6 0xbe45a4856508da 0x29b21bdcc530b9a) (w 0x17ec6498d270132 0x15dc15082a31c32 0x2a0c7f38b4d067e 0x272417c8fc711a2)))) (q (q (q (w 0x3fb47d883b5138e 0x1734269837b0e16 0x8b41c583b91eae 0x314c3cc87a911fe) (w 0x2c1a116c20d011a 0x17fc33f437b8c86 0x367c347873a876b 0x16443c0446388ce)) (q (w 0x22fc7d28a75001a 0x33540be876b0b6e 0x1a8c4e489410ea2 0x271c2338d9f08c6) (w 0x37e41b387fb0b2e 0x314c87b833f06d6 0x5f6116820d011a 0x2f6c2808a5b17ad))) (q (q (w 0x389c0d9866f079e 0x3e9c83641b39fb2 0x174401b8d8d0496 0x3406785c10b9a) (w 0x6ce0d986110c1e 0xf3c531824b0a45 0x119c5eb8d9f1b1a 0x433c3b944638b2e)) (q (w 0x118c6fc86c70042 0x6ce62987a90366 0x1fea231c21d1c41 0x834116817d0366) (w 0x1edc62987b3011a 0x90419a408d98a6 0x1d1c046810082fb 0xc0c826408d98a6))))) (q (q (q (q (w 0x23445418f068203 0x83608080368367 0x18da046d0d10119 0x18ca116c6350976) (w 0x32291c4b70966 0x18ca2c8c42f14c2 0x1dea2e0c6371916 0x35dc4e445f98d72)) (q (w 0xc146d6461d9382 0x2be45bd82bf0e22 0x58482d466f8352 0x418239dc63b0362) (w 0x69e31a81a702c2 0x6c2276c4ed1379 0x33b426c41b199da 0xcd424b8b848e83))) (q (q (w 0x4d451480c70ad6 0x1d1439d871121ba 0x4d6046800d082e 0x18dc31982510e21) (w 0x272439a89c6892f 0x1dce7fe89268e6b 0x2d023ccc42d1421 0x23fe3ac867d20e2)) (q (w 0x18d24f3c2530e21 0x27f62e08a9f14ba 0x2bd2508c773055d 0x7c419d4a299882) (w 0x12dc2598af89457 0x296e37f8a62947b 0x296a52ecf9b0119 0xc5c4534a5b88da)))) (q (q (q (w 0x18e415c874e95eb 0x2dfe6c487809683 0x26ea5c2cdeb1249 0x2e1449f4b879cfe) (w 0x8c5ef4b8592da 0x2a0c1e88b8697a7 0x28a452443d191a2 0x28ec3a24a29819e)) (q (w 0x1d0252eca5d170f 0x3348584741a152 0x7f43d4874113fa 0x250402e88ec97af) (w 0x29a02ec995124e 0x6402e885f00ee 0x48c1c5808d0b22 0x1dcc149405d8232))) (q (q (w 0x1e044698837124e 0x10cc0b48abd0ea2 0x1de0ce8be702ce 0x2504485875116fd) (w 0x10ce493896f1392 0x1d3c1648077138e 0xe2c005800700ba 0x2344fe81190246)) (q (w 0x43e43478df880ef 0xcfc5eb86c900ee 0xeec1d580cd0676 0x1d040fe8a5d13fa) (w 0x23462987a9170e 0x43e41b3908880ef 0x3b44313805d02ce 0x1c066833b067e)))))) (q (q (q (q (q (w 0x1d047ab81fd0016 0x3e6c32d865d0f52 0x2346298b8700ee 0x1dc32d842f0362) (w 0x2345c380070016 0x3bcc1bb8b8880bb 0x18743c040778866 0x279c0e98fcc8363)) (q (w 0x3b3c3888247186a 0x187421941d3833a 0x33a41c589c70867 0x3af40188711034e) (w 0x10bc00381d32042 0x114a0e9c00b092e 0x135c75e8efb16aa 0xda414d8df50b2e))) (q (q (w 0x1c3d481d31bf2 0x17424b842f0e9e 0x2346298b870016 0xa6e4f3833483a7) (w 0x16460ad815d0c6a 0x1c4419d81610c69 0x164475e8031019a 0x2e1c02e808d03a6)) (q (w 0x278477981b083a7 0x22fc4508a750e3a 0x13044e3876b118e 0x1b244f381350cde) (w 0x56c112863b17b6 0x3fb431e80071f62 0x314c3d4805d0d7e 0x2340e9865b085e)))) (q (q (q (w 0x4d619f8b870016 0x10cc6fc859716ad 0x1cec57c838b138e 0x4d475e80310e22) (w 0x314c3d4865d000e 0x74c32d842f00ba 0x4d65c3800b011a 0x56c0ae829b0c75)) (q (w 0x1c44652833a8363 0x6c475e8031019a 0x74c32d842f026a 0x2e1c005805d011a) (w 0x1768758c530f6e 0x223c51d8bdb0ad9 0x4d652d846d0dfe 0x3a3c2fd80a50029))) (q (q (w 0x29621584d30e9e 0x3ec44e3861d00ed 0x1de2d2833f1fda 0x105c03b84cf1bf1) (w 0x2e8c2b086bf014a 0x6a40b083cf067a 0x1ea41168523033a 0x17409a80350066)) (q (w 0x2e1c005808d18a6 0x6a47c440a594ba 0x289419d83cf044a 0x6c65ed856103e2) (w 0x9a03bc0771745 0x7c4063856b099e 0x18ea0e9c335066e 0xcc42b884b3096e))))) (q (q (q (q (w 0x1dc0e9902102ce 0x40dc32d865d079e 0x4d405286bf0016 0x2e1c52e81b10f52) (w 0x314c02e8033006a 0x6a48714077811a 0x6ce0d9878083a7 0x25ec4998da7122d)) (q (w 0x3fb47d881b313c2 0xe2c0d9c61d138e 0x4d43d4807703a6 0x2e1c052865d0c7a) (w 0x1de0468c5300ba 0x27a20e9c45f099d 0x15c415082a302f2 0x43dc1e78a3d05f2))) (q (q (w 0x6c403b81d31bf2 0x29432e90370d7e 0x4d401a80330f52 0x2c0468c5300ba) (w 0x23e202eca5d170e 0x1de499894d1146 0x2964a088a311d9 0x1ecc62987b700b9)) (q (w 0x3b840d9405d98a6 0x2d0431e865d0c4a 0xe2c1e784b70966 0x3406785b50aea) (w 0x182c3a18033006a 0x23402e86090c1a 0x307a09acc530f52 0x18243a181351452)))) (q (q (w 0x314c3db808d00ba 0x38ba02ecc530f66 0xcc51d85670352 0x2347e88745006a) (w 0x93431a413580ba 0x29d478941b18492 0x3a6c19e41b3917e 0x271c0d9876a83a7)) (q (w 0x196c2178c328367 0x7dc19e89fd04a6 0x1c446a74253806e 0x49c19e8acb02c2) (w 0x159c5c382530062 0x174046874509fe 0x135826a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008898684031033397),(2,222655534088210),(14,14056689230934203318292),(15,224855228514332),(23,222656339492894),(38,106663500800151),(43,11363487116369768685587),(45,4612100382032457539620),(46,9372067507812156735675),(47,136905372541112),(51,1144050660432199899),(57,108207494832516212800151590),(59,93701122785877303921459262),(70,136904634491092),(74,115757045584086491657052185),(82,1396215950244036661),(90,27505866598602031528951835),(104,1049465171914481850),(106,9335034398176925941915),(112,11806208975238511067165),(128,1121499123834806441),(131,1720444884831445023),(134,1080933733517140009),(136,945879886451073128450752921631),(141,1008928924963709084),(151,533621239635716111398738916394992837074990),(152,96718677547953526690521113),(154,628948804444699279622002966715),(163,126457260343401),(166,459390804176461861),(170,10625756950164750401559),(172,1342132618984276011),(175,39881586526907602124636567279535784039),(190,855787295844212911),(197,13208364209916566904867),(198,732891939128568139848995905544),(211,4827787959671130974814731400339619),(216,1044962122311000235),(217,42208100627673147287442143143632027708),(220,435612607472192712366031549903601534386215),(222,1315105519970877477),(224,16711614569),(226,11585118262331840045098),(228,869297544702107805),(232,15704998011),(233,8633932013241286017178),(234,918837140468826260),(236,129758010237125),(259,72846562344937562890952873),(262,9187406393047214530718),(263,66801232166982084002750633),(264,126941897095516477280682037),(278,1044962122311262374),(280,14093884496544566485039),(281,767561212363858469187100270645),(282,72846488553457668425375913),(284,1342130966160039973),(285,1013430324829560953),(286,11437481256048577101871),(289,574473698252265855907775398024),(297,5050891987919325521835928658886810),(301,111225861386504544165683241),(303,96718677764131257546375213),(314,873797844385079445),(318,594281343638898662748470952072),(320,1062978719441445059),(346,93696215424967663082061846),(347,11437553315291882373142),(354,36573843236356631646584852),(362,810731500172943415),(366,136352865108022),(370,2576175524320915724159657292742676),(398,123710025195694),(418,1144037462735388731),(419,11363613216609780801565),(421,1711436585461309485),(422,14316384837784073633851),(423,11363487112521276825641),(430,32946032777861764011687964),(433,112163139592379),(434,945856920660845050928582049886),(441,112163139592373),(443,105564391481393),(444,70126220762173494508462216),(445,111225344864161881983033385),(448,1135012671898730676),(449,1085479672261976220),(451,4612172442925231693850),(464,945879886451073128450752921647),(465,8781690634858376290470),(466,23576414949485369715179550),(468,113262651236539),(474,109412288176133265261649962),(475,824258248618221716),(483,337599988720112856326614842418943753019496),(484,1144019871287689398),(485,131957302050973),(488,14131340990727144292412),(490,21559769801284989779434011737499258862435111813270),(497,864774695164502069),(498,918840439003750548),(499,53173014504696654130020357935443935283),(500,108207716346633461786116148),(505,594281949282472151670089113652),(517,111228259710937055728861288),(520,139654083764327),(524,38388006895667805359087657),(525,318541684417737648718920439977244773154987),(528,1612349146718330947),(530,959377234770280594),(545,860288694569083016),(558,1144037464950333535),(561,8744743082623365390483),(564,1144046262788341919),(587,628946084140271246017618886854),(590,314470926117869365361472430159),(594,129207851303058),(596,1711436585125814331),(609,14020088499305101877301),(610,309519166034501305907796254773),(613,71637009259452786955165844),(620,1071985916682657955),(629,13624737989),(630,9372026982012914884704),(634,218259165700130),(635,15906611389),(641,119860996235427),(644,990909030104391880),(657,1044962122311262411),(660,1638485),(662,1245269),(669,114856808354489731648561244),(670,10201342037),(672,14228070425),(685,72544035543945052127821949),(686,7527140881267734954138),(689,1062977620265361621),(690,15772377283),(692,17046659179),(702,104575662488404121520398365),(706,113262651236535),(707,9187514498682140967096),(708,1080956278068961333),(711,38388006900180751506399285),(716,986405429537317021),(721,626468692350924545434680991906),(722,131954818482281),(730,9298158932676165722259),(735,7707630123940124206880991633326124),(736,8560329705973794521246),(749,139653010940122),(751,15772303523),(755,67103463621896187059593390),(758,7748509418305486716985351168966750),(761,3568538496863224864022954743634499631648800804),(764,1139539913106489517),(779,1148548761762881719),(782,139654084771951),(784,13208440772759499882534),(804,1080990367829262441),(808,109962438058089),(826,63477654826926242646980453803569668178),(834,60153611269419950440400420359408812071),(835,8191340772507713486999),(842,571996610686721521227194974366),(858,8117553797862209945748),(862,139104396091548),(863,138554573168874),(864,842274297536159913),(878,9371999958215322099796),(879,13208350699117684842537),(886,5030517960476306921193488325591202),(887,1835081),(888,1085496716369977517),(893,71032767728592055201939643),(898,1148547112294113455),(901,1144046262788374758),(902,571991791252185129),(903,1080995317913796767),(916,8670969634171584471212),(917,7084387493899240202298),(919,8670956115125022974135),(921,16980582612),(922,9372081028507650228436),(944,139653682085999),(953,12215287859),(962,14093884489946221781051),(970,13872816333525359730792),(972,69823804997469932564807875),(983,120960977641668),(990,589330491430671611160809824443),(995,213859441066002),(996,37783433413506082359967800),(997,216058464321554),(998,216059135492124),(999,218257487577106),(1000,220456510832658),(1001,220457182003228),(1002,96718234970215894479085593),(1003,26106028066),(1004,3449209),(1005,3481897),(1006,3547457),(1007,3383611),(1008,213310087823369),(1010,213310356422684),(1011,2878034374362090684444),(1012,217708402933788),(1013,220457316237342),(1014,222656205258780),(1015,67103500542409780936261790),(1016,213860246470686),(1017,824258248953856148),(1018,217708537167902),(1019,1896082519909613618),(1020,3514715),(1021,76775645036653102706901160),(1023,3219733),(1024,3252501),(1027,3186971),(1028,3219739),(1034,96718529974004236287385648),(1035,3219749),(1036,139654889168955),(1038,3186983),(1039,3252519),(1041,1711436584052072507),(1042,3186987),(1043,14020088513050473570349),(1044,1346600480524247074),(1046,167680758104094),(1048,3350833),(1050,3416373),(1051,3449141),(1052,164382223220766),(1053,2629943),(1055,3449143),(1057,228706539601976),(1058,3416379),(1059,14316384837784073674811),(1060,14630772831),(1061,14020088513050138288205),(1062,3449175),(1063,1445691218473705497),(1067,15975173135897138233376),(1068,3383643),(1069,136905372786872),(1070,83419239239165634297397269),(1075,14093884496544365502543),(1077,14093884496543291547703),(1078,3416411),(1079,1878068121400131634),(1080,3219821),(1082,1144046258022211637),(1083,3514721),(1084,96717644530287597978984473),(1085,76775054641742661075501208),(1087,3449191),(1088,3481959),(1090,37783101322572609528234026),(1091,3416427),(1093,3481963),(1098,3187055),(1099,1139540462862434485),(1100,7748194942241286634894014892326942),(1101,4169450608248899772489),(1103,986405429537317017),(1104,3481969),(1105,1396149973036736537),(1106,96718234826097957422948393),(1107,136904701452472),(1108,8670974137771211972808),(1109,828761848514101396),(1110,959367887847751827),(1113,8781690634857973596329),(1114,71939757254721205549359317),(1117,136901613240344),(1118,1693419987928547369),(1120,115461271264321231934931038),(1121,76171182144862937689981130),(1126,3137905),(1127,1148549312391143607),(1131,3137883),(1139,136904768299161),(1150,7822257256847622438975),(1151,38387453542908282603651134),(1158,9187406390848056967318),(1160,427444169070258131296160701311447841546259),(1161,121508182917277),(1168,628944875251318076495273345182),(1169,15033630841),(1178,126457259958374),(1181,116560447348790),(1194,14020363234275937181756),(1214,14228717689),(1222,138553499123836),(1227,138554573168797),(1231,14130755453497628876853),(1238,139654889947259),(1244,136354475868312),(1267,9372026984762365821119),(1268,112161730027669),(1269,16644833492),(1270,15034122361),(1271,1835129),(1272,136355549855849),(1273,122608030015637),(1274,864791196093849657),(1275,68311909709049317496742046),(1276,15034024057),(1277,864791195288543289),(1278,8560329705973794463902),(1279,959382182505652377),(1280,828761848581218452),(1281,7859263336088862007444),(1282,1693419987928932408),(1283,114856808354486429422420020),(1284,3121461),(1285,11363739320698083385380),(1286,215509513912350),(1287,2877989338365145890834),(1288,93698466445658612862214182),(1289,14020088513050138124341),(1290,5111761500859396944701738441474101),(1291,869299194237984922),(1292,9408897944465281007823),(1293,139104127639708),(1294,279807698323500495343442468937),(1295,3383607),(1296,131407344656581),(1297,1053963273782337722),(1299,1144019870682701883),(1300,70730351788228314702241939),(1301,846779545894019226),(1302,14020390286112150356027),(1303,140203773485214),(1304,623993719557086362710129983644),(1305,8781708649255677542556),(1306,626468994619286449688080244892),(1307,139101912670395),(1308,1139541013624758459),(1309,14698569890),(1310,1040445327000658083),(1311,15772475602),(1312,109412288189644064143761482),(1313,140202699612334),(1314,93695551328666912121307177),(1315,11437260579666835947545),(1316,999920078253678739),(1317,66499000698568177783922842),(1318,995399983804162202),(1319,16712081534),(1320,9335106466220082897082),(1321,140201558532283),(1322,986401580642582683),(1323,130305752391836),(1324,918840439406518426),(1325,8671010166567828152483),(1327,132507192058014),(1328,1121523314097201315),(1329,1071985917487964323),(1330,1040432681274646678),(1331,990909030104211603),(1332,623992812530671267157087068330),(1333,11363757331797856657444),(1334,1121496924677259414),(1335,314473646274547786197221392422),(1336,990912328840593594),(1337,36574175502958530512158776),(1338,3383679),(1339,3137913),(1340,38387896323316145659035704),(1341,136904701288617),(1342,1013431976647631002),(1343,869299193969549462),(1344,1148524020402397338),(1345,3416445),(1346,3121529),(1347,1697925787183448124),(1348,990909030104408259),(1349,8670969634171383308442),(1350,1121500773102297238),(1351,1139515171880214682),(1352,14093884496544566853711),(1353,14094177263506634522718),(1354,1720444884831821886),(1355,9371950397727291392174),(1356,136902688022697),(1357,990909030104408265),(1358,160950945671164982053787009060),(1359,113262516822174),(1360,1720444884831969342),(1361,1148521271623344282),(1362,8781695141208057634985),(1363,869297544769233046),(1364,1148524020133961878),(1365,1391681012522254396),(1366,14093884496543895765071),(1367,986392784549527699),(1368,136904768413877),(1369,945858734197148425462020522078),(1370,11585118262331840045082),(1371,13208364209916567371849),(1372,8707912662465063330002),(1373,3137917),(1375,1071984267951423590),(1376,1071984270165958695),(1377,8670969634170376511647),(1378,71939646596776409353797790),(1379,1139516820946329748),(1380,8301904120816382165128),(1381,1058450378587398298),(1382,596757225156504625426975752354),(1383,869299193969500329),(1384,1085495069048692899),(1385,999920078253891738),(1386,14315105791298295660616),(1387,14020088513049064382517),(1388,11806208973589176557600),(1389,96717644530285399425548319),(1390,11437274093764252966934),(1391,11437274092114985525270),(1392,1396151622572630041),(1393,8264898011888731611232),(1394,13208440772759567261734),(1395,111225344864161882050404425),(1396,1121499673590669476),(1397,11437274092115052650518),(1398,1720444885033402465),(1399,4685954937063872184382),(1400,314469112544483328403635109920),(1401,1053968770736341154),(1402,1121523314298724505),(1403,1044962120432017571),(1404,1071983718196240547),(1405,1121496923871953046),(1406,9335052420825128517834),(1407,631425591512845717163984273591),(1408,1720444884228071518),(1409,1135019818925662394),(1410,8892393620597372223599),(1411,111225344864161882050142249),(1412,68312352435422232300568732),(1413,109963646017594),(1414,6003873048565644573454822088712200),(1415,128658297348243),(1416,1071986469458731210),(1417,66499000698574775524999317),(1418,3137847),(1419,314473645684265486637397852198),(1420,108202919607636519910039593),(1421,8818602137952919707802),(1422,128658297208979),(1423,959372836119945369),(1424,959370086870974611),(1425,11363757335096324431908),(1426,58337681405931763935813792),(1427,1715941285204705374),(1428,4686036005156035477596),(1429,1724947384947671100),(1430,7859141737248246145160),(1431,1040435979876753583),(1432,314474553079809162984064557129),(1433,105561236906037),(1434,1711436585461702748),(1435,1720444884026400827),(1436,8781695141208057520291),(1437,855787295844196525),(1438,38387896323314496458965048),(1439,1835208),(1440,75264413966151872304111799),(1441,38388006945207401260163094),(1442,1121502422705283220),(1443,309521885453336992541498056726),(1444,75264303276668684913254568),(1445,1711489362824798267),(1446,1711437685778645084),(1447,6789221562228831101064),(1448,11363464597822077575204),(1449,631425591512845717163984273595),(1450,128656686538949),(1452,105565196853305),(1453,102266796671027),(1454,140201558532279),(1455,7084401006900703273116),(1456,71939646596765414036332702),(1457,11437445232199628939305),(1458,8633941019887496151101),(1459,106115154305177),(1460,77077802650524625250238646),(1461,123158725558324),(1462,9371950397727291424942),(1463,1148548761762652315),(1464,7674750865952830988453),(1465,139103053717676),(1466,1076488965346123938),(1467,72846488539929276753395888),(1468,1720444884831682591),(1469,1040435979809480854),(1470,115459500160690985425125470),(1472,11585127268431583174682),(1473,1040435979876753577),(1474,767590531287203668070379274278),(1475,15168397474),(1477,119860995194963),(1478,122609372348567),(1479,71637414930178279128506504),(1480,1080966177231274111),(1481,1058450378654703779),(1482,1720444883825385566),(1483,8302034753246612496544),(1484,855786745685713044),(1485,14020088513050138386523),(1486,1711436585126076507),(1487,7416419872882147139734),(1488,38387564223372725263777840),(1489,855787295844130979),(1490,12080996517),(1491,1711437685778645052),(1492,8523206504556082290853),(1493,628944875251318076495273345175),(1494,4686036006805235810396),(1495,1008926177526521949),(1496,38388006841624610099077145),(1497,1711436585461702716),(1498,873801142920011931),(1499,113263322398919),(1500,1139539913106489500),(1501,14093884496543492849695),(1502,14020088513049064284189),(1503,14020088513049399828509),(1504,1067481766225600674),(1505,1139539911093215405),(1506,132507057873052),(1507,132507192090782),(1508,122608164495519),(1509,981901275522916436),(1510,15532428756830967447588),(1511,1711473424000327788),(1512,7416419872882147139732),(1513,1135019818925662388),(1514,72846340934452039373889689),(1516,1035927981531652261),(1518,115461086585174478713471070),(1520,96717644530288698296016921),(1521,1720444885033402430),(1522,14020097521898660306997),(1523,9187383865151929393302),(1524,5111761500859396944701739247140916),(1525,16644833432),(1526,1711466822836650043),(1527,76171182144862936817508547),(1528,7859141737248246145174),(1529,124259109716130),(1530,117112082825373),(1531,76170591758968490735272132),(1532,1008889885857603607),(1533,123159933067357),(1534,109964048670784),(1535,131957099831405),(1536,819747501359243321),(1537,75264118629069118711808150),(1538,136347026006057),(1539,1071984270166769859),(1540,7859249836836194402440),(1541,122605748281490),(1542,616563659809352239834249511062),(1543,15772328131),(1544,139650460000379),(1545,77077544414130789731057833),(1546,139653010940079),(1547,8707921672961711906989),(1548,1720444882952609847),(1549,126458804101314),(1550,127008828047506),(1551,15504007314),(1552,8707921675710759395486),(1553,93698835407558386215436310),(1554,9150449850652828827709),(1555,106389051217826614904102937),(1556,122607761555607),(1557,114856808354493030586097756),(1558,8892402627248079315142),(1559,1058449279075852442),(1560,8892402629444485013660),(1561,1071983718196175011),(1563,13423018105),(1564,959372835851509917),(1565,96718677547955176495046704),(1566,1044957722989633672),(1567,8781713157803979694253),(1569,139653010899039),(1570,14094177263506634293307),(1571,105565599555647),(1572,864790095776915513),(1573,15034171487),(1575,136902687924377),(1576,1835093),(1577,1835220),(1578,631425591033135778060691587231),(1579,6936804533563641110676),(1580,99517682000020),(1581,1245281),(1582,8560329705973391835302),(1583,1873567272162672734),(1584,4685954936513512489010),(1585,11437553315291949621270),(1586,96718234826099056934559785),(1587,1445725306756800571),(1588,314473645794945954378525614105),(1589,14228717665),(1590,15034122440),(1591,7464521016093097188125774514569320),(1592,29318849481639955909746713),(1593,96718234970215894344867865),(1594,911158025127196119508502192169),(1595,1085496718383702214),(1596,96718234826099057001693225),(1597,116561118437440),(1598,1736825),(1599,15385134050510482464818),(1600,1878059874593038386),(1601,213860716535842),(1602,139102919499924),(1603,128657827389637),(1604,2031641),(1605,131405465313438),(1606,29017208394613598349262876),(1607,98966247841844),(1608,2804103279580172009500),(1610,8892389116999288766630),(1611,756688303973269527),(1612,1139539910891774106),(1613,126452360945775),(1614,15385134055459090219058),(1615,131957099847791),(1617,9371810782839703584831),(1619,102266125508775),(1620,8634085102639039438944),(1622,1720444883556851791),(1623,1638521),(1624,1040435979809579158),(1625,9187518980837935972488),(1626,22972025781609006702493714),(1627,2031840),(1628,4132561623149539852316),(1629,67103463590368790980288686),(1630,7158165462447820128407),(1631,29017651170518961221894172),(1632,1270064574820999191),(1633,1715941285204574270),(1634,13909417057456738754619),(1635,8154289629232989634696),(1636,11437233557518980341782),(1637,8855491097757337100342),(1638,123157383151668),(1639,14462756321575989264414),(1640,2031816),(1641,114859537981652103437107245),(1642,105561639608375),(1643,869297544701878422),(1644,75263491403740715653734536),(1645,855784546259722390),(1646,98966449619093),(1648,8781690634857772146863),(1649,990912328639266975),(1650,1022439721631121555),(1651,126035018123767474849136666),(1652,71939646596776409353871506),(1653,72542633564371649588830312),(1655,131407411994782),(1656,8671010170415514697886),(1657,129206710714514),(1658,93696436758871651297673241),(1659,1040456322787778709),(1660,70125113998057619821199513),(1661,15168397459),(1662,13208891165708055806055),(1663,92367097372725),(1664,1053954476615459010),(1665,119860593516741),(1666,16980582464),(1667,11364045560524539576340),(1668,117112149917858),(1669,72544109475046431921832072),(1670,1720444882952659003),(1671,123709756711060),(1672,1638497),(1673,13624737991),(1674,115154685747236362636640330),(1675,1751949734949642263),(1676,1121499673456353443),(1677,1245305),(1678,28714792440736857998065692),(1679,932356736383549611),(1680,1121500773102297254),(1681,9408699765736214814866),(1682,1148521271623344298),(1684,71032693923598063117959320),(1685,8744810636617775857818),(1686,105563922063512),(1687,8302034753246813479067),(1688,15503868050),(1689,104466155413658),(1690,1067456478330593434),(1691,126457663250629),(1692,8892375602350102462600),(1693,139101912670389),(1694,3800349060048760324114),(1695,8560325194127494381704),(1696,138554371817629),(1697,959370087072440473),(1698,1121513417821560985),(1699,983018086744087238368238649385),(1700,990912328840634522),(1701,37783433354953788840624178),(1702,136902688047273),(1704,67706930276891641863372936),(1705,1612350796187099209),(1706,314474553079800153585719148592),(1707,732891939128536614101915607076),(1708,72846340790327503502999688),(1709,8228103644170304176287),(1710,1004406083547381919),(1711,14020097521897586565173),(1712,93696436785893249061896230),(1713,1062978720179380399),(1714,1720506457818644542),(1715,14093884496544566878287),(1716,869299194237984938),(1717,7464813133368156222544847806677065),(1718,1139540462862295213),(1719,36876702078740270359707698),(1720,309521886228302930912586989648),(1721,990912328840544404),(1722,1751970081485447198),(1724,309521886043610281603397730324),(1725,136904701313193),(1726,1080978823360110792),(1727,1720444884228071486),(1728,1396151622304178207),(1729,579413671530262612657850040474),(1730,96718677547956825762471984),(1731,6490680577825688097965428208623653),(1733,9408974513905283481787),(1734,9372022455321329320094),(1735,71335294362929935181734050),(1736,11843372712351337291829),(1737,108202919607636519910367311),(1738,1058450378587496602),(1739,9408924972110828609702),(1740,14020088499304699224117),(1741,1711436583985127484),(1742,864793395117137981),(1743,990912328102273171),(1744,139102919499972),(1745,68009198652322638539915417),(1746,1445724207110955067),(1748,1076486766054400162),(1749,1035932928931324066),(1751,1135030266232471725),(1752,1080969476504428716),(1753,1148547112294277310),(1754,945856920660845053127605305438),(1755,218259971137554),(1756,1720444884831920190),(1757,210015244476478),(1758,8892402629997261094961),(1759,1720444883825385534),(1760,1720444884832018511),(1761,14020088513048997273629),(1762,14020520860264572657717),(1763,8892402627248079167657),(1764,1720444884228071515),(1765,10403119255),(1766,1040437629345521833),(1767,14020088505352482988085),(1768,1071985919434211494),(1769,9187325324954648723604),(1770,995415377235370130),(1771,102266259726501),(1772,986405430141468826),(1773,11585118260682169860122),(1774,210015244632155),(1775,130305551278274),(1776,995399983804268701),(1778,767592343199653063989620260905),(1779,105565599031351),(1780,4612172439626495467540),(1781,11437274093764252966950),(1782,122609707712663),(1783,8043739782374401204373),(1784,8781695141208057569449),(1785,1085494518957334697),(1786,136901614280841),(1787,1067465274222354596),(1788,112162871140533),(1789,918837140670292132),(1790,8707921672961711890595),(1791,954870333856481429),(1792,8486331036854419472534),(1793,14056711752231344865328),(1794,1144046259231162536),(1795,1139515171880214698),(1796,23576045938032805247467550),(1797,8560325192478562525320),(1798,70126220726137000102748296),(1799,990909030104211609),(1800,572011034853228594),(1801,302086991293758627545447022617),(1802,130307363242181),(1803,124808261599429),(1804,8117553783566612283539),(1805,986399931912011934),(1806,1616862093603881057),(1807,93091900089109639502118932),(1809,11806407135271785529389),(1812,1058467972988494019),(1813,1040437629546848425),(1814,77078319217912082282799278),(1816,111225787599531549473120301),(1817,136904768413849),(1818,9408830389920308936850),(1819,113945427755606422961070112),(1820,14020088513048594522141),(1821,14020088513048594620445),(1822,1148544913472151727),(1823,29017651170518961221894165),(1824,14020390286112150470748),(1825,11363464596172743024660),(1826,113945870734172119932272669),(1827,94569275646117),(1829,68310950410805689481216163),(1830,11806407135271382786080),(1831,4686036005154961473596),(1832,878300893853974677),(1833,990909029701714068),(1834,11437233557519181594646),(1835,7822248249101296885912),(1836,9187415407943923081352),(1837,7859218298442515480729),(1838,855785096552456355),(1839,959370086870974617),(1840,8781713157805590405283),(1841,1139540462862295221),(1842,11476992165),(1843,11437553318590417379366),(1844,1711436585125765173),(1845,959366237774971033),(1846,14093884496543895789647),(1847,96718677764131257345040425),(1848,1058470717337813140),(1849,810737553594581141),(1850,1148520721666203814),(1851,1720444884228071521),(1852,981900731069595851),(1853,140204377514184),(1856,1044948926493917320),(1857,1148547113099509926),(1858,1062978718233223331),(1859,72845197051658138817970329),(1860,8117553787416043864223),(1861,70126220951329077441519782),(1862,8855509136350269907053),(1864,70126183994798782717378696),(1865,128658297282707),(1866,9298023808193998979221),(1867,855785096552505513),(1868,8228198220861722239142),(1870,96718677692073663307112473),(1871,6490925728341436736077993987776564),(1872,102265051635863),(1873,123709756711108),(1874,1080992568865448047),(1875,70730351788228314702299290),(1876,105565331120191),(1877,68623971425746554798507030023783464990),(1878,4686035996358868475963),(1879,4686036004055584088123),(1880,846777897163530409),(1881,8781695141208057634991),(1882,70126220762172394527023240),(1883,4686036005156035239995),(1884,864788446912536744),(1885,873787398823288983),(1886,8523323606392395554974),(1887,8634062631925674623125),(1888,8302034753246813757629),(1889,16040845503),(1890,72846562344937562891083951),(1891,616563659809334224336228516002),(1892,123159530414173),(1893,1148544913472209071),(1894,107212988154007),(1895,9187550532427431878822),(1897,119860459299015),(1898,860289794953273506),(1899,1058466322579832990),(1900,959372836052836505),(1902,14093884489946221781047),(1903,855784546259771547),(1904,9187302806956243468435),(1905,123709890928812),(1906,42374193235347076594587971066745233564),(1907,14020088508102268690485),(1908,7084387462558729584693),(1909,9187518994583979081924),(1910,2367765),(1911,1067454278904684692),(1912,9298154414233064259749),(1914,1067477920552427668),(1915,1067456477927940244),(1916,103915929772194),(1918,13872496541113814360117),(1919,7859141737248313286809),(1920,121510733455532),(1921,9408884439712907468966),(1922,1085494517682479270),(1925,8154442768665032343698),(1926,126455112474729),(1927,990909030103982227),(1928,7600914342914192294043),(1930,13208377722364716572713),(1931,11437553318590417281059),(1932,869297544769233062),(1933,9408879925118163730598),(1934,614082641869839596455638401188),(1935,756674562896650293),(1936,264946674347497482404600463388),(1937,959370086870974621),(1938,65893504672012992762839186),(1939,1139510223138218132),(1940,1058459173606678686),(1941,115461271246303534890565694),(1942,136904768413865),(1943,136902688039081),(1944,136901614297225),(1945,8781708641010212880551),(1946,1148544910922014895),(1947,1013427028240990356),(1948,114912388505794),(1949,71939646596776409353871518),(1950,1878069771338784859),(1951,524942193923181557990164701330),(1952,495234048322944220408935358528),(1953,1148547112495603902),(1954,1040432131384615062),(1956,77078319145840743074250911),(1957,1040435979809628329),(1958,161083554103324),(1959,574474002033296809600184819878),(1960,869298094726373530),(1961,1040437629076971670),(1962,927846539149631662),(1963,113262516986039),(1964,96718677547956825762471968),(1965,9408879922918737649830),(1966,1013432526000767172),(1967,7859258839086237155474),(1968,1148531167496429742),(1969,959373384130732181),(1970,113811936993429),(1971,1148548761964175519),(1972,9408767319731363627158),(1973,96718530190178667869995049),(1974,1148547113099706558),(1975,70730278001252019864117402),(1976,8634067138824910708890),(1977,72846303896839356083912840),(1978,108505593811422293380579402),(1979,12215083159),(1980,9371810785588482990238),(1981,102815747006615),(1982,138552693194873),(1983,29017651170518961557438492),(1984,76473229051235223052034201),(1985,128658296529007),(1986,15704498299),(1987,15168397525),(1989,1139540462862434491),(1990,108207716346633461786214464),(1991,15034122392),(1992,9372026984762365960366),(1993,1080994217730908366),(1994,15033426015),(1995,17047486559),(1996,8228243272802927886523),(1997,15503868067),(1998,77077691956549934269186206),(1999,16644833480),(2000,8781713157804248031390),(2001,139653681225851),(2004,15705358435),(2005,4685954937063872380966),(2006,9371999958208074203174),(2007,67103500542409780936302778),(2008,139654890078331),(2009,1612415123858530411),(2010,4686036005156035461182),(2012,13208922725546103660648),(2013,999919528095088794),(2014,8634067138824910356628),(2015,127007687458962),(2016,17046675579),(2017,1053968770869780564),(2018,1067459227311104173),(2020,1787965339641208866),(2021,102265185853589),(2023,1144037463138140328),(2024,1040455773703495846),(2025,70730646814520908402647144),(2026,76775940211555689762717816),(2027,2031828),(2028,1062978719843868847),(2029,8191345281054136434850),(2030,9408681751889541669027),(2031,126035018195834416413818922),(2032,16644735128),(2033,623992510446646171757288718396),(2034,581900433195732623118866751650),(2035,14020606488581078204476),(2036,136353670168696),(2038,138554573144173),(2039,631425591033135778060691685538),(2040,7748509414678930619070348159565918),(2041,427441510614226947383157761527430594650130),(2042,138555109834876),(2043,1117003221728329884),(2044,105565196886077),(2047,7121267470700773654676),(2048,8670960626971926872218),(2049,1736801),(2050,138554170097787),(2051,71939277558298949392384158),(2052,1013430326977274009),(2053,309521885453314471244692078612),(2054,9298226471827102138524),(2055,986394983572717723),(2056,8117553791814291906722),(2057,15704514683),(2058,584364524697841972512619298978),(2060,846776247090618516),(2061,1245257),(2062,1638552),(2064,103915929796773),(2065,113263121064133),(2066,113261375922331),(2067,1711470121371533372),(2068,128106930692293),(2069,959373385405841557),(2070,8117526774614574145698),(2071,100067638714425),(2072,106663500767381),(2073,9371765743541136859193),(2074,810731499501805592),(2076,67103500542408131735937186),(2077,131955623403632),(2078,8707921672961711890605),(2079,628931575333132726761487155358),(2080,102264782921786),(2081,579425761969194511350309101755),(2082,343043842402840009338468825077048245657747),(2083,7261696920056801952941164018335840),(2084,8855473085557985108026),(2085,8707723493685574607012),(2086,842274297670394025),(2087,810740296265965623),(2088,100065759666233),(2089,873798943896707223),(2090,4868357728522011920548206658568286),(2091,990909030104015001),(2092,139652204838995),(2094,1711473424000327772),(2095,9187564044324349452482),(2097,105565600006207),(2098,1693419987324641335),(2099,8191345281054606319778),(2100,8670969634721742938274),(2101,7748506298356499398804),(2102,103366643802266),(2103,1747465381138309164),(2105,1891617409095147612),(2106,8560311683878368100488),(2107,7464521014884171368511145339846758),(2108,767580859659038056000489144342),(2109,1148554259388391624),(2110,8117553797861740028051),(2111,940911205944674543591858061438),(2112,8338707537522083545251),(2113,927847638459932822),(2114,17114792177),(2115,14020088513049399926813),(2117,8633941019887630368831),(2118,72544109475047531433476232),(2119,8191340772507579359426),(2120,115461271246285942704291899),(2121,6247576424156337638436999453360148),(2122,959373384130699413),(2123,8670987630974753603747),(2124,94001066862531317574090846),(2125,8301940156211544694937),(2126,7859231816388424515733),(2127,70124486763723117825433736),(2128,72846340749794557503545480),(2129,8302034753246746714272),(2130,76171182126845788119433276),(2133,1720477324451766382),(2134,1720514708115996782),(2135,309521885453336991441986428948),(2137,8855274923878597517424),(2139,9335110967619613073595),(2140,111225787599531549674766384),(2141,55617340003330373889319048),(2142,96717496956335008839499805),(2143,855784545655660693),(2145,927842140230459543),(2146,116560715784250),(2147,114857324674172611166445660),(2149,14020669512587582079036),(2150,75263454537274165730443410),(2152,17114800340),(2153,9371508999878261571646),(2154,8670929096825860694165),(2155,8670960623673593577653),(2156,9372022418482119016510),(2157,1736856),(2159,767580858404659458988239634470),(2160,579422437386270052576788676757),(2162,8117526774613634408600),(2163,130304208838818),(2164,7084405511049885106344),(2168,1724948484660756540),(2169,4686036004055584063548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6e25c84bd0c65 0x27247d883d10bd9 0x69c5bd833f0d92 0x49c0928bc91596) (w 0x2b4401b85d1019a 0x19543d3829b170e 0x1742db808d026a 0x1eac39a87b7026b)) (q (w 0x94c51d43d1826a 0x159c27f808d0b9a 0x3452d85e084a7 0x1d1427f850104a6) (w 0x94e02e808d07a2 0x23409a8af51f1d 0xf4602e82530ba2 0x105e3a88b2b0efd))) (q (q (w 0x94c2e883d118d9 0x2b4401b425380ba 0x10ce01881d287a3 0x4d609a87b504a5) (w 0x11cc2298df517a5 0x33c6cf906d190e 0x1d3c3d4800d006e 0x1734304860d0c16)) (q (w 0x17409a85f10bde 0x2abc0064253811a 0x13fe7c8824d099f 0x18e40068249155d) (w 0x18e227fc4ff006e 0x13fe27f8a9f13ce 0x1742e68253085e 0x4d4304860d0c16)))) (q (q (q (w 0x2d041e74253811a 0x12f400680cf03a6 0x182c02e84ff006a 0x23409a86090c1a) (w 0x272430e905489ff 0x13fc25c85e08ac3 0x6ca129c05d04a6 0xcfc3d48fb11fda)) (q (w 0x23409a86090b6e 0x33c01b906d00ba 0x17340468135183e 0x34cc20d41b380ba) (w 0x1ea41dc8bd3155e 0x41b406780371dc2 0x6cc60f80cf006e 0x1824305805d0b9a))) (q (q (w 0x4d412986250cba 0xf3c0e941b3811a 0x1742db85608837 0x196c09a865d0c12) (w 0x20fc56e44ff811a 0x94c0d984fe8ac3 0x1cd2129c7b70367 0x6cc09a86090f56)) (q (w 0x1ecc0d9c08d04a6 0x33c60a841a84a7 0x1824306805d183e 0x1ed4129808d026a) (w 0x6ac31c44ff8366 0x15ae27b87368acf 0x36bc0d182791b06 0x33c70c863903a6))))) (q (q (q (q (w 0x3425c84af097a 0x182c02e85e1182a 0x195409a86090c1a 0x13fc0d987a7011a) (w 0x6ce0d987b504a6 0x6cc06681270865 0x17409a860d0c12 0x4d63ce805d811a)) (q (w 0x6ce383842d0c65 0x3b2a129c37707b1 0x10a460343bf877e 0x69a27fc709001a) (w 0x183401b8a530e12 0x164618888a6834f 0x30ca09ac13518a5 0x2c01b842f0e12))) (q (q (w 0x17b638086a08b2f 0x2e0a337cf3f1155 0x1a3e0d183031d16 0x2a2a380c7011be1) (w 0x1afc0ec473b8bae 0x57e0af89cc8e83 0x217e4b88f4112d9 0xa4a1f9c3f31251)) (q (w 0x38540ec488f86a6 0x25bc1a98770922f 0x1dc642a88c51d3e 0x20ee158883b1eb1) (w 0x26c450e853711e5 0x217c4b949299306 0x3ea4494485f92ea 0xc3c36046498c92)))) (q (q (q (w 0x13ac70a86a08d83 0x28b46e7891a9253 0x13ac494869c9237 0x2fa42ad8a149253) (w 0x1f7470f8e9e942b 0x2d6c46288cb106e 0x37a448e491b9236 0x24c248dc91b129e)) (q (w 0x26ec4a588f718e2 0x3a7a498c96312f2 0x232c41b87dd111e 0x3a72447cb5b118a) (w 0x26dc4af8a25909e 0x24c24dbc8f3128e 0xe364b1894b071a 0x25d44b986a510bd))) (q (q (w 0x23b4512894090bf 0x23da512c9591362 0x2894516c9bb0a66 0x1e4c3ce879f12de) (w 0x332c44d8944944b 0x1548574945928e 0x227c28c857707e6 0x1d3c35f81d91446)) (q (w 0x57e27c815f0632 0xc4444f81d90e9d 0x2b7c68b87fc913f 0xf406c883f00c2) (w 0xe1c1658d79118a 0x1afc44f83f30952 0x24c282854b1fda 0x288e14583430eae)))))) (q (q (q (q (q (w 0x1bc18884cb113d 0x2542265c4f91c1e 0x288c4ad895d1136 0xd4c4a0815f1fda) (w 0x57e265900507e6 0x227e00680650a31 0x22d4308860f1c2e 0xe1c05885731bb2)) (q (w 0x3c3a1c3c8a909f2 0x30fc307800d1e02 0x1a8c01b8e8d1f42 0x22a44a0838709f2) (w 0x156a0afc15f12b2 0x57e4d8815f189e 0x7be0f7826904a9 0x25ba134c52f12cd))) (q (q (w 0x1e2c51289c702be 0x1e743cf85d70bb2 0x43920afc79b0f26 0xe1e27c8fbb1e02) (w 0x1e6c3c984cb1429 0x3443a783190f3e 0x261a0afca2502be 0x19222adc8f10a6e)) (q (w 0x3fb44e1855b0d96 0x23bc29b89848ab7 0x1e6c3c9879d0ab6 0xdc2eb8fe48ab7) (w 0x1c142ef8c0f1e92 0x1e4c27c87450ab6 0xd4c7f1455b82be 0x1e743cf83f31fda)))) (q (q (q (w 0x1e4c2ad879b1386 0x19262eb8d8a8ab7 0x183c7a484311f39 0x138c2ef87450e0a) (w 0x13e43248729004a 0x19263cd87930f3a 0x156a41dc38b1075 0x24e22adc15f0c92)) (q (w 0x23c2324c93f128a 0x1e6c7f6889b0a8a 0x270c4d889830f26 0x25164df879d0f36) (w 0x3c0413e89170a25 0x13e4360830f0e8a 0xdc067873a84fb 0x1cee3828f49001a))) (q (q (w 0x249c3b9883b1b65 0x23b4099807b1b16 0x9f44d8894105aa 0x251438285df036a) (w 0x1e7c27c80170ab6 0x57c3cd87930f3a 0x156e00e8dce84fb 0x144c28c857700aa)) (q (w 0x429418c874f03b2 0xd4c35f8fed09f2 0xfcc32482cb0506 0x3152324c9bf0996) (w 0x3d428b483b8066 0x1ef2078c14901e2 0xdc30785d70e06 0x20ec38284f90e76))))) (q (q (q (q (w 0x192427c80f58bbe 0x9f43cf879d0f36 0x403a13ec79302be 0x11b43de85750c1e) (w 0x217a324c5d70e06 0x1e7c27c827d01ea 0x57c3cd87930f3a 0x1cee62d89b084fb)) (q (w 0x313c3decff92149 0x192241dc73b0996 0x3d441d464989f2 0x1e4c3ce879f09f2) (w 0x3d613e815f0f36 0x373c14182cb0039 0xd4c857401d86a6 0x2754496875302bf))) (q (q (w 0x3d44e3427d928e 0x348c15f40f58f26 0x1e4241dc2f914da 0x9446d58e011816) (w 0x83c2b6492d835e 0xff42cc8a431dca 0x34203892d033e 0x1d14587883b02c6)) (q (w 0x83e07a84f905f2 0x17643c78e97006d 0xc0c2c385998bae 0x1e4c3cd820f0f7a) (w 0xb022c3c0f50f3e 0xef458e870f0116 0xc0c2cc85870c2e 0x1e4c27c820f0f7a)))) (q (q (q (w 0x161e3cf879b01ea 0x1b240c3807320ed 0x166406886171cea 0x2314463887f1142) (w 0x76428985771b9e 0x1d3c1f9863d0cda 0x1afc2c384cb060a 0x3d43c984f91fda)) (q (w 0x1e7c3ce879b10be 0x177c6d98fee80e7 0x3c021f9c3bd0e0a 0xdc538819f03de) (w 0x17643c7878b1152 0x1d3c33680d10bae 0x3d41f9879b060a 0x3420f7c4f90f26))) (q (q (w 0x1e6c3a7866d0b32 0x13e407a879307e6 0xf0c13f458780e6 0x1a2c34b87910456) (w 0x337467d85750d22 0xe043cd85191ebe 0x13e43c980f507e6 0x423a1c3c3870f3e)) (q (w 0x6040f78387181e 0xbe427c85df0606 0x37a44ac41ef81ea 0xf5435189270b33) (w 0x146401b8055008e 0x22d43078e17001a 0x22a45388f010b3a 0x7bc2eb85d90f16))))))) (q (q (q (q (q (q (w 0xc0c17c81810702 0xfcc3cf85870592 0x3d403985df0f26 0x1e744c6407389f2) (w 0x36a2039c0730f26 0x185c3a28e7502c6 0x132c3de41ef81a2 0x83c7af43d59e5e)) (q (w 0x271a107ce9309f2 0x1d3c0ec820f07aa 0x1afc07a80730f3e 0xb1a107c79b0f26) (w 0x1ef44e343d59b96 0x1e4c3cf820f05f2 0x3d40398f2f0f36 0x22d403284a4841f))) (q (q (w 0x129627c85130a32 0x11240068065015d 0xb02252c4a5081e 0x161e28c8f5f008e) (w 0xddc47688791215 0x373c46587dd1362 0x25bc0ec86a306a6 0x15dc4e189c7124e)) (q (w 0x3467d868b14e2 0x12942c3840f03b2 0x17643c7878b01e2 0xfcc3cf874f03de) (w 0x3cbc1078b490bbe 0x1e6c07a807309f2 0x306a0f7c7930f3a 0x3d7c1c3844f0012)))) (q (q (q (w 0x83c5a485df0302 0xc140398f2f09f2 0x3d40f78f310e9a 0x129669b908c870f) (w 0xf6c4ab813311c1 0x232c3ef87dd156a 0x25bc1a99027117e 0x175c2ba80b1124e)) (q (w 0x11b42bb838b138e 0xe1c2528a191b66 0xb24182874d1e62 0x83c1f98b4903de) (w 0x1e7c27c80731e5e 0x3d43cd87930f3a 0x3e64311879080e7 0x1cc27c83bd0e8a))) (q (q (w 0x2424297890281eb 0x2dac16f859883df 0x9a44b641ef83de 0x15407a89c703de) (w 0x1afc0ec85130a32 0x35ec3a787931fda 0x1e7c27c84cb10b6 0x74a07ac79d00e6)) (q (w 0x18341608f351b96 0xb0a0f7c3bd0e8a 0x83e67d80470c4a 0x83c7af8ee51f7d) (w 0x13e43a78bf50a32 0x1694205426980e6 0xfce1019014870f 0x1764605890d1ebd))))) (q (q (q (q (w 0x1464134820f0bae 0x7bc03984f90e9e 0x83e27c807301ea 0x216c3a78c850e81) (w 0x3d40f7820f1d7e 0x16d207ac4f900e6 0x36842898f5f1f32 0xbe418283bd09f2)) (q (w 0x9fc35f904483df 0x3a9c01a879b0406 0x80e004879f09f2 0x176401b83c31961) (w 0x337402382030bae 0x144c28c8f5f0b3a 0x1cc7cd81811b42 0xc0c18281ef09f2))) (q (q (w 0x167480841ef85f2 0x1d1430582039c2e 0x13ac27c80731f36 0x9a63058744841f) (w 0x1c2467044a5a11e 0x29c22c3ce171486 0x175c81185870b3a 0x7bc275820f094a)) (q (w 0x28fc07a807309f2 0x2d3a07ac07309f2 0x373c50341ef81e2 0x25bc1c3889d1506) (w 0x83c13e8974841f 0x110c3c886c9138e 0x642bb805503de 0x368428985191fda)))) (q (q (q (w 0x13e4265885b1af6 0x1e7407a80730f3e 0xa0c1a9855a83df 0x2504600820f924e) (w 0x3fb407a89c712de 0x144c2bb8da10f3e 0x9f627c851900aa 0x1d141c3c8ad183d)) (q (w 0x13e442d8d7b04fa 0x46c5a7427d80e6 0x35ec5fa85d90032 0x1cc3cf84f903de) (w 0x46e13e879d01ea 0x7be4ef89b712e9 0x2da213ec60b085d 0x213c3ea455b8e0e))) (q (q (w 0x1d3c3c987408b0f 0xcea08dc11b0f36 0x16660ea83670432 0x1d14311c069183d) (w 0x83c4a0468b8636 0x1a2c187898d12de 0x46c16480f500e6 0x15dc3cf8da11fda)) (q (w 0x3a8c289851900aa 0x68431c40f589f2 0x1960328d30841f 0x1cc27c851901ea) (w 0x7642e040f58f36 0x16742cf8e170d7e 0x367c60e85c08d17 0x1764348d0230d16)))))) (q (q (q (q (q (w 0x1cc7cd84eb0bae 0x46c07a874d09f2 0x182c0d98cba8e83 0x1d041df908f0f17) (w 0x46c03984f90e9a 0x46e3cd80f509d6 0x1764811868b14e1 0x46c27580730bae)) (q (w 0x1cc27c84a501ea 0x28fa07ac79b01ea 0x1296039811b89f2 0x8c75040f581ea) (w 0x11ce34384731d4e 0x33c7cc8f710a25 0x17643c7803709fe 0x3e6c07a865b0bae))) (q (q (w 0x13fe25284f900e6 0x3427084290895 0x109427c85130b3a 0x1a1e27c8a29084b) (w 0x23c227851100a5 0x3462781cf019e 0x185c60381ad20ce 0xcc383842b1e06)) (q (w 0x129427f83bf0d0e 0x1e6c45384f91f36 0x3d4039865b0f3a 0x246c1c68978894b) (w 0x114c6fa8f310146 0x15dc2ce805509c2 0xb2427c85130a32 0x25045ad8c22871b)))) (q (q (q (w 0x271c29d88c5107e 0x14c03c8c290b22 0x145c2bb88a70592 0x138629988da80a7) (w 0x4cc4d844ff9212 0x13fc13083df11da 0x232c3ee89590686 0x25bc4e189c70a76)) (q (w 0x14c7978ab1060a 0x145c2af85770592 0x229c7f6838d1d7e 0x103c7df84f90cb6) (w 0x229c3cf85d7071a 0x1e6c7f684a50f3a 0x1cc27c865b0f26 0x3e6c212405381ea))) (q (q (w 0x253a099c4f90cb6 0x20dc44787dd0be6 0x14ec3b881691196 0x40141c089312096) (w 0x10961c586bf1fda 0x25641a183e70651 0x22fc46587df0fba 0x23da1f3d05d1362)) (q (w 0x252c48a89630b0e 0x25bc80283e71376 0x29c0f784251532 0xe2c54f8639087e) (w 0x3c43848e3d1d96 0x3c0409980cb006e 0x11cc28b80b10aee 0xe342078ebf1d4e))))) (q (q (q (q (w 0x1e7445382c90f3e 0x1e4c3cd8fed094a 0x3d403984f90cb6 0xae43c840f180a6) (w 0x3c4383855b1e06 0x229c32d879f00a6 0x28fc252807301ea 0x1f12029c07309f2)) (q (w 0x1ce6d080530b9e 0x157c2ae81ed1485 0x3c61d68f010b3a 0x1eba07ac3630669) (w 0xce2039c07301e2 0x7b413584dd0ad6 0x144c780859d0abe 0x1cc37980370f1e))) (q (q (w 0x13e42eb85d90b9e 0x4ce02987c481e3 0x3c0401b80cd1a65 0x14c5a98707077e) (w 0x15ba0f6c3ad01e2 0x1c1c1df81ed14aa 0x14c09984f916a6 0x183471a413381e2)) (q (w 0x33401b81ed8a46 0x15bc0f7c56d1492 0xefc27c81330b3e 0x7bc53e413381e2) (w 0x7be1df84f90b2a 0x185c1de87070bcd 0x7bc099438d877e 0x182c0d9413381e2)))) (q (q (q (w 0x1cdc11484628367 0x12cc31c81ad04e6 0x3406785750956 0xdc27c8f011f36) (w 0x15b452481ec819f 0xf0401b81b3019e 0xe3409986f30f22 0x33e27c80f1077e)) (q (w 0x176464381a70d21 0x1e2a078c0cf0bae 0x4ce1df908f09d6 0x1bcc2e08c070405) (w 0x176407883d12046 0x33c27581330bae 0x14c83d40cf89f2 0x40a448b8c1281e3))) (q (q (w 0x33c029867100e6 0x3340e940738bae 0x182c3cc80370782 0x1cc1df84f90016) (w 0x13e45248d308267 0x295475341a780e6 0x69c2cf8b530e0e 0x1cc1df84f90266)) (q (w 0x1c1c1d1413380a6 0x386c0068597033a 0x15b452480cd183e 0x13e4099859514fa) (w 0x14c3388073077e 0x2bf435f4133819e 0x13e409981d909d6 0x14c73d8073019e)))))))) (q (q (q (q (q (q (q (w 0xddc39240738236 0x46e13e8638819f 0x26c2099c2db1281 0x69e4e1898315ce) (w 0x8aa0f6c0531f3d 0x72e13883f10396 0x17ea0f7c64b1305 0x1e8438390251afa)) (q (w 0x13ac7d78ecb0f22 0x7b42ca8a7d0ada 0x1ce078807309f2 0x3a9a101c7390d01) (w 0x3e147f3427d8196 0xcd21c6c8b11506 0xe8e01b81f714a6 0x9cc0f282270e6d))) (q (q (w 0xcc452b877a877f 0xf9e36589be8663 0x792212c6451305 0x271a231c27302f6) (w 0x3f6a239c1ed0f2e 0xe24013845f0746 0x1a9c71f90928747 0x2b5c1a98ee70506)) (q (w 0x22047c683e91426 0x22c445b8a83106a 0xb7449a86450e96 0x145216ec75313ea) (w 0x3c4416383230136 0x12dc5108c8b057e 0xb721f4c617077a 0x14142a583a3040a)))) (q (q (q (w 0x1e5c06385e500e6 0x15b406683e908e6 0x3c40f6859514fa 0x3b9a16ec4f900a6) (w 0x259c48f8efd150a 0x1cc49a82dd1312 0x165435a42dd88e6 0xb7429a89868747)) (q (w 0xb748048c3685bb 0x2dba16ec1ed0f42 0xe8c7e583e98e1e 0x16542b68a7d00e6) (w 0x7b416e84f901e2 0x354a16ec1ed0f42 0x1d4c36586a51eea 0x1e844ee43a38bfe))) (q (q (w 0x275c4e789e30746 0x1cc02982dd1316 0x16542b684550f2e 0x1e9427c80f103da) (w 0xbdc160407383da 0x167c35c8d6c85bb 0x15bc66e8d728747 0x298c324445f89f2)) (q (w 0x38b2239c70308da 0x1ca438284730746 0x1fba1d1c0f100e6 0xe8c0398e29211e) (w 0x3c40f684f90b2a 0x119c26f8a7d1a5e 0x1cc2ca8a190ada 0x1e8407881ed09f2))))) (q (q (q (q (w 0x197c0ee407383da 0x25046f380a481e3 0x7b62148408814b 0x32da1d1c1650e89) (w 0x80c341405380a6 0x10261898b9e8407 0x14a239cebf1909 0x27c68744a59d46)) (q (w 0x11443d280e9028a 0xcc26984b30bf6 0x1afc2528b5503b2 0x173c53e87970ada) (w 0x1cc27c80530b2a 0x129627b8ef680e7 0x25ba052c0a5124d 0x23b4485837710f2))) (q (q (w 0x382a26ec9c31362 0x177c03944df8026 0x1654714800d09f2 0x1ce03980530b9e) (w 0x29f403980491a1d 0x4282039c0530b9e 0x336a27fc3010026 0x92419a45158786)) (q (w 0x68400981de8a77 0x15766cf8a708ab7 0x3c0a2afc2011a49 0x4c053456b8346) (w 0x165e786874a8b0f 0x173e39882410d35 0x14e03987a100a5 0x2652039c65f041d)))) (q (q (q (w 0x25ba107cc5100a6 0x27122ebc94105ae 0x17664e181ef83de 0x270c2f3cc051215) (w 0x18340ce822c8be7 0x19260d18f5a8c8b 0x22aa16ec08705b9 0xbb4485464b8c1a)) (q (w 0x2f4195468192de 0x1a1e5ec8cf88d07 0x3db2345c1f50d39 0x5840d646919ec2) (w 0xd2c837834c835b 0xd360ce8d968697 0x402a35ac0cd1d4d 0x244c8664705859e))) (q (q (w 0x14e0298fd68e63 0x1324131883110c9 0x21bc56082ae8e73 0x1d4e355884a8e83) (w 0x19267a5864916b9 0x1dc635386a90fd1 0x1a467b683c30d21 0x14e107879d00a5)) (q (w 0x29dc76e420f8f86 0x1e2e4eb897320ca 0x27144b787d920c9 0x18743c58b0111a6) (w 0x323c5c9c91282 0x27a43bd82271d7a 0x1e3e2078413146e 0x367c3c781ef0f15)))))) (q (q (q (q (q (w 0x3d746438f711a1e 0x165427c85b700a6 0x83c4e385d10b9a 0x29444e3420f9386) (w 0xb5c59e420f841e 0x83c7eb478f8eb2 0x1e6602989c8841f 0x14c4f885b70f15)) (q (w 0x251c752878e8f17 0x1e2c4f089d512ea 0x83c4f885b700a6 0x271c4f787b1138a) (w 0x40c158420f938a 0xcc481f4103820a 0x3ac0198035146e 0x32145aa84851d7e))) (q (q (w 0x1f0c2cf80531d46 0x1ec465b433180a6 0x167c2b68ad30662 0x83e4e3820f09f2) (w 0x3582198c83f0421 0x20fc3ee82931b0e 0x357c10888cb106e 0xf623c5c353072a)) (q (w 0x1e3e1a982611b22 0x1ebe5be8abb218d 0x23e441f885517c1 0x9a3f7c93300ee) (w 0xa8c6fd8071044e 0x90412283349077 0x3bfc057484b84f2 0x3422427c0710622)))) (q (q (q (w 0x13d465f485f89f6 0x2ebc4e348798fd2 0x22a60048090911f 0x66c0f04435886a) (w 0x236e04888b582ee 0xc421a4909801a 0x9a21ac1b5006a 0x4fc245837318ae)) (q (w 0x4c5e88451089e 0x2a7c1f8490d8626 0xd4018826d03c6 0xfc415e81b49227) (w 0x78a0dac91303c6 0x9a489c1a104da 0x113c2458373164a 0x2f44214806b08a2))) (q (q (w 0x20c091813b001a 0x197c18980131d6a 0x41d455280908107 0x114403780630962) (w 0x20c01b842b121a 0xc4c009865f1226 0x9c13881b48107 0x6d6818840d06e6)) (q (w 0xdc048826d213d 0x40c40da844f084e 0x18c035809911b6 0x26604183130026) (w 0x78c0bb819f0869 0xc4c009826d19f2 0x3fda0cfc90d0106 0x1c042824302f6))))) (q (q (q (q (w 0x109c256890908a6 0x4fc54c819f006e 0x4c04c8bd1121a 0x314a04cc0830626) (w 0x90c0bd802709ae 0x21c00980331c16 0x2f440358e5b0106 0x67e18980990276)) (q (w 0x396c0cf800b1d21 0x4c04c80330276 0x199c7eb40838106 0x14c03340838106) (w 0x383c24883e480cf 0x20c0378a030a32 0x4fc5e840838626 0x177402985e08133))) (q (q (w 0x2b240378c52833f 0x20c00983130156 0x4c34381e28107 0x2ea467c41b58626) (w 0x20c13b83131ee6 0x110c0e542438026 0x90c1138219044a 0x3dcc67c80370276)) (q (w 0x4c189891304ee 0x90e092819e8397 0x1a3a136c61d2159 0x103630482718cba) (w 0x34ec21ac4130a39 0x110e6a2806f0ef2 0x26c2172c35305c9 0x113e4ca89a50af2)))) (q (q (q (w 0x13f43968ce91a7d 0x12b628c84530e86 0x269a258ceb1004d 0x2b722eec7590eb6) (w 0x24944b6893f072a 0x1a1e83683ce8bc3 0x21ac1ca856111a5 0xd7606d835c8ac3)) (q (w 0x1a3e6998e95066d 0x1cb66f48ee91af1 0x236e4bc857f12d1 0x25aa273c4e71715) (w 0x2652484c93d072a 0x170c484490d8afe 0x1caa48ac7810efe 0x3632395cca3144e))) (q (q (w 0x246e19d8335023e 0x139a496c6a3174d 0x26c2498d05900a6 0x164463649358f66) (w 0x25161fb8acc927b 0x25124a5c53311d1 0x12d412149458c16 0x22ac023866e92a3)) (q (w 0x19be32a8ab0808f 0x24fc4758ae112ad 0x3c1401b495d92da 0x262e0d4863492f3) (w 0x16ca4c6cc0f17e5 0x316c49a49b78042 0x27d602989a49377 0x12442d94a079392))))))) (q (q (q (q (q (q (w 0x286670e8ab6942b 0x12441fc8c17004d 0xfe627b80fb0c1e 0x30ea511ca870e95) (w 0x169c5cb4a259b4a 0x1f3c301886e9487 0x22c6f68a6694a3 0x198c3e04a55824a)) (q (w 0xc3c42d4a578e9e 0x13c4302886e94b7 0x29762d485168c0b 0x29a533c4d71811) (w 0x34e2538c06d0282 0xa0c1724a778cc2 0x1142172c3950596 0x77a542c4db0cca))) (q (q (w 0xb8c1084a87842e 0x1f1c3f0818c9517 0x14d403d807d1a7a 0x180430f818b0fb6) (w 0x1cf415982af021e 0x22dc44086470c36 0x22bc50f818f05b6 0x43e3af8c9c80fb)) (q (w 0x6363548359174d 0x381a1accc3d2119 0x34c018811f0402 0x1a403886b71a56) (w 0x346475882a31076 0x381a323c36b061e 0x399403887e19e4a 0xdac15082a3115a)))) (q (q (q (w 0x31b40098e58915b 0x3e040138491091a 0x39940ae82190402 0x154c058833b20da) (w 0xa8c03582a10f52 0x2344436836b0622 0x350c09a844e954b 0x113e3d4836b0622)) (q (w 0x2a92293c5271321 0x113c293c5270eb6 0x1ea427387931886 0xc441b58d43026a) (w 0x34a227c7a91362 0xdac703833b0776 0x375416e80d2954b 0xcdc1c58786955f))) (q (q (w 0x119434c86c9155e 0x8043078a1b1f02 0x310c2278e650202 0x57400687a90f26) (w 0x18c5528219004e 0x1ac1508d43026a 0x27241b583110546 0x1e4c4e4444f8f26)) (q (w 0x1f861b587e0954b 0x41b4557c3cf066d 0x149c5524ab781a6 0x15dc3d484e71886) (w 0xc41008a1b1cc6 0x1eac3c9844f156e 0x1f84150815d0432 0x1ac6a1813500c6))))) (q (q (q (q (w 0x26c41b583110546 0x1d6c48445278f52 0x1b24293877f0f0e 0x286c232860f0d32) (w 0x310c55b80310402 0x1eac3c9844f154a 0x3410c80270f52 0x4d403587e102ba)) (q (w 0xa8c03182a11a86 0x374a031c36b0622 0x17207cc02101f2 0x1d46e9444f8b3e) (w 0x1cc40ae821901f2 0x1d1430587fa80eb 0xa9c00682f90a1a 0x7d410c81f10542))) (q (q (w 0x3c2c03a8b730d82 0x1eac031836b089e 0x1fea03ac7a70f26 0xbe427c8745183e) (w 0x874360883b0fc2 0xdac01280210d72 0x398c3d387930f56 0x124c4f440f980ea)) (q (w 0x1472286c5130a2e 0x18d47058def1bbe 0x14343a184fb09f2 0xf3c7bc80351f26) (w 0xbe46fa874d1236 0x263a293c33b023e 0x27844ed89d31136 0x37bc2498da08d83)))) (q (q (q (w 0x47c29382a31076 0x1ea41b58e070676 0x398c3d387930f56 0x286a293c0f900ea) (w 0x5845e08dd300e2 0x394a398c36b0492 0x1f8650d86b700e2 0x1d345588c5d0ff5)) (q (w 0x191c3a184fb115a 0x1b0c2498da10a26 0x1e9c3c987ab0fc2 0x1d3422947e19cc6) (w 0x36843238015115a 0x191e0318493091e 0x1b0c03881fd1ba5 0x1cc43f08647004e))) (q (q (w 0x398c3d3836b0a4e 0x26a203ac0f900ea 0x3e3a07cc75b0da6 0x1d603a87a900c6) (w 0x23b2293c53311e1 0x13bc2a946478faa 0x1f7432389070e63 0x39dc46888d910da)) (q (w 0x14cc47946478eb2 0x1a744d885270c8e 0x15dc1e7803508e2 0x145c48d80b10192) (w 0x9411382190b32 0xa8c6e9830f05f2 0x1c27e80691642 0x3266218f8f0012)))))) (q (q (q (q (q (w 0x2a3c0248b991ba5 0x86603a800706d6 0x367c83e85a3190d 0x17427c844f1492) (w 0x1d400480070f26 0x149e29988f8889f 0x8641c580c9137a 0x1eac031836b1a0a)) (q (w 0x1e4c22780750f4e 0xbe415140638f52 0x1e1c07c878280eb 0x3e601a83ce8193) (w 0x866263857b1ae1 0x8fe3bf823f0f05 0xda1b5c859117d 0x131e1e183c50ad6))) (q (q (w 0x15ae4bd805312d5 0x29722d1cf011c1d 0x247af464780de 0x1f560098a848f0f) (w 0x29d4458886d0ce9 0x85c13d4675915e 0x1d3c7988c3c8fc3 0x22b61818d7a9137)) (q (w 0x25c44a18ae111dd 0x182464a490792b6 0x250e2158c2c9213 0x256e4ce857f1355) (w 0x263e4d0857f135d 0x26ae0d186591211 0x77a204c1430811 0x30c2b94a49974a)))) (q (q (q (w 0x2a160bb885e8187 0xf9427b84930a35 0x12c21f2c3070546 0x12c61838c3906e6) (w 0x9a2552cdbb1349 0x1a40bb800d09f6 0x2ade18382a30542 0x3d2a55dc76b138d)) (q (w 0x28fc35f4abd8b0a 0x2b0432c8d589583 0xf94037829f002e 0x3430584fb03da) (w 0x12c42498489060e 0x13f428d43e5956e 0x9dc0ee406980d2 0x3b044dc41dd8cb2))) (q (q (w 0x18ec32f842f1fa2 0x1afc3448ecf0c6a 0x1834735816703ba 0xf94005819d02ee) (w 0x1a42478307156e 0x7762588493092a 0x144a1f2c6cd13b9 0xa840bb800d09f6)) (q (w 0x125403481dd06ea 0x1a618384b10926 0x77631a822d0e21 0x59a183c3ab0669) (w 0x89c3634375833a 0x5fe113817e89fb 0x23c2344c3770e45 0x145a366c8f90d9a))))) (q (q (q (q (w 0x17ea4dcc0710b56 0x14e44794ab7822e 0x10a4207844a9583 0x5d454390809593) (w 0x2b363008c7e950f 0x255e49f8c1912ad 0x2b7e2bd8d151739 0x2b86373839d0f01)) (q (w 0x3b1a57ec1fd0675 0xbe470080310246 0x2c767d888c0961f 0x247a590c5a10119) (w 0x2cae46e89250a8a 0x35ea5a0c6d31bb9 0x47c1e74b538632 0x154a5abc33b066a))) (q (q (w 0xd41e6435d86ba 0x3ec28b4b698066 0xee46ca4b6b80da 0x2dfe248851896df) (w 0x11c24cfc99f10d5 0x2e1e34d86a10912 0x2e2634d84b70d3d 0xcc07c4b8b8e86)) (q (w 0x2e5e68a876881f3 0x45e08c8117058d 0x2bdc67484bb0e21 0x19843e04711800e) (w 0x183462e4b9f8e9e 0x439c39b4ba58016 0x9bc85080f10882 0x196431c8f05006e)))) (q (q (q (w 0x60c0f040f18346 0x3c479c8017077e 0x307c3068639010a 0x29940918e8b14be) (w 0x2160d186591706 0x25ea078c4b91719 0x216a3f7c9bd0fde 0x1ecc1a087ef0632)) (q (w 0x25ec5138a5b1266 0x175401b47ef8f6a 0x193e3278c748bab 0x16c22e9c5d30ba9) (w 0x331a2d8c0530f2e 0x126c64645d580d6 0x296e2e18d0c944f 0xcd20bec17d04f5))) (q (q (w 0x5f61f8817d042e 0x311c82e83431c05 0xa8a5c6c96f12b2 0x2240064ba9861e) (w 0x2ebe6728c1e8113 0x2682550caa11361 0x170c4e448fd91fa 0x302c00381ae9793)) (q (w 0x3c825ebc2c1057e 0xf8c48e4bd988b2 0x1d5410c42d585aa 0x1ab41aa8d548433) (w 0x9c63a1827087c7 0x154a5edc7610efd 0x1edc4d8436b86d6 0x1e2e16f878a97bf))))))))) (q (q (q (q (q (q (q (q (w 0x17744ed875f135d 0x26be3af89a48bbb 0x269a3afc75f1381 0x27023afc75f135e) (w 0x15a63af80530ad2 0x167c27c90430a25 0x245c333890a8ebf 0x337404d87450e9e)) (q (w 0x167c27c85131ee2 0x2e824d3cc85089e 0x1d3c7ca81d90d46 0x269c13089bf0c86) (w 0x321466e875f0136 0x167c27c85131ee2 0x26e22787a90f32 0x1d3c0568449122d))) (q (q (w 0x3eca4d3c3050e8a 0x16dc46088d310fe 0x1fec5f384eb0ada 0x5243af809b134e) (w 0x3dc406380cd19ba 0x14c2b48513190a 0x1eac22784f90f4e 0x270c3cc87a90b3e)) (q (w 0x1eac4b789c10f4e 0xa7c1bf409b88e6 0x36821bfc0f7044a 0x1f7426e409b8136) (w 0x2802239c8d9089f 0x26c629475f861e 0x29ec046409b8f52 0x26c0298734934f)))) (q (q (q (w 0x24019827c8e6b 0x1edc39a427d8a02 0x187475b89588a03 0x1744e389c912de) (w 0x140404d8fed00a6 0x1743d9887a8a03 0x1764d3850100a6 0x32cc1bc821f0305)) (q (w 0x14043da805c8e6b 0xc646bd808c80bb 0x46c767405d80ba 0x15c208dc0350342) (w 0x165466e84eb063a 0x249a18ecd0f1d46 0x2d6c28c80550e5a 0x2ddc2da86a31bbe))) (q (q (w 0x3de414d842d001a 0x10b602984f9006e 0xcc21790230f0d 0x18cc0ce81cd085a) (w 0x73616484f90c6a 0x15dc3d787ef12c9 0x2ebc0e98ebf0a26 0x32c13e85b7024e)) (q (w 0x271c53d84f90ad2 0x35ec18a87c10606 0x307c306809b00a6 0x231441f80a48197) (w 0x15dc66e868f218e 0x1572052c5130a32 0x29427584150b3a 0x182c60f80cb079e))))) (q (q (q (q (w 0xc744e387c1039a 0x2d4c27c80530ad2 0xc0c18a809b14f6 0x46c02e865d1af6) (w 0x33747b7411b8cba 0x13e46878ea30b2a 0x95421f8a48839b 0x9bc51483c9014a)) (q (w 0x7344e387c1182a 0x6840398ecf183e 0x13e404d8053006a 0xc0c18a8a7b16a6) (w 0x46c02e865d1af6 0xdc0e680ca814b 0x1f02065ca7b16a6 0x73c22884d309aa))) (q (q (w 0x3e1a0e6c42b0c72 0x46c05281cd0196 0xc5404d865d00a6 0x172052c05d1af6) (w 0x1bd4065411b9f0e 0x165487040cb8dee 0x1f040e6cd0f1d46 0xc54052811b0196)) (q (w 0x26c0298a7b1af6 0x24da052c05d16a6 0xb5446f891905c2 0x197418187348197) (w 0x73e52f86388237 0x43ca12ac09b138d 0x1e6213eccd51ff2 0x28b403d896f1686)))) (q (q (q (w 0xc6447683151fda 0xc0c4a0830f124e 0xc3c0e6809b0e9e 0x73602e874f0632) (w 0x260c50c8b311399 0x3fb47d486c11d4a 0x3a8c4d8825505ab 0x199c0ec80530136)) (q (w 0x26c35f81cd0c7a 0x26f202ec0a500ba 0x1ecc02e41cd9952 0x7360e689b284ab) (w 0x27a218ec06f1aa1 0x144c28b8f710826 0x19b21e4c4f91e02 0x49c4fe442d80ba))) (q (q (w 0x8441a98bcc8a03 0x15c655582928abb 0xae014802b0dd1 0x267a2dac37d0545) (w 0x29d406446c18eb6 0xcc46f540c98716 0x2fbc6ef86988663 0x1bc1db46e989d6)) (q (w 0x1bde00c8cd8876f 0x1fd2396c84f004d 0x1bfc562423d847a 0x50c2fd4735806e) (w 0x206460889628f0f 0x1cd638087348f5f 0x33ca3f7caf50f81 0xb6449b481999f6)))))) (q (q (q (q (q (w 0xb6660088e31202 0x21ee4c0853311c9 0x24665738b0712cd 0x3a607980e915f9) (w 0x3ce3bf90912091 0x2a7a49bc8db12d5 0x1c0484963878a 0x22e003808a8123)) (q (w 0x34a003c00701a5 0xe400640098012 0x13e027800c8073 0x32024c0490019) (w 0x144006404b8096 0x2fe05f800c80a3 0x2c42006c0c50019 0x13e42d140c58dfa))) (q (q (w 0x168e51d903881a7 0x173a219cbb50865 0x1d745704247848e 0x259e1458cf48b9f) (w 0xfa2216c42d00cd 0x2c4a243e98242 0x1e3e16f878e928b 0x28723dec7650f79)) (q (w 0x1df458e496b8c82 0x267e39e8d469303 0x19d24d3c77d1fe1 0xb2c19846758eb2) (w 0x26be42f87448663 0x183481849bd8352 0xe5c3c049cd8c16 0x2de24f4c6db13b7)))) (q (q (q (w 0x1b9c4ed4a018732 0x276e3ae89588dcf 0x2a4250ec30314ad 0xcfc5d34a298b92) (w 0x2926091808a945b 0xfbc0a487a91605 0x213c5968087004e 0x351400c80ab044a)) (q (w 0x229c5a9806f076e 0x4b41ee4a9185f2 0x164437b412d8726 0x206630488189557) (w 0x1e0a562c305114d 0x2a2a570c5c70732 0xa0c0884a8b872a 0x3a2c15f4b1185a2))) (q (q (w 0x2ab43728d92963b 0x2ab624884148dcb 0x2cc6026811d0011 0x2cc6598811d000d) (w 0xbcc1d38aa7142e 0x1ed47f641c98392 0x23b417889c5142f 0x23b4175896f1216)) (q (w 0x28644d84b439216 0x1ecc50cc9c90ec2 0x26fc7d48fed0f36 0x216c02f81471306) (w 0x242c4b782ed138a 0x2dde4e382c91fda 0x249c17387b51389 0x2de65bb8fed1216))))) (q (q (q (q (w 0x393a50bca1716ed 0x15dc77189c9039a 0xafc28e838b0766 0xdc41b98e470826) (w 0xedc6a1806f067e 0x14ac2988983132a 0x242c16d89410a6a 0x271c5bc8a17138a)) (q (w 0x7361648b4316ee 0x1ee41f08d4313d5 0x2de47f68b430592 0x32ba1d9cb77142e) (w 0x6a4829860b1286 0x29fc59782bf006e 0x7345b38a5f0766 0x285c4e282db1282))) (q (q (w 0x2d0c5bb890b16f2 0x26c20e6cfed0592 0x1aa43f343b38af6 0x297c39b4a179382) (w 0x2dde3dc8bfe9687 0x25bc17288bb0e9d 0x76402a89270f6a 0x13e428985171c1e)) (q (w 0x2ffc35185771d92 0x22ee02989c911da 0x18f450cca191305 0x1d3c02f879b0f66) (w 0x2ffc42d89bf1f52 0xcc25bcc9c510b7 0x2ebe4b789411d52 0xc5c1888927149e)))) (q (q (q (w 0x2ffc4a08b79031e 0x293e48589c5137e 0x216a5bcc30510b5 0x1d1c5bc8a4f0632) (w 0x293e3da8bfe90b7 0x25ba5bcc5331361 0x2ffc7568bcd8f6a 0x2ffc3318f2c97cf)) (q (w 0x20fc45188ba97d3 0x25041cd8c1911a6 0x2f9c2bd89a517d2 0x2ffa451c5e51f2a) (w 0x228c4e448bb8f36 0x17941a248a39176 0x2ffc3cd88a30522 0x22ee42d88ec9147))) (q (q (w 0x1cda2a1c5431305 0x91485080730882 0x2994091803714be 0x68c78286571706) (w 0x27141808d1a8883 0x2ffc2208be78606 0x13542284be98d46 0x414c01b801517df)) (q (w 0x297c31c8c070356 0x2ffc32b8af717d2 0x195c69c8b788c73 0x21c00a88ed17fe) (w 0x414a31ccbe90c72 0x3a9a5f9c08707a2 0x2de25fac13509f2 0x14e44e28c018f66))))))) (q (q (q (q (q (q (w 0x10ac2148bf311da 0x18e65ff86570c72 0x2ffc47687b31911 0x32da5f9c8ed16f2) (w 0x15dc5c64c05958a 0xeec4e482570bf6 0x258c39b8501027a 0x1614318862f153e)) (q (w 0x195c35182c10586 0x136c31c8be9039a 0x258e3b28bff180a 0x27044ac86770389) (w 0x431c72788bf0fbe 0xf142fd89c90aee 0x249c1a9813d024e 0xda33bc38b12de))) (q (q (w 0x19da3efca5f1d8a 0x195c35187df0776 0x32d233bcbff09b6 0x2a7442983470c0a) (w 0x8441428d85106e 0x25646238b8d0d4e 0x18164b783531382 0x8843028bb50671)) (q (w 0x9e44e48fa3042e 0xdc39b87a104ae 0xb1c01c81ab0c62 0xbf4493867716f6) (w 0x301426d896305ee 0x2ffc32b86a317e6 0x1d945f481cd1216 0x73a3efc9830c72)))) (q (q (q (w 0xda0e7c2b90776 0x73c16381ab0866 0xb020e7c65715ee 0x2d820e7c1cf1eae) (w 0xf147e7496394be 0x195c2c2867712c6 0x2e3233bcbe917fe 0x15dc1f989c904ae)) (q (w 0x2fc2fd80270f42 0x217c209906b0242 0x1144051852b132a 0x27bc26d813d0896) (w 0x6ac1c089c5006e 0xb0416382fd060a 0x2fa40e686a30cee 0x73c32b8af70eca))) (q (q (w 0x22aa05fcbff0c72 0x2fa405f827505ee 0x2fe5ff865715ee 0x2ffc33789c51a36) (w 0x2bdc1dd8432839f 0x26c217ecbff0cae 0x2ffc53b89591146 0x34e42a389b08703)) (q (w 0x249c17e8381138a 0x23b45ff8657039e 0x2fe5f480bf002a 0x2fc52f8567006d) (w 0x2ffc4c186570fbe 0x136c5648c7c817f 0x14c44d88bff0cae 0xc1462d41cf938a))))) (q (q (q (q (w 0xd144ac83bb0582 0x73c33787b31362 0x10a460385c10de6 0x2ffc32b80bf0c16) (w 0x2fe4c1863917d2 0x195c562801508a1 0x260c26a842b17d2 0x2a920e7cbff017e)) (q (w 0x43a419d838b201e 0x85e13c8221042e 0xbf629c82f711d9 0xf3430282c1124e) (w 0xe40e6890b042e 0x3e8c3b289c904ae 0x145c6e28926842f 0x26544769095076e))) (q (q (w 0x2344541852b0a72 0x9e47d1821f042e 0x32dc3dc87a112de 0x1d0c39b81cf138a) (w 0x10ac26a8af9180e 0xcc01a86f51286 0x195c5f48639017e 0x2fe5ff86a31306)) (q (w 0x24d20e7c5351389 0x85e5ff80bf0a5e 0xe0625c84b30ad9 0x73a1f9c6a71381) (w 0x270205fc0bf042e 0x2ddc4f742178dc6 0xfcc5008a168a8f 0x25bc3a88ea9152a)))) (q (q (q (w 0x2f8c10b80bf0a8e 0x85e2a380bf1d52 0x15422b3d0091349 0x27043eb89a517b2) (w 0x1d9c4938f172012 0xf741ed8f5904ca 0x17244ca88ed026e 0x1c5c50b852b0a72)) (q (w 0x1d4429889b117fe 0x234c468886d107e 0x1f3441788110fca 0x23643ee83f31c46) (w 0x3aa44a082d7042e 0x9962a3896f017e 0x6dc01b826b1095 0xa340c381971e0a))) (q (q (w 0x40c4ac833f056a 0xf7461d83d902aa 0x136c39b8257025a 0x14c44d886150d46) (w 0x1f64832863d107e 0x20443f2881d11a6 0x1f741f98e230f9a 0x250416b821711b2)) (q (w 0x151c4b780bf1d52 0x2ffc13280ff14be 0x2f543188e868207 0x249c39b890b061a) (w 0xf747ac825704b2 0x204435188ed026e 0xb5c1f98e230f9a 0x151c4b780bf1282)))))) (q (q (q (q (q (w 0x14c44d88bff09b6 0x260c08185390052 0x1f74832863d0a6a 0x85c46988d90fb2) (w 0x2fc754896f1282 0x38c42b41038a8e 0xd5c5f18e4f11b2 0x2b748048926842f)) (q (w 0x21ac6dd8521134a 0x2154428883f14ea 0x1b2439b825701c2 0x23b42958995042e) (w 0x18f44c184db0a72 0x40c72290650a6a 0x2ffc35187511d52 0x25bc05f894105ae))) (q (q (w 0x38629889b10a8e 0x2ffc081c7a11361 0x38629880e11392 0x2ffc070879b1389) (w 0xc4420c892684b3 0x19545a9874f1216 0x2fc3da896f1282 0x1ecc4d882591392)) (q (w 0x316c07089c517fe 0x3844e287b31362 0x14fc4c140bf97fe 0x96605f89be81c3) (w 0x2702132c5831779 0x9641f98a170dbe 0xad684a80aa84d7 0x27121edc0bf10b5)))) (q (q (q (w 0x22ea20cc547149e 0x281a29bc0bf0a6e 0x36e229fc5bd0b72 0xbdc6a145479d52) (w 0x73e29b81ce8b83 0x3b8c29bca031c1d 0x1bc77f84631aa2 0x23b44938e5b0026)) (q (w 0x73417782e30cca 0x2ffc3b2874b0592 0x10644b781cf1306 0xc342318f368b93) (w 0x12ec38a460580de 0x9c75483bf09fe 0x2f44095814115e2 0x10644b78259017e))) (q (q (w 0x2f5400984db0efa 0xefe5ff81cf1306 0x393c10b819110f1 0x25047548baf0b1e) (w 0x25bc12c8fa907e6 0x270435480bf1f06 0x85e20c8ff9124e 0x9c0cd82731d0d)) (q (w 0xc041df806d212a 0x104c3028ff9042e 0x10640098453081e 0x136c2f289c10a0a) (w 0x85e0e7898317fe 0x2fc786863d1a36 0xefe3a38cb70e92 0x17ec39b81410705))))) (q (q (q (q (w 0x306c209850b0976 0x4c5ea8d3f1c16 0x32dc29c84db11da 0x2ffc35183bf09f6) (w 0x18f43a381cf1306 0xe0e2e480bf1e1a 0xfdc13a90530155 0x22d426d8bd508a6)) (q (w 0x250449380ab8026 0x2ffc16482d705c6 0x73c4c1841912de 0xb8e1c18c7c85af) (w 0x13e453e82171a59 0x15dc2c185fb134a 0xd5c71d876d132a 0x16fc4d884db0b6e))) (q (q (w 0x1b9c4588a83172a 0x1d4417188af14ea 0xfcc12c89c10d52 0x260c5ff841912de) (w 0x1a143104217839e 0x285c68e88250942 0x2cdc1cc82170fca 0x3e0c3548dbf172a)) (q (w 0x2fc7d483f31382 0x22dc44088b1110e 0xb8c4578a750dce 0x96420c896f0ea2) (w 0xe0e1cc8bba842f 0x39b41c19087142d 0x1b9c4588a8307e6 0x1d4417188af14ea)))) (q (q (q (w 0xe0e12c841912de 0x85c17782d711d9 0xe0c4d8841912de 0x15b4510844a842f) (w 0x2cf430c85b7083a 0xf7c12b87370d92 0x160c07189a509f2 0x38ec3b689950aee)) (q (w 0x9647d486a306ae 0x2a0c3a8841912de 0x1f7445b88811162 0x26c426d82e31172) (w 0x73c4c18bff0706 0x85c7868765039a 0x1b246de40e3817e 0xe640838be307ba))) (q (q (w 0x3c3407186e504d6 0x1d9410b890b039a 0x96405f8fa90d46 0x22043a8841912de) (w 0x1f744578a75116e 0x26c426d82e31172 0x73c4c18bff0706 0x2b846e1826a81c7)) (q (w 0x199437289a51216 0x29d4071863d00ce 0x22dc4578a831102 0x2ffc3a882e31162) (w 0x260c12c80bf1f52 0x10644b78747039e 0x38e186831c817f 0x2fc4e487a117fd)))))))) (q (q (q (q (q (q (w 0x14c408140bf93de 0x27146008bfe8207 0xf6c4764107817e 0x41e05f89c5020e) (w 0x7367d48a19137d 0x13bc56f867b1a95 0x23346ee41cf8af6 0x3dec5bd4217960e)) (q (w 0x7f451e8f57006e 0x1d146b1885f1d0a 0x40844fb42598c12 0xb5e0288af284d7) (w 0x333a171c57f1045 0x160c3f443838dae 0xf6e3ce89c8877f 0x1cda075c0eb1661))) (q (q (w 0x2cf21f9c1b11d72 0x10663ad86d90b8a 0x2442225cf870269 0x15aa250c0610002) (w 0x1a3a2b5c5b90b7a 0x35d443345bd99ba 0x2fc22dfcae10fe2 0x197c1bc45c98612)) (q (w 0xd40cc89f686f3 0x18160668a4a8333 0x15bc2b984b5006d 0x1bea302c60520da) (w 0x15cc6a480371d12 0x177c834900f16de 0x18862b284f90e8a 0x27444ef86cb13b1)))) (q (q (q (w 0x270432d83e68c73 0x1b2c4c343e79386 0x1b2c4e04677930a 0xc7233dc9c3137e) (w 0x1bba18ec311109e 0xf9c4c1861d0f3a 0xb3c1418e1287cf 0x188c22542cf89de)) (q (w 0x203405d85568897 0x4ba2abc7eb17b2 0x1462097c5450f9a 0xc5c3a74545955a) (w 0x1b5e3528b9a8d0b 0x38cc36fc6ef10f5 0xb3c47546e387ce 0x1b9649f89a3124a))) (q (q (w 0x31b45a986f7123d 0x1a942dc81cf0506 0x14bc4c3893912fe 0x187437180530ad2) (w 0x26c436f89c30cf6 0x1b7e30e8793138e 0x1b8e4e387930c39 0x6a43a2885f1f1d)) (q (w 0x1bee56286c90c6a 0x18be163862f06b1 0x1bec317889b0485 0xf9c56280150f22) (w 0x90e33d86df0d92 0xdc78182b9114d 0xf9c12183c3078a 0x327c4e486df0cf6))))) (q (q (q (q (w 0x31cc61d88de8487 0x232c41f87dd12ba 0x25646158343118a 0x155a1e2c26107a6) (w 0x13bc12f8a47051e 0xd6420e852484bf 0x97c1c587910b6e 0x21643ee812d0262)) (q (w 0x22fc465883f109a 0x2cd4277807b118a 0x268c47586d10d9e 0x14c36489b5127e) (w 0xa3456d8a0e825b 0x73c22d87dd051e 0x13bc2dc8adf1196 0x1b4436786a5166a))) (q (q (w 0x14c29988f111d2 0x97e29988de8263 0xf14192812d0262 0x1b8c36f83e70ad2) (w 0x252a096c9c304c2 0x544d8812d0af6 0x14c1e986e305b2 0x2702096c2430c3a)) (q (w 0x26946258773039e 0x1b7c2c886e30ad2 0x1874029812d0cf6 0x1b8c3b28fed0486) (w 0xa0c0e7412d9362 0x4b6096890a8263 0x1d943e08af50a4d 0x73c3cf896e839f)))) (q (q (q (w 0x4b436f867b193e 0x1e7c4b641cf8dc6 0x4b609681cf09da 0x73e26383031705) (w 0x90e33d88a70dbd 0x237435285b90261 0x15a429988f111d2 0xc6402989c31362)) (q (w 0x1b8c0968243061e 0x73c121831904be 0x4b436f867b07ce 0xc5445341319362) (w 0x1f0433d86df025a 0xf6c37187650262 0xc42f1412d993e 0x21d44ac4131806a))) (q (q (w 0x90e7ab8334839f 0x246c5ab824f0c69 0x170c20b424f866a 0xa3e5e9824284bf) (w 0x1a6c34f84b708e1 0x7f45198afc86b3 0x47c00343c5931a 0xd645c5828e87b7)) (q (w 0x1d14607885f03fa 0xf9e84a8516851f 0x144c0368a1b1469 0x1462263c4fb0a2e) (w 0xcec5c586110092 0x7d460782431612 0x13b62d78b7306da 0x13543478b6f1ea9)))))) (q (q (q (q (q (w 0x12b6256845319ba 0x149e4d681350f5d 0x21222abc7b718a5 0x15422dcc9c9011a) (w 0x190c1f18723144e 0x242c1bb84e70afe 0x38ec3a989a5137e 0x2a0c43688a1138e)) (q (w 0x326c3bf88d111aa 0x25bc4ca85b91386 0x149c21b89c9011a 0x436a1f1c5e50aae) (w 0xf8e62983e30b22 0x403c2b990b70c09 0x18441ac45579476 0x174456945918016))) (q (q (w 0xb022dcc595019a 0x41aa317cb2f2186 0x3ec07b80c308de 0xfe420a40c39476) (w 0x15ca1fcc5170a32 0x19ee51d85a3190e 0x1462367c3431445 0x288a368c40f1ca2)) (q (w 0x53c64846df8b06 0x1b8e14a829705be 0x29d405e854d0f09 0x8e442880290db6) (w 0x6dc8598ee718ca 0x3741c88291064a 0x15360a781711abe 0x2f4014815910dd)))) (q (q (q (w 0xb8403082e30a0e 0x2004403854d16a2 0x1fa43f2881b1056 0xd24371803d0fda) (w 0xa1466988350eae 0x3745f28481038a 0x357c4228391156a 0x153c2c942e39506)) (q (w 0xa14001886f0bca 0x3745f284810eae 0x357c4228391156a 0x19cc083454d9506) (w 0x334c3f688910d5e 0x3745f28481050a 0x357c4228391156a 0xb8e17187171506))) (q (q (w 0x26c22c9c7b712de 0x2a0c2c989951b32 0x13e414088188dc7 0x26c44aa89a51fce) (w 0x39a435186e3064a 0x1d5c1a4876d0aee 0x64c0f546e39506 0x71441f82b70322)) (q (w 0x2e041cd88d31982 0xd2419289412156 0x6447978d108323 0x211c0018807104a) (w 0x270c2088bb3104e 0xc944aa8845137e 0xd243be876d0b1a 0x26c43718a830eae))))) (q (q (q (w 0x64e01480bc8323 0x164c0c882e31799 0x7ae14d85008323 0x1e6215bc1911391) (w 0x12d434e42e38322 0x84c7a681bc8a03 0x26c426189a48b27 0x2a0c171879d0987)) (q (w 0x2d419542b7856e 0x13d40a78dda85c7 0x19e417146e38a9e 0x130a171c8451902) (w 0x1e84261c0531506 0x181c35482e28df7 0x1b8c43742e38eae 0x1d5c1a4828505c6))) (w 0x160c3b88481108a 0x1d5c1a48e690eda 0x2e39506 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1008898684031033397),(2,222655534088210),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(14,37782916774043986510127124),(15,224855228514332),(21,13503521126143666995231),(23,222656339492894),(28,13020446739),(35,64079857656638373778096279),(36,106663500800149),(37,116011497177237),(38,106663500800151),(39,116011497177239),(40,116011497177243),(41,2089179),(43,11363487116369768685587),(45,4612100382032457539620),(46,1121528264315855017),(47,136905372541112),(49,139104932552885),(50,1040448626005057685),(51,136355080093915),(52,8744797139563191902377),(57,8781690621113876734121),(58,1121499673590669460),(59,93701122785877303921459262),(62,13909390027611965939753),(65,905329640121639065),(66,72846303901342956650922153),(68,873798943896756375),(69,89620802109591),(70,136904634491092),(72,100066498166935),(74,115757045584086491657052185),(76,60755643707602818621972628),(77,139104932937947),(82,1121524965579645097),(85,4888635186667774761822311968743577),(90,27505866598602031528951835),(95,128651250049133),(97,581898014126351560573459841174),(98,1148547663124029642),(100,124830446294255573524078686),(101,864791196094103609),(103,111228259710937055594610768),(104,1049465171914481850),(105,986405428530610329),(106,9335034398176925941915),(112,13422764117),(113,554661519984109810914585419912),(116,1058448727709327517),(117,119857170538645),(120,122608902586519),(121,945858734049574475071367364702),(122,918840439607877802),(124,1144028117692047542),(128,1121499123834806441),(129,17114734713),(131,15704498285),(134,1080933733517140009),(135,15385066499264851099698),(136,945879886451073128450752921631),(139,100616455331999),(141,75264155491030419136331912),(150,136905305702511),(151,3925083617560566476541310309979067026428362777),(152,139652943790255),(153,100063678767145),(154,136903896236219),(163,126457260343401),(166,459390804176461861),(170,10625756950164750401559),(172,1342132618984276011),(175,37783433282878050377572372),(190,594269556538388465365521072288),(191,130303403532450),(197,13208364209916566904867),(198,14020097521898593099821),(200,15385706023608358756405),(201,10404369007379052978194),(204,68311208678732970272776350),(207,123160269275294),(211,111230030850617539734372456),(214,819750801170038951),(216,1044962122311000235),(217,1148545463832142019),(218,4706088541220902511881684694409369),(220,435612607472192712366031549903601534386215),(222,1315105519970877477),(224,16711614569),(226,11585118262331840045098),(228,981890834189705397),(229,596757225156414555084433989785),(230,76775423657706521684320360),(231,1144046259231064117),(232,15704998011),(233,8633932013241286017178),(234,918837140468826260),(236,129758010237125),(238,628946084140271246017618624678),(245,1044962122311393471),(246,69823804956933137469309123),(247,136352864542825),(257,13355938164705535279146),(259,72846562344937562890952873),(262,9187406393047214530718),(263,74962256307225113040175228),(264,126941897095516477280682037),(267,314470926191660845255132454953),(268,309519166034519324155938824265),(278,1044962122311262374),(280,14093884496544566485039),(281,767561212363858469187100270645),(282,72846488553457668425375913),(284,1342130966160039973),(285,1013430324829560953),(286,980542206960569807405618446366),(287,1720444884831944751),(289,927844889882189994),(291,1085496717980606639),(295,5152306513329557579990801675894954),(297,792339659780599829398416752696),(298,1121524965176991913),(300,8707921675711229157559),(301,111225861386504544165683241),(303,4686036005154961711164),(306,14020088513048997175325),(308,15503868099),(309,4584334658850107962300436151820446),(310,14094456518576549871798),(312,1121523314969731241),(314,873797844385079445),(318,58035080741394615225794615),(320,1062978719441445059),(327,41875469097791442607366718124755181748),(333,1044962122311393487),(346,64382458059931005006037128),(347,1878137942200246325),(354,36573843236356631646584852),(359,36875853469946291543253017),(362,5152356033651507408383271385235553),(363,1053968769662337179),(364,864791195288797241),(366,855784546662342809),(369,126035128862778710718586917),(370,4686035980413466746900),(382,101717107974265),(387,869298094726267039),(398,75263897371727973898723464),(408,38388006751550968015790118),(418,1144037462735388731),(419,11363613216609780801565),(421,14316384837784073576507),(422,9408924972110828609699),(423,11363487112521276825641),(428,71335294344911141041881258),(430,3858194995253493438336544729825355725038633012),(433,112163139592379),(434,945856920660845050928582049886),(437,115154685747236362636640282),(441,112163139592373),(442,8523413669039429681315),(443,105564391481393),(444,69822882502625414641688712),(445,111225344864161881983033385),(447,864795044787560597),(448,990912328639307975),(449,1765473183786131486),(451,8523418196279563821224),(454,1697989016618508348),(464,945879886451073128450752921647),(465,14094262435),(466,23576414949485369715179550),(468,113262651236539),(473,123153691680859),(474,109412288176133265261649962),(475,959367338091905177),(479,14610384307464784412716),(482,71939757254715705709002906),(483,337599988720112856326614842418943753019496),(484,1053962723623772332),(485,131957302050973),(488,8892375605648972603550),(490,855784545655677080),(493,981889733067243675),(497,628949711471168430466410127528),(498,9150665994297548857451),(499,8117526774614573990041),(500,9408920470160737034395),(505,40047821170884084532438915312965214376),(508,71032251161202949640134804),(516,8301940162808614428822),(517,111228259710937055728861288),(518,1121525515335164073),(520,139654083764327),(523,4686036005155095937084),(524,38387859393794252613476408),(525,5152311453301249089187822940962970),(528,1612349146718330947),(530,109959283810407),(534,8855491125801930940616),(537,8633950029289935356063),(538,990909029768831124),(544,72846488535426225875116201),(545,9335174014715727093913),(549,75264155653178148871643285),(551,130875075419350869669511228),(558,1144037464950333535),(559,67103500542409780936212632),(561,72846340749793457857699976),(564,1144046262788341919),(569,115763502674168004985684028),(587,628946084140271246017618886854),(590,314470926117869365361472430159),(592,28685292819345556790390597344448272577852988391445),(594,1067474619869798548),(596,1711436585125814331),(598,23021338347662120740007466103267729363908370301064),(600,959378883769442473),(609,15385733098532436926517),(610,309519166034501305907796254773),(611,76473229051248967887052953),(613,1121516718034165913),(615,8080547707078648873122),(620,1071985916682657955),(622,96722921015237595484061756),(623,70126183976784384207691929),(624,92369178075176),(627,14631469139),(629,13624737989),(630,5132034008454961661890280507793591),(634,218259165700130),(635,15906611389),(638,1135039063399170213),(639,72846340826355751168843929),(640,8781713157805389242538),(641,119860996235427),(644,990909030104391880),(646,8744747599968431603867),(650,1148518522038804630),(657,1044962122311262411),(659,1144052860529049723),(660,1638485),(662,1245269),(667,66498779220541853458964628),(669,855787295844196519),(670,10201342037),(671,794719),(672,14228070425),(673,13422764129),(674,8154420262762396008596),(675,14094177263506634522715),(678,69293067974817051863206430877684293685),(683,76473229051252266354827426),(685,574474001110883039772300050585),(686,314474551308705530535108558884),(687,631420149132809441467375648930),(688,38387896201692564219666454),(689,1062977620265361621),(690,15772377283),(691,1013427026294677594),(692,1917051),(693,105559626604608),(696,309521885453314471244692078628),(702,104575662488404121520398365),(706,113262651236535),(707,7416352313939464470676),(708,1080956278068961333),(711,38388006900180751506399285),(712,8707921668563799457955),(713,4021836106215918444572),(715,1693479915003781176),(716,7527113854721228750996),(721,8191345281054807646370),(722,131954818482281),(728,9408979009807859679388),(730,1139511872942481556),(732,1013430326977323167),(734,76169411041232688092741781),(735,963232807665821543664447922222),(736,959370087005331609),(740,7859182269644892479638),(743,1720444883556589615),(745,140202833862830),(746,8154289642427397644424),(747,105565331071033),(748,136355549610089),(749,139653010940122),(750,139653681987707),(751,15772303523),(752,767590531287203668072459927574),(755,136350717059177),(758,8671010170415783207082),(761,136355549347945),(764,1139539913106489517),(770,8117553796211935764634),(779,1148548761762881719),(782,139654084771951),(784,8670960626972329730231),(785,1040456322788008085),(791,8523323608043005337753),(796,9298240005718479437935),(802,1044962121035882659),(803,9335065928325274181785),(804,9408879919618994905257),(805,8523418180336443785364),(807,111225344864155832655814697),(808,109962438058089),(823,1121528813870047413),(826,933445177037821636662268747858),(827,8634112164369112358984),(829,70730278001244871763181722),(832,105564391546937),(833,427441510614226947383157761527430728876050),(834,136904768495769),(835,628931575443817697552687677594),(836,111228259710937055728828496),(837,8781713157803979792557),(839,76169411041232688092758165),(840,9408897950512796254391),(842,571996610686721521227194974366),(858,579423041849166354041236054175),(862,139104396091548),(863,138554573168874),(864,314466392129464906746983538741),(870,9371999915327724838936),(871,309521886523423805695465054264),(872,64383048432320701130834072),(875,114852565098909483112603739),(878,9371999958215322099796),(879,309521886523423805145373671453),(881,8052894076776747744347766879854629),(882,4543799548087868905710423341006910),(883,14093884496543895527471),(884,623994324130717185556929380549),(886,5030517960476306921193488325591202),(887,1835081),(888,1085496716369977517),(891,75263491484806059574755481),(893,15385733107878285762613),(896,8671014676765800259753),(898,2535603285633552143932917880659988),(901,1144046262788374758),(902,571991791252185129),(903,1080995317913796767),(904,42207857223902019972106924731932197027),(916,8670969634171584471212),(917,1144019870952112191),(918,75263491502819907724320904),(919,8670956115125022974135),(920,12765696389844770185242),(921,16980582612),(922,71032952232065437472727198),(924,15952379017738504635861429220750491688),(925,1835160),(928,567642500436749982214277302694852273037362),(943,1121495824360300692),(944,139653682085999),(953,12215287859),(963,8302034753246813757593),(965,314474552304843220764550643753),(967,309521886228221842476975431721),(970,13872816333525359730792),(990,72544183289037726044979325),(995,213859441066002),(996,37783433413506082359967800),(997,216058464321554),(998,216059135492124),(999,218257487577106),(1000,220456510832658),(1001,220457182003228),(1002,8892344063958369771673),(1004,3449209),(1005,3481897),(1006,3547457),(1008,1080961229026320552),(1010,213310356422684),(1011,2878034374362090684444),(1012,217708402933788),(1014,222656205258780),(1015,628949711471168440913314259097),(1016,213860246470686),(1017,824258248953856148),(1018,217708537167902),(1019,1896082519909613618),(1020,3514715),(1021,76775645036653102706901160),(1023,3219733),(1027,3186971),(1028,3219739),(1034,96718529974004236287385648),(1035,3219749),(1036,1058472920723636418),(1039,3252519),(1041,1711436584052072507),(1042,3186987),(1043,14020088513050473570349),(1044,1346600480524247074),(1046,167680758104094),(1048,3350833),(1050,3416373),(1051,3449141),(1052,164382223220766),(1053,71636714043979869497786549),(1055,3449143),(1057,228706539601976),(1058,3416379),(1060,14630772831),(1062,3449175),(1068,3383643),(1070,83419239239165634297397269),(1071,14295916706),(1077,14093884496543291547703),(1078,3416411),(1079,1878068121400131634),(1080,3219821),(1083,3514721),(1087,3449191),(1088,3481959),(1090,37783101322572609528234026),(1091,3416427),(1093,3481963),(1095,1135030266031145053),(1098,3187055),(1099,1139540462862434485),(1100,7748194942241286634894014892326942),(1103,7859258839087176761497),(1104,3481969),(1106,96718234826097957422948393),(1107,136904701452472),(1108,107214598815895),(1109,828761848514101396),(1110,136904701305001),(1113,8781690634857973596329),(1114,70124486763725866201800840),(1118,1693419987928547369),(1120,115461271264321231934931038),(1121,76171182144862937689981130),(1127,1148549312391143607),(1131,3137883),(1133,9298113881829974696000),(1139,136904768299161),(1150,9371900854832250650687),(1151,38387453542908282603651134),(1155,93700237387201062685048934),(1156,1085496718383702182),(1158,116556621914203),(1161,70126220802706440843501704),(1162,115460459418404416086032494),(1163,1049463522445557957),(1164,7464421968192137669240746486276137),(1168,628944875251318076495273345182),(1169,15033630841),(1172,1071985917353828522),(1174,1711498159052529724),(1176,14228111443),(1179,9298140914429498990656),(1181,116560447348790),(1182,9187519003380810162329),(1185,8892402627248079364297),(1186,72846340961471437913637032),(1192,123160269250711),(1194,14020363234275937181756),(1195,115460680752311702836215902),(1197,9150566961835326505053),(1203,11437553315291949621273),(1205,34156213174254881469112393),(1212,8892371085554523357342),(1214,14228717689),(1216,115461714013202804663902302),(1221,8781695141208057634979),(1222,129207784612002),(1223,9371927890719908274269),(1227,138554573168797),(1231,119997325042002836714872873),(1235,945858734049574472872344109150),(1237,1085496718316200105),(1238,139654889947259),(1239,15168348322),(1243,9298167940976811278509),(1244,1013427028241064093),(1245,16712081560),(1246,1040455773032210599),(1254,127008827957397),(1261,12483289211),(1267,9372026984762365821119),(1268,14093884496544566616111),(1269,16644833492),(1270,15034122361),(1271,1835129),(1272,136355549855849),(1273,122608030015637),(1274,2089050),(1275,68311909709049317496742046),(1276,15034024057),(1277,864791195288543289),(1278,8560329705973794463902),(1279,959382182505652377),(1280,1720444884831707167),(1282,1693419987928932408),(1283,1032282),(1284,3121461),(1285,11363739320698083385380),(1286,215509513912350),(1288,93698466445658612862214182),(1289,14020088513050138124341),(1290,9298167940976811221148),(1293,139104127639708),(1294,76776087826061567611822249),(1295,3383607),(1297,37783433413503882531143736),(1298,37782916652443498103365680),(1300,1720444884832100431),(1301,846779545894019226),(1302,1711471770773463148),(1303,140203773485214),(1304,623993719557086362710129983644),(1305,8781708649255677542556),(1307,139101912670395),(1308,1139541013624758459),(1309,14698569890),(1310,1040445327000658083),(1311,15772475602),(1312,109412288189644064143761482),(1313,8302034749398321799328),(1314,93695551328666912121307177),(1315,11437260579666835947545),(1316,105014300442775),(1318,995399983804162202),(1320,1032561983153073371042615279634),(1321,140201558532283),(1322,8228238765902617837719),(1323,76776087826061567611830441),(1324,918840439406518426),(1325,1720444882751332411),(1326,1139534415078768788),(1327,132507192058014),(1328,1121523314097201315),(1329,1071985917487964323),(1330,1040432681274646678),(1331,8301994212603360493704),(1332,623992812530671267157087068330),(1333,11363757331797856657444),(1334,1121496924677259414),(1335,314473646274547786197221392422),(1336,8301994186211859808392),(1337,36574175502958530512158776),(1338,3383679),(1340,38387896323316145659035704),(1341,136904701288617),(1342,1013431976647631002),(1343,869299193969549462),(1344,1148524020402397338),(1345,3416445),(1346,959382731254735013),(1347,70126036245185464259338376),(1348,990909030104408259),(1349,126941897095547263807578165),(1350,1121500773102297238),(1351,1139515171880214682),(1352,75264155626141707432009881),(1353,14094177263506634522718),(1355,9371950397727291392174),(1356,136902688022697),(1357,990909030104408265),(1358,160950945671164982053787009060),(1360,1720498211481665598),(1361,1148521271623344282),(1363,869297544769233046),(1364,1148524020133961878),(1365,75264155626139508274430105),(1367,628931575333132726761487057050),(1368,136904768413877),(1369,945858734197148425462020522078),(1370,11585118262331840045082),(1371,8302034753246813479063),(1372,8707912662465063330002),(1373,1711506405054054460),(1374,8523323609692205654185),(1375,1071984267951423590),(1376,131951596871792),(1377,8670969634170376511647),(1378,1121523314298642585),(1379,1139516820946329748),(1380,8560329698827103183043),(1381,1058450378587398298),(1382,15385134053259261534258),(1383,869299193969500329),(1384,1085495069048692899),(1385,999920078253891738),(1386,14315105791298295660616),(1387,14020088513049064382517),(1388,11806208973589176557600),(1390,11437274093764252966934),(1391,309521886043776935682881765450),(1392,14093884496543090221087),(1393,8264898011888731611232),(1394,13208440772759567261734),(1395,111225344864161882050404425),(1396,1121499673590669476),(1397,11437274092115052650518),(1398,1720444885033402465),(1399,4685954937063872184382),(1404,1071983718196240547),(1405,1121496923871953046),(1406,1058449279075770522),(1407,631425591512845717163984273591),(1408,1720444884228071518),(1409,1135019818925662394),(1410,8892393620597372223599),(1412,68312352435422232300568732),(1413,109963646017594),(1414,6003873048565644573454822088712200),(1415,75264118597542821405933727),(1416,945879886451073164184880848927),(1417,66499000698574775524999317),(1418,3137847),(1419,314473645684265486637397852198),(1420,108202919607636519910039593),(1421,8818602137952919707802),(1422,8560329705972318003366),(1423,959372836119945369),(1424,1121522765885300893),(1425,11363757335096324431908),(1426,58337681405931763935813792),(1427,1715941285204705374),(1428,4686036005156035477596),(1429,1008916279774609460),(1430,7859141737248246145160),(1431,1040435979876753583),(1432,119857237680279),(1433,105561236906037),(1436,8781695141208057520291),(1437,855787295844196525),(1438,38387896323314496458965048),(1439,1835208),(1440,1720444884228038747),(1441,72846488539946319787458718),(1442,1121502422705283220),(1443,309521885453336992541498056726),(1444,75264303276668684913254568),(1445,1711489362824798267),(1446,1711437685778645084),(1447,6789221562228831101064),(1448,11363464597822077575204),(1449,136904701190297),(1450,128656686538949),(1451,76773873942032803559751850),(1452,105565196853305),(1453,102266796671027),(1454,140201558532279),(1455,7084401006900703273116),(1457,11437445232199628939305),(1458,8633941019887496151101),(1459,106115154305177),(1460,1144028117692047546),(1461,959382182035693721),(1462,9371950397727291424942),(1463,1058448729051619482),(1464,7674750865952830988453),(1465,139103053717676),(1466,1076488965346123938),(1468,1835033),(1469,1040435979809480854),(1470,115459500160690985425125470),(1471,995412629731778708),(1473,1040435979876753577),(1474,767590531287203668070379274278),(1475,71939757254718455763452074),(1476,1062978719843999914),(1477,1062978718837366954),(1479,71637414930178279128506504),(1480,1080966177231274111),(1481,1058450378654703779),(1482,1720444883825385566),(1483,309521886043763423784488026186),(1484,855786745685713044),(1486,1711436585126076507),(1487,76776087826061568215875768),(1488,38387564223372725263777840),(1489,855787295844130979),(1490,1044962120566096035),(1491,1711437685778645052),(1492,1121499673456353428),(1493,628944875251318076495273345175),(1494,4686036006805235810396),(1496,38388006841624610099077145),(1497,1711436585461702716),(1498,873801142920011931),(1499,113263322398919),(1500,1139539913106489500),(1503,14020088513049399828509),(1504,1067481766225600674),(1505,1139539911093215405),(1506,132507057873052),(1507,132507192090782),(1508,17046429787),(1509,981901275522916436),(1511,1711473424000327788),(1512,7416419872882147139732),(1513,1135019818925662388),(1515,569519822696309952988145057944),(1517,115461787773155295802376286),(1518,115461086585174478713471070),(1519,16711688288),(1520,96717644530288698296016921),(1521,1720444885033402430),(1522,14020097521898660306997),(1523,12416639145),(1525,16644833432),(1526,1711466822836650043),(1527,8892375592454497812616),(1530,616564869915907603014637543578),(1531,76170591758968490735272132),(1532,1008889885857603607),(1533,123159933067357),(1534,109964048670784),(1537,75264118629069118711808150),(1539,1071984270166769859),(1542,616563659809352239834249511062),(1543,15772328131),(1546,139653010940079),(1552,8707921675710759395486),(1554,9150449850652828827709),(1555,106389051217826614904102937),(1559,1058449279075852442),(1560,8892402629444485013660),(1563,13423018105),(1564,959372835851509917),(1569,139653010899039),(1570,14094177263506634293307),(1571,105565599555647),(1572,864790095776915513),(1573,15034171487),(1575,136902687924377),(1576,1835093),(1577,1835220),(1579,6936804533563641110676),(1580,99517682000020),(1581,1245281),(1583,1873567272162672734),(1584,4685954936513512489010),(1585,11437553315291949621270),(1587,1445725306756800571),(1588,314473645794945954378525614105),(1589,14228717665),(1590,15034122440),(1591,7464521016093097188125774514569320),(1595,1085496718383702214),(1596,96718234826099057001693225),(1597,116561118437440),(1598,1736825),(1601,213860716535842),(1603,128657827389637),(1605,131405465313438),(1606,29017208394613598349262876),(1607,98966247841844),(1608,2804103279580172009500),(1611,756688303973269527),(1612,1139539910891774106),(1613,126452360945775),(1615,131957099847791),(1619,102266125508775),(1622,1720444883556851791),(1623,1638521),(1628,4132561623149539852316),(1630,7158165462447820128407),(1631,29017651170518961221894172),(1633,1715941285204574270),(1634,13909417057456738754619),(1636,11437233557518980341782),(1638,123157383151668),(1640,2031816),(1641,114859537981652103437107245),(1642,105561639608375),(1643,869297544701878422),(1645,855784546259722390),(1646,98966449619093),(1648,8781690634857772146863),(1649,990912328639266975),(1651,126035018123767474849136666),(1653,72542633564371649588830312),(1655,131407411994782),(1656,8671010170415514697886),(1659,1040456322787778709),(1662,13208891165708055806055),(1663,92367097372725),(1664,1053954476615459010),(1665,119860593516741),(1667,11364045560524539576340),(1669,72544109475046431921832072),(1670,1720444882952659003),(1671,123709756711060),(1672,1638497),(1673,13624737991),(1674,115154685747236362636640330),(1677,1245305),(1679,932356736383549611),(1680,1121500773102297254),(1682,1148521271623344298),(1684,71032693923598063117959320),(1686,105563922063512),(1689,104466155413658),(1690,1067456478330593434),(1692,8892375602350102462600),(1693,139101912670389),(1696,138554371817629),(1697,959370087072440473),(1698,1121513417821560985),(1700,990912328840634522),(1702,136902688047273),(1704,67706930276891641863372936),(1707,732891939128536614101915607076),(1709,8228103644170304176287),(1710,1004406083547381919),(1711,14020097521897586565173),(1713,1062978720179380399),(1714,1720506457818644542),(1715,14093884496544566878287),(1716,869299194237984938),(1717,7464813133368156222544847806677065),(1719,36876702078740270359707698),(1722,1751970081485447198),(1724,309521886043610281603397730324),(1725,136904701313193),(1727,1720444884228071486),(1728,1396151622304178207),(1734,9372022455321329320094),(1735,71335294362929935181734050),(1741,1711436583985127484),(1742,864793395117137981),(1745,68009198652322638539915417),(1752,1080969476504428716),(1754,945856920660845053127605305438),(1755,218259971137554),(1757,210015244476478),(1759,1720444883825385534),(1760,1720444884832018511),(1763,8892402627248079167657),(1764,1720444884228071515),(1765,10403119255),(1766,1040437629345521833),(1768,1071985919434211494),(1769,9187325324954648723604),(1771,102266259726501),(1772,986405430141468826),(1773,11585118260682169860122),(1774,210015244632155),(1775,130305551278274),(1776,995399983804268701),(1778,767592343199653063989620260905),(1782,122609707712663),(1783,8043739782374401204373),(1785,1085494518957334697),(1787,1067465274222354596),(1788,112162871140533),(1790,8707921672961711890595),(1791,954870333856481429),(1792,8486331036854419472534),(1794,1144046259231162536),(1796,23576045938032805247467550),(1797,8560325192478562525320),(1798,70126220726137000102748296),(1799,990909030104211609),(1800,572011034853228594),(1803,124808261599429),(1809,11806407135271785529389),(1813,1040437629546848425),(1816,111225787599531549473120301),(1817,136904768413849),(1819,113945427755606422961070112),(1820,14020088513048594522141),(1824,14020390286112150470748),(1825,11363464596172743024660),(1826,113945870734172119932272669),(1827,94569275646117),(1829,68310950410805689481216163),(1830,11806407135271382786080),(1831,4686036005154961473596),(1833,990909029701714068),(1834,11437233557519181594646),(1835,7822248249101296885912),(1838,855785096552456355),(1839,959370086870974617),(1840,8781713157805590405283),(1842,11476992165),(1843,11437553318590417379366),(1844,1711436585125765173),(1845,959366237774971033),(1847,96718677764131257345040425),(1848,1058470717337813140),(1849,810737553594581141),(1850,1148520721666203814),(1851,1720444884228071521),(1852,981900731069595851),(1856,1044948926493917320),(1857,1148547113099509926),(1858,1062978718233223331),(1861,70126220951329077441519782),(1862,8855509136350269907053),(1868,8228198220861722239142),(1873,123709756711108),(1874,1080992568865448047),(1877,68623971425746554798507030023783464990),(1878,4686035996358868475963),(1879,4686036004055584088123),(1881,8781695141208057634991),(1882,70126220762172394527023240),(1884,864788446912536744),(1885,873787398823288983),(1887,8634062631925674623125),(1889,16040845503),(1892,123159530414173),(1894,107212988154007),(1897,119860459299015),(1898,860289794953273506),(1899,1058466322579832990),(1900,959372836052836505),(1903,855784546259771547),(1905,123709890928812),(1909,9187518994583979081924),(1910,2367765),(1911,1067454278904684692),(1912,9298154414233064259749),(1914,1067477920552427668),(1916,103915929772194),(1920,121510733455532),(1922,1085494517682479270),(1926,126455112474729),(1930,13208377722364716572713),(1932,869297544769233062),(1933,9408879925118163730598),(1934,614082641869839596455638401188),(1935,756674562896650293),(1937,959370086870974621),(1939,1139510223138218132),(1940,1058459173606678686),(1941,115461271246303534890565694),(1943,136902688039081),(1944,136901614297225),(1945,8781708641010212880551),(1947,1013427028240990356),(1949,71939646596776409353871518),(1950,1878069771338784859),(1953,1148547112495603902),(1954,1040432131384615062),(1957,1040435979809628329),(1959,574474002033296809600184819878),(1960,869298094726373530),(1961,1040437629076971670),(1963,113262516986039),(1966,1013432526000767172),(1969,959373384130732181),(1970,113811936993429),(1971,1148548761964175519),(1972,9408767319731363627158),(1973,96718530190178667869995049),(1974,1148547113099706558),(1979,12215083159),(1981,102815747006615),(1982,138552693194873),(1983,29017651170518961557438492),(1989,1139540462862434491),(1991,15034122392),(1994,15033426015),(1995,17047486559),(1996,8228243272802927886523),(1997,15503868067),(2004,15705358435),(2005,4685954937063872380966),(2006,9371999958208074203174),(2010,4686036005156035461182),(2012,13208922725546103660648),(2013,999919528095088794),(2014,8634067138824910356628),(2016,17046675579),(2017,1053968770869780564),(2018,1067459227311104173),(2020,1787965339641208866),(2023,1144037463138140328),(2025,70730646814520908402647144),(2026,76775940211555689762717816),(2028,1062978719843868847),(2030,9408681751889541669027),(2031,126035018195834416413818922),(2032,16644735128),(2035,14020606488581078204476),(2036,136353670168696),(2038,138554573144173),(2041,427441510614226947383157761527430594650130),(2042,138555109834876),(2044,105565196886077),(2047,7121267470700773654676),(2048,8670960626971926872218),(2049,1736801),(2051,71939277558298949392384158),(2053,309521885453314471244692078612),(2054,9298226471827102138524),(2055,986394983572717723),(2056,8117553791814291906722),(2057,15704514683),(2060,846776247090618516),(2061,1245257),(2062,1638552),(2064,103915929796773),(2065,113263121064133),(2068,128106930692293),(2069,959373385405841557),(2070,8117526774614574145698),(2071,100067638714425),(2072,106663500767381),(2073,9371765743541136859193),(2074,810731499501805592),(2077,131955623403632),(2078,8707921672961711890605),(2080,102264782921786),(2083,7261696920056801952941164018335840),(2085,8707723493685574607012),(2086,842274297670394025),(2087,810740296265965623),(2088,100065759666233),(2089,873798943896707223),(2091,990909030104015001),(2094,1711473424000327772),(2095,9187564044324349452482),(2097,105565600006207),(2101,7748506298356499398804),(2102,103366643802266),(2105,1891617409095147612),(2108,767580859659038056000489144342),(2111,940911205944674543591858061438),(2113,927847638459932822),(2114,17114792177),(2117,8633941019887630368831),(2122,959373384130699413),(2123,8670987630974753603747),(2124,94001066862531317574090846),(2125,8301940156211544694937),(2126,7859231816388424515733),(2128,72846340749794557503545480),(2129,8302034753246746714272),(2133,1720477324451766382),(2134,1720514708115996782),(2140,111225787599531549674766384),(2141,55617340003330373889319048),(2142,96717496956335008839499805),(2143,855784545655660693),(2146,116560715784250),(2149,14020669512587582079036),(2152,17114800340),(2153,9371508999878261571646),(2154,8670929096825860694165),(2155,8670960623673593577653),(2156,9372022418482119016510),(2157,1736856),(2159,767580858404659458988239634470),(2164,7084405511049885106344),(2168,1724948484660756540),(2169,4686036004055584063548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271238ac7a50985 0x164c4374749856e 0x1d9e29c87488ea7 0xca46ed82370471) (w 0x1dc63ab8349050a 0x6f44b78e371179 0x1dc42a7886f012e 0xa544228bb30942)) (q (w 0x20ac40d87d31006 0x17942828cbf0fda 0x39a42408a6b0426 0x1d245998347050a) (w 0x1c543b688350986 0x25e54187570692 0x32fc04b82e30d5d 0x7c44985e50a0a))) (q (q (w 0x39a42408a6b0426 0x1d5c1a4876d068e 0x130c38a87491666 0x266a00fc8351506) (w 0x71204bc9a91b36 0xa6014838f0472 0x2f46cd876710b9 0x2ecc3b8803d0052)) (q (w 0x20ac00f8937012e 0x1f4c3f6880d1006 0x29ac14a83470426 0x1db424087491666) (w 0x14c37d87151cd2 0x1d5c1a48765050a 0x7e42288351506 0x211414286e30ea5)))) (q (q (q (w 0x1db42c18e690902 0xa654187570692 0x2d4414b82e90941 0x200c415810d0052) (w 0x26843e987ed0fd2 0x152c6cd858312b6 0x2ecc4228835050a 0x1db47348481104e)) (q (w 0xd2415b801f0e2e 0x56204bca830eae 0x64e0e28ab50326 0xe741cf81590d05) (w 0x2e0c6db89d282b3 0x64c1c581592066 0x1284283805910de 0x1fa440688031056))) (q (q (w 0x39448587d30fda 0xa5c16482e705d2 0x20d4142829116a2 0x12044138bb3108a) (w 0xd2400f876d1cd2 0x64a11cca830eae 0x16443780bd0216 0x39a442282850a0e)) (q (w 0x1d5c71c83490eda 0x53c7f941939506 0xb9c0b8800105c7 0x206c3b88193052a) (w 0xd2c3f68807104a 0x211441a82851c72 0x1db424088271766 0x2a0c73487570692))))) (q (q (q (q (w 0x114171438f8472 0x20ac43781710ee2 0x1fb42c9880d1036 0x2ecc42282850fa6) (w 0xd243b68481104e 0x1165418e690eae 0x376c3b8814f1051 0x4340b8c04501ba)) (q (w 0x211411c838f1342 0x209c1a48bb30eda 0x2a0c00f87170eae 0x56419442e3812e) (w 0x141c02c819310de 0xa140868045052e 0x1db47348845106a 0x38e44f280970692))) (q (q (w 0xd2c41288070eae 0xb8c00f8717133a 0x5c2022ca83056e 0x1db44138bb3108a) (w 0x8e454187570692 0x179465f40598e92 0x6dc1738345068e 0x20d4148874900b2)) (q (w 0x1db47348481104e 0x2a0c3ab8349003e 0x272202cc0450a0a 0xa1443781bd021a) (w 0x20ac3b8854f1036 0x39a424085830fda 0x2ecc3ab88270eda 0x2a0c1a4801f0e2e)))) (q (q (q (w 0x271204bc059108a 0x20ac250810d85d2 0xa5c3e987ed1006 0x1642c1809716a2) (w 0x209c24080450a0a 0xa14734876d1766 0x20d454187570692 0x270c022c2b7108a)) (q (w 0x5646cd806080b3 0x1440688031056 0xf430186010fa2 0x242c4d5832b137e) (w 0xb9c817820b19a6 0xa444e289c91972 0x11400f82b7108a 0x394240805916a2))) (q (q (w 0x20d41a482970eda 0x2a0c73481070ce6 0x4343ab828510de 0x20d41a48b51056e) (w 0xe7c2a780bc800b 0x82c66989c90656 0x1ff440188070fa6 0x120400f8845050a)) (q (w 0x1d5c1a4876d1cd2 0x43403040979506 0x142838041012e 0x1db40728b51056e) (w 0xd2414b8a830eae 0x712002c835050a 0xa14437870d0cf2 0x2a0c73488450eae)))))) (q (q (q (q (q (w 0x25e2a78cbe8083 0x1db42408029077d 0x39a410987570692 0x25a014c0051506) (w 0xd1c65c80410a0e 0x1c341738ab5052a 0x1144228835050a 0x1d5c1a4876d0902)) (q (w 0x145418e690426 0x141c0148cbe8083 0x84c2f28835052a 0x39a4240859310de) (w 0x1454183490eda 0x25e1a38757050a 0x3242086c7b900b1 0x1d5c1a4876d0902))) (q (q (w 0x145418e690426 0xcac1cf80bc82b3 0x564000814f064e 0xc0db80298052) (w 0xa143e9880d021a 0x12040028213108a 0x39a43ab83490eda 0x1ee44d840bd9506)) (q (w 0x1db402c80bd0b1a 0x16654187570692 0x2f610986790d5d 0x320c0ac81b70a99) (w 0x224443980bd10de 0x3743f687d30fca 0xe440e28ab5029e 0x114422828512ee)))) (q (q (q (w 0x1db424080050426 0x16473487570692 0xa2022ca83056e 0x211414287d3101a) (w 0x1db424080050426 0x2a0c73487570692 0x3746238328800b 0xa1419281b7000a)) (q (w 0xd2402c876d108a 0x25a002ca830eae 0x3c7c62480030082 0x1643b688350522) (w 0x11454187570692 0xe00f89c9000a 0x132c28c8b6b1429 0xc640378d431c1e))) (q (q (w 0x9c7718a9a800b 0xc1738842803f 0x1062e8856e8053 0x33c2022c23104c5) (w 0x103c28940598c12 0x643d5831c812f 0x39ac0bd8f36817b 0x2a1473540dd80de)) (q (w 0x143206ec0dd021b 0x34013414f843a 0x249c54c898282b3 0x64e0128ca682e3) (w 0x78c0f2819d1df1 0x105c4e341c587da 0xcc1218b5683cb 0x1194013420b8062))))) (q (q (q (q (w 0x7f40fa8bb50182 0x3a2c4e682a28183 0x68c7a582f51e8a 0xa5e1468fc88473) (w 0x85423d80db1971 0x2e743b685510aa6 0x3cea06dc7550af6 0x2fc5ce421594be)) (q (w 0x4cc041890a817f 0x3cdc048804e8267 0x17241b881251152 0xb8e0a1806f163e) (w 0xc66482864d1335 0x2682193c52b0e96 0x36ec4c843298a56 0x29d4194852b11fa))) (q (q (w 0x2c7c63e432b915e 0xd744c8434786e6 0x288c3b4852b1796 0xca64d6832909ce) (w 0xc66194852b0631 0x2a0c43683251fea 0x169c19388b10656 0xa441e987470aee)) (q (w 0x11d411d81330106 0xca63dc87b1068e 0x22c44368a830631 0x1e0c4c74319864e) (w 0x3df41f883190716 0xcac53a832506be 0xa441e98327115e 0x9ec17189ad0612)))) (q (q (q (w 0xca43c385b70262 0x9423a84d70f72 0x50c11d87b1068e 0x271a099c1330106) (w 0x8ee4688a832196 0x8ec4e4853112ad 0xdcc209851d0aee 0x3b6458f8ac7067e)) (q (w 0x310c4f6830900de 0x11f4264423b8266 0x4ce09989ec84f7 0x4cc0698371163d) (w 0x169c4f740d38476 0x2c7c1b984130a3a 0x9043f0413380de 0x1d1c3d289ea8477))) (q (q (w 0x1cd2069c0d30266 0x2582120c65f0c12 0x12d45c342e3a18a 0x2d7415f43198d42) (w 0xb0c52482be8653 0x3a1424385908657 0x242c3c589c6868f 0x249c4a0877312de)) (q (w 0x178a1a5c5770693 0x19044c3435d897a 0x25b21b9cc6f1396 0x89c6fb438f8ad6) (w 0xefe5a089c2873b 0xfb64e187a7138d 0xb2c108883f0465 0x1f44cf823c8467))))))) (q (q (q (q (q (q (w 0x1cf44578a1f05b6 0xb6e27c8604847b 0x1f92232cfdf1139 0x3802250c6a90d4e) (w 0x5e40bd82f720a6 0x15b425585fa897b 0x9a261c4f90b9a 0x34cc2338acb0186)) (q (w 0x275a061c0cd066e 0xe8c21943e587ca 0x1ad409380cd067a 0x338a1d1c4f90066) (w 0x49c0928f990186 0x1cea061c3a309f2 0x13e42ef906b212a 0x3eec69983a30246))) (q (q (w 0x30e06680c30b72 0x74a1d1c1070ed1 0x8a46ae44e78776 0x338c78081f5207a) (w 0x13e4561846f0c1e 0x101c3a245078186 0x33406184f90aea 0x143409381d28a1b)) (q (w 0x30c00580cd0062 0x39c65f40c38a0e 0x139e2738036824f 0x19ea1f2c12d07c9) (w 0x8bc5724507a01e 0x1b4c45088810e3e 0x8dc23290b8845f 0x8bc46a8d7f0462)))) (q (q (q (w 0x8be2ff87590da6 0x1ce2232c5cb0fe1 0x8241eb81bb0872 0xed438f871d0bd6) (w 0x221c4508ae5174e 0x11e424f887f1506 0x23fc46988d111aa 0x1e047da8aef14f2)) (q (w 0x8bc2ff87590da6 0x8241da43d78c7e 0x2a0c4438263174e 0x2e841cc88d10376) (w 0x20c43bf8b3d1f56 0x218443284650fe2 0x18fc11787590da6 0x17ac264426387ae))) (q (q (w 0x1da4520871d08f2 0x235454188871142 0x1f3221cc63f11a2 0x1da4073820908f2) (w 0x6ec0ca4209974e 0x1d2c38f82ad02a6 0x21fc3ec88a115ca 0xed410488c5118e)) (q (w 0x28343ac86d31482 0xf5c08987f5103e 0x9ea089c63f045e 0x22743b4871d0bd2) (w 0x44c4458887118e 0x1b4c13184391602 0x29020a9c7590c7e 0x21fc4438619093e))))) (q (q (q (q (w 0x12743bf88d311a2 0x6562ff87590da6 0x235443f88a11ad5 0x35aa0ddc63f11a6) (w 0x2224443887f113a 0x54c0dd8b010226 0x18fc0ca85ff0da6 0x23b4086890a8227)) (q (w 0x3f20a9c2ef05da 0x6745d2419580da 0x11dc24d812e8377 0x6ec42f412f984e) (w 0x7b630581ec8377 0x826037830d0a6d 0x1782117c0531895 0x98e475893f00f6))) (q (q (w 0x154a13dd04b1675 0x3cbc00b40b5816a 0x415c50d411b8236 0x1eac18d42ad8eea) (w 0x182437f86a085db 0xef41ea8aa28637 0xf561868c56876b 0x26da1ebc1770fe5)) (q (w 0x1b4c10b4439804a 0x2dcc3bc83d488cb 0x42fc28e43d580de 0x11e623483cc88ef) (w 0x1d3c20984490e59 0x7f44d7449b8622 0x40ac5878ecc893b 0x11e64678478893f)))) (q (q (q (w 0x1436299852f11c9 0x29a297c83f12cd 0x177a29bc13d1d76 0xc40cf45038a06) (w 0x3e6c08d454d806a 0x7f4725411b84e2 0x26bc35c81a904e3 0x153e031860904b2)) (q (w 0x2aa2b5c6d91419 0xc045e840ab8cca 0x16366a4819e8aeb 0x133620984cd08a5) (w 0x7860f0821f03c5 0x7840cd90530569 0x13340138e81081e 0x2fba10fc0130602))) (q (q (w 0x175407142b58856 0xb0a071c013061a 0x262266c30120a6 0x1d0c28b40998626) (w 0x172606a8a2a8b73 0x16b45b9859f146e 0x18344248db48bab 0x9b40cd85888bc3)) (q (w 0x33c4e145e3924e 0x29d44e485e303be 0x1d2c45b88af1142 0x183424b40cf92b2) (w 0x17243a380cf13e2 0x10ec2f88b550ada 0x130422284d3088e 0x1eb43d887970b52)))))) (q (q (q (q (q (w 0x28f40338450819f 0xe04261856d013e 0x35410782430b9a 0x16a43b287471456) (w 0x17840b34067a12a 0x22bc53a89c90bc6 0x3564ac81d10e96 0x16240e8c0131c19)) (q (w 0x18f449389f11392 0x19c75f895901aa 0x88c113821d019e 0x346c3618647212a) (w 0x1a8c3cb87470796 0x143c4f787ad0f62 0x346a033c40f0926 0x19c067ca1b00da))) (q (q (w 0x6a41c590be80cf 0x114c26b802681ab 0x179c0ce8013150e 0x327c59e863d13e2) (w 0x27bc3a389c31092 0xf2c4e48d1b0bba 0x144c3a1885f019e 0x16a43d680671d46)) (q (w 0x1dea033c9ef0f2e 0x32ba067c9ef0b52 0x3d3a033c0cf00ce 0x262067c2fb0346) (w 0x31c16d409980da 0x240a063c59f1772 0x3e5a107c91915ce 0x13e45a4422f845e)))) (q (q (q (w 0x3ac54642db811a 0x1d44ac83bd1546 0x2cc2075c33f0686 0x112428e438181da) (w 0xc41e081d28877 0x111e2a68790888b 0x273c2ff86cb1109 0x130e4f189d713ba)) (q (w 0x1a7a26bc3bd09b1 0x37dc381821b1cf2 0x3dc5818a31070a 0x1d0c0298ae9054a) (w 0x17760ad81ae8b93 0x1a8434d848909f9 0x39942ee8d210f1a 0x2b2a244cb490e86))) (q (q (w 0x39d454681af1662 0xa942e480f7077a 0x14c5a4848915d2 0x6b612481ac8913) (w 0x6ba27ec4710d39 0x3b5a29dc1630a76 0x7d4807869d16de 0x8fc50645c9978a)) (q (w 0x1ea44e345dd95c2 0x14b6627852c8bc3 0x178e0968b270745 0x17a601e80d90175) (w 0x154c08584a30749 0x1e0c3bf823f0aa2 0x25ba085ca7510b2 0x3ac4b745eb95ae))))) (q (q (q (q (w 0xb3448040eb80a6 0x18161ed833a8bff 0x232a320cb9303fa 0x1aac56a444f889e) (w 0xdec65687f10e46 0x10441cc83970c86 0x242c130878f137e 0x22fc53a88c71142)) (q (w 0x19e64b789c31abe 0x40321f1ca9907c5 0x2c434c8337132e 0xe2c364860908aa) (w 0x37742f185510aa6 0x29d442c85c31b76 0x1d942938e41117e 0x4d44d2857f09d2))) (q (q (w 0x31443ce89c90a0a 0x1d9428287b307c6 0x249a33dcc510f3a 0x149c2f2867b0cf2) (w 0x4d44d2857f086e 0x1d9428287b307c6 0x14b4628879d1392 0x3142293cc510f6e)) (q (w 0x2ec44b7452d8f6e 0x23b4628879d1392 0x14b44ac81cf189e 0x249c628879d0a4e) (w 0x1414628879d07c6 0x14a462887b30eca 0x4f404380ac839f 0x27f40d88338815b)))) (q (q (q (w 0xee01d82b08673 0x183430582750c95 0x149e2918bb687c7 0x1fc2294c1cf1329) (w 0x145a296cae1195a 0xb94119805509ca 0x1ecc3de42e5872a 0x21244c0464b8522)) (q (w 0x1ecc12a879d1392 0x2f9445f8a750c96 0x1e744e48765020e 0x269427782328c97) (w 0xb92119c9c9072a 0x2724119c2330b2a 0x188458942e58f3a 0x16547518d0f09f2))) (q (q (w 0x3cc15b88d08cf3 0x33f215bc75112b2 0x270c57d828f0da6 0x14943b580790d46) (w 0x2344426887f1506 0x1d44148876511a6 0xefc4d284ef083e 0x19e44d28849056e)) (q (w 0x2504181874f0c7a 0x192c1a9898305ca 0x14a43d9879d1392 0x2542088780856f) (w 0x313c4a088ed072a 0x1d443d982b71e5e 0x2563ce89c906a6 0x13bc2bb836b1abd)))))))) (q (q (q (q (q (q (q (w 0x403c02489a50b72 0x22fa15bc7510162 0x16546af8d330192 0x1402064c5771dc6) (w 0xdc1ae81f50d46 0xe2c1dd802721e6 0x18847b1868f0826 0x2dbc06485170a26)) (q (w 0xa443b285b7056e 0x303c3ce89c906a6 0x428a172c7450bbe 0x1a3c1dd8037028a) (w 0x32428b90951ec6 0x1d9453e8b6f1092 0x212415b40c98522 0x406a0a2c9c9201e))) (q (q (w 0xade4c1866d1c66 0x177c3a281450192 0x16244ac864b181e 0x1e7429489c9012a) (w 0x32417282b68193 0x272404a858912b2 0x326294864b0f3a 0x7f44cb900d1611)) (q (w 0x1d0c27c885f051e 0x14a414887650192 0x272404a858912b2 0x250204ac64b0f3a) (w 0x272429480950466 0x25bc4df87b30f3a 0x2e4c5e98590812b 0x172478040c983fa)))) (q (q (q (w 0x2f1c3108c0f1642 0x51606184f90bbe 0x12442d980ef1499 0xade5ee83648467) (w 0xb9680582890175 0x16f428b82330a31 0x154c2f482e48467 0x17743fa880909ea)) (q (w 0x1e0c1cc823f06a6 0x357c45f88590ea2 0x1840b6812e85cb 0x2ec14a82930aaa) (w 0xd4c1728001050e 0x20dc3c18399047e 0x21dc45f8859118a 0x1ffc4048d5f1192))) (q (q (w 0xda000c7510bba 0x5f2097c21f09fe 0xbdc1af83a70f72 0x4dc1ef416d8286) (w 0xd761ab90bc82fb 0x4161ec810507bd 0x239a1b2c71b0706 0x128c172436b8cc6)) (q (w 0x154c2a8841701b2 0x16c14c873f050e 0x2b5c50483530ae2 0x1ddc140405b8eb6) (w 0x229a063c59f018e 0x13e486b428185da 0xb962bb857b134a 0x31e2cf80c70aad))))) (q (q (q (q (w 0xdc176d0950a6d 0x4c0ef855b033a 0xe6642f902c83bf 0x144c28b84132139) (w 0x49455b43bf90be 0x128e3758736883f 0x322a261cc250985 0x1a7c34d8469096e)) (q (w 0xaf615e8e8a896f 0x20fc53a878300ed 0x284a03bc8c5117e 0xe0419a44f5820e) (w 0xcd41c082c689ff 0x946126825116de 0x4ba280c5d30f89 0x38c104412f8cca))) (q (q (w 0x217c28b40e38106 0xa7e0bb829f0aab 0x155e42f8a890731 0xdc2308d1f02b1) (w 0x3060fd81f50182 0x35fa0acc2830741 0xa0c0dc45718716 0xcf20dcc3530662)) (q (w 0xe0612183318702 0x172642f80970731 0x25e42f8097077d 0x1b428e84c70829) (w 0x48422243bf8046 0x192e0768006888b 0x19e65c98acb0242 0x19ee50d87771e45)))) (q (q (q (w 0x1f3a2eac5af0ba9 0x18341a646838512 0x1a7e0379018869b 0xea0e3c64d038d) (w 0x1844730403b807e 0xb0c72b8e00807f 0xd461a882948c9b 0x26ba353cb73012d)) (q (w 0xa0c70846a98c26 0x1b2e4e489270d6b 0x2354450820f1361 0x1036206854e8dc7) (w 0x153e3b285e1167d 0x1bee4d280b10e61 0x38cc4e1863d0d11 0x13042718f2f0da2))) (q (q (w 0x1bec83684e7097e 0x26bc3098403080e 0x16bc2d685d510be 0x4b403185770ef2) (w 0x21b43d585db0e16 0x230446a88a111a2 0x310c3d385691392 0x26c3b285e10f26)) (q (w 0x101e1fe85128807 0x138e00584fb135e 0x243a302c6050669 0x272c1bd83731e5e) (w 0x79c33f897313aa 0x17843bd86a30c0a 0x4b42b4809b0eca 0xc1426e43738f4e)))))) (q (q (q (q (q (w 0x58419682bf0606 0xdcc19f88d90fba 0x228420184e30d52 0x2304468888711aa) (w 0x310c3d385691392 0x26c3b285e10f26 0x271a1bdcfa90f56 0x13c16346898a52)) (q (w 0x942314c4010c52 0xc427342518772 0x5ac3e544e78066 0x16c2ee80b308b6) (w 0x1b8400085530aa2 0x22fc20b8a7510b2 0x1d546af835305be 0x1ccc3444001975a))) (q (q (w 0x2a0c5f289268167 0x19020b5cddd11a2 0x28fc4cb885f201a 0x1d1c0b583e504b2) (w 0x1c5c3b289a50166 0x1a8c12c8106882f 0x37480d45dd8166 0x5c649381710c83)) (q (w 0xfc5c582510e25 0x2d243a1885f093a 0x119405986a3020e 0x270c31e81711216) (w 0x25bc4df87b31562 0x2544e489a5124e 0x105a0b8c0b30f6e 0x9464e1896f0bba)))) (q (q (q (w 0x26bc4cb8a330c09 0x1b241f28259093a 0xbe41c381c1042e 0x177448589c304a2) (w 0x5c445687b312de 0x269405987470f6e 0x1f020b8c7651392 0x5c43b2866f0392)) (q (w 0x70412889c88383 0x15ec2dd85e28393 0x24941a9896c84a3 0x212ccb9d0ed6) (w 0x15ec48589c109de 0x13bc0854001991e 0x26c43ad857b0002 0x14141558325045e))) (q (q (w 0x72432a8e330236 0x70412c88bf0166 0x27243ad81710bba 0x18244de4001934a) (w 0x72432a80011212 0x1d6c12840018166 0x28fc0e0c9b11392 0x3c643da81a910be)) (q (w 0x2694059800105fe 0xe04546400182e2 0x1d1424e8b8b1eae 0xcbc83541c98166) (w 0x134425f4251951a 0x2241068bc708c2 0x176c2188df904a2 0x184486a8b491752))))) (q (q (q (q (w 0x303c00081710e86 0x37e441d40898166 0x2e7c04481c90d66 0x5c43b280b305f2) (w 0xe2c346833c8113 0x2f743c189af001a 0x2cc60789c9045e 0x2f1412c88bf14ea)) (q (w 0x27244d2875b0d46 0x9e20e4c08902e2 0x114439b8ed30d16 0xee45e3803709aa) (w 0x38cc79882330776 0x105482f8b9f1e5e 0xa3c3a18c0f02e2 0x2cc04487650392))) (q (q (w 0xc1479884ac841b 0x9460598b9f0cc2 0x1d0c0b8820d17ed 0x2243b281c9051e) (w 0x2f1c803420d8166 0xee42ed843107cb 0x8cc24684870776 0x5c4128889f0a26)) (q (w 0x18443a18c0f0002 0x2243b281c9051e 0xf92128c20d0166 0x300a1ddc3bb0772) (w 0xcd419b81fb009a 0x122c2ed84310776 0x2f4c128841309d6 0x7241478611041a)))) (q (q (q (w 0x1d940598c0f0112 0x2f6a044c00102e2 0x1d6c0838f3d11a2 0x26c42dd89a51392) (w 0x272400089a50112 0x5c43b287c102e2 0x2e4c0268f508003 0x42c45f876d067e)) (q (w 0xc942f184ef181e 0x27243ad80b30556 0xbfc55383a707a6 0x269462189b10af6) (w 0x43da800102e2 0x26fc321890a8003 0x42e7d6808987da 0x1a84364840b07d9))) (q (q (w 0x2bf4058855908aa 0x1a8c51c886d1142 0x2f7425b88d111aa 0x139422e80890216) (w 0x58c0b0819b0e8a 0x1d6c05981870352 0x1e9c2f089a51392 0x42e00089c70f56)) (q (w 0x1e9c3bd83cb06e5 0x3ea405985d50f56 0x7261bd80b282e3 0x249c16f8c791385) (w 0xdbc0e4833d0716 0x22843ee8171067e 0x234446a88d9110e 0x26944e4875b1182))))))) (q (q (q (q (q (q (w 0x44e380630f4e 0x2bf481090968393 0x271c03181c90c22 0x23020e4c10b0002) (w 0x2cc4163420d97ba 0x9c2128c36f065e 0x1dec0b886b90c22 0x221c05985d500c6)) (q (w 0x5c646a88a111a2 0x242a138c611212d 0x8340b882510392 0x27244d2875b0f4e) (w 0x25bc0858001138e 0x5c600089c70f56 0x9c481085f90309 0x26c42dd8170830b))) (q (q (w 0x42f089c9134a 0x5c4797854e82e3 0x336a0b8c001138e 0x8b41dc81b10702) (w 0x42c3d3865b0e22 0x271c0b8860d081a 0x178459f80b30002 0x9ec13f410b8002)) (q (w 0xdb435c81f50456 0x184c20184e282e3 0x60435381710393 0x1eac03187a71e5e) (w 0x144a106c0b3135e 0x8ae30983fd0806 0x72605981c9135d 0xcfc1c584731e55)))) (q (q (q (w 0x40c45b78bb91806 0x2dcc28b8cdd1ec6 0x38cc0e48c0f02e2 0x27243ad81810cda) (w 0x1eac03187a7134a 0x42c10680b310be 0x5c600089c70bc2 0x2cac4b88c6911dd)) (q (w 0x1b2443f89b10c36 0x61c795892911a6 0x2bec19f838b065a 0x3d8c8188bb91806) (w 0x18c3d385170a26 0x26bc2fe885f0f56 0x1d3c31e8101041a 0x6060598c0f0606))) (q (q (w 0x16b43ba8e1709d9 0x145c84a81808393 0x27243ad8c0f0392 0x8344d7885f134a) (w 0x44e385e10216 0x217c11580b302e2 0x271c059810b135e 0x17845bc41718002)) (q (w 0x2a20c0c00111da 0x6041829053212a 0x154c05884e70292 0x13bc6ee88d110da) (w 0x1eac4d289c90eb6 0x4b408589af0c16 0x310c3d38171081a 0x2cc2d785770bc2))))) (q (q (q (q (w 0x46a000c001138e 0x217c1f3411b96a6 0x182c00081810293 0x2cc08589af02e2) (w 0x3cf442984dc8003 0xed419f81071362 0x1e7c0d48e75060a 0x1e6c3ce89a5138e)) (q (w 0xcc45d1410b8002 0x49430b417182c2 0x39d4182808b0e1e 0x43cd83bd02e2) (w 0x3b41f480068303 0xb1c28a8ba3181a 0x1e6c1de810b0302 0x8ca0c0c0010f26))) (q (q (w 0x1e7454682c1060a 0x217c3c983bd0f3e 0x111a0e4c0010166 0xcf469981d316ea) (w 0x834203804c841b 0x6044d781c910be 0x41de879d0166 0x28fc5a482328303)) (q (w 0x1e7c3ce885f0292 0x6046078793077a 0x3220e4c0b30002 0x3dec54680c9a01a) (w 0x2b2c0fe8a2f01da 0x6040e484d71726 0x41de879f0f26 0x18440fe8a688303)))) (q (q (q (w 0x5c454641c99726 0x83600083bd1a42 0x1a115c0fb0711 0x8ac55183e901de) (w 0x10e40e4810b041a 0x1e7c3ce80b30baa 0x604000879b077a 0x6bc51f82008217)) (q (w 0x3bc59882c70492 0x7261de8d251546 0x9240d78a3f03a5 0x34845468b31067a) (w 0x10e40e480fb0456 0x41de879f0f3a 0x2cc085885f0302 0x2085c0010f26))) (q (q (w 0x2dfc2d941818f26 0x40c4551851701f6 0x217c3ce8c0f009a 0xc0c16080b31fba) (w 0x60400083bd0216 0x84076855e809b 0x1340e98b310303 0xc0c0808fdd0582)) (q (w 0x600083bd0216 0x1d3c331865d0859 0x13679783030002 0x14c02681470399) (w 0x406000809b138e 0xe8a085cb2f03a5 0x7262bb81479986 0xe2c1dc80371a92)))))) (q (q (q (q (q (w 0x1834305900f0216 0x14c4e480c30202 0x15a405984f90e8a 0x404d89c7045e) (w 0x3a8c48b874e8203 0x427c87450202 0xd8c29d41018166 0x158c5cf83a71e32)) (q (w 0xf2433080250d7e 0x14c08088a70e9e 0x26c05984f90e8a 0x2702026c04d0002) (w 0x8bc0a341018cfe 0x27246a485770b2a 0x26c4e3856900a6 0x8bc0e485168217))) (q (q (w 0xdc0858cdd1a1e 0x2724061838b0772 0x15a405984f900a6 0x404d89c7060a) (w 0x1462085c04d05f2 0xb1c0b1900f07fa 0xbe408585bd1b96 0x1d1402682ff060a)) (q (w 0x404d80b309f2 0x34cc7808fbc828f 0xc1408585bd028e 0x26c02682f905fe) (w 0x1f02026c0010166 0x16542ce81450e5e 0x303c31088190b3e 0x402984f9009a)))) (q (q (q (w 0x29d455040018166 0x41b419f876d117e 0x271c3a885770b2a 0x272427c85df018e) (w 0x30c0cf404d80a6 0x51604a89268217 0x2b4c3a286090216 0x407c83cf009a)) (q (w 0x271c06180530716 0x13627c85df018e 0x16747808363185d 0x3762063c3a92002) (w 0x92c19d8df908ce 0x177c06383cf009a 0x402984f90186 0x121c242851a809b))) (q (q (w 0x31e34b833b1bf2 0x37e2085ca2f1b19 0x51e19d869d1dea 0x51c0fa832d1ba5) (w 0x41ac09180c70216 0x42ef874521aa 0x24b44e340c7981e 0x8bc5fd8550828f)) (q (w 0x3a1422a84830bf6 0x2a0c4368147068e 0xf044e4878111a2 0x1b24761810b0232) (w 0xcfc6fc8369078a 0x139442f849d15fa 0xe2c00080c70e86 0x269403189c70eaa))))) (q (q (q (q (w 0x12c86a40c7809a 0x31c1af8b4515fa 0xb3c476404b981e 0x26941c59095124e) (w 0x2dfc0a440c7935a 0x10520a3c85f011e 0x4fc5fb80af0892 0x23c18b87b70e9e)) (q (w 0x31c8358147004e 0x1d1419d85fd03ea 0x1eac1d5885f0096 0x44a083ad009a) (w 0x393a047cc0f07c2 0x26943ad86e50af6 0x42543d389c70f66 0x39c4234833f1392))) (q (q (w 0x42c19d83c10246 0xe2c00086c90d26 0x17f4047804b009a 0x2be42f87450c12) (w 0x1a1a063c145138d 0x41ac21c81230456 0x217c00090950292 0x15ec2f58c8e827f)) (q (w 0x1d6c11786e500ee 0x31c09f89a51392 0x12c026838b138e 0x217c3a286090bfa) (w 0x1a7203bc08f0002 0x4fe125906d1472 0x286c5dc832d0d39 0xdc0918e711ec6)))) (q (q (q (w 0x1dc64c8b73027e 0x1d14047800101f2 0x25ba057c0af10be 0x2d1c493413f82be) (w 0x2504835807912de 0x26944e3875510be 0x4fc64786e4828f 0x25040a38055212a)) (q (w 0x271c3aa879d0bfa 0x524372413f934a 0x4fe09f85770af6 0x1e743c989c70eaa) (w 0x26941c58001015e 0x17f4047804b009a 0x390a057c85f0e8a 0x234c02a8c8f106e))) (q (q (w 0x3cac28d80cb0dca 0x272424281490eb6 0x1ea43c98a370ef2 0x269400089410f4e) (w 0x217c3a286090bfa 0x1e7409f4147867e 0x51c4e380770eaa 0x17f405786970676)) (q (w 0x26941c580010e8a 0x23c42f804b009a 0x13dc1a34077981e 0x1c9c4cb408f83fa) (w 0x1e7407c8b87015f 0x7f4308800b0002 0x28e4025900d009a 0x272209fc07715fa))))))))) (q (q (q (q (q (q (q (q (w 0x271c1178147a1e6 0x57c3cd899682bf 0x12c1c5900d027e 0x2bf451c86a3067e) (w 0x1dc57e83e100ee 0x2d4c0c38184827f 0x57e0008263170a 0x10bc3a78b7104e1)) (q (w 0x2c530819d0cba 0x247c32788fa833f 0x17fc15741c9923a 0x3bac0e482831cce) (w 0x67c0c281870c62 0x235441f88a102be 0x270c389878911a6 0x17ec3d3875b1886))) (q (q (w 0x294c08c8bd31392 0x1b2476180370752 0x3f645c584850906 0x4fc2c88e85007e) (w 0x18440fe8afd011e 0x269402580770bbe 0xe2c0008941009a 0x1e6c3c989968097)) (q (w 0x40858b8701f2 0xf6c0118359023e 0x177c27c8c0f0c22 0x2f72026c04b0666) (w 0x310c2ac886d11a2 0xc6422a84ab0bf6 0x303c19980b114c6 0x3a44d284e50c22)))) (q (q (q (w 0x12c1ed83a901de 0x13e43d589ad1392 0x2bc2ef804d075a 0x8c1ac804d0f56) (w 0x177c30884f907b6 0x1360258c0f0666 0x25041d68b450d95 0x124197838b0002)) (q (w 0x17f4607900f134a 0x1de025804d135e 0x11c468184870a35 0x31c621827c815f) (w 0x3bd40138227054e 0x2724057869d0d46 0x1824197894114a6 0x47c08589c7135e))) (q (q (w 0x217c8078049001a 0x12c1998c0f009a 0x1a72057c0770002 0x1e742d984611dea) (w 0x3480780af01f2 0x47c03b810b0b72 0x303c02489af0002 0x2be0258333009a)) (q (w 0x286c2d680f909f9 0x42c2dc80af0f26 0x1244d7800d00ee 0x47c607804d201e) (w 0x12e000804b0666 0x2f0c2dc80c70b65 0x12c0138b990c12 0x12c26c885f0e8a))))) (q (q (q (q (w 0x12c26c8554809b 0x378407a804c80ef 0x1a72026c04b00ee 0x1dc0268495090e) (w 0x303c024833c809b 0x13602584d9009a 0x13640268c0f099d 0x1594808404d8096)) (q (w 0x1ca47808037096a 0x1de0fd81f50186 0x303c057c0490b71 0x2dfc02584d9135e) (w 0x7d40068049004e 0x12c26c885f181e 0xa0c38240e9809a 0x435484a892711da))) (q (q (w 0x303c000894100aa 0xcdc2bb833f10be 0x2dcc4e3875501d2 0x136403b89a503ea) (w 0x124428c804d0096 0x1340fa80fb004e 0x3a419b84d910be 0x4a401b40ef8096)) (q (w 0x176c0a580fb897e 0x7ec3d487930f56 0x122c074869700ee 0x40c47b185131c2e) (w 0x25c218885f0a2e 0x303c0a4804d03ea 0x13644d7860901de 0x1edc2ed410b8096)))) (q (q (q (w 0x2f4c3cf83ef01f6 0x122c81884310216 0x144c28b80971c2e 0x3a419b80ef0732) (w 0x303c4d786090d2e 0x1dc0fd81f510be 0x13602584d9009a 0x12c0268b1b0e89)) (q (w 0x20fc62d826280ef 0x235c3bf409791a6 0x303c057874481d3 0x16ca057c5df00ee) (w 0x16b40f240ef946e 0xcfc4e48c4301de 0x2e6406340ef8aee 0x3bc3d48ee306c2))) (q (q (w 0x1a4c5178335015e 0x1248078bb50c12 0x1dc6078745001a 0x134364804b0bbe) (w 0x2e4c07680c8801b 0x120c74240499596 0x1edc0248df9091e 0x23c33c87a90bf6)) (q (w 0x2e4c0768007022a 0x3442f8acb09f2 0x1bc39d40778096 0xcc681808f0a3a) (w 0x3a145c980ed000e 0x217c56584f900ee 0x154a047c04b001a 0x22fc42c89b105ca)))))) (q (q (q (q (q (w 0x139404786a30ed6 0x2b2c058833f09f6 0x8bc27c89a50eaa 0x217c5c98077138e) (w 0x1562047c04b001a 0x1d54364845501d2 0x2f72057c9c9045e 0x3a12063c6a321e2)) (q (w 0x1e7c4e480c7015e 0x1d54117808f0092 0x2694272804d138e 0x13e45c980b1067e) (w 0x12c006885f1596 0x339c468404980ee 0x3a143ad891508aa 0x1e4c50d89c908ba))) (q (q (w 0x2c403b80490f56 0x217c5c98acb01da 0x3427284f9134a 0x4025804d0d92) (w 0x249a024cc53001b 0xd4405d404b80c6 0xfd43e7880b0bd2 0x154c2a880430212)) (q (w 0x23440ab883710da 0x15843608b1711a6 0x1d6c14182cb10d6 0x73c00689948087) (w 0x1841c98be0801b 0x1f1c40587fd0bd2 0xf40a883f50f9e 0x342f0403d81b2)))) (q (q (q (w 0x17844d8400d8092 0x249a024c995039e 0x1242bc85bb0086 0x4d44d284e9064a) (w 0x44a089c900c6 0x25bc4ca81cf138e 0x26540e789c70f56 0x1363c989c68093)) (q (w 0x2452024d0d10091 0x4b404d8569012e 0x1e4c4e4800d0f4e 0x2d4c3d480778002) (w 0x25e62d8bf8811f 0x32c666883f1caa 0x26940838259118a 0x15a40008941138e))) (q (q (w 0x25c29240af801a 0x1fdc2fe8637083a 0x8bc32e828309de 0x2bc0c388c5109a) (w 0x15a44d2810704b2 0x2d4c04789c7001a 0x2d4c66680011282 0x29204bc00d014a)) (q (w 0x455740a5801a 0xd419c40af8f3a 0x40d2057c65d015e 0x61c29290df00f6) (w 0xc424b81dd083a 0x13bc2e180af0066 0x19744a0851719ba 0x20fc4d28b530196))))) (q (q (q (q (w 0xe8c2bb88d3109a 0x271c0838ba7067e 0x24544688a83011e 0x1ecc0968569014a) (w 0x1e744e4800d0092 0x772057c001012e 0x217c127819d03ee 0x2e9c19f865d015e)) (q (w 0x2a0c04789c7020e 0x15a4052891511a2 0x3402487b3025a 0x404b879d1392) (w 0x1ad433f892a815f 0x1a3c19d838b03ce 0x2bc2fe85b919ba 0xe8c5d38577067e))) (q (q (w 0x271c5a98941020e 0x221c54189a5011e 0x15a4052891511a2 0x3402487b3025a) (w 0x404b879d1392 0x23c18a8d7a811f 0x2aac62d408f94f6 0x26c4000808f0092)) (q (w 0x16ec79e8c5e812f 0x25c3ce8bc8814b 0x130409585fa815f 0x2ee1bb872107ba) (w 0x1f7446a88a1025a 0xe542f1857711b2 0x2acc0478aab05b2 0x44a08569015e)))) (q (q (q (w 0x1edc3d9879d1392 0x271c0068049012e 0x25c3d989c300c6 0xdc0d68d5a818f) (w 0x4c40f5829b03ba 0x1724306896f018e 0x178c3b58577067e 0x152c04789c70cb6)) (q (w 0x2bc55988d11506 0x1e744e480010ad2 0x12404b87b70f66 0x394a063c00d00c6) (w 0x1a546f780070046 0x2a5c04783370242 0x1e7402487b70262 0x16e2064c001012e))) (q (q (w 0x28b402480c90c46 0x2acc4688a83138e 0x1e744e480010ad2 0x18c04b87b70f66) (w 0xb6405d40c9801a 0x32446c87dd1556 0xe54063854b0aee 0x23544508b2912de)) (q (w 0x4b42b480af1566 0x271c02487b30f6e 0x2724006808f00c6 0x44a080970f3a) (w 0x2be04b87b31386 0x2bc4d2844b1a1d 0x18c4e38097020e 0x125a031c049001a))))))) (q (q (q (q (q (q (w 0x173430583f703b2 0x3e6c2d185070d7e 0x3427c85951d46 0x1243d987a90f3a) (w 0x1edc0b5896e812f 0x1ecc09685e100c6 0x26943ce89c9001a 0x8644d84097812e)) (q (w 0x7044e340af9386 0x169410789c28177 0x2ae434240c79362 0x9a428340c989f2) (w 0x117c66e858c8197 0x3e6c06480cb0a36 0x12400684f90186 0x7044d240cb80c6))) (q (q (w 0x235445080c70196 0x27242f1877f0aee 0x3435f812d0ad2 0x23c04b89c7045e) (w 0x26940578982818f 0x23c2d280c700a6 0x271c006812d012e 0x7401e8b22815f)) (q (w 0xa0c3fb896f06a6 0x20dc42c89270aa6 0x231445f885315be 0x9642bd8f3d09de) (w 0x44a083251362 0x18c00685050ad2 0x12404b89c7045e 0x2fec2f1401d934a)))) (q (q (q (w 0x15a400e879f1392 0x25c4e3822f001a 0x1b442bb8506803b 0x842f180151a16) (w 0x27243f78f9b004a 0x7402984f90792 0x271c11780af0cb6 0x23c024800d0ad2)) (q (w 0x93a00ec09700c6 0xc40d8814904d6 0x8b431b81dd0852 0x196c1648a6f030e) (w 0x15a40008941114e 0x4b4031808f0092 0x1b8a01ec9c9001a 0x17f466a803d0b4a))) (q (q (w 0x270c49382830fee 0x15dc3d5807709de 0x2694031808f1282 0x4b44e4877f11a6) (w 0x7404d8c430ad2 0xf60008097001a 0x10a057c5a5034d 0x249c277896f007a)) (q (w 0x2bc140865b0d0a 0x310c3bf88d51142 0x44a083251392 0x25c031808f0ad2) (w 0x7404d89a5025a 0x7600e8793001a 0x1e9c4e3809717f5 0x272201ec54b003a))))) (q (q (q (q (w 0x4342879b0692 0x1e9c01e8655011e 0x26c462d8063003a 0x403c20d403d812e) (w 0x2be01a87450c16 0xdc8078c1517e9 0x1e6c27c8f9b015e 0x1ed402480c3001a)) (q (w 0xd2c28940af8002 0x1e9c32a80af128a 0x1ed427c879b1392 0x23c031801d012e) (w 0xf44d280010092 0xb241ca8252803b 0xcfc4e1874f12de 0x16ec3bf88d90fba))) (q (q (w 0x178404787ab1362 0x1e9c096809b134a 0x25043c989c90ad2 0x7408389c70002) (w 0x413c14a403d801a 0x1dc6a8896f00aa 0x249c141836f067e 0x16ec3bf88d3106e)) (q (w 0x178403187ab1362 0x1e9c096809b134a 0x25043c989c90ad2 0x41c4e3874d0002) (w 0x196c00c800d003a 0x25ba01ec08f007a 0x27242dd84ef0086 0x26942bb87931362)))) (q (q (q (w 0x26c3d5877b124e 0xc9408389c70bc2 0x18c00680011282 0x7601e801d0d46) (w 0xf64cd86d71325 0x1fea021c00d0175 0x7400680011376 0x1d3c1878d450efa)) (q (w 0x284c1e989270c7a 0x2e9c19f800d0ad2 0x1fa2024c8d11506 0x160422d8e11052e) (w 0x26444cc8fc311fe 0xd5402481350dba 0x345a68ba701ce 0x25041ca877d003a))) (q (q (w 0x234454181cf0002 0x15a43b087808093 0x18e3be801d001a 0x3f4c4938a991f71) (w 0x124469887f003a 0x18c4688a831426 0xf4c0008941072a 0x41a024c00d0ad2)) (q (w 0x2702024c049001a 0x13bc0258283021e 0xe543d38f2b11a2 0x26c4d2801d0bc2) (w 0x342b48049138e 0x26fa024c0011282 0x242a024c049003a 0x260c4768f15189e)))))) (q (q (q (q (q (w 0x3cf44b58b7910fa 0x270408389b11386 0x7400089411f52 0x1e4c4e3800d025a) (w 0x27243ce8053134a 0x1244e4879b0092 0x7a2024c01d137e 0x434002404b9072)) (q (w 0x411c76c8c5a800b 0x272446088d310fe 0x343cf85690c7a 0x18e000801d045e) (w 0x4d44cc803d1321 0xf60e7800d0ad2 0xf418580630e9d 0x272446088d11506))) (q (q (w 0x15a400e822f0f3e 0x2692031c9c7001a 0x249c031804300ba 0x25bc3d5879f001a) (w 0x1244b740438092 0x1edc02187b500bb 0x252021c04912de 0x10c00e85e10f6e)) (q (w 0x26c431e82d480c7 0x1ed43cf874f1a9a 0x343b2896f062a 0x1de0318049003a) (w 0xa0c3c98c611391 0xe3c00089410086 0x744b8897300c6 0x269402487ab09de)))) (q (q (q (w 0x271c024c00d0136 0x8bc2f1407780ee 0x15a402e879f1392 0x18c02489c7001a) (w 0xacc0c487ce811f 0x13c4476807b0fd2 0x1fdc06482cd09e6 0xa0c7d486bf1216)) (q (w 0x20fc03b80011282 0x10c413803d11a6 0x8bc46088d11506 0x18c02e879f1392) (w 0x271c0068569003a 0x162c2bd89a50092 0x10c5df808f0aee 0x8bc46088d11506))) (q (q (w 0x342b4801d1392 0x1244e3805d0f3e 0x2b8c823403d80c6 0x21fc4e1803d1366) (w 0x1e7c4e488c111a6 0x74000800d0ad2 0x18c117805d00ee 0x1782000c05d0f6a)) (q (w 0x4702400d828a 0x14bc42a401d8f3a 0x25bc4858e6f11da 0xc444ac85e11392) (w 0x400e82f91282 0x319a01ec9c30f3a 0x9844df83d90822 0x270c1a183911216))))) (q (q (q (q (w 0x229c4b7800112b2 0x17843ce89c9007a 0x89424d851c807b 0xedc2e0806f1de2) (w 0xb4c175894111da 0x7401e896f1216 0x762f087650002 0x25045c88a9111d9)) (q (w 0x1d3c33682d305d6 0x43ce89c90592 0xf64b7801d1216 0x343c2ca8b131d45) (w 0x76000801d09f2 0x36ec46c87dd04a5 0x744d283430722 0x25642f0879d1392))) (q (q (w 0x25bc4e1803d0002 0x64452388dc803b 0x36ec46988d1107e 0x104120403d934a) (w 0x165412a8cdd1a52 0xf45a984f91a1e 0x25043958b5b0592 0x3408d8d7b16a6)) (q (w 0x27242f0800112b2 0x260a006c01d0f3a 0x3454c803d8c82 0x325c631400d803a) (w 0x25644a0828b1bca 0x1ecc006401d8002 0x3429485e0801b 0x10ea020c9b1001b)))) (q (q (q (w 0xedc00c80751de2 0x34000831d00de 0x110c05e40439c66 0x1760008fce8093) (w 0x3802031c00311a1 0x10203ac8ab093e 0x2d4c555407798b6 0x1ee00080771522)) (q (w 0x3e3c03d800d1279 0x16d203dc07b001a 0x124801408f80d6 0x1f0204ac00d0082) (w 0x223c4114097801a 0x17c37b808d12d2 0x2df44688a83012e 0x2544e381cf045e))) (q (q (w 0x1d74006831100f6 0x17e00089591392 0x223c0e78ead12d1 0x44ac89c70086) (w 0x24846904043801a 0x286c3a18d8f161e 0x1240478b490a06 0x17c16d8c430086)) (q (w 0xc4403d800d0002 0x3463640439392 0xc440068a568093 0xf5442f8e0e80bf) (w 0x31ac046c06f0ebe 0x1040218c4f00be 0x17e68880408087 0x1472047d0d10085)))))))) (q (q (q (q (w 0x11246a182a51de2 0x1d3c006831d0002 0xfe204ac06f0622 0x1d7c154885f1606) (w 0x1e4c04a801903ae 0x23c18e874f00de 0x3400083110086 0x23e84c801c8087)) (q (w 0x23a00ecb150039 0x2724000872b05b2 0x2a6403d8b48811f 0x1d5c047409780be) (w 0x34117800112b2 0x14cc5b188e2811f 0x256441f890709c2 0x41cc4a080410002))) (q (q (w 0x23c02989a50af6 0x23e0208001138e 0x1cac3ae801d1e55 0x25643d387931392) (w 0xb6403d800d0002 0x23c021805f1532 0x1ec02f80431532 0x11a43c98488803b)) (q (w 0x28cc23c8a8d0116 0x6941528ae900e2 0x1d0c195815b02c2 0x2ac404b80750cc2) (w 0x17c54c801d05f2 0x76021807b0002 0x2654021853d0081 0x22458c401d803a)))) (q (q (q (w 0x3ea43b287a7025a 0x29144208881011e 0x2504145801d00f6 0x418c16c800112b2) (w 0x10e54c890b0002 0x3484091808b00e9 0x21fc30d818714da 0x27242dd80f311a6)) (q (w 0x3ea42b480410002 0x7409682f900f6 0x3ac227876e8113 0x1e4c4e38fed0af6) (w 0x2ac431e86610112 0x340218a99132a 0x22600e85690082 0x2a645cf82f9011d))) (q (w 0x1ec00680530136 0x395c195401d803a 0xbe4797864d008e 0x269404485050086) (w 0x1ec4df807b003a 0xec0410a1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2039995),(1,229256563482677),(2,76171514123193772030632089),(3,981874339568910491),(4,981891931754954907),(6,16711950528),(14,136902084042904),(15,8301994215352139350172),(20,4612231011160864235561),(21,13503521126143666995231),(23,222656339492894),(28,13020446739),(29,11437260579666835709971),(30,1013427027569975465),(31,1071986469458370723),(32,16711680096),(34,7748633174526719900415395639951400),(35,64079857656638373778096279),(36,136903426375872),(37,23576193511987594215571486),(38,17114800252),(39,116011497177239),(40,116011497177243),(41,2089179),(43,11363487116369768685587),(44,1058472919313989790),(45,520008948342187202870274350437776786628644),(46,1144051209583624360),(47,16711745728),(49,210564865810485),(50,1040448626005057685),(51,9335011871381756256312),(52,8744797139563191902377),(57,8781690621113876734121),(58,5050889508109426331045696722190488),(59,16711680152),(62,13909390027611965939753),(65,905329640121639065),(66,72846303901342956650922153),(69,89620802109591),(70,9335174014714384818329),(72,100066498166935),(74,76171514073647579798085785),(76,7859218305039585222809),(82,38388007008282538612105307),(85,596755108429326495972593049753),(86,8301863596116719902856),(89,2040020),(90,470971068452288864616945774135621154340898),(95,14020579407059661627483),(96,8670884048183659610267),(98,1148547663124029642),(103,8560329705972921983145),(104,1049465171914481850),(105,7416460412427028340857),(106,8523220010406088187967),(109,7708172341677884655314751455977554),(110,1013427026294808729),(112,13422764117),(113,8265100722255575720089),(120,122608902586519),(121,945858734049574475071367364702),(122,918840439607877802),(124,1144028117692047542),(128,109416420300850071308353578),(129,17114734713),(130,11806208974138999439391),(131,15704498285),(134,959382731254735001),(136,945879886451073128450752921631),(137,38388007003780588252258407),(139,100616455331999),(147,29017651170518961222033452),(151,596751481651863140787316555929),(153,7859218305040390496377),(163,9371508998777810174012),(166,459390804176461861),(167,8744747599968431595675),(169,7859263334435567181881),(170,10625756950164750401559),(172,945879886451073128450752946223),(182,68009198638809090744451225),(184,8043636202882110611607),(190,53174961403066621398457646538876485656),(191,130303403532450),(192,631420149095897933972839309467),(194,626468692387714443092813988003),(197,13208364209916566904867),(198,14020097521898593099821),(201,112712425496743),(202,66498779238544706291056793),(204,68311208678732970272776350),(217,1148545463832142019),(218,4706088541220902511881684694409369),(220,53175367128029112304420964251843616821),(221,8560329698827304501417),(222,1315105519970877477),(226,574474000815793686336643604616),(227,732897077432204853901338640392),(229,596757225156414555084433989785),(232,574474001110883036473429614745),(233,8633932013241286017178),(234,918837140468826260),(238,628946084140271246017618624678),(239,315820422525078769085299325576914874433689),(240,8560118007651766681736),(245,1044962122311393471),(246,8523341629039725543619),(247,136352864542825),(257,13355938164705535279146),(259,72846562344937562890952873),(260,990909028157956249),(261,9371810783939551117471),(264,126941897095516477280682037),(266,72846340961487381234901150),(267,314470926191660845255132454953),(271,574468561166168297214259200153),(279,1835103),(280,14093884496544566485039),(282,72846488553457668425375913),(284,8560329685081529950377),(285,131953275003048),(286,933443363427695248238396645406),(287,1720444884831944751),(288,1058472919515340958),(289,927844889882189994),(291,1085496717980606639),(295,5152306513329557579990801675894954),(301,111225861386504544165683241),(303,4686036005154961711164),(306,14020088513048997175325),(310,14094456518576549871798),(314,873797844385079445),(335,8117526763068829540517),(342,9335119983615632097433),(346,8892375605649040023688),(347,7748449979048348620404822249521246),(350,70126220951329077441519767),(354,36573843236356631646584852),(363,1053968769662337179),(366,855784546662342809),(369,136353670447162),(374,68009936540085690169499784),(382,101717107974265),(387,869298094726267039),(397,1058472919918264490),(398,75263897371727973898723464),(403,13873032523899659558968),(404,1148531167026667686),(405,828762947891519640),(418,1144037462735388731),(422,1148550411634155683),(423,11363487112521276825641),(430,96718677674059264596246557),(433,112163139592379),(434,7951496880412847521809884244312120),(437,136905372278937),(442,8523413669039429681315),(443,105564391481393),(444,69822882502625414641688712),(447,864795044787560597),(448,65894058083342404176658583),(449,1765473183786131486),(451,8523418196279563821224),(454,1697989016618508348),(460,990909029030469794),(462,1067465274222354605),(464,945879886451073128450752921647),(465,1711496509650845788),(466,23576414949485369715179550),(468,113262651236539),(473,123153691680859),(475,959367338091905177),(479,626468692387831547679516893337),(483,337599988720112856326614842418943753019496),(488,8892375605648972603550),(491,824258248953847956),(497,8523418180336443785369),(499,8117526774614573990041),(500,9408920470160737034395),(505,40047821170884084532438915312965214376),(516,8301940162808614428822),(520,139654083764327),(524,38387859393794252613476408),(527,1013430876397363351),(528,1612349146718330947),(530,109959283810407),(537,8633950029289935356063),(538,990909029768831124),(544,72846488535426225875116201),(545,9335174014715727093913),(546,9408893442512773202079),(551,115159039764360690398330940),(561,72846340749793457857699976),(562,314470926117855854012028952617),(571,66498779274589997729366169),(592,1747465382212231196),(593,72846488553457669969150128),(594,1067474619869798548),(596,1711436585125814331),(600,959378883769442473),(603,628946084214071732561583095975),(606,69520392788800026073931929),(609,41875712499088505114532113074734694442),(610,309519166034501305907796254773),(611,76473229051248967887052953),(613,1121516718034165913),(614,7158160952250988773529),(623,70126183976784384207691929),(629,13624737989),(634,14020579407059728474165),(639,8043636202882311872663),(640,77078319276470423451599022),(644,990909030104391880),(650,1148518522038804630),(657,1044962122311262411),(659,8560329705973593211079),(662,963232807665821541465424666670),(667,68009235419694051460546696),(671,794719),(672,14228070425),(673,13422764129),(674,8154420262762396008596),(675,14094177263506634522715),(678,15034212527),(683,990909029768667298),(685,574474001110883039772300050585),(686,314474551308705530535108558884),(691,1013427026294677594),(693,14462819373070820950046),(696,1720480069539733611),(698,7416415369282519769236),(702,104575662488404121520398365),(706,113262651236535),(707,7416352313939464470676),(708,1080956278068961333),(711,38388006900180751506399285),(713,4021836106215918444572),(715,1693479915003781176),(716,7527113854721228750996),(728,9408979009807859679388),(732,124809335447700),(735,963232807665821543664447922222),(736,959370087005331609),(740,990909029500231842),(743,1720444883556589615),(745,140202833862830),(747,105565331071033),(748,136355549610089),(755,136350717059177),(758,8671010170415783207082),(761,136355549347945),(779,1148548761762881719),(782,139654084771951),(785,1040456322788008085),(788,70428452338683138773803170),(791,8523323608043005337753),(796,9298240005718479437935),(802,1044962121035882659),(803,9335065928325274181785),(804,9408879919618994905257),(805,981888633555632283),(808,109962438058089),(826,933445177037821636662268747858),(827,8634112164369112358984),(829,9335119983615631859876),(832,105564391546937),(833,1787965339506991138),(834,136904768495769),(839,76169411041232688092758165),(840,9408897950512796254391),(847,959370086871015577),(851,1139527817203384482),(862,139104396091548),(863,138554573168874),(870,9371999915327724838936),(871,309521886523423805695465054264),(879,309521886523423805145373671453),(883,14093884496543895527471),(884,623994324130717185556929380549),(886,5030517960476306921193488325591202),(887,1835081),(888,1085496716369977517),(896,8671014676765800259753),(917,1144019870952112191),(925,1835160),(928,567642500436749982214277302694852273037362),(944,139653682085999),(953,12215287859),(963,8302034753246813757593),(970,13872816333525359730792),(990,72544183289037726044979325),(996,37783433413506082359967800),(997,216058464321554),(998,216059135492124),(999,218257487577106),(1001,220457182003228),(1002,8892344063958369771673),(1004,3449209),(1005,3481897),(1006,3547457),(1010,213310356422684),(1011,2878034374362090684444),(1012,217708402933788),(1016,213860246470686),(1017,824258248953856148),(1019,1896082519909613618),(1020,3514715),(1034,96718529974004236287385648),(1035,3219749),(1041,1711436584052072507),(1043,14020088513050473570349),(1046,167680758104094),(1050,3416373),(1051,3449141),(1055,3449143),(1062,3449175),(1068,3383643),(1071,14295916706),(1077,14093884496543291547703),(1078,3416411),(1079,1878068121400131634),(1080,3219821),(1087,3449191),(1088,3481959),(1091,3416427),(1093,3481963),(1095,1135030266031145053),(1098,3187055),(1099,1139540462862434485),(1100,7748194942241286634894014892326942),(1104,3481969),(1106,96718234826097957422948393),(1107,136904701452472),(1109,828761848514101396),(1113,8781690634857973596329),(1114,70124486763725866201800840),(1120,115461271264321231934931038),(1121,76171182144862937689981130),(1133,9298113881829974696000),(1156,1085496718383702182),(1158,116556621914203),(1161,70126220802706440843501704),(1169,15033630841),(1176,14228111443),(1181,116560447348790),(1185,8892402627248079364297),(1192,123160269250711),(1194,14020363234275937181756),(1212,8892371085554523357342),(1214,14228717689),(1221,8781695141208057634979),(1222,129207784612002),(1227,138554573168797),(1235,945858734049574472872344109150),(1237,1085496718316200105),(1244,1013427028241064093),(1254,127008827957397),(1261,12483289211),(1267,9372026984762365821119),(1268,14093884496544566616111),(1271,1835129),(1272,136355549855849),(1273,122608030015637),(1274,2089050),(1275,68311909709049317496742046),(1276,15034024057),(1277,864791195288543289),(1279,959382182505652377),(1280,1720444884831707167),(1282,1693419987928932408),(1283,1032282),(1285,11363739320698083385380),(1286,215509513912350),(1288,93698466445658612862214182),(1289,14020088513050138124341),(1293,139104127639708),(1294,76776087826061567611822249),(1295,3383607),(1297,37783433413503882531143736),(1298,37782916652443498103365680),(1300,1720444884832100431),(1301,846779545894019226),(1303,140203773485214),(1307,139101912670395),(1309,14698569890),(1310,1040445327000658083),(1311,15772475602),(1313,8302034749398321799328),(1320,1032561983153073371042615279634),(1322,8228238765902617837719),(1324,918840439406518426),(1325,1720444882751332411),(1326,1139534415078768788),(1327,132507192058014),(1329,1071985917487964323),(1330,1040432681274646678),(1331,8301994212603360493704),(1336,8301994186211859808392),(1337,36574175502958530512158776),(1338,3383679),(1340,38387896323316145659035704),(1343,869299193969549462),(1344,1148524020402397338),(1345,3416445),(1347,70126036245185464259338376),(1349,126941897095547263807578165),(1351,1139515171880214682),(1353,14094177263506634522718),(1357,990909030104408265),(1358,160950945671164982053787009060),(1364,1148524020133961878),(1369,945858734197148425462020522078),(1373,1711506405054054460),(1374,8523323609692205654185),(1375,1071984267951423590),(1376,131951596871792),(1378,1121523314298642585),(1380,8560329698827103183043),(1382,15385134053259261534258),(1383,869299193969500329),(1384,1085495069048692899),(1387,14020088513049064382517),(1388,11806208973589176557600),(1390,11437274093764252966934),(1392,14093884496543090221087),(1396,1121499673590669476),(1397,11437274092115052650518),(1398,1720444885033402465),(1404,1071983718196240547),(1406,1058449279075770522),(1407,631425591512845717163984273591),(1408,1720444884228071518),(1409,1135019818925662394),(1410,8892393620597372223599),(1413,109963646017594),(1414,6003873048565644573454822088712200),(1416,945879886451073164184880848927),(1422,8560329705972318003366),(1423,959372836119945369),(1426,58337681405931763935813792),(1430,7859141737248246145160),(1432,119857237680279),(1433,105561236906037),(1436,8781695141208057520291),(1438,38387896323314496458965048),(1439,1835208),(1440,1720444884228038747),(1441,72846488539946319787458718),(1445,1711489362824798267),(1447,6789221562228831101064),(1450,128656686538949),(1451,76773873942032803559751850),(1452,105565196853305),(1453,102266796671027),(1454,140201558532279),(1455,7084401006900703273116),(1458,8633941019887496151101),(1459,106115154305177),(1460,1144028117692047546),(1462,9371950397727291424942),(1465,139103053717676),(1468,1835033),(1469,1040435979809480854),(1470,115459500160690985425125470),(1473,1040435979876753577),(1476,1062978719843999914),(1477,1062978718837366954),(1479,71637414930178279128506504),(1482,1720444883825385566),(1483,309521886043763423784488026186),(1484,855786745685713044),(1486,1711436585126076507),(1493,628944875251318076495273345175),(1498,873801142920011931),(1500,1139539913106489500),(1503,14020088513049399828509),(1504,1067481766225600674),(1506,132507057873052),(1511,1711473424000327788),(1515,569519822696309952988145057944),(1518,115461086585174478713471070),(1519,16711688288),(1521,1720444885033402430),(1522,14020097521898660306997),(1523,12416639145),(1525,16644833432),(1526,1711466822836650043),(1534,109964048670784),(1539,1071984270166769859),(1552,8707921675710759395486),(1560,8892402629444485013660),(1563,13423018105),(1564,959372835851509917),(1570,14094177263506634293307),(1571,105565599555647),(1572,864790095776915513),(1575,136902687924377),(1577,1835220),(1580,99517682000020),(1581,1245281),(1595,1085496718383702214),(1597,116561118437440),(1598,1736825),(1603,128657827389637),(1606,29017208394613598349262876),(1607,98966247841844),(1613,126452360945775),(1615,131957099847791),(1623,1638521),(1628,4132561623149539852316),(1630,7158165462447820128407),(1631,29017651170518961221894172),(1634,13909417057456738754619),(1636,11437233557518980341782),(1640,2031816),(1642,105561639608375),(1643,869297544701878422),(1646,98966449619093),(1648,8781690634857772146863),(1653,72542633564371649588830312),(1655,131407411994782),(1659,1040456322787778709),(1663,92367097372725),(1664,1053954476615459010),(1667,11364045560524539576340),(1669,72544109475046431921832072),(1670,1720444882952659003),(1672,1638497),(1673,13624737991),(1674,115154685747236362636640330),(1677,1245305),(1686,105563922063512),(1690,1067456478330593434),(1692,8892375602350102462600),(1693,139101912670389),(1696,138554371817629),(1702,136902688047273),(1707,732891939128536614101915607076),(1713,1062978720179380399),(1714,1720506457818644542),(1715,14093884496544566878287),(1716,869299194237984938),(1719,36876702078740270359707698),(1722,1751970081485447198),(1724,309521886043610281603397730324),(1727,1720444884228071486),(1728,1396151622304178207),(1735,71335294362929935181734050),(1742,864793395117137981),(1745,68009198652322638539915417),(1752,1080969476504428716),(1757,210015244476478),(1759,1720444883825385534),(1760,1720444884832018511),(1763,8892402627248079167657),(1764,1720444884228071515),(1765,10403119255),(1766,1040437629345521833),(1768,1071985919434211494),(1771,102266259726501),(1774,210015244632155),(1775,130305551278274),(1782,122609707712663),(1785,1085494518957334697),(1787,1067465274222354596),(1788,112162871140533),(1790,8707921672961711890595),(1791,954870333856481429),(1796,23576045938032805247467550),(1797,8560325192478562525320),(1799,990909030104211609),(1809,11806407135271785529389),(1813,1040437629546848425),(1816,111225787599531549473120301),(1817,136904768413849),(1824,14020390286112150470748),(1826,113945870734172119932272669),(1827,94569275646117),(1830,11806407135271382786080),(1838,855785096552456355),(1839,959370086870974617),(1842,11476992165),(1844,1711436585125765173),(1849,810737553594581141),(1850,1148520721666203814),(1851,1720444884228071521),(1857,1148547113099509926),(1858,1062978718233223331),(1862,8855509136350269907053),(1868,8228198220861722239142),(1874,1080992568865448047),(1877,68623971425746554798507030023783464990),(1879,4686036004055584088123),(1881,8781695141208057634991),(1882,70126220762172394527023240),(1884,864788446912536744),(1885,873787398823288983),(1892,123159530414173),(1894,107212988154007),(1898,860289794953273506),(1900,959372836052836505),(1903,855784546259771547),(1905,123709890928812),(1910,2367765),(1911,1067454278904684692),(1912,9298154414233064259749),(1914,1067477920552427668),(1922,1085494517682479270),(1926,126455112474729),(1933,9408879925118163730598),(1934,614082641869839596455638401188),(1937,959370086870974621),(1939,1139510223138218132),(1940,1058459173606678686),(1943,136902688039081),(1945,8781708641010212880551),(1953,1148547112495603902),(1957,1040435979809628329),(1961,1040437629076971670),(1966,1013432526000767172),(1970,113811936993429),(1971,1148548761964175519),(1972,9408767319731363627158),(1973,96718530190178667869995049),(1974,1148547113099706558),(1979,12215083159),(1981,102815747006615),(1983,29017651170518961557438492),(1989,1139540462862434491),(1994,15033426015),(2004,15705358435),(2010,4686036005156035461182),(2016,17046675579),(2018,1067459227311104173),(2023,1144037463138140328),(2026,76775940211555689762717816),(2028,1062978719843868847),(2032,16644735128),(2035,14020606488581078204476),(2036,136353670168696),(2038,138554573144173),(2044,105565196886077),(2047,7121267470700773654676),(2049,1736801),(2054,9298226471827102138524),(2055,986394983572717723),(2057,15704514683),(2062,1638552),(2065,113263121064133),(2068,128106930692293),(2069,959373385405841557),(2071,100067638714425),(2072,106663500767381),(2077,131955623403632),(2080,102264782921786),(2086,842274297670394025),(2088,100065759666233),(2089,873798943896707223),(2094,1711473424000327772),(2108,767580859659038056000489144342),(2111,940911205944674543591858061438),(2113,927847638459932822),(2114,17114792177),(2117,8633941019887630368831),(2122,959373384130699413),(2125,8301940156211544694937),(2128,72846340749794557503545480),(2133,1720477324451766382),(2134,1720514708115996782),(2141,55617340003330373889319048),(2143,855784545655660693),(2146,116560715784250),(2153,9371508999878261571646),(2156,9372022418482119016510),(2157,1736856),(2164,7084405511049885106344),(2169,4686036004055584063548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7400c808d0009 0x16024801d001a 0x252021d0030081 0x7400280430886) (w 0x343cd805d000b 0x10e0068a1c803b 0x8bc64780631889 0x104006800112b2)) (q (w 0x741b58043000a 0x1e9c4e3879b1392 0x15ec2278bec803b 0x2b143c989c71b3a) (w 0x256402989a500be 0x14020800d0002 0x141a24043803a 0x1260008959001a))) (q (q (w 0x1449340438086 0x131471887e880bb 0x180c3e787cb0706 0x17414287f70c02) (w 0x15f42a980b70172 0x23143b1863d09de 0x22fc42c88c71142 0x15ec00089591046)) (q (w 0x8bc00e89c30082 0x1e4c4df89c7001a 0x25bc0248053134a 0x10e02180771c66) (w 0x10e0218f2f00bd 0x256442980030099 0x2294485404d8002 0x270c4a08341009a)))) (q (q (q (w 0x7400089590086 0x1244b78005124e 0x1d8c3ae8a06800b 0x344200ec00112b2) (w 0x345bc88ed189e 0x2692002c041000a 0x2c7c265833f12aa 0x179400086671f9e)) (q (w 0x1a143d589c70f3e 0x23445418983000a 0x1e7c4e4839b0f06 0x44ac894118b6) (w 0x3629f8005003a 0x2564277857b0169 0x62c29f801d0002 0x21fc43689bf0842))) (q (q (w 0x234c46886ad0d56 0x326c00e8aed014a 0xf84574401d938e 0x15345eb832b02b6) (w 0x1d3c26580d100ea 0x3534453879f068a 0x1417f800112b2 0x270c00e890a8003)) (q (w 0x272431e8001134a 0x229c3d5879f0e9e 0xbfc4c187b51a9a 0x600285e5001a) (w 0x2cc0008bdf0009 0x600287b70dde 0x160298fc1138d 0x144d28755138d))))) (q (q (q (q (w 0x42808f6c800b 0x42808790801b 0x1a6c0608698803b 0xcd4325833c8083) (w 0x2cc2024cf7b0087 0x1360e982010042 0x17600083c713ad 0x265402e857f0f91)) (q (w 0x2e6202ec0010be6 0x17e01082f71bfe 0x3fb4002805d138d 0x342c4be89c480bb) (w 0x1743d28cd7002a 0x1b24379862700be 0x8400484450c2e 0xb1c02989a5004a))) (q (q (w 0xef45bd82c10592 0x44e2405f8002 0xe2417b8fe080c7 0x80419a80ed07d6) (w 0x217c02883fb00be 0xef41608b7b03a6 0x2fc4d940518002 0x2a0c440861b13a2)) (q (w 0x165c78688b1116e 0x185c36489c51f52 0xcf41f481210f42 0x1440d781610086) (w 0xb1c0c38053134a 0x41de82c10592 0x1e8c874873680bf 0x7466b8bea80eb)))) (q (q (q (w 0xdc2e984af00ea 0x182c31684330c2e 0x1d140b181af0c4a 0x41de82c700be) (w 0x1fe44648aba803b 0x3bd4498888f0aa6 0xcfc2db829d1bf2 0xcd43a28617201a)) (q (w 0x2c402886f30f46 0x140e981af1782 0xb1c02989a50efa 0x350435183bd0582) (w 0x14600e86bf0f42 0xcf409087270c2d 0x1afc02881610086 0xef41638053003a))) (q (q (w 0xb04180873a803b 0x22021c7a1077a 0x10c1f482d70302 0x740d1819b03a6) (w 0x761de8053058e 0x10e0e9804d09fd 0x3972026cd1b00c5 0x402028c3bd17ce)) (q (w 0x3ea42cb88b1110e 0x1b2437c8fed00c6 0x27bc031405f800a 0x17c30b85d300eb) (w 0x57408e89f71e36 0x5943a2805103ce 0x5c473a82c90092 0x14c1de801d0086)))))) (q (q (q (q (q (w 0x185c2e989ee80ef 0x21c4fb8f1b00be 0x1440f3815d0646 0xb2402481650e8a) (w 0x39d403b833707d6 0xef400e804302e2 0x39d417e800100a6 0xef400e804302e2)) (q (w 0x7600089c500a6 0x19dc31c85350985 0xc044e1844d00ba 0x37b474c8ce1013a) (w 0x13c42f83fb0802 0x7dc0f389a50e86 0x17c41248e750592 0x185c2a687a10f4a))) (q (q (w 0xd41de8381049a 0x1ef2021c00100a6 0x7dc37689c70c16 0x15343d087a50492) (w 0xef41c0824d0c2e 0x10c3a28053006a 0x31f2024c001003a 0x12476f868f0a2e)) (q (w 0x185c2a687a50bde 0xd41de8381049a 0x12600e804300a6 0x12417b8a5518f9) (w 0x15342f782491cea 0xef41c0824d0c2e 0x12600e8053006a 0x39d417b8a551fc1)))) (q (q (q (w 0x414c7f4404f8002 0x130c4e6860b0a2e 0x1d1402489e3009e 0x1e842f787a50086) (w 0x7dc12481e70a9a 0xef41c0824d0c2e 0x400e8053006a 0xb5c07680088087)) (q (w 0x9240d58335067a 0xc402182c70a2a 0x761de8053003a 0x137a021c00119a1) (w 0x484240498cca 0x1462938632809f 0xe62029cf0d0f29 0x17642f902b0a8a))) (q (q (w 0x19aa02fc00113e1 0x433840778002 0x226000866880f7 0x24ba046c00111e9) (w 0x43e2408f8002 0x25e00087be812b 0x252204dc0010f75 0x418f409d8002)) (q (w 0x2be00087c2814b 0xc82058c00112ed 0x47ea40b38002 0x2de0008f1c816b) (w 0x179a05cc00115fd 0x40f740bb8002 0x2fe00085d8817b 0x17ca060c00105c5))))) (q (q (q (q (w 0x1d743c140018002 0x7846d88b828187 0x25e2063c1a306f2 0x32632f80c72142) (w 0x31e009865f018d 0x2b40d180130191 0x40bc03140ad8026 0x32e63d80b08193)) (q (w 0x6f2068c04f1391 0x24ec04e40d98426 0x3a630485ec813b 0x250a075c6090e01) (w 0xbd445a40ef8dea 0x406179908281f7 0x33a084c0310331 0x195c15a40cf8cbe))) (q (q (w 0x43e1d78ace8217 0x156a08ac0250b31 0x197c0e541198cbe 0x2ae17b80aa8237) (w 0x82a08ec75b15c1 0x1d5c367412b860e 0x4c66758062825b 0x2e5a09ac75b0a59)) (q (w 0x1d642df413f8eaa 0x5261f581c4828b 0x2b5a0a5c2d102b1 0x2efa0a8c765000a) (w 0x26920acc765000a 0x28ec4d2415f89f2 0x58e23389a482c3 0x26920b2c46f1349)))) (q (q (q (w 0x16544d2416b88da 0x6062cd89a482e3 0x26920c4c5cd1349 0x3344d2418b8ba2) (w 0x6462d089a4819b 0x26920ccc59d1349 0x15bc4d2419fa01e 0x69e2b689a4834b)) (q (w 0x11c20d5c5731349 0x152c00441ad8a96 0x1e2a580068013 0x44a071c0dd01c5) (w 0xaec15e41138d4a 0x10601f8040835f 0x99a0d8c64308c9 0x6042fd4045808a))) (q (q (w 0x14dc52f41818282 0x89c0ba8737212a 0x136c564827303be 0x6f63ea842b0026) (w 0x24413781830231 0x15d42fd812501e2 0x9c0a08a7100da 0x114c20981bd1dc6)) (q (w 0x238c3ea801301c6 0x32c4f7853909b6 0xdf411c40918162 0x110477780270d8a) (w 0x1c8a08cc2f51356 0x2c720c1c71f08fe 0x2c0a0e0c60d0352 0xee422081190d76))))))) (q (q (q (q (q (q (w 0x273401b8cbd0546 0x3c140d781230c16 0x195c0e082c3057e 0x256400188f68233) (w 0x1fc11e41c585d2 0x3ae075800c80ff 0xae4154827521b5 0x375c31d898d0436)) (q (w 0x12cc2358a3d1daa 0x174c00680370c2e 0x13c3d287971ece 0x182437e869b018a) (w 0x254455441c98d46 0x16c204ac0950172 0x3b5444b898d0042 0x12d47a18461147a))) (q (q (w 0x182437e869b018a 0x6b40c98e988173 0x101405c8b5d0d22 0x13c4fa80950e8a) (w 0x182437e869b018a 0x10454780948173 0x13c0e480b9077a 0x1a8c06286fd0c12)) (q (w 0x7e43148a3e812b 0x25475983c319c2 0x249c30486fd0d36 0x41c4e340958d46) (w 0x29941f14095812a 0x183430582f720a6 0x64e3cb80748173 0x3d940d24095812a)))) (q (q (q (w 0x6aa0e4cc8716aa 0x9d20e5c1a713e6 0x12a0e6c009000e 0x16dc0d2404b846e) (w 0x74e1ff8d00839f 0x75e22884bb1c15 0x40720ecc19f0349 0x2d0c0da41df87ce)) (q (w 0x199413b803509aa 0x6d60c481a6806b 0x5ac34c41e182d6 0x79e0b081a483cb) (w 0x3a601b8f2901d1 0x7a60098665171d 0x290c01381491649 0x4965a781250246))) (q (q (w 0xd608d80330069 0x79208dc5b7034d 0x15aa0a4c6090dfe 0x49420441e58db6) (w 0x26432f80130286 0x7be3068b38824b 0x7de0b2860f0d31 0x30c453180230359)) (q (w 0x5ac0d340238016 0x7b620781ec83f3 0x2dcc28b80f70ef5 0x182100c6c3004e) (w 0x57c28b403b8076 0x8360d4832a8417 0x76c09182450799 0x48e0cd8e5d0586))))) (q (q (q (q (w 0x4340cdc19b0655 0x83e3a281db90be 0x84e4b782ef11d9 0x54c4b7421980c6) (w 0x27bc03182190c8e 0x197c0d7415380c6 0x6be5c18a650c46 0x31606286fd00a1)) (q (w 0x5de15181770165 0xfec6ef4219854e 0x8ae28e85170437 0x8aa116c06f0869) (w 0x1dec05786bd00e2 0x29d46dd89c88457 0x8ce1ca8d7e845f 0x8de3ad85c31565))) (q (q (w 0x1bc323821b0a39 0x86e115877b203a 0x34348458dc912bd 0x25d2115c5c31b76) (w 0x8ae11589731b92 0x86e10d8797167d 0x86e10d85a9167d 0x54e031815300cd)) (q (w 0x7260e581c90a25 0x4ac003423d82be 0x1dea0f8c1f11456 0x3c9c20987ad0d86) (w 0x9162d485c90a3a 0x6ae0d58c870349 0x5de42f81771e45 0x86c0a982450e75)))) (q (q (q (w 0x1bc122807482a7 0x1cea0a9c1530436 0x86442f42458f2e 0x92651e831a8433) (w 0x3f46e5811f16f5 0x9240d680e90272 0x242c0d889be81d3 0x3a44b789c91386)) (q (w 0x5dc1fd83d702ba 0x14742e4815f0cf6 0x1a8c10d80af14ba 0x1c43bd86b10d6e) (w 0x1c612281531772 0x1c603885a90e75 0x1b24538843f0c75 0x6c410b8f77137e))) (q (q (w 0x27244e1890b01fa 0x2bc000814112de 0x57c35186b102b6 0x2ee428e85b90b92) (w 0x54c2e08e0f0ef6 0x1c403782a70d3e 0x16a44f740718436 0x1c60c9806300e2)) (q (w 0x2be0af823d0a2d 0x3a64708a5b11f1 0x17a07ec2f5041d 0x32ba09cc0010c92) (w 0x16b4031804d045a 0x146a038c0711a76 0x57c07b80ed0356 0x5063ad854681db)))))) (q (q (q (q (q (w 0x2ee457e80210d4d 0xdb473986a68043 0x8666e802101ee 0x28dc1008d350ef5) (w 0x16dc8098ab281ef 0x57c28984eb034e 0x29d44e485a9046e 0x32405f874b115e)) (q (w 0x3a1484a415380e2 0x29720aec1630416 0x170c5ee885f212a 0x286c51b815d0eb6) (w 0x16a41df84c71772 0x57c28481a682bb 0x276c5be85b71b76 0x1342d4815d0e56))) (q (q (w 0x1d2c4578a7502a6 0x57605f80710192 0x16e442f84eb1bf9 0xb1402a85170a3a) (w 0xefc5dc8a1b067e 0x3bb401d41778b52 0x2b6416280df02aa 0x1cac4b28add0682)) (q (w 0x25ec4a6828302ee 0x287c3ee815d1266 0x2fc3a588af1172 0x1c406485e50a0a) (w 0x18c0a9804d0126 0x28dc033403b8f5a 0x3242d48a5d1536 0xcf206fc0710076)))) (q (q (q (w 0x279c1268a71000e 0xc4158874100f2 0x191400981dd19aa 0x17c0008283033a) (w 0x1f643a5863d1282 0x8dc46988d1107e 0x13940af885f0eb6 0x13406480df0e86)) (q (w 0x37e03889270076 0x19e02a8d0700cd 0x16e40138a8710bd 0x29c403384350a2e) (w 0xac4009818700f2 0x18f44a08001055e 0x20dc41f87d90e96 0x1cac057822b11a6))) (q (q (w 0x16a449380df16b6 0xec02680710192 0x54e038892681bf 0x55654d82ad1f15) (w 0xa0c51b80670869 0x18f44a0805f049e 0x234c41b87d90e96 0x1d6c2e181fd17ba)) (q (w 0x5543a1815f10be 0x20aec0710192 0xb1431e805f03a2 0x89484a833f16be) (w 0x1b4013840f1772 0x297454d851300aa 0x29a0bbc5a900e2 0x4c1208079027a))))) (q (q (q (q (w 0x250402f800120f2 0x20fc3ec874b00ce 0x57c6dd88d3106e 0x5745ad872b02ee) (w 0x3242d480df02a6 0x272401d804d00e2 0xee3cb87ad00c6 0x19e3bd814f0485)) (q (w 0x36ea053cb591679 0x170c3ad88c101aa 0x37e1c5847681ab 0x104c0108cdd01ed) (w 0x42ec03b40218a26 0x74c050809f08a2 0x134c0c481a70bf6 0x19c0f882270446))) (q (q (w 0x425403280f70402 0x1dec010815500da 0x103c2098a5d146e 0x1d2a010c5a90a26) (w 0x234c3ec806596b2 0x18d2033c05f01e6 0x2da44f38af92052 0x1de67b81a9217e)) (q (w 0x1dc02f8b330e95 0x8ac46987d9124e 0x272468d9095015e 0x297401d80710042) (w 0x10c2d48513081e 0xdfc25b816680ef 0x2ee450d861103e6 0x425400f8077147e)))) (q (q (q (w 0x103c52e8d1b00da 0x10c01085a90a26 0x1e0a03bc0710076 0x20cc53a8dbb039e) (w 0x23466e82e1052a 0x48a046c08f00aa 0x4c180801f02ea 0xe44046806d212a)) (q (w 0x23c142875d0682 0x256405a80b11392 0x144c207802100ee 0xec021807114ba) (w 0x10f431a40218b52 0x377428e86c915f2 0x70203bc1a901aa 0x23631e80010602))) (q (q (w 0x1d2c3ca82c9018d 0x1dc46987d9011a 0x17c75280a680ef 0x170c3ad807780ee) (w 0x27e18080c6811f 0x28603881a9030a 0x1f64050805f00c9 0x170c0478bdd11a6)) (q (w 0x1d0c01d85a90eb6 0x2724038885f02be 0x19601080431a36 0x23e29c80e911c5) (w 0x1de2e189db00ed 0x18d46dd843d01bd 0x22bc3648a751ba2 0x27c6248795167a)))))))) (q (q (q (q (q (q (q (w 0x19c2e181a9011a 0x27244ed85c300ee 0xec2d480651a36 0x217c0af87430086) (w 0x1eb403180710042 0x6ac28940218f2e 0x22bc53a81408077 0x18c01089ee8087)) (q (w 0x1960b281ec8043 0x1cda033c2870d05 0x20cc12b8a751aca 0xd041428293153a) (w 0x8cc4a040718722 0x25bc4e089c91386 0x2360b081d880ef 0x1ea050cc471afd))) (q (q (w 0x19cc55f8dd10346 0x323439140a7937e 0x2c60c58036815f 0x86031802118f9) (w 0x2ba05acc7d00c5 0x68c58e40af8306 0x692063c6090cbe 0x69206ac0cd0316)) (q (w 0x1d846ee40df9a5a 0x26c473b89c081e7 0x48e5668a5081ef 0x33c7a989cd0b71) (w 0x863d880208283 0xda032c15f00c9 0x53e0fc81a5019a 0x3da010c02113dd)))) (q (q (q (w 0x5fa07bc8af14ea 0x18247328b890492 0x5562c2862e82a7 0x1e944f7415382a6) (w 0x86010806282bb 0x844e34005800a 0x25bc27a89c682cf 0x2b20bac021000a)) (q (w 0x2562056c3010f72 0x249c3b98285003a 0xc4c0f4401d8042 0x182c042417784ee) (w 0xd2042c2fb019e 0x2f8a01ac08502ee 0x71447986cd11a2 0x13341c588f711f2))) (q (q (w 0x31c306860b1c56 0xba46e680cf0346 0x8416480c919fe 0xb411880ae810b) (w 0x195c1f9402d800a 0x16e46f9417789b6 0x604538806d01e2 0x1f542298413004e)) (q (w 0x5c432c8013037a 0x39c14c406d89b6 0x136c22940e581ca 0xe5c5f140e78cae) (w 0x3c608e81451aea 0xe629280390101 0x36a040c7b91385 0x2044d885bb09de))))) (q (q (q (q (w 0x22c4541886d0ce6 0x844e381070e96 0x1a3c275851c8103 0x15ec1c589b102ee) (w 0x25bc0a882110aee 0x10434d86990102 0x22c43ec89591506 0x242c05a874b0052)) (q (w 0x41c37586090d46 0x20601089c3138e 0x97c44a802b1d55 0x9942c1888d117e) (w 0x170c2778cb90d5e 0x358c4ac402b800a 0x8140b7827900e2 0x1c6251896f1216))) (q (q (w 0x120423d8d1502a1 0x25bc7fc80710056 0x170c4f787b909b6 0x20431e865109de) (w 0x185435181070ce6 0x8400289c3138e 0x1c63dc89ee8057 0x8c01c40819386)) (q (w 0x3c424c84a71382 0x1f343f287e7100a 0x21ac277811d138e 0x377436485c3047e) (w 0xf7a011c021000a 0x16c2a981bf01ae 0x14e462380230b06 0x271c27785c31b76)))) (q (q (q (w 0x84002874b12de 0x4dc77680608047 0xd3c14c83df0512 0xe600d816f04ba) (w 0x160409f84571d55 0x170c29c80390046 0x179426d8ac909de 0x20dc4e186150a0a)) (q (w 0x232c3ee8859109a 0x18f445f8a75023a 0x2f9446287d90e96 0x27bc01089c712de) (w 0x23143ec874b0ca2 0x2044b78ff917ca 0x271c4e4890b0056 0x8e0108927016a))) (q (q (w 0x13bc2e186751d55 0x87c01b402b915e 0x4c0928913010e 0x2d418980990812) (w 0x32bc01a8d1a8073 0x1714370877e806b 0x52c58885810fce 0x287c1328769031a)) (q (w 0x22c44578a8314ea 0x16e0108005138e 0xd601180351385 0x29d40ba89ab1525) (w 0x1445888af1506 0x43cc06c855c80c3 0x25043b983950b1e 0x194c44180ad102e)))))) (q (q (q (q (q (w 0x271c0db8615086e 0x13465780211386 0x13bc2e180610e96 0x271c7fc896f1386) (w 0x272401a89ef0042 0x2fa011c9270046 0x1d2c68d863d0072 0x28c0e09094806b)) (q (w 0x2b24073851d002a 0x232030c65709b6 0x7dc6b1803f0162 0x3ae2046c6eb0292) (w 0x195c26d8737048e 0x26630486eb0d36 0x67c52f860d1315 0x2562051c1ab019a))) (q (q (w 0x26404686510052 0x41c351890b02e2 0x8404b8021138e 0x20540df8a0a811b) (w 0x25e4b78959188e 0x5c40af80a300c1 0x28e1ca81b880c3 0x136c5648a3f00c1)) (q (w 0x28c4a089ef02be 0x1d2c31e8651012e 0x232c41b87d90fba 0x25bc0468a13118a) (w 0x2d44e389c31216 0x20401189270c2a 0xea030c021000a 0x35452f81ef033e)))) (q (q (q (w 0x136c564815f02e2 0x17ea01dc9ab0cb2 0x16e2046c18b022e 0x23452f8dc70392) (w 0x5c40af81a31356 0x37c2fd408d89b6 0x41a04bc17102be 0x43cc01b86a3046a)) (q (w 0x25c2db818b0312 0x1b426d808d0e56 0x10fc7ae408d8cb2 0x1cc01d80a503c6) (w 0x62401b81a104de 0x196403684db012e 0x57c0b880d514be 0x524610403b816a))) (q (q (w 0x232039c0d500db 0x3fe465780b50076 0x270c4f78021138e 0x2724011808100c2) (w 0xb42e383a48047 0x18745808d7f00b6 0x228438b89c11fda 0x844578a75116e)) (q (w 0x1042308a58805b 0x33bc01b89411d1a 0x96c3f880ff1622 0x1f943e688630992) (w 0x1c5c35186ab1ac6 0x13201dc0050c12 0x2c444a083a71b46 0x29cc39281e504ae))))) (q (q (q (q (w 0xcfc3e688630992 0xec3e4876b0b02 0x10dc2f283d3005a 0x29d445b88a10832) (w 0x209c13288af143e 0x25643a588b11506 0x27a43f3402d800a 0x25bc7fc81050b02)) (q (w 0x242c01683771c82 0x1f740b38265104e 0x22bc45c8a8314ea 0x16243a584191162) (w 0x8c38b89270176 0xe468d402d800a 0x6e201cc02d0cbe 0xe5446c88370fba))) (q (q (w 0x27c4a08a931516 0x249c30a85c31a36 0x144b780230e2e 0xb601681670072) (w 0x1435585810f91 0x27bc0168cae8073 0x3dfc30e8a72805b 0x3fb47f383a306b6)) (q (w 0x209c38b80b50a0a 0x2ec3a588b11506 0x3f1201dc021000a 0x230c363816b0752) (w 0x1dac4b7812708ea 0x1b43518a130f92 0x16244ac80d519de 0x22c454188270e2e)))) (q (q (q (w 0x18242f280bb0e96 0x5c401d80050042 0x8c49385050bca 0x59c05a802d02be) (w 0x2ec07b874a8077 0x1b2020c03b0046 0x162c35187e701fe 0xcdc19f8a230ed6)) (q (w 0x1e0c5ee838b033e 0x2a0c0328f95047e 0x1d2c4578a751162 0x359c2a180051362) (w 0x1044d8895902b2 0x2a0c53a88270076 0x16243a588b1115e 0x1c5c49380b50176))) (q (q (w 0x140b3802d0046 0x114088882c8077 0x3f9a020c6db0db2 0x11f45418827024e) (w 0x1d2c3e48a731162 0x8400287171fda 0x311c0a0826c808b 0xd404f807680b7)) (q (w 0x18601187171a36 0x80c30388270095 0x22c454188870cfa 0xc940d3845500c2) (w 0x28a42db85cb00b6 0x5c40af8b011afe 0x11405e89c11fda 0xec2f287170c3a))))))) (q (q (q (q (q (q (w 0x249c011802d02ce 0x8400280b50a0a 0x2a0c01a8174808b 0x11446988d10fb2) (w 0xec0118717124e 0x29cc0208724808b 0x37347bf89410ee6 0x284c3b5896f06b6)) (q (w 0x35403686a30f92 0x29d450f882712b2 0x22bc54180031142 0x14143a588b1116e) (w 0x59c0af8023124e 0x5c42f2803b036e 0x1402280b5005a 0x311c0a090aa8083))) (q (q (w 0x1a8c38c878100e6 0x1405e817102be 0x25bc05189408097 0x231401a809f106e) (w 0x39a442988b1009a 0x59c49386150006 0x1c5c02080bd0076 0x354120405b8046)) (q (w 0x18605a817102be 0xc02d88d10095 0x10405e806112b2 0x8c49380b5008a) (w 0x27bc01d8167005a 0xf0407540239392 0xb6010865f0482 0xee54187a502e9)))) (q (q (q (w 0x10605d874b1162 0x80c4108459005d 0xacc664814d032e 0xdc09e858700f2) (w 0x185436487070e12 0xda017c1b713ea 0x10a421581a10a6e 0xbc0f788b30c6a)) (q (w 0x222c14985fd0c0e 0x231c02a88370fee 0x25046c08d79118a 0x27c4b78ff902ea) (w 0x346c01a84ef0026 0x22c43a5863d017a 0x270c020803b107a 0x7408389c10f42))) (q (q (w 0x271c011892713ea 0x3200ec021000a 0x3dac351838b1ac6 0x256454187dd0ed6) (w 0x1d2c01488b11172 0x270c4e380bb1216 0x14010896f009e 0x61c50889408053)) (q (w 0x3474180a70716 0x3a340168d631a26 0x287c3b589590d46 0x22c44578a830006) (w 0x182402789270c2a 0x271c3d28ff90dfa 0xbb2006c0050042 0x18cc12080130852))))) (q (q (q (q (w 0x18f405e804d03de 0x3fe4014800d0e96 0x1e9430486fd1386 0x249c05a801d009e) (w 0x27bc01089c70046 0x1f941ab86de801b 0x1d2c4578a75026a 0x14e409b401d800a)) (q (w 0x203c357801b1c9a 0x1b9c50687f110e2 0x29d43ee8dc11402 0x2f9424088af1172) (w 0x6e0028a8302a2 0xfc34c90950b71 0x1240eb84270966 0x13426d87d50026))) (q (q (w 0x1d2c029863d084a 0x25642bb86a30036 0x2a0c001815117ca 0x344df8927016a) (w 0x17944e389c90e2e 0x19cc038896f13de 0x5c40d3401b8042 0x1e4538402382be)) (q (w 0x13bc5498525025e 0x12e425980230b86 0x4c024841d0066 0x109402684db0faa) (w 0x22c4468874b00a6 0x26fc05a801b10d2 0x1c44f789c9001a 0x5c408d401b800a)))) (q (q (q (w 0x3cc5ca845502be 0x22fc4458a750cfa 0x27040838175118e 0x1c400d87611f52) (w 0x271c05a89c913de 0x1400689bf124e 0x3d200dc04f0042 0x8c0a7816303f6)) (q (w 0x25645a0815f02e2 0x29e41c588b10006 0x1dfc2db81131382 0x271c50288af14ea) (w 0x272420885311362 0x1401089bf1386 0x5a430881088053 0xd74072819f06ee))) (q (q (w 0x32fc0a781a502ca 0x1aac00e815f0046 0x39044f48be50aee 0x14c44d8802912de) (w 0x44c3bf89c10b6e 0x2d428289c90822 0x22bc53a883500be 0x2a0c41388b90fba)) (q (w 0x2814458800312b2 0x344df801b1386 0x8400289c7124e 0x5f2011c15d003b) (w 0x164c02b8261020a 0x19c6b782930246 0x284c1b284ef0842 0x1794011896f1ff2)))))) (q (q (q (q (q (w 0x1f4c3e6881313de 0x27d401c82650fd2 0x22043ee8827003a 0x22dc45c8a83106a) (w 0x270c02f8a051162 0x271c49389bf0036 0x360108005001a 0x1da200dc0050ed5)) (q (w 0x8435f401d800a 0xb601086c68053 0xe12017c0210d89 0x8404d40338042) (w 0xe6002877e806b 0x230a01dc00510dd 0x846a040418042 0x1260028826808b))) (q (q (w 0x2262025c0050221 0x845814053800a 0x15e010907e80ab 0x3fb202dc0051679) (w 0x144d340618042 0x19e0028e4480cb 0x1ba2036c02111b5 0x8477840738042)) (q (w 0x20600283a080ef 0x1f22046c00514f1 0x141d1409b800a 0x8601089968147) (w 0xada052c0051451 0x1413240a7800a 0x2c60068062800b 0x7205dc5c70185)))) (q (q (q (w 0x2f625087e50b02 0x1d405887b916b1 0xe7c06140b180c6 0x2c44e140c38b96) (w 0x3540f08036819b 0x18640ab8e0881ab 0x30c052851f0c3e 0x21f446880390b9e)) (q (w 0x1b4c31f89590006 0xb9c06680c90556 0xe65038003801a 0x57c0b8904d01a9) (w 0x44c4f780b51382 0xe467f80cd0592 0xe6503800d0192 0xc052c7a51391))) (q (q (w 0x95c6d1400393de 0x108c53380af06c6 0x1403c8525083a 0x228420480130092) (w 0x23544c1884d1506 0x13bc29a88d311a2 0x2d44768ddd0b86 0x3241d389ef0bca)) (q (w 0xba401c80030da6 0x33431f800d19fe 0x26fc49389ef014a 0x1fc159400382ce) (w 0x1f401d8a1f0daa 0x160c788b1115e 0x2e7400e857f1325 0xe61cf80ba803b))))) (q (q (q (q (w 0x2c40018085195d 0x134c3c340038046 0xc49340238312 0xe03189ef0f4a) (w 0x18c0018b590019 0x132006c2910007 0x57c4f781711c1e 0x1ee4208403b8006)) (q (w 0x26fc4f785c300b6 0x1ee402f40499392 0x31f401d89ef0092 0x1262e480028077) (w 0x32e2033c39100cd 0x12a46df8e230902 0x19c5418a750fba 0x4b445888af1172))) (q (q (w 0x2652033c08d0e96 0x14ac026807501ba 0x256462380671e1a 0xc01d89bf12de) (w 0x1b201dc1671392 0x431404d80678952 0x1e6027803a80eb 0x1d2a03ec3b320b9)) (q (w 0x34c68d407f871a 0x2360ae803a810b 0xb41948b8b00fd 0xbdc732815b067e) (w 0x383c104822d097a 0x2c02f83b70b82 0x66a005c0030092 0x346a016c00305ea)))) (q (q (q (w 0x41742bb803b0016 0x17c3a588b11506 0x17c0988079011a 0x1052005c079011a) (w 0x383c28e805507f6 0x4074001806f0b82 0x2a0c82e80558aee 0x23402f874b1162)) (q (w 0x17c098800b00f2 0x4172005c079011a 0x1d2c4588a83121a 0xec4fa805f011a) (w 0x2e0b3800b00f2 0x1bc17b81c11155 0xee0018657015a 0xc0d182f50231))) (q (q (w 0x17ec0f58b7a80f3 0x6a41e88117083e 0x136c32b80490c1a 0x1d143158736811b) (w 0x142c2888c59094a 0x34e4085808d1dc6 0x195c01d801501ce 0xee001807909b6)) (q (w 0x31dc603810721b1 0x17ec13a85770852 0x21c1c58b6d0152 0x704018813d05ba) (w 0x195c05c82f7042a 0x2c03889ef09b6 0x27bc01d90db0006 0x254a018c0710016))))))))) (q (q (q (q (q (q (q (w 0x1b42bf89a114b6 0x316425284a28077 0x7bc024902b1dc6 0x136c32b8ac90dd6) (w 0x81c01b406d8006 0x12a4048403794be 0x195c4688a832082 0x12203cc0710016)) (q (w 0x40aa046c65703de 0x874252862306ea 0x3b8c0bd82730e6e 0x1e485686c9011a) (w 0xc406e806d020e 0x27bc26d86571592 0x262036c0030016 0xc0af89b9178a))) (q (q (w 0x3bc0d68f3280f3 0x1acc5e289b91212 0x182426d86571592 0x1e404c80030dd6) (w 0x62c1108b4280f3 0x25c20980b71bee 0x144c00f81790166 0x5c44dc80491c1e)) (q (w 0xc26d865702be 0x9e45688048811b 0x1bc32b8c591dc6 0xcfc0a340918006) (w 0x16dc0908195012f 0x3b8c11685fb004e 0x397a052c003027a 0x17ec0bc85b7012e)))) (q (q (q (w 0x434a04bc0030092 0x4f405280970aee 0x24439b86c914be 0x3a204bc4db0cae) (w 0x14e445f88e314ea 0x143c10c833f0036 0x2cc07383870e8a 0x41c3958097002a)) (q (w 0xc40368079011a 0xc00589ef00e2 0x3b8c1168026811b 0x8a472f40a58006) (w 0x2a600180a5044e 0x39c209839d005d 0x11405480150166 0x2c0368079011a))) (q (q (w 0xc018807113de 0xdc13a8536808b 0x1f5475a810b0852 0x136c32b830d0026) (w 0x27bc00590db0006 0x426c86d4037808a 0xdc02289ef178a 0x124c017406d8006)) (q (w 0xc34009846308a6 0x1b486d800309b6 0x27bc0058657006e 0x28940604013808a) (w 0x62c52f873704ae 0x95c51290c4805f 0x17ec09e8a5f0e6e 0x2c065809d005e))))) (q (q (q (q (w 0xde53a8dba805f 0x243482e822f117d 0x95c5828fb480db 0x43142bb8a251392) (w 0x41c065809d005e 0x136c32b806d0e56 0x26402280310e56 0x2c4f780710026)) (q (w 0x2564033905c8027 0x436a017ca83020e 0x2722009c0450026 0x19e06590c51d5e) (w 0x231441f852115d5 0x27486280670952 0x11400986a30196 0x27bc3d080710062))) (q (q (w 0x391c02c807e8027 0xedc000833f06e2 0x10ac5b38083163e 0xc6001830902aa) (w 0x40ec4ac8cc51391 0x4c1938149008b 0x8c62940598016 0x4083809b0aee)) (q (w 0x55400980310106 0xc069800b0612 0x2684662899a8047 0x1b62bf806792b2) (w 0x41c011874b0136 0x55401880590002 0x2c06983090106 0x1132011c0030026)))) (q (q (q (w 0x40ac28884290bea 0x27bc10680491ffe 0x1824067801505e6 0x410200ac0030016) (w 0x1d2c4e48ac1198a 0x8c68d40598002 0x1e676480a28047 0x2c0af8a3f0051)) (q (w 0xa82046c0230026 0x27600182f302a6 0x72c818816b0201 0x5fc0b082a91bfe) (w 0x6c19f809d041a 0x26c45885771506 0xbcc06780010e96 0x2c304808d0d46))) (q (q (w 0xc00980230042 0x4c0148003010a 0xc400a40218046 0x1d2c04d857f00ce) (w 0x8435180cf0002 0x4c01180290c12 0x1a402c40158016 0x8401180130016)) (q (w 0x436c001801501a6 0x56001801501a6 0x182437e81ef1319 0x57400a40218cbe) (w 0x1dc0768032802b 0x1fcc06382a302f6 0x8e00182f5035e 0x15c5b280a11385)))))) (q (q (q (q (q (w 0x2a0c53a8a3f00fe 0x43a588b1115e 0x54005815f0046 0x1dc14f40238026) (w 0x197c0d787f30472 0xb0a014c00305ea 0xc17b82bf1756 0x6a430686a3009a)) (q (w 0x2a0c82e85770092 0xa4000874b1162 0xc60058013002a 0x6c19f85c1011d) (w 0x8c4578a750062 0x43a588b11506 0x2c00980150052 0x8ac02b40318006))) (q (q (w 0x22bc5418a750062 0xa4000874b1162 0x4c00a800b0046 0x15dc0d481e68047) (w 0x21c08f905d0586 0x2db445883cd1506 0x27c31783271fb2 0x8c009801505ee)) (q (w 0xc00581490c12 0xc17a80c68053 0x1a8c01490da8063 0x12a486240298046) (w 0xc9c4588a830196 0xc40148013002a 0x1fa014c0230016 0x43141a1809f0002)))) (q (q (q (w 0x2c01480cb21b6 0xa60118013002a 0x2a0c53a803b20b9 0x43a588b1115e) (w 0x4c00a800b0062 0x436a018c0290046 0x243404d4033813e 0xc408380330002)) (q (w 0x5400580230052 0x409840238026 0x4c02680e30053 0x8e00180150046) (w 0x31f2018ca83179d 0x10ac7b440238046 0x26342e08af90116 0x1d400186fd0c12))) (q (q (w 0x6c03e833f1ece 0x4e43a588b11506 0x8c37e89f5012a 0xc0058013002a) (w 0x840144033801a 0x8c0058013002a 0xba010cc7d0066 0x22c419f8d1b0b82)) (q (w 0x5409c874b00fe 0x8401189f50026 0x38c02640218006 0x4c00a80290006) (w 0x14a009cc7d0042 0xa2c1cd80810096 0x57c51f4015928e 0x84009897c8043))))) (q (q (q (q (w 0x331400a40218016 0x2c30a89c912b2 0x287c53a80210ce6 0x8e05f874b115e) (w 0x18544f0801512bd 0x33144ac40158016 0xa600980bf0e96 0xb200ac0151392)) (q (w 0x1a746eb81ff076e 0x12c437f802508c2 0xc0348abd021e 0x4c0388022805b) (w 0x28fa011c00b005a 0x8c3d2873b021a 0x4c4be80030016 0x3ffc037901c8047))) (q (q (w 0x1ec00582f30382 0xc03880130046 0x29d40108673002a 0x2fc3a588af143e) (w 0x144a00ac01300e2 0x1cc7998041092a 0x1bf4062863500a2 0x1ec0058609002a)) (q (w 0x5603880130046 0x2fc3a580450041 0xb6009801500e2 0x1e9406286a30039) (w 0x8c03d8015005a 0x2fc3a588b11506 0x2c304801300e2 0x2d2c70740158042)))) (q (q (q (w 0x22fc5fe901d1616 0x3440dd872b006e 0x4c00589ab0cb2 0x26a00ec003009e) (w 0x22bc53a80390056 0x1cac01b40238e96 0x1854585802300aa 0x1d2c45787170016)) (q (w 0x4c010801d0ca2 0x13c4e48015009e 0x262200ec01312fa 0x4c01080290a6a) (w 0xa011c9c9003a 0x54304813101fa 0x4c00e80bf0016 0x1447998a3e8053))) (q (q (w 0x4c014807b0c6a 0x2c37e801d0c12 0x41742bf89950046 0x2fc3a588b11506) (w 0x4c0108015003a 0x261c2a488f0802b 0xc2e08c36803b 0x40740b88e0e8043)) (q (w 0x4c001815f13de 0x3c41aa80bc8047 0x2ff2014c965129e 0x6c5b280290952) (w 0x22bc2c18a8314ea 0x4c3a5809b1162 0x8c0388015020e 0x194401e89ee8047))))))) (q (q (q (q (q (q (w 0x8e00180130046 0x25f2014c1070061 0x9b2011c0130046 0x22bc53a833f0042) (w 0x4c05f807f0e96 0x3d2a010c023002a 0x327c5f1826d0716 0x148c0da402b8006)) (q (w 0x7040b083e302aa 0x72016c00305e6 0xbcc0238a7f0ae2 0xbcc0e0802d0006) (w 0x1ec4e1826d0006 0x26c2bb800b0056 0x29d44e48079020e 0x1d2c4588a83115e))) (q (q (w 0x540108013017e 0x1d2c010806d0046 0x8c00980bf0136 0x22c40148015020e) (w 0x4c01180bf0e96 0xecc04d401d802a 0x27d400a81070f4a 0x4c03880bf003a)) (q (w 0x407481189fe8043 0x6ec02e81b3180e 0xd3432c86f30026 0x2e001800b003a) (w 0x543a580291161 0x2c4be40158042 0x194400a400b8026 0x52005c00b0026)))) (q (q (q (w 0x59c0058013017e 0x23b4178890a8017 0x56109800a8027 0x1c400580dd0425) (w 0x25f200ec00313de 0xc00e89ef0156 0x2a00ac071002a 0x5603880150d02)) (q (w 0x1c400a85d70015 0xc04189f8802b 0x3744be401d9246 0x155a010c0030106) (w 0x224010801701f6 0x30e40ed8025003e 0x742d3800b0592 0x150400180150962))) (q (q (w 0x5600e802111da 0x414400bc0dd0005 0x54010c01d0016 0x265404180e08047) (w 0x5400590510053 0x77a00ac0030046 0x3b3401285a7003e 0x5c61c84b10336)) (q (w 0x7400582c903b6 0x547a583b11ea6 0xc01480158006 0x7400a90da803b) (w 0xc0148021002b 0x56005801520a2 0x2cb200ec1330005 0x644f780030286))))) (q (q (q (q (w 0x5400582c9003a 0x31f400a800b0026 0xc06e89ee8027 0x4c109801598fa) (w 0x2c00986810016 0x2c76c80288017 0x1c401a40138006 0x5b406980e08033)) (q (w 0x2654001800b0026 0xc00580191db2 0x1ac09d81cc8033 0x399411d82a907e2) (w 0x27d454083ad1ad2 0x64001830906be 0x4e00580710026 0x7540bc819f0229))) (q (q (w 0x6440cc840f004e 0x1bc0af8e0f0a32 0x660058c7d0006 0x170411283690149) (w 0x31f400ec003076e 0x29a00fc9ef0016 0x8600580490b86 0x3e437880090359)) (q (w 0xcd45ab812b0676 0x169c051836703ea 0x842bb8ee30b56 0x22c44578a8314ea) (w 0xc4fd800b0b2e 0x754732824e8013 0x1bc11685b91bf2 0xe2c09440218006)))) (q (q (q (w 0x17bc04b8bb51d76 0x5e40838a5f0bee 0x12940ea80990e6e 0x2b240108ee30b4e) (w 0x136c00586570122 0x54009801f13de 0x2722010c00300de 0x644f780210012)) (q (w 0x31f400a8013003e 0x159c0014009995e 0x40c00481668033 0x7e17b80028013) (w 0xa006c00d02e5 0x22ac001402180de 0x9670780028047 0xa013c2dd0005))) (q (q (w 0x6463e40039cbe 0x7c011401993de 0x1b2453a803f00ca 0x1d2c010805b115e) (w 0x272463e85c30d02 0x18435180130016 0x8600c80150012 0x27bc005801d195d)) (q (w 0x1f8c40b800c803b 0x1400881c3051a 0x13bc29a8b0d031e 0x25bc4a089bf1216) (w 0x1f6c4e186ad06ee 0x24c4fd8597116e 0x6400a80130012 0x363c3079052800b)))))) (q (q (q (w 0xb040138a2f007e 0x1400f8e75077a 0x2c03080150042 0x17a002c6a30012) (w 0x355c485400d8012 0x270c4df83771282 0x6c19f800302d2 0x22c445b8a830fb6)) (q (w 0x2400e89fb0b2e 0x5400680050026 0xfc4c6400598fa 0x31f2006c6090dfa) (w 0x10c3a54011803a 0x27bc009801713f6 0x5663e80110032 0x1844e4800d18f9))) (q (q (w 0x2400280150d46 0x3c53840058016 0x3ddc08f81c7000e 0xcd44e183771216) (w 0xc0b48e650676 0x9400d885f067e 0x22dc2bb8a830fb6 0x27ec3a5809b1162)) (q (w 0x4c004800b002e 0x44002801913de 0x5c000400398fa 0x31f400189ef0012) (w 0x31804d02ce 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h44 h50 h58 h59 h64 h89 h107 h114 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨(R Z495 u3 3),Z3789,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1215 u72 72),(R u6 Z1925 6),Z2723⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u121 Z2109 121),Z2845⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4105,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1529,Z2337,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u43 Z1760 43),(R Z2620 u59 59)⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z4052,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1426,(R u44 (R u43 Z2177 43) 44),(R Z2883 u64 64)⟩,⟨⟨Z931,Z4122,Z931,Z931⟩,Z1552,Z2362,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3577,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),Z1832,Z2653⟩,⟨⟨Z609,Z3874,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),Z2011,(R Z2801 u114 114)⟩,⟨⟨Z778,(R (R Z4070 u50 50) u114 114),Z778,Z778⟩,Z1482,(R u44 Z2239 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z966,(R (R Z4148 u50 50) u114 114),Z966,Z966⟩,Z1576,Z2392,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3689,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1181,Z1881,Z2690⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R Z2061 u72 72),Z2820⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2309,(R u57 Z3123 57)⟩,⟨⟨Z1001,Z4164,Z1001,Z1001⟩,(R u128 Z1617 128),(R Z2433 u107 107),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),Z1687,(R u121 Z2525 121)⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2730⟩,⟨⟨(R u7 Z697 7),Z4040,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R Z2142 u58 58),Z2850⟩,⟨⟨Z900,Z4109,Z900,Z900⟩,Z1533,Z2342,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1775,Z2630⟩,⟨⟨(R Z576 u108 108),Z3837,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2762⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,Z1451,(R u44 (R u43 Z2225 43) 44),(R u128 Z2890 128)⟩,⟨⟨Z939,Z4136,Z939,Z939⟩,Z1562,Z2367,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),Z1841,Z2657⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,Z1375,(R Z2033 u8 8),Z2806⟩,⟨⟨(R Z789 u72 72),Z4074,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1488,(R u44 Z2243 44),(R u44 Z3072 44)⟩,⟨⟨Z978,(R (R Z4152 u50 50) u114 114),Z978,Z978⟩,Z1582,(R u43 Z2399 43),Z3318⟩⟩,⟨⟨⟨Z457,Z3718,Z457,Z457⟩,Z1190,Z1889,(R Z2694 u114 114)⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u57 Z2070 57),Z2829⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1513,Z2317,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z1025 u5 5),(R u128 Z1623 128),(R u44 Z2440 44),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3470,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1724,(R u121 Z2532 121)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3816,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1269,(R u70 Z1949 70),Z2738⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,Z2161,Z2856⟩,⟨⟨Z913,Z4114,Z913,Z913⟩,Z1538,Z2348,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3551,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R (R Z1796 u67 67) u107 107),Z2639⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,(R Z1345 u59 59),(R u71 Z1994 71),Z2781⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1462,(R u44 (R u43 Z2229 43) 44),(R u128 Z2900 128)⟩,⟨⟨(R Z948 u67 67),(R (R Z4140 u50 50) u114 114),(R Z948 u67 67),(R Z948 u67 67)⟩,Z1566,Z2377,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3614,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),(R Z1850 u108 108),Z2667⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,Z2040,Z2810⟩,⟨⟨(R u1 Z802 1),Z4078,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,Z2297,(R u57 Z3106 57)⟩,⟨⟨Z986,Z4156,Z986,Z986⟩,Z1586,Z2412,Z3323⟩⟩,⟨⟨⟨Z466,Z3739,Z466,Z466⟩,Z1200,(R Z1900 u69 69),(R Z2699 u114 114)⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R u57 (R u43 Z2078 43) 57),Z2836⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4096,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1518,(R Z2326 u125 125),(R Z3183 u58 58)⟩,⟨Z1035,Z1634,(R u128 Z2469 128),Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3491,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R (R Z1744 u66 66) u114 114),(R Z2615 u59 59)⟩,⟨⟨Z554,Z3824,Z554,Z554⟩,(R Z1295 u58 58),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4048,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R (R Z2167 u108 108) u122 122),Z2860⟩,⟨⟨Z925,Z4118,Z925,Z925⟩,Z1544,Z2358,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z368,Z3570,Z368,Z368⟩,(R u7 Z1126 7),(R u44 Z1804 44),(R Z2645 u123 123)⟩,⟨⟨Z599,Z3864,Z599,Z599⟩,Z1353,(R u71 Z2002 71),Z2788⟩,⟨⟨Z769,Z4065,Z769,Z769⟩,(R Z1478 u125 125),(R u44 (R u43 Z2233 43) 44),(R u57 Z2923 57)⟩,⟨⟨Z952,Z4144,Z952,Z952⟩,Z1571,(R u43 Z2383 43),(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z431,Z3620,Z431,Z431⟩,Z1168,Z1866,Z2680⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,Z2049,Z2814⟩,⟨⟨(R u1 Z811 1),(R (R Z4083 u50 50) u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2302,(R u57 Z3116 57)⟩,⟨⟨Z995,Z4160,Z995,Z995⟩,(R Z1609 u64 64),Z2424,Z3333⟩⟩,⟨⟨⟨Z474,Z3763,Z474,Z474⟩,(R Z1210 u72 72),(R u6 Z1914 6),Z2707⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,(R u121 Z2096 121),Z2840⟩,⟨⟨Z876,Z4100,Z876,Z876⟩,Z1523,Z2330,(R u128 Z3200 128)⟩,⟨Z1043,(R u65 Z1673 65),(R u128 Z2481 128),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1056 u69 69),(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨Z501,Z3794,Z501,Z501⟩,(R u57 Z1220 57),(R u70 Z1935 70),Z2724⟩,⟨⟨(R u7 Z691 7),Z4036,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R Z2112 u107 107),Z2846⟩,⟨⟨(R (R Z896 u66 66) u114 114),(R (R Z4106 u50 50) u114 114),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1530,Z2339,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u43 Z1763 43),Z2621⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1974 7),Z2753⟩,⟨⟨(R u71 Z729 71),Z4054,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,(R u43 Z2181 43),(R Z2884 u64 64)⟩,⟨⟨Z933,Z4132,Z933,Z933⟩,Z1553,Z2363,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),Z1835,Z2654⟩,⟨⟨Z610,Z3875,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),Z2019,(R Z2802 u114 114)⟩,⟨⟨Z784,Z4071,Z784,Z784⟩,Z1485,(R u44 Z2240 44),(R u121 Z2942 121)⟩,⟨⟨Z973,(R (R Z4149 u50 50) u114 114),Z973,Z973⟩,Z1578,(R u43 Z2394 43),(R u128 Z3315 128)⟩⟩,⟨⟨⟨Z450,Z3690,Z450,Z450⟩,(R Z1184 u8 8),Z1883,Z2691⟩,⟨⟨(R u6 Z648 6),Z4019,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R Z2063 u72 72),Z2821⟩,⟨⟨(R u65 Z834 65),Z4088,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1510,Z2311,(R u57 Z3124 57)⟩,⟨⟨Z1002,Z4165,Z1002,Z1002⟩,Z1618,(R Z2434 u107 107),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),(R (R Z1716 u2 2) u50 50),(R u121 Z2528 121)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3806,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2732⟩,⟨⟨(R u7 Z700 7),(R (R Z4041 u50 50) u114 114),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,Z2148,Z2853⟩,⟨⟨Z902,Z4110,Z902,Z902⟩,Z1534,Z2343,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,Z1778,Z2632⟩,⟨⟨(R Z577 u108 108),Z3841,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1322,(R u71 Z1988 71),Z2767⟩,⟨⟨Z739,Z4058,Z739,Z739⟩,Z1453,(R u44 (R u43 Z2226 43) 44),Z2892⟩,⟨⟨Z942,Z4137,Z942,Z942⟩,Z1563,Z2368,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3602,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1150 71),(R Z1846 u108 108),Z2664⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,Z1376,(R Z2034 u8 8),Z2807⟩,⟨⟨(R Z791 u72 72),Z4075,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1490,Z2276,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z979,Z4153,Z979,Z979⟩,Z1583,(R u43 Z2401 43),Z3319⟩⟩,⟨⟨⟨Z459,Z3719,Z459,Z459⟩,Z1193,Z1890,(R Z2695 u114 114)⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1392,(R u57 Z2072 57),Z2833⟩,⟨⟨Z847,Z4093,Z847,Z847⟩,Z1514,Z2320,(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z1027 u5 5),(R u128 Z1626 128),(R u44 Z2446 44),Z3376⟩⟩⟩,⟨⟨⟨⟨Z187,Z3472,Z187,Z187⟩,(R u6 Z1076 6),Z1730,(R Z2537 u114 114)⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2739⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R (R Z2164 u108 108) u122 122),Z2857⟩,⟨⟨Z916,Z4115,Z916,Z916⟩,Z1540,Z2351,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R (R Z1797 u67 67) u107 107),(R Z2641 u123 123)⟩,⟨⟨Z587,Z3860,Z587,Z587⟩,(R Z1346 u59 59),(R u71 Z1997 71),Z2782⟩,⟨⟨Z758,Z4062,Z758,Z758⟩,Z1468,(R u44 (R u43 Z2230 43) 44),(R u128 Z2902 128)⟩,⟨⟨(R Z949 u67 67),Z4141,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1567,Z2379,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R Z417 u89 89),Z3615,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u71 Z1156 71),(R Z1851 u108 108),(R Z2670 u50 50)⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,Z2042,Z2811⟩,⟨⟨(R u1 Z804 1),Z4079,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2299,(R u57 Z3110 57)⟩,⟨⟨Z991,Z4157,Z991,Z991⟩,Z1587,Z2416,Z3325⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3746,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1202,(R Z1901 u69 69),Z2700⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,(R u57 (R u43 Z2080 43) 57),Z2837⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4097,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1519,(R Z2327 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨Z1037,(R u1 Z1650 1),(R u128 Z2471 128),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3495,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),(R (R Z1745 u66 66) u114 114),(R Z2616 u59 59)⟩,⟨⟨Z556,Z3826,Z556,Z556⟩,Z1306,(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4049,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1422,(R Z2168 u122 122),Z2863⟩,⟨⟨Z926,Z4119,Z926,Z926⟩,Z1547,Z2359,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3572,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),Z1826,(R Z2646 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3866,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,(R u71 Z2003 71),Z2793⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2234 44),(R u57 Z2925 57)⟩,⟨⟨Z956,Z4145,Z956,Z956⟩,Z1572,Z2385,(R u128 Z3311 128)⟩⟩,⟨⟨⟨Z433,Z3633,Z433,Z433⟩,Z1170,Z1869,Z2681⟩,⟨⟨(R u6 Z641 6),Z4015,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,Z2054,Z2815⟩,⟨⟨(R u65 Z821 65),Z4084,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2303,(R u57 Z3117 57)⟩,⟨⟨Z998,Z4161,Z998,Z998⟩,(R Z1610 u64 64),(R Z2429 u107 107),Z3335⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3784,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1212 u72 72),(R u6 Z1915 6),Z2712⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,(R u121 Z2098 121),Z2841⟩,⟨⟨Z882,Z4101,Z882,Z882⟩,Z1525,Z2332,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1045,(R u65 Z1675 65),(R Z2483 u108 108),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3424,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1057,(R u65 Z1684 65),(R u57 Z2505 57)⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2726⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2117,Z2847⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4107,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1531,Z2340,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R Z1769 u3 3),Z2624⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),Z2755⟩,⟨⟨(R u71 Z730 71),Z4055,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R (R u43 Z2196 43) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z935,(R (R Z4133 u50 50) u114 114),Z935,Z935⟩,Z1555,Z2365,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),Z1837,Z2655⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,(R Z1373 u123 123),Z2025,(R Z2804 u114 114)⟩,⟨⟨(R Z786 u72 72),Z4072,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1486,(R u44 Z2241 44),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z976,(R (R Z4150 u50 50) u114 114),Z976,Z976⟩,Z1579,Z2396,(R u128 Z3316 128)⟩⟩,⟨⟨⟨Z451,Z3696,Z451,Z451⟩,(R Z1186 u8 8),Z1884,Z2692⟩,⟨⟨(R u6 Z651 6),Z4020,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2064,Z2823⟩,⟨⟨(R u65 Z837 65),Z4089,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1511,Z2313,Z3158⟩,⟨⟨Z1003,Z4166,Z1003,Z1003⟩,(R u128 Z1620 128),Z2435,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3446,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),Z1720,(R u121 Z2529 121)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3810,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1231 57),(R u70 Z1946 70),Z2733⟩,⟨⟨(R u7 Z701 7),Z4042,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,Z2150,Z2854⟩,⟨⟨Z905,Z4111,Z905,Z905⟩,Z1535,Z2345,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,Z1784,Z2633⟩,⟨⟨(R Z578 u108 108),Z3854,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1327,(R u71 Z1991 71),Z2768⟩,⟨⟨Z745,Z4059,Z745,Z745⟩,Z1456,(R u44 (R u43 Z2227 43) 44),(R u128 Z2893 128)⟩,⟨⟨(R Z945 u67 67),Z4138,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1564,Z2372,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R Z1847 u108 108),Z2665⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,Z1377,Z2038,Z2808⟩,⟨⟨(R u1 Z795 1),Z4076,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2280,(R u128 Z3096 128)⟩,⟨⟨Z982,Z4154,Z982,Z982⟩,Z1584,Z2410,Z3320⟩⟩,⟨⟨⟨Z460,Z3733,Z460,Z460⟩,Z1194,Z1892,(R Z2696 u114 114)⟩,⟨⟨(R u70 Z667 70),(R (R Z4025 u50 50) u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1393,(R u57 Z2074 57),Z2834⟩,⟨⟨Z850,Z4094,Z850,Z850⟩,Z1516,(R Z2323 u125 125),(R (R Z3181 u58 58) u64 64)⟩,⟨Z1032,(R u128 Z1628 128),(R Z2459 u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3488,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R (R Z1742 u66 66) u114 114),Z2594⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,(R Z1292 u58 58),(R u70 Z1951 70),Z2742⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R Z2165 u108 108),Z2858⟩,⟨⟨(R Z919 u3 3),(R (R Z4116 u50 50) u114 114),(R Z919 u3 3),(R Z919 u3 3)⟩,Z1541,Z2356,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R (R Z1798 u67 67) u107 107),(R Z2642 u123 123)⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,(R Z1347 u59 59),(R u71 Z1999 71),Z2783⟩,⟨⟨(R Z760 u8 8),Z4063,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1476 u89 89) u125 125),(R u44 (R u43 Z2231 43) 44),(R u128 Z2903 128)⟩,⟨⟨(R Z950 u67 67),Z4142,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1569,Z2381,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z421,Z3616,Z421,Z421⟩,Z1158,Z1852,Z2678⟩,⟨⟨(R Z631 u69 69),Z3884,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1381,Z2043,Z2812⟩,⟨⟨(R u1 Z806 1),Z4081,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2300,(R u57 Z3111 57)⟩,⟨⟨Z992,Z4158,Z992,Z992⟩,Z1589,Z2418,Z3328⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3756,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1204,Z1905,Z2703⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,(R u57 Z2081 57),Z2838⟩,⟨⟨Z872,Z4098,Z872,Z872⟩,Z1520,(R Z2328 u125 125),(R u128 Z3198 128)⟩,⟨Z1039,(R u1 Z1659 1),(R u128 Z2475 128),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3498,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1746,(R Z2618 u59 59)⟩,⟨⟨Z561,Z3827,Z561,Z561⟩,Z1307,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4050,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,(R (R Z2169 u108 108) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z928,Z4120,Z928,Z928⟩,Z1549,Z2360,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3574,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),Z1828,Z2647⟩,⟨⟨(R Z602 u5 5),Z3868,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u71 Z2004 71),Z2794⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2236 44),(R u57 Z2927 57)⟩,⟨⟨Z962,Z4146,Z962,Z962⟩,Z1573,(R u43 Z2388 43),(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z437,Z3651,Z437,Z437⟩,Z1174,(R Z1875 u5 5),Z2682⟩,⟨⟨(R u6 Z642 6),Z4016,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R Z2059 u72 72),Z2817⟩,⟨⟨(R u65 Z824 65),Z4085,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,Z2304,(R u57 Z3118 57)⟩,⟨⟨Z999,Z4162,Z999,Z999⟩,(R Z1612 u64 64),(R Z2430 u107 107),Z3339⟩⟩,⟨⟨⟨(R u43 Z490 43),Z3786,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1213 u72 72),(R u6 Z1920 6),Z2721⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,Z1407,(R u121 Z2100 121),Z2843⟩,⟨⟨(R Z892 u66 66),Z4102,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1526,Z2333,Z3211⟩,⟨Z1048,(R u65 Z1676 65),Z2488,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2729⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,Z2124,Z2849⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,Z1532,Z2341,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3519,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),Z1773,Z2627⟩,⟨⟨(R Z575 u108 108),Z3835,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z2761⟩,⟨⟨(R u71 Z732 71),(R (R Z4056 u50 50) u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,(R u44 (R u43 Z2224 43) 44),(R u128 Z2887 128)⟩,⟨⟨Z937,Z4135,Z937,Z937⟩,Z1561,Z2366,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3593,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),Z1838,Z2656⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),Z2028,(R Z2805 u114 114)⟩,⟨⟨(R Z787 u72 72),Z4073,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1487,(R u44 Z2242 44),Z3052⟩,⟨⟨Z977,(R (R Z4151 u50 50) u114 114),Z977,Z977⟩,Z1581,Z2398,Z3317⟩⟩,⟨⟨⟨Z454,Z3710,Z454,Z454⟩,(R Z1189 u8 8),Z1886,Z2693⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u57 (R u43 Z2067 43) 57),Z2824⟩,⟨⟨(R Z840 u89 89),Z4090,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1512,Z2315,Z3178⟩,⟨⟨Z1004,Z4167,Z1004,Z1004⟩,Z1621,Z2439,Z3373⟩⟩⟩,⟨⟨⟨⟨Z141,Z3469,Z141,Z141⟩,(R u6 Z1071 6),Z1721,(R u121 Z2531 121)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3811,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2736⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2152,Z2855⟩,⟨⟨Z907,Z4112,Z907,Z907⟩,Z1537,Z2346,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3546,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),(R (R Z1794 u67 67) u107 107),Z2636⟩,⟨⟨(R Z579 u108 108),Z3858,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1344 u59 59),(R u71 Z1993 71),(R Z2776 u50 50)⟩,⟨⟨Z749,Z4060,Z749,Z749⟩,Z1457,(R u44 (R u43 Z2228 43) 44),(R u128 Z2896 128)⟩,⟨⟨(R Z947 u67 67),Z4139,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1565,Z2374,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3613,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1153 71),(R Z1849 u108 108),Z2666⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,Z1378,Z2039,Z2809⟩,⟨⟨(R u1 Z798 1),Z4077,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2283,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z985,Z4155,Z985,Z985⟩,Z1585,Z2411,Z3321⟩⟩,⟨⟨⟨Z463,Z3735,Z463,Z463⟩,Z1196,Z1895,(R Z2697 u114 114)⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1394,(R u57 (R u43 Z2076 43) 57),Z2835⟩,⟨⟨Z856,(R (R Z4095 u50 50) u114 114),Z856,Z856⟩,Z1517,(R Z2325 u125 125),(R Z3182 u64 64)⟩,⟨Z1034,(R u128 Z1629 128),(R u128 Z2464 128),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3489,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R (R Z1743 u66 66) u114 114),Z2607⟩,⟨⟨(R u44 Z540 44),Z3823,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1294 u58 58),Z1952,Z2745⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R (R Z2166 u108 108) u122 122),Z2859⟩,⟨⟨(R Z921 u3 3),Z4117,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1543,Z2357,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3566,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1124 7),Z1799,(R Z2644 u123 123)⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,(R Z1348 u59 59),(R u71 Z2000 71),Z2787⟩,⟨⟨(R Z761 u8 8),Z4064,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1477 u89 89) u125 125),(R u44 (R u43 Z2232 43) 44),Z2908⟩,⟨⟨Z951,Z4143,Z951,Z951⟩,Z1570,Z2382,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z424,Z3619,Z424,Z424⟩,Z1163,Z1860,Z2679⟩,⟨⟨(R u6 Z635 6),Z3885,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,Z2048,Z2813⟩,⟨⟨(R u1 Z808 1),Z4082,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2301,(R u57 Z3112 57)⟩,⟨⟨Z993,Z4159,Z993,Z993⟩,Z1598,Z2422,Z3331⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3762,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1207,(R u6 Z1909 6),Z2704⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,(R u57 Z2083 57),Z2839⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1522,Z2329,(R u128 Z3199 128)⟩,⟨Z1041,(R u65 Z1670 65),(R u128 Z2477 128),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3501,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1095 70),(R u43 Z1754 43),(R Z2619 u59 59)⟩,⟨⟨Z564,Z3828,Z564,Z564⟩,Z1312,(R u7 Z1971 7),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4051,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1424,(R u44 (R u43 Z2175 43) 44),(R Z2881 u64 64)⟩,⟨⟨Z929,Z4121,Z929,Z929⟩,Z1550,Z2361,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3575,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),Z1829,Z2652⟩,⟨⟨Z607,Z3873,Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),Z2005,(R Z2800 u114 114)⟩,⟨⟨Z777,Z4069,Z777,Z777⟩,Z1481,(R u44 Z2237 44),(R u57 Z2928 57)⟩,⟨⟨Z964,(R (R Z4147 u50 50) u114 114),Z964,Z964⟩,Z1575,Z2390,(R u128 Z3313 128)⟩⟩,⟨⟨⟨Z440,Z3663,Z440,Z440⟩,Z1178,Z1880,Z2683⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R Z2060 u72 72),Z2819⟩,⟨⟨(R u65 Z828 65),Z4086,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,Z2306,(R u57 Z3122 57)⟩,⟨⟨Z1000,Z4163,Z1000,Z1000⟩,(R Z1613 u64 64),(R Z2431 u107 107),Z3341⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3787,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1214 u72 72),(R u6 Z1921 6),Z2722⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1408,(R u121 Z2107 121),Z2844⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4104,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1528,Z2335,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z1051 u69 69),(R u65 Z1679 65),(R u57 Z2499 57),Z3413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
