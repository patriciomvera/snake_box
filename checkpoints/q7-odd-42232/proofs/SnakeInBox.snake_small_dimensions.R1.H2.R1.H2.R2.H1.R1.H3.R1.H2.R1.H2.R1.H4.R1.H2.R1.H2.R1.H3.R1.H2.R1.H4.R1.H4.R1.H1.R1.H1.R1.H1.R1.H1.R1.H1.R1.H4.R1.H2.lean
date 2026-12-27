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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 12819226791) (lf 1695823) (lf 131407411994831)) (node (node (lf 100065759912082) (lf 138552693194836) (lf 100065759912082) (lf 100065759912082)) (lf 35737953542185) (lf 598041) (lf 17114718431)) (node (lf 12819095703) (lf 139100906021037) (lf 140202833862875) (lf 3277089)) (node (lf 97318121824421) (lf 111063963566275) (lf 1117024664621465800) (lf 3309935))) (node (node (node (lf 1679533) (lf 123157516910646) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 50031738724379) (lf 1884262) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 122060556427466) (lf 16980517089)) (node (lf 1008894837821505688) (lf 35738356244535) (lf 15101321425) (lf 3391797)) (node (lf 10994736874783114616866) (lf 127007083520195) (lf 131407411765419) (lf 3187075))) (node (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 837769598329962642) (lf 1080987069898653896) (lf 8121032761)) (node (node (lf 2214830101) (lf 138554572243056) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 68725987057693) (lf 3219847)) (node (lf 1315075283132653602) (lf 106115691405471) (lf 13208364209366475784230) (lf 3522881)) (node (lf 4094042157) (lf 1044945627757707400) (lf 139104127639757) (lf 92369177608216))) (node (node (node (lf 117110136283283) (lf 119860189937736) (lf 117110136283283) (lf 117110136283283)) (lf 12416639143) (lf 14765695124) (lf 1711436586065690716)) (node (lf 2214846491) (lf 33539064504365) (lf 139103053717709) (lf 3211535)) (node (lf 100616656707747) (lf 9371806279240076607646) (lf 57731273269289) (lf 3490145)) (node (lf 3288719399) (lf 1053962173398221003) (lf 69826438324327) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 1474612) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 6375989323) (lf 140203773452495)) (node (node (lf 2214797333) (lf 128657491050586) (lf 2214797333) (lf 2214797333)) (lf 66524279119913) (lf 8120868889) (lf 17114833145)) (node (lf 1318945) (lf 139101174472885) (lf 140202699612367) (lf 3309861)) (node (lf 101716168335497) (lf 117111747289283) (lf 1117024664621220008) (lf 3457393))) (node (node (node (lf 647215) (lf 131953610063926) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 62128917192781) (lf 132507192074417)) (node (node (lf 10404368998033204142098) (lf 2064508) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 122060489179290) (lf 16712081601)) (node (lf 6644080675) (lf 35738356211743) (lf 1013431976714698912) (lf 3408183)) (node (lf 129205167038635) (lf 126457663258823) (lf 129758144315562) (lf 3416479))) (node (node (node (lf 1237139) (lf 109964048269376) (lf 1237139) (lf 1237139)) (lf 1387139475112755220) (lf 5704933395) (lf 8523849851)) (node (node (lf 6241624093) (lf 139654889193596) (lf 6241624093) (lf 6241624093)) (lf 12819341499) (lf 123709890978005) (lf 3350935)) (node (lf 99517413531813) (lf 140200686117023) (lf 131407143297191) (lf 3195211)) (node (lf 11879686315) (lf 58829979623499) (lf 1135039063399415980) (lf 105563317338136))) (node (node (node (lf 117110136348821) (lf 128656283091016) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552431766) (lf 778311) (lf 1711436585126035516)) (node (lf 2080595991) (lf 68723570860061) (lf 1826911) (lf 3326223)) (node (lf 127005875314855) (lf 11806208975238779568176) (lf 66527500509225) (lf 3424615)) (node (lf 4228243499) (lf 6241787981) (lf 69826438291535) (lf 109962437656616)))) (node (node (node (node (lf 11275534473) (lf 136351522422836) (lf 11275534473) (lf 11275534473)) (lf 62126769446953) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 88520954912905) (lf 139652607492186) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 1794139) (lf 17114800353)) (node (lf 88521357631641) (lf 139100905971869) (lf 1144037465621479582) (lf 3162411)) (node (lf 6789194545579406164104) (lf 116561655931074) (lf 109412288176133265261609034) (lf 3424627))) (node (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 1532085) (lf 123709085573321) (lf 16175177937)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 53332555816989) (lf 1144052860462170304)) (node (lf 11208532131) (lf 69823216705591) (lf 7181459523) (lf 3391803)) (node (lf 837765199746654370) (lf 114912455614661) (lf 68726792478797) (lf 3539325))) (node (node (node (lf 46732801122323) (lf 1572928) (lf 46732801122323) (lf 46732801122323)) (lf 12148056213) (lf 6107586627) (lf 8523833451)) (node (lf 14832345243) (lf 12819325099) (lf 121510733455565) (lf 3383707)) (node (lf 1368103) (lf 140200551866527) (lf 1071984270166769830) (lf 3424597)) (node (lf 11879686309) (lf 129206375243971) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 794709) (lf 139104060407996)) (node (lf 6375858207) (lf 68723839311917) (lf 69825498701903) (lf 3277077)) (node (lf 1035923583082487970) (lf 12953559225) (lf 132506789404841) (lf 3441003)) (node (lf 7449600047) (lf 13758980293) (lf 140203907735787) (lf 126455112319016)))) (node (node (node (node (lf 630813) (lf 105565330604086) (lf 630813) (lf 630813)) (lf 97318524526761) (lf 14966972619) (lf 1974385)) (node (node (lf 828746454143238280) (lf 131956428636256) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719529) (lf 104576584825608357357961242) (lf 17114603713)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 6510338129) (lf 3178801)) (node (lf 8560118009301034123400) (lf 6912811079) (lf 109412288176132714901618730) (lf 3424633))) (node (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 1499299) (lf 132506252353737) (lf 8892402629997261095088)) (node (node (lf 2214830107) (lf 136355146301546) (lf 2214830107) (lf 2214830107)) (lf 7084382990303170461848) (lf 53332555767885) (lf 1135043461647171776)) (node (lf 1400995) (lf 69823216672799) (lf 13208364209916567371846) (lf 3350935)) (node (lf 3020251173) (lf 114912455598217) (lf 13429734148749316948012) (lf 3441023))) (node (node (node (lf 10182981046451145187346) (lf 136352327729216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1396149973103861798) (lf 12544200348022960848916) (lf 8255266875)) (node (lf 14832345237) (lf 855787295844155546) (lf 139103053766813) (lf 3260685)) (node (lf 56628540137507) (lf 9371810785588751548590) (lf 62129454243913) (lf 3391835)) (node (lf 15906218149) (lf 129207314800843) (lf 62129856897103) (lf 131951596797976))) (node (node (node (lf 87421443301523) (lf 126458065109076) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 794697) (lf 1720444884831944766)) (node (lf 14966595743) (lf 106115557187757) (lf 69825364451359) (lf 3244315)) (node (lf 31339370061863) (lf 6644392003) (lf 136905372803273) (lf 3309933)) (node (lf 16040468655) (lf 14832738501) (lf 132507192058063) (lf 139649252048936))))) (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 16040452263) (lf 5436465227) (lf 131407411994799)) (node (node (lf 100066162565266) (lf 139652204838996) (lf 100066162565266) (lf 100066162565266)) (lf 35737953542169) (lf 991257) (lf 17114718399)) (node (lf 14966579351) (lf 139100906021021) (lf 123710025195679) (lf 3178789)) (node (lf 101716168335525) (lf 1459208065542299714) (lf 1117024664621465768) (lf 3375473))) (node (node (node (lf 13691617436) (lf 1490998) (lf 13691617436) (lf 13691617436)) (lf 106114751766697) (lf 8781650092566125297862) (lf 13577312604388730732592)) (node (node (lf 50031738740763) (lf 1917034) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 122060556427418) (lf 16980517057)) (node (lf 1008911880453079196) (lf 35738356244527) (lf 15101321377) (lf 3424565)) (node (lf 102816082665643) (lf 127007486189767) (lf 130857723322570) (lf 3219847))) (node (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 696403) (lf 206716307046456)) (node (node (lf 4093911069) (lf 139654083887216) (lf 4093911069) (lf 4093911069)) (lf 11585104751533025091626) (lf 68725718556749) (lf 3227907)) (node (lf 95119098552483) (lf 140200686117051) (lf 131407277777095) (lf 3547567)) (node (lf 7315267629) (lf 1044949476249747592) (lf 139104127639725) (lf 98966247473176))) (node (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 14295793812) (lf 1711436586065690684)) (node (lf 2214846487) (lf 33539064504349) (lf 139103053717661) (lf 3244303)) (node (lf 127004935774371) (lf 1581121) (lf 66528037642313) (lf 3514795)) (node (lf 4228259887) (lf 1679437) (lf 61030076833839) (lf 100066832859176)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 7449731147) (lf 140203773452463)) (node (node (lf 88520954929301) (lf 131956025983066) (lf 88520954929301) (lf 88520954929301)) (lf 66524279119897) (lf 8120967241) (lf 17114833121)) (node (lf 53330676293657) (lf 139101174472877) (lf 140202699612319) (lf 3162407)) (node (lf 128104984289445) (lf 117111747322053) (lf 1925227) (lf 3482023))) (node (node (node (lf 148439304618014) (lf 136351656640566) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 62128917192777) (lf 16175194321)) (node (node (lf 120407194837147) (lf 2080894) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 1810525) (lf 16711950529)) (node (lf 2886000675) (lf 69823350956087) (lf 7181492323) (lf 3424567)) (node (lf 129204361715875) (lf 126457663250626) (lf 130857655943338) (lf 3441021))) (node (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (lf 1387141674136010772) (lf 745555) (lf 8389615723)) (node (lf 10805813403) (lf 12685107371) (lf 123709890977997) (lf 3416479)) (node (lf 94569275629730) (lf 105015911309487) (lf 130857454854342) (lf 3178833)) (node (lf 11611234469) (lf 58829979639883) (lf 1080994218401956012) (lf 109961363914776))) (node (node (node (lf 810733705035423890) (lf 131954818023496) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515577) (lf 778263) (lf 16980484317)) (node (lf 4228112411) (lf 35738221977645) (lf 6510338139) (lf 3178773)) (node (lf 127005338427555) (lf 11806208975238779568160) (lf 13282160193960348811304) (lf 3457383)) (node (lf 7449468971) (lf 7315529805) (lf 69826438291503) (lf 116559507521576)))) (node (node (node (node (lf 13423018121) (lf 138550545711156) (lf 13423018121) (lf 13423018121)) (lf 11215908654132681343016) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 101715094446217) (lf 1835104) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 52233044189211) (lf 17114800321)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1144037465621381278) (lf 3195179)) (node (lf 8560118009301034123428) (lf 116561924366530) (lf 109412288176133265261609002) (lf 3252619))) (node (node (node (lf 13825851550) (lf 109963645616186) (lf 13825851550) (lf 13825851550)) (lf 1482915) (lf 132505178595529) (lf 16175177905)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 68725718605909) (lf 1144052860462039232)) (node (lf 11476967587) (lf 69823216705583) (lf 7181459491) (lf 3440955)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 6107586579) (lf 8523833435)) (node (lf 10805813397) (lf 12819325083) (lf 139103053766869) (lf 3178765)) (node (lf 30239321546787) (lf 140200551833775) (lf 130857387475110) (lf 3408215)) (node (lf 12685025453) (lf 129207314784459) (lf 62129856929895) (lf 1245208))) (node (node (node (lf 3691192343) (lf 119860995244116) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 696393) (lf 2089087)) (node (lf 10805829787) (lf 68723839311901) (lf 69825498701855) (lf 3211543)) (node (lf 1035927981531652258) (lf 12953559217) (lf 136904835915977) (lf 3457387)) (node (lf 11879702699) (lf 14832738507) (lf 132507192090831) (lf 131952670539816)))) (node (node (node (node (lf 147339658756124) (lf 109963377180726) (lf 147339658756124) (lf 147339658756124)) (lf 106114751783085) (lf 16040714443) (lf 62129856946281)) (node (node (lf 828750302635278472) (lf 136354475212896) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288719513) (lf 104576584825608357357895706) (lf 16980582641)) (node (lf 123705863938201) (lf 9298010295745849426076) (lf 6510321745) (lf 3211569)) (node (lf 8560118009301034107016) (lf 6912860231) (lf 131407546245323) (lf 3449251))) (node (node (node (lf 5570207763) (lf 1523770) (lf 5570207763) (lf 5570207763)) (lf 1499283) (lf 1008921229322191048) (lf 1007715)) (node (node (lf 1946378261) (lf 138554169589866) (lf 1946378261) (lf 1946378261)) (lf 9150449853405433594024) (lf 68725987057749) (lf 3162371)) (node (lf 1351717) (lf 96111964126363120197550110) (lf 13208364209916567371814) (lf 3375425)) (node (lf 4094009387) (lf 128106595131529) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861782) (lf 121510330671253) (lf 8255135803)) (node (lf 14832607389) (lf 1548349) (lf 123709890928845) (lf 3293453)) (node (lf 56628540203047) (lf 9371810785588751548574) (lf 62129454243881) (lf 3490139)) (node (lf 15906349229) (lf 129207314768067) (lf 62129856897071) (lf 136349643374616))) (node (node (node (lf 100615582834835) (lf 128657088397396) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 991329) (lf 14093884496544365527102)) (node (lf 10671579287) (lf 106115557187741) (lf 8523604047) (lf 3277083)) (node (lf 31339370061861) (lf 13356277955) (lf 136905372803241) (lf 3342701)) (node (lf 11745452199) (lf 15906480325) (lf 132507192058031) (lf 100067638165556))))) (node (node (node (node (node (lf 141841429446674) (lf 119858847760436) (lf 141841429446674) (lf 141841429446674)) (lf 16040583343) (lf 6376005711) (lf 140203773485263)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 6510256201) (lf 17114587327)) (node (lf 14966841503) (lf 106115557138605) (lf 140202833862863) (lf 3195173)) (node (lf 128104447402149) (lf 112713432342723) (lf 1080992019110232232) (lf 3408241))) (node (node (node (lf 385055) (lf 126456051843126) (lf 385055) (lf 385055)) (lf 132503030833321) (lf 1712209) (lf 16175194349)) (node (node (lf 50031738707987) (lf 1966192) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 999920078253801626) (lf 16980385985)) (node (lf 2617548835) (lf 35738356244511) (lf 15101304993) (lf 3522869)) (node (lf 129204361732267) (lf 127007486173379) (lf 130857723322538) (lf 3375485))) (node (node (node (lf 1220755) (lf 138550948364346) (lf 1220755) (lf 1220755)) (lf 1387141674337476644) (lf 6107603027) (lf 16712016057)) (node (node (lf 6241394717) (lf 138555109113976) (lf 6241394717) (lf 6241394717)) (lf 11585104751533025091610) (lf 68725718556701) (lf 3260675)) (node (lf 99517145063587) (lf 106115691372719) (lf 131407277777063) (lf 3195205)) (node (lf 7315234853) (lf 1044949476249731208) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 117108525703317) (lf 1638472) (lf 117108525703317) (lf 117108525703317)) (lf 12819292327) (lf 120960574849172) (lf 1711436586065559612)) (node (lf 4228128799) (lf 68723570860085) (lf 9298167940976811278492) (lf 3260687)) (node (lf 100617059377319) (lf 35738356260913) (lf 66528037642281) (lf 3359079)) (node (lf 7449485359) (lf 6241755211) (lf 69826438324303) (lf 102265856147496)))) (node (node (node (node (lf 13020446866) (lf 128654940913716) (lf 13020446866) (lf 13020446866)) (lf 62125695688745) (lf 6375989319) (lf 9372026984762366017742)) (node (node (lf 84122774184073) (lf 136354072559706) (lf 84122774184073) (lf 84122774184073)) (lf 35737953443865) (lf 6510157849) (lf 17114833089)) (node (lf 10625612834976808796184) (lf 139101174472861) (lf 1144037465621479630) (lf 3227943)) (node (lf 128105521160357) (lf 954875284611965122) (lf 59930565173291) (lf 3359091))) (node (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 1080969475564880040) (lf 12396644407632502292552) (lf 16175194289)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 53332555817045) (lf 16175079617)) (node (lf 6644097059) (lf 69823350956079) (lf 6913024067) (lf 3473719)) (node (lf 129205167055019) (lf 1646665) (lf 1941613) (lf 3473789))) (node (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 680003) (lf 8389615707)) (node (lf 10537361557) (lf 12685107355) (lf 139103322218715) (lf 3449251)) (node (lf 98967322140834) (lf 140200551866551) (lf 130857454854310) (lf 3211601)) (node (lf 12684992683) (lf 12175328513094859710530) (lf 1135037413930401964) (lf 116558433779736))) (node (node (node (lf 954848893111279762) (lf 136352864600136) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558581) (lf 6376022087) (lf 16980484285)) (node (lf 6375596059) (lf 35738221977629) (lf 69825498701915) (lf 3195157)) (node (lf 127005875364007) (lf 11806208975238511067168) (lf 136905372803303) (lf 3211625)) (node (lf 4228243495) (lf 7315628109) (lf 110620845065368920025317422) (lf 123156577386536)))) (node (node (node (node (lf 13423149193) (lf 139650057355316) (lf 13423149193) (lf 13423149193)) (lf 11216124826914795126824) (lf 16040730831) (lf 9372026984762097385646)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115288719541) (lf 51133398278171) (lf 17114734817)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 1843297) (lf 3244331)) (node (lf 8560081976655523119240) (lf 116561924391109) (lf 109411845445267746617638954) (lf 3375481))) (node (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 1482899) (lf 123709085556937) (lf 16175145169)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 68725718605901) (lf 1144052859925168320)) (node (lf 1351843) (lf 69823216705567) (lf 1892455) (lf 3522875)) (node (lf 1053944579064422562) (lf 110514274869385) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 46732801155093) (lf 128655746220096) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 1744981) (lf 8523833403)) (node (lf 14832378013) (lf 105015911211163) (lf 121510733455517) (lf 3195149)) (node (lf 56628003282983) (lf 140200551833759) (lf 1908841) (lf 3424599)) (node (lf 15906250925) (lf 120410416439491) (lf 69826572574827) (lf 126454038577176))) (node (node (node (lf 3691241495) (lf 123159530176596) (lf 3691241495) (lf 3691241495)) (lf 35737953558569) (lf 991317) (lf 1720444884832075870)) (node (lf 10805829783) (lf 68723570810925) (lf 8523604059) (lf 3162395)) (node (lf 1384489) (lf 7121298999747529801888) (lf 136904835915945) (lf 3178861)) (node (lf 11879702695) (lf 15906480331) (lf 132507192090799) (lf 136350717116456)))) (node (node (node (node (lf 1417373) (lf 116560447045686) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 828750302635262088) (lf 138553498501216) (lf 828750302635262088) (lf 828750302635262088)) (lf 136902151184567) (lf 122610379350219) (lf 16980582625)) (node (lf 123708011454617) (lf 9298023808193998979228) (lf 12986944728738600452128) (lf 3326257)) (node (lf 1400875) (lf 12027736546106405347394) (lf 131407546245291) (lf 3473785))) (node (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 1532067) (lf 1080978823360118984) (lf 203417839222866)) (node (node (lf 4093878299) (lf 139653681234026) (lf 4093878299) (lf 4093878299)) (lf 9150449853405433594008) (lf 53332555767837) (lf 3187075)) (node (lf 29139809902627) (lf 106115691405495) (lf 13208337187768711561254) (lf 3408193)) (node (lf 7315234859) (lf 1044949476249747652) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 117108257235091) (lf 139650862661696) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 14765695172) (lf 2072701)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 139103322218709) (lf 3326221)) (node (lf 10846928735012546469922) (lf 9371810785588751483038) (lf 66527500755017) (lf 3277149)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 69826572574799) (lf 138548666662936))) (node (node (node (lf 100615985504407) (lf 131955623329876) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136297) (lf 794649) (lf 1720444884026638398)) (node (lf 12819095707) (lf 103916399665325) (lf 8523603999) (lf 3178785)) (node (lf 57727649128485) (lf 13624713411) (lf 132506789159081) (lf 3162479)) (node (lf 12819226795) (lf 15906611405) (lf 140203907735727) (lf 102266661453876))))) (node (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 5302214727) (lf 140203773485231)) (node (node (lf 18143619768341) (lf 1785946) (lf 18143619768341) (lf 18143619768341)) (lf 31339638497305) (lf 8120868937) (lf 140203706269886)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 140202833862815) (lf 3227941)) (node (lf 101716705222823) (lf 117111478853827) (lf 1117020816129196200) (lf 3441009))) (node (node (node (lf 647199) (lf 128655075131446) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 62128917192783) (lf 16175194345)) (node (node (lf 10404224882845128286226) (lf 2031736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 120960977551514) (lf 16712081633)) (node (lf 2885984291) (lf 69823350956091) (lf 15101206689) (lf 3359031)) (node (lf 129204227498147) (lf 113263121064130) (lf 1071986469458493610) (lf 3391869))) (node (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 5704933443) (lf 16712007864)) (node (node (lf 6241361941) (lf 139654620758136) (lf 6241361941) (lf 6241361941)) (lf 11585104750433446215706) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 99517413499043) (lf 140200686117039) (lf 128108608413863) (lf 3342663)) (node (lf 7315365933) (lf 1663051) (lf 1135039063399416012) (lf 102264782405656))) (node (node (node (lf 117110136316053) (lf 126457259802696) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 120960574849172) (lf 14020088513050138345532)) (node (lf 6375612447) (lf 68723570860077) (lf 9298167940976408625308) (lf 3293455)) (node (lf 127005338443943) (lf 35738222010417) (lf 62129453998121) (lf 3408231)) (node (lf 3154468903) (lf 7315497035) (lf 69826438324271) (lf 105564391079976)))) (node (node (node (node (lf 110512261243017) (lf 131953475846196) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446957) (lf 7449731143) (lf 9372026984762366017710)) (node (node (lf 101715094462613) (lf 138553095848026) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 8120770585) (lf 17114800369)) (node (lf 10625756950164884652056) (lf 139100905971885) (lf 1008928926708908190) (lf 3309863)) (node (lf 128104447385737) (lf 112163609419970) (lf 61030076801099) (lf 3391859))) (node (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 1499317) (lf 114912858317001) (lf 16175177961)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 68725987057755) (lf 1144052860462170336)) (node (lf 6644129827) (lf 69823350956063) (lf 6913024035) (lf 3359035)) (node (lf 129205167022243) (lf 5436416071) (lf 68727060930667) (lf 3506557))) (node (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 12685058197) (lf 679955) (lf 8389615675)) (node (lf 12684861595) (lf 103916399583387) (lf 123709890977949) (lf 3547567)) (node (lf 98967590576290) (lf 140200551866543) (lf 127558852591782) (lf 3342673)) (node (lf 15906218155) (lf 120410282221763) (lf 1135039063399170220) (lf 119856968712216))) (node (node (node (lf 954862087519248530) (lf 138551887888456) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772813353) (lf 1540282755110715414) (lf 16980353213)) (node (lf 6375596055) (lf 68723839311925) (lf 8523620447) (lf 3227925)) (node (lf 819750800968704162) (lf 11806208974138999439392) (lf 132506789404873) (lf 3391851)) (node (lf 7449468967) (lf 14027432139) (lf 132507192090855) (lf 1376296)))) (node (node (node (node (lf 368669) (lf 102266795671606) (lf 368669) (lf 368669)) (lf 11216124835161333661736) (lf 13893198023) (lf 9372022478413690945710)) (node (node (lf 828750302635278484) (lf 128657893703776) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614297269) (lf 104576584825608357357961290) (lf 17114734785)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 53332690051105) (lf 3309867)) (node (lf 8560118005452542083208) (lf 1630279) (lf 109412288176133265261412394) (lf 3408249))) (node (node (node (lf 1543675923) (lf 119859250413626) (lf 1543675923) (lf 1543675923)) (lf 1532087) (lf 132505178579145) (lf 16175145137)) (node (node (lf 981871590655615122) (lf 131957099724906) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 68725718605853) (lf 1144050660901912768)) (node (lf 1368227) (lf 69823216672815) (lf 61029808365607) (lf 3277119)) (node (lf 1417261) (lf 128107132035269) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (lf 34638441930791) (lf 51132995624981) (lf 8255266907)) (node (lf 12684861589) (lf 12550758555) (lf 139103053766861) (lf 3244301)) (node (lf 56628540153895) (lf 7084410014100092207262) (lf 66528037642343) (lf 3359067)) (node (lf 12684992677) (lf 129206509461699) (lf 69826572574823) (lf 128653061865496))) (node (node (node (lf 10256632915856673923090) (lf 1736788) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737953558553) (lf 696345) (lf 1720444884832075838)) (node (lf 12819112095) (lf 68723570810909) (lf 69825364451407) (lf 3195163)) (node (lf 26940786663461) (lf 6644342851) (lf 128108608430249) (lf 3195245)) (node (lf 12819243183) (lf 14027432133) (lf 140203907735783) (lf 138549740404776)))) (node (node (node (node (lf 1679517) (lf 119858981978166) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 122610379350171) (lf 16980582593)) (node (lf 864779649745649816) (lf 1564735) (lf 15101321437) (lf 3375413)) (node (lf 10994520702001000833058) (lf 113812943986883) (lf 130307900137643) (lf 3539321))) (node (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 1532051) (lf 1080987069898670284) (lf 2039929)) (node (node (lf 6241361947) (lf 136355548954736) (lf 6241361947) (lf 6241361947)) (lf 9150449853405433495704) (lf 68725987057741) (lf 3195139)) (node (lf 29140078370853) (lf 106115691405487) (lf 13208364209916567142438) (lf 3440961)) (node (lf 3288703013) (lf 936859236700815496) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036613654) (lf 120960574849172) (lf 68726792364093)) (node (lf 1302559) (lf 68723839311931) (lf 123709890928797) (lf 3162383)) (node (lf 10847144907794660253730) (lf 9371810785588483047582) (lf 66527500754985) (lf 3318163)) (node (lf 1433647) (lf 1053955576194228418) (lf 69826572574767) (lf 139648178307096))) (node (node (node (lf 86871620378770) (lf 136353669906516) (lf 86871620378770) (lf 86871620378770)) (lf 66524279136281) (lf 991305) (lf 14093884496544365527102)) (node (lf 14966579355) (lf 103916399665309) (lf 123710025195727) (lf 3211553)) (node (lf 57728185999397) (lf 13624729795) (lf 136904835670185) (lf 3285391)) (node (lf 16040452267) (lf 8707854109071898132676) (lf 140203773485287) (lf 105565196386356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226a465c0cd0045 0x21d2466c87f08e2 0x2336466847508f6 0x2292467c47b1125) (w 0x234645388a10aae 0x234e13982790ffd 0x234c40c82850ff5 0x235e23f881a91ab)) (q (w 0x236623d847f10c5 0x118a46dc2851031 0x5a42a748dd80ce 0x23862ab864291bf) (w 0x168a471c1630a9d 0x1b343d548e586fa 0xaa474c66111cf 0xf541c048eb8dc2))) (q (q (w 0x23be177866291db 0x1282478c3310ced 0x23d61ec88f38a12 0x23de2e185c10045) (w 0x1c9a47cc7650a71 0x9643ca88fb8f6a 0x1aec3d086d291fb 0x16a247fc0050036)) (q (w 0x1aec002490187b6 0x240e2e9853a8d77 0x1b0600d86c10da9 0x181401946d58dc2) (w 0x8a482c6070dc3 0x8fc006490787a6 0x8a485c23d1213 0x243618183018602)))) (q (q (q (w 0x8a487c30311ed 0x1c8412344d789ae 0x142401946cb8d96 0x962489c50b1223) (w 0x1cc12d491582ae 0x246605984a2922f 0x1cb43b5c78b0ed5 0x24763d487969237)) (q (w 0x247e1a8834f0065 0x128a490c0b10065 0x17e40194923859a 0x249e0d785aa924b) (w 0x91c1b5808704b5 0x1b3438f873b0e56 0x21e3d987b90da2 0x16a2494c3050045))) (q (q (w 0x36c27283f307fa 0x24b63da87649257 0x1c82497c2e50489 0x1e6c3dc491d923a) (w 0x1cbe368872e9263 0x1e4c38649338586 0x24d625786648e1b 0x24de3cc879b0f0d)) (q (w 0x1e5449cc7b50f65 0x191a49ec6771277 0xc2c011493f855a 0x1c9636787248617) (w 0x15324a0c4c90945 0x1ea43d349438ba2 0x19944a2c7970f4f 0x1b443d98674928f))))) (q (q (q (q (w 0xe2422e46d18e3e 0x252e16f86649293 0x1bda4a6c5dd0ce9 0x104433b46f78f46) (w 0x15fc49f494f8cf2 0x1bd63d086f492a3 0x1cea366c6cd0f31 0x1172393c7270f6a)) (q (w 0x17842a049538716 0x24c649886768a83 0x24f647085d71279 0x1cf4390c7a90e41) (w 0x255e100803292ab 0x15324acc4ef0cf1 0x239c391495b82d2 0x19d24aec66511cf))) (q (q (w 0xa5c323495f8bd2 0x258e17282c492c3 0x1b2601586c90dd1 0x1cda374c3990a71) (w 0xac19d86e50efe 0x1cde3cd87548677 0x13bc3aac32b0cf1 0x259e49c87a492cb)) (q (w 0xcc44ac49698cc2 0x25b6111819a92d7 0x152a492c5fb1249 0x47404d496f8746) (w 0x136426b49718562 0x21942b387ee89af 0xfe41c94973914a 0x153c2fd816e92eb)))) (q (q (q (w 0xfe41c649778a96 0xc2e186830a871b 0xc524bcc1690331 0xe4a18ac317003a) (w 0x19ea18bc37d07e2 0x1d7c3c0467b864e 0x1e0601585ed0dce 0x19924bdc055048d)) (q (w 0x1af435d497d85de 0x1af647487988d77 0x152a369c6d30035 0xb7412247998aee) (w 0xb741b548e9850a 0x1e0c3da88f892ff 0x23e61cc842b0c3a 0x1afa36ac6d50055))) (q (q (w 0x24c439546bf8f46 0xc8412d493184b2 0x1aea4c1c0731303 0x178429d4985889a) (w 0x26262158622930f 0x19d24c5c42b0c39 0x178429c498d89de 0x1b3e3678740931f)) (q (w 0x26463df874186d6 0x12824c9c3df0951 0x175433a499589a6 0x2666108861e932f) (w 0x1da24cdc397077d 0x26763dc87698f36 0x1ee4395c79b0e55 0xcac3aa8259133f)))))) (q (q (q (q (q (w 0x268e0ab853a9343 0x265a124c0550491 0x19c15f49978ca2 0x14ac29c42bf8576) (w 0x1af432149a58ba6 0x269e4b386748d7b 0x259c33249a98cc2 0x26b6033809c9357)) (q (w 0x1ecc3c1c7b50f05 0x1e924d7c61d0f67 0x193c4a5492d925a 0x193c17286649297) (w 0x240416b84a89363 0x2cc4c949b387b6 0x16bc33049938012 0x1d8c3b049b58c96))) (q (q (w 0x1b8e371802a8ec3 0x1e224dbc3270ced 0x58c2a647898f16 0x26ee4ce86749373) (w 0xdd24dec93b0ce9 0x12c05a49bf8562 0x270e32886769383 0x27163d5872b04b5)) (q (w 0x252a3a8c79b0ea1 0x192433049c78956 0x272e324898c9393 0x26c04e80410105) (w 0x1df63d0877c939b 0x273e34383430d71 0x1b7a4e8c37d07bd 0x2c12046df8f42)))) (q (q (q (w 0xd1c01949d38012 0x275e1a9803293ab 0x18f24ecc1d30625 0xc8412c478f8f1e) (w 0xb7c42a49db84ea 0x16bc30e49dd907e 0x277e21585d30ab2 0x278600f80210625)) (q (w 0x138e27184e10045 0xe9c209841f0c71 0x279627e867893c7 0xd661ad802d06b1) (w 0xd6e00f801d0b95 0x19dc4f3c3271031 0xcc416249e991e2 0xac36f871893d7))) (q (q (w 0x171c01085c88e33 0x17263d387848b8f 0x21ca4f6c61f0cc6 0x40c01949ef8896) (w 0x1d963c1876493e3 0x4c0cd47838c3a 0x3cc065812093e7 0x27de098814e93eb)) (q (w 0x19d24fcc4210065 0x10d429449fb8bc2 0x27fe291837493fb 0x1934500c4af0cc1) (w 0x2816007809a9407 0x1d123d9c7b30c3d 0x1afc00247458f46 0x281e32486628d7f))))) (q (q (q (q (w 0x26d2504c163029d 0x26bc4e54a0b92ce 0x12bc43949af8856 0x283e2d78662941b) (w 0x1d7c36d4a118c96 0xdfc1d346db8036 0x285606382469427 0x14e02982f7048d)) (q (w 0x96250bc4f30cf1 0x19920f7c1f103de 0x286e2608a1985ee 0x8a36fc6df0055) (w 0xca50ec5bd0b7e 0x1dba2f9c5f50be6 0x1e6c391476f8f52 0x27250fc2450e47))) (q (q (w 0x1e2c3b94a21801e 0x1e2e13889168ee7 0xf0a511c3d90845 0x18042d14a25801e) (w 0x7644fb4a2787b2 0x5ca4fbc19b0332 0x8418e41318262 0xdaa514c0db09ce)) (q (w 0x2742515c10b0506 0x192433b49d187e2 0x28be32488ee945b 0x2812478c65511e1) (w 0x14ac2a04a31856e 0x25ae32a896a8a83 0x21a33dc6550cf5 0x1b0c002408784e2)))) (q (q (q (w 0x1b1636280048d87 0x6a002c6c70009 0x1b5c00d46c78db2 0x6e36e801a8daf) (w 0xaa36cc6e50055 0x1e3431e402b8dce 0x18f63c8863c8dbb 0x1cd2372c7630eb5)) (q (w 0x1ed43ab46e78e86 0x1b763da86dc8e6b 0x1d62398c7a90e61 0x1ea43c747438f52) (w 0x18f63cd863c8eaf 0x1c42385c7a10e15 0x1e8c37647118f42 0x1c163d187048ddb))) (q (q (w 0x1d22389c7a30e25 0x1e8c3bb47498f46 0x1bbe3c986ee8eb3 0x1b0a383c7930e0d) (w 0x1dfc36246c38f26 0x1b1e3bf86c68d8b 0x1236cc77f0db1 0x1d7c01540058ebe)) (q (w 0x1c7639c871c8057 0x20da00dc7390035 0xda239cc839095e 0x9d40ab82590e4e) (w 0x8ec006475b8642 0x42c146836e8ebf 0x168c0e785aa8ec7 0x1dfe1ed83808eef))))))) (q (q (q (q (q (q (w 0x1e36190827506d1 0x19823c7c5730c8d 0x1ce639c88370c9a 0xf4c24e838f08b9) (w 0x1ddc011479187b6 0x1f4a3c9c49d09aa 0x190a3cdc8230546 0x1ddc2e747a18aca)) (q (w 0x7c05a47a38b46 0x201c23d88108f53 0x226c23e87da8f6b 0x28ce4d888089137) (w 0x28d61be83890f45 0x20de326864f106d 0xb9440384af1009 0x1e4a51bca330cc6))) (q (q (w 0x36422e479389a2 0x139422e4a3988c6 0x28dc39c4a3b9472 0x120c3e84739906e) (w 0x7ec0194a3788f6 0x224c2578886947b 0x228a520ca33147f 0x9d43e24a438b5e)) (q (w 0x9dc3e04a45851a 0x229a522ca450fc6 0x40c0414a478aca 0x226e51b889a9493) (w 0x1fa525c38b077d 0x1924423407f8206 0x18bc2d14a4d8c9e 0xbc2864a4f8c4e)))) (q (q (q (w 0xb4289450d8a22 0x294621086150a23 0x2292529c3310cf1 0x1d5440b4a439486) (w 0x3fc05a4a559062 0x29662e9859094af 0x294c4148997104d 0x19e452989e694b7)) (q (w 0xc9c198881893cf 0x279e4f38a5494bb 0xe024c3c52b130d 0x20fa52ac41d0832) (w 0x6c252fc64f0c96 0x1064530c5ab0eee 0x28742d14a638062 0x6bc50e85a494cb))) (q (q (w 0x5ae0b5855294cf 0x29a613f827d0f81 0x29a43f182930f89 0x10a421386d494d3) (w 0x29ae0d285a6884f 0x29b644f84eb1121 0x29b427784f51109 0x29be32a89e694db)) (q (w 0x29c63f082730fc5 0x29c413e82890ff5 0x29ce193885094e3 0x29d63f382890ffd) (w 0x29d414782850fc1 0x221c275889294eb 0x29e63ab87b694ef 0x224a53dc23902e1))))) (q (q (q (q (w 0xc3447b4a7d88e2 0x29fe53e8876861b 0x23fa3adc2110eb5 0xccc36a4a81814a) (w 0x8343104a83866a 0x2a1623e87d2841b 0x19d2543c41f074d 0x14ac2f087570f6e)) (q (w 0x2a2e198825a9513 0x2a402c86ef0df1 0xdac05c803901c2 0x38612382c51456) (w 0x2a36108828106d1 0x217a547c6cf0f7d 0x218a548c47108f2 0x218e548887508e6))) (q (q (w 0x912549c157130d 0x2a5e1708a95827e 0x22fa54cc21106d1 0xda254dc7f5151a) (w 0x190a54ec8e902fa 0x11443ab49bd937a 0x2192298c531153f 0x175430e45698ad2)) (q (w 0x114c3614aa18856 0x111c22486ba88a7 0xdde1bb83829547 0xe0e25e84b90d81) (w 0x152a25cc6e70f7d 0x134c23044bd8bde 0x12e625c82c4954b 0x382553c41913a1)))) (q (q (q (w 0x1ee4391832705ba 0x1efc36787b70e62 0x2aa6026846081c3 0x2aae3dc8723048e) (w 0x1472556c289114d 0xe40544aaf821a 0x1bdc38981a1058e 0x91c05d82c48def)) (q (w 0x2ace38381409563 0x2ad61718057048d 0x169255bc0730f81 0x25541234ab9834e) (w 0x1f1255dc0551456 0x228a14ec2b5053a 0x214a55ec8a50baa 0x8e43af4abf8bae))) (q (q (w 0x2174190882e9583 0x2aee16e8aba9587 0x111e22384490d7d 0x112640785d71015) (w 0x2a2562c1a1058d 0x2b1e55a824700a2 0x1e94391872f058a 0x24cc38f4ac98f56)) (q (w 0x1b4c499ca97037a 0x26c433184c3098a 0x1b6436f86fb1592 0x1bd43694ac985ca) (w 0x26c416284c3158e 0x1e9c3988ab5152e 0x253c3dc87b70e46 0x68255ac2e51592)))))) (q (q (q (q (q (w 0x2a2563c6db0e2e 0x91c36380390df6 0x11ec4534acb952e 0x1b6c3bc85b8959b) (w 0x2b462c681a0959f 0x92a51eca3d0b49 0x177c2dc4ad3827e 0x2b2c1624ad58bce)) (q (w 0x1ee43db87230e62 0x23ac3bc8ad50cee 0x12fc49986c10db6 0x13cc17289b10cc6) (w 0x239c0294ad589e2 0x1cbc55840539436 0x286c3d587a50e46 0x19e2558cad505ca))) (q (q (w 0x26c42558ab11556 0x2acc36b4aab85ca 0x131c363875c9563 0x91c391873295ab) (w 0x2b5405f80c7058a 0x26c433183ed1266 0x3ac565473385ca 0x3a401e80a89267)) (q (w 0x43436f86fc95af 0x26c44b38678821b 0x19e256cc4af09da 0x1cc449c82c50926) (w 0x283256dc7970f2a 0x42c1b54a0d8976 0x23f43214add85be 0x3247ec55f02ae)))) (q (q (q (w 0xc9c56e4adf815e 0xcd419988ea95c3 0x8362ef820c95c7 0xb9c33181bd0585) (w 0x2b9e1bf800c95cb 0x1b02574c7130341 0xb8c50a4aeb87da 0x285647b867085c7)) (q (w 0x91c01782db07be 0x10c05a837d07e2 0x128c250804d019a 0x2bb6269845d08c2) (w 0x1192577c30b0ce1 0x10c0354af1819a 0x152c4504af3819a 0x5b60b6855295eb))) (q (q (w 0x2aba57bc3db0019 0x3fc2534aaf884e 0xdc1ce846e95f3 0x32001c0590006) (w 0x28424c439d870e 0x1804301803295f7 0x2bfe198891695fb 0x38632a828101c1)) (q (w 0x28aa54ec2dd1539 0x2c0e1938b0185ba 0x682258c4b115f5 0x2b344494afb8e22) (w 0x2c1614487ee959b 0xe3a57ccaf90941 0x91a583c37b0766 0xb845694b0985b6))))) (q (q (q (q (w 0x386070885085c3 0x19e2569c413087d 0xb745464b0b864e 0xe0c3808aae951b) (w 0x23aa1c1c8eb0db2 0x13b42ef85d50dee 0x253c05d813d01da 0x2a5c16286790cee)) (q (w 0x1cc449c8247048a 0x1cfc39e873b0e46 0xb74140821106d2 0x1a6c4528851064e) (w 0x2b3445486550d3e 0xa0c55d46d98fde 0x2abe2eb88a08def 0x219255dc78f1141))) (q (q (w 0x175c55d8b0d88f2 0x1aa44528675161f 0x2c4632a8a53053a 0x2c4e163813d0341) (w 0x5c06080b90496 0xa741988aaa962b 0x188258bc65504d6 0x5ec213817f161e)) (q (w 0x118402682470496 0x286c199833505ca 0x198c2db89b10956 0x2b1a213c65505ca) (w 0x146c3104ac78bbe 0x134125813d158e 0x5fc0bd84ab08c2 0xb0c230804d0496)))) (q (q (q (w 0x286c24884271556 0x16bc4d884bf0956 0x195417286630b6e 0x1cc43c488a5162e) (w 0x1edc3dd87230f4e 0x124423e8b110f72 0x5ee56686a90db2 0x5fe3db87a71481)) (q (w 0x2292213c4af1361 0x1f3a520cacd0d52 0xa7415a833115b2 0x16dc541429d8caa) (w 0x26c450d8739097e 0x218239cc6550582 0x12bc3e7cabb08f2 0x125c1bc83cc90c3))) (q (q (w 0x1474214844b0c7a 0xf3458a810c879b 0x1f3c57187130e92 0x1cbc39a876110c2) (w 0x1eac3d287af0e46 0xa741b182e50e72 0x2b3436c817b08fa 0x19e41998335132e)) (q (w 0x195433a85d70bba 0x1b640bd817f1482 0x38433c417b89de 0x115432a8a7315b2) (w 0x38636c817b09de 0x5ee49789331625 0x1ee43db87230e62 0x1b6c2ee87170cea)))))))) (q (q (q (q (q (q (q (w 0x21f42d785b71506 0x198c25f84bb095e 0x14c19982e51362 0x21da029c655050e) (w 0x1eac391824700aa 0x14e172828700a6 0x5fe4d884bb10ed 0x12ec54185dd10f9)) (q (w 0x1774452429d897e 0xa76260829c879b 0xcd41e683831149 0x195433a83270666) (w 0x18f41bb84588707 0xdde3a88745088e 0x12141bb83cd15c5 0x6402b824b027a))) (q (q (w 0x1c8c14e88770706 0x24e433a82e50f56 0x1ebc3b086550f4a 0x11e4001401982fe) (w 0x1bb43a38059089e 0x17742eb8ae30d92 0xccc19a84bb10fa 0x10ac227800280af)) (q (w 0x1bb43a3851d00b2 0x175c57186c9021a 0xccc19a887d0bba 0xb8402b8471064e) (w 0x1cdc3918019002e 0x1e9449c86750f56 0x5fc3d787610caa 0x239c123400380a6)))) (q (q (q (w 0x1aa427780028033 0x14e143897a8007 0x212402bc5790c8d 0x14c3e482a3090a) (w 0x12ec4d887ab0e46 0xc35a884b14ba 0xe172865d064e 0x19e43db87a702fd)) (q (w 0x38400184ef0caa 0x1fa2001c6d9159a 0xc3f740538856 0x3863d387288007) (w 0x43647585d515d1 0x19dc09e80ed03d6 0xc449417f929e 0x1c5c172817a8007))) (q (q (w 0x1c8c123417b8db6 0x4be0978ad083d7 0xa1e40480031155 0xa761be83f1071d) (w 0x42c1b642e188ba 0x16dc3314377851a 0x19921e6c2e70707 0x1982223c4c105d2)) (q (w 0x111c36984bf0b6a 0xa345704447879a 0x11662b68646851b 0x2144242c6a51151) (w 0xa243d0451d864e 0x215a364c8c51182 0x2a6a36cc8bf153a 0x1b62389c85905ba))))) (q (q (q (q (w 0xa2432182890aca 0x1b3c36486a50e26 0x1ee43df87230d9a 0x147632a851d0cf2) (w 0x2a62364caed1095 0x5fc16146d985ba 0x24e454b8245058a 0x1cf439d87230e62)) (q (w 0x1b24426417f8e7e 0x13a416084f508ea 0x190c3cb8721064e 0xc9c42c82890aca) (w 0x1b2623a884a8acb 0x1e7c36787130db2 0x1d163d088a68e73 0xb044438aed0e72))) (q (q (w 0x13d4452856509d2 0x1c4e3d087128e73 0x1d1e144828110b1 0x1c843cf873d0e25) (w 0x15943a387390e4a 0x147424286b1114a 0x2a3c33c4485850e 0x147632a83270db2)) (q (w 0x4322b2c47f1091 0x11d443b410d81da 0x10b400d874e8e27 0x1d1e29587568e73) (w 0x19da3a4c47f10c9 0x195419987518bbe 0x1ebe3a488a68ec3 0x1fba0bfc17f0db1)))) (q (q (q (w 0x175c4564485890a 0xa1a36cc675132e 0x14723e7c4850d56 0x2294428851d8502) (w 0xdfc20b83a690c3 0x1f3e3e7886091cf 0x5fa430c4c908c1 0x216c19382dd0502)) (q (w 0x1f3c355869d1182 0x1fbc2428655050e 0x294050805882ff 0x1c943cf8744890b) (w 0x1f3e37387b08e4b 0x24ce3d28735092d 0x2a0a4bdc6f515ad 0x2a0a520c4b5096e))) (q (q (w 0x26c433182e30b6a 0x19543d087970f4e 0x2a0e2ee8a9705ca 0x1ee43668aad0e89) (w 0x2a0c33a47458cf2 0x19543d087951272 0x1d145568725114e 0x1c960bf8655114a)) (q (w 0x5ec38884931589 0xb8c17286550da6 0x2b6c0768aca82f7 0x16bc09e817b058a) (w 0x9143b082e30b6a 0x24e44d88663079a 0x1e543d387210e62 0x195414487a10f2e)))))) (q (q (q (q (q (w 0x5ee45288a705ca 0x1d844a780ed1591 0x19543978939058a 0x12e43b040ed85ca) (w 0xb9432a8ab51596 0x23ac3df87608973 0x12dc16286c10dce 0x26c41e68493096a)) (q (w 0x13e427b82e50caa 0x5fc0bd87248dcf 0x1c96015871682f7 0x14743a2c6ab10a1) (w 0x1aac539451d914a 0x253c4b387329507 0x1cca54dc65509ee 0x432373c6550dce))) (q (q (w 0xb143b08677027a 0x24e44978a970586 0x1eac3d287230e5e 0x145454d86e7021b) (w 0x2ad209ec2e50caa 0x1954013802909ee 0x12cc27e84b88053 0x4f44d884c50986)) (q (w 0x26c425980ec8973 0x3b438f84b881db 0x1954014810d027a 0x2b52014c13d05ca) (w 0xa043a240ed817e 0x14744528a830052 0xa60bf828702f6 0x682086c1290281)))) (q (q (q (w 0x91a09ec1270372 0xa43f7417b923a 0x12e63cb864282ff 0x19d228ec4f5110d) (w 0x190c45346e789ee 0x5fc35682868e67 0x153248ec32710a2 0x14ac4814a838bde)) (q (w 0x13e02782469207 0x2a5e0b482a1032d 0x2a6e12d81ed04b9 0x103454ec0f111d5) (w 0x2ab63b2861e9557 0x129a555c6c11555 0x132457984a30f22 0x27145174ab590c2))) (q (q (w 0x4ac0cf4abb8656 0x3cc2944ac583ce 0x187449b8642958f 0x271603989c4926f) (w 0x1ca2564c2df0eb5 0xdec1d546cb8d96 0xc3c18880229597 0x7c00e85cc861f)) (q (w 0x2b4607c81228b9b 0x1e9256cc419094d 0x15fc3234adb8dba 0xf0456983c495c7) (w 0x26407a812295a7 0xe644d24ae9813a 0x1e36108878c95db 0x2c3e32485d713d9))))) (q (q (q (q (w 0x2c4608280ff05b1 0x26da589c64912f9 0xcac12c49b78caa 0x2c5e0d685a4962b) (w 0x7be19b81ef0ced 0x19f219bc2cb0361 0x30c1b44b198ba2 0xebc29c40c386da)) (q (w 0x1b743ca4b1b8c3a 0x111a58ec6430dbb 0x142c25044478c9e 0x2c862618660963f) (w 0x19e217ac2f50705 0x3be19c825b01de 0x1b7a19cc4170aa5 0x5bc2a943838bca))) (q (q (w 0x2c8e00c86628bcb 0x20a592c5750c8d 0x17544e140f581ea 0x9b4190897e964f) (w 0xca403a825a92ff 0xbbc1b4407584da 0x964595c1771653 0x1c8c39586cf048a)) (q (w 0xcac13687b90f7e 0x8141af4b2d85de 0x2cc62068538965f 0xda2599c5710a99) (w 0x6fe1758245037e 0x1992175c2eb1529 0x23fa54ac4b30c9a 0x7841b448ff806e)))) (q (q (q (w 0x2cde0928244966b 0x198a0f6c1ed1669 0x4741ba4b358c9e 0xbbc4f6429b8536) (w 0x189c3434b398422 0x39407386789677 0x1814284868681cf 0x128421085a2967b)) (q (w 0x2a5e2ba8a96967f 0x2d0632984f50cf1 0x270a5a1c2090c71 0x18dc3574b458bc2) (w 0x13ec4af4b4786ea 0xbcc25b86649693 0x2d3627a89969697 0x19a258bc603162d))) (q (q (w 0x101454e4b4f85de 0x2d460e581b0953b 0xcda5a9c0cf0169 0x13d433a4337839a) (w 0xfec1c74b558ca6 0x36c06882d896af 0x1ffc3ad87fc96b3 0x1f8440587fb101e)) (q (w 0x55c03987d496b7 0x9625aec25904b6 0x2b642514b5f84da 0x2d862b885ce95b3) (w 0xdfc2a5855302de 0x8bc1188a6107ea 0x2d8e11a8233001a 0x253c07381e511d5))))))) (q (q (q (q (q (q (w 0x8d400641e58cee 0x59c2a64b658466 0x114a5b4c57116cf 0x36c011445188a2) (w 0x1b943de445387fa 0xab415780108dcb 0x16d417486d28f7b 0x24fa174c6610cca)) (q (w 0x78c3a8493f8aea 0xbf417f802283c7 0xbfe0d785a885fb 0x3641c6800900d9) (w 0x211c549883e871b 0xb7c40b4751902e 0x2dae118822f1032 0x2db6015870f02b9))) (q (q (w 0x2dbe1e18acb0789 0x11825b8c1630329 0x2cc2534b7380ce 0x1dac3dd89ca96eb) (w 0x2de6177824696ef 0x12825bdc1c306d1 0x104430e4b7d87b6 0xb7c3314405880a)) (q (w 0x29ec13444118c9e 0x16dc107861e94f7 0x2dfe1518646841f 0x19925c0c6cf06dd) (w 0x2e161798b83898a 0x2e1e25b84b50d81 0xdaa5c4c0c715a9 0x71c1b74b8b818a)))) (q (q (q (w 0x26ac33b4b8d8386 0x2e46004806a971f 0x2e4e15580671441 0x5ba0d7c1af0b49) (w 0xcac5af4b95826e 0x2e661728662972f 0x257a471c3a711c5 0xb7c3c64b9b89e2)) (q (w 0x193c1728b22973b 0x2a763608a9c973f 0x2a825d0c64912c9 0x2405a4aa18ace) (w 0x2e9627789969747 0x2e9e195815716bd 0x2ea6177826d0489 0xca5d5c33104b1))) (q (q (w 0x104c1e2496f92de 0x4cc5a84bad8782 0xcde09c83368267 0x154a097c1bd025d) (w 0x19544f54b518bfe 0x294e32a8a5293d7 0x2bb22fdc5fb16d1 0x193c5cc4aed8ab2)) (q (w 0x263e295898e96d3 0x14c2531c42114c5 0x196c25845318cae 0xf3632783cc8963) (w 0x2c2a175c28105d5 0x19544f44b0b8caa 0x29be1608a6e93d3 0x296a55dc26d1575))))) (q (q (q (q (w 0x19445444a5b8caa 0xe33980029513 0x5fa572c64f15c9 0x19cc014417f8486) (w 0x24760ba891c8053 0x183630680310c1d 0x5fa001c2430005 0x5d4014417f8ce6)) (q (w 0x183e121891c8053 0x66248ec2030065 0x3c0cd4b99801e 0x275e1aa89d6975f) (w 0x2ec62d685a31485 0xf041e183f70725 0x1b2c48b4bb38756 0x3441fc84e68d97))) (q (q (w 0x2ed618b84a90942 0x283443a84b31109 0x9dc1908adc910b 0x1fec3e187fd141b) (w 0x11c05a4add8ffe 0x2ee600e84e6976f 0x12a425080d10169 0x2ef608083569777)) (q (w 0x1ffc3fe82df16b5 0x2b6e56d866096b7 0xf7a4c0c26d1301 0x102c3c04bbf87e6) (w 0x19e433a849703e2 0x2c2a205c9390e6a 0x2f0e2088bc192ce 0x65a5e2c4ff0065)))) (q (q (q (w 0x259c2084bc782c6 0x7241154bc9936e 0x27244b387549797 0x19244d44bcd8c92) (w 0x2f3e03c800c9353 0x275212fc33104bd 0x3c1df49d58692 0x7b40958afa97a3)) (q (w 0xfb405f85af0da6 0xf3412c82c50586 0x193c16f894b0822 0x23ec3cb87310f4e) (w 0x2bee3cf86cf0f2a 0x2e62381c70b0e05 0x414019470b8afa 0x34c08f4b99840a))) (q (q (w 0x2ede07d8bb697a7 0x325eac60b0d0d 0x15d42a64bd7847a 0x133c05584a297b3) (w 0x14f25edc3d30046 0x6c229ec1570ac2 0x6c62d485a303fe 0x2f7646086491185)) (q (w 0x223e3248653111d 0x223c464864d1121 0x2f7e195867c911f 0x8a5f0c4d1094d) (w 0x5ba5f1c4db09be 0x2f962a7854b0406 0x18725f3c0d1176d 0x23dc2d24be98b92)))))) (q (q (q (q (q (w 0x1bb637686fe97d7 0x2fb60ed81d904a5 0x2bee13c8afb0c85 0x2fbe461832b10ad) (w 0x2fc61fd83fd08c9 0x53a027c283009d 0x1b744704bf383ae 0x2fd614288e08dbb)) (q (w 0x19c5fbc0d508c1 0x1354268802297f3 0x2ff61d1855097f7 0x157e3f7855f1141) (w 0x20de24888371269 0x24d613a81531629 0x1e025bdc1c716f5 0x1b523c0c677129e))) (q (q (w 0xbe40114bff8792 0x14ac36e42fb85f6 0x6ae0d580328dbb 0xba257dc32115f5) (w 0x13e436f88eb170e 0xf3432d8679129e 0x24e43b087970f4e 0x1b7c1744b878f2a)) (q (w 0xcd41e6865b1482 0x29042ee86e69483 0x1e9c49c8761170e 0x290632d87970f2a) (w 0x2a1e2a68a870a9d 0x261a1bbc21106ed 0x2f524ddc5e11376 0xfb447f4b8786a6)))) (q (q (q (w 0x6fc1238b37018e 0x96412d897d11de 0x1c8c39587a70d9e 0x19dc3dc87b70f7e) (w 0x191a47fc2ef04da 0x42600c57f0542 0x912601c2a30542 0x2baa4aac36912aa)) (q (w 0x25f40e181e5018a 0x1ee4594836b145e 0xbbc324873f0f56 0x14dc29688fe8387) (w 0x5020f2c6490656 0x5dc29bc15f0e06 0x7b41b48245037e 0x2b4483417785de))) (q (q (w 0x24a20dfc4a30942 0x18bc0ee41ed860e 0x179c1c143078c6e 0x1c0e119800c8707) (w 0x23fe09b81350329 0x4940f381b90a6d 0x17d41108638824b 0x79e2818bda8373)) (q (w 0x280a29bcbe308c1 0x1c1c36b45f58f4e 0x24a62108b98920f 0x2cca575c2ef06d5) (w 0x18245fe4b338bee 0x2f6e28f845c9733 0x237e2bb83a111bd 0x2ff62318a3900d5))))) (q (q (q (q (w 0x1fba602c7cf0589 0xa3c54c45698ad2 0x2860508a809533 0x1a1a540c14904a5) (w 0x5145e34c078bfe 0x2b644e884a6978f 0x8a42b881989813 0x5542f1853a9817)) (q (w 0x178e3b7876682ab 0x11e07d80470105 0x1ab44308bd30a51 0x2b52606c4c90872) (w 0x70456a4c0f87d2 0x20944ef88209823 0x304e40d8829104e 0x224a60ac90d0ce1))) (q (q (w 0x11dc3e84c178976 0x11f443a4c1988e2 0x233260ccc190f9a 0x13bc4494c1b89fe) (w 0x26ba60fc8ab183b 0x11c44414c218baa 0x192c45e4c23913e 0x14ac4504c258c92)) (q (w 0x19444dd4c279146 0x22bc1cc886a9853 0x22bc4dd88b69857 0x11e444e49bb9186) (w 0x230c2778898985b 0x30c62778894985f 0x30ce46484ef1139 0x30d64508aed10c9)))) (q (q (q (w 0x1b643dc87691146 0x1b6661288a51156 0x1b64616cc2d10dd 0x228c2f088a0986f) (w 0x22ea61dca2d1873 0x190a61ec6490ca2 0x23644534a7194e2 0x21941cc898e987f)) (q (w 0xe663b488a31142 0x1292620cc1b0949 0x2d46204c438a12 0x1c0058393003e) (w 0x310611e802f062e 0x198460bcc1710ed 0x308c33c87b70f4e 0x1a7c4548a4d1486))) (q (q (w 0x13a427f84210b46 0xd746208579094a 0xe4400f80b51886 0x1c18f8393062e) (w 0x8f4018802f0016 0x310609b85529847 0x202c4068aed1001 0x277e3b289de9887)) (q (w 0x2002622c2871089 0x2d2623c80708f2 0xa1c41d4c49819a 0x313662484609897) (w 0x308c017800715b2 0x3f42524c23847a 0x2c1c84c4f820a 0x2d434284a498a3))))))))) (q (q (q (q (q (q (q (q (w 0x11d44534c53800e 0x30f44644c5590ee 0x283a62bca4d187b 0x22a442888a505be) (w 0x1edc3d3883b1146 0xc7c1a288ab0cf2 0x1aac1ac869d18ae 0x314c2898c550af2)) (q (w 0x81425285a309d2 0x7c0038033016a 0x2c1c98317189e 0x2042628cc2318a2) (w 0x7f42d24c538052 0x175c6184c57840a 0x316633c8677185e 0x316e52686551089))) (q (q (w 0x31761438a711085 0x2a4a612cc251879 0x228c4118b45133a 0x22ac61ec7ef1142) (w 0x3154630c57f18bf 0xd2e1a7834b02d6 0x12940588033040a 0x318e17f831f0aaa)) (q (w 0xca3edc4770fb5 0x318c08289290696 0xc5c1c882ff0766 0x308c005831f0aaa) (w 0x313460442ff98a2 0x315c01682ff000e 0xd2e52188a885ff 0x2142626ca8f0519)))) (q (q (q (w 0x3f42514c518422 0x12043ee4c63820a 0xbfc0194c6590de 0x77217fcc2318c6) (w 0xbbc4044c23828e 0x1e9c3318c6790a2 0x22ac33c8c698f6e 0x8f417f4c6b9486)) (q (w 0x7c010831885ff 0x31b623a887a8633 0x31be1db83f70729 0xe441ca80090f51) (w 0x31c652186628f53 0xb43d4857918a9 0x11c6238887698e7 0x297c42286591175))) (q (q (w 0x31d62808a7e94bf 0x22a46388b6b18d5 0x297c33c87b70f4e 0xc7c1ac88ab04aa) (w 0xc5c2508c7509d2 0x2dae0218c4886b3 0xd1462a857318c1 0x15546398c7506b2)) (q (w 0x129c3d484a1063e 0x22f21acc02d062e 0x20fa624c8470cb2 0x312662486550ca2) (w 0x12c630cb530ce1 0xc5c2538359005a 0xc5c479803286b3 0x31ae18b84a691e7))))) (q (q (q (q (w 0x15fc639c22f1895 0xcc25084ff1836 0x23cc1b08c6b0f52 0xd661ac8317189e) (w 0x19e43dc86cd0e65 0x236a399cc251156 0x9b442c48db91a6 0x129a46dc8db1056)) (q (w 0xd64479c31705a6 0x240e0ab890286b3 0x129c635c0b30019 0x17962ba85e498ef) (w 0x118263cc6511145 0x302407e8c7b96d6 0x12043e9435986b2 0xdec1d34c7d90ca))) (q (q (w 0x1f4c6268b0a98ff 0x214445587ef1126 0x2dac4304c4d9076 0xecc63f4c819812) (w 0x3216030800c9907 0x9cc4114c8788c2 0x1040064c899012 0x20bc13988148083)) (q (w 0x323614a8c4a9917 0x1fbc4498aa11149 0x2a863c488651146 0x30fa647c37d0019) (w 0x324e0068c91870e 0xd661ac82d31811 0xb1264ac03106ad 0x2bb442b4c9785ba)))) (q (q (q (w 0x230a64cc84910a6 0x1fb264dc8bd0b5e 0x225444b88211206 0x175c4204c9d9132) (w 0x11d442f4c9f907a 0x314c3fa485f88fe 0x108a629c843118e 0x1d443f24ca18882)) (q (w 0x326c5b44751907a 0x1f9642388c9102a 0x20b44598a930fed 0x2cdc0bb4a939176) (w 0xcc20c8b7482ef 0x246464784a08833 0x326e4ce8b44966f 0x1282102c2050b45))) (q (q (w 0x313c102803314c6 0x9fc3e94a63862e 0x5ec470427f9046 0x313e45a88c3102a) (w 0x1ee2651c2470ff9 0x21644088b0b03d6 0xd62408c843118e 0x31ec2514ca598ae)) (q (w 0xcc63d8ad8994f 0xbfc1ac8a6318c6 0x15cc30a4a63994a 0x24a42d14c7b8af2) (w 0x23ce4798a629953 0x32655c2790c85 0xbfc656cb7d1232 0x32a2657ca6306b2)))))) (q (q (q (q (q (w 0xd6417f839d053a 0x298c6578ca50832 0x2d217fc8f318c6 0x22a2068c0d101fa) (w 0x10663d383598cc2 0x240688c750951 0x24e461d88aa91e7 0xd2c531c6610f4a)) (q (w 0x31d606884a89877 0x25d418b8ca58012 0x144a657c2ff1953 0x32c601881050a3e) (w 0x15e42b98c3b1151 0x41465880331836 0xc7c52f88f3195e 0xe544ba83170956))) (q (q (w 0xd72479c2ff07f2 0x315428980310d3e 0x133425481050d0a 0x25d400480d111e6) (w 0x12a2479c2ff062e 0xc401689d11382 0x306e17f88f309aa 0xbc07e89d10951)) (q (w 0x10661a584189877 0x2b343498ac106ad 0x30ec17f84c91836 0xdf463a4c1b91e6) (w 0x306e17f8c1b0012 0x1fba657c0950571 0x208c42888a5173a 0x297c20c873d1076)))) (q (q (q (w 0x23043ad87f69963 0x2114416885b1166 0x306e3428c1a9967 0x312a65ac03106c1) (w 0x298c6164cb7846a 0x32ee0b485529973 0x40407b80951135 0x51e0a3800c997b)) (q (w 0x23cc65fc4c91599 0x32941c74cc185fe 0xbfc652c3f9053a 0x51e0a382529987) (w 0x1ad415481ed046a 0xe1c2bc857f1896 0x13241fc8cc11986 0x23cc5fd84d308b6))) (q (q (w 0x30da661cc1b05fe 0x2b02132c2650aa6 0xd843548265070e 0x144c018842106ba) (w 0x330c27481051982 0x23cc26484d31836 0x99617f83f9160e 0x1fd445889151055)) (q (w 0xd7639586cd0c86 0x1fd641d894b10a1 0x22cc46288fd0fed 0x1eac3fa88f3905a) (w 0x1eac3fa435d86ba 0x29d4522885891fb 0x254006823506ba 0x315c1ab8bbd01ee))))) (q (q (q (q (w 0x15f418f855513ae 0x2ae434b868f0ade 0x116c2698bfb1446 0x12ac2f888e50726) (w 0xedc1dd83f9160e 0xd5e17f8265194a 0xd763708a230065 0x1ffa1a9c35506a6)) (q (w 0x1ae234bc2e505be 0xb0a370c4d30992 0xb944d8864f0f9e 0x32ca4ebcb5b1076) (w 0x216c4098bbd85ba 0x16940ce89d7108a 0xc7c55c800d046a 0x1a0c5fd84d30956))) (q (q (w 0xd4c370857f0ae6 0xd241a3835c86a7 0xfe4583835706a6 0x32946548387076e) (w 0xd821a3c2ff04ca 0x32dc006434998ae 0x32f41a443539572 0x31ec1a943578992)) (q (w 0x15fc1a4802f005a 0xe1c1a38ac106ae 0x32a4264845b17f6 0x99417f8ca50776) (w 0xd260828910868f 0x4141a48ac106c1 0xbfc1a3849d040a 0x27e4472434984ca)))) (q (q (q (w 0x41424e82050692 0x81617f8265068e 0x20fa132cc43101d 0xbc65a4347936a) (w 0x203c4da880c8693 0x200a1aec9b106af 0x1a0e41a888302fe 0x211a370c4cf0045)) (q (w 0xf6c63a4835850e 0x8d403649d78012 0x2d6c409406d84a6 0x168c210861496b7) (w 0xb240ee4c1b893a 0x16bc4144c3785a2 0xf6430a4c43904e 0x315c0d485a50b52))) (q (q (w 0x31ee4ba82fe98eb 0x329628486051445 0x32fc63d4ca98066 0x8f40a64c7b85fe) (w 0x30ee0828c3a9967 0x22a265ac57d071d 0x6a42d44a6394c6 0x32462648c90996f)) (q (w 0x31ee17f8c5518f6 0x244265ec2d30951 0x4144fc4911869e 0x315c47282d50952) (w 0x77216ac37d0b52 0xe3a0fec1fd03ee 0x8c465949f98af2 0x8b465fcc371967))))))) (q (q (q (q (q (q (w 0x298a660c34f0686 0x33041a5831f184a 0x134c5fd857f0ae6 0x8142558393071e) (w 0xbfc1fc8c7b13f2 0xd3c1a88ca894c7 0x2fec1db857318ea 0x8145838393071e)) (q (w 0xbfc1fc8c7b13f2 0x244465e4a6394c6 0xc7c11b8c5e9223 0x32a627f842298eb) (w 0x15cc2aa891118e9 0xbfc1fc83950afe 0xb5461d837d18f6 0x32fa63ac20514c6))) (q (q (w 0x30da0fbc57b03ee 0x1a3c0fb835f044e 0x298c11b82d51876 0x31d45fd820518f6) (w 0x31ec2bd8cb305fe 0xcfc35a41f7840a 0x17942108cbc986f 0x30dc0198cb9046e)) (q (w 0x7dc1a58911184a 0x31d426484d3070e 0x31ec17f84ab063e 0x30ec1bd837d0016) (w 0x7de1028a6305aa 0x816132892d06ad 0xb5645785e1116d 0xb542eb85d51159)))) (q (q (q (w 0xbfe56e880685ab 0x208c456c32110a1 0x140461f49119076 0x298e01789d0925b) (w 0x23ca56ec4a1194e 0x20b442d827d0642 0x23ce42288c50fee 0x2b3261bc4c912e9)) (q (w 0x134c4ba4c3b8d2a 0x20fc193885498eb 0xe3c1fc84a098f7 0x30e44f44cb9853a) (w 0x1da449c88ab0ea2 0x12ac3fa87ab0f4a 0x2b04479855515ba 0x2ed465c856f0afa))) (q (q (w 0x298c60649e99876 0x20ea531cb730942 0x2b7418b4a7394e6 0x27a461b8c0d8942) (w 0x20b42f088f093d3 0x22ee42288b31176 0x27411a80f50131 0x312c44d82a701eb)) (q (w 0x2ed45608add08b6 0x15f43568cb90776 0x27a661d89e91972 0x32f641183311075) (w 0x30e433a4cbf8e66 0x24e465e86789983 0x236c3fd4cc38f2a 0x29a432148d391a6))))) (q (q (q (q (w 0x31244538cc314d3 0x2d9462e4cc59156 0x15f456088ab1986 0x30ec6248555187e) (w 0x129a624c9e909d2 0x27442818c5d9382 0x11fc3e54cc389fe 0xe3c00f8cc2998f)) (q (w 0x330e4f48c49186e 0x29d2664ca730e65 0x3326664826b04a6 0x1c0a586ad0632) (w 0x7c2748a5716d6 0x27441c984a70042 0x30dc28184ff1156 0x229c61b85031902))) (q (q (w 0x27a46248cc30afa 0x2daa4f4cc3b0aaa 0x30245528c4981fe 0x330e0258a569903) (w 0xe4c18b84a7003e 0x27a463a8c0d1902 0x225c63d895893d3 0x22ac5398c5e92b3)) (q (w 0x332e0d2803298bf 0x20ea02fc05f0019 0x1140064ccd8c9e 0xc5c09c8461199f) (w 0x27a42f88a4f0b4a 0x334e55c800c99a3 0x335625188cb0086 0x142c24e8a6b0065)))) (q (q (q (w 0x29ac0fb8b3a94d7 0x32942f8897517f6 0xfe4583838f076e 0x129a2f8c9e919a2) (w 0x7c535c4a11986 0x168a652c393062e 0x330e14e85870bde 0x33462508c49094d)) (q (w 0x184669ccd30045 0x17c0114cd780d2 0x16940d58ccb00bf 0x140c66b8c4a9997) (w 0x316c4c64cd799aa 0x26f24c6c85d109e 0x21144238a75149a 0x168a66cc2871086))) (q (q (w 0xf646654cdb862e 0x336c1c5846119a2 0x27a42f989e91986 0x128428186b29997) (w 0x335c2304cdd862e 0x17c466e838b19af 0x337666589e91986 0x3cc04d8b6500d5)) (q (w 0x128c0668043176e 0x140c5b28cd880d7 0x118415f806b09d2 0x33742e88af9062e) (w 0xeec2aa8ac11996 0x1ae2f889e91986 0xafe05580af19a5 0xe44665ccd108c1)))))) (q (q (q (q (q (w 0x1ac65a857d07e2 0x334e0d385a880d7 0x17c40358c370d65 0x3366356851280d7) (w 0x336266ec1ab0b49 0x329c2308cd107b2 0x27a403585f119b6 0xb1a2f9c9e90be6)) (q (w 0x17c466b4cdf85ca 0x2be41e98cb5062e 0x3266bc9e90be6 0x1840f680231846) (w 0x1ab4625846100d2 0x32d466b86290b42 0x17cc57c83d3062e 0x1ae03585f113d2))) (q (q (w 0x30dc65a862706a5 0x1ac1fc897517f6 0x205a035c9e90be2 0x2faa1a9c8310656) (w 0xc3c06b8313039a 0x189c66d838b154a 0x1ac63a86a30ce2 0x2a92189c9e91986)) (q (w 0x15f41f8839119a2 0x1ac63a8313196a 0x11842858b6a80d7 0x2b32189cadd1812) (w 0x32f44554391986e 0x140c5e245f18e66 0x18a64ba8ca48be7 0x11824f4c41b13a1)))) (q (q (q (w 0x2b7656e8c091892 0x20ea1c8c6290722 0x2da44034bc58d2e 0x236e46d88089847) (w 0x329630581670aa5 0x16a457c81ab0361 0x25d41c983170042 0x28f45a841ab944e)) (q (w 0x301c513850b0d02 0x180c07f80328363 0xe3c65c85a317c2 0x15dc51381ab053a) (w 0x229457d885092eb 0x203a51ec83b1046 0x199265ac8411362 0xb430a4cbd999a))) (q (q (w 0xf642308ca719aa 0x33740064cc38942 0x203c1398246999b 0x316c33a4cd59052) (w 0x335e3ca89391156 0x336e230805d1135 0x14a4670c0f3194d 0x128425183b7062e)) (q (w 0x338e61b85011972 0x339641d88f11045 0x329c18b4ce79156 0x33a65668c370942) (w 0x180c2d281fb0aa5 0x33a427f8c830066 0x16a2675c391159a 0x17a676c5a303fe))))) (q (q (q (q (w 0xf4c66e85a5034a 0xdd4358405f99da 0x333a677c0d301ae 0x64467780230286) (w 0x7e466b864304d6 0x118402f85d10406 0xcc67683d3114e 0xcc61b8ced062e)) (q (w 0x33ac2c085830776 0x155467484e909fe 0xe445668ce303ee 0xedc563405f80d6) (w 0x17c2818cb90946 0x225202fcacd186e 0x296c41d43918976 0x30346408c5494b7))) (q (q (w 0x144a667c05f18ea 0x162465383b30362 0x7dc51381ab12ea 0x333c02f8c7500d6) (w 0x6c6190884a8357 0x1a0466e8cdb0019 0x2bbc5b586b715b2 0x23341c58aa5194e)) (q (w 0x31d403581ab0b02 0x21fa0d5cccf00be 0x7c62e43b38fb6 0x17c63a8393062e) (w 0x19543908ca28fb7 0x313c32189bd0f2e 0x24740c8826b1022 0x33ac2c18beb0ba2)))) (q (q (q (w 0xeec0e981d7039a 0xf4c14e8023061e 0x21840268cd101ae 0x1a9416d84e909fe) (w 0x338c3ed8671194e 0x1ac2aa8ccf0356 0x190a0d5c05f18ea 0x9ac453817b82f6)) (q (w 0x3ec57988090136 0x155428584a301e6 0x19c416d83bb061e 0x13401789d107a6) (w 0x2be418b829d154a 0x74e02f8c750356 0x1adc2818ac70945 0x19c418583b703a6))) (q (q (w 0x2be44e883d3053a 0x31d403581ab005e 0x1964451405f80be 0x6ae62887ee80d7) (w 0x6c440e41d38c3e 0xc2e08c80948363 0x20c23edc0730fa1 0x193c66f481185de)) (q (w 0xb140f481a092eb 0x1c4c1d94a27858e 0x8445c0879e8767 0xb0c07580a895df) (w 0x129c28489d09703 0x13fc2504c4f8946 0x33c4e04c5187b2 0x270655f8856819f)))))))) (q (q (q (q (q (q (q (w 0x2cfa10dc21b03b9 0x272c41c4abf87b2 0x272e4c689b7108a 0x2cfe41e832710a5) (w 0x314a561cac3108d 0x2032341c68308ea 0x3042629c83f02fe 0x187c30e80c907d2)) (q (w 0x16bc50789b50baa 0x21040bf880e936b 0x26f414286c89823 0x328e2d7861e98bb) (w 0x19e463d85e1167d 0x331e2418cc6999f 0x22ee549899d1175 0x195458589c10ce9))) (q (q (w 0x2a3e54789b6933b 0x20c24edc15713b5 0x1a5c42387fd1626 0x26da66bca4d0cca) (w 0x199266dc94b12ce 0x2f044a54cdd949a 0xe461c888b29783 0x21e25decbbd10b5)) (q (w 0x1e1430f43918722 0x32c665888a899bf 0x17c671c69114fd 0x33ae1198c8499d3) (w 0x1fbc4288ac91045 0x276c070894a9593 0x7c1fc8a6a99df 0x33ce14e838f19e3)))) (q (q (q (w 0x22844528ac11591 0x17c2bf868f1076 0xfe46654cf59152 0x33d267bc29d071e) (w 0x17c6748cf70d26 0x33d6344805e99d3 0x33d4674857319e5 0x276c3fd4ce980be)) (q (w 0x5fc40587e10ffe 0x33e60178b6a99eb 0x33ee6688c0913a2 0x24e441188f10ea1) (w 0x23c63d587a50ed2 0x1d4441183311879 0x21823a8c7b90ed2 0x20ea675c62919d6))) (q (q (w 0x279c3dc872b19ea 0x30dc66184e91582 0x22ac62d86290716 0x33a402f857f19d6) (w 0x18a44308c3719f6 0x334262dc05f0d56 0x30dc62d8ceb853a 0x33aa62dc62910c2)) (q (w 0x218461b8c5b0af2 0x202262dc05f0c52 0x22ac67ac83b02fe 0x316c2b98cea99fb) (w 0x17c3148c3710c2 0x345288ab8986f 0x18461b8ce91986 0xe2c23080690046))))) (q (q (q (q (w 0x18a42308cfb0c52 0x33a461b86b498b7 0x116c0a38bfa9987 0xaa40f6823518b6) (w 0x330c314838b00be 0x33a402f857f1896 0x307436c4147986e 0x33ca36cc8ab185a)) (q (w 0x17846184147828e 0x1d444e5895913ce 0x144601885108ea3 0x15e44fc829d19e1) (w 0x33da0a3c05f028e 0x17c31481470ae6 0xc3c1f88a6a828f 0x51c63a86710622))) (q (q (w 0xe3c2bf8c4a8623 0x1a7434f831113c2 0x33a40a38c750ce2 0x33b430a405f80be) (w 0xa3c4de41478b46 0xfc623f88668623 0x21e2314cced0065 0x30e4188487988ea)) (q (w 0xc4645387ef10a2 0x337a4accb170065 0x192c2e982110832 0x1fbc42888a3182e) (w 0xd2c45088a9114a 0x27e6195885093c3 0xcac61e4a6b9046 0x283a61bc82310a2)))) (q (q (q (w 0x1dbc2c94a0f85de 0x214c1958824987b 0x2fbe5f7882898b7 0x278263ac185040d) (w 0x27460c4cc38d26 0x33c661b88aa99bf 0x33ce20e84210aa5 0x1ece4cb85d50f65)) (q (w 0x26f267bc90b00bd 0x13fc61f4cff94ea 0x2cdc5538c769a03 0x21dc24487d298ef) (w 0x340e16a86748913 0x3416011838b18a9 0x30fa683ca750c85 0xb5c2d44d098d5a))) (q (q (w 0xe643dc8cc09a17 0x1e9c63888a89983 0x22ac16a86750f6e 0x268c3f74d0d984a) (w 0x11e44494d0f9046 0x22aa689c8651a23 0xb342534d158ca2 0x2be455f86289a2f)) (q (w 0x21543aa88268c53 0x316c2f08939157f 0x190c39989bd0f2a 0x22ac4538c2511a6) (w 0x346660b86648e67 0x315268dc1f50aa5 0x347e2c38d1d870e 0x342627f8d090d65)))))) (q (q (q (q (q (w 0x31d60d18c7503b9 0x229c4048c3918b9 0x317661284e919b2 0x31d401183891156) (w 0x347c2be8d090066 0x18dc31381f70aaa 0x347e1c2874899b3 0x81a66cc23119b1)) (q (w 0x1ccc27f803302ca 0x309427486b30622 0x342462e43119156 0xc4417d83850712) (w 0x22ac31b862703ee 0x347c17e43118aaa 0x336416788a70622 0x13fc64942cf815a))) (q (q (w 0xe540ee81a30066 0x2c0a680090046 0x1d5424187c885fb 0x148c15d89cd1046) (w 0x1e5449c88630d5a 0x5461284e914e2 0xe2411b88a71156 0x1d5441142fd85fa)) (q (w 0x8c417e431190a2 0x15bc31b80ad0aaa 0x345a167c2cf0ae2 0x2be425382cf06fa) (w 0xb3e67b837d0c52 0xb3c67b8d1d0b01 0x86e0d1821a85fb 0x19e455f899717dd)))) (q (q (q (w 0x1cce17c821a8c6f 0xcc10d818d13fd 0x63611186af09fe 0x8dc4de823111b5) (w 0x68c10c82070ba2 0x13a4680803302ce 0x15540c688ab114e 0xe1c2c48c2503ee)) (q (w 0x63605683890046 0x19d431b85d11975 0x198c45587a51272 0xdec0c682db05f6) (w 0x13a4454834b184a 0x31541c385890712 0x129c57c82cf05fa 0x63667b837d0c52))) (q (q (w 0x8c10c82cd18e9 0x17f41c383890b0e 0x32cc183421b98aa 0x2b41c48023059a) (w 0x31542b8837d094e 0x17f410d855303f6 0x1424019837b03ee 0x129c056818d15f2)) (q (w 0x162210dccf706fa 0x31541c38581194a 0x63428480330436 0x33dc1be8af906f6) (w 0x19c41c48300831b 0xb3e19587fa8437 0xbf60fd81ff0aa5 0xdf425382cd0ce1))))) (q (q (q (q (w 0x31d20c6c18d19ee 0x19d2180c2190d02 0x1b345344307999e 0x296c02387b90616) (w 0x9ac14c85f08617 0x161c114829986ea 0x323465f45f18aaa 0x17c42b888ab04d6)) (q (w 0x33122f8cb470aaa 0x15f46258295054e 0x15543568b470be2 0x2b741ca45f189d2) (w 0x129c0048a57003e 0x33dc0c6837d0c52 0x52c66488a68bfb 0x17c42fe857d1156))) (q (q (w 0x3344274800b0aaa 0x32c00e8af916a6 0x18a4253800914ae 0x7dc67b818d06fa) (w 0xcc10f82988be3 0x155435784e909fe 0xc2c14a82528533 0xe1c45588a70d06)) (q (w 0xa642c4814b0776 0x2d4c274800b0aaa 0x2452b80cb003a 0x2be40fb85f10d62) (w 0x129c0c6862919a2 0x20ea14accf706fa 0x347461f4299915a 0xa5614a850119ee)))) (q (q (q (w 0xa542538af918c1 0x33dc1be8009031a 0xa5631a8528831b 0x33dc1be818d0941) (w 0x19d42f08abe831b 0x17c63d484a68617 0x22ac61284e91981 0xdf4314868f0aaa)) (q (w 0x6342b6857919ee 0xc1a2fec18d0d36 0x22ac52f83990f72 0xe660fc8d1a860f) (w 0x16141668cb303ba 0xb6c68646358346 0x15d410c860d18ea 0xe1c1c480230c6a))) (q (q (w 0x283c428468386f6 0x22a445288a31012 0x22aa3d4c7b70f4e 0x8c43d488ad8c6e) (w 0x236e61284e9046e 0x6342fe86ab0d22 0x27fe67b837d0c52 0xcc21085e50db1)) (q (w 0x7dc1c38683046e 0x18a40c6837b0016 0x2b457c85fd09d2 0x27fc67b837d094e) (w 0xd2c60b89c88d07 0x1edc3b487a71526 0x30942aa8d030f72 0xdec00585e51156))))))) (q (q (q (q (q (q (w 0x296e2ea88a48db3 0x228c60b85d51351 0x208425d881c94d3 0x229453488a89527) (w 0x18a4341834b1156 0x33dc1be85fd09d2 0x15fc431468393fe 0x634349868294d3)) (q (w 0x2d1e2b989e0957f 0x18d262ecc9910a9 0xe2401182cd0602 0x218a180c37b070e) (w 0xc045348555168e 0x2afc34185090066 0x17f4314818d03ee 0xdf425380ad15f2))) (q (q (w 0xca180c9ff19ee 0x108430946838a06 0x20cc610883893ff 0x20d41438c531822) (w 0x31cc36c48358696 0x27fc56e8a690db3 0x17c24ffc4e90be6 0x8bc3d445f1805a)) (q (w 0x1aac67888ab1a06 0x15cc52f84e90aaa 0x27fc1be85f10afe 0xc4016851315ba) (w 0xdf4314818d13fe 0x17c618085fd19ee 0x295c00f83130729 0x15cc6614313989e)))) (q (q (q (w 0x1a4418983870afe 0x242aa83010be2 0x33dc1be8629031a 0xb345a9418d8bfa) (w 0xc0633884a715f2 0x161441a822f0bc9 0x63425043138aaa 0x33dc004837d0602)) (q (w 0x6346488cf6831b 0x17c665289128603 0x213a2fec30118a9 0x1ea644e88391782) (w 0x20d60c6849d149d 0x8dc45586a9186d 0x27fc354830693ff 0x15b42748555106a))) (q (q (w 0x15e41ca84d30af6 0x1a3c0c685fd07f2 0x10643db43078bfa 0x15cc4558c251a06) (w 0x13242f9839519da 0x127427483f90956 0x20d618385fd031a 0x33dc52bc3871a25)) (q (w 0x19141ba4a69906a 0x313423c886e957f 0x1b623d4c8ab0f52 0x294460d81b316b2) (w 0x2c2bf8573003a 0x29a41c9839509ce 0xfe40fb88350a22 0xc1c2fe818d09d2))))) (q (q (q (q (w 0x8dc34f8cf089cf 0x94466f46d98aaa 0x312c187864503ba 0x6d434f8ad1045a) (w 0x15fc2b98c1b0db2 0x144400583950776 0x136426684d319ee 0x6341fc84e709ae)) (q (w 0x25a0dac3070bfa 0xbec5688c7d056e 0x161401981a305b2 0x139e11f82371492) (w 0x139c36cc3871215 0x139c52b8ce889cf 0x7dc348849f07f2 0x13542fe850b0a12))) (q (q (w 0x6d40c68bfb08b6 0x15cc68944e7860e 0x6d42fe869109ce 0x1a4c67689e089cf) (w 0xe542bf85730066 0x12741fc855509ce 0x17f43488307031a 0x1a240da850b0a12)) (q (w 0xb620dac5fd036a 0x55c4dd430785f6 0x139e3f988af1052 0xe5241ac1cd0b51) (w 0x15cc1ca486f8af2 0x89c17d81dc9377 0x89e0d4823d029a 0x211a4f0c2df108d)))) (q (q (q (w 0x24e439789cb058e 0x29265268cdd0f4a 0x26364e589e11319 0x26343db87a70fe9) (w 0xa74527498d9492 0x1d424e5c3010af2 0x27fc35488ab18e6 0x134c2aa89cb184a)) (q (w 0xc040c6857b0992 0x242c0d489008ea3 0x307c68149cb97f6 0x309445584190f6e) (w 0x1d4426984ab1396 0x17a3a8c18d0992 0x634264875114ae 0x1ba43b2898880bf))) (q (q (w 0x219444988a51142 0x2ea23a8c34b184e 0x1eac62e8c130e46 0x106433087670f0a) (w 0x22a4102864b0696 0x8240ee813b1146 0x8dc16682d70ea2 0x1b6414e84a91a16)) (q (w 0x2fec25585550462 0x1a4c59d84c909a6 0x17c0fb86870ba2 0x81618081b5031a) (w 0x20ec3fa87cf12e9 0x72c12988a91012 0x1844480819d039a 0x27c05a802f005a)))))) (q (q (q (q (q (w 0x33a4004837d0952 0x1a1c3228693040a 0x134c180805f1676 0x7dc26a845b17f6) (w 0x17e0da818d0956 0x8163f581571039 0x3152180ca5d1585 0x187c45246d980be)) (q (w 0x14ec0a882070412 0xb5445087670f0a 0x309461388ab0832 0xcc0d1860d0696) (w 0x8c65b860d0846 0x2ed425484cf0162 0x6d425581f70aaa 0x21bc6378317160e))) (q (q (w 0x17c0c683f90db2 0xb5447887f48833 0x1aac45582691176 0xb40a381710c8a) (w 0x133c5db80b5005e 0x7dc2aa8bb50952 0x2418b81b50956 0x15fc43783930016)) (q (w 0x6341fc83950db2 0x2ed20b8c41900be 0x6d436c81710d22 0x8dc678417180be) (w 0xc5c26b8555196e 0x1b640b8869f0afe 0x17c0c683f9072a 0x312c1178c5e8833)))) (q (q (q (w 0x106405a802f028e 0x133426c80090aaa 0x15fc43783170952 0x6341fc83950726) (w 0x1b6434f81b500be 0x5c436c868902e2 0x5c65968ba080bf 0x12a218bc56f187d)) (q (w 0x23321c9c0330162 0x2a843d6441989a6 0x182461288ab06b2 0x18d41a585e50726) (w 0x15b42558d0b046e 0x134c5fd8b070aea 0x12a41c7800b0992 0x26ec2b9829d036a))) (q (q (w 0x17c2fe818d07f2 0xc4c1178c4486b3 0x15d42b986130bca 0x263461943138ada) (w 0x7340e48abf0f52 0x239448085d1033a 0x2fec25581f70626 0x2c58384c909a6)) (q (w 0x254016802f013e 0xe3c00480b501e6 0x12a41ac8bb708b6 0x26ec26a829d036a) (w 0x15d400a818d07f2 0xc4e02f85fd0ae6 0x1a4c2a282691961 0xc4c60386870c8a))))) (q (q (q (q (w 0x7dc2548359176e 0x15d414e856d0956 0x6d44dd84d309aa 0xfe402f85fd0ae6) (w 0x845dc418d831a 0x7de1ea8032836b 0x1b82189c4c908b9 0xf3c01143598996)) (q (w 0x17f625184a1015a 0x19da31acbfb08c9 0x107c0a346d992d2 0x51e1ed83810b46) (w 0x19da370cbfb0945 0x175c62d475185aa 0x1d9633c867517de 0x20b442d85d717bd))) (q (q (w 0x1d945ee86491166 0x1ea61ed890a8ecb 0x13245b947cf894e 0x22ee17282c290df) (w 0x263a31ac0690c69 0x101420687870ed2 0x233446e889a880b 0x23c623a887c8f0f)) (q (w 0x1b4a4c6c07b0019 0x1eea4ddc4c50986 0x140c25149cb8ee6 0x27fe236875693c3) (w 0x1e5c2f0898f19fe 0x2284683879d0ed6 0x15544518c25184e 0x309c2f08d0e9493)))) (q (q (q (w 0x2284538879d0ed6 0x3c4307833a949f 0x263c0aa8b45081a 0x1e743ca876b1272) (w 0x20241448643137a 0x309461385e10fde 0x228c4508a4f04aa 0xcee52483630aaa)) (q (w 0x1172206cac50b31 0x134c3178599831a 0x47a19dc33b0e26 0x1172317c0f30196) (w 0x13a460e84c914c6 0x8bc4114a49937a 0x292413ec27d149f 0xcec2c385550e26))) (q (q (w 0x22843f785e10ca2 0xbdc5c1433b9146 0x29261e983fe8bc3 0x1e9c1798b8b0cc9) (w 0x29463cf86cf0f2e 0x3252bc4cb07fd 0x29760d48ab91202 0x298e26082f30cc9)) (q (w 0x13c427988eb0d82 0xc3c33844f18c92 0x24342dd867089e7 0x29c602e800c94d3) (w 0x297648c8a5d037d 0x29745fd81a90b49 0x1c4c27486770ba2 0x13441ff4a5d8676)))))))))) (q (q (q (w 0x16f41e984370716 0x16f60c68312886f 0x8f411f8af70b45 0x1182550c6750ba2) (w 0x1f3a55ccbfb00d2 0x237451b4ac5815a 0x2cee38985bd031a 0x145c25f8b8d09e1)) (q (w 0x29744778b13065a 0x224c454864910a2 0x1c4c2de82871076 0x1e5449c87970f4e) (w 0xa24321879f0d9e 0x15543f78b3b1012 0x29765fd81be8a2f 0x10dc2748517044e))) (q (w 0x16f4143883b0b0e 0x2a8459d833b0e26 0x20ec32187951272 0x2cec40482870512) (w 0x155445485bd0c92 0x89e3f787130676 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008898684031033397),(2,222655534088210),(12,1715904447135522836),(13,224855228514332),(20,8855247873136459685929),(21,222656339492894),(32,106663500767381),(35,12215083159),(39,11363487116369768685587),(41,7379454296350136082472),(43,136905372541112),(47,1062977620600905925),(53,15704481851),(54,64080005244108909296451736),(58,1396151622304178207),(63,122605748281490),(67,115757045584086491657052185),(80,27505866598602031528951835),(97,11806208975238511067165),(103,103916332368027),(104,995400533492850834),(112,3121463),(115,1720444884831445023),(118,29017651170518961221894171),(119,115463853326547012750336031),(122,6789221573773367607432),(134,1315105519970877477),(146,459390804176461861),(151,1342132618984276011),(152,1035927981531652261),(153,102266259726501),(158,1342130966160039973),(163,628946084214071732561113546947),(170,108202808927172077652664361),(181,1071983718196175011),(182,1071983718196240559),(184,38388006895667805359087657),(187,53175367123070399458744085681591984167),(189,4464580473188065386516),(191,1080956278068961333),(198,129758010237125),(213,105564391481393),(215,1071986469458370723),(216,7822284278442500808763),(218,1135030266232471725),(220,72846488553457668425375913),(223,8670969634721742938284),(225,126941897095516477280682037),(233,111228259710937055728861288),(241,14093884496544566485039),(242,314474552710824718271183757351),(243,8670983144969795371167),(245,1896048432230342676),(246,112163139592373),(247,115463853326547012750336047),(251,986399931912011934),(254,8707723493685574607012),(258,7822239234750920949799),(262,111225861386504544165683241),(263,111225787599531549473120301),(269,626468994619286449688080244892),(275,345768760504175043868555465454287083004025),(292,11363577186163292930073),(303,11437553315291882373142),(306,108207716346633461786116148),(318,99513922953257),(319,100065759666233),(323,1144037462735388731),(326,792320013149539043741066928153),(330,8892380105951139299488),(332,105565599031351),(333,68009198652322638539915417),(334,13624737989),(351,589330793994154389098380648603),(359,6715425560586554433588),(362,1080992568865448047),(368,120960574906568),(369,11363613216609780801565),(372,960756323050554002803826057260),(373,1387144422915153961),(378,14020088513050473570349),(381,112163139592379),(382,127006881996971),(383,6490925728341436736077993987776564),(384,9371810782839703068731),(387,7527140881267734954138),(389,945856919258847435093476958302),(390,1139541013624791229),(391,139101912670389),(392,14094177263506634522718),(393,123709756711108),(394,1135012671898730676),(395,1117025214377287904),(396,1135019818925662394),(411,12685000875),(412,1071983718800384166),(413,42208019500510614272180448061062897785),(419,114856586777354525418946618),(420,1144028117624897718),(421,138554573144173),(425,7084387493899240202298),(427,114856808354486429422420020),(428,123709890977964),(429,131957302050973),(430,114856808354486429422420027),(443,96718234970215894479085593),(449,1751970081485447198),(454,8154415753665008828565),(456,9298194964223439454301),(457,8191340770308690239662),(460,127006882013359),(462,959377234770280594),(473,16644735128),(486,1711436585461309485),(504,126457259958374),(514,314470926117869365361472430159),(517,562167574122554729435578695285163590041630),(518,60153611269419950440400420359408812071),(520,1711436585125814331),(524,1139547060200775899),(531,14020088499305101877301),(539,8892389109851255054537),(547,14316384837784073674811),(548,8855473082259450224692),(552,218259165700130),(553,130306960498860),(556,136905372786872),(568,1736801),(578,83419239239165634297397269),(580,14228324473),(600,104575662488404121520398365),(604,228706539601976),(606,1085496718383702214),(619,139103053766828),(625,139103053717676),(627,42207857223901413701154945979946696798),(632,7707630123940124206880991633326124),(633,1139540462862434485),(646,139653010940122),(648,139653010940079),(654,14630772831),(664,229255355785283),(667,123709353722004),(670,108202661326181395658629161),(672,13208440772759499882534),(687,126455112474729),(690,109964048670784),(692,109962438058089),(716,1062977619929817301),(734,1062977620265361621),(739,138554573168874),(740,3121521),(742,138554371817629),(752,14020088513048594522141),(753,2974055),(754,616566079247609626062098907298),(760,9408879931716038869161),(761,123710025195694),(762,1878069771338784859),(765,132506654728361),(766,8191345281054673428652),(774,1144046262788374758),(775,9371517981235704406057),(788,1062978719441445066),(791,105563922063512),(794,8080633278769701159069),(795,7748509414679078193022937835978846),(798,231455385731154),(829,14093884489946221781051),(833,1013432526403387566),(843,864790092890742843),(861,213859441066002),(862,37783433413506082359967800),(863,216058464321554),(864,216059135492124),(865,218257487577106),(866,220456510832658),(867,220457182003228),(868,116561118437440),(869,18740564065547416613625876),(870,3449209),(871,3547457),(872,1391682112034029662),(873,213310356422684),(874,2878034374362090684444),(875,217708402933788),(876,38388007008282538612064318),(877,222656205258780),(878,36876702119277616217866296),(879,213860246470686),(880,999919528095088794),(881,217708537167902),(882,3137883),(883,14093884496544365502543),(884,13208364209916567371849),(886,2367765),(887,3252501),(890,3186971),(891,29319587364915352709799961),(897,13020602514),(898,3219749),(899,3252517),(901,72845197051658138817970329),(902,3252519),(904,3186987),(905,1736825),(908,167680758104094),(910,3350833),(912,3416373),(913,3449141),(914,164382223220766),(915,2629943),(917,3449143),(919,3383611),(920,3416379),(921,8707732500335073534116),(922,3383643),(923,3449175),(924,29017208394613598349262876),(928,15975173135897138233376),(929,3416411),(930,16711950400),(931,1878068122004283474),(932,1638521),(936,115461271264321231934931006),(938,14093884496543291547703),(939,229256362475602),(940,3219821),(941,34155954726159423440871465),(943,13020618914),(944,1720444884227678255),(945,96717644530287597978984473),(946,7748509418306077183937996963962974),(948,3449191),(949,3481959),(951,3416427),(953,3481963),(955,130857655943341),(958,3187055),(959,1058466322244468931),(960,7748194942241286634894014892326942),(961,13245271212161739063376),(963,136354475835573),(964,3481969),(965,1396149973036736537),(966,96718234826097957422948393),(967,136904701452472),(968,8670974137771211972808),(969,8781708647608557986005),(972,1071983718397690025),(973,136901613240344),(976,1693419987928547369),(977,9298240007917838893258),(979,3416445),(980,129207314768059),(983,2031816),(985,38387564223372725263777840),(986,136354475704372),(990,136901614280841),(999,1058466873409495194),(1005,1008889885857603607),(1010,940911205944674543591455359102),(1018,1711473424000327772),(1032,7084387462558729584693),(1050,1062978718233239725),(1051,14020363234275937181756),(1071,14228717689),(1072,123709756711060),(1073,15034122440),(1079,1013430326977274009),(1084,126458065264742),(1090,1008926177526521949),(1095,139654889947259),(1101,16644833432),(1110,945862965659067162234245300318),(1117,94905289075240060961857578),(1125,112161730027669),(1126,16644833492),(1127,1835129),(1128,136355549855849),(1129,9150449851756031451193),(1130,864791196093849657),(1131,109963377582134),(1132,15034024057),(1133,76776087785534670604075195),(1134,117111143178393),(1135,1040442027928903849),(1136,1693419987928932408),(1137,70126220861262033367408803),(1138,1071986469458452675),(1139,13624737991),(1140,11363739320698083385380),(1141,215509513912350),(1142,986402131136774339),(1143,14020088513050138124341),(1144,131955623403632),(1145,623996741687014832859635843196),(1146,1148547112361484495),(1147,139104127639708),(1148,279807698323500495343442468937),(1149,3383607),(1150,1891617409095147612),(1151,1044931881915932808),(1152,1062978719374139562),(1153,108203030301612311140818985),(1154,140203773485214),(1155,161083554103324),(1156,13020651682),(1157,1589435),(1158,139101912670395),(1159,1139541013624758459),(1160,105565600006207),(1161,140202699612334),(1162,11437445230550160171049),(1163,1396149973103861785),(1164,999920078253678739),(1165,2941239),(1166,131405465313438),(1167,140201558532283),(1168,986401580642582683),(1169,999920078253695163),(1170,132507192058014),(1171,1071985917487964323),(1172,16040845503),(1173,76170997614364108692889770),(1174,1148554259388391624),(1175,11363757331797856657444),(1176,38387896273748509057277990),(1177,115154685747236362636640330),(1178,11437553318590417281059),(1179,36574175502958530512158776),(1180,3383679),(1181,3137913),(1182,38387896323316145659035704),(1183,136904701288617),(1184,1013431976647631002),(1185,127558852329583),(1186,3121529),(1187,1697925787183448124),(1188,120960574922947),(1189,1711436584052072507),(1190,14093884496544566853711),(1191,1720444884831821886),(1192,136902688022697),(1193,120960574922953),(1194,19647332235249631598346276),(1195,113262516822174),(1196,8707921675710759395486),(1197,1071984270166646953),(1198,1391681012522254396),(1199,14093884496543895765071),(1200,136904768413877),(1201,94905289075240060961857562),(1202,14093884496543492874295),(1203,3137917),(1204,1724947384947802204),(1205,1720444883153936439),(1206,70124818809618394554597512),(1207,8781695141206379839646),(1208,8301904120816382165128),(1209,131954818482281),(1210,11585118260682169860122),(1211,72846340961471986796920994),(1212,70126220762173494508462216),(1213,1751949734949642263),(1214,14020088513049064382517),(1215,11806208973589176557600),(1216,11437274092114985525270),(1217,11437274092115052650521),(1218,213860581916690),(1219,13208440772759567261734),(1220,111225344855152483302449200),(1221,111225344864161882050404425),(1222,873798943896707223),(1223,13208440772759567261766),(1224,14130498728526183071776),(1225,70730351788226115544768659),(1226,1139532766214004938),(1227,1720444884228071518),(1228,111225344864161882050142249),(1229,936859236566106183),(1230,115461271246285942704291899),(1231,3137847),(1232,38387896201692564286791718),(1233,108202919607636519910039593),(1234,13208377722364784074822),(1235,1715941285204705374),(1236,4686036005156035477596),(1237,1724947384947671100),(1238,7859141737248246145160),(1239,314474553079809162984064557129),(1240,1711436584052023349),(1241,8707921670763829551291),(1242,517290344783808112144473411680275635322964),(1243,1720444884026400827),(1244,1071984270166532259),(1245,1747465381138309164),(1246,38387896323314496458965048),(1247,58337681405927365620793497),(1248,8855473088856519991360),(1249,1720444884026744894),(1250,1715905546647167001),(1251,1711489362824798267),(1252,1711437685778645084),(1253,3137899),(1254,6789221562228831101064),(1255,631425591512845717163984273595),(1256,128656686538949),(1257,107214867447988),(1258,140201558548671),(1259,71032583252144118314819770),(1260,7084401006900703273116),(1261,11437445232199628939305),(1262,8633941019887496151101),(1263,108505704505396984495743049),(1264,1013430877135560858),(1265,72846488539929276753395888),(1266,1720444884831682591),(1267,115459500160690985425125470),(1268,131407344656581),(1269,11585127268431583174682),(1270,309521886228302930912586727472),(1271,119860995194963),(1272,122609372348567),(1273,70125077064037075755761816),(1274,123156108107928),(1275,71637414930178279128506504),(1276,105561639608375),(1277,14093884496544164274270),(1278,8302034753246612496544),(1279,1878068121400238151),(1280,14020088513050138386523),(1281,1711436585126076507),(1282,7416419872882147139734),(1283,1711437685778645052),(1284,8523206504556082290853),(1285,1724947384343814236),(1286,96718677692073663307112473),(1287,114852565098909483112341557),(1288,1711436585461702716),(1289,113263322398919),(1290,1139539913106489500),(1291,14093884496543492849695),(1292,14020088513049064284189),(1293,14020088513049399828509),(1294,132507057873052),(1295,1896048432230342692),(1296,7416419872882147139732),(1297,71939757236704607144108230),(1298,8560226109437932544153),(1299,6369414464686187078001509223645210),(1300,76170591772478738653487284),(1301,96717644530288698296016921),(1302,1720444885033402430),(1303,14020097521898660306997),(1304,9187383865151929393302),(1305,1711466822836650043),(1306,76171182144862936817508547),(1307,15033630841),(1308,14295793821),(1309,9298167939327208292548),(1310,72542633564371649588830312),(1311,123159933067357),(1312,13909417057456738754619),(1313,131957099831405),(1314,819747501359243321),(1315,136347026006057),(1316,71335294317890093301997764),(1317,7859249836836194402440),(1318,139650460000379),(1319,1482806),(1320,113945870734172119932272669),(1321,1720444882952609847),(1322,122609439637699),(1323,71334925378498971968291012),(1324,896305464849564173465694257226),(1325,131949919068267),(1326,8670969634171584471212),(1327,138554170097787),(1328,8781708636061336715426),(1329,14020088513049399926813),(1330,1085498367852232860),(1331,8892402629444485013660),(1332,9335137998014611292347),(1333,105565331120191),(1334,139653010899039),(1335,14094177263506634293307),(1336,959373384130699413),(1337,105565599555647),(1338,864790095776915513),(1339,15034171487),(1340,210564664803410),(1341,69520245219352135603650710),(1342,1835093),(1343,1835220),(1344,6936804533563641110676),(1345,1085496718383702182),(1346,1245281),(1347,1044962120566325414),(1348,572015983461122130),(1349,11437553315291949621270),(1350,96718234826099056934559785),(1351,1445725306756800571),(1352,14228717665),(1353,8265096208206829166646),(1354,1711436583985127484),(1355,9187518980837935972488),(1356,96718530190178667869995049),(1357,1396146674501804054),(1358,28714976930695593230434332),(1359,1878068121400205379),(1361,213860716535842),(1362,139102919499924),(1363,128657827389637),(1364,14765694997),(1365,28714792440736857998065692),(1366,13245271212161739063344),(1367,126452360945775),(1368,2804103279580172009500),(1369,1787953244006555682),(1370,71032693923598063117959320),(1371,756688303973269527),(1372,986405428530610333),(1373,38388006945207401260163094),(1374,131957099847791),(1375,75264229323048209081565344),(1376,1589431),(1377,9371810782839703584831),(1378,1058466873409495197),(1379,8302034753246813479067),(1380,58035154713018495121809467),(1381,126457663250629),(1382,2031840),(1383,4132561623149539852316),(1384,1008928924963709084),(1385,72544109475046431921832072),(1386,29017651170518961221894172),(1387,1270064574820999191),(1388,120960977592474),(1389,4612235516962132426834),(1390,8634067138824910708922),(1391,986394981894971547),(1392,792320013149539043741067051033),(1393,136902688047273),(1394,14020939695025891532845),(1395,111613786210450),(1396,67706930276891641863372936),(1397,96718677547956825762471968),(1398,1612350796187099209),(1399,113945427755606422961070112),(1400,990909029164490907),(1401,98966449619093),(1402,130857454583910),(1403,1058466322579734674),(1404,120960977551519),(1405,37783396483986936281129015),(1406,131407411994782),(1407,11437553315291949621273),(1408,96717644530288698228908057),(1409,96718751479049958145302553),(1410,92367097372725),(1411,128106796474565),(1412,1387212592837468180),(1413,1720444882952659003),(1414,1638497),(1415,314474553079800153585719148592),(1416,1004406083547381919),(1417,14020097521897586565173),(1418,11437553318590484504614),(1419,1062978720179380399),(1420,1720506457818644542),(1421,7464813133368156222544847806677065),(1422,4501550546721224409144),(1423,1148538865957027999),(1424,14020088513050138288205),(1425,37783433354932895703539732),(1426,136904701313193),(1427,1720444884228071486),(1428,96718677547956825762471984),(1429,6490680577825688097965428208623653),(1430,115759333264081156944863273),(1431,9372022455321329320094),(1432,108202919607636519910367311),(1433,1148550411634155686),(1434,1711436585125773371),(1435,8191345281054807646370),(1436,2535603291982257610035910807035945),(1438,1148547112294277310),(1439,8486367067297953923135),(1440,210015244476478),(1441,8892402629997261094961),(1442,1720444883825385534),(1444,1720444884832018511),(1445,14020088513048997273629),(1446,1720444884228071515),(1447,14020088505352482988085),(1448,1148547113099509926),(1449,851282594758877330),(1450,210015244632155),(1451,130305551278274),(1452,995399983804268701),(1453,5111761500859396944701739247140916),(1454,93700237206988899412795433),(1455,11437274093764252966950),(1456,76171071441878296795906217),(1457,623993719630913892841554297004),(1458,1589429),(1459,1071984270166581417),(1460,1711436585125765173),(1461,102265185853589),(1462,23576045938032805247467550),(1463,8560325192478562525320),(1464,70126220726137000102748296),(1465,120960574726297),(1466,990912328102273171),(1467,1616862093603881057),(1468,11363757335096391540756),(1469,11806407135271785529389),(1470,1058467972988494019),(1471,136904768413849),(1472,52177918776150750412983120787467886610),(1474,14020088513048594620445),(1475,1148544913472151727),(1476,29017651170518961221894165),(1478,11806407135271382786080),(1479,38388007008282537538076732),(1480,878300893853974677),(1481,7859218298442515480729),(1482,100067236446375),(1483,11437553318590417379366),(1484,9408884439712907468966),(1485,14093884496543895789647),(1486,96718677764131257345040425),(1487,4612172439626495467540),(1489,878304192523108507),(1490,1720444884228071521),(1491,93696436957034982704324649),(1492,11363757335096324431908),(1493,11437553315291949621286),(1494,1044948926493917320),(1495,70125113957525223174865049),(1496,1080994766009639021),(1497,70126183994798782717378696),(1499,102265051635863),(1501,8191340768108593004690),(1502,41875550215040179770996641312555884597),(1503,1053963822665654466),(1504,4686035996358868475963),(1505,4686036004055584088123),(1506,864793395117137981),(1507,70126220762172394527023240),(1508,4686036005156035239995),(1509,864788446912536744),(1510,38388006945223346661892151),(1511,873787398823288983),(1512,7674750867053080813721),(1513,864779649745617045),(1514,1148544913472209071),(1515,13020651666),(1516,1121527164602491046),(1517,123710025146564),(1519,14093884489946221781047),(1520,986405430141468826),(1521,123709890928812),(1522,8560329690579020873890),(1523,121508518387863),(1524,14056927951404959334480),(1525,1139541563380416668),(1526,1067454278904684692),(1527,9372026958920352137279),(1528,130306423758996),(1529,103915929772194),(1530,13872496541113814360117),(1531,117108794171540),(1532,959366237238042777),(1533,121510733455532),(1534,959374484850278546),(1535,264946674347497482404600463388),(1536,136902688039081),(1537,136901614297225),(1538,14056968457410105008154),(1539,1148547113099706558),(1540,1053963273782206618),(1541,72846303896839356083912840),(1542,8634076146574323916986),(1543,29017651170518961557438492),(1544,8855274923878597517424),(1546,1139540462862434491),(1547,123159530414173),(1548,15034122392),(1550,15033426015),(1551,17047486559),(1553,114856217815451453128179771),(1554,139654890078331),(1555,15705358435),(1556,4685954937063872380966),(1557,1080990367828803655),(1558,138553499123836),(1559,1144046261780742239),(1560,1035951068121186399),(1561,1144052858850607199),(1562,1612415123858530411),(1563,70730646814520908402647144),(1564,128658296529007),(1565,17114792177),(1566,126035018195834416413818922),(1567,16644833480),(1568,130857387475107),(1569,8855491097757337100342),(1571,123158725558324),(1572,122608030015637),(1573,1144037463138140328),(1574,628941246887259085086875689054),(1576,1058469622255935695),(1578,2031828),(1579,129758144225455),(1580,945862965659049165424230875198),(1581,8486367065098930667583),(1582,108207716346633461786214464),(1585,120960977461407),(1586,138551888117884),(1587,105565196886077),(1588,14131070750554407780460),(1589,986394983572717723),(1590,128657088520298),(1592,14020606488581078204476),(1595,70730278001244872233148578),(1596,15704514683),(1597,8633941019887630368831),(1598,1638552),(1599,113263121064133),(1600,626468390267088644108977742010),(1601,128106930692293),(1602,959373385405841557),(1603,990909029030469794),(1604,100067638714425),(1605,9371765743541136859193),(1607,111613651992722),(1610,7637816842660053696670),(1611,94905178138070439944429594),(1613,1616862092395864126),(1614,7261696920056801952941164018335840),(1615,8855473085557985108026),(1616,4868367632043137927903439725592774),(1617,111225787599531549674766384),(1618,1148544911861473449),(1619,8191345281055881379998),(1620,71939388288306286689861830),(1621,1693419987324641335),(1622,8670969634721742938274),(1623,3894680736728422689124456206598280),(1626,114856808138313647308800092),(1627,1062978718233223341),(1628,999919527222878402),(1630,1711470121371533372),(1635,13423018105),(1637,990912328840593594),(1638,71939794188732401953521810),(1640,990912328102264981),(1641,1062978718233108643),(1642,762643606464396684379516534804),(1643,114857324674172611166445660),(1645,4686036005154961498171),(1648,67103500542409780264968347),(1649,17114800340),(1650,1720477324451766382),(1651,1720514708115996782),(1653,8117553790714981597333),(1655,37782732306603249683062825),(1657,127008559980710),(1658,1080966177231274111),(1660,113811936993429),(1661,8634067138823836876949),(1662,1144046259231162536),(1665,115461271264321231934931038),(1666,1117003221728329884),(1667,13872816333525359730792),(1672,1835081),(1673,1835208),(1674,17046659179),(1676,14020534418892412371004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a842798a691895 0x1c4c21b822709a6 0x20ea113c5870676 0x1e5c3d38b69158a) (w 0x2ae440482890c86 0x16fc50e88a917f6 0x1fbc11385ad0b76 0x89e2aa833b0e26)) (q (w 0xcee19f83410065 0x1dda113c227114d 0x69c0ee433f87b6 0xa7423241a78286) (w 0x89c2be8748886f 0xa141b44227914e 0x1340bd44f385ba 0x161e32889fa8a2f))) (q (q (w 0x16ee15281490321 0x1ac4113c2271155 0x78c1f48a9c8d63 0x187c30e8a2d0382) (w 0x1c4a0e0c0c90c92 0x120c3e949fb90de 0x2a7645389fb14d3 0x132429483b70625)) (q (w 0x474274847510ee 0x19840e08a069543 0x2bcc22f805f0b5a 0x24e438984c90946) (w 0x1e743ca87a70f12 0x1f4c14586430f2e 0x13a454e88091542 0x228445285d70aaa)))) (q (q (q (w 0x229c35888a90c92 0xc6a02fc2270b02 0x6445f981d7047a 0x87c1a2816506ea) (w 0x26c032807d0066 0x3c6288c89013a 0x1324451886f023a 0x120c43b89b50fa6)) (q (w 0x9ac3d3878908ea 0x19d44de87b70f76 0x22a42eb864900be 0x124428a88a51142) (w 0x229c2c085830aaa 0x225202fc6b1044e 0x17c467419188f6 0x2fb45fd405f914e))) (q (q (w 0xc6e3bb8a5c8383 0x292202fc05f1155 0xc3c3368345886a 0x46c510466d899a) (w 0x19c2358c2ab00c6 0x133447b818d0cda 0x13640a4806c8cdb 0xa9418484d309ae)) (q (w 0xc2611b89cc80db 0x1d5a26bc4751005 0x2bcc60444d98caa 0x29265798460936b) (w 0x12224c8c9911689 0x19b400e86b11572 0x6341a28c148913 0xa7c4114345899a))))) (q (q (q (q (w 0x13a42818bdf0612 0x23dc2e1811b037e 0x24e44db883b068a 0x1a944288bf50f2a) (w 0x202426685d7001e 0x19b645288a10912 0x19f406e83650a2d 0x2b40df84e90a46)) (q (w 0x23dc2e1890f0c3e 0x26dc41d83450b5a 0x228445285d70aaa 0xd163e9828b099a) (w 0x24e41a286a510a1 0x190c3ce87950f12 0x202433687d30516 0x29ca1a2c5550912))) (q (q (w 0x263a1b2cb450462 0x1e744de876b13fe 0x20245fa82850f2e 0x1554352885113f6) (w 0xd92244c6510bae 0xa4432187951272 0x1b721b2c6a510a2 0x1e743b5898f08da)) (q (w 0x20241458643137a 0x194424487d306ca 0x15541a28c271146 0x2b3445088a50bae) (w 0x160c2c0805f114e 0x3344232405f844e 0xd16071810e844f 0x3202fc05f1155)))) (q (q (q (w 0x7431a436580b6 0x122649782fe88db 0x1192266c3db0c51 0x1a5c59a451796d6) (w 0x170e61d805e8a47 0x18a642884111075 0xa6641182990589 0x2022035c06b1075)) (q (w 0x30fa31ac85112fa 0xf6418d466d8d2a 0x19f628b84a28637 0x128c23280fd16d5) (w 0x1ac632788ba8d2f 0x81610282591039 0x2daa36ec3f30951 0x3cc019481d81e6))) (q (q (w 0x276c48d853c9177 0x243e23b88808a7b 0xf6402f86050b45 0x1e8c1fe84a09237) (w 0x17c30283d91236 0x145c4a0491b8b86 0xbc56685178992 0x170c48d85c7031a)) (q (w 0x266e007899a93f7 0x31b443c83b3134a 0x1fd43d5876911e2 0x2f441d948798956) (w 0x22a443c84a1082e 0x171c0c685830aaa 0x10c434c89fb1236 0x17c2e18581159a)))))) (q (q (q (q (q (w 0x21e64ea86b88767 0x7341df89010755 0x2741ba845b03b6 0x28dc158800f022a) (w 0x2fec2688223087e 0x73634386070066 0x73458f859b0b31 0x73634386070066)) (q (w 0x732478c22306e9 0x16041d986b910f2 0x73602f85c30b06 0x1a1a48dc4c9194d) (w 0x250448d89a581fa 0x12842cd85bc9237 0x17c0e6891b0992 0x17c43c8686839b))) (q (q (w 0x14e22dec5c30766 0x1da40c88a371336 0x1344330843f0f56 0x297c61385550956) (w 0x329c2e3818d0696 0x16f42e88611005a 0x7341d985810b06 0x1a1a0c8c8a90b86)) (q (w 0x145c01680fd0c22 0x171c0c681911282 0xecc2e1805f039a 0xa940a282528323) (w 0x3dc080809a839b 0x6460c887128767 0x32d228bc3d90eed 0x29621a3c35d068e)))) (q (q (q (w 0x79c250435d8a56 0x334c56f41e786b2 0x11fc41945818952 0xbc01686108b07) (w 0xf4c47b82be8b7b 0x329c5be84a10156 0x1c52055c4d30946 0x2ac46646119566)) (q (w 0xa1442840ab8322 0x64248dc80910f3 0x117446644198832 0x1064250859b031a) (w 0x64402f868b0156 0xf5405a84a88157 0x1a1a466c02f0012 0xbc64a435586aa))) (q (q (w 0x2d41ad86709337 0x12e1aa804b16a6 0x1cc463686590531 0x234c41d86430f2e) (w 0x135c16e86c88533 0x117402582991076 0x3034251868d013e 0x64402f85550832)) (q (w 0x1e1a025c5c30156 0x2ac0258419181a 0x106465387128097 0x170c055804b0b7a) (w 0x1ffc12487c88097 0x1a2c02540ab9096 0x3012025c05f0322 0x193c16f84110642))))) (q (q (q (q (w 0x12e02588a68323 0x9262508be70951 0x21da14ccc391155 0x15e41aac86508e6) (w 0xa5440e84608833 0x2f0214ac4c91282 0x12a26bc851183a 0x1aa402544198832)) (q (w 0x19c15780f48b87 0xa1c626822f01eb 0xa542e1883b183a 0x15e42bd80150832) (w 0x22ac454804b0d1e 0x2e9214ac04b0d1e 0x228c4498c171416 0x2fa43304419914a))) (q (q (w 0xb7c3ad8a4e8af3 0x12c3f786ab10a2 0x170e14a88a51076 0x15fc239c47310c9) (w 0x29fc43b804b0b86 0xfbc21e45c39152 0x6341898d1287df 0xdd435a46598b8e)) (q (w 0x93c25481d513ea 0x275c1ed8147049a 0x2fec1898233001a 0x2374231806108ba) (w 0xe1c5b24147852a 0x51e14a8585028e 0x22f2127cc2f09cd 0x14e2273c2d50ba6)))) (q (q (q (w 0x82412784e7155a 0x12a44fa80d1157e 0x10fc1df839706fe 0x7b4119800d119a) (w 0x297c11785550d6a 0xc4c236834b184e 0x117426888dd0022 0x171c0c6846300c2)) (q (w 0x12c14a8585028e 0x2b2441d40d18b86 0x1a4c45288a9028f 0x8bc025829501a2) (w 0x1dfc46683a881a3 0x12c2bf846d16ca 0x173c22d8bec849f 0x32e40c684a10712))) (q (q (w 0x15fc14a824f053a 0xa5432c804b055a 0x12c068857f0b86 0x215c295853c81a3) (w 0x1fcc4358c2b1052 0x22aa127c841116e 0x11dc3ef43bf8bae 0xff42e7446d9106)) (q (w 0x14f648787dc89cf 0x229204bc525012d 0x175c46443bf877e 0x34467e45c39182) (w 0x15fc1aa4659852a 0x12a32cc6590096 0x51a32cc65919c6 0x2ef442246c98d26))))))) (q (q (q (q (q (q (w 0x1e1e0a388a48eb7 0xc4c653829d15f1 0x207632c8d130992 0x2da425585ad0b31) (w 0x2502466c83b0fea 0xc4c1db852919c2 0xeec04e43b78992 0x4243e9879b08c6)) (q (w 0x91c1b78763009a 0xa0410887230d9e 0x233442887ab0f62 0x15fc3f782550d26) (w 0x224c364883b05ca 0xedc62588a51012 0x12c40e857f0cb2 0x346454829501a2))) (q (q (w 0x200413289df1019 0x228214ac80f100e 0x1a7453f40d181a2 0x12e02580d1076f) (w 0x1bda32cc17f1155 0x21dc44987d3064e 0x214441d88091156 0x63447b8cfa8d93)) (q (w 0x1184251845d019a 0x12e068804b09a6 0x312a066c5610fdd 0x22aa068c2a90566) (w 0xaa641d88a909ae 0x22d46188bc110a5 0xa3226bc83d1166 0x1f3442582050e4e)))) (q (q (q (w 0x220444181b10fd6 0x81615b86c88363 0xaa2146c2b70c8d 0xaa64548c170d52) (w 0x135a26cc4d90f6d 0x7ac0e143918722 0x135e141805503d7 0x1f0237bc63d0385)) (q (w 0x1b3c57087c513b6 0x252c3d587b10e56 0x1fe23cdc4bb10a2 0x1e6c42e882f19de) (w 0x12c32344bb8976 0xabc25d81b08f37 0x6c61358297055a 0x20ec0d8820519f9))) (q (q (w 0xe4445480d11126 0x346154879b01a2 0xa8c0a341b18d1e 0x229423b87d3056e) (w 0x6c43cd88a110ee 0x6c63c388a0828f 0x34434981471151 0x2b9407682c481a3)) (q (w 0x9b413887c881db 0x81635380d0828f 0x22aa154c4770fa5 0xa5c67e43918d1e) (w 0x9dc4c144bb8542 0x135e16f84d68f0f 0x2b5c097815b04bd 0x1cac4f5863d0586))))) (q (q (q (q (w 0x208c25d86468f9b 0x1b6c37d87170f9a 0x16dc26287310d8e 0x336c3dc87b70b6a) (w 0xefc53986771792 0x12c24886911156 0x814452864f01a2 0x228441d885105be)) (q (w 0x34435588770886 0x1c9c3c340d19152 0x1f2419087c4840b 0x1fae4cd86868977) (w 0x9de0a382770f85 0x1b2a26bc32709ad 0x261202ac05504e2 0x156c3f64271889e))) (q (q (w 0x21ac2ad87e88d97 0x15842ac87f28ff3 0x1a2406845618ff2 0x2c04393878a8ff3) (w 0x207623e87c2901b 0x191a466c69f0d91 0x233406848d3855e 0xa3462548cd8ff2)) (q (w 0x1fe63fc804b119a 0x12c3fc88d31831 0x289a068c0d10d3a 0x176447547f98072) (w 0x23361588bae8bb3 0x33a229c1db08a5 0x116c1c640cf859a 0x234e269845c871b)))) (q (q (q (w 0xc0213bc36304ed 0x193c4b143018582 0x243e4eb8b7c86c7 0x2f922ddc2230b75) (w 0x14ac0aa49638016 0x260e22d8cfa82ab 0x234a014c2430051 0x192c50749859902)) (q (w 0x183e339860e9337 0x160214ac5350529 0x19cc31b45819202 0xba632782e88c6f) (w 0x102a4eacadd08b9 0x156c481440b8ca6 0x275e28a80029207 0x31624c2c4d31309))) (q (q (w 0xf3417449df8ce6 0x1f3619887cc85d3 0x91c12582810281 0x1b5c35d870700a2) (w 0x10e451249f58da6 0x27fe06888a693f7 0x136645584d91339 0x3b2505c96714a5)) (q (w 0xfb43db87a70e62 0x2f041938bc31616 0x220c44082dd0caa 0x1a9c26c40ed9096) (w 0x145424880ed0886 0x29fc28084e90d56 0x20ec53f869d13fe 0x7960f28b1489b3)))))) (q (q (q (q (q (w 0x178457284c313e9 0x29cc4288a3305ca 0x14b431d82431152 0x1c8c3d387310a5e) (w 0x22ac4ce87b90f6e 0x145428080ed0d4e 0x4ba4fac49109d2 0x2b9435886db0e2e)) (q (w 0x13143db87a70e62 0x2f045e186790986 0x214c45981df167e 0x3b44fa8033116a) (w 0x140c28a84e90922 0x1a7431d850109fe 0x29fc26c883b0d56 0x7d40b940ed93fe))) (q (q (w 0x23220efc19b032e 0x293a26cc64f0caa 0x1b4c37a87110f9a 0x1edc3d3873115ca) (w 0x2c2c26184c50f72 0xb7c5e08bc3064e 0x110c42888a91156 0x136443b84e90922)) (q (w 0x202434e80d10a02 0x1bda068c83b1142 0x130e324832b04da 0x16aa262c1b509cd) (w 0x181c0d68bd707b6 0x1f361ed83928def 0x24224fac57f0519 0x27fe016850b0f9a)))) (q (q (q (w 0x8fc37b4a0f847a 0x289650780330def 0x1e0a513ca0f0065 0x174c2158aed0ab2) (w 0x18742e48b4e8f07 0x10a62da8429097e 0x79613681e50985 0x17264648c3317bd)) (q (w 0x289e37b8b3d144d 0x2122529c2110f65 0x19244554a598f06 0x216c2e4882c94bb) (w 0x30da2e4c6750c92 0x229445587ef0ab6 0x17f40064a9d9142 0x174c4f64aa19232))) (q (q (w 0x228c2ad82110c96 0x228442887ef1152 0x2ab61ec84a693db 0x1d92559c0190cc9) (w 0x2ae632e86491356 0x1f82562c26d04b5 0x263a3f0c26d04ea 0x2efc251498f9936)) (q (w 0x266c4034ac98952 0x213c44c889d112e 0x1fc42b38866912f 0x10fa2b0c561115e) (w 0x159e1e183c107ee 0x1fc6416897d0ff5 0xc2e1858c5b0cf1 0x216c3fb8ba71059))))) (q (q (q (q (w 0x279a433c8b31026 0x5940cc4add933e 0x173a570c22115bf 0x2292580c01f003a) (w 0x1f324f6c34b13da 0x242c3e6c02d005e 0x2ace1368ab2963f 0x19da59ac0b10945)) (q (w 0x32da59dc64918d2 0xf6c5be835908a6 0x2d1e32486d8967f 0x21da2f1c5e30b21) (w 0x1aac0684b538552 0x1543ee40d181da 0x1f22076c8811026 0x220658a825d00e6))) (q (q (w 0x2e3a5c1c3590bf9 0x1a9c53f4b8b8c92 0x19e44b38a06971f 0x33445049678c92) (w 0x140c58f40cd90ca 0x2e8623b87c8963f 0x2e8451784770f85 0x19dc2d6896888ef)) (q (w 0xd642e881a903ba 0x2df45118b3f0956 0x1924006814d073e 0x8fc11e843109fe) (w 0x25a61168b1f0066 0x1d466138a790ea1 0x27e4324844312d2 0x208c4fa88a91156)))) (q (q (q (w 0xd5453f869d10ee 0x27144e44a23846e 0x11b441187d313f2 0x16b4323826b1152) (w 0x2df42558359196e 0x29fc27f869d046e 0xcc11f8bd707b2 0x271653f8a23163e)) (q (w 0x204083852513c1 0x149628180b1047e 0x10c41cf81f71951 0x216c19580ec963f) (w 0x8fc58f8bd681db 0x271430685250066 0x29fc1aa8a23046e 0x27e44b48a9c8a4b))) (q (q (w 0x14942bf88a91156 0xd5453f869d1046 0x149c4e64525846e 0x15fc00782b716de) (w 0x16b42e886d88a4f 0x2df44d985ab0956 0x8fc11e800d07b6 0x2022306c1ad0c92)) (q (w 0x1cac42888a103ca 0x22a43b287b90db3 0x18343a847659046 0x1924221876509d2) (w 0x208c45488ab13f2 0x149411b83b710ee 0x27e402a88088a4b 0x183641188770fa6)))))))) (q (q (q (q (q (q (q (w 0xd2c16a8b3b1151 0xc429347519156 0x3c15b83b306be 0x1f7c17780548a4f) (w 0x220c42e882f102a 0x14ec31d893080ab 0x1cb42ad81570ed6 0x219c3fb85c30fc2)) (q (w 0x2324460885b105a 0x319c306453b9166 0x29fc34e853d00aa 0x15611b8525063e) (w 0x1eaa2e1c5ad0b49 0x170c4e4860d8db2 0x2cd425583590352 0x22ac1af802f0c2a))) (q (q (w 0x315a1afc4e90886 0x183447745c38b5a 0x170c59d84491382 0x1924221876506be) (w 0x208c43b853b1156 0x154293831f0d3a 0x29fc1aa8525046e 0x15434e875080ab)) (q (w 0x8c453f8525063e 0xd56295859280ab 0x1aac53f86a700a9 0x29fc31f80d114fe) (w 0x8426581be80ab 0x156671805481a3 0x6fe2a6841f0a9d 0xd7e20d84170a95)))) (q (q (q (w 0x106e2a7891d0a95 0x11264518a5b1155 0x184a292c6130bc9 0x80e2a7854b0406) (w 0x106645584191151 0x106a293c3a511d9 0x128425180b115ce 0x164e10085528a77)) (q (w 0x19442c889cb1385 0x20b454987f08b87 0x1b744c9460d9032 0xf6430089268db3) (w 0x1d4615a878e8dbb 0x24623b2cb2d0ced 0x242236cc0b30db2 0x180c3d147f18f9a))) (q (q (w 0x8fc00683db0066 0x29fc34e80d10fe2 0x19243b240d180aa 0x214445588230fde) (w 0x8f406847659012 0x53406781dc81a3 0x8c40fa81670b8e 0x33a3f8c1a3005a)) (q (w 0xadc04b40cf805a 0x3b6076882c812f 0x1c8c12282cf0155 0x3b43328b8b0f56) (w 0x319c29e40ed88da 0x4c0cc826b01da 0x4ec0a68047012e 0x309406781dd046e))))) (q (q (q (q (w 0xd640d184ab0462 0x1542a681f90ba2 0x1aac53f869d0b8e 0xe4c254806f0fe2) (w 0xdfc1d084cf06b2 0x8c436c800d0a76 0x29fc34e80550406 0x74c5f7404781a2)) (q (w 0x1eb43c484490eca 0x248c25588a90cca 0x155461282db046e 0x8c4068834b0aea) (w 0x1be53f869d00aa 0x14940d181fd05b1 0x12a4251837f06b2 0x8c40a6869d0b8e))) (q (q (w 0x25e36c800d0aea 0x12840ee837f0731 0x112430f40cf8bfa 0x3b633087ad0f12) (w 0x1fcc41482751651 0x3b45f7880f10ae 0x7743d882090d9e 0x33c25583590cc2)) (q (w 0x25c05882d70066 0x309403782371152 0x5342e3834b0aaa 0x3402385750462) (w 0x1a7402a80d10db2 0x8dc04b406f94fe 0x1ccc17c80330162 0x534006806f1706)))) (q (q (q (w 0x171c2ba82310db2 0x1a740688055008e 0x1692023c23d14fe 0x11a037c1a90b7e) (w 0xd642504047971e 0x25e1ec86010a2e 0xe541e181890c8d 0x34611b816e819f)) (q (w 0xe042a58415019e 0x132c059800d074a 0x6fc1af84a10952 0x29fc02a80470062) (w 0x634293890a819f 0x25c34e80cf0b8e 0x8f402a804714fe 0x20bc3c587de808f))) (q (q (w 0x1e2c3e94097902a 0x11a067c8091046 0x2e52023ca7f0d4e 0x10842a58575046e) (w 0x1540188cf3083a 0x28bc40140ed808e 0x1c8c3d380ab08ee 0x11b431b87b90f6e)) (q (w 0x8c29e81dd0276 0x191c52b826b056e 0xb3461284e90a42 0xdfc28f84a7015a) (w 0x7fc11f800d06f6 0x8c40b38bd903f2 0x140c07680330836 0x11c2e3834b00aa)))))) (q (q (q (q (q (w 0x7ec0ff854c8157 0x1e9449c88ac83f7 0x7e40fa854c83ff 0x2ae11b80aa83eb) (w 0x2b4011852107fd 0x12ac16d84a703ba 0x7fc454866118e2 0xd2c612804709d2)) (q (w 0x2ac0a682370b8e 0x341bd837f03ea 0x8c401981fb047e 0x3b402385030836) (w 0x8fc57b40ab80aa 0x53630181ad0b56 0x3b402386830156 0x11a055c6b500aa))) (q (q (w 0x1ea42d541f591b6 0xb3e30181ad03ff 0x3b402381f50d06 0x150c3bf439580aa) (w 0x2be426285a3031a 0xcc11f800d07b6 0x2ac1ca81f5059e 0x2ae11e805501da)) (q (w 0x7d6023869d0a25 0x29fa1cac3a110c5 0x3b402381f50a06 0x10842a540ab8156) (w 0x1a9c28940ed883a 0x216a0fac56d01da 0x34621ccc813172e 0x1e9c306839918ce)))) (q (q (q (w 0x17243dc87b70e56 0x153c2e881511156 0x140c61284e90a96 0x8dc34d856d0462) (w 0x15402380ab03ea 0x28a40d98b108733 0xe641bf8af9036a 0xb4281823f001a)) (q (w 0x8c434d804703ea 0xca0dac0550156 0xe54006414d829a 0x12f40a68503047e) (w 0x2ac2b680ed036a 0x2ae11e8055008e 0x2ac34f84190d56 0x3b41678032829b))) (q (q (w 0x15d40688cf2836b 0x6d41678033059e 0x34602a8047029a 0xb3c06886dd0065) (w 0x3062068c14d00aa 0x140c02a80ab0ea2 0x19d20a6c04701a2 0x218a0dac6491356)) (q (w 0x11c0688503029a 0x2b12023c0ab0d52 0x114c31c40ab8e56 0x536348804681a3) (w 0x7d630483a50a95 0x2f52167c1ab06d1 0xe842a5434f869e 0x1e3a1cac60b001a))))) (q (q (q (q (w 0x53453f4399855e 0xe9c305816a829b 0x2eea0b5c00b0066 0x180c5b343ff87b6) (w 0x11de2e3818c88db 0x213a127c24f115d 0x202a25ec85314b2 0xbbc1224295852a)) (q (w 0x21441778666898b 0x132e39f87ab05fe 0x147e12d872715d5 0x12f642b84bd10a9) (w 0x1ff2290c29d0b55 0x1d6a292c523169e 0xbfa29dcb5b0362 0x1ec439186cf16f2))) (q (q (w 0x1ffa292c5250f56 0x14962928831173e 0x20b43ee880d1025 0x14f6422885b113a) (w 0xbfa2dfcb2905fd 0x1ec439186cf098a 0x81450644c58f56 0x20a444c88410bfb)) (q (w 0x3843c3460d8fb2 0x208441c87d1112e 0x20b4190853c81c3 0x16bc25e4321908a) (w 0x208a25ec85710aa 0x20ec44987d30bfa 0x227423e87dc8bfb 0x1a4c42885fd0ccf)))) (q (q (q (w 0x209a341c6890d22 0x1b764148c430f06 0x12ac14a804d1565 0x6344ea88dd08c6) (w 0x93c15b86470b8e 0x23740c68646849f 0x25ec3754727855e 0x2ec39580591302)) (q (w 0x9b459187ab0072 0x1c9c14a84110322 0x1154248834b0b8e 0x1cce16f864f010a) (w 0x19c15781c10e4d 0x1e0c41941c196e6 0xd2c399883d107e 0xa541778823049e))) (q (q (w 0x129a127c1c114be 0x1e440c8809f0f26 0x20ec3c888231762 0x27d40d84191849e) (w 0x81a0c8c8930322 0x21220d2c1a50432 0x64442841b188f2 0x1a4c34086831152)) (q (w 0x64634786890d22 0x81e3708bfb1491 0x1a3c34481c10a75 0x12c32382b70d26) (w 0x147a0c8c6830322 0x1b7440d4219863e 0x12343eb424f9042 0x1a24347834b0f06))))))) (q (q (q (q (q (q (w 0x1a3c452889310ca 0x2cf2246c8a10d22 0x1cc51288090432 0x208c13b87d30216) (w 0x1a4424682311126 0x645a742198322 0x118c255804d091b 0xadc323818d08ba)) (q (w 0xbbc2e3834b13da 0x70414a824f04da 0xbc4ff424f9142 0x48c0698bf6852b) (w 0x1424302831a8a3f 0x8f414a86f70066 0x1a44347824f052b 0x1a240c882190d26))) (q (q (w 0x86414a84bc8433 0x64434786910d26 0x93e54288928433 0x27d418dcc6713d9) (w 0x1a4c14a824f0382 0x64434786890d22 0xdec65c41918432 0x2d3c13680188433)) (q (w 0xbbc559401985de 0x22dc407864b097b 0x644454453b9052 0x181611781918d12) (w 0x594134823b00fd 0x142428586850066 0xc6c150879b00ff 0x1a4c344868f0c0a)))) (q (q (q (w 0x9a60c882370322 0xea411c83810019 0x12a1d4c509093a 0x1741d4849d846e) (w 0x191c0c6845d08c6 0x1a242e382690546 0x289a134c68f0322 0x6945fd434d869a)) (q (w 0x1e440198ccb02ca 0x142428586850d02 0xa8c32385850096 0x6960c8834d0d1e) (w 0x191c2c2807f0095 0x6940c8834d0d1e 0x8ec5fe407f84d2 0x5022c2c1910753))) (q (q (w 0x1c542d687071672 0x674093813d0b02 0x193c64b89750646 0x1c8c39782451076) (w 0xbbc65e87ab0f4a 0x202442881b70b16 0x1744255809f114a 0x28d45be84a907fe)) (q (w 0x161465c829d0012 0x6941a68693040e 0xa84347856104d6 0x6763448191052e) (w 0x332a0d2cb9f1075 0x67434087910f26 0x644134834d00fe 0x1a243488c2c80ff))))) (q (q (q (q (w 0x70418d407f80fe 0x18145fe419d9802 0x9a60c882078476 0x634134819d1151) (w 0x64403f86930c8e 0x67634786890b8e 0x67414b831b1151 0x300434786890d26)) (q (w 0x11720cec19100fe 0x17404e42698f26 0x9a41c383bb001a 0xea41c3875e84d3) (w 0x142c340851f04d2 0x8e43498647093a 0x64403f819d045e 0xa8c10342698d22))) (q (q (w 0x159a103c19104d2 0x42c3e3431b9596 0x1b3c1b1836b1072 0x32f43d287b10e5e) (w 0x27c404885105de 0xc7c45485090952 0x23d459e83d90956 0x191460182070636)) (q (w 0x8bc134826b0546 0x1a4c03f819d069a 0x64434786890d22 0x1fb423c87e880ff) (w 0x311c14081a48323 0x6c4427419d8322 0x8dc454819d0363 0x171c0c68463009a)))) (q (q (q (w 0x2c9432386890696 0x1fc34981c108b2 0x8bc5fe419d8d22 0x25cc0e942078476) (w 0x6760ce820683a7 0x11643238aa508ed 0x1fc11b819d1306 0xa5c15183a8833b)) (q (w 0x984322854e840f 0x182c0b642698432 0x9a42848c7f1226 0x5b60ce807f040e) (w 0x2fec3448a35044d 0x341ed87770d1e 0x5b42ff823b046e 0x27320b6c07f0472))) (q (q (w 0x2d3c1ab419d8a3e 0x74e0e987850f4e 0x14ec42b420790a2 0x1a1c2e888a9040e) (w 0x12ac026819d0766 0x1174231834b002a 0x70422c8b2511a6 0x1a440b6807f0d26)) (q (w 0x2024177848c833b 0x22a44288a45040f 0x234c349834b02da 0x118c026845d0956) (w 0x1fc22c8b250462 0x5456889cc844f 0x6745928a390a16 0x1a440b6807f0d26)))))) (q (q (q (q (q (w 0x8ee0b38bd8833b 0x89a134c6810066 0x2e744194227833a 0x64410889891036) (w 0x1eb43d887890d9e 0x22a40d887f51126 0x230430688568323 0xd2c25581910363)) (q (w 0x5b44b988d308ba 0x142c13482270d22 0x1a4c03f819d0a12 0xc6e30487ea84d3) (w 0x174430e899900a5 0x816102837680a7 0x182c5ea837f0b25 0x5ac0198bbb001a))) (q (q (w 0x2c1bf85e48647 0x1a1c07e8ac90952 0x8d41918053005a 0x291444981a505fe) (w 0x1a4c0b6831b0d22 0x1b3c03f868f12e6 0x1fd43d687b10f12 0x1344288c2d0d26)) (q (w 0x118c1a581b10956 0x1a4c32388d308ba 0x674113869102da 0x1fc592868f04d2) (w 0x191c344847680a7 0xae2029c0530d1e 0x8fc5fe419d849a 0x118c349819d055a)))) (q (q (q (w 0x1c8c1238c46833b 0x19a445441a58f56 0x7ec16c82db034a 0x1fc32286850066) (w 0x142c284805304d6 0x70424f84ab0696 0x1174231804d033a 0xc4c029816d11a6)) (q (w 0x69611882b8833b 0xab4616820710a1 0x14c135816d034a 0x12ac34988d30696) (w 0xc4c22e8463009a 0x14ec4a181d2834b 0x5bc32288a910a2 0x1340d281c1056e))) (q (q (w 0x1174231834b0956 0x1a4c0ce834f11a6 0x1fc11e805302da 0x25cc0c8419d8d1e) (w 0x15420c8c1b10696 0xcc1d381a582ce 0xab45fe86810012 0x142428581910aea)) (q (w 0x14c0b6807f0d26 0x12ac469819d0626 0x24564419188ba 0xc6c1268bfd15e6) (w 0x5b403f86930322 0x646231819d00a6 0x8b4018802d02d5 0x90409c813503ba))))) (q (q (q (q (w 0x70415b805d062a 0x118c2e38bfb0322 0x1fc34988d308ba 0x1a3c0ce805302da) (w 0x171c0c6841a80bb 0x31fc20d419189a6 0x1fc0cec5090a16 0x74e029805d0c8a)) (q (w 0x32e40fdc1f50725 0x1fc32281d3069e 0x74e02e829d00a6 0x142c63f81911995) (w 0x74c14e807f0a12 0xab4120419180ba 0x32e4004800b12c6 0x1fc32281910432))) (q (q (w 0x74c02e805302da 0x11457b40538d1e 0x1e4c0b5846519a2 0x1fc2ff85090a16) (w 0x179202ec053052a 0x2d442a58c410402 0x301c18d890f074e 0xbf429041918bfe)) (q (w 0x142c02e803318fe 0x17fc14a81910a12 0x1fc349816d00a6 0x2b2400f8bb680a7) (w 0x117202ec24907be 0x8fc1ca416d9812 0x15cc284850b0066 0x64603f823d00a6)))) (q (q (q (w 0x3421f83a10779 0x74e1ce845d09a2 0x18244b742018db2 0x6441a78201005e) (w 0x1a44347823d052a 0x646029807f0ae6 0x24c292832110b5 0x10fc1e287bd1806)) (q (w 0x118c25584d1009a 0x32ba100c26b08ba 0x8d402483b502ce 0x1e3c019841b0a9a) (w 0x11f43e042078ae6 0x224a113c7ed0433 0x8441b787d30216 0x1b3c41d82df044e))) (q (q (w 0x229445483470f62 0x30044b082a310a2 0x12ac28f826b040e 0xd2c100898308c2) (w 0x1532103c5730f1e 0xe1c103800d026e 0x142428586810402 0x644348878f0d26)) (q (w 0x15cc344868f0696 0x1f1a103c05300fe 0xbbc1b7810b0976 0x1ec436782ff0b7e) (w 0x21440708321068e 0xed40ee80950412 0x3cc119854f062a 0x4e411c8135026e))))))))) (q (q (q (q (q (q (q (q (w 0x171c13581d31776 0xe1c564805d13a2 0x260c2308bfb0956 0x15cc3c7834b0402) (w 0x1b3c244883081c3 0x4ec3d88723098a 0x14f40fe83470996 0x171c1a58a5f062a)) (q (w 0xb7c162410b863e 0x1fd43d2872f1076 0x211410287dc8273 0x4e444e882d0fee) (w 0x42c4a8885114be 0x15441da80950362 0x2e1c5ea831f12ae 0x2bc019851f0c16))) (q (q (w 0x27c2558bfb01c2 0x260c564805d08c2 0x9ac3498201070e 0xd2c0c886910f1e) (w 0x1fc2b986890d1e 0x1a1a02ec20700a6 0x182418d8b9904c6 0x15cc349820700ba)) (q (w 0x64403f80530f1e 0x14f42fe885080bb 0xc7c4ab80f7012a 0x11841da8793180e) (w 0x11411a804908c6 0xe8c1308137001a 0x17fc2a5854d0742 0x1e3c349819100ba)))) (q (q (q (w 0x1fc2b986890d22 0x140435c405380a6 0x244a02ec8d300a6 0x134424f83070346) (w 0x17422e834317f6 0x10ec06882d880bb 0x134424f81a3043a 0xcc342845d17f6)) (q (w 0x142c280805d0bee 0x14c35c407f8a12 0x38608a89be81a3 0xdfc4b1810b97fa) (w 0xc1c56484a90392 0x134417c80330162 0x182436c834f17f6 0xd0c03f8053139e))) (q (q (w 0x4dc49084a2826f 0x3444e78609069e 0x346118807f00a6 0x1284058835f0065) (w 0x34426984a3026f 0x2502068c07f069e 0x3441a784c9026e 0x242a068c07f046e)) (q (w 0x1a1c1a8803303ea 0x1fc1a780d10bee 0x7ea068c19d00ff 0x3441a78cb9053a) (w 0x14c496407f80fe 0x17464185f081a3 0x142403f80530b12 0xbec111810a80bb))))) (q (q (q (q (w 0x1b8426982310d72 0xf3c1a880b10946 0x2429383930066 0x242c02e834f00a6) (w 0x42e03f80530b12 0x5ac0b186090671 0x246405881f7001a 0x42c26489410942)) (q (w 0x14c2c4805d069e 0x26542e3410b80fe 0x1fc085818d053a 0xa54029866d00ba) (w 0x1fe611883880bb 0x772085c053187d 0x4de11183750306 0x219209cc8e30019))) (q (q (w 0xfbc294413b8ac6 0x1a1c34a86091176 0x128414e869717aa 0x17408584c91282) (w 0x18ec2ca405d81a2 0x60e0578ac882d7 0x8940cd81d90c71 0x67603382528323)) (q (w 0x66a0d1c55d10c9 0x22a20d8c2250292 0x2a820e9c10b0d16 0x2e2466a41dd847a) (w 0x25f4177899b0b62 0x1dac62e826511de 0x1e5c3ce87a70e42 0x23541f8855d0c86)))) (q (q (q (w 0x12440ee81b70c96 0x74c28a805d08aa 0x34408584c9046e 0x2fd44a2899a83bb) (w 0x77443588491002 0x74e0e9805d07e2 0x21a20eec4c9086d 0x331a0e9c1d308fe)) (q (w 0x42c34a81d310de 0x2dac2de89a483a7 0x12844a0805d03ba 0x42c0e980d10992) (w 0x2bb20e9c10b0d2a 0x192c2e985af0bc6 0x1a5445f41dd8a56 0x22e445888c503ba))) (q (q (w 0x17402981d310da 0x132425083c70d16 0x42c34c80d10216 0x128c1e982be80bb) (w 0x16b425585a316fa 0x11920e9cb691362 0x1720eec4a315e6 0x32e433e41f7852a)) (q (w 0x13240fb805d16fa 0x250456380d10216 0x23d425083d3087a 0x344085805d0992) (w 0xe0202ec10b0d2a 0x14c56640d18742 0x5ae0b585968217 0x230440782e51081)))))) (q (q (q (q (q (w 0x7ee1588a0483ef 0x7f620b837f1591 0x42a100c9831549 0x24443042058626) (w 0xf0c34c80cb023e 0xbc21884170a52 0x171c10289d1031a 0x14044a0868b0942)) (q (w 0x24602e810b0992 0x1e8c2e783db1999 0x2d2065c01f003a 0x22a205ac02d0dee) (w 0x47e404883b03a6 0x1fbc0d5876310a1 0x74e45288930fa6 0x2d2102c00f16dd))) (q (q (w 0x2d601686070196 0x29ec4798a3d114d 0xeac1e0800f0126 0x3ec60388d10096) (w 0xcc507869901fa 0x2d4029845f15e6 0x1a2c26488f516fa 0x42c280894100ba)) (q (w 0x7dc66a404b8122 0x166c0d382090c42 0x1c843c4811f0ba2 0xaec3cb879d0f4e) (w 0x2bcc46a809b0c86 0x12842308239009a 0x229c46880fb03ce 0xc54294842500a6)))) (q (q (q (w 0x283c4a080f30d32 0x1a2c04884c911ea 0x14a41dc810b0a02 0x3463180f3180e) (w 0x2df405a804b0066 0x17434584c911ea 0x24408585011282 0x14042648b7d0e06)) (q (w 0x2182025c0910216 0x14044a0804b0086 0x3c57040438216 0x3c0ca404b853e) (w 0x7f4254405382ce 0x246007809480bb 0x24e31981f30b49 0x10e02186950215))) (q (q (w 0x21da05ac5770349 0x2282065ca7d0086 0x9e442840fb8346 0x4ec453410b9046) (w 0x1fba09dc8a5023f 0x69e45281a5948e 0x23320f3c0a9058d 0x26ec17441318262)) (q (w 0xaac0c941f3879a 0x7f60b18b3283ef 0x1d3a021c04318a9 0x81e21682130e3a) (w 0x1b5a10ec5b51641 0x2bea113c5b10b66 0x1a44021422d8ac6 0x32e35b80438196))))) (q (q (q (q (w 0x2154655893b17bd 0x1b3465542419172 0x265c3dc88a710a2 0x22ac41184490482) (w 0x9261c38bd68483 0x2dd4124811f0481 0x13a40218bdb154e 0x32e45280cb0992)) (q (w 0x315406589851151 0x90602188aa8197 0x92644d8b730f69 0x22a446786a50195) (w 0x38c12d40cb914e 0x1cac0e140e381ca 0x9145958b14849b 0x1ec4391872b0d9e))) (q (q (w 0xbbc1958b130386 0xabc5fc809c84c3 0x114456a409d80d2 0x221445442638dae) (w 0x9a6004808284cb 0x5840cb42958756 0xaee04182b9828a 0xb414a42bf801a)) (q (w 0x8a14ac1730062 0xfdc174c1ed1502 0x28841e183c10232 0xdd217ec2b1001e) (w 0xb410f819912ae 0x99c0b942ff8062 0x5ce17f819906ea 0x99e0b3821f0331)))) (q (q (q (w 0xfdc0f688f10045 0xe8403183c30782 0x40408a800d1442 0xac40078bc700f2) (w 0x256c04140798aee 0xbf41e1805b082a 0x99c03c80330746 0x1e6158800f0aee)) (q (w 0x7b4011822302e5 0x2b7a0b9c041070a 0xe7c0198083043e 0xaec02081730782) (w 0x3c02d80630116 0xa52020c0790562 0x23340cc814502ca 0x1e4158800f043e))) (q (q (w 0x524682405b85fa 0xf14003807b03be 0xcc1cf8413057e 0xbf408c895100b6) (w 0xac400780411442 0x10d453f400780f2 0x2dbc0ef81490046 0x1e403e800f005e)) (q (w 0x45451080631726 0x2eca020c2b1000e 0x4545c980410016 0x1e40078007005e) (w 0x1c2bf8c54800f 0x106021805e800f 0x2e4c08a82350105 0x2882003c22f000e))))))) (q (q (q (q (q (q (w 0x10c289405b8232 0x19c53f405f8a1e 0x3c158809912e2 0x4c40cc4007800e) (w 0x2332031c2b1001e 0x8a41588c0b1412 0x4da03cc00f000e 0x7640e581d70766)) (q (w 0x2334019811500f2 0xac413382291816 0x11246734079801e 0x20e1c5846680f7) (w 0x2b12045c2ef03d5 0x201c42788210656 0x206458188168233 0x4c641087fb0f8a))) (q (q (w 0x1d5419580ab0f71 0x2e7c4088b228157 0x216c259884a826f 0x5ce22189ee82cb) (w 0x13d440f832b1099 0x77e33b86750397 0x7ae561830106a5 0x218a10fc6a71125)) (q (w 0xdec4bb42958732 0xafe2b689608577 0x22ac17ec043110d 0xc065bb86e885ff) (w 0x13ac4178043103d 0x20d4011431589de 0x114c06d83f906fa 0xc864a386428637)))) (q (q (q (w 0x27f2191c47d0f8d 0x14bc3ab433989b6 0x15ec35a43478d86 0x1374230434d8c8e) (w 0xd4e21a8a4a869f 0xd5e032811b0129 0x22e195826d0115 0xdde21c857d0785)) (q (w 0x1d1a1bfc2850385 0xfec46543858cae 0x21c21c9c45d08c2 0x230c45e88b50f06) (w 0xe7603488f6872b 0xe7e44f847d0fbd 0xea621584af0af1 0xeae2b6857502fd))) (q (q (w 0x7c633a81f10cf1 0xece42e80431099 0x2ff21dcc067069d 0x3c1bb43bb8012) (w 0x20943c387d486ef 0x22321e0c83d10a6 0x2a0a1e6c87f0966 0x7ea1e9c1690ae2)) (q (w 0xfec23343df823a 0x23dc17484e707df 0xfc61528bed0226 0xfde1528bed16c5) (w 0x8d400683d714c1 0xfdc18681cd0462 0x15c41f880330c02 0x154c583846487e3))))) (q (q (q (q (w 0xfde5f685c109c6 0xfbe27383ef0b9d 0x2fb4301816707ee 0xfba1fbc571054a) (w 0xfbe2b882a517da 0x62c1ba80fd06c1 0x8bc12980dd0462 0x1a3447b830d09c6)) (q (w 0x2fb41fb83f107de 0x3f41ba418b854a 0x60448e811301ba 0xdec290854f0c02) (w 0x340998465070e 0x94c0e68231046a 0x2fb447b830d09c6 0x2d8a07ec18b054a))) (q (q (w 0xa945f685cf0bde 0x62c23680fd17e2 0x1524009819681fb 0xfd45b1838101a2) (w 0x25b2089c46d0042 0xfec1c380230026 0x3442cd854a8267 0x88c0cd80130742)) (q (w 0x3409981130046 0x23dc0338061054a 0x3f4128823300d2 0x272427a8a0a80c3) (w 0x22344158843118e 0x139434c8cc7118a 0x343bf845d0956 0x8c00985bb0a8e)))) (q (q (q (w 0x3f4034806711ee 0x8bc11882330b5a 0x44e2ba8577046a 0xd241ba86a50241) (w 0x1b422e4121805e 0xe04346812107c2 0x19c00985bb0a8e 0x172c00682e90446)) (q (w 0x7b408985c706b6 0x8bc1188233054a 0x1b62bb8571046a 0x1b4089c3fd08b9) (w 0x19c00985ba80db 0x2d8451a80fd0a8a 0xfec1c785710b8e 0xe7407e41218aee))) (q (q (w 0xe34352824881fb 0x3f41ad82e900ce 0x15d403683fb0242 0xa9412185710aee) (w 0x764033813280db 0xfec1ad85cb05d2 0x10c1f040fd854a 0x3442a5835f0c26)) (q (w 0x64c00981670742 0x19c2e582230336 0x44c2e582e903b2 0xa9435180fd06b6) (w 0x18411a8233001a 0x18942a540fd80da 0x19c0d880130742 0x3415282e90046)))))) (q (q (q (q (q (w 0x171c2e682350466 0x48607e806d00c2 0x1194033825113e5 0x4841fa83fd01a2) (w 0x3415285c70452 0x1b403082350466 0x944099412181fa 0xfec2e682e900ce)) (q (w 0x3403080fd0242 0xa94119823500da 0x15340df861280c3 0x152c0c2855280db) (w 0x3b6076841a81fb 0x1182090c1d90295 0xef2099c06909be 0x2a7a0a5c3a1070e))) (q (q (w 0x24cc50141818a5a 0xccc33b4185895e 0x13b44d4418b8bd6 0x7362eb8b548327) (w 0x11820f6c2b71649 0x1d5206dc06501b6 0x19fc04b422394f2 0x1eac3d2872b1272)) (q (w 0x8d649986608467 0x1292124c41d13e1 0xca128c45d13a2 0x108402f42a58a0e) (w 0xa9628282a485d3 0x1ce2186c6e5092d 0x96409843498806 0xbc01686168263)))) (q (q (q (w 0xd861e58bfe86b7 0x51e13b81470ffd 0x2c3a13bc64d0751 0x224a1c6c5b705e2) (w 0xa04130439d8d56 0xea632b888684c3 0x22221f0c6571145 0x228a1d4c3e10752)) (q (w 0xea61d480431a2a 0x202452980ab0fc5 0x15d400a809b00e2 0x16b407685550c8a) (w 0xe1c10d837b046e 0x8f459b800d09d2 0x2bcc05982410752 0x1a740918aa50462))) (q (q (w 0x302405680b10d3e 0xc2204dc4d308ba 0x2c434f80ad0246 0x2bcc046808f0d3a) (w 0x8c4269845d1812 0x1da461a408d954a 0x12842748d030f72 0x8dc54e8a31053a)) (q (w 0x2bcc091809b011a 0x2a9460480ad0162 0x1a6c02183a908ba 0x1a74269869f0462) (w 0x228c34d88a50482 0x234c100869f10a2 0x26e36781d2811b 0x23634e808d14fd))))) (q (q (q (q (w 0x1062056c93f00a9 0x60a059c08d0086 0x2ca076c009005e 0x2f2441d40b38d56) (w 0x22a445588510892 0x2341a58043008e 0x1a9c36440b38166 0x2b40598043008e)) (q (w 0x25e40e8814e808f 0x1aa402340ad952e 0x274c09c40478166 0x152059c02f01da) (w 0x11e02382b7164a 0x2bcc14e85f30949 0x48e43083130992 0x118c02681371011))) (q (q (w 0x278c11f85ad16ae 0x4de01983a5001a 0xe9c09ccc7f0775 0x58c0c38137005e) (w 0x1ad4135854d0a96 0x10c1d481231152 0xacc046893f03da 0x8ec0238575164a)) (q (w 0x10c421986b48247 0xe8c2a881890786 0x340228462826f 0x1b3c0988096808b) (w 0x7ac3d587b10e56 0x1fc2918322812f 0x18e42d6823f012e 0x22a435a80450762)))) (q (q (q (w 0x1160068043011a 0x114264850304a1 0x61c1d0800d015e 0x15342a5815102c6) (w 0x48c11d81370066 0x24fc2ba81ed0086 0xa84159826b011a 0x129a022c047164a)) (q (w 0xc4c2648af313d2 0x11c49f81ed10c2 0x8cc66b407f808a 0x5b4255890b03d6) (w 0x24fc1d484e901fe 0xa840f688a90ba2 0x1ad4315814b124a 0x2340218b250566))) (q (q (w 0x25e2ba8047008a 0x345fe83b511fd 0x24fc2a7809701da 0x52c316892503da) (w 0xacc03f86b50c56 0x1140468043164a 0xf0a04bc575008e 0x18ac04b81890a92)) (q (w 0x2c94159807f0d6a 0x1142ba808d0086 0x2be05880b2812f 0x3b42548c8f17f9) (w 0x2be0b180af0167 0x1e9449c85c9073d 0x18d4255816c81db 0x2bc27480ff01da)))))))) (q (q (q (q (q (q (w 0x4e454340af8086 0x249404b80af0a9e 0x1fc45486b50bf2 0x7b404680430752) (w 0x2c9415082b3127e 0x1142e880470aea 0xc4c26489b4808b 0xc54410407f90c2)) (q (w 0x1ffc1958814812f 0x1fec1418818815f 0x2b2076c1470f8a 0x22a2056c5750542) (w 0x319c4b340ff811a 0x2aec120412393f2 0xd2c333807310a2 0x202415b87d30566))) (q (q (w 0x191c1508823055a 0xadc156807f011a 0x22ba03fc0470c8e 0xb544328301135e) (w 0x4c61a58c27072a 0x234189889301fe 0x15542bf818d0086 0x11c04685c700fe)) (q (w 0x2ba2023c6a7008a 0xe2c465407f80ce 0x2fec22e84611812 0x70c1778a1e81ff) (w 0x4e64ae8244826f 0x9e01280270bd9 0x2d7a0a3c6530445 0x2d5c2d1414f849a)))) (q (q (q (w 0x12bc0c9416d946a 0x5b614e816c8307 0x25ba07ac01501e9 0x21120c3c0330c02) (w 0x61a0c4c4d9149a 0x1d4435a418788da 0x1f9c13d88188327 0x2520e9ca450f92)) (q (w 0x124040420180ca 0x262c4cc88488093 0x19d44ce8c9e8103 0x5960b2884c8447) (w 0x32004c009016d 0x237c560400d806a 0x2de2ff85a2806b 0x62a049c1f90125))) (q (q (w 0x2c15d418b8caa 0x8ce2ac88f883f3 0x2ae211dc6730b91 0x9b40a7423f8ce6) (w 0x9361968676829f 0xcbc4f242518bbe 0x9362f5824c84f7 0xd32156c6551075)) (q (w 0x13ec4a642a18542 0xb561cc80f48577 0x19e2184c2a30f1d 0xdfa18ac4f9065e) (w 0x9cc07743238656 0x257c2f48b3084e7 0xe561fc838e86ff 0x224a1cfc6a90695))))) (q (q (q (q (w 0xc0645582990602 0x309c1a5868f0d4e 0x15c06688651142 0x214414788a708b2) (w 0x22a4135834b0fde 0xa2435488a6819b 0x3341a587ef1012 0x3361cf80cc851f)) (q (w 0xa3c066827d114d 0x12bc44940cd8fde 0x228c2d986d484fb 0xe7e4928638851f) (w 0x21921d2c6ad1485 0x1a3c35385550602 0x2284613864700ae 0x229c180ca4308b2))) (q (q (w 0x208c535814e874f 0x20241c883b190a2 0xe9c0ab82b5055e 0x229c4508a431046) (w 0xa8c18041578fde 0x55c15b83008547 0x290a0abc63f0546 0x267c4b542a38d52)) (q (w 0xc0623e8892856f 0x1f4a1c8c6a910a1 0x122c43243a782ae 0xf8635383008777) (w 0x15bc21c814b0e25 0x229c23d88931486 0xfc611b883a87df 0xfbc15f86a7050e)))) (q (q (q (w 0x2b041d0854b0bee 0x219401a8a430ade 0xfbe23f88a6857f 0x290c15f8479043d) (w 0xfd62d888a2843f 0x87e15f821f07dd 0x233a15fc5e71145 0x9ec14743a5874a)) (q (w 0x1924535894f07ea 0xafc10f83a510a2 0xe9410f8a6b145a 0x221c1b08496857f) (w 0x24d443788a304e2 0x2bac10a865f1012 0x1f4c087836d06d6 0x11d424184fb10ee))) (q (q (w 0x224c5218619051e 0x1d0c395864908f6 0x1bfc36987b90f6e 0xfd45bd86c10e36) (w 0x9e415f87bf0d9e 0x214410f8a6b1046 0x38c1b64215874a 0x16b421c86390412)) (q (w 0x1554395847b1126 0x1b3c3dc86cd1956 0x208c13c82bf0f7e 0xe94428821f14d6) (w 0x290c10a80df124a 0x27ec2a4870a81bf 0x202431c87ef0556 0xdb457582090416)))))) (q (q (q (q (q (w 0x1bfc2d687d3021e 0x9e41fa8b7b0d82 0xe94428821f1046 0x11ec4498a430872) (w 0x219406f8483004a 0x1b3c655855508fe 0xafc3dc87bf0d9a 0x87c53588511046)) (q (w 0x3143a040df874a 0xbcc5168b8b0f7e 0x2b14437880881c7 0x1d545a0846b110e) (w 0x1cfc39d872b1272 0x174431c82090186 0x1f4c23a887701c6 0x155443284390906))) (q (q (w 0x37c5288cab08fe 0x290c2d6864914d6 0x214410f882304f2 0x30e23d8893074a) (w 0x22ac52186951125 0x229a061c47b0186 0x37e52180c30d1e 0x1fbc15781711011)) (q (w 0x208c2b681ed0c8e 0x22ac10f86a910a2 0x290c353889301be 0x224c54280c3114e) (w 0x290c06188a70d4e 0x37e24388648187 0x28620b8c0c31141 0x554451420b896e)))) (q (q (q (w 0x5560b883f5051e 0x55a10aca710131 0xa8c45341578186 0x12041d3421f874a) (w 0x2dca138c3ef0186 0x2fe40d88ae917c6 0x20245c9800f00ce 0xa44142857d0fa6)) (q (w 0x1974321826b019a 0x214413888651486 0x6c429b42a3843e 0x185a0d8c0670556) (w 0x29ac0c8804b083e 0x42408d89910046 0x21440b880c31442 0x3c21c8673043e))) (q (q (w 0x290c138886513f6 0x38c0ac82628213 0x29ac1d884c31716 0x5c461383f51046) (w 0x16cc0618c3910a2 0x87c63388091146 0x584112870a81c7 0x4240328a710046)) (q (w 0x6c463380e3053e 0x3c1e283870716 0x14544518455043e 0x9c44328a430872) (w 0x157c2aa8a6901c7 0x18fc56686410186 0x263404c41098546 0x27ec1e2837b06ca))))) (q (q (q (w 0x202400782b90872 0x9ac13c82851046 0x219410f88511486 0x424389419184e2) (w 0x2504071862e8213 0x12ac25b8529110e 0xbcc5c2866510ee 0x13c4449843909d2)) (q (w 0x9343cb87a70b0e 0x192408487951272 0xfd40b888a30b66 0x2194521821f10a2) (w 0x10342a040e384e2 0xa3c55587110812 0x26dc19780e30da6 0x30e42d98b450b0e))) (q (w 0x30c61383f51146 0x1e743b587970ede 0x4243ca8939049a 0x5c410f88510c92) (w 0x6c61978a1681c7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008898684031033397),(2,222655534088210),(3,905329640121639065),(4,981891931754954907),(6,13020446739),(12,37782916774043986510127124),(13,224855228514332),(19,13503521126143666995231),(20,1080933733517140009),(21,222656339492894),(26,127007083389097),(32,136355080093915),(33,2089179),(34,1121524965579645097),(35,1121524965176991913),(36,12215058583),(37,72846340826355751168843929),(39,11363487116369768685587),(41,574474001110883039772300050585),(42,136904634491092),(43,136905372541112),(45,60755643707602818621972628),(46,1053964373293850778),(47,123160269275294),(48,8744797139563191902377),(49,4706088541220902511881684694409369),(53,15704998011),(54,76775645036654204835709094),(55,1085498367852109997),(58,1396151622304178207),(60,596757225156414555084433989785),(61,14094456518576549871798),(63,554661519984123328310537298056),(64,7464421968192137669240746486276137),(65,990909029768831124),(67,115757045584086491657052185),(69,4686035980413466746900),(70,139104932937947),(72,7416352313939464470676),(73,132506923180207),(75,123157516902454),(77,130875075419350869669511228),(78,9187437914944326279304),(80,27505866598602031528951835),(85,38387896201692564219666454),(86,75264155491030419136331912),(87,9371810779533182165044),(89,4746633558828481335659063636344984),(90,8781690621113876734121),(91,1148547663124029642),(97,128658363621485),(101,74962256307227312466083964),(102,1135035760232996921),(103,1396215952123822142),(104,1040442578087477443),(109,117110673219737),(111,13422764117),(112,58337681405927365620785305),(113,579426062318667139939025395768),(115,1720444884831445023),(118,864791196094103609),(119,115463853326547012750336031),(122,75263491484806059574755481),(125,126457259958377),(126,1071983718196125861),(127,1053962723623772332),(132,13873005455569765474413),(133,105565331071033),(134,1315105519970877477),(137,130306423759044),(140,767590531287203668072459927574),(143,136352864542825),(144,130303403532450),(145,58035080741394615225794615),(146,459390804176461861),(151,1342132618984276011),(152,5152356033651507408383271385235553),(153,123709353795741),(155,38388006751550968082898980),(156,37783433282875301665611812),(157,136355549610089),(158,1342130966160039973),(163,38387010757991321624387639),(165,8560329698827103183043),(166,136903896236219),(167,38388006751550968015790118),(170,7261682031828637291324244094074908),(171,1121524960344383597),(178,9298140914429498990656),(181,13355938164705535279146),(182,76171182144862936817533125),(184,128651249950822),(185,14631469139),(187,53175367123070399458744085681591984167),(189,4464580473188065386516),(191,1080956278068961333),(192,1878068121735749699),(193,4686036005156035502171),(194,309521886043776935682881765450),(195,8671014676764122488990),(196,139654889685115),(197,1720444883556589615),(198,129758010237125),(200,4746658319441032337590485485723705),(201,628949711471168440913314259097),(206,7859159753297432445081),(209,109959283810407),(210,136350717059177),(211,136355549347945),(213,105564391481393),(215,1071986469458370723),(216,14093884496543492874271),(218,4686036005155095937084),(220,72846488553457668425375913),(223,127558852665510),(224,1121516718034165913),(225,126941897095516477280682037),(229,8043645207329901371455),(230,1720444884228038747),(233,864791195288797241),(238,67103500542409780936212632),(239,115460459418404416086032494),(241,14093884496544566485039),(242,767561212363858469187100270645),(243,52177918776150750412983120787602112530),(245,1144019870952112191),(246,136904701190297),(247,115463853326547012750336047),(248,1720444884831944751),(249,14316384837784073576507),(250,1148545463832142019),(251,70124376051729629281812633),(252,72846340961471437913637032),(253,7416460405278793474198),(254,1148550411634155683),(255,1071985918628815018),(256,7859033637662579933320),(257,76775645036654204835971270),(258,70126183976784384207691929),(259,15952379017738504635861429220750491688),(261,14020088513048997175325),(262,111225861386504544165683241),(263,111225787599531549473120301),(266,64382458059931005006037128),(268,92369178075176),(269,626468994619286449688080244892),(270,14020088513050473832525),(271,128655813484653),(273,945858734049574475071367364702),(275,1783494179231195164),(278,37783396483969893850898487),(281,34156213174254881469112393),(282,309521886043763423784488026186),(285,945862360605672387875353509982),(287,4868347815329626705044703030247484),(288,1794174),(292,122608902586519),(294,14093884496543895527471),(295,1835160),(296,14093884496544566616111),(303,11437553315291882373142),(304,38388006873149807222235177),(306,1135030266031145053),(307,70126220802706440843501704),(308,107214598815895),(312,128651249950793),(313,945879886451073164184880848927),(315,309519166034519324155938824265),(317,1720444884831707167),(318,123153691680859),(319,100065759666233),(323,1144037462735388731),(326,136904768299161),(327,579393721339162456438645964828),(330,9187519003380810162329),(332,139653682085999),(333,68009198652322638539915417),(334,13624737989),(336,76776087826061567611822249),(338,140202833862830),(340,1245269),(342,12483289211),(347,1400689309610631223),(349,1720444884832100431),(359,792339659780599829398416752696),(362,75264155626139508274430105),(368,120960574906568),(369,11363613216609780801565),(372,131406673731742),(373,1387144422915153961),(378,14020088513050473570349),(381,112163139592379),(382,2089050),(383,1032282),(384,1835033),(387,7527140881267734954138),(388,1121523314298642585),(389,945856920660845050928582049886),(390,115759148657043677223993418),(391,139101912670389),(392,14094177263506634522718),(393,123709756711108),(394,14093884496543090221087),(395,1117025214377287904),(396,1135019818925662394),(397,1058467421688979645),(400,37783433413503882531143736),(401,126941897095547263807578165),(411,12685000875),(412,8302034749398321799328),(413,113262651236539),(415,1071985918628880557),(418,10625756950164750401559),(419,126045163959115401738600466),(420,29017208385605849338707996),(421,138554573144173),(422,76776087826061567611830441),(423,139103322153108),(425,8301994212603360493704),(426,109412288176133265261649962),(427,8301994186211859808392),(428,123709890977964),(429,1144045712696983711),(430,109412288189644064143761482),(431,127558852665547),(433,11585118262331840045082),(443,8892344063958369771673),(447,945894393560908530392350081103),(449,1751970081485447198),(450,1878059875398541394),(454,314474553079782138634903617581),(456,16712081472),(457,1067474072261460123),(458,121509458256066),(460,1121523314298626201),(462,16711688288),(463,72846488539946319787458718),(468,1917051),(469,9187528014422650347573),(473,105561572720704),(475,16980582612),(476,1139534415078531225),(477,13422764129),(479,139654083764327),(480,93700237387201062685048934),(486,9150566961835326505053),(489,1085496718316200105),(495,8301940162808614428822),(496,16712081433),(504,1499194),(506,128651249950797),(514,314470926117869365361472430159),(517,68623971425746554798507030023783464990),(520,1711436585125814331),(525,1044962120969011358),(531,14020088499305101877301),(532,309519166034501305907796254773),(547,14316384837784073674811),(548,139654084771951),(552,218259165700130),(553,15906611389),(566,1058473471284469929),(568,1736801),(569,1638485),(578,83419239239165634297397269),(600,104575662488404121520398365),(604,228706539601976),(606,37783433282878050377572372),(609,38388006900180751506399285),(614,1062978719441445059),(619,38388006841624610099077145),(625,139103053717676),(633,96718529974004236287385648),(646,139653010940122),(648,139653010940079),(651,1071985918628978861),(654,14630772831),(655,1008923427405570206),(664,229255355785283),(667,123709353722004),(687,126455112474729),(690,109964048670784),(692,109962438058089),(705,109963646017594),(707,1720444883825385566),(716,1062977619929817301),(737,38387453542908282603651134),(739,138554573168874),(748,14462756321575989264414),(752,14020088513048594522141),(762,1878069771338784859),(765,132506654728361),(775,571991791252185129),(776,1346600480524247074),(788,1711473424000327788),(791,105563922063512),(794,14020390286112150470748),(795,945858734197148425462020522078),(798,231455385731154),(812,1144046258022211637),(829,14093884489946221781051),(856,11585118262331840045098),(861,213859441066002),(862,37783433413506082359967800),(863,216058464321554),(864,216059135492124),(865,218257487577106),(866,220456510832658),(867,220457182003228),(869,8264898011888731611232),(870,3449209),(871,3547457),(872,1391682112034029662),(873,213310356422684),(874,2878034374362090684444),(875,217708402933788),(877,222656205258780),(879,213860246470686),(880,999919528095088794),(881,217708537167902),(882,3137883),(883,14093884496544365502543),(886,2367765),(887,3252501),(890,3186971),(898,3219749),(902,3252519),(904,3186987),(905,1736825),(908,167680758104094),(910,3350833),(912,3416373),(913,3449141),(914,164382223220766),(917,3449143),(920,3416379),(922,3383643),(923,3449175),(924,29017208394613598349262876),(929,3416411),(930,16711950400),(932,1638521),(938,14093884496543291547703),(939,229256362475602),(940,3219821),(944,1720444884227678255),(948,3449191),(949,3481959),(951,3416427),(953,3481963),(958,3187055),(960,7748194942241286634894014892326942),(964,3481969),(966,96718234826097957422948393),(967,136904701452472),(972,1071983718397690025),(976,1693419987928547369),(977,9298240007917838893258),(979,3416445),(983,2031816),(985,38387564223372725263777840),(998,8670969634170376511647),(999,1058466873409495194),(1005,1008889885857603607),(1008,810740296265965623),(1010,940911205944674543591455359102),(1018,1711473424000327772),(1020,52178243294709244542988363560101519379),(1038,98966247841844),(1051,14020363234275937181756),(1071,14228717689),(1072,123709756711060),(1073,15034122440),(1084,105561236906037),(1088,93698835254475031614775334),(1095,139654889947259),(1101,16644833432),(1127,1835129),(1128,136355549855849),(1131,109963377582134),(1132,15034024057),(1134,117111143178393),(1136,1693419987928932408),(1138,1071986469458452675),(1139,13624737991),(1140,11363739320698083385380),(1141,215509513912350),(1143,14020088513050138124341),(1144,58337681405931763935813792),(1147,139104127639708),(1149,3383607),(1150,1891617409095147612),(1152,1062978719374139562),(1153,13208377722364716572713),(1154,140203773485214),(1155,161083554103324),(1157,1589435),(1158,139101912670395),(1160,105565600006207),(1162,11437445230550160171049),(1163,1396149973103861785),(1165,105565196853305),(1167,140201558532283),(1170,132507192058014),(1171,1071985917487964323),(1172,16040845503),(1173,76170997614364108692889770),(1175,11363757331797856657444),(1176,38387896273748509057277990),(1177,115154685747236362636640330),(1179,36574175502958530512158776),(1180,3383679),(1182,38387896323316145659035704),(1183,136904701288617),(1185,127558852329583),(1188,120960574922947),(1189,1711436584052072507),(1192,136902688022697),(1193,120960574922953),(1194,19647332235249631598346276),(1196,8707921675710759395486),(1202,14093884496543492874295),(1203,4686036004055584063548),(1209,131954818482281),(1210,11585118260682169860122),(1214,14020088513049064382517),(1215,11806208973589176557600),(1217,8634062631925674623125),(1219,13208440772759567261734),(1221,111225344864161882050404425),(1222,873798943896707223),(1223,4685954937063872184382),(1227,1720444884228071518),(1229,14020088508102268690485),(1231,3137847),(1232,38387896201692564286791718),(1233,108202919607636519910039593),(1235,1715941285204705374),(1236,4686036005156035477596),(1238,7859141737248246145160),(1244,1071984270166532259),(1246,38387896323314496458965048),(1251,1711489362824798267),(1254,6789221562228831101064),(1256,128656686538949),(1259,756674562896650293),(1260,7084401006900703273116),(1261,11437445232199628939305),(1262,8633941019887496151101),(1263,115461271246303534890565694),(1264,1013430877135560858),(1267,115459500160690985425125470),(1268,131407344656581),(1269,11585127268431583174682),(1274,136902687924377),(1275,71637414930178279128506504),(1276,105561639608375),(1280,14020088513050138386523),(1281,1711436585126076507),(1283,1711437685778645052),(1288,1711436585461702716),(1289,113263322398919),(1290,1139539913106489500),(1293,14020088513049399828509),(1294,132507057873052),(1301,96717644530288698296016921),(1302,1720444885033402430),(1303,14020097521898660306997),(1305,1711466822836650043),(1306,76171182144862936817508547),(1307,15033630841),(1308,14295793821),(1309,9298167939327208292548),(1310,72542633564371649588830312),(1311,123159933067357),(1312,13909417057456738754619),(1313,131957099831405),(1319,1482806),(1320,113945870734172119932272669),(1322,122609439637699),(1326,17046675579),(1329,14020088513049399926813),(1330,1085498367852232860),(1331,8892402629444485013660),(1332,1245305),(1334,139653010899039),(1335,14094177263506634293307),(1336,959373384130699413),(1337,105565599555647),(1338,864790095776915513),(1339,15034171487),(1342,1835093),(1343,1835220),(1344,6936804533563641110676),(1346,1245281),(1348,572015983461122130),(1349,11437553315291949621270),(1350,96718234826099056934559785),(1351,1445725306756800571),(1352,14228717665),(1354,1711436583985127484),(1356,96718530190178667869995049),(1357,1396146674501804054),(1361,213860716535842),(1363,128657827389637),(1364,14765694997),(1366,1058466873409659034),(1367,126452360945775),(1368,2804103279580172009500),(1370,71032693923598063117959320),(1371,756688303973269527),(1374,131957099847791),(1375,75264229323048209081565344),(1376,1589431),(1378,11437274093764252966934),(1380,8634076146023695663258),(1382,2031840),(1383,4132561623149539852316),(1385,72544109475046431921832072),(1386,29017651170518961221894172),(1387,1270064574820999191),(1388,120960977592474),(1389,4612235516962132426834),(1390,94001066862531317574090846),(1393,136902688047273),(1394,14020939695025891532845),(1396,67706930276891641863372936),(1399,113945427755606422961070112),(1400,990909029164490907),(1401,98966449619093),(1402,130857454583910),(1404,120960977551519),(1406,131407411994782),(1407,11437553315291949621273),(1408,138554573168797),(1410,92367097372725),(1412,1387212592837468180),(1413,1720444882952659003),(1414,1638497),(1416,1004406083547381919),(1417,14020097521897586565173),(1419,1062978720179380399),(1420,1720506457818644542),(1421,7464813133368156222544847806677065),(1422,4501550546721224409144),(1425,37783433354932895703539732),(1426,136904701313193),(1427,1720444884228071486),(1431,9372022455321329320094),(1435,8191345281054807646370),(1440,210015244476478),(1441,8892402629997261094961),(1442,1720444883825385534),(1443,4686036005156035461182),(1444,1720444884832018511),(1445,14020088513048997273629),(1446,1720444884228071515),(1448,1148547113099509926),(1449,1736856),(1450,210015244632155),(1452,995399983804268701),(1454,93700237206988899412795433),(1458,1589429),(1460,1711436585125765173),(1462,23576045938032805247467550),(1463,8560325192478562525320),(1464,70126220726137000102748296),(1465,120960574726297),(1468,11363757335096391540756),(1469,11806407135271785529389),(1471,136904768413849),(1472,52177918776150750412983120787467886610),(1474,14020088513048594620445),(1478,11806407135271382786080),(1480,878300893853974677),(1481,7859218298442515480729),(1482,100067236446375),(1485,14093884496543895789647),(1486,96718677764131257345040425),(1489,878304192523108507),(1490,1720444884228071521),(1492,11363757335096324431908),(1493,11437553315291949621286),(1494,1044948926493917320),(1496,1080994766009639021),(1506,864793395117137981),(1509,864788446912536744),(1510,38388006945223346661892151),(1511,873787398823288983),(1513,864779649745617045),(1517,123710025146564),(1520,986405430141468826),(1521,123709890928812),(1522,8560329690579020873890),(1525,1139541563380416668),(1529,103915929772194),(1533,121510733455532),(1536,136902688039081),(1539,1148547113099706558),(1543,29017651170518961557438492),(1544,8855274923878597517424),(1548,15034122392),(1551,17047486559),(1554,139654890078331),(1555,15705358435),(1556,4685954937063872380966),(1565,17114792177),(1566,126035018195834416413818922),(1572,122608030015637),(1573,1144037463138140328),(1586,138551888117884),(1587,105565196886077),(1589,986394983572717723),(1592,14020606488581078204476),(1595,70730278001244872233148578),(1596,15704514683),(1597,8633941019887630368831),(1598,1638552),(1599,113263121064133),(1602,959373385405841557),(1603,990909029030469794),(1604,100067638714425),(1605,9371765743541136859193),(1614,7261696920056801952941164018335840),(1616,4868367632043137927903439725592774),(1617,111225787599531549674766384),(1618,1148544911861473449),(1622,8670969634721742938274),(1627,1062978718233223341),(1649,17114800340),(1650,1720477324451766382),(1651,1720514708115996782),(1653,8117553790714981597333),(1658,1080966177231274111),(1660,113811936993429),(1662,1144046259231162536),(1665,115461271264321231934931038),(1667,13872816333525359730792),(1672,1835081),(1673,1835208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6c0d88a63051d 0x9343cb87a707ea 0x192408487951272 0x6c60b8821f10a2) (w 0x38c14881910fa5 0x6c4449821f10a2 0x12844f483bc81c7 0x26f429c84e9072e)) (q (w 0xdbc10486390ba2 0x12ac25b80c5110e 0x309c2d682f30cca 0x192410f885102e2) (w 0x1e743b587970f4e 0x10e4084879f0d9e 0x219452181b11126 0x157c32e80cd04e2))) (q (q (w 0x2d0a062c0c301c6 0x39c516836d0ba2 0x3141bf8155065e 0x38c3f780cd0abe) (w 0x30c61385ad0cba 0x192410f885102e2 0x1e5449c879d0ed6 0x10e4084879f0d9e)) (q (w 0x219452181b11126 0x2d2c0aa40c584e2 0xdfc44387ef062a 0x3142aa80410afa) (w 0x1e543d3876b1272 0x192408487970f3a 0x5c40618c271486 0x214431f827110ca)))) (q (q (q (w 0x1a5452140c3843e 0x30e46780c31156 0x30c45383e11485 0x3140ab87d2818b) (w 0x2b6a061c0c3114e 0x12bc22581850b1e 0x336259894a818b 0x1b5a071c5db0bb1)) (q (w 0x1a4445540e7896e 0x177427b89bc8213 0x8f40f541558ca6 0x1fe20abc6731682) (w 0xeca0b8c0590002 0x4c20c8c4eb09de 0xe0c37341b192e6 0x1fa131c3150dbe))) (q (q (w 0x222203fc2af013a 0x118a04ec88b0baa 0xad43234271872a 0xa162d78a0084f3) (w 0xa3e45486890891 0x221c53b80c51145 0x1124021828f0752 0x224c147865d0696)) (q (w 0x20ea062cabd0212 0x13d40da41098cb2 0x19447b821a851f 0x62210dc46108ba) (w 0x29fa0c4c88f029a 0x15428e42a38d56 0xd2424b42b99156 0x12cc2ad838d0c42))))) (q (q (q (q (w 0x22843f781ab02e6 0x22a45c2821d110e 0x1eec3d387430f12 0x229455786750f6e) (w 0x15442888770572 0xa8c0c483ad1156 0xe645a941738a2a 0x27820b9ca7f02e6)) (q (w 0xe3a0c4c4c90162 0x87623084630636 0xa8e57c805f0941 0xae659b8aa7094d) (w 0x118a15fc2df0641 0x2ac2179c3871722 0x91c1258281024e 0x2a4249867a8503))) (q (q (w 0x1cec01285df1272 0x30444cd8a8d027a 0xc9c12182c102ea 0x49c0a08b13017e) (w 0x9409787568637 0x16406684570152 0x1bd418d82450506 0x1b4c38487170dde)) (q (w 0xa0401c86db0dae 0x2b94390864f05ca 0x2fc51783ed0d62 0x2c4c398832706c6) (w 0x125426340cd8f4e 0x193c00187570a2a 0xd8c05f8a2f07da 0x1e9c5898731064e)))) (q (q (q (w 0x16e42c580c28503 0xfb457286db0ef2 0xc9c1b180bf145e 0x18643d38b130e62) (w 0x1aac42880cd819a 0x9e415b80ce8507 0x2b0441183310756 0x20dc4438c71099a)) (q (w 0x16b412182c11126 0xb9433284ab16d2 0x68215bc7a70c9e 0x1cac12f815902b6) (w 0xcc43dc8ad70d62 0xb044118ce513d6 0x3004586415985ca 0xc37a871102b2))) (q (q (w 0xefc50882f5088e 0x20dc39888a1114a 0x19cc33284c10582 0xadc3d3864f05ca) (w 0x56606688511126 0xe420adc0250151 0x3361418159019a 0x33412041599156)) (q (w 0x714483810c8343 0x224c213888684bf 0x1e9c0d086910507 0x284163415982b2) (w 0x114409389748143 0x163405041a1892a 0xa0a050c7310a62 0x1a54141c0430f4e)))))) (q (q (q (q (q (w 0x14cc2d980a0856f 0x6843ab40a18c9e 0x1cc432782e50142 0x199425b822707da) (w 0x1e9c32782e516d2 0x89e34c82828143 0x1d5a18dc159114d 0x120c18d432184be)) (q (w 0x25d40f4813c8693 0xd8632782e5058a 0x4344288aef0f41 0xd8424a87570112) (w 0x91c3988a1102e2 0x1c5c38486c70de2 0x145422a8ad50db6 0x2da41f6892f038a))) (q (q (w 0xa0c18d887905c6 0xb9411386650e42 0x16e2044c7a70c9e 0x115456a80890142) (w 0x71400d877b0a2a 0xb8c5b483ed125e 0x21e432782e50cca 0x1e9c14182270636)) (q (w 0x2a5443e401b8e42 0x4f435840899116 0x1212012c025064a 0x940548a950692) (w 0x22450883610072 0x1bc438b801b02ca 0x71436386db0df6 0x21e4497824705c6)))) (q (q (q (w 0x2da433283ed0636 0x197402182b7044e 0x1c843d3864f05ca 0x684190401b8e62) (w 0x12dc5b483ed0e62 0x1e9c32782e50cca 0x92c1458170804b 0x1c5c0148025048a)) (q (w 0x1b1c36d86d70de2 0x2a5425b83cd1106 0x284439887210922 0x19945b483ed05ea) (w 0xb940ac801b0c32 0x4ba044c7a70c9e 0x286358836302b6 0xccc19a812f03cd))) (q (q (w 0x322c2668ac0825f 0x28409787e51122 0x5c422b80510eae 0x1b6c37d86f10e2e) (w 0x92c14580c70d8e 0x1c8412182c1048a 0x16b417a8a110e62 0x19942558b6907da)) (q (w 0xb9400d865d0c32 0x28209ec7a70c9e 0x1443ab80a901d6 0x19945b4873108ae) (w 0x1e9c32785e105ca 0x3ae0938b808143 0x91c14481410002 0x1c4438483610142))))) (q (q (q (q (w 0x17840f986db0dea 0xbd450887310e42 0x193c172866507da 0x56e09e87a716d2) (w 0x5041b0803f01d5 0x1bec38487170eae 0x1cc436386db04be 0x19941f682f51422)) (q (w 0x1e9c5b4864f05ca 0xd840938610807f 0x3ae01f80bf12ea 0x4f40ad88830052) (w 0xb9450886650e62 0x6c30c864f05ea 0xb120a0c0890f4e 0x1440508757025e))) (q (q (w 0xa401f824b08ae 0x19945b487310e42 0x1784463808905ca 0x7cc38886f50c9e) (w 0x50400d861910fe 0x3aa01fc7a702b2 0x199417a8a110e62 0x4f43d3864f05ca)) (q (w 0x145456a40518636 0x5d4144828705c6 0x1c84121831b00a2 0x19945b483ed05ea) (w 0x1e9c32782e50036 0x22aa028c03f08aa 0x1c243ab810d0052 0x1b6c38b8361092a)))) (q (q (q (w 0x19945b483ed096e 0x1864508864f05ea 0x1cc43d382e50036 0xa2c453402980a2) (w 0x1bc438b81710113 0x91412586c70db6 0x115402884b70052 0x284417a83ed007e)) (q (w 0x193c1728b690cca 0x56439887210f4e 0x16201fc8a50053 0x1bc438b812f152a) (w 0x14b436280050df6 0xb1c45080390a5e 0x6f457287ef07a6 0x22ac56782891912))) (q (q (w 0x5643988243114e 0xfc12280290036 0x92c33280c707da 0x30c2c5872105ca) (w 0x193c3ab87a716d2 0xb9412281590112 0x125405440058e42 0x2b9445582c7066a)) (q (w 0x1bc437a86c7037a 0xfb400d87310dd6 0x193c172866516d2 0x22402c40518f4e) (w 0x1422b803b00a2 0x1994063824502b2 0xb9412587a70c9e 0x163435840058e42))))))) (q (q (q (q (q (q (w 0x1cc432787570c1e 0x2b5201dc7a716d2 0x940734051892a 0x193c172866507da) (w 0x143d38b69038a 0xec22b8050804b 0xd8c12382e3159e 0x1cc4390860f0512)) (q (w 0xb9433283ed0052 0x1e9c5b481c50c9e 0x9456a403b800a 0x1454390824708ae) (w 0xfb412f8757038a 0x1e9c172866516d2 0x146171864f000a 0x2ac2044c6ad007d))) (q (q (w 0x193c172866507da 0x143d38b69038a 0xb1c19a80a88143 0x28400081270586) (w 0xc0ba8001804a 0x1cc436386fb0112 0x19941f68005038a 0x1e9c5b4864f05ca)) (q (w 0x13043568892804b 0xb94332803f004a 0x16e2012c7a70c9e 0xa0201fc1c50b1a) (w 0x1d5c55180a102ea 0x1b4c3bc875d007e 0x49c05f86db0d8e 0x216419386b106c6)))) (q (q (q (w 0x140e280290e62 0x193c172866507da 0x1e9c0ac802516d2 0x1b1c37d80008053) (w 0xfb400281c50e62 0x2da432782e50cca 0x29cc16240018f4e 0xb040ba8001017e)) (q (w 0xb9401286650e62 0x142000c7a70c9e 0x275c53a80030076 0x9433287210486) (w 0xa43d3864f05ca 0x600d88ab0002 0xf6c2668cb706b1 0x414484b88007))) (q (q (w 0x6e0f18212800b 0x1172012c38708c5 0x1a7c03f4029870e 0xa4560403b802a) (w 0x66c0b18bf28053 0x26201fc3730332 0x45c5b2822f04d2 0x19c5c9800f0556)) (q (w 0xf9c05e8ace80a3 0x199424b8499038e 0x22632684af1406 0x965b280670049) (w 0x26f445540998e26 0x2a61f4842c8143 0x22a205ec577030d 0x208c42887ef04c2))))) (q (q (q (q (w 0x31e25580bf9012 0x22a2073c191109d 0x792075c8a50d36 0x49e13681c30e56) (w 0x1e12097c44b1009 0x16c4369413d987a 0xbec18e41418b66 0x2c441e7890d01ae)) (q (w 0x2fec0d98af908ca 0x19820adc00b005a 0x6a418341658186 0xf6c57c8be117f6) (w 0x5c61a0890b0162 0x87c453855f0d79 0x10ec17981fb1152 0x309435780410c72))) (q (q (w 0x6c463240418086 0x1aa415982f31126 0x10c1ad8041056a 0x1b2020c26b005e) (w 0x2820c3cabf0d52 0x2e4415888a70ad2 0xe841bd85d108c6 0x9ac612854f0a9a)) (q (w 0x6460b288a88143 0x61c35783170141 0x40c274802d0082 0x10607c83750086) (w 0x2e5415980e11135 0x73c0e483750082 0x135426882f9060e 0x62425584d317f6)))) (q (q (q (w 0xd04058802d0462 0x242c0b8823701f2 0x28615c845c8083 0x242c00580b10082) (w 0x23c231404182e2 0x8dc08383750092 0xbc25489d105f2 0xc1c37081c902e2)) (q (w 0x2c402084a309a2 0x454059408f8682 0x8c40b88041011e 0x106485800b0162) (w 0x2c42047c1891599 0x2fec0d48cb703b6 0x242c3e683db15f2 0x1142b68be48167))) (q (q (w 0x10c455830b0c6e 0x259400c880681c3 0x134070809701ce 0x24e406188ab08c6) (w 0x10c61281650f4a 0x12ac4e882371152 0xbc25184a900ba 0x1040c4890b0016)) (q (w 0x17605880b3011e 0x8ec0b7856d1285 0x309418580450c6e 0x64204bc0431156) (w 0x1e9c0508c250956 0x13a411b80970f6e 0xb4021808f00ba 0x242c00581890162)))))) (q (q (q (q (q (w 0x19c2020c0b30082 0x32c0ad890d0b8a 0x128c15c83cf046e 0x1974269808d15f2) (w 0x242c00580b10082 0x2b52020c2310166 0x7844c3405d8192 0x175c3c4876b0c3e)) (q (w 0x7a409e8ca2811f 0x23c3dd8b2703c6 0x23e29586510bae 0x81a04bc4fd0dbd) (w 0x6ec1b38179075e 0xd5430f861d0a36 0x1dbc3c48987140e 0xf9420387690f4e))) (q (q (w 0x170c3dc87b70f76 0x19dc5a3898f127a 0x23c29586510bae 0x6ec1aa40a18aae) (w 0x1e9c3b78213140e 0x1ecc19787b702f2 0x1c7433a89bd1852 0x1d2c3a780970dbe)) (q (w 0x155c04786510bae 0x146c21640978142 0x19841ae861d07ca 0x1eec3d3876f0f12) (w 0x1b02059c5570f6e 0x198406481bb07ca 0x5e40ae40cb940e 0x190c30f82570256)))) (q (q (q (w 0x1da43668789130e 0xd5406587ab0f5a 0x23ac32885d706ba 0x28407886e30e1a) (w 0x2a2047c557011e 0x1e14330861d0a32 0x23c3b9876f0f5a 0x175c04b80b3132e)) (q (w 0xd7204bc6510aae 0x1da43b78539080e 0x101433a87b90f6e 0x28629586510bae) (w 0x1eec3b487891635 0x2c6a054c5570f72 0x1dc43b787690f0a 0x25c0548997011e))) (q (q (w 0x155c050852b0bae 0x25e03280dc811f 0x462050c04314ed 0x2a63e8882100e6) (w 0x4e0568c010025 0x2b60188b95037d 0x19bc059c2ab1501 0x1f2a065c06709c6)) (q (w 0x2bfa06ec47d08f2 0x2f3c04a40e18e56 0xe044854095822e 0x4e11c801281e3) (w 0x17a07cc5dd11d5 0x10bc1e2405f95b2 0x7440cc41158716 0x263410a4119832e))))) (q (q (q (q (w 0x2eb41c3811902c2 0x3c14f81150046 0x16e158805a822b 0x27208cc23d14e1) (w 0x22ac56081df02ae 0x1ac32187951272 0x2760078b7080d7 0x202446888ab02fe)) (q (w 0x260c41d806b0aaa 0x29c40ea81d90232 0x18fc53485cb0772 0x233c35086a50d16) (w 0x29a2035c38707f6 0x117403588f700ca 0x19c2035c8cf09ba 0x1d2208cc8cf09ba))) (q (q (w 0x16a035c11900d6 0xa9c0ce405b80ca 0x2044c587e88233 0x2860508c1e8103) (w 0xaa2095c69d1151 0x269c0b2413d93ea 0x2ec0534157818a 0x26c3d8415b8072)) (q (w 0x5764a881728137 0x8dc259865d017d 0x1a9c0ae814d110e 0x1a44455865d08aa) (w 0x29f4355813d14fa 0x5863558a7c827b 0x1a4445584d710a1 0x4244fa87d314fa)))) (q (q (q (w 0x1a4409e81611076 0x1a440ae880914fa 0x1a9c32e845514fa 0x96a084c47314fa) (w 0xd7c5094037806e 0x5760848876827b 0x49a045caa90115 0x22ac19588870896)) (q (w 0x49c264808a824f 0x49e34888ab0117 0xc4c430823719d5 0x5643db41618992) (w 0x8dc324883b0446 0x49c41181610a3a 0x57435386911156 0x21c1df8676824f))) (q (q (w 0x27d441187d30656 0x192435381271802 0x21e34888ab05de 0x22ac043817f07e1) (w 0x22c41140878d22 0x1a44455815d010e 0x21e42888a10d4e 0x12e08a804b0065)) (q (w 0xdba045c10f06dd 0xa32072c36901ca 0xbbc09c41278af6 0x29c404a41398ca6) (w 0x14c0b1803302b3 0x18e2029c00f032a 0x30c47741618bde 0x5be15286b882c7)))))))) (q (q (q (q (q (q (q (w 0x7ca025c57d0095 0x321a0b8c7610dbe 0xc1405941739292 0x53a059c0670a6e) (w 0xe3a0a7c2ef02ee 0x7c03284670436 0x16940d484e282ef 0xbb412341798cd6)) (q (w 0x1e240408892830f 0x57445441898f76 0x28bc4044191876e 0x6565aa87b70f4e) (w 0x65e25784ed02ad 0x198c40382ef109d 0x194c0cb419b9406 0x1fba0cbc8931156))) (q (q (w 0x3ae07588a10ab6 0x242a009c1ed0025 0x20220cecbfb067e 0x6743e741a1810e) (w 0x1040218237165e 0x12a44948516833b 0xcec55683d917f6 0x2414597419d833a)) (q (w 0x16b40c1839c8363 0xb442d585a90ba2 0xcec0ce888707ae 0xd0c455869f1152) (w 0x12f442841839216 0x2d020ddc64d0367 0x6ec09784f5061a 0x6f61e388870c9a)))) (q (q (q (w 0x117423184ab009a 0xdf41eb891f1156 0x67418f82371046 0x22a448581830462) (w 0x10f4294819a837f 0x12ac22e83870712 0x77c3db87a7168e 0x3dc08283511156)) (q (w 0x6c42d68625005e 0x6fc2d585a90ba2 0xc7c11b88a90c9a 0x60c118819d110e) (w 0x147a082c90b05a2 0x25c06740f781ee 0x19e43dc872b142a 0x1a2445582370ca6))) (q (q (w 0xf1c2258496819f 0x33c255866b0b52 0x19e43db874301ee 0x1a2453688ab0ca6) (w 0x221c18f81050d3a 0xb240c18231033a 0x118a067c2d305a2 0x242c5f5806f146a)) (q (w 0x33c2308b590046 0xff41f985a680df 0x1be230806f01ef 0x22ac0dd80af0379) (w 0x8c434885ab0d56 0x169447b88a909ca 0x208c2558b5901ee 0x13444380cf046e))))) (q (q (q (q (w 0xdf422e406f80de 0x1bc48585ab015f 0xb5c56c406f83fe 0x6a40208bfb0066) (w 0x1aa451a40f7835a 0xff41f985a2820b 0x4140c1c45d1476 0x242c07b86ab0d3e)) (q (w 0xdec22e410580de 0x18c42868422833b 0x67435381b18d1e 0x48a06cca6501b2) (w 0x295434388ab0a3a 0x208c45480d9146a 0x8c406780f7046e 0x167c2d681051216))) (q (q (w 0xe1c22040d980de 0x14340ce83810846 0x1a7434481790b82 0x242c07b80d90d36) (w 0x328206cc06f0b3e 0x4ac34d86890a1a 0x14dc0d8419d9152 0xe240ce865d02da)) (q (w 0x3dc0d48381070e 0x364037859f1216 0x6c65e68850833b 0x2f8c45588a90142) (w 0x119434384ab09c6 0x208c0ce837b083a 0x1bc0d480cf046e 0x3642d681051216)))) (q (q (q (w 0x41c069846081b3 0x5e4286821b0092 0x3dc11b869d0d12 0x36401982d7019e) (w 0xe041c48023035a 0x242c037859f0352 0x34c2868106833b 0x12435384610d1e)) (q (w 0x6ec08880968377 0x1a1c0d888aa812f 0x49c00a82010206 0x1a3c28641119046) (w 0x2840888049020e 0x25c2558be301aa 0x8c0ce88a902da 0x8dc1c083870712))) (q (q (w 0x242c06780f70352 0x16b408282d70596 0x6b406c80330b3e 0x2f8c0c1409780de) (w 0xdec03780f70352 0xdec22e890b012e 0x41a06ac90b012e 0x119410d80d30092)) (q (w 0x1a240bc88f70a1a 0x25c1bd80d50d3a 0x6b411b80d90066 0xb5c48580cf01ee) (w 0x28e4011404980de 0x1242d188e507a2 0x126037890b0352 0x1be00e8b590725)))))) (q (q (q (q (q (w 0x25e485837d196d 0x11841c38be31a25 0x34e485801d1472 0x35621084150a51) (w 0x19451c838718f9 0x2022069c90b01a6 0x1d14095823116f2 0x364136880881b3)) (q (w 0x8c411b88230e8a 0x223c45584f50da2 0x366443869d0d22 0xe02485d10006) (w 0x19bc27181a905b1 0x3dc48041058436 0x16a449580ae81ef 0x319c0da40af85b2))) (q (q (w 0x1852083c8ab1152 0x41c13c86270a86 0x2022083c41f0ba2 0x12ac08386930366) (w 0x8c1c480f108ba 0x2bc0d481ad0b42 0x41445480a10c9a 0x208c0268b910006)) (q (w 0x221c0698231046e 0x33c024890b01ee 0x118c1c484e4815f 0x25c01140f188c2) (w 0x34c05784630712 0x35c23040979216 0x114c22e83890046 0x25c2ce82d903b6)))) (q (q (q (w 0x25e02480cf1216 0x1ee43958a850151 0xb5c067806e8153 0xba4656406f812e) (w 0x12640d9812e815f 0x1e9439a8893095e 0x10c443864d0336 0x34e45480a10d6a)) (q (w 0x36465684e90245 0x208c06986911156 0x8f402485d1046e 0x8c44548097013e) (w 0x3cc057800881a7 0x34c13c86ab157e 0x754230804d1722 0x1bc47b8a1d0046))) (q (q (w 0x8f402480cf0712 0x16b404b82cd0462 0x26a4120400988ba 0x22a425580a109ca) (w 0x1bc18980d880df 0x1242e8804d08b6 0x2d6447b83fd0b5a 0x33c04b82d70012)) (q (w 0x26a40e58b46815f 0x1bc34888611156 0x1ba069c8a90956 0x23dc05780d30d56) (w 0x16b40048b5907fa 0x1242e880cf046e 0xa004c09705ae 0x16a41be8463009a))))) (q (q (q (q (w 0xe04b82d70012 0x194c24d86e50ce9 0x139434488ab14da 0x221c02485d10956) (w 0x3dc04f800308ba 0x16a41be83d1078e 0xe04b82d70012 0xdf40018b5915e1)) (q (w 0x33c16b80090b52 0x29fc001c90b012e 0x12611888088013 0x1be40ad8187014d) (w 0xf407483790d86 0x1c8c3a18499092e 0x26843dc87b7025a 0x9b43aa80ab028e))) (q (q (w 0xc43b403d8ca6 0xca451540038212 0x1be4375815b00b2 0x4a41bc86c30d76) (w 0x4aa01cc0bb0072 0x224a001c0090006 0x2643b81090256 0x12b4276803d1011)) (q (w 0x221c22282c10012 0x208c4558231029a 0x1a7c4288877046e 0x2643b81091152) (w 0x22037c6891151 0x2a40ef400999c6 0x1a6c062808d0752 0x8dc34488ab0006)))) (q (q (q (w 0x27e0f6869d012f 0x974053ca850fb5 0x66c3d580ed0e56 0x208c45488870186) (w 0x2a600183a9046e 0x153c1cb80a708dd 0x1cdc05085750896 0x66c05481510f56)) (q (w 0xc1d488870186 0x208c0f6809f1152 0x29e0018045046e 0x2202022c0030089) (w 0xb6016806d02a2 0xdec2a580d50835 0x11740168bd31216 0x3b42ba882308c2))) (q (q (w 0x12ac3dc872b03da 0x1e9c04f88a902ca 0xea402281df0f6e 0xc00486a7018a) (w 0x8dc05386911156 0xb41598b24805b 0x634101402d927e 0x31dc2e384ff06f6)) (q (w 0x1324189823d166e 0x1a9c34e86910006 0x65442840458012 0x31409582310d56) (w 0x1a4445580030d4e 0x224a022c045110e 0x2292036c8a504ee 0x20644989730102))))))) (q (q (q (q (q (q (w 0xa8a04fc59904f1 0x29e14e818d015a 0x11940ee8af300bd 0x8dc020809f014e) (w 0x17e118802d0012 0x20402f8197110d 0x19d425587bb0f12 0x3141d488ab02ae)) (q (w 0x22a405080030b8e 0x219202fc02d008a 0x17c021888700da 0x314022802d12e6) (w 0x2ea202fc8a90006 0x214417780190072 0x1cd440484990c7a 0x1e9439e81850e46))) (q (q (w 0x12bc2fa844b0f56 0x208c16088930336 0xc22a83a9046e 0x11445480a10462) (w 0x55a00cc8870012 0x6434988ab147e 0x22a405080030752 0x12ac63b4019808a)) (q (w 0x55c0088ad305e6 0x64c11e8021003a 0x6402180ff1156 0x22a4050805f0ae6) (w 0xb400480030752 0x242a008c0450462 0x24c40a8854f0742 0x208c3c7857304d6)))) (q (q (q (w 0xc06283a9046e 0x25cc0c440199156 0x1a7c45289f90032 0x22ac33a802d1046) (w 0x23453683a9018a 0x8dc02280030022 0x28fa008c0110d12 0x4434d88a9008a)) (q (w 0x2fc45540198922 0xb411b82790d1e 0x4434d80190ada 0x1144498a850462) (w 0x31ac2888ac88033 0x1a3c11e80ad0066 0x2402080030ada 0x117200ec237005a))) (q (q (w 0x15b400e81f9018e 0x1aa434788ab0d36 0xb41188011008a 0x6444382370012) (w 0x9ac19582ce8013 0xb6c452864710a2 0x13b433a87bf0d9e 0x4ac016869f1126)) (q (w 0x1a6c062808d110e 0x208c34488ab0752 0x2406188a9046e 0x1f8412340118006) (w 0x25c5748851009a 0x1c8c404830305b6 0x224c27686750f72 0x221c09582310d3e))))) (q (q (q (q (w 0xea434d80c5011a 0x8dc41186891156 0x2406188a90c8a 0x442b980150006) (w 0xf44284011805a 0x224c45584ed0896 0x202444384ab0d12 0x4ac046869f0ce2)) (q (w 0x208c16080c31152 0x16b41188003046e 0x21d2004c0110012 0x122008c87d050a) (w 0x1e9c00183a911de 0xa6433b40198f6e 0x19cc00480030752 0x8dc411832b0032))) (q (q (w 0x6400180c28033 0x112c1c288a28033 0xcac34d89df0f6e 0x23444380090256) (w 0xc1d480191152 0x228200cc2371046 0x1fba00cc0190012 0x21943e9890313ea)) (q (w 0x17d411983010ece 0x228c0618893114a 0x2411b8823184e 0x1a244548003018a) (w 0x22ac3488043110e 0x64455868f0032 0x67a00cc0091142 0x44439401d8e4a)))) (q (q (q (w 0xc1d4814d10f6 0x6442840118212 0x4ac35580868043 0x4c2016c0490012) (w 0x191c57188930aaa 0x214415986a90d26 0x6400480030cba 0x2a244554039805a)) (q (w 0x215401680e70d12 0x1a7c225800910a6 0xc04688870032 0xe601c88a90033) (w 0x1a4c45580a102ad 0x22a400183a90042 0x1b0a01ec02d0032 0x1cc36b825d02a6))) (q (q (w 0x9bc227844d0fa6 0x171c3f7863d013e 0xe411b8823184e 0xbd400887b90e56) (w 0x340c3db87a70092 0x8434988ab0142 0xc1d48009005a 0x12bc44380191152)) (q (w 0x286c01e84ab097e 0x340c3db87a70092 0xea400488ab0142 0x22a401086930006) (w 0x3272008c02d0032 0x229400888950d96 0x22ac68187b90ed2 0x8dc00183a90d26)))))) (q (q (q (q (q (w 0x28401080390012 0xe01086a9005a 0x33f2004c1a10255 0x1cfa008c6910006) (w 0x1fbc5ce87d301c2 0x20ec09588ab10a2 0x4414b8823055e 0x6645286910006)) (q (w 0x22841b483bf151d 0xb7c19387ef0422 0x2144001883b114a 0x1a4445580190f1e) (w 0x9d452740198256 0x4400c88510fde 0x208c1178cf48023 0xc34888ab04ea))) (q (q (w 0xc4a00cc8510fde 0x8643084c919d6 0xb3a008c0030022 0xc9c5a087bf0d9e) (w 0x22ac008888705be 0xc41d812b0d22 0x4642888a50032 0x1cac06689170f85)) (q (w 0x221c5a087b90f6e 0x2ad44f080bc8033 0x2184264804715e6 0x7ac135801903da) (w 0x4c59281ed1046 0x4ac001883b0012 0x2600886911156 0x8bc23084ab047d)))) (q (q (q (w 0x147424087d300ce 0x214416f895110ca 0x22ac0088009127e 0xc41d812b0d22) (w 0xc00489510042 0x2adc54540098022 0xc41d882316ba 0x2635380088023)) (q (w 0x26004815d0255 0x9401d40139126 0x860018c4a8033 0x4a016c0010f6d) (w 0x7b416a4039950a 0xa5201dc039045e 0x2460c803b0012 0x64238403b8076))) (q (q (w 0x1ad200cc0090026 0x9944a5403d8012 0x15c07a80551096 0x279c3db87a7007a) (w 0x6445481090142 0x195400482af0076 0x8bc001883b1156 0xf600488628033)) (q (w 0x10615780090699 0x2a44022c0cb16e5 0x4c00c89f50082 0x10658680128033) (w 0x872023cce30031 0x540c782530632 0x191c0338689004a 0xabc00c804700fe))))) (q (q (q (q (w 0x4200cc0090006 0x267c008404795ba 0x7ac0e980468023 0x20ec32788ab0006) (w 0x11e00480a10006 0x86423e89db0f91 0xc41d872b0782 0x12bc47e88230026)) (q (w 0x22a40238043110e 0x277a023c0130006 0x22ac0f586550022 0xc41d869b0d12) (w 0x25440e9803b0012 0x254402380190082 0x8bc01d80410032 0x31407589a28023))) (q (q (w 0x11c613865d0d36 0xec48a872d0ed6 0x24440e988230022 0x8bc4a887ef0006) (w 0x4c06e803b1142 0x2d9406d80f08023 0x540c7804504a6 0x1fc32380670382)) (q (w 0xf400882af0012 0x9423880128033 0x84008c0110032 0xa8200cc0090d1e) (w 0xb453740218012 0xc41d80a1103a 0x8400880130012 0x1a3c4558019024e)))) (q (q (q (w 0x28ca00cc69b1152 0x22a45e284af0136 0x221c02083090d12 0x24001883b0086) (w 0x8600c80110026 0x20ec0048011050d 0x86010802d8006 0x1b5a01dc0111011)) (q (w 0x1afc0718429041e 0x18f4296852f0d86 0x126405180a50076 0x196c2aa844b0962) (w 0x1cd43d687890f56 0xc41d894b0f4a 0x644528013095e 0x228445480090142))) (q (q (w 0xb402188870d12 0x8401c8b7f10a2 0x8460080408043 0x1cf4000806e8043) (w 0x1fba01cc0031076 0x208c16e80390f1a 0xc41d8021114a 0x214400888090032)) (q (w 0x27d45864011805a 0x4400483010fa6 0x9462540098026 0x1a4c28a80030afe) (w 0x2a14432800904f2 0xc1ce80088007 0x243558d110322 0x10c52e88a88007))))))))) (q (q (q (q (q (q (q (q (w 0x221c32688a88013 0x5bc60340098012 0xc45340118006 0x4a00cca690027) (w 0xc3d74021919e 0xe62be8204805b 0x152a01dc0031875 0x157c683403d827a)) (q (w 0x32141388c868083 0x11600188d08087 0x1aca023c0030b11 0xc41540498006) (w 0x15e00182bc80ab 0x47a02fc0030349 0xc09d406d8006 0xe00181a680df))) (q (q (w 0x152039c6550cf1 0x3224009405591ae 0x20601d88aa80ff 0x1e2043c1c50219) (w 0x194c18a40798aee 0x25e32782be811b 0x8d204dca3d0025 0x1944131409f8c9a)) (q (w 0xfe1b8803e8143 0x28e32e800912f9 0x221a052c3db110d 0x132444340a787b2) (w 0x2ae26788868153 0x221a056c4ff110d 0x2c444340af8a06 0x2ee26a88868163)))) (q (q (q (w 0x221a05fc3d5110d 0x128c44340c598d6 0x32e2508886818f 0xf72066c4a7110d) (w 0x16bc04740cf8922 0x6e00d8216811f 0x2ae08d80ab0a51 0x18e453880951249)) (q (w 0x89402981d90286 0xe8c00784390296 0xfac310405386ee 0x11b400840d38c3e) (w 0x274467c80c681ab 0x312406640d7954e 0x7a400e40d98196 0xf0c20f8b6e803b))) (q (q (w 0x37606280c681b7 0xc4219839f00c5 0x32a018c57d0452 0x29c2d14063815a) (w 0x3c2be89f6814f 0x8c01f88f081c3 0x273408181010672 0x1e40178030807f)) (q (w 0x1e627480ca8063 0x3e2053c601014d 0xfc1ef40e38bbe 0x16c2bb800f023a) (w 0x39e05285a2807f 0x299c493801f019d 0xe1c068400b8016 0xde01b8058803f))))) (q (q (q (q (w 0x4c42882910fa5 0x16600988cf0772 0x33e05b85ff0079 0x20a068c1730045) (w 0xcac593408380ce 0x194c27a863681d3 0x18e05f806281d7 0x2c2c63d8b4d1081)) (q (w 0x215a05fc4f51682 0x2fe05f8855169a 0x1aa076c5d119cd 0x117202cc01300b2) (w 0x31a06bc0d901ae 0x93a06cc0cd154e 0x8202cc059069e 0x16602c8067069e))) (q (q (w 0x1d2206bc0d708c1 0x138400980190106 0x279a02cc059061e 0x31e431b4083855a) (w 0x117414e80cb09d2 0x24e445584dd01d6 0x1fc03786430f2a 0x29c41a740eb80b2)) (q (w 0x3c626e821b047a 0x2d04079c2e10195 0x7ac15689e709d2 0x3ac00c84dd01e2) (w 0x1fc32187951272 0x5ea078c06f00b2 0x5dc50a82db1552 0x1bb401b40f589ba)))) (q (q (q (w 0x25fc0bd80c1068a 0x7ac4238ac505ba 0x205442e882f01ea 0x1e7c47d86cf01e2) (w 0x115403786430f2a 0x21402c807f0a2a 0x1a8400980eb0032 0x254c486806a806f)) (q (w 0xdc03f84dd069e 0x2c24035408580b2 0x1ee43918461009a 0x202404280d7017e) (w 0x1ae02c807f09ba 0x242a042c0591011 0x27400140bf8436 0x27640bd8555008a))) (q (q (w 0x28540eb8a7105b6 0x1340328023070e 0x1641a7895308ba 0x1ac04280bf09ba) (w 0x6402c807f09ba 0x1a8400988ab006e 0xa401640378d16 0x1172016c4dd006e)) (q (w 0xb4467403781b2 0x29400f402d8026 0x24e458c8638803f 0x9144aa871f0412) (w 0x208a02cc32705ba 0x228c45588a501d2 0x5a4023406590a2 0x1ae4508af50aa6)))))) (q (q (q (q (q (w 0xca042c7390c41 0xb4389409d815e 0x1c4c009402d8026 0x2160698084817f) (w 0x2c605880af018d 0x2d52060c62f018d 0x2e9445140c78532 0x6041a340d39126)) (q (w 0x233c352802c81af 0x1e5449c80d2805b 0x46409a812081a7 0x3a634c88ce81b3) (w 0x4a075cbab1045 0x26004802d805a 0x22a2078c02d1151 0xb4004885102c6))) (q (q (w 0x8a415880e081eb 0x2c12018c0350062 0x922070c07f006a 0x8c05583570bf6) (w 0x14c1bb83c50716 0x8e21c8571001e 0x2841c1832d1459 0x3403b4053811a)) (q (w 0x1ab4452400d88de 0x13b4225808880ef 0x1d0c2c580771126 0x30c32187970f4e) (w 0x208a03bc02d1152 0x21441918089846e 0x14366883b00ee 0xb445487ef0c86)))) (q (q (q (w 0x1df4013840a80ef 0x12dc3ba87a5051e 0x112c56785b90416 0x20ea013c00909ea) (w 0x4fc1158059162e 0x58442887ef036e 0xf9c49980a280b3 0x319c02c802707da)) (q (w 0x233c356843910a2 0x15542b4844b09ea 0x16b4061858b00ee 0x2445288a90a6a) (w 0x1ab44674027805a 0x3203bc8a500b3 0x100420788a30016 0x1b4c36a86f300a6))) (q (q (w 0x112c04688a90d82 0x174427a81f10eaa 0x2e016800916aa 0x12640be80b906dd) (w 0x29cc00584b70272 0x112c27a8b410906 0x2432188511152 0xf24205400b805a)) (q (w 0xbac00584b5013e 0x10e40a5844b09ea 0x1cdc39188a50a6a 0x2343d886cf0e6a) (w 0x190c2aa87a51272 0x214451787ab0d9a 0x15a4467802d1152 0x28bc3d586cd0c86))))) (q (q (q (q (w 0x9c03b885118ce 0x2fc45488ab0fde 0xca005c02d1012 0xfc133807d022a) (w 0xac402d83df001e 0xc4534400d817e 0x9e00588a50e92 0x24e407a83d30621)) (q (w 0x243cb87950f4e 0x259c04381368063 0x1c14411832b0986 0xeb42b5876d006a) (w 0xb445481750a6a 0x13d401886430e92 0x319c42888a50896 0x22ac013802d1152))) (q (q (w 0x1ba005c8090016 0x190c5348555001a 0x6bc04e80dc804f 0x17bc05380e7162e) (w 0x18e40498bca8063 0x17bc2d2856f0872 0x15a4002883a807f 0x1fbc054803f0062)) (q (w 0xb445480c30b5a 0x23a2018c02d0092 0x20ec53984f302fa 0xcac0a7403f90a2) (w 0x10e40a5890a8093 0x15542b4803f119e 0x1c8c36686cf0c86 0xc447787ab0f62)))) (q (q (q (w 0x22a445287ef10a2 0x1dc0058809017e 0xda018c02d0012 0x2c449289b9018a) (w 0x15c421c814b0152 0x52c560403787a6 0x14a201fc5710872 0x30a02dc0a90182)) (q (w 0x259c01985ad0372 0x16c27480af015a 0x8c21c803f03d6 0xed45ed403f8ae2) (w 0x2d401b80570332 0x2b401981670442 0x15c4011843900b6 0x2fc05480b1124a))) (q (q (w 0xde05389588047 0x8c01f40578162 0x22a46338749017e 0xc445288cf005a) (w 0x2e455800b00ee 0x83436f82730111 0x1b4c360874d085a 0x62011c0090b6a)) (q (w 0x9cc411833d0536 0x24dc31180e30412 0xb6c360874d085a 0x8c35e8663096a) (w 0x1e240aa83ad0a2a 0x1e5447d89390f3a 0x1e5c3d382f50416 0x8e004883b0c86))))))) (q (q (q (q (q (q (w 0x39425a82510da9 0x6ac31a885118ce 0x82c17a87ef0046 0x1e9c49c86cf01e2) (w 0x5543cb87950f3e 0x202402f817f0c86 0x8e004800b0c32 0x8c2bb800d14d1)) (q (w 0x1c8c367814e801b 0xc44191832b0f7e 0x14d427a80351046 0x3400488511012) (w 0x1af2006c02301e2 0x8e00485b5096a 0x36467800d0e91 0xbdc6078449126d))) (q (q (w 0x11541a58c7102ca 0x1e9c17a8619017e 0x2402f86430f2e 0x242c41d4031805a) (w 0x2e8a01fc61902fe 0x168c2d58b01035a 0x3340578afd0066 0xfc05280630196)) (q (w 0x202428a80a90062 0x2fc006800b0c32 0x190a018c02d01e2 0xc4005805f01a6) (w 0xeec00f890a807f 0xc401f88931076 0x186440480bf02fe 0x1c6200fc00d0016)))) (q (q (q (w 0x177c2ee801b01de 0xbd402e8c708037 0x24dc3cb83e90f4e 0x18641a586430d7a) (w 0x1ea018c02d0012 0xd4032403f8052 0x16e0058619004e 0x5ac29982f50039)) (q (w 0x1e5c3d3876f0b22 0xb0406583c700b6 0xaec27484fd007e 0xd2c0548997164e) (w 0x1124018806d1146 0x3c400f85150c32 0x1154404800b001a 0x760168009017e))) (q (q (w 0x1b343d3802701e9 0x202400e87b90f6e 0x7600f800b0c32 0x208c49b801b0c45) (w 0x198c17b8237181e 0xdc2d686bd11de 0x23ec17a883b0162 0x1e9c00087891272)) (q (w 0x190c3cb879d0f2a 0x3c4005880908aa 0x2a428a801f02ea 0x2400e80bf001a) (w 0x15c0148ce48037 0x1b405485ad0c36 0x214402488228053 0x1eac01380350e46))))) (q (q (q (q (w 0x45b4873d0f2e 0x7c07888090a6a 0x2c30c801b00da 0x2a405880bc8063) (w 0x1edc0144037817e 0xdc41d80010062 0x2fc00e801b00da 0x3c4006800b1012)) (q (w 0x2e45588cf003e 0x15dc05e835101a9 0x1a6407a400d805a 0x190c3cb801b8f4e) (w 0xf2c015401d80be 0x4940af816b0e1e 0x244038825d1536 0x18243058033022e))) (q (q (w 0x5d417e85350ba2 0x59c04a8032803f 0x1e642a683a10746 0x914299801f1372) (w 0x134391863d0ee6 0x1d459187ab0f5a 0x214463380f51046 0x9c225800f006a)) (q (w 0x190c2aa806d14d2 0x7400d87290f2e 0x30c4518695114a 0x22a4005880905fa) (w 0x4200dc02d0012 0x2a642d6831f162e 0x20ec3d386cf0cc6 0x190c00287970f3e)))) (q (q (q (w 0x2294454805f0fde 0x2401688510076 0x54412c8822800b 0x445a8806b063e) (w 0x2ec40068b1711ce 0x23ec331883b0b5a 0x1e5c3ca87a70002 0x17fc01d88090a6a)) (q (w 0xb4454869918ce 0xe840ac400d8012 0x26e42a580bd001e 0x190c2aa806d0032) (w 0x22946338005001a 0x6c01d86990bfe 0x22a40058809017e 0x43a002c8cf005a))) (q (q (w 0x16e400b8b8d0906 0x23ac36f87590dfa 0x1b3c5a4827b049a 0xfb43ca879f1272) (w 0x243d380a3145e 0x36c20b85a28017 0x10e41bb800f0072 0x1042aa81a30032)) (q (w 0x28bc2d6800b0c86 0x1445088090f4e 0x145445488ab0c32 0x162c02c8851119e) (w 0x2a4065400b805a 0x12c0388356801b 0x13d4225831108de 0xbc20e8417001a)))))) (q (q (q (q (q (w 0xddc0078039072e 0x1040d180190872 0x1d4c3cb87b70c86 0x1445080bf0016) (w 0x2402c88cf1156 0xf1c05480788017 0x24e42c880c70b0e 0x3d43d687a50ee6)) (q (w 0xa6461388a30186 0x22ac46780590016 0x228440488a9017e 0xec0168009000a) (w 0x34052890a8017 0x1e5c000883b039a 0x19d4274808f1146 0x22a447087951272))) (q (q (w 0x22ac1df847b1126 0x2401688a1114a 0x2024002800b017e 0x22a008c0e9001b) (w 0x97c027821101ca 0x112c58e824501ae 0x444288c6711de 0x1b1c38088cf0a2a)) (q (w 0xbf4011820b0dae 0x1c8436782f5001a 0x23843cb879f0f4e 0x228400588a5008a) (w 0x2400288a91012 0x243314005805a 0x3600486608017 0x1e8a00bc0090ce9)))) (q (q (q (w 0x2417a401b805a 0x7e00480ee803b 0x26f2011c0090f01 0x2452840278012) (w 0xae016816c8053 0x24f2016c00903dd 0x2435e402f8012 0xce00482ba8063)) (q (w 0x4a004c0090415 0x12d40064035800a 0x246a01bc1410da6 0x4c01080350d5a) (w 0x13f419a8072806b 0xd601a88a48073 0x14fc29c812d16d9 0x62c01c803308d2))) (q (q (w 0x43b387b7002e 0x9542eb85571076 0x14144803500fe 0x1fc11b82ff0003) (w 0x1a644554017800a 0x64678001007f 0x21417d82090535 0x11bc1cb839b06a6)) (q (w 0x3c00e800900e2 0x1cdc3d3878907be 0x1ee43db87bb10ca 0x2d5427a844b08fe) (w 0x233c28a80bf0fa6 0x42eb807f067a 0x14582828b002e 0x233c01f80350aae))))) (q (q (q (q (w 0x607888a11012 0x280c00684b310e9 0x407087488013 0x600988090022) (w 0x4c000891b0009 0x20bc11688468003 0x342002c8c310e2 0x40a4814517c6)) (q (w 0x2a45b98018801f 0xefa008c001119e 0x233c27a80270d5a 0x11200bc8ab1142) (w 0x4446780170d5a 0xc9c01440178e26 0x2dec1f68ace803b 0x24e43678411168a))) (q (q (w 0x1e543cf801d0f4e 0xbc32180970f2e 0x840288876803b 0x157c07d84750032) (w 0x214441d8a73003a 0x22ac00080171142 0x6601d801781e2 0x200bc0e9002d)) (q (w 0x8604d801d845e 0x3c400c8017008a 0x6649c8b40802f 0x9e53480990001) (w 0x1e5447d80eb1075 0x18a2001c0030c86 0x7c01140298f4e 0x2d9200fc331005a)))) (q (q (q (w 0x1182011c00101ce 0x8c50e80690176 0x5c42f80010bde 0x3b4011402d804e) (w 0x1bc32187951272 0x7417e802d004e 0x7e00f88288047 0x7c019817110ed)) (q (w 0x22ac47d89390072 0x184017c01d1076 0x1e542c580170a6a 0x190c3cb87a70046) (w 0xbf4016802700de 0x54400140338002 0x174400d88e70aa2 0x162c29a801f0c3a))) (q (q (w 0x23ec49c879d0f12 0x32460780470f2a 0x20ec173805d07c6 0x74467851508aa) (w 0x34019800b002e 0x1e5c3d380230b5a 0xb4013806f0c86 0x21c424787de8007)) (q (w 0x2c16d80d90006 0x1e5c3d380230b5a 0xb4013806f0c86 0xbc000803305fa) (w 0x1e9c2c580170a6a 0x1bc32187950f2e 0xe17e802d004e 0x3ca002c00510b9)))))))) (q (q (q (q (q (w 0x74002808309d2 0x1fd4255871305fa 0x1e543d389390006 0xb403786430f2e) (w 0x290400f4003804e 0x5c29a88ab1076 0x23ec49c80030b16 0x16403786430f2a)) (q (w 0x462002c01d004e 0x239c65280fd066e 0x1a6405b85a5049e 0x9c03080050bfe) (w 0x9c42f8001002e 0xac089801a801b 0x142ff80cf007a 0x9c0068047002e))) (q (q (w 0x16b4004401b80b2 0x6c0028699019e 0x1e5c3d3800d008e 0x9c02c806f0c86) (w 0x2dca002c003002e 0x159463e8583138e 0x2040f580190f4a 0xec013801707a6)) (q (w 0x7ac00c40098002 0x15a43218795003a 0xec01380030012 0x217c01d88ab000a) (w 0x140104003804e 0xe013800300de 0x20c402982f1006d 0x10442b24005908e)))) (q (q (q (w 0x24e400589dd000a 0x1e5c3ca84b70f4e 0x30c01386430062 0x1600880590006) (w 0x15412c815103ed 0x14dc117822503d6 0x1cac0998067001e 0x10443d588cf18fa)) (q (w 0x15542b4883b10a2 0xc0618027000a 0xa2002c00100b2 0x1442f40098186) (w 0x7403d4005804e 0x1bc32187951272 0x160028003004e 0x30c34c827d0061))) (q (q (w 0x1bc00282fd0006 0x2372005c02700b2 0x7d42a58c7d18fe 0x15c42fb80270086) (w 0x400b800503fa 0x190c0048796800b 0x217a001c00b0006 0xa002c027000a)) (q (w 0x1600280270ad2 0x14013806f0005 0xa4c3f7400381e2 0x1c46c40058fa6) (w 0x2004ca370002 0x24001827f0166 0x1c06f4009803a 0x74001827f10ee))))) (q (q (w 0x2003c0010012 0x4744d64009804a 0x2400a88cf0002 0x14003800304d6) (w 0x1638980070006 0xc002801d0215 0x980010462 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),Z1958,Z2844⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4121,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1386,(R u44 (R u43 Z2232 43) 44),(R u128 Z3245 128)⟩,⟨(R u71 Z729 71),Z1516,Z2411,Z3472⟩,⟨Z978,(R (R Z1687 u105 105) u113 113),(R Z2694 u114 114),Z3824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4069,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R u71 Z2004 71),(R Z2884 u64 64)⟩,⟨⟨Z590,(R (R Z4147 u50 50) u114 114),Z590,Z590⟩,Z1410,(R (R Z2323 u105 105) u125 125),(R u128 Z3304 128)⟩,⟨(R Z787 u72 72),Z1535,(R u128 Z2469 128),Z3564⟩,⟨(R Z1027 u5 5),Z1775,Z2742,Z3866⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4086,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u89 Z1263 89),(R Z2063 u72 72),(R u44 Z3072 44)⟩,⟨⟨(R u6 Z644 6),Z4163,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2345,Z3320⟩,⟨(R (R Z868 u2 2) u50 50),Z1563,(R Z2620 u59 59),Z3619⟩,⟨(R u6 Z1071 6),(R Z1849 u108 108),Z2787,Z4015⟩⟩,⟨⟨⟨Z457,Z4104,Z457,Z457⟩,(R u89 Z1350 89),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z688 7),Z1486,Z2372,Z3384⟩,⟨Z926,Z1586,Z2657,Z3762⟩,⟨(R u7 Z1116 7),(R Z1902 u69 69),Z2817,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4056 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u7 Z1973 7),Z2849⟩,⟨⟨(R u44 Z540 44),Z4135,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1390,(R u44 Z2239 44),(R u128 Z3291 128)⟩,⟨Z739,Z1520,Z2422,Z3495⟩,⟨Z985,Z1724,(R Z2699 u114 114),Z3829⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4073,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,Z2025,Z2892⟩,⟨⟨(R Z602 u5 5),(R (R Z4151 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R (R Z2328 u105 105) u125 125),(R u128 Z3308 128)⟩,⟨(R u1 Z802 1),Z1540,(R Z2483 u108 108),Z3574⟩,⟨Z1039,(R (R Z1797 u67 67) u107 107),(R (R Z2751 u113 113) u125 125),Z3875⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4090,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨(R u6 Z653 6),Z4167,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u89 Z1455 89),Z2356,Z3328⟩,⟨Z882,Z1570,Z2639,Z3663⟩,⟨(R u70 Z1086 70),Z1860,(R Z2801 u114 114),Z4019⟩⟩,⟨⟨⟨Z466,Z4108,Z466,Z466⟩,(R Z1373 u123 123),(R u44 (R u43 Z2175 43) 44),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z697 7),Z1491,Z2382,Z3390⟩,⟨Z933,(R Z1609 u64 64),Z2667,Z3787⟩,⟨(R u7 Z1124 7),(R u6 Z1920 6),Z2823,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4060,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1181,(R u7 Z1978 7),Z2855⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,Z1394,Z2276,(R u128 Z3296 128)⟩,⟨Z766,Z1526,(R Z2431 u107 107),Z3517⟩,⟨Z998,(R (R Z1743 u66 66) u114 114),Z2721,Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4077,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1249 89) 121),Z2042,(R u128 Z2899 128)⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1418,Z2333,(R u128 Z3312 128)⟩,⟨(R u65 Z821 65),Z1547,(R u57 Z2505 57),Z3591⟩,⟨(R Z1051 u69 69),Z1826,Z2761,Z3879⟩⟩,⟨⟨⟨Z431,(R (R Z4095 u50 50) u114 114),Z431,Z431⟩,(R u89 Z1303 89),(R u57 Z2081 57),(R u57 Z3116 57)⟩,⟨(R u70 Z668 70),(R u89 Z1465 89),Z2360,Z3341⟩,⟨Z898,Z1576,(R Z2645 u123 123),Z3710⟩,⟨(R u70 Z1095 70),Z1884,Z2806,Z4024⟩⟩,⟨⟨⟨Z474,Z4112,Z474,Z474⟩,Z1378,(R u44 (R u43 Z2224 43) 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1496,Z2390,Z3417⟩,⟨(R Z947 u67 67),(R u128 Z1626 128),Z2680,Z3805⟩,⟨(R u7 Z1130 7),(R u70 Z1938 70),Z2834,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4064,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1190,(R u71 Z1999 71),Z2859⟩,⟨⟨(R Z577 u108 108),Z4143,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1406,Z2299,(R u128 Z3300 128)⟩,⟨Z777,Z1531,(R u44 Z2440 44),Z3545⟩,⟨Z1002,(R u43 Z1754 43),Z2726,Z3860⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4082,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u89 Z1257 89) 121),Z2054,Z2908⟩,⟨⟨(R u6 Z635 6),Z4159,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1422,Z2340,(R u128 Z3316 128)⟩,⟨(R u89 (R u65 Z835 65) 89),Z1553,(R Z2615 u59 59),Z3613⟩,⟨(R u6 Z1063 6),Z1838,(R Z2776 u50 50),Z3883⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4099,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1344 u25 25) u59 59),(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨(R u70 Z677 70),(R Z1478 u125 125),Z2365,Z3376⟩,⟨Z913,Z1582,Z2653,Z3735⟩,⟨(R u70 Z1102 70),Z1892,Z2812,Z4028⟩⟩,⟨⟨⟨Z501,Z4117,Z501,Z501⟩,Z1382,(R u44 (R u43 Z2228 43) 44),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1509,Z2398,Z3445⟩,⟨Z956,(R u1 Z1659 1),Z2690,Z3816⟩,⟨(R u71 Z1146 71),(R u70 Z1949 70),Z2838,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2845⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4122,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1387,(R u44 (R u43 Z2233 43) 44),(R u128 Z3246 128)⟩,⟨(R u71 Z730 71),Z1517,Z2412,Z3488⟩,⟨Z979,(R (R Z1716 u2 2) u50 50),(R Z2695 u114 114),Z3826⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4070 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1200,Z2005,(R Z2885 u64 64)⟩,⟨⟨Z596,(R (R Z4148 u50 50) u114 114),Z596,Z596⟩,Z1411,(R (R Z2325 u105 105) u125 125),(R u128 Z3305 128)⟩,⟨(R Z789 u72 72),Z1536,(R u128 Z2471 128),Z3566⟩,⟨Z1032,Z1778,(R (R Z2747 u113 113) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4087,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4164,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u25 25),Z2346,Z3321⟩,⟨Z872,Z1564,Z2626,Z3620⟩,⟨(R u6 Z1073 6),(R Z1850 u108 108),Z2788,Z4016⟩⟩,⟨⟨⟨Z459,Z4105,Z459,Z459⟩,Z1353,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u7 Z691 7),Z1487,Z2374,Z3385⟩,⟨Z928,Z1587,Z2664,Z3763⟩,⟨(R u7 Z1118 7),Z1905,Z2819,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1168,(R u7 Z1974 7),Z2850⟩,⟨⟨Z554,Z4136,Z554,Z554⟩,Z1391,(R u44 Z2240 44),(R u128 Z3293 128)⟩,⟨Z758,Z1522,Z2424,Z3498⟩,⟨Z990,Z1730,Z2700,Z3830⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4074,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),Z2028,(R u128 Z2893 128)⟩,⟨⟨Z610,(R (R Z4152 u50 50) u114 114),Z610,Z610⟩,Z1415,Z2329,(R u128 Z3309 128)⟩,⟨(R u1 Z804 1),Z1541,(R u57 Z2499 57),Z3575⟩,⟨Z1043,(R (R Z1798 u67 67) u107 107),(R (R Z2752 u113 113) u125 125),Z3876⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4091,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1294 u25 25) u58 58),(R u57 (R u43 Z2076 43) 57),(R u57 Z3110 57)⟩,⟨(R u70 Z661 70),(R u89 Z1459 89),Z2357,Z3331⟩,⟨(R (R Z894 u66 66) u114 114),Z1571,(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u70 Z1089 70),Z1866,(R Z2802 u114 114),Z4020⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4109,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1375,(R u44 (R u43 Z2177 43) 44),(R u128 Z3198 128)⟩,⟨(R u7 Z700 7),Z1492,(R u43 Z2383 43),Z3412⟩,⟨Z937,(R Z1610 u64 64),(R Z2670 u50 50),Z3789⟩,⟨(R u7 Z1126 7),(R u6 Z1921 6),Z2824,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4061,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1184 u8 8),(R u71 Z1991 71),Z2856⟩,⟨⟨Z567,(R (R Z4140 u50 50) u114 114),Z567,Z567⟩,Z1395,Z2280,(R u128 Z3297 128)⟩,⟨Z768,Z1528,(R Z2433 u107 107),Z3519⟩,⟨Z999,(R (R Z1744 u66 66) u114 114),Z2722,Z3854⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4078,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 (R u89 Z1251 89) 121),Z2043,(R u128 Z2900 128)⟩,⟨⟨Z625,Z4156,Z625,Z625⟩,Z1419,Z2335,(R u128 Z3313 128)⟩,⟨(R u65 Z824 65),Z1549,(R u57 Z2506 57),Z3593⟩,⟨(R Z1053 u69 69),Z1828,Z2762,Z3880⟩⟩,⟨⟨⟨Z433,Z4096,Z433,Z433⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨(R u70 Z670 70),(R u89 Z1466 89),Z2361,Z3372⟩,⟨Z900,Z1578,(R (R Z2646 u113 113) u123 123),Z3718⟩,⟨(R u70 Z1097 70),Z1886,Z2807,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4114,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1379,(R u44 (R u43 Z2225 43) 44),Z3211⟩,⟨(R u71 Z714 71),Z1497,Z2392,Z3424⟩,⟨(R Z950 u67 67),(R u128 Z1628 128),Z2681,Z3806⟩,⟨(R u71 Z1139 71),(R u70 Z1940 70),Z2835,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4065,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1191,(R u71 Z2000 71),Z2860⟩,⟨⟨(R Z578 u108 108),Z4144,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1407,Z2300,(R u128 Z3301 128)⟩,⟨Z778,Z1532,(R u44 Z2446 44),Z3546⟩,⟨Z1003,(R u43 Z1763 43),Z2729,Z3861⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4083 u50 50) u114 114),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 (R u89 Z1258 89) 121),(R Z2059 u72 72),(R u57 Z2923 57)⟩,⟨⟨(R u6 Z638 6),Z4160,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1423,Z2341,Z3317⟩,⟨Z845,Z1555,(R Z2616 u59 59),Z3614⟩,⟨(R u6 Z1065 6),Z1841,Z2781,Z3884⟩⟩,⟨⟨⟨Z450,Z4100,Z450,Z450⟩,(R (R Z1345 u25 25) u59 59),Z2161,(R u57 Z3124 57)⟩,⟨(R u70 Z679 70),Z1481,Z2366,Z3378⟩,⟨Z916,Z1583,Z2654,Z3739⟩,⟨(R u70 Z1103 70),Z1895,Z2813,Z4029⟩⟩,⟨⟨⟨Z503,Z4118,Z503,Z503⟩,Z1383,(R u44 (R u43 Z2229 43) 44),(R Z3235 u64 64)⟩,⟨(R u71 Z723 71),Z1510,(R u43 Z2399 43),Z3446⟩,⟨Z962,(R u65 Z1670 65),Z2691,Z3817⟩,⟨(R u71 Z1148 71),(R u70 Z1950 70),Z2839,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4054,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2846⟩,⟨⟨Z527,Z4132,Z527,Z527⟩,Z1388,(R u44 Z2234 44),(R u128 Z3247 128)⟩,⟨(R u71 Z732 71),Z1518,Z2416,Z3489⟩,⟨Z981,Z1720,(R Z2696 u114 114),Z3827⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4071,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1202,Z2011,(R u128 Z2887 128)⟩,⟨⟨Z599,(R (R Z4149 u50 50) u114 114),Z599,Z599⟩,Z1412,(R Z2326 u125 125),(R u128 Z3306 128)⟩,⟨(R u1 Z795 1),Z1537,(R u128 Z2477 128),Z3570⟩,⟨Z1034,Z1784,(R (R Z2748 u113 113) u125 125),Z3873⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4088,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R (R Z1291 u25 25) u58 58),(R u57 Z2070 57),(R u128 Z3096 128)⟩,⟨⟨(R u6 Z648 6),Z4165,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u25 25),Z2348,Z3323⟩,⟨Z873,Z1565,Z2627,Z3633⟩,⟨(R u6 Z1076 6),(R Z1851 u108 108),Z2794,Z4017⟩⟩,⟨⟨⟨Z460,(R (R Z4106 u50 50) u114 114),Z460,Z460⟩,(R u89 Z1359 89),(R (R Z2168 u105 105) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u7 Z694 7),Z1488,Z2379,Z3386⟩,⟨Z929,Z1589,Z2665,Z3784⟩,⟨(R u7 Z1120 7),(R u6 Z1914 6),Z2820,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4058,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1170,(R u7 Z1976 7),Z2853⟩,⟨⟨Z555,Z4137,Z555,Z555⟩,Z1392,(R u44 Z2241 44),(R u128 Z3294 128)⟩,⟨(R Z760 u8 8),Z1523,(R Z2429 u107 107),Z3501⟩,⟨Z992,(R Z1741 u66 66),Z2707,Z3833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4075,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1214 u72 72),(R Z2033 u8 8),(R u128 Z2894 128)⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,Z1416,Z2330,(R u128 Z3310 128)⟩,⟨(R u1 Z808 1),Z1543,(R u57 Z2502 57),Z3577⟩,⟨Z1045,Z1799,Z2753,Z3877⟩⟩,⟨⟨⟨Z421,Z4093,Z421,Z421⟩,(R u89 Z1298 89),(R u57 (R u43 Z2078 43) 57),(R u57 Z3111 57)⟩,⟨(R u70 Z664 70),(R u89 Z1460 89),Z2358,Z3333⟩,⟨(R (R Z895 u66 66) u114 114),Z1573,(R (R Z2642 u113 113) u123 123),Z3690⟩,⟨(R u70 Z1091 70),(R Z1875 u5 5),(R Z2804 u114 114),Z4021⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4110,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1376,(R u43 Z2181 43),(R u128 Z3199 128)⟩,⟨(R u7 Z701 7),Z1493,Z2385,Z3413⟩,⟨Z942,(R Z1612 u64 64),Z2678,Z3794⟩,⟨(R u7 Z1127 7),(R u6 Z1925 6),Z2829,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4062,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1186 u8 8),(R u71 Z1994 71),Z2857⟩,⟨⟨(R Z575 u108 108),Z4141,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1402,Z2283,(R u128 Z3298 128)⟩,⟨Z771,Z1529,Z2435,Z3521⟩,⟨Z1000,(R (R Z1745 u66 66) u114 114),Z2723,Z3858⟩⟩,⟨⟨⟨Z368,Z4079,Z368,Z368⟩,(R u121 (R u89 Z1252 89) 121),Z2048,(R u128 Z2902 128)⟩,⟨⟨(R Z627 u69 69),Z4157,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,Z2337,(R u128 Z3314 128)⟩,⟨(R u89 (R u65 Z826 65) 89),Z1550,Z2594,Z3596⟩,⟨(R Z1056 u69 69),Z1829,Z2767,Z3881⟩⟩,⟨⟨⟨Z437,Z4097,Z437,Z437⟩,Z1322,Z2117,(R u57 Z3118 57)⟩,⟨(R u70 Z674 70),Z1468,Z2362,Z3373⟩,⟨Z905,Z1579,Z2647,Z3719⟩,⟨(R u70 Z1099 70),Z1889,Z2808,Z4026⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4115,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1380,(R u44 (R u43 Z2226 43) 44),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z717 71),Z1499,(R u43 Z2394 43),Z3441⟩,⟨Z951,Z1634,Z2682,Z3810⟩,⟨(R u71 Z1142 71),(R u70 Z1941 70),Z2836,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4066,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R u71 Z2002 71),(R Z2880 u64 64)⟩,⟨⟨(R Z579 u108 108),Z4145,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1408,Z2304,(R u128 Z3302 128)⟩,⟨Z784,Z1533,(R Z2459 u64 64),Z3551⟩,⟨Z1004,(R Z1769 u3 3),Z2730,Z3862⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4084,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u89 Z1260 89) 121),(R Z2060 u72 72),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z641 6),Z4161,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1424,Z2342,Z3318⟩,⟨Z847,Z1561,(R Z2618 u59 59),Z3615⟩,⟨(R u6 Z1067 6),(R Z1846 u108 108),Z2782,Z3885⟩⟩,⟨⟨⟨Z451,Z4101,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3158⟩,⟨Z682,Z1482,Z2367,Z3380⟩,⟨(R Z919 u3 3),Z1584,Z2655,Z3746⟩,⟨Z1105,(R Z1900 u69 69),Z2814,Z4030⟩⟩,⟨⟨⟨Z506,Z4119,Z506,Z506⟩,Z1384,(R u44 (R u43 Z2230 43) 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1512,(R u43 Z2401 43),Z3469⟩,⟨Z964,(R u65 Z1673 65),Z2692,Z3818⟩,⟨(R u71 Z1150 71),(R u70 Z1951 70),Z2841,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R u7 Z1971 7),Z2847⟩,⟨⟨Z528,(R (R Z4133 u50 50) u114 114),Z528,Z528⟩,Z1389,(R u44 Z2237 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z735,Z1519,Z2418,Z3491⟩,⟨Z982,Z1721,(R Z2697 u114 114),Z3828⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4072,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1204,Z2019,(R u128 Z2890 128)⟩,⟨⟨(R Z601 u5 5),(R (R Z4150 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R (R Z2327 u105 105) u125 125),(R u128 Z3307 128)⟩,⟨(R u1 Z798 1),Z1538,(R u128 Z2481 128),Z3572⟩,⟨Z1037,(R (R Z1794 u67 67) u107 107),(R Z2750 u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4089,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),(R u57 Z2072 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4166,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u25 25),Z2351,Z3325⟩,⟨Z876,Z1569,Z2630,Z3651⟩,⟨(R u6 Z1077 6),Z1852,(R Z2800 u114 114),Z4018⟩⟩,⟨⟨⟨Z463,Z4107,Z463,Z463⟩,Z1365,(R (R Z2169 u108 108) u122 122),(R Z3183 u58 58)⟩,⟨(R u7 Z695 7),Z1490,Z2381,Z3388⟩,⟨Z931,Z1598,Z2666,Z3786⟩,⟨(R u7 Z1122 7),(R u6 Z1915 6),Z2821,Z4035⟩⟩⟩,⟨⟨⟨⟨Z187,Z4059,Z187,Z187⟩,Z1178,(R u7 Z1977 7),Z2854⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,Z1393,(R u44 Z2243 44),(R u128 Z3295 128)⟩,⟨(R Z761 u8 8),Z1525,(R Z2430 u107 107),Z3505⟩,⟨Z993,(R (R Z1742 u66 66) u114 114),Z2712,Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4076,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1246 89) 121),Z2038,(R u128 Z2896 128)⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,Z1417,Z2332,(R u128 Z3311 128)⟩,⟨(R u1 Z811 1),Z1544,(R u57 Z2503 57),Z3589⟩,⟨Z1048,(R u44 Z1804 44),Z2755,Z3878⟩⟩,⟨⟨⟨Z424,Z4094,Z424,Z424⟩,(R u89 Z1301 89),(R u57 (R u43 Z2080 43) 57),(R u57 Z3112 57)⟩,⟨(R u70 Z667 70),Z1462,Z2359,Z3339⟩,⟨(R (R Z896 u66 66) u114 114),Z1575,(R (R Z2644 u113 113) u123 123),Z3696⟩,⟨(R u70 Z1093 70),Z1883,(R Z2805 u114 114),Z4023⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4111,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1377,(R (R u43 Z2196 43) u59 59),(R u128 Z3200 128)⟩,⟨(R u7 Z704 7),Z1494,(R u43 Z2388 43),Z3415⟩,⟨(R Z945 u67 67),(R Z1613 u64 64),Z2679,Z3803⟩,⟨(R u7 Z1129 7),(R u70 Z1935 70),Z2833,(R (R Z4041 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4063,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1189 u8 8),(R u71 Z1997 71),Z2858⟩,⟨⟨(R Z576 u108 108),Z4142,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1405,Z2297,(R u128 Z3299 128)⟩,⟨Z772,Z1530,Z2439,Z3524⟩,⟨Z1001,Z1746,Z2724,Z3859⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4081,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u89 Z1255 89) 121),Z2049,(R u128 Z2903 128)⟩,⟨⟨(R Z628 u69 69),Z4158,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2339,(R u128 Z3315 128)⟩,⟨(R u89 (R u65 Z832 65) 89),Z1552,Z2607,Z3610⟩,⟨Z1057,Z1837,Z2768,Z3882⟩⟩,⟨⟨⟨Z440,Z4098,Z440,Z440⟩,Z1327,Z2124,(R u57 Z3122 57)⟩,⟨(R u70 Z676 70),(R u89 Z1471 89),Z2363,Z3375⟩,⟨Z907,Z1581,Z2652,Z3733⟩,⟨(R u70 Z1100 70),Z1890,Z2811,Z4027⟩⟩,⟨⟨⟨(R Z495 u3 3),(R (R Z4116 u50 50) u114 114),(R Z495 u3 3),(R Z495 u3 3)⟩,Z1381,(R u44 (R u43 Z2227 43) 44),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z720 71),Z1500,Z2396,Z3443⟩,⟨Z952,(R u1 Z1650 1),Z2683,Z3811⟩,⟨(R u71 Z1144 71),(R u70 Z1944 70),Z2837,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4068,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u71 Z2003 71),(R Z2881 u64 64)⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,Z1409,Z2306,(R u128 Z3303 128)⟩,⟨(R Z786 u72 72),Z1534,(R u128 Z2464 128),Z3563⟩,⟨(R Z1025 u5 5),Z1773,Z2736,Z3864⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4085,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 (R u89 Z1261 89) 121),(R Z2061 u72 72),Z3052⟩,⟨⟨(R u6 Z642 6),Z4162,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1426,Z2343,Z3319⟩,⟨Z856,Z1562,(R Z2619 u59 59),Z3616⟩,⟨(R u6 Z1069 6),(R Z1847 u108 108),Z2783,Z3886⟩⟩,⟨⟨⟨Z454,Z4102,Z454,Z454⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2165 u105 105) u108 108),Z3178⟩,⟨Z686,Z1485,Z2368,Z3382⟩,⟨(R Z921 u3 3),Z1585,Z2656,Z3756⟩,⟨Z1110,(R Z1901 u69 69),Z2815,Z4031⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4120,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1385,(R u44 (R u43 Z2231 43) 44),(R Z3237 u59 59)⟩,⟨(R u71 Z727 71),Z1513,Z2410,Z3470⟩,⟨Z966,(R u65 Z1679 65),Z2693,Z3823⟩,⟨(R u71 Z1152 71),Z1952,Z2843,Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
