import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (lf 7315267629) (lf 46734412161093) (lf 136904835915977)) (node (node (lf 3691192343) (lf 105563317338136) (lf 3691192343) (lf 3691192343)) (lf 1387141674136010772) (lf 1053962173398221003) (lf 132507192058063)) (node (node (lf 846764701413228692) (lf 119859653066816) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 186922681532436) (lf 876635)) (node (lf 30239321546787) (lf 106115691405487) (lf 123710025195679) (lf 3178765))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 6912794691) (lf 130307900334283)) (node (node (lf 101715094462613) (lf 123156577386536) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 1062963875027697860) (lf 1974385)) (node (node (lf 35736342749209) (lf 139651399532616) (lf 35736342749209) (lf 35736342749209)) (lf 855786745484361882) (lf 136903762026697) (lf 141304358887647)) (node (lf 127005875298467) (lf 9371810785588751548590) (lf 1585320401457250336) (lf 3277077))) (node (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 128106595147973) (lf 132507057873101)) (node (node (lf 1269787) (lf 128654940913716) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 16040845519) (lf 141303419117745)) (node (node (lf 864779649745649816) (lf 1835104) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472891) (lf 120410684874907) (lf 141304358904033)) (node (lf 97318121808009) (lf 106115691389089) (lf 1053968771877191842) (lf 3227941))) (node (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (lf 1080969475564880044) (lf 8560262142083443769480) (lf 69826572574823)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297257) (lf 132506252353741) (lf 141303956185305)) (node (node (lf 15235113123) (lf 138553901154406) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 1826911) (lf 3187075)) (node (lf 129204361732267) (lf 9445602263833815416992) (lf 1071984270166769830) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 117111747289283) (lf 136905372803241)) (node (node (lf 87421443301523) (lf 1245208) (lf 87421443301523) (lf 87421443301523)) (lf 103915996881045) (lf 5436448837) (lf 140203773485287)) (node (node (lf 6375858207) (lf 128655746220096) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 118761551708308) (lf 2072701)) (node (lf 56628003266595) (lf 106115691372703) (lf 140202699612319) (lf 3293453))) (node (node (node (lf 647215) (lf 3342685) (lf 647215) (lf 647215)) (lf 7449600047) (lf 127007083520195) (lf 129207851638955)) (node (node (lf 119309428007063) (lf 131952670539816) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 53328528777241) (lf 126458065109076) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 123709622395033) (lf 140754603065566)) (node (lf 1035927981531652258) (lf 9371806279240076607646) (lf 123710025179297) (lf 3326231))) (node (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 128107668906183) (lf 139104396091597)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 1008911880453062808) (lf 136354475212896) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139100906021037) (lf 120410617757850) (lf 141304224751841)) (node (lf 128105521225897) (lf 141300197744801) (lf 1612349146718330918) (lf 3244331))) (node (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 113813212455107) (lf 69826572574767)) (node (node (lf 2214830101) (lf 116560715481146) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 1080987069898670284) (lf 140754200363224)) (node (node (lf 29140078338083) (lf 138554169589866) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244527) (lf 6510338127) (lf 3260675)) (node (lf 102816082649251) (lf 13356277955) (lf 62129454243913) (lf 3375425)))) (node (node (node (node (lf 145140366901257) (lf 3391829) (lf 145140366901257) (lf 145140366901257)) (lf 12685025453) (lf 116561924366530) (lf 1117024664621465768)) (node (node (lf 100065759912082) (lf 136349643374616) (lf 100065759912082) (lf 100065759912082)) (lf 846776247694688404) (lf 7315497029) (lf 140203773485231)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 6375923735) (lf 140754468831420)) (node (lf 96218610196643) (lf 105015911309487) (lf 1144037465621381278) (lf 3244303))) (node (node (node (lf 1695919) (lf 3408225) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 126457260597442) (lf 1062978719843958954)) (node (node (lf 119307280490633) (lf 100067638165556) (lf 119307280490633) (lf 119307280490633)) (lf 31339772813337) (lf 14027448523) (lf 141303419363565)) (node (node (lf 10625756950164884652056) (lf 138552693194836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738221977645) (lf 1008925627771322520) (lf 140203706269886)) (node (lf 89464347826474012186542088) (lf 11806208975238779568176) (lf 1153045214564909216) (lf 3195163))) (node (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 128107668906181) (lf 1080994218401956012)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 62128917192777) (lf 1728691)) (node (node (lf 1306066984232058915) (lf 1917034) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139101174472885) (lf 68725987057755) (lf 141304224555201)) (node (lf 8560081976655523119240) (lf 141300197728433) (lf 131407277777095) (lf 3506485))) (node (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 6241361941) (lf 126456320278586) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 14295916691) (lf 1153058409375531192)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 69825498701855) (lf 3449251)) (node (lf 837765199746654370) (lf 13624729795) (lf 57731273269289) (lf 3522881)))) (node (node (node (node (lf 13423149193) (lf 3408215) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 5302198343) (lf 1925227)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103861798) (lf 15906480331) (lf 9372026984762366017710)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 188022797156374) (lf 2089087)) (node (lf 127005338443943) (lf 140200551866527) (lf 53332689952801) (lf 3522835))) (node (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 44535120453701) (lf 62129722712141)) (node (node (lf 7969822190145161576596) (lf 116560312827956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023607) (lf 14966972619) (lf 132507057856721)) (node (node (lf 123708011454623) (lf 128657491050586) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 12765570287955624935450) (lf 141304359002305)) (node (lf 101716168335525) (lf 106115691421881) (lf 15504007363) (lf 3211553))) (node (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 8560262142083443769540) (lf 62129856929895)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719529) (lf 132505178595529) (lf 206716307046456)) (node (node (lf 15235063971) (lf 2080894) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 68725987057749) (lf 9482770506746634698944)) (node (lf 1400875) (lf 9445602264933595545776) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 954862087519248530) (lf 92369177608216) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433594024) (lf 1744981) (lf 1024059)) (node (lf 98967322140834) (lf 69823216705591) (lf 8523603999) (lf 3383707)) (node (lf 1417261) (lf 15235375299) (lf 66527500509225) (lf 3342661))))) (node (node (node (node (node (lf 141841429446674) (lf 3375433) (lf 141841429446674) (lf 141841429446674)) (lf 4094009381) (lf 1459208065542299714) (lf 136904835915945)) (node (node (lf 3691175955) (lf 109961363914776) (lf 3691175955) (lf 3691175955)) (lf 99517816152213) (lf 1053962173398212802) (lf 132507192058031)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 119311307415701) (lf 876603)) (node (lf 56627600613411) (lf 106115691405471) (lf 140202833862863) (lf 3195149))) (node (node (node (lf 1679517) (lf 3391835) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 6912860231) (lf 130307900137643)) (node (node (lf 119307280507029) (lf 1376296) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552530086) (lf 1695823) (lf 62129856946225)) (node (node (lf 53328528793625) (lf 119860995244116) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 119311307448473) (lf 141304358887615)) (node (lf 127005875364007) (lf 9371810785588751548574) (lf 1585320401323032608) (lf 3326229))) (node (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 110514274869385) (lf 132507057873069)) (node (node (lf 10404224882845128286226) (lf 131953475846196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (node (lf 1008894837821505688) (lf 126458870415456) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399665325) (lf 122060489244874) (lf 141304358904001)) (node (lf 128104984289445) (lf 141300197744825) (lf 1892455) (lf 3211559))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 1080969475564863656) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 132506252353737) (lf 141303956185273)) (node (node (lf 8338730055520019054755) (lf 139653412798566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 6510338139) (lf 3195139)) (node (lf 102815948431523) (lf 1597507) (lf 1071983720075411622) (lf 3309885)))) (node (node (node (node (lf 13020446866) (lf 3440975) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 117111747322053) (lf 132506789159081)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163571364) (lf 6241787981) (lf 131407411994831)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 972894631594852500) (lf 1711436585126035516)) (node (lf 56628540137507) (lf 140200686117047) (lf 1144037465621479630) (lf 3326221))) (node (node (node (lf 148439304618014) (lf 3318163) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 127007486189767) (lf 1071986469458690250)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (lf 855784546461073558) (lf 7449731143) (lf 13577312605488242360368)) (node (node (lf 53330676293661) (lf 128657088397396) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 136904298930329) (lf 140754603065534)) (node (lf 1384489) (lf 1581121) (lf 141302345490593) (lf 3375385))) (node (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 128106595147913) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 999919527894007962) (lf 141304224751809)) (node (lf 128104984289417) (lf 106115557171361) (lf 1612345848116068390) (lf 3375413))) (node (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 120410416455883) (lf 69826438324327)) (node (node (lf 4093911069) (lf 119859250413626) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 1080987069898670280) (lf 140754200363192)) (node (node (lf 29140078370853) (lf 139653681234026) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 8523620447) (lf 3326211)) (node (lf 129204361715875) (lf 13624713411) (lf 62129454243881) (lf 3408193)))) (node (node (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 116561924391109) (lf 1080992019110232232)) (node (node (lf 100066162573463) (lf 138548666662936) (lf 100066162573463) (lf 100066162573463)) (lf 846777897163456660) (lf 7315628109) (lf 140203773452495)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 22952001606) (lf 17181941948)) (node (lf 100616656707747) (lf 105015911309471) (lf 1144036915530023070) (lf 3260687))) (node (node (node (lf 13825851550) (lf 3440993) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 126457663258823) (lf 1071985919098699946)) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136309) (lf 14966989007) (lf 141303419363561)) (node (node (lf 106113677910173) (lf 139652204838996) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 1117015867454554264) (lf 141304359002361)) (node (lf 89464347826477860678582280) (lf 11806208975238779568160) (lf 1153045214564843680) (lf 3244315))) (node (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 119310502109321) (lf 1135037413930401964)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 12396716465226540220488) (lf 15168323762)) (node (node (lf 11208532131) (lf 1966192) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 53332555816989) (lf 141303956250817)) (node (lf 8560118005452542083208) (lf 141300197728417) (lf 131407277777063) (lf 3359031))) (node (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 129207314784459) (lf 110620845065368920025317422)) (node (node (lf 6241624093) (lf 128655343566906) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 14698569923) (lf 1040509)) (node (node (lf 99517413499043) (lf 138555109113976) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 6376087631) (lf 3482023)) (node (lf 1053937981860438178) (lf 14161600707) (lf 66528037642313) (lf 3547567)))) (node (node (node (node (lf 368669) (lf 3424599) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 56630151028807) (lf 13355938164705535279146)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973103861782) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 123709622493385) (lf 8523735103)) (node (lf 127005875314855) (lf 140200551833775) (lf 53332555735073) (lf 3178773))) (node (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 12101532530700077023300) (lf 62129722712109)) (node (node (lf 7969822186296669536392) (lf 123157382692916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 16040714443) (lf 141303419347121)) (node (node (lf 106113677893785) (lf 136354072559706) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 122610245066955) (lf 141304358969585)) (node (lf 92919941079177) (lf 106115691421873) (lf 15504007331) (lf 3277089))) (node (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 837756402579759250) (lf 128655075131446) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 132506252353743) (lf 25233924152)) (node (node (lf 11476983971) (lf 128658296356966) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 53332555767837) (lf 9482770504547611443392)) (node (lf 32438613270563) (lf 9445602264933595545760) (lf 1071984270166999238) (lf 3506487))) (node (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 1387141674337476644) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 51132995510293) (lf 1040491)) (node (lf 98967590576290) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 3288703019) (lf 8338874188302428700867) (lf 136905372803303) (lf 3162439))))) (node (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 112713432342723) (lf 128108608430249)) (node (node (lf 3691241495) (lf 119856968712216) (lf 3691241495) (lf 3691241495)) (lf 103916265447589) (lf 1679437) (lf 140203907735759)) (node (node (lf 2214846487) (lf 1572928) (lf 2214846487) (lf 2214846487)) (lf 4094124075) (lf 118761551708356) (lf 745531)) (node (lf 30239724216359) (lf 140200686117051) (lf 140202833862815) (lf 3244301))) (node (node (node (lf 1679533) (lf 3178845) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 12027736546106405347394) (lf 131407411962059)) (node (node (lf 119307817394327) (lf 126455112319016) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552530070) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 53330676293663) (lf 123159530176596) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 136903762026649) (lf 141304358756543)) (node (lf 819750800968704162) (lf 9371810785588751483038) (lf 123710025179345) (lf 3211543))) (node (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 119311039013063) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 136351522422836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 1008911880453079196) (lf 128657893703776) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 103916399665309) (lf 122060489244826) (lf 141304358772929)) (node (lf 128105521160357) (lf 106115691323553) (lf 61029808136231) (lf 3309863))) (node (node (node (lf 117108257235091) (lf 3195259) (lf 117108257235091) (lf 117108257235091)) (lf 12282405043) (lf 1663051) (lf 62129856897071)) (node (node (lf 2214830107) (lf 105565599039546) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 1008921229322191048) (lf 141303956054201)) (node (node (lf 1351717) (lf 131957099724906) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 53332690034767) (lf 3219847)) (node (lf 129204227498147) (lf 4765294659) (lf 1908841) (lf 3277119)))) (node (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 112163609419970) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 128653061865496) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571348) (lf 7315529805) (lf 131407411994799)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 117112082825364) (lf 141304224653501)) (node (lf 56628540203047) (lf 140200686117039) (lf 1008928926708908190) (lf 3162383))) (node (node (node (lf 1433759) (lf 3342687) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 127007486173379) (lf 1071986469458690218)) (node (node (lf 101715631349909) (lf 138549740404776) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 7449862223) (lf 13577312604388730732592)) (node (node (lf 53330676293657) (lf 131955623329876) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 136903761928345) (lf 140754602934462)) (node (lf 22542605918217) (lf 35738356260913) (lf 1153045214564909264) (lf 3490073))) (node (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 97318524526761) (lf 119311039013061) (lf 1135039063399416012)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 62127843418185) (lf 1859795)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 53332555817045) (lf 141304224686305)) (node (lf 6789194545579406164104) (lf 141300197728441) (lf 131407277777123) (lf 3391797))) (node (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 6241394717) (lf 123157785346106) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 14698586323) (lf 140754200232120)) (node (node (lf 1315075283132653602) (lf 136355548954736) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 69823350956091) (lf 6510338079) (lf 3350935)) (node (lf 129205167055019) (lf 14161584323) (lf 66527500755017) (lf 3440961)))) (node (node (node (node (lf 11275534473) (lf 3490133) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 1630279) (lf 1117020816129196200)) (node (node (lf 100066162565266) (lf 139648178307096) (lf 100066162565266) (lf 100066162565266)) (lf 1499191) (lf 14027432139) (lf 140203773452463)) (node (node (lf 14966579355) (lf 1638472) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 22952001558) (lf 140754468831420)) (node (lf 127004935774371) (lf 140200551866551) (lf 1843297) (lf 3293455))) (node (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 126457663250626) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 16040730831) (lf 141303419363505)) (node (node (lf 106113677910169) (lf 123159932829786) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 1117015867454455960) (lf 141304359002353)) (node (lf 89464347826477860678565896) (lf 11806208975238511067168) (lf 1153045214162190496) (lf 3277083))) (node (node (node (lf 29138736029715) (lf 3375481) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 128106595131529) (lf 1135039063399170220)) (node (node (lf 120407194820755) (lf 123157516910646) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 114912858317001) (lf 2039929)) (node (node (lf 11476967587) (lf 2031736) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 68725718605909) (lf 141303956119745)) (node (lf 8560118009301034123400) (lf 141300197630113) (lf 128108608413863) (lf 3408183))) (node (node (node (lf 810733705035423890) (lf 3506559) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824083) (lf 120410416439491) (lf 110621361574202983892762670)) (node (node (lf 10805813403) (lf 131953878499386) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 14698569875) (lf 1024107)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 8523604059) (lf 3514795)) (node (lf 1053944579064430763) (lf 15235342531) (lf 66528037642281) (lf 3178821)))) (node (node (node (node (lf 630829) (lf 3473751) (lf 630829) (lf 630829)) (lf 1433647) (lf 6912811079) (lf 131407546245323)) (node (node (lf 10330428900450345598996) (lf 105564391079976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1396146674501730326) (lf 15906513101) (lf 9372026984762365821102)) (node (node (lf 8191210140627843104918) (lf 136352864600136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 136904298930389) (lf 8523604031)) (node (lf 100617059360931) (lf 140200551833759) (lf 1585320401457348688) (lf 3195157))) (node (node (node (lf 1234000593027235859) (lf 3457383) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040583343) (lf 12101532530700077023240) (lf 13429788191944845393964)) (node (node (lf 7969822190145161576584) (lf 1474612) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 14966972615) (lf 141303419314385)) (node (node (lf 123705863938201) (lf 138553095848026) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 122610245066907) (lf 141304358969569)) (node (lf 128104447402149) (lf 106115691421857) (lf 15772442819) (lf 3359011))) (node (node (node (lf 10182836931263069331474) (lf 3473785) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132504104607913) (lf 8560226109437932765320) (lf 62129856929871)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 123709085556937) (lf 206716307046456)) (node (node (lf 12013854883) (lf 131956831289446) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697964) (lf 105181121531399715726917660) (lf 9482761497348356702400)) (node (lf 10994736874783114616866) (lf 9445602264933595480224) (lf 1071984270166999206) (lf 3391803))) (node (node (node (lf 1677910035) (lf 100065759117336) (lf 1677910035) (lf 1677910035)) (lf 1387141674337476628) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 12684894365) (lf 109964048269376) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433495704) (lf 186923151433796) (lf 1040475)) (node (lf 98967590600869) (lf 96114251522628260181950494) (lf 123710025195727) (lf 3211529)) (node (lf 3288703013) (lf 1613893) (lf 132506789404873) (lf 3211591))))) (node (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 117111478853827) (lf 136905372803273)) (node (node (lf 10256632915856673923090) (lf 123155503644696) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103916265447573) (lf 5436448843) (lf 140203907735727)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 4228341787) (lf 972894631594852500) (lf 13946306041454304903226)) (node (lf 56628540153895) (lf 106115691372719) (lf 140202699612367) (lf 3260685))) (node (node (node (lf 13691617436) (lf 3244381) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 101715094462601) (lf 128654135607336) (lf 101715094462601) (lf 101715094462601)) (lf 828762948696850582) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 35736342732825) (lf 1736788) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 136904298930377) (lf 140203773386943)) (node (lf 1035923583082487970) (lf 9371810785588483047582) (lf 141302345490649) (lf 3277079))) (node (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 114912455614601) (lf 139104127639725)) (node (node (lf 10404369013426501156891) (lf 138550545711156) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119897) (lf 53331750412361) (lf 9445818464107209818288)) (node (node (lf 1008911880453079192) (lf 131956428636256) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100906021045) (lf 122060489179290) (lf 141304224751857)) (node (lf 128104447385737) (lf 141300197744817) (lf 1612349146718330950) (lf 3457321))) (node (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 12175328513094859710530) (lf 69826572574799)) (node (node (lf 1946378261) (lf 109963645616186) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 1080978823360118984) (lf 136904835801273)) (node (node (lf 29139809902627) (lf 136355146301546) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244535) (lf 53332690034719) (lf 3227907)) (node (lf 129205167038635) (lf 5033730115) (lf 66528037642343) (lf 3350935)))) (node (node (node (node (lf 145138219417609) (lf 3375445) (lf 145138219417609) (lf 145138219417609)) (lf 11879686309) (lf 116561655931074) (lf 1117024664621465800)) (node (node (lf 86871620378770) (lf 131951596797976) (lf 86871620378770) (lf 86871620378770)) (lf 828761849185206420) (lf 6241755205) (lf 140203773485263)) (node (node (lf 14966595743) (lf 138551351017536) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 118761551593620) (lf 17181941996)) (node (lf 10847144907794660253730) (lf 140200686117023) (lf 1144037465621479582) (lf 3211535))) (node (node (node (lf 1695903) (lf 3375457) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 113263121064130) (lf 1071986469458493610)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558581) (lf 100949364644900102929465414) (lf 132507192107241)) (node (node (lf 10625612834976808796184) (lf 136353669906516) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860085) (lf 1117015867454554312) (lf 1153061708313116862)) (node (lf 89464347826477860678582308) (lf 35738356162593) (lf 1013431976446263456) (lf 3162395))) (node (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 128107132035269) (lf 1135039063399415980)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 62128917192781) (lf 1859763)) (node (node (lf 2885984291) (lf 1884262) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 53332555817037) (lf 141304224686273)) (node (lf 8560118009301034123428) (lf 106115557105825) (lf 128108608643239) (lf 3424565))) (node (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 4093878293) (lf 1523770) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 14295916739) (lf 136904768684216)) (node (node (lf 95119098552483) (lf 138554572243056) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 69825498701903) (lf 3416479)) (node (lf 129205167022243) (lf 15235326147) (lf 66527500754985) (lf 3506497)))) (node (node (node (node (lf 13423018121) (lf 3359063) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 4899528771) (lf 1117024664621220008)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 7010609527555859234970) (lf 22951804950) (lf 16980476092)) (node (lf 100617059377319) (lf 140200551866543) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 1646665) (lf 68727060930667)) (node (node (lf 7969714099905612644488) (lf 109963242962996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 13893198023) (lf 141303419347177)) (node (node (lf 123705863954585) (lf 1785946) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899919622172) (lf 1794139) (lf 141304359002337)) (node (lf 97318121824421) (lf 11806208974138999439392) (lf 15772475619) (lf 3178785))) (node (node (node (lf 46732801122323) (lf 3408249) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 128107668971721) (lf 1957999)) (node (node (lf 120409073901723) (lf 1490998) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 123709085573321) (lf 25233924200)) (node (node (lf 12013838499) (lf 2064508) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 53332555767885) (lf 9482770506747171700960)) (node (lf 8560118009301034107016) (lf 7121298999747529801888) (lf 131407143526567) (lf 3424567))) (node (node (node (lf 954848893111279762) (lf 3539327) (lf 954848893111279762) (lf 954848893111279762)) (lf 6863008549520194945170) (lf 129206509461699) (lf 132507192090855)) (node (node (lf 10537361557) (lf 136351925076026) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 981901281160872082) (lf 1024091)) (node (node (lf 94569275629730) (lf 139654889193596) (lf 94569275629730) (lf 94569275629730)) (lf 69823350956063) (lf 6376087583) (lf 3547567)) (node (lf 1053944578930204834) (lf 14161633475) (lf 62129453998121) (lf 3195205)))) (node (node (node (node (lf 147339658756124) (lf 3490135) (lf 147339658756124) (lf 147339658756124)) (lf 3288719403) (lf 5302181955) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973036613654) (lf 15906480325) (lf 9372026984762097385646)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 123709622493337) (lf 1720444884026638398)) (node (lf 127005338427555) (lf 7084410014100092207262) (lf 1585320401457348640) (lf 3227925))) (node (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 119310502125765) (lf 139104396091627)) (node (node (lf 7969822190145161560200) (lf 126455917625396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 16040714439) (lf 141303419314353)) (node (node (lf 123708011454617) (lf 139652607492186) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 122610245001371) (lf 141304358969537)) (node (lf 128105521160359) (lf 141300197744829) (lf 15772442787) (lf 3457315))) (node (node (node (lf 10182981046451145187346) (lf 3506553) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 864788446912544936) (lf 8560262138234951729288) (lf 62129856929839)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107875993) (lf 132505178579145) (lf 206716307046456)) (node (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697948) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 102816082665643) (lf 9445602264933327044768) (lf 1044962122311188646) (lf 3440955))) (node (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (lf 1387139475112755220) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 12684861589) (lf 116561118134336) (lf 12684861589) (lf 12684861589)) (lf 9150449853405299277976) (lf 186923151433748) (lf 1040443)) (node (lf 1368103) (lf 106115691405495) (lf 140202833862875) (lf 3227913)) (node (lf 4094042157) (lf 46734412128323) (lf 132506789404841) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x254a4bcc0f7004d 0x25ee4aa894f0bce 0x25f615982b91169 0x25f446682c31161) (w 0x2606156828b12ff 0x260e49485e71259 0x261646682cb1131 0x1b5a4c3c2c31199)) (q (w 0x1c428549898bce 0x2c0b8828e9317 0x263e0cd85de931b 0x18aa4c8c5e70db1) (w 0xaa4c9c3ef07d6 0x219c3c749958f1e 0x265e001802b0ec6 0xfea4ccc18b031a))) (q (q (w 0x1b3c4c7499b88ea 0x11e42c38542931f 0x191c3228026933b 0x268641c85c6933f) (w 0x1b5a406c8631019 0x1e324d1c77910aa 0x21bc3e9480d901a 0x269e14c8855134b)) (q (w 0x7c3af88630f01 0x16fc00549a98006 0x18c24d6c5bd1357 0xa4d7c5bd08f6) (w 0x19642e4475f8ebe 0x7c3b287829363 0xca3c1c78f0ecb 0x26ce348878f8d1e)))) (q (q (q (w 0x267a4dac473004d 0x126401349b781a2 0x26e631686330432 0x9cc4ddc2750015) (w 0x26fe1a48026937b 0xd2c4cf49c18696 0x2716279800a9387 0x1de440749c789ea)) (q (w 0x272e2db86d29393 0x27363b787cd04f9 0x16244e7c5870065 0x187c390871093a3) (w 0x27264e4881693a7 0x15124eac0810535 0x46c2a249d781b2 0x52408e49d98636))) (q (q (w 0x27764e3854a93b7 0x1f6441ec8511079 0x214041899893bf 0x278e435885693c3) (w 0x1a144f2c7350e51 0xe641cb803293cf 0x27ae0ef831c93d3 0x15124f6c0d70065)) (q (w 0x1c3a4f7c6d1061a 0x12642a449f18932 0x27d60f4832093e7 0x27a439849f7938e) (w 0x1264106802693f3 0x27f6235803293f7 0xca4ffc73b0e51 0x180c2ef4a01847a))))) (q (q (q (q (w 0x7bc3194a03832a 0x1a5425f8032940b 0x280625f8a00940f 0x1c421a6c34d004d) (w 0x1f32504c73906a2 0x108c28949e393c6 0x214c3ff4a0b8ae6 0x206c42d88708fff)) (q (w 0x144c25685c6941b 0x1dd44034a0f8846 0x284616e86ec900f 0x1baa509c7390e1d) (w 0x216c4264a1585ba 0x21bc4364a1790b2 0x286617686ee90db 0x1f4250dc86b1021))) (q (q (w 0x1dd440a4a1d906e 0x99416982a68eeb 0x28861a98026943f 0x1b6a511c6870065) (w 0x20443b7c76f10ae 0x1dbe3b787cc944b 0x13b42a24a2784f6 0x99416882a49453)) (q (w 0x28b617486ea9457 0x1caa434c86b10d1 0x10242824a2f8cfe 0x28ce23c854a9463) (w 0xa923b9c7730f8d 0x1b1a3e3c26505ae 0xc6a51ac68509b6 0x9741ef4a37868e)))) (q (q (q (w 0x28ee23d85489473 0x28f613683410635 0x28623d8c8670f61 0x216c3f64a198c1a) (w 0x218c3d74a3f90b2 0x29063b888588f5f 0x1f4c3f4c86f0fd1 0x291620585049487)) (q (w 0x9a3d6c8370f59 0x21ac3e64a478c96 0xba617486ec8f9b 0x1bb2524c7cd0fd5) (w 0x17ec3744a4b85ae 0x1dc63b88832949b 0x1ca2527c2390065 0xe5418d4a518d26))) (q (q (w 0x66c2ee4a5384da 0x295e1c58a2a94ab 0x1c4a523c649148d 0x3641904a5986a2) (w 0x2044435883094b7 0x20c606c854a9023 0x297641c886f1005 0x1e5a52fc4d10b41)) (q (w 0xa2a3b6c02b0eda 0x9a3cbc2670676 0xb9451c4a618c92 0x298e20e85c69473) (w 0xd5c5304a658bce 0x21143f24a6186b2 0x21bc40b47e58f26 0x29a64e4851294cf)))))) (q (q (q (q (q (w 0x144a40dc85b1035 0x18d43544a0d941a 0x29b633c89fe94d7 0x29be3bc88170a25) (w 0x1bb2538c2ef0dd5 0x286c42b4a7385de 0x167a53bc6df14eb 0x21444024a798ac6)) (q (w 0x21c452086d6900b 0x29f60c881d294f7 0x75a53fc2b90db5 0xb0c36d4a8184b2) (w 0x2a1612e83d89507 0x176a543c6930065 0xd441464a898856 0xbc409f80bc9517))) (q (q (w 0x2a3e1c5872c951b 0x2a4634284d90d91 0x9c549c3550e25 0x192e387864b0c92) (w 0x228a54ac6830d91 0x17de4a989150bee 0x177254bc2d90545 0x2a6e3418a99833e)) (q (w 0x288254ec19f0bbd 0x66c0ea4a2186aa 0x1d3c3254a9f85b2 0xd7c010835c8c97) (w 0xfac24b841086bb 0x1e54415884686bf 0x9f2550c02b0ce6 0x1dd427f4aa380b2)))) (q (q (q (w 0x1074289477590be 0x1d7e3b0875e954b 0x1b6a3b0c05909fd 0x1e0400f4aa7858e) (w 0x2aa630285da8f03 0x2aae161832504f5 0x20e2556c3250765 0x16428049a39346)) (q (w 0x4941b883b4955f 0x268643789a09563 0x2ace10181fd076d 0xaa55ac0810a2d) (w 0x2ade09587838f06 0x1d8a55cc12d076d 0xc3e1876390ce 0x2aee399870e8f87))) (q (q (w 0x1eae3e9886f0f55 0x1f4e04083670535 0x1ab255ec2d107c1 0x13443524abf89a2) (w 0x2b0e33585c69583 0x1c3a3bbc7770fe1 0x4b452f47f18e6a 0x2b1e0d085e2958b)) (q (w 0x36a564c2ed0dd5 0x299c3e54acb89ea 0x2b3e2b1859c959b 0x9f2568c24b0d4d) (w 0x205c28a4acd959a 0x20428a4ad38ef2 0x2b5e533885495ab 0x205c3bc882f0b3d))))) (q (q (q (q (w 0x29a653484fe8ef3 0x167c3b8c77110b1 0x2166166812d0db6 0x2b661fa83ef08b9) (w 0x2b6e00280070b81 0x2b7640f88370fb5 0x18aa56fc0e90b3d 0x1dd436e4ae18b6e)) (q (w 0x289427f46dd80b2 0x20ee42d883a8eeb 0x16723ebc85b0fad 0x61c2e44a2589a2) (w 0x2b9602c827e95c7 0x116a3b8c7710dad 0x2b6c3694ae787fa 0x2bae035829095d3))) (q (q (w 0x2892576c3650e55 0x171a3b8c5f30ee2 0x99c18d4aef8cb2 0x212e437884a95e3) (w 0x20d2417ca67105d 0x1ce45474835906e 0x1e463c8802a95e7 0x2bd614d89e10531)) (q (w 0x13de002800909ed 0x2b541b98add0535 0x9f257bc081056e 0x1b4a40ac815143a) (w 0x29d427e4a1d84d6 0x134421d4af98dae 0x21444274afb883a 0x2bf620a8512909f)))) (q (q (q (w 0x207257fc2770da5 0x144c2e38b01907a 0x1ca2582c41d1607 0x1b4a583c7350cfe) (w 0x11c18d4b09937a 0x2c3617883d69617 0xc82587c04d01b5 0x18a42a54b118c52)) (q (w 0x2c5639f86ec9627 0x1ca258bc26d0da5 0x216c4094b198d12 0x2c6e13682aa9027) (w 0x1ca258ec24b0d59 0xfc04a4b1f8e66 0x1e9a590c0bd017e 0xac0438793108a))) (q (q (w 0x1ca41c2875c8f4f 0x3fc5234b238e62 0x2c9e1f5847e964b 0x15223c6c8630f19) (w 0xfdc23f4b2981f2 0x2bfa595c5450a8e 0xe340194b2d8012 0x2cc61cd8032965f)) (q (w 0x1cb2599c21106b5 0xe3c0194b35873a 0x1b2259cc72d166f 0x1caa59dc2550d0e) (w 0x2cfe3438b3d872e 0x2b225a0c4390b39 0xd9c14c4b438c12 0x13925a3c2b5168b))))))) (q (q (q (q (q (q (w 0x2341524b49893a 0x3fc03b4b4b8712 0x2d3e147828b169b 0xd6a5a8c73b0dd1) (w 0x144a5a9c023004a 0x2d562b485a1094a 0x14625abc9e304f5 0x17b420e86d715ae)) (q (w 0xecc3f4881696b3 0x1fa615b812d15aa 0xe861d1802d0741 0x86407c89f1004d) (w 0x1c4c51483a38a86 0x84328481789da 0x6841554b5b8046 0x2d7e0cd82a296bb))) (q (q (w 0x2ba23fdc8630ff5 0x94327404f809e 0x1e343bd464d8c9a 0x3e44dc464f8056) (w 0x2152431c3210632 0x212c41c49b995a6 0x5c0eb48398d4a 0x2b4e13a8b0a9097)) (q (w 0xca574c15302f5 0x7bc18c4b0b8982 0x134c406802a96c3 0x203626e85ae89a7) (w 0x1b5a5b1c10f0285 0x56c18c4b659372 0x4c05a4b6782ba 0x2dae0aa817a96d3)))) (q (q (q (w 0x2db602080f700f1 0x1bc6306852d0de1 0xa623fbc8670fed 0xa5b7c2230442) (w 0x1f9401547638ec6 0x2dc643488188fcb 0x2dce361849d0d91 0x2a2a8c5511245)) (q (w 0x20ac3c440d381a6 0x89c14c4789803e 0x171414c4b758452 0x2de610681f296ef) (w 0xc623c6c78d0055 0x190c0134b7b83ce 0x19ec0194b7d8c82 0x45418d4b7f8cfa))) (q (q (w 0x20fe435883e9703 0x1f3a5c1c2750635 0x188c2a447cf90b6 0x2e1600980be90b7) (w 0x130a5c3c2b113a9 0x1a2c3154b8988f2 0x18aa5c5c4790b6e 0x54c0d44b8d88f2)) (q (w 0x2e4626a845a971f 0xd8a5c9c0130179 0xb041d94b95804a 0x9b45af4b97825a) (w 0x5c40ba81f29733 0x2c9e24b8b269737 0x280a5b5c20916d5 0x16ec54e4a038b76))))) (q (q (q (q (w 0x2a6e2dd8a9a953b 0x2d2a51bc267146d 0x9bc5ae42db85b6 0x1bc617b86f09697) (w 0x1b72532c65914c9 0x13402746dd858e 0x28162df8a04809f 0xa3b3c7670005)) (q (w 0x1dac00147698ed2 0x1dae3c3801e8007 0x7a3c2c785003d 0x1e4c015401f8f16) (w 0xae3ca802a8f0f 0x54201ec7990079 0x1efc0a8478b8f7a 0x12be40584ae82a3))) (q (q (w 0x542383c8650e0d 0x20dc40f415190a2 0xf63f9803c8f27 0x1f723c5c86f0f15) (w 0x21ac411479590d6 0x1e76433879c8f33 0x1c1a3dec8671011 0x214c3bf470790ce)) (q (w 0x1e7e429879e8eff 0x1d9a3dfc8530f81 0x21143b4476790a6 0x1dae422876a8ed3) (w 0xaa3c3c8450f0d 0x1f9c3d1402b9056 0x1ea63f387a88f47 0x7a001c7e70005)))) (q (q (q (w 0xdfc51e401f8fce 0x6cc56a80108f83 0xec20d9c2b5030e 0x61c14c87dd9486) (w 0x2a3f3c367056a 0xb241db47f384e2 0x8343194809825a 0x11ec1fd480b8c56)) (q (w 0xd9c15a83b0903f 0x11cc20685049047 0x5da415c4ed08f6 0x20de147828d042a) (w 0x202c32a484580d6 0x112430b48518c56 0x2112429c5dd0bc6 0x2142422c00504d6))) (q (q (w 0x23aa432c3eb0812 0x1b4a433c6f70df2 0x234a435c26b09e2 0xca437c8850102) (w 0x18dc4a848858466 0x1b4c0ac828a947b 0x17d44aa4b5d84d2 0x2e7e2dc85da973b)) (q (w 0x116a5d0c1190129 0x4640474ba38816 0x2e9e2de86d2974b 0x1bcc47d4ba989de) (w 0x1adc3154bab8df2 0xbc2c54bad8d66 0x9a4369458b8b1e 0x16425d7c5bf0b1f)))))) (q (q (q (q (q (w 0x130434f8bb1805a 0x1344006843c9767 0x28f651e8952801b 0x16ec5dac5b90015) (w 0x2ee608a80da976f 0x2eee1b683791199 0x13aa5dec4bd0869 0x4640494bbf8966)) (q (w 0x12f425c83fa8127 0x1be437a88f29783 0x2f162fe85da9787 0x2f1e319880b03e1) (w 0x18aa5e4c0310972 0x2df43164bcb96fa 0x67c2f14bcd83de 0x8dc11d8162979f))) (q (q (w 0xaf415d887897a3 0x2264167887c97a7 0xd3c1464bd397a6 0x11443624bd580e6) (w 0x13243c14bd7889a 0x48e0918bd9899e 0x1182431c1ef10c5 0x18ba5edc4b3097a)) (q (w 0x158c49f4bdd83c2 0x15d449a4bdf929a 0x23aa5efcbdf0ad6 0x22625f0c6ff0dfa) (w 0x22c25f1c8970566 0x2f8e5f182bb058a 0x2f9644e82c51169 0x2f9416582c3112d)))) (q (q (q (w 0x2f9e3db812e97cb 0x1c3a3ddc76b0f75 0x27c41fd8be9893e 0x2fb61aa899e97d7) (w 0x1baa5f7c70f0e26 0xbd43764bf185c6 0x100c00187f897e7 0x1f9e12587e68007)) (q (w 0x2fca5fac563126d 0xb8c3764bf38a4a 0x1baa5fbc52505c7 0x1b3c1524bf98bf6) (w 0x2ff6291845897f7 0xec25ffc4bf085d 0x2892600c24b057e 0x1e8c3fc4c03905e))) (q (q (w 0x21523d1c40300ba 0x134448c4a6f94de 0x92c4044c0592ca 0x1fee3fd87f4980f) (w 0xcb4604c16b04f5 0x302e12583b0865b 0x132e2a784cb0b39 0x210a606c5f91229)) (q (w 0xb141964843803e 0x156c2ab8764981f 0x304e33b85da9823 0x103401383eb1651) (w 0x14242868521093e 0x2ee2594c21909da 0x27c42a48c158082 0x205c59480ff004e))))) (q (q (q (q (w 0x1c4c387821909da 0x2ca625c8b26902f 0x1c4c38783a30a89 0x17c3cf87908747) (w 0x7c414855e982f 0x30662cf85a10916 0x127c2a48c150a19 0xd561aa8a2113e2)) (q (w 0x19ce42386a10ce5 0x5b2423c6ff12b1 0x3143d98c158f7e 0xc9409283b28f67) (w 0x16fc0f2862c9837 0x2e5c524827c983b 0x90c5ec4a4980b2 0x2412121c6a70d4a))) (q (q (w 0x15c2804c1f864a 0xffe1ff84fc9843 0x1d9c611c0570ee9 0x26543c08c1107fe) (w 0x215c50d878d0f22 0x9bc3f94c258db6 0x309e40a84fe8fe7 0x30a6488836711c5)) (q (w 0x6c2615c3251491 0xca0d8c1830022 0x56c0f84c2d870e 0x30c62b58514985f) (w 0xffe3c083ff0ec5 0x1c4a619c12d10f5 0xd541d14c358646 0xd56387871309da)))) (q (q (q (w 0xffe3c683ff1329 0x13fa61bc4ab0a25 0xec28a4c3980ae 0xcb40b389a88077) (w 0x1b3c2ee49a984f6 0x2216442862c9877 0x1eda61ec0370a29 0x2f9a3dbc12f0f1a)) (q (w 0x14525f3c78d01d2 0x154261fc59f0132 0x125427245518ab2 0x61c4d386d89883) (w 0x35400545ef8bde 0x310e0348100934f 0x1c5a622c3f10015 0x288438b4c47933e))) (q (q (w 0x3dc02080749893 0x31360ce82a29897 0x2a627c1a30bc5 0x122c2cf4c5188f6) (w 0x4542a44c538b42 0x315e625854898ab 0xca62cc4070015 0x16fc3694c5b8d1a)) (q (w 0x2c62fc26f18bb 0x133431c86a498c3 0x31960328bb698c7 0x134451280ed0b41) (w 0x31a61928b9698cf 0x41409784cf0f75 0x1b4a097c59f0b3a 0x150a3ddc4f504e2)))))))) (q (q (q (q (q (q (q (w 0x12dc23f4c5598aa 0xfa4220840c98d7 0x31be5dc854898db 0x3002638c4f10015) (w 0xb046154c01864a 0x254c330894e9857 0x31d624986a498e7 0x167a63bc4ed0a11)) (q (w 0x144a63cc12b01e2 0x12443524c7b882e 0x1dfc3c24c7d899e 0x3206625850c98ff) (w 0xfac641c4970819 0x1722643c505190b 0xe246164c898306 0xb2409683b4985b))) (q (q (w 0x31361378c4c8593 0x10ea645c5fb0ddd 0x12dc21744018802 0x8641ad4c8d87e2) (w 0x2a8e1608aa2991f 0x2a9c4f1c9e304f9 0x291c3874c9180b2 0x2f1e3678bc69927)) (q (w 0x145a02ac05504f9 0x89414e4417882e 0xb9c3cb4c958536 0x326616b82a2992f) (w 0xc62609c5b71825 0x43c0a04c9b872a 0x32541b8878c993b 0x17d43554c9f8536)))) (q (q (q (w 0x8d45bc4ca18496 0x16ba651caf1063e 0x285c36c4ca58216 0xc6c1058320942f) (w 0x27364e687d4994f 0x16d2654c20d063d 0xfa421a4cab89c6 0x16440a8500995b)) (q (w 0x32be0688548902b 0x9a658c54d0ec1 0x1c3c1a4834b093e 0x205c65ac7131967) (w 0xd5c1ac8026996f 0x108421189969973 0x8c01086529977 0x32f6038828c8ca7))) (q (q (w 0x1cb265fc10f0289 0x5240a085a9021a 0x16a625c85488293 0x1512660c68b178d) (w 0x1b440a2810b197e 0x331630686ee9987 0x331e1c2873f0e59 0x178c664c601085d)) (q (w 0x20442cf4ccb8bba 0x333e0968761199b 0x2b52601cc031549 0x2bba566c059159a) (w 0x92c4114cd1883a 0x334e17b86ec9047 0xba23f7c8070fdd 0x9740eb48078eaa))))) (q (q (q (q (w 0x335e08b80b499ab 0xc7266cc58313cd 0x18b266dc11b022a 0xe1c1544cdd83da) (w 0x158c5124cdf832e 0x338e2bf872c99c3 0x213c35583af0b45 0x339642f883510ba)) (q (w 0x3be07980ef09fd 0xecc07680e909fd 0x122c27e40ed81de 0x1cdc39440f38912) (w 0xed407583b08917 0x32461638c9081d7 0xc6260dc36b1835 0x33a61c28ce78682))) (q (q (w 0x150a55ac41d1569 0x21428a4ceb8b12 0xf061e085b099db 0x1f82542c74f1509) (w 0x13b4286476b8ed6 0x33be56b85168fc3 0x6942f14cf18db6 0x1642ac8c2699e7)) (q (w 0x2b7456a4cf5866a 0xabc1b38aac99ef 0x33e656b8aa4955b 0x33ee36d8a3f0765) (w 0xabc1b880850535 0x33fe0f9831e99fb 0x34060f683970641 0xc82007cc7f001d)))) (q (q (q (w 0x1ccc1b14c7f83da 0xccc0958cfa9a07 0xf602b803c9a0b 0x9ec683c1fd0761) (w 0x1f0c0c74d098662 0xe5c18c441f883e 0x30261988c088f87 0x2932685c3470521)) (q (w 0x8841d84d0d8e76 0x343e0a6827a8443 0x1caa110c2250441 0x69a112c7430716) (w 0x1acc3964d118472 0x161c3984d138e62 0x13043154d158d1e 0x1d2c3754d178a86))) (q (q (w 0x346e2ac84fc9a33 0x1cb268ec5630a29 0x1cf43764d1f8e6a 0xe543954d218a3a) (w 0x34961c4808e9a47 0x144a1bec7e506f9 0x349e20e87e58ac6 0x1caa694c111011d)) (q (w 0x1a243954d2b8e6a 0x16dc3468cdc9a5b 0x29d653a85009a5f 0xaa2698c0810139) (w 0x2e62699c38b05b2 0x2fba69ac2d906fe 0x12a428a4d378ea2 0x1cdc38744a98a2e)))))) (q (q (q (q (q (w 0x34e62b5859c8a2f 0x34ee2bc83770e3d 0x1b6269ec5b70bc5 0xf7269fc2b316ae) (w 0x8240f84d4181f6 0x351607c80da9a87 0x1d26a3c21104c1 0x127c2064d498a46)) (q (w 0xf961f285129a97 0x7326a6c2490f05 0x1f9c4594d4f8dce 0x22fc45888c3116a) (w 0x2e941554897912e 0x3fc03a4d518e5a 0xa9c08b808e9aa7 0x167a6aac6d10546))) (q (q (w 0x34e26abc12b0ab6 0xa6269cc4cf0aae 0x12c5d24d59855e 0x355c40884fe9ab7) (w 0x16a4514481180b6 0x10a400545a989da 0x357e2ff86549abb 0xfc42ed85e3034a)) (q (w 0x9941338bc70932 0x9ac2db82690016 0x23e45a288e09ac3 0x9ac0054d63921e) (w 0xe343954d6584d2 0x1ce46b4c6951acf 0x35b61c7872c9ad7 0x17726b7c4290bbd)))) (q (q (q (w 0x35ce2ff8d718332 0x35d6271851b0b59 0x35de4cf83590e25 0x1c4c387834b148d) (w 0x35ee07a80dc9af3 0x21226bec01508b9 0xd140134d7f8eda 0x99c14583458686)) (q (w 0x360e0f786309b03 0x34461538d110549 0xc62641c9931905 0x1baa6c2c34704ce) (w 0x32b42314d8785c2 0x6540e84d8988c2 0x363603885089b17 0x10326c7c3ef1a95))) (q (q (w 0x3642a44d9187de 0x36561f784109b27 0x1b5a6cbc0650a69 0xcbc13e4cf999f2) (w 0x366e06c831e9b33 0xa924d1c9a314c9 0xec2532c2ab037e 0x18d435187170646)) (q (w 0x367639b87128d47 0x2d3a6cfc3f50869 0x27526d0c28f007e 0x17a45824da3934a) (w 0x369612583b6960b 0x27526d3c47b0a85 0x12b43524da986e6 0x13d44eb44a7894e))))) (q (q (q (q (w 0x12b62568c3693af 0x30de03f85790a29 0x15ee3b6882d0af5 0xc82416c4f30da5) (w 0x35326d5c3a702b6 0x41c28a4d4d848a 0x36be31f870e9b5b 0x2ba60eb8ae903a9)) (q (w 0x32626d8c15302ed 0xb0467a4c9984ca 0x124c24685a299eb 0x80410383b69b67) (w 0x2fcc1748074840f 0x35fe6bf867485d3 0x2e126dac73914b1 0x36de175852300e2))) (q (q (w 0x2b5e36b8ad71a39 0xa426dcc1930545 0x7bc3164dbb80e2 0x36fe29185089b7b) (w 0x1c5a6e0c76b0671 0x5540bb4dc3868e 0x2fce39f8bf29b8b 0x6ba6e3c15d0349)) (q (w 0xa3a0ffc20303fe 0x372e0388dc985d6 0x2d3c6d080051a21 0x1403a4da184ca) (w 0x9b41ca82a29b9b 0x374637380b69b9f 0x1c4a55bc125156d 0x11c6944dd38682)))) (q (q (q (w 0x2a2654480329a53 0x30ba6a1c1551a85 0x9b464d4c2f8466 0xb6616c8cde9937) (w 0x360a66fc6891a79 0x16ec5e74d3d8b7e 0x1a0e3418d72979f 0x2f22668c5e919a1)) (q (w 0xafc6044bc98982 0x21961f788649813 0x268a566c2b11599 0x196458249a38bda) (w 0x35ce38c8846960b 0x1a5e34b80310d31 0xca34cc2b71b51 0x4c0ea4da98476))) (q (q (w 0x375e00981d69bab 0x28026ecc39d1661 0x1bd44a84ddb822e 0x118424d84109bbb) (w 0x378621a8ddf88be 0x2724e6c9cd13a9 0x16409689d50f56 0x1a6a6f1c2af0102)) (q (w 0x1a443954de5847a 0x37a634787289bcf 0x18ca6f5c39b1bcd 0x3fc1b14ded83b2) (w 0x37c60cb82a29bdf 0x13a26f9c35f0a85 0x12826fac4b1092a 0x24d2221c443088e))))))) (q (q (q (q (q (q (w 0x111e2a889250aaa 0x36a2a8c6910065 0x45c1cf4555808e 0x37de23d842e926b) (w 0x74a6fcc57d0065 0xde414f4dfb832a 0x37f6040887a86f3 0xca6ffc2f71709)) (q (w 0x288438a4e01833e 0x381608d85b29c07 0x1ca2703c38f165d 0x4c2994e098d0a) (w 0x38363058dd49c17 0x383e11e811b0065 0x1512708c0d1063d 0x385608d8e138226))) (q (q (w 0x155270bc0fb0281 0x1a5439845558222 0x386e003808e9c33 0x177270ec2730015) (w 0x11dc0f94e1f8c06 0xfc423e4e218012 0x2c0428c4e23896e 0x172a580c41d19a2)) (q (w 0x2fba712c1870be2 0x35dc3874e278e96 0x38ae11a81f09c53 0x18bc3958e2d8b7e) (w 0x2bd2717c6791796 0x38ce1b38e318572 0x38b63158e2d0c5d 0x7c271ac0910239)))) (q (q (q (w 0x38de318862b046e 0x38e64b786f312e1 0x38ee37986fd1279 0x38ec4bb86f7127d) (w 0x38ee1b9871e927f 0x1424286851b0819 0x38fe11d81a49c7b 0x390636785df173e)) (q (w 0x106e20d84c70879 0x1cc2263c11b1701 0x2e061cb8319046e 0x1772721c97b0dad) (w 0x376e15385df1bb6 0xc2c01384730a8d 0x150a722c34b0692 0x391e279802708de))) (q (q (w 0x1ee2724c99f0c59 0x85c14947b98f3a 0xdcc4854e4b8432 0x127c2864e4d92e2) (w 0xaaa728c6cd1c9f 0x1cb2729c72b1b52 0x16240194e558ac2 0x396610b82909caf)) (q (w 0x264202ac2c100a9 0xb3436f4e5b8586 0x397e0b8800a9cbb 0x1b4427784f11319) (w 0x398621585e0931b 0x79c731c0d1004d 0x24ea732c3190636 0x36fa733c9490a9a))))) (q (q (q (q (w 0xc4c7154e6980ca 0x1cb411b8b0a9cd7 0x78c18c4b0b8e56 0x341e1018d069cdb) (w 0x1a4c39884bd0bc5 0x1d346bc4e6f8d9a 0x39ce39a8d789ce3 0x270c10c84990ca9)) (q (w 0x39d63668a050c5a 0xcfe19f833d004d 0x39de36880730521 0x39e618f811301b9) (w 0xa4273dc6950e55 0x5ce368817306ae 0x1cac08d8583165d 0x7ac0194e7d8e52))) (q (q (w 0x3a0634280329cff 0x2ffe2ee8bff0bbd 0x29863898a610e1d 0xb22741c1710515) (w 0xe6c70c42c98496 0x7d610581f49d0b 0x1b3c4c78a0714a9 0xe2c6998a97011a)) (q (w 0x181c5a84a978336 0x64c0054d338a42 0x32742d64e879aaa 0xb344844c9d8b6a) (w 0xaf44664e89911a 0xae443e4e8b859a 0x2dea745ce8b1102 0x14b43094b7b8692)))) (q (q (q (w 0x2a538ca7114e6 0x3444da4a7389ea 0x13b451489b58a86 0x26d64da85449d1b) (w 0x86a1a6c34f0699 0xa9a1a7c6bf0d6e 0x1b41464e8f8336 0x33be67786d69d23)) (q (w 0x1002749c38f0e55 0x5840f8440181e6 0x2c0a74ac62f0c56 0x254c4a789590cc2) (w 0x5740ab81d09d2f 0x19f412a86c49d33 0x3a761ca87309d37 0x2ea74fca3f0dbd))) (q (q (w 0x1ca2750c0190a5e 0x1a540194ea38eba 0xe6c1514ea58d26 0xb4c6f84ea78346) (w 0x83c1304df184ca 0x3a02107c1d503a6 0x3a7c1644ea98d0e 0x1d7439642c98bea)) (q (w 0xca61948bd88beb 0x3a7e13282d31d1d 0x2d7a755c0fd0281 0x6d25afc26505a6) (w 0x383a123cd07048e 0x4b44a64e0f8982 0xe441c980329d5b 0x3ac623d862a9d5f)))))) (q (q (q (q (q (w 0x3ace1ce808d0551 0x732730c6931cc1 0x160c2454eb584a6 0x3ae63028e609d6f) (w 0x3aee3028429131d 0x141275ec5a70a09 0xaa275fc50d0146 0xe740194ec1832e)) (q (w 0x3b160cb82aa9d87 0x1cb2763c6871a55 0x30344514ec99bb2 0x25bc006894a981b) (w 0x22c17f400d9126 0x3b3639a8a609d97 0x302a767c35f08b9 0x285c55f4c0b8596))) (q (q (w 0x4ac096800e942f 0x3b460ba8292801f 0x17cc165824b142d 0x3b56367828e9da7) (w 0x37ea76bc6890e61 0xd347484dfb82e2 0x12541fd4e91804e 0x9f276cc40508ba)) (q (w 0x1dbe28680530ede 0x13b42d48b270a91 0x342e1338d0a9db7 0x3b7612e85ff03a9) (w 0x3b7e129838707bd 0xc826d3c4f31b4d 0x11c04a4ee184ea 0xd147084ee38222)))) (q (q (q (w 0x18b43208b7d1c23 0x11cc5e54ee584ce 0xd2c0134ee7804e 0x3bae6ee89569dd3) (w 0x11042614eed88f2 0x13b4208840f0936 0x1c8c7768eef8a86 0x2242776c5870012)) (q (w 0x215c36b88df170e 0x34f47754ef18faa 0x1ca277ac35f1de7 0x13b477bc5430976) (w 0x3bb67768ef50b0e 0x1b4a77ac5d502c5 0x183c20785bb09da 0xc2c38b4ef98012))) (q (q (w 0x270438b4efb8a8e 0x3bfe77d846b1dfb 0x3bb2780c5591281 0x259a776c5871dfe) (w 0x1bcc4ac4eff8dea 0xa4417580769e07 0x3c0c4ab4f058516 0x3c262b589409e0f)) (q (w 0x1c5c38783410eb5 0x3c362dd86d29e17 0xc2c38b8eed1e0d 0x346c4994f0f8b52) (w 0x215c50d86f3129a 0x25a268dceff0dae 0x346c788c9770df6 0x1bcc37a896a9a37))))) (q (q (q (q (w 0x1bec4a84f1392ae 0x34f478bc9591e2b 0x3bb6776835f1e33 0x3c6e4ae841d1235) (w 0x3c764bb856b1295 0x255278fc2ed1d05 0x1a147774f218dae 0x2e5c4464eef8b0e)) (q (w 0x1bec4a089091182 0x1b7a5cbc8610eee 0x1d042d64f2397ca 0x3c9e37989569e4b) (w 0x3c4a794cbe30db1 0x10745614f2b9a7a 0x2b0e4a8894f122a 0x151a776cf0f1dd9))) (q (q (w 0xefc3874f0f8b0e 0x13047168d1b0e2e 0xff42f285470afa 0x36c78783a5004a) (w 0x1400484110046 0x3bb4018802f06be 0x3c0678089269a37 0x1d2c796cbab12ad)) (q (w 0xea41d28d1b1422 0x8c22880db1e1e 0x14208835f081e 0x3bb4018802f0012) (w 0xd34168828a9423 0x3a8e1c58ea29a37 0x2ec05e80fb00f1 0x29d653a86d69e5f)))) (q (q (q (w 0x3cc62f1815d0da5 0x22fc4608cd1116d 0x3cd637c88ee9e67 0x58a79bc4510a11) (w 0x36c2d44f3982e2 0x24002840d0046 0x3cee0178eed1422 0x36a79ec84711f1)) (q (w 0x211c4774f3f81ee 0x16a479f85089e83 0x114401784ed000a 0x28467768a111e76) (w 0x8d42a486d102c5 0x140198a4f01b6 0x46c08985469ddb 0x103a776ceed1e77))) (q (q (w 0x1c3c7754f438012 0x1406d85470e4a 0x2eae5d58f109e8b 0x1d44308817116a5) (w 0x2eac38b870f0e9a 0x292c3a48baa9e23 0x18340be88070742 0x3d145e785911e22)) (q (w 0x36c11e85470c56 0x3bb401280050066 0x10441af8f3b0046 0x3d0c22084510012) (w 0x8d431648079422 0x324443f4a4b847a 0x23da5d5c8f711d2 0x150a776c8471e52))))))))) (q (q (q (q (q (q (q (q (w 0x10441af802318de 0x2400288070d9a 0xcc1cb8f12900f 0x3bec2a380d718df) (w 0x3a2c36c4efb9a7a 0x237c57b88909e23 0xe5c78b4f29921a 0x34f477d811b0066)) (q (w 0x201e4038a1106be 0x58a77dc3990065 0x3cdc2064f4383d2 0x3b6c06d8f3f0046) (w 0x201c2768009000a 0x16fc5254f45805a 0x255a7a2cf451e8f 0x92c4824a3d947a))) (q (q (w 0x46c0898a289e93 0x2c060408b009e97 0x25844b7889311c2 0xca7a6c91f12d2) (w 0x28444038f4b1e8a 0x3d3e1398f0c9e8b 0x1c5c5088f4b18dd 0x3d144038edb0616)) (q (w 0x241419a88bc98df 0xcc7a38c6e9e8b 0x201e50888071e96 0x284622083e9081d) (w 0x31be227849b0825 0x255a77fceff12e5 0xfbc3694bc39786 0x10479f4f478016)))) (q (q (q (w 0x3d4e392870e9ea3 0x3d5647d870312d5 0x3d5437f86fb11e5 0x2f0c2a18f531eab) (w 0x3d4e1af8807138e 0x20da7abc3bd0b69 0x271c2a14f5985a2 0x2a2a7aec5871eb7)) (q (w 0x25f44c34f5f84ca 0x237c157890c930f 0xc447a34987930e 0x201c4e3854901b2) (w 0x3d4e7a98f6186be 0x15247b1c0d90015 0x180c6794f65938e 0x2464552895a99e7))) (q (q (w 0x3da653386fb1ecf 0x1d0c0bc835d0435 0xa327b5c6bf0c16 0x2c044444f6d85d6) (w 0x245446b8951129e 0x11c0474f6f92a6 0x3dce1f4842e9ee3 0x1b1a7bacb270a85)) (q (w 0x16422d2c5a50b4e 0x11047b94f778062 0x3dee035800a9ef3 0xacc46b4f7d8a12) (w 0xfc0054f7f917a 0x3e0e132828e9f03 0x1c942d38f770749 0x31dc2288c850a86))))) (q (q (q (q (w 0x3b6c3878f51077e 0x3d2c2768bc30e2e 0xfac00543a59ea6 0xc442768f46877f) (w 0xe944038edb01b2 0xc41cf43a59ea6 0x3d4e1928c909e8f 0x23f44838cd11215)) (q (w 0x3e1e56a887e9f0b 0x1a41ae821b004d 0x35cc4bb4f8980d6 0xf061e183c09f17) (w 0x35ce47b8d7312e9 0x364a575c26b15d5 0xcc25c8d9389ea 0x275c1df85429f1b))) (q (q (w 0x8f45ee8e2c9f1f 0x38b60128e2c9f23 0x150c5e484c11b2a 0x3cec7c88033138e) (w 0x1be44ab4d9586be 0x1c3c7cac8ef1f27 0xaf44444f978e4a 0x278c4c84f9991ae)) (q (w 0x3e6e4b189711192 0x1f3437f827d1165 0x3e6e7cd86d910ae 0xa9c7cec2ad1ae6) (w 0x31243a683230742 0x179479687170e1e 0xfc03580530472 0x3d5a1d0c4ed0a12)))) (q (q (q (w 0x1d247c447558eaa 0x5e410d8755193a 0x3e5c2c883a10c1a 0x1ac0348a29004e) (w 0x113c73485091ea2 0x16dc239800b08a2 0x3e444c98c830d9e 0x8f411a822f1496)) (q (w 0x36547a584ed0062 0x3cda1d0c807074a 0x150c2a28c851ea2 0x38b4206475589da) (w 0x364471b4c839906 0x152406d80230042 0x3d2c2768c59190a 0x38b640383a51b2a))) (q (q (w 0x13047a88f371905 0x38b400380330b52 0x36547a584ed0eaa 0xe861d08807074a) (w 0x320e2a184790065 0x365600584f50a89 0x13d46414e2d8226 0x28fe51f8c0a9907)) (q (w 0x264e11e89930015 0x18bc36683130a91 0x383e7078f2d8c56 0x1b627abcf610741) (w 0x275c0054f618572 0x201c7c8cda71f13 0x3c1a7cbc3a1074a 0x142403480270692)))))) (q (q (q (q (q (w 0x11cc642831f08a2 0x264c79686cf01b2 0x8f41cb82351496 0x13b41d083a5100e) (w 0x321470749939eae 0x3e341d2880718b2 0x3d2c1d08f971326 0xd1414843a19eae)) (q (w 0x249c57c8954874b 0x264e3f986d2900f 0xbc0898b270a95 0x3d5e02780da9c1f) (w 0x25844b787e71159 0x3e5e47c88e1121e 0x2a7cfc0310751 0xd341464fa180a2))) (q (q (w 0x25cc2f788ac9f47 0x22d22f7c8e112c2 0x2a197c32f0656 0xc947cb4fa5975e) (w 0x3cd447c890f118e 0x3d661328f589f2f 0x23dc42a82bd1b45 0x211c77688cb10fe)) (q (w 0x3e9e16a8f829ddb 0x13f2164c2cd0591 0x58c0054a7794ee 0x346e1328d1a9f53) (w 0x247c4b08cd112dd 0x3ccc4614fab92d2 0x3e7e0178f9e9e67 0xa4414582d500ed)))) (q (q (q (w 0x18c423c869e9f5b 0x3ebe52581e70c5a 0x2e221d2c2670749 0x5e25c4c5870d1e) (w 0x46c7074fb184e6 0x3ece2b589449c1f 0x273a7dac60b0819 0x9b467f4fb7872e)) (q (w 0x8bc10d4cff8722 0x99c7d84fb9846a 0x20c6418800a9f63 0x25927ddc57d0985) (w 0x256a335c95d0cd6 0x19ae33586610cb6 0x235c7dec3671209 0x1b4a7e0c8ef1f7f))) (q (q (w 0x173e0fb823f0b9e 0x36c58780050066 0x152435f85890b0e 0x1cac3988023004a) (w 0x17f433f8c85081a 0x1b1c39a8bc29f87 0x33ac019868704aa 0x103430a849b1dde)) (q (w 0x33ae1d08fc3190a 0x25544938f0115f1 0x9943694fc592ae 0x15240118f569f8f) (w 0x1cac35f823e9eaf 0x584019815f0d0e 0x3b1c4e84fc98b82 0x161c7e489929f97))))) (q (q (q (q (w 0xe847e18d130b12 0x3f3e0178b269f9b 0x17ba7e8c5430eaa 0x238448782bb06ce) (w 0x3cd447c8973115a 0x1b1a7e1cfc30bdf 0x27443438fd384ae 0xe847e187431a26)) (q (w 0x33ac2278fcd0c16 0x33ac7e58d1299d7 0x1fc47e24ceb8742 0x33ac2768d130afe) (w 0x33ae1d083fd0bca 0x2b0e42e883d1585 0x32142a14fc38dae 0x150c7e8835e9f97))) (q (q (w 0x3f5637f88ee9f9b 0x3f5e4be89871161 0x144a7ecc2570065 0x4547a84fdb8842) (w 0x3f7e76d8c771fbb 0xa8c005819d0065 0xa8c16a8d5a9fc3 0x3d526adc6d10556)) (q (w 0x32145d64ceb99d6 0x3f8e2fe85b71a5a 0x3f964b08aa5123d 0x3f9e4738aa511e1) (w 0x21545338fe50df2 0x1be44b94fe58dae 0x3f947f5c8f71fd3 0x3f8c2f28fcb0ac2)))) (q (q (q (w 0x3f827f2c3a119d6 0x1bc039806905fe 0x3fb601184110a12 0x152411985550555) (w 0x3fbe1af80330c5e 0x15247bd86291ed5 0x102c28480271ea2 0x1b4c2df8fed1fde)) (q (w 0x3f94228860b133a 0x162433c872b044a 0x1fcc1d08ceb1a26 0x3fb6034800a9ed7) (w 0x17ba7f8cf510521 0x3f943058fe31ed6 0x2a7b5c3a119d6 0x30740054fe38086))) (q (q (w 0x15144bc80411fe7 0x1b1c2c48fd89feb 0x113c7b587430e5e 0x19e41d0899d1fca) (w 0x19dc5704f6b99d6 0x15227eccc850c2a 0x9a7f2c5431fba 0x3fb40134ff39fe6)) (q (w 0x3dae7b58f409fdb 0xaac1518ecb0015 0xaac0ad800a9d97 0x3fca7fbc11101aa) (w 0x1427fcc0cb01aa 0x39fc3164ffb84d6 0x19e47a04ffd8b7e 0x1b34276835f0c56))))))) (q (q (q (q (q (q (w 0x34aa7b5cceb1ed6 0x3ddc74a4fff8cf2 0x942a18c551eef 0x232a800c41106be) (w 0x3bb4801c8e506e6 0x69c1558959108e 0x2c016811900ca 0x82c72486cf0b22)) (q (w 0x3fc1ad8479183a 0x31dc65c8fe51fea 0x1acc3a690010816 0x17946d7864b0e2e) (w 0x11441d08f6b1ffe 0x1ace6758fd90bfa 0x13b46d7835f1759 0x169c7bb4eed8d9a))) (q (q (w 0x315463b8daf16fe 0x125c2078fcb1fca 0x1acc7da860b004a 0x33ac7b58fff1dda) (w 0x16046fc46b38742 0x37e625d8b2699d7 0x3f4476d8fdd0a11 0x3dde1348f0c9ed7)) (q (w 0x22f27dacf0112ad 0x94c1ec4fd1930e 0x3ffe0ba828a9feb 0x1cc4800cdf90a85) (w 0x1a540cc85e2a00b 0xaac16f8f70a00f 0xcc7b8c1970546 0x16bc08580daa013)))) (q (q (q (w 0x39fc71b500b8a8e 0xd7c012863118aa 0x40362db8b8b0822 0x1624390888519bd) (w 0x3b5c2db8b8b1a5a 0x1a3408a8032910b 0x32147e5862b0a92 0x403e3028b8b0b6e)) (q (w 0x404634881e10c59 0x1a7a809c6f911e9 0x5bc0b1469f805a 0x405e7fe800aa02b) (w 0x235c45e82b304f9 0x18bc01881f0a033 0x2ee40028bb30b22 0x8c012854918aa))) (q (q (w 0x1d525d9c41106be 0x113c1af85af0216 0x3f2c2a1854508a2 0xb1c43e501b8afe) (w 0x178a80ec8bd0566 0x16dc346862d0466 0x407e2be8f790066 0x408631582370c61)) (q (w 0x36c73f84c10a8d 0x4096172828ea047 0x173a805c5812015 0x1a545878263179e) (w 0x8c01286051ad6 0x3de4208840f0066 0x8fc0e18ed48b9f 0x945a981f705d6))))) (q (q (q (q (w 0x185c77c86d30332 0x1c845878033081a 0x284c07c84510a6a 0x173c38b8c770e1e) (w 0x161c59385491fca 0x3e547e686b30742 0x1c0c44645cf9e82 0x409e56688909df3)) (q (w 0x3f7c208835f1ead 0x1acc2e7860f08a2 0x15fc7aa45cf9f9a 0x173e7e685cf1eaf) (w 0x1d5422088850b21 0x2e2c806900f0c2e 0x3f362e786b30742 0xd9c807cad51101))) (q (q (w 0xd9c47f50298612 0x235c8148f86a057 0x215453388570f2a 0xd9c3f450298dae) (w 0x252446f890d1122 0x51405b902911ee 0x1c5c50981d90646 0xcc348862f1fde)) (q (w 0x15845d980c10b0e 0x15247f28b0f0aaa 0x10441af80230a86 0x9f46fe829c8fd3) (w 0x1f344d28e8b11ae 0x1b7c0bf885710aa 0x39a40198e8b047e 0x1f347784bb3935a)))) (q (q (q (w 0x261c734836704fa 0x231446f800b121a 0x3e045328bb311ee 0x82c7fe8e490d9e) (w 0xd6c2d487210422 0x14c7a880ff0eb6 0x1d541918c491972 0x1c5c2058c770e1e)) (q (w 0x184422884550fd2 0xe842f28fcd0c1e 0x16a62e78f950d66 0x22523f4cf871195) (w 0x1bfc5d9c8e315aa 0x3c42624ca670fd2 0x25d2624cc4910aa 0x16ac05b8c491e52))) (q (q (w 0x15f43878d372012 0x184458785550ac2 0x11542a185491fca 0xd7c806802308a2) (w 0xe842f28411081e 0x16a480d8f950d66 0x407c3aa49758b9e 0x31264ba85cf0b52)) (q (w 0x37f66d48f9d0399 0x26b47348e8b1f35 0x3e043678a651ae6 0x18446fe8ffd1c92) (w 0x84410a820b1892 0x32140138cb908aa 0x14c7f280ff08e6 0xc8c2d3857d18ee)))))) (q (q (q (q (q (w 0x1c5c38787551a6e 0x173c2d4901b12ea 0x3e5435983a10bca 0x173e4f186d88b53) (w 0x25524bac0831975 0x22f405e82ad0b9e 0x151408581111896 0x115465c85e50b12)) (q (w 0x2c9c23987170646 0x114463b8053005e 0x16a462a835f190a 0x32942a249e39f2a) (w 0x1c3c4f1875b0b02 0x1c5c5108451089e 0x31545938473190a 0x3e5435985a9005e))) (q (q (w 0xcc5e7800a8b53 0x235c56a8ef893c7 0x1ec05b8a650fd2 0x1b5c42a8a670a2a) (w 0x2c82624c6110bca 0x312403b82871fc2 0x5145a989e312aa 0xe842c38a130e42)) (q (w 0x1c3c50886d10d66 0x103c22a84510e2e 0x8c06d85470ac2 0x13b41af84f50822) (w 0x3d5c7a08f950b52 0x104401180db0a8e 0x16a4276835f09ea 0x18c48118e369893)))) (q (q (q (w 0x13d43668c490c56 0x1044012802306be 0x2542624c5a909da 0x3d244514ca58e06) (w 0x23ba778c6a71bfb 0x40ac4684ca5994a 0x242c1b388dc9df3 0x1e547df83089e53)) (q (w 0x23bc7a4c6d710ae 0x27543eb87de9eaf 0x224446f83670612 0xbac7ab88f7121a) (w 0x3047fb81cd055a 0x151c3088b531a8e 0x17942c488851426 0x284436886b30742))) (q (q (w 0x103c22a87170646 0x2c0ad81d90822 0x32943188d4309ea 0x16a436684ed06be) (w 0x1f7e624802d1f2a 0x2fc4238bab1165 0xd441e683d300f2 0x312480587df0eb6)) (q (w 0xc8c011845108aa 0x10442078c6f06be 0x13b427a870f0e2e 0x16a63598f950b52) (w 0x271a359c0ff1a81 0xaaa3efc6d117a2 0x2362459c6d1033a 0x38925d5c8cf154a))))) (q (q (q (q (w 0xbe405a4c49883a 0x23644d188da9a83 0x9a6a3c8cf11ba 0x189c0f285470196) (w 0x1aac10086a483cb 0x251c6d289028403 0x37e42a346279142 0x22cc0054f578e62)) (q (w 0x2b5444648b38066 0x3e6e56a888a9f0f 0x3e7648687e711bd 0x2c9a7dfc8ab12be) (w 0x3f362a285490b0e 0x3ea27f7cda90551 0x25b27d4c62d1b52 0x23dc455895f1f3a))) (q (q (w 0x3e7607c8b0e9157 0x402e13282d30515 0x58a806c56b11d9 0x39fc7d4501b9cfe) (w 0x93e127821aa03f 0x142268bc4791a2d 0x42c2d9502380de 0x151a814c5810a8e)) (q (w 0x23a2815c1190222 0x40b647c88ed0ab2 0x2a614cc2911f5 0x13d4459502f808e) (w 0x40c628f8d8c9167 0x40ce15180a10555 0x25bc4a58afb123d 0x61c5a34afb92c2)))) (q (q (q (w 0x338e39e8ce2968f 0x1b442a48c55161d 0xa2c1778076a06b 0x15644a350378522) (w 0x15644ab503992de 0x232c58088f2a077 0x239c47888f510fe 0x1b4c0ac88369603)) (q (w 0x3e0e13282d71f06 0x16a281ec6e30e55 0x3d422d4cf951576 0x3b6c593903f805e) (w 0x3d02820c4ed1fca 0x68c15145a98b52 0x13b47f28508a087 0x2ec60188bb0a08b))) (q (q (w 0x2a6a3cd4711bd 0x19e477350479a7a 0x3c962bf8f24a093 0x412e4f187df0065) (w 0x3f827a1cf430065 0x1f1e3e382d72056 0x7a47ab8f0f1cad 0x40840194fe1861e)) (q (w 0x413e53a8926a09b 0x644019505192aa 0x16042a350539e86 0x3cac005505581ae) (w 0x35c2c48f569e57 0x24ae2ac892a9eaf 0x370c779cef30015 0x415e2d4835f1b26)))))))) (q (q (q (q (q (q (q (w 0xa2a82cc57f1a25 0x2a82dc2910166 0xd14013831903c6 0x183c82fc40b20bb) (w 0x99c82f506184ce 0x73282fc06b00e6 0x64412a8319050e 0x99c0b8803303d2)) (q (w 0x5c40ca8f42a0c7 0x2c832c2670b76 0x4176133905ca0cf 0x418c69e8eef1e25) (w 0x5c30a8c5520c2 0x1ac82e84970816 0x370c6c6850900e6 0x16a482b84ed0742))) (q (q (w 0x13b4284806b0016 0xdcc482505da0ae 0x418e1338f0ca0c3 0x16a482e806b0016) (w 0x417682b84ed0a12 0x3caa584cbb71611 0x364c6e1860f20b2 0x16a482e8451190a)) (q (w 0x419c30b50598742 0x3f642bf8f12a0cf 0x15f482c90670bfe 0x321462a8d931b86) (w 0x417422885a91f96 0x14d27ecd05709da 0x185472f86151b92 0x13b48314dc984ce)))) (q (q (q (w 0x364c7ec8dc90016 0x41742288503190a 0x2a6e4c5a920ae 0x3f247b74fd99e1a) (w 0x1b4c3e3800b1a7a 0x1ac6c682670b0e 0x15842768c550a12 0x3f2613386d28f8f)) (q (w 0x3f2c64287c71e31 0x13b41d0850920be 0x2c6e485a920ae 0x415c276850900d6) (w 0x99c284806b1fb2 0x1f1e2d4905709da 0x1b4c6c981590015 0x140c3738c85051e))) (q (q (w 0x99c6e487c708a2 0xa3e82b84ed0b52 0x229a3e3c1ef0641 0x36964b289091b4a) (w 0x3726013833d1cd9 0x39b636886cd20a5 0x58c29e85d30e61 0x1b443668fe10642)) (q (w 0x2d9c7378f429e33 0x1b443668f571e32 0x58c18785469cdf 0x1b4436685d30982) (w 0x130c1878ef49e33 0x3c6436886cd0a8e 0x3bd681c892c8987 0x2a726ce4d11b9))))) (q (q (q (q (w 0x16a41d088851cde 0x5f4508835f09ea 0x1044012840f0c0a 0x3cac442c28f09da) (w 0x13b41af84f50b52 0x412c2be84c29cdf 0x415427a86cd0016 0x39bc38b88851e16)) (q (w 0xa3c2fe860502fa 0xd7c637840f0b52 0x13b420880251422 0xd7c27a8ef28987) (w 0x253a442c5a909da 0x217441e8e6f8b92 0x20544484ef38dae 0x261c7798815925e))) (q (q (w 0x6fc0c98b85117a 0x3bce30885e502fe 0x261c40a8d3f11ad 0x7146e78b85117a) (w 0x195c779816302ca 0x514190853d0e62 0x179428b8fe11eae 0x11441af86cd0742)) (q (w 0x10440118079081e 0x1c5c1a0832309da 0x16a4442800b0c22 0xa3c36884f50986) (w 0x6f411f481587fa 0xcc5b581c31de7 0x1a5c82a8fbb1cda 0xe8400588151e16)))) (q (q (q (w 0xd7c63784f5051e 0x16a444284ed1422 0x13d482384c30c22 0x130e2d484ed06be) (w 0x130c3f88eed1e2d 0x29747d544c3910a 0x2aec775469795f6 0xd7c8238f170986)) (q (w 0x130e2d484ed09ea 0x278a40ace1d0da5 0x2c2dd8f430ba6 0x22143678814910b) (w 0x38047a148158b0e 0x1bec4ac48858b76 0x259c648888c94bb 0xbe405f88bd14ba))) (q (q (w 0x2d9c1918341028a 0x13047e285e3158e 0x2fe2dd89270afa 0x2fc442c2731109) (w 0x1e40be88150016 0x18146c98c550a86 0x8c012845108aa 0x1044207835f1422)) (q (w 0xa3c1d083fd0bca 0x178a05fc4c30b52 0x2c2240ac4bd0982 0x16a405f8edb01b2) (w 0x9d436940bf8986 0x130c52ec00b1423 0x2aee05f85a90b6e 0xcc57dc0d70641)))))) (q (q (q (q (q (w 0x2aec13981ef18df 0xe8405f8b8b1a5e 0xdcc48440bf8b52 0x125c7314abb91b6) (w 0x3d925c5c5430a8a 0x16a42618f8f1652 0xc641a48eea9c03 0x398e1398b8b03c6)) (q (w 0x39b64938c911111 0x39b4497902711bd 0x402477188bd016e 0x9c0a2840b00f2) (w 0xc8c775834919d2 0x15fc01981e90632 0x115473185610b0e 0xe84308860f08a2))) (q (q (w 0x9cc00280bf051e 0x3f3406880d71c02 0x401222ac5a90986 0x3f4a674c4c30742) (w 0x1b4a731c6870e86 0xd8c128823f02be 0x1a1c0f483191cc6 0x3f34068827313a2)) (q (w 0x398c76380329cc7 0x18542278ce90b0e 0x380405f828f0742 0x16a42618fcd01ae) (w 0x95411f40bf88aa 0xcc34381e90322 0x2fc3058c851dde 0xe847e680d708aa)))) (q (q (q (w 0x2fe70084c30b52 0x64c15181c502c5 0x2fe05f8f16851f 0x27bc10a89ab1f51) (w 0x113e0f380d713ae 0x79c22789bd0631 0x150c2a289b508f2 0x2fc26185a90742)) (q (w 0x3646808f8c889f 0x14222ac58904ea 0x9cc3e349ab8232 0x33a618786308f8f) (w 0x26f418d4e018a92 0x2c4d58f8c9cc7 0x79c0f6802701fe 0x14fc3e389bb0642))) (q (q (w 0x26ec18d49ab9c02 0x9cc5b049bb8a7e 0x1b3c29f8b1096c3 0x1f1a736cf651623) (w 0x26ec776cd3d0a7e 0x2fc1d085a9089e 0x2fc2278eed1eca 0x26aa777c3a10b52)) (q (w 0x3bbc7368e01092e 0x16a41d0844f1dda 0x3d9205fc0bf0986 0xe842d48b611376) (w 0x16a41d08b611f12 0x130c5888a5c889f 0x3d941d085a91dda 0xe861d085a91dda))))) (q (q (q (q (w 0x11e400585bf203d 0x26d44f780d7042a 0xe844eb85430a8a 0xe8626185a9089e) (w 0x228a227c73b167d 0x3baa261c8d715c6 0x1ccc78b45a98742 0xe8405f85a90e1e)) (q (w 0x315468b904c817f 0x130436343a189e6 0xaec44e45a98966 0x3bcc10d49ab8572) (w 0x65c11f49bb83be 0x93e0ef824e94bb 0x401c30b4d17867a 0x39b61a487169c03))) (q (q (w 0x26fe38b8409137d 0x3bb611982370bc5 0xa64777cfbd11dd 0xbfc1524ef391ae) (w 0x3cae6a28ff09e33 0x9a174c6b305d1 0x254a127c33f049e 0x24ac4a2465b8cb6)) (q (w 0x2c0c20e89149257 0x3d5e7c289089e87 0x3baa34bcddd0d2d 0x2fc1f583ef0742) (w 0x1b4c1868d449f0b 0x3e1438b854918aa 0x1c27983eb07de 0x401c4e840bf817e)))) (q (q (q (w 0x3e161328fac87d7 0xca4f5c34913d5 0x3ea62c385891cf6 0x3eee4a586f911d9) (w 0x245c4678b4711f9 0x8fa7dec8e7113e 0x1d2c3874fd38416 0x3fc619f831c9fc3)) (q (w 0x350280ac1912029 0x2eec6144d418032 0x3eb665c8fac9777 0x152a80fc6870e5d) (w 0x409e279803301ae 0x7ca81cc21506c5 0x411e578831f046a 0x2a825c4750065))) (q (q (w 0x60c3c5504d88ea 0x1c429a418382ce 0x18aa3c5c5050a1a 0x3372829c4790cf6) (w 0x1b441904cdd8cfa 0xb9e1738e90a0af 0x115e2d984570b61 0x13b42868d490a09)) (q (w 0x34423780269a93 0x3a4627985450a86 0x27b26cdc2751b35 0x41661398321047e) (w 0x3da67b486fb1f65 0x3ece18884750a95 0x3d72704c5871c11 0x3e344eb504da09a))))))) (q (q (q (q (q (q (w 0x417623f8d929f1b 0x238448786611c75 0x417e71c86f312c2 0x1b44831c623063d) (w 0x3872833c9b50a8e 0xaec46550699b36 0x13b481842bb9136 0xb14167887aa0d7)) (q (w 0x41be0678544a0db 0x2a838c0730a19 0x41c250ec9c7143a 0x3204514507189da) (w 0x262e276898aa0e7 0x2a83ac06d0525 0x148c4c550778116 0xbc2c08b2a9317))) (q (q (w 0xab483a8bd2a0f3 0x251460286a4a0eb 0x32ec2e3507b92ca 0x41fe03587e0a0fb) (w 0x420616582cd10f1 0x420e3f085231895 0x42c842c0f50281 0x37161048dc4a10f)) (q (w 0x4226276851b0a09 0x36ba845c4730941 0x44c019508d8e9a 0x3c9c8468f08a11f) (w 0x424e4d7800aa123 0x1c5a40fc5bd103d 0x2dec77450959972 0x137c2504ee99cca)))) (q (q (q (w 0x426631f909788e6 0x23bc4e0863f0e2d 0x18fc05f90990dfe 0x426678a86151e4e) (w 0x3cfa84dc0650015 0x369c83f87e11ff2 0x102c2504f3f9452 0x1904239909d89be)) (q (w 0x99c1a28e64a13f 0x41c40398f36a143 0xe0c0194f3789da 0x108c2e350a38702) (w 0x9cc431466f8cde 0x7b401948638b7e 0x2c2de8eb0a14b 0x5d410d4eb190c6))) (q (q (w 0x429e1a1825b03ce 0x38461338e11004d 0x409a854c0d10a95 0x16f423d905319ba) (w 0x3844239863099bb 0x42b62398d3ca157 0x23c2857c6f911cd 0x19f47fe50b18df2)) (q (w 0x42d600590b38066 0x42ce2df90532165 0xd0c0ba82670515 0x42e62f286d6a16f) (w 0x2a92853c643214d 0x33e448a50bb94ce 0x182c2f290bd929e 0x13b428250bfa132))))) (q (q (q (q (w 0x3cfc12d85a4a183 0x1f840398b7d004e 0x32ba2d2c4ed0a0a 0x3ac40058b7d08f6) (w 0x36e2758c86309da 0xb0c1d84db984de 0x424485f50c3864a 0x42fe02985cea123)) (q (w 0x3f0a848d09112a9 0x424484c860b0bca 0x2b6c5084fc392aa 0xb940ba81cca123) (w 0x3e476d87e0a133 0x36bc3878a47164a 0x77c18c50c58e26 0x150c5658546a18f))) (q (q (w 0x432605f84a09597 0xc7a865c2350635 0x2df485950cd84e6 0x5640aa90aaa19f) (w 0x190485650d182ee 0x36362918d8ca1a7 0x1c541f0813b148d 0x310431750d58e9e)) (q (w 0x3f0c4ac4c418d8e 0x435e0688f049f87 0x436643f86f91125 0x436e07d80fd0519) (w 0x3a1a86ec2b30535 0x1572743c4f309ea 0x3ad22aec01f1052 0x202c7464eb58322)))) (q (q (q (w 0x3db4036899ea1bf 0x137484550e18e2e 0x38a465c870d21c7 0x43964cf80bf0e2e) (w 0x3844833823519d5 0x8413380d11dd2 0x33ae011909506b2 0x151c2df862302c5)) (q (w 0x6fc03380f70016 0x42541ac828b0522 0x1c4a0dfcda70046 0x216c70850e78ea2) (w 0x31447f250e981a2 0x191c87490eb80ce 0xd4438b8645133e 0xd44145829304d2))) (q (q (w 0x241c16188bea1db 0x9b41c88e64a1df 0x4372732cb210066 0x11cc4e050f186e6) (w 0x43d62b58e3aa1e7 0x7326dfc4ed1b7d 0x148c28250f78326 0x2c8476f8032a1f3)) (q (w 0x14a422b857d0b02 0xbc40098751027e 0x3b7e0f38d9a88af 0x3e3400550fb8016) (w 0x43fe4e18712a1fb 0x33ae8728ceb1fa9 0x439605f90e31df9 0x38ec73282df11ad)))))) (q (q (q (q (q (w 0x419c2b0857d0b02 0x191c4e180d1027a 0x23bc8728645133e 0x396c42a886d0dfe) (w 0x4c2948457120a 0x253c67588bd0cc2 0xeb485f445792a6 0x15842d5871f0202)) (q (w 0x43fc35380d120ce 0x18d44cf86471386 0x179437f88ef21ca 0xb1c4a789530cc2) (w 0x438c70145ab9112 0x3f52701c751017e 0x24143a88e0321fe 0x2154427886d0b56))) (q (q (w 0x222416386d910ba 0x179467588bd08ae 0x43fc78544579e2a 0x16ae3ad86ff11de) (w 0x115c37f8f0b11dd 0x18443078f0712aa 0x216c7f84ceb9f86 0x23bc77480d10da2)) (q (w 0x3c2438f86ff06ca 0x33ac53d899f0c8a 0x254c33085e50b56 0x3c1c4aa8457129e) (w 0x3c547e186110c1e 0x16ae7f287e088af 0xd1c65c849f0932 0x216e27687130e1e)))) (q (q (q (w 0x4c253dcdd306a9 0x3b7c8494131820a 0x1bc6df4ceb83ce 0x115e22b89589c07) (w 0x15fc732c7410e51 0x2a76fc4570cf2 0x11cc7174fc380c6 0x419e70480329c5f)) (q (w 0x395a849d0af123d 0x382477d50af9a2a 0x438e59f872b217f 0x33aa872c7351c51) (w 0x9c675c345183a 0x115c33c8615212e 0x1af43955097817e 0x9c239908b1e5a))) (q (q (w 0x425a880c0bf0cf2 0x425e22b9101214e 0x3cb40f78f8d18a1 0x42847088d010732) (w 0x425c011802101a2 0x384622b867904ce 0x3e52796c5891c59 0x384622b90e51c22)) (q (w 0x13fa84bc07b0a29 0x2cbc3954fb59f6a 0x207a597c7431d26 0x3824597481f89e6) (w 0x3a4e33c8743165f 0x440e1c785890e5d 0x42fa717ce2f004d 0x99c06890a11a02))))) (q (q (q (q (w 0x42fe3208b7d2143 0x37ac3958e091d85 0x441687286790bde 0x40b2883ce2b0e55) (w 0x4412385c70b0df2 0x115c70886b7217e 0x44160e38292a17f 0x43ae03389c521d5)) (q (w 0x441617591050175 0x33c31985bd0015 0x44140a381010a7e 0x15842c4851500f6) (w 0x43ac39587291c56 0x1624527901aa1d7 0x10c45c4872b0e52 0x2413481710b7e))) (q (q (w 0x255c385832321d6 0x42fc305852f2142 0x190c5be86b90c6a 0x299c42b88690c82) (w 0x384435b86d710aa 0x115c8728edf0cf2 0x19e459744318bca 0x115c70886b70862)) (q (w 0x162423d90b48863 0x267483f8f3f1fca 0x427c27686790a1a 0x2fc84f867919d6) (w 0x1ae622b84310c2a 0x427c35c8f37004d 0x1e2a35cc4310c2a 0x19e401390a70b4a)))) (q (q (q (w 0x44042d545a589da 0x115c2d2802508e6 0x41c430580bf09da 0x169621880bf0d72) (w 0x10343198009220d 0x3cdc8748d8f190a 0x2df4321864120e2 0x10c427685a50d6e)) (q (w 0x344a218c4570cf2 0x18bc23c89e91622 0x169633c81e70c5a 0x38b464146b988ae) (w 0x2c466d38d130016 0x5e41a781e113a2 0x1ae41ae8679183a 0x3ee4019434f88ae))) (q (q (w 0x3824394872b0b12 0x30740bc835d069e 0x1fc422b86b90cf2 0x11e44ee434f88ae) (w 0x277622b8d1313d2 0x1f1a597c9e90e55 0xc825c4d0b30732 0x4294675c62d0d9e)) (q (w 0x16242c386790e4a 0x2cbc22b8b8913ba 0x3445c489dd0b0e 0xd3c22b86792202) (w 0x115c3f88f950862 0x366a1a7c4571d26 0x277636680d91626 0x1c948598cdd21f9)))))))))) (q (q (q (q (q (q (w 0x344a589c3970732 0x34467581ed13a2 0x19e42d28b132202 0x169622b867921c6) (w 0x2dc86c89d511ad 0x51410d852f038e 0x2db40678555004e 0x8d41cd85451fae)) (q (w 0x3cb4588800b138e 0x1b5c42a89a506ba 0x1af405f908b06ca 0x1cd43a086bf1b4e) (w 0x10c41a7860b0b4a 0x275622b87250bca 0x22e4474832f04f9 0x3f5c0298fb51262))) (q (q (w 0x4341ce90490202 0x42cc2df8c1d1ff2 0x1c948458da713aa 0xd7435e80bf0cf2) (w 0x1f3450d85a50e6a 0x115c3a086d710ae 0xe82197c5e50862 0x42c21d0c5bd08f6)) (q (w 0x2a944b046bd954a 0xcbc68985610d7a 0x1b5c42a8a672126 0x182c22b85e50e6a) (w 0x1ca2197c5a5069e 0x115c33c832f0afe 0x275633c87288d7b 0x13940f080231c5d)))) (q (q (q (w 0xcc12a86c71882 0x1af44ea85870b12 0xcbc2d2834f0c16 0x1cba197c4570cf2) (w 0x1d0c2bf8a351c0e 0x9471746bd8cf2 0x161c2724a358046 0x1b1c51a86bd13aa)) (q (w 0x1694197874304ba 0x115c33c834f0c16 0x26742c490b4865f 0x1ae44da84550742) (w 0xd3e19784ed08ae 0x51a2d2cf510fc1 0x1a428381010a46 0xd3c79a46b9819e))) (q (q (w 0x1af622b873512ae 0xca588c45713aa 0x13943638b1384aa 0x3ee439544e58c2a) (w 0x38ba30ac35d0cf2 0x13b400586150d72 0x42cc0bc835d0742 0x2fc272860b0066)) (q (w 0x15fc2c38a350cf2 0xcbc35e8b110b12 0x43141a784570862 0x359a1a7c32f0d7a) (w 0x13b44ce80330e86 0xd3c3a19103065e 0x3e52197c4570cf2 0x2a1a7c32f0c7e))))) (q (q (q (q (w 0x13961cb843190c6 0x2cfc33c89d10e51 0x115c19786b7069e 0xd3e0968d30865f) (w 0x1fc230ac39b0e55 0x3292357c7290d5e 0x1c0c7f346b9865e 0x1b1e552894e8d7b)) (q (w 0x3baa35ec6bd1ecd 0xd3c44947f18e6a 0x28d6487894b11c2 0x250446b834f1111) (w 0xcbc3f84b11920a 0x24ac4b4432f88ae 0x24ae003847e8fe3 0x24524b4c9e10b95))) (q (q (w 0x2cfc4e846c78d8e 0x288c3944b2f8d72 0x1ae468983991c12 0xcbc5978457065e) (w 0x14fc250432f88ae 0x288e5be90528d73 0x2752197c32f12a9 0x11e486f4b2f8e6a)) (q (w 0xe5c22a8eb09713 0x28a260ec9d10d0e 0x44c7a845a58b4a 0x14d2620ca290fc2) (w 0x337628287e100de 0x277e5a389df1c49 0xe343974ceb883a 0x1d844634d138d0e)))) (q (q (q (w 0x8c56547619262 0x1d563aa85a49acf 0x1cc2708c25907ad 0xb947d14e258226) (w 0x38be1348f389c5b 0x3a4e17281710525 0xcc046826514c9 0x3ac621089e094cb)) (q (w 0x1cc276fc68f1785 0x11e44054ea39d46 0x187406585469e5b 0x2e363478b8c9e6f) (w 0x23ca79cc7451ad9 0x23c447a88e71346 0xbc016869a9e7f 0x3e8e25d869a9ecf))) (q (q (w 0x230a7dac2d5011d 0x37627dcc90b064a 0x3f9e22b8731133a 0x1f2280dcaab1179) (w 0xc240a781dd182a 0x406c45e8d07064a 0x1514060890503bb 0xe7a3e4c365043a)) (q (w 0x1e5439887c91c2a 0x186447788610eee 0x1f2642b87cd1fae 0xc2260ac36711ad) (w 0xc9486181dd043e 0x87e3e4845683bb 0x2c01981911c5d 0x188431180cb019e)))))) (q (q (q (q (w 0x150c2399095133e 0x87c2a28da7133a 0x115c7ca81ab1fce 0x82c0f84191a172) (w 0x1c5c3168b8d1cfe 0x15046f68308843f 0x47c02981010182 0x1b3419283b30b9e)) (q (w 0x21843bb8795117a 0x24143e4c6d710ae 0x22f41618904971b 0x1f2416188bc9bdb) (w 0x267c38688ef120a 0x1b341cd839d043e 0xe43d947c986ca 0x21843bb8d070b9e))) (q (q (w 0x1f3480d88bd0dae 0x24143d9c6d710ae 0xc24013814b01c6 0x7641058e2b0206) (w 0x292c10f832316a6 0x1e541b287170c5a 0x14dc36b885711de 0x267c3868b8c8417)) (q (w 0xd9436688ef0416 0x82e0d587c91fae 0x87e84a84730c55 0x267c0058171037d) (w 0x1ca4398820b043e 0x1b3436884f309ea 0x115c7ca85e50322 0x82e39c87288323)))) (q (q (w 0x6467ca84570322 0x1eca10fcd0f1cdd 0x1f341d981dd01d2 0x21843bb88570f2a) (w 0x87c60a85cf0dae 0x1f34482885d107a 0x40c45e86d710ae 0x3f5c30c85370066)) (w 0x420c860421f91de 0xf93 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396314603143186),(6,54503459588680595321252577305183174697),(7,29319255323512129057988617),(15,224855228514332),(21,222656339492894),(29,188022796804115),(30,15975263202939601338387),(39,128658296758419),(42,11363487116369768685587),(73,122607761555607),(95,129758010237125),(105,873801142920011931),(117,11806208975238511067165),(118,102770500966292360578662429),(119,186922681475101),(121,186922681638989),(145,279803768318201326599965736985),(151,58488323967010291819139297937610440727),(152,10625756950164750401559),(164,77380661272200542113988760),(168,1914052933927075875),(185,9335002860335821774996),(193,15237474504785585840163),(200,41210895664720308037202393099188641913),(216,49186790657699912006230327920691535896),(217,465555464738501517930714422104612277714985),(223,42041602309901984393597499592821473437),(238,29233534382872013802842290333625170862597824905242),(242,591806371361654900072893407391),(250,1053946229137195179),(255,89464347849000257130405926),(256,13577312605488242360365),(259,11806407135271382786080),(261,1148557009174118593),(263,594281343638898662748470952072),(271,1520411445427493650386142658435129501132977373623211229224),(272,11806208974138999431207),(274,1148550412104114359),(289,61146779990770796269605926965264760860),(291,6491103965106261146749767719919624),(295,71334150498142738969821340),(327,576948369626382439260745965731),(349,6863008542919232012345),(356,36574175444388093037453337),(364,869295345141883030),(365,869295345343127705),(369,1153058408301519001),(371,7527140876319328665753),(372,5192913417964245189371965295730834),(404,2292152470063406320357208804917278),(406,11363460092572981370921),(407,1117025214377279707),(415,112163139592379),(418,112162871140533),(422,112163139592373),(423,84628386334139107678298132),(426,9445872496855834173626),(430,1135012671898730676),(431,14228742341),(444,11437553315291882373142),(446,38084041293694983679098910),(464,129758144454851),(465,1153060607727722706),(466,918837140468826260),(479,111613651992722),(480,8302034751046783852729),(498,188022797148227),(501,77077544414130789731057833),(511,56494056013015842981386567069385064466),(512,102770796199776928974577734),(523,188021387845654),(525,99135754595091017147949064),(527,252563646918799811048087240722),(536,8781708631663558746258),(545,8707786551778684231817),(547,1008926177526521949),(551,1148554810351902895),(554,9408897946114548261011),(555,1144050660432199899),(581,1148557009174143198),(595,13577312604388730855503),(596,22951878678),(598,22952140879),(599,126941269766614630185648198),(609,13208688504274579947623),(611,1004406083547447455),(613,12986944728738533318729),(617,33852911673072115048103966),(626,77077802709064273244840082),(635,119860996235427),(651,140204713017569),(680,1148549312391266462),(682,102265051635863),(686,37480242601799905119141916),(701,38084705520614419095470110),(709,139653010940122),(711,124258908283043),(722,8191340774156578275486),(724,9445818463006825767088),(725,8080633286467692036282),(743,4464580473188065386516),(759,76171477256715677839311016),(762,631425591512845709467268415678),(763,131954818482281),(778,1153061708312797359),(787,6490965352094321722996128225886240),(805,16980517057),(806,138554573168874),(807,145690525548574),(809,138554371817629),(813,131949919068267),(821,1080992568865448047),(823,1612358492567167055),(825,122110399611678914249343022),(833,1085494518957334697),(843,623994323983120713868731285572),(844,1396185707835744281),(847,9372026984762097385631),(849,792358093870198121375482757176),(855,9445881522748665962718),(857,9445602264932790018197),(860,71334851591522677130035355),(862,12618626915187398492254),(867,188031925026910),(878,4464580490782197587993),(888,1153058407294771353),(899,14499708363665591451706),(901,940910600448620940967193444412),(938,8597182657876746256542),(943,213859441066002),(944,102767992781118714835337241),(945,216058464321554),(946,216059135492124),(947,218257487577106),(948,220456510832658),(949,174277693636636),(950,224855362748446),(951,64383048409762013009870901),(952,4464621025928227291209),(953,3481897),(954,544986138151419924),(955,3547457),(956,1544788004811014176),(959,3252489),(960,213310356422684),(961,2878034374362090684444),(962,217708402933788),(963,220457316237342),(964,222656205258780),(965,74961665916834213485117621),(966,213860246470686),(967,1148549312391004318),(968,217708537167902),(969,3514711),(970,3416379),(971,869297544769216676),(972,3416411),(974,3219733),(975,3252501),(977,1541641414099589639752234892959762),(979,23576045938027306682605586),(980,3350807),(981,2547993),(982,3514649),(983,3186971),(984,3219739),(985,134703044662309590671889574474890532228381922872754203),(987,23576414872910430543773720),(988,2367765),(989,124259512279187),(990,3219787),(991,3252517),(992,1139516821147672730),(993,9408686257138100986026),(995,1058450378587398298),(996,8080633281519486927003),(998,3416373),(999,3449141),(1001,11437274092115052650521),(1003,3449143),(1006,11474167581912007639088),(1007,8818561601159636050084),(1008,120410819035284),(1010,188022998655046),(1011,34155954726159423440871465),(1012,12618410716013783662650),(1015,2695489),(1016,9298212978621948969053),(1017,13020618931),(1019,3219781),(1021,2679109),(1023,3252551),(1026,3481929),(1027,1117009262800502852),(1028,96717644530287597978984473),(1029,1071985919098699949),(1030,8302034751047589240992),(1032,29319919527918514207105053),(1033,3449173),(1034,1040455773703495846),(1035,9445872513348911407290),(1037,3449175),(1039,1058466322244468931),(1041,96718234826097957422948393),(1045,8670956121723435049160),(1046,124259512377522),(1047,2892119),(1048,67103463608383189422661794),(1050,3514721),(1051,6789217068525479542932),(1052,13245271212161739063376),(1053,3449191),(1054,3481959),(1055,3416427),(1057,200665972703260),(1058,959367887847751827),(1059,2080827),(1061,70125077064037075755761816),(1063,3481969),(1064,76171182144862937689981130),(1065,614090803816416128959495078054),(1068,4464548966684787482649),(1069,1153060607526346933),(1073,1071985916682657955),(1074,76171182144862936817508547),(1075,14631256189),(1076,3416445),(1077,124259109609619),(1078,3383679),(1079,981884784526180375),(1090,8523323606392395554974),(1099,4868347815329774526725513747595316),(1109,5030631862444790263005949436297276),(1113,542281515644913593256714158230),(1173,1053955576194228371),(1178,7084410014100092207255),(1183,17047716058),(1204,886396504000022855628754444311),(1210,31132459540458438559776791),(1212,112161730027669),(1213,136355549855849),(1214,864790092622274615),(1215,864791196093849657),(1216,58035376137026914900451385),(1217,8855473099851233566804),(1218,7084369471803746623542),(1219,9150449851756030926901),(1220,206716307120231),(1221,8080633281519486935193),(1222,7859263336088862007444),(1223,8560329690579088072873),(1224,1693419987928932408),(1225,124258908389559),(1226,215509513912350),(1227,2877989338365145890834),(1228,31132717844420014532444178),(1229,68312389428000567644946627),(1230,1148547112294301903),(1231,139104127639708),(1232,1860047126223708230),(1233,544997684500291657),(1234,3383607),(1235,986394981894971547),(1236,51176819464275359883681238952865660946),(1237,864783495552507959),(1238,15772442770),(1239,1062978719374139562),(1240,13208377722364784074790),(1241,140203773485214),(1242,8670969634171383144620),(1243,9335119983616034562203),(1244,25300811798),(1245,39549320100205198233345256197312585897),(1246,13020651699),(1247,76473265913203121821540508),(1248,139101912670395),(1249,1139541013624758459),(1250,120410684539026),(1251,14698569890),(1252,2810197),(1253,129208120131762),(1254,18740564065547416613625876),(1255,1148540515224240286),(1256,140202699612334),(1257,77078356129423425445265579),(1258,1153061708514549982),(1259,122060489056403),(1260,66196437103191451556372634),(1261,4543809454630866704214562509619350),(1262,71032767724088454567911571),(1263,31132533394999174846930985),(1264,3800380596242677555223),(1265,71939609590682877617750162),(1266,1148557009375576286),(1267,1148557009375445199),(1268,140201558532283),(1269,9334908288042316177562),(1270,986401580642582683),(1271,999919526484598963),(1272,140754468577483),(1273,1067473522304589978),(1274,7010605019008228155546),(1275,66196474005686798230347930),(1276,1148548761763037371),(1277,130305752391836),(1278,986401031960510622),(1279,1148554810352320734),(1280,131404995747998),(1281,1121523314097201315),(1282,1071985917487964323),(1283,1148549312122773662),(1284,1148557009039663285),(1285,188023401308239),(1286,25703465030),(1287,1612476690067152975),(1288,124258908332179),(1289,140204713017537),(1290,1153058409375342775),(1291,299615645646431287413496545328),(1292,1121515067961417897),(1293,3416405),(1294,1017933925329576098),(1295,824258248953872534),(1296,139101912703165),(1297,8892389113699948421276),(1298,12987016787982040137801),(1299,544968544019193892),(1300,122060489269402),(1301,869299193969549462),(1302,1153058409375342773),(1303,1153061708514517182),(1304,972894631594926275),(1305,8670969634171383308442),(1306,5679698678509197818246021157158932),(1307,1139515171880214682),(1308,77380144655278989020307616),(1309,1058466323049767066),(1310,138554573144173),(1311,113945723119687133609558057),(1312,3449209),(1313,2629943),(1314,972894631594926281),(1315,139104396091548),(1316,240186059693386569948638650393),(1317,1062978719843868847),(1318,1153058409979633880),(1319,113262516822174),(1320,1153061707843354831),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1148524020133961878),(1324,140754468479157),(1325,8080529691030267969683),(1326,71938096854073946102120617),(1327,12987016787982039982112),(1328,140754468872373),(1329,1612349146718330953),(1330,576942324997284367764408311961),(1331,3383639),(1332,423388948212531220),(1333,13577871053491706396720),(1334,1148554810352296158),(1335,25300811846),(1336,77380440014875341092094105),(1337,120410684801186),(1338,544992735221284884),(1339,4464580490782197710904),(1340,1585320401323122720),(1341,1153060607526346945),(1342,70124486727690471777525896),(1343,206716306726967),(1344,70124818809618394554597512),(1345,206716306726965),(1346,76473450290568017609162921),(1347,1148549312122568862),(1348,71939646596776409353797790),(1349,9334921797192333541524),(1350,68010047216050380687458440),(1351,1153061707239137463),(1352,77380661380308926490812592),(1353,140754468479133),(1354,77380144830941916288123055),(1355,77077581330120440196440217),(1356,8781695141208057569443),(1357,1085495069048692899),(1358,1044962120431952035),(1359,70126220802705891154796680),(1360,33854018603831621241389086),(1361,11363577191111565156377),(1362,188023401332809),(1363,206716306628633),(1364,8781690634857973596329),(1365,11363739320698083385380),(1366,11806208973589176557600),(1367,1531270607113986073),(1368,96717644530285399425548319),(1369,11806208971939237896224),(1370,1540287702308937753),(1371,29319329160039565072105505),(1372,96717644530287598515912729),(1373,8633941017688607113279),(1374,77378373745326066475860128),(1375,111225344855152483302449200),(1376,111225344864161882050404425),(1377,13909899000347066622056),(1378,106389641527148871533731865),(1379,8781690634857772146851),(1380,1153058409375244457),(1381,8191340768108593004700),(1382,3468370724814762450969),(1383,1585320401323122768),(1384,111225344864161882050142249),(1385,855787295843999891),(1386,188022797033497),(1387,544992736026779670),(1388,8560311681679344820360),(1389,128658297348243),(1390,2810167),(1391,12986944728738600034325),(1392,1071986469458731210),(1393,13208364209916567019561),(1394,11363577186163292930073),(1395,7969930299079226622021),(1396,70124486750212318741995656),(1397,959370086870974611),(1398,140754603065407),(1399,13208377722364784074822),(1400,855787295844245658),(1401,1148557008100139191),(1402,93695551400730004187185207),(1403,572008834085085209),(1404,544992735691186244),(1405,8080529691030267969695),(1406,22952861790),(1407,68312057278507104712540306),(1408,4868357730335400622956250915389498),(1409,495453140528382022),(1410,508965588677935177),(1411,1148557009375518942),(1412,1040446975664152722),(1413,1153061705091473566),(1414,58337681405927365620793497),(1415,837767947586076827),(1416,84633072379160258322825236),(1417,1085480771773603998),(1418,1148554808674230456),(1419,124258908332215),(1420,1153061708111864030),(1421,855786745819873430),(1422,111225344855152482161532969),(1423,1148557009912447198),(1424,65288783480752204265234568),(1425,631425591512845717163984273595),(1426,1139543212782231701),(1427,128656686538949),(1428,128657827389637),(1429,8634076146023695745178),(1430,68312057319041700516495506),(1431,1148557009375551710),(1432,1148531167496429726),(1433,7084401006900703273116),(1434,1153061707239055519),(1435,1148531167630713006),(1436,9445881505703886594222),(1437,77380661380308926557708457),(1438,1153061708312830127),(1439,1153061708514156719),(1440,106389051217826614434390085),(1441,1153058409979224233),(1442,11437274092115052650534),(1443,11437445232199628939305),(1444,1067476271016558792),(1445,1040435979809480854),(1446,954867035053138066),(1447,64079857656643871470452882),(1448,1148554810352271576),(1449,923343489412317364),(1450,1585455091832971296),(1451,1697890048626040868),(1452,544992186069491734),(1453,131957302050973),(1454,945859288190328995),(1455,1040435979809628329),(1456,1058450378654703779),(1457,1008928922883293336),(1458,66527433572374),(1459,855787295844130979),(1460,60755311598650549368701076),(1461,12080996517),(1462,116560313409685),(1463,1396146674501820463),(1464,3121495),(1465,9445818464106941358256),(1466,1396176911138742319),(1467,93695846661227923003342903),(1468,1067481766225600674),(1469,9335110951675620638893),(1470,132507057873052),(1471,132507192090782),(1472,9408839380075791401135),(1473,855787295844024467),(1474,65289410679062857581273236),(1475,1396149973036736537),(1476,589330491430671611160809824443),(1477,8191340772507377950892),(1479,1035927981531652261),(1480,65289632134584929007206536),(1481,65289410679062857581273238),(1482,9298082356639026282652),(1483,7647047844221995566671809110065212),(1484,8523251548799699968169),(1485,8633891473697612832933),(1486,136347026006057),(1487,1071984270166769859),(1488,122607761547410),(1489,65289853509026811628535944),(1490,122605748281490),(1491,129206710722738),(1492,129206912049330),(1493,12618608884295005880374),(1494,9482711950605160300746),(1495,129206710608035),(1496,139653010940079),(1497,12618716960788445118558),(1498,127008828047506),(1499,15504007314),(1500,1004404981955256466),(1501,9371810782839703068731),(1502,126458804101314),(1503,1080987070838218952),(1504,8338932739496235008195),(1505,16913350842),(1506,8892402627248079315142),(1507,71939757146614470708412578),(1508,8670987650768714547362),(1509,8892402629447102578844),(1510,72846562340430663319314588),(1511,1071983718196175011),(1512,8818561578617231671459),(1513,819747501359702073),(1514,7859182271295569412253),(1515,72846562344929316084162736),(1516,34155733437280435375947804),(1517,8560293671679284551816),(1518,8781713157803979694253),(1519,139653010899039),(1520,14631256191),(1521,819754099503210553),(1522,864790095776915513),(1523,23576414872910430543740949),(1524,140754468577477),(1525,77380587525766542479900867),(1526,1139541013624791229),(1527,140754468823233),(1528,1153058409375260825),(1529,1148554808472903833),(1530,14630527071),(1531,1153058408100192409),(1532,1153058409979633848),(1533,1022421581367271574),(1534,70125556787483129102762137),(1535,8560329705973391835302),(1536,96718234826099056934559785),(1537,4169428084752600760393),(1538,8855491107651666583633),(1539,96718234970215894344867865),(1540,1387144422915153961),(1541,96718530190178667869995049),(1542,109962438058089),(1543,11363739317399145783337),(1544,1769967986112372780),(1545,1085496718383702214),(1547,207997502350661949616833077266),(1548,7139715218935050282448371222577180),(1549,96717644530287048760139807),(1550,77077913389544660568547515),(1551,105557210390581),(1552,1531270607113986067),(1553,4464526443736432287763),(1554,164712784203381060304669810682378391371804),(1555,3394583748519991353364),(1556,9371810782839703584831),(1557,29319587364915352709799961),(1558,113262651236535),(1559,102266125508775),(1560,188025011970070),(1561,6641512467009475346465),(1562,17181941821),(1563,188025011429401),(1564,1531274456545533971),(1565,1071984270166614182),(1566,188022796754963),(1567,106398090135934631783112725),(1568,8191340774156578316474),(1569,7859159740101682217107),(1570,111613786210450),(1571,139103993036956),(1572,1612345296346865705),(1573,98966449619093),(1574,855785096552505507),(1575,8781690634857772146863),(1576,1058466322579734674),(1577,1585320401457225760),(1578,120410617757855),(1579,8080619771269286658197),(1580,959377234770280594),(1581,1076489519061647518),(1582,129206710583459),(1583,129206710624419),(1584,1058461374173601938),(1585,111225344864161332294426697),(1586,1040456322787778709),(1587,12987016787982039982109),(1588,96717644530288698228908057),(1589,1053954476615459010),(1590,128106796474565),(1591,66196289538246061134823594),(1592,117112149917858),(1593,131956831412335),(1594,111225344864159682288812109),(1595,120411020501140),(1596,12986944728736788094997),(1597,188022797180995),(1598,111225344864159682557222981),(1599,8670825501388973662362),(1600,7859258839086237180056),(1601,8670969634168966987923),(1602,13624737989),(1603,972894631594909896),(1604,13208364209916566904867),(1605,1121528813870317752),(1606,13624737991),(1607,8744621485983115149468),(1608,544982288182976537),(1609,140754468872348),(1610,1396146674501804054),(1611,869297544567750809),(1612,1121500773102297254),(1613,1148521271623344298),(1614,77379554463061318086918296),(1615,117579473290164895983525910),(1616,111225640025578958186094633),(1617,586854307718535750471763902618),(1618,1917114),(1619,855786745484386458),(1620,8744603470484557111450),(1621,9445818456959042003104),(1622,126457663250629),(1623,986403780672577693),(1624,12544222869319833788441),(1625,1153060606049755323),(1626,140754468511931),(1627,9445872513348911407301),(1628,139101912670389),(1629,3800349060048760324114),(1630,7859159753297432559769),(1631,1008928924963709084),(1632,581901641568073349944506171554),(1633,8265127738905403334812),(1634,1121515067961442473),(1635,1148554809076883643),(1636,9187528014427953094850),(1637,75264413961645524434567334),(1638,1535780805556273184),(1639,29319919527918514207105049),(1640,1612350796187099209),(1641,1153058408301404313),(1642,72846340790327503502999688),(1643,57732997009081030029770888),(1644,1148557009375469775),(1645,1004406083547381919),(1646,614085967412080322051306979485),(1647,1148547113099509926),(1648,12987016787981905911881),(1649,1148554809278423230),(1650,7646748228274855644839621587116095),(1651,9334921800491271078058),(1652,71335294344902343942168731),(1653,3800358077695053455401),(1654,188022797033503),(1655,66527433375766),(1656,66525151559702),(1657,5050909321196418182810300444950690),(1658,4612122914324849532953),(1659,170980366802969),(1660,544992736429457481),(1661,4464404833902378024992),(1662,1396151622304178207),(1663,579413671530262612657850040474),(1664,9408897926320587399322),(1665,636378258401029237659779039388),(1666,36573585004460896585949213),(1668,96725429056287803458363437),(1669,1139513522209980564),(1670,1148554810352263384),(1671,11363464596172608692259),(1672,69520023853916902279889046),(1673,9445881516150320799919),(1674,1148547112294277310),(1675,8707732500335073534116),(1676,1139547610493231288),(1677,918840439138066596),(1678,188022998654998),(1679,1148557009375445182),(1680,1148554809278374072),(1681,1153061708312830135),(1682,7121303500596230414482),(1683,1540287703919845449),(1684,10403119255),(1685,1148557009375576254),(1686,1153061708111863998),(1687,1062978720179380399),(1688,10330428913095199105044),(1689,1148554810352115913),(1690,1040437629345521833),(1691,139103993340097),(1692,12987079847173117616205),(1693,1720444884026400799),(1694,1062978718233223331),(1695,4464580473187998277668),(1696,41210124826677110246065858751696650388),(1697,102266259726501),(1698,851282594758877330),(1699,74962256307231159481712694),(1700,66196547842207636906016914),(1701,130305551278274),(1702,34155032438498081972142108),(1703,616564567499791583493427069064),(1704,633902376145702137967353725074),(1705,851279295821291666),(1706,7785354762053322211474),(1707,12986944728738130567197),(1708,11437274093764252966950),(1709,8228198220861722239142),(1710,1040442028197167250),(1711,76171071441878296795906217),(1712,5111756551216446610158013136617644),(1713,767598993767958985974502326310),(1714,13020602547),(1715,8191340769758934417566),(1716,1153061707843117231),(1717,1148557008704118959),(1718,1153061707239137439),(1719,8560329705973458952358),(1720,8781695141208057569449),(1721,139654621249656),(1722,9445818456959444754633),(1723,1153060608734486709),(1724,140754468872379),(1725,981873240057274514),(1726,70125372288515545213763736),(1727,38085258972482823352860702),(1728,918837140670292132),(1729,8707921672961711890595),(1730,1139515171880214698),(1731,1153058409375260841),(1732,70126184012814281074090120),(1733,70126220726137000102748296),(1734,959382182841196697),(1735,130307363242181),(1736,124808261599429),(1737,120410080764051),(1738,999919526819938458),(1739,74961665934850261261656211),(1740,11363757331797856657428),(1741,986391685037899923),(1742,140204712927420),(1743,126459072594119),(1744,569516497928940579173858312344),(1745,1860020734723022873),(1746,6490965355116636272038198720790560),(1747,129207516225731),(1748,131405465313438),(1749,42206883551859567470766568871793246362),(1750,188022797099039),(1751,140754468872427),(1752,94569275646117),(1753,1585326998728319008),(1754,140204712665269),(1755,7859218298442515480729),(1756,855785096552456355),(1757,7859159751647963676825),(1758,8781713157805590405283),(1759,986405429872631956),(1760,37479504587904174864564252),(1761,139104060137653),(1762,11476992165),(1763,819753550150434983),(1764,61662338099345285281243292),(1765,7859128224800700661913),(1766,810737553594581141),(1767,1148520721666203814),(1768,616564566319127896384810942600),(1769,140754468479163),(1770,70125113957525223174881433),(1771,70125113957525223174865049),(1772,140201558532279),(1773,574474002033287802400930152614),(1774,1917053),(1775,70125667485961969869537416),(1776,574473699432992604957456220296),(1777,29319587364915352441364505),(1778,8855513644349823500479),(1779,1153061708111528111),(1780,1153061708111790287),(1781,1153061708111470767),(1782,105565196853305),(1783,9298023808193998979221),(1784,855784546662473897),(1785,999919528028291269),(1786,131956429430987),(1787,8670956116225205797063),(1788,131407344656581),(1789,70126220762172394527023240),(1790,105564391481393),(1791,75263602169766953224446100),(1792,5172628539734807906794770336891055),(1793,986405429872664729),(1794,9445746390017477181599),(1795,140201558548671),(1796,1153061708514418895),(1797,74961665934849711573115017),(1798,72845197051658138817970329),(1799,8634062630276407222431),(1800,58337681405931763935813792),(1801,999919527893917855),(1803,864779649745617045),(1804,1148544913472209071),(1805,107212988154007),(1806,106665178718354),(1807,9187550532427431878822),(1808,7637866384454172639403),(1809,119860459299015),(1810,1148548761762652315),(1811,139104932946113),(1812,140754468823221),(1814,7527140876319328641172),(1816,767559398163359709213340713015),(1817,767559398163359709213340688439),(1818,549702808134476043133176184978),(1819,71335294344902343740719266),(1820,139654890127472),(1821,14093884489946221781047),(1822,8301994215352340856980),(1823,1076460377775333538),(1824,574474001000288147571924598946),(1825,1693489815441162361),(1826,76473229060259465408258235),(1827,999919526887129244),(1828,9335124487216131555484),(1829,1067454278904684692),(1830,9372026958920352137279),(1831,1067470223769706644),(1832,1067477920552427668),(1833,633902376736029476273035395222),(1834,140754602672223),(1835,1148540515224502446),(1836,8744603467186022228116),(1837,13872496541113814360117),(1838,1693419987324641305),(1839,873797844854939794),(1840,9408884439712907468966),(1841,873802793932513434),(1842,1148550412104376542),(1843,9150593986731289845845),(1844,959382182840967315),(1845,860282098304696475),(1846,139104060137645),(1848,139104395993275),(1849,140204713058491),(1850,594283158614169680468738654371),(1851,7859263338287885222045),(1852,539799590273130441112164728978),(1853,1153061707843092655),(1854,1153061708313141441),(1855,1058459173606678686),(1856,1148550412171067550),(1857,6936804533563976655011),(1858,1148544913472151727),(1859,8080624264973510844568),(1860,8633941001195530043449),(1861,864791194214801465),(1862,8670969634171584471212),(1863,8523224525002509721750),(1864,999919526887252140),(1865,7121289988698977624212),(1866,71939794188730202393526444),(1867,9372026979805838426182),(1868,8560095491302897246344),(1869,72846488553457668425375913),(1870,1148548761762881719),(1871,1040432131384615062),(1872,5030592242923662081461603888447636),(1873,631425591512845717163984273591),(1874,140203773452446),(1875,9408879910273146044591),(1876,140203907735710),(1877,864795043109781656),(1878,9371954865034578108441),(1879,113262516986039),(1880,3800380598991456624663),(1881,9408668240539762811033),(1882,58337459986447837324140680),(1883,1148557009174143183),(1884,9408879922918737649830),(1885,8523301092793580413097),(1886,9482639886412710297796),(1887,959382182505422999),(1888,7010591510958125162646),(1889,1148531167496429742),(1890,7010587004609718722710),(1891,1148557009375183023),(1892,1153061707239243959),(1893,41210003132221906298417061860935516322),(1894,140204713058485),(1895,70125519893996081396629640),(1896,6936804533563641110676),(1897,36574175493945281862967337),(1898,1022418282630906004),(1899,1148547113099706558),(1900,574472490285780533497394913416),(1901,1053962723623739546),(1902,72846303896839356083912840),(1903,1148556459485290682),(1904,855786744947359891),(1905,12215083159),(1906,596759038692808011505621967018),(1907,72846562340430665466871964),(1908,76473229046740420121813170),(1909,2064618),(1910,1040455772025512107),(1911,105565599031351),(1912,111228259710937055728861288),(1913,11437846119095172792358),(1914,9298240000219713241181),(1915,9445881505704759148751),(1916,7822284278442500808763),(1917,1148531167496462510),(1918,139104060276923),(1919,138555110015096),(1920,123159530414173),(1921,2080893),(1922,524943402849046212464709173394),(1923,2081020),(1924,15033426015),(1925,76776124715054914449703099),(1926,127007687327907),(1927,1148538315395907738),(1928,13872816334623797616744),(1929,17047716074),(1930,1917055),(1931,2081002),(1932,5030513008111428601936143814164630),(1933,1080990367828803655),(1934,1144052858850607199),(1935,9187325324955051434147),(1936,25234964584),(1937,13872816333525359730792),(1938,9408924968811824349392),(1939,2064511),(1940,8855301946572114747451),(1941,56221729135165843711418514),(1942,8781708649257691111597),(1943,534854176828936405283429826696),(1944,8781690634858577576099),(1945,108207716346633461786116148),(1946,1523837),(1947,72242062537133004437053597),(1948,1148541614937350303),(1949,120410080796831),(1950,139654889685116),(1951,72544183289042124493758522),(1952,2080954),(1953,900780405593792606),(1954,105565196886077),(1955,7637816842660053696670),(1956,475423985674958964376979456026),(1957,120410818994335),(1958,5111761502069724779916363251548254),(1959,127007687401635),(1960,102265185853589),(1961,4464494907544125743129),(1962,17047568570),(1963,108207716346633461786214464),(1964,7121267470700773654676),(1965,122060489179298),(1966,1148538315395907746),(1967,9334921797192467783828),(1968,1693419987324641335),(1969,986394983572717723),(1970,986399382089195682),(1971,1080995317913796767),(1972,15238064573655765549183),(1973,579426366395197319718595240122),(1974,6936791021115222990996),(1975,72544183289042124225577054),(1976,57430728741762815776506011),(1977,113263121064133),(1978,8634076146023964197061),(1979,127007687352483),(1980,128106930692293),(1981,959373385405841557),(1982,7969952822024897732770),(1983,100067638714425),(1984,106663500767381),(1985,9187424405246566531220),(1986,64080005239605309669081234),(1987,12618626872300136022071),(1988,999919526820143266),(1989,139654889177147),(1990,986391134409572499),(1991,8191340772507377950882),(1992,1058467972921122978),(1993,2064443),(1994,2064570),(1995,623994323835375603601286529192),(1996,100065759666233),(1997,12618608857901358104631),(1998,851282596168188059),(1999,1144028117624897718),(2000,63475763668198435427893396),(2001,8855513644349823475886),(2002,1058461374173585554),(2003,824258248618221716),(2004,9445881510652829982910),(2005,108208159095515029616263292),(2006,5131974577962498742421677506003090),(2007,42207857228854686786719678552132247725),(2008,102816351060133),(2009,549711573879897606298606723251),(2010,6826119565520749650066),(2011,9408843900718117511326),(2012,8855301945472603103291),(2013,138553499009120),(2014,767592344971126034494074978376),(2015,5030607092158840253081118258462779),(2016,105565600006207),(2017,873797844385079445),(2018,9298276029016732139588),(2019,124258908299445),(2020,124258908332213),(2021,999919527893991621),(2022,9408893440315293737114),(2023,128656485163167),(2024,1116998272919437369),(2025,71938096881095543866368166),(2026,1523839),(2027,9150449851756031451193),(2028,1040446975664078994),(2029,188023401332803),(2030,122608030015637),(2031,70730388681719761126072506),(2032,139104932954305),(2033,106664641708181),(2034,986403780672569493),(2036,138555109081147),(2037,138555109621880),(2038,7859231816388424515733),(2039,72240918636317558076326038),(2040,7527140881267734954138),(2041,71939794188731302441877650),(2042,77378373754336014710988969),(2043,542276377119834874530239864987),(2044,589330793994154389098380648603),(2045,7748447747163028619411),(2046,8781713157804248031390),(2047,6936804533563976687785),(2048,8818597631606459613381),(2049,7084387493899240202298),(2050,77077655076578633851642046),(2051,9408879933363896836265),(2052,62266690297158011813347483),(2053,846777347407683748),(2054,1008908579635978298),(2055,12618437721114980909111),(2056,9408902456311715061933),(2057,131953878605936),(2058,68310876637341842926805155),(2059,71939794188732401953521810),(2060,11364014103501432389652),(2062,819754098429468729),(2063,9445881516150320775343),(2064,1062978719843958959),(2065,972894631594533017),(2066,7121258461852318597268),(2067,67103463590368790980288686),(2068,9445746396065932329119),(2069,120410080534679),(2070,9298167936026860560442),(2071,106663500800151),(2072,1013427028241064089),(2073,7010587004609114611861),(2074,986399381552259228),(2075,616558219569349973360910762130),(2076,9298023808193998921884),(2077,138544975421525),(2078,9408961004756608204985),(2079,113811936993429),(2080,8634062631925674623125),(2081,8523251547150365376687),(2082,986407079945781434),(2083,579412764798977389192006615194),(2085,986399931912011934),(2086,1148538315395580050),(2087,954829648435904532),(2088,1117009262800306196),(2090,1013430326239125663),(2091,950363987530563738),(2092,4827755765672994872631162500858019),(2093,8006733704237640089753),(2094,70730241049213777948926099),(2095,7748509418306077183937996963962974),(2096,105561639608375),(2097,71637525696215513090637978),(2098,69823066983575850637877406),(2099,9445881516150119317662),(2100,8080547705979137319082),(2101,1013430326977274009),(2102,810731503931039785),(2103,999919527893639315),(2104,986405429537317021),(2105,67103463621898386485444760),(2106,465520467574573498580266328121),(2107,873798943896707223),(2108,8634089656822443270298),(2109,7464521016093097188125774514569320),(2110,886398317425758342514332647442),(2111,986405429537317011),(2112,756688308402659385),(2114,864779649745641624),(2115,105563922063512),(2116,1013430326977437892),(2117,8707921669113823994052),(2118,139104396075233),(2119,113262516879515),(2120,1053968770736283795),(2121,138551888396360),(2122,139104060276917),(2123,22952468574),(2124,58337349310489194053025928),(2125,959373384130699413),(2126,8892393610151810646217),(2127,8892389109851255054537),(2129,113262651236539),(2132,8191340772507713495197),(2133,584378731273516561667997401258),(2134,8707921669113622519971),(2135,9408897946114548285614),(2137,8892393622247377756318),(2139,842274297536159913),(2141,227056064118857),(2142,1035937873579016286),(2144,120411020501188),(2145,96718529974004236287385648),(2146,1153060609002791125),(2147,7010609527555859275949),(2148,8707912661914569253066),(2149,6936818042713390014618),(2150,846779545692692634),(2151,8892389109847899226268),(2152,584378731015118026148848926885),(2153,8892389109850718036131),(2154,76473450290566917829034137),(2155,36391916720970024906764650704704594066),(2157,828761849185181853),(2158,11437526295343385714710),(2160,76473228907116186484154521),(2163,139103321989308),(2164,4807512974080347194453746938904733),(2166,626468692350924544884723851428),(2167,8486367063999016386617),(2168,93696437038099775996993558),(2169,9335110967619613073595),(2170,14093884489946423107639),(2171,55617340003330373889319048),(2172,959382182841319577),(2173,71032472450065443151257762),(2175,1153060608734486715),(2177,9445881514500852031647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda402b907d11b1 0x173c0ee8ef906ce 0x1ddc42e883d0f2a 0x1b6442b87cd10c2) (w 0x1fcc10f41dd917a 0x1b4c38b90950646 0x150c31284730c3a 0x6ac7ca85e51b4e)) (q (w 0x644348868f0cae 0x794147421f88ae 0x1c8c5a980330016 0x1a44347870f0e2e) (w 0x4024391871283cb 0x18742a380cb01f2 0x79634781e5133e 0xc1c3d980e50765))) (q (q (w 0x1b5c430877703ba 0x186429b8323120a 0x3960a581030cae 0x39438b8f37133d) (w 0x7947eb80330016 0x1b4436681ab11de 0x87c27684f509e6 0x3e540c8868f0d22)) (q (w 0x3a1a072c5e508ae 0x3d220eec2d314ca 0x151c31880c103b2 0x3c1484a832308e6) (w 0x2c0b881bf133e 0x38a439181dd11de 0x13cc27684f501ca 0x179410f86cd0da2)))) (q (q (q (w 0x644348868f1f2a 0x1ce459c40e588ae 0x644347869101ca 0x145a072cf9508ae) (w 0x39430841918c3a 0x30cc45d40e5865e 0x32920dfd0c3076a 0xe7439840e581ca)) (q (w 0x7961cd873083bb 0x3d1a10fc7031181 0x2d6c38b428f805e 0x232c1a7887e860f) (w 0x1cb21a7c8ed11ca 0x150c25d87239bca 0x2ce625d85468f67 0x1ece24587370f65))) (q (q (w 0x1cb46a28b391bc9 0x3d9c3d984f50e26 0x22323d9c7370916 0x11fa59cc945025a) (w 0x2d1c4544b8d8046 0x30564ae890b11ba 0x6fa619c4bb08fd 0x1c0c4b241bf8496)) (q (w 0x39607289549a0f 0x269e6d389a70a89 0x440a70ac7390e59 0x279c0194e2b9ece) (w 0x39be27683a29c5f 0x22b44878ceb11c1 0x253c79a88f9123e 0x236c4ef89089d0f))))) (q (q (q (q (w 0x3e024efc8f3114e 0x3e0c3698d110b7a 0x344616b8baf04ca 0x355479bc1530015) (w 0x29c427a84f31b42 0x300a688cd1105ae 0x254c4a08f011e12 0x1cfc5474da1922a)) (q (w 0x3c067c08836951f 0x3d1e276851d0a09 0x1ca46f5868f1d85 0xfe42a14f498e5a) (w 0x37927ebc2650da6 0x3f9e3968729051e 0x1a7a80dc66112b1 0x406c4a9469f805e))) (q (q (w 0x25bc3308976a037 0x412611c81a892ef 0x224c00687ef1011 0x364b7824b1296) (w 0x1da3eec7dd1ab1 0x1d1c53047ef8086 0x392c3f7828aa0a7 0x1d2c52c47ef842e)) (q (w 0x420e79d8acaa0fb 0x359a845d08b2129 0x32e424c849d2052 0x42863a487130e1e) (w 0x2b2a171c52d05c5 0x28844f8849d2052 0x16ca565c7131526 0x3f459585470962)))) (q (q (q (w 0x2d6c84144b181f2 0x12ec399872d0e1e 0x2d42984de59bca 0x1ccc35750298dda) (w 0x1abe7ca80e51e82 0x1cb458f8bef1bc9 0x3d047ca80e50e66 0x3d246f250838d5e)) (q (w 0x2c7c39986af0e5a 0x42967a08f9501ca 0x2c7c387861d0a8d 0x429e1cf81130e66) (w 0x3f9c3968b1f047a 0x1abc8418733214a 0x3967ca80e51e82 0x1abe47886f912c1))) (q (q (w 0x1da841c6f9118d 0x2d3a852c04101ee 0x13d42798d551e6e 0x8540134d5584ca) (w 0x42d629686eea163 0x1baa3e9c2b70fa5 0xa3c39850b985ae 0x436617b86eaa17f)) (q (w 0x40868108d430c61 0x2c7658e8249001d 0xedc4ca82491821 0x299c41a87eb16aa) (w 0xda43e587d10f9a 0x30ac5518c2706d6 0xc9409680590582 0x16cc84285468f97)))))) (q (q (q (q (q (w 0x1fae2968dfe8fa3 0xac602c82b11399 0x1baa2aec48f0ab9 0x1c0c48449cd8e7e) (w 0x3e545978ca4984f 0x3f9c1dc87129857 0x1ccc61586eb0e5a 0x2e1a1dccf9501ca)) (q (w 0x429a521cc691486 0x1cb411e83b91c4e 0xee67ca8733163e 0x1cb458f8c2b1bc9) (w 0xee47a48f950e66 0xee67a08f950e66 0x2b2c5a984b106b5 0x4284389870f0432))) (q (q (w 0x2b2e24c86508963 0x2b2c38b80f906b5 0x31a67cd88d89857 0x37964f38dd91a3d) (w 0x19b6336818d0b91 0x19c61ba86710e3d 0x62633281890b91 0x13fa6ffc1250b3d)) (q (w 0x33ea7a4c05b0ab6 0x1ab267dc36b024a 0x7f41028ab30b32 0x2ace63e840283fb) (w 0x30943af856d1fb5 0xbc46eb4f9b8f02 0x26540c4875e9baf 0x35ea7edc7650f02)))) (q (q (q (w 0xc347ce4d7b8216 0x38860188e20861b 0x3d7a7cec4bd085d 0x1b343ef42d185a2) (w 0x261e13c89868fbf 0x344a245c57f0915 0xc045dd4d138e86 0x2f362df8bcc9777)) (q (w 0x2b1a7afc3c914b1 0x13c47344ac78b76 0x3c7e1348f1e9cd3 0x3b1a7dbc11b1f6d) (w 0x11544eb4fe7872e 0x421612c909888ab 0x139279cc5851e71 0xb0c68244e58d22))) (q (q (w 0x2b3e2a68ace9a0b 0x22ca720c0091c81 0x41d45f148b389e6 0x328e1338ca2a0eb) (w 0x39d2408c55b1021 0x17cc50b4e7583de 0x3cc62dd8f30942f 0x43027fbc1131fed)) (q (w 0xb47b84fdf9fbe 0x411e13390469ee3 0x1c2a84ccd8d1179 0xabc3ee470b8e12) (w 0x29261608a488fbb 0x1412850d0e9004d 0x41b40df4f6b9ed6 0x6ce55281b2837f))))) (q (q (q (q (w 0x18cc52584991c45 0x293c2f18033046a 0x16dc2c1872b0236 0x1a2439e87290afe) (w 0x29863a68a609c47 0x3eb27fbc7f31fed 0x37c45324fad84ca 0x41b62f68a6294cb)) (q (w 0x5b27b5c4ed1ed5 0x15c13e8281057e 0x1e043c2875f0f7e 0xa061dc895482db) (w 0x2d423dfc49d09d1 0x43625a8c6070a5a 0x2bb2853c7470c12 0xcc1928a490d0e))) (q (q (w 0x29264a5890f1126 0x1cec3818daf12a1 0x1cec2c485871492 0x6b420d878c9493) (w 0x172c60d87810442 0x1ddc13d8c090802 0x286c3e68805107a 0x208420e85f1057e)) (q (w 0x228c4088819103a 0xc944a086c7122a 0x36bc38189de835b 0x23f4763841d0736) (w 0x1cec4ab81ad0066 0x3cd449385870b12 0x2d444ab90a70ac2 0xa0479a89271492)))) (q (q (q (w 0x361a0d6c8ef108e 0x14c437642218c1a 0x222215fc2e10442 0x10064a989410f96) (w 0x241220dcc351599 0x30245ec44018802 0x6b420089268a63 0x155c684800e8803)) (q (w 0x1ddc419843d0b42 0x134460187cd100a 0x2074410881b083a 0xabc36389151032) (w 0x17944a088d706ce 0x6ac17b86f10dd6 0xc943f388a2801f 0x1ccc4a9800f11ae))) (q (q (w 0x1c0c48c400f92ae 0x172e0198deb0357 0x168431a8b1d157d 0x300c2ab870f087a) (w 0x2014427841d09a2 0x2a9440d8833103a 0x1f9e598872a8be3 0x172c20e8b030cae)) (q (w 0x1ccc1718bf10bca 0x1004482800f12ae 0x3cd42b085870b12 0x211c14081ad124e) (w 0x1a1c395400f91de 0xcc1c681ad8e76 0x172e37c8f8a8803 0x381c39586911785))))))) (q (q (q (q (q (q (w 0x3512410c73f0066 0x1f7c4efc549009e 0x28841a9817d0932 0x8c41ef83dd05e6) (w 0x389c39f838d0e56 0x2a4c5b180331fc2 0x16242c382791042 0xe346f34a218e7e)) (q (w 0x2c0c20e891e9493 0x1cac2f2852d0cae 0x1be470389cd162a 0x3d0a4e6c2f50e7e) (w 0x1cfc1c6872b0cae 0x2c542968d190bca 0x28844e6803305ea 0x23bc2c385890ac2))) (q (q (w 0x172c7138f54939b 0xa0400788ef139a 0xc94566400f929e 0x1b245a486c2939b) (w 0x2a4e52480329443 0x2bb64828aa31111 0x211a2e5c57f0b95 0x23bc140800f0afe)) (q (w 0xa060678100801f 0x3b02423c00f12a9 0x62c65d4b0385be 0x299c67e8d590a26) (w 0xe6c0d64b15934a 0x2d1a5a4c033163b 0x22b4470889319ee 0x15845a886f9121e)))) (q (q (q (w 0x16245a4873b1686 0x24525a8c3b90b0e 0x241445188d719d6 0x2d245a8873b1686) (w 0xee42c485872106 0x414c6d7821e9687 0x232210fc73b1686 0x87c7c990530dfe)) (q (w 0x6cc558864e843f 0x20f43c987ed141e 0x1f643ed87d70ee6 0x17ac1258b47056a) (w 0x2b5456e87d28367 0x193e4f089b0856b 0x24144a985f10355 0xbb437585e50c1a))) (q (q (w 0xcc10e81b28357 0x341c46b82b510f2 0x222415a88d68367 0x29c40d98c26856b) (w 0x6ae45e8e290356 0x6ce176860d0dd5 0x29920d5c1ab1281 0x1ccc85c82bf1662)) (q (w 0x1c4c56d8b4c857f 0x29c46aa86d31f06 0xafc714826505ae 0x162439981ab117a) (w 0xee47c985610b0e 0x211c4938f41043e 0x161c2c48b488357 0x253c0d588ee843f))))) (q (q (q (q (w 0x161c2c488208357 0x3cf215fd07d0772 0x23bc15f907d0df2 0x379c01942bf917a) (w 0x6ac42382be85db 0x271c5d341ab92aa 0x9941528c4d1e02 0x367c6ef42bf9be2)) (q (w 0x1eac69845f18b7a 0x1e4e09682b70fa6 0x75c0e9822d0351 0x172e2e583b88f57) (w 0x172c3a48e291ea9 0x23bc45e83b90afe 0x1f6604289748b97 0x113c3edcefb0e59))) (q (q (w 0x1cec7048e570e76 0x1b540d587ed889e 0x211e06b85449043 0x21e623c90a91445) (w 0x20b2303c6072169 0x2084781482d8b7a 0x37bc028482192ae 0x25d613a84c7194e)) (q (w 0x20843a3c7471af1 0x3d72410c6d50356 0x11e43478a23940a 0x16f423d86329563) (w 0x139634881ed09ca 0x3e24598c47b204d 0x1f1c5a1c02d0b12 0x3646804b4781ae)))) (q (q (q (w 0xcc272c4e504ea 0x2d364f48b471693 0x6ac6ee8b519562 0xe645a34ba78daa) (w 0x255a601c03317e3 0x1a9a5d3cf07174e 0xd9472a4c27848a 0x1eea20dcde30836)) (q (w 0xe541718d5115b6 0x2222171c17f04da 0x88437888d70836 0x17a441c42218e66) (w 0x106e32c84d119a2 0x20ec2e482e30985 0x228c2f58ad1109a 0x196420d89150442))) (q (q (w 0x24144a088bd12a6 0x43fc4a8894f124e 0x6ac399870f0c6a 0x8865d388210daa) (w 0xb8e1b982af15e9 0x1aaa261c1971f19 0x20cc2d0871f075e 0x167a1d7c871109a)) (q (w 0x20e62ad81298252 0x155c6a687770769 0x4b46678c3710ee 0xd94444871f0582) (w 0xb8437782a50a5a 0x108417188d704da 0x144c306807b0846 0x1f5c40d86c71862)))))) (q (q (q (q (q (w 0x130a160c811129e 0xa8c239800b2056 0x3ba46dc882d054a 0x235c1b2826d05c2) (w 0x1bec71d871f12a2 0x3042160c2c110e2 0x32ec4ca8c391812 0xb8e2118d3b0ce2)) (q (w 0x1e2442086fb0c79 0x20d43538d391812 0xb8c4398875109e 0x206c41d85131912) (w 0x17ac40888130f9e 0x42b47b242e38496 0x9b4774882d08e6 0x18d44a888d706ca))) (q (q (w 0x1a9c37d8e3b0e3e 0x92c171884d10e2 0x254c16088a30bd6 0x24144a08f092036) (w 0x6ac4938959129e 0x8845d387090daa 0x1cb2110c8bd1042 0x6d2160c5890732)) (q (w 0x1dec3c0801102d6 0x6d621085c682d7 0xb8e2688d4d0d55 0x130e1b782450769) (w 0xca363cca703e5 0x1dee2728d15168e 0x1e2601985890e59 0xc8c2cd8a6b0e2d)))) (q (q (q (w 0x23f22cdc3b1076a 0x16247c447cf8836 0x1b4c4168a728faf 0x27cc32a482184ce) (w 0x6ac41082209077 0x3ebc86848218daa 0xc7c068899f206e 0x99c1a38d851e3e)) (q (w 0x208478381ef000a 0x208636a81ab0442 0x43ec6e186452141 0x36844a74841868e) (w 0x6ce0d9895712b2 0x37140bb82151b35 0x299c82f8bb290e7 0x152c407856110da))) (q (q (w 0x3604029847309fe 0x152a407c6cd1daa 0xa1c23980510126 0x21d606c8267068a) (w 0x2bc45d884c7074d 0x1564407887513ba 0x3444538895710e6 0x2c49380d90366)) (q (w 0x16fc42089410eb2 0x99c41086cd0b7a 0x2d4436a81ab0442 0x3b920d9c6d50356) (w 0x3c1a33ec67d03da 0x203e11081b320a6 0x35c18f90d30689 0x19f4772867b0066))))) (q (q (q (q (w 0x19ee13385bf03de 0x6ac0d987ed101d 0x19ac38f41b38daa 0x19f60d98f168cd7) (w 0x3bac1a387330e25 0x2086748800a901f 0x203c33e484193ae 0x6cc36a81ab0442)) (q (w 0x25bc37a89648367 0x242459c8da48443 0x203e16080328cfb 0x2d440d98e271e0d) (w 0x374a439c6d50356 0x1b540d588758e96 0x21de4398f130366 0x24624eec73f1ba5))) (q (q (w 0x1bd44b049f38dea 0x21dc4ee8eea94d7 0x6cc36a81ab10e6 0x21ce5cd8dc48367) (w 0x20ea43bd0ff0e1d 0x8c40ea4a718432 0x2d1e30686e894e7 0x2aea5a8c21702f9)) (q (w 0xa6a335c66b0df6 0x12844e04ba7855e 0xfbc6ef4c358e2e 0x30142d04c3788be) (w 0x3312602c9451672 0x6740054c3985c2 0x18f6421863c9913 0x2a8a421cc051211)))) (q (q (q (w 0x240c44388bb064a 0x23d2551c8ed124a 0x126c2744c05982a 0x22f260ac46108be) (w 0x3172662c88919ea 0x432c18f4c5d84e6 0x33ae0cb81d4999f 0x277a67ac1a903a9)) (q (w 0xd4e38983531596 0x5024efc3850e59 0x16cc2d690550a56 0xd2c4e0849d13e2) (w 0x1d24389870f1ba6 0xb40178b3099ef 0x275c3e3800a9a03 0x3c1a688cd0101ae))) (q (q (w 0xac444a4cf799ee 0x334c30986e89aab 0xbcc7fa452b8a56 0x3e00785ca8c27) (w 0x275c0f481df1041 0x238c6aa88c88b97 0x74406890389aab 0x8dc6d483210632)) (q (w 0x15126c3c02d0062 0x151a6cdc5cb20ae 0x36861a2830b0932 0x253c46b8c491145) (w 0x9d452d4da5922a 0x377e80788cc94b7 0x379e4588ad510f5 0x6cc3a488771e2d)))))))) (q (q (q (q (q (q (q (w 0xac445e4def9e0e 0x235c493888920c2 0x3b568348cce9cab 0x232444a83350561) (w 0x3b96499891111c6 0x39567728f451ca9 0x2b42772c46f0941 0x37bc00745eb8bd6)) (q (w 0x3752007c1b30daa 0x1f4217bc60d05ee 0xe644f484bb096a 0x331c295857f0e52) (w 0x15fc1dc873d19c6 0xee43f681b3001e 0x14ae0d9800f0afe 0x149c4f484d70b59))) (q (q (w 0xee4671873d0a56 0x3e00781b30afe 0xee62ee84bf0bbd 0x149e25d84b70bb5) (w 0x14ae2178a030015 0x1f462ef8da90bb5 0x15146eac3f101ae 0x275c29584f30a86)) (q (w 0x3c24289452b8c06 0x283487a4def92b2 0x14ae295800e941b 0x14ac77dc9d7176d) (w 0xb845cc452b801e 0x27bc32387169733 0x151a4f7c6d3136a 0x1914239871719d2)))) (q (q (q (w 0x27be4f786d11dd2 0x150c2a28dd51379 0x2bdc4444ce98da6 0x2bde4ac8f0911ae) (w 0xac2506c56b1419 0x22ec46a888706e6 0x283446842b1929a 0x2b32499c9251266)) (q (w 0x22d446688810ad6 0x375647f89031222 0xac44ac8a0d11ad 0xbdc1918dd51266) (w 0x172c11890650632 0x177432b869d005a 0x2c5018195082a 0x27bc67486d109e6))) (q (q (w 0x2e64295860313ae 0xac60078efb001e 0x2562295caf71209 0x14aa32dc9510cb6) (w 0x3b8c37180790176 0x33a413386e101a2 0x2c5c36983a30a8a 0xe8e00c89d7001e)) (q (w 0x178c4f1815b15f5 0x30d46c28b50941b 0x366c2e587df0a82 0x103c0058a0d0d3a) (w 0xe8c36884f3085e 0x27bc4eb82b109d6 0x56c63743a3801e 0x5f257bc5dd033e))))) (q (q (q (q (w 0x1f7c18c83491b0a 0x2c57b869d0b96 0x180467486d109e6 0x3c4eb89ef0746) (w 0x3bec00742b18562 0x278a158c2b10747 0x218a4f7c42f18b6 0x369c0058afb98b6)) (q (w 0x2e664eb800f1a22 0x150418c84a12161 0x366c2e587df01a2 0x103c3698a0d0d3a) (w 0x316e00789bd0016 0x31be30181990bbd 0x39042958dd12051 0x2db40198c6f0032))) (q (q (w 0x99c66180d71dc6 0x2c5c36985450042 0x3c62d84f31d22 0x2e6432689d70eb2) (w 0x150a295c4eb0562 0x10bc661c3f109e6 0x8ec34e452b8a56 0x40e2674c5df0bb6)) (q (w 0x172c0688319050a 0x2bdc34e87df1b36 0x10a44de800b0da6 0x14ac30086eb19d2) (w 0x275c3ac800f1732 0x3c4eb8bb70562 0x1a2c6d384308563 0xac4218cf1713ae)))) (q (q (q (w 0x412c2a142b1801e 0x14ae018802f09e6 0x3c5a3eec24b0fb9 0x2d840054b998d16) (w 0x275c6d389b5067a 0x193468b49b58562 0xcf463783191f62 0x172c43a8e9107e2)) (q (w 0x35c4da80331612 0x275c00785430a8a 0x2bec4e249b58562 0x26d44eb800f1a22) (w 0x224c56688c695f7 0x316a566cf1d11c2 0x13cc4eb84eb085e 0x21d457d864d136a))) (q (q (w 0xbcc0ea4c5b8562 0xcfc19e844302fa 0x366c18c85410676 0x1a7411887df046e) (w 0x18046748af70bb2 0x2bec005864d18b6 0x3c4da86d109e6 0x10c4158887513ae)) (q (w 0x266a158c00f0746 0x31143e8433d885a 0x10c62a1854501ae 0x3c2fd800b09e6) (w 0x181c5a7444393ae 0x24604889da8c0f 0xd8c64c860705de 0xbbc0118b2a85df)))))) (q (q (q (q (q (w 0x5540ad85df085e 0x35c653831b0642 0x2a6c57b80330cee 0x17ec221800904e6) (w 0xbbe3a389d7001e 0x1bac17a83cb1c69 0xcc06b831b142a 0x1d4c22182731536)) (q (w 0x275c00785fb05de 0x2c4318f1285df 0xbbc34085db085a 0x275c00785fb176e) (w 0x2842158c2b10e8e 0xc442a242ef89ea 0xbd617789c50da6 0x7bc38b89b7063d))) (q (q (w 0x22ba1b1c2731c8a 0x244446488e30fba 0xd1c78a83cb92e2 0x6540ad831f0646) (w 0xd8c757836502fe 0x3c15882f504e6 0x181e11e869c8887 0x293c1c180d70885)) (q (w 0xbd41b186070bba 0x3552221c2b1001e 0x27c437080b71e2a 0xd1c4e080790a8e) (w 0xc7c49383230696 0x35c08b810d02b6 0x6421789e30bc6 0x181c22186030c02)))) (q (q (q (w 0x241398eaf06c6 0xd9400782ef05ea 0x177203cc3a30562 0xbd63e88a4f1402) (w 0xd8e06b8d011b29 0x231a221cf911e2d 0x2384456890f0fba 0x5fc1e586f31c72)) (q (w 0x2b321e5c5df1406 0x14b46ea89331caa 0x195c1e58415085e 0x2423983451cea) (w 0xc8c3ac800f0dd2 0xd940f7831f1e76 0x35c1c18eaf04e6 0x211c789800f05ea))) (q (q (w 0x110c03c800f05ea 0x2d4469740798562 0x3f244238033110a 0x368485543cb801e) (w 0x174c0b1821502fa 0x27bc06b831f1cea 0x1415881ef0796 0x180c22182730012)) (q (w 0x3c5c00780790c02 0x3ecc00540798746 0x1e44e382ef0da6 0x78c18f417d8562) (w 0x11e43458a048747 0x5f40078f170797 0x16dc78b407980f2 0x1e603c800f02fb))))) (q (q (q (q (w 0xd8e007836305e9 0x17ec1b189c710f1 0x1d1c1588f13001e 0x2b746ac436380f2) (w 0x2384463890f0a26 0xe0c4ac86f31e3a 0x105417a8eaf02fe 0x19dc60983cb0bba)) (q (w 0x17ec15883650cf6 0xd8c03c8747001e 0xd8e0118b948563 0x1e43a382b11e25) (w 0x1e667b800f1df6 0xac60f386430c59 0x110e46b8b871111 0x6846d54607917a))) (q (q (w 0xbc36889c70a7a 0x2c5c6e346438062 0x176c30186430da6 0xc440a84bd0982) (w 0x1772321c079001e 0x177233dc233046e 0x3142379c231045a 0x1a340f6863314b6)) (q (w 0x1b1e36383208ea7 0x46c4ba47dd937a 0x11ec62a47df8232 0x1f7e3ef88478016) (w 0x29c476a487981ae 0x7b4319853f08f6 0xca499cd2f0d1a 0x1e4789893310f2)))) (q (q (q (w 0x3d3c0078fc90c86 0x24ce4e38879801e 0x8f4300842f179d 0xcc0f4832105ea) (w 0x56c34e8cca92eb 0xb408d83210f8e 0x13cc29e893312ea 0x1e400788790da2)) (q (w 0x11bc2a448798c86 0x1d2438989c1061a 0xbbc369800b0b22 0x28ec78b493380f2) (w 0x190c49980d70016 0xbbc4e2887905de 0x2bdc6648a0c90f3 0xb408d87c70d3a))) (q (q (w 0x9cc786853d12ea 0x190c17788790012 0x176a177c079001e 0x3c4a321c4bd0982) (w 0xca43cc2ef0e8e 0x3443ef82f50ea6 0x21e433b82b11dce 0x190c3a389c71f92)) (q (w 0x3c03c82ef0bf6 0x46c3e38f128563 0xac454d803301ae 0xbbc2fd87470c86) (w 0x3c1a03cc079001e 0x1f7203cc07910ea 0x5f403c42b1805a 0xd8c82e4079801e))))))) (q (q (q (q (q (q (w 0x1cf452889e882fb 0x1e4671800f0afe 0x1a4c21685da85df 0xbd470c80328c87) (w 0x3c5db800b0c86 0x51405b473d80f2 0x247a3a3c0d116da 0x3648788ad001a)) (q (w 0x1a4c58f83cb1dd5 0x1cf4019800f00f2 0x1f761cb8e188ea7 0x271c0058df30679) (w 0x1e43ee8033001e 0x275c5db89d7001e 0x33144a047df801e 0x255c4938875920a))) (q (q (w 0x2f4852828d10f3 0x64068830b028a 0x6479788789267 0x25d686d814490f3) (w 0x10541918ddd0019 0x54c0aa85e3063e 0x21e44ba80bd169e 0x1b8437180951266)) (q (w 0x29441e58b1f0e62 0x16ec13980330d26 0x180c30080190fbe 0x1f744eb87530bca) (w 0x361778079001e 0x1a540058429173d 0x27a434a8af685df 0xf2e2dd82730066)))) (q (q (q (w 0x39ec3a9c7331dd5 0x3c019839709ca 0x3603c800d0b0e 0xcc2178695179d) (w 0x39ec4e748798012 0x3c39f8385198e 0x16e42ee493380f2 0xcc34a800b0346)) (q (w 0x1e4007873d0b0e 0x39ea39ec933001a 0x161c0198ea70dc6 0x9b4007873d0fbe) (w 0x1e4499800d072a 0x373c81e85dc8e7b 0xe542dd81a11d4a 0x139416b817c8fbf))) (q (q (w 0x2c2c01987331d4e 0x275c52d831b0b0e 0x1f7c39e800701b2 0x24cc006826d072a) (w 0x419a006c079001e 0x1e4006873b089e 0xb0476b8752801b 0x1e400685890732)) (q (w 0xa6446e400d801e 0x113e346863285af 0x1cf629383f10fa1 0x1f42258c7490961) (w 0x1a346b84749885e 0x1cfc2c48d6c8ea7 0x1cfc70484008fbf 0x148428244018fbe))))) (q (q (q (q (w 0x1cb42b08f6f080e 0x1cfc019838d0016 0x13b420087df17e6 0xf7c07e8b629267) (w 0xe3430982530e5a 0x3fba179c2f30e7e 0xe2c16e872b174a 0xb763ef873f151e)) (q (w 0x1cfc16e8a931265 0x150a309c7df17e6 0x184c2c3800b08ea 0x161c519461389da) (w 0x266e52480331267 0x14344dac64d017d 0x14847b749b789da 0x15844e2c9b70dd2))) (q (q (w 0x1eec2008bf30a8a 0x266c13a88170086 0x1f7c30986d3009a 0x37a2309c4ed0e7e) (w 0x266e52480330b0e 0x8c44e286b300e9 0xe34396872b0ac2 0x9bc002840117e6)) (q (w 0x1b4c139881704d2 0x1f7c309899b09da 0x161c77b46138e7e 0x13b430980330d67) (w 0x3482309c7df0e7e 0x14742bf8ce30782 0x266e4d686128783 0x26b639f89dd06a9)))) (q (q (q (w 0x148460a82e9136d 0x15841188d9f1ede 0xbcc396872b002a 0x1cfc16e8033071a) (w 0xf0420087df17e6 0x1acc4cd8613135a 0x2b6a16ec73f09da 0x1f7c39f80331492)) (q (w 0x1ca216ec2dd0c26 0xb742c38cc71dbe 0xca16ec9ad0e7e 0x1cfc16e8d690fbe) (w 0xbce2c38a5085d3 0xb7639f82dd05d2 0xba648387cf1205 0xf062768fcd0fc1))) (q (q (w 0x2f0a200c521168d 0x1f3e52d8613902e 0x14323efc5611edd 0x216c3898cb71aa6) (w 0x2fc282499b89da 0x1f7c2908c15135b 0x367c27680150c9a 0x2c0437c8f4c936f)) (q (w 0x2fc3f049c58ac2 0x8c411e8d871aa6 0x2b2486483448463 0xc64190853f0462) (w 0x26dc00b84eb138a 0xb7439686cf1aa2 0x8dc3e7899b0c9a 0x1004016823d1b52)))))) (q (q (q (q (q (w 0x1cb43678d51136e 0x36a411b87cf1336 0x1cb2118c02d047a 0x9b45e144eb8fbe) (w 0x8dc3e7899b09d6 0x13b411886d3047a 0x13ae32689ac8463 0x266c11885210dd2)) (q (w 0x8dc11e84ed0f9e 0x3bac65b90c08463 0x184a118c2310a4a 0x8c6118872b072e) (w 0x13b47a3857f1ee9 0x1f3e6c780be8c27 0x3f9403a83f91719 0x23ba3efc4ed0a1a))) (q (q (w 0x250444488d70f26 0x431459f8bc29337 0xe7a118c6130462 0x184e4ff872b0b12) (w 0xb748628d331d0d 0xe7c3938e12935b 0xb7427686130f12 0x184e118880f0462)) (q (w 0x184c761821f0e59 0x395c39446138462 0x8c611886130d36 0xba648582e91211) (w 0x8c2309c52519a5 0x18ca118c4ed0d66 0x26b2359cc851b1e 0x1fb41188a6d043e)))) (q (q (q (w 0x18245898a20843f 0x29b42c4857f043e 0x8c47048d330cf2 0x182683f800a843f) (w 0x1acc3174789903e 0xe7c11a8789190a 0x2ebc16e85890e4e 0x3f2c62047ed89da)) (q (w 0x10cc11884ed0fda 0x3dea3f6c2dd051e 0x1c9c282850910ca 0x1fb429086e901ca) (w 0x8c45d78817043e 0x16242a847ed89da 0x1fb4396872b1a2a 0x205c7cb47ed8462))) (q (q (w 0x87e16e87ed043e 0x1ca24d6c68f13d1 0x1dec4d6c9ad1f6e 0x273a10fc231043e) (w 0x1e3c39449b7873a 0x26de6f5839d136e 0x37ac4db90af0e59 0x141210fc231043e)) (q (w 0x1acc74c81571a9e 0x13b42df8ffd0da6 0x18bc359850482af 0x266a4dbc4ed1056) (w 0x10344e2c50d00a6 0x5ec10b8025135e 0x8c427686e703a2 0x26be00b87ed043e))))) (q (q (q (q (w 0x5ec10b80bf1389 0x13b44d786eb039a 0x26dc00b87ed043e 0x8bc00b81570afe) (w 0x87c1478a4f046a 0x1c9c16e8589073e 0x55e16e89050462 0x23844498a43118d)) (q (w 0x5ee47c890f1296 0x184c10f840102ad 0x161c2c482ed043e 0x3cd40bd41578462) (w 0x3941b286e90a3a 0x205c3f681570e5a 0x55e10f861305ba 0x8c43bd89ad0461))) (q (q (w 0x1bac4e880e482f7 0x5ec0ab8deb05c2 0xba20abc231043e 0x5ee48589090c6e) (w 0x87e0f0824d047d 0x55c118c7331f29 0xcc6d48a7285c3 0xcc06c893285db)) (q (w 0x100627287d70016 0x2e2228ec02f1685 0xcc2de85870d1e 0x147427284ed0802) (w 0x3bac200c4ed18ba 0x55e0ab873305c2 0x2e242a585bd1ec5 0x13b42c3868f08f2)))) (q (q (q (w 0xa764cc829c85c3 0xaa415182711749 0x16243928033032e 0x13b483942a98b0e) (w 0x152e40488a28a3b 0xca309ccad1829 0x3a1434985d31d66 0x1bbc39984ea8c6f)) (q (w 0x13b42928bf71916 0x34a436344eb82ae 0x9b42dd82a51d4e 0x3b22393c395162e) (w 0x55c370877b85e6 0x1fb60cd820e8faf 0x3c32499c5f71de1 0x3f5c00549ad84de))) (q (q (w 0x1cec3f6851d108a 0xb7474287d70dd6 0x1f5e2768157135a 0xcc3f6c39b1cf5) (w 0x26be2c485870dc2 0xcc0d18c3b2085 0x26bc37587250e42 0x43043eb85870b12)) (q (w 0x1f5e0ab84eb002e 0x1bac3e8872517f5 0x3d7469489af1ee6 0x31dc76d854318aa) (w 0x26b43eb8c852082 0x13b40ab84eb0e4e 0x395c3bd815689d7 0x430437282f30fda))))))))) (q (q (q (q (q (q (q (q (w 0x16e47b2472782ae 0x13b40ab89ad162e 0x1b943f6477b990a 0x161c2c490450066) (w 0x1c9c642877b1f96 0x13ae275815709da 0x2c7439988650b55 0x2c23d8bc71bd6)) (q (w 0x1a244e587bb162e 0x13b44d684eb0b6e 0x149428244eb82ae 0x21145db452589da) (w 0x2423bdcfc90e4f 0x190c218409181ae 0x6544eb800b0b72 0x180c375873b041e))) (q (q (w 0x55c3ee82dd09da 0x1f5e179880e8863 0x13b40ab877b0a39 0x10c629280170862) (w 0x1dee2f085b91f39 0x1c8401981991c3e 0x1432407c6030dd6 0x1b842dc873d18ae)) (q (w 0x27441cb8e7b0016 0x13b40ab8f4f0b12 0x1cac6538d02935b 0x333c34a839700d2) (w 0x9d406c803300a2 0x55c16e84ed135a 0x13ac04985890b0e 0x3f244228bb4935b)))) (q (q (q (w 0x203c2768f4f135a 0x43040ab85870b12 0x1b4a218c5250862 0x1cec5fc480f8b72) (w 0x26b62dc842e908b 0x24124d7c693217d 0x26de029899b9336 0xb7427689c58a1a)) (q (w 0x14942188d2109d6 0x149670987308863 0x2e7a4e7c12d1111 0xe5c0058fa90dc2) (w 0x32146c989d10d2a 0x1b8627681571e9e 0x1bb437787331369 0x3d747b986e08ddb))) (q (q (w 0x21143768f4f1f1e 0x13b42188c8502ae 0x1bac40b89b48dc3 0x55c42286e10462) (w 0x2cf401942318862 0x10c434a89d08863 0x161c0ab86e50dc3 0x13b411885050b12)) (q (w 0x8c437287d68dd7 0xeca376c1570fba 0x1bb428246ef8256 0xbd2375c4ed0dd6) (w 0x16241cf82390ef6 0x1bb617987290e56 0x8c437288171f29 0x2ed2375d0c10dd6))))) (q (q (q (q (w 0x1bb23bdc6d31e1a 0x1f5e39d85fb0cfe 0x364c7b98bb70fa1 0x1b9437382f30582) (w 0x55c3758c850462 0x205e5da87d08dcf 0x1b8c05f8cb70c99 0x3dcc6c988168dc7)) (q (w 0x32142c38589102f 0x1b8c27681571e9e 0x13b47e582310dd6 0x55c3738d0d0dd6) (w 0xcc34a86ec8dcf 0x161c2c490450dca 0x3214275815705ba 0x8c437586e30dce))) (q (q (w 0x1f5c37584ed1f96 0x13ac0ab82dd0dce 0x161c2c487488463 0x2c4e88b308dc7) (w 0x3174272827505c2 0x55c372c4ed1396 0x3f940218c508dcf 0x161c2c488790a1a)) (q (w 0x1b9c0ab84ed1396 0x8e467946eb8462 0x10bc66f85db1e62 0x16dc76b89af1b4e) (w 0x1acc31646ed8d12 0x1bac0198f731dda 0x1b9c37685870b12 0x13ac11885b70d12)))) (q (q (q (w 0x8c60ab82dd09da 0x11fc2a280230aa9 0x3b6c28242dd8a86 0x162401982ef01b2) (w 0x8c429086010b0e 0x1b9c27681571e9e 0x275c62c90c089d7 0x55c2768f4f09d6)) (q (w 0x1ccc5e182310a42 0x55c29086010dd2 0x10c28444eb8462 0x1774214815d0016) (w 0x16dc34489cb0bb6 0x55c30084ed09d6 0x1b820abc2310a42 0x161c2c4857f0eba))) (q (q (w 0x24543b889408463 0x3b4c45144eb92aa 0x14864aa89151282 0x18d42aac953120a) (w 0x1cf42ee8c350332 0x1c84019800b0b72 0x143403286e1177e 0xf2c2bf815709da)) (q (w 0x14d411885870b12 0x8c686081570afe 0x1bcc2a4830d07ad 0x2c2dc873d0da6) (w 0x2cc057806513a2 0x16243f085050a6a 0xf2c0ab857f09da 0x8c41c285870b12)))))) (q (q (q (q (q (w 0xc3619a85ce8463 0x1f344ab8f452031 0x25544bf86db10ae 0x13b43c587e100a6) (w 0x9b40d190328dc3 0x1f8428286e10a6a 0xcc3a187350e4a 0x15fc118867f0862)) (q (w 0x55c27685870b12 0x10c609a8b0c8463 0x4132373c9ed0a89 0xcc374c5270b76) (w 0x15142a189d701ae 0x8c611887dd09da 0x1ba2321c5b90c85 0x205a375c54313ae))) (q (q (w 0x161c2c48b290796 0x13b41188fcb0462 0x94c4dd80268463 0x19343ae84a1067e) (w 0x245450b89408ddb 0x9044aa897f12a6 0x2c5c18a8635047e 0x1bb46b586d3186a)) (q (w 0x401c1f8854901a2 0x66434a8bbf0b72 0x39ec3c582310c2e 0x55c2bf84ed072e) (w 0xf046cb85048ddb 0x13b4376800b01b2 0x16242c388790afe 0xfaa376c9d102ae)))) (q (q (q (w 0x185c3768f790f9e 0xfae2c3823102ae 0x13b42dc833d0dcd 0x2c2219ec3eb0fba) (w 0xcf41f584ed13ae 0xcf61f584ed1f96 0x15242ea8315047d 0x22f21f5c5b907f6)) (q (w 0x25541918be30ede 0xfc42f18233063a 0x2c5c36983eb0a7e 0x2fc276878b0b72) (w 0x274451786bf0d6e 0x17fc33f81571f6e 0x1bb619e857f0462 0x333c23f878b06c5))) (q (q (w 0x9d406c8d93017e 0x2cfc00587430d6e 0x2744739815709da 0x15fc118833d0dda) (w 0x8c62c4858710f2 0xcf41188b071dd5 0xfc42d542318dca 0xcf62768f9d07d2)) (q (w 0xd8e11881571c02 0x2c372cd970fc1 0xd8c2dc87cf1ed6 0x21e42bf823102ae) (w 0x1c5a1b1c5870b12 0xd8c01946ed8932 0x16aa1b1c5870b12 0x1b8c3e8873d07d2))))) (q (q (q (q (w 0x16242c3823109da 0x2d1448145ab86c6 0x208c44f46f391aa 0x1ab23a4c8fd119e) (w 0x8140a847cf9bfa 0x1f3c3af801f03b6 0x319c2af88251052 0x1d2451284d118f6)) (q (w 0x3ca416b401f909e 0x20d43bb86f3003e 0x217c43089a514ce 0x17dc36f885d10aa) (w 0x2d4156895511de 0x121438b8cbf0646 0x3b8c2068d4b019e 0x68c3f083c10032))) (q (q (w 0xd4032817f0332 0x1a540058d6b0bc2 0x21e42b084f90a6e 0x16e421783630b12) (w 0x14d438485870b56 0x55c2bf82311fbe 0x7e11889d11786 0x6642ee89ad0bc1)) (q (w 0x1cd486241518d2a 0x36c01081f683b7 0xfc42ea8549047e 0x5fc7794363800e) (w 0x2f941b18c4f0bc6 0x13b43a186bf0e4a 0x16e42ff867f0b12 0x14d407a8d4086c7)))) (q (q (q (w 0x3f942a4850701b6 0x2e8411c85e307e2 0xd8c6b487ed0e56 0x21e411884ed0f16) (w 0x17fc33f85870b12 0x21544d285b9000e 0x55c2bf801f0dae 0x194c06d43638bca)) (q (w 0x25521e0c0bf1db6 0x8c400383c106c6 0x55c00f81db0b12 0x8c43728f6a86c7) (w 0xd8c00581570afe 0xf062c3858910f2 0xd8c1e08d4b017d 0x1d0c6b4436393a2))) (q (q (w 0x14d407a80b48783 0x36c771878b05f2 0x15241f481a30a0e 0x1cf45cf85dd1fca) (w 0x6427680070b72 0x352c24d86c48b57 0x8b40d186e1081a 0x8c42d5842f0bc2)) (q (w 0x55c2bf81db02a2 0x19fc1b180330782 0x7e00f85890b0e 0x173431b8b2d08fd) (w 0x30ac0178731004a 0x310429a80410166 0x43043f087390eaa 0x1e2c2a282311cde))))))) (q (q (q (q (q (q (w 0x13b400f8543190a 0xd8e1188bc302ae 0x3e542e6c7371cdd 0x7c11883630c6f) (w 0x1ca41c6875c86c7 0x1b8634a8e190d7f 0x8c41b181db1785 0xb459385a486c7)) (q (w 0x1b9627685430062 0x1d2642e884f1265 0x254c3a48f2312a9 0x2f942e747498bee) (w 0x1c5c19189550eab 0x17dc3a48635117a 0xfc43698277131e 0x11fc32b80090b72))) (q (q (w 0x1040178525004a 0x1f842d28c2b00a6 0x55c5838e6f0e72 0x13b42a18c850a8a) (w 0xf5c0dc821a8a4b 0x14945e141b984b2 0x13b42a18c850f16 0x55c1b1801f0462)) (q (w 0x14962f9891486c7 0xd8a3e7ce8b0db5 0x7e00f82310c6e 0x55c19e8e010fa1) (w 0x7c2db89d10462 0x34b219ec5870b12 0x16dc2278bad046a 0x34b435b862c86c7)))) (q (q (q (w 0x10bc66f8a4f0466 0x1a242db836308f6 0xd8c2d586e286c7 0x274419e83c10d06) (w 0x8c40ab85870b12 0xcf600f86890b6e 0xcf47e58c411dad 0x8c600f823109da)) (q (w 0x44c2178a4f19bd 0x28a44ce8da71dae 0x13b400f82310afe 0x11bc4f58026803f) (w 0x1bc4e883fb0a7e 0x430484885351c3a 0x55c27686d30fc2 0x7c2c384330afe))) (q (q (w 0x77c66e80268463 0xfec29f846f1fe2 0x424470e433d89da 0x161c219833d0da6) (w 0x15fc3ae84ed003e 0xcf64e881570462 0x253c4a989b112a1 0x1b5c42e883d0b57)) (q (w 0x25b420d895e8c6f 0x106e48e89671292 0x84c11f817f0c6e 0x274420486350ca2) (w 0x1b4c70e89bf062a 0x7c4bd857f09da 0x3445948d9302ae 0xc56395833d1db6))))) (q (q (q (q (w 0x254c48a8cd112a1 0x1b5c42e883d129e 0xc5419eca3d0836 0x55c00f897b0afe) (w 0x41ec37a8faa862b 0x1b5c42e884f107a 0x8c431bca3d0836 0xc5432b897b0afe)) (q (w 0x8c60ab801f1f6e 0x1c841188cb50c6d 0x25ec2bf83150cae 0x8c60ab801f1f6e) (w 0x18d40b087ab0aa9 0xc8c0b287170632 0x20f4799827d04fe 0x25fc42b885d0f9a))) (q (q (w 0x1b3c4bd860f0dae 0x58639c89550f16 0x195c17686350e91 0x5843958dd30e1e) (w 0x1b3c152878b0c1e 0x58628285351d7e 0xc8c12786b90635 0xc343b7816502f6)) (q (w 0x3eac79982b304fe 0x215c42e87cd107a 0x193420d8d470dae 0x2c41528161147a) (w 0x14d475f80b300de 0x1e2c3f0850500a6 0x2efc2c4858709da 0x55c7db897b0afe)))) (q (q (q (w 0x7c11889d10d9e 0x157c275895282c3 0x25c02f879f104e 0x30f407485090a6a) (w 0x3d5c1db85cf00a6 0x299c3bb8fd1117a 0x21544309009107a 0x1b5c120826310ba)) (q (w 0x284c390895520b2 0x14dc3848d851966 0x161c2b084ed09f2 0x3b6c4bd857f0b12) (w 0x364424280251b1e 0x7a418c832302be 0x27440b083ef0b82 0x7c7db82310d9e))) (q (q (w 0x5841fe869702ae 0x55c00f897b0afe 0xc94161876e82c3 0x8c639c835482f7) (w 0x20f4799817b1ead 0x255436b8f3f10ba 0x2b2a127c78b12f6 0x8c412742638432)) (q (w 0x15fc00f815709da 0x1be47d5427f82c2 0x1b5c79f885d107a 0x7c4bd827f12aa) (w 0x2ee213fc16102ae 0xc560278d45060e 0x323a19ec97b0679 0xc5419e435596b6)))))) (q (q (q (q (q (w 0x7c0ab827f1db6 0x5860b0857f0b12 0xcc0f489e90631 0x3124453427f84e6) (w 0x2a19ec95b1232 0x76c775441b84fe 0x36920b0c1610aab 0x288231bc85d107a)) (q (w 0x1a5e343874304ae 0x22f42f682c30619 0xc364a78915120a 0x353234bc6970065) (w 0x373c6d246b7824a 0x20f43988da905da 0x183c4bd86d710ba 0x2c41cb802d0062))) (q (q (w 0x172c6c280750166 0x169407b8041072e 0x7c0ab87e12182 0x150c593802d0a8a) (w 0xbb601884ed02c2 0x1ca235cc3970e59 0x55c176875d0e46 0xbb60188161003e)) (q (w 0x2f0c34383970e61 0xbb617681db02c2 0x41ea391c7391cdd 0x3eac59186570dea) (w 0x1b5c42e884f107a 0x344c00f897b147a 0x55c0b082ed0e46 0x58417687231786)))) (q (q (q (w 0xc3c4fd871685db 0xc644fe89c0861f 0xcf432c894e8f3f 0x83c41e874912a6) (w 0x57c05980b110ba 0x170462586d71a8e 0x1f84860860f12f6 0x1c5c6c786350f16)) (q (w 0x1e7c18583950da6 0x35c8258e1d061e 0x150c00f89d701a2 0x55c17684ed0a8a) (w 0x3214127420f82c2 0x5842a1801f041e 0x2c8a107c15709da 0x151406b80330976))) (q (q (w 0xbb427681610a86 0x2f0a127c20f02ae 0x3722107c24f041e 0x2c139803308d6) (w 0x275c06880d72096 0x83c3918bc3070a 0x13b42a1854505da 0x584398420f82c2)) (q (w 0x25fc31b86da849f 0x57c05881d0867b 0x1f8428286d31896 0x17b448a415f89da) (w 0x96c0b7815e8b83 0x11ac8268027067a 0x3a7412783110066 0x275c00f832f1d52))))) (q (q (q (q (w 0xbb42a280d701a2 0x13b43c581610a86 0x1cba0afc157041e 0x57c3a183851d52) (w 0x15142a180d7190a 0x57e10784ed02c2 0x243c463817b11f1 0x57c3f08053061a)) (q (w 0x76c276878b003e 0x150c6428157041e 0x1cb20afc4ed02c2 0x3a04394416f8e86) (w 0x5842a2816f0226 0xbb40af874309da 0x5d40eb415f841e 0x312c3f0417b84b6))) (q (q (w 0x3a741ca8d851bf2 0x150c2a280d1061e 0x55c4aa420f89da 0x255a0afc15f049f) (w 0x96e0b0815f0b9a 0xbfc050851f0a0d 0x36a415190090556 0x3a741ca84bb1bf2)) (q (w 0x1bd412d40a184da 0x13b4642850685db 0x198c20b829c861b 0x2234836808100aa) (w 0x14c67e830d0a3e 0x1f3441e89a514ce 0x215c42e88550b9e 0x24242f68e5b066a)))) (q (q (q (w 0x256c48c89651182 0x96c00f8d4705da 0x150c06b80a112fe 0x55c0b0815f1452) (w 0x147c843405589da 0x1d045148f250b66 0x412c1cb901e8143 0x28427084db08fe)) (q (w 0x35c27685430e82 0x217472e40a19452 0x3eac44985ed107a 0x96e4b0891f121e) (w 0x28402a906b0dea 0x7c0b0815f0b9a 0x3a745c08fa2853b 0x2ad46268d4685db))) (q (q (w 0x27a4019827f050e 0x9c42087e108d6 0x55c27685431716 0x58451480d101ae) (w 0x262442a8a67111a 0x256c0af906b12ca 0xbb46a3430d803e 0x299c1868343156a)) (q (w 0x2594446898910aa 0x13b42a1829d12b6 0x154835826702ae 0x7c0b0815f0142) (w 0x154835825b13e6 0x57c2e6801f0142 0x3d9c712405582c2 0x173402a8bc28143)))))))) (q (q (q (q (q (q (w 0x245202ac16102be 0x20f412dc94f20da 0x15477f429d90ba 0x5840af85cd02ae) (w 0xbb63a289de80ab 0xc362f385ed1235 0xbb42d28df90e51 0x13b42a1801f1c56)) (q (w 0x57c0b080550e8a 0xc3e3a2872885db 0x1a14019838f02dd 0x5841768d13061e) (w 0x274202ac15f00aa 0x106460b415f89ca 0x2014533843b187a 0x173c42e885501e2))) (q (q (w 0x2a0c10e877119f6 0xcc2f984d1064a 0x257445f88f121de 0x3c648389171286) (w 0x3c40b0c5ed19f1 0x3f943f083fd012e 0x26820b7c4f909da 0x1e6c3c686630846)) (q (w 0x20d463c8c3d00be 0x217c67d85cf14ce 0xb0c192821d10aa 0x239c01985e71312) (w 0x246c47e8913116e 0xff404b80f102de 0x13e42768fe50fc2 0x3fca078d0450a6a)))) (q (q (q (w 0x196032806f133e 0x11cc23d8c850fc2 0x15fc390815f01e2 0x7c2b085870b12) (w 0x20aa0b7c05502ae 0x55c078816f0a6a 0x16242c38561003e 0x3c602a815f0afe)) (q (w 0x21242af867518e9 0x1064092876d1052 0x20d421d8c670b42 0x217442f884f100a) (w 0x13442f987710dae 0x250c4ae8033043a 0x24520b7c907122e 0x1e2c1fe816f02c2))) (q (q (w 0x13e438c853701e2 0x158402a861909da 0x55c00f85890b0e 0x1f82078c7090afe) (w 0x3e407f8549190a 0x3c43878713133e 0x582078c05509da 0x57c35790930ac2)) (q (w 0x3c6078801f00aa 0x3f9429a847300c9 0x13b43f090c1103e 0x58685d880280cb) (w 0x10ec1fe80651fd1 0x17a426888f702c2 0x25b42728691083a 0x24744e8894912be))))) (q (q (q (q (w 0x10cc2b0805501e2 0x55c2bf801f0b0e 0x3c60af8f9480cb 0x19602a806503b6) (w 0x1eda0b0c01f129d 0x10f42d081050136 0x2d6463384d10cc6 0x247c4b78a63083a)) (q (w 0x217441e88051296 0x26e36b885f106a 0x24542b08cf902c1 0x2fba0b0c161061a) (w 0xcbc34b416f8e72 0x7c2c4858702c2 0x58603281570afe 0x23dc032816f1fd1))) (q (q (w 0x58402a89d109ca 0x3f2c2d2406582ae 0xb4176c4ed02c3 0xc3e032805509ca) (w 0x2c8a19ac6471cd9 0x194746833502ae 0x1a3c601433d80aa 0xc3e1878055067a)) (q (w 0x2c43b781d1112d 0x14140ae897f00ea 0x32143698c5f0fc2 0x1c5c1918211042a) (w 0x354013899f0b7e 0xbb423980cb134e 0x13b42a287230a86 0x7c03280e500aa)))) (q (q (q (w 0xb8200fc30f1f2a 0x1d63478479140a 0x7c2768fcb0f15 0x15200fc15700ca) (w 0x1d44fc42e18802 0x1d602a80650cf2 0x19400f8b2f12ad 0x1d479a42ed80aa)) (q (w 0x3fe200fc2ed003e 0x151423980cb16fa 0x58203acda70a86 0x58603284ed05c2) (w 0x16bc28f8fcb0a39 0x139c51481610216 0x1544ce854308e6 0x2ebc032801f09da))) (q (q (w 0x28a40b080d50016 0x13b402a80651b4e 0x58433c8e6482c3 0x93c0328055003e) (w 0x1c2038d48803f 0x12643e4854880ab 0x106a032c4ed0816 0x19423f89c11b26)) (q (w 0x16242c3801f00aa 0x217c3d68b1082c3 0xb8602986df049f 0x16e472882ed92f6) (w 0xaac00586d31d16 0x7a411980d9004e 0x361451b8d2903be 0x5846c682671b6a)))))) (q (q (q (q (w 0x55c276864d16b6 0x1f3a0b0c397003e 0xaac0efce8b049e 0x296c0298f810466) (w 0x1f8400282751cd2 0xd2c2058d4900aa 0x284c6e187171382 0x1560b08397003e)) (q (w 0x2c820b0c75d0e55 0x3baa0f4c3cd07a6 0x16242c3803300aa 0x8c2058d4880ab) (w 0xcf66278afe861f 0x5821e6c6111af9 0x1b4c13b839b05b2 0x1c5c004833d079a))) (q (q (w 0x1f7c5d2847f07e2 0x148c7f280ff16b6 0x13b428287e11a92 0xc3c274805502ae) (w 0x2f0a19ec587003e 0x35145ad84178e2e 0x162419e8edb1772 0x2d4c38b433d80aa)) (q (w 0x11fc24c8bc30462 0x161c27687e11fca 0x3bbc221441b800e 0x10ee4d2843391ae) (w 0x1f3c21ec8bd10aa 0xa947b882fe8887 0x55c11884430736 0x3b6c0268bc31a52)))) (q (q (w 0x7c19e8e690836 0x10a41fd433d80aa 0xbbc2dd85dc8837 0x167226dc6050332) (w 0x2ef2244c48f0912 0x3a2c170448f87e2 0x163a270cd8d05c3 0x17944bd82ef176e)) (q (w 0x6741fc800a89d3 0x138413282ab0da6 0x8c45d287e11fca 0x13a43928d8d00aa) (w 0x55c00f833d10b6 0x23189da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2804229396314603143186),(6,136903896236219),(7,136904634491092),(15,140202431127752),(21,222656339492894),(29,188022796804115),(30,15975263202939601338387),(39,128658296758419),(42,5172608730880458533862456979579001),(50,8744743096368468926644),(58,72846562340428466443927711),(60,1144051209248342203),(72,304929891280367024284334471495803389280402),(73,122607761555607),(77,343044507239934483362122034127509236744238),(80,77077876491556762013655195),(95,129758010237125),(105,873801142920011931),(114,1049465171914481850),(117,11806208975238511067165),(118,102770500966292360578662429),(119,186922681475101),(120,1148556459216986331),(121,186922681638989),(145,279803768318201326599965736985),(148,12986944728738600034329),(151,58488323967010291819139297937610440727),(152,10625756950164750401559),(164,77380661272200542113988760),(168,77077581330127588162920617),(171,140204444442837),(175,1148547112562811067),(176,631425591512845717163984027838),(181,528167417006699324610930960604385333444632),(182,51177002030722407144531025203097255964),(183,140204713009345),(185,9335002860335821774996),(189,72846340749793457857699976),(190,41875428493352108532257335508106379411),(193,15237474504785585840163),(196,13208377720715449065507),(200,9408979019705008005323),(213,8486511200633676578936),(214,1148554810351927471),(216,49186790657699912006230327920691535896),(217,1121522766086627540),(218,1612349146718330947),(220,4787126568747871563520468321624224),(223,53173663536852210678830509801718898729),(237,1148557009375420629),(238,1148548761762848927),(239,8265006136216093925396),(242,1148548761762848943),(244,636366469308239144121206513800),(250,1053946229137195179),(254,61150978456985183217012938381191389221),(255,89464347849000257130405926),(256,13577312605488242360365),(259,11806407135271382786080),(261,1148557009174118593),(263,5172640917321406148755610729373848),(271,71939757092565227463319718),(272,138554573144176),(274,1148550412104114359),(280,23295503715939500906312669259621568399195151417465),(289,61146779990770796269605926965264760860),(291,6491103965106261146749767719919624),(295,113949523504815015809450004),(301,1612415123858595950),(305,1080994218401947837),(319,9408767322481753350302),(320,8080520668986196787347),(327,932350688801276086),(334,1697983516778635374),(340,636378257441920140268243591320),(344,70729318639943150436868250),(346,819738701373907003),(349,6863008542919232012345),(351,71032472432048845350150319),(352,1153061707037761695),(356,36574175444388093037453337),(360,1139516820879220884),(363,93700606277005850618298406),(364,869295345141883030),(365,869295345343127705),(366,579423041849166354041236045975),(368,67706930267882243316719720),(369,500914421684384457403976454189630320001052),(371,7527140876319328665753),(372,594281949503941177945273237568),(374,41210936217157393462462574905913188408),(375,77077581330124837706023058),(377,1153061707843330255),(378,8560329705973794463902),(379,9187383869000824176793),(387,1139542662825083037),(390,1080973869852729447),(391,8080633283718845726866),(394,626470204061691473867834638491),(404,2292152470063406320357208804917278),(406,11363460092572981370921),(407,1117025214377279707),(410,139103993028781),(414,347127895927023689524386465341847289323641),(415,112163139592379),(418,112162871140533),(422,112163139592373),(423,5679629344195369919104704464748564),(425,348491185430772843736645289039547690598558),(426,72544293987516567415898292),(430,1135012671898730676),(431,14228742341),(433,42374031008260920417884466321338785950),(444,11437553315291882373142),(446,38084041293694983679098910),(464,129758144454851),(465,6936818042713255731354),(466,918837140468826260),(471,8518926504459893220884854073851969),(476,1044962122311262374),(479,111613651992722),(480,1148550411634352303),(485,631419546256463752325141651614),(486,5030631862445380626379100524970136),(498,188022797148227),(501,21742435206570108637013756897294682189030298615983),(511,56494056013015842981386567069385064466),(512,1148547112294326459),(523,129758077092026),(525,69823804956933137469309123),(527,252563646918799811048087240722),(536,58337681405927365620785305),(537,11437846119095173578805),(541,15237875398279341211701),(542,13909709824972253724824),(545,7084387493902797701241),(547,1008926177526521949),(551,8671010170415783207082),(554,1148547112294113427),(555,1144050660432199899),(580,1585320401457225797),(581,1148557009174143195),(583,126458804134087),(595,13577312604388730855503),(596,22951878678),(598,22952140879),(599,126941269766614630185648198),(600,76473745623140025419653306),(609,96718234826095758131191840),(611,1004406083547447455),(613,12986944728738533318729),(617,33852911673072115048103966),(621,77077802691053722220699794),(626,1148547112294113455),(629,9150593976835215442012),(635,119860996235427),(651,140204713017569),(654,8191340774156578226328),(656,74961665858264322745925697),(658,109959283875945),(659,1044962122311262411),(661,122060489220291),(664,51177569990189324513080893085417979932),(677,96720264112064002395602969),(680,1148549312391266462),(682,1148550411835891925),(686,37480242601799904649379868),(701,38084705520614419095470110),(709,139653010940122),(717,500948818359182252274793814245861390483504),(722,8191340774156578275486),(724,9445818463006825767088),(725,13208949749344904216614),(736,109959283810407),(741,999919526350282923),(742,9408979012007554146517),(743,4464580473188065386516),(757,111225344864161881983033385),(759,76171477256715677839311016),(760,4766940730557981388619880498536584),(762,631425591512845709467268415678),(763,131954818482281),(771,1396215952123822142),(772,8080633278770573648034),(777,4868352778576129060271875627196552),(778,1153061708312797359),(787,6490965352094321722996128225886240),(798,4575283480918569091100),(801,1148545463832142019),(805,16980517057),(806,138554573168874),(807,7261382444898779569087552174874647),(809,138554371817629),(813,139654084771951),(821,945858734197319567749109768286),(822,13208350699117684908079),(823,1612358492567167055),(824,14093884486097931083823),(825,122110399611678914249343022),(829,1044962122311000235),(830,53173988189125156632816830249959915576),(833,1085494518957334697),(844,1396185707835744281),(847,1144046262788341919),(849,792358093870198121375482757176),(857,8781717661403473027242),(859,279803768207655981692475416604),(860,1153061707239088303),(862,12618626915187398492254),(863,5172638445673232115007359169323183),(867,70729171052474814881349786),(878,4464580490782197587993),(880,631425591512845713315693576367),(881,631419546256495286870529867970),(882,8634076146024165359791),(883,8191340772507981930670),(884,77077581330134735458492562),(885,631419546256477270272393207995),(886,139101979893948),(887,96717644530288698296041501),(888,1153058407294771353),(889,767590531287203621888407830566),(899,14499708363665591451706),(901,114856217959600177449631804),(913,9408979010358085329089),(915,8523418196279563821224),(926,8560329705973593170078),(931,2497981585482308766400196094417924136629354632),(937,8671014676765800259753),(938,475423382946119685374078263316),(943,213859441066002),(944,102767992781118714835337241),(945,216058464321554),(946,216059135492124),(947,218257487577106),(948,220456510832658),(949,174277693636636),(950,224855362748446),(951,64383048409762013009870901),(953,3481897),(954,544986138151419924),(955,3547457),(956,1544788004811014176),(957,127007687327890),(959,3252489),(960,213310356422684),(961,2878034374362090684444),(962,217708402933788),(963,220457316237342),(964,71032472535639334233481378),(965,74961665916834213485117621),(966,213860246470686),(967,1148549312391004318),(968,217708537167902),(969,3578961116714716307476),(970,3416379),(971,869297544769216676),(972,3416411),(974,3219733),(977,1541641414099589639752234892959762),(979,23576045938027306682605586),(980,3350807),(981,574473698252265855907775398024),(982,3514649),(983,3186971),(984,3219739),(985,5172640919135237649581518840619194),(987,23576414872910430543773720),(988,2367765),(989,124259512279187),(990,3219787),(991,1080994217730908366),(992,1139516821147672730),(993,9408686257138100986026),(995,1058450378587398298),(997,34155733455305280252715033),(998,3416373),(999,1693459025222631545),(1000,8560329705973794521246),(1001,1396151622572630041),(1004,3800349064997367988247),(1005,9445881505703886545070),(1006,1148544913472184495),(1008,120410819035284),(1010,188022998655046),(1011,9445881514499979534494),(1012,12618410716013783662650),(1013,9187383865151929393300),(1015,586847658626514359212085313688),(1016,9298212978621948969053),(1017,13020618931),(1019,3219781),(1021,2679109),(1023,3252551),(1027,1117009262800502852),(1028,96717644530287597978984473),(1029,1071985919098699949),(1030,8302034751047589240992),(1031,127007687467186),(1032,3579091735398232530973),(1033,3449173),(1034,1040455773703495846),(1037,3449175),(1039,1058466322244468931),(1040,8191340759861316305042),(1041,96718234826097957422948393),(1046,129207314702514),(1047,2892119),(1048,67103463608383189422661794),(1050,3514721),(1051,6789217068525479542932),(1052,12986944728738130272281),(1053,76171182140350540895584410),(1054,3481959),(1055,3416427),(1057,7140002462434670461387701423521886),(1059,8670956118421477253266),(1061,70125077064037075755761816),(1063,3481969),(1064,76171182144862937689981130),(1065,614090803816416128959495078054),(1068,4464548966684787482649),(1069,1153060607526346933),(1073,1071985916682657955),(1074,76171182144862936817508547),(1075,14631256189),(1076,3416445),(1077,124259109609619),(1078,3383679),(1079,981884784526180375),(1081,1053941830285353125),(1082,8265006135116582330453),(1083,140754468823227),(1084,9408879922368914677918),(1090,8523323606392395554974),(1099,4868347815329774526725513747595316),(1109,5030631862444790263005949436297276),(1113,66196474077746041871122582),(1173,1053955576194228371),(1178,7084410014100092207255),(1183,17047716058),(1204,886396504000022855628754444311),(1210,67706930276905387436548254),(1211,9372081028500267327591),(1212,112161730027669),(1213,136355549855849),(1214,864790092622274615),(1215,864791196093849657),(1216,58035376137026914900451385),(1217,8855473099851233566804),(1218,7084369471803746623542),(1219,1116998272918429749),(1220,206716307120231),(1221,8080633281519486935193),(1222,7859263336088862007444),(1224,1693419987928932408),(1225,124258908389559),(1226,215509513912350),(1227,2877989338365145890834),(1228,31132717844420014532444178),(1229,8265006138417130700820),(1230,1148547112294301903),(1231,139104127639708),(1232,1860047126223708230),(1233,544997684500291657),(1234,3383607),(1235,8670969634171382939807),(1236,51176819464275359883681238952865660946),(1237,864783495552507959),(1239,77077544396107593316516022),(1240,13208377722364784074790),(1241,140203773485214),(1243,8265006138417130700949),(1244,25300811798),(1246,13020651699),(1247,76473265913203121821540508),(1248,139101912670395),(1249,1139541013624758459),(1250,554661520648260164208937058456),(1251,14698569890),(1252,2810197),(1253,129208120131762),(1254,28412893000202731292893209),(1255,83569393803297),(1256,140202699612334),(1257,77078356129423425445265579),(1258,1153061708514549982),(1259,122060489056403),(1260,66196437103191451556372634),(1263,1153061707239137467),(1264,3800380596242677555223),(1265,71939609590682877617750162),(1266,1148557009375576286),(1267,1148557009375445199),(1268,140201558532283),(1269,9334908288042316177562),(1272,140754468577483),(1274,7010605019008228155546),(1275,66196474005686798230347930),(1277,130305752391836),(1282,1071985917487964323),(1283,1148549312122773662),(1284,1148557009039663285),(1285,188023401308239),(1287,1612476690067152975),(1289,140204713017537),(1292,1121515067961417897),(1293,3416405),(1294,1017933925329576098),(1295,824258248953872534),(1296,633898146676441619514552549552),(1297,77077802709078018482585787),(1299,544968544019193892),(1300,122060489269402),(1301,869299193969549462),(1302,1153058409375342773),(1303,1153061708514517182),(1304,972894631594926275),(1306,5679698678509197818246021157158932),(1307,1139515171880214682),(1308,77380144655278989020307616),(1310,138554573144173),(1311,113945723119687133609558057),(1312,3449209),(1313,29318849481639955909746713),(1314,972894631594926281),(1315,139104396091548),(1316,1153061708111552687),(1317,1062978719843868847),(1318,1153058409979633880),(1319,113262516822174),(1320,1153061707843354831),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1148524020133961878),(1324,140754468479157),(1325,986392784549527699),(1326,71938096854073946102120617),(1327,12987016787982039982112),(1328,139104395993269),(1329,1612349146718330953),(1330,70427529906895064424325273),(1331,3383639),(1332,423388948212531220),(1333,138553901015142),(1335,25300811846),(1338,544992735221284884),(1339,4464580490782197710904),(1340,1585320401323122720),(1341,1153060607526346945),(1342,70124486727690471777525896),(1343,206716306726967),(1344,70124818809618394554597512),(1345,206716306726965),(1346,76473450290568017609162921),(1347,1148549312122568862),(1348,71939646596776409353797790),(1349,9334921797192333541524),(1350,68010047216050380687458440),(1352,77380661380308926490812592),(1354,77380144830941916288123055),(1355,77077581330120440196440217),(1356,8781695141208057569443),(1357,1085495069048692899),(1358,1044962120431952035),(1359,70126220802705891154796680),(1360,33854018603831621241389086),(1361,762638771867976949219611312224),(1362,188023401332809),(1363,206716306628633),(1364,8781690634857973596329),(1365,11363739320698083385380),(1366,11806208973589176557600),(1367,1531270607113986073),(1368,1148547112294277307),(1369,7464728953445484798667905785438274),(1371,29319329160039565072105505),(1372,96717644530287598515912729),(1373,8633941017688607113279),(1374,77378373745326066475860128),(1375,111225344855152483302449200),(1376,111225344864161882050404425),(1377,13909899000347066622056),(1378,106389641527148871533731865),(1379,1071983718196240547),(1380,1153058409375244457),(1381,1080994218401947820),(1383,1585320401255964752),(1384,111225344864161882050142249),(1385,855787295843999891),(1386,188022797033497),(1387,544992736026779670),(1388,8560311681679344820360),(1391,12986944728738600034325),(1392,1071986469458731210),(1393,13208364209916567019561),(1394,11363577186163292930073),(1395,7969930299079226622021),(1396,70124486750212318741995656),(1397,959370086870974611),(1398,11364059124102127386677),(1399,13208377722364784074822),(1400,855787295844245658),(1401,1148557008100139191),(1402,93695551400730004187185207),(1404,544992735691186244),(1406,22952861790),(1409,7010587002960048496790),(1410,508965588677935177),(1411,1148557009375518942),(1415,837767947586076827),(1416,84633072379160258322825236),(1418,8376890210368387790353628871901202),(1419,124258908332215),(1420,1153061708111864030),(1421,855786745819873430),(1423,1148557009912447198),(1424,65288783480752204265234568),(1425,631425591512845717163984273595),(1426,1139543212782231701),(1427,128656686538949),(1428,128657827389637),(1431,1148557009375551710),(1433,7084401006900703273116),(1434,1153061707239055519),(1435,1148531167630713006),(1436,8634085116382598930465),(1437,77380661380308926557708457),(1439,1153061708514156719),(1440,106389051217826614434390085),(1442,11437274092115052650534),(1444,9408897943914652590238),(1445,1040435979809480854),(1446,1148547112294269115),(1449,923343489412317364),(1450,1585455091832971296),(1451,1697890048626040868),(1453,131957302050973),(1454,945859288190328995),(1455,1040435979809628329),(1456,1058450378654703779),(1457,1008928922883293336),(1458,66527433572374),(1459,855787295844130979),(1460,60755311598650549368701076),(1461,12080996517),(1462,116560313409685),(1463,1396146674501820463),(1464,3121495),(1465,9445818464106941358256),(1466,1396176911138742319),(1467,93695846661227923003342903),(1468,1067481766225600674),(1469,9335110951675620638893),(1470,132507057873052),(1471,132507192090782),(1473,855787295844024467),(1474,65289410679062857581273236),(1477,8191340772507377950892),(1479,1035927981531652261),(1480,65289632134584929007206536),(1481,65289410679062857581273238),(1483,7647047844221995566671809110065212),(1484,139654017638607),(1485,8633891473697612832933),(1486,136347026006057),(1487,1071984270166769859),(1488,122607761547410),(1489,65289853509026811628535944),(1491,11437274093764252966934),(1492,129206912049330),(1493,12618608884295005880374),(1495,129206710608035),(1496,139653010940079),(1497,12618716960788445118558),(1499,15504007314),(1501,1144019870682701883),(1502,126458804101314),(1503,1080987070838218952),(1504,8338932739496235008195),(1505,16913350842),(1506,8892402627248079315142),(1507,71939757146614470708412578),(1508,8670987650768714547362),(1509,8892402629447102578844),(1510,8892402629444485013660),(1511,1071983718196175011),(1512,8818561578617231671459),(1513,819747501359702073),(1514,7859182271295569412253),(1515,72846562344929316084162736),(1516,34155733437280435375947804),(1517,8560293671679284551816),(1518,8781713157803979694253),(1519,139653010899039),(1520,14631256191),(1521,819754099503210553),(1522,864790095776915513),(1523,23576414872910430543740949),(1524,140754468577477),(1525,77380587525766542479900867),(1526,1139541013624791229),(1527,140754468823233),(1528,9408897943914652590239),(1530,14630527071),(1534,70125556787483129102762137),(1535,8560329705973391835302),(1536,96718234826099056934559785),(1538,767595368392479715489584840816),(1539,96718234970215894344867865),(1540,1387144422915153961),(1541,96718530190178667869995049),(1542,109962438058089),(1543,11363739317399145783337),(1544,1769967986112372780),(1545,1085496718383702214),(1546,594281344819634416248291901576),(1548,7139715218935050282448371222577180),(1549,96717644530287048760139807),(1550,77077913389544660568547515),(1551,105557210390581),(1552,1531270607113986067),(1553,4464526443736432287763),(1554,164712784203381060304669810682378391371804),(1555,111225344864161882050142255),(1556,9371810782839703584831),(1557,5132043911672380290133734070780059),(1558,113262651236535),(1559,102266125508775),(1560,188025011970070),(1561,1076488967493869762),(1562,9335115465171859439803),(1563,70126073332352037504467080),(1564,1121515067961434281),(1566,188022796754963),(1567,106398090135934631783112725),(1569,7859159740101682217107),(1571,139103993036956),(1573,98966449619093),(1575,8781690634857772146863),(1577,1585320401457225760),(1582,129206710657187),(1583,129206710624419),(1584,1058461374173601938),(1585,111225344864161332294426697),(1586,1040456322787778709),(1588,12618608874397388030046),(1589,1053954476615459010),(1590,128106796474565),(1592,117112149917858),(1593,131956831412335),(1595,120411020501140),(1596,12986944728736788094997),(1597,188022797180995),(1598,111225344864159682557222981),(1599,8670825501388973662362),(1600,7859258839086237180056),(1601,8670969634168966987923),(1602,13624737989),(1603,972894631594909896),(1604,873798944769237138),(1606,13624737991),(1608,544982288182976537),(1609,140754468872348),(1610,1396146674501804054),(1611,869297544567750809),(1613,1148521271623344298),(1614,77379554463061318086918296),(1615,117579473290164895983525910),(1616,111225640025578958186094633),(1617,71637488735172821102379162),(1618,1917114),(1619,855786745484386458),(1620,8744603470484557111450),(1621,9445818456959042003104),(1623,986403780672577693),(1624,12544222869319833788441),(1625,1153060606049755323),(1626,140754468511931),(1628,139101912670389),(1629,3800349060048760324114),(1630,7859159753297432559769),(1631,1008928924963709084),(1632,581901641568073349944506171554),(1633,122060489154755),(1636,9187528014427953094850),(1638,1535780805556273184),(1639,846779546229661850),(1642,72846340790327503502999688),(1643,57732997009081030029770888),(1644,1148557009375469775),(1645,1004406083547381919),(1647,1148547113099509926),(1648,12987016787981905911881),(1650,7646748228274855644839621587116095),(1651,9334921800491271078058),(1653,70124486763723117825433736),(1654,188022797033503),(1655,66527433375766),(1656,66525151559702),(1658,4706088536082561923127191480320136),(1660,544992736429457481),(1661,36573585004459797275672607),(1662,1396151622304178207),(1663,579413671530262612657850040474),(1666,4464548950739855515677),(1667,131957099724859),(1668,96725429056287803458363437),(1669,1139513522209980564),(1671,11363464596172608692259),(1672,8670969634170040967327),(1673,1148550411030372527),(1676,1139547610493231288),(1677,918840439138066596),(1678,188022998654998),(1679,1148557009375445182),(1681,1153061708312830135),(1682,7121303500596230414482),(1683,1540287703919845449),(1684,10403119255),(1685,1148557009375576254),(1686,1153061708111863998),(1688,10330428913095199105044),(1690,1040437629345521833),(1691,139103993340097),(1692,12987079847173117616205),(1693,1720444884026400799),(1694,1062978718233223331),(1695,4464580473187998277668),(1696,41210124826677110246065858751696650388),(1697,102266259726501),(1698,851282594758877330),(1700,66196547842207636906016914),(1701,130305551278274),(1702,34155032438498081972142108),(1707,12986944728738130567197),(1708,11437274093764252966950),(1709,8228198220861722239142),(1710,1040442028197167250),(1711,76171071441878296795906217),(1712,5111756551216446610158013136617644),(1713,767598993767958985974502326310),(1714,13020602547),(1715,8191340769758934417566),(1716,1153061707843117231),(1717,1148557008704118959),(1719,8560329705973458952358),(1721,139654621249656),(1722,9445818456959444754633),(1723,1153060608734486709),(1724,140754468872379),(1725,119857573224594),(1727,38085258972482823352860702),(1728,918837140670292132),(1729,8707921672961711890595),(1730,1139515171880214698),(1732,70126184012814281074090120),(1733,70126220726137000102748296),(1734,959382182841196697),(1735,130307363242181),(1737,120410080764051),(1740,11363757331797856657428),(1742,140204712927420),(1743,126459072594119),(1745,1860020734723022873),(1746,1612415123859095720),(1747,129207516225731),(1748,131405465313438),(1750,188022797099039),(1751,140754468872427),(1752,94569275646117),(1753,1585326998728319008),(1754,140204712665269),(1755,7859218298442515480729),(1756,855785096552456355),(1757,7859159751647963676825),(1758,8781713157805590405283),(1759,986405429872631956),(1760,37479504587904174864564252),(1761,139104060137653),(1762,11476992165),(1765,7859128224800700661913),(1766,810737553594581141),(1767,1148520721666203814),(1769,140754468479163),(1771,70125113998057619821199513),(1772,140201558532279),(1773,574474002033287802400930152614),(1774,1917053),(1775,12618437737611547885632),(1776,574473699432992604957456220296),(1777,29319587364915352441364505),(1778,1148557009375445175),(1779,12618392700515762552884),(1780,1153061708111790287),(1781,1153061708111470767),(1782,105565196853305),(1783,188033535836230),(1784,855784546662473897),(1786,131956429430987),(1787,8670956116225205797063),(1788,131407344656581),(1789,70126220762172394527023240),(1790,105564391481393),(1791,12986944728738600329247),(1793,986405429872664729),(1794,9445746390017477181599),(1795,140201558548671),(1797,74961665934849711573115017),(1798,72845197051658138817970329),(1799,8634062630276407222431),(1800,58337681405931763935813792),(1802,1148557008100139198),(1803,864779649745617045),(1804,1148544913472209071),(1805,107212988154007),(1808,932356736383549611),(1809,1148554809949610209),(1811,139104932946113),(1812,140754468823221),(1814,7527140876319328641172),(1815,9408979020803646800030),(1816,767559398163359709213340713015),(1817,767559398163359709213340688439),(1819,71335294344902343740719266),(1821,14093884489946221781047),(1822,8301994215352340856980),(1823,1076460377775333538),(1825,1693489815441162361),(1827,999919526887129244),(1828,9335124487216131555484),(1829,1067454278904684692),(1830,9372026958920352137279),(1831,1067470223769706644),(1833,633902376736029476273035395222),(1836,8744603467186022228116),(1838,1693419987324641305),(1839,873797844854939794),(1840,9408884439712907468966),(1841,873802793932513434),(1843,9150593986731289845845),(1844,117111478493331),(1845,860282098304696475),(1848,139104395993275),(1849,140204713058491),(1851,7859263338287885222045),(1852,539799590273130441112164728978),(1853,1153061707843092655),(1854,1153061708313141441),(1855,1058459173606678686),(1857,6936804533563976655011),(1860,8633941001195530043449),(1861,864791194214801465),(1863,8523224525002509721750),(1865,7121289988698977624212),(1866,71939794188730202393526444),(1867,9372026979805838426182),(1869,72846488553457668425375913),(1870,1148548761762881719),(1871,1040432131384615062),(1872,5030592242923662081461603888447636),(1873,631425591512845717163984273591),(1875,9408879910273146044591),(1877,864795043109781656),(1878,9371954865034578108441),(1879,113262516986039),(1880,3800380598991456624663),(1882,58337459986447837324140680),(1883,1148557009174143183),(1884,9408879922918737649830),(1885,8523301092793580413097),(1886,9482639886412710297796),(1888,7010591510958125162646),(1889,1148531167496429742),(1890,7010587004609718722710),(1891,1148557009375183023),(1893,41210003132221906298417061860935516322),(1894,140204713058485),(1895,70125519893996081396629640),(1896,6936804533563641110676),(1897,36574175493945281862967337),(1899,1148547113099706558),(1900,574472490285780533497394913416),(1901,1053962723623739546),(1902,72846303896839356083912840),(1904,855786744947359891),(1905,12215083159),(1906,8707849605472270713027),(1909,2064618),(1914,9298240000219713241181),(1916,7822284278442500808763),(1918,139104060276923),(1919,138555110015096),(1921,2080893),(1922,524943402849046212464709173394),(1923,2081020),(1924,15033426015),(1925,76776124715054914449703099),(1927,1148538315395907738),(1928,13872816334623797616744),(1929,17047716074),(1930,1917055),(1931,2081002),(1932,5030513008111428601936143814164630),(1933,1080990367828803655),(1934,1144052858850607199),(1935,1121499673456353443),(1936,25234964584),(1939,2064511),(1940,8855301946572114747451),(1941,56221729135165843711418514),(1942,8781708649257691111597),(1944,1071983719001669795),(1946,1523837),(1947,106663836426386),(1948,140202833617055),(1949,120410080796831),(1952,2080954),(1956,1531277205324603421),(1957,120410818994335),(1960,102265185853589),(1961,4464494907544125743129),(1962,17047568570),(1963,108207716346633461786214464),(1964,7121267470700773654676),(1965,122060489179298),(1966,1148538315395907746),(1967,1139516821416091809),(1968,1693419987324641335),(1969,986394983572717723),(1971,1080995317913796767),(1972,15238064573655765549183),(1974,6936791021115222990996),(1977,113263121064133),(1979,127007687352483),(1981,959373385405841557),(1982,7969952822024897732770),(1983,100067638714425),(1984,106663500767381),(1986,64080005239605309669081234),(1987,12618626872300136022071),(1991,8191340772507377950882),(1994,2064570),(1996,100065759666233),(1997,255925836457943160949779031575041587463728785420156946),(1998,122608969900226),(1999,1144028117624897718),(2000,63475763668198435427893396),(2002,1058461374173585554),(2003,824258248618221716),(2006,626461740473937834767331590290),(2010,6826119565520749650066),(2012,8855301945472603103291),(2013,138553499009120),(2014,767592344971126034494074978376),(2015,5030607092158840253081118258462779),(2016,105565600006207),(2017,873797844385079445),(2018,9298276029016732139588),(2019,124258908299445),(2023,128656485163167),(2025,71938096881095543866368166),(2026,1523839),(2028,1040446975664078994),(2029,487303126885849979620981401390401326383122),(2030,122608030015637),(2031,8634080649623994278074),(2033,106664641708181),(2034,986403780672569493),(2035,1148557009375158447),(2037,138555109621880),(2038,7859231816388424515733),(2043,8080547703229284343963),(2045,7748447747163028619411),(2046,8781713157804248031390),(2047,6936804533563976687785),(2048,8818597631606459613381),(2049,7084387493899240202298),(2050,77077655076578633851642046),(2051,9408879933363896836265),(2052,62266690297158011813347483),(2053,846777347407683748),(2054,1008908579635978298),(2056,9408902456311715061933),(2057,131953878605936),(2058,68310876637341842926805155),(2059,71939794188732401953521810),(2062,819754098429468729),(2064,8707921672961711882405),(2065,972894631594533017),(2066,7121258461852318597268),(2069,120410080534679),(2070,9298167936026860560442),(2071,106663500800151),(2072,1013427028241064089),(2073,7010587004609114611861),(2074,986399381552259228),(2077,138544975421525),(2079,113811936993429),(2080,8634062631925674623125),(2082,986407079945781434),(2083,70729097265500169176367258),(2084,1035932929870848162),(2085,986399931912011934),(2087,954829648435904532),(2088,1117009262800306196),(2093,8006733704237640089753),(2097,71637525696215513090637978),(2103,999919527893639315),(2104,986405429537317021),(2106,56826228893425309376782393),(2107,873798943896707223),(2108,8634089656822443270298),(2111,986405429537317011),(2112,756688308402659385),(2114,7121258459103539544200),(2116,1013430326977437892),(2117,76473266012294409124085941),(2118,139104396075233),(2119,113262516879515),(2122,139104060276917),(2123,22952468574),(2124,959382182840967220),(2125,959373384130699413),(2126,8892393610151810646217),(2127,8892389109851255054537),(2129,113262651236539),(2130,116558635663509),(2137,8892393622247377756318),(2139,842274297536159913),(2142,1035937873579016286),(2144,120411020501188),(2145,96718529974004236287385648),(2147,7010609527555859275949),(2150,846779545692692634),(2151,8892389109847899226268),(2154,76473450290566917829034137),(2155,36391916720970024906764650704704594066),(2158,11437526295343385714710),(2160,76473228907116186484154521),(2163,139103321989308),(2166,626468692350924544884723851428),(2167,8486367063999016386617),(2168,93696437038099775996993558),(2169,9335110967619613073595),(2171,55617340003330373889319048),(2172,959382182841319577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc0058a9d0629 0x8c42038edb08a2 0x1542c4801f1fbe 0x3962118c0551786) (w 0x3e5418ad0951972 0x102c76d80cf004e 0x8c4135907f00d6 0xcc02a801f067a)) (q (w 0x106a02ac5890b0e 0x2edc54c4231976e 0x1cac7ac875c867b 0x19421fcc39b1be2) (w 0x1c3c38980650432 0x7c3908eeb10b6 0xe6c155405580aa 0x1944587831480cb))) (q (q (w 0x2552270d09516b6 0x2c6a02ac15700aa 0x34c404e88dd00f6 0xb1c096885f0f5a) (w 0x230c447890b154e 0xadc698409d928e 0x19640da42c7825a 0x235c4a789051c62)) (q (w 0x20f44d2895112a6 0x1b641b2885d10aa 0x1c8c4e0897f0632 0x128c5c581e3061e) (w 0x3cc44bd82731d3a 0x37e47c78b27096e 0x275c2a280d11a92 0x55c2768543003e)))) (q (q (q (w 0x55c6a48df91646 0x3442a189d7003e 0xc3e27680550a8a 0x13a64638d3f11c1) (w 0x141e1cc80d7194d 0xc3e0ab830f12a9 0x1b4c2dd85b90c11 0xb822afc26709da)) (q (w 0x262c39187e1041e 0xc3c2af897b003e 0x17d2170c15700aa 0x20844f4827f0676) (w 0x41fc0ab897908d6 0x151406b85430fc2 0x172c3e1427f89da 0x157e6198b2288d7))) (q (q (w 0x941a1846b2096 0x150c2a280d704fe 0x154187826709da 0x431a13fc2e102ae) (w 0x3cc417642e1872e 0x12dc10783151302 0x2e2c10b847f0976 0x370c2a18d8d1f1e)) (q (w 0x1540ab84ed0e46 0x102c1a2840704ce 0x83e187801f04fe 0x55c276855f0a85) (w 0x83c00f840b080e 0x55c4aa805504fe 0x13b487c851c841f 0xbb61788b9284ff))))) (q (q (q (q (w 0xc3e00f805504fd 0x229a1a1c20f1785 0x1c0c4b28909037e 0x1b6c47788610eee) (w 0x26bc1b2819b17ca 0x36fc39185e1200a 0x410463b8451087e 0x2c9c6fc801f041e)) (q (w 0xc3c27680550a86 0xbc01080db009e 0x1c8c2a18b271856 0x83c02a84ed0a8a) (w 0x3a8a0dfc343061e 0x6fc4aa430fa002 0x9940ef41bf82ae 0x1c8c4c58bb70da6))) (q (q (w 0x1f84029801f20fe 0x15142d280a109da 0x6fc107805509da 0x423c15541df8686) (w 0x16e42eb854505ba 0x3a8c27686e10d26 0x3f3c27042dd82ae 0x410427685450a86)) (q (w 0x1386135828c8687 0x1ca4374834d0786 0x37e45938e0f073e 0x41042768543200a) (w 0xd0c370864d017e 0x14760ab801f0816 0x147413282dd0da5 0x7c205834309da)))) (q (q (q (w 0x35141e18b5c85bb 0x13c1cf8729077e 0x1b948028df90142 0xb7427685430a8a) (w 0x77c2058343061e 0x15400f815709da 0x55c4aa81bf041e 0x13c844801e809f)) (q (w 0x5040558c7680ab 0x16bc230874501ea 0xbc26b84b70b5a 0x193402a8b27017e) (w 0x146c51485cd0a86 0x7c276804f0afe 0x278c224833c809f 0x1a24021800b0066))) (q (q (w 0xb1c45a40559396 0x28645d887b1162 0x217c3d6897f1621 0x65c10f41bf8dae) (w 0x3fc1ad87250066 0x189431087170e1e 0x5bc62f8fe30da6 0x237c3c9889083bf)) (q (w 0x6fc4a488f7121a 0x5bc4bd83cd03be 0x83e2478df500a6 0x83c838899f2129) (w 0x3f9423d847300aa 0x43043f0852302be 0x13c00f815709da 0x13a02ac5890b0e)))))) (q (q (q (q (q (w 0x83e2c485871692 0x2c26d815d10a5 0x272c7f2804308f6 0x55c27685050fc2) (w 0x13c34485b7003e 0x8441d8ffc843f 0x366451a42c78016 0x2864bf80a1069e)) (q (w 0x87e4e8820f043d 0x352216ed07f1f49 0x148c3f08c4b058e 0x379a163c4ed0a0a) (w 0x6e4191901d0ede 0x9340df838d047e 0x6fe1cd8ec48373 0x1b5c42a8a670371))) (q (q (w 0x78431081bf12aa 0xfc5b180270da6 0xf3416380690086 0x16242c3856112f6) (w 0x1414291815700aa 0x11cc23d8053003e 0x1f847f2848f1bea 0x1a4410f820f09da)) (q (w 0x405a02ac9d1009e 0x84428865508f6 0x9a480a41b98046 0x274400581e10b7e) (w 0x13c00f8157079a 0x11cc6fa848f004e 0x41fc3f08fe508f6 0x87c02a8d8d20e2)))) (q (q (q (w 0x83c027801f09da 0x15413f801e80ab 0xb427280da841f 0x369c16e820e843f) (w 0x15602a804f09da 0x83e34886bf0e61 0x11e42a142c782ae 0x2c220833c85bb)) (q (w 0x161c34489e313a2 0x1c8480b430f8b12 0x161c701899f0e1e 0x7c02784070b12) (w 0x14c0ef899a867b 0x11443088c77208a 0xc3c2c4858709da 0x57c0b7801f080e))) (q (q (w 0x55c02a833d009e 0x9ee13d88bc83bf 0x59453e8433112d 0x14fc080832304f6) (w 0x2c0f585bf0c66 0x215c3e6897f028e 0xcc36b8855134a 0x114c4bd82fb12aa)) (q (w 0x405a0f5c4070a06 0x142420381eb133e 0x31842a884ed136e 0x5bc0af833d03be) (w 0xc3c2c4858709da 0x7c0278055080e 0x3c602780f102ae 0x3d2c17a8c6d13c5))))) (q (q (q (q (w 0x3b5c2db8689133a 0x102c203804f09da 0xcd406d415f803e 0x10f436b40db804e) (w 0x31840f5c95503bf 0x36c0688e0312f6 0x102c203804f02ae 0x151402a815f003e)) (q (w 0x36e27680f10e46 0x184c2e780131155 0x36fc84c8053130e 0x394276897b0a46) (w 0x23bc0ef8fbe84f7 0x9ec17d81cf12a6 0x84410a86d302ba 0x16fc62f87170646))) (q (q (w 0x2c0728027133e 0x1c8c06d80d70196 0x101c02784ed0a8a 0x3c40af897b0816) (w 0x36e0ab801f00aa 0x13c0ab820f0065 0x3e520aec0db01e2 0x57406d815f97e2)) (q (w 0x13b416e40db809e 0x36e02780f101b6 0x31dc21f84510bb5 0x13b42db89cb0086) (w 0xd9c52140f1803e 0x23dc44888df121a 0x25ec0ef8949118a 0x222455c890482bb)))) (q (q (q (w 0x1c5c12083231282 0xab43148621047e 0x402415481970a92 0xe6c138816f09da) (w 0x21843bb87bb1bd6 0x3c44bd8e690dae 0x161c2c480330d22 0x1540ab804f01b6)) (q (w 0x2024482420f803e 0x250444488a31bfa 0x1c5c191821192a6 0xa9469485490c42) (w 0x21843bb820f05fe 0x39a40b784ed0dae 0x1a44078801f12f6 0x9c40ab804f00aa))) (q (q (w 0x161c2c480330736 0x55c4aa80db0f76 0x5bc73480f102ba 0x139402a801f02ae) (w 0x36c2c480330d22 0x13947ca804f0b0e 0x13c2c385890066 0x1a440f2815c81e3)) (q (w 0x39a40268c831396 0x151439189a708aa 0x7c027815709da 0x13607880db000a) (w 0x13402784011f29 0x1342768fa4809b 0x13c00f8055080e 0x51c140899e81b7))))))) (q (q (q (q (q (q (w 0x5bc84a8cb91cd2 0x2baa078c06b003e 0x9c5ee8219042e 0x24c028853f019e) (w 0x1a4407883f91cd2 0x14135806b0066 0x13b42c3858901b6 0x154205804f02ae)) (q (w 0x3c20aec04d003e 0xb1c00284ed134e 0x13406d804f02ba 0x13600f80550816) (w 0x13464180d50a89 0x13c276815d01b6 0x2c2df81b8809b 0x1560168691043e))) (q (q (w 0x13b4027899d02bd 0xcc026857f0b9a 0x13b44ce8da700aa 0x1342bf8a290b9a) (w 0x10463b404f809e 0x7c514851b009e 0x2972020c04d0afe 0x173c45e404d84aa)) (q (w 0x73c5b5823e809f 0x3560df8f1880ab 0xaaa06dc5550081 0x3c61cd819d04de) (w 0x1b6a06ac39b01a9 0x17f4197415d97ca 0x6e600981d082bf 0x22220e8c3990e61)))) (q (q (q (w 0x181a107c8bd154e 0xf6210fc855134a 0x36a12ac3dd015a 0x1432138c041183a) (w 0xe84013800b00d2 0x13b435d82512166 0x7c27690f884f7 0x2c62f899a8503)) (q (w 0x14c7f2806908f6 0xa0413884ed0a1a 0x33c621406981b6 0x8cc02a85ee8553) (w 0x14c080853f0c66 0x217c3e687ad0142 0xbec1ae820f10ae 0x143402689b680ab))) (q (q (w 0x42cc0f0821b02f2 0xa040348b7d004e 0x427c33c84ed04f6 0xd742c4801f01b6) (w 0x1c9402081db04e2 0x37ac4e2404d93a2 0x9c406d84ed0502 0xaa2026c9d1009a)) (q (w 0x9c0058e03028e 0x427c35d82512166 0x380c867800a80d3 0x3544cd40a19cd2) (w 0x14243678053007e 0x42cc5eb90110016 0x19e42768b7d004e 0x101c0508271213e))))) (q (q (q (q (w 0x10406d8589009a 0x15206ac157003e 0xc3c00585bf18be 0x19e427680d50552) (w 0x1a4392815702be 0x51c0ed827106ba 0x36c02684070142 0x25542c4801f0082)) (q (w 0x39fc319405582ae 0x9c12886c280d3 0x26dc08040d596fa 0x16fc73f86330a7e) (w 0x161c0a382a90016 0xd7402684070b12 0x3546f581db04e2 0x427c0ab815f00aa))) (q (q (w 0x10406d8679003e 0x19e402a80d51c06 0x55c0af80db213e 0x1364e88041003e) (w 0x1e247f282ef091d 0x139400f850d20fe 0x2f5a02ac4ed175e 0x5e65be802704a2)) (q (w 0x2504444854b1209 0x255436d88610eee 0x2f5c15f8241055a 0x14431080931d36) (w 0xaa406783230a92 0x21ac284844d02f2 0x101c005826b00d6 0x19e43928baf00aa)))) (q (q (q (w 0x36c020815f213e 0x7c6c6814702ae 0x1562c484ed009a 0x2cec1168cdf0bdd) (w 0x1424226843f0d92 0x37ac06a807320e2 0x19e40ed84ed00aa 0x7c020815f213e)) (q (w 0x36c272804d02ae 0x1d0c524404d93a2 0x36c02689d10082 0x3b5c2db82f4809b) (w 0x110a02ac02d0062 0x344c272802d0142 0x36c6d3867903ca 0x24e00f8041009a))) (q (q (w 0x13940ed81571fd5 0x24e04980db0082 0x14240bc80cf1f49 0x15147a880930b4a) (w 0x7c84f84ed1b4e 0x36c33c84e5005a 0xca049c04d0082 0x134020867900ea)) (q (w 0x13b406d899d0126 0x15fc3a08d74809b 0x7e00f8041009a 0x2554020ca6f0dad) (w 0x127c5db83fb082a 0x1584013860f1596 0x14fc1f5404d8bca 0x27ac10982e10826)))))) (q (q (q (q (q (w 0x2d6c026860f004a 0x1c344e3801f0016 0x2e0a026c3970e56 0x1cac386804d01b2) (w 0x9f445c404d872e 0x1d63e68a1b09fe 0x24e029909700a1 0x1b5c42a8a67009e)) (q (w 0x425c155404f92fe 0x1b5c42a8a67009e 0x333c191895504ea 0x2c77082750466) (w 0x3bf42508ee50a7e 0x15844e3804d017e 0x1361cb85e5177e 0x161c02688790c1d))) (q (q (w 0x1361cb81610b12 0x215453385211bbd 0x254c31a89550dae 0x2543a38c350bee) (w 0x1cf47b981a30a92 0x2c5db8b9f0bba 0x7c2978bbf0ac2 0x641cb872b0eba)) (q (w 0x21e44e3804d02a2 0x1782027c5870b12 0x1c52d842f0466 0x1341cb8587009e) (w 0x25544bd90bc809b 0xfbc207404f8ac2 0x136026804e8143 0x13e368853d13ed)))) (q (q (q (w 0xc3448b85f312b9 0x25ec14e86d6817f 0x13432b869512aa 0x40d46a28306809b) (w 0x10bc1f880070a92 0x224206ac6cf0bc6 0x243449788df139a 0x2c840ef88c511ee)) (q (w 0x14bc0e481cb1d4e 0x7da06dc6170bca 0x32fc06d823f041a 0x66434a856116b6) (w 0x9347e940db8c2e 0x11fc2a480cf06b6 0x2edc2dc871716a6 0x35406d81990da6))) (q (q (w 0x13400f86170332 0x162443c89c70d2a 0x1c13b40db8b0e 0x1b3c06a86e30346) (w 0x162443c89c70d2a 0x3f418340d58b0e 0x2c840f54157828a 0x17840d182f902ae)) (q (w 0x14bc36985b9085e 0x7c06a85f70032 0x21e44e38695009a 0x3562c381510b12) (w 0x55e38983550e1d 0x13406a80db0e4a 0x144a06ac04d1786 0x13ac48d80db9682))))) (q (q (q (q (w 0x217c53388351282 0x58636b880710aa 0x1b5c42a8a670d79 0x13406a81ab017e) (w 0xc72026c01f0ac2 0x14fc23782331382 0x2c21482310bc6 0x13c367827504e6)) (q (w 0xc8c0498074817f 0x15843bd80d9199e 0x2f9400f8397009e 0x215453388570c0a) (w 0x201c1fe80bf0dae 0xe5c395875d003e 0x29ba03ac04d0d2a 0x296c11985e1082a))) (q (q (w 0x161c03a83cb05de 0xe5c34a804d0b12 0x22f203ac5610dae 0x36466783230eaa) (w 0xff427d80bf0ef6 0x249c1cb804f0d2a 0x6ba049c605003e 0xf8c0bf875f02ce)) (q (w 0x2f3c5db800b0bc6 0x36413a8050817f 0x5ac0298057017e 0x140403d8415155e) (w 0x144c45e88a31bfa 0x1dcc42b8a1b0a2a 0x1b5c42a8a6710ba 0x10dc302809317ca)))) (q (q (q (w 0x155c1cb804f0d2a 0x7c2b089270ab6 0x8cc57e85e08127 0x24c1e582ef14b6) (w 0xe5c34a85890b0e 0x158436b885514ce 0x1d7402680751282 0x254c1cb86950e56)) (q (w 0x24145378a8280eb 0x296c11985e1082a 0x179445e83cb05de 0x16242c3856100ea) (w 0x25541cb8695009a 0x1d638188ee809b 0x235a026c04d1949 0x1ec4f0817f1636))) (q (q (w 0x14544d884230842 0x217441e894f0a26 0x254436b885514ce 0x3294049c39712a6) (w 0x3cc2ce40bf92f6 0x5ae608876501ab 0x1360268561017d 0x1fd465d8ab31841)) (q (w 0xabc64f818b19fa 0x255205fc4210846 0x3643bd404d809a 0x1cac027875d146e) (w 0x13e34a839704ce 0x249a024c0491741 0x1bcc4764179803e 0x2afc35b85a08393)))))))) (q (q (q (q (q (q (q (w 0x1d20e5c4d10832 0x23d2027c04d009e 0x13c4a841db8e06 0x232c507864e809f) (w 0x99403241df91e2 0x26c44f0817f11ae 0x20f44a78a0f0842 0x145403d851310ba)) (q (w 0x21545338561009a 0x254c027897b0dae 0x3ac44d8404d92a2 0xf9453a404f941e) (w 0x1e743ff805d084a 0x2b5428989950f22 0x299c28a8083010a 0x100a032c6d710aa))) (q (q (w 0x1fdc02e8a750912 0x21404189950f3a 0x20d442a8a6715aa 0x25520f0c6d710be) (w 0xad4482404d809a 0x3403a41eb91de 0x1364a8804d003e 0xc6a0a8c5ff02a1)) (q (w 0x3ec07e8ea10092 0x14bc590814501ea 0x21d44ab40498032 0x12649382f90092) (w 0x68c58b85b91d95 0xe5c763804904da 0x15244958ba08093 0x3d407d80231d42)))) (q (q (q (w 0x16242c38b21028a 0x3ee00c801f0a5e 0x22f44828f531111 0x23bc17c80fb12aa) (w 0x3e5207dc01f124e 0x12407d839b1d8e 0x161c43c89c702a2 0x12600f804d0b12)) (q (w 0x9d4763817d199d 0x3294003839701b2 0x1240af8a9b05de 0x36a024c04d0b0e) (w 0x215442f8a67106a 0x17e47b0855915f2 0x228c46b891512ae 0x249c4aa89051282))) (q (q (w 0x161c0a8801f0ac2 0x36e02683971d8e 0x255c444855910b1 0x249c4aa89051282) (w 0x36c0d18dcf05aa 0x1342b083971d8e 0x3b347ca8049003e 0x364a06dc04d0092)) (q (w 0xd1426f86c50932 0x36452d8af10456 0xbbc7ca8687072e 0x3b3406d815f1536) (w 0x23a2024c04d0092 0x17044a740db8e06 0x1347f38eea81f7 0x57e38188f082a3))))) (q (q (q (q (w 0x2c520bec15100e9 0x236c28a83670106 0x24244ad88f31182 0x1b6c42a817d14ce) (w 0x1cd4766861512fe 0x134343821d0ac2 0x12400f81510356 0x1240a88bc28093)) (q (w 0x28842228a948093 0x8e41178a4d0bc2 0x3c0d6873b0bf6 0x7c02686870092) (w 0x35ac77540498b0e 0x1ce46e9404d8092 0x23c421081de82a3 0x1c3a0beca670e06))) (q (q (w 0x16242c388b306a6 0x6b60a88739071a 0x6b40a8897b02f9 0x6b6024804d00f6) (w 0x77e2ad8adf09fd 0x217441e81ad12a1 0x215453385150a26 0x1342b0897b0dae)) (q (w 0x76e0ed8964835b 0x6b60248151035a 0x13e4b0804f11c1 0x26c4027817f1635) (w 0x2f0c03d86f512c2 0x20f453385150a26 0x13e36b885d10aa 0x13e02785e714d5)))) (q (q (q (w 0x264211810517cd 0x13fc28a85130b3e 0x217c50d8a67106a 0x1fc44c4885710aa) (w 0xeac027894512b6 0x15840bc81ad0442 0x7c024838d043a 0x156c3db404f809a)) (q (w 0x16742d08ad5010a 0x25844a588e10846 0x145428986f5035b 0x215442f8a67106a) (w 0x3f41b041f78756 0xf7c19f834d0432 0x1fc42ce420f87b2 0x217c0fb8835128a))) (q (q (w 0x249c10782ad0db6 0x2dcc36186c9098a 0x1d0c12b832f044a 0x15840278ec70d0e) (w 0x7c024838d043a 0x54477f404f809a 0x7c026804f0356 0x1cfc6b4404d8092)) (q (w 0x7c024804d001e 0x23bc5a288d68093 0x2f62026c855134a 0x227445a8085065a) (w 0x168402688e5119a 0x9ac0e48101023e 0x1b4c4f190750086 0x1c3423d853f1b62)))))) (q (q (q (q (q (w 0x18b431980e30042 0x271c0bf82331c92 0x2f3c66f8c4f200e 0x158428a8513082a) (w 0x139410e85890b0e 0x215c3e685b70d22 0x20d442a8a67134a 0x3f1a021c04910be)) (q (w 0x10c696404d9ab6 0x2bf466f40438092 0x1242b080430472 0xb5a021c85514ce) (w 0x5fc79488dd0572 0x144c20a8cdf189e 0x299c021890b11ea 0x13942b08855134a))) (q (q (w 0x10e02485b70d22 0x18cc0cf847b1439 0x1d4c33d85dd02ba 0x1a4402186d70bca) (w 0x10e4aa80490b6e 0x13e49886f911d1 0x144c1958b710e15 0x1b5c48688f712e6)) (q (w 0x179431a841514de 0x8e417a8a4b19be 0x1584021875d1a5a 0x7c27285890b0e) (w 0x36ba021c0490b6e 0x2f141b140e38e6a 0x1a442c485871826 0x68c4c241518b6e)))) (q (q (q (w 0x1b6c2f289ab0bba 0x1a442b08a6f0dae 0x54420a85b70d06 0x10c0718feb0092) (w 0x144a021c04909ca 0x62c04180851976 0x269453382990536 0x3be415c86df10aa)) (q (w 0x32220a8c8ff11a2 0x99402687bb105a 0x1c1c4ca404d8736 0x144c28a8423010a) (w 0x6aa0aec8f11196 0x158402484e50082 0x108471941f7803e 0x8ae4a188d50846))) (q (q (w 0x3004687841f1849 0x1e9a116c3251a12 0x324413e8c1b187a 0x14544bf88b1064a) (w 0x108471988d6845f 0x26944a782318846 0x1b5c42a8a6702ba 0x186427281ab0e12)) (q (w 0x7c2b0821d0092 0x24140fb85370e32 0x12427288ee847f 0x189c08287a6849b) (w 0x173c6488b03187a 0x108c16183251546 0x1f3410e89431176 0xa54430877710ae))))) (q (q (q (q (w 0x2154533851500f6 0x12ac65042518dae 0x2c0c3d388a50992 0x306c2e7888b187a) (w 0x43bc45f83250f96 0x2174427821d12ba 0x1ec14a88610eee 0x1b5c42a8a670a2a)) (q (w 0x29d41fe881e84e3 0x299c01a8c3d0016 0xeda13ac6d710aa 0x155c6088d4d064e) (w 0x26543d38859025a 0x4b460d88bc825b 0x9de6ab8295043a 0x9ee1568ec117c9))) (q (q (w 0x3ee460d8c910f4d 0x9d413d82771186 0x3c412882710846 0x139410e851500f6) (w 0x21843bb885514ce 0x7c36b885f106a 0x94620a839b052a 0x158427281ab0082)) (q (w 0x12411f804d003e 0x1df40b381b084e3 0x227460787651f36 0x1fc62988811606) (w 0x1dcc3e6821d020a 0x2a9442f883510ba 0x286c7a485130846 0x299c28a807b10ae)))) (q (q (q (w 0x30420b3c6d710aa 0x32ec36e8ae502d2 0x9d40b389950f4e 0x105403d80f104f6) (w 0x22d428985150846 0x9341388903120e 0x8fc14a839b009a 0x215c42a87cd14ce)) (q (w 0x6ac10e85610dae 0x124272801f0086 0x136021897b02f2 0xd9c042822d1689) (w 0x59e4ae88d9117e 0x108c2108e33045d 0x59e28a897f02ce 0x18bc19181d90611))) (q (q (w 0x14fc067899f0e2e 0xd9c03180510182 0x1462b088d918d2 0x21f412590e11131) (w 0x33ec03f83b50646 0x4b6096812506d6 0x25d444c806316d1 0x4b415682cb1d16)) (q (w 0x10847198bab11ba 0x355c0b380510846 0x162428a822b00f6 0x1c240ae80350d22) (w 0x12430c84e50356 0x1c6400f8561043a 0x1e543e681f70a6e 0x21843bb89a510ae))))))) (q (q (q (q (q (q (w 0x2154533885f106a 0x12427281ab0dae 0x144a028c905003e 0x19c080412d8ac2) (w 0x422c4cf870d019e 0x542f88bbf0142 0x94416a8533028e 0xa940df861111de)) (q (w 0x161c2c4851500f6 0xe6c6f5812d0ac2 0x299c36686cf00a2 0x13940d586d710aa) (w 0x25ec2df85bd0016 0x7c0218179009a 0x12407189050092 0x10e0f08514802b))) (q (q (w 0x12427280151f29 0x13639c8a48802b 0x13a028c0631ff5 0x5400f804d09ca) (w 0x7fc5ec40a18092 0x1c2c2ce808501de 0x40b446582bb1136 0x33e47688f511f2)) (q (w 0x90c2d084ad0f6d 0x4b67a48c0f17b2 0x224c0968051118d 0x23844568ad5010a) (w 0x1be428a807b12de 0x14fc4f180cf1f76 0x18b4319863508f6 0x271c0bf82330bca)))) (q (q (q (w 0x2f3c66f87d1200e 0x20d42898515082a 0x1f34427877314ce 0x215442f8a1b10d2) (w 0x161c2b0885710ba 0x1a44272821d0b12 0xf0400f804d0756 0x28402485b7002a)) (q (w 0x18c725883a80a3 0x14ec23d853f0016 0x2f4c3168633033e 0x1d4c33d85dd17c6) (w 0x1b5c36d85e5055a 0xf04026869100a2 0x14602485b7002a 0x177420a85e50081))) (q (q (w 0x158402881a3189e 0x255402485b70d22 0xc0c0b484e88083 0xacc7a482990f02) (w 0x10a028c8e1118e 0x217441e85e7141e 0x215453385130842 0x14413c81df1312)) (q (w 0x6b465d878d099e 0x10844f08083010a 0x10dc2898515141e 0x20f44d28a67106a) (w 0x215442f809b1436 0x26242f3885710ba 0x25bc4b088f911c2 0x108c0428be68087))))) (q (q (q (q (w 0x144c28a8ad50b3e 0x286c533883509fe 0x262442b885510be 0x1be447a88f11196) (w 0xeac10e80430ab2 0x16742ac81ac8087 0x299c41a85130a2a 0xab436d885510be)) (q (w 0x1b0c364820f098a 0x1d0c12b832f16e6 0x8742b089410086 0x1341c683ab0d22) (w 0x7c02081ab002a 0x10e0bc804909ca 0x14602684e51f75 0x60a04dc761025d))) (q (q (w 0x155c4d48f9b060a 0x3d241628c0f0136 0xb6413a88c7115a 0x108403d80f114ae) (w 0x144c28a84150846 0x286c3e68a67106a 0x179c42b885510be 0x25bc4b088f91312)) (q (w 0x1a4411283ab043a 0x6ac0bc804300a2 0x54026804109ca 0x26e2b08049003e) (w 0x108c08280990f4d 0x14542cf88f1187a 0x20d437c84ff0a26 0x215442f8a1b14ce)))) (q (q (q (w 0x26c721855910ae 0x6ac10e856100a2 0x5e4272801f0082 0x1a440218225052a) (w 0x37da00ac0150092 0xbd466f86330c02 0x16242c38239046a 0x7c00785b70d22)) (q (w 0x34b439989568083 0x54020801f001e 0x139479a40158092 0x564e880150092) (w 0xda43d28d0902d5 0x15c21187a7010e 0x1ddc13e85150a26 0x286c3e68a67106a))) (q (q (w 0x217c4308cfb1922 0xb0c192885710aa 0xa020c8111506 0x10bc2f140038312) (w 0x16dc8378e488087 0x105466f8ca48093 0x1b6c42a8a670a26 0x1f744aa88d70572)) (q (w 0x5470c839b0472 0x16e466185e280a3 0x91c60883fe8133 0x1dfc0088299031e) (w 0xac4ca87910f8a 0xae4041808101da 0x21743b988571436 0x21843bb8855134a)))))) (q (q (q (q (q (w 0x10dc67788d70dae 0x52c43c84150bca 0x2edc00585e305ea 0xd942e1821d005a) (w 0xc434a82390736 0x1740a68aaa8023 0x742ab877507fe 0x1b6c42b87cd1436)) (q (w 0xc2200ec7870f42 0x17619383b103f6 0x1743e9801d0f01 0x1ed406288ef0532) (w 0x1ddc07687870f1a 0x218450d8795134a 0xae436d885710aa 0x235c00ec5690ada))) (q (q (w 0x87429b8011006a 0x15a42b6839b06ca 0x12627a80488023 0x2504028801112a9) (w 0x8e43ee809902f2 0x241434a80151c32 0x278428a40119ad6 0x3b3a028c4210846)) (q (w 0x6d4719409b9bea 0x217442a883d134a 0x1cc2050c2b90dbe 0x22f2067c397002a) (w 0x215c50d89a5017e 0x2174427851110aa 0x25044a988d70dae 0x253c2e48a630b8e)))) (q (q (q (w 0x2fe36b885d107a 0x29c3088c1504b5 0xc8404790090152 0x2fc1368dcf0556) (w 0x24c4a785c7082a 0x36a411b8d8514b6 0x217441e80cf0cae 0xb4018897b0dae)) (q (w 0xe5c2728011043a 0x318c171409382f2 0x165c1008c10814f 0x26543fc8ab315f2) (w 0x11aa054c56d0eda 0x255205fc267068e 0x33e03a80938126 0x9941518fb50555))) (q (q (w 0x33e067895081e3 0x1c24289823102b9 0x1b5c42a8a67134a 0x5434881e50c32) (w 0x87400f80110356 0x72096c5370e32 0x15a41b38e330002 0x4b447788d70003)) (q (w 0x253c36b8855134a 0x33c34881e51282 0x24c00a81ab12f6 0x87400f801102f2) (w 0x1a1c4f240938a6e 0x235c14b8af4819f 0x2a428a8af31efe 0x268c4d881b5120a))))) (q (q (q (q (w 0x217441e884f0cb2 0x1b5c42a8a67134a 0x253c507894112a2 0x217442a883d14ce) (w 0xe5c70a412d8dae 0x242c4bd812c825f 0x139405f812f121a 0x33c0498179043a)) (q (w 0x23b205fc0150022 0x2bcc0be412d8e06 0x6d405489050a2a 0x283c32c89a315de) (w 0x87400a812d02be 0x299c42e883d109e 0x7c0d586d710aa 0x24241c68e14825f))) (q (q (w 0x2412097c015025e 0x25ec049812f009a 0x5e405f8015019e 0x13468340118022) (w 0x24c008890b11ea 0x4605f8015019e 0x3baa026c56d19d9 0x3e52049c01109ca)) (q (w 0x2412008c0930022 0xd9c48140938572 0x116205fc8ed11aa 0xd7c6fa809b1c16) (w 0x3458f8bc2825f 0x440078695002a 0x332466f414d803e 0x264018814d00aa)))) (q (q (q (w 0x3c34a8e190472 0x4600a801f0022 0x13445ec8f49116d 0x20d43bb85a30986) (w 0x215c42f88611436 0x22f202ac6d712fa 0x474672807b21ba 0x269402a811f0b32)) (q (w 0x1b5c0b0885511ae 0x40c493890512aa 0x255202ac9531282 0x5364a980998a4a) (w 0x44373405580aa 0x543988693002a 0x15a420c84ae82bb 0x58648a84d105c6))) (q (q (w 0x58400d855b00a9 0x2174520884f1282 0x249c48281030dae 0x177c2f2895312aa) (w 0x119423f815b090a 0xac42a38a370642 0x7c008803301ae 0x1b443668657160e)) (q (w 0x1a4c0ae84f3085e 0x2f6200dc0150e62 0x228c6058ca106de 0x235c31d8f49120a) (w 0x1ddc4a0861b117a 0x218450d883f109e 0x255436b885710ba 0x249c02ac95312a2))))))))) (q (q (q (q (q (q (q (q (w 0x228a0b3c5e50c0a 0x5f64a9816b973a 0x59c0dc892700aa 0x56c191834b0122) (w 0x98423281d902aa 0x151c51b83210636 0x40c06b82b10a0e 0x2c1c00f8011150e)) (q (w 0x1b4400a87310cae 0x6c0ae84f509e6 0xcc2958fd88037 0x1561cc80d90622) (w 0x4400a801b0a8a 0x57610f86d68123 0x237c4628de31121 0x2e40ae8949121a))) (q (q (w 0xc4c0a28163038a 0x12dc2a380d116da 0x25400581950bc6 0x1b4427984f50066) (w 0x4449380910d9a 0x14bc00d839906ca 0x2c1c30b85e5003e 0x2c848524091802a)) (q (w 0x3c140e281c7051a 0x99c06880d9028a 0x5761278f208173 0xa2c02982ad05d6) (w 0x2e418f88731a16 0x185c0488267068e 0x5458380110bca 0x7c297801b0732)))) (q (q (q (w 0x59e0ca83b88123 0x36402a800b0d9a 0x1561cc80330c86 0x15120b3c5bb02cd) (w 0xcc02a8167138e 0x1ba42a340558732 0x181a0c1c0d113ae 0x15400c82f91642)) (q (w 0x14bc36b8855134a 0xe640198183028a 0x4400a801b06ca 0x254c4aa8099003e) (w 0x660488015160e 0x156175805302b9 0x540b389c70dd5 0xae4351852082bb))) (q (q (w 0x1ddc0ae88d7120a 0xcc1b286d710c2 0x244008801b0732 0x2c1c4a989550132) (w 0x1541454091802a 0x2e418f88731a16 0x99c29780110c2e 0x15604c801f068e)) (q (w 0x14c3ba8dfd0b35 0x16ec1dc8f371a16 0x190c0ae89d70016 0x1ddc4a080550066) (w 0x1b5c42e8861109e 0xe641b280110572 0x6449389050036 0x54583809111ae))))) (q (q (q (q (w 0x254c4aa8099003e 0x445438015160e 0x20c200cc01b0732 0x10ac0b386cd025e) (w 0x18140198a890c86 0x1560088015003e 0x302414c81811849 0x128c0768cfd0cbe)) (q (w 0x254448288a3117a 0x25fc4a0803311ae 0x269442b87cd1436 0x1b5c430877710aa) (w 0x7c0088365124e 0xe6400c805502d6 0x24600a8b070036 0x1f8c356863b0671))) (q (q (w 0xed4032802b0b32 0xae432f8c0b01d6 0x228c6fe84a3009a 0x235c4a88941120a) (w 0x1ddc04882790066 0x2154430884f14ce 0x170c38486d710ba 0xd9449384370602)) (q (w 0x1540b5801f0022 0x2c1c00d83990032 0x2c1c4a98955002a 0x6145ec4065802a) (w 0x30246508d5919fa 0x21543e6884f134a 0x1b5c682885710ba 0x250448288a3117a)))) (q (q (q (w 0x1941b2895511ae 0xe6400c805502d6 0x24600a8b070036 0x302c31c863b1b81) (w 0x213c3bb80ed15a2 0x215c42e88611436 0x241445186d70572 0x9e44aa88d712a2)) (q (w 0xc04384816b0122 0x15400f8365124e 0x2c1c00d83990032 0x2c1c4a98065002a) (w 0xe640088a87002a 0x3d2445e40198036 0x286c427894102c2 0x1b7c42b885d1482))) (q (q (w 0x255404c8927120a 0x105467889548037 0x119400d8605025e 0x223c02c809c8037) (w 0x6c496896d1186 0x1ec04682ad05fe 0x2d2c2a384851b9e 0xc8436389c102b6)) (q (w 0x40c06b8a3714a6 0x9b432b86930066 0x4400c8e9d072a 0x6600a8b07003e) (w 0x329200dc36711dd 0x15a428940198032 0x1d7c04184a880ab 0x66c75c40598f1a)))))) (q (q (q (q (q (w 0x24632f878280cb 0x1ce43968a51166d 0x6600880150032 0x26634d81d10065) (w 0x1a9c35280f31a99 0x4400a8098813b 0x2a402840998d42 0x26c40da8aef031a)) (q (w 0x253c4d188d70cb2 0x217441e884f1282 0x128c36b885514ce 0x6400f89270132) (w 0x146350801912f6 0x266124863b0d4d 0x284014856902a1 0x23fc46889830cb2))) (q (q (w 0x1a84492892911d2 0x278405485148053 0x6d44d889a3031a 0x2154533883d141e) (w 0x1b5c42e884f0cb2 0x2a438188ca8153 0x57a05cc12d02be 0x14401480b90bce)) (q (w 0x152014c019003e 0xa44a840518846 0x347c4f389e88053 0x7c49680db00ab) (w 0xb0471740b9802a 0x3ae4ae80db8e6a 0x3ce32b89e512a5 0xf67a480c70079)))) (q (q (q (w 0x361451b8b9b21ad 0xf44618267068e 0x1ec414d803506ca 0x22a44ca89e11332) (w 0xd650d83010a6e 0xd468f836515e9 0x3cc2e481b515c6 0x269442e883d003e)) (q (w 0x144026885710c2 0x19b436d885514ce 0xd636d885d107a 0x250401a805512f5) (w 0x6401480eb0172 0x242a01ac0150022 0xd44bf82b91d9a 0x36c46e40358052))) (q (q (w 0xa40088015006a 0xa64aa895100ea 0xaac1d9832316cd 0x145403d81071eba) (w 0x9b41ca856d024a 0x21843bb885514ce 0x8240f940358db6 0x3c47c2815b00ab)) (q (w 0x361451b80d101b2 0x1ebc01e4075868e 0x27431c8fdb0f02 0x215c50d88611e92) (w 0x20f44278099036a 0x22f42f3898910ba 0xab403d8179006a 0x26c40bf8dcf0556))))) (q (q (q (q (w 0x12ec13683010a6e 0x217441e869b0946 0x253c32b85e71312 0x3a747b380751282) (w 0x441ca86a1002a 0x254400f80190052 0x7740194035920a 0x329203ac69b007b)) (q (w 0x379403a4035806a 0x254a03ac0150022 0xd400a807513ce 0xa64aa80190052) (w 0x235a01ac73913bd 0x254409689270152 0x25ec01a81ab129e 0x540148af30d42))) (q (q (w 0x38ba00cc01f0032 0x640ed872d071e 0x540148739006a 0x20da00cceeb0022) (w 0x20c64a40298b76 0x1e143c0876700b2 0x1665c78dd6806b 0x74401984791445)) (q (w 0xca03ac0150022 0x1d434789e91a22 0x1d600c8011002a 0x17204cc0110065) (w 0x1da401a87b5018a 0x144a01ac29b0106 0x2840c685c50002 0x1444d2801b0532)))) (q (q (q (w 0xae436b885514ce 0x64a7894111de 0x2cbc493801b92f6 0x1d400c80151dae) (w 0x82c4828537003e 0x157202ec8d7002a 0x208c27f8501064e 0x181405b88a100a6)) (q (w 0x178c21784490896 0x7243e9817f110e 0x21544d288ed128e 0x215c50d88610eee) (w 0x1aaa050c2b90db6 0x2dd41da88a90b32 0x181400e8b6f030a 0x178c20a842f0a26))) (q (q (w 0x2d1414d817f0106 0x14dc2f280a111de 0x541058b2f0e12 0x269442e884f0b6e) (w 0x286c076885514ce 0x1b6c430877710ae 0x5fc14c401d8572 0x21544d2801d0bba)) (q (w 0x24142db82b90db6 0xd9446b80150416 0xe7c08689351b4e 0x174105801100ea) (w 0x7600c8179002a 0x6400a8b2f0035 0x82c482853700ea 0x5e400e88d7002a))))))) (q (q (q (q (q (q (w 0x235c00089048037 0x25ec03a81790a6e 0x54597801b0d12 0x381c70a40018032) (w 0x3b5a000c0150002 0x4401e401b9d86 0x267c318401d802a 0x269a01ec0cb1fee)) (q (w 0x253a02ec6cd0b7e 0x28600a80110036 0x2a01ec03d0a8d 0x47c6d940a98f76) (w 0x7f4046816d023a 0x2aac0208aed013a 0x22f419182c31e92 0x317c2a090950e2e))) (q (q (w 0x11cc30e80a90296 0x213c3e68295007a 0x21843bb885f106a 0x195c0da88571436) (w 0x299c028885d107a 0x241408186d710aa 0x174597895315e6 0x25046d3809911de)) (q (w 0x5e403a801d0142 0x44000801b12f6 0x3b0c00c8015165e 0xc22000c0010022) (w 0x1e5447788bd183e 0x3042f286d710ae 0x13d47878f2b0bba 0x150c0ec8d43185e)))) (q (q (q (w 0x442db8f2d0c66 0x369c3f98365005e 0x82c23c8731051e 0x4347801500ea) (w 0x3cac787401d8032 0xbc31987bb1a86 0x267201ec4790d1e 0x369c3f9803d0d9a)) (q (w 0x1a3c1058731051e 0x1ec40628308807b 0x15c6128995029e 0x430c68485cf048a) (w 0x3d241928aab1836 0x1f3429b88bd0586 0x286c43087770f2a 0xd9401e86d710ae))) (q (q (w 0x254c251868f0e62 0x540088b2f1282 0x1a3c10588ef120a 0x744bd8927002a) (w 0x1d40008b2f003e 0x692000c0150032 0x44ab401182b6 0x255403a88ef0df2)) (q (w 0x1c4c1318f3a8003 0x26200ccb070e1e 0x3c00a873314a2 0x1cb200ec01f0002) (w 0x2c7c34487330032 0x7c000800f002a 0x40068f95003a 0x1a1c30a4001803e))))) (q (q (q (q (w 0x662c48b34802b 0x76000873712ad 0x15fc35c403d9bba 0x1eca01ec03d0002) (w 0x15fc24580cf0d2a 0xf601e8bc30002 0x15fc245823d0e59 0x27c483c40418002)) (q (w 0x15fc39681131e76 0xbcc01940518002 0x1c4a02bc051007a 0x122c25d8f0f0616) (w 0xcc000857f0e5a 0xca02ec051007a 0x15c02e87b319b2 0x14401e80010afe))) (q (q (w 0x1e0a01ec01d12ae 0xf2028c36f06e2 0x220201ec9510dea 0x376202bc89d059e) (w 0x1cb202ecb5f00ca 0x640194065872a 0x1d679c80328033 0xf45a68f350039)) (q (w 0x12442498a768133 0x12b425381b5006a 0x20c65d85130af6 0xa6c0c6818b010a) (w 0x299c3bb80ed1ac6 0x1e54427883d134a 0x217442a88611436 0x26241b382b910ae)))) (q (q (q (w 0x243c49888f90bce 0x1c6479a88e112c2 0xe6c00d40358b2a 0x1a440f2401b9dae) (w 0x26455888ee8107 0x7600e86f9007a 0x424581911e75 0x15fc020872d0066)) (q (w 0x37ac00c40418002 0x26602089568033 0x6401a8a4900e9 0x15fc58c8b4d0082) (w 0x7429b801f0002 0x7404c4019807a 0x27548094035807a 0xd4000857f169a))) (q (q (w 0x37a401e801d0032 0xf4000857f003a 0xadc448401992aa 0x15fc2588f94803b) (w 0x640078e23001a 0x3c5c000c01f0002 0x663a88a7a801f 0x9a00fc0ef04f9)) (q (w 0xa346c08073042e 0x13bc638403584ce 0x1c3c24e85b4807b 0x1d609a8b688083) (w 0x1c04a40998112 0x25ec7e240a1886a 0xff424f86cb0153 0x5c40c981d2816f)))))) (q (q (q (q (q (w 0x2c060c0950173 0x31e6778954818b 0x2b24067c25d12f6 0x2f7c74b40d980f6) (w 0xf543f580ce81b7 0x33e20a807b01b2 0x9940d4802d0129 0xb405040d984d6)) (q (w 0x312050c1a90062 0x22c0cb8033084e 0x54c06c80a105b6 0x4c06781d51bae) (w 0x3b4401340cf85e2 0x4ec24d80d9869a 0x4c5c2846108be 0x293c1eb40eb85e2))) (q (q (w 0xc4016825303aa 0xf5c15081a881df 0x24f2079c0ef03aa 0x6a2081c4470a9a) (w 0x97436281d50476 0x2c1358a8b0152 0x11741fe8405093e 0x30c44ac40a982e2)) (q (w 0x255436b885514ce 0x2a2083c97b1282 0x41c30584df019e 0x1ec17880130116) (w 0x148c05185290a5a 0x137c067845c8153 0x101408380130c16 0x14b403d80a90016)))) (q (q (q (w 0xd340b880a30a52 0x38346eb815301e6 0xbc4009825d0c16 0x14b42948107014a) (w 0x347449e40a980f6 0x21545338f351296 0x42f280cf9e42 0x33e4bd80ce825b)) (q (w 0x383451c838f149d 0x33c12e87431522 0x1ec1a8833b025a 0xbc405285290a5a) (w 0x252067c0a90002 0xe3c1c5812d89c2 0x219c4ab412f87b6 0x33c09787390002))) (q (q (w 0x2a417880a3014a 0x4440db80f0825f 0x2bc41eb8ad31dc6 0x33c149812f070a) (w 0x29405182f10152 0x2c5db8d6e8153 0x33e73080330112 0x6dc1eb838f0259)) (q (w 0x37ec05280ef019e 0x2a5c05182f10026 0x2502067c0a90c0a 0x4b649b80f19a3a) (w 0xd44097c33b1f29 0xa4a067c0cf029f 0x28c17880cf029e 0x2a2c097828c819f))))) (q (q (q (q (w 0x37ec202800b04d6 0x2a430282f10026 0x135422e41518146 0x177a0afc42b02bb) (w 0x2edc1eb8429036e 0xcc04481170016 0x37ec052829301de 0x2a430282f10026)) (q (w 0x94c0ea41618146 0x5440af41678332 0x54605486050026 0xf8422e84d90ead) (w 0x1c1358a8b0822 0xcc2158a9f012a 0x5b61a6860502ce 0x6dc2ef86cf1c59))) (q (q (w 0x5441a6816d0526 0x14a429680330856 0x33c05180a50a46 0xbc4054860502ce) (w 0x53c0b040a58026 0x9a052c0a5005e 0x126c054c34d1c22 0x10a4036846108be)) (q (w 0x45c09a800b170a 0x4c6fd80a50112 0x252067c60505e2 0x18c25a8c3714aa) (w 0x10ac075846100e2 0x18140b380cf0066 0x33e05282f10026 0xd34013825901e5)))) (q (q (q (w 0x33aa079cf81080a 0x109c019809504a6 0x3047c080f308be 0x4c031806d013e) (w 0x25606780a505e2 0x7540b881970141 0xbc400982531bae 0x28605280eb019e)) (q (w 0xf541e2872f020d 0x22c0d481d504ba 0x109c25f80c5000a 0x2864050803317b6) (w 0x2545c280eb027e 0x29403d82f10026 0x408420b4095819e 0xfc4013849d0636))) (q (q (w 0xa0c0ba82891b3e 0x3e0407987ab08be 0xbc6c48111022e 0x1b4067808d0026) (w 0xbc404a8135170a 0x246f040a1814a 0xbc09a8db70142 0x33c0528013012a)) (q (w 0x9a41a88f04812b 0x29d44aa40a182e2 0x284134831b009e 0x3b8c1fe812f0bca) (w 0x2b3a060c0a1022e 0x24bc49d8d1d105e 0x3ae08184fe818b 0x299c0758d1d1245)))))))) (q (w 0x1b5c42b88551436 0x40ac062c941018a 0x30422d84c51bea 0x179403d80a1101a) (w 0x2a408c860d0c16 0xc1822e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,59485244981182858766646842181810511890),(6,136903896236219),(7,1917147),(8,819750801170038951),(10,1153061708514123951),(12,1139534415481446593),(13,9408897950512796254391),(14,9150269673678358126647),(15,102770058244429643142897684),(20,69823841733316148160954516),(21,222656339492894),(26,71636714043979869497786549),(29,188022796804115),(30,14295916706),(32,9445872500154570481824),(33,71939609680759268614619302),(36,626469599635679657752752636051),(38,188022998360095),(39,138552693702740),(40,23576857680353086845321244),(42,1053937981793280162),(43,7084306412612870471737),(44,38552277329681633377334761016601665689),(46,9408879919618994905257),(50,1153061707239088311),(52,71939757254711858424995998),(58,497710233252682291250711412884),(60,1144051209248342203),(65,1148547112495407279),(72,279808000517944802415974006812),(73,105561236906039),(74,70125113998060368600178839),(76,497710233252682291250711396499),(77,594281344819616400200514977928),(78,500952138589626941808801810717314870657052),(80,626461740068100451349329838226),(82,65591642174505509195030679),(83,500914421684391887160533336078880988184604),(84,505137873709823067874733064348),(91,348491019439520266841834473582684387451056),(92,70124486763725866201800840),(95,8265006138417130242111),(96,785297314574054546955441334327155970481875235318891385410617441583124),(98,5111781306087596129106729413820436),(99,136346421739542),(103,69822882543156711306502295),(105,873801142920011931),(106,106398016348958336945397837),(108,61662338072320388378099860),(109,76775645018635407406727238),(113,140204713058539),(114,1049465171914481850),(117,841875397305817554864799653908),(118,102770500966292360578662429),(119,574462515836017383675710931080),(120,188031521480726),(125,126457259958377),(145,279803768318201326599965736985),(148,12986944728738600034329),(150,188031522521110),(152,10625756950164750401559),(164,77380661272200542113988760),(166,136355549610089),(171,77380587588830130530107572),(174,70125335413043445706031240),(175,70126220865768382243831944),(179,70126220802706440843501704),(181,136350717059177),(183,140204713009345),(185,9335002860335821774996),(189,72846340749793457857699976),(190,136355549347945),(217,1121522766086627540),(218,1612349146718330947),(229,4103816252879795537619107769601574978860883996),(244,636366469308239144121206513800),(245,864793395251576926),(250,1053946229137195179),(254,61150978456985183217012938381191389221),(256,13577312605488242360365),(259,11806407135271382786080),(263,633901471185425953764293410992),(264,96722921015237595484061756),(271,1697957127157645374),(272,138554573144176),(298,77378373754336014173937813),(319,8191340774156913901748),(327,932350688801276086),(356,36574175444388093037453337),(360,1139516820879220884),(363,93700606277005850618298406),(364,869295345141883030),(369,500914421684384457403976454189630320001052),(371,7527140876319328665753),(372,594281949503941177945273237568),(374,65289410719595254227607702),(379,9187383869000824176793),(390,1080973869852729447),(394,9334971335138765807764),(404,2292152470063406320357208804917278),(418,112162871140533),(422,112163139592373),(444,11437553315291882373142),(446,38084041293694983679098910),(464,129758144454851),(465,6936818042713255731354),(466,918837140468826260),(471,8518926504459893220884854073851969),(498,188022797148227),(525,69823804956933137469309123),(536,58337681405927365620785305),(541,15237875398279341211701),(545,7084387493902797701241),(547,1008926177526521949),(551,8671010170415783207082),(555,1144050660432199899),(598,22952140879),(611,1004406083547447455),(613,12986944728738533318729),(617,33852911673072115048103966),(624,846777897163325587),(629,9150593976835215442012),(635,119860996235427),(651,140204713017569),(659,1044962122311262411),(664,51177569990189324513080893085417979932),(709,139653010940122),(724,9445818463006825767088),(725,13208949749344904216614),(743,4464580473188065386516),(757,111225344864161881983033385),(798,4575283480918569091100),(805,16980517057),(806,138554573168874),(809,138554371817629),(813,139654084771951),(821,945858734197319567749109768286),(823,1612358492567167055),(824,14093884486097931083823),(825,122110399611678914249343022),(830,53173988189125156632816830249959915576),(844,1396185707835744281),(847,1144046262788341919),(849,792358093870198121375482757176),(857,8781717661403473027242),(859,279803768207655981692475416604),(867,70729171052474814881349786),(886,139101979893948),(887,96717644530288698296041501),(888,1153058407294771353),(915,8523418196279563821224),(926,8560329705973593170078),(937,8671014676765800259753),(945,216058464321554),(946,216059135492124),(949,174277693636636),(951,64383048409762013009870901),(953,3481897),(954,544986138151419924),(955,3547457),(956,1544788004811014176),(961,2878034374362090684444),(963,220457316237342),(965,74961665916834213485117621),(967,1148549312391004318),(971,869297544769216676),(972,3416411),(977,1541641414099589639752234892959762),(979,23576045938027306682605586),(980,3350807),(981,574473698252265855907775398024),(982,3514649),(988,2367765),(990,3219787),(991,1080994217730908366),(992,1139516821147672730),(995,1058450378587398298),(998,3416373),(999,1693459025222631545),(1001,1396151622572630041),(1004,3800349064997367988247),(1005,9445881505703886545070),(1006,1148544913472184495),(1010,188022998655046),(1011,9445881514499979534494),(1012,12618410716013783662650),(1015,586847658626514359212085313688),(1017,13020618931),(1021,2679109),(1027,1117009262800502852),(1029,1071985919098699949),(1030,8302034751047589240992),(1031,127007687467186),(1032,3579091735398232530973),(1033,3449173),(1034,1040455773703495846),(1037,3449175),(1039,1058466322244468931),(1050,3514721),(1051,6789217068525479542932),(1052,12986944728738130272281),(1054,3481959),(1057,7140002462434670461387701423521886),(1059,8670956118421477253266),(1061,70125077064037075755761816),(1063,3481969),(1073,1071985916682657955),(1074,76171182144862936817508547),(1077,124259109609619),(1078,3383679),(1079,981884784526180375),(1083,140754468823227),(1090,8523323606392395554974),(1183,17047716058),(1204,886396504000022855628754444311),(1211,9372081028500267327591),(1212,112161730027669),(1213,136355549855849),(1222,7859263336088862007444),(1224,1693419987928932408),(1225,124258908389559),(1226,215509513912350),(1227,2877989338365145890834),(1231,139104127639708),(1232,1860047126223708230),(1234,3383607),(1241,140203773485214),(1244,25300811798),(1246,13020651699),(1247,76473265913203121821540508),(1248,139101912670395),(1249,1139541013624758459),(1251,14698569890),(1252,2810197),(1253,129208120131762),(1255,83569393803297),(1257,77078356129423425445265579),(1259,122060489056403),(1260,66196437103191451556372634),(1263,1153061707239137467),(1267,1148557009375445199),(1268,140201558532283),(1272,140754468577483),(1274,7010605019008228155546),(1277,130305752391836),(1282,1071985917487964323),(1283,1148549312122773662),(1284,1148557009039663285),(1285,188023401308239),(1289,140204713017537),(1293,3416405),(1295,824258248953872534),(1299,544968544019193892),(1301,869299193969549462),(1302,1153058409375342773),(1303,1153061708514517182),(1304,972894631594926275),(1307,1139515171880214682),(1310,138554573144173),(1311,113945723119687133609558057),(1312,3449209),(1314,972894631594926281),(1315,139104396091548),(1316,1153061708111552687),(1319,113262516822174),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1148524020133961878),(1324,140754468479157),(1327,12987016787982039982112),(1328,139104395993269),(1330,70427529906895064424325273),(1331,3383639),(1332,423388948212531220),(1335,25300811846),(1338,544992735221284884),(1340,1585320401323122720),(1343,206716306726967),(1344,70124818809618394554597512),(1346,76473450290568017609162921),(1349,9334921797192333541524),(1350,68010047216050380687458440),(1360,33854018603831621241389086),(1362,188023401332809),(1364,8781690634857973596329),(1366,11806208973589176557600),(1371,29319329160039565072105505),(1373,8633941017688607113279),(1374,77378373745326066475860128),(1375,111225344855152483302449200),(1376,111225344864161882050404425),(1377,13909899000347066622056),(1378,106389641527148871533731865),(1379,1071983718196240547),(1381,1080994218401947820),(1383,1585320401255964752),(1384,111225344864161882050142249),(1386,188022797033497),(1387,544992736026779670),(1388,8560311681679344820360),(1392,1071986469458731210),(1394,11363577186163292930073),(1395,7969930299079226622021),(1396,70124486750212318741995656),(1400,855787295844245658),(1410,508965588677935177),(1411,1148557009375518942),(1416,84633072379160258322825236),(1419,124258908332215),(1420,1153061708111864030),(1424,65288783480752204265234568),(1426,1139543212782231701),(1427,128656686538949),(1428,128657827389637),(1433,7084401006900703273116),(1436,8634085116382598930465),(1437,77380661380308926557708457),(1439,1153061708514156719),(1450,1585455091832971296),(1451,1697890048626040868),(1453,131957302050973),(1455,1040435979809628329),(1456,1058450378654703779),(1457,1008928922883293336),(1458,66527433572374),(1460,60755311598650549368701076),(1466,1396176911138742319),(1467,93695846661227923003342903),(1468,1067481766225600674),(1469,9335110951675620638893),(1471,132507192090782),(1474,65289410679062857581273236),(1480,65289632134584929007206536),(1483,7647047844221995566671809110065212),(1484,139654017638607),(1487,1071984270166769859),(1489,65289853509026811628535944),(1491,11437274093764252966934),(1492,129206912049330),(1496,139653010940079),(1497,12618716960788445118558),(1501,1144019870682701883),(1502,126458804101314),(1504,8338932739496235008195),(1505,16913350842),(1507,71939757146614470708412578),(1508,8670987650768714547362),(1509,8892402629447102578844),(1510,8892402629444485013660),(1512,8818561578617231671459),(1514,7859182271295569412253),(1516,34155733437280435375947804),(1517,8560293671679284551816),(1519,139653010899039),(1520,14631256191),(1524,140754468577477),(1525,77380587525766542479900867),(1526,1139541013624791229),(1527,140754468823233),(1530,14630527071),(1534,70125556787483129102762137),(1535,8560329705973391835302),(1538,767595368392479715489584840816),(1539,96718234970215894344867865),(1542,109962438058089),(1544,1769967986112372780),(1546,594281344819634416248291901576),(1548,7139715218935050282448371222577180),(1553,4464526443736432287763),(1555,111225344864161882050142255),(1556,9371810782839703584831),(1558,113262651236535),(1559,102266125508775),(1563,70126073332352037504467080),(1564,1121515067961434281),(1566,188022796754963),(1567,106398090135934631783112725),(1571,139103993036956),(1573,98966449619093),(1577,1585320401457225760),(1582,129206710657187),(1583,129206710624419),(1586,1040456322787778709),(1589,1053954476615459010),(1590,128106796474565),(1593,131956831412335),(1596,12986944728736788094997),(1597,188022797180995),(1598,111225344864159682557222981),(1599,8670825501388973662362),(1600,7859258839086237180056),(1602,13624737989),(1603,972894631594909896),(1606,13624737991),(1608,544982288182976537),(1609,140754468872348),(1611,869297544567750809),(1613,1148521271623344298),(1614,77379554463061318086918296),(1617,71637488735172821102379162),(1618,1917114),(1620,8744603470484557111450),(1621,9445818456959042003104),(1623,986403780672577693),(1624,12544222869319833788441),(1625,1153060606049755323),(1626,140754468511931),(1628,139101912670389),(1630,7859159753297432559769),(1632,581901641568073349944506171554),(1638,1535780805556273184),(1639,846779546229661850),(1642,72846340790327503502999688),(1643,57732997009081030029770888),(1644,1148557009375469775),(1645,1004406083547381919),(1647,1148547113099509926),(1648,12987016787981905911881),(1650,7646748228274855644839621587116095),(1651,9334921800491271078058),(1658,4706088536082561923127191480320136),(1660,544992736429457481),(1662,1396151622304178207),(1663,579413671530262612657850040474),(1668,96725429056287803458363437),(1669,1139513522209980564),(1676,1139547610493231288),(1677,918840439138066596),(1678,188022998654998),(1679,1148557009375445182),(1681,1153061708312830135),(1682,7121303500596230414482),(1683,1540287703919845449),(1685,1148557009375576254),(1686,1153061708111863998),(1690,1040437629345521833),(1691,139103993340097),(1692,12987079847173117616205),(1693,1720444884026400799),(1694,1062978718233223331),(1695,4464580473187998277668),(1696,41210124826677110246065858751696650388),(1697,102266259726501),(1701,130305551278274),(1702,34155032438498081972142108),(1709,8228198220861722239142),(1710,1040442028197167250),(1711,76171071441878296795906217),(1712,5111756551216446610158013136617644),(1714,13020602547),(1715,8191340769758934417566),(1721,139654621249656),(1723,1153060608734486709),(1724,140754468872379),(1725,119857573224594),(1727,38085258972482823352860702),(1729,8707921672961711890595),(1730,1139515171880214698),(1732,70126184012814281074090120),(1733,70126220726137000102748296),(1734,959382182841196697),(1735,130307363242181),(1742,140204712927420),(1745,1860020734723022873),(1746,1612415123859095720),(1748,131405465313438),(1750,188022797099039),(1752,94569275646117),(1754,140204712665269),(1756,855785096552456355),(1757,7859159751647963676825),(1758,8781713157805590405283),(1760,37479504587904174864564252),(1761,139104060137653),(1762,11476992165),(1765,7859128224800700661913),(1766,810737553594581141),(1771,70125113998057619821199513),(1772,140201558532279),(1773,574474002033287802400930152614),(1780,1153061708111790287),(1781,1153061708111470767),(1782,105565196853305),(1783,188033535836230),(1786,131956429430987),(1789,70126220762172394527023240),(1790,105564391481393),(1791,12986944728738600329247),(1794,9445746390017477181599),(1798,72845197051658138817970329),(1803,864779649745617045),(1804,1148544913472209071),(1805,107212988154007),(1808,932356736383549611),(1811,139104932946113),(1812,140754468823221),(1814,7527140876319328641172),(1819,71335294344902343740719266),(1821,14093884489946221781047),(1822,8301994215352340856980),(1823,1076460377775333538),(1827,999919526887129244),(1828,9335124487216131555484),(1829,1067454278904684692),(1830,9372026958920352137279),(1831,1067470223769706644),(1833,633902376736029476273035395222),(1838,1693419987324641305),(1839,873797844854939794),(1841,873802793932513434),(1843,9150593986731289845845),(1845,860282098304696475),(1848,139104395993275),(1849,140204713058491),(1851,7859263338287885222045),(1852,539799590273130441112164728978),(1853,1153061707843092655),(1854,1153061708313141441),(1857,6936804533563976655011),(1860,8633941001195530043449),(1861,864791194214801465),(1863,8523224525002509721750),(1865,7121289988698977624212),(1866,71939794188730202393526444),(1867,9372026979805838426182),(1871,1040432131384615062),(1873,631425591512845717163984273591),(1877,864795043109781656),(1878,9371954865034578108441),(1879,113262516986039),(1882,58337459986447837324140680),(1883,1148557009174143183),(1885,8523301092793580413097),(1886,9482639886412710297796),(1889,1148531167496429742),(1891,1148557009375183023),(1894,140204713058485),(1896,6936804533563641110676),(1897,36574175493945281862967337),(1899,1148547113099706558),(1900,574472490285780533497394913416),(1902,72846303896839356083912840),(1905,12215083159),(1909,2064618),(1914,9298240000219713241181),(1918,139104060276923),(1921,2080893),(1923,2081020),(1924,15033426015),(1925,76776124715054914449703099),(1928,13872816334623797616744),(1929,17047716074),(1930,1917055),(1931,2081002),(1933,1080990367828803655),(1934,1144052858850607199),(1935,1121499673456353443),(1939,2064511),(1940,8855301946572114747451),(1947,106663836426386),(1948,140202833617055),(1952,2080954),(1956,1531277205324603421),(1962,17047568570),(1963,108207716346633461786214464),(1965,122060489179298),(1967,1139516821416091809),(1969,986394983572717723),(1971,1080995317913796767),(1972,15238064573655765549183),(1974,6936791021115222990996),(1979,127007687352483),(1981,959373385405841557),(1982,7969952822024897732770),(1983,100067638714425),(1984,106663500767381),(1986,64080005239605309669081234),(1987,12618626872300136022071),(1996,100065759666233),(1998,122608969900226),(1999,1144028117624897718),(2000,63475763668198435427893396),(2003,824258248618221716),(2006,626461740473937834767331590290),(2014,767592344971126034494074978376),(2016,105565600006207),(2017,873797844385079445),(2026,1523839),(2029,487303126885849979620981401390401326383122),(2030,122608030015637),(2034,986403780672569493),(2038,7859231816388424515733),(2047,6936804533563976687785),(2049,7084387493899240202298),(2053,846777347407683748),(2054,1008908579635978298),(2065,972894631594533017),(2066,7121258461852318597268),(2069,120410080534679),(2071,106663500800151),(2072,1013427028241064089),(2073,7010587004609114611861),(2077,138544975421525),(2079,113811936993429),(2083,70729097265500169176367258),(2084,1035932929870848162),(2087,954829648435904532),(2088,1117009262800306196),(2093,8006733704237640089753),(2097,71637525696215513090637978),(2107,873798943896707223),(2112,756688308402659385),(2114,7121258459103539544200),(2118,139104396075233),(2122,139104060276917),(2125,959373384130699413),(2126,8892393610151810646217),(2129,113262651236539),(2130,116558635663509),(2139,842274297536159913),(2150,846779545692692634),(2154,76473450290566917829034137),(2158,11437526295343385714710),(2160,76473228907116186484154521),(2163,139103321989308),(2166,626468692350924544884723851428),(2168,93696437038099775996993558),(2169,9335110967619613073595),(2171,55617340003330373889319048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40ac06283510e2d 0x131426e849d092a 0x3047c0840508b6 0x14c30685e500f6) (w 0x31a060c1170152 0x1b406080c7882a 0x4c0448135170a 0x1794052807b05e2)) (q (w 0x115a044c0950c1a 0x2f7c5b240c18002 0x299c09640f392aa 0x3472081c6d710aa) (w 0x24ec73385630ef2 0x248a081c9410206 0x2504081892f15ae 0x41e08f813f0207))) (q (q (w 0xbc400980891642 0x3042f280a500f6 0x22606780950c1a 0x4b6038898d1b19) (w 0x4b2044c2f10112 0x41c5c2412d85e2 0x1794052807b05e2 0x33c04a860d0182)) (q (w 0x109c22d4107825a 0x2c53280a9080a 0x3141c584c51b72 0x1ec178801301e6) (w 0x183406085e5014a 0x4b404580cf012a 0x27c03680530112 0x109c5c840c5820e)))) (q (q (q (w 0x9c1eb8405185a 0x3e147c081750386 0x116a067c3510142 0x18342f2807b018e) (w 0x31e00980a5012a 0x137401983870151 0xff482840f389ae 0x33c06280f3018e)) (q (w 0x41c029806d013e 0x224046808b025a 0x179405282f10026 0x2e12044c0950c1a) (w 0x22e178806d0276 0x116c8428405004d 0x23601884b30352 0x182c26a87bf0e2d))) (q (q (w 0x256202845f08b6 0x249c4038a751ccd 0x375c2f2860d013f 0xc43df8ae700a6) (w 0x182c10d80130352 0x18140d4823301ca 0x325c12c8d1b1bae 0x2540138175210a)) (q (w 0x2840058351151a 0x2ec03180710116 0x29600982f10112 0x10546eb85e51d2d) (w 0x95439c8bdf0852 0x109c019825306a2 0x2c54682ed026a 0x18c038808b0142))))) (q (q (q (q (w 0x4c17880890176 0x31414186d2818b 0x28400583f507e6 0x2ec03180710116) (w 0x316044801305e2 0x2f7c17b897b1d2d 0x2a34062838d149e 0xcc1298429082a)) (q (w 0x2c1768135084e 0x18c038808b0142 0x22400982f10176 0x115c0ba87aa818b) (w 0x31e00081b31c8e 0x31470682391509 0xcc12982d9018e 0x2a340528429084e))) (q (q (w 0x2c1a882ed026a 0x18c038808b0142 0x4c17880890176 0x16340008590814b) (w 0x312067c427018b 0x375c7d68605011a 0x254013817504b2 0x28400580a5019e)) (q (w 0x1c40458a8d06a2 0x4c17880bb00c6 0x23604482ed026a 0x2560b88eb50065) (w 0x4d40098a8d0189 0x24c2052c08905da 0x20d4075859f088e 0x33e42b885f1436)))) (q (q (q (w 0x30422d83fd013d 0x12cc2f286050c1a 0x2a340528bdb097a 0xbc405d807100a6) (w 0x333204fc0890026 0x24ec73380eb0ac6 0x14443f240a5925e 0x286c53380eb1246)) (q (w 0x1b5c42b8855019e 0x40c4a080a5019f 0x33c08140e58bca 0x2964a0897b014a) (w 0x11840a984270015 0x97426c81d51bae 0x294067c2f10026 0x1c40298a8d01ca))) (q (q (w 0x4c17880bb00c6 0x23404482ed023e 0xf5478f8cf481e7 0x183461c86f103d2) (w 0x4d4178801301e6 0x3ce018808905da 0x40e0ba82591bad 0x10ac23084d5004e)) (q (w 0x41e04580130c0a 0x109c61b8ed9004d 0x54c0058175138e 0x18c04581d51bae) (w 0x2ec03881b30182 0x2240098a8d05e2 0x25ec827412d820e 0x135423183fd12aa)))))) (q (q (q (q (q (w 0x33c0968259004e 0x2a3407981b30182 0x18c03880530116 0x4c17880890176) (w 0x18bc5e140cf820e 0x9c18b849d01e7 0xa0c5278da90466 0x1eac0ea81750512)) (q (w 0xcc16c82531b12 0xfcc1f885431af6 0x4d404a800b0852 0x22c046809f019e) (w 0x4c17880bb00c6 0x392083c08905da 0xfc42a181070c1a 0x14c546800b07e6))) (q (q (w 0x254046811f00e2 0x27c1768135019e 0x4c17880bb00c6 0x1834052409f8112) (w 0x5ec01340e58c16 0x362422f8c150936 0xca072c0e5020f 0x4c178860502ce)) (q (w 0x33c04482ed026a 0x6cc0608106825b 0x33c04f812d01ca 0x14c038811f011a) (w 0x2ec546808b05da 0x22e04482f10026 0x1174046c4050015 0x3d6a04fc01309be)))) (q (q (q (w 0x4c060809f0136 0x14a406285230a5a 0x294305809e8177 0x14b405780d90176) (w 0x25404585230a52 0x9a05dc01305e2 0xbc4009817b013e 0x14a429680a5013f)) (q (w 0xbc404a808b0a46 0x182c05240958026 0x148c294852d012a 0xa246eb40958116) (w 0xbc405a825301de 0xcc067c0890026 0x14b405d80950182 0x275c6b340958116))) (q (q (w 0x117205dc0a50136 0x2ec26f86c5093e 0x2ee06281d51b52 0x39630580c10149) (w 0xcc06c82530176 0xbc4009809500c6 0x22c29185290a5a 0x4c02c81d4812b)) (q (w 0x25dc355405985e2 0x117477a8559098a 0x286c42783fd09fe 0x253c42b885d14ea) (w 0x249c4aa89410dae 0x974052897b0002 0x10c205dc0e50482 0x16414481078712))))) (q (q (q (q (w 0x14b407280bb1bae 0xb404585230a52 0x4c1788135016a 0x4ec5b4412d8112) (w 0x4be04482f100da 0x117451583c9016d 0x39405d84d500b2 0xbc400980d916d2)) (q (w 0x148c294852d0112 0x4b404a80310116 0x1d5c55e40b7825e 0x54c52b8289013e) (w 0x2ec0ea80591bae 0x224178801301ca 0xc429185290a5a 0x18c097812d012a))) (q (q (w 0x25604580b7015e 0x2de0db81070351 0x13fc28985591e39 0x215c42a8a1b14ce) (w 0x249c4aa89410dae 0x296052897b0002 0x2ee50d903b09fd 0x249c4a08def1032)) (q (w 0x1d0c59d805881cb 0x29412e80e514ae 0x25420a8449088a 0x148c294852d0112) (w 0x14a407240958116 0x33c02c40a58a46 0x3ac3f28922819f 0x215c42a8a1b14ce)))) (q (q (q (w 0x158c53440e58dae 0x394497893b1cce 0x41e2f280e59282 0x33c12e897b01c9) (w 0x2940008a57020e 0x148c29685290112 0x29604a811f0116 0x27c6eb80091e6d)) (q (w 0xbc412e860b1c1a 0x2ec42b40cf825e 0x249c4aa89410dae 0x29420a80cf12f6) (w 0x22c291852d0a52 0x25408f80b500c6 0x256044801305e2 0x2da414983cf1bad))) (q (q (w 0x3d02052c08905e2 0xc411d80c50e5e 0xef41e98a2b00b2 0x4d404585290676) (w 0x6dc04482f116d2 0x2ee04a8053014a 0x8ec11c80c50e61 0x22452b80590062)) (q (w 0x3c4a067c08b0a52 0x8ec26f86c50c82 0x28ac1ec80590eae 0x2ec067812f01b2) (w 0x2da409a80a5036e 0x224178809500a6 0x396045852d0a52 0x293c083c42702b9))))))) (q (q (q (q (q (q (w 0x4c005840501ca 0x2da409a812f01b2 0x224178809500a6 0x1014083803281cb) (w 0x94c096c00b020f 0x2940b880e503aa 0x4d409780d90026 0xbc404a805316d2)) (q (w 0x2fd42cf40a58112 0x153453c40e5888e 0x20d40728931127a 0x25044aa86d710be) (w 0x2940a7c5e50182 0x22c291852d0a52 0x2540298b69023e 0x392052c08905e2))) (q (q (w 0x255436b885f106a 0x148c5b4811f1282 0x14b44bd85290112 0xbc404a80530116) (w 0x3940008f0281cb 0x2ec14640e592ae 0x53c072825d1c1a 0x2da408f80a504d6)) (q (w 0x224178809500a6 0x22c29685230a52 0xbc412e90d4812b 0x127438b40a586a2) (w 0x2dc08340bb86a2 0x18c0578f3701de 0x75404a83510116 0x9c0b882f10026)))) (q (q (q (w 0x2de0978dd702ea 0x1054063897b01b5 0x33c0058bb11db2 0x1b3c368826b026a) (w 0xb445458b6900b2 0x5d40b88027016e 0xbc400981d51bae 0x148c294852d0112)) (q (w 0x254052812f0116 0x9ac09a812c80b3 0x4c5458b691d26 0x2961a8808905e2) (w 0x2de13282830f55 0x31e39c838f07b5 0x11741f980b70da5 0x2c05d840515b2))) (q (q (w 0x9c05280630142 0x4c02c825904a6 0x4bc045852305e2 0x6f450f4059812a) (w 0x438482340b79f0a 0xa0c1f087390752 0x33e1a882f10386 0x36e36786d107f5)) (q (w 0x416c0e180cf07ad 0xcc06e846901b6 0x2bc012835105e2 0x33e03180a10016) (w 0x70c1eb83831e81 0xf1c5f540e5818e 0x37c36786d1023a 0x3943cb828b039a))))) (q (q (q (q (w 0x6a406780c70b16 0x3041a882f1016e 0x18c050800b015e 0xe041c68f40816f) (w 0x2bc05b825307ae 0x36a05bc35105e2 0x3a4c135800b0dda 0xd4417880b71516)) (q (w 0x2a48059048816f 0x2bc0ba90850142 0x2dc06c802700c6 0xd4402c84510892) (w 0x2241788013012a 0x22c29185290a5a 0x18140814059825e 0x101422e409580b2))) (q (q (w 0x294031800b0852 0x18146fd81670176 0x9c02c82f10026 0x13a052c12f012a) (w 0x1aa4426881301d6 0x90471b8a3d0442 0x18146fd8dd70f2e 0x25402c82f10026)) (q (w 0x148c05285291282 0xe3c3ab404f8116 0xa240db83d707c2 0x2e7c2ef8657009e) (w 0x16e4083841b09e6 0x29417881670a5a 0x131429185290136 0x164302845d093a)))) (q (q (q (w 0x4bc04a80270026 0x1d404580af00a6 0x59c044800b020e 0xbc400986051bf6) (w 0x4bc04a802700b2 0x18146fd808d1aba 0x9c02c82f10026 0xa32027c12f012a)) (q (w 0x18c2704075879e 0x2e62046c2f1009e 0x18c04c80330d26 0x18141788167009e) (w 0x30bc079801300b2 0x1d40ea808d0676 0x10ac0af809b093e 0x18c04c803316d2))) (q (q (w 0x59c294804f04d6 0x16400982f10c0a 0x4bc04a80270112 0x13e0458523014a) (w 0x57c340849f0d89 0x10a479b407589be 0x4d405a8063013e 0x3b746eb80750066)) (q (w 0x254013804f04ba 0x16430281671bf6 0xbc40098089025e 0x24bc73384fe809f) (w 0x1d608c80c480b3 0x24dc044c54d1281 0x154c094408b924e 0x2560408d1c811b)))))) (q (q (q (q (q (w 0xe8a04ccfff004d 0xdcc46b409b84e6 0x2964e08e62813f 0x2a607e810b0289) (w 0x2be6148bbb2005 0x13d4005819517fd 0x1d205bc6cd09e6 0x273c2cf40758972)) (q (w 0x30659c89088177 0x42da063c001126d 0x38fc2ef40cf85ca 0x3964dc86da81bf) (w 0x3ae01081e71c91 0x145a077c4dd1745 0x17aa079cd9d0432 0xd5c38841038cb2))) (q (q (w 0x2ffc1f985de820f 0xd1c73c8d848217 0xd1c389411984ce 0x142424f8978823b) (w 0x2b1448b41298a0a 0x4b6445895d1286 0x25c2097c0250629 0x1304396414f8dfa)) (q (w 0x37a20a8c28f0e56 0x18ca0aec0330b06 0x4480415f985e 0x147c28441619222) (w 0x5e637b893682db 0x16dc5e5418192ae 0x61629a850e8307 0x4cc09a80d9093e)))) (q (q (q (w 0xf209ac2e50272 0x4094286818982e2 0x392c32a8d61093e 0x2f1a0c5c5ff05ca) (w 0x2bc4135800b08ee 0x3d7c54580f51d26 0x1a2c0c5899f17da 0x180c09a82e50066)) (q (w 0x31b428640f58c0a 0x191454586d10bc6 0x13bc02141358b6e 0x4d432a849f0a1a) (w 0x16dc018868d0332 0x18142ff82e51c96 0x13bc72f90248087 0x143443586d1026b))) (q (q (w 0x392c2db8655093e 0xea20c5c5ff05ca 0xd40e183d70226 0x191416882930202) (w 0x62c0b7899f17da 0x10e172804301ea 0x4cc080811307ad 0x177c34581b71b52)) (q (w 0x143420383e90d66 0x1b44135800b1a86 0x2a2c1498e93006a 0x16dc4cf8bed0c8a) (w 0x358207ac04305ca 0x392c71686550cee 0x13c409a418b85ca 0x393c71641358da2))))) (q (q (q (q (w 0x3d4727818a831f 0x16dc02181350ea6 0x176400b81d28087 0x12646b083fb0836) (w 0x16dc3a986d1004a 0x9c00b8a8081eb 0x176a09ac49f080e 0x5c214841b0c3a)) (q (w 0x3d4013825903ae 0x16dc172800b026a 0x1cc4cf807100d6 0x10c14182690da2) (w 0x234c1bc88ea81eb 0xa7a0c5c6fd10de 0x62c44a88e30102 0x35cc36b8855134a))) (q (q (w 0x1e2c09c83d706ca 0x62e13286d104ce 0x4361f0810d041d 0x3b5c79c8b6307ad) (w 0x11dc019818b071e 0x1754005881f01b6 0x964842817f0332 0x1cc0388027002e)) (q (w 0x9ac13482e50086 0xd3430186050bca 0x12045e087288317 0x1b4436780010e72) (w 0xf643a881428323 0x50e0178f9f07ae 0x50c24080190f15 0x17542e980db0322)))) (q (q (q (w 0x9640388017210a 0x2d6c328800b01b2 0xb941a6818b0c9a 0x99413382690da2) (w 0x180c30285ff04d6 0x29643a8878a8033 0x94c6b041438da2 0xb942ea85d1039a)) (q (w 0x2a0c5c5ff0c9a 0x5c0a1818b01b6 0x126428680710506 0x9a43688019004a) (w 0x66301860504d6 0x174c03880172109 0x19346af88650086 0x181424f840d0bfe))) (q (q (w 0x10c6da8f408087 0x4d200cc2670032 0x194406c821700e2 0x10e172849f16b6) (w 0x149c34e80010901 0x664214841b0bb6 0x9640eb81cf002e 0x106c0a140db8ca2)) (q (w 0x50e36886cf0932 0x36410b807101b5 0x10c5ad81430ca2 0x1b44172864b1a32) (w 0x9ac13486cf0016 0x432021c01901ea 0x106c2ed873d0d62 0x1c40bd80170852)))))))) (q (q (q (q (q (q (q (w 0xb941a680d9004e 0x9a4367800b0da2 0x193412e865304d6 0x36e021801901ea) (w 0x143403882831095 0x97406d84990836 0x2c36882e50c9a 0x3d413582690d9e)) (q (w 0x4d206dc0430032 0x194c06c80710506 0x3d402180db093e 0x9a413580190016) (w 0xd3404c401985ca 0x203a021c2e517aa 0x5c4005801909de 0xb94146828b00d6))) (q (q (w 0x272c32640998032 0x3642ff8cd481b3 0x63c0388289002e 0x2c2dc84ef0836) (w 0x10c24f849905ca 0x143206cc0990032 0x73a035c06b09e2 0x24fa06dc5ff04ba)) (q (w 0x7341e883bb1a5a 0x13b42ee8605002e 0x36c326861f0da6 0x5c42dd8dcb02c6) (w 0xb9404c80d9032a 0x64021849f00d6 0x36637e89368133 0x439c29a40db92b2)))) (q (q (q (w 0xb941a88cbd0c06 0x4e470283da81eb 0x1d2c516410d8ea2 0xcc086878b026b) (w 0x5c21680f502ce 0x13bc20d83fb0a0a 0x32f40b8800b0b72 0x1ac04c83510516)) (q (w 0x10c24f8499093a 0x4d200cc2e50032 0x22c275406b8c06 0x1147f28bdf12a6) (w 0x2a2c8528077063e 0x99c7a0404586a2 0x59c0f9804500ef 0x1ac17280171bf6))) (q (q (w 0x5c46518f54808b 0x3594545828b214a 0xb9402284590852 0x14cc39c874f06a2) (w 0x127c01280230ea2 0x1ac322849d0932 0x1fbc32840458032 0x204072408b96b6)) (q (w 0x26644a88e3057a 0xd4400c82e50115 0x262022c0450e9e 0xc7c045cd7317c2) (w 0x176c2ef861f0336 0x271c0058bdf07e6 0xb9414586d302e2 0x1d44035873906a2))))) (q (q (q (q (w 0x267c03380f70b6e 0x1cf46604099808a 0x1b6a07ac5b70066 0x2f7c04540f79f32) (w 0x99414190ed021b 0xb9404c86d104ce 0x1ac02287390ea2 0x404065810c8133)) (q (w 0x9ac00580f50266 0xa3474982d104ce 0x16dc4cf87530132 0x1ac1a882e5008a) (w 0x235a022c7510e72 0x2154533888915aa 0x25204ccbdf01ee 0x237c02c893b1392))) (q (q (w 0x16604c89491122 0x205413588470065 0x2ec400785b70da6 0x1874024800a8133) (w 0x150c565847b0c46 0x5c40de89c70132 0x43b40074049842e 0xb94024828b0da2)) (q (w 0x1d443a7873906a2 0x14c02c4045808a 0xa34133808a8093 0xb94022804917be) (w 0x1ac00c875106a2 0xfc69240458e72 0x11474f8b5f05a2 0x3f0c545403f94b2)))) (q (q (q (w 0x11636785b90b76 0x2c82024cd351ea9 0x16617280a3022e 0x71c02c852f0179) (w 0x3d5202cc04f05ca 0xb941e480590f2e 0x1ce403b40498092 0xb9402286d314b2)) (q (w 0xc6c7a04059807e 0xa2c0e183d71af6 0x2c02c86d109e6 0x1b403180a10092) (w 0xb9452c87390ea2 0x641a8806b007e 0x16603b86d28093 0x3d02035c14d0dad))) (q (q (w 0x177c0cc8b790232 0x12402c80b707e6 0x1b403180a10016 0xfc022804f0032) (w 0x6652c873905ca 0x6414686d100b1 0x1141a88a590e72 0x3d200cc2e5007e)) (q (w 0x94c0e181c119ae 0x2d2024c3e107b6 0x70c0e080f50222 0x11ec227404f84a6) (w 0x39ac08983a901c2 0x1ce4080804f07ae 0x99c135800b0092 0xb9c1498e9305a2)))))) (q (q (q (q (q (w 0x267c323813b00da 0xfc02280190c8a 0xc6200cc2e506a2 0x57c66f403f8706) (w 0x5da022c5b70d12 0x7bc8664049842e 0x18e37e8958809f 0x18a03bc9d319b5)) (q (w 0x44c1d3408b8e66 0xc6a04cc31f0632 0xe4463f40a199fe 0x18cc24c847c8147) (w 0x12ec31840b78c5a 0xc7a05ec6cd0c5a 0x16ec5ff40cb84ce 0x161401940e18012))) (q (q (w 0x43626080c481eb 0x2a07ac58301e9 0xb54146406780ce 0x28fc36f406d80da) (w 0x167c091859c8227 0x37e06f85da8233 0xda41b583270651 0x4fc29485b48247)) (q (w 0x1cac08d87288267 0x3b1c07a8d1e826b 0x4e400a8ec28273 0x2a94452401599b2) (w 0x1c1449b4139913e 0x2f2425e8ac6827f 0x2c6408d80c502a2 0x50e2db8d2d0d12)))) (q (q (q (w 0x3720afc701126d 0x326c190834b008e 0x3d9c34d8e53046e 0xe54032872b0982) (w 0x1c044a8404784da 0x1940af893880cb 0x230437d88c882bf 0x242437d891082cf)) (q (w 0x3e007815e82f7 0x1e600080791e81 0x57e45a83731191 0x3e9a0c5c12b0b41) (w 0x160c273418f80e2 0x1c7a0c8c5b10b6a 0x1120cbc37b16ea 0x1b6a022c5b71016))) (q (q (w 0xe740ae419994de 0x57c458415d9bd6 0xb4062808282bf 0x15346ff40838062) (w 0x23e002808e833f 0x372002c00501b9 0x12c0054007800e 0x186030800a8097)) (q (w 0x1fca005c0cd0015 0x1a2457040cd9d76 0x28e13680a281bb 0x1b20c1c6770305) (w 0x1a24022406d84ca 0x1ae36a806a808b 0x13f2023c001008d 0x1d1409941a38872))))) (q (q (q (q (w 0x6a607a872c8267 0x57639b815d1bd6 0x7a0d5ca670099 0x45c047401f80b6) (w 0x34b41c5814280b7 0x6b66ed82a2822f 0x6c68178111000d 0x6c60d881110009)) (q (w 0x6ce2ff819b0bc1 0x1ca20dbca7f11ad 0x6e63a08b3f01ea 0x14520dec2d51979) (w 0x6a20dfc57700fe 0x4d43f341a99cf6 0xe5c07a41359d6e 0x1f6a0e0c72b0e52))) (q (q (w 0x158c61f41c381ea 0x158c2b58160838b 0x71e368850482c3 0x27620e4c30d19f1) (w 0x12e401941cd81ae 0x73466785450a92 0x253c32c8950839b 0x3143ee41cf92a6)) (q (w 0x265a0e8c031005a 0xc6203fc07f00fa 0x267c4df41d39d5e 0x13bc284850500de) (w 0x152487981cc83ab 0x67a0ebc9c71ec6 0x1f47ed419f8ace 0x15942ce407d811a)))) (q (q (q (w 0x1fec21241d98992 0x3ce43c741db8806 0x1d1452487451cfa 0x77e23d89bc83bb) (w 0x1e5a0f0ca45004d 0x101c28541e585ca 0x7ce203850483d3 0x71e3f98407038d)) (q (w 0x4a20c4c1891b95 0x2c01341f7841a 0x2cfc34281c283f7 0x42a0dcc7410372) (w 0x2ddc38f410b8d9a 0x7fe0128c2e8387 0xb401781d30131 0x32423880268413))) (q (q (w 0x34e0f781e701a6 0xe6418d80c9188d 0x408c659835a8193 0x3cc6ce90310a0a) (w 0x342a105c51f0e6e 0x2b02107cd851b8a 0x1c40f4421b8be6 0x7a66b286d10a46)) (q (w 0xa8a10ec54d0ee9 0x240a02dc2a700b6 0xccc377416182c2 0x73627681cc8443) (w 0x2d92112c665184d 0xe4c363422b8102 0x8be0b881e4845b 0x8b6136822d0065))))))) (q (q (q (q (q (q (w 0xb2c44481891145 0x44a118c6d1059a 0x44e36a88a302d6 0x25020b5c5230a1d) (w 0x1adc55f40bb8176 0x213441985f314be 0xf40d0810a846f 0x62636881888473)) (q (w 0x106a11dc6492139 0x8e44c9423d8b72 0x8fe811899e8473 0x6f2120c2eb1da1) (w 0x124148424384ca 0x93607a85b2848f 0x29e0958125014d 0x16a03ec1bf00f9))) (q (q (w 0xb4062405b84de 0x41dc15340c58062 0x1b34284424f85be 0x4e0098d8a84a3) (w 0x3bc0e08a071779 0x4cc03880ab06b6 0x16b408780ff004e 0x3aac6da8dcc81df)) (q (w 0x1414277803d01de 0x12742d6810f093e 0x3fc10c80270082 0x6438b40ef8e1a) (w 0x77c0e6401986a2 0x13b462380d1195e 0x3661a080d9021f 0x1cc02183c3041d)))) (q (q (q (w 0x2fbc4cf864517aa 0x389c3258f0b04ce 0xeda021c16f1a6e 0xe5443141338b32) (w 0x7360a981a682df 0x30a008c2330021 0x5e201cc03901ce 0x273c48240c38002)) (q (w 0x1e603c817881cf 0xa6a0bcc29911ad 0x3f0c0144037806e 0x2642014c5bb0b72) (w 0xdbc14c41df96ae 0x420402b418d831a 0x6cc25e8dd880af 0x6ce583867f145e))) (q (q (w 0x272a107c5a913cd 0x1c341d0421984ca 0x1cdc6bb410f821e 0x43c4de81d68467) (w 0xf47be410f90ee 0x14242058fec83af 0x36a2129c03d0a0a 0x18c4316869f0976)) (q (w 0x158413f8bde84ab 0x814246876484af 0x3d212cc6ab0d4e 0x704023872d0d2a) (w 0x75a023c73702ba 0x7ea0ebc03d1462 0x34c019846d1c42 0x25a2069c1ed03ce))))) (q (q (q (q (w 0x10744d085190cc6 0xd6a0fdca6718f6 0x7cc129425b96b6 0x75420641f3807a) (w 0x8c28f806f0a1e 0x9761a38ca484a7 0x8ce28b8d9d0466 0x9864cf870d1ced)) (q (w 0x277c39580770219 0x1de1a08739070a 0x48c35686350e2d 0x92c1648c070646) (w 0x92e0388f6c8247 0x1b452981b10549 0x1b613382d5072a 0x36f20c3c1871afd))) (q (q (w 0x5fc66f41b18b7e 0x32e43228ca484c7 0x1c7463c4269868e 0x886199822104fa) (w 0x24da03cc07912ad 0x8b2006c00d0116 0x272a045c02f005a 0xd1401a422d84da)) (q (w 0x9ae37b8956806b 0x13b462e810f1e4d 0x36c087c00112b2 0x9ac399887681b7) (w 0x36e087893701b6 0x1d62087cce11229 0x32061c9570186 0x1e2006c87701b6)))) (q (q (q (w 0x36007800d01b6 0x15203cc0951101 0x2c1447e405582aa 0x58448489071216) (w 0x5560068f4081b7 0x5864778001027d 0x36006813f11dd 0x55209fc70511dd)) (q (w 0xa2006c00d0002 0x478340298d9e 0x34c31541558302 0x344aa41818c5a) (w 0x237c00e890c84d7 0x9aa00ec00d1d16 0x2da049c8d70126 0x8d466f844f07e2))) (q (q (w 0x2c6408d80f5149e 0x55205bc0010b6e 0x344bd40e381c6 0x8d600686108237) (w 0x183a137c00d0c2d 0x344484271801a 0x9d600688c484e7 0x237a13bc00d0a69)) (q (w 0x344b3427b801a 0xa06006875a84ff 0xbfa141c00d1219 0x3417e4289801a) (w 0xa4e0068f0a851f 0x1e2a14bc00d100d 0x346a04299801a 0xa760068ea28537)))))) (q (q (q (q (q (w 0x6120a6c00d0299 0x340be4185801a 0x5f62a38936801b 0x9fa134c26902a9) (w 0x3dfc135429f9d12 0x5639a80148543 0x34a09ac7370269 0x146c40640d383de)) (q (w 0x2e616980b88553 0x11a0e9c26d03a5 0xfc10440478372 0x6e63f9824e807f) (w 0x782000c00100d9 0x3764729406d8a36 0x82639a820e83c3 0x36720e4c4370391))) (q (q (w 0x13b449b40ef81de 0x93e4e38936841f 0x24da157c473126d 0x11e449b42b188f6) (w 0xad62be89368567 0x24da15bc581126d 0x35c49b42bb88de 0x346068893681af)) (q (w 0x24da15ec475126d 0x151449b42bf9ec6 0xb162a189368583 0x120a163c549126d) (w 0x14dc23e42cf8a6e 0xb6629b84f685a3 0x12003c537000d 0x14dc2c940058a6e)))) (q (q (q (w 0x11e1ca804685b7 0x6020d9c7350365 0x3bc28b41818362 0xa7e14f867c81df) (w 0x1aaa00ec01d1621 0x6b216ec6a7091a 0x1e8a170c5bb0342 0x154c6a642e7987a)) (q (w 0x35fc11486a285d7 0x1f9420c81cb05c6 0x299c42e884f0e32 0x132c430877710aa) (w 0x494268818b018e 0x1b7c42f883514be 0x24405342298be6 0x24631d86390256))) (q (q (w 0x86a053c54f05d5 0x13440c582370cba 0x1c0424384668317 0x1ea4043803b0a72) (w 0x10943fe88010f7a 0x12e4168403b894a 0x18b431980090c8a 0x34b2008c011034a)) (q (w 0x1a2439b8eb7016e 0x295a05bc155010f 0x1d6061829d00ea 0x30e06e846d2129) (w 0x6c16881ff1ab5 0x1b4c1fb80c31bb2 0x994063811700ea 0x1a2431680dd01c6))))) (q (q (q (q (w 0x28dc03a401b8b6e 0x6c69183950302 0x1a242db80e3016e 0x1d645e863501ba) (w 0x3a3c01440b79dd6 0x16e413282d520ee 0x12c15340298b76 0x19fc69540c380b6)) (q (w 0x251c0e2888e81bb 0x2204092803a822f 0x338453c8acf07ca 0x158c0e285150fca) (w 0x20dc16a81171282 0xa5414b84ff00a6 0x215c3cc8a1b04ca 0x217c41a885514ce))) (q (q (w 0x224493800d0dae 0x3746da89270113 0x2d7c2e180c705b2 0x31c6da8088822f) (w 0x45c7bb89270113 0x45e06e8b5f0b86 0x81c091808d1b81 0x2424446829f18a6)) (q (w 0x158c38080c1114e 0x20d442e884f0e12 0x1b7c42f88610eee 0xab44a98941001a) (w 0xf436980290e4e 0x9945af80dd018e 0x22f403a81171426 0x58a046c0b70c6a)))) (q (q (q (w 0x1c5c6e1828503ea 0x3ddc1518d5b1c32 0x18d404685bb0342 0x22f413280b700ea) (w 0x37639b81a8811b 0x2dc06e808d04d5 0x824083825e811b 0x24206ec1b30e6a)) (q (w 0x222083c5a1024a 0xc8c121892705b2 0x222401486d30226 0x228c4a082cb0592) (w 0x170c13280c7120a 0x18d41cd80dd06ca 0xe2c6ec86931d6e 0x22f405b808d04d6))) (q (q (w 0x213c41981068053 0x158c68e881d1036 0x1ec482894109a2 0x17474f814d122a) (w 0x37425180c70052 0x1a4c75b86350736 0x2dc046838b1bb2 0x254c03a8951117a)) (q (w 0xe2c6ec839b01ba 0x18d445e80b7011a 0xa9c0bf85aa8053 0x20f45338d1d00f6) (w 0x46c063885d10aa 0x46c13282d50dae 0x28f428b894104d6 0x397444440758c6a))))))))) (q (q (q (q (q (q (q (q (w 0x1f2044c90504d6 0x6d431d86390846 0x73c4a8894f1112 0x1f9468e85630236) (w 0x217c41e8a67106a 0x1d4044885d10aa 0x145c4a08a0912a6 0x22f4063811b147a)) (q (w 0x732014c0290c6a 0x3e9c15380b50376 0x13fc28a805300f6 0x215c42a8a1b14ce) (w 0x36ea03ac2d504ca 0x6f203ec34704ce 0xb02044c26d068e 0x2912046c6c7018a))) (q (q (w 0x40fc16040b78a46 0xb1a06ecb29164e 0x3712083c2c51fba 0x4294146829105a6) (w 0x44e1a38d85146e 0xb60168055007d 0x1560658ccf00a9 0x93c1624117a14a)) (q (w 0x60619288ee82c7 0xb020d2c3f118d5 0x34416341a9857e 0x6d615782c48367) (w 0xb1a0dec2b50589 0x40412780610562 0x18609d80d1009e 0x4ee31582af004d)))) (q (q (q (w 0xcda0e6c5610589 0x73e2ad85570ed6 0x7d615885bd0c55 0x3440fa8bcd057d) (w 0x1b44741803c83eb 0x81e642850c83ff 0x32d443b876f02cd 0xc8c1348fd51bda)) (q (w 0x1c6414087130e1e 0x311c32d4209841e 0x1c6438f8fd501a2 0x86e37e820f0582) (w 0x12e415890a30149 0x311c32280d10366 0xc72052c717041e 0x8f211bc2c713f6))) (q (q (w 0x29432d423d880e 0x15ac38f821b1faa 0x29637e82090e32 0x82405283411fa9) (w 0x3fc38b40a58dfa 0x82632880270a12 0xb1201bc03700bd 0x142428685a7092e)) (q (w 0x125c75e405f841e 0x17c62582c70582 0x49c6a6421b841e 0x4260848dac824f) (w 0x16a120c3570481 0xf40c4805b8326 0x9c0ba805684bf 0x90c146828b00e6))))) (q (q (q (q (w 0x24c13282ad1972 0xb34444405784d6 0x9a61358175920a 0x9a481882311209) (w 0x8c4174426984d6 0x2f2014c2790052 0x25646ec8029133e 0x8c10782a30dfa)) (q (w 0x36c46e2826b04d2 0x9bc170818f004a 0x99403882ad106e 0x564369809300ae) (w 0x99403882ad106e 0x5aa014c093031e 0x18c10740bd8816 0x244416588ae82b3))) (q (q (w 0xb2c37f889a82d7 0xa4766816b120a 0x2f413580930112 0x6e2014c05700e2) (w 0x3e8405480b50376 0x5c4286840920ee 0x1c4121802904be 0x24c13282ad031e)) (q (w 0x75a014c05704d2 0x5d202bc27700b6 0x5da014c26b0052 0x4bc6d8826f01c2) (w 0x3b34133807d0496 0x101c13b405b80e2 0xf400581290a1a 0xa3c08083a502e2)))) (q (q (q (w 0x191401a814700e6 0x370c0648c470c8e 0xb12005c34704ce 0x41a01ac5a7190a) (w 0x5c4147407d855e 0x1cc044c291051a 0x24e0048d65188e 0x1424064c3ed1a95)) (q (w 0x1c405e4101830a 0x40613b8100817b 0x40c4064c0c90a1d 0x6f2094c0710a3e) (w 0x14c00e412f857a 0x1b7c42f87ad0202 0x16c6d2401d829a 0x217441e801d0496))) (q (q (w 0x367413580290dbe 0x3c5c38b8ecd029a 0x3b4c09c414784ce 0x37c7ab8fbd180a) (w 0xfa42b1824104de 0x352c4a086510012 0x20f431a8d8f093e 0x215453389a510ba)) (q (w 0x369206fc14d0dbe 0x36ec1378db101c2 0x1b4401e818902e6 0x7403880df0532) (w 0xa436f885d107a 0x5346ce80c704d6 0x51c78b87171d9a 0x1b4c6c78298803b)))))) (q (q (q (q (q (w 0xb4c06140df84ca 0x99411c81a104de 0x38601e80090d9a 0x4e409681031e35) (w 0x2e42b187e51086 0x38413880db1282 0x18d406380df007a 0x299c42e884f002e)) (q (w 0x1b7c42f883510aa 0x9ac0148ecd029a 0x367438b801d0486 0x363c02c40179e2e) (w 0x1cc049803d0a1a 0x18fc1408129188e 0x7600b87171c52 0x12400481591c79))) (q (q (w 0x994148828d05a6 0x8c7148281003a 0x1c5c31f8c4700e6 0x16c022401d802e) (w 0x1c5c6a583e9190a 0x2454693894e8047 0x31c01180459282 0x367436f885514ce)) (q (w 0x5341358029003a 0x8e00b87170c7e 0x54c137810b0089 0xa6401e82610312) (w 0x1b7c42a8a670046 0x534714826b0052 0x31c00b87170c7e 0x3674080801d1b3a)))) (q (q (q (w 0x311c38b8073003a 0x3742824017802e 0x7aa00ec20f020e 0x1c5a011c9590aea) (w 0xa043894045948e 0xfc0024045808a 0xb02024c1e30136 0xf202cc2c71652)) (q (w 0x31a02dc6d10112 0x564284408980ca 0x38a400b82810a36 0x311c03987170c7e) (w 0x368c42a4093801e 0x46c36f88891f82 0x235c2038d651396 0xa4005805b0a1a))) (q (q (w 0x1c5c31f801704d6 0x36740078c4700e6 0x48c477400b8126 0x24144a089531146) (w 0x218442787771112 0x371436f8c9b10ba 0xa4414682d3001a 0x24c6ce800b04ca)) (q (w 0x1c5c623863f00e6 0x2e007826b0052 0x6bc2568227030d 0x1dcc533804d15a2) (w 0x254c4518dfd109e 0x2154482894111ae 0x1c5c31a86df10ba 0x90c30c826b0052))))) (q (q (q (q (w 0x367438c829102ca 0x92c0498ecd001a 0x2c038801703d2 0x17c5f4400b801e) (w 0xaa2007c20f0a1a 0xb3c25c802f0282 0x3274004870d0942 0x1b426e81d7041e)) (q (w 0xd641ab840b0a36 0x1f4c47d40179972 0x83c00e8508805f 0x13612e800a803b) (w 0x83c1578107001d 0x238a02dccb9068e 0xbe4888895005e 0x1ce42a89a50dfa))) (q (q (w 0x2c1a3802300b5 0x9dc2844023809a 0xd1c10782af020e 0x8c026800b1972) (w 0x1ce03986da8127 0xaba049c0630125 0xa04049823b00e6 0xa40268e290046)) (q (w 0x2c65c834704d6 0xeca039c2330047 0x1e4466409381ce 0x1ddc049894080f3) (w 0x3ca447a409b90c2 0x21843bb80928173 0x24c53380788127 0x31c4a087cf10aa)))) (q (q (q (w 0xc8c13580291f82 0x1cc011800b068e 0xd1c02d8ca48047 0x10642b9851280e7) (w 0x215453386fd1242 0x48409340798dbe 0x36e37e88948127 0x24e1d880930765)) (q (w 0x24c06ec6fd1221 0x53c06d80790127 0x1b7c430877700e6 0x1214191826b0052) (w 0x1ce0058cb9029a 0x3d5c4ac836d11dd 0x41c15d8f7b1eee 0xd1c107800f00b6))) (q (q (w 0x225202dc00b1972 0x16a03cc87f0dfe 0x1b7c42e883d00c6 0x9ac014814d00e6) (w 0x56c12a405b94c2 0x191414380c30342 0x143c3668ba914c2 0x146c036801703ae)) (q (w 0xd641ab805b0816 0x8c132800b1972 0x7403e8508802f 0x3ab41d9405b841e) (w 0x21843bb80790dfa 0x31ec20c807e80db 0xda42b187e51a3a 0x1bf447d8921129a))))))) (q (q (q (q (q (q (w 0x299c0a5806d00f2 0x16c36d80dd10aa 0x9ac014827703ae 0x2c65c83470646) (w 0xabc6524017802e 0xd1c107850d020e 0x2c65c80170816 0x3e04286401780c6)) (q (w 0x36a46ad8e1b011e 0x160c2c28dd903c2 0x127464e81490b66 0x1cdc28b8135093e) (w 0x16e1328cb906b2 0x1ddc10882d300ad 0xa40a686df10c2 0x3b3465c832304d6))) (q (q (w 0x2c011801700b6 0x16c014809a80af 0x2c19180170046 0x3402e811a80db) (w 0x168405384d280bb 0x4242b18a7916aa 0x121419183b70446 0x20d442a8a67086e)) (q (w 0x250442f88610eee 0x15c02e86df00da 0x31c766802300b6 0x9ac0058cb9002e) (w 0x16c4a080e70052 0x24140058023002e 0x1c4031800e802f 0x3e0058cb9002e)))) (q (q (q (w 0x31408a8b7f1d29 0x83c15782c5058e 0x38a414080630c8a 0x3c1ab8347009a) (w 0x145a007c00b1972 0x2440c540238252 0x24544a989510832 0x25042b187e5024a)) (q (w 0x213c52080c7090a 0x20d442a8a6710ba 0x21843bb83b310be 0x3f0405e814d0dbe) (w 0x239c0fd8228809b 0x31c2b188f51196 0xb5c1318f1a80af 0x106448a405b882a))) (q (q (w 0x16c12282490f06 0x250409581250fca 0x299c4d280c7090a 0xec41a3804d10aa) (w 0x1b7c43087770766 0x3c766814d0046 0x9ac65c8017017a 0x16e014800b0646)) (q (w 0xd9c4678d270451 0x299c063856300ae 0x186402d80bf0172 0x21541a38323009a) (w 0x8c36f885d107a 0x2f40078ecd029a 0xa40058cb9002e 0x1c14472404d84d6))))) (q (q (q (q (w 0x3c0638347009a 0x6ec05a404d8016 0xa9c1ce8db1028a 0x3c40634057854a) (w 0x53436f885514ce 0x63c16a805700f6 0x3b34011804d04ca 0x5c03880bd001e)) (q (w 0x2c65c835706b2 0x3c42005c02904d6 0x144471400f843e 0x1ab438d865d099a) (w 0x39341d683330d4e 0x2174427800f02be 0x2aec86e40179e22 0x223446d896b0102))) (q (q (w 0xd428440239182 0x57c11b8c4b0ede 0xa8400b800f06ca 0x7e45ad8635041e) (w 0x2694011821b0ca2 0x5e0a68f1110aa 0x220c490808121e1 0x269400b88b7119e)) (q (w 0x24140a68f1110aa 0x5c057800e802f 0x53400587130e2e 0x32cc64082c6801f) (w 0x83c4e0821b13e2 0xbc37d8022802f 0x21544d2800f002e 0x3e005814d1e22)))) (q (q (q (w 0x83c16080591d79 0x321475e82c08047 0xa610781b301a2 0xa4017cfd5005d) (w 0x21544d28713188e 0x3c00582a10db6 0xb146258206801f 0x3c00b802e806b)) (q (w 0xa8436d8855134a 0x3e13580630016 0x1368468e711949 0x312c02c400f801e) (w 0x18c10785050a12 0x3c28d800b00a3 0x5c4de8cce80af 0xacc15b8033005e))) (q (q (w 0x101c62582c70582 0x2c10785050a12 0x269402b800f0a36 0x13c01081f2805f) (w 0x37340f94021988e 0x312c01080ff0692 0x215437e802e8043 0x1c5a017c9590f9e)) (q (w 0x27044de82091952 0x840c0827c80af 0x9fc107850900a6 0x1f543e686fb0dfa) (w 0x9d4139851b0d32 0xbc141827b12b2 0x3e007800b0542 0xabc02f8d3d2135)))))) (q (q (q (q (q (w 0x311c4cf89c10dfa 0x147c12981d510ee 0x83c64382c4805f 0x3c0178fd480b7) (w 0x32146c1402f9e2e 0x14242878251007a 0x267c19185cf00a6 0x17e28f8253188e)) (q (w 0x3a409887b9006d 0x2e9c1928aad0b9e 0x238c02f80af11f6 0x1ddc01788c91222) (w 0x1b6442a8861134a 0xa842ca84f9029a 0x3c5c00780970016 0x19aa017c04d04d6))) (q (q (w 0x21b44428b27039a 0x26402488550062 0x26f484d86db007e 0x101c38b8217041a) (w 0x141403789c10412 0x147c150816d016e 0xde005802f001e 0xdc02fc6fd041d)) (q (w 0xdc37e801c806f 0x22f200ec00f0a3e 0x8fc77e40378016 0x1c602f806d816e) (w 0x179408d80130019 0x426c1918b330b9e 0x9c2038c47042a 0x2dc282805300de)))) (q (q (q (w 0x17c28f800b02da 0xa8400e803700e2 0xbc007851f0016 0x324a009c26b12b2) (w 0x1d3427185b5027a 0x3c28f802f0026 0x5245e8824c801f 0x1b34368803d0382)) (q (w 0x235c69f876f02ca 0x2d6c24f849d193a 0xa840a6865102ae 0x2c45e851701e6) (w 0x3c6ce83230e6e 0x144f489f48027 0x16b409b858301ea 0x55c5ad849d0082))) (q (q (w 0x3cc063800b0ca2 0x1b4428f87370a2e 0x3c009820b007a 0x215428f843a800b) (w 0x46c07e86d90322 0x21c4cf89c30c8a 0x22f46ce82a1000a 0x3c28b87370016)) (q (w 0x26cc034400584d6 0xb4407e85b10b0a 0x32cc0a880270ca2 0x143c12880090816) (w 0x1428d81f301de 0x145c0798d9d018e 0x110a002c00f0e6e 0x4e0028e710016))))) (q (q (q (q (w 0x145c28f80c90415 0x74009826a803b 0x145c6ce8005164a 0x146c6554013801e) (w 0x1452380fd0026 0x3c6ce85170e6e 0x38f4003812e800b 0xc7c0e9803f1896)) (q (w 0x3e1368027041a 0x14346258dcd0141 0x9b40078025093e 0x53c04980da801f) (w 0x128c36383651bda 0x385c2d982db0062 0x14346258dcd0116 0x270465a8485093a))) (q (q (w 0x3c19180170e1a 0x2d6c002826d0016 0x1c5c0318016801f 0x21843bb8159001e) (w 0x3e0a6800b0dae 0x55c2d380350045 0x3c031820f0016 0x311a007c00b00a2)) (q (w 0x18c43b80170052 0xb1a007c00f0016 0x3fc07c850d190a 0x3e0078f408027) (w 0x5e38b81f703a5 0x5ec0b382c30b9d 0x426c0ce9032803b 0xe4400b89c10812)))) (q (q (q (w 0xb1c15b82b50066 0x9b4642816d00b6 0x3c28f8505000a 0x966328b168047) (w 0x41a011c0630045 0x1414642802300c6 0x564007851f02da 0x312c02b400f84d6)) (q (w 0x1414203840b0042 0x118487b82348043 0x16bc0d280ad0156 0x84c26b82b5058a) (w 0x82400b8049042e 0x1bc84d802500ae 0x270438b802100da 0x101c2058509038e))) (q (q (w 0x2c7a0851b0a0a 0x1340ac800f000a 0x145c0ae825a801f 0x546ce804701e6) (w 0x160058005001e 0x143402988770039 0x1c4c191814d196a 0x9ac00580050502)) (q (w 0x560058156801f 0x1c3c4cf86fd0025 0xa044ac80150e26 0x9da007c00f000a) (w 0x164286850500de 0x164282401381a2 0x178200ac2771896 0x867b48017832a)))))))) (q (q (q (q (q (q (w 0x128464682bb2136 0x303457486c10d6a 0x1b6c42a801d0bca 0x2cc05880531bda) (w 0x3032011c0150a0a 0x215400e85e50042 0x43425e8ded0db6 0x35c84d80c50066)) (q (w 0x321402c89bf058a 0x2c02980150046 0xc8c0078a471af2 0x4c02289c10692) (w 0x17fc00b4015800a 0x5e771829b1ed2 0x5c56380fb1585 0x35c15f8f9d021a))) (q (q (w 0x1644df82c50152 0x14242868277190a 0x4c5238045002a 0x37b436d8855001e) (w 0x256437e800b000a 0x35c5bf401384d6 0xabc163801583ea 0x16f4238862a802f)) (q (w 0x8637e8016803b 0x2ecc642909b0a19 0x8b40c181b1003a 0x158c69389630cee) (w 0x299c010894d1242 0x5c6f686db10aa 0x1c5c4e0834b04d6 0x1400580130c7e)))) (q (q (q (w 0xa4a007cf41001e 0x17c00740139596 0x102c12b400f92b2 0xb0406880451382) (w 0x270200ec00b0ac2 0x144a04021802e 0x18fc01087168047 0x59a010c8770502)) (q (w 0x9600280210016 0x70c255802b0ce5 0x33f40cb871f014a 0x1bec46d8abb0a26) (w 0x299c4d2886d02f6 0x146f686db10aa 0x34418d40298016 0x3734046402b808a))) (q (q (w 0x102c05b850d1896 0x2c01589c10696 0x1bc022402b8042 0x148c05b85091382) (w 0x3041988c18805f 0x1bec5cb817b0442 0xa4136802b06ca 0x20d43bb80250046)) (q (w 0x215c42f88610f9a 0x13e4384801d0db6 0xbc010800b1bda 0x9ac37e8005001e) (w 0x3f544ac805f12b2 0x158c011400f92b2 0x24200ec00f018e 0x8a420c81cb020a))))) (q (q (q (q (w 0x8606384cb14be 0x8e095855314f1 0x217442781c90041 0x21545338d1d0fca) (w 0x1b6442f88350046 0x250448a8953018e 0x3c739814d003a 0x241400580051bda)) (q (w 0x11dc4f4402184d6 0x272c76b89bd047a 0x337c5548010804b 0x9411686890b6e) (w 0x254a008c1d1018e 0x2542012c00f1ce6 0x144c20a80210022 0x1b6c42a8a67003a))) (q (q (w 0x1c04002800b1bda 0x1b2008c00f018e 0xa604a88890a46 0x6fc053837d0769) (w 0x199444480bb01ce 0x5fc0d385c905be 0xaac0418c5f054a 0xa446b826d072a)) (q (w 0x24144a789511416 0x9438080110236 0x31c38c8d1d00f6 0x217441e8e730602) (w 0x217c41a885514ce 0x250436d88610eee 0x3c0108ded003a 0x2ada008c0050016)))) (q (q (q (w 0x167c2ce81d9099e 0x46008826a803b 0x5e2012c089001d 0x27a425b85e302fe) (w 0x5bc4318a0506ca 0xa60058ded0d12 0x64c144823517f9 0x34f415582a51bea)) (q (w 0x270c08884350816 0x1f1c4d9868f1382 0x2c1ca816f1936 0x260f780091ce6) (w 0x34743f2818d0fb1 0x24144a0894f11ae 0x269453380290012 0x146f686db10aa))) (q (q (w 0x1b3400780c70016 0x4401e814b0da2 0x1613580250042 0x160028161001d) (w 0x249a004c24f0351 0x28140b1400b800a 0x46068804e801f 0xac44e080270012)) (q (w 0x4ea004c00f055e 0x214072400f933e 0x187477e40218af2 0xcc06b817d055e) (w 0x22012c68d0d16 0xa62db802501d6 0x1a2c01282b70065 0xac44de40258d1a)))))) (q (q (q (w 0x3440f68ccf0c66 0x3ac00780330696 0xa401282b7056a 0xad401940258b6e) (w 0x3440048ccf098e 0x99c6e18c470c8e 0x3440654009868e 0x370c0048c470c3e)) (q (w 0x2678b86fd068e 0x19844a786fd0049 0x13f2014c9531e2e 0x289a015c4910926) (w 0xac31e8331040a 0x253c00f866f013a 0x1bf469d80250236 0x1f34427883d10da))) (q (q (w 0x215c42e88551436 0x2445e8ded0db6 0x1c244a980290016 0x9ac4828f170c32) (w 0x3340d640099faa 0x7e2db86050336 0x3c5c846800912b1 0x32012c9410013)) (q (w 0x22f2014c5e514aa 0x3b471487831a12 0xdcc15c81ab1a72 0x1f3441a877711ae) (w 0x215442f88611436 0x2c78b828110ae 0x25643348667004a 0xae0db89530012)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9408686257138436579481),(1,59485244981182858766646842181810511890),(2,16980287680),(3,878288799226093659),(4,139654957113536),(5,16980115540),(6,16107503721),(7,76473339799274549836742746),(8,8670816494188712140890),(9,628950013370554925796371685548),(10,8892393622245230207066),(11,72846488553445573596242010),(12,1139537712271237289),(13,631420755329911372635058921653),(14,7139687984254186013093372396683308),(15,8671010156670679965865),(16,572023676888080415),(17,1585320401255800861),(18,139654956843104),(20,8855509139100660064361),(21,628950013370365751516774391873),(22,76775423468534994893578399),(28,1270046982769172501),(29,258939178791408028398487683697752629927047671947919383),(33,9335110964320407085237),(37,116011497177239),(39,1058449279075770522),(42,70729097265500169579045018),(46,9408920452015641239657),(48,71031513192351460721107034),(50,1917019),(51,873797844385112213),(53,206724293787769),(58,62644534708713765086763755876993695829),(59,9408979017505246290107),(65,1148547112629625007),(68,2089194),(74,1540284404982013977),(79,100064081485887),(81,1058448729051619482),(82,7748506938798630781926269048856638),(93,12987516717777248026689),(99,2089050),(103,869297544567824553),(104,102814874558554),(105,1058457525413044379),(106,106398016348958336945397837),(107,102815008776282),(108,9335110964320407085183),(113,17114734827),(114,66526762172438),(117,9335124487216131694765),(123,206720401080441),(135,12987408609945915719771),(137,626461739957447016202626285720),(139,4746608790657561299860752776233109),(140,7139687984254186013068631975624729),(141,16108011625),(142,140754468430005),(153,792310945099015232005712838704),(159,1523803),(161,77380661353286780111552698),(170,252),(198,11437445232199427612719),(203,115463853326531619587547183),(204,66526762287160),(207,12986944727088863125535),(209,12544200348022893781063),(217,945866984972853338),(218,1058467972317290586),(219,206720400826433),(225,7748648029806490263139349709652023),(226,106398090135933532204376085),(231,307038449625377201799238729772),(236,12987016787981905911887),(237,30830486434561701509111874),(238,140203504967873),(239,36574175471406941620052004),(242,869297544567791780),(254,61150978456985183217012938381191389221),(255,7859263338288086687913),(256,13577312605488242360365),(268,1058472920119435445),(270,4464548965035050205204),(274,111225344855152483705036847),(277,544992735825158169),(279,869297544567791779),(291,71635791603187893757296788),(295,14161297498),(300,973132096223173055749980200988),(309,120),(320,1157564758318907584),(329,9372085532107411816635),(336,12215287865),(343,129206375243866),(344,129206240960602),(345,129206509461594),(351,873801142919979098),(354,122059885199450),(364,116562393849947),(366,13577312605488242335792),(371,56826403554496546005736416314923352085),(471,8518926504459893220884854073851969),(498,188022797148227),(598,22952140879),(664,51177569990189324513080893085417979932),(798,4575283480918569091100),(805,16980517057),(824,14093884486097931083823),(945,216058464321554),(955,3547457),(961,2878034374362090684444),(963,220457316237342),(971,869297544769216676),(972,3416411),(979,23576045938027306682605586),(992,1139516821147672730),(998,3416373),(1010,188022998655046),(1012,12618410716013783662650),(1032,3579091735398232530973),(1050,3514721),(1052,12986944728738130272281),(1054,3481959),(1063,3481969),(1078,3383679),(1083,140754468823227),(1226,215509513912350),(1231,139104127639708),(1234,3383607),(1246,13020651699),(1248,139101912670395),(1293,3416405),(1299,544968544019193892),(1312,3449209),(1331,3383639),(1340,1585320401323122720),(1349,9334921797192333541524),(1360,33854018603831621241389086),(1362,188023401332809),(1379,1071983718196240547),(1383,1585320401255964752),(1394,11363577186163292930073),(1456,1058450378654703779),(1466,1396176911138742319),(1469,9335110951675620638893),(1514,7859182271295569412253),(1516,34155733437280435375947804),(1544,1769967986112372780),(1553,4464526443736432287763),(1571,139103993036956),(1593,131956831412335),(1598,111225344864159682557222981),(1608,544982288182976537),(1618,1917114),(1624,12544222869319833788441),(1648,12987016787981905911881),(1650,7646748228274855644839621587116095),(1651,9334921800491271078058),(1668,96725429056287803458363437),(1678,188022998654998),(1691,139103993340097),(1693,1720444884026400799),(1694,1062978718233223331),(1702,34155032438498081972142108),(1761,139104060137653),(1782,105565196853305),(1783,188033535836230),(1812,140754468823221),(1821,14093884489946221781047),(1871,1040432131384615062),(1924,15033426015),(1930,1917055),(1931,2081002),(1952,2080954),(1956,1531277205324603421),(1981,959373385405841557),(1987,12618626872300136022071),(2026,1523839),(2054,1008908579635978298),(2097,71637525696215513090637978),(2129,113262651236539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3440d990630e29 0x1bf4127800f0696 0x23bc56380eb04da 0x299c6f786ff082a) (w 0x195c01486d710aa 0xa044ac802b0b6e 0x38ea007cf170012 0x244ac88d71e12)) (q (w 0x228c29883ae8053 0x1f34155819b001a 0x204442b8a4100f6 0x37b445e86db01ca) (w 0x9b4714836506ea 0x3c244778d3b0e3e 0x254c78b82810052 0x3c37f80250016))) (q (q (w 0x7a007c00912b2 0x1b6c0db800d055a 0x21c4520806b0dae 0x3e4828f17001e) (w 0x241408e291e2d 0x25640078c72803f 0x8041988132804b 0x3392014c7831a9a)) (q (w 0x13f2015c557099e 0x26540148c1118fa 0x89416e863c8053 0x1c746848029048a) (w 0x2174427856f0ae2 0x1f347a488610eee 0xa636c88571436 0x353412c833103bd)))) (q (q (q (w 0xac264899517b2 0x1c7c1d7867106ee 0x253c45e8f490052 0x25040128953124e) (w 0x290450d884f10da 0x1b6442b885d10aa 0x14384801f1bda 0x3c5c30c800912b2)) (q (w 0x9ac482800f0236 0x2dd40e18aa0801f 0x8438f8199095a 0x155c06a401f8ad6) (w 0x3f5431f8dc28043 0x7a012c00f1e2e 0x269443686190d42 0x3c36d885514ce))) (q (q (w 0x946f688d71e2e 0x241404f80091282 0xacc0d9400992b2 0xe4c0f38033004e) (w 0x13c18d831f049e 0x7e051826d1382 0xabc00b8d3d049d 0x3d0431f8015003e)) (q (w 0x9ac0078f170012 0x472004c9590dfa 0x17436b400f8e6e 0x3c652401580d6) (w 0x2439b8e290012 0x5e0448008801f 0xd1c1ca80010225 0x61328009000a))))) (q (q (q (q (w 0x8c1f2802105cd 0x43c21b8563012a 0x13f448282b9043a 0x286c53388350a9a) (w 0x6dc42b885510be 0x25044a9892711ae 0x9e40638005120a 0x3c004801701c6)) (q (w 0x19c74f8246803f 0x7c431983f70096 0xb643868647133e 0x1a242db82190036) (w 0x413280c7000a 0x240a180090106 0x47c03a40018002 0x42b18a790176))) (q (q (w 0x25042a689050106 0x5442f8835018e 0x38c00f800f124e 0x60028009002e) (w 0x7141f281a30075 0x158c3f28d1d159e 0x67c2a684fd09fe 0x6000826a801f)) (q (w 0x5c09f873710ed 0x76a00ac009018e 0x1f9467083e50042 0x15340ec84fd0ac6) (w 0x215453380e312a6 0x25042e1885f106a 0x1b6c42b8a1b018e 0x14e200dcded124e)))) (q (q (q (w 0x5a40fe876307ce 0x7200fc331144e 0x1c1401c801f0ac6 0x13f43c389950f6a) (w 0x67c0ec818d1846 0x254c4a7854d043a 0x249c482894111ae 0x20d43bb801b0236)) (q (w 0x286c3cc884f134a 0x217442a885f10c2 0x22f406386db10ae 0x1400b80e31bda) (w 0x1600080150012 0x1e645338835001d 0x215c42a885f1436 0x2c48289410db6))) (q (q (w 0x37b400480c70b86 0x1414a8001002a 0x8400187a6801f 0x158c68e8aa507ca) (w 0x46c2a681d909fa 0x217441e829512a6 0x67c4a7885514ce 0x1534611885f106a)) (q (w 0x215c50d89411962 0x192001c0c70db6 0x1445e800301c6 0x46f6800f0016) (w 0x241400480c7002a 0x34dc78a400184d6 0x2001c9590002 0x1c747c3400581b2)))))) (q (q (q (q (w 0x250437d80a511b6 0x21544368a67000a 0x1600182a10db6 0x2646b822b1111) (w 0x1c08d82c50ac2 0xb47bd8bd50032 0x7fc545801300aa 0x33c0f2822f04ce)) (q (w 0xd0400282e50086 0x167ea80030002 0x188c4de90a319cd 0x311c0d982b10566) (w 0x1e00083410e2e 0x1c6238011049d 0x1fa2003c0010682 0x2e7848a670dfe))) (q (q (w 0x3e37f900d0fd1 0x99c3cb81171515 0x1a008c00106a2 0x299c00780078dfa) (w 0xc15086db10aa 0x80c0e78118801f 0x65c6488ae51072 0x1bec46d888d1182)) (q (w 0xa8400083ab0e12 0x249c4a08f0912a6 0x21b442b87cd0602 0x217c41a8855134a) (w 0x1400182a10db6 0x42007cf41001e 0x3c1728005000e 0x2c42a40058002)))) (q (q (q (w 0x16001800501ee 0x16002800d0011 0x1600280031e11 0x1e000834100c1) (w 0x1bf4003899f0525 0x3f5478a8003000a 0x18ac26081b48007 0xcc4cf80270b7a)) (q (w 0x35c06882bf049e 0x2dec67381ed01a6 0xdfc3e0826d16c2 0xc37e80010682) (w 0xe4ac8f151faa 0x40638077027d 0x2002c0030112 0xc002808903ba))) (w 0x192c000400384d6 0x1550006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h107 h110 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),Z1704,Z2681⟩,⟨⟨(R u43 Z484 43),Z4019,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1294 u25 25) u58 58),(R Z1902 u69 69),Z2838⟩,⟨⟨(R Z682 u110 110),Z4093,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u61 (R u57 Z3122 57) 61)⟩,⟨Z900,Z1562,Z2412,Z3372⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u43 Z1760 43),Z2732⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,Z1365,(R Z1952 u110 110),Z2859⟩,⟨⟨Z745,Z4112,Z745,Z745⟩,(R Z1480 u125 125),Z2263,Z3245⟩,⟨Z939,Z1582,(R (R Z2460 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1828,Z2782⟩,⟨⟨Z580,Z4058,Z580,Z580⟩,Z1387,(R u71 Z2004 71),Z2905⟩,⟨⟨(R Z786 u72 72),(R (R Z4140 u50 50) u114 114),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1511,Z2320,Z3298⟩,⟨Z989,Z1619,(R Z2537 u114 114),Z3491⟩⟩,⟨⟨⟨Z448,Z3864,Z448,Z448⟩,(R Z1213 u72 72),Z1850,Z2811⟩,⟨⟨(R Z632 u69 69),Z4075,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1410,Z2051,Z3095⟩,⟨⟨(R u65 Z837 65),Z4156,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1532,Z2382,Z3318⟩,⟨Z1034,Z1639,(R Z2645 u123 123),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1724,Z2691⟩,⟨⟨Z501,(R (R Z4025 u50 50) u114 114),Z501,Z501⟩,Z1312,(R u6 Z1918 6),Z2843⟩,⟨⟨(R u7 Z706 7),Z4097,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1449 u25 25),(R (R Z2166 u110 110) u122 122),Z3158⟩,⟨Z911,Z1566,Z2424,Z3378⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3749,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z1775,Z2745⟩,⟨⟨Z563,Z4044,Z563,Z563⟩,(R Z1373 u123 123),(R u7 Z1976 7),(R Z2883 u64 64)⟩,⟨⟨Z752,Z4117,Z752,Z752⟩,Z1484,Z2267,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z950 u67 67),Z1586,Z2468,Z3430⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3825,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1178,Z1833,Z2793⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,Z1392,Z2019,Z2910⟩,⟨⟨(R Z791 u72 72),Z4144,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1516,(R (R Z2327 u110 110) u125 125),Z3302⟩,⟨Z995,Z1623,(R (R Z2616 u49 49) u59 59),Z3521⟩⟩,⟨⟨⟨Z454,Z3874,Z454,Z454⟩,(R u121 Z1251 121),Z1879,Z2815⟩,⟨⟨(R u6 Z644 6),Z4079,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,(R Z2061 u72 72),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z850,Z4160,Z850,Z850⟩,Z1536,(R u43 Z2387 43),Z3323⟩,⟨Z1041,(R u65 Z1670 65),Z2653,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3708,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),(R (R Z1744 u66 66) u114 114),(R Z2695 u114 114)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4029,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1320 u122 122),(R u6 Z1924 6),Z2847⟩,⟨⟨(R u71 Z723 71),Z4101,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u43 Z2188 43),(R (R Z3206 u122 122) u125 125)⟩,⟨Z925,Z1571,(R Z2433 u107 107),Z3385⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3759,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R (R Z1796 u67 67) u107 107),(R Z2751 u125 125)⟩,⟨⟨Z568,Z4048,Z568,Z568⟩,Z1378,(R u71 Z1988 71),Z2887⟩,⟨⟨(R Z761 u8 8),Z4121,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1492,(R Z2271 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨Z975,(R Z1609 u64 64),(R Z2484 u110 110),Z3443⟩⟩,⟨⟨⟨Z417,Z3830,Z417,Z417⟩,Z1193,Z1839,(R Z2802 u114 114)⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,Z1402,Z2028,(R u121 Z2944 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R (R Z4148 u50 50) u114 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1520,Z2332,Z3306⟩,⟨Z1000,Z1628,Z2626,Z3569⟩⟩,⟨⟨⟨Z463,Z3883,Z463,Z463⟩,(R u121 Z1258 121),Z1884,Z2824⟩,⟨⟨(R u6 Z651 6),Z4084,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R u121 Z2100 121),(R Z3104 u122 122)⟩,⟨⟨Z873,Z4164,Z873,Z873⟩,Z1540,Z2392,Z3333⟩,⟨(R Z1051 u69 69),(R u65 Z1679 65),Z2657,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3718,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u43 Z1751 43),Z2700⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,(R (R Z1344 u25 25) u59 59),(R u70 Z1941 70),Z2854⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3211⟩,⟨Z931,Z1576,Z2444,Z3410⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3784,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1800,Z2756⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1382,(R u71 Z1999 71),Z2897⟩,⟨⟨Z775,Z4135,Z775,Z775⟩,Z1506,(R Z2298 u41 41),Z3294⟩,⟨Z979,Z1614,(R u121 Z2528 121),Z3470⟩⟩,⟨⟨⟨Z437,Z3860,Z437,Z437⟩,Z1200,Z1846,Z2807⟩,⟨⟨Z625,Z4071,Z625,Z625⟩,Z1406,Z2043,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),(R (R Z4152 u50 50) u114 114),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2341,Z3314⟩,⟨Z1004,Z1635,Z2639,Z3577⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4015,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1269,Z1892,Z2834⟩,⟨⟨(R u70 Z667 70),Z4088,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1423,Z2117,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R (R Z895 u66 66) u114 114),Z1547,(R u43 Z2401 43),Z3341⟩,⟨Z1057,(R u65 Z1685 65),Z2667,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3652,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1074 6),(R (R Z1716 u2 2) u50 50),Z2682⟩,⟨⟨(R u43 Z490 43),Z4020,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1303,(R Z1904 u69 69),Z2839⟩,⟨⟨Z686,Z4094,Z686,Z686⟩,(R u61 Z1432 61),Z2158,(R u61 (R u57 Z3123 57) 61)⟩,⟨Z902,Z1563,Z2416,Z3373⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3735,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u43 Z1763 43),Z2736⟩,⟨⟨Z557,(R (R Z4041 u50 50) u114 114),Z557,Z557⟩,(R Z1370 u123 123),Z1958,Z2863⟩,⟨⟨Z746,Z4114,Z746,Z746⟩,Z1481,Z2264,Z3246⟩,⟨Z942,Z1583,(R (R Z2461 u44 44) u64 64),Z3420⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3817,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,Z1829,Z2783⟩,⟨⟨(R Z601 u5 5),Z4059,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,Z2005,Z2907⟩,⟨⟨(R Z787 u72 72),Z4141,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1512,(R (R Z2323 u110 110) u125 125),Z3299⟩,⟨Z990,Z1620,Z2594,Z3500⟩⟩,⟨⟨⟨Z450,Z3866,Z450,Z450⟩,(R Z1215 u72 72),Z1851,Z2812⟩,⟨⟨Z633,Z4076,Z633,Z633⟩,Z1411,Z2054,Z3096⟩,⟨⟨Z840,Z4157,Z840,Z840⟩,Z1533,(R u43 Z2383 43),Z3319⟩,⟨Z1035,Z1640,(R Z2646 u123 123),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3683,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),Z1730,Z2692⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,(R Z1317 u122 122),(R u6 Z1920 6),Z2844⟩,⟨⟨(R u71 Z714 71),Z4098,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R Z2167 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨Z913,Z1567,(R Z2429 u107 107),Z3380⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3756,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),Z1778,(R Z2747 u125 125)⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,(R Z1374 u123 123),(R u7 Z1977 7),(R Z2884 u64 64)⟩,⟨⟨Z755,Z4118,Z755,Z755⟩,Z1485,Z2268,(R (R Z3259 u123 123) u125 125)⟩,⟨Z951,Z1587,Z2471,Z3432⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3826,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1181,Z1835,Z2794⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,Z1393,Z2022,Z2911⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1517,(R Z2328 u125 125),Z3303⟩,⟨Z996,Z1625,(R (R Z2618 u49 49) u59 59),Z3563⟩⟩,⟨⟨⟨Z457,Z3875,Z457,Z457⟩,(R u121 Z1252 121),Z1880,Z2817⟩,⟨⟨(R u6 Z647 6),Z4081,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R Z2062 u72 72),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z856,Z4161,Z856,Z856⟩,Z1537,(R u43 Z2388 43),Z3327⟩,⟨Z1043,(R u65 Z1673 65),Z2654,Z3615⟩⟩⟩,⟨⟨⟨⟨Z187,Z3710,Z187,Z187⟩,(R u70 Z1099 70),(R (R Z1745 u66 66) u114 114),(R Z2696 u114 114)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4030,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1321 u122 122),(R u6 Z1925 6),Z2849⟩,⟨⟨(R u71 Z726 71),Z4105,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z926,Z1572,(R Z2434 u107 107),Z3386⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3760,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R (R Z1797 u67 67) u107 107),(R Z2752 u125 125)⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,Z1379,(R u71 Z1993 71),Z2890⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,Z1493,(R Z2272 u107 107),Z3291⟩,⟨Z976,(R Z1610 u64 64),(R Z2485 u110 110),Z3445⟩⟩,⟨⟨⟨Z421,Z3854,Z421,Z421⟩,Z1194,Z1840,(R Z2804 u114 114)⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1403,(R Z2034 u8 8),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),(R (R Z4149 u50 50) u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2333,Z3308⟩,⟨Z1001,Z1629,Z2627,Z3572⟩⟩,⟨⟨⟨Z466,Z3884,Z466,Z466⟩,(R u121 Z1260 121),Z1886,Z2829⟩,⟨⟨(R u6 Z653 6),Z4085,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R u121 Z2107 121),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z876,Z4165,Z876,Z876⟩,Z1541,(R u43 Z2393 43),Z3335⟩,⟨(R Z1053 u69 69),(R u65 Z1681 65),Z2664,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3719,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,Z1752,(R Z2723 u49 49)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R (R Z1345 u25 25) u59 59),(R u70 Z1944 70),Z2855⟩,⟨⟨(R u71 Z732 71),Z4109,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2260,(R u61 Z3226 61)⟩,⟨Z933,Z1578,Z2450,Z3412⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R Z1820 u44 44),Z2757⟩,⟨⟨Z577,Z4055,Z577,Z577⟩,Z1384,(R u71 Z2000 71),Z2900⟩,⟨⟨Z777,Z4137,Z777,Z777⟩,Z1508,Z2313,Z3295⟩,⟨Z980,Z1615,(R u121 Z2529 121),Z3472⟩⟩,⟨⟨⟨Z440,Z3861,Z440,Z440⟩,Z1202,Z1847,Z2808⟩,⟨⟨(R Z627 u69 69),Z4072,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1407,Z2045,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4153,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2342,Z3315⟩,⟨Z1009,Z1636,(R Z2641 u123 123),Z3578⟩⟩,⟨⟨⟨Z474,Z4016,Z474,Z474⟩,(R (R Z1291 u25 25) u58 58),Z1895,Z2835⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,Z2135,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R (R Z896 u66 66) u114 114),Z1552,Z2406,Z3351⟩,⟨(R u6 Z1060 6),Z1687,Z2678,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),Z1720,Z2683⟩,⟨⟨(R u43 Z493 43),Z4023,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1306,Z1905,Z2840⟩,⟨⟨(R u7 Z691 7),(R (R Z4095 u50 50) u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u61 Z1437 61),(R (R Z2164 u110 110) u122 122),(R u61 (R u57 Z3124 57) 61)⟩,⟨Z903,Z1564,Z2418,Z3375⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3742,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R Z1769 u3 3),Z2738⟩,⟨⟨Z560,Z4042,Z560,Z560⟩,(R Z1371 u123 123),(R u7 Z1965 7),(R Z2880 u64 64)⟩,⟨⟨Z749,Z4115,Z749,Z749⟩,Z1482,Z2265,Z3247⟩,⟨(R Z945 u67 67),Z1584,Z2466,Z3424⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3823,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1172,Z1830,Z2787⟩,⟨⟨(R Z602 u5 5),Z4060,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,Z2011,Z2908⟩,⟨⟨(R Z789 u72 72),Z4142,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1513,(R (R Z2325 u110 110) u125 125),Z3300⟩,⟨Z992,Z1621,Z2613,Z3505⟩⟩,⟨⟨⟨Z451,Z3867,Z451,Z451⟩,(R u121 Z1246 121),Z1852,Z2813⟩,⟨⟨(R u6 Z635 6),Z4077,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,(R Z2059 u72 72),Z3097⟩,⟨⟨Z845,Z4158,Z845,Z845⟩,Z1534,Z2384,Z3320⟩,⟨Z1037,(R u1 Z1644 1),Z2647,Z3610⟩⟩⟩,⟨⟨⟨⟨Z161,Z3689,Z161,Z161⟩,(R u70 Z1093 70),(R (R Z1742 u66 66) u114 114),Z2693⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,(R Z1318 u122 122),(R u6 Z1921 6),Z2845⟩,⟨⟨(R u71 Z720 71),Z4099,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,(R (R Z2168 u110 110) u122 122),Z3199⟩,⟨Z916,Z1569,(R Z2430 u107 107),Z3382⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3757,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1784,(R Z2748 u125 125)⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,Z1375,(R u7 Z1978 7),(R Z2885 u64 64)⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,Z1486,Z2269,(R (R Z3260 u123 123) u125 125)⟩,⟨Z954,Z1589,(R Z2482 u110 110),Z3437⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3828,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1190,Z1836,(R Z2800 u114 114)⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,Z1394,Z2023,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z795 1),Z4146,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2330,Z3304⟩,⟨Z998,Z1626,Z2621,Z3564⟩⟩,⟨⟨⟨Z459,Z3880,Z459,Z459⟩,(R u121 Z1255 121),Z1881,Z2819⟩,⟨⟨(R u6 Z648 6),Z4082,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R u121 Z2096 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4162,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1538,(R u43 Z2389 43),Z3328⟩,⟨Z1045,(R u65 Z1675 65),Z2655,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3713,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1746,(R Z2697 u114 114)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4031,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1322,(R u70 Z1935 70),Z2850⟩,⟨⟨(R u71 Z727 71),(R (R Z4106 u50 50) u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R Z3208 u110 110) u125 125)⟩,⟨Z928,Z1573,Z2435,Z3388⟩⟩,⟨⟨⟨Z368,Z3762,Z368,Z368⟩,(R u71 Z1150 71),(R (R Z1798 u67 67) u107 107),Z2753⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,Z1380,(R u71 Z1994 71),Z2894⟩,⟨⟨Z771,Z4132,Z771,Z771⟩,Z1494,(R Z2274 u107 107),Z3292⟩,⟨Z977,(R Z1612 u64 64),(R Z2487 u110 110),Z3446⟩⟩,⟨⟨⟨Z424,Z3858,Z424,Z424⟩,Z1196,Z1841,(R Z2805 u114 114)⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,Z1404,Z2038,Z3052⟩,⟨⟨(R u65 Z824 65),(R (R Z4150 u50 50) u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2335,Z3309⟩,⟨Z1002,Z1633,Z2630,Z3574⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3885,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1261 121),Z1889,Z2832⟩,⟨⟨(R u70 Z661 70),Z4086,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u121 Z2109 121),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z882,Z4166,Z882,Z882⟩,Z1543,(R u43 Z2394 43),Z3337⟩,⟨(R Z1054 u69 69),(R u65 Z1682 65),Z2665,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3721,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R u43 Z1754 43),Z2729⟩,⟨⟨(R Z550 u44 44),Z4035,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1346 u25 25) u59 59),(R u70 Z1947 70),Z2856⟩,⟨⟨Z735,Z4110,Z735,Z735⟩,(R Z1478 u125 125),Z2261,(R u61 Z3227 61)⟩,⟨Z935,Z1579,(R (R Z2456 u44 44) u64 64),Z3413⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3789,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u71 Z1156 71),(R Z1824 u44 44),(R Z2778 u50 50)⟩,⟨⟨Z578,(R (R Z4056 u50 50) u114 114),Z578,Z578⟩,Z1385,(R u71 Z2002 71),Z2902⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,Z1509,Z2315,Z3296⟩,⟨Z981,Z1616,(R u121 Z2531 121),Z3477⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3862,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1207,Z1848,Z2809⟩,⟨⟨(R Z628 u69 69),Z4073,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1408,Z2048,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z4154,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1529,Z2353,Z3316⟩,⟨(R Z1027 u5 5),Z1637,(R Z2642 u123 123),Z3591⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4017,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1292 u25 25) u58 58),(R Z1900 u69 69),Z2836⟩,⟨⟨(R u70 Z673 70),Z4090,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1426,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R (R Z897 u66 66) u114 114),Z1560,Z2410,Z3352⟩,⟨(R u6 Z1069 6),Z1693,Z2679,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),Z1721,Z2690⟩,⟨⟨(R Z495 u3 3),Z4024,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1307,(R u6 Z1909 6),Z2841⟩,⟨⟨(R u7 Z703 7),Z4096,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u61 Z1444 61),(R Z2165 u110 110),(R u61 Z3129 61)⟩,⟨Z907,Z1565,Z2422,Z3376⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3745,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),Z1773,Z2742⟩,⟨⟨Z561,Z4043,Z561,Z561⟩,(R Z1372 u123 123),(R u7 Z1967 7),(R Z2881 u64 64)⟩,⟨⟨Z751,(R (R Z4116 u50 50) u114 114),Z751,Z751⟩,Z1483,Z2266,Z3257⟩,⟨(R Z947 u67 67),Z1585,Z2467,Z3427⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3824,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,Z1832,Z2788⟩,⟨⟨(R Z604 u5 5),Z4061,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1391,Z2016,Z2909⟩,⟨⟨(R Z790 u72 72),Z4143,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1514,(R (R Z2326 u110 110) u125 125),Z3301⟩,⟨Z993,Z1622,(R (R Z2615 u49 49) u59 59),Z3512⟩⟩,⟨⟨⟨Z453,Z3868,Z453,Z453⟩,(R u121 Z1249 121),(R Z1875 u5 5),Z2814⟩,⟨⟨(R u6 Z638 6),Z4078,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,(R Z2060 u72 72),Z3098⟩,⟨⟨Z847,Z4159,Z847,Z847⟩,Z1535,Z2386,Z3321⟩,⟨Z1039,(R u1 Z1647 1),Z2652,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3707,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),(R (R Z1743 u66 66) u114 114),(R Z2694 u114 114)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4028,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1319 u122 122),(R u6 Z1923 6),Z2846⟩,⟨⟨(R u71 Z721 71),Z4100,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R (R Z2169 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R Z921 u3 3),Z1570,(R Z2431 u107 107),Z3384⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3758,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R (R Z1794 u67 67) u107 107),(R Z2750 u125 125)⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,Z1376,Z1979,Z2886⟩,⟨⟨(R Z760 u8 8),Z4120,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1488,(R Z2270 u107 107),(R Z3261 u125 125)⟩,⟨Z973,Z1595,(R Z2483 u110 110),Z3441⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3829,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1191,Z1837,(R Z2801 u114 114)⟩,⟨⟨Z613,Z4065,Z613,Z613⟩,Z1395,Z2025,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z798 1),(R (R Z4147 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2331,Z3305⟩,⟨Z999,Z1627,Z2624,Z3566⟩⟩,⟨⟨⟨Z460,Z3881,Z460,Z460⟩,(R u121 Z1257 121),Z1883,Z2823⟩,⟨⟨(R u6 Z650 6),(R (R Z4083 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u121 Z2098 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z872,Z4163,Z872,Z872⟩,Z1539,Z2390,Z3331⟩,⟨Z1048,(R u65 Z1676 65),Z2656,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3716,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R u43 Z1748 43),(R Z2699 u114 114)⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,Z1339,(R u70 Z1938 70),Z2853⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1475,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z929,Z1575,Z2437,Z3390⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1799,Z2755⟩,⟨⟨Z575,Z4051,Z575,Z575⟩,Z1381,(R u71 Z1997 71),Z2896⟩,⟨⟨Z772,(R (R Z4133 u50 50) u114 114),Z772,Z772⟩,Z1505,Z2276,Z3293⟩,⟨Z978,(R Z1613 u64 64),(R u121 Z2525 121),Z3469⟩⟩,⟨⟨⟨Z431,Z3859,Z431,Z431⟩,Z1198,Z1842,Z2806⟩,⟨⟨Z622,(R (R Z4070 u50 50) u114 114),Z622,Z622⟩,Z1405,Z2042,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),(R (R Z4151 u50 50) u114 114),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2340,Z3311⟩,⟨Z1003,Z1634,Z2633,Z3575⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3886,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1263,Z1890,Z2833⟩,⟨⟨(R u70 Z664 70),Z4087,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R Z2112 u107 107),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4167,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1544,(R u43 Z2395 43),Z3339⟩,⟨(R Z1055 u69 69),(R u65 Z1684 65),Z2666,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3722,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1113 7),(R u43 Z1757 43),Z2730⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R (R Z1348 u25 25) u59 59),(R u70 Z1950 70),Z2857⟩,⟨⟨Z739,Z4111,Z739,Z739⟩,(R Z1479 u125 125),Z2262,(R (R Z3236 u59 59) u64 64)⟩,⟨Z937,Z1581,(R (R Z2458 u44 44) u64 64),Z3415⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3803,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1827,Z2781⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,Z1386,(R u71 Z2003 71),Z2903⟩,⟨⟨Z784,Z4139,Z784,Z784⟩,Z1510,Z2317,Z3297⟩,⟨Z986,Z1617,(R u121 Z2532 121),Z3483⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3863,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1210 u72 72),Z1849,Z2810⟩,⟨⟨(R Z631 u69 69),Z4074,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1409,Z2049,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4155,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1530,Z2354,Z3317⟩,⟨Z1032,Z1638,(R Z2644 u123 123),Z3593⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4018,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1293 u25 25) u58 58),(R Z1901 u69 69),Z2837⟩,⟨⟨(R u70 Z676 70),Z4091,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1427,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u61 (R u57 Z3118 57) 61)⟩,⟨Z898,Z1561,Z2411,Z3353⟩,⟨(R u6 Z1071 6),Z1698,Z2680,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
