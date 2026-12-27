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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (lf 864788446912544936) (lf 16040730831) (lf 140754200363192)) (node (lf 100615985488019) (lf 136902151184565) (lf 15101288605) (lf 3482023)) (node (lf 53330676293661) (lf 69823350956079) (lf 1612349146650951718) (lf 3162439)) (node (lf 128105521160329) (lf 5302181955) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 1417373) (lf 131954818023496) (lf 1417373) (lf 1417373)) (lf 101716973740181) (lf 123709085573321) (lf 208915598770236)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 1826911) (lf 3293455)) (node (lf 12013887651) (lf 140200551833775) (lf 66528037642313) (lf 3408215)) (node (lf 1053944579064422562) (lf 128107668906183) (lf 132507192058063) (lf 102265856147496))) (node (node (node (lf 10403094675) (lf 139652607492186) (lf 10403094675) (lf 10403094675)) (lf 855785096552431766) (lf 14295916693) (lf 1153061708313116862)) (node (lf 837756402579759250) (lf 35738221977645) (lf 123710025195679) (lf 3178785)) (node (lf 56627600613411) (lf 141300197695649) (lf 1080992019110232232) (lf 3457383)) (node (lf 15906349229) (lf 129207314784459) (lf 13577312605488510992464) (lf 123157382692916))) (node (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 66524279119897) (lf 1008925627771322520) (lf 141304224686273)) (node (lf 1548445) (lf 139101174472877) (lf 123710025113761) (lf 3473719)) (node (lf 819750800968704162) (lf 14161633475) (lf 68727060930667) (lf 3473785)) (node (lf 12819226791) (lf 15906480331) (lf 9445818463007429755056) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 12550840499) (lf 14966972615) (lf 1040509)) (node (lf 100066162565266) (lf 136902151184553) (lf 16980336845) (lf 3178761)) (node (lf 864779649745649816) (lf 106115691405471) (lf 1071984270166999238) (lf 3375433)) (node (lf 102816082665643) (lf 113812943986883) (lf 69826572574823) (lf 116558433779736))) (node (node (node (lf 647215) (lf 1736788) (lf 647215) (lf 647215)) (lf 828761849185206420) (lf 1080987069898670284) (lf 16980484285)) (node (lf 1269787) (lf 105015911211163) (lf 53332690034719) (lf 3277077)) (node (lf 29140078338083) (lf 9371810785588751548574) (lf 136905372803303) (lf 3539287)) (node (lf 4094042157) (lf 128106595131529) (lf 140203773485287) (lf 1376296))) (node (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 31339772813353) (lf 972894631594852500) (lf 141304359002337)) (node (lf 2214830101) (lf 106115557187765) (lf 140202699612319) (lf 3309863)) (node (lf 56628540137507) (lf 9445602264933327044768) (lf 131407546245291) (lf 3342701)) (node (lf 3288719399) (lf 129207314768067) (lf 132507192107241) (lf 131953475846196))) (node (node (node (lf 117110136316053) (lf 138554169589866) (lf 117110136316053) (lf 117110136316053)) (lf 66524279021593) (lf 14967070931) (lf 9482770504547611443392)) (node (lf 12819112095) (lf 7084401006900703232156) (lf 15772475619) (lf 3277117)) (node (lf 22542605918217) (lf 46734412128323) (lf 139104396091627) (lf 3195259)) (node (lf 1450033) (lf 1679557) (lf 15168323762) (lf 139650191573046)))) (node (node (node (node (lf 145140366901257) (lf 131954281152576) (lf 145140366901257) (lf 145140366901257)) (lf 12282388643) (lf 1712209) (lf 1040491)) (node (lf 10330428900450345598984) (lf 9150449853405433594024) (lf 16980385949) (lf 3244301)) (node (lf 1335331) (lf 140200686117047) (lf 1071983720075411622) (lf 3342667)) (node (lf 129205167038635) (lf 113263121064130) (lf 69826438291535) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 138552693194836) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 14295916691) (lf 1720444884026638398)) (node (lf 102815008792731) (lf 855787295844155546) (lf 69825498701903) (lf 3375385)) (node (lf 99517145063587) (lf 11806208975238779568176) (lf 136904835915945) (lf 3375457)) (node (lf 11879686315) (lf 8560262138234951729288) (lf 140203773485231) (lf 138549740404776))) (node (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558553) (lf 22951804950) (lf 141304358969537)) (node (lf 10537361557) (lf 103916399665325) (lf 1144037465621381278) (lf 3244331)) (node (lf 127004935774371) (lf 5033730115) (lf 131407411765419) (lf 3441009)) (node (lf 7449600047) (lf 1679437) (lf 132507057856689) (lf 102266795671606))) (node (node (node (lf 954862087519273109) (lf 138555109113976) (lf 954862087519273109) (lf 954862087519273109)) (lf 136901614297269) (lf 14698569883) (lf 3195139)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 15772442787) (lf 3408193)) (node (lf 92919941079177) (lf 117111478853827) (lf 139104127639725) (lf 3441021)) (node (lf 62126769446957) (lf 5436465223) (lf 25233924152) (lf 119859250413626)))) (node (node (node (node (lf 13423018121) (lf 119860189937736) (lf 13423018121) (lf 13423018121)) (lf 6863008549520194945170) (lf 62128917192781) (lf 876603)) (node (lf 119307280490633) (lf 4228358203) (lf 1008926177527169180) (lf 3162383)) (node (lf 11476967587) (lf 105015911309471) (lf 62129454243881) (lf 3424597)) (node (lf 129205167022243) (lf 12101532530700077023300) (lf 140203907735787) (lf 138548666662936))) (node (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 1744981) (lf 140203773386943)) (node (lf 102815008776339) (lf 35738222026805) (lf 8523603999) (lf 3162395)) (node (lf 98967322140834) (lf 106115691421873) (lf 132506789159081) (lf 3514795)) (node (lf 12685025453) (lf 120410416455883) (lf 9372026984762365821102) (lf 105565196386356))) (node (node (node (lf 29139004497941) (lf 2064508) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542185) (lf 136904298930377) (lf 141304224751857)) (node (lf 12684894365) (lf 139100906021021) (lf 1585320401457250336) (lf 3506485)) (node (lf 100617059360931) (lf 15235326147) (lf 1071986469458493610) (lf 3375481)) (node (lf 16040468655) (lf 7315497029) (lf 9445818464107210014896) (lf 119858981978166))) (node (node (lf 3691241495) (lf 101717107875993) (lf 999919527894007962) (lf 3326211)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 1612349146718330950) (lf 3547567)) (node (lf 128104447402121) (lf 116561924391109) (lf 1135039063399415980) (lf 3473791)) (node (lf 106114751766697) (lf 7449862223) (lf 141303956185273) (lf 128655343566906))))) (node (node (node (node (node (lf 141841429446674) (lf 109964048269376) (lf 141841429446674) (lf 141841429446674)) (lf 1080961229026328744) (lf 13893198023) (lf 140754200232120)) (node (lf 86871620378770) (lf 101716973658265) (lf 14698586317) (lf 3514795)) (node (lf 53330676293657) (lf 69823350956063) (lf 131407277777123) (lf 3211591)) (node (lf 6789194545579406164104) (lf 6912794691) (lf 62129856929895) (lf 102264782405656))) (node (node (node (lf 1679517) (lf 138551887888456) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 132505178595529) (lf 17249050861)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 6510338139) (lf 3326223)) (node (lf 15235113123) (lf 140200551833759) (lf 66528037642281) (lf 3424599)) (node (lf 1417261) (lf 128106595147913) (lf 132507192058031) (lf 105564391079976))) (node (node (node (lf 12013707411) (lf 1835104) (lf 12013707411) (lf 12013707411)) (lf 855784546461073558) (lf 14564368581) (lf 140203706269886)) (node (lf 981871590655615122) (lf 35738221977629) (lf 140202833862863) (lf 3277089)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 1117020816129196200) (lf 3506535)) (node (lf 8707709976289488486564) (lf 120410416439491) (lf 13577312605488510992432) (lf 1474612))) (node (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 35737953443865) (lf 1117015867454554264) (lf 141304224555201)) (node (lf 1302559) (lf 139101174472861) (lf 15101272273) (lf 3506487)) (node (lf 1035923583082487970) (lf 15235375299) (lf 62129722712141) (lf 3506553)) (node (lf 16040452263) (lf 14027432133) (lf 1859795) (lf 131953610063926)))) (node (node (node (node (lf 13020446866) (lf 1572928) (lf 13020446866) (lf 13020446866)) (lf 12148170915) (lf 16040714439) (lf 1024107)) (node (lf 1253401) (lf 136902151184537) (lf 16980336797) (lf 3227913)) (node (lf 1008894837821505688) (lf 140200686117051) (lf 1071984270166999206) (lf 3457353)) (node (lf 129204361732267) (lf 127007083520195) (lf 62129856897071) (lf 119856968712216))) (node (node (node (lf 148439304618014) (lf 126458065109076) (lf 148439304618014) (lf 148439304618014)) (lf 846776247694688404) (lf 1080987069898653896) (lf 140754468831420)) (node (lf 10404224882845128286226) (lf 102816351084699) (lf 6510338127) (lf 3326229)) (node (lf 29140078370853) (lf 9371810785588483047582) (lf 132506789404873) (lf 3391835)) (node (lf 7315267629) (lf 8560262142083443769540) (lf 131407411994831) (lf 126455112319016))) (node (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (lf 31339772813337) (lf 6375923735) (lf 141304359002305)) (node (lf 4093911069) (lf 106115557187757) (lf 1144037465621479630) (lf 3424553)) (node (lf 56628540203047) (lf 9445602263833815416992) (lf 130307900334251) (lf 3285391)) (node (lf 4228259887) (lf 981897982156300482) (lf 132507192107185) (lf 136351522422836))) (node (node (node (lf 117110136348821) (lf 139653681234026) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 14967070923) (lf 9482761497348356702400)) (node (lf 14966595743) (lf 9298023808194401697964) (lf 15504007363) (lf 3309885)) (node (lf 89464347826477860678582308) (lf 46734412161093) (lf 132507057873101) (lf 3219847)) (node (lf 62125695688745) (lf 1941709) (lf 2039929) (lf 105565599039546)))) (node (node (node (node (lf 145140367032329) (lf 136352327729216) (lf 145140367032329) (lf 145140367032329)) (lf 12282388627) (lf 53331750412361) (lf 1040475)) (node (lf 119307817394327) (lf 9150449853405433495704) (lf 16980287693) (lf 3260685)) (node (lf 2617548835) (lf 140200686117039) (lf 1908841) (lf 3342673)) (node (lf 102816082649251) (lf 126457663250626) (lf 69826438291503) (lf 128653061865496))) (node (node (node (lf 13825851550) (lf 139652204838996) (lf 13825851550) (lf 13825851550)) (lf 1396149973103861798) (lf 14698569923) (lf 141304358887647)) (node (lf 120407194837147) (lf 846779546229620890) (lf 69825498701855) (lf 3424537)) (node (lf 99517413499043) (lf 11806208975238779568160) (lf 128108608430249) (lf 3408225)) (node (lf 11611234469) (lf 8560262142083443769480) (lf 140203773452495) (lf 139649252048936))) (node (node (node (lf 1220629) (lf 1917034) (lf 1220629) (lf 1220629)) (lf 66524816023607) (lf 188022797156374) (lf 141304358904033)) (node (lf 12684861595) (lf 103916399665309) (lf 1843297) (lf 3375413)) (node (lf 100617059377319) (lf 13356277955) (lf 129207851638955) (lf 3457393)) (node (lf 11879702699) (lf 5436448843) (lf 141303419314385) (lf 105565330604086))) (node (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 14698504347) (lf 3219847)) (node (lf 12819095703) (lf 9298023808193998979228) (lf 1053968771877191842) (lf 3440961)) (node (lf 128104447402149) (lf 117111747322053) (lf 139104396091597) (lf 3359103)) (node (lf 62126769446953) (lf 6376005711) (lf 206716307046456) (lf 123157785346106)))) (node (node (node (node (lf 13423149193) (lf 1638472) (lf 13423149193) (lf 13423149193)) (lf 1482805) (lf 62128917192777) (lf 745531)) (node (lf 101715631349897) (lf 11584834534455803985946) (lf 1135030266031145116) (lf 3211535)) (node (lf 15235063971) (lf 140200551866551) (lf 66527500755017) (lf 3473749)) (node (lf 837765199746654370) (lf 12101532530700077023240) (lf 132507192090831) (lf 139648178307096))) (node (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 855785096552530086) (lf 22817710148) (lf 140754603065566)) (node (lf 120407194820755) (lf 35738222026797) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 98967590600869) (lf 106115691389105) (lf 136904835670185) (lf 3359079)) (node (lf 15906250925) (lf 129206509478091) (lf 9372026984762097385646) (lf 109963242962996))) (node (node (node (lf 46732801155093) (lf 2080894) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542169) (lf 136904298930329) (lf 141304224751841)) (node (lf 1319069) (lf 106115557138605) (lf 193520556818464) (lf 3359031)) (node (lf 127005338427555) (lf 13624729795) (lf 1062978719843958954) (lf 3408249)) (node (lf 11745452199) (lf 14027432139) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (lf 10256632915856673923090) (lf 136901614297257) (lf 15101288661) (lf 3350935)) (node (lf 1318945) (lf 35738356211759) (lf 1612349146718330918) (lf 3178821)) (node (lf 101716168319113) (lf 1630279) (lf 1080994218401956012) (lf 3506559)) (node (lf 132503030833321) (lf 14027448523) (lf 141303956054201) (lf 131953878499386))))) (node (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 1080969475564880044) (lf 14966972619) (lf 136904768684216)) (node (lf 100065759912082) (lf 136901614280873) (lf 16980336853) (lf 3547567)) (node (lf 10625612834976808796184) (lf 106115691405495) (lf 131407277777095) (lf 3227975)) (node (lf 1400875) (lf 6912860231) (lf 69826572574827) (lf 105563317338136))) (node (node (node (lf 1679533) (lf 119860995244116) (lf 1679533) (lf 1679533)) (lf 846777897163571364) (lf 132505178579145) (lf 141304224653501)) (node (lf 7969822190145161576584) (lf 105015911276715) (lf 53332690034767) (lf 3522835)) (node (lf 8338730055520019054755) (lf 7084410014100092207262) (lf 62129453998121) (lf 3473751)) (node (lf 3288703019) (lf 128107132035269) (lf 140203907735759) (lf 109962437656616))) (node (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 14564368533) (lf 141304359002361)) (node (lf 981886983818403986) (lf 68723839311925) (lf 140202833862815) (lf 3227941)) (node (lf 56628540153895) (lf 9445602264933595545760) (lf 1117024664621220008) (lf 3539303)) (node (lf 1433647) (lf 129206509461699) (lf 13577312605488242360368) (lf 126455917625396))) (node (node (node (lf 117110136283283) (lf 131957099724906) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023593) (lf 1794139) (lf 141303956250817)) (node (lf 2214846487) (lf 139100905971885) (lf 141302345441441) (lf 3522871)) (node (lf 1035927981531652258) (lf 8338874188302428700867) (lf 62129722712109) (lf 3539321)) (node (lf 16040583343) (lf 1712333) (lf 1859763) (lf 136351656640566)))) (node (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 16040845519) (lf 1024091)) (node (lf 18143619768341) (lf 136901614182553) (lf 16980386005) (lf 3178765)) (node (lf 1008911880453079196) (lf 106115691372719) (lf 1044962122311188646) (lf 3490121)) (node (lf 102815948431523) (lf 127007486189767) (lf 69826438324327) (lf 123155503644696))) (node (node (node (lf 1433759) (lf 128657088397396) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 14698586323) (lf 2089087)) (node (lf 10404368998033204142098) (lf 855787295844221098) (lf 8523620447) (lf 3277079)) (node (lf 1315075283132653602) (lf 1581121) (lf 132506789404841) (lf 3318163)) (node (lf 4094009381) (lf 7969930299079227113608) (lf 131407411994799) (lf 128654135607336))) (node (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 66524279136309) (lf 22952001606) (lf 141304358969585)) (node (lf 4093878293) (lf 106115557187741) (lf 1008928926708908190) (lf 3457321)) (node (lf 10847144907794660253730) (lf 1597507) (lf 131407411962059) (lf 3309935)) (node (lf 4228243495) (lf 1053955576194228418) (lf 141303419363561) (lf 138550545711156))) (node (node (node (lf 954848893111279762) (lf 138554572243056) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107974313) (lf 14967070875) (lf 3162371)) (node (lf 10671579287) (lf 9298023808194401697948) (lf 15504007331) (lf 3350935)) (node (lf 89464347826477860678582280) (lf 1459208065542299714) (lf 132507057873069) (lf 3391869)) (node (lf 62126769446959) (lf 1695823) (lf 25233924200) (lf 109963645616186)))) (node (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 62128917192783) (lf 1040443)) (node (lf 101715094462601) (lf 9150449853405299277976) (lf 16980287645) (lf 3293453)) (node (lf 2885984291) (lf 140200686117023) (lf 66528037642343) (lf 3375445)) (node (lf 129204361715875) (lf 1646665) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 1396149973103861782) (lf 14698569875) (lf 141304358887615)) (node (lf 102814874558611) (lf 855786745484361882) (lf 6376087631) (lf 3490073)) (node (lf 99517413531813) (lf 11806208975238511067168) (lf 136905372803273) (lf 3440993)) (node (lf 12684992683) (lf 8560262142083443753096) (lf 140203773452463) (lf 100067638165556))) (node (node (node (lf 29138736029715) (lf 1966192) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136297) (lf 136903762026697) (lf 141304358904001)) (node (lf 1286299) (lf 139100906021045) (lf 53332689952801) (lf 3391797)) (node (lf 127005338443943) (lf 13624713411) (lf 1071986469458690250) (lf 3482023)) (node (lf 11879702695) (lf 5436448837) (lf 141303419314353) (lf 109963377180726))) (node (node (node (lf 3691192343) (lf 139654889193596) (lf 3691192343) (lf 3691192343)) (lf 106115288719513) (lf 122610245066907) (lf 3227907)) (node (lf 14966579351) (lf 1564735) (lf 1892455) (lf 3506497)) (node (lf 101716168335497) (lf 112163609419970) (lf 139104396091565) (lf 3383707)) (node (lf 132503030849709) (lf 6375989319) (lf 206716307046456) (lf 1523770)))) (node (node (node (node (lf 630829) (lf 126457259802696) (lf 630829) (lf 630829)) (lf 1387141674337476644) (lf 12396716465226540220488) (lf 13946306041454304903226)) (node (lf 6789122479188201341064) (lf 105016045559979) (lf 1135030266031079580) (lf 3244303)) (node (lf 11476983971) (lf 140200551866543) (lf 66527500754985) (lf 3490133)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 132507192090799) (lf 98967321215016))) (node (node (node (lf 1234000593027235859) (lf 131956025983066) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552530070) (lf 22817710100) (lf 140754603065534)) (node (lf 120409073901723) (lf 68723839311931) (lf 123710025195727) (lf 3244315)) (node (lf 1368103) (lf 106115557171377) (lf 1117024664621465800) (lf 3408231)) (node (lf 12684992677) (lf 120410282221763) (lf 1974385) (lf 116560312827956))) (node (node (node (lf 46732801187861) (lf 128658296356966) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023605) (lf 136903761928345) (lf 141304224751809)) (node (lf 12684861589) (lf 106115557138589) (lf 1585320401457250336) (lf 3408183)) (node (lf 127005875298467) (lf 14161600707) (lf 1071985919098699946) (lf 3424633)) (node (lf 12819226795) (lf 13758980293) (lf 9445818464107209818288) (lf 1490998))) (node (node (lf 100615582834835) (lf 136901614297241) (lf 15101288653) (lf 3416479)) (node (lf 53330676293663) (lf 35738356211743) (lf 1612345848116068390) (lf 3195205)) (node (lf 128105521160357) (lf 56630151028807) (lf 1135037413930401964) (lf 92369177608216)) (node (lf 132504104607917) (lf 14027448519) (lf 136904835801273) (lf 136351925076026))))) (node (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 16040714443) (lf 1153058409375531192)) (node (lf 100066162573463) (lf 136901614280857) (lf 14698586269) (lf 3383707)) (node (lf 106113677893785) (lf 106115691405487) (lf 131407277777063) (lf 3342663)) (node (lf 10994736874783114616866) (lf 12027736546106405347394) (lf 62129856929839) (lf 109961363914776))) (node (node (node (lf 13691617436) (lf 123159530176596) (lf 13691617436) (lf 13691617436)) (lf 846777897163571348) (lf 1008921229322191048) (lf 17249050813)) (node (lf 7969822190145161560200) (lf 105015911276699) (lf 69825498701915) (lf 3195157)) (node (lf 1351717) (lf 9371810785588751548590) (lf 66527500509225) (lf 3490135)) (node (lf 3288703013) (lf 128107668906181) (lf 140203907735727) (lf 123156577386536))) (node (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 35737953558581) (lf 14295802005) (lf 141304359002353)) (node (lf 1946378261) (lf 95509714816837451367415836) (lf 140202699612367) (lf 3211559)) (node (lf 56628003266595) (lf 9445602264933595480224) (lf 1925227) (lf 3309933)) (node (lf 3288719403) (lf 129207314800843) (lf 13577312604388730732592) (lf 128654940913716))) (node (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023577) (lf 1558297154224209946) (lf 9482770506746634698944)) (node (lf 10805829787) (lf 139100905971869) (lf 9445746397715736690848) (lf 3391803)) (node (lf 1384489) (lf 1613893) (lf 13429788191944845393964) (lf 3187075)) (node (lf 8781505959783715651750) (lf 15906513101) (lf 1728691) (lf 138550679928886)))) (node (node (node (node (lf 40134926082057) (lf 128655746220096) (lf 40134926082057) (lf 40134926082057)) (lf 12550856883) (lf 8781650092566125297862) (lf 1024059)) (node (lf 10330428900450345598996) (lf 7084382990303170461848) (lf 16980385997) (lf 3195149)) (node (lf 1008911880453062808) (lf 106115691372703) (lf 1071984270166769830) (lf 3195211)) (node (lf 129204227498147) (lf 127007486173379) (lf 61030076833839) (lf 1245208))) (node (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 14295916739) (lf 8523604031)) (node (lf 10404369013426501156891) (lf 855787295844221082) (lf 6510338079) (lf 3326231)) (node (lf 95119098552483) (lf 35738356162593) (lf 136904835915977) (lf 3342687)) (node (lf 7315234853) (lf 8560226109437932765320) (lf 140203773485263) (lf 131952670539816))) (node (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 35737953558569) (lf 22952001558) (lf 141304358969569)) (node (lf 10805813403) (lf 139101174472891) (lf 1144037465621479582) (lf 3522857)) (node (lf 100616656707747) (lf 4765294659) (lf 131407411962027) (lf 3375473)) (node (lf 7449468967) (lf 1053962173263995074) (lf 141303419347177) (lf 139650057355316))) (node (node (node (lf 954862087519248530) (lf 139654083887216) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107974297) (lf 14698569931) (lf 3187075)) (node (lf 12819095707) (lf 9298023808194401632412) (lf 15772442819) (lf 3375425)) (node (lf 89464347826477860678565896) (lf 112713432342723) (lf 139104127639757) (lf 3416479)) (node (lf 35737416605737) (lf 5436465227) (lf 206716307046456) (lf 116560715481146)))) (node (node (node (node (lf 11275534473) (lf 139650862661696) (lf 11275534473) (lf 11275534473)) (lf 12550824083) (lf 62127843418185) (lf 876635)) (node (lf 119309428007063) (lf 1531963) (lf 1135030266031145164) (lf 3326221)) (node (lf 11208532131) (lf 105015911309487) (lf 62129454243913) (lf 3391829)) (node (lf 129205167055019) (lf 44535120453701) (lf 132507192090855) (lf 136349643374616))) (node (node (node (lf 1543675923) (lf 1785946) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 981901281160872082) (lf 141304358756543)) (node (lf 120409073885339) (lf 1548349) (lf 8523604059) (lf 3522841)) (node (lf 94569275629730) (lf 11806208974138999439392) (lf 136905372803241) (lf 3490145)) (node (lf 15906218155) (lf 12175328513094859710530) (lf 8855513644349823500462) (lf 102266661453876))) (node (node (node (lf 46732801122323) (lf 2031736) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136281) (lf 119311307448473) (lf 141304358772929)) (node (lf 10805813397) (lf 139100906021037) (lf 193520556818512) (lf 3424565)) (node (lf 127005875314855) (lf 14161584323) (lf 1071986469458690218) (lf 3252619)) (node (lf 12819243183) (lf 7315529805) (lf 9445818464107210014928) (lf 116560447045686))) (node (node (lf 3691175955) (lf 136902151184567) (lf 122610245001371) (lf 3260675)) (node (lf 14966841503) (lf 35738356244535) (lf 61029808136231) (lf 3522881)) (node (lf 128105521160359) (lf 116561924366530) (lf 1135039063399416012) (lf 3441023)) (node (lf 132504104607919) (lf 7449731143) (lf 141303956185305) (lf 126456320278586)))) (node (node (node (node (lf 147339658756124) (lf 128656283091016) (lf 147339658756124) (lf 147339658756124)) (lf 1387141674337476628) (lf 114912858317001) (lf 2072701)) (node (lf 7969714099905612644488) (lf 105016045559963) (lf 1135030265628426396) (lf 3260687)) (node (lf 12013854883) (lf 140200551866527) (lf 57731273269289) (lf 3359063)) (node (lf 1053944579064430763) (lf 119311039013063) (lf 140203907735783) (lf 100066832859176))) (node (node (node (lf 10134659219) (lf 138553095848026) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 186922681532436) (lf 140754602934462)) (node (lf 120409073868947) (lf 33539064504365) (lf 140202833862875) (lf 3277083)) (node (lf 30239321546787) (lf 106115557171361) (lf 1117024664621465768) (lf 3424615)) (node (lf 15906218149) (lf 129206375243971) (lf 62129856913489) (lf 119858847760436))) (node (node (node (lf 10182836931263069331474) (lf 131956831289446) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 66524279119913) (lf 1117015867454554312) (lf 141304224686305)) (node (lf 1286293) (lf 139101174472885) (lf 193520556703776) (lf 3424567)) (node (lf 127005875364007) (lf 15235342531) (lf 1941613) (lf 3449251)) (node (lf 16040452267) (lf 1679563) (lf 9445818464106941382832) (lf 126456051843126))) (node (node (lf 100615985504407) (lf 106115288703145) (lf 16980386011) (lf 3449251)) (node (lf 35736342732825) (lf 69823350956087) (lf 13208364209916567142438) (lf 3342661)) (node (lf 128104447385737) (lf 6912811079) (lf 1135039063399170220) (lf 98966247473176)) (node (lf 132504104607913) (lf 14966989007) (lf 140754200363224) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215c428851510a9 0x93412987b890ef 0x1f4c12e87b490f3 0x914112887b90f2) (w 0x20ac28a882e90fb 0x1f4c132879e90ff 0x220e12e87d29103 0x1122442c5150bd9)) (q (w 0x55c286488780d2 0x222e28a85ee9113 0x22361ac83550aa9 0x1a6a447c69b0055) (w 0xc01586710ed6 0x224e0a4814b1123 0x222244ac3c306c9 0xb2415748898bca))) (q (q (w 0x15bc01342c98412 0x1d642f648978ae2 0x1dd436d48998d0e 0x227611987591137) (w 0x227e27783c90ab5 0x13ea336c66d0005 0x19cc34748a18b06 0x1a3e34d8673803e)) (q (w 0x16c434dc5af0065 0x2296322863e9147 0x15740e083e1004d 0x85c00548a78aae) (w 0x9a455c2151153 0x225a456c2d905ae 0x122401348af85b2 0x22ce219800a9163)))) (q (q (q (w 0x1a1c38a48b5886a 0x22e627485e8916f 0x22ee33e86d5043d 0x132445ec4c70065) (w 0x1524319862a917f 0x22de45b871e9183 0x8d2461c1450465 0x43c07c48c580ea)) (q (w 0x2326029843c918f 0x1d02465c8b508f1 0x233637087418eaa 0x233e3c6805b0f81) (w 0x234603c80771125 0x18ea469c76f0eb5 0x235e2d288d58c8e 0x236618f831d0065))) (q (q (w 0xad246dc1890561 0x2a46ec8b50326 0x18ea46fc3c90332 0x79401948e18c9a) (w 0x544298850c91c7 0x239e0cc855c91cb 0x23a62da840b0065 0x9a471c40b11c5)) (q (w 0x116c30148eb85b6 0x9c411f48ed8c9e 0x234c36a48ef840e 0x12d41c2844c91a7) (w 0x1c163ab8704896b 0x23c614086650c01 0x23ce391875f0eed 0xe1422683f909f1))))) (q (q (q (q (w 0x1c36341870c91eb 0x180247bc2770c05 0x1dd43b948f984ee 0x23ee14286048ee7) (w 0x1b6247ec76f0e2d 0x1a0c38e46d98e72 0x23fe17080268d07 0x17c2480c5a70065)) (q (w 0x1c5c33ec67d0eb6 0x24161e484789207 0x19f610e867d0da9 0x8f2483c1ff0695) (w 0x1db2484c20704d6 0xa24300476d8ede 0xf1c23c490b8a62 0x1a0634086cc921b))) (q (q (w 0x1b3610382710479 0xaba487c20f0479 0xb3c157491185aa 0x1dac35d4913841e) (w 0x1d743af86f28d77 0x1ae63b386b8922b 0x1bba48bc67f0eb9 0x1ad2377c6db0eea)) (q (w 0x15d401346b58e72 0x1b563b786d49233 0x9c430146f18de2 0x247629485fe9237) (w 0xca33fc67f0e69 0x1dcc398491f83c2 0x248e2d9863a9243 0x2496107831b055d)))) (q (q (q (w 0x2422487c305121d 0x15cc48c49098622 0x1b2e3af86ca9233 0xad2367c6850d9d) (w 0x1dbc3994927817e 0x2fc23c47178e2e 0x24a62f285568e67 0x1c2639d87750e11)) (q (w 0x19ee015867b0d45 0x241a351c573004d 0xdfc27c490784fe 0x1a8a496c5151257) (w 0x1c7a351c2e705ca 0x1d7c391492f8eea 0x23ce479844c8e47 0x1132498c59911c1))) (q (q (w 0x1802499c6870e3e 0xa1c3014935850e 0x24e647e875a926f 0x128c26d493b8bea) (w 0x1c2e3aa870a927b 0x17c249fc2530be1 0x36c48c494184ba 0x25162d980329287)) (q (w 0x18fa4a3c38d0a11 0x122c45849498622 0x252e31582e11163 0x25364a585751161) (w 0x1ea24a7c5a30bbd 0x149642a881b0a4a 0x15f24a8c3e906ed 0x15f61f580270922)))))) (q (q (q (q (q (w 0x18ec31f831511c5 0x25561ef83ca92a7 0x255e2d1815b0a15 0x2462171c2e311fd) (w 0xbaa47fc62b092a 0xdda175c2ed0042 0x1d32176c35507ba 0xac2ca86a10e5a)) (q (w 0x1d3602d821e8b2b 0x1a0e3b186830879 0x19b24acc37f0899 0x16c21e466d8cde) (w 0x256e13085f08cdf 0x1422346c68d003d 0xae410e495d8a66 0x226439d495f84ba))) (q (q (w 0x3f417e83349133 0x258e03a823692c3 0x25960d681a7066d 0x404347c68f0055) (w 0x19c63b5867092cf 0x23a363c0030d8e 0x1ac202cc0ff00b2 0x8d207fc6db0eea)) (q (w 0x13e2358c07505ee 0x1a1437b46db8b1a 0x1bde323862a8d0b 0x14424b4c3cd08f1) (w 0xa14300496b82ba 0x25be1bd83ae92db 0x135a369c92f0da5 0x7cc2e149718946)))) (q (q (q (w 0x1b4e369821e92e7 0x25d6343871f089d 0x1d624bbc075089d 0x1cc426d4979925e) (w 0x40c227871f0d0e 0x7cc0b6468780ea 0x19fe33f875c8e3f 0x99c08185f109b6)) (q (w 0x1400384f28ebb 0x1c9c39c86e292f7 0x25fe06484da92fb 0x17ca4c0c4e90aa9) (w 0x10f2341c05b0d06 0x1d7c39f49039206 0x1b7e3af86de8e7f 0x13ea4c1c41b09ad))) (q (q (w 0x19fc2f64985828a 0x26264bd85e8930f 0x262e14880690525 0x18f24c6c0650455) (w 0xbd431e498f8b02 0x14844c389829323 0x264e2c184f8930f 0x1d3a4cac209055d)) (q (w 0x24bc398474f8eea 0x227c15584788e63 0x25a23bac5e70792 0x1cda4b4c007017e) (w 0x192c4a447378e72 0x19fe33f85f4932f 0x136a4ccc10309b6 0x1a7401549219242))))) (q (q (q (q (w 0x8d446882328d3b 0x1400484369337 0xbfc4be8234886f 0x267603a825112ee) (w 0x1b6638e86d9043d 0x10ea38ec20d0bd1 0x1d4a4cfc5ed1272 0xdec22647538eaa)) (q (w 0x268610c85e88eab 0x13e44d1c7410e49 0x269e1bf89a5889a 0x167e323859f0c75) (w 0x1b924d4c5530569 0x154c23c46e58df2 0x26ae32886028aa7 0x17a2359c75f0d65))) (q (q (w 0x16a431d49ad841e 0x1c663af8718935f 0x17a24d8c20f0485 0x191431d49b388de) (w 0x26de046843c936b 0x294053803f0111 0x26ee4d1844c9373 0x1ec34f874b0d59)) (q (w 0xc2c33546ad8056 0x24624dec6430c76 0xd541e649bf81ba 0x1a663b386989383) (w 0xca4e1c3e50bb9 0xc8401949c58626 0x2726191863e938f 0x18fc4e5c3150065)))) (q (q (q (w 0x169c18e863c939b 0x27461cb84d6939f 0x8ca4b6c53712d9 0x275612789d385ee) (w 0x1b24ebc3e7084d 0x2766114822501ba 0xba24edc64d0bfd 0xed24eec023004a)) (q (w 0x9a0bdc17d02f6 0x9a4efc48f0922 0x8724f0c4950926 0xc6447149e391a6) (w 0xca4016832693cb 0x8c010857a864f 0x15ee0ab823a8653 0x2622380c7670e01))) (q (q (w 0x942bc404f809e 0x1a6434445778aee 0x34c45345798056 0x1d623b3c2b5055a) (w 0x1d3c39d497592ea 0x33c085473b8b82 0x1034019474f81ce 0x279e0cc82ac9313)) (q (w 0x42a4f4c14909f5 0x1d43c449eb81d6 0x5422e80a493db 0x104068806e93df) (w 0x14ec22e860693e3 0x27ce167862a8c0f 0x8ca37ec76b0df9 0xab20e5c1cb0392))))))) (q (q (q (q (q (q (w 0x19c400149299252 0x27d606d80268ce3 0xd224fbc76d0e41 0xf9c2ef49f981d6) (w 0x2e400543e78bb2 0x7c396869493f7 0x27f61ad83908d2b 0x73e0e881cf0465)) (q (w 0x6720e8c4f70465 0x1a6401549ff836e 0x28060c882ac8d33 0x280e2b5856d004d) (w 0x18aa502c191004d 0x166c01949439286 0x3c41574a078b3a 0x282e06a82ae9413))) (q (q (w 0x1b5a506c0cf0689 0x92c46246d78ebe 0x283e1e3840e8ebf 0xf1c27485ab0aa9) (w 0x176420085e09423 0x10341ff85de9427 0x250e4a1834a942b 0x38424f802505e5)) (q (w 0x40c12d8332942f 0x286e107857a9433 0x6720d8c1b10409 0x2702102c131026a) (w 0x19744f949c187ba 0x239627688e4943b 0x24424abc4ed12ad 0xa344f749118412)))) (q (q (q (w 0x181e146860693df 0x162496c5831259 0x19844a6405984b6 0x25a621a8968929b) (w 0x13a341c2610d05 0x13c4473404d809a 0x19d633a8002809f 0xa33bc6770005)) (q (w 0x1a4c00f40038cf2 0x1a46348801e8cf3 0xaa00fc697003d 0x1a8401546938d3e) (w 0xf6352803c8057 0x1c9a30ec7690c39 0x1be435b46978e72 0xf637c803c8d3f))) (q (q (w 0x1caa350c76f0dcd 0x1dac35346a58ede 0x1ade3b5870e8d4f 0x1a2a30ec76b0c39) (w 0x1d5c362468b8eae 0x19d63ab86748d8b 0x19e233bc74b0ced 0x1d2c34946798e96)) (q (w 0xae396802a8d27 0x1aba355c6ed0d55 0x1bb400146af8dda 0x7e376801e8007) (w 0x244a0d8c1d30361 0x25dc00846e7860a 0x1bb6127814502da 0x8cc37cc6ef0661))))) (q (q (q (q (w 0x1c3e17b824f028a 0xcda393c2130015 0x1572395c10304c6 0xd92396c555036e) (w 0x93c19847398792 0x6f409b474b85ee 0x1943abc229044e 0x17a23b4c005041a)) (q (w 0xca3b5c20d0862 0x1584429476f83b6 0x98c12787808ac3 0x1e7c128877c91cf) (w 0x82c09b491391ce 0x215a50fc227045a 0x13ac2844a218a46 0x289607a80889447))) (q (q (w 0x17a2513c0f50105 0x2002514c42f09de 0x1552515c60f0c12 0x132a516c5cd0b9e) (w 0x17a2265c4cf005e 0x1342267c4f10416 0x3c1cd4a2f805a 0x158442a4a318836)) (q (w 0x28ce275800a8ac3 0x10241c94a3589da 0x21e07a8086946f 0x1fe251cc4ed0015) (w 0x142251dc60f0c16 0x1cb40cd4a3d8a56 0xc42028a3f8aba 0x290e50185549483)))) (q (q (q (w 0x29160cc8a030aad 0x1df2523c15b0a21 0x1e02524c25704aa 0x2926524879f04d2) (w 0x113c3c980750fc1 0x10543474a4b8c16 0x6643b34a4d8832 0xffc20483b28ecf)) (q (w 0x29460c58558949f 0x294e42784a31081 0x294c25684b71069 0x1e74126879e896f) (w 0x95412f87b48f3f 0x97c3dc479f8f3e 0x9743ce4a538f46 0xeda3ceca5304ca))) (q (q (w 0x1b040824a538d6e 0x20dc251884294ab 0x1b0e33c86c294af 0x29661ef83e906c9) (w 0x180252dc21102c5 0xc37f4a5d84fa 0x7cc387400386da 0x297e29785fe8e1f)) (q (w 0xeaa530c27d0c05 0x25dc3f14a6388ae 0x7cc12c833094cb 0x1cc6398898294cf) (w 0x1bfa534c0e10931 0x1aae1b6805f0d56 0x1bea499c9330eb1 0x4ac10e47018e02)))))) (q (q (q (q (q (w 0xcc215fc2bf0257 0x7c3a44a6b83e6 0x18ac24a88968e93 0x97e12f82be94db) (w 0x18aa15fc5970a11 0x3ac1a34a6f912e 0x29ce30a885a94e3 0x1af4096c6c50259)) (q (w 0x3f419946bd815a 0x63c2ab46c58572 0x1bc410f4a7589e2 0x1c6a378c05b1432) (w 0x7ac526471b8ea6 0x297a0f5c5c30b82 0x9dc3c04a5f88ba 0x15c21f4a778516))) (q (q (w 0xda61b4843a94f3 0x19d453dc0571205 0x1a6434e868d06d2 0x29f62f8875b11fa) (w 0x10f2393c2110e4d 0xae437846d98db2 0x122c44b894a94ff 0x2a0e08e819a9503)) (q (w 0x19c2542c4ad089d 0x1a64447868d06d2 0x2a261fb844c950f 0x113a545c0570879) (w 0x1dbc2ab403b8076 0xde01b844e8edf 0x1b0608286990d81 0x295634c80c914a9)))) (q (q (q (w 0x2a3626d808d089d 0x14740a2889d0bdd 0x2a3e05d800a913b 0x2a548c15f0a21) (w 0x16b40194a938792 0x2a5e27885e8952b 0x158c2e04a998422 0xae450c4417882e)) (q (w 0x41420c86c29433 0x41626d84d701ca 0x84e21a82130bd1 0x1b0e1a9839d06e9) (w 0x1f9a54dc65d1015 0x10c40054a9d846a 0x299e15c8a66953f 0x29fa550c6230aa9))) (q (q (w 0x16244284aa384b6 0xf642e04aa590aa 0x2a423c4aa78832 0xd541ee83749553) (w 0x5060a084fa87bb 0x98e13181030669 0x1c8c38c89b7089d 0x1c4e00f8712936f)) (q (w 0x29bc555c2e113bd 0xe661b58398955b 0x1d32556c4911559 0x234c10f474d84b6) (w 0x256e02d895b11a7 0x18aa557c1fd0bb9 0x179451f4ab19232 0x8d40e68236947f))))) (q (q (q (q (w 0x2ace138823a846f 0xab215fc4e9057d 0xc640414ab58636 0x9c4477823b007e) (w 0x8dc17e8698956f 0x148c2e24ab9846a 0x7744ff4abb83e6 0xad24ffc9950566)) (q (w 0x1b7255ec2af036a 0xd4c1c948bb9176 0xb941738026957f 0xe0c1c288909583) (w 0xd741fe83929123 0x1c26384839a87fb 0x432561c069044d 0x22dc3374ac581d6))) (q (q (w 0x14ec30248b792ee 0xc2c328863e958f 0x2b2e29783909593 0x136a566c50b0a22) (w 0x2b3e081866f0e2e 0x25da398c73112b1 0x264a369c05b0da6 0x7cc3a54ad186fe)) (q (w 0x2b4e14686028e97 0x113a37ac70d0de9 0x3c4158470d8942 0x65c2ab4ad581ee) (w 0x54c186824095af 0x2b6e251898295b3 0x137a56ec4bf0c7d 0x1d843a985c5065e)))) (q (q (q (w 0x10f256fc7630e6e 0x32421e40cd819a 0x10ea570c0cd0666 0x32c1984ae387aa) (w 0x192c4a940cb866a 0x986130895a95cb 0x113a362c2f90d89 0x19e4374495b80f2)) (q (w 0x2b9e4bc84508dd3 0x142a574c1610a21 0x16c36c4aeb82c2 0x25f44bb4aed858a) (w 0x25e64bc895895df 0x24562f889150665 0x91c17e80790469 0x65c18e82b495e3))) (q (q (w 0x2bd60f2832a95e7 0xad257bc1db0aad 0x40448a4af9832e 0x15c01e42c38586) (w 0x2bee0d38330807b 0x53257ec2c1043a 0x4aa1c0c3810d8e 0x106c2e2412b8582)) (q (w 0x8aa57fc1f30d8f 0x25f42284b0185aa 0x7260e483309607 0x722582c1130439) (w 0xc4431e41c9839a 0x7840b141cd8caa 0x190c2e6863e960f 0x16bc26386428b9b)))))))) (q (q (q (q (q (q (q (w 0x2c2e20685549613 0x113a586c65d0c01 0x191c31f4b0f8946 0x2c4e081808e9623) (w 0x2bde0b181e315ed 0x20a58ac4a30899 0x191c31e4b1781da 0x2c6e2d4863c9633)) (q (w 0x2b5e27485ad15ad 0x23a21fc939087d 0x9cc120493980ea 0x198c5564b1d8622) (w 0x11441fa844e8cc7 0x2ab6162862087eb 0x18c258fc4ad09ad 0x1442590c4b90606))) (q (q (w 0xa1409b4b2389d2 0x17ba592c2270456 0x30a593c24d13c6 0x6cc0cd4b2981aa) (w 0x99c08189149657 0x38406a82b0922b 0xd3e1a7844c965b 0x90a597c1f10d1d)) (q (w 0xec2598c63f144e 0x20a1dac3b507fa 0x179c11d823f01e6 0x2cce08084da87fb) (w 0x8ca58fc419163d 0x12c5134b35848e 0x1c5e38b843c944f 0x1f9a59bc05d1666)))) (q (q (q (w 0x2ce640a87ff13a6 0x82c59dc20d0015 0x16d4189863c967b 0x18fa5a0c64b167f) (w 0x5542854b43862a 0x18aa5a3c52d168b 0x12444ef891905ae 0x2d2e1048ac29693)) (q (w 0x2d361f580e1004d 0xa0453b866f0f69 0x2d3e00b83ae94ef 0x2d461428287002d) (w 0x2d4e18e85b10c85 0xb4e16882d3004d 0x156a5aac209044a 0x2c1c11e4b578332))) (q (q (w 0x8241564b59847e 0x9ec3004b5b85aa 0x15525afc53716bb 0x2d861c9835f06b6) (w 0xdda5b1c35906e9 0x1c4c20e4b6586b2 0x25e42f6441d8192 0x25e605f82b28e27)) (q (w 0x8f244cc8991259 0xe4a496c24302ee 0xfc4ec435f86be 0x7cc19b4b678452) (w 0xfcc1fc85c096d3 0xfe61fc8a8887e7 0x12ee33d872f0975 0xad2397c4330bd1))))) (q (q (q (q (w 0x902544c32b023a 0x2cba52dc23d14b6 0x9f43024b2f83da 0x2ace1038ab296d7) (w 0x18f2576c25b15d9 0x1ba41634b6d8616 0x2dbe08c81368dd3 0x5aa08fc11f02c1)) (q (w 0x8a20b5c1ad0352 0xaf43a541a98506 0x2d9c0028b588e97 0x8ea5b3c20713b2) (w 0x259a5b8c20f0636 0x11c58b496781fa 0x251e4a38032962f 0x2a0a595c1191655))) (q (q (w 0x83c55a4a8383b6 0x9ce1398ad8956b 0x2d5a56cc5a91645 0x13b45234b2389e2) (w 0x2d1e2d18b46948f 0x2902568c51715a1 0x9640954a41881a 0x266613389988257)) (q (w 0x2ada369c24b0da5 0x146c44c4ab7841e 0x2d5e3168a729133 0x125e24b80230935) (w 0x271a24dc1e30065 0x3cc4714b738646 0x2dde305885296eb 0x23a45dc8bb1189)))) (q (q (q (w 0x16c08188c501fe 0x16da047c24700ea 0x16c431e40ff83ca 0x2dee2d7863a96f3) (w 0x126a5bec32116f1 0x3741794b7f81ea 0x16c12d8b1281bb 0x2e060a9823a9627)) (q (w 0x11e406a83e9093d 0xf6c2144b8385da 0x11c06043db87f6 0x2e16010849e87f7) (w 0x2e1e23c80d50181 0xf325c4c0f30649 0xf241c84b8b87be 0x2e3e25e8032971b))) (q (q (w 0x1425c8c15b0065 0xc544e24b9381e6 0x2e5e2d2863a972b 0xaca5ccc01508c5) (w 0x3b41fd4b9b816e 0x2e762da864287f7 0x2a5cfc0070105 0xd6c1e54ba1842a)) (q (w 0x268c2294ba38806 0x13f2229c37f15a2 0x25624d1c1450a3e 0x2e963a18697095a) (w 0x29ba5d3c65d1501 0x2ea6244848b1582 0x7740cd4bab906e 0x18f45d7c4f1175b)))))) (q (q (q (q (q (w 0x2ec62cc8a430ab2 0xbdc5d9c2531335 0x15545d78558976b 0x2ede04280f8975f) (w 0x156c2aa81df0335 0x21b4304886e9773 0x1824309883e9777 0x21d43068840907f)) (q (w 0x12b44ce483f907e 0x2ef617f8630933b 0x143451181e302c1 0x104c1cd4bbf8bca) (w 0x3dc504437d86fa 0x104e43b85ec8737 0x8fc2868b750a15 0x2dd616b88b09413))) (q (q (w 0x5a5e0c8970aad 0x14bc1d783ab08ba 0x7040df822c9787 0x1b2c379874a978b) (w 0x90a0b6c1f302da 0x18fa365c63d0936 0x1324019474b8942 0x18ac0df822a978f)) (q (w 0x120c0134bc99582 0x15a42ac4bcb890e 0x2f3e1c6850e979b 0xabc0c880b7004d) (w 0x3bc5944bd1855a 0x2f4e15982ad1653 0x2f563d4851d10a1 0x26225ebc2a91759)))) (q (q (q (w 0x2f6631e863f03be 0x3bc16b818d0559 0x2bea5edc0c3004e 0xc1411d41ad835a) (w 0x2d2632f8b4895f7 0x262e112898b0455 0x15fa5eec2d713c1 0x155c45781c107c2)) (q (w 0x9a5efc5e3009e 0x30a165c2cd0596 0x18f2166c2b301de 0xb941154be18b6a) (w 0x18aa5f1c5e70266 0x130c4e24be5836e 0x2f9e31d863d01ee 0xeb20cac1950065))) (q (q (w 0x16940194be9802e 0x4c6098822497d7 0x67a131c1f304c5 0x124c560419f836a) (w 0x1fda5f7c62b17db 0x2fc615b82b9124a 0x1a8e47f86a317dd 0x1fc630c86170fe1)) (q (w 0x95e13382570fa5 0x95c3c282530f01 0x115413d860484af 0xb5c5004bf38a76) (w 0x9f413d80169403 0x24dc22e854097eb 0x10d40054bf7926a 0xb7616e88ea97f3))))) (q (q (q (q (w 0x2462475c157047d 0x2fee314822700ce 0x2fae4e78beb0c79 0x18f2573cae70bd9) (w 0x2b8c1cc4bfd862a 0x1554091819a8733 0x7e44fa41238ab2 0x27d61448343068a)) (q (w 0x85410185690339 0x35459682af03a6 0x80e1f581bb004e 0x39c10b847f0185) (w 0x6dc15882ad0e9e 0xd0c06d828b004e 0xfac32e8203068e 0x80e105800a81cf))) (q (q (w 0x18ea3a7c31b0c85 0x274067810d09ca 0x117c05144e58146 0x19ac31d4bff8036) (w 0x16cc2da80329803 0x57c190823a9807 0x81c1368b80980b 0x30262d78642980f)) (q (w 0x23aa605c66b0c7d 0x15ea475c20704da 0x2ee22bdc20704da 0x7bc0b74bb98792) (w 0xc1415741ef835a 0xc5c18c8032981b 0x2f3e2d98bce981f 0x304619180810485)))) (q (q (q (w 0x22225e7c533179d 0x902444c5330716 0xc8c0194c1382a6 0x2c662d38b18982b) (w 0x213260bcb730c7d 0x28c63cc886d1462 0x1a8a03ec07d0529 0xbb41d746a38c8e)) (q (w 0x29ae1328a6a9833 0x8a260dc1350459 0x16a43214c1d8bca 0x30863908976983f) (w 0x18aa580c2091601 0x42a611c2e50aea 0x2f41a1834704ea 0x122c23f86e7060a))) (q (q (w 0xd22612c8b105c2 0x11c044430d861a 0xb4c5cd4c2781da 0x155c2b58a031737) (w 0xf045214c298412 0x2ddc42c4c2b804e 0x219e3058866985b 0x1b2617c60910b5)) (q (w 0x30c6112822b0506 0x210a619cc2f10b1 0x13b42f44c35895a 0x1824305886a986f) (w 0x214a61dc8591873 0x30fe42d8c3d8c22 0x21344308ba515a1 0x2122434c87510d2))))))) (q (q (q (q (q (q (w 0x2132620c86f095a 0x21b2621c875095a 0x4c2434c82310d2 0x30e44344131850a) (w 0x30e62f6885690d3 0x3116439899f1065 0x1b6a623c60910b1 0x214c428881b06fe)) (q (w 0x28ae51588588db7 0x9ae16e826b0449 0x1ba600c3111801 0x28e05180a501ae) (w 0x1fd221fc43f0bd9 0x29cc3ff4c498c1e 0x313606880c09897 0x155a627ca730fe9))) (q (q (w 0xca628c1e503ba 0x64c0924c53863e 0x15862b0885898ab 0x114a62bc1f31015) (w 0x85461b445380ea 0x202c16287c298b3 0x219e433887098b7 0x313251dca3b10b1)) (q (w 0x18644354c4d8082 0x18443fc486b9002 0x1772435c86b0c2a 0x21e44414c5d8cc2) (w 0x1f9412388129107 0x51445048839106 0x318605f800a98bf 0x2172574c53115d1)))) (q (q (q (w 0x70a631c81f12b2 0x14e432a813905d6 0xf8c21342eb8baa 0xa0c11345d5874a) (w 0x2144229878e98cb 0x215440d87dd10a6 0x1d0436d885a88a7 0x319e42b85ed0ec2)) (q (w 0xe42634c0470105 0x2a1cec39d06a6 0x9343ee4c6b80ca 0xfc0054c6d8f86) (w 0x8a6103822898df 0xc92638c3550015 0xae41304c738062 0x31de5ab887498eb))) (q (q (w 0x21ce3fe8b5710e5 0x2eba4c6c20d1319 0x21625abc1e514a2 0x31ee3fa8c798c1e) (w 0x8aa63ec2530bdd 0x3bc0604c7f85a6 0x267c4384c8181aa 0x320423c4c839062)) (q (w 0xbb4643c007190b 0x215a644c9510866 0x2682645c829133e 0x131c5b9862b1582) (w 0x10cc00480070c6e 0x320451d847910d6 0x25445b280070866 0x11e2646c3e905da))))) (q (q (q (q (w 0x323e01780ef1382 0x1ec2648c09f051d 0x2054430886d0e1e 0x28ea649c7ff0fce) (w 0x11e2646cc8d090a 0x14400543fb87f6 0xf746438374992b 0x2d5c0194c87885a)) (q (w 0xfa46438378992f 0x21c444e87b0990f 0x312444ec7e710c2 0xbac3b482451933) (w 0x31442ee84f10016 0x166417a81dd03ae 0x204a175c5390a56 0x3264489c79d1226))) (q (q (w 0x27c149800b0ed2 0xbac1928b8901d2 0x14ac29c82f516e6 0x2aba175c59911c2) (w 0x283c53a82eb0caa 0xddc22384851796 0xfa43618599111a 0x321c1d283a9074e)) (q (w 0x283c01942eb991a 0xc8c1908c998d36 0x1edc16289149937 0x1fcc3f587830ffa) (w 0xae448a47eb8c1e 0x205443887cd0f32 0x1fae3f587ff109a 0x1fac3b584cf0015)))) (q (q (q (w 0x3bc04f84790a9a 0x7941928b8901d2 0x10b417a866b0c76 0x324a3f5c48508f6) (w 0x1ffc40a87cd0572 0x17e400587691892 0x2f2c2428a750c76 0x1dae3b5800a922b)) (q (w 0xa3c23c84cf0a9a 0x180c07480ef013e 0x79431a83251712 0x1fac29d852f122a) (w 0x32623f5c42d1936 0xbac3f583150626 0xea41d383e90d86 0x32241b88447074a))) (q (q (w 0x28aa175cc8d190e 0x322417583a7890a 0x313c07b88bc85d7 0x3234175846b16ae) (w 0x1fae137822885d7 0x9aa48ac93b0875 0x267c3f7426b840e 0x21ce4398a731277)) (q (w 0x8aa5abc26d0451 0x1b2643c0df01c2 0x3226115822504de 0x1e6a646c481004d) (w 0x20cc3e78817159e 0xf246424c93909e 0x133c59d4c85800e 0x10cc6424b3b8bd2)))))) (q (q (q (q (q (w 0x8b4106806c990b 0x1bbc1314c99844a 0x155420685ba84c7 0xf1c2dd4c9b88d6) (w 0x31440c885570ab6 0x31fe1048c7e993b 0xcc26385af141d 0x4e610a8138941f)) (q (w 0x156a647c0f7191d 0xa9c2f44c9f8322 0xc7445e4ca188f2 0xd9c2898c8a9947) (w 0x11e407b8988994b 0x156c628888d0552 0x22361ac83550866 0x26260ee81d70385))) (q (q (w 0x4e2653c53506e9 0x121461641398412 0x32ae1f483771953 0x32b618e831f141d) (w 0x30ca399c7330015 0xdd424283a5195a 0xfa417586c306ee 0x328c6504cab9956)) (q (w 0xd641aa8c3f0866 0x32ac4468433191e 0x163443242eb85d6 0x161442e458d90be) (w 0x17a22c2c58d0b12 0xbdc44e458d840e 0x1ec43f3881504aa 0x223662487ff10e2)))) (q (q (q (w 0x177244ec47b12a1 0x12144a84ca183ee 0x32ae30a87f49947 0x220e43c88830f69) (w 0x90c11d826f144d 0x25643fb4cad8bce 0x183c4384caf8fda 0x62c0194cb18ffa)) (q (w 0x11ac52880329967 0x32d62cc85cd0992 0x2a65bc2eb0b99 0x1f6121823b00fa) (w 0x2ec121811d0015 0x63c2ad40bb81da 0x8340284cb989e2 0x13c40ca85569977))) (q (q (w 0x2e3e2608b8e997b 0x14424e0c4071381 0x31a265fc5b502aa 0x54c11d824304f2) (w 0x1dbc56c41538066 0x284458d84c90c66 0x1fea3b7cc1f09d2 0xb42dd4cc18c1e)) (q (w 0x331609781249987 0xcc528c5b114a1 0x33265e58cc788d6 0x332e2aa81df0ab5) (w 0x1d5a666c6190f25 0xbdc4024ccf8526 0x1fa44bb879a99a3 0x234e46985ee99a7))))) (q (q (q (q (w 0x2a66ac0771121 0x214a66bc033148e 0x315c3d44cd98c32 0x336666c87f498af) (w 0x31ea668ccd10fad 0xdfc4d14cdb9946 0x80e101829099bb 0x1702506c0d31419)) (q (w 0x20220d5c5c50356 0x2da63d3884916d2 0x1e4266fc9770f25 0x9b41124ce192ee) (w 0xf1c5854ce3840e 0x3396023800a9617 0x2522101c20d0405 0x275213ac27513d6))) (q (q (w 0x193c56e49d5828a 0x894143806c95bb 0x133c6354ce78456 0x17a408d875699d3) (w 0x8a610382710452 0x18f426484c71201 0x33ae2fc863c8eaf 0x16ea517c031145d)) (q (w 0x30aa2ddc5551996 0x31540194ced8b32 0x33be56b803298ab 0x2a678c2ff1015) (w 0x8242f44cf3986e 0x33de0cc82b499eb 0x315267cc4fb10a1 0x2e4610a84ed1722)))) (q (q (q (w 0x3156204840d0a21 0xad267dc2170bd1 0x328267ec033017a 0x1772650c5a70caa) (w 0x16643214cff8402 0x33de10a8cf69a03 0x26a24f3c21513cd 0x17a24d4c5e508ee)) (q (w 0x273a155c55b0556 0x26143d44d038c9a 0x1cfc4288d058fba 0x2e944214d078ee2) (w 0x1b6e40d885b0db6 0x2e961ff840d0bb9 0x3426019816118a9 0x1e8a685c1d50a21))) (q (q (w 0xab2686c25304aa 0x258c3c74d0f85a6 0x17b43ac889b0fba 0x342a489c91310ae) (w 0xa8409c81c303b2 0x4e60c485410bd2 0x206a150cae910d1 0xa82434c9a506fe)) (q (w 0xd4c0048371135a 0x130401942a186b2 0x342e20685b892c7 0x344610a818d0569) (w 0x22a668888a91579 0xfa41bb846d1796 0x28aa689c2eb19b6 0x227c5e58d158322))))))))) (q (q (q (q (q (q (q (q (w 0x2c2c01984c9090a 0x344c23583591996 0x31143048c829a2f 0x13240c888b1188b) (w 0x34641b388729a33 0x332c01984c91a2e 0xd9c289889f1616 0x21ce689835908d6)) (q (w 0x244a585c4851876 0x292a489c01b013e 0x17b442c8759125e 0x5dc0bc8857014e) (w 0x2b140f3813d1226 0x169c65081f50312 0x2c2c26388bf0baa 0x1c2508513144a))) (q (q (w 0x121c221837110e6 0x1214689847b088e 0x2f2c55e820f0412 0x22fa0bbc2eb08da) (w 0x14f42a28c3b197e 0x21cc1ac835302ee 0x28ec2428d1306e2 0x5de6528873090a)) (q (w 0x236a0bcc2071911 0x2f8401941e785ae 0x1fca0fac4c70992 0x200a1a9c84d0c1e) (w 0x1e9440e87d513aa 0x345444f45d58fda 0x12145e58ca70f4b 0x5dc1f4853506f2)))) (q (q (q (w 0x19343ab47d5987e 0x1d5e0bb82eb0faa 0x30ea3eac8a919b5 0x22741ac8b8f1996) (w 0xbac3ea47ed88d6 0x1b6c42847d588da 0x2f2c3d287d48db7 0x342c1508a2a8f4b)) (q (w 0x11a45e587d50f4a 0x1fb4517875702ee 0x14bc64d8c3a8543 0x28bc1508b6506f2) (w 0x1d5c0bb83e90fda 0x11a632e894a8543 0xde42978c9b187d 0x12143ea8a2f06b2))) (q (q (w 0xfa415088b108fe 0x282150c75702ee 0xb2c5628453051a 0x150401981890562) (w 0x85c1078a250942 0xdc44554453957a 0x2af42f28c9f08a6 0xcc5288a3a88a7)) (q (w 0x11b423583e908a6 0x132426382eb15ba 0x111c243844302ee 0x114e3ab82a11796) (w 0x1e3c310876d1841 0xac415b88590fba 0x3c0b647a58ac2 0x202c3ee878f11ce))))) (q (q (q (q (w 0x1ea442c881b10aa 0x289404f87a50fea 0x2a44562813d03b6 0x7d42da86510a22) (w 0x2d8c00d80070066 0x14bc298876f06ea 0x110c243844708a6 0x11b425083e90a26)) (q (w 0xbac0bb8add0eae 0xa84263839d0992 0xcc6658c2c801f 0x11ac1f4800f16ca) (w 0x3e15084c9098e 0x6d466d889f19b1 0x22c4322862b05ae 0x3e0bb82a1001e))) (q (q (w 0xde20b6c2cb0561 0x14bc1bc417787d2 0x156c23988a883eb 0x318455e42a19796) (w 0xa841cec5e509e2 0x31c2150cbcb0322 0x11e46888abd042e 0x336c1508c3a88a7)) (q (w 0x28aa3abc48505d6 0xd641aa876f993e 0x144c3ab837118ce 0x302a3abc4851796) (w 0x64464f847302da 0x1e9623d84851796 0x1f563ab800f196d 0x30b45e5839d0f49)))) (q (q (q (w 0x1f5429e837119b6 0x3c1f482eb0eae 0x1dbc5e5439d890a 0xf741f48b63090a) (w 0x343a3abc39d0a6a 0x1dbe63f82090366 0x1d5e24287571875 0x2f2c1508191113d)) (q (w 0xa8624282eb1876 0x30401785bb0db5 0xd541ac837108f2 0x144c1508cdb000e) (w 0x11ec3ab8487085a 0xaac61642a1801e 0xd561ee8b6308f2 0x16ee05e8b53141d))) (q (q (w 0x8f442c8d070c41 0x13cc0c682ad056e 0x31a42b08ba10bd2 0x2f408680a70b76) (w 0xdc429d88a9017e 0x144c1aa83a9074a 0x111c2438443085a 0x173423d84851796)) (q (w 0x160431f86510bf2 0x1b0c15082eb0c86 0x31ec1ce800f07d2 0x82467340a7890a) (w 0x183c49d42a185a6 0xe760538ca486ab 0x9c1d2cc9f1875 0xbb40078b830902)))))) (q (q (q (q (q (w 0xfa41bb843316ca 0x2e0a1d4ca2b014e 0xbac1ce83a915ba 0x29c1bb8433001e) (w 0x327c61f437787d2 0xddc17688b116ca 0x229462780a707d2 0x3c1758377073a)) (q (w 0xd9c2898c44814f 0xe941ac8a3886ef 0x3c5e58479017e 0xd661bb842d014e) (w 0x2f2c1ac847308a5 0x3c1758377085a 0x121465243599456 0x2f423c435986b2))) (q (q (w 0xe7621983778066 0xe744a8842d06ed 0x215c1aa8c8286ef 0x70a1aac51306ce) (w 0x2c7410c813505ba 0x17a4335854503f2 0x9c1aa847b06e2 0x68423c80b301da)) (q (w 0x1c00484330066 0x2e741f4837719b6 0x141c2d9863f0b9a 0x307c32189c10a06) (w 0xbac053800f06b2 0x6842428c8a8343 0x30ea0d0c3670a26 0x4e4574839d0b66)))) (q (q (q (w 0x14c429482ab135a 0x242428bcb0d86 0xf74007847906ea 0x7d4216852f16c6) (w 0x4e605381a107d2 0x6841f481f5074e 0x307c51d4219814e 0x121417581390432)) (q (w 0x29c0d0800f03ea 0x7740ce400f87d2 0xb4c053c9950566 0x2e1209cc47907be) (w 0xf0c01941a1804a 0xf1c2cd855483eb 0xaae23e8c8c8433 0xaac07083df093d))) (q (q (w 0x2af415784791796 0x2fc09c42eb817e 0x85c4bc41398412 0xa9c1e1847886ab) (w 0xabc23685cc86b3 0xe962638b9686ef 0x2ef21d3c20f1819 0x21843f388150b12)) (q (w 0x2e821d4cbbb0c12 0x9543e843dd86aa 0x1c7400544478f42 0x35423c4453916a) (w 0x115c216888689e7 0x994133877c8a07 0x99e0d98b6e84cb 0x16ee623847f1869))))) (q (q (q (q (w 0x1ce2361c89f0015 0x68c20e46db89de 0x22c421e84db09ae 0x16441f884f8883b) (w 0x267c26b83d5083a 0x1d843a0875b11fa 0x210c2f687630e6e 0x144c623882908fe)) (q (w 0x16ec2a183950b7a 0xb4c5e8441d90a2 0x121462345918412 0xca20ec41d0e3b) (w 0xbaa39cc3070612 0x8543b34757842e 0x107442b476789e2 0x64409a81c2883b))) (q (q (w 0x9a3d2c2d103f6 0x11e23eac2091736 0x37c11647ed816e 0x156a439c02705a6) (w 0xca3eac7d50782 0xbae10b82eb1726 0x1cb2443c3c11645 0x70a44ec4ef0792)) (q (w 0x32f2097c12f031e 0x2ee2452c0330b3a 0x89a454c00909de 0x236e06f8c8702fa) (w 0x229627882191149 0x1e92473c5130bd9 0x1c4c40d47a58ada 0x107429c851310a2)))) (q (q (q (w 0xae412e8330883b 0x215c2dd841c8e27 0x9fc09a8182883b 0xb2c18383468b77) (w 0x6260c482ac860f 0x29c2489c1dd055d 0x4643ea493b81ee 0x221a08dc1370236)) (q (w 0x107442d49798ad6 0x270605b8c30883b 0x28e606b80d9044d 0x2f2a525c24d0469) (w 0x4d464c4a718e5a 0xb7c24288b10916 0x188c0e14ac584fe 0x5940f081db0686))) (q (q (w 0x16ec13582250416 0x1224458813503f2 0x1f12135c27f05be 0x2ef22ddc80d04ba) (w 0x3240824b0b895a 0x12b4542843d09b6 0x1224456862a950b 0x2d4e0c88354963b)) (q (w 0x10042aa4b638016 0x225a5b2c3db0852 0x2e3e58e8b858916 0x2e4e33486150fea) (w 0x23f449787371509 0x17b43ad87590ec6 0x121445888290346 0x2e4c196808b0a26))))))) (q (q (q (q (q (q (w 0x215c23f884310aa 0x19a2542c41d1866 0x20a25c9cba9158a 0x1e3c3e184850cde) (w 0x17b43ad88fd1726 0x215c23f8513150a 0x30f420e853f1866 0x6445a986c2883b)) (q (w 0x107620e885a950b 0x166425f86530c75 0x11e25c9c41d16a7 0x33fa5cbc63717ae) (w 0x166424f8425139e 0x2e6e1048c870342 0x14423c80730e19 0xf040058061017e))) (q (q (w 0x127c2f184f109de 0x321c10481a119da 0x24bc0d082090236 0x2e4c29c85ed0eb2) (w 0x2a386c513083a 0x13c409b822b00c2 0x22a467682ef0bca 0x4dc64342ef8342)) (q (w 0x8aa5d0c5e509e2 0x2e842ab8b6f0406 0x37c0708a1f04de 0x684454859905de) (w 0x14e45c9841d0e1a 0xbbe23183ac8407 0x15645cb85cd146e 0x178c27884ef0782)))) (q (q (q (w 0x10742cc8ced093e 0x14e400b81a1001e 0x2494149470d8ba6 0x8c06a80e110e6) (w 0x107408d8b9b0e1a 0x2ec2439c5390342 0x127c38688a98782 0x1732386c1a1083a)) (q (w 0x11ac116829316e6 0x8642ab855516de 0x1c3406f80e11742 0x166429c820310e6) (w 0x80e5c981a1083a 0x1c365848bc70b99 0x2e5c439c3a50065 0x15640cb870d063e))) (q (q (w 0x127c2f184f10782 0x1c360d0859919da 0x82438680e111b5 0x3842f288da8e1b) (w 0x150c3868c7a91b7 0x80e5c9841d0406 0x18f4386c3a518a5 0x191c5d44a1f939e)) (q (w 0x190423682c8946f 0x22a424f42c98616 0xc5445248a98342 0x15542358641175a) (w 0x36c4838ba10aae 0x195416488a901c2 0x28dc2cc82030342 0x2a12101cb93083a))))) (q (q (q (q (w 0x113a164c2d314ea 0x271431e48a980e6 0x1b6a542c65517fa 0xe9454246db8866) (w 0x2dbe2cc8655150b 0x190618a84c90c81 0x2dc2c88af30e19 0x15ac50185918412)) (q (w 0x18f41d28c148e1b 0x28dc2cc888d16fa 0x107410185cf0e1a 0x15740ca8bac8e1b) (w 0x18ec1d284c908d6 0x173c2cc88db0c7a 0x1c342c8856d1406 0x80c2e7856b1406))) (q (q (w 0x16645424195883a 0x107410185cf032a 0xc841d08a0e832b 0xa4c224820d1822) (w 0x3214005876900ca 0x10b420e8637160e 0x331a101c5430a06 0x2c2465a456b8992)) (q (w 0x166453a800f0406 0x15aa101c5d3083a 0xb24101863b074a 0x10740ca84830b32) (w 0x108c4e283468407 0xb740fe8aaf0216 0x8410186550c82 0x120c23d85031796)))) (q (q (q (w 0x65420e85990a86 0x88451441fd801e 0x19400c800b0306 0x2a4c51f401980d2) (w 0x59400c822b041a 0x29d467181c30316 0x8d43e84019826a 0x2a743ac889b0c1e)) (q (w 0x2d5c03982f504ae 0x1940288d010352 0x2c2f2846b08e6 0x6d444f88a70ab2) (w 0x226c2168a370032 0x1e942cc8a750eb2 0x120c01381fb026a 0x2f2a00cc539083a))) (q (q (w 0x1a4085418b8042 0xb6c23d8907045a 0x2f2c13f818b026a 0x62c00c86550c82) (w 0x166428981fd0bda 0x280a00cc41d032a 0x660ca8019090e 0xf1c46c89a90b99)) (q (w 0x16640c885570ab2 0x2d4c0d0418b883a 0x11ac64b4195883a 0xe9431d863d0992) (w 0x16640c581950c8e 0xf1c4654195883a 0x6a620e85cd11b2 0x11ac5e885e51459)))))) (q (q (q (q (q (w 0xc7c45241fb8c6e 0x2dc0fd85cd0352 0xdda0d4c41d004e 0x15642f185e5172e) (w 0x8c1e0888719da 0x287c20e85990352 0x10742cc82ab142e 0x6544588019032a)) (q (w 0x155409089b28033 0x31ea011c4f10aae 0x2dbc0ca88b10032 0x154c1aa4019883a) (w 0x18ea0cac5e3017e 0x62c5e541a98b32 0x131c664418b8032 0x62c62441fb8992))) (q (q (w 0x6a420e864710b2 0x107400c81fb083a 0x642b48c7a8033 0xc743b3800a8317) (w 0x166445f863a83f7 0x642e7818b139e 0x40c49c4019883a 0x7f6190863c8317)) (q (w 0x1f0c093895f1015 0x88600c8cd88407 0x214213fc619195d 0x9fc63142c992b2) (w 0xb6e3238c2c84ff 0x210c3ee818b0f1d 0x6416d418b9016 0xb2440d4019883a)))) (q (q (q (w 0x8844e788be8593 0xe94480863a85b7 0x6411085cd063e 0x107400c82db083a) (w 0x86650182188033 0x6a200cc01910ad 0x11ac5e642218c8e 0xf1c53842db83ba)) (q (w 0xf1c279821886ef 0x11ee1ef84788847 0x2c241c4350ead 0x23344d14487863e) (w 0x140e1bf84f393aa 0x14e6418866f0f99 0xcc03f82071259 0x154e1c188d08a87))) (q (q (w 0x190a2b5c1e51829 0xf1c39645919802 0x19062318be88ba7 0x1c3623c8cb9151d) (w 0x8aa3abc6571685 0xb42db47698382 0x9bc0414887805e 0x229615c87c2911b)) (q (w 0x1e1400a827909c9 0x229440287b90d06 0x10405481850536 0x2c23c8559008e) (w 0x2dcc3ad86a1078e 0x18ec3118023190a 0x1fd4321832305ea 0x229609a8ce289cb))))) (q (q (q (q (w 0x1394453c8b10c4e 0x6429e85130c76 0x139620e8c7b090a 0x2622465c95f0f85) (w 0x22c431186270406 0x61c09686d08407 0x6b415c829b022a 0x8ca096c8cb0f86)) (q (w 0xda433b87dd0292 0x226c3ad88fd1052 0x1afc33c88510eb2 0x3240c2829b015a) (w 0x7a419988d30386 0x1d6c35087130572 0x1f0c3b286850346 0x1d6c36a88cb024e))) (q (q (w 0x2c01a880b030f 0x188c0118c850c4e 0x80c19280e31162 0x1fd431d864305ea) (w 0x1d6c36a888308ca 0x80e17b87dc8047 0xa6a0c3c80b030e 0xae4389812d038e)) (q (w 0x12142898022825b 0xc92011c41d18f6 0x71e09a86431312 0x894030818105dd) (w 0x1b6c005820d0456 0x71c017842916c2 0x189c09a800f14ea 0x107445884890c46)))) (q (q (q (w 0x14f427280231752 0x239c63d84850032 0x22c4237872c8047 0x97440541818bc6) (w 0xe435e41c78f86 0x1d9434281ad11a6 0x1b5446587c30bda 0x8a0d6c5ed0eb6)) (q (w 0x18ea011cc7b0302 0x107401181818c96 0x19bc3c0402398f6 0x24b2177c7d70f6a) (w 0xda62f2854d07f6 0x6142a88aa90535 0x257c0f481270386 0x21420c2c7130572))) (q (q (w 0x1c9c36d837b09f2 0x22c42b8800f0a26 0x122c2c083690bd2 0x1d843a0841d0c6a) (w 0x70e63d85130bda 0x1a1435081850f85 0x17b43ad86d50eca 0x1ed45458186830b)) (q (w 0x61466882f705f2 0x1fd40e188831016 0x11942f6875b11fa 0x15c424280230a26) (w 0x61663d86271162 0x6b20c3cb0519f1 0x1b54199812d0192 0x1d94342875b0d42)))))))) (q (q (q (q (q (q (q (w 0x61c10188d30bda 0x1b5440587610e82 0x38c3e185ed0eb6 0x220c2a384650066) (w 0x29bc15b8c170fea 0x16040b38513030a 0x107401185b10b5e 0x1c32064cc7b0916)) (q (w 0x2032096cb3b0a9a 0x1f7c14187910d62 0xe8c0d884f90306 0x4b436d889f06f6) (w 0x4d42c085130066 0x16c400784cf02ca 0x6429e841d0b5e 0x60c0d886c2825b))) (q (q (w 0x95c1128015041a 0x6429e812d048a 0x16c42678165026a 0x226c3b08741083a) (w 0x1fd428985ed0eb2 0x3245d488a705ca 0x8c63d88b10ae2 0x15c465c800a8193)) (q (w 0x10cc096c8b108de 0x32663d80c9086a 0x16c4064864b1399 0x31ec20e80230b5e) (w 0x6429f8c7b08fe 0xf0c06084788047 0x3362060c02f000e 0xc8c32140238046)))) (q (q (q (w 0x59619086428193 0x31ca0c1c6190f8d 0x2c4c3ca4185805e 0x212441788110f92) (w 0x1f8c4ea87ae830f 0xf320d6c85f1022 0x186443241b1880e 0x8e01188568387)) (q (w 0x22c423785711971 0x33140cf8be48407 0x192c31f419f829e 0x95e46b8032841b) (w 0x1eb43f084f3101d 0x13bc63742f98ff2 0x81c11485e916b2 0x2a114c271099e))) (q (q (w 0x2d9c1fe8333822e 0x29821b4c4350866 0x2fdc1b443c388b6 0x1cc21b4c22904e2) (w 0x206c42a8843186a 0x1076328894887f7 0x3052267c70909f1 0x18fc31d8b7d0b5e)) (q (w 0x18ec0c280fe89cb 0x162442d44f38c7e 0x15461f5857e8a7b 0x21522bfc02f1985) (w 0x1bd4395453d8a7a 0x7cc42687991462 0x1be459a467990da 0x10e021806c8d7b))))) (q (q (q (q (w 0x9643ef841d1019 0x308c45842498492 0x892368c6590d87 0x2fdc0df8bc50086) (w 0xa0424582df1162 0x10e36884690cba 0x22c449b80991789 0x11a432e8ac504d6)) (q (w 0x11745304099850a 0x2b040df862a84d7 0x2d9a16fc4891162 0x2fdc02184f304e2) (w 0x19143688ba905be 0x1bd663d8023189e 0x1bd404c8ce309e5 0x2ea424482df1582))) (q (q (w 0x31ec01186450da2 0x6c423c46f5989e 0x11820d8c007086a 0x324237cc603013a) (w 0x6c403786f90bfa 0xc945c480e901de 0x6c244848b16e6 0x14d4110894d11ae)) (q (w 0x26d4322863f03ca 0x1bd463d8023189e 0xd2c22e810a8e13 0x10cc060410b8c06) (w 0x5c1d680c192a2 0x6ec08585fd0516 0x3fc20088b10c52 0x254c2458a81062a)))) (q (q (q (w 0x191431f89b508d2 0x15046278c7b0046 0x16c666410b8e12 0x1cf447e87c3087a) (w 0x11e41fe813d09f6 0x6c21fec8291902 0x924378404d809a 0x1f14422880d0f22)) (q (w 0x13428983fd0f56 0x20a407f84070912 0x9ac272863f05ea 0x1bd4384810b0a82) (w 0x313c4da85810c8a 0x20320d8cc7b0046 0xff40d887c517e2 0x32042c085130fea))) (q (q (w 0x3fc2038489009a 0x42c2a0826b09ca 0x18fc38489b50dea 0x313c63d80230c8a) (w 0x6c42fe83ac8363 0x320423c84331946 0x101c2008489009a 0x238c00b84e501fe)) (q (w 0x150431f832304d6 0x8c4da86450e12 0x1f720d8cc4f18f6 0x214440587a90e1e) (w 0xadc124c7f510aa 0x6c4279848b14de 0x313c32287090216 0x3362085c02318f6)))))) (q (q (q (q (q (w 0x313c63d86451502 0x79434d41b18046 0x179c0cf88b487fb 0x101c64084790bc6) (w 0x22c41fe80ff009a 0x14dc4da81e50912 0x31ec322863f0646 0x34267419f8046)) (q (w 0x91c36c80530df2 0x210c3ee837f0836 0xadc40d88291016 0x210c551878e87fb) (w 0xa343fa88291016 0x1f0c428885507fa 0x2e24074848b14de 0x6c40cf84f3064a))) (q (q (w 0x144c085853b0a6e 0x18fc0f282f50b02 0x8c62789b50c8a 0x31ec23f86f518f6) (w 0x1ea2011cc7b090a 0xf942f0410b8a3e 0x2b3c3cc419f87d6 0x1f320d8cc43102a)) (q (w 0x232411343fd8c1e 0x104068806c899f 0x1bd622e860481a3 0x1802358c2510d61) (w 0xa34300470984e2 0x16c12d86d88e5b 0x344b7473d8572 0x10ec048845106ce)))) (q (q (q (w 0x1b8c47e86b50d2e 0x1d412886b10dba 0x92c45d44518206 0x1944300424b80b6) (w 0x1f6c53f87808dbb 0x203a424c7d70f6a 0x88466c48838c32 0x10cc23c48a798f6)) (q (w 0xebc0268c811946 0x101c1f5801708c2 0xa2414589530802 0x11fc27980ff08d2) (w 0x229c300863f136a 0x31ec01186450bfe 0x2864377875e9177 0x209c40287bd0f12))) (q (q (w 0x92c3c746ef8fae 0x1dfc22887b89197 0x1f4a466c8cb0f82 0x1bbe37788cd1092) (w 0x1fbc3db88cb0fa1 0x922377c4610dde 0x29bc15b86ef051a 0x1224245847f0852)) (q (w 0xbd445d8ba70b5e 0x180412289b50c7e 0x8c32285ff114e 0x122c060424998f6) (w 0x3fc2308401075e 0x29742ff88a708fe 0x238c011860117ea 0x18fc4da82490646))))) (q (q (q (q (w 0x9242728c7b0c8a 0x13ca060cc7b0c8a 0x3045d4828104e2 0x8c3228601114e) (w 0x284c213402398f6 0x8c62740c18bc2 0x1e2435887d68047 0x33843ef40ff900a)) (q (w 0x1e546208a648493 0x235c5b98b108503 0x163c0a584fa884f 0xc042c9863089cb) (w 0x162c0a384fa89e7 0x3f607e84da828f 0x17421e458f895e 0x259426a85c68b27))) (q (q (w 0xdb20d3c1a7035e 0x51c33646ef954e 0x1ede339868d111e 0x2912424c1c11699) (w 0x13b44b548a789e2 0x4c610581309177 0x1d5a105c31d1631 0x16c40fd4757898a)) (q (w 0xb0e12e82c283f7 0x1dba465c009177d 0x131c211476f804a 0x233610489fe8847) (w 0x2f2246dc27714ed 0x18a407348e7804a 0x18a60cc8bde81cf 0x9d205dc0ef0175)))) (q (q (q (w 0x82405342758682 0xd065ed80c4814f 0x1bc235ec2470d79 0x2fc175425b84b6) (w 0x1bb64ac86ec85d7 0x157462883e11745 0x247c288803303ba 0x13a4261863d01ee)) (q (w 0x16a4327863b097e 0x197c61189de87c3 0x1bc628c8c5e8cbf 0x2ea073c0e71439) (w 0x141a040bb8e4e 0x150e60385428683 0x215a480c51b1255 0x11744ed49078046))) (q (q (w 0x14dc39649378a6a 0x169c4c8472d8cb2 0x1e6401982b904b6 0x1e3a12dc84d102a) (w 0x254e421894d959e 0x169c58c82db1105 0x128412d89530066 0x96e32684c9098e)) (q (w 0x7240b4837d0d31 0xe6427e86c50d1a 0x1d04342821d0256 0x96447e86d50e16) (w 0x1c94394837f0a3e 0x206c3d48b370e42 0x5a615c88430592 0xc8416d861905f1))))))) (q (q (q (q (q (q (w 0x200c2d38b1906fe 0x132442c81690066 0x12846248829098e 0x96c49b88590e5a) (w 0x29cc4838c491052 0x14ec5ae41698fea 0x72423086028393 0x1cf43c7421d84f6)) (q (w 0x4ac52642599016 0x96612c882884b7 0x181c42187311035 0xae438787a885f3) (w 0x191442a82f90fba 0x186440f42f990b2 0xe660198b7d06fb 0x26942c089c70c79))) (q (q (w 0x2974289839906fe 0xbe442c864504d6 0x131c26482591016 0x241c0b48c490942) (w 0x3d407589ee82d3 0x5429d8a4f09a2 0x5a4539401588ba 0x169c31e40eb8fea)) (q (w 0x96618981698c9a 0x28ea17cc60f18ed 0xcc5ca863d0b62 0x21241a343998ca2) (w 0xc4c31e81d90a3f 0x27ac01984690ca2 0x132426383990916 0x1c3e1898b788e17)))) (q (q (q (w 0x16044d2837f1045 0x26ac31e851308ba 0x19443078b950dba 0x1604434437f8516) (w 0x144c32883130c7a 0xa2c4d5845d161a 0x1284385837f0066 0xdfe3fa84c70992)) (q (w 0xdfc17c8ba710d5 0x214448380eb0fea 0x177c4eb85d881d7 0x134407b89f886ff) (w 0x199414481ff142a 0x202c3a6878e8dbb 0x200e29a881a8e17 0x29ca17cc4bf05f1))) (q (q (w 0x1fd448380eb097e 0x207e16d8b1881d7 0x304a075c0eb10ad 0x524448486984f2) (w 0x24bc5788b35089a 0xc840b449079136 0x2bbc4ea49538066 0x20543d887e70f32)) (q (w 0x25b425089370c1e 0x131c26489530c9a 0x140c40d49658046 0x25b440587a90fba) (w 0xff44a989650c9a 0xff601184c9098e 0x5a42d382db0305 0x13241fe86d10066))))) (q (q (q (q (w 0x1f3a0c1c023098e 0x60c63c86d10c2a 0x1bb44b085788307 0x1a5c37988f505b7) (w 0x1b8c36f86810e82 0x7cc4ea824f0dc2 0x25f435843fd8a32 0x2344450450392ee)) (q (w 0x2154398837c8af3 0xdf614286010a76 0x1df401981c507f9 0x220c0e187dd0a06) (w 0x1f0c5d4837d17ee 0xa1429d860086fb 0xdf61be8842850b 0x1c2410e89c70a85))) (q (q (w 0xb7c5b3421d8c8a 0x1f0c10e827117ee 0x131c264864506fa 0x60c0118c790942) (w 0x21443fa80eb189e 0x10e04c80428307 0x8c26384c90731 0x183c62540998086)) (q (w 0x1f0c3fa80990086 0x10e42b818301d6 0x294204cc6470d85 0x3ae23588b10c46) (w 0x1fd423f82f90045 0x87603c8cd48307 0x340c17ccc530c7d 0x19341d28bc70c9a)))) (q (q (q (w 0x17ac021837d9a06 0x20c430488328733 0xf34004819c874b 0xacc06f82eb11be) (w 0xf7c50b81a1093e 0xff601680bd08f2 0x8661e387ed0431 0x1cba235c5350de9)) (q (w 0xe64617450389de 0x374028439990b2 0x37610b839b157a 0x166c281804f0015) (w 0x22b45584543878e 0x1b0e32c84890916 0xe662f580430732 0x1562371c1a10aa1))) (q (q (w 0x6842a886ed8552 0x16bc02788b508f2 0x1bd62638b09078e 0x7ec27783c90ab9) (w 0xe720fdc5b1032e 0x132424387098792 0x2f467b872f805a 0x85c05f8af28fdb)) (q (w 0x1fb401981fb83f6 0x1bd637a888391b2 0xe642f5804316ee 0x170a46fcc3310b2) (w 0xbd43a5495383da 0x84a3a5c08f116e 0xc6c1358b3112f6 0x1e3a4b0c13d041e)))))) (q (q (q (q (q (w 0x72430387dd0e96 0x145c39d474b8c8a 0x1cee2c1841b15a2 0x1cfc27d89611a09) (w 0x1ea428c89730ea2 0x160c39d881b0e96 0x202c42187c310aa 0x2e1442988511052)) (q (w 0x10c3228b1d0abe 0x1cee46f83990bd6 0x1d2e17f82471335 0x1374318832f0b89) (w 0xcbe3bb87510e6a 0x9ec302845d1299 0xe141c1874b0fba 0x1c8c164844d0a76))) (q (q (w 0x22c229dc8510dbe 0x1f7417a820f1402 0x18445de863110a6 0x224229dc53b0eee) (w 0x181659084f31516 0x1a543a386110acd 0x1cdc2e18b1f0256 0x18143bc877b0ea6)) (q (w 0x1c8c39f844d0282 0x146459b87190dae 0x68c458460583e6 0xcbc59084f3149a) (w 0x1ea428c86050eee 0x14f442a8b370a76 0x21444058843186a 0x17ac021882910b6)))) (q (q (q (w 0xe6439d88df0c3e 0xc7c31f453b8f86 0xe0c27c453d8992 0x1a5659785c48c0b) (w 0x1a5236bc20f0475 0x7b419a46958836 0x2af40ce46df85f6 0x2c243f680328e77)) (q (w 0x145c363474783f6 0x1b1e23982b08a2f 0x1bc666f86f10ef9 0x2fe2243c4c9090d) (w 0x14ec10485e90a06 0x46a3a5c5eb0086 0x2dc44b8ce7193a 0xb545ad81310566))) (q (q (w 0x30cc0cc80050412 0x17ac021853b0e96 0xb545b188b08237 0x216c1fd88508263) (w 0x6f41aa43fb850a 0x334a3a5c267026e 0x12843b9892f0752 0xf0421e84790e2a)) (q (w 0x178c60e8b5500a6 0x14404384788753 0x82416982230782 0xe6c1954087817e) (w 0x21c0ca8995145e 0xda45fb874b0752 0x2c41480bf07f6 0x13bc27881310cce))))) (q (q (q (q (w 0x14ec104811b0bc6 0x2ea2043c5eb0086 0x14ec04386f50c8a 0x1e6a043c5eb0086) (w 0x30a208dc8170206 0x1b32098c59d032e 0x30ca040c3190102 0x88e29d80870da2)) (q (w 0x2f4159897905a5 0x4c4614859b0066 0x4c610484f10332 0x10c043837d0445) (w 0x161431840878bd6 0x1ddc39182c88447 0x12b411143698c62 0xea60438c3e8447))) (q (q (w 0x122c458813319cd 0xd5467343fb800a 0xca445882df036e 0x82416a86450c56) (w 0x10c29d83a9185a 0x2192043c0870bd6 0xea229dc86d0c16 0x21c2f5804306fa)) (q (w 0x21c5d38c32810f 0x17ac0218ba70dea 0x248411143a9810e 0xbd407d8585895a) (w 0x197416783430696 0x236c37882808b3b 0x1c64391873f136e 0x12b411185850eee)))) (q (q (q (w 0x922140c28b0512 0x88c14087770e46 0xa2414580e705ea 0xea442d84ad0b3a) (w 0x11a445881bb184a 0x21c2f580430cba 0xea461d88431052 0x12244fa80e68377)) (q (w 0x88e1858651059e 0x30b2124c60b10c1 0x10c1d481bb0446 0x21e1cc80870bd6) (w 0x327a0ddc20504cd 0x7042a842238d8e 0xe660df813a8503 0xea610783171701))) (q (q (w 0x1c2234cb8b08f1 0x9ec563407181be 0x16760ac800a8b0b 0x1b1e477891f0d99) (w 0x1d322b3c7490acd 0x20243c687c10572 0x1fea368c7f3104e 0xf8c21441ad835a)) (q (w 0xdb21d8c3b30762 0x2d7a00fc01f0dfe 0x2bb43e143e38cb2 0x85454b46f18f1e) (w 0x175c0ec82008deb 0x244c15947158bc2 0x1f6c4ea87a68e93 0x5b23a5c7f31012)))))))))) (q (q (q (q (q (w 0x2c1ce819d07be 0x1d36017802d017a 0x1df6416860b1061 0x1c223d3c30b0c7d) (w 0x2a384c02d005e 0x1c2405e848319ee 0x20b623f8c328fdb 0x17fa46dc9a710a1)) (q (w 0x116e22d8ad30a82 0x1fa43e786d30f35 0xbac00548df9066 0x42e08588509227) (w 0x21443ee8cdd0f51 0x253639f89219036 0x249a085c10b1035 0x2e3c61f4927842e))) (q (q (w 0x258661980870cb6 0x1e3c678824b0f85 0x1d224b2c7dd1052 0xb1412543dd87ba) (w 0x205c3f487cf0f36 0x316c4b2424b9066 0x344159424b8496 0x21c4b08182858b)) (q (w 0xea613d83a88307 0x1e3a476c28711d9 0x1c643be843d00b6 0x21643e18aad0ee2) (w 0x23642d785611016 0x1eb23b8c4bf0c76 0x25343a889730c16 0x13415081350216)))) (q (q (q (w 0x11f424082ab10aa 0x16bc2b0880b10b2 0x2b2422d877111b2 0x18ec2c08add0636) (w 0x12fc011847f0c9e 0x8c1be80870306 0x1360438183097e 0x3c084809b0759)) (q (w 0x16bc27385770902 0x180c29a88d90842 0x11fc02684590bfe 0x193c31d88e31592) (w 0x12fc0118add063e 0x1432011c183010e 0x1422026c50b0816 0x142204dc4070806))) (q (q (w 0x1dd2084c50d0936 0x23cc585410b912e 0x9ee13d8a1a8307 0x1f5c0c1c4ad0305) (w 0x1b4a150c8271066 0x1ee43e98785095a 0xdf64028809102e 0x60e42d81830fb9)) (q (w 0x122c44b81910445 0x88e24488ad1162 0x142c0ad811d19f9 0x10861118c3e8817) (w 0x28d222dc5b915d1 0x11f6274848912d2 0x335a240c0230842 0x16e2273c391152a))))) (q (q (w 0x1586286850903c6 0x8c2bbc7ed19dd 0x120624086e3187e 0x30fc50882230dc5) (w 0x1af2240c4810046 0x2af445841f383e6 0x13b400580bf0906 0x8c24085e509d6)) (q (w 0x1e6436987cc8903 0x242a369cc430fce 0x8a3a8c0e70cba 0xe3c44a4771946a) (w 0xeeb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396314603143186),(7,129758010237125),(10,76775977033006585518301337),(12,1117025214377279707),(15,2804229396314603225116),(17,136904634491092),(21,222656339492894),(27,188022796754963),(29,188022796804115),(30,15975263202939601338387),(33,8486511200633676578936),(38,1044962122311262374),(39,1071985917487964323),(44,10330469444392132485142),(56,116560313385109),(62,41210003132221906298417061860935516322),(64,9187320822455136936083),(67,1121522766086627540),(71,29319587364915352441364505),(76,1148557009375420597),(77,1044962122311262411),(81,534854176828936405283429826696),(83,70729097265500169176367258),(93,8080547703229284343963),(96,633898146602654643219580125360),(100,1148548761762848927),(101,11806208975238511067165),(102,186922681475101),(104,116558635663509),(110,343041682346469918873851497681319313457299),(115,9335174003719872667816),(117,77682892889257429654266031),(126,1585320401457127455),(127,93699573304412208104112187),(130,7139687984254185886966741823848471),(132,8560329705973794521246),(133,626468692461645542823340433564),(141,9371810764144247578657),(143,819753550150434983),(145,71939794188730202393526444),(149,1387144422915153961),(150,9335110967620149985426),(151,71335294173751263377039523),(152,8892389109849510027427),(156,4746633558828370686730265003573395),(160,13208364209916566904867),(163,13208377720715449065507),(169,62266690297158011813347483),(178,1148548761762848943),(180,1148554810351927471),(181,89464347849000257130405926),(182,7527140881267734954138),(187,14228717765),(188,64080005239605309669081234),(189,65289669010055928265121957),(192,1148557009174118593),(193,9371765705056283312193),(194,932350688801276086),(195,5679668967948992883933763276242966),(196,7010609527555859275949),(197,84633072379160258322825236),(202,71032767724088454567911571),(207,1153054011328929968),(208,138553499222189),(211,61150978456985183217012938381191389221),(212,1153061708514549982),(213,13577312605488242360365),(214,767595368392479715489584840816),(216,5152356028814254252100008828117045),(221,1053941830285353125),(225,131957099724859),(227,105565196853305),(228,1153058407294886057),(229,1396146674501820463),(230,1148550412104114359),(231,1396176911138742319),(232,93695846661227923003342903),(243,9334908288042316177562),(245,61146779990770796269605926965264760860),(247,6491103965106261146749767719919624),(249,279794096210731191209044549670),(250,986399931912011934),(253,1148547112294113455),(254,1153061708312797359),(257,1139539913039569059),(258,8633891473697612832933),(261,1148557009375158447),(262,1148557008100139198),(265,124259512279187),(268,596758131666383892810003243195),(270,3800349064997367988247),(272,1148557009375551710),(273,9335110971468977520827),(276,75264303276668684913254568),(283,1396146674501804054),(292,138553901015142),(293,628937620109782233397911855166),(299,9408979020803646800030),(300,1148554810351952047),(301,51177569990189324513080893085417979932),(303,11363739317399145783337),(304,544982288182976537),(305,93998151876082978835996697),(306,756688308402659385),(307,11476992165),(309,1153058407294886041),(313,869295345141883030),(314,77077286011074076956958876),(317,9187518984687434784937),(319,12618626915187398492254),(320,138554573168829),(322,1153058407294869673),(336,628941247625110801746347212865),(341,15101288620),(351,1085496718383702214),(353,4464548950739855515677),(354,64080005257618059313741973),(356,188031925026910),(357,112163139592379),(358,539799590273130441112164728978),(361,112162871140533),(365,255944016036588906610451510211343328853451784709324841),(366,112163139592373),(367,1153060607526084773),(369,139101912703165),(373,5111716931694100839933007115747475),(374,14228742341),(375,12544740833311136612406),(380,9445881505703886545070),(387,77378779596215884910551200),(390,77378373727311667630825632),(403,1144019871287689398),(404,131957302050973),(407,8518926504459893220884854073851969),(409,106663836426386),(416,76472601789873624123146395),(423,188022797148227),(425,138553499009120),(426,986391685037899923),(428,549711573879897606298606723251),(431,126459072594119),(436,8486403063658238951486),(443,8781708649257691160783),(446,5152286700545276947099505790550076),(447,633898146676441619514552549552),(448,252563646918799811048087240722),(460,130304208863397),(461,1004406083547447455),(462,67103463590368790980288686),(466,139654889898068),(467,869298094726373530),(468,1121499123834806441),(472,594281344819634416248291901576),(474,70126184012815930005946504),(481,1153058408905498777),(493,131956429430987),(494,66195846807381092649484442),(496,1148554809949610209),(497,1139547611097129129),(499,9445818464106941358256),(505,13577312604388730855503),(506,22951878678),(508,22952140879),(509,626472923591302200537109643427),(510,2810198824906138932381431738359799686991593631),(517,39549238965625904945682279631582281891),(521,1693489815441162361),(523,111225344864161332294426697),(526,1148554809076883639),(528,9372085524409689292987),(529,77077913389546309835964623),(531,1148557009375445175),(539,119860996235427),(543,544992735221284884),(547,6863008542919232012345),(552,4706034071855631743377242430300185),(553,1017933925329576098),(557,2832533601332428928029258531654884059262599330),(564,70730351788228314702299290),(565,1121528811856789657),(573,999919527894032538),(574,76473081508826525015326907),(576,5152348606010902725201801980133563),(577,9298158932676165722259),(579,77078319145840743074250911),(587,138553499271380),(589,131405465313438),(602,188023401308239),(603,139653010899039),(605,38084705520614419095470110),(613,139653010940122),(615,12544632748019658670165),(626,13208350699117684908079),(627,71032915225973005248348306),(633,14093884486097931083823),(641,129207314702514),(651,111225344864159132801376304),(655,9445800424966601441440),(658,131954818482281),(668,12544920993788905619481),(669,138554573144176),(670,1153061707037761695),(673,72846451587898181663735954),(680,138554573168812),(681,3800380598991456624663),(688,628946084140271246017618886854),(691,4575283480918569091100),(693,1148549310444986551),(699,5111751598851678944365505163018427),(700,7261382444898779569087552174874647),(701,1040435979809628329),(702,130307833209004),(703,1144046262788341919),(706,1121515067961434281),(710,124258908299445),(711,193520556580895),(712,631425591512845717163984273591),(713,186922681409565),(714,33854018603831621241389086),(718,873798944769237138),(719,1148557009375518942),(733,8486367063999016386617),(742,1148550411768807614),(745,8781708649257691111597),(746,767592344971126034494074978376),(770,1612349146718330947),(771,1153058407294771353),(782,14499708363665591451706),(788,72544330885518759822844067),(800,5030592242923957305944472466817176),(815,139104395993269),(817,139103993340097),(822,213859441066002),(823,186922681409561),(824,216058464321554),(825,216059135492124),(826,218257487577106),(827,220456510832658),(828,343044507239815641117723308692880459530281),(829,224855362748446),(830,544968544019193892),(831,194071923327032),(832,3481897),(833,544992735221162009),(834,3547457),(835,436900845263970329),(837,3252489),(838,213310356422684),(839,2878034374362090684444),(840,217708402933788),(841,220457316237342),(842,500914421684384457403976454189630320001052),(843,3514711),(844,213860246470686),(845,1148549312391004318),(846,217708537167902),(847,3547417),(848,3416379),(849,1148557009375371445),(850,3416411),(851,3219733),(853,1541641414099589639752234892959762),(854,23576045938027306682605586),(855,3350807),(856,1396151622572630041),(857,3449113),(858,3514649),(859,3219787),(860,3186971),(861,3219739),(862,19647332235249081842532390),(864,23576414872910430543773720),(865,1139547611097424059),(866,96717644530287048760139807),(867,9187406390848056967318),(869,633902376736029476273035395222),(870,1121500773102297238),(871,3547433),(872,762638771867976949219611312224),(873,5152356028813885443334719178186812),(874,3416373),(875,855786745887121574),(876,382838957433856020),(877,1058466322244468931),(878,628948804481619792116703568041),(879,96718234826095758131191840),(881,1135039063399334100),(882,3547447),(883,1139516821147672730),(884,37479504587904174864564252),(886,71939794188730202729177243),(887,7464728953445484798667905785438274),(888,810731504199704641),(890,129206710657187),(891,1148557009375559868),(892,42540346739769835246673707081862905992),(894,3219781),(896,2679109),(898,3252551),(900,8670969634170376511647),(901,11364059124102127386677),(902,4787230565383721957163943314432159),(903,1153061708111552687),(905,96718529974004236287385648),(906,633898146602654634422681567400),(907,23690125332),(908,3449173),(909,3023189),(910,14698586239),(911,732894659248564768110910160904),(913,3449175),(915,13020618931),(917,96717644530287597978984473),(918,1139547611097014425),(919,631425591033135778060691587231),(920,508963389252026441),(921,67103463608383189422661794),(923,3514721),(924,113262651236539),(925,579413369261873683508621492378),(926,382841706414252057),(927,3449191),(928,3481959),(931,9408974513905283350715),(932,846779546229661850),(933,767590531287221683573232558176),(934,38884422113916874841668454775302381714),(935,1148548761762881719),(936,9335174024610794946747),(937,3481969),(938,22952861790),(939,140202833617055),(942,544988887534542873),(943,1396149973036736537),(947,1071985916682657955),(948,8744571940339027574932),(949,1017930626794692770),(950,3416445),(951,855786745685713044),(952,1121521116483584146),(953,3383679),(954,69823804997469932564807875),(974,864790095776915513),(975,819754099503210553),(978,8892389092256921264297),(979,1153061707239137467),(987,487303126885849979620981401390401326383122),(1002,584378731273516561667997401258),(1013,824258248618221716),(1016,14631256171),(1025,136905372803144),(1039,631425893486037194940754911407),(1046,17047494875),(1055,17047716058),(1060,1941693),(1075,138555110015096),(1076,7010587002960048496790),(1077,17047568570),(1081,9445881516150119317662),(1083,136355549855849),(1084,864790092622274615),(1085,864791196093849657),(1086,58035376137026914900451385),(1087,8855473099851233566804),(1088,7084369471803746623542),(1089,9408974513905283481787),(1090,206716307120231),(1091,1080995317913796767),(1092,8523301092793580413097),(1093,1693419987928932408),(1094,6826119565520749650066),(1095,215509513912350),(1096,3800349060048760324114),(1097,31132717844420014532444178),(1099,139104127639708),(1100,544997684500291657),(1101,3383607),(1102,1071985918628880557),(1103,1062978719374139562),(1104,13208377722364784074790),(1105,140203773485214),(1106,846777347407716521),(1107,8892402629444485013660),(1108,22952468574),(1109,13020651699),(1110,139101912670395),(1111,1139541013624758459),(1112,16980336812),(1113,120410684539026),(1114,14698569890),(1115,423385097908428825),(1116,129208120131762),(1117,1071983718196240547),(1118,1148540515224240286),(1119,140202699612334),(1120,77078356129423425445265579),(1121,11437445230550160171049),(1122,1396149973103861785),(1123,4543809454630866704214562509619350),(1124,22818234453),(1125,70126220825230486764150952),(1126,71637488735172821102379162),(1127,8264952076524132671509),(1128,3800380596242677555223),(1129,4464580473188065386516),(1130,1148557009375576286),(1131,1148557009375445199),(1132,140201558532283),(1133,1035888394414833737),(1134,66196474005686798230347930),(1135,628937619740838329329558208572),(1136,1148554810352320734),(1137,131404995747998),(1138,1121523314097201315),(1139,9445872475962764271764),(1140,1148549312122773662),(1141,1040432131384615062),(1142,1148554809278111897),(1143,1121496924677259414),(1144,1121528813937238197),(1146,1612476690067152975),(1147,1153058408301600951),(1148,1153058409375342775),(1149,1121523865061073065),(1150,3416405),(1151,1153060609002741948),(1152,1612355194434936905),(1153,66526158192660),(1154,8670969634171383210138),(1155,8376890210368387790353628871901202),(1156,1148524020133961878),(1157,1153058409308233897),(1158,8670969634171383308442),(1159,869297544769233046),(1160,1139515171880214682),(1161,41875185104438074080762726638165442708),(1162,544992735221284920),(1163,3449209),(1164,139104396091548),(1165,1153058408301519029),(1166,1153058409979633880),(1167,113262516822174),(1168,1612415123859095720),(1169,1153061707843354831),(1170,1148521271623344282),(1171,986392784549527699),(1172,71939794188723605458084010),(1173,1612349146718330953),(1174,8597038522895112151190),(1175,3383639),(1176,1148554810352296158),(1177,25300811846),(1178,1153058409375244441),(1179,1148554810352017561),(1180,10330428913095199105044),(1181,9445737374571684036767),(1182,193520556793888),(1183,206716306726967),(1184,206716306726965),(1185,77380587593311189900656816),(1186,1148549312122568862),(1187,71939646596776409353797790),(1188,1153061707239137463),(1189,1153060608667246785),(1191,77380144830941916288123055),(1192,14228693186),(1193,111225344864161882050142255),(1194,119860593516738),(1195,1085495069048692899),(1196,188023401332809),(1197,188022797033503),(1198,8781690634857973596329),(1199,11363739320698083385380),(1201,1013432526403387566),(1203,29319329160039565072105505),(1204,70730351788226115544768659),(1206,1153058409979224233),(1208,193520556793936),(1209,111225344864161882050142249),(1210,25300811798),(1211,188022797033497),(1214,2810167),(1215,1585320401456832533),(1216,1071986469458731210),(1217,1585329197751713865),(1218,13208364209916567019561),(1219,544997683829129289),(1221,5030565002197725974164590453653668),(1222,959370086870974611),(1223,140754602672239),(1225,13208377722364784074822),(1226,855787295844245658),(1227,1148557008100139191),(1228,4464580493531580735513),(1229,93695551400730004187185207),(1230,572010483352526873),(1231,66527433498692),(1232,68312057278507104712540306),(1238,124258908332215),(1239,1153061708111864030),(1240,855786745819873430),(1242,1148557009912447198),(1244,65288783480752204265234568),(1245,24092852294),(1246,631425591512845717163984273595),(1247,1139543212782231701),(1248,36391916720970024906764650704704594066),(1249,9445818464107209793712),(1252,1153061707239055519),(1253,1148531167630713006),(1255,1153061708514156719),(1256,12986944728737325310021),(1257,11437274092115052650534),(1258,11437445232199628939305),(1260,64079857656643871470452882),(1261,1148554810352271576),(1262,923343489412317364),(1263,16980385964),(1264,16980287660),(1265,1697890048626040868),(1266,1076469725167837367),(1267,1058450378654703779),(1268,13208364209916567019555),(1270,954846689523851287),(1272,116560313409685),(1273,1153060608667033787),(1274,77380439852725414145786025),(1275,3121495),(1277,873801142920011931),(1278,113263322398919),(1280,9335110951675620638893),(1281,132507057873052),(1282,1058458075168858268),(1283,132507192090782),(1284,574474002033287802400930152614),(1285,855787295844221085),(1286,9445602264933326889115),(1290,9445818460807802511536),(1291,9298167936027264000180),(1294,1139547610761666747),(1296,136347026006057),(1297,1071984270166769859),(1298,122607761547410),(1299,122609707712663),(1300,129206912049330),(1301,17047716026),(1302,9482711950605160300746),(1305,127008828047506),(1306,15504007314),(1308,828761849185181853),(1309,16913350842),(1310,8892402627248079315142),(1312,8670987650768714547362),(1313,8892402629447102578844),(1315,1071983718196175011),(1316,819747501359702073),(1317,11437526295343385714710),(1318,34155733437280435375947804),(1321,14499618266382263214146),(1322,23576414872910430543740949),(1323,15034171487),(1324,1017928978265587907),(1325,69520245219352135603650710),(1326,1153058409375260825),(1327,1153058409308299417),(1329,70125556787483129102762137),(1331,96718234826099056934559785),(1332,1008926177527169213),(1333,96718530190178667869995049),(1334,1153060608600088764),(1335,1153060608599883932),(1340,1531270607113986067),(1341,544982287914541075),(1342,20106297634198736015212106583418060828),(1345,102266125508775),(1347,6896229738623997239905925789351954),(1348,42206883551859567470766568871793246362),(1349,186922681409555),(1350,12988048112296707432469),(1352,8781690634857772146863),(1353,1058466322579734674),(1356,129206710624419),(1357,141304224751680),(1359,117112149917858),(1360,9482765995450090406090),(1362,131956831412335),(1363,111225344864159682557222981),(1365,139103321989309),(1366,1711436585125814325),(1369,1121500773102297254),(1370,1148521271623344298),(1371,75262532177552482250195093),(1372,117579473290164895983525910),(1373,111225640025578958186094633),(1374,855786745484386458),(1375,126457663250629),(1376,139101912670389),(1377,7859159753297432559769),(1380,1148554809076883643),(1381,9187528014427953094850),(1382,75264413961645524434567334),(1383,3579091735398232530969),(1386,1004406083547381919),(1387,1062978720179380399),(1388,1148547113099509926),(1389,1585329197751689289),(1390,1148554809278423230),(1391,933440945834332964457156190271),(1392,102770500966292360578662429),(1393,186922681638989),(1394,1148557008100188353),(1395,66527433375766),(1397,589329584920792334980951113890),(1400,1396151622304178207),(1402,9372022455321329320094),(1403,71335294362929935181734050),(1404,8670825501388973662362),(1405,7121285486749557342374),(1406,96725429056287803458363437),(1407,911158025127196119508502192169),(1408,1139513522209980564),(1409,20871430166),(1410,11363464596172608692259),(1415,188022998654998),(1416,1148557009375445182),(1418,188022998655046),(1419,10403119255),(1420,1148557009375183023),(1421,1153061708111863998),(1424,1720444884026400799),(1425,1062978718233223331),(1426,75262569062031781549850772),(1427,4464580473187998277668),(1428,119859586490514),(1429,102266259726501),(1430,104466155389085),(1431,34155032438498081972142108),(1433,1585320401457127453),(1434,11437274093764252966950),(1435,3579091735398232530973),(1436,767598993767958985974502326310),(1438,13020602547),(1439,1153061707843117231),(1440,1148557008704118959),(1441,1153061707239137439),(1442,8781695141208057569449),(1443,1085494518957334697),(1444,139104395993275),(1445,7859159754946901352601),(1447,70125372288515545213763736),(1448,136901614280841),(1450,918837140670292132),(1453,1139515171880214698),(1455,1153058409979240617),(1458,72544257098550713670836428),(1460,6490965352094321722996128225886240),(1461,1121523865061089433),(1462,1153061708312879291),(1464,1148520721666203814),(1465,140201558532279),(1466,139102919303355),(1467,1917053),(1469,1153061708111790287),(1470,1153061708111470767),(1471,1076482920313839767),(1473,76170591776986187913904325),(1475,67103463608383188885553298),(1476,7084410014100092207255),(1478,8670956116225205797063),(1479,1153060608600137915),(1480,8523323606392395554974),(1482,140201558548671),(1484,74961665934849711573115017),(1486,1148544913472209071),(1487,107212988154007),(1490,9445818463006825767088),(1491,1139547610694770881),(1492,1153060608600137909),(1493,1153060608599826522),(1494,860289794953273506),(1495,71939794188730202729169068),(1497,767559398163359709213340713015),(1498,767559398163359709213340688439),(1499,549702808134476043133176184978),(1501,139654890127472),(1502,14093884489946221781047),(1504,9335124487216131555484),(1505,75264155603631956639121576),(1506,1067454278904684692),(1510,9335137999664885350570),(1511,9408879922918737649830),(1513,8043627195683594125458),(1514,126455112474729),(1516,1153061705091473566),(1518,139102516650171),(1520,1153061707843092655),(1521,9335002860335821774996),(1523,1153061708313141441),(1525,9445881516148173267102),(1526,139102516650165),(1527,1153060608667197621),(1529,1121513418693992617),(1530,136901614297225),(1533,76473450488723102208770201),(1535,5030592242923662081461603888447636),(1537,140203773452446),(1538,9408879910273146044591),(1540,1148547112495603902),(1543,113262516986039),(1545,7010591510958125162646),(1546,1148531167496429742),(1548,70125519893996081396629640),(1549,6936804533563641110676),(1551,1148547113099706558),(1553,1153060609002479789),(1555,12215083159),(1557,72846562340430665466871964),(1558,2064618),(1560,524943402849046212464709173394),(1561,2081020),(1562,15033426015),(1563,127007687327907),(1564,25234964584),(1565,17047716074),(1566,1917055),(1567,2081002),(1569,1144052858850607199),(1572,1523837),(1574,102265185853589),(1575,2080954),(1576,1062978719843868847),(1578,1040455773703495846),(1579,105564391481393),(1580,127007687401635),(1582,76473450493255290950525104),(1584,986394983572717723),(1586,6936791021115222990996),(1589,959373385405841557),(1590,100067638714425),(1594,4464494907544125743129),(1597,2064570),(1598,1693419987324641335),(1599,918837140468826260),(1602,8670969634170376544442),(1603,99517749035165),(1605,136353669775428),(1607,8634062630276407222431),(1609,628941247625155876230091751518),(1610,63475763668198435427893396),(1615,8707921672961711890605),(1617,139102919368898),(1620,15705268437),(1621,1523839),(1622,8228198220861722239142),(1624,138555109621880),(1625,1058459173740961950),(1629,7748447747163028619411),(1631,9408879933363896836265),(1632,131953878605936),(1639,5030513005693503166717893411012756),(1640,7822284278442500808763),(1643,71939609590682877617750162),(1644,1917114),(1650,106663500800151),(1651,616558219569349973360910762130),(1652,8670929096825860694165),(1653,9408961004756608204985),(1657,1040446975664078994),(1658,124258908332213),(1659,1058450378587398298),(1661,124258908332179),(1665,1148554810351902895),(1668,571996610686721521227194974366),(1670,864783495552507959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f467a8a170561 0x168c24d8433033a 0x14a428685090016 0x1df636181a10046) (w 0x2c05b88b51209 0x15de24185771406 0x7541f583e50bb5 0x168c05b850b093e)) (q (w 0x1df41ad839d08f2 0x14a42bb800b0866 0x75636184830046 0x231a1cec46b13b1) (w 0x2acc1ce8287010a 0x14341c880e105e6 0xabc15a8119023a 0x255c01980bd157a))) (q (q (w 0x14a40ea8009042a 0x75636184830046 0xe2c0fb85a306fd 0x6843a681090066) (w 0x8c29485770016 0xe7633286c30906 0x1804145833f176d 0xcc05e82af11f2)) (q (w 0x19941ce821512ae 0x120c011852903aa 0x1d9c61d41d58d86 0x1684284838f0016) (w 0x8c2948a3503aa 0x75624086c30906 0x11e4085835b0ac1 0x10cc2f482a70916)))) (q (q (q (w 0x10d467d433f8016 0x42e085800a873b 0x116c0f281e10a21 0x122c085800b06b6) (w 0x17a44d682a708f2 0xe74459839d067e 0x1fa40f987b28217 0xcfe43788170f9e)) (q (w 0xacc15b82d5187a 0xbd409e8151023a 0x85461b8203181e 0x116e01181d50216) (w 0x116a235c1e50b71 0x142c48f8309017a 0x85461b820308d6 0x116e0ea80230216))) (q (q (w 0x2f408e8b750565 0x14bc1c88cd70a22 0x30dc101846b08b6 0xe740858009042a) (w 0x8c23e81d50046 0x85c3a482ea8217 0xf2424f800b01be 0x33d423c8a1707be)) (q (w 0x247c471850a8407 0x10d410142eb8212 0x80e05e87090016 0x127c62880df1225) (w 0x11e41ef83c90dc6 0x227a22dc10b03aa 0x2fc154800b0dc6 0x22d408581d508b6))))) (q (q (q (q (w 0x33d41fe445b987e 0x20540f987cc87fb 0x18245dd87e70f62 0x1434472813d067e) (w 0xa8412586d283e7 0xdec1c8845d06fa 0xb4c314858103e6 0x8c2ff80090782)) (q (w 0x156a0f9c2b70cce 0x66415981f31092 0xc24607821505ea 0x30ec01182eb017a) (w 0x8c175830907fa 0x75422d82150216 0x2e441cc8ad683e7 0x8c67a83fd0066))) (q (q (w 0x21243ea424b842a 0x141c09281bd0276 0x139c05e82b30c52 0x1408581990496) (w 0x14c422d82150012 0x30fc01181f30a5e 0x25a2085c1d50e72 0x1dc409dc0bf08f6)) (q (w 0x8c08585e309d2 0x17a41ac800a8217 0x75408588b5073a 0x6360c682b2837b) (w 0x85424488b1115a 0x101c20188ba83e7 0xf1c2d5804e8497 0x6f40118c3f0543)))) (q (q (q (w 0x13a461f410b8216 0x42e0858023037b 0x127c0ce80e106a9 0x80a1aac1a1067f) (w 0x80e01182eb0612 0x14a410188b50431 0x75461d86c30046 0x210a101c10b0d86)) (q (w 0x2cd20c1c80b0306 0x1f3440a844d12fa 0x182410ccc430fce 0x303c09e830910b6) (w 0xa84285837b05d6 0xbd40988597057e 0x1b0c011852903aa 0x1b0c61d82030216))) (q (q (w 0xee419f41318216 0x4ec23c81a10062 0x13b42748a35017e 0x42c36181310bc6) (w 0x155a085c82d0046 0x20a2098c1910ada 0x26b40b041a18e16 0x1f743af878e83ab)) (q (w 0x57454442038f86 0xbc2f388b508ea 0x26b408f433f8062 0x1424298833f0bd2) (w 0xc462a8409081a 0x142a08fc10b0046 0x2a4a19fc1db03be 0x16b40cb855d124e)))))) (q (q (q (q (q (w 0xbac4b18c3b06b3 0x8c08f810b0982 0xe6639d82b486fb 0x1824649439d9156) (w 0x21340d887cc87fb 0xe941bc801507fa 0x5625086db07d2 0x37607a80f701b9)) (q (w 0x5601180151195 0x83c00a837b0305 0x285c2aa82af0b02 0x37400583c90dc6) (w 0x33d408580bd01ee 0x42c2688c3b06fa 0xf7200ac37d023e 0x157423b83c90502))) (q (q (w 0x60e56b85ad032e 0x47c0858c3b12c6 0x141436d41b18046 0xf243718555001e) (w 0xcc05e80dd0016 0x540d88c3b0306 0x8c67a811f0216 0x22d4007c02318b2)) (q (w 0x14bc1c88a46802b 0x64c15a82eb03ca 0x16e456641938066 0x3dc15a8cf7023a) (w 0x11d400a8193005a 0x8c00785e70866 0x1342007c11f0216 0x108200ac10b08fe)))) (q (q (q (w 0x47c085801501ee 0x1034284400f801e 0x1b0c61d40158812 0xca0d8c00f023f) (w 0x1f9a140c2eb06b2 0x182410c881505fe 0x11344fb8aac8433 0x86440b87cf10ea)) (q (w 0x285c2af839b041e 0x37400583c90aaa 0x4f405b82810982 0x4c4285837b1856) (w 0x33d40d88597057e 0x5436184a1116a 0x8c085800f0a52 0x3dc67b8c3a81bb))) (q (q (w 0x3744ab8033017a 0x3c29486c3002a 0xca007c10b0046 0x315206ec0150306) (w 0x2e9c0c1853103aa 0x2e9c06e81830066 0x8c085800f187e 0x374150803281bb)) (q (w 0x2e9c08580230306 0xaca06ec00f187e 0x64c45a413184ce 0x10cc2f38023097a) (w 0xa84268418388ea 0x10cc21a81830016 0x42c0118c3f01ba 0x3dc3a88c3281bb))))) (q (q (q (q (w 0x42c06e800f0046 0xf9c270830681bb 0x258c2d181f7129e 0x42c00a84d1002a) (w 0x8c06e85290cca 0xb41ce4015801e 0x64e36988308307 0x2baa08fc11f01b9)) (q (w 0x26b408f859719ee 0x1b7407b80bd005a 0x8c06e8529001e 0x47e08580150982) (w 0xadc46f86090325 0x23e4300839b0516 0x54260811f0bce 0x14a4361866511e2))) (q (q (w 0x1284011800f01ba 0x3e01181bd0216 0x236200ac8490bb5 0x8c25f864f1246) (w 0x142206ec00f15ba 0xca085c5b3071e 0x2c08582eb173a 0x64e1f28428823f)) (q (w 0x3c0118a35023d 0x1ec433c8822823f 0xa8461641b1902a 0x8c00785b3136a) (w 0x2e720dec11f0066 0x26d41aa41d5863a 0x11e42d983c70772 0x1421a80bf0066)))) (q (q (q (w 0x866011800f03aa 0x2c3ba89b51705 0x3c01185b3116a 0x8c00781d50066) (w 0x86451a80dd0432 0x202a140c02301ba 0x2164414828b8de2 0x2940688227060f)) (q (w 0x6c05b829f021a 0x6c051830686ab 0xc1e51c810c8147 0xdec15b8b770361) (w 0x45c08c85110566 0x28c18380a513b2 0x17dc2fc808906aa 0x248c15089b50c86))) (q (q (w 0x13b410a80330b66 0x14c4297801b0502 0x75410c81bd0a26 0x28e06e800f0046) (w 0x16d4005838b1445 0x23642da840a814b 0x6c627682150066 0x2f840dec6451859)) (q (w 0x8c019831d03f6 0x28e00780a3098e 0xcc1c885b5148d 0x2f8445e42a18012) (w 0x8c328830b1592 0x13ac2854307801e 0xcc2da800b02be 0x3c011811f098e))))))) (q (q (q (q (q (q (w 0x2f8208fc3070146 0x131c0198c050bf2 0x83c011811f0502 0x3c18380a30636) (w 0x2dc4675850a823f 0xc6c276815d1806 0x30141388a1682bb 0x131c5ec80330c8a)) (q (w 0x2fc10c8927055e 0x83c18d815d023e 0x8c18380dd0146 0x340c43940a3801e) (w 0x28e00780a30c9a 0xc7c29e8c1f0379 0x8c00780a30992 0x3762d6855c8147))) (q (q (w 0x2d0a08fc5ad1689 0x296a0aec6510992 0x24320dec31104ee 0xd8c4d04219898e) (w 0x11e423480070012 0xa06192863901de 0x2362183c1bf0ed1 0x2fc10c43558b5e)) (q (w 0x7ec243800b0066 0xd66017872e8433 0xdda1b1c0db0219 0x86401984ef0b5e) (w 0x1bd41ac81fb085a 0x2afc1d84219885a 0xd8e1b189b886b3 0x1e3a1bbc4eb0721)))) (q (q (q (w 0x6cc15943798206 0xb461048c7f05a2 0xdf62f48c371465 0x215c40d89871085) (w 0x42e275810a871f 0xe7627587750065 0x20221d2c06505a1 0x143a1dcc7db13a6)) (q (w 0x16d40aa850b06ee 0xdde32a8b3e82ab 0x2c6a1eec5211035 0x13a406e8a2d03ba) (w 0x2c6c2e7855681bb 0xe4456c891f03b6 0x16a427480dd0792 0xff63a0892081bb))) (q (q (w 0x102e42889011035 0x2082210c7610e82 0x8f2216c5150a36 0x260c436445b84de) (w 0x1d8c39b884d1046 0x1ad40c5446b8bda 0x11ee2fa818b8ec6 0xd9223ec53f169d)) (q (w 0xf5426b43658716 0x120651a836487ab 0x24e2241c3210485 0x1f9a128c10304a2) (w 0x622243c7cd164e 0xd6c2344189863a 0x1cac405449f8806 0x210c3c787a918ae))))) (q (q (q (q (w 0x86463d44bd90aa 0x90a10cc4851952 0x56619081590422 0x62108c79d0be1) (w 0xc7c32144c18a56 0x139e24f847889c3 0x141e3ac889b0405 0xc460f84e905d5)) (q (w 0x24cc2f6451b805a 0x10f410f87bc8a57 0x1422b0c6d511fa 0x2372028c0531152) (w 0x79a23ac5e708ea 0x19ac0f3c8b108da 0x217a236c31d0c7a 0x10b6216881d0a42))) (q (q (w 0x215c43b84210bd9 0x108623685810b6a 0x2084236c9d10899 0x24bc39b8843071e) (w 0x17b464587590ec6 0x144c0aa8524871f 0x131c2508857071e 0x24bc13f45258432)) (q (w 0x10c21685ed0eb2 0x86425084210a4a 0x76c45682b084ff 0x12042888477077a) (w 0x85c10a800b0716 0x15821dec4750bca 0x2fc3a482b700a2 0xc7423a84a106fa)))) (q (q (q (w 0x1d6c299879d0432 0xef42f68759125e 0x19ac10c8c8b06ce 0x9fc2da831d0c7a) (w 0x143c1bd893280a3 0x6c4052892703b6 0x9fc26484c700a2 0x12842f6831d0b6a)) (q (w 0x202c499894080a3 0x249c0ed850f06f6 0x144c3e181b1014a 0x132426384a100a2) (w 0x215c18e85b504fe 0x6c630c87f480a3 0x1f72028c05119b1 0x1cc468813d1362))) (q (q (w 0x113c45083850706 0x1d843a08851089a 0x214c2f68759125e 0x336413fc31d10aa) (w 0x2b8c26b43bd90ee 0x14425083bc8843 0x22443778a7880a3 0x2ae40a48af10df6)) (q (w 0xef61c18385048e 0xdf2028c05110ad 0x11d43358911017e 0x16d418e82090c7a) (w 0x1260248a2486fb 0x1fca216c2191051 0xdf40d843b98772 0x18643fd437d80a2)))))) (q (q (q (q (q (w 0xdf61be885288eb 0x1fdc3e888f50af1 0x1f7410384828903 0xe0c45088d1027a) (w 0x1d843a0885111ea 0x1442278073089a 0x17b43ac892f0942 0x214c42a837d10ee)) (q (w 0x23d42a988a080a3 0xe1c1a7843e86fb 0x1a74353870500be 0x1e44bb844d111e) (w 0x1d64497844f00ee 0xf541b644838bda 0x1a9c37e805f087e 0x25dc03c8077111e))) (q (q (w 0x1d8c39b8759125e 0x14442b43d58bda 0x149615c86bc80a3 0x14410c80a30361) (w 0x14b40aa405190a6 0x2ffc02482ae82ab 0x43406780d701b2 0x12600d845f1372)) (q (w 0xa44024828b10b1 0x13ac03e40499052 0x124107815f135a 0xd8a024c31d1632) (w 0x6c10c845f0992 0x202c63a878e80fb 0xa4403e88570f86 0x1f610c88290fea)))) (q (q (q (w 0x1f41908b1918f5 0xa8445a81550092 0x86402884c9098e 0x2c6450b87488093) (w 0x86418e80bf042e 0x13044ab80a519b2 0x11b2024c0510092 0x1d643b1892f0e6e)) (q (w 0x206c2938c7d133e 0x202c42187a90fba 0x864250882910ae 0x1f602884c702aa) (w 0x202c421875d0f1d 0x57c5b8826f10ae 0x31ec02484a100fa 0x1f602880490132))) (q (q (w 0x74c16984250029 0xc7405f8927132a 0x255c0528c7b0b4e 0x12404c807d0982) (w 0x18643f7401580a2 0x1441058c2c8093 0x29630c87f680fb 0x241a067c07d0361)) (q (w 0x1f8422782f700ee 0x203c42e87f90f8e 0x17c43ac80cf125e 0x191c04c81fd10f6) (w 0x1442d381c50942 0x5410c807d0086 0x5403e8a3a802b 0xdfc1cf894e802b))))) (q (q (q (q (w 0x7840eb891d0a1e 0x8c0b4864d0a52 0x86402885a7002a 0x2d046164015898e) (w 0xc4c0f34051802a 0x1fdc1c1848080fb 0x147a067c92f0c32 0x9044a5848b04ea)) (q (w 0x131c0fe849b03b2 0x35e32583130992 0x35c03e8877019d 0x35e00a805100e6) (w 0x214a0aac97f0879 0x11343b0874101ae 0x17b43ac892f089e 0x35e02884a110ee))) (q (q (w 0x35c0b4c47510c9 0x1f9a06bc01500fa 0x26c20e9c86106fa 0x218445081d3027a) (w 0x113451d80730c16 0x1d643a0892f089e 0x9220e9c5ed0ec2 0x29520e9c1d30a2a)) (q (w 0x136c046838501ca 0x1cdc21e844f089a 0x1d643b188fd125e 0x211c42e88850eb6) (w 0x35c29d832d03a6 0xc4c0e284a1085a 0x213206bc051002a 0x1cdc30581d389ae)))) (q (q (q (w 0x36417841d98ec6 0xd2416582dd0382 0x135c42340d98686 0x17c43b181d90e6e) (w 0x177c20880d9048a 0x7dc00c83e70bb2 0x35c58c85a70caa 0x14400a83130942)) (q (w 0x10c03e886681af 0x5410c805101ae 0x8c3288b3e80a3 0x5610c801500a2) (w 0x32b42c6405181d6 0x540288b1a80fb 0x7843aa8ad880a3 0x24bc00a84a100a2))) (q (q (w 0xf2422940518eb2 0x142c108855d02b6 0x17b4289811f067e 0x5427485b100a2) (w 0x183c3f7405190ae 0x27dc31040d79062 0x1ff4438844d057a 0xdec49985ed1026)) (q (w 0x314456c85130abe 0x19ac58d81e105d6 0x132426384a100a2 0x14600a84e903f6) (w 0x3720e0c5b1103d 0x132426382bf147a 0x220206ec4e90b62 0x144c686850b02be)))))))) (q (q (q (q (q (q (q (w 0x128449985ed0be2 0xdec2748b470b62 0x704658801501ba 0x14600a81fb00a2) (w 0x1dc03c88910899 0x24bc11982350292 0x94c2fa87591136 0x37640287d719a2)) (q (w 0x1f410985030b39 0x223a03ec321040e 0x113c1c280790c3a 0x7663fb87d1089a) (w 0x540fd852b0085 0x2ed20f3c2190942 0x21143ed83850706 0x2c141c08a7c8417))) (q (q (w 0x84615c8afd14ce 0x87c36280370d59 0x21ec3da82b904c2 0x2ed43ee4217889e) (w 0x214410fc3850706 0x1d6449781d91136 0x7ec021861f0bda 0x12840e280150a8e)) (q (w 0x79c232862d0432 0x7ec3fa42499016 0x3943564275802a 0x984434803716d2) (w 0x97415c86d111a6 0x71442287c1070a 0x1d94342875b0daa 0x24bc2278073045e)))) (q (q (q (w 0x2aea130c5ed0eb2 0x1ab43d5841507ee 0x234c3c8803710d2 0x1f1415c873d0d8a) (w 0x1d4c0e2885f0b76 0x8bc3b286850ec2 0x1d64497844f00e6 0xd9c36d428b8bda)) (q (w 0xd401b800b087e 0xaf62f68759125e 0x1f0a165c75d0d59 0x8bc0e282cb0d8a) (w 0x914609879c8597 0xa2c1c282bd0596 0x113c039815904c2 0x1a143ac892f03f6))) (q (q (w 0xc8410c85ed0eca 0x7ec021852b06f6 0x92403e82190942 0x39426d4261802a) (w 0x24bc22787630e6e 0x1ab2145c5ed0eb2 0x56415e828b0d06 0x113c1c2837b00e6)) (q (w 0x202440687b9089a 0x8bc03e827504c2 0x17b43ac892f0492 0x14402181c50942) (w 0x10b400a81fb0432 0x274a03ec05110ee 0x1f1417b80790422 0x85a0acc85f0fbe))))) (q (q (q (q (w 0x5641c28383176a 0x2ea20acc44f10f6 0x82c599815901d6 0x10c30f81d9006a) (w 0x71400a854703f6 0x119431682190942 0x226c3ad86d503ce 0x1d8c39b87650d0a)) (q (w 0x10c2f68759125e 0x202c10c801503f6 0x5640758b7c82b3 0x21dc27884ef0016) (w 0x54028842d00fa 0x113a028c0150382 0x14463d407d87aa 0x1c3a028c01503f6))) (q (q (w 0x18465d40eb8c96 0x3ac0fd80d682b3 0x35e00a80510432 0x1e4066816b1499) (w 0x111c3d0862109ae 0x1fcc3fd87ff0fa2 0x13741fc86c0819b 0x164c12f8a4d03d6)) (q (w 0x5ac0ac87cc82d7 0x1ec44bb80790f32 0x113c039886d0fce 0x335c06683530c1e) (w 0x15742af83c908ee 0x4f40ed85130aae 0x2b640848cbf116a 0x1134227837b148e)))) (q (q (q (w 0x1d4c340892f0e6e 0x1d8c47e876d0daa 0x12843ad87610eb2 0x7ec0e284c9098e) (w 0xddc075832d0b62 0x35c00a84e900a2 0x1845e28550819b 0x15740ad83c90016)) (q (w 0x142c3cf8a490aae 0x144c122811f067e 0x16c406685ed0be2 0x13a4028837701d6) (w 0x144c29540cd802a 0x57c548850b06f6 0x13a42d884a1019a 0x121a066c857002a))) (q (q (w 0x8cc34682990252 0x1f9c3e6824d0b26 0x145447a807c81af 0x11341c187610e82) (w 0x5544428759125e 0x1a6420c80d70436 0x1dc03c81d31122 0x113c47a838311a2)) (q (w 0x24bc39b8395089a 0x11ac47e87411136 0x1d6c3b087590ec6 0x1ffc3f388850a2a) (w 0x295203ec86d10c2 0x25dc26d838500f2 0x1cdc21e844d089e 0x1d643b188fd125e)))))) (q (q (q (q (q (w 0x1fdc3e888850eb6 0x71403e860f0ff6 0x1cdc26b407d865a 0x104412285f10ec6) (w 0xf9c2ec85df01b2 0x1f432a81f70032 0xc4c2d884a11086 0x334021805101d6)) (q (w 0x10b400a81fb0432 0x3ac0fd83528033 0x97c29c810480fb 0x9cc3e687b10b26) (w 0x1cdc22780731212 0x1d8c47e86d5125e 0x1ffc442875b0eb2 0x734196886d10c2))) (q (q (w 0x10b400c807d0b62 0x3ac06681fb0086 0x128400a821900a2 0x39404686ac81af) (w 0x136c3fb8037070a 0x183c21e844d089e 0x1d8c47e892f0e6e 0x35c209875b0eb2)) (q (w 0x10c0e284a100fa 0x10b40fd8219019a 0x16c400c81cd045e 0x2e3200cc051002a) (w 0xbac56c855d0a5e 0x132426381e103ba 0x86401184e90b62 0x13a4298811e80a3)))) (q (q (q (w 0x2c6c322885880fb 0x6402882190046 0x7ec6244019802a 0x5645f8019002a) (w 0x2e1a001c1470005 0x336200cc43306b6 0x24bc226837b15b2 0x1f7412985f10eb2)) (q (w 0xc840f081d510ae 0x1442028c015173a 0x6600384eb0032 0x8cc0a681ef150d) (w 0x1a74364868b0022 0x1dc03a8ae10056 0x1a043ad88fd04a6 0x1a143ac889b0ec2))) (q (q (w 0x2b9c3ee85ed0eca 0xa841bd8513072a 0x2c28882eb0222 0x13d40e2802d146a) (w 0x16d40f0832105ea 0x44c4af40118062 0x744818a8700be 0x17c43ad86d511fa)) (q (w 0xa6a00ec6930d52 0x17e15d8331034a 0x17c358801d0d19 0x1afc05687f50466) (w 0x1a1457086930d32 0x1d9447e86a11136 0x94c2f8875b0eb2 0x1f7400ec4ab095e))))) (q (q (q (q (w 0x7142328011006a 0x12ac257832105ea 0x10b4421805110ae 0x78401681d50032) (w 0x202c2da8015173a 0x234422740119682 0x22c2028c383070a 0xf6c60c408d8312)) (q (w 0x226c3028bb4819b 0x17d43b087590e82 0x5432140d784a6 0xef43e140d9863a) (w 0x1d643ad88fd1136 0x17b43b087530896 0x13e442188550fba 0x1d0442884fb1256))) (q (q (w 0x102a072c5ed0ec2 0x25c04a853f0762 0x90c15a808302a6 0xdec072820f16e2) (w 0x249c13f885109f2 0x160424d81df16b6 0x17b43b0874101b2 0x714016803110ee)) (q (w 0x10b418e81fb0022 0x25620b86948107 0x19ec37f86ef133d 0xb540464097895e) (w 0x20c42b408d8412 0x90a06cc1b10107 0x396103823b111a 0x76206cc0d910a5)))) (q (q (q (w 0x226c30f844d043e 0x151c2f68759125e 0x10c00a85b102ca 0x18b40e282190022) (w 0x400e410588ca 0x625582f7176a 0x226c08287f50fba 0x210c42885ed0eb2)) (q (w 0x21dc06c85b102ca 0x10b404180150086 0x11940e282190022 0x3662d388d48107) (w 0x31b43ee82311335 0x202c04b844f132e 0x160c44c88a10c0a 0x226c3b087410ea6))) (q (q (w 0x214c2f68759125e 0x24bc42888f51086 0x17b43b087590e82 0x42618e820c820b) (w 0x204c40888770209 0x7140fd808d0212 0x4406c8083085a 0x18643f9408d802a)) (q (w 0x113c4cb80ce820b 0x264c30280971016 0x29447a85831132 0x1d4c0e28015020a) (w 0x1d6449787610e82 0x33e10c80430bda 0x33c40783130419 0x3ac40540cf802a))))))) (q (q (q (q (q (q (w 0x36443b8083019e 0x44216808d002a 0x1fec07581c28023 0x36404180111022) (w 0x256a008c08d002a 0x7ec6164083895e 0x4463d408d8022 0x94c4054011811a)) (q (w 0x3345cc83aa811b 0x28ea066c2ed07b6 0x16d400a80a3136a 0x33e10c80110046) (w 0x33c28d8acb15b1 0x2e740f080190062 0x4401185b50146 0x4600a802d0432))) (q (q (w 0x106c52685930f75 0x1cdc34284df0dbe 0x1d6c3b1876511fa 0x1f0a00cc5ed10f2) (w 0x3e456f80731496 0x226c00c80fb09aa 0x17b41c787590fba 0x38c414880b10ae)) (q (w 0x215a00cc8551086 0x36642a80cf87ba 0x244445881a30032 0x4410c8033017a) (w 0x16cc2c0859f002a 0x7a00cc0150c86 0x210c55387c300ba 0x17b448187610ea6)))) (q (q (q (w 0x322c414885710f6 0x232a00fc3950a26 0x7c42a405d819a 0x17a41a681a300ba) (w 0x2444234849f1162 0x251405e8a3508f2 0x16042cf82190022 0x5432185b30276)) (q (w 0x7cc0c140198032 0x10cc0088033017a 0x5432185b30032 0x7e51087a88033) (w 0x5dc1ce405d90aa 0x2fc1538cf30432 0xdac34740eb863e 0x206c57084af0b0e))) (q (q (w 0x23f434288531016 0x17b41c7875b0eca 0x210c42b83ed10f6 0x7d464581a3079a) (w 0x3ac23c88b10912 0xbd418f85131052 0x4400a859f0032 0x141c2f641098432)) (q (w 0x1f2c04787968227 0x44c42588130fca 0x434092817d0142 0x7cc05b89f10552) (w 0x10d4044800b02a2 0x4242f185e70866 0xc7c17a882910aa 0x144c10c845f0032))))) (q (q (q (q (w 0x23e00a859f0a8a 0x5fc11389b901a1 0x2fc0868c3102fa 0x30e2050c209016e) (w 0x91414181098316 0x6ec580822500a6 0x82416a80a10566 0x442898545011e)) (q (w 0x6418f80150b3e 0x132047c21908be 0x2c2f1811382a2 0xcc08580bf01d6) (w 0x13b408940eb863e 0x202c59a87c28227 0x127c287813d0fba 0x3ac08988b508f2))) (q (q (w 0x226c18f803305ea 0x3ae06785ed0eb2 0x6c14889b90405 0x17b43ac889b01d6) (w 0xc7c245810d08be 0x4400a801905ea 0x215442b80cf0432 0x3ae04780150b3e)) (q (w 0x42614180530211 0x4d45aa82d110fa 0x2c09c80bf0912 0x8240858113116a) (w 0x47e067801505aa 0x58423c849f0a1d 0x4960028435017e 0x13b42f4847103e5)))) (q (q (q (w 0x42c08f81250016 0x4400c831f0066 0x540758209011e 0x542cf885510ae) (w 0xb0c0418094811f 0x214c40d87c307da 0x1d4c49788430066 0x202c2f687610eb2)) (q (w 0x4400c82f5063e 0x215c067808f0fba 0x23e00a859f10aa 0x6ec58081090449) (w 0x442a280a10566 0x86416a820908be 0x14c4814095819e 0x13b402683331602))) (q (q (w 0x42c08f81250016 0x4412980950066 0x20a44058019063e 0x542cf87dd011e) (w 0x167c42a88570432 0xc7c0088945002a 0x334399404d8032 0x42c1c681130bc6)) (q (w 0x8642998033128e 0x29f2047c011002a 0x161c0958233027e 0x1f0c1f68ae115e2) (w 0x1f74429880b0f52 0x1b5447e887b0066 0x1a143ac889b0eb6 0xbd441485ed0eca)))))) (q (q (q (q (q (w 0x23c00f82190022 0x167c00c831f009a 0x15941634095802a 0xac26a86eb0b8e) (w 0x29ac06583350906 0xfb404182530b0e 0x210c40587a918ae 0x86c01987dd10a6)) (q (w 0x1d4c4978685012a 0x17b43b087590eca 0xe5414b84f50c3e 0x86400882f51052) (w 0xc7c026808f003e 0x215c00a859f0032 0xae00a859f10aa 0x2cd457881431499))) (q (q (w 0x1d4c44d812b1576 0x1d6c3b087590daa 0x1ea43e185ed0586 0x215c3ee88431016) (w 0x23c00f802b05ea 0x167c00c831f009a 0x15943744095802a 0x2b844b98a6b0ac6)) (q (w 0x1d9447e87530d0a 0x17b4129875b0ec2 0x1f74429880b0f52 0x7c04a821b10ae) (w 0xbd441482970c3e 0xc7c026808f0432 0xac00a859f0032 0x251400a859f10aa)))) (q (q (q (w 0x6600c831f0022 0xcc05e81f30731 0x1d3c18d820f0b66 0x6600a80110032) (w 0x336200fc2f70fe9 0x12ac22640198032 0x19b403b83f48057 0x55c5e7404d8d32)) (q (w 0x81c03f845a811f 0x18fc49189ca812b 0x4400a80190c96 0x16dc27080328033) (w 0x17045718b2e8143 0x5405040cb8b86 0x142050c5bd0022 0x18144c9814b012e))) (q (q (w 0x22643ee85831142 0x1d043a9884310a2 0x17b43ac892f0ec2 0x86441480a107da) (w 0x16f400c88770032 0x7c42b285c28143 0xa425580dc819b 0x1f5c43f858301ae)) (q (w 0x209c41587ef100a 0x25c22740298b7a 0x228444c814b11a2 0x24bc3a088f50c0a) (w 0x1d843a985830eb2 0x18643e840978bda 0x33e08280a5012e 0xa406785150149))))) (q (q (q (q (w 0xa600c82190142 0x214a015c3850055 0x235c46c40298052 0x20bc02480a19622) (w 0x95a024c0150432 0x217c052c6470a7a 0x160446a8854819f 0x164c057803c81bb)) (q (w 0x244410289c0807b 0x1f2410482d516b6 0x8d401a82f5007a 0x223c46888930d76) (w 0x23f414b84650f5e 0x2c4417a899a806b 0x13ec3028985006a 0x1d843a0821901ba))) (q (q (w 0x20c3ad87651136 0x17c43ac892f0056 0x17c43b0874109ca 0xd40508876806b) (w 0xa406780491086 0xd600a80110032 0x21ec12980991021 0x1f8a01ac029006a)) (q (w 0x4400a8035014a 0x215c42981b10052 0x1d8c39b858e8053 0x6cc0ce40358be2) (w 0x2fc0728179023a 0xb545ad8911016e 0x1a3435c803c8093 0x164c06585630f6e)))) (q (q (q (w 0x18143ad88fd0eca 0x1d843a08753019a 0xd43e18515110a 0x90c1228073085a) (w 0x1194450813d16e2 0x16dc1f6820f052e 0x145444287610e82 0x12442188510b02)) (q (w 0x16f400a874f110e 0x6401480110636 0xd640588530432 0x16dc01ec0c90065) (w 0xd601a8cd88093 0x122041c8d71829 0x12600a8011084e 0x5402488d710a9))) (q (q (w 0x215c00c8029006a 0xd632587a68053 0x41441480970fb9 0xd4021885110a6) (w 0xa44cb85bd10ee 0x6610c8019002a 0x5a431f831504ad 0xa432580350032)) (q (w 0x666168011002a 0x19d40268077046d 0x1bb2014c6910d1a 0x13c45a84790c46) (w 0x190c31d8033078e 0xd600a801109c2 0x2c31381950445 0x1c2405e8cf7171e))))))))) (q (q (q (q (q (q (q (q (w 0xd42d788d90066 0xd600c8011002a 0x10e01a87470031 0x10a024c0110065) (w 0x2fc2a1404391b2 0x22d421184790bca 0x16bc1e389bd009e 0xd400c80150086)) (q (w 0x1afc056805e806b 0x8d403b86770052 0x13dc000844c8053 0x7c11980d70296) (w 0x1d64497802b1136 0x210c3fa82530bda 0x7e43b800190a2 0x5460f82211052))) (q (q (w 0x119410c80350032 0x1f7400a81811016 0xe8c464809e8087 0x1e3428883910742) (w 0x1fcc1dc86b1027a 0x1d6c47e87591136 0x1712026c2530be2 0x73c19a87af09aa)) (q (w 0x14cc00e81cb0286 0x14441bd8391089a 0x274c11a813d00ee 0x1194289804d0fea) (w 0x13a400a81810442 0x24bc44d87610ea6 0x17c43b286850eb2 0x4f4119401d84a6)))) (q (q (q (w 0x1d6444d801d0a16 0x202c27482530be2 0xbd43ee80150302 0xc940748b89190a) (w 0x10c0c08011006a 0x7600c842d002a 0x6400a8221003d 0x6044058465006a)) (q (w 0x10b400e87dd002a 0x6000880a803b 0x7e36d8367133d 0x10b423280010fb9) (w 0x742d48877006a 0x600c80150442 0x540008b950419 0x7660a8c1e8003))) (q (q (w 0xf600a80110079 0x2cc05d88970ab5 0x188c38688b08087 0x2142026c5e30a9a) (w 0x17e00a8011003a 0x1d0400f837b09f1 0x4b200fc5ed0ec2 0x10e0218479086a)) (q (w 0x2a6204bc2130015 0x134021809708de 0x18fc02f801f0092 0x21dc216803d0b02) (w 0x8840088001003a 0x4460a8019002a 0x13a455040018002 0x16bc00a83c70c76))))) (q (q (q (q (w 0x22c200fc0190002 0x8aa01ec5af0ba6 0x15643138c4d1656 0xf42f1862308f2) (w 0x18ec6428727005e 0x6041e38643030a 0x2b414d403d8b5e 0x29f444781150d76)) (q (w 0x2bf446981ed00ae 0xae44af86c50e26 0x11943e1825d0b26 0x1d9434286a10daa) (w 0xf42f6875b11fa 0xfb42d7864305ea 0x44110884310aa 0x6043fa880b002a))) (q (q (w 0x21dc41480150b5e 0x41108219003e 0x600a8019006a 0x216200cc11d02c1) (w 0xd43fa860f0002 0x1d2c422400190ae 0x27b458180fe803f 0x202a01ac7ef0fae)) (q (w 0x231201ec78f08a2 0x1f72021c7a904c6 0xe7c3fa8843007a 0x10cc1c88a5f006a) (w 0x17fc07784e71246 0x16a447483230a0a 0x191431f8023136a 0x28c1bd801515ca)))) (q (q (q (w 0x12201ac2190002 0x8c00a86451246 0x2bfa01ec2190002 0x206c3d4843d0e36) (w 0x144c298805310aa 0x1261438935045a 0x21543c780430fb9 0x17fc3018531048a)) (q (w 0x202c421804908c2 0xa145e140439052 0xb7c1ed82e50086 0x323c14084791162) (w 0x248c2cf80a30022 0x8c4da85a90b02 0x57401a82f50432 0x18fc01e80ef0646))) (q (q (w 0x4600a80010c8a 0x1f7462b85250f85 0x17f4286813d10aa 0x1bc37c828f013e) (w 0x3a407982f50916 0x1fd4405801b0bc6 0x2c01a88e50146 0x57400884350866)) (q (w 0x18fc01e83230b3e 0x401180150c8a 0xb941fd403d8432 0x2f0c01e40439162) (w 0x12240218ca30852 0x10cc21a800b11ca 0x248c2cf80110bce 0x401180150c8a)))))) (q (q (q (q (q (w 0x28c63d80350432 0x339a000c2190002 0x169c0fe4011990e 0xd626489c8802b) (w 0xf6000864910b1 0x2164021c47f0001 0x136429860b0093 0x17e3d182690f09)) (q (w 0x1be2bd808f16e5 0xca047c31b0c7d 0x1d5c0194035806a 0x220c624803c812f) (w 0x26602680010c92 0x181401483d91229 0x113425d83f907e6 0x52403c80771122))) (q (q (w 0x2b8459c82350296 0x1d0444d892f0d0a 0x1d9447e86a10ea6 0x94c3ad87610eb2) (w 0x1ffc28a888505ee 0x1f9c43088151062 0xa6269862d1892 0x7660f83210039)) (q (w 0x318203bc5b102c9 0x22d41558479113a 0x16bc00084bf009e 0x13404c87f5078e) (w 0x220a01ec03d0c1e 0x2df401a40998086 0xa43878096806b 0x26bc04c8043006a)))) (q (q (q (w 0x119410c8001097e 0x3302014c04d007a 0x425f80990352 0x13401e80290092) (w 0x425f803d16f6 0x31ea014c857009a 0x401480a308fe 0xa661f80018432)) (q (w 0xd6319863501f1 0x8c42789711081 0xf62c28bf308b2 0x2a7a021c48f1581) (w 0x1c0444049885e 0x22620f83ae809b 0x134204bc3eb0931 0x22204cc4cd0002))) (q (q (w 0x2261b780330712 0x1802050c0f50131 0x21245f740a58a62 0x18ac16b89de815b) (w 0x2ce2b889de815f 0x63203ac075161d 0xbfc3ee40bb842a 0x1844309883a817f)) (q (w 0x1f6417f88068193 0xab40778af48197 0x35409840cd8566 0xb543158919190e) (w 0x282067c2090cb2 0x1ac43f940d7880a 0x37640487db0f1a 0x216a072c37909b5))))) (q (q (q (q (w 0x28a43b540e9894e 0x3ce010849c81d7 0x216c07fc001106d 0x4264ba85f0820b) (w 0x44e01081911781 0x13fa08ac4a30d0d 0x2cc057411d9376 0x1d0428e84fa815f)) (q (w 0x18aa059c1450ec2 0x137a08fc6490086 0xb345ad41258206 0x4b621e88248257) (w 0x89c098c0530c26 0xb545a580a30412 0x4e63bb8719050e 0x2d6c15983190185))) (q (q (w 0x30a09dc20905aa 0x18c209fcb29012a 0x160409f899505ea 0x13bc44b83bf0aaa) (w 0x4e413383a9033a 0x2c32d8645096e 0x4ec0d980270232 0x8945a580a300c2)) (q (w 0xb54143822700ce 0x4e6322885b0412 0x4aa09dc64510b5 0x2652095c20905aa) (w 0x82406187490656 0x28c098813a827f 0xb5414382271696 0x4c63bb87190412)))) (q (q (q (w 0x4c431886130195 0xefc27785550b02 0x4fc016819d112e 0x191409c813b096e) (w 0x6cc013865b0cba 0x19c09581190016 0x1841128b4b0146 0x82416a8287044e)) (q (w 0x32c1f5862a8197 0x18409581b3004e 0x89411380a300ce 0x82416a82871696) (w 0x37c08c8b2480c3 0x6dc4f080270022 0x18ac1f5820917a6 0x37c59240cb85aa))) (q (q (w 0x10447341318042 0x4c45378027119a 0x18ac1f58209000a 0x1214007413985aa) (w 0x32c09fc0010277 0x1b459240cb8272 0x4408c81b30262 0x27840c88c3e8023)) (q (w 0xb5409d8bd30022 0x32c32280610412 0x184c2c4883c8023 0x26743c7406d8c62) (w 0x46430987d88233 0x1fa4343879a8233 0x4c625b88430232 0x20dc3bd873712e1))))))) (q (q (q (q (q (q (w 0x4e62c486311086 0x4e609c86131079 0x4e441987170079 0x184c41c403d896e) (w 0x99c162413990c6 0x8e44758225044e 0x20e44ce87d904e2 0x210c10486130f16)) (q (w 0x1e4c34387e08287 0xf2c2ac88430c22 0x33405c832b0062 0x940df81b305a2) (w 0x26341138b2504e2 0x1c002820900ca 0x4643098834819b 0x89c0a18ab68233))) (q (q (w 0x824066811904e2 0x1dbc59240cd896e 0x82416a89110082 0x4ea08cc011000a) (w 0x1fa209dc0cb0c8a 0x19411382710d0e 0x9c438c84ce8287 0x1a1c26d87e90e6a)) (q (w 0x1e6c08181431066 0x2a6c08c80cd109e 0x1974030820905aa 0x191409d84b70022) (w 0x1262066c0cb0cb6 0x2c940a1c0250042 0x32c32d820905aa 0x51e09d8011000a)))) (q (q (q (w 0x29a0a4c0250931 0x21ba053c2d50286 0x13f42df812d0c26 0x1c9447e87410a02) (w 0xdec01e844d0e42 0x5cc47d840f08c2 0x8a43638225027a 0x4c4138808111de)) (q (w 0x82427a84b70996 0xf7c1f285e90a9e 0xacc0538149004e 0x3440228063007e) (w 0x82416a814700a6 0x1964322865b00c2 0x33409d8011000a 0x46417a80cb1536))) (q (q (w 0xfe018832a807b 0xe941ba80b906b2 0x17e42fd80250892 0x89c592827116a2) (w 0x46401e843100ca 0x1400380cd09ea 0x197432286590022 0xb5410480cb0cb6)) (q (w 0x27842208be28023 0x18f4206863e807b 0xae40d04045830a 0x2062488a6e80c3) (w 0x29e01984c316f5 0x216405cc60d106d 0x216c30988368197 0x46606c85ec819b))))) (q (q (q (q (w 0x4da096c3090559 0xdc41d54131837e 0x2754400413b8716 0x218c40b87e90f66) (w 0x526309885a828f 0xfac16789f50616 0x28c24b865d143a 0x181c45b878a829b)) (q (w 0x1de43a985171032 0x12dc41e858900da 0x21043df88350fb2 0x7a40ff8139029a) (w 0xc1418580db0696 0x27d4485849905ea 0xb3c50e865d07d6 0x125c00888290512))) (q (q (w 0x106c092406d8146 0x1f043dc87bb024b 0x295a09cc7c90efe 0x2b3c3c5414d8146) (w 0x184c3df8807106a 0x1e320a8c0a31926 0x1ee20a9c7c1116e 0x251a0aac8b70d0e)) (q (w 0x1f42748b1b01ee 0x1f629885a9135e 0x5d40acc951075d 0x248c20483ff0216) (w 0xc7c18e8033179e 0x56e194862a8217 0x179c52c8499115a 0x60c1cc84eb0716)))) (q (q (q (w 0x10dc61b415d892e 0x264078815d042a 0x18f431f8be10b66 0x11840a8807d0216) (w 0x14c405285ff051a 0x1b405184970022 0x2b5203ec829029a 0x5543c7410b9182)) (q (w 0x28c24b801102a6 0x546414814d00da 0x206c42a873110a1 0x544303884302a7) (w 0x54a03ec14d00fa 0x2b3c3da4151829a 0x181c0e487810fa6 0x17fc146846082a7))) (q (q (w 0x54c0a88531014a 0x1b405184970022 0x210c03e8829029a 0x1ed4567878080fb) (w 0x2ac1f78466814b 0x4c34486b90d32 0x8dc26c839500aa 0x944048805915e2)) (q (w 0x1a7c372873508c2 0x1ca439185ff0d4a 0x27b44bb81030e42 0x1cb412388270f12) (w 0x1ef440288250fae 0x14dc1f18167052e 0x44036814d00fa 0x1f2009c0a3092e)))))) (q (q (q (q (q (w 0x15605184970e5a 0x1ee43e988b70f09 0x175c21288ac80b3 0x2462b485990c56) (w 0x1f1a081c8b70f1d 0x276c23080910c2e 0x1dfc3df899d0f9e 0x28c24b80110206)) (q (w 0x28c24b801100b2 0xf8c02a8059014a 0x1b40a6807d0a6e 0x4c05184970022) (w 0x19140a440139086 0x28c009849700ab 0xcaa009c0a3106e 0x16615982ad01de))) (q (q (w 0x2be2021c0430101 0x101c2ad406d862e 0x824159407d8aae 0xfe017803e8103) (w 0x262048c4c50065 0x130c04840a5881a 0x18e031800a8123 0x3be00086490931)) (q (w 0x19e033826f044d 0x1cc2081ca690c55 0x130c019414d8946 0x54e173815a82a3) (w 0x54204bc0970c55 0xc320a8c9490eae 0x540a8415583ee 0x56e3288b6c82a3)))) (q (q (q (w 0x1c54009896d05d1 0x123c24983e5067a 0x18040708025033e 0x4435415d8cb2) (w 0xe7c0818087057e 0x178427180c108aa 0x57401388ad0372 0x196431580e10bfe)) (q (w 0x1fe430d883a810f 0x15a400880c18fe2 0x57604385751162 0x15d445880c910b5) (w 0x672064c0870ad2 0x35459682af0242 0x57e50a88d68243 0x48607b81210181))) (q (q (w 0x48431f831f0181 0x169c01988b10cb2 0x15f4424891906fe 0x57c04385750ad2) (w 0xd1a090c6590192 0x24940604165862a 0x22c44248165051e 0x15a448c80db01aa)) (q (w 0x169c47041658aea 0x5940b3c0330132 0x3240af8121126e 0x21c2b485750afa) (w 0x4860ae86590c02 0x57631e80f70c75 0x15f409080130181 0x15a42ba88b113c2))))) (q (q (q (q (w 0x2d7c0224121810e 0x75c04c82010026 0x18ec0ae86010676 0x4842e580c90c7a) (w 0x15a432c857d13c2 0x23fa043c0870aea 0x48632c80c997ba 0x21c29484850045)) (q (w 0x21444be89d48047 0x1fd43ee880b0592 0xff4392415f8f52 0x14d429485370592) (w 0x1844054165810e 0x1c8436a87c30fea 0x186428843912b2 0x2faa0b4c0230199))) (q (q (w 0x83c18d823d01ea 0x25207ac08f04fa 0x17742d281670ad6 0x2fec100810307ca) (w 0x21c29b8207002a 0x308c14388ed0046 0x200c04340958cb2 0x25452b815e82d7)) (q (w 0x14d4294853711da 0x5a421c8023010e 0x128449880c0812b 0x17320afc02302ca) (w 0x277408140838106 0x5ce01186590c56 0xf0c0b985690181 0x8c32c809502be)))) (q (q (q (w 0x59a04ac1690872 0x12842e688d7063e 0x2545a480f502ca 0x2560b480870cb2) (w 0x128431e858111b5 0x180c147808f0636 0x19645a480cf08c2 0x14d429485370a26)) (q (w 0x5ac0b48439010e 0x246c03040cf812a 0x14a4250809108c2 0x5ac21c80870a6a) (w 0x196400a80cf012a 0x196400a808302d2 0x33c0af8169010e 0x12840b2401582d2))) (q (q (w 0x5418a8b1100c3 0xcc03088d68107 0x18600a82590106 0x5440de85a50141) (w 0x964030841d039a 0x21c29485370cb2 0xc3c52d4061802a 0x90203fc03300fe)) (q (w 0x7940f181550126 0x1fc2cd80c08107 0x14dc2e48a1d0106 0x1184011852904ee) (w 0x23dc04385350872 0x270a03fc0150cb2 0x196431581030672 0x20e00a84390046)))))))) (q (q (q (q (q (w 0x196437c89bf0695 0x10e429a85370036 0x21c2e8801504ee 0x10e42308919020e) (w 0x196447b80870a6a 0x7dc62e401b802a 0x40c04183e514b6 0x14a429b86590036)) (q (w 0x9dc21c8023010e 0x30200dc07f002a 0xb8c2e883df0246 0x14dc07383450692) (w 0x9dc0aa80870046 0xd2a04ac659002a 0x20c2b985d105c6 0x1fc00d8093012a))) (q (q (w 0x23dc043853508c2 0x540a182770cb2 0x250a00dc0230872 0x1fe2b985d105c6) (w 0x1fc3158aab0035 0x5413b80870cb2 0x8c25b81648037 0x30200dc01b00c2)) (q (w 0x5400d8b490cc6 0x186c41b40158046 0x8e3fa80230037 0x5401181211051) (w 0x290420488ba802b 0x26bc07b8099008a 0x8e2748b1b0b52 0x1163c8866f0f89)))) (q (q (q (w 0x30a030c617106d 0x2ad415a82d9008e 0x221c2db86cb03be 0xc6c047863d081a) (w 0x185c4294047841e 0x1fc030883a80ff 0x3c62740298052 0x1014027400f8002)) (q (w 0x57418e8d090132 0x2c6c1f089af0046 0x4aa030c4e90b52 0x278424280650366) (w 0x24cc2f8406581be 0x18f42d880908107 0x29a043c64f0c7e 0x193c043831f063a))) (q (q (w 0x116022882a810f 0x1c42049c2fb0d39 0x26403b40958d5e 0x30a03bc031005a) (w 0x1c0424005800a 0x28600380c2810b 0x2a003c0070189 0x104005404b8096)) (q (w 0x2e05a800a8083 0x2602053c8890e4d 0x83c03640b58b52 0x19e103806680db) (w 0x11a060c5eb0231 0x191431e40478002 0x3161cb843a8187 0x8a056c0ad14d9))))) (q (q (q (q (w 0x8ea067cb1b0622 0x3b405040e79412 0x3b400240f599ca 0x295c16440f581ea) (w 0x41e49f87dc81ef 0x194c4e780910c75 0x4861378ac28233 0x2092091c37b1629)) (q (w 0x1fd202dc78b00b6 0x20dc014861b010e 0x24417c40878002 0x4ae2518a8c8123) (w 0x2ba0a1c5970aad 0x10142ae41518cb6 0x57632285fe82ab 0xc4016809903a9))) (q (q (w 0x26660782ac8063 0x155c2ad84070795 0x20fc0518a2a82bf 0x24278815e82cb) (w 0x59e5ee8a6c82bf 0x135a07ec4a901f9 0xe1a0b4c415094a 0x50a0b5c36d0e02)) (q (w 0x1d5c34d414389d2 0x195c387865717ce 0x5d61b8844882e7 0x2bea0bbca0d01e9) (w 0x16940484179841e 0x2463298119139e 0x2a0a08cc1d10c61 0x9e457b417d804a)))) (q (q (w 0x1620bfc243047a 0x166016802f0132 0x27ec05883bf004d 0x215a04cc1990322) (w 0xc7c1cd863f0c8a 0x1e540a687868303 0x233c09c868300b6 0xdc44984fa8273)) (w 0xc1c4a30056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(1,59485244981182858766646842181810511890),(2,981874339568910491),(3,981891933634003099),(5,873801142919995547),(7,16711901396),(8,139104932552885),(9,1121519466746175657),(10,16980582641),(12,819750801170038951),(13,1785915),(14,9408897950512796254391),(15,767592345856569750032133455968),(17,77380661353286780111552698),(20,234),(21,188023401357391),(24,1148544913606402223),(26,77682892826165798889537686),(27,188022796754963),(29,188022796804115),(30,1139527817874546851),(31,1144028117692047542),(32,106663500800149),(33,1153060608600187061),(34,12544821914597103698022),(35,633902378470248627224138178743),(36,14295916706),(37,116011497177239),(38,107214598815895),(39,1071985917487964323),(40,12618036868860764151847),(42,141304224751707),(44,76773873942032803291283615),(45,8043735262827290992661),(46,136355549347945),(47,7084306412612870471737),(48,633902378322652154984507293864),(49,873797844385112213),(50,9335011870834148286613),(51,846777347407585433),(54,1058448729051619482),(55,9408879919618994905257),(56,116560313385109),(58,1540284404982013977),(59,1148547112629625007),(62,1062978719843999914),(63,1917019),(64,846779546430947482),(65,66526762287160),(66,107214598766743),(67,17114800353),(68,70125261608049452212535432),(70,105561236906039),(71,1153061707239088311),(72,140203907621051),(73,14610172622887255990302),(74,2711831),(75,77380587516763741741351068),(76,8670884048183659585691),(77,1044962122311262411),(80,981891931754954907),(81,136903896236219),(82,131406673731742),(83,1040442027123564713),(86,1153060608600088757),(87,1153060608600187067),(89,13909390027611965939753),(90,1148547663124029642),(92,1785981),(93,846779545894019226),(95,100064081485887),(96,206724293787769),(97,1148557009912447166),(98,1531270607986565191),(100,1153060609002741947),(101,2064602),(102,2080986),(103,77380661353286780111503543),(104,116558635663509),(107,123160269250711),(108,136355549610089),(110,93700016026272178170429536),(114,1585350638228455489),(115,70126220951325229083672742),(116,139644487065691),(117,8670987645269411512482),(119,9482775010894138671260),(121,1135030266031079597),(122,119857237680279),(123,1540357531432075464),(126,1585320401255800863),(127,2089050),(129,77380587570810236207530188),(130,1032282),(131,206720400826433),(132,66526762172438),(133,631425893412236701247615754399),(137,9335124487216131694765),(138,436899195996528665),(140,7748648029806490263139349709652023),(141,9371810764144247578657),(142,4058752127208505524262),(143,1148557009039925429),(144,7859159752747676745881),(145,188029843808347),(146,12987016787980630630425),(149,12988048112296506105877),(150,7121289991998116544671),(151,71335294173751263377039523),(152,130303403532450),(156,263419596108864834762097646400473966233614182108536853),(157,70126220906305177406480579),(159,139104932815035),(160,13208364209916566904867),(161,1085497268340842666),(163,767599599632848366691696312446),(164,2080859),(166,508963389252001865),(168,1139547610694820027),(169,9445872508402115453085),(170,8781708649257959547050),(172,70125519893994981683642504),(173,1148554810150625467),(174,1148557009912398040),(175,8707921668563799457955),(178,139654890201300),(179,1153060608600088763),(180,1585329197751689295),(181,30830486434561701509111874),(182,7527140881267734954138),(185,140203504967873),(186,7969952822025367609492),(187,77379296105051598582145175),(188,869297544769233062),(189,65289669010055928265121957),(190,112712425496743),(191,39216992811432605783882093493136597142),(192,77078355899713453150167160),(193,487341176158926263896393114616350290198549),(195,5679668967948992883933763276242966),(196,9408686257138100986029),(201,131956429430990),(211,61150978456985183217012938381191389221),(213,13577312605488242360365),(214,767595368392479715489584840816),(227,105565196853305),(231,1396176911138742319),(270,3800349064997367988247),(293,1040445327000658083),(301,51177569990189324513080893085417979932),(306,756688308402659385),(307,11476992165),(309,1153058407294886041),(317,9187518984687434784937),(360,7527113854721228750996),(365,255944016036588906610451510211343328853451784709324841),(369,139101912703165),(375,12544740833311136612406),(387,1067452629435916436),(403,1144019871287689398),(407,8518926504459893220884854073851969),(416,76472601789873624123146395),(423,188022797148227),(426,1148549312391143611),(431,126459072594119),(434,69823804956933137469309123),(436,8486403063658238951486),(460,70729171052474814881349786),(461,1004406083547447455),(467,869298094726373530),(474,70126184012815930005946504),(476,767590531287221683568400334886),(493,131956429430987),(508,22952140879),(528,12988039105097453183053),(539,119860996235427),(573,554655172754491321856263913492),(574,5030631862445380626379100524970136),(602,188023401308239),(603,139653010899039),(606,96722921015237595484061756),(613,139653010940122),(633,14093884486097931083823),(691,4575283480918569091100),(703,1144046262788341919),(712,631425591512845717163984273591),(713,186922681409565),(714,33854018603831621241389086),(746,767592344971126034494074978376),(800,5030592242923957305944472466817176),(815,139104395993269),(823,186922681409561),(824,216058464321554),(825,216059135492124),(826,218257487577106),(830,544968544019193892),(831,194071923327032),(832,3481897),(834,3547457),(839,2878034374362090684444),(841,220457316237342),(843,3514711),(849,1148557009375371445),(850,3416411),(853,1541641414099589639752234892959762),(854,23576045938027306682605586),(855,3350807),(857,3449113),(859,3219787),(862,19647332235249081842532390),(870,1121500773102297238),(871,3547433),(874,3416373),(875,855786745887121574),(876,382838957433856020),(883,1139516821147672730),(890,129206710657187),(891,1148557009375559868),(908,3449173),(910,14698586239),(911,732894659248564768110910160904),(923,3514721),(924,113262651236539),(927,3449191),(928,3481959),(937,3481969),(947,1071985916682657955),(951,855786745685713044),(953,3383679),(978,8892389092256921264297),(979,1153061707239137467),(1013,824258248618221716),(1083,136355549855849),(1093,1693419987928932408),(1095,215509513912350),(1096,3800349060048760324114),(1099,139104127639708),(1101,3383607),(1105,140203773485214),(1106,846777347407716521),(1107,8892402629444485013660),(1109,13020651699),(1110,139101912670395),(1111,1139541013624758459),(1116,129208120131762),(1121,11437445230550160171049),(1127,8264952076524132671509),(1131,1148557009375445199),(1132,140201558532283),(1139,9445872475962764271764),(1141,1040432131384615062),(1150,3416405),(1153,66526158192660),(1156,1148524020133961878),(1159,869297544769233046),(1160,1139515171880214682),(1163,3449209),(1168,1612415123859095720),(1170,1148521271623344282),(1172,71939794188723605458084010),(1174,8597038522895112151190),(1175,3383639),(1181,9445737374571684036767),(1182,193520556793888),(1192,14228693186),(1193,111225344864161882050142255),(1194,119860593516738),(1196,188023401332809),(1198,8781690634857973596329),(1203,29319329160039565072105505),(1208,193520556793936),(1217,1585329197751713865),(1221,5030565002197725974164590453653668),(1223,140754602672239),(1228,4464580493531580735513),(1229,93695551400730004187185207),(1230,572010483352526873),(1242,1148557009912447198),(1263,16980385964),(1264,16980287660),(1265,1697890048626040868),(1266,1076469725167837367),(1267,1058450378654703779),(1268,13208364209916567019555),(1273,1153060608667033787),(1277,873801142920011931),(1278,113263322398919),(1280,9335110951675620638893),(1282,1058458075168858268),(1283,132507192090782),(1285,855787295844221085),(1294,1139547610761666747),(1299,122609707712663),(1300,129206912049330),(1313,8892402629447102578844),(1318,34155733437280435375947804),(1321,14499618266382263214146),(1326,1153058409375260825),(1329,70125556787483129102762137),(1335,1153060608599883932),(1341,544982287914541075),(1349,186922681409555),(1356,129206710624419),(1362,131956831412335),(1363,111225344864159682557222981),(1369,1121500773102297254),(1370,1148521271623344298),(1376,139101912670389),(1388,1148547113099509926),(1389,1585329197751689289),(1391,933440945834332964457156190271),(1403,71335294362929935181734050),(1406,96725429056287803458363437),(1408,1139513522209980564),(1415,188022998654998),(1416,1148557009375445182),(1418,188022998655046),(1419,10403119255),(1421,1153061708111863998),(1424,1720444884026400799),(1425,1062978718233223331),(1430,104466155389085),(1431,34155032438498081972142108),(1435,3579091735398232530973),(1438,13020602547),(1453,1139515171880214698),(1458,72544257098550713670836428),(1461,1121523865061089433),(1465,140201558532279),(1471,1076482920313839767),(1487,107212988154007),(1490,9445818463006825767088),(1493,1153060608599826522),(1494,860289794953273506),(1495,71939794188730202729169068),(1497,767559398163359709213340713015),(1502,14093884489946221781047),(1504,9335124487216131555484),(1510,9335137999664885350570),(1514,126455112474729),(1526,139102516650165),(1530,136901614297225),(1540,1148547112495603902),(1549,6936804533563641110676),(1551,1148547113099706558),(1553,1153060609002479789),(1555,12215083159),(1561,2081020),(1562,15033426015),(1566,1917055),(1567,2081002),(1575,2080954),(1579,105564391481393),(1584,986394983572717723),(1586,6936791021115222990996),(1589,959373385405841557),(1599,918837140468826260),(1610,63475763668198435427893396),(1615,8707921672961711890605),(1621,1523839),(1622,8228198220861722239142),(1625,1058459173740961950),(1639,5030513005693503166717893411012756),(1644,1917114),(1650,106663500800151),(1652,8670929096825860694165),(1659,1058450378587398298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbbc0c1805b0f7d 0x4e432083ab125a 0x1d843a08463119e 0x1d8c39b8759125e) (w 0x17b43ad88fd087a 0x19d40498bb280b7 0x1efc4f48a8b0056 0xeda049c8070fb2)) (q (w 0x119c01b807b012a 0xac0c184a3161e 0x22c0bf88430126 0x1d04352854700b6) (w 0x1d64497889b0ec2 0x17b43ad88fd087a 0x14c63281368057 0xa4c0bd80f680b7))) (q (q (w 0x9b457b408b88c6 0x89c02d808b0486 0x10f4029802b1602 0xab40c882af0152) (w 0x1d64497875b11fa 0xae43b89e70bda 0x5fc27d80510fad 0x128c58a89990f12)) (q (w 0xac4138805104a 0x1d6449787610e82 0xae43b89e70bda 0xe1c2338a530e05) (w 0x2b6c0b484a3162a 0xac422885f1072 0x1d8c352892f0e6e 0xd742f6875b0eb2)))) (q (q (q (w 0xf941f485e910ee 0x1924325818113c2 0x18fc2c085990c8a 0x38c2a388970aaa) (w 0x2a41cd8c1f0002 0x13bc1a6809901da 0x9c1e889e713f6 0xab40c882af0162)) (q (w 0x1a40ba402b863e 0x16e59e85e708ae 0x2162045c99d1085 0x202a049c855002a) (w 0x162c4a9408b8116 0x2660728842812b 0x412054c67f1305 0x210c405808b022a))) (q (q (w 0x2c627583648117 0x482071c2831835 0x9407940e5840e 0x3de098822a81e7) (w 0x216a01ec03d0091 0x4162c085890186 0x243c1828177074d 0x150452e411584ee)) (q (w 0x63c0af412184d6 0x4c624989e1090a 0x121445683410175 0x17ca05dc49313c2) (w 0x3d2059c51d0166 0x135419b40d381a6 0xb418f8398826f 0x4e618d8766805b))))) (q (q (q (q (w 0xb6a08bc11702c5 0x1d1434b86cf0d0a 0x620afc24f0e86 0x11745b5401983b6) (w 0x216c0a88c3c82eb 0x21c42d8cab010e 0x4fc167811482a3 0x4fe0a88858822b)) (q (w 0x5e4487840d16fd 0x56c3288277011e 0x187c21c816482a3 0xe406380aa82cb) (w 0x2ae00080b88073 0x3c05c40c782ca 0x2e611987dc801f 0x222a04dc09b13f9))) (q (q (w 0xbec119416593c6 0x99402f414b8296 0x156414e862a80bf 0x16942b488d7080a) (w 0x5de18f831d0066 0x22e20bccba511ad 0xf5c339417b840e 0x5fe2e285c3035e)) (q (w 0x1b415680d30485 0x1b610781df03c6 0xab415a82d901e9 0xb6078802c81a7) (w 0x29205dc4950175 0xc2c3d3863d0216 0x27ca078c2cf0c96 0x18f4052893b0b96)))) (q (q (q (w 0x1984167830b1622 0x191c0bb863c814b 0x6444f0410b8b32 0x191c06441779252) (w 0x6060348c648193 0x19c49280f50479 0x19e104826f0636 0x11a0b7c52302dd)) (q (w 0x452023c0150c8a 0x3c42c41158cba 0x60e05180cc801f 0x3c30f813f0025) (w 0x152c00582b2830b 0x15441b400b89de 0x65c0b1418b8146 0x28c10780d30dae))) (q (q (w 0x4845cf418d830a 0x540c283190316 0x63e05184370096 0x2e7c1d6802f0325) (w 0x63413e85fd17ea 0x12c1ae8357031e 0x6142a0861f027e 0xbe0518437002a)) (q (w 0x58c44b81971659 0x63e107824315ee 0x63c0c9c31b0291 0x83c2f48437005e) (w 0xbe0c280a3106e 0x90c2ac806d02c5 0x126414f82a307be 0x325406a889714de)))))) (q (q (q (q (q (w 0x41427c418f841e 0x1acc39f8045030e 0x187c09f80150e32 0x11437984bc808b) (w 0x6342fe83ad06f6 0x5c2a08513022a 0x1c40c7807312a2 0x13bc00880150242)) (q (w 0x61401785e309e2 0x12641f28a6f056e 0x11630f813f0146 0x4160518193106d) (w 0x41415782d90089 0x484038818f19ca 0x4fc00880a3041e 0x178c00a81850c3e))) (q (q (w 0x15401784ef09e2 0x25a017c0a3106e 0x2c6c0a440459416 0x62c0518837020a) (w 0x23a017c02f00ab 0x2241da857f0bf6 0x17a40258a2706ae 0xabc2a7818d115a)) (q (w 0x83c58b80d319ee 0x5d400b8055002a 0x28c0368185005e 0x22621b8a9880e3) (w 0x1c610780710485 0x2794019840102b1 0x1540b180710632 0x5d400b80a30112)))) (q (q (q (w 0x25e2778185005e 0x2542036c31700d9 0xcc20083af06ae 0x1c42f4831913ca) (w 0x83c0ba8017012e 0x1540368163005e 0x1c60c280a30112 0xc6c42d84b706d1)) (q (w 0x187c09f80a305ea 0x12c2bf8b9e812f 0x153c23085e902ba 0x90c36b80d304fa) (w 0x1b40b18071012e 0x540c2820f0b02 0x154017861f027e 0x332017c0a30112))) (q (q (w 0x20dc0c980a30186 0x23a017c02f0146 0xbc01440558c8a 0x83c45c402f801e) (w 0x214428c87a880db 0x183442c40718126 0x23e07082f28113 0xbc10780bb0195)) (q (w 0x58c45c819c8127 0x35407a824303b6 0xc6c1078ab5124a 0x58c45c8398812f) (w 0x1b3407a82b503b6 0x25c070808f1566 0x544043820f01e6 0x24c02480cd0636))))) (q (q (q (q (w 0x6240194087805e 0x59c206802d05ae 0x1914061805513c2 0xbc1078093010e) (w 0x11a016c0cd0636 0x9ec017864502ce 0x224066831b005a 0x1c7442d402d906e)) (q (w 0xbc01680338002 0xbe01980cc805b 0xbc044864502cd 0x206a017c033106e) (w 0x2ac333403395b6 0x10dc37a404790b2 0x62a02ac02f0146 0x17940054087805e))) (q (q (w 0xa940aa88d88017 0x28c066863d136a 0xbc02a88af0016 0x522044c897010e) (w 0x22bc2a482b106aa 0x20dc044889701aa 0x1c7a044c02f0146 0x1b8404f8681001a)) (q (w 0x1e3c461881b08ba 0x22c123814d028a 0x210c40587c30f52 0x37c41b804b0117) (w 0x187c03882f510aa 0x60c0ad806110a2 0x28c02282b30a92 0x17a400980db01aa)))) (q (q (q (w 0x22bc44b800b0112 0x54008808700aa 0x2e01687dd005e 0x2144005804d0115) (w 0x215406f88370fba 0x184038802b05ea 0xacc2a4818302b6 0x3540518089008a)) (q (w 0x22bc44b80db005a 0x4c30f80150022 0x502005c02f010e 0x4741c2889102be) (w 0xbd417e82fb131e 0x51436c86bd00ae 0x210c3d48c57048e 0x33442a87dd1016))) (q (q (w 0x5427a861f00e2 0x5606686451052 0x26d432283550c7d 0xbc05184a1096e) (w 0x18ac15b8014808b 0xb43e180cd0c8a 0x28c0058a1d0022 0x60a008c045005e)) (q (w 0xf7c0814015805e 0x543228851016a 0x2c01780a30022 0x3a005c02f0026) (w 0x20a2005c00b005e 0x2c09f80c7005e 0x3e627800b8052 0x463fa80010035))))))) (q (q (q (q (q (q (w 0x2e005801b0fe9 0x3a009c61b0fe9 0x228a005c00b0002 0x4619400f806a) (w 0x2c42b40158196 0xb63ee808d0037 0xbe31e83df175d 0x1664611862b1582)) (q (w 0xd62b486470216 0x2f0427789551799 0xba40dc81b502f2 0x42c2cc800101c2) (w 0xd632380350ad2 0xd4170802f05c5 0x42c32385690dee 0x1422017c0150b32))) (q (q (w 0x2c43b40358136 0x136005853e808b 0x19a202ac00b0a89 0x2c14a40578016) (w 0x1c6005829280c3 0x1642043c00b1315 0x2c23e40898016 0x23600580d88117)) (q (w 0x172047c00b199d 0xbc42d400b8016 0x24604880a480bb 0x162012c02505a1) (w 0x14840544059825a 0x600080668127 0x20da033c2550165 0xf2441b40978782)))) (q (q (q (w 0x28e1e388368137 0x20da052c47f106d 0x121441b40a98912 0x2ce05e88368157) (w 0x20da05bc0b7106d 0x122c41b40bb88e6 0x30e6308836817b 0xf2a063c4650995)) (q (w 0x11941e740cb88ca 0x34e2328436819b 0x12050c4650141 0x1194003400588ca) (w 0x170c1eb85c4800f 0xde01b86aa81ab 0x119c30b83d3076d 0x1adc357807b0076))) (q (q (w 0xfc41c387030e0e 0x15bc20280ca8077 0x5842ab855d0012 0x35c484407b8032) (w 0x3ba023c0470112 0x92c5d680eb0042 0x81c2028c090776 0x13a42d48557016a)) (q (w 0x32c0be8cac8043 0xd840108b73003a 0x3fc06780470bd2 0x155c05a802f040e) (w 0x45a00ec4e90b52 0x1fac11f809d02e2 0x10f4227805300e6 0x1d6c3ac88fd125e))))) (q (q (q (q (w 0xb8a010c26f040e 0x99a023c62b0152 0x344113822b04da 0x22616a8b5b1222) (w 0x2f404ec0a9004d 0x1060508040819f 0x9a051c0a30aa9 0x28a04bc555012e)) (q (w 0x5b2051c4e90b56 0x64464f87390176 0x13bc06182b28177 0x1f405d40d18bca) (w 0x13bc2aa407d81a2 0x229c061409b8136 0x33204dc0b70136 0xdc405840c387be))) (q (q (w 0x33617280e28163 0x1ac013813500bd 0x2b040728227044a 0x6c0168207048a) (w 0x281c5e6402d8926 0x21c032808e80bf 0x189c4f082090f4a 0x1962b48131015a)) (q (w 0x1ae5148ce90455 0xd605a85a90069 0x31fc043c135011d 0x21c115408f8412) (w 0x2d60a480aa810f 0x21e1158133010d 0x206c421812510a9 0x1d8c39b878f1016)))) (q (q (q (w 0x123400d802d0bea 0x34605a86a3011a 0x2840618123081d 0x236418f86350c6e) (w 0x824012876f11ce 0x6b456d85d48187 0x210c0618cd881af 0xb42fa8759125e)) (q (w 0x23424a80ab0036 0x2784249848d0856 0x2d435180d100d2 0x2f041e28cb28187) (w 0x3662778a071486 0x214193800701f1 0x15c06c810f00ca 0x31c4f08495015a))) (q (q (w 0x136a032c48d0156 0x210c07486130236 0xb42f887630e6e 0x31e24680ab0036) (w 0xfc05080cb00bd 0x28040c8802500b2 0x39449040258412 0x1d843a08069019a)) (q (w 0xb4351808d0bea 0x2d406188b90036 0xfe4f080d1007a 0x7c09e85a90a15) (w 0xd406b401f8772 0xfc2f28209003e 0x1d643b1889b0e6e 0x39406680550bea)))))) (q (q (q (q (q (w 0x1a8c04680d100d2 0x27840618571016a 0x6c016848d0156 0xd6022847a803f) (w 0x6201fc07f01fd 0x4ec5e085110a66 0xd427785a90716 0x13bc06386a316ca)) (q (w 0xb4029844518d6 0x1254249801f0036 0x2b43118131091a 0x1d43c140198052) (w 0x226c49780dd0c36 0x257402285f50eb2 0x6cc1ad822d00e2 0x3c3ee8bc10aaa))) (q (q (w 0x1c03280850d46 0x23c04385e5167a 0x7c00d802d0032 0x43c24989e10156) (w 0x188c098848d092a 0x1562003c029015a 0x10a41ed800f8b5e 0xd7c201800e8033)) (q (w 0x22c22183b2801f 0x1ac0d98019001e 0x31c35185e9009a 0x81c45288b9002e) (w 0x124c01e8623000e 0x2b400f848d13c2 0x184c0a340078052 0x2f542fa87591136)))) (q (q (q (w 0x188c02b80250286 0x2ac4f084950926 0x2b400d802d091a 0x1a4115826701ca) (w 0x7c02d81810052 0x315c0b7400f800e 0x27c00688550f52 0xac040810d184e)) (q (w 0x2c2fa87610d02 0x123424a80ff0026 0x49c133800f0d46 0x115c02d822b0302) (w 0xa4003806901ca 0x1e00d802d003e 0x36005806f0089 0x281a003cbed000d))) (q (q (w 0x210a007c09b0166 0x2d407f84a3091a 0x66080893c802f 0x210c40d809310a9) (w 0x71c05a80c9002e 0x7e00d8007091a 0x22ac05883c511b1 0x1ea012c8b9183e)) (q (w 0x16a42748ad912ba 0xc407f802500da 0x11341bd801f10a6 0x17c43ac892f002e) (w 0x185c2468007038e 0x5da012c0b501fe 0xbd42c086230c4e 0x12d4028899b09f6))))) (q (q (q (q (w 0xa60b3844d0706 0x8f40b182790131 0xc6c12180771532 0x214c01487dd041e) (w 0x94022880b10a2 0x3fc58780730c2e 0x226c3b087410192 0x1d8c39b8759125e)) (q (w 0x71c00b88430be2 0x5e2468007016a 0x135c0b4841912cd 0x5c00d402589b6) (w 0xa601f80b4802f 0x100c288813d0171 0x1d9c02782f511b2 0x1c0e385a90272))) (q (q (w 0x1840268a628057 0x90c11e83db029e 0x3b41c983731646 0x228c2d788ad115e) (w 0xc6c09c8ab519ee 0x66400480c9000e 0x2c540a5821c8013 0x210c42887dd161e)) (q (w 0x24bc01580091016 0x71c2f887591136 0x2d407f8007091a 0x12408885e70bc6) (w 0x6c014801f002e 0x1c00880b4800f 0x25a004c829000f 0x1e40844011912e)))) (q (q (q (w 0x184c05240178972 0x55c05380e6803f 0x216a014c4e90a66 0xae421801f803e) (w 0x44c30980bd0021 0x13a42c086150fea 0x2ef2008cc3f10b6 0x7c42d87dd186a)) (q (w 0x1ea412d832e805b 0x1b5412181570016 0x2cdc3ad891700e6 0x71c3e185f10212) (w 0x83c5d582f50602 0x1fd43098b210c62 0x30fc02b802d186a 0x1854015800910aa))) (q (q (w 0x4600f885b0022 0x41c00582450051 0x245c06085ed0be2 0x202c61f80110eee) (w 0x30fc0a48baa8017 0x2a92008c01f00ae 0x4da014c85b0016 0x1a3c59781ab0582)) (q (w 0xb620c8ade8057 0xae0158aa70875 0x7b404a80d50acd 0x12cc3178afd0056) (w 0x1a143b087530962 0x23f436a85930eca 0x592015c5ef0eb6 0x2934597817f0582)))))))) (q (q (q (q (q (w 0xc0c0168415111e 0xac318832f09e6 0x20a442887c30b26 0x1dcc421802910aa) (w 0x1d6448b88fd0ea6 0x71c2f7875b0ec2 0x216c003861f0022 0x11461f8547003e)) (q (w 0x2e00d880b0016 0xfe40e781190b29 0x12b400b86310106 0x2f40548a048023) (w 0x15a400782d50102 0x5e0058c3f1956 0x1dcc2a385bd0021 0x17c43ac892f1136))) (q (q (w 0x71c3ee8c3f0016 0x2fc00f8843002e 0x9a008c85b1016 0x22b41598191017a) (w 0x15a400780a9041e 0x2c61f8011189e 0x2e42d86130036 0x20418f80050081)) (q (w 0x277c0db830716b6 0x47c07f82d50412 0x30400685ec800b 0x54c0028cd8801b) (w 0x10c005865f0c92 0x2a002c00b0c92 0x4044400f807e 0x2c00382d50636)))) (q (q (q (w 0x108401b4001840e 0x128c03a8019069e 0x94c4818033072a 0x24bc39b843b1016) (w 0x1d6c3ac876311fa 0x215441487dd020e 0x3fc003880b1086 0x2c007802f0436)) (q (w 0x23ac07b4011800a 0x15741b0804b00c6 0x18942b888970336 0x13a40bd801d01a6) (w 0x81c07f80070b52 0x8c00580770002 0x82000c0010016 0x128c49e809901f6))) (q (q (w 0x210c40580770002 0x343b1873701fe 0xbc00880051052 0x6003800b001e) (w 0x4ac1a780c50075 0x128c58a8b0f12e2 0x1607e843b087a 0x2ba000c0010035)) (q (w 0x3fc00780130c92 0x10840b5400d8016 0x128c58a8adb069e 0xbc42a81690876) (w 0x1d8c39b8759125e 0x23f407f884309ea 0x71c41485f10eb6 0x19c41a884668023))))) (q (q (q (q (w 0xb0433e8129034e 0x5c2518024802f 0x223c35f861b0072 0x52c53d843b0d26) (w 0x214448180fd02d2 0x202c42187dd10aa 0x1a1400880451052 0x1a943a9889b0e6e)) (q (w 0x1d643b1876511fa 0x3fc2f8875b0ec2 0x3c01781c70f86 0x4006800b000e) (w 0x24bc39b8004800f 0x1d643b188fd0d4a 0x202c42185f10eb6 0x2c07f84f50012))) (q (q (w 0x8bc000800d038e 0xc3564005800e 0x2c3c4ac834f0842 0x1140b4843b0946) (w 0x1d843a0822f10aa 0x3f44288759125e 0x19bc53d87630e6e 0x17c43ad88fd1086)) (q (w 0xbc03f400381fe 0x2400387c30006 0x3400081c7000a 0x6c405800b01fe) (w 0x7e4097807c8003 0x2a444b80270322 0x184c00082cf017a 0x2a405d80268007)))) (q (q (q (w 0x225c00084e90146 0x21442c48066800b 0x1ea430980bd000a 0x215461e87dd0006) (w 0x2dc04e40039956 0xc14373820f1402 0x32ac00186130002 0x4a001c85b187a)) (q (w 0xfc00080ff01e2 0x5cc00040058006 0x6c0018005007e 0x11c2ba80ce8007) (w 0xc30980010cc2 0x3362003c85b000b 0x17400080070122 0xa8003000a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1210 u72 72),(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123)⟩,⟨Z512,Z1414,(R u110 Z2359 110),Z3335⟩,⟨Z755,Z1543,(R (R Z2620 u49 49) u59 59),Z3642⟩,⟨Z997,(R u43 Z1757 43),Z2806,Z4017⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4109,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1298,Z2042,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z576,Z1460,Z2382,Z3388⟩,⟨(R u65 Z835 65),Z1578,Z2664,Z3718⟩,⟨(R Z1056 u69 69),Z1833,Z2838,Z4034⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4139,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1373 u123 123),(R u110 Z2150 110),(R Z3261 u125 125)⟩,⟨(R Z627 u69 69),Z1492,Z2412,Z3469⟩,⟨Z902,Z1632,(R Z2696 u114 114),Z3789⟩,⟨(R u70 Z1103 70),Z1886,(R Z2880 u64 64),Z4055⟩⟩,⟨⟨⟨Z450,Z4156,Z450,Z450⟩,Z1391,(R Z2271 u107 107),Z3305⟩,⟨(R u110 (R u70 Z679 70) 110),Z1522,Z2470,Z3577⟩,⟨(R Z945 u67 67),(R u65 Z1684 65),Z2755,Z3862⟩,⟨(R u71 Z1153 71),(R u70 Z1941 70),Z2911,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1249 121),(R u71 Z2002 71),(R u61 (R u57 Z3106 57) 61)⟩,⟨(R (R Z526 u67 67) u107 107),Z1419,(R u110 Z2363 110),Z3351⟩,⟨(R Z786 u72 72),Z1563,(R Z2641 u123 123),Z3652⟩,⟨Z1032,Z1773,Z2811,Z4021⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4116 u50 50) u114 114),(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1319 u122 122),(R Z2061 u72 72),(R u110 Z3204 110)⟩,⟨Z580,Z1468,Z2386,Z3417⟩,⟨Z850,Z1583,Z2678,Z3724⟩,⟨(R u6 Z1071 6),Z1841,Z2843,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4143,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1377,(R Z2167 u122 122),Z3293⟩,⟨(R u6 Z644 6),Z1508,Z2424,Z3505⟩,⟨Z913,Z1638,Z2730,Z3817⟩,⟨(R u7 Z1116 7),Z1895,Z2886,Z4059⟩⟩,⟨⟨⟨Z463,Z4160,Z463,Z463⟩,Z1395,(R u110 Z2303 110),Z3315⟩,⟨(R u71 Z720 71),Z1528,(R u121 Z2525 121),Z3602⟩,⟨Z954,Z1698,Z2781,Z3867⟩,⟨Z1163,(R u110 (R u70 Z1949 70) 110),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4098,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 Z1257 121),Z2011,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R Z552 u44 44),Z1423,(R u110 Z2371 110),Z3375⟩,⟨Z792,Z1567,(R Z2646 u123 123),Z3670⟩,⟨Z1039,(R (R Z1794 u67 67) u107 107),Z2823,Z4026⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4121,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1339,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z609,(R Z1478 u125 125),Z2390,Z3432⟩,⟨Z873,(R Z1609 u64 64),Z2682,Z3758⟩,⟨(R u70 Z1086 70),Z1849,Z2847,Z4046⟩⟩,⟨⟨⟨Z417,(R (R Z4147 u50 50) u114 114),Z417,Z417⟩,Z1381,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3297⟩,⟨(R u70 Z664 70),Z1512,(R Z2433 u107 107),Z3521⟩,⟨Z928,(R u1 Z1647 1),Z2742,Z3828⟩,⟨(R u7 Z1130 7),Z1905,Z2898,Z4063⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4165,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1405,(R u110 Z2309 110),Z3319⟩,⟨(R u71 Z727 71),Z1532,(R u121 Z2532 121),Z3615⟩,⟨Z980,Z1721,Z2788,Z3876⟩,⟨Z1178,(R u7 Z1965 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4104,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1263,Z2025,(R u61 (R u57 Z3123 57) 61)⟩,⟨Z568,(R u61 Z1432 61),(R u110 Z2377 110),Z3382⟩,⟨(R u65 Z824 65),Z1572,Z2654,Z3710⟩,⟨Z1048,(R Z1820 u44 44),Z2834,Z4030⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4134,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1365,Z2117,Z3257⟩,⟨Z618,Z1482,(R u43 Z2401 43),Z3441⟩,⟨(R (R Z895 u66 66) u114 114),Z1615,Z2692,Z3763⟩,⟨(R u70 Z1097 70),Z1880,Z2856,Z4050⟩⟩,⟨⟨⟨Z433,(R (R Z4151 u50 50) u114 114),Z433,Z433⟩,Z1386,Z2266,Z3301⟩,⟨(R u70 Z673 70),Z1517,(R (R Z2457 u44 44) u46 46),Z3569⟩,⟨Z935,(R u65 Z1676 65),(R Z2750 u125 125),Z3858⟩,⟨(R u71 Z1146 71),(R u6 Z1924 6),Z2907,Z4068⟩⟩,⟨⟨(R u43 Z493 43),Z1409,(R Z2328 u125 125),Z3327⟩,⟨Z735,Z1537,(R (R Z2615 u49 49) u59 59),Z3620⟩,⟨Z987,(R (R Z1745 u66 66) u114 114),(R Z2801 u114 114),Z3884⟩,⟨Z1200,(R u7 Z1978 7),Z3096,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4090,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1212 u72 72),(R u71 Z1997 71),(R (R Z3101 u122 122) u123 123)⟩,⟨(R (R Z522 u67 67) u107 107),Z1415,(R u110 Z2360 110),Z3337⟩,⟨Z758,Z1544,Z2621,Z3644⟩,⟨Z998,(R u43 Z1760 43),Z2807,Z4018⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4111,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,Z2043,(R u110 Z3198 110)⟩,⟨Z577,Z1462,(R u43 Z2383 43),Z3390⟩,⟨(R u65 Z837 65),Z1579,Z2665,Z3719⟩,⟨Z1057,Z1835,Z2839,Z4035⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4140 u50 50) u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1374 u123 123),(R u110 Z2154 110),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z628 u69 69),Z1493,Z2416,Z3472⟩,⟨Z903,Z1635,(R Z2697 u114 114),Z3791⟩,⟨Z1105,Z1889,(R Z2881 u64 64),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨⟨Z453,Z4157,Z453,Z453⟩,Z1392,(R Z2272 u107 107),Z3306⟩,⟨Z686,Z1523,(R u110 Z2472 110),Z3578⟩,⟨(R Z947 u67 67),(R u65 Z1685 65),Z2756,Z3863⟩,⟨(R u71 Z1155 71),(R u70 Z1944 70),(R u121 Z2942 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4095 u50 50) u114 114),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1251 121),(R u71 Z2003 71),(R u61 (R u57 Z3110 57) 61)⟩,⟨Z527,Z1420,(R u110 Z2365 110),Z3353⟩,⟨(R Z787 u72 72),Z1564,(R Z2642 u123 123),Z3656⟩,⟨Z1034,Z1775,Z2813,Z4023⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4117,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1320 u122 122),(R Z2063 u72 72),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z601 u5 5),Z1471,(R u43 Z2387 43),Z3420⟩,⟨Z856,Z1585,Z2679,Z3735⟩,⟨(R u6 Z1073 6),Z1846,Z2844,Z4042⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4144,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1378,(R u43 Z2188 43),Z3294⟩,⟨(R u6 Z647 6),Z1509,(R Z2429 u107 107),Z3510⟩,⟨Z916,Z1639,Z2733,Z3823⟩,⟨(R u7 Z1118 7),(R Z1900 u69 69),Z2889,Z4060⟩⟩,⟨⟨⟨Z466,Z4161,Z466,Z466⟩,Z1402,(R u110 Z2304 110),Z3316⟩,⟨(R u71 Z721 71),Z1529,(R u121 Z2528 121),Z3603⟩,⟨Z973,Z1704,Z2782,Z3868⟩,⟨Z1170,(R u110 (R u70 Z1951 70) 110),Z3052,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4099,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 Z1258 121),Z2016,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z560,Z1426,(R u110 Z2372 110),Z3376⟩,⟨(R u1 Z795 1),Z1569,Z2647,Z3696⟩,⟨Z1041,(R (R Z1798 u67 67) u107 107),Z2824,Z4027⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4122,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2107 121),Z3245⟩,⟨Z610,(R Z1479 u125 125),Z2392,Z3434⟩,⟨Z876,(R Z1610 u64 64),Z2683,Z3759⟩,⟨(R u70 Z1089 70),Z1850,Z2849,Z4047⟩⟩,⟨⟨⟨Z421,(R (R Z4148 u50 50) u114 114),Z421,Z421⟩,Z1382,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3298⟩,⟨(R u70 Z667 70),Z1513,Z2435,Z3563⟩,⟨Z929,(R u65 Z1670 65),Z2745,Z3829⟩,⟨(R u71 Z1139 71),(R u6 Z1909 6),Z2902,Z4064⟩⟩,⟨⟨⟨Z474,Z4166,Z474,Z474⟩,Z1406,(R u110 Z2311 110),Z3320⟩,⟨(R u71 Z729 71),Z1533,(R Z2537 u114 114),Z3616⟩,⟨Z981,Z1730,Z2793,Z3880⟩,⟨Z1181,(R u7 Z1967 7),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4106 u50 50) u114 114),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1269,Z2028,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z570,(R Z1449 u25 25),(R u110 Z2378 110),Z3384⟩,⟨(R u65 Z828 65),Z1573,Z2655,Z3712⟩,⟨(R Z1051 u69 69),(R Z1824 u44 44),Z2835,Z4031⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4135,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1370 u123 123),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨Z619,Z1483,Z2406,Z3443⟩,⟨(R (R Z897 u66 66) u114 114),Z1618,Z2693,Z3784⟩,⟨(R u70 Z1099 70),Z1881,Z2857,Z4051⟩⟩,⟨⟨⟨Z437,(R (R Z4152 u50 50) u114 114),Z437,Z437⟩,Z1387,Z2268,Z3302⟩,⟨(R u110 (R u70 Z674 70) 110),Z1518,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3572⟩,⟨Z937,(R u65 Z1679 65),(R Z2751 u125 125),Z3859⟩,⟨(R u71 Z1148 71),(R u70 Z1935 70),Z2908,Z4069⟩⟩,⟨⟨(R Z495 u3 3),Z1410,(R u110 Z2356 110),Z3328⟩,⟨Z739,Z1539,(R (R Z2616 u49 49) u59 59),Z3632⟩,⟨Z991,Z1746,(R Z2802 u114 114),Z3885⟩,⟨Z1202,(R u71 Z1988 71),Z3097,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1213 u72 72),(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z524 u67 67) u107 107),Z1416,(R u110 Z2361 110),Z3339⟩,⟨(R Z760 u8 8),Z1561,Z2626,Z3645⟩,⟨Z1004,(R u43 Z1763 43),Z2808,Z4019⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4114,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1317 u122 122),Z2049,Z3199⟩,⟨Z578,Z1465,Z2384,Z3410⟩,⟨Z840,Z1581,Z2666,Z3721⟩,⟨(R u6 Z1060 6),Z1837,Z2840,Z4036⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4141,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1375,(R u110 Z2156 110),Z3291⟩,⟨(R Z631 u69 69),Z1494,Z2418,Z3491⟩,⟨Z907,Z1636,(R Z2699 u114 114),Z3792⟩,⟨Z1110,Z1890,(R Z2884 u64 64),Z4057⟩⟩,⟨⟨⟨Z457,Z4158,Z457,Z457⟩,Z1393,Z2276,Z3308⟩,⟨(R u7 Z691 7),Z1525,Z2480,Z3579⟩,⟨(R Z950 u67 67),Z1687,Z2757,Z3864⟩,⟨(R u71 Z1156 71),(R u110 (R u70 Z1946 70) 110),(R u121 Z2943 121),Z4074⟩⟩⟩,⟨⟨⟨⟨Z141,Z4096,Z141,Z141⟩,(R u121 Z1252 121),(R u71 Z2004 71),(R u61 (R u57 Z3111 57) 61)⟩,⟨Z528,Z1421,(R u110 Z2367 110),Z3372⟩,⟨(R Z789 u72 72),Z1565,(R Z2644 u123 123),Z3658⟩,⟨Z1035,Z1778,Z2817,Z4024⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4118,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),(R u121 Z2096 121),Z3211⟩,⟨(R Z602 u5 5),(R Z1476 u125 125),(R u43 Z2388 43),Z3427⟩,⟨(R (R Z868 u2 2) u50 50),Z1587,Z2680,Z3756⟩,⟨(R u6 Z1074 6),Z1847,Z2845,Z4043⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4145,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1379,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3295⟩,⟨(R u6 Z650 6),Z1510,(R Z2430 u107 107),Z3512⟩,⟨(R Z921 u3 3),Z1640,Z2738,Z3824⟩,⟨(R u7 Z1127 7),(R Z1901 u69 69),Z2890,Z4061⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4163,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1403,(R u110 Z2306 110),Z3317⟩,⟨(R u71 Z723 71),Z1530,(R u121 Z2529 121),Z3613⟩,⟨Z976,(R (R Z1716 u2 2) u50 50),Z2783,Z3874⟩,⟨Z1172,Z1958,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨Z187,Z4100,Z187,Z187⟩,(R u121 Z1260 121),Z2019,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z561,Z1427,(R u110 Z2374 110),Z3378⟩,⟨(R u1 Z798 1),Z1570,Z2652,Z3707⟩,⟨Z1043,Z1799,Z2829,Z4028⟩⟩,⟨⟨⟨Z368,Z4132,Z368,Z368⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2109 121),Z3246⟩,⟨Z612,(R Z1480 u125 125),(R u43 Z2393 43),Z3437⟩,⟨Z882,(R Z1612 u64 64),Z2690,Z3760⟩,⟨(R u70 Z1091 70),Z1851,Z2850,Z4048⟩⟩,⟨⟨⟨Z424,(R (R Z4149 u50 50) u114 114),Z424,Z424⟩,Z1384,Z2263,Z3299⟩,⟨(R u110 (R u70 Z668 70) 110),Z1514,Z2444,Z3564⟩,⟨Z931,(R u65 Z1673 65),(R Z2747 u125 125),Z3830⟩,⟨(R u71 Z1142 71),(R u6 Z1918 6),Z2903,Z4065⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4167,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1407,Z2315,Z3321⟩,⟨(R u71 Z730 71),Z1534,Z2594,Z3618⟩,⟨Z985,(R (R Z1742 u66 66) u114 114),Z2794,Z3881⟩,⟨Z1193,(R u7 Z1976 7),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z4083 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4107,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1291 u25 25) u58 58),(R Z2034 u8 8),(R u61 Z3129 61)⟩,⟨Z574,Z1456,(R u110 Z2379 110),Z3385⟩,⟨(R u65 Z830 65),Z1575,Z2656,Z3713⟩,⟨(R Z1053 u69 69),Z1828,Z2836,Z4032⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4136,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1371 u123 123),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨Z622,Z1485,Z2410,Z3445⟩,⟨Z898,Z1624,(R Z2694 u114 114),Z3786⟩,⟨(R u70 Z1100 70),Z1883,Z2859,Z4052⟩⟩,⟨⟨⟨Z440,Z4153,Z440,Z440⟩,Z1388,Z2269,Z3303⟩,⟨(R u70 Z676 70),Z1519,(R (R Z2460 u44 44) u64 64),Z3574⟩,⟨Z939,(R u65 Z1681 65),(R Z2752 u125 125),Z3860⟩,⟨(R u71 Z1150 71),(R u70 Z1938 70),Z2909,(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨Z503,Z1411,(R u110 Z2357 110),Z3331⟩,⟨Z749,Z1540,(R (R Z2618 u49 49) u59 59),Z3633⟩,⟨Z992,Z1752,(R Z2804 u114 114),Z4015⟩,⟨Z1204,(R u71 Z1991 71),Z3098,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1246 121),(R u71 Z2000 71),(R Z3104 u122 122)⟩,⟨(R (R Z525 u67 67) u107 107),Z1417,(R u110 Z2362 110),Z3341⟩,⟨Z777,Z1562,Z2627,Z3651⟩,⟨(R Z1027 u5 5),(R Z1769 u3 3),Z2810,Z4020⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4115,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1318 u122 122),(R Z2059 u72 72),(R u110 Z3200 110)⟩,⟨Z579,Z1466,Z2385,Z3413⟩,⟨Z845,Z1582,Z2667,Z3722⟩,⟨(R u6 Z1069 6),Z1839,Z2841,Z4040⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4142,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1376,(R u110 Z2161 110),Z3292⟩,⟨(R u6 Z638 6),Z1506,Z2422,Z3500⟩,⟨Z911,Z1637,Z2700,Z3816⟩,⟨(R u7 Z1113 7),Z1892,(R Z2885 u64 64),Z4058⟩⟩,⟨⟨⟨Z459,Z4159,Z459,Z459⟩,Z1394,(R (R Z2298 u41 41) u46 46),Z3314⟩,⟨(R u71 Z714 71),Z1526,Z2486,Z3591⟩,⟨Z951,Z1693,(R Z2778 u50 50),Z3866⟩,⟨Z1158,(R u70 Z1947 70),(R u121 Z2944 121),Z4075⟩⟩⟩,⟨⟨⟨⟨Z161,Z4097,Z161,Z161⟩,(R u121 Z1255 121),Z2005,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R Z550 u44 44),Z1422,(R u110 Z2369 110),Z3373⟩,⟨(R Z791 u72 72),Z1566,(R Z2645 u123 123),Z3663⟩,⟨Z1037,Z1784,Z2819,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4119,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1322,(R u121 Z2098 121),(R u61 Z3227 61)⟩,⟨(R Z604 u5 5),(R Z1477 u125 125),(R u43 Z2389 43),Z3430⟩,⟨Z872,Z1595,Z2681,Z3757⟩,⟨(R u6 Z1076 6),Z1848,Z2846,Z4044⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4146,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1380,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3296⟩,⟨(R u70 Z661 70),Z1511,(R Z2431 u107 107),Z3515⟩,⟨Z926,(R u1 Z1644 1),Z2739,Z3826⟩,⟨(R u7 Z1129 7),(R Z1903 u69 69),Z2896,Z4062⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4164,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1404,(R u110 Z2307 110),Z3318⟩,⟨(R u71 Z726 71),Z1531,(R u121 Z2531 121),Z3614⟩,⟨Z977,Z1720,Z2787,Z3875⟩,⟨Z1174,(R u7 Z1962 7),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4101,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 Z1261 121),Z2023,(R u61 (R u57 Z3122 57) 61)⟩,⟨Z563,Z1428,(R u110 Z2376 110),Z3380⟩,⟨(R u65 Z821 65),Z1571,Z2653,Z3708⟩,⟨Z1045,Z1800,Z2833,Z4029⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4133 u50 50) u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1346 u25 25) u59 59),(R Z2112 u107 107),Z3247⟩,⟨Z616,Z1481,(R u43 Z2394 43),Z3439⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1613 u64 64),Z2691,Z3762⟩,⟨(R u70 Z1093 70),(R Z1875 u5 5),Z2855,Z4049⟩⟩,⟨⟨⟨Z431,(R (R Z4150 u50 50) u114 114),Z431,Z431⟩,Z1385,Z2264,Z3300⟩,⟨(R u70 Z670 70),Z1516,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3566⟩,⟨Z933,(R u65 Z1675 65),(R Z2748 u125 125),Z3854⟩,⟨(R u71 Z1144 71),(R u6 Z1921 6),Z2906,Z4066⟩⟩,⟨⟨(R u43 Z490 43),Z1408,Z2317,Z3323⟩,⟨(R u71 Z732 71),Z1535,Z2613,Z3619⟩,⟨Z986,(R (R Z1744 u66 66) u114 114),(R Z2800 u114 114),Z3883⟩,⟨Z1198,(R u7 Z1977 7),Z3095,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4108,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1292 u25 25) u58 58),Z2038,Z3158⟩,⟨Z575,Z1457,(R u110 Z2381 110),Z3386⟩,⟨(R u65 Z832 65),Z1576,Z2657,Z3716⟩,⟨(R Z1054 u69 69),Z1830,Z2837,Z4033⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4138,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1372 u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨Z625,Z1486,Z2411,Z3446⟩,⟨Z900,Z1625,(R Z2695 u114 114),Z3787⟩,⟨(R u70 Z1102 70),Z1884,Z2865,Z4054⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4154,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1390,(R Z2270 u107 107),Z3304⟩,⟨(R u110 (R u70 Z677 70) 110),Z1520,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3575⟩,⟨Z942,(R u65 Z1682 65),Z2753,Z3861⟩,⟨(R u71 Z1152 71),(R u110 (R u70 Z1940 70) 110),Z2910,Z4071⟩⟩,⟨⟨Z506,Z1412,(R u110 Z2358 110),Z3333⟩,⟨Z751,Z1541,(R Z2619 u59 59),Z3641⟩,⟨Z993,(R u43 Z1754 43),(R Z2805 u114 114),Z4016⟩,⟨Z1207,(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
