import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103916399665309) (lf 140203773485287) (lf 141841429446674)) (node (lf 120409073901723) (lf 1646787) (lf 141304358969585) (lf 120409073901723)) (node (lf 102816082665643) (lf 120960574849172) (lf 3252619) (lf 102816082665643)) (node (lf 846776247694688404) (lf 196819561537574) (lf 123159530176596) (lf 846776247694688404))) (node (node (lf 148439304618014) (lf 35738356244535) (lf 141303419314353) (lf 148439304618014)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 3219847) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 120960977551514) (lf 100065759117336) (lf 11879686315)) (node (lf 35737953542169) (lf 132506789159081) (lf 128658296356966) (lf 35737953542169))) (node (node (lf 99516071190675) (lf 140200551866551) (lf 1040509) (lf 99516071190675)) (node (lf 1335331) (lf 15906480331) (lf 3293455) (lf 1335331)) (node (lf 12819226791) (lf 121510733455517) (lf 102266661453876) (lf 12819226791)) (node (lf 101716973658265) (lf 1071986469458690218) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1499295) (lf 141300197728441) (lf 140754468831452) (lf 1499295)) (node (lf 56628540137507) (lf 62128917192783) (lf 3424597) (lf 56628540137507)) (node (lf 1080969475564863656) (lf 12986944728738600517712) (lf 136351656640566) (lf 1080969475564863656)) (node (lf 855787295844221082) (lf 1135039063399170220) (lf 855787295844221082) (lf 855787295844221082)))) (node (node (node (lf 13020446866) (lf 106115557138605) (lf 140203773452495) (lf 13020446866)) (node (lf 981886983818403986) (lf 1892553) (lf 141304358904001) (lf 981886983818403986)) (node (lf 129205167038635) (lf 53332287332377) (lf 3449251) (lf 129205167038635)) (node (lf 170428463513655) (lf 66528037642343) (lf 1785946) (lf 170428463513655))) (node (node (lf 13825851550) (lf 69823350956079) (lf 1859763) (lf 13825851550)) (node (lf 12819095707) (lf 129207314784459) (lf 3514795) (lf 12819095707)) (node (lf 11879686309) (lf 53332555817045) (lf 123155503644696) (lf 11879686309)) (node (lf 66524816023593) (lf 1080992019110232232) (lf 138554572243056) (lf 66524816023593))) (node (node (lf 117110136283283) (lf 140200551833759) (lf 1040491) (lf 117110136283283)) (node (lf 15235080355) (lf 15906480325) (lf 3391797) (lf 15235080355)) (node (lf 1450033) (lf 139103322218701) (lf 1474612) (lf 1450033)) (node (lf 7084382990303170461848) (lf 1941613) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 10268876937) (lf 1614019) (lf 2089087) (lf 10268876937)) (node (lf 127005875314855) (lf 132505178595529) (lf 3440993) (lf 127005875314855)) (node (lf 12148170899) (lf 140752589652176) (lf 128655343566906) (lf 12148170899)) (node (lf 1548349) (lf 62129856897071) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11275534473) (lf 139101174472861) (lf 1974385) (lf 11275534473)) (node (lf 10537361557) (lf 126457663258818) (lf 141304224751809) (lf 10537361557)) (node (lf 129205167022243) (lf 53332287234073) (lf 3187075) (lf 129205167022243)) (node (lf 855785096552530086) (lf 66528037642313) (lf 1835104) (lf 855785096552530086))) (node (node (lf 1269907) (lf 106115691405487) (lf 206716307046456) (lf 1269907)) (node (lf 53330676293657) (lf 129207314768067) (lf 3195149) (lf 53330676293657)) (node (lf 15906349229) (lf 53332555767885) (lf 136349643374616) (lf 15906349229)) (node (lf 101717107974313) (lf 131407546245323) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 117110136348821) (lf 9371810785588483047582) (lf 876603) (lf 117110136348821)) (node (lf 99517145063587) (lf 6376005711) (lf 3391803) (lf 99517145063587)) (node (lf 97318524526761) (lf 9298167940976811278492) (lf 138550545711156) (lf 97318524526761)) (node (lf 105016045559979) (lf 132507057873101) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 10404224882845128286226) (lf 1859779) (lf 140754603065534) (lf 10404224882845128286226)) (node (lf 1035927981531652258) (lf 1080978823360118984) (lf 3457383) (lf 1035927981531652258)) (node (lf 12550824099) (lf 15772475619) (lf 126456722931776) (lf 12550824099)) (node (lf 35738221977645) (lf 69826438291503) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1417373) (lf 9298023808194401697948) (lf 13577312604388730732592) (lf 1417373)) (node (lf 14832378013) (lf 15638012101) (lf 9482770506746634698944) (lf 14832378013)) (node (lf 3288703013) (lf 12765570287955624935450) (lf 3359103) (lf 3288703013)) (node (lf 35737953558569) (lf 136904835915945) (lf 1966192) (lf 35737953558569))) (node (node (lf 46732801122323) (lf 140200686117039) (lf 141303956185273) (lf 46732801122323)) (node (lf 864779649745649816) (lf 7315497029) (lf 3162383) (lf 864779649745649816)) (node (lf 11879702695) (lf 139103322218715) (lf 1376296) (lf 11879702695)) (node (lf 136901614297257) (lf 131407411962059) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1302681) (lf 11806208975238511067168) (lf 1711436585126035516) (lf 1302681)) (node (lf 98967322140834) (lf 1695947) (lf 3522881) (lf 98967322140834)) (node (lf 106114751766697) (lf 53332690034719) (lf 123157516910646) (lf 106114751766697)) (node (lf 105015911276699) (lf 139104396091597) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 120407060603027) (lf 117111747289283) (lf 141304359002361) (lf 120407060603027)) (node (lf 8560118005452542083208) (lf 121510330671253) (lf 3309935) (lf 8560118005452542083208)) (node (lf 101716973740181) (lf 15772442787) (lf 116561655005256) (lf 101716973740181)) (node (lf 106115557187757) (lf 132507192090799) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1335443) (lf 139100906021045) (lf 131407411994831) (lf 1335443)) (node (lf 120409073868947) (lf 15503794371) (lf 141304358969569) (lf 120409073868947)) (node (lf 129204361732267) (lf 120960574849172) (lf 3375481) (lf 129204361732267)) (node (lf 846777897163456660) (lf 16040927463) (lf 1736788) (lf 846777897163456660))) (node (node (lf 1433759) (lf 35738356244511) (lf 9445818464107210014928) (lf 1433759)) (node (lf 10805829787) (lf 129206509478091) (lf 3227907) (lf 10805829787)) (node (lf 11611234469) (lf 120960977551514) (lf 105563317338136) (lf 11611234469)) (node (lf 66524816023605) (lf 136904835670185) (lf 138553901154406) (lf 66524816023605))) (node (node (lf 117108257235091) (lf 140200551866543) (lf 1024107) (lf 117108257235091)) (node (lf 11476967587) (lf 14027432133) (lf 3490073) (lf 11476967587)) (node (lf 16040452263) (lf 139103053766861) (lf 105565196386356) (lf 16040452263)) (node (lf 136901614280873) (lf 1071986469458493610) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 100066162573458) (lf 7121298999747529801888) (lf 140754468831420) (lf 100066162573458)) (node (lf 56628540203047) (lf 62128917192781) (lf 3490133) (lf 56628540203047)) (node (lf 12282405043) (lf 12986944728738600517664) (lf 138550679928886) (lf 12282405043)) (node (lf 855787295844155546) (lf 1957999) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 1122313) (lf 106115557138589) (lf 140203773452463) (lf 1122313)) (node (lf 1286173) (lf 1695939) (lf 141304358772929) (lf 1286173)) (node (lf 102816082649251) (lf 66526426865737) (lf 3473785) (lf 102816082649251)) (node (lf 170428463505446) (lf 62129454243881) (lf 128657491050586) (lf 170428463505446))) (node (node (lf 1812111379) (lf 69823350956063) (lf 1851570) (lf 1812111379)) (node (lf 1564831) (lf 120410416439491) (lf 3547567) (lf 1564831)) (node (lf 12685025453) (lf 53332555817037) (lf 1245208) (lf 12685025453)) (node (lf 66524816023577) (lf 1117020816129196200) (lf 138555109113976) (lf 66524816023577))) (node (node (lf 99516339658901) (lf 7084410014100092207262) (lf 1040475) (lf 99516339658901)) (node (lf 12013887651) (lf 15906611405) (lf 3424565) (lf 12013887651)) (node (lf 62126769446959) (lf 139103322218653) (lf 126455917625396) (lf 62126769446959)) (node (lf 9150449853405433594024) (lf 68727060930667) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 12416393365) (lf 13624713411) (lf 8523604031) (lf 12416393365)) (node (lf 100617059360931) (lf 123709085556937) (lf 3490145) (lf 100617059360931)) (node (lf 12550856883) (lf 123709823778976) (lf 138550948364346) (lf 12550856883)) (node (lf 35738222026805) (lf 69826572574799) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 13423018121) (lf 139100905971885) (lf 13577312605488510992464) (lf 13423018121)) (node (lf 12684861595) (lf 12101532535098593321028) (lf 141304224686305) (lf 12684861595)) (node (lf 837765199746654370) (lf 66526963769369) (lf 3219847) (lf 837765199746654370)) (node (lf 1515577) (lf 66528037642281) (lf 136354475212896) (lf 1515577))) (node (node (lf 1466515) (lf 106115691405471) (lf 206716306915384) (lf 1466515)) (node (lf 106113677893785) (lf 981897982156300482) (lf 3244301) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 53332555767837) (lf 98967321215016) (lf 8707709976289488486564)) (node (lf 101717107974297) (lf 131407546245291) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 810733705035423890) (lf 35738356162593) (lf 745531) (lf 810733705035423890)) (node (lf 99517413499043) (lf 7449862223) (lf 3350935) (lf 99517413499043)) (node (lf 132503030849709) (lf 9298167940976408625308) (lf 102266795671606) (lf 132503030849709)) (node (lf 105016045559963) (lf 132507057873069) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 102815008792731) (lf 46734412128323) (lf 17181958334) (lf 102815008792731)) (node (lf 128105521160357) (lf 1080987069898670284) (lf 3539303) (lf 128105521160357)) (node (lf 12550824083) (lf 15504007363) (lf 128655746220096) (lf 12550824083)) (node (lf 35738221977629) (lf 110621361578709332567638062) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1679517) (lf 9298023808194401632412) (lf 141303419363561) (lf 1679517)) (node (lf 12684861589) (lf 13490495625) (lf 9482770504547611443392) (lf 12684861589)) (node (lf 7315267629) (lf 121510733373595) (lf 3383707) (lf 7315267629)) (node (lf 66524816023607) (lf 128108608430249) (lf 2031736) (lf 66524816023607))) (node (node (lf 46732801155093) (lf 140200686117023) (lf 17181909224) (lf 46732801155093)) (node (lf 1008894837821505688) (lf 14027432139) (lf 3211535) (lf 1008894837821505688)) (node (lf 12819243183) (lf 123709890977949) (lf 128654135607336) (lf 12819243183)) (node (lf 106115288703145) (lf 131407411962027) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1499289) (lf 11806208974138999439392) (lf 141304224653533) (lf 1499289)) (node (lf 98967590576290) (lf 16040714443) (lf 3547567) (lf 98967590576290)) (node (lf 132503030833321) (lf 69825498701903) (lf 1490998) (lf 132503030833321)) (node (lf 105015911211163) (lf 139104396091565) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 120409073885339) (lf 117111747322053) (lf 141304359002353) (lf 120409073885339)) (node (lf 8560118009301034107016) (lf 14765695172) (lf 3441009) (lf 8560118009301034107016)) (node (lf 846777897163571364) (lf 1053968771877191842) (lf 123158724870216) (lf 846777897163571364)) (node (lf 106115557187741) (lf 140203907735783) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1597587) (lf 139100906021037) (lf 140203773485263) (lf 1597587)) (node (lf 837756402579759250) (lf 1695945) (lf 141304358969537) (lf 837756402579759250)) (node (lf 102815948431523) (lf 53332287332425) (lf 3408249) (lf 102815948431523)) (node (lf 1499191) (lf 1071984270166999206) (lf 128657088397396) (lf 1499191))) (node (node (lf 1695903) (lf 35738356211759) (lf 8892402629997261095088) (lf 1695903)) (node (lf 1319071) (lf 120410282221763) (lf 3416479) (lf 1319071)) (node (lf 12684992683) (lf 14698496154) (lf 109961363914776) (lf 12684992683)) (node (lf 66524279119913) (lf 1117024664621465800) (lf 131957099724906) (lf 66524279119913))) (node (node (lf 99516339626131) (lf 140200551866527) (lf 1024091) (lf 99516339626131)) (node (lf 15235063971) (lf 15906513101) (lf 3277083) (lf 15235063971)) (node (lf 16040583343) (lf 139103053766813) (lf 109963242962996) (lf 16040583343)) (node (lf 106115288604825) (lf 1062978719843958954) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 10330573028833030774804) (lf 9445602263833815416992) (lf 140754468700348) (lf 10330573028833030774804)) (node (lf 96218610196643) (lf 62128917192777) (lf 3391835) (lf 96218610196643)) (node (lf 12550840499) (lf 12986944728738332016672) (lf 123157785346106) (lf 12550840499)) (node (lf 846779546229620890) (lf 62129856929895) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 145138219417609) (lf 139101174472885) (lf 8855513644349823500462) (lf 145138219417609)) (node (lf 1946378261) (lf 1892547) (lf 141304224751857) (lf 1946378261)) (node (lf 129204361715875) (lf 66526426865689) (lf 3506553) (lf 129204361715875)) (node (lf 12819308727) (lf 66527500755017) (lf 138553095848026) (lf 12819308727))) (node (node (lf 1220755) (lf 69823216705591) (lf 2039929) (lf 1220755)) (node (lf 53330676293663) (lf 129206509461699) (lf 3227913) (lf 53330676293663)) (node (lf 12684992677) (lf 53332555816989) (lf 128653061865496) (lf 12684992677)) (node (lf 66524279021593) (lf 1925227) (lf 139654889193596) (lf 66524279021593))) (node (node (lf 117108525703317) (lf 9371810785588751548590) (lf 1040443) (lf 117108525703317)) (node (lf 29140078338083) (lf 8707854109071898132676) (lf 3359031) (lf 29140078338083)) (node (lf 62126769446957) (lf 139103053717709) (lf 128654940913716) (lf 62126769446957)) (node (lf 9150449853405433495704) (lf 13429788191944845393964) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 828750302635262088) (lf 15235326147) (lf 1720444884026638398) (lf 828750302635262088)) (node (lf 127005338427555) (lf 132505178579145) (lf 3514795) (lf 127005338427555)) (node (lf 12282388643) (lf 140752589652128) (lf 123158187999296) (lf 12282388643)) (node (lf 35738222026797) (lf 69826572574767) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 13423149193) (lf 139100905971869) (lf 13577312605488510992432) (lf 13423149193)) (node (lf 14832345243) (lf 12101532535098593320968) (lf 141304224686273) (lf 14832345243)) (node (lf 1053937981860438178) (lf 66526426767385) (lf 3416479) (lf 1053937981860438178)) (node (lf 35737953558581) (lf 62129453998121) (lf 1884262) (lf 35737953558581))) (node (node (lf 12013756563) (lf 140200686117051) (lf 1693419987324829752) (lf 12013756563)) (node (lf 123705863938201) (lf 1053955576194228418) (lf 3293453) (lf 123705863938201)) (node (lf 1433647) (lf 123709890978005) (lf 100066832859176) (lf 1433647)) (node (lf 136901614297269) (lf 130307900334283) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 954848893111279762) (lf 11806208975238779568176) (lf 2072701) (lf 954848893111279762)) (node (lf 99517413531813) (lf 14027448523) (lf 3375425) (lf 99517413531813)) (node (lf 106114751783081) (lf 53332690034767) (lf 105565330604086) (lf 106114751783081)) (node (lf 103916399648923) (lf 139104127639757) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 120407194837147) (lf 46734412161093) (lf 140754603065534) (lf 120407194837147)) (node (lf 6789194545579406164104) (lf 1531274456747122756) (lf 3342701) (lf 6789194545579406164104)) (node (lf 1387141674337476644) (lf 15504007331) (lf 136352327729216) (lf 1387141674337476644)) (node (lf 68723839311925) (lf 140203907735787) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1679533) (lf 9298023808193998979228) (lf 141303419347177) (lf 1679533)) (node (lf 14832345237) (lf 14027399305) (lf 9482761497348356702400) (lf 14832345237)) (node (lf 4094009381) (lf 14765744330) (lf 3441023) (lf 4094009381)) (node (lf 66524279136297) (lf 136905372803273) (lf 2064508) (lf 66524279136297))) (node (node (lf 46732801187861) (lf 105015911309487) (lf 17181909176) (lf 46732801187861)) (node (lf 1008911880453079196) (lf 13758980293) (lf 3244303) (lf 1008911880453079196)) (node (lf 12819226795) (lf 121510733455565) (lf 138549740404776) (lf 12819226795)) (node (lf 106115288703129) (lf 129207851638955) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1302675) (lf 141300197744829) (lf 141304224522429) (lf 1302675)) (node (lf 1368103) (lf 1958095) (lf 3457353) (lf 1368103)) (node (lf 132504104607917) (lf 69825498701855) (lf 126456051843126) (lf 132504104607917)) (node (lf 102816351084699) (lf 1080994218401956012) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 102815008776339) (lf 112163609419970) (lf 141304359002337) (lf 102815008776339)) (node (lf 1400875) (lf 14765695124) (lf 3457393) (lf 1400875)) (node (lf 846777897163571348) (lf 196819964199015) (lf 1638472) (lf 846777897163571348)) (node (lf 139101174472891) (lf 140203907735759) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1597603) (lf 139100906021021) (lf 140203773485231) (lf 1597603)) (node (lf 981871590655615122) (lf 15503843529) (lf 141304358904033) (lf 981871590655615122)) (node (lf 129204227498147) (lf 66526963769429) (lf 3424633) (lf 129204227498147)) (node (lf 1396149973103861798) (lf 1908841) (lf 136353669906516) (lf 1396149973103861798))) (node (node (lf 1695919) (lf 69823350956087) (lf 9445818464106941382832) (lf 1695919)) (node (lf 1302683) (lf 129206375243971) (lf 3449251) (lf 1302683)) (node (lf 15906218155) (lf 1810525) (lf 116558433779736) (lf 15906218155)) (node (lf 66524279119897) (lf 1117024664621465768) (lf 138554169589866) (lf 66524279119897))) (node (node (lf 117108525670547) (lf 140200551833775) (lf 1024059) (lf 117108525670547)) (node (lf 11476983971) (lf 14832738501) (lf 3309867) (lf 11476983971)) (node (lf 8781505959783715651750) (lf 139103322218709) (lf 123157382692916) (lf 8781505959783715651750)) (node (lf 136902151184537) (lf 1071985919098699946) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 10330573028833030774792) (lf 5033730115) (lf 139104060407996) (lf 10330573028833030774792)) (node (lf 100617059377319) (lf 123709085573321) (lf 3318163) (lf 100617059377319)) (node (lf 12148170915) (lf 12986944727638820388896) (lf 1523770) (lf 12148170915)) (node (lf 855786745484361882) (lf 69826572574823) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 110512261243017) (lf 139101174472877) (lf 9372026984762097385646) (lf 110512261243017)) (node (lf 10805813403) (lf 1892559) (lf 141304224751841) (lf 10805813403)) (node (lf 129205167055019) (lf 66526963769417) (lf 3539321) (lf 129205167055019)) (node (lf 12819292339) (lf 66527500754985) (lf 139652607492186) (lf 12819292339))) (node (node (lf 10403094675) (lf 106115691405495) (lf 206716307046488) (lf 10403094675)) (node (lf 53330676293661) (lf 129207314800843) (lf 3178765) (lf 53330676293661)) (node (lf 15906218149) (lf 51133398294557) (lf 131951596797976) (lf 15906218149)) (node (lf 106115288719541) (lf 131407546245347) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 117110136316053) (lf 9371810785588751548574) (lf 876635) (lf 117110136316053)) (node (lf 95119098552483) (lf 1695823) (lf 3522871) (lf 95119098552483)) (node (lf 62126769446953) (lf 139103053717661) (lf 131953475846196) (lf 62126769446953)) (node (lf 11584834534455803985946) (lf 139104396091627) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1269787) (lf 1663171) (lf 17181958382) (lf 1269787)) (node (lf 1035927981128999074) (lf 132506252353737) (lf 3359079) (lf 1035927981128999074)) (node (lf 12282388627) (lf 1153045214430625952) (lf 1572928) (lf 12282388627)) (node (lf 68723839311931) (lf 69826438324327) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 147339658756124) (lf 9298023808194401697964) (lf 13577312605488242360368) (lf 147339658756124)) (node (lf 10805813397) (lf 14027399365) (lf 141304224555201) (lf 10805813397)) (node (lf 3288703019) (lf 1794139) (lf 3441021) (lf 3288703019)) (node (lf 66524279136309) (lf 132506789404873) (lf 1917034) (lf 66524279136309))) (node (node (lf 1220629) (lf 140200686117047) (lf 1693419987324829752) (lf 1220629)) (node (lf 123708011454617) (lf 7315529805) (lf 3326221) (lf 123708011454617)) (node (lf 7449468967) (lf 123709890977997) (lf 105564391079976) (lf 7449468967)) (node (lf 136902151184567) (lf 130307900137643) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1253523) (lf 11806208975238779568160) (lf 8389369917) (lf 1253523)) (node (lf 94569275629730) (lf 1712335) (lf 3408193) (lf 94569275629730)) (node (lf 132503030849705) (lf 69825498701915) (lf 116560447045686) (lf 132503030849705)) (node (lf 105015911276715) (lf 139104127639725) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 102814874558611) (lf 117111478853827) (lf 17114710206) (lf 102814874558611)) (node (lf 8560081976655523119240) (lf 1531274456747122708) (lf 3285391) (lf 8560081976655523119240)) (node (lf 1387141674337476628) (lf 15772442819) (lf 138551351017536) (lf 1387141674337476628)) (node (lf 106115557187765) (lf 132507192090831) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13691617436) (lf 1564735) (lf 141303419314385) (lf 13691617436)) (node (lf 14832607389) (lf 1044949476249731208) (lf 3195139) (lf 14832607389)) (node (lf 7315234853) (lf 14765744282) (lf 92369177608216) (lf 7315234853)) (node (lf 66524279136281) (lf 136905372803241) (lf 2080894) (lf 66524279136281))) (node (node (lf 86321931657363) (lf 105015911309471) (lf 16712007864) (lf 86321931657363)) (node (lf 1008911880453079192) (lf 14832738507) (lf 3260687) (lf 1008911880453079192)) (node (lf 16040452267) (lf 139103053766869) (lf 100067638165556) (lf 16040452267)) (node (lf 136902151184565) (lf 1071986469458690250) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1499283) (lf 141300197744825) (lf 139104127525053) (lf 1499283)) (node (lf 56628540153895) (lf 53331750412361) (lf 3391829) (lf 56628540153895)) (node (lf 132504104607913) (lf 53332689952801) (lf 128655075131446) (lf 132504104607913)) (node (lf 855787295844221098) (lf 1135037413930401964) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 120407194820755) (lf 116561924366530) (lf 141304359002305) (lf 120407194820755)) (node (lf 10994736874783114616866) (lf 14295793812) (lf 3482023) (lf 10994736874783114616866)) (node (lf 828761849185206420) (lf 1612349146718330918) (lf 136352864600136) (lf 828761849185206420)) (node (lf 103916399665325) (lf 140203907735727) (lf 103916399665325) (lf 103916399665325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16622d7c091003d 0x16c62cd85950712 0x16ce0cb819b0a85 0x16cc2aa81a30a7d) (w 0x16de0c9817b0b6b 0x15522dcc1a90a69 0xe2421745bb8346 0x16fe02782fe8b7b)) (q (w 0xefa2e0c3890861 0x145a2e1c26d04d6 0x12ec01045c5894e 0x5940fb81e08b8f) (w 0x172e157831c8b93 0x17361eb83d5003d 0x140c2e7c51b0999 0x222e9c1870ba3))) (q (q (w 0xf122eac37706f2 0x12c22ebc3770562 0x12ec250c0170942 0x101c20280288963) (w 0x1766154801e8977 0xf1c09882c1003d 0x5cc00445db8782 0x7a2efc1710bbb)) (q (w 0x178e10385e1840a 0x7a2f2c2070b99 0xdc421545e78686 0x17ae041831e8bd3) (w 0x11da2f6c09f03c1 0x13fc27845ef848a 0x17c628a850489e3 0xff42f9c47b08dd)))) (q (q (q (w 0x91412180288beb 0x17e616084608bef 0x222fdc5f708ed 0x11ba2fec2b10222) (w 0x51401445ff8902 0x180e08883c68c03 0x181620582dd0051 0x17e2300c2dd0c01)) (q (w 0x82400f45f9857e 0x13be28d84ee8c0f 0x140a2f8c5f10991 0x18261be84ef89de) (w 0x137a28cc51b0a31 0x12a4271460b8a2a 0x138e107801e8953 0x129625285050865))) (q (q (w 0xcd418f44df89be 0x5d425284c88c1b 0x57e0af8264894b 0xbea132c34d08c1) (w 0xabc192460f84f2 0x5ac0fe81e08c23 0x185625385068c27 0x1336266851b09a9)) (q (w 0x130a26ac27b05f5 0xf6c00f44c389da 0x132628a84c88a37 0x129c27444d789ae) (w 0x185e0a08028894f 0xe1230cc40908dd 0x1714265461b81d2 0x146e1ec851a8997))))) (q (q (q (q (w 0xf022e2c2690521 0xb941b2461d8852 0x5940fb817a8c3f 0x188e1ec801e8c43) (w 0x188a0afc1bb02bd 0x1732311c2150426 0x1194231817d013a 0x189e30585048c4b)) (q (w 0x5f226ec4ff09b9 0xba42134629841a 0xd142f3442787fa 0x1184231820f0bcf) (w 0x18b610884648c57 0x16642be83950a71 0x11cc11d8600872b 0x844271462f88de))) (q (q (w 0x118c1a7851a89c7 0xf64132463188ca 0x99624a863109c6 0x85e10c8019042d) (w 0x86613582bd04fd 0xbda13fc03b02ed 0xbda1ecc50d0952 0x69c21944a98076)) (q (w 0x12be25780168c67 0x47608e811904b5 0x127a258c4b10041 0x17440c4449f8a26) (w 0x17461f7837e8a27 0x136231ac3ef06f9 0x11ec23044ab8956 0x18de15a832489b3)))) (q (q (q (w 0x105231cc33908c9 0x129c283463b829e 0x6ac058843306c6 0xc002837a894f) (w 0xec1ec84348a0f 0x137c17b43d9861a 0xc141728360886b 0xdfe06f837e860b)) (q (w 0x10ba26fc3070b79 0xeec0f345bd860e 0x72c02781cc8777 0x129e18984a68c7b) (w 0xdf231fc0490301 0x5940f0464187ca 0x175c0ee83248c87 0x20c31b46458562))) (q (q (w 0x13b42754647800a 0x13b6304842e89d7 0xbd225ec4bd0041 0x13f2313c42f0c4e) (w 0x177c21544fd89fe 0x192601a808489ff 0x18de00280310c6d 0xc92267c4db099d)) (q (w 0x5ac21544db877a 0x138628484e08c97 0x1272284c47908dd 0x193623b846f046a) (w 0xad2327c09b0a35 0x144425c465184d6 0x144611c80288973 0xa2329c2470051)))))) (q (q (q (q (q (w 0x195e23986558476 0x19661ff824308e1 0x15232dc0ab0051 0x19760bf817b0136) (w 0x976130825d0321 0x9861948357094d 0x129e1a4834b003d 0x197e1a7834d003d)) (q (w 0x932330c5f102e9 0x7a126c24f0046 0x4c4127c0930bf2 0xcfc232831f063a) (w 0x6c00c83dc8bf3 0x199607481908cc7 0x79c0ef80930bb5 0x19a608881de8ccf))) (q (q (w 0x77a335c10f03bd 0x127c000461d8c3a 0x1f603e8008893f 0x12d600b84e70969) (w 0x19b62ef807d03c1 0x77a25cc4b90041 0xf4c00f466f8212 0x42400f467187a2)) (q (w 0xfe41fb80288ce7 0x19de00e821c8ceb 0x95a33cc09f06a6 0x194233dc0b10342) (w 0x69c1ec4651857a 0x180e1bc860287b3 0x5a000c4a30001 0x12dc00b44a38966)))) (q (q (q (w 0x12ce25f8020802f 0x1342010c4c10041 0x145427244b78a2a 0x12b628084ac897f) (w 0x12ca000c5010001 0x139c01044b389ee 0x5e26980168043 0x952260c22f0c25)) (q (w 0x66406f8187099a 0x5bc00444cd8442 0xefc09383c689a3 0x5f409680d689a7) (w 0x134c1f044e582fe 0x9ac13c84e7877e 0xbfc04e82fa89ef 0x14041a882fa8a03))) (q (q (w 0x1644189852a8a2b 0xf2e1e585968c27 0x5f40c1816701ad 0x10ac062817a8cfb) (w 0xe4c2cd467f82ce 0x14c4188857e8d03 0xc4c292457f8b26 0xc5429446838af6)) (q (w 0xc562bf8683061e 0x10aa2bfc3770855 0x1662341c37902ce 0xdcc00443cb8796) (w 0x110c2b4468586ea 0x134c0894569888e 0x19c41df4687878e 0x44433883c08d13))))) (q (q (q (q (w 0x67c0ce851e8d17 0x14d40d685208d1b 0x82c0be468d8d1a 0xb84258468f80a2) (w 0x444333469185c6 0x1a4e08183c28ccf 0x14d629981970a69 0x14d40ce81a50a7d)) (q (w 0x119410885cc8a6b 0x71c21e421188c2 0x13360a784cc838f 0xd342e684e308c5) (w 0x62234ac211069e 0x2c40334697845a 0x5e00b84f480cf 0x118c232834f0b99))) (q (q (w 0x12a618484a889eb 0x1a6619983310941 0x118234dc33f05f9 0x118a2fcc33f0bf2) (w 0x11342cf469d8b9a 0x7ac05682568d3f 0xde408383c08d43 0x19ec26b81768d47)) (q (w 0xd1431644d78076 0x1a960f5856e8cf7 0xbd2353c3070865 0xe421a427384e6) (w 0x1a6413980010073 0x12e425e85c7095e 0xc1c21985050c16 0x9ce14080088003)))) (q (q (q (w 0x1342257c28f0051 0x7ac26b44b982da 0x19ec2e6862a897b 0x135e02d855a89a3) (w 0x264036462b8a56 0x37c2e984308cf7 0x1fc004438f871e 0x1aa613780088ba7)) (q (w 0x119a355c5cd08cd 0x1e400446ad89c6 0x24401780528d5f 0x3ae07581908d63) (w 0x22359c2b10011 0xde421546b5851a 0x6160c2862a8d6f 0xad20b7c16f0855))) (q (q (w 0xa6413e462b85b2 0x1ac417e46b984d2 0x1af616b82f28d77 0x12f235fc45b0639) (w 0xf9c2ca44bd8342 0x132c0bb46c18b32 0xb8c15c84128997 0x128e25684a28573)) (q (w 0x12b613582bd04f9 0x17c00446c385f6 0x3ae0b680ea8d8b 0x129a0b6c0310109) (w 0x83e108869d041e 0x83a363c34705f9 0xbf2107c2110696 0x9a413e4211866a))))))) (q (q (q (q (q (q (w 0x1b2e0c4855a8d93 0xa213fc1a104fd 0x17c40bb46cd850a 0xc3401d863302ef) (w 0x18ce01680528be3 0x1182367c51b08c5 0x10a434346d18a36 0x1b4e05380628d0f)) (q (w 0x77a36ac1bd0c41 0xb141b446d78482 0x53c1c98416858b 0xe4e051836a829f) (w 0x79a36cc1ef0999 0xc8a36dc1e1024a 0xca425446dd80f6 0x1b86164801e8dbf))) (q (q (w 0x1b8e1098215003d 0x11ca372c04f02f9 0xa7a373c235090a 0x29405e46bd8d7a) (w 0x43c1e040a580da 0x105c12983668dd3 0x1434275850b09fa 0x1bb623e846e8dd7)) (q (w 0x17c2317c47f0c5d 0x88c35045f1834e 0x1a860fb81de8447 0x79a377c1fd03bd) (w 0x942378c10f0486 0x128c00646f3828a 0x128e08781e6801b 0x95237ac3f50939)))) (q (q (q (w 0x5d60f881750232 0x60237bc24303bd 0x106c23946f98406 0x101423b441b88ee) (w 0x1bf623d84728df7 0x11c2032c0b100c9 0x125c10746ff88f6 0x1c060fa8458841f)) (q (w 0x35a381c47d08c1 0x70e0be81810386 0x212382c1230225 0xb2413e47078126) (w 0x27c04a81e28e13 0x5360a684b08e17 0x153c2a184cd0a81 0x152e299854b0a7e))) (q (q (w 0x59c386c1690011 0x1c4611c84708e1f 0x8ec23947138816 0xda617783688e2b) (w 0x1c5e2e6821508c9 0x119423082070a35 0x146c1028462840f 0x1c66103834b094e)) (q (w 0x1c6e165809f003d 0x8060ff8201003d 0x77a38ec1110789 0xbf238fc20302ca) (w 0x9b413e4721809e 0x1c9604183228e47 0x1192393c08303c9 0x9c4148472988fa))))) (q (q (q (q (w 0x1cb6158831c8e57 0xb4616882d30825 0xa420a6c14b0299 0x1402942d384de) (w 0x1cc611a84708e5f 0x602399c3f50912 0x4441e04735809e 0x1ce610184668e6f)) (q (w 0x10ea39dc0c301ad 0x7040bf473d890a 0x5ac12081908e7f 0x1b4e01886d28e83) (w 0xb4a382c0c30e09 0x5ac36b42d385b2 0x1c761bc871c8daf 0x194a27bc26d09ed))) (q (q (w 0x2ac30046538492 0x1d1622185968e87 0x11c23a3c1450819 0x10142374749880e) (w 0x1d3604d821c8e97 0x19601d81a100c9 0xbca073c0e70321 0x11ba0d0c2d50576)) (q (w 0xd4a15dc4730e86 0x25404242d58032 0x92a3a7c325063a 0x7bc2a547518156) (w 0xad20f7c5430a82 0x8b40c54543857e 0x8b602e80088317 0x7922a5c3fd08dd)))) (q (q (q (w 0x2a418f475380f6 0x1d5e04b80b88eab 0x11da0b6c0a702d9 0x5c400447598816) (w 0xe661cc83848eb7 0xab600382ad0229 0x1d7616c826f0565 0x1892268c49109a1)) (q (w 0x1c5c23046258406 0xd14371869c8e2f 0x1c5c2c4875f8686 0x44a3b1c4530ec3) (w 0x1d9e1bc8765827a 0xfd434483c308e2 0xefc3b383c28ed3 0x118c10185668ecf))) (q (q (w 0x4fc089476b8ec6 0x159a089c3c5077e 0x98429547638ec6 0x166c2b785890b3e) (w 0x6ec0e0846f0b06 0xecc08880d70386 0x18940f285910302 0xd3c1a5876302ca)) (q (w 0x17341eb8095013a 0x1c5c3af876b08be 0x1104225858c84c3 0x16b4222858e88bf) (w 0x89c236445f88be 0x163e19e83228b1b 0x5b22d6c02d00c5 0x1d0c1c24625812a)))))) (q (q (q (q (q (w 0x1dae2e683c08ec7 0x6f602581bd0cf9 0x1db616482cb0601 0x36a3b7c12f0301) (w 0x26417e40db825a 0xd0419e801e825b 0x42403d801e8ee3 0xbf23b9c1df03c2)) (q (w 0x76c3b247758086 0x81408281de8eef 0x1de6043801f0152 0x60238cc4930e31) (w 0x81a31ec17b0c7a 0x81432f477b88f6 0x7ec0fc801e8efb 0x794054808683f3))) (q (q (w 0x436086802883f7 0x11bc1ff83fd0cad 0x188c230477f8912 0x124434a478188ca) (w 0x11841a686e28f07 0x18c4311878588c6 0x6ac0cf85548c47 0x148c0cd8520833f)) (q (w 0xd1c394419f833e 0x19be102866e8e53 0xc7c18e807b0bb1 0xbec04d86e08bb3) (w 0x37c26b46e185fa 0x181e105860681bf 0x1086210841d0265 0x1e1e02c82850c2d)))) (q (q (q (w 0x159a3c4c0d104e5 0x1e1c13181f70316 0x16c2ad80f501ba 0x3c02b80b70f12) (w 0x2dc0aa86cc816f 0x66c26b40b780b2 0x2de0c980b70ade 0x2dc29c819d09ad)) (q (w 0x16f418585910afa 0x11c205bc431085e 0x59c00440dd8476 0x98e12084768317) (w 0x35a26bc49d08dd 0x1e1e32e80550032 0x39e0b181b101cd 0x19923c4c49d08e5))) (q (q (w 0x44a332c1630362 0x8fc01441138562 0x184302478b847a 0x5560aa80f48f1b) (w 0x14e17f850100a5 0x9261238249095d 0x926124878d08ed 0x32311c47b0c45)) (q (w 0xa2006c0af0162 0x3540c1478d80b2 0x1e46214817e8f1f 0x1be23c9c40108ed) (w 0xf6c23146f982ca 0x8043a942138426 0x7c15486888ea7 0x1e562f184668d13))))) (q (q (q (q (w 0x119c23081fd0935 0x1e661ba842a8f2f 0x10aa3cdc2d90639 0xfbc2ca479d82e2) (w 0x14d4218479f8b2e 0x1e860d7817a8a6b 0x21211bc23709ad 0x1a7c2b347a38122)) (q (w 0x51409e83c08f4b 0x112622485968f4f 0xa23d4c19f0861 0xf2c2ce47ab848a) (w 0x1e660b887988797 0x86a3d6c4390cfd 0x16423d7c01b003a 0x11442d347b1860e))) (q (q (w 0x1e8a2b4c5690ad6 0x16cc2dd47b3805e 0x15840ca85748b77 0x20c00445618b76) (w 0x16ee3d982fc8aeb 0xbf43dac0490011 0x15240cb855a8f6f 0x1ee60168008832f)) (q (w 0x92a0bfc16302fd 0x634036424b804e 0x18fe0b4863e8f77 0x1ef60a286930ecd) (w 0xa22ddc5bb063d 0xc8a3dfc31d055e 0x10c23e0c3c303b6 0x17ac00447c38336)))) (q (q (q (w 0x1f1e10081808f8b 0xc9404a80a90109 0x2a432883248f93 0x133429e47cb804a) (w 0x158c2bb85a30b52 0xb1c35c44cd8ad6 0x1f3622385668d73 0x168c2d5838f0a79)) (q (w 0x1a0c00447cf8ac6 0x13360f584cc8fa3 0x5fa3e9c1b302fd 0x27c0c047d58362) (w 0xcec00f47d7813a 0x1415887c88677 0x10ac341870c8f93 0xe3e0ce838e8e1b))) (q (q (w 0x5ec0c1816900a9 0x7be0f785508fb3 0x7922a8c1650f8d 0x154409180d30aea) (w 0xf0a2a8c1650402 0x1f1e0148675055e 0xf123edc37109fd 0x65c21847dd8212)) (q (w 0x4ec09947df8c2a 0x6fc0be47e1827a 0x1f96110856e8fc7 0xc723f3c5670ab6) (w 0x9f6256827d058e 0x15dc0ce82210f9d 0x15ac2d5853d0ac6 0xa6614c827c833b)))))))) (q (q (q (q (q (q (q (w 0x14f62d985610a7d 0x164c29883090b0d 0xbc34d45318c26 0x11e02380088ac3) (w 0x222c3c7b30301 0x7a2c9c01f0d46 0x1fc2c94047808e 0x1fc192459380ea)) (q (w 0xde408683c080ff 0x16ae1fa86fe821b 0x19422d9c1250301 0x3540bd46ff85b6) (w 0x1fae3e6859c8fd3 0x223f6c023081d 0x11342b347ef821a 0x1fce065842a8fe3))) (q (q (w 0x4fe1df813f0789 0x10c23fac1cd09c9 0x29c18f417782ee 0x114622885968fef) (w 0x11d20c5c18b0395 0x46c20941cb87ea 0x6c40bd411b882e 0x13417e41b182c6)) (q (w 0x1fe601880088827 0x62a3fdc06b0321 0x13342bb418b82d2 0x1ff634187b4899b) (w 0x5fc21580c509c9 0x156a0bfc163036a 0x6d629c856f0db2 0x194436cc0250f65)))) (q (q (q (w 0x103a3ffc31d063e 0x1a22207c3bf027e 0x1a1427f468987ea 0x200e0b2842a9003) (w 0x167a402c11103cd 0x5cc21548078892 0xa404081e69013 0x20361fa84769017)) (q (w 0x19a2402c1711009 0x7741e2466982e2 0x156c1bf853883bb 0xc2e185857a86ff) (w 0x119a2bdc42f0b7a 0x9e42f0480f840a 0x1f942b3427988ce 0x15e418785808bc3))) (q (q (w 0x15ee217857b0af3 0xc722c3c7070b0d 0x79a14cc29904d6 0x78a3f2c171020a) (w 0x1ae414c481183f2 0xa404083248533 0x6fe0df84e48d73 0x190c0f2813d0229)) (q (w 0x190e19282bf0402 0xc2e2bc83070615 0xa216ac01d05a9 0xcd417d45798556) (w 0xabc1fb83be9027 0xcde19b833a87ef 0x1ba219dc7a70cd5 0xafc1a9466b87f2))))) (q (q (q (q (w 0xc943b88337013e 0x20c2f586db03c2 0x1ec152801e8dd3 0xbfa152c31f063a) (w 0x190c2f548158f72 0xc02321c1650106 0xb7420748178ee2 0x1c9a207c2b1077e)) (q (w 0x1dc418f472782e6 0x1d6e393875a9033 0x205a40dc079063d 0x254192481780a2) (w 0x207e0248300903b 0x6a60d481ab0a3d 0x10c428584f10c69 0x14e42a481a50a3f))) (q (q (w 0xcd41b441a58b2a 0xe1c0d2859686d3 0x28c04780b8834b 0x133c28580b6811f) (w 0x174205bc4f309e2 0x6b429580b701be 0x10c205bc5830a3e 0xa642df40b98c12)) (q (w 0x2dc05c81ad0a56 0x14e41f781a5070e 0x48c39d40b78b2a 0x2de05b85968173) (w 0xb3206fc4410b39 0x179c2ec41a58552 0x794054802887df 0x5c433483f70cd6)))) (q (q (q (w 0x175c393800906f2 0xf3c1f78109040a 0x1a0c1bb86c4899f 0x1e92279c1630856) (w 0x2de05b80df099e 0x119a28fc5d70011 0xbb416645d18dc6 0x10c00446358552)) (q (w 0xc042c987a29043 0x1e8e18f872d103e 0xbb413d833d0599 0x1dca166c3d10552) (w 0xbf2176c1650402 0x208e3b8877380a2 0xa2412c7710bb1 0x1ba2413c2310466))) (q (q (w 0x5c4333482982e6 0x2dc2cd466786f2 0x20ae06a8132816f 0x20b60ff815b0212) (w 0x1d4e0b28753003d 0xac41fb866b0d71 0xaa41e2466b86ee 0x196c374482f8ea6)) (q (w 0xcdc2ec46e982e6 0x1c76154871c866f 0x20c60b4802f0301 0x134a419c0570011) (w 0x4ca41ac3770562 0xc5241bc0cf020e 0xfe408648398b7e 0xddc08943f98052)))))) (q (q (q (q (q (w 0x3cc0be4113800e 0xfe2079c09d0fae 0x221fcc37907ee 0x204c41c483b9036) (w 0x20b61e9882c9073 0x2241ec8290011 0x133c3f8483f8e5a 0x1e7c1be44cf81be)) (q (w 0x1e7e28584f10b2a 0x1c642c8830f085d 0x1fc42be83870f3e 0x133c06f80b70742) (w 0x141c40440b78b36 0x1c660018054899f 0x118428d8093063d 0x77a049c33f0c62))) (q (q (w 0x4f40f0479f8202 0x210e0b881e49083 0x35c06280c3105d 0x193e3278460905f) (w 0x1c3a05bc0b70b3d 0x3940aa48458502 0x17c422b83d882ab 0x115e269882487b3)) (q (w 0x1c5a2f8c0df0b3d 0xbac0d2475f8ebe 0xd1406a87d885d7 0x6ec106833f0bce) (w 0x1734022883e8fb3 0x60c0b3820d08ce 0x118a022c20d02f6 0x1c9a41fc3430bc6)))) (q (q (q (w 0xcec01448478212 0xc4c18685808677 0x149c2de85288627 0xaa435648498626) (w 0x212e2f284648d5b 0x1e52426c5cd068a 0xbae19c829905d6 0x159c17583d70bb1)) (q (w 0xbae2248339089a 0x159c426883f0f2d 0x20ca427c49b089a 0xf5c0ac88370502) (w 0x21461a185e709c6 0x214442786ad0639 0xe942f882eb109e 0x1fc2356c0b7074e))) (q (q (w 0x17c435683d707de 0xc7c06886ae8d5b 0x17340dd872d008a 0x126c3ec820d08ce) (w 0x12a42c140458ebe 0x14ac2a48327067e 0x1abc3cb87f08d5f 0x10bc282860b008a)) (q (w 0xbac2c886ad0c26 0xe9c2f8859b074a 0x1fc23ecc387016e 0x1abc3ec83d70bb2) (w 0x10bc282860b008a 0x16441c386ad0c26 0xe942f8859b05d6 0x11622480b7074e))))) (q (q (q (q (w 0x2de08488470a3d 0x11ba022c0450b3d 0x114175c3f5090e 0x17663bb83248a3f) (w 0x1a241bc83771065 0x59441787d705aa 0x11428f83a105aa 0x1ab602080088c27)) (q (w 0x10a41bc80d70302 0xb5408986890436 0xde406b87d68437 0x62c0c046af8852) (w 0x6cc35783c10e76 0x86c04e809f0cfa 0x184c16a811307ea 0x62e1d0851f008a))) (q (q (w 0xaa41e185d908ed 0xfd4344835306f2 0x1da210dc2d5008a 0x194c20d46138552) (w 0x1cec0c1867d839a 0x27c35783f70782 0xe840c5821b013a 0x147c16a804507ea)) (q (w 0xf0c2ec841a8317 0xd4c1bc82a90437 0x176616a83f50d12 0x5942ec809f01e5) (w 0x1140c583ab0fd6 0x152c3d540f38a3e 0x176632c84710317 0xd4a32cc47b0ebd)))) (q (q (q (w 0xfe2344c2d50c26 0xf0423a87650476 0x27c04c815f0d5e 0xb5424487310d12) (w 0x11432c83f501e6 0x1a8c05b40998a3e 0x18d400f80b78402 0xa6402283f50756)) (q (w 0x107c23840f38132 0x7c15481a50f82 0x3ca23ac29907ea 0x2640228475105a) (w 0x4442f586b281e7 0x6417687530f82 0x1141fa80f30036 0x1f343e740f38132))) (q (q (w 0x6763e6819c85db 0x2402084e50366 0x11432c842906ee 0x24418831e8083) (w 0x494091851f8562 0x104344c3c1077e 0x18d400f86a301e6 0xfd414c80990756)) (q (w 0x1ab43c84041808a 0x147a31ac1c106ee 0x18d41e083bf024a 0x147e1fa86a301aa) (w 0x147c00f82a90639 0x10604c80450082 0xbb228fc4770089 0x87c01482470d1a))))))) (q (q (q (q (q (q (w 0x2642e5851f0eaa 0x1141fa865901e6 0xfd4351868885db 0x172c1d0872a8c6b) (w 0x10404c863505da 0x107c3b44041808a 0x10400f82a9034a 0x3cc04c8299008a)) (q (w 0x2641bc883a8083 0x3cc02080190226 0x12c3e9819c8133 0xf0439d80f30cb2) (w 0x6402283f50132 0x1d9428f419d8082 0x19f432e41a58032 0x6740d2800302ce))) (q (q (w 0x3cc02080190e76 0xfd404c83c107ee 0xe841484167808a 0x44c04c83f702ce) (w 0x10607980410032 0x122406e851108e1 0x2661fa84890a96 0x7a020c0450082)) (q (w 0x107423740f38c26 0x1141fa80410227 0x59e02482fe8083 0xa6420d87c90012) (w 0x67602283f50d46 0x67416683f50f45 0xa6416683f5016e 0x2de02280410756)))) (q (q (q (w 0xb3405b8823003d 0x15fa05bc0410756 0x4c00480f502f2 0x1a1a0bcc04f0092) (w 0x5e40c081690d66 0x6c4099810301e2 0x154a099c0d50d46 0x140c2e784470312)) (q (w 0x5e40c4856282f3 0x1cfc3ea821f033e 0x242148049101a 0x4cc09285d70bb6) (w 0x1a8c28185cf0cb2 0x56c06a882d07ea 0xcf418e4125803e 0xe8402281250552))) (q (q (w 0x4ce00c8816824b 0x57c0c1804f0175 0x4cc06a82091026 0x11d407940bb8376) (w 0x122406e80bb0ee2 0x20e42178133024a 0xe1c14c80b70742 0x2de022804107ea)) (q (w 0x2dc33883d31045 0x17dc20d40418082 0xfd408483c3055e 0x1d543df40b7808a) (w 0x108408180bb8836 0x85c1fa86a301b2 0x11417582d5016e 0x17cc02283f508de))))) (q (q (q (q (w 0x17da06cc04507ea 0x1ec022841b0c22 0x1c7410d40dd803e 0x1141fa80dd0552) (w 0xf0206ec04101b2 0x1faa079c3790fe6 0x179c26c40dd81ba 0x10402280d901ba)) (q (w 0x1c9a06cc0450132 0x10ac06ec08309b6 0x1f1433c800902e6 0x121c12283f90cd6) (w 0x90c0c541038836 0xfd408185d8824b 0x492081c041008a 0x11408185ab08f6))) (q (q (w 0x1b2a081c0450e66 0x2ac3e382470a7a 0xfd416a80f30eca 0x87c2bd85030b9e) (w 0x2ec01382908267 0x11ec24381330e5a 0x10406c83a10206 0x11420d8045070e)) (q (w 0x10602283f508de 0x10205dc3f508dd 0x2092020c0450132 0xc02020c041016e) (w 0x1043e640998f66 0x2ec022847b0b3a 0x1141fa8113008a 0x90c33380088083)))) (q (q (q (w 0x11423d87ea816f 0x106c1ff865a81b3 0x159a081c46f0a96 0x364081411388a2) (w 0x110c2ce40d9808a 0x1040adc5970267 0xc72020c04508f6 0x90c366415f85a6)) (q (w 0x49420d417988ee 0x106022804101b2 0x166a06cc67107ed 0x11ec05d40418082) (w 0x49615784568177 0xabc06c881d0b95 0x26604c831e81b3 0x60e18080a90f65))) (q (q (w 0xafc192418b863e 0x28e0518028833b 0x1c420cfc2451079 0x8e423b41a587fe) (w 0x85e20684768413 0x11da10dc74308e5 0xabc2694237846e 0xc9415f831e8533)) (q (w 0x1032166c0310c6e 0xad2176c0250046 0x17342c943a18f5e 0x1cb418e80750552) (w 0xeae19f831f0b76 0xabc00480310649 0x116c07987c90ca6 0x194a079c47708de)))))) (q (q (q (q (q (w 0x3ce23b80f30b96 0x1faa1fbc0d50361 0x1b2a079c04501e6 0x11429e8477043e) (w 0x1f8220dc5030b9e 0xed42f3845d01aa 0xc4215831f064a 0x1a0c3a8800902d2)) (q (w 0xc63af828108ee 0x1041d280f30836 0x14f2079c0450fd6 0x10c4424805b0062) (w 0x3cc1d58387085e 0x1143f58041074a 0x15240d1856e8063 0x68e23f846e81e7))) (q (q (w 0xc63f580450062 0x155c29f84a90a41 0x17840c443ab8ab2 0x140c30585cf0756) (w 0x16429e87a90a0a 0x10141c3802900c2 0x11419f8327080e 0xa21d5c7eb0062)) (q (w 0x1076139841b80ba 0x1041d283ab0d06 0x1140188407080a 0xd43fb87068757) (w 0xee41d8842b08ce 0x1fac1d5831f063a 0x11fc32b40358062 0xc42028407006a)))) (q (q (q (w 0x1c0a018c7eb008a 0x101c05183210762 0xce41b686ed080a 0x1fac022803108fa) (w 0xc92018c041074e 0x9400282ab010a 0xc60188112806b 0x11da022c0ab08ed)) (q (w 0x9412540a3848e 0x88611085128497 0xc7416d874708e5 0xaae376833908fa) (w 0xad21b6c33f0131 0xc42cd43ab85b6 0x1cb42e9831e8063 0x107e23f84728763))) (q (q (w 0x108618e86250649 0xddc3dc445185a6 0x1a0c0b1817f0856 0xc41ce845082ff) (w 0x4a4095818088af 0x6fc126814702c2 0x3bc3dc83b9077a 0x1a0c2158421083a)) (q (w 0xa04142884502fe 0x1392077c3a90062 0xe843d641298f72 0x121421c812906f2) (w 0xa1414082bb0856 0x115c1d488450842 0xe8c22841298062 0x4a601881290257))))) (q (q (q (q (w 0x4a42cf80ef0891 0x3be018812b08ae 0xf82094c1b50acd 0x943f6412b8596) (w 0x5060a080f0828f 0x2421c824701d5 0xa1414082bb0052 0xc4228805f00c2)) (q (w 0x13342b540eb8f4a 0x584094859882c3 0xe8c15d848503de 0xc43d280eb08a2) (w 0x3ae2ca80ef08ae 0xc423c821b0a11 0x14aa018c7a501d6 0x24402a40eb897a))) (q (q (w 0x120c15d4055805e 0x4a6125847681df 0x10ea0b0c0310e79 0x1e943f5803108f2) (w 0x8a41f8846c82ff 0x6fe0568362836b 0x47c08e835f0831 0xd7c12c41198232)) (q (w 0x4c438d411d882e 0x86e01382ac83df 0x692114c33f05f5 0xde434541a58912) (w 0xab609886e0849b 0x2da1b1c7c90e59 0xd0420940b7880e 0x19618480648743)))) (q (q (q (w 0x6f2184c2f90ffd 0x1de404441bd8032 0x84c25387808113 0x7bc15642138926) (w 0x6f610581bc855b 0xbda044c0030111 0xccc17b420b807a 0x8e43a4403d807a)) (q (w 0xcce03c80a085ef 0x3ec07c813901e1 0xad4003811481e3 0xb540f286e90bfa) (w 0xc7c19282bf0cf2 0x1b3a07cc0230102 0x81c1a183450bc6 0xb5409540fb891a))) (q (q (w 0x4ac0ed83c28273 0x101418e832505aa 0xf1a103c6fb055e 0x2dc1bb83a98562) (w 0x1ae205bc407021e 0x8c0cf83f18562 0x107604088050833 0x2dc0b980830de1)) (q (w 0x17dc20e8029016f 0x11c6122841c88af 0x20fc23044758052 0x12360a584148907) (w 0x105a25ec50702dd 0xd92129c46d04a6 0x94c1b244cd815a 0x94e28e84fb09d2))))))))) (q (q (q (q (q (q (q (q (w 0x642269c24508e5 0x52c12c44d982d6 0xc6c0f144db844a 0x141e154820089f7) (w 0xc92220c4410b3d 0x141e04180dd0a0e 0x1f72152c2a50011 0x116c36e44fb89f6)) (q (w 0x2415886450b9a 0x1b12288c17102e6 0x5ac325857f06f2 0x1446288842a8a3f) (w 0x11742f182a90e49 0x14fe42684828a7b 0x14f406e45118a22 0x1674288853f0baa))) (q (q (w 0x103c09c872c8a23 0x4e419d453d88aa 0x18442f580f90cf2 0x14f428840f98106) (w 0x3e60b980f88677 0x3e419d879d0011 0x17aa07cc51108aa 0xde400480dd0cf2)) (q (w 0x144422a80f906ee 0x15fc283800881bb 0x3740b286830856 0x9bc369832481bb) (w 0x6540cc853281f3 0x37606e88068333 0xc9418f80250a85 0xcee07c86d300c6)))) (q (q (q (w 0x141e1928543063d 0x3740bf45118da6 0x5e00b83cc81bb 0x14a42a381eb04fd) (w 0x9fe2b285810ada 0x3e607c82850a21 0x37a1e6c1710d6d 0x3762cf80dd01f6)) (q (w 0x5fa06fc84103c9 0x9c400440dd81ba 0x136402f864b0192 0x3ee06e822f036e) (w 0xd4c03d86b30649 0x103e138840e836f 0x8cc11886110051 0x1446414808309b3))) (q (q (w 0x57c09c840f0012 0x133c19d440f81ba 0x37424884d1038e 0x6dc0af40fb81f6) (w 0x3ec1e6840e836f 0xf443358008838f 0x71c28883cd036e 0x1ba20dbc0fb01ba)) (q (w 0xf3400488290462 0x3ec0db82850502 0x5fc07d815b01ba 0x11cc269860081bb) (w 0x56a07dc4790a12 0x107417641b7840e 0x71e01285ef048a 0x71c01480b702b5))))) (q (q (q (q (w 0x6dc06e817f01f6 0x3ee06e817f01f6 0x3ec24081030875 0xb142f140dd81ba) (w 0x123c19c86390906 0x8c01283f081f7 0x42c08082a48207 0x1d6c06f41018bd6)) (q (w 0x8c61c5863a836f 0x3740bf80fb0be1 0x13ea06ec0dd01de 0x179c1a285cd0212) (w 0x202a07dc3430bc6 0x31e1c280ed018e 0x1ad2076c6470d09 0x1a140bfc42b02e2))) (q (q (w 0x5fa1c5c5eb0677 0x3ee1a180fb0c8e 0xd0c07d837101d9 0x3b606e838b051e) (w 0x37407688290675 0x3ee334800881db 0xc920bfc6a90639 0x2421581d904de)) (q (w 0x3b6076879d1012 0xe1630b86010709 0xc7c15f826f0569 0x191a1e8c3250717) (w 0x4140f2419d833a 0x107600d8676881f 0x676041819d0bd5 0xf02241c29706d5)))) (q (q (q (w 0x141a1e9c10907a6 0x1a12247c0290102 0xa3c06e4491833a 0x37407683710922) (w 0x12460ce800881db 0x1d62268c5e70cf1 0x102c06344d38486 0xdd40b880290bee)) (q (w 0xc7404a8034818f 0xac43a74035864a 0x13ee3c384e486eb 0x582288c4850e29) (w 0x144401441618dce 0x186424281610e26 0x11ca0b0c48502c2 0x17da0a2c46f028a))) (q (q (w 0x10c17f4485880a 0x1dc435d45118012 0x11e43f545339032 0x20c308453d8576) (w 0x2dc0cf80090052 0x132e2658700833f 0x4b220cc0250831 0x49204bc0bd012e)) (q (w 0x67c0148377080a 0x4b61e68419016e 0x49419283770ae9 0xa4092c405055e) (w 0x71c0ad80b7079a 0x14f415d848108f2 0x67e0fa84ca82b7 0x71e23b80a907a1)))))) (q (q (q (q (q (w 0x1a120fac0b10a55 0x2bc12b44198092 0x4941f88008815f 0x17a41e680b702e6) (w 0x1e64248815b02e7 0xfc60ad828d051e 0xad4283801b02d9 0x111c2a044818842)) (q (w 0x15bc2ad8199033e 0x1b419380370b3a 0x10e42dd83c9002a 0x43404b80630732) (w 0x2ac0c78617070a 0x1e4c38780330012 0x12041b884010bd2 0xa3415d847907e2))) (q (q (w 0x56c0b080ef051e 0x24a00ac15b0512 0x8c2dd403388f6 0x1b60c5847680c7) (w 0x1272049c47d0bf1 0x1d6404bc46f0472 0x194404c410d8816 0x56e18e80270046)) (q (w 0x15f20b0c025038d 0x195424e418f8722 0x1dc419f8299021a 0x11bc3c98371002a) (w 0x1e4c0c581998802 0x2042bc8800833f 0xc7c18e84d30bd6 0x71c1c1806c838f)))) (q (q (q (w 0x12ba036c31d095a 0x11dc237849d0476 0xe0c19f8015021a 0x17ec240406d80da) (w 0x29c147828d0c0a 0xcfc3cd41c78c1a 0x542f7864d0052 0x204063423989a6)) (q (w 0x1ad2063c31f02fe 0x181412280810fca 0x10240ce80c70ee2 0x1b60e3806d0472) (w 0xa4086833f02b5 0xa3c0b081c7002a 0xa3424040c780da 0x1b603680c70812))) (q (q (w 0xfec26985ef095d 0x12b40c540c780da 0x31c1fd8477063a 0x1924215410d80da) (w 0x56e1a0828d0a0e 0xa3c0ad83730901 0xfec0b080c7021a 0x60c306406d80da)) (q (w 0xd8c13e819f066a 0x31e036879302e6 0x196a086c18b0f25 0x4341a086710f4e) (w 0x1e4c0b9836304fa 0x1b4063837101b2 0x42c2fb81de80db 0x11da063c1710052))))) (q (q (q (q (w 0x57a06cc3ff0486 0x97436b410b80da 0xe342be410d82d6 0x42c19f859c82b7) (w 0x7a4063410b8e8a 0xf0c090842482c3 0x5ce23f86948243 0xcfc1b6872d04f9)) (q (w 0x2dc203802309ae 0x8220bfc0150216 0x5fe0bf810b080e 0x60e19f83d7101d) (w 0x20940c180150c99 0x101423a418b8216 0x42c41281830316 0x5fe036845102fe))) (q (q (w 0x101415786030249 0x241dc807e824b 0x4940c1847480ff 0x62e0858825016e) (w 0x42c1fa81250bf5 0x1cb413e8098833f 0x1d433885928133 0x1cb418e831f0552)) (q (w 0x19c416b812080eb 0x172c15783410ee2 0x11dc1b1829107ea 0x54020810b07ea) (w 0x1b60bf819f00da 0x1a1c02487050b65 0xabc01a80090786 0x42a01ac6a3004e)))) (q (q (q (w 0x1b419a818b0132 0xaa4178860d0726 0x42c19a85cb063a 0x42c03682eb00da) (w 0x1744371876e80db 0xbec14286508133 0xa2085c31d00da 0x2041e8417f89a6)) (q (w 0x54326840902fe 0x31c139417f867e 0x1f7c28b845903d2 0x9c01183cb0b3a) (w 0xc9c19f80150b62 0x1fea0c5c06d0216 0x62c11b816b0286 0x10c19f80150486))) (q (q (w 0x1932021c10b02fe 0x54085833f081a 0x5fc021806d050a 0x1b2021c10b05fe) (w 0x133c029417f8512 0x1ae2021c04302fe 0x134c32686ff0812 0x58422c417f802a)) (q (w 0x1f7c0ce85170012 0x4320b0c0270046 0xdec064849d020a 0x5ac120842b08e6) (w 0x584142848e8193 0x5fc2d880c90b3a 0x1b400a804304ee 0xcfc1e58771064e))))))) (q (q (q (q (q (q (w 0x20436d40438216 0x10c2cd40c9848a 0x7dc3c44043802a 0xa8415285f7018e) (w 0xc0440f80150b5e 0x31e18f8081063a 0x1932080c1010ded 0x4042bc810d8756)) (q (w 0x204063801d03fe 0x10c0b2831d063e 0x1e7a063c229002a 0x1b3403641018486) (w 0x1dc40ff81010192 0x31e0218165018e 0xcfc18e82850569 0x1b4063827b04ee))) (q (q (w 0x54086831c8193 0x436036827b04ee 0x4343b882f90aa1 0x31c13b827b0192) (w 0x1084021c04300da 0x32616c838a818f 0x31e17d80c70636 0x31c02183090d35)) (q (w 0x1942021c0430ad2 0x204c02140c785b2 0x10c19a831d018e 0xf8415887ee8087) (w 0x6e00d801909ce 0x31e01180b70109 0x1b417f8069053d 0x25c23b40698062)))) (q (q (q (w 0x43600a8097880e 0x11d20b0c043067e 0x1d3a0bfc043024a 0x1a20c5c025055e) (w 0xcf40bf818b05e6 0x5840218199067e 0x106a029c05305f6 0x5840368053050a)) (q (w 0xa043e8405385f6 0x1a6029804300da 0x1a20b0c1ef0edd 0x212029c05302ce) (w 0x14ca034c01f0306 0x10c03480190742 0xc7c029806d04f6 0xcfc18f80a7067e))) (q (q (w 0x25e04b802880d3 0x59e0348043002a 0x1a40b384710fd5 0x4940c540698086) (w 0xc7a034c04300d2 0x496034833f0ac2 0x494142805d012d 0x1a4021806d002a)) (q (w 0x14c13b87d100d3 0x173204bc04300da 0x1b8c3ba80bf0666 0x12419f81730ba2) (w 0x4c4097863e817f 0xcfc1d880be824b 0x4941f040bf8006 0x10c05f810c824b))))) (q (q (q (q (w 0x14c13d8069012e 0xd43b8410d80da 0x17401487bf080a 0x2fc0968125021a) (w 0x14c13d8069012e 0x6a01ac04300da 0x101c063800906f2 0x29c014401b8046)) (q (w 0xcd42e5872d0036 0x10c01a860d0126 0x6c01782108037 0x1f9200dc0350c1a) (w 0xe5c02040358486 0x14e06c801a8087 0x1d3c1a080850191 0x14e17d802300a6))) (q (q (w 0x14a02ec0f900d9 0x1b43668027059a 0x204064832480a7 0x1faa029c05300d3) (w 0x14e029801b0066 0x2162f7817900d9 0x1bfc1ff83fd0d71 0x216029801b010a)) (q (w 0x1eea049c24b0901 0x1f2c05e80930536 0xc24036827708ee 0x14c0858341010a) (w 0x11dc3e586cc8127 0x14c049805d0146 0x1bfc210405d80da 0x176029808500ba)))) (q (q (q (w 0x109c211815d07bd 0x122437f865105d2 0xa43e58472810b 0xc743b8815d084e) (w 0x1740d28489010a 0x10c019805304f6 0xce00a806d0036 0x9c3c983710709)) (q (w 0x2dc03140538046 0xa5c40a405d8066 0x20d40a983f9084a 0x1741a087710ce2) (w 0x10c01983f50046 0x17600a806d0036 0x6c1fa80750051 0x18e01985cb00ba))) (q (q (w 0xa417482af0241 0xfd43b883410ce2 0x6c021805d00c6 0x8b4019801500da) (w 0xd0433886a3106a 0x1dc400d803307ea 0x121c1b4401580c6 0x56036801b002a)) (q (w 0x11fc17b401b8b06 0x10e137874e8067 0x1763b5845b1035 0x10a031c3710782) (w 0x45c0e7406d800a 0x17ca03ac1ed04aa 0x66c2dc408587fe 0x25e0cd856e8127)))))) (q (q (q (q (q (w 0xdf205bc4d30b29 0x137c28584f10712 0x11dc1f18583017b 0x16441218015016e) (w 0xffc23b40b78b32 0x120205bc243016e 0x8c036c02700da 0x1902063c0b7017f)) (q (w 0x1652064c50b09e2 0xcc425a40d98c82 0x3fc16884c706c2 0x88c0e780010d22) (w 0x1d42c8854903d6 0xc2c2b385830ade 0x13ac28584fd096e 0x141428784ab0a1a))) (q (q (w 0x1bc2cc85b50af6 0x3041448683063e 0x2404583450792 0x1dac1e0838700c6) (w 0x11bc10f813d06c6 0x543ac837100a6 0xcc1d680b7026a 0x21406384070146)) (q (w 0x8c1ba800880a7 0x4f402e87a680c7 0x176203847708de 0x1b2a03ac3b50d7d) (w 0x16d421885030b9e 0x87c05180330d06 0x622045c40708ee 0x15c42ae80c18336)))) (q (q (q (w 0x1564060856c81f3 0x2c033852081ff 0x179a005c29f00ae 0x19e37185d11056) (w 0x140c2e781890015 0x2e217850d0986 0x2c2da80670125 0x19c2da81888017)) (q (w 0x2c2aa838f0a6e 0x140c2e780f901fe 0x14a2005c031085e 0x2c186830700ae) (w 0x684154821908a2 0x18c02e80750f7a 0x4f423780150116 0x11dc10f813b0036))) (q (q (w 0x101c05180530b62 0x2dc04280c70066 0x10c01384808017 0x2c05b87ea8037) (w 0xc63d885828017 0x1b2005c00b0b35 0x2c00a802301da 0xc7c00c816c8067)) (q (w 0xf1c09c82c107c2 0x142401983710f4e 0x1d64205813d0bfe 0x5400580dd01da) (w 0xce0c7859a8017 0x1a0429c40438b32 0x9d425840538b32 0x18e091811480bb))))) (q (q (q (q (w 0xfbc22d81090785 0x101423782af063a 0x1b6005802880cf 0x159c2a486a5039d) (w 0xc82042c505096e 0x5bc2f387050b0e 0x10140128299078e 0x1c140c0408b855e)) (q (w 0xc941e1845d0f66 0x9404580750b96 0x92c23783630972 0x10140d182af08ee) (w 0x22e24481ca80eb 0x24e23b86f508e5 0xb5403c86710ecd 0x540c585cb064a))) (q (q (w 0xa203cc2af080a 0x3ea05bc00b00d2 0x81439385d70f56 0x31e1f783d70212) (w 0x11dc37e828d0819 0x3e605b84810016 0x2ac07c80b70fd5 0x13b205bc00b0052)) (q (w 0x2ac3c940f982b6 0x3ee00580b70052 0x2dc00580c708a1 0x1f9c07540ff81f6) (w 0x159c13f85490ade 0x1c34341807e81d7 0x1324075858280ff 0x16403f87a90a0a)))) (q (q (q (w 0x31c01480ff0502 0x5423b841f0016 0x3ec05b80bb0b62 0x2ac005802900c2) (w 0x24a03fc00b0052 0xa405b807f0156 0x18242ca407f8016 0xf8c2d8842f0127)) (q (w 0x1fc11d808b08ee 0x2dc005802901f6 0x149c183852880ff 0x5402c807f0626) (w 0xa3c03fc00b0052 0x165432085988117 0x142c27885f50b2e 0x16c400a830b085e))) (q (q (w 0xa1403f85f50116 0xb7413140b780fe 0x3ae25e874e818f 0x16c407e8085085d) (w 0xa1414783c30616 0x1bc22d821f00ea 0x172c37d80670346 0x1014157874b0c22)) (q (w 0x17d40058015016e 0xb74094406780fe 0x190c268872680df 0x242f582d5022a) (w 0xfca005c00b002a 0x2b401084f90266 0xe0412c81370b22 0x12ac2b7815b01f2)))))))) (q (q (q (q (q (q (q (w 0x142c287859509e2 0x10ac06285b70866 0xb2c21281490616 0x7640e9800b06a6) (w 0x8d4208804100f6 0x193418e8325043e 0xb6414582d708ee 0xb3c234828505ba)) (q (w 0x22c00a806700fe 0x2433885d68017 0x180c03d808303b6 0xabc30886fb040e) (w 0x1fc00a800b080a 0x2e03f80c700ce 0x8600580670ad1 0x172c16a812b0ecd))) (q (q (w 0x19c00a8021055e 0x11bc037848908ee 0x8603f800b05ba 0xa3c01282d901d5) (w 0xb7423b823700f2 0x2c03f802100ce 0x1864036400b8b36 0x5400580dd08f2)) (q (w 0x2c23c84730156 0x10630c80288043 0x2c01080ed0fd5 0x11f42ce400b802a) (w 0x3243e140218016 0x168c2bb85a90712 0x134c22185a70ac6 0x2c243848b08fa)))) (q (q (q (w 0xdf427787c280cf 0x157c2b985a10712 0x11dc1f180670b4a 0x122c243824309a6) (w 0x8c2033c0bf0016 0x1534073853b0796 0x170428584fd07b2 0x15cc2d0852d0712)) (q (w 0x16c24584430b0a 0x50c3a081930b3a 0x91c3ac80a307c6 0x121c23e801500ce) (w 0x2c24385990016 0x8c033805f0036 0x1d5200ac1450b36 0x6e00584730672))) (q (q (w 0x10600d80150081 0x10415585f50051 0x167400d80150016 0x6b429140158042) (w 0xa1c329401b8a6e 0x110c00a40418cca 0x1f3401040158b2e 0x54005847d08ae)) (q (w 0xc9441a85748043 0x10140058603066e 0x841578421055e 0x51432d4021802a) (w 0x843a5802108e6 0x2e00580ef002a 0x7a00ac3490dc5 0x1b32010c6070f1e))))) (q (q (q (q (w 0xa0400480d102aa 0x16402b81c5001e 0x1b606a80f080cf 0x1e12037c27b0605) (w 0x942e2407583de 0x1fe3f4801e80f3 0x156a041c171081d 0x37c1284085844e)) (q (w 0x1b6c3a681e08117 0x171401285ac8147 0x77c05486f2815b 0xb427d40b783ca) (w 0xdc4401402d89ca 0x31e2258588817f 0x1622064c01906a1 0x66c35340dd8016))) (q (q (w 0xbfc16382fc81cf 0x10fc1cf849881d7 0x5423140f1887a 0xd9a07cc47d0e06) (w 0x1c7a058c0b10622 0x3ee0b2820303f6 0xbec17e82c90b5d 0x3fe16482fa81fb)) (q (w 0x1a72013c02704a1 0xd42085c4650696 0xe52086c2c7013e 0x1fa08ac61b0512) (w 0x1fe0dd868f0c0e 0x1ee208bc1690d69 0x19fc314842b06e6 0x19fc08b820d0376)))) (q (q (q (w 0x10ba08bc20d0376 0x8cc0ef41218086 0x4a60888842824b 0x17e02f857f0011) (w 0x118a058c2e50161 0x2a4128412d8cc6 0x42a054c1e503be 0x128a00ac717002a)) (q (w 0xb6c1e2410b847a 0x5940f2412f8782 0x9e01280268267 0x10fc21e839d0931) (w 0x37c06585dc826b 0x12c33d40cb836e 0x4b610a812c8097 0x794017809101f5))) (q (q (w 0x4de0b282030df2 0x18c41a3864f0d8d 0x4ee225859e8273 0x16220a1c4a90a55) (w 0x113c2cb4145889e 0x5240a2858a8293 0x5140058806828b 0x54e137862a828b)) (q (w 0x55600580ed0f49 0x2920adc2c102a5 0x15c19d40a5809e 0x13dc38483be80af) (w 0x48c07d415d895a 0x27432f833f0092 0x27619481be8093 0x21a001c003010d)))))) (q (q (q (q (q (w 0xbc0044005800a 0xfe01f8008805f 0x12e2004c0770011 0x5ac08540778506) (w 0x3ee187861e810f 0xbc2085c42d0241 0x6e4078412185ae 0x13d403a871681e3)) (q (w 0x48e1ae84cc80eb 0x642090c2c30241 0x34c0c041678ec6 0x1fe4053800482d3) (w 0x5b4053800282db 0x5b614e8424814f 0x2b617e80ad05f5 0x16220b7c1b30dc9))) (q (q (w 0xb1c391415f82be 0x2960e080a482f3 0x1f6a0bfc2850f19 0x3bc2f84183851a) (w 0x62e35880a28313 0x16642ca83e50b2d 0xbf40bc82fe831f 0x6463c581de82f3)) (q (w 0xf041e282db0565 0x2de0c880b68333 0x9e20cec82105f9 0xbf417d804d0b9a) (w 0x1c1bc8198833f 0x6664258460800f 0x6660cc877d09e9 0xd8204ec3590139)))) (q (q (q (w 0x1b6a0d0c2e106aa 0x1a520d1c7710da6 0x11142c441a5892e 0x6ce13b82fe835b) (w 0x1e820dbc27705f5 0x7a0dcc163041a 0x64405441bf8012 0x7a011c023004a)) (q (w 0x42403e8073054e 0x15fc03e40258222 0x1ce12281e10cd2 0x1f638f80b90df1) (w 0x2a6387804f0365 0x6ce19483070869 0x71610681bd0d55 0x2ba0e3c1f70249))) (q (q (w 0xfa424640af83e6 0x206405586da8397 0x1a408180810bbe 0x116c20985cc80d3) (w 0x5be0b1816e8207 0x1a82064c01d0191 0x12c05241cf82ca 0x1a025c00f0382)) (q (w 0xd3432f833f020e 0x178c0448082800f 0x2261a6865f067e 0x20ca052c1730d3d) (w 0x159a0e0c2ff04ee 0x5cc2cf40a5814a 0x1aac03d831e83a7 0x7f406381db867e))))) (q (q (q (q (w 0x1f2052c1d3014a 0x1a3c028807f04be 0x59434a85cd07aa 0x97c024862880fb) (w 0x197c084866f026e 0x5940ed807d0f2e 0x69434a878304ca 0x96a024c20d02e6)) (q (w 0x10143c6407d86be 0xafc09583bf027e 0x2c28a82fb003a 0x1e425d407f81de) (w 0x208203cc07f02ba 0x1e40bc837706f2 0xac046807080f3 0x1c60fa856e8057))) (q (q (w 0x6b203fc0ef0881 0x2542f6408d82aa 0xbfc0d182c706a2 0x37a063c18b05fa) (w 0x5b407b40ef8ff2 0x3bc1d180db055a 0x2ac014867502ae 0xf340638141004e)) (q (w 0xe8c21d849901e2 0x37a063c2810bbe 0x1b4c17e82ff021a 0x1a5a06dc0290b5a) (w 0x1702077c5030b9e 0x8940c340f18cc2 0x6a400d40e381c6 0x3de3be877a8037)))) (q (q (q (w 0x18c2086c33f0e59 0x4343e240f781ee 0x9ec023410d867e 0x1282023c2fb05fa) (w 0x105c20a811f056e 0x19c0258720823f 0x19e30787b68097 0xa4151821b037d)) (q (w 0x960878109004a 0x1eda087c19f1041 0x6dc023412b836e 0x2261a78088808f) (w 0x6040be81bb01ad 0x197a06bc1f702ca 0x4de233861d0212 0x1cda07bc47b01ed))) (q (q (w 0x43c17e414186f2 0x55632f8046821f 0x96c26d81f10961 0x16720abc14d032a) (w 0x147c0a2408d811a 0x27e04f821c82bb 0x31e06381c90269 0x7bc349883305a6)) (q (w 0x20d427f80cb06e2 0x4340ae83350ee2 0x2b2065c00b079a 0x434005815d018e) (w 0x6741b8807f079a 0x32c19182b109fe 0x2c0ae82510de6 0xf34086859d00d2))))))) (q (q (q (q (q (q (w 0x804154858e80ff 0x94403f813d0266 0x574005806909b2 0xafc15e830080d3) (w 0x1fe1de81330402 0x802063c4bb0de5 0x32e09983c30eda 0x32c08481d10385)) (q (w 0x1ff4055807f018e 0x15fc0ae83cd1006 0x1ff43f1407f82ca 0x5942bf807f03ee) (w 0x1a43c1845e80ff 0x2ac06340cb846a 0x22a086c0cb02ba 0x67406480ab013e))) (q (q (w 0x36a045c5df02ba 0x1a40c4808b0156 0x57401385df00fe 0x17941e1408b8196) (w 0x22c32d813d01be 0x177c065815d004e 0x11e40cc408b821a 0x326222859c813f)) (q (w 0x22c04f80db8b12 0x10743ae408b80d2 0x794065807f00d2 0x177c27f808b077a) (w 0x1fe15e82fa80d3 0x1a40cc85e308ba 0x13fc04583bd03ca 0x9bc1e340698bbe)))) (q (q (q (w 0xddc0eb80ab018e 0x57406580690afe 0x15fc3fc4069879a 0x1a603481d9079a) (w 0xbf4045c18906a1 0x1a400f84290cde 0xf4c27b82fe813f 0x7c04f84ff0ed6)) (q (w 0x27e03482fd0e16 0x2ae16582bf0785 0x28a04fc2fd013e 0x7e42148377005e) (w 0x18741e082010bc6 0x29c0f140a38cce 0x2ac00f80a30262 0x28e04f80690e16))) (q (q (w 0x177c1e3826b05f5 0x79a051c0a30852 0x28c053c57f005e 0x27e0348667013e) (w 0x28e2bf857503cd 0x28c21483a90bbd 0x27e0348667013e 0x322055c1091049)) (q (w 0x2ac2c481090cbe 0x11c05640ab813e 0x10ac1b880ab033a 0x27c084815d0afe) (w 0x7a023c0690cce 0xefc2e182a70a02 0x2b616580fe8157 0x7c063c2690a01))))) (q (q (q (q (w 0x10a42ef80ab015a 0x11e04f8109008e 0x27e00c870b01f9 0xa3435880790881) (w 0x167413482ff0502 0x78c04f85cd0ce2 0xecc156880309fe 0x1e60238069075e)) (q (w 0x10a42ef826f0fb9 0x2ae08481df013f 0xf340ea80a30115 0x2ac1028109003a) (w 0x1b6a045c06900f2 0x1a403c808b013e 0x177c13587dc8117 0xbec17e80a70852))) (q (q (w 0xf3403481090116 0xa9c0ee408b80f2 0x27e017857f06ee 0xa2c09f878d0e5d) (w 0x15fc1bb82a702ca 0x1e4045801f01d6 0x177c1dd84fe8147 0x3ac04f80a3014f)) (q (w 0x11c034808b003e 0x29a03cc079079a 0xf3403c80c70012 0x11ca004c04700d2) (w 0x4ec2848479090a 0x11e00480ed0b12 0x51402380090119 0x11e06180628013)))) (q (q (q (w 0x159c00584530b11 0x1fc2034c00900c7 0x26034859f0012 0x1522034c4530acd) (w 0xc1427484e10286 0x73203cc3570652 0x31406a88330d8a 0xbfc0be818104da)) (q (w 0x2c2f8408b8012 0x242cd400b81b6 0x25e2ad8097011b 0x17a04fc0bb0015) (w 0x1c41b3405f82c6 0x242d840a38b22 0x2b600483a6814f 0x126a05dc0090749))) (q (q (w 0x2418a40c38012 0x31e0048796818b 0xca064c0090c79 0x2429840338012) (w 0x10e00480428197 0x14a06dc0090fe9 0xc2c08540098012 0x3ae192858880a7)) (q (w 0x1622076c4090ca5 0x98400540fd8642 0x4360cb808c81ff 0x1352044c1710111) (w 0x4440124135869a 0x860dd8020804b 0x71a088c16b0321 0x494011413d82ca)))))) (q (q (q (q (q (w 0x49624981388047 0x162209cc2a90b11 0xabc2c4413f8562 0x51619c85888287) (w 0x16220aec3430b11 0x2042c4416d867e 0x1ee03d85888103 0x16220b8c31b0b11)) (q (w 0x15d42c44173868a 0x61e18f858882f3 0xaca0c4c31d0b11 0xc5c002418b862e) (w 0xe18b8002800b 0x105a00ec01d0131 0x12c204cc415056e 0xd9c1ac8355065a))) (q (q (w 0xa4c15c800d01f6 0x46c0a7830f052a 0x3617284170296 0x178c0aa83d7026d) (w 0xa1409a83cd0bee 0x53e23e8472826f 0x55632886d9030d 0x118c230815d09c5)) (q (w 0x4cc06f80468323 0x37e0ae801e808f 0x25604a800301a6 0x37a023c055008d) (w 0x1401740df82e6 0xbe0a28188800b 0x2f20cac07b01f9 0x4e40c440bd87ce)))) (q (q (q (w 0x6760a18188832f 0x3f20cfc143077d 0x4a4050803f027e 0xfe059817300f6) (w 0x2861b88403033d 0x1f7441381711021 0x5e40f240b38212 0x2ca094c42906ee)) (q (w 0xefa0b8c129025e 0x5e20cfc13f06ee 0x67e03d819f049a 0x4c40c4824f030d) (w 0x11a4061846108ca 0x24417e413182da 0x61c0c4815b0d56 0x622048c16d08ce))) (q (q (w 0x68e0b6815b8d86 0x622048c44b0121 0x4c404884e300fe 0x119a03fc44b02da) (w 0x7c32f82fd0136 0x2435281768123 0x3940a880f48137 0x3c0bf806b019e)) (q (w 0x6414086330f72 0xc01a8566801f 0x18cc04d805902fe 0xdc06e854901e6) (w 0x6614087b90032 0x11dc1f180930861 0x19fc0648193031a 0x6442286e301a6))))) (q (q (q (q (w 0x1ee4053813508fe 0x234144847b0502 0x16b417680448033 0x33c02586e30362) (w 0xa043dc8019001e 0x4d423e847b0512 0x661ee8090801f 0x14400f80d50035)) (q (w 0x1b8c0b7817d02f6 0x23404b81630326 0x15bc0d5852a8037 0x6c1a68720806b) (w 0x22a00dc08d006a 0xa2410b40358832 0xde14281010bee 0x16fa022c8450afd))) (q (q (w 0x1a0c033404b8d92 0xf7400782fc80b3 0x5a41bd4067826a 0x2b435e827105f2) (w 0xfdc00881630492 0x13c037401182de 0x119c134870880d7 0x1c407d406f85f6)) (q (w 0x36a045c57d0b32 0x5b2048c18101aa 0x242049c06f0276 0x1662048c18101a6) (w 0x15bc2be85910162 0x10dc28684eb0a56 0xc9c046801b018a 0x24c3118043068e)))) (q (q (q (w 0x1bc1a6804b00de 0x23c173836a8097 0x1be08280830222 0x23e0c4815505f5) (w 0x1192049c51b08cd 0x20a049c0930186 0x7c047806f0da6 0xa037c347026a)) (q (w 0x8e08280830046 0x4ac2cf844b00dd 0x1be028804b068e 0x14603780510125) (w 0x44c04482810f69 0xbf4028c04b00a2 0x24406986c480df 0xbfc13b870f0302))) (q (q (w 0x12c028806f0cbe 0x702037c72100a3 0x1bc041c65f01a6 0x14402780a90e6a) (w 0x19c23340518096 0x144311804b08ca 0x197c00782ba80cf 0x3e028804b00ce)) (q (w 0x9dc1ee870f0121 0x1be233830104f6 0x197c044c8450121 0x144311804b00de) (w 0x44215400f801e 0x58c033865f069a 0x1ca4311804b001e 0x741ee400f80a2)))))))))) (q (q (q (q (w 0x2a4027806b08ce 0x10ac01a837a8023 0x197c06982ff04ee 0x13c05487350022) (w 0x12c0288623001e 0x3c3b986aa801f 0x12c02287b48023 0x4403a845b000e)) (q (w 0x197c0258089001e 0x1c02f401d8022 0x3c00e807508b6 0x20c00840078022) (w 0x12c054804f0302 0x80c0894007800e 0x4604782fc801f 0x1c10186e3069a))) (q (q (w 0xd3402c401d8276 0x76003801d0dc6 0xd3423e82c501f1 0xd600e80070dc6) (w 0x12ac2c8807104ad 0x31402184370a1e 0x4d40f487e70ade 0x1b8c101808d0036)) (q (w 0xd400e8623000e 0xb7c1aa83648037 0x6c279800e803b 0x104053400f800e) (w 0x1c84007401b8012 0x1e00386e3069a 0x1b1c007c6b1030d 0xd6003813b068e)))) (q (q (q (w 0xd1c2cf844b02b5 0x12b439183c48083 0x13540818794808b 0xad40c4404b8332) (w 0x41401181df004e 0x8e00f85df0bc6 0x4d4011813b0021 0xbec13b8821009a)) (q (w 0xd41a382fd0082 0x61c0a387b28023 0xf04097818b0512 0x17341bc8107078a) (w 0x13409a801f0096 0xbf417d82771042 0x10401a8011068e 0xdbc05a86d08023))) (w 0x104008849305de 0xaea008c347006a 0x46008802388fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,164712784203381060304669810682378391371804),(1,734173611150237787),(2,5977456734395329323099),(3,139102516674741),(4,16107503721),(5,252),(6,500954136792365920159963306968623107088449),(7,990890884269776986),(8,1139534415078621366),(10,1153060608600187061),(11,4575283480918569091100),(12,9335133493864758345900),(13,9408920452015641239657),(14,106389051204313616931692576),(16,7527140876318724554900),(17,17114833121),(18,1058457525413044379),(21,1270046982769172501),(22,64079857656643871738970264),(23,139103322062938),(24,123159530381401),(25,13422698601),(27,631421964218702371336851177645),(28,36573400640615595303673875),(30,12544222867670566346781),(31,626468691391594770559677964378),(33,16107765865),(34,8707921660866949849258),(35,4746608790657561299860752776233109),(36,9335110964320407085237),(41,13873032530499682762873),(42,116558635663509),(43,15503679641),(46,210473383425532540429361463324),(49,2089146),(50,10330613577174810533913),(52,1523803),(54,4706088536082561945644639861358728),(56,105563317608481),(57,9408897926870947217567),(59,127007083389107),(60,445704358009864209684864081993),(61,102814874558554),(62,792310945099015232005712838704),(63,1139542662154199167),(64,102815008776282),(66,100064081485887),(67,1058448729051619482),(69,871582330585646995462746284126),(70,120),(73,76776124606957525323448476),(74,76472712366748128125370523),(76,13577312605488242335792),(78,106389051204313617334280223),(79,17114734827),(80,1062978720179544154),(81,106393737132207086766850128),(82,139103993241793),(83,16108011625),(85,8707921653169563066541),(87,96717644530288698027581469),(89,39216992801527574902714927206370746458),(91,628945780875618506605378027690),(92,11476992165),(93,131957033582792),(94,4686017992406457917525),(95,129208119943349),(96,1396182409300918327),(97,1157564758318907584),(99,76776124679023917602144443),(101,123159530635353),(107,7121285485099551572116),(108,1612415118020010088),(110,2089050),(111,139103053381722),(113,11437445232199427612719),(115,13872496532316513378359),(117,13557252186),(118,1148549312122708151),(119,1697926882466922551),(120,36574175471406941620052004),(121,105565196853305),(123,1148557009375371451),(124,1148557009039925429),(126,120959836307546),(127,17181794485),(129,9482765994900334485657),(133,1693485414709403736),(134,12215287865),(135,76473229051248967349977241),(138,72544330872018958540005481),(139,1139537712271237289),(140,61150978456985183217012938381191389221),(141,13577312605488242360365),(142,500948815519637478309935522196852308377648),(143,973132096223173055749980200988),(144,131955422724293),(145,106390158035979637336055839),(146,139104395993301),(148,71032767570948473843105882),(150,9445872508402115453085),(151,1062978719843999914),(153,846779546430947482),(154,139102516781257),(155,77078356124919825146912955),(156,129206375243866),(157,2080859),(158,869297544567799967),(159,129206240960602),(160,1071986469458370723),(161,129206509461594),(162,139103322218586),(164,1917019),(166,34155032438498081972142108),(167,140204712927422),(169,15705145547),(171,53171411936823465672326645990144851996),(174,139103053652058),(175,126458602782810),(176,8744752085973725454484),(179,70126220951325229083672742),(182,139103053717594),(184,321265604928659751693847392038308258529370),(185,139103053258842),(186,96725429056287803458363437),(188,873801142919979098),(193,15772475579),(194,1499160),(195,14765211738),(199,131957100691567),(200,1153060608667033690),(202,990902981246558298),(203,129207381893210),(204,1153060608600088763),(206,129207381909594),(207,72846562344939210748944474),(208,106389641527147773230252111),(209,139102516740186),(217,4464548965035050205204),(218,14093884486097931083823),(220,1139516820879220900),(222,869294245160394905),(226,76473229051237971831095449),(229,111225344855152483705036847),(231,869299194237984938),(261,12544200349672429494301),(263,139103993340097),(265,139104395993269),(272,1697892797606461495),(292,17114652855),(297,69787045924535445265488724573532323905),(348,111225344864159682557222981),(447,13208688504274579947623),(486,15772115107),(548,1917055),(577,1013430875927912608),(591,216058464321554),(594,4464508415594027458596),(595,139103322218668),(597,3547457),(600,2878034374362090684444),(601,220457316237342),(605,140203773485214),(607,3416411),(608,1139516821147672730),(609,3514649),(612,3416373),(618,120960574922953),(622,3481929),(629,3514721),(632,3481959),(633,15772082357),(638,3481969),(648,959374485789884569),(649,207262103044151),(652,3383679),(653,139104396091548),(655,15772115127),(666,13872771297529086025832),(710,14093884489946221781047),(734,1693419987324903509),(739,215509513912350),(740,869299194237984922),(742,139104127639708),(743,3383607),(751,13020651699),(753,139101912670395),(763,140201558532283),(773,3416405),(778,3449209),(784,869297544769216676),(787,4464580490782399176772),(788,9334921797192333541524),(790,1153060607593291933),(791,17114833089),(815,139103053717676),(822,7158192487895150117023),(823,9335110951675620638893),(825,1058458075168858268),(826,132507192090782),(833,15772065955),(840,34155733437280435375947804),(844,1769967986112372780),(851,1693419986855043128),(853,1139539913106489500),(864,131956831412335),(867,139103322153108),(873,12215083160),(874,869297544567750809),(879,12544222869319833788441),(885,62642161486027617442526184440708210751),(886,140204713033953),(887,9334921800491271078058),(908,954852741670437013),(911,1139515171880214698),(924,1139540462862295221),(939,864779649745617045),(944,1153060608599826522),(959,17114734785),(978,2080954),(984,123153423212629),(1016,1523839),(1027,2081002),(1043,113262651236539),(1051,71335294173751263377039523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xd1c17d812106d5 0x4436380610eae 0x1d5c1a382fb0906 0x16c363801100c2) (w 0x19d2008c1250022 0x3f4013c19f0102 0x112c0d140358272 0x13404940418b3e)) (q (w 0x12e26a82fd0bc6 0x5b4025800f05f9 0x112c0208011000e 0x3e2cf87f10b3e) (w 0xd64195832d02ad 0x1c404580a3003a 0xc3c2cc82e50ade 0x15c00ec57d0b22))) (q (q (w 0x152406e82490ab6 0x143c255850d09d6 0x3c07b80430862 0x106003801101e6) (w 0x1142fb828b0a21 0xd3422e81090156 0xf34081810f0cbe 0x147c2ad40458332)) (q (w 0x340c78045003a 0x15bc2be85910b32 0x137427e854901ba 0x12ac28684eb0a16) (w 0x3cc21880410a1e 0x3dc02180070022 0xa042ef4007801e 0x178c07b8019006e)))) (q (q (q (w 0xa04336400d826a 0x3409b83cd0976 0x4d414285e30bee 0x1e046800f000e) (w 0x1e0038063001d 0x2dc0a0400d8b06 0x5e42f185df0b9a 0x4e409f802500f6)) (q (w 0x5140178187033a 0x201c22685670896 0x1dc0b3400f8b3e 0x461b8839b01d2) (w 0x164200cc32f0415 0xe1c08a401d801e 0xbe073855a804b 0xb94149812300b9))) (q (q (w 0x2bc14480430afa 0x66c3b0854902ea 0x12ac2ad82270896 0x143c26484dd09d6) (w 0xbc282850b0a1a 0x3418388070186 0x167c1f683eb003a 0x61201bc599001e)) (q (w 0x3fc2a4804180ca 0x942de850d0986 0x3c06183e3006e 0x74006880706e2) (w 0xf40a6811c804b 0x141430583070a92 0x143c255850b09fa 0xde1ae835b0b7a))))) (q (q (q (q (w 0xdc19882b90c4d 0xc1c2ad82270b1a 0x104353850b09fa 0x1a9c28684c30a92) (w 0xdc1448032806f 0x11342b380bf01e6 0x201c2cf800d004a 0x42012c599003a)) (q (w 0x1a9c01780090326 0x185402985830b7a 0x3c00380250a3a 0x462b7801d100e) (w 0x3c06180ff100d 0x167c00886c0803b 0x46c0f8807c804b 0x1baa019c4b1029a))) (q (q (w 0xbd201bc33105c6 0x171c01986990572 0x72c04c80168067 0x11ac0ba80330296) (w 0x142c27e835b06ba 0xc1c01e850f0956 0x10c4282860b0992 0x47c0f880f0802f)) (q (w 0xb842e38691029a 0x94c0da822b006e 0x152401e801708da 0x16642c183070b2a) (w 0x13f428c8591004a 0x142c28186150c16 0x7407984310a0a 0x3c2cf800708aa)))) (q (q (q (w 0x440538807075a 0x65a008c08d0ade 0x3bc073401782ba 0x762b3855b0336) (w 0x4cc0b9815d0ce5 0xf3c01382030e72 0x160c00e8590804b 0x1c0088807004a)) (q (w 0x10ca00ec56f001e 0x74079855b0a26 0x762cf856f010a 0x74012c7b10019) (w 0x5cc0ca400f801e 0x424014801f0286 0x178c0f081e5047e 0xd200ec08702d6))) (q (q (w 0xf3c013801d02ba 0x44403800f0f4a 0x12007c13b011a 0x1c7c09982450006) (w 0x1194253812702c2 0x11f406e820302ca 0x884219400381f2 0x159c2b7855b0336)) (q (w 0x84c23e812d0006 0x6c2174003801e 0x3b40a740058216 0x29c06c40118dda) (w 0x1428584f10022 0x84c00185990b2e 0x3c23e8015001e 0x3c0a480dc8007)))))) (q (q (q (q (q (w 0x11dc10f80c0800b 0x156c01785030b9e 0x12ec2b785910b06 0x1c101816500e6) (w 0x1a4001800f000a 0x14279800f01ba 0x46011800e8007 0xe0468003004a)) (q (w 0x37422981830acd 0x127c1338318802b 0x7c425280cd0232 0x407083808037) (w 0x1314229802b0036 0xe417a84b30b8e 0x6cc04e81a101c6 0x156c2cc85950652))) (q (q (w 0x160c00c856f0b22 0x13ac2558015014e 0x12fc27e84f10b9e 0x140c286850f0c16) (w 0x37421985050a16 0xc404f80f30a92 0x440078007000a 0x1b7c0c240018006)) (q (w 0x14142c880dd0c16 0x3400085490866 0x3c008800301e6 0x23400880070062) (w 0xe403820f0003 0x1b7c2c8400580fe 0x153c03c8544800f 0x1e4292400d8a8e)))) (q (q (q (w 0x34003852f0a52 0x32c08585050c16 0x209c37740078b06 0x4fc0a183b70bbe) (w 0x7f423386ab032a 0x20dc0b8400d8002 0x173400f810902b2 0x40fe817302ba)) (q (w 0x3bc2ad400f801a 0x32c086810b0ace 0xc0028007001e 0x5608b80008023) (w 0x8400f871900d9 0x2ec0af817302ba 0x6ec0028013002a 0x4622580010022))) (q (q (w 0x3aa009c6d3030d 0x4c0ae86d302a6 0xc00280070022 0x18840238628800f) (w 0x1fc4000820d02ca 0x400880070376 0x112c0074007800a 0xa2405e8594801f)) (q (w 0x142c18591000e 0x32002c5990006 0x35a003c44b02da 0x5942e4866f00aa) (w 0xf9c1bf400d8002 0x13c40c180118b2a 0x24065842f0a16 0x16640018005000e))))) (q (q (q (q (w 0xfa002c7a50892 0x7a003c00103fa 0x31c050815d0166 0x4e2e6800106e2) (w 0x2542258129025d 0x73c09e8133104e 0x71436a85cd0172 0x5600081fd037a)) (q (w 0x112c00380130021 0x1429a850b09e2 0x5400780090006 0x16642248005001e) (w 0x29400040058fe2 0x7a004c449000f 0x5ac337807b002e 0x1124000822f0982))) (q (q (w 0x69c0d9844d0ace 0x14ac2a485830076 0x1400180090b22 0x2602d80048007) (w 0x12400640038006 0xb2006c001045e 0x6bc0b180070d06 0x343f840078002)) (q (w 0x1400081b901a2 0x2400380030012 0x167c22480050006 0xc31780008007) (w 0x146c06f862c8007 0x424a819107b6 0x4ec3bf8000800b 0x1400140018006)))) (w 0x5808d0002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h105 h107 h108 h111 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u99 := (R (R (R (R u107 (R Z2217 u105 105) 107) u108 108) u111 111) u123 123)
  have u75 := (R (R (R (R u107 (R Z2219 u105 105) 107) u108 108) u111 111) u123 123)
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
  have u11 := (R u75 Z474 75)
  have u35 := (R u99 Z1746 99)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1513,Z2843,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z622,(R u107 (R u99 Z1774 99) 107),Z3295,Z622⟩,⟨Z1032,(R (R Z2168 u105 105) u122 122),Z3854,Z1032⟩,⟨(R Z1320 u122 122),(R (R (R Z2618 u35 35) u49 49) u59 59),Z4115,(R Z1320 u122 122)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1535,Z2903,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z682,Z1880,Z3320,Z682⟩,⟨(R u70 Z1086 70),(R (R Z2326 u111 111) u125 125),Z4017,(R u70 Z1086 70)⟩,⟨Z1387,Z2692,Z4153,Z1387⟩⟩,⟨⟨Z450,Z1573,(R u61 (R u57 Z3106 57) 61),Z450⟩,⟨Z792,(R u70 Z1941 70),Z3388,Z792⟩,⟨(R u71 Z1153 71),Z2362,Z4049,(R u71 Z1153 71)⟩,⟨Z1415,(R Z2748 u125 125),Z1415,Z1415⟩⟩,⟨⟨(R u107 (R u75 Z519 75) 107),Z1626,(R (R Z3205 u122 122) u125 125),(R u107 (R u75 Z519 75) 107)⟩,⟨Z913,Z2019,Z3710,Z913⟩,⟨(R Z1215 u72 72),(R Z2456 u64 64),Z4074,(R Z1215 u72 72)⟩,⟨(R Z1477 u125 125),(R Z2805 u114 114),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1518,Z2849,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z631 u69 69),(R u107 (R u99 Z1780 99) 107),Z3299,(R Z631 u69 69)⟩,⟨Z1039,Z2236,Z3861,Z1039⟩,⟨(R (R (R Z1345 u11 11) u25 25) u59 59),Z2652,(R (R Z4133 u50 50) u114 114),(R (R (R Z1345 u11 11) u25 25) u59 59)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1543,(R u121 Z2943 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z726 71),Z1886,Z3337,(R u71 Z726 71)⟩,⟨(R u70 Z1095 70),Z2330,Z4024,(R u70 Z1095 70)⟩,⟨Z1393,(R Z2696 u114 114),Z4163,Z1393⟩⟩,⟨⟨Z457,Z1579,(R u61 (R u57 Z3116 57) 61),Z457⟩,⟨(R u65 Z834 65),(R u70 Z1950 70),Z3564,(R u65 Z834 65)⟩,⟨Z1163,Z2369,(R (R Z4056 u50 50) u114 114),Z1163⟩,⟨Z1422,Z2753,Z1422,Z1422⟩⟩,⟨⟨(R u75 Z555 75),(R u99 (R u65 Z1670 65) 99),Z3211,(R u75 Z555 75)⟩,⟨Z933,Z2043,Z3760,Z933⟩,⟨(R u121 Z1252 121),(R (R Z2482 u108 108) u111 111),Z4085,(R u121 Z1252 121)⟩,⟨Z1481,Z2813,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1523,Z2859,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z664 70),(R u99 (R Z1795 u67 67) 99),Z3303,(R u70 Z664 70)⟩,⟨Z1048,Z2241,Z3866,Z1048⟩,⟨(R Z1370 u123 123),Z2664,(R (R Z4140 u50 50) u114 114),(R Z1370 u123 123)⟩⟩,⟨⟨(R u75 (R u65 Z405 65) 75),Z1562,(R (R (R Z3074 u58 58) u59 59) u64 64),(R u75 (R u65 Z405 65) 75)⟩,⟨Z758,Z1895,Z3373,Z758⟩,⟨(R u70 Z1103 70),Z2340,Z4029,(R u70 Z1103 70)⟩,⟨Z1403,Z2729,Z1403,Z1403⟩⟩,⟨⟨Z466,Z1585,(R u61 (R u57 Z3123 57) 61),Z466⟩,⟨Z873,(R u7 Z1967 7),Z3591,Z873⟩,⟨Z1190,Z2379,Z4061,Z1190⟩,⟨Z1456,Z2782,Z1456,Z1456⟩⟩,⟨⟨(R Z601 u5 5),(R u99 (R u65 Z1682 65) 99),(R (R Z3259 u123 123) u125 125),(R Z601 u5 5)⟩,⟨(R Z950 u67 67),(R Z2060 u72 72),Z3789,(R Z950 u67 67)⟩,⟨(R u121 Z1260 121),(R u121 Z2525 121),Z4096,(R u121 Z1260 121)⟩,⟨Z1492,Z2824,Z1492,Z1492⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1530,(R Z2885 u64 64),(R u70 Z277 70)⟩,⟨(R u70 Z674 70),(R u99 Z1828 99),Z3314,(R u70 Z674 70)⟩,⟨(R u6 Z1069 6),(R Z2298 u41 41),Z3880,(R u6 Z1069 6)⟩,⟨Z1380,Z2682,(R (R Z4149 u50 50) u114 114),Z1380⟩⟩,⟨⟨Z431,Z1569,Z3096,Z431⟩,⟨(R Z786 u72 72),(R u6 Z1924 6),Z3382,(R Z786 u72 72)⟩,⟨(R u71 Z1142 71),Z2358,(R (R Z4041 u50 50) u114 114),(R u71 Z1142 71)⟩,⟨Z1410,Z2738,Z1410,Z1410⟩⟩,⟨⟨(R u107 (R u75 Z507 75) 107),(R Z1612 u64 64),(R (R Z3184 u58 58) u64 64),(R u107 (R u75 Z507 75) 107)⟩,⟨(R (R Z895 u66 66) u114 114),(R u99 (R u71 Z1997 71) 99),Z3619,(R (R Z895 u66 66) u114 114)⟩,⟨Z1200,Z2386,Z4069,Z1200⟩,⟨Z1466,Z2793,Z1466,Z1466⟩⟩,⟨⟨Z613,Z1724,Z3291,Z613⟩,⟨Z1001,Z2161,Z3824,Z1001⟩,⟨Z1298,(R u121 Z2532 121),Z4102,Z1298⟩,⟨Z1509,Z2836,Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1514,Z2844,(R u65 Z31 65)⟩,⟨Z625,(R u99 Z1775 99),Z3296,Z625⟩,⟨Z1034,(R (R Z2169 u108 108) u122 122),Z3858,Z1034⟩,⟨(R Z1321 u122 122),(R u99 Z2626 99),(R (R Z4116 u50 50) u114 114),(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),Z1537,Z2906,(R u71 Z311 71)⟩,⟨(R u71 Z714 71),Z1881,Z3321,(R u71 Z714 71)⟩,⟨(R u70 Z1089 70),(R (R Z2327 u105 105) u125 125),Z4019,(R u70 Z1089 70)⟩,⟨Z1388,Z2693,Z4156,Z1388⟩⟩,⟨⟨Z451,Z1575,(R u61 (R u57 Z3110 57) 61),Z451⟩,⟨(R u65 Z824 65),(R u70 Z1944 70),Z3437,(R u65 Z824 65)⟩,⟨(R u71 Z1155 71),Z2363,Z4050,(R u71 Z1155 71)⟩,⟨Z1416,(R Z2750 u125 125),Z1416,Z1416⟩⟩,⟨⟨(R u75 (R Z521 u67 67) 75),Z1634,(R (R Z3206 u122 122) u125 125),(R u75 (R Z521 u67 67) 75)⟩,⟨Z916,Z2025,Z3713,Z916⟩,⟨(R u121 Z1246 121),(R Z2458 u64 64),Z4075,(R u121 Z1246 121)⟩,⟨(R Z1478 u125 125),Z2806,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z1519,Z2850,Z141⟩,⟨Z633,(R u107 (R u99 Z1783 99) 107),Z3300,Z633⟩,⟨Z1041,Z2237,Z3862,Z1041⟩,⟨(R (R (R Z1348 u11 11) u25 25) u59 59),Z2654,Z4135,(R (R (R Z1348 u11 11) u25 25) u59 59)⟩⟩,⟨⟨(R u1 Z373 1),Z1544,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z373 1)⟩,⟨(R u75 (R u71 Z729 71) 75),Z1889,Z3339,(R u75 (R u71 Z729 71) 75)⟩,⟨(R u70 Z1097 70),Z2331,(R (R Z4025 u50 50) u114 114),(R u70 Z1097 70)⟩,⟨Z1394,(R Z2697 u114 114),Z4165,Z1394⟩⟩,⟨⟨Z459,Z1581,(R u61 (R u57 Z3117 57) 61),Z459⟩,⟨(R u65 Z835 65),(R u70 Z1951 70),Z3566,(R u65 Z835 65)⟩,⟨Z1172,Z2371,Z4057,Z1172⟩,⟨Z1423,Z2755,Z1423,Z1423⟩⟩,⟨⟨(R u75 Z556 75),(R u65 Z1673 65),(R u61 Z3227 61),(R u75 Z556 75)⟩,⟨Z935,Z2048,Z3762,Z935⟩,⟨(R u121 Z1255 121),(R (R Z2483 u108 108) u111 111),Z4088,(R u121 Z1255 121)⟩,⟨Z1482,Z2814,Z1482,Z1482⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1525,(R Z2880 u64 64),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z667 70),(R Z1820 u35 35),Z3304,(R u70 Z667 70)⟩,⟨(R Z1051 u69 69),Z2242,Z3868,(R Z1051 u69 69)⟩,⟨Z1375,Z2665,Z4144,Z1375⟩⟩,⟨⟨(R u75 (R u65 Z408 65) 75),Z1563,(R (R (R Z3075 u58 58) u59 59) u64 64),(R u75 (R u65 Z408 65) 75)⟩,⟨Z777,(R Z1900 u69 69),Z3375,Z777⟩,⟨Z1105,Z2342,Z4032,Z1105⟩,⟨Z1404,Z2730,Z1404,Z1404⟩⟩,⟨⟨(R Z468 u66 66),Z1595,(R u61 (R u57 Z3124 57) 61),(R Z468 u66 66)⟩,⟨Z876,(R u7 Z1978 7),Z3613,Z876⟩,⟨Z1193,Z2381,Z4063,Z1193⟩,⟨Z1457,Z2783,Z1457,Z1457⟩⟩,⟨⟨Z609,Z1698,(R (R (R Z3260 u111 111) u123 123) u125 125),Z609⟩,⟨Z992,(R Z2061 u72 72),Z3792,Z992⟩,⟨(R u121 Z1261 121),(R u121 Z2528 121),Z4097,(R u121 Z1261 121)⟩,⟨Z1493,Z2830,Z1493,Z1493⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1531,Z2890,(R u70 Z278 70)⟩,⟨(R u70 Z676 70),(R u99 Z1829 99),Z3315,(R u70 Z676 70)⟩,⟨(R u6 Z1073 6),Z2311,Z3881,(R u6 Z1073 6)⟩,⟨Z1382,Z2683,(R (R Z4150 u50 50) u114 114),Z1382⟩⟩,⟨⟨Z437,Z1570,(R (R (R Z3099 u108 108) u122 122) u123 123),Z437⟩,⟨(R Z787 u72 72),(R u70 Z1935 70),Z3384,(R Z787 u72 72)⟩,⟨(R u71 Z1144 71),Z2359,Z4043,(R u71 Z1144 71)⟩,⟨Z1412,Z2739,Z1412,Z1412⟩⟩,⟨⟨(R u107 (R u75 Z510 75) 107),(R Z1613 u64 64),Z3198,(R u107 (R u75 Z510 75) 107)⟩,⟨(R (R Z896 u66 66) u114 114),(R u71 Z2000 71),Z3620,(R (R Z896 u66 66) u114 114)⟩,⟨Z1202,Z2390,(R (R Z4070 u50 50) u114 114),Z1202⟩,⟨Z1468,Z2794,Z1468,Z1468⟩⟩,⟨⟨Z616,Z1730,Z3292,Z616⟩,⟨Z1003,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3828,Z1003⟩,⟨(R Z1317 u122 122),(R Z2537 u114 114),Z4105,(R Z1317 u122 122)⟩,⟨Z1510,Z2837,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1516,Z2846,(R u65 Z32 65)⟩,⟨(R Z627 u69 69),(R u107 (R u99 Z1777 99) 107),Z3297,(R Z627 u69 69)⟩,⟨Z1035,Z2234,Z3859,Z1035⟩,⟨Z1322,(R Z2642 u123 123),Z4118,Z1322⟩⟩,⟨⟨(R u71 Z312 71),Z1539,Z2908,(R u71 Z312 71)⟩,⟨(R u75 (R u71 Z717 71) 75),Z1883,Z3331,(R u75 (R u71 Z717 71) 75)⟩,⟨(R u70 Z1091 70),(R (R (R Z2328 u105 105) u111 111) u125 125),Z4020,(R u70 Z1091 70)⟩,⟨Z1390,(R Z2694 u114 114),Z4158,Z1390⟩⟩,⟨⟨Z453,Z1576,(R u61 (R u57 Z3111 57) 61),Z453⟩,⟨(R u65 Z828 65),(R u70 Z1947 70),Z3446,(R u65 Z828 65)⟩,⟨(R u71 Z1156 71),Z2365,Z4051,(R u71 Z1156 71)⟩,⟨Z1418,(R Z2751 u125 125),Z1418,Z1418⟩⟩,⟨⟨(R Z550 u11 11),Z1639,(R (R Z3207 u122 122) u125 125),(R Z550 u11 11)⟩,⟨Z925,Z2028,Z3735,Z925⟩,⟨(R u121 Z1249 121),(R Z2460 u64 64),Z4082,(R u121 Z1249 121)⟩,⟨(R Z1479 u125 125),Z2807,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1520,Z2855,(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z638 6),(R u107 (R u99 Z1786 99) 107),Z3301,(R u6 Z638 6)⟩,⟨Z1043,Z2239,Z3863,Z1043⟩,⟨(R u75 Z1354 75),Z2655,Z4138,(R u75 Z1354 75)⟩⟩,⟨⟨(R u75 (R u65 Z396 65) 75),Z1547,Z3052,(R u75 (R u65 Z396 65) 75)⟩,⟨Z749,Z1890,Z3353,Z749⟩,⟨(R u70 Z1100 70),Z2333,Z4027,(R u70 Z1100 70)⟩,⟨Z1395,Z2700,Z4167,Z1395⟩⟩,⟨⟨Z460,Z1582,(R u61 (R u57 Z3118 57) 61),Z460⟩,⟨Z850,Z1952,Z3572,Z850⟩,⟨Z1178,Z2372,Z4058,Z1178⟩,⟨Z1426,(R Z2778 u50 50),Z1426,Z1426⟩⟩,⟨⟨(R Z579 u108 108),(R u65 Z1676 65),(R (R Z3236 u59 59) u64 64),(R Z579 u108 108)⟩,⟨Z937,Z2049,Z3763,Z937⟩,⟨(R u121 Z1257 121),(R (R Z2484 u108 108) u111 111),Z4094,(R u121 Z1257 121)⟩,⟨Z1483,Z2815,Z1483,Z1483⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1526,(R Z2881 u64 64),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z668 70),(R Z1824 u35 35),Z3305,(R u70 Z668 70)⟩,⟨(R Z1053 u69 69),Z2243,Z3875,(R Z1053 u69 69)⟩,⟨Z1376,Z2666,(R (R Z4147 u50 50) u114 114),Z1376⟩⟩,⟨⟨(R u65 Z411 65),Z1564,(R (R Z3076 u58 58) u59 59),(R u65 Z411 65)⟩,⟨Z778,(R Z1901 u69 69),Z3378,Z778⟩,⟨Z1110,Z2356,Z4033,Z1110⟩,⟨Z1405,Z2732,Z1405,Z1405⟩⟩,⟨⟨(R Z469 u66 66),(R Z1609 u64 64),Z3158,(R Z469 u66 66)⟩,⟨Z882,(R u71 Z1988 71),Z3614,Z882⟩,⟨Z1194,Z2384,Z4064,Z1194⟩,⟨Z1460,Z2787,Z1460,Z1460⟩⟩,⟨⟨Z610,Z1704,(R (R Z3261 u111 111) u125 125),Z610⟩,⟨Z998,(R (R Z2138 u41 41) u58 58),Z3817,Z998⟩,⟨(R (R Z1291 u25 25) u58 58),(R u121 Z2529 121),Z4099,(R (R Z1291 u25 25) u58 58)⟩,⟨Z1494,Z2834,Z1494,Z1494⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1533,Z2896,(R u70 Z279 70)⟩,⟨(R u70 Z677 70),(R u99 Z1832 99),Z3316,(R u70 Z677 70)⟩,⟨(R u6 Z1074 6),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3883,(R u6 Z1074 6)⟩,⟨Z1384,Z2690,(R (R Z4151 u50 50) u114 114),Z1384⟩⟩,⟨⟨Z440,Z1571,(R (R (R Z3101 u108 108) u122 122) u123 123),Z440⟩,⟨(R Z789 u72 72),(R u70 Z1938 70),Z3385,(R Z789 u72 72)⟩,⟨(R u71 Z1150 71),Z2360,Z4046,(R u71 Z1150 71)⟩,⟨Z1413,Z2745,Z1413,Z1413⟩⟩,⟨⟨(R u107 (R u75 Z513 75) 107),Z1617,Z3200,(R u107 (R u75 Z513 75) 107)⟩,⟨Z898,(R u99 (R u71 Z2003 71) 99),Z3656,Z898⟩,⟨Z1204,Z2392,Z4071,Z1204⟩,⟨Z1471,(R Z2802 u114 114),Z1471,Z1471⟩⟩,⟨⟨Z618,(R (R Z1742 u66 66) u114 114),Z3293,Z618⟩,⟨Z1004,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3829,Z1004⟩,⟨(R Z1318 u122 122),(R (R (R Z2615 u35 35) u49 49) u59 59),(R (R Z4106 u50 50) u114 114),(R Z1318 u122 122)⟩,⟨Z1511,Z2840,Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1517,Z2847,(R u65 Z33 65)⟩,⟨(R Z628 u69 69),(R u99 Z1778 99),Z3298,(R Z628 u69 69)⟩,⟨Z1037,Z2235,Z3860,Z1037⟩,⟨(R (R Z1344 u25 25) u59 59),Z2647,Z4120,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z313 71),Z1541,Z2910,(R u71 Z313 71)⟩,⟨(R u75 (R u71 Z723 71) 75),Z1884,Z3333,(R u75 (R u71 Z723 71) 75)⟩,⟨(R u70 Z1093 70),Z2329,Z4021,(R u70 Z1093 70)⟩,⟨Z1391,(R Z2695 u114 114),Z4160,Z1391⟩⟩,⟨⟨Z454,Z1578,(R u61 (R u57 Z3112 57) 61),Z454⟩,⟨(R u65 Z830 65),(R u70 Z1949 70),Z3524,(R u65 Z830 65)⟩,⟨Z1158,Z2367,Z4055,Z1158⟩,⟨Z1420,(R Z2752 u125 125),Z1420,Z1420⟩⟩,⟨⟨(R Z552 u11 11),(R u1 Z1647 1),(R (R Z3209 u122 122) u125 125),(R Z552 u11 11)⟩,⟨Z929,Z2042,Z3756,Z929⟩,⟨(R u121 Z1251 121),(R Z2461 u64 64),(R (R Z4083 u50 50) u114 114),(R u121 Z1251 121)⟩,⟨(R Z1480 u125 125),Z2811,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨Z187,Z1522,Z2857,Z187⟩,⟨(R u70 Z661 70),(R u107 (R u99 Z1789 99) 107),Z3302,(R u70 Z661 70)⟩,⟨Z1045,Z2240,Z3864,Z1045⟩,⟨(R u75 Z1360 75),Z2656,Z4139,(R u75 Z1360 75)⟩⟩,⟨⟨(R u65 Z399 65),Z1561,(R (R (R Z3073 u58 58) u59 59) u64 64),(R u65 Z399 65)⟩,⟨Z755,Z1892,Z3372,Z755⟩,⟨(R u70 Z1102 70),Z2336,Z4028,(R u70 Z1102 70)⟩,⟨Z1402,Z2727,Z1402,Z1402⟩⟩,⟨⟨Z463,Z1583,(R u61 (R u57 Z3122 57) 61),Z463⟩,⟨Z872,Z1958,Z3579,Z872⟩,⟨Z1181,Z2374,Z4059,Z1181⟩,⟨(R Z1449 u25 25),Z2781,(R Z1449 u25 25),(R Z1449 u25 25)⟩⟩,⟨⟨Z580,(R u99 (R u65 Z1679 65) 99),(R (R (R Z3258 u111 111) u123 123) u125 125),Z580⟩,⟨(R Z948 u67 67),Z2054,Z3784,(R Z948 u67 67)⟩,⟨(R u121 Z1258 121),(R Z2487 u108 108),(R (R Z4095 u50 50) u114 114),(R u121 Z1258 121)⟩,⟨Z1485,Z2817,Z1485,Z1485⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1529,(R Z2884 u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z670 70),(R u99 Z1826 99),Z3306,(R u70 Z670 70)⟩,⟨(R u6 Z1060 6),Z2276,Z3876,(R u6 Z1060 6)⟩,⟨Z1379,Z2679,(R (R Z4148 u50 50) u114 114),Z1379⟩⟩,⟨⟨Z421,Z1567,(R (R Z3078 u58 58) u64 64),Z421⟩,⟨Z784,(R u6 Z1921 6),Z3380,Z784⟩,⟨(R u7 Z1129 7),Z2357,Z4035,(R u7 Z1129 7)⟩,⟨Z1408,Z2736,Z1408,Z1408⟩⟩,⟨⟨(R u107 (R u75 Z504 75) 107),(R Z1610 u64 64),(R u61 Z3168 61),(R u107 (R u75 Z504 75) 107)⟩,⟨(R (R Z894 u66 66) u114 114),(R u99 (R u71 Z1991 71) 99),Z3615,(R (R Z894 u66 66) u114 114)⟩,⟨Z1196,Z2385,Z4066,Z1196⟩,⟨Z1465,Z2788,Z1465,Z1465⟩⟩,⟨⟨Z612,Z1721,(R (R (R Z3263 u111 111) u123 123) u125 125),Z612⟩,⟨Z1000,(R (R Z2140 u41 41) u58 58),Z3823,Z1000⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 Z2531 121),Z4100,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1508,Z2835,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1534,Z2902,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z679 70),(R Z1851 u108 108),Z3319,(R u70 Z679 70)⟩,⟨(R u6 Z1076 6),(R (R (R Z2325 u105 105) u111 111) u125 125),Z4015,(R u6 Z1076 6)⟩,⟨Z1385,Z2691,(R (R Z4152 u50 50) u114 114),Z1385⟩⟩,⟨⟨Z448,Z1572,(R (R (R Z3102 u108 108) u122 122) u123 123),Z448⟩,⟨(R Z790 u72 72),(R u70 Z1940 70),Z3386,(R Z790 u72 72)⟩,⟨(R u71 Z1152 71),Z2361,Z4048,(R u71 Z1152 71)⟩,⟨Z1414,(R Z2747 u125 125),Z1414,Z1414⟩⟩,⟨⟨(R u107 (R u75 Z516 75) 107),Z1620,Z3204,(R u107 (R u75 Z516 75) 107)⟩,⟨Z907,Z2016,Z3708,Z907⟩,⟨Z1207,Z2444,Z4072,Z1207⟩,⟨(R Z1476 u125 125),(R Z2804 u114 114),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z619,(R (R Z1744 u66 66) u114 114),Z3294,Z619⟩,⟨(R Z1027 u5 5),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3830,(R Z1027 u5 5)⟩,⟨(R Z1319 u122 122),(R (R Z2616 u49 49) u59 59),Z4110,(R Z1319 u122 122)⟩,⟨Z1512,Z2841,Z1512,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
