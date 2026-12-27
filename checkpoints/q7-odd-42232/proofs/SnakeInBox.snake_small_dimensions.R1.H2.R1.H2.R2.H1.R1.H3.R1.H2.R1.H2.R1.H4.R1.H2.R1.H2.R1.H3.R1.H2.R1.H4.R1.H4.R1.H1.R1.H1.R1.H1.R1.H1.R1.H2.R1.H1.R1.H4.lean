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
private def s2176902 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101716973658265) (lf 1117024664621220008) (lf 141841429446674)) (node (lf 120409073868947) (lf 9371810785588751548590) (lf 17181909176) (lf 120409073868947)) (node (lf 100617059377319) (lf 129207314768067) (lf 3277117) (lf 100617059377319)) (node (lf 62126769446957) (lf 51133398294557) (lf 1785946) (lf 62126769446957))) (node (node (lf 1695903) (lf 846779546229620890) (lf 139104396091597) (lf 1695903)) (node (lf 14832607389) (lf 9445602264933327044768) (lf 140754468831452) (lf 14832607389)) (node (lf 97318121808009) (lf 14027448523) (lf 3482023) (lf 97318121808009)) (node (lf 12282388643) (lf 9298167940976811278492) (lf 139653681234026) (lf 12282388643))) (node (node (lf 117108257235091) (lf 106115557138605) (lf 69826438291503) (lf 117108257235091)) (node (lf 53330676293661) (lf 117111747322053) (lf 141304224751809) (lf 53330676293661)) (node (lf 129205167055019) (lf 1080987069898670284) (lf 105563317338136) (lf 129205167055019)) (node (lf 846777897163456660) (lf 15504007363) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 10671546515) (lf 69823350956063) (lf 9372026984762097385646) (lf 10671546515)) (node (lf 29140078338083) (lf 99135754527527676485877828) (lf 3178765) (lf 29140078338083)) (node (lf 15906218149) (lf 66526426865689) (lf 131953610063926) (lf 15906218149)) (node (lf 66524279136281) (lf 1071983720075411622) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 13020446866) (lf 9150449853405433594024) (lf 129207851638955) (lf 13020446866)) (node (lf 981886983952621714) (lf 1581121) (lf 1024059) (lf 981886983952621714)) (node (lf 127005875298467) (lf 7315529805) (lf 3457353) (lf 127005875298467)) (node (lf 106114751783085) (lf 139103322218715) (lf 128657893703776) (lf 106114751783085))) (node (node (lf 10134659219) (lf 35738221977645) (lf 1080994218401956012) (lf 10134659219)) (node (lf 12819112095) (lf 13356277955) (lf 139104060407996) (lf 12819112095)) (node (lf 8560118009301034123428) (lf 13893198023) (lf 3424633) (lf 8560118009301034123428)) (node (lf 6863008549520194945170) (lf 2089179) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 99516339658901) (lf 139101174472861) (lf 132507192090831) (lf 99516339658901)) (node (lf 123708011454623) (lf 116561924391109) (lf 9482770504547611443392) (lf 123708011454623)) (node (lf 3288703013) (lf 121510330671253) (lf 128653061865496) (lf 3288703013)) (node (lf 105015642841239) (lf 1053968771877191842) (lf 105015642841239) (lf 105015642841239))) (node (node (lf 88520954929301) (lf 106115691405487) (lf 13577312605488510992432) (lf 88520954929301)) (node (lf 99517145063587) (lf 128107132035269) (lf 3162383) (lf 99517145063587)) (node (lf 4228243495) (lf 66526426767385) (lf 138550948364346) (lf 4228243495)) (node (lf 66524279119897) (lf 66527500754985) (lf 66524279119897) (lf 66524279119897)))) (node (node (node (lf 13423018121) (lf 105016045559963) (lf 1062978719843958954) (lf 13423018121)) (node (lf 10537361557) (lf 11806208975238779568160) (lf 876635) (lf 10537361557)) (node (lf 1035927981531652258) (lf 14832738507) (lf 3440993) (lf 1035927981531652258)) (node (lf 132504104607917) (lf 139103053766861) (lf 1966192) (lf 132504104607917))) (node (node (lf 12013723795) (lf 106115557187757) (lf 62129856929895) (lf 12013723795)) (node (lf 1302683) (lf 15235342531) (lf 17249067247) (lf 1302683)) (node (lf 96218878664867) (lf 16040714439) (lf 3539321) (lf 96218878664867)) (node (lf 1387139475112755220) (lf 2089119) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 810733705035423890) (lf 9298010295745849426076) (lf 140203773485287) (lf 810733705035423890)) (node (lf 864779649745649816) (lf 13490512067) (lf 3219847) (lf 864779649745649816)) (node (lf 7315234853) (lf 120960574849172) (lf 105564391079976) (lf 7315234853)) (node (lf 828762948696850582) (lf 128108608643271) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 828750302635278472) (lf 140200686117039) (lf 9445818464107209818288) (lf 828750302635278472)) (node (lf 98967322140834) (lf 1044945627757707400) (lf 3293455) (lf 98967322140834)) (node (lf 11745452199) (lf 14832853147) (lf 116561655005256) (lf 11745452199)) (node (lf 106115288719541) (lf 132506789404841) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 1679533) (lf 105015911211163) (lf 132507057873101) (lf 1679533)) (node (lf 12684894365) (lf 141300197744801) (lf 141304224653533) (lf 12684894365)) (node (lf 97318121824421) (lf 14832738501) (lf 3285391) (lf 97318121824421)) (node (lf 12550840499) (lf 139103322218653) (lf 128658296356966) (lf 12550840499))) (node (node (lf 46732801155093) (lf 103916399665309) (lf 62129856897071) (lf 46732801155093)) (node (lf 1318945) (lf 46734412161093) (lf 141304359002353) (lf 1318945)) (node (lf 129204227498147) (lf 62128917192781) (lf 3359103) (lf 129204227498147)) (node (lf 846777897163571364) (lf 1585320401054597152) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 87421443301523) (lf 35738356211759) (lf 140203773485231) (lf 87421443301523)) (node (lf 15235063971) (lf 15503794375) (lf 3449251) (lf 15235063971)) (node (lf 11879686309) (lf 53332287332425) (lf 1474612) (lf 11879686309)) (node (lf 66524279136309) (lf 1071984270166999238) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 102814874558611) (lf 140200551866543) (lf 206716307046488) (lf 102814874558611)) (node (lf 56628540137507) (lf 129206375243971) (lf 3457321) (lf 56628540137507)) (node (lf 16040452263) (lf 1810525) (lf 136352864600136) (lf 16040452263)) (node (lf 106115288719513) (lf 132506789159081) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1335443) (lf 136901614280873) (lf 1925227) (lf 1335443)) (node (lf 837756402579759250) (lf 9371810785588751548574) (lf 1040509) (lf 837756402579759250)) (node (lf 127005338443943) (lf 981897982156300482) (lf 3522881) (lf 127005338443943)) (node (lf 62126769446953) (lf 53332555767885) (lf 138553095848026) (lf 62126769446953))) (node (node (lf 1695919) (lf 855786745484361882) (lf 139104396091565) (lf 1695919)) (node (lf 8117414157133615939732) (lf 9445602263833815416992) (lf 140754468831420) (lf 8117414157133615939732)) (node (lf 128104984289445) (lf 14027448519) (lf 3252619) (lf 128104984289445)) (node (lf 12282388627) (lf 1843419) (lf 139654889193596) (lf 12282388627))) (node (node (lf 99516339626131) (lf 106115557138589) (lf 110621361574202983892762670) (lf 99516339626131)) (node (lf 53330676293657) (lf 112163609419970) (lf 141304224686273) (lf 53330676293657)) (node (lf 129205167022243) (lf 1531274456747122756) (lf 109961363914776) (lf 129205167022243)) (node (lf 1499191) (lf 15504007331) (lf 1499191) (lf 1499191))) (node (node (lf 12282159251) (lf 69823216672815) (lf 1974385) (lf 12282159251)) (node (lf 29140078370853) (lf 99135754527527676485877768) (lf 3195149) (lf 29140078370853)) (node (lf 15906349229) (lf 66526963769417) (lf 1523770) (lf 15906349229)) (node (lf 35737953542185) (lf 1908841) (lf 35737953542185) (lf 35737953542185)))) (node (node (node (lf 145138219417609) (lf 9150449853405433495704) (lf 1071986469458690250) (lf 145138219417609)) (node (lf 1286173) (lf 35738356260897) (lf 1040491) (lf 1286173)) (node (lf 127005875364007) (lf 7315497029) (lf 3391829) (lf 127005875364007)) (node (lf 106114751783081) (lf 121510733455565) (lf 136354475212896) (lf 106114751783081))) (node (node (lf 10403094675) (lf 35738221977629) (lf 1135037413930401964) (lf 10403094675)) (node (lf 1319071) (lf 13624713411) (lf 2089087) (lf 1319071)) (node (lf 8560118005452542083208) (lf 1695947) (lf 3449251) (lf 8560118005452542083208)) (node (lf 33538661720085) (lf 1794207) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 117108525703317) (lf 139100905971885) (lf 132507192090799) (lf 117108525703317)) (node (lf 106113677893785) (lf 1630279) (lf 3162371) (lf 106113677893785)) (node (lf 4094042157) (lf 14765695172) (lf 136349643374616) (lf 4094042157)) (node (lf 105015642742935) (lf 1892455) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 88520954912905) (lf 106115691405471) (lf 13577312605488242360368) (lf 88520954912905)) (node (lf 99517413499043) (lf 1044949476249747652) (lf 3211535) (lf 99517413499043)) (node (lf 7449468967) (lf 1794139) (lf 139650460008506) (lf 7449468967)) (node (lf 66524816023593) (lf 66528037642313) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 147339658756124) (lf 103916399648923) (lf 1071985919098699946) (lf 147339658756124)) (node (lf 12684861595) (lf 11806208975238511067168) (lf 876603) (lf 12684861595)) (node (lf 1384489) (lf 15906480331) (lf 3490145) (lf 1384489)) (node (lf 132504104607913) (lf 139103053766813) (lf 2031736) (lf 132504104607913))) (node (node (lf 801725406134829203) (lf 106115557187741) (lf 69826572574827) (lf 801725406134829203)) (node (lf 12819095703) (lf 1017924579749298371) (lf 17249067199) (lf 12819095703)) (node (lf 102816082665643) (lf 1958095) (lf 3187075) (lf 102816082665643)) (node (lf 99517816152213) (lf 1144037465285836958) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 954848893111279762) (lf 1564735) (lf 131407411994831) (lf 954848893111279762)) (node (lf 1008894837821505688) (lf 127007083520195) (lf 3227907) (lf 1008894837821505688)) (node (lf 11611234469) (lf 120960574849172) (lf 1376296) (lf 11611234469)) (node (lf 855784546461073558) (lf 131407277777063) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 828750302635262088) (lf 105015911309487) (lf 1859763) (lf 828750302635262088)) (node (lf 1368103) (lf 1044949476249747592) (lf 3326223) (lf 1368103)) (node (lf 12819226795) (lf 121510733373595) (lf 123158724870216) (lf 12819226795)) (node (lf 101717107974313) (lf 136904835915977) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 13691617436) (lf 855787295844221098) (lf 132507057873069) (lf 13691617436)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 141304224653501) (lf 14832378013)) (node (lf 97318121824393) (lf 15906480325) (lf 3342703) (lf 97318121824393)) (node (lf 12148170915) (lf 139103053717709) (lf 131956831289446) (lf 12148170915))) (node (node (lf 46732801187861) (lf 139100906021045) (lf 69826572574799) (lf 46732801187861)) (node (lf 53328528793625) (lf 112713432342723) (lf 141304359002337) (lf 53328528793625)) (node (lf 129205167038635) (lf 62128917192777) (lf 3383707) (lf 129205167038635)) (node (lf 846777897163571348) (lf 12986944727638820388896) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 10268893331) (lf 35738356211743) (lf 140203773452495) (lf 10268893331)) (node (lf 11476983971) (lf 13893165251) (lf 3482023) (lf 11476983971)) (node (lf 12685025453) (lf 66526963769429) (lf 128654940913716) (lf 12685025453)) (node (lf 35737953558569) (lf 1071984270166999206) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 120409073885339) (lf 140200551866527) (lf 206716307046456) (lf 120409073885339)) (node (lf 56628540203047) (lf 129207314784459) (lf 3309873) (lf 56628540203047)) (node (lf 16040583343) (lf 53332555817045) (lf 123159530176596) (lf 16040583343)) (node (lf 101717107875993) (lf 136904835670185) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1597587) (lf 106115288604825) (lf 131407546245323) (lf 1597587)) (node (lf 981871590655615122) (lf 9371810785588483047582) (lf 1024107) (lf 981871590655615122)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 3211591) (lf 127005875314855)) (node (lf 11215908654132681343016) (lf 53332555767837) (lf 139652607492186) (lf 11215908654132681343016))) (node (node (lf 13825851550) (lf 1548349) (lf 1135039063399416012) (lf 13825851550)) (node (lf 4228128799) (lf 4765294659) (lf 140754468700348) (lf 4228128799)) (node (lf 128105521160329) (lf 1712335) (lf 3375481) (lf 128105521160329)) (node (lf 12550824099) (lf 2089185) (lf 12550824099) (lf 12550824099))) (node (node (lf 117108525670547) (lf 139101174472885) (lf 132507192090855) (lf 117108525670547)) (node (lf 106113677910173) (lf 116561655931074) (lf 141304224555201) (lf 106113677910173)) (node (lf 837765199746654370) (lf 1531274456747122708) (lf 123155503644696) (lf 837765199746654370)) (node (lf 1396149973103861798) (lf 15772442819) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 12282224791) (lf 69823216672799) (lf 62129856716849) (lf 12282224791)) (node (lf 1315075283132653602) (lf 99135754527527676485861384) (lf 3244301) (lf 1315075283132653602)) (node (lf 8707709976289488486564) (lf 53332287234073) (lf 128655343566906) (lf 8707709976289488486564)) (node (lf 66524816023605) (lf 66528037642343) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 110512261243017) (lf 1531963) (lf 1071986469458690218) (lf 110512261243017)) (node (lf 1946378261) (lf 35738356162593) (lf 1040475) (lf 1946378261)) (node (lf 819750800968704162) (lf 14027432139) (lf 3391835) (lf 819750800968704162)) (node (lf 106114751766697) (lf 139103053766869) (lf 1884262) (lf 106114751766697))) (node (node (lf 12013707411) (lf 95509714830349899919622172) (lf 1135039063399170220) (lf 12013707411)) (node (lf 10671579287) (lf 15235326147) (lf 8523735103) (lf 10671579287)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 3473785) (lf 8560118009301034123400)) (node (lf 1387141674337476644) (lf 17114554575) (lf 1387141674337476644) (lf 1387141674337476644))) (node (node (lf 117110136316053) (lf 139100905971869) (lf 140203907735759) (lf 117110136316053)) (node (lf 123705863938201) (lf 56630151028807) (lf 3187075) (lf 123705863938201)) (node (lf 7315267629) (lf 14765695124) (lf 98967321215016) (lf 7315267629)) (node (lf 855785096552530086) (lf 1612349146718330918) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 6789122479188201341064) (lf 106115691372719) (lf 141303419363565) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 936859236700815496) (lf 3244303) (lf 99517413531813)) (node (lf 7449600047) (lf 1558296054712582170) (lf 1572928) (lf 7449600047)) (node (lf 66524816023577) (lf 66528037642281) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1417373) (lf 103916399583387) (lf 1941613) (lf 1417373)) (node (lf 14832345243) (lf 11806208974138999439392) (lf 745531) (lf 14832345243)) (node (lf 22542605918217) (lf 14027432133) (lf 3514795) (lf 22542605918217)) (node (lf 1080961229026328744) (lf 139103322218709) (lf 2064508) (lf 1080961229026328744))) (node (node (lf 1220629) (lf 139101174472891) (lf 69826572574823) (lf 1220629)) (node (lf 1302679) (lf 1613893) (lf 140754603065534) (lf 1302679)) (node (lf 129204361732267) (lf 62128917192783) (lf 3219847) (lf 129204361732267)) (node (lf 103916265447573) (lf 1585320401323098192) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1237015) (lf 35738356244535) (lf 131407411994799) (lf 1237015)) (node (lf 11208532131) (lf 13893181639) (lf 3350935) (lf 11208532131)) (node (lf 12684992683) (lf 1630359) (lf 131952670539816) (lf 12684992683)) (node (lf 1515577) (lf 128108608413863) (lf 1515577) (lf 1515577))) (node (node (lf 10404224882845128286226) (lf 105015911309471) (lf 1851570) (lf 10404224882845128286226)) (node (lf 56628540153895) (lf 1044949476249731208) (lf 3277083) (lf 56628540153895)) (node (lf 16040452267) (lf 14698504347) (lf 1638472) (lf 16040452267)) (node (lf 101717107974297) (lf 128108608430249) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 148439304618014) (lf 855787295844221082) (lf 139104127639757) (lf 148439304618014)) (node (lf 12684861589) (lf 9445602264933595545776) (lf 141304224522429) (lf 12684861589)) (node (lf 128104984289447) (lf 15906611405) (lf 3441009) (lf 128104984289447)) (node (lf 12148170899) (lf 139103053717661) (lf 131957099724906) (lf 12148170899))) (node (node (lf 86321931657363) (lf 139100906021037) (lf 69826572574767) (lf 86321931657363)) (node (lf 53330676293663) (lf 117111478853827) (lf 141304359002305) (lf 53330676293663)) (node (lf 102816082649251) (lf 114912858317001) (lf 3441023) (lf 102816082649251)) (node (lf 828761849185206420) (lf 1153045214430625952) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 10671562903) (lf 69823350956087) (lf 140203773452463) (lf 10671562903)) (node (lf 15235080355) (lf 15503777987) (lf 3547567) (lf 15235080355)) (node (lf 15906250925) (lf 53332287332377) (lf 1490998) (lf 15906250925)) (node (lf 66524816023607) (lf 1044962122311188646) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 102815008776339) (lf 140200551833775) (lf 206716306915384) (lf 102815008776339)) (node (lf 96218610196643) (lf 129206509461699) (lf 3391797) (lf 96218610196643)) (node (lf 8781505959783715651750) (lf 53332555817037) (lf 1736788) (lf 8781505959783715651750)) (node (lf 106115288703145) (lf 1117024664621465800) (lf 106115288703145) (lf 106115288703145))))) (node (node (node (node (lf 1597603) (lf 136902151184537) (lf 130307900137643) (lf 1597603)) (node (lf 981886983952629915) (lf 9371806279240076607646) (lf 1024091) (lf 981886983952629915)) (node (lf 127005338427555) (lf 1053962173398221003) (lf 3342663) (lf 127005338427555)) (node (lf 97318524526761) (lf 123709890978005) (lf 1835104) (lf 97318524526761))) (node (node (lf 1812111379) (lf 35738222026805) (lf 1135039063399415980) (lf 1812111379)) (node (lf 10805829783) (lf 5033730115) (lf 1153060608667254972) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 3408249) (lf 6789194545579406164104)) (node (lf 12550824083) (lf 1794255) (lf 12550824083) (lf 12550824083))) (node (node (lf 117110136283283) (lf 139101174472877) (lf 140203907735787) (lf 117110136283283)) (node (lf 106113677910169) (lf 116561924366530) (lf 9482770506747171569856) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 1531272257522401300) (lf 1245208) (lf 1053937981860438178)) (node (lf 1396149973103861782) (lf 15772442787) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 819742003801809042) (lf 106115691405495) (lf 13577312605488510992464) (lf 819742003801809042)) (node (lf 95119098552483) (lf 128106595147973) (lf 3260685) (lf 95119098552483)) (node (lf 3288719399) (lf 66526963769369) (lf 131953878499386) (lf 3288719399)) (node (lf 66524279119913) (lf 62129454243913) (lf 66524279119913) (lf 66524279119913)))) (node (node (node (lf 11275534473) (lf 105016045559979) (lf 1071986469458493610) (lf 11275534473)) (node (lf 10805813403) (lf 11806208975238779568176) (lf 1040443) (lf 10805813403)) (node (lf 1035923583082487970) (lf 13758980293) (lf 3318163) (lf 1035923583082487970)) (node (lf 132503030833321) (lf 121510733455517) (lf 1917034) (lf 132503030833321))) (node (node (lf 10403111059) (lf 106115557187765) (lf 1957999) (lf 10403111059)) (node (lf 12819095707) (lf 13624729795) (lf 210015244632126) (lf 12819095707)) (node (lf 8560118009301034107016) (lf 1695943) (lf 3506553) (lf 8560118009301034107016)) (node (lf 1387141674337476628) (lf 2089167) (lf 1387141674337476628) (lf 1387141674337476628))) (node (node (lf 117110136348821) (lf 7084401006900703232156) (lf 140203907735727) (lf 117110136348821)) (node (lf 123708011454617) (lf 1468216364308684866) (lf 3195139) (lf 123708011454617)) (node (lf 4094009381) (lf 14295793812) (lf 100066832859176) (lf 4094009381)) (node (lf 855785096552530070) (lf 1612345848116068390) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 828746454143238280) (lf 106115691372703) (lf 132507192074449) (lf 828746454143238280)) (node (lf 94569275629730) (lf 8560226109437932765320) (lf 3260687) (lf 94569275629730)) (node (lf 12819243183) (lf 14832853195) (lf 131954281152576) (lf 12819243183)) (node (lf 66524279021593) (lf 62129453998121) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 1679517) (lf 105015911276699) (lf 139104396091627) (lf 1679517)) (node (lf 10805813397) (lf 141300197744825) (lf 2072701) (lf 10805813397)) (node (lf 89464347826477860678582308) (lf 15906513101) (lf 3457383) (lf 89464347826477860678582308)) (node (lf 12282405043) (lf 139103322218701) (lf 2080894) (lf 12282405043))) (node (node (lf 46732801122323) (lf 103916399665325) (lf 62129856897103) (lf 46732801122323)) (node (lf 1564831) (lf 46734412128323) (lf 141304359002361) (lf 1564831)) (node (lf 102815948431523) (lf 53331750395977) (lf 3416479) (lf 102815948431523)) (node (lf 103915996881045) (lf 1585320401323098144) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 30238650343447) (lf 69823350956091) (lf 140203773485263) (lf 30238650343447)) (node (lf 11476967587) (lf 127007486189767) (lf 3416479) (lf 11476967587)) (node (lf 15906218155) (lf 1622166) (lf 100067638165556) (lf 15906218155)) (node (lf 35737953558581) (lf 131407143297191) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 102815008792731) (lf 140200551866551) (lf 2039929) (lf 102815008792731)) (node (lf 56628003266595) (lf 129206509478091) (lf 3178789) (lf 56628003266595)) (node (lf 12819226791) (lf 120960977551514) (lf 128656283091016) (lf 12819226791)) (node (lf 106115288719529) (lf 136905372803273) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1433759) (lf 855787295844155546) (lf 139104127639725) (lf 1433759)) (node (lf 14832345237) (lf 9445602264933595545760) (lf 139104127525053) (lf 14832345237)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 3457393) (lf 128105521160359)) (node (lf 12550856883) (lf 8265136760400524181660) (lf 138554169589866) (lf 12550856883))) (node (node (lf 99516071190675) (lf 139100906021021) (lf 69826438324327) (lf 99516071190675)) (node (lf 53328528777241) (lf 117111747289283) (lf 141304358904001) (lf 53328528777241)) (node (lf 129204361715875) (lf 123709085556937) (lf 92369177608216) (lf 129204361715875)) (node (lf 846776247694688404) (lf 15772475619) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 12282175639) (lf 69823350956079) (lf 9372026984762365821102) (lf 12282175639)) (node (lf 29139809902627) (lf 15503843527) (lf 3227913) (lf 29139809902627)) (node (lf 12684992677) (lf 66526426865737) (lf 128655075131446) (lf 12684992677)) (node (lf 66524279136297) (lf 1071984270166769830) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 120409073901723) (lf 140200551833759) (lf 1693419987324829752) (lf 120409073901723)) (node (lf 127004935774371) (lf 129207314800843) (lf 3359031) (lf 127004935774371)) (node (lf 62126769446959) (lf 51133398294605) (lf 136353669906516) (lf 62126769446959)) (node (lf 106115288703129) (lf 1117024664621465768) (lf 106115288703129) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def p2176902 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c2c683e50b21 0x169e026834e8b4b 0x11ea2d4c10507b9 0xaac20545ab87ca) (w 0x13ac00e45ad855a 0x16a623985a88b5f 0x16c60cc822f0439 0x16ce20f841d0035)) (q (w 0x149427fc53b09fd 0xf1c00445b5838a 0xc0420845b7878a 0x132c00045b9878a) (w 0x4c26884e28997 0x92271c4eb09a3 0x6a22bc45908ae 0x103420981630626))) (q (q (w 0x16ee0d3800889d7 0x8f400d45bd834a 0x16ca2e0c23f0b7f 0xe4400d45c3847e) (w 0x171e1df84748b8b 0x8722e4c3ad0049 0x148428b45cb816e 0x173629b85268a2f)) (q (w 0x173e13d82790049 0x12822e8c133043d 0x5ec01245d38626 0xc442e943318662) (w 0x906120801a8ba7 0xd5a2e6c5cd09f9 0x12f425045d585b2 0x14a4295851c8baf)))) (q (q (q (w 0x14e629d85388a57 0x6a29dc5370a15 0x149c23e45d9848e 0x142e28584d789ae) (w 0x135e0d684d709f9 0x12822edc1930545 0xafc1a545dd8736 0x136e26d84f88bbf)) (q (w 0x87227cc19f039d 0x922f0c19f046a 0x2dc14245e3875e 0x179e26c85288bcb) (w 0x6a2f4c2c10695 0x14dc27e45eb8846 0x136626c851089fb 0xf622f6c1770049))) (q (q (w 0x4141ed45ef85b2 0x13e613384f88be3 0x12922f5c4210bd5 0x11cc20645f3848a) (w 0x17de19d83b88beb 0x135600e84d509e5 0x13ce0cc822f0371 0x176a2fcc4210035)) (q (w 0x92c2fc45db83fa 0xefc1ec45f9849a 0x6ec04f85b28bf7 0x149a2fec4a50946) (w 0x148428445ff8a76 0x180607e812a8a13 0x6ea301c18d025d 0x33c0384605848a))))) (q (q (q (q (w 0xe4c2e24607840a 0x182612484a48b8b 0x16442ba83ef0aa5 0x182e18c82c687df) (w 0x17622e9c5d30605 0xc403345d98492 0x128c1ce85ea8063 0x10842ee460d894a)) (q (w 0x1776261860d0bb2 0x183e155830f058d 0xd12265c4cd0995 0x7a423e44cd8072) (w 0x138627080128c23 0x133a271c4e30039 0x137428144cf8a6a 0x140e1e4847489bb))) (q (q (w 0x128a29ac4b90941 0x4241f046138972 0x185606183b68213 0xedc26cc4d90a51) (w 0x14a60f680c308fa 0xac615882ad05dd 0xd12177c05f00e1 0xcec1da450b8a16)) (q (w 0x3d41e6435986b2 0x186601c81b08c2f 0x11e226cc4d908f1 0x134105461b86b6) (w 0xd9c29442098412 0xcec1b183b48a53 0xd8c1f584d90c3b 0x187e0cc821c89b3)))) (q (q (q (w 0x72289c5150a25 0x17fc1a144ed89da 0x148428f451588f2 0x6a60d484748a3f) (w 0xa4a290c5bd08e9 0x1024111446588ca 0xc1615583048813 0x92274c53309d1)) (q (w 0x12442c045338762 0x9f401246218b1e 0x18961d486208c47 0x158a313c3af0a65) (w 0xea42c08629892a 0x76c12a81c48c57 0x6e404e805283b7 0xdec294462d837a))) (q (q (w 0xe5c1cc801a8a53 0xe741cd801a8c5f 0x18ce2e681ac8c63 0xa06141801f0501) (w 0xa0e00b80150851 0x109a31ac1050399 0x13aa212c4250032 0x109e111821b0126)) (q (w 0x4ba275c2fd0565 0xccc01246378022 0x18ee0a1821a8c73 0x86a31ec1410435) (w 0x133c00045f58bea 0x1f603e8008899f 0x5ae0b6816b0389 0x720b6c157028d)))))) (q (q (q (q (q (w 0x4ec10d44e989d2 0x106420d801a8c7f 0x106e09d801a8833 0x112c224c4490049) (w 0x1906058821c8897 0x1ca203c40706ed 0xcf41764643801a 0x191617f8410867b)) (q (w 0xc12038c00d00e1 0x134c0004305861e 0x134e27380128003 0x72009c4e50025) (w 0x13c400e44e589de 0x139e29b850c803b 0x226fc52309bd 0x146426940018a46))) (q (q (w 0x139628c84e489a7 0x178200ec50f0039 0x68c00444ef84ce 0x102c0ab841289e3) (w 0x143e18082b28a1b 0x6f40dd815f01dd 0x102c286842c82bf 0x151a0dec2ab057e)) (q (w 0xdda28cc58706ce 0x66c07745238106 0x6e229bc1bb0382 0x17860cd847501b2) (w 0xf62323c3ed0b25 0xaf417646498782 0x152c1b285788c97 0xd9c2a145798b16)))) (q (q (q (w 0xda42a243678ae6 0xd9e2bc836706c6 0x11d21b4c3c508e9 0x222a1c3c70336) (w 0x15e61e185458782 0x1936197832b0565 0x193e24484850ac9 0x1436209850d0289)) (q (w 0x102a328c0230656 0x106420646538832 0x41c1f044198286 0x13c12181ba820f) (w 0xce419a84e28cab 0xbca05dc0bb0caf 0x103a32cc325065e 0x7642a7465b826a))) (q (q (w 0x79c2ab454d8a9a 0x15b20efc54d03be 0x9242d941e784ae 0x95e25084a50493) (w 0x128a103c2070901 0xe741cd85b30bb2 0xcec2bb448184ae 0x38c0d6454d8b3a)) (q (w 0x153e02f81ce81c7 0xcde1be83370769 0x128c252839d0b65 0x13361ae84cc86fb) (w 0x155e1c2838309a1 0x128a32ec32b0609 0x122c2c7465f8b66 0x198e24785968cc3))))) (q (q (q (q (w 0x11f2113c2270ad9 0xadc1a1466586b6 0xde01b850a856f 0x13842ab82b70002) (w 0x14ec27484ed0b5e 0x61ad847d0a4e 0x92276c2d10011 0xe9c01242df85be)) (q (w 0x199e02f85d48aaf 0x92278c1a109e1 0x36c0a2466984da 0x15d4333858c81b7) (w 0x155a333c5470aba 0x16cc254466b8756 0x24401580508cdb 0x19c605883768cdf))) (q (q (w 0x11d2339c2bd0011 0x19de0d08675878e 0x2233cc3390769 0x9b416f467b85ba) (w 0xaa417382c284db 0xc8e191834085bf 0x19f62c884350b19 0xc2e19c830b08cd)) (q (w 0xb0a009c4df0025 0x19fe15584df861e 0x22334c26f0cd1 0x91c317468180c6) (w 0xd32317c2570cbe 0xe643174683872a 0xb54012425784ae 0x6be2e681ae8c5f)))) (q (q (q (w 0xd861b080390c22 0x13ca286c4730a19 0x2ac06845cd83fe 0x60c1f6846a8157) (w 0x8840b9816c81a3 0x14ac23d416d8c3e 0x55411143ed88ce 0x55c110452b843a)) (q (w 0x1a1603d83768c23 0x1282266c37b0999 0x8fc318801b0636 0x93400d4687847a) (w 0x5421546898496 0x1340dd442b802e 0x1a3619583768d17 0xbd2347c4530a19))) (q (q (w 0x4ba17ac2f10646 0x2cc03643238326 0x1a4e0a0840c8d23 0x147c235828d0775) (w 0x1a5629785130a5a 0x86a1b0c1e906c1 0x8d410d4697845e 0x134e26985008d33)) (q (w 0x15e1328057038d 0x88a005c0130015 0x52414740138282 0x38a0d6c229035a) (w 0x8ec0df40e38452 0x5a40b3828e84cb 0x43e0bb810e82cf 0x5a60fc805f09f1))))))) (q (q (q (q (q (q (w 0x74a0fcc3330815 0x1154349406580ca 0x17fc1a344f9877e 0x95e2628256868f) (w 0xf82280c4bb0941 0x80c07745ff877e 0x11ea101c1bb037e 0x1292349c1d90c66)) (q (w 0x10a234dc2450136 0x54c0a2469d863a 0x24e04980828d3f 0x138a350c31b0585) (w 0xe141db46a38302 0x75c0e246a58182 0x1aa61f8842c8d4f 0xabc1ec83e1021a))) (q (q (w 0x65c0cc850d0626 0x6741df819b0012 0x66c0ce80088d57 0x1abe13884b48d5b) (w 0x1292358c10307b5 0x17aa359c5b3049a 0x8fe25284a1047e 0x1ad618e80a10035)) (q (w 0x5ec143802108bd 0x146e26a851a8d6f 0x8e611b82390035 0x104235cc1990372) (w 0x43c0e746bb8286 0x16b426f410f83a2 0x8ec0cc821a89bf 0x1afe026834c8d7b)))) (q (q (q (w 0x1b06131843d095d 0xb0a361c2ad0d41 0x2041bb46c5855a 0x1b2615682c68d8f) (w 0x1292365c0810441 0x7dc31a46cd8976 0x1a8e0bf86a28d9f 0x142368c4170941)) (q (w 0x10ec1f646d3800a 0x146c22143ed866a 0x35606a862c8887 0x35228dc4bd0be5) (w 0x1340df40d58006 0x1b5e0a1840c8dab 0x3ba36cc23b0951 0x97435346db81ae))) (q (q (w 0x14600180508dbb 0x36a34fc0d70d3d 0xf1c35d40db82e2 0x41e1e181068d77) (w 0x38a328c3330ca1 0xab40de40e383c6 0x78e0bc8024837b 0x188a36fc00d025d)) (q (w 0x2cc198462384fe 0xbcc18a82c68663 0x116425a46e185e2 0x40608081cc8dc7) (w 0x9207fc0ff0255 0x74a372c17b016e 0xbf40a346e780c6 0x8ec2fe46e9800e))))) (q (q (q (q (w 0x1ace35984a08bfb 0xe441c986890cbd 0x1bae35985810cbf 0x5cc0a246ed892a) (w 0x102c20783c70ddf 0x128c11d85628de3 0x5d40a246f38dda 0x158a0a2c4110816)) (q (w 0x14a42a346ed8dda 0x15f42c9856d0b02 0x3bc10181fd0402 0x8842c381bf0286) (w 0xe6437681990bfa 0x107c04a809f073a 0x197c379849f0b66 0x12342c142038d66))) (q (q (w 0x121c2c243998906 0x12ba1ccc3990b46 0x5e4086449f84ba 0x14a605b8640821b) (w 0xf6a2c1c02900cd 0xcc60e883dd0662 0x188a1edc5b30819 0x14da2c2c4b5075e)) (q (w 0x70229bc04903fe 0xd422d1c16302c2 0x6fa2fec31b063a 0x7ec2a7464182c2) (w 0xe3c1c5801a8a9f 0xe3e20b840e8717 0x6a0fdc1fb05dd 0x1632177c13b00f6)))) (q (q (q (w 0xd321f4c55307d2 0x86437746ed8082 0x8fe25c823e8ddf 0x6a379c23d0c61) (w 0x212119c2330462 0x9237ac221015e 0x1304240413f827e 0x17cc0b0869c8def)) (q (w 0x12841cd86888d3b 0x18342fc86f98946 0x2ae05583bc8bf3 0x18fa1dec3950d99) (w 0x90c120463f847a 0x186c1d185868483 0x1bee08281d08d9b 0x9237ec0490375))) (q (q (w 0x65222dc45b08ba 0x54077415982b2 0x4020cac62d00a6 0x14a080c19703e6) (w 0x7cc37d462d813e 0x7cc31a46fb832e 0xccc3724635832e 0x1bfe0b784708dcb)) (q (w 0x7dc1f883310d9d 0x193418341f7820a 0x1b3e133821c8c9b 0x9b2380c2dd07c1) (w 0x9d4012426d84de 0x9fc032426f84e6 0x9fe380800880cb 0x194373845b0af2)))))) (q (q (q (q (q (w 0x116e0c5812680cb 0x16a61fa82d30b51 0x16141d7845d0a65 0x9408586e68b0b) (w 0xd5408341a38346 0x19608581d300ca 0x19423981a104fd 0xec41d781a30216)) (q (w 0x161425984b10a66 0x12e42fc4065875e 0x304061800a820f 0x68607681c08017) (w 0x3fa0d1c3190481 0x90437e40ff81d2 0xc141bb427f8036 0x66413243058d1a))) (q (q (w 0x92c21184a284cb 0x6c17d865286ab 0x16162e084a88a67 0x6e40df820100a5) (w 0x128411a84c88bf3 0xf0c23a46538952 0x120c24285a08dcf 0x163c21f858c890b)) (q (w 0x121624285948dfb 0x11ea381c1ff0d15 0x7c40dc41df83be 0x11e2383c2410e0b) (w 0x2440414347868e 0x1c2633185628107 0x2dc00b80030a45 0x148e00382c70c1e)))) (q (q (q (w 0x1c2e0bd81730819 0x1212386c6610b2d 0x8441bb470f8d76 0x1bf425747118952) (w 0x1c3a37ec5250a72 0x2dc01282790e22 0x148e29183a70c1e 0xc18280830699)) (q (w 0x1c2a291c01f0a46 0x148e291870f878e 0x92388c1830ad9 0x148e1d380b70a46) (w 0x2dc01282790909 0x8442548713874e 0x1c3c2918211860a 0x148e1d380b7004a))) (q (q (w 0xb1617382a90589 0x1c3e17483150591 0x167a38ac35b0b0d 0x15a632785690926) (w 0x167e00482ad08e9 0x1282041c02b0105 0x124c2d0464f8966 0x122c2b2456b8ad6)) (q (w 0x1c222b2c56b091e 0x12a22b5c5690c9e 0x65c30240938126 0x20410b859e8b43) (w 0x85e307852306ee 0x204004456b8ad6 0x592327c3770b3f 0x20c1a640f181e2))))) (q (q (q (q (w 0x15ac18280af0e2f 0x15ae0238008860b 0x7642ae4719869a 0xa400441d98ab2) (w 0xd5a38ec3570e37 0x844182471f8cf6 0xd3401483568423 0x9419586c6860b)) (q (w 0x5ec32d86f08e43 0x1b2400c86f08e47 0x1c8c01286510666 0x151a307c60f016e) (w 0xc120f0c55d03c2 0x16b426f800905ce 0x844307817b0e46 0x1c5c34643058a46))) (q (q (w 0x84430780b7004a 0x22182c3050a46 0xdda26fc17b0b5a 0x118210cc40f0432) (w 0x8621f9c3f707e6 0x85c18243f78dca 0x183e0ee847a842f 0x1bb41a6858306ad)) (q (w 0x137c10c867f05ce 0x844291817b04e6 0x86610b80b7060a 0x148c339867f07ed) (w 0xc1410c87210422 0x6fa108c217016e 0x1a240d442178472 0x12cc1d686230946)))) (q (q (q (w 0x164a0d4c007000a 0x94c2cb86fd0d9a 0x15f40bd817707c2 0x6a405b855707c6) (w 0xa0426082068433 0xd5c23a81c90062 0x15a405b81a90432 0xc64162860b0d92)) (q (w 0x8c14341a98422 0x81e01980088393 0x15a210cc17b0dfd 0x6a610881a9071a) (w 0x1c2211cc2410375 0x1c8c01242818752 0x84405b836f074e 0x12242b141a98352))) (q (q (w 0x941e38644858b 0x65c38342e78272 0x72601081c8860b 0x6e40e0819d00a5) (w 0x104417f8460875b 0xfde385813b081a 0x85a230c60b0421 0x167c11042178332)) (q (w 0x85c0a980eb0913 0x179413a85568983 0x6a4263821909bf 0xea4230838d070e) (w 0x84418c82c305d2 0x4ec17380f08433 0x66426040f18e1a 0x9ac118819101e2)))))))) (q (q (q (q (q (q (q (w 0x6a418c821904d2 0x11841d4838b0692 0x13e424240f18422 0xefc290419189be) (w 0x3c40c883fe8433 0x6a423083a9071a 0x9a42ab40f18422 0x6a4078826b0323)) (q (w 0xb9e1fc82c281e3 0x137c0bd836f0cb5 0xba61c684850716 0xfdc1e384730911) (w 0x8c41c684850276 0xb0c1fa82e90716 0xc6407882e70352 0x3c610884610752))) (q (q (w 0x8c613c827b0b91 0x121438584490b59 0x3c411882ad016e 0x8c438642e78352) (w 0x10421c3c1a905d3 0x17141c383f78276 0xaac0d4821105ce 0x6a2173c0f1055a)) (q (w 0x132425143878e26 0x6442e2823d0712 0x6a405b83870752 0x18e20c8c21105ce) (w 0xab438585ad016e 0x3c6078819105cf 0x5be0b9816f02c9 0x6a4163838d0e25)))) (q (q (q (w 0xfca0c8c2110632 0xdbc207817b0666 0xb0c1c5813b0462 0xc6407881a9058e) (w 0xba2078c1910422 0x3c60d480f105ce 0x5ee2cd843f0b39 0x5ec21a84330b31)) (q (w 0x157412a856c82f7 0x79c2b141918ac6 0x152c1ae857e8353 0x20a0f3c5190b16) (w 0x123c2b140838162 0x11602280088423 0x74a016c02d0011 0x11400d40db81b6))) (q (q (w 0xf1c09f840c808b 0xce0308032827f 0x6e2030c19b0dcd 0x116432d423181da) (w 0x102c0ba841084ab 0xb9e105815e82eb 0x163a0d7c1af08f5 0x1c442a942e98926)) (q (w 0x47608e829a870f 0x536235814d08cd 0x7ce0cb81f30371 0x4d609a818902c9) (w 0xd320c4c2ff03f1 0xbc00443f38096 0x3d607a81da805f 0x7320edc5430ad5))))) (q (q (q (q (w 0x5d4012410b8216 0x11261d48484887f 0x1c32230c1430445 0x3f40be44898752) (w 0x11860d284608927 0x8561bb82150821 0x1c82260c5bd0439 0x6c04e80090066)) (q (w 0x16ec111813b0282 0xce10a837508c2 0x131e1ba85bb0439 0x102226fc1a50c75) (w 0x1026327847306ea 0xdd635d837508c1 0x12240788281098e 0xa0424483750c9e))) (q (q (w 0xc3c019446181e2 0xdd42308409042a 0xce244828101e2 0x8562ae86170aa5) (w 0x6263388189087d 0xc3e192833308e1 0x15ca109c21308e9 0x624242437586be)) (q (w 0xea401982ab055a 0x12a415f85be8813 0xab410984a8857f 0xcc15583770812) (w 0x15c41b1857a8427 0xddc3388092887f 0xaac00282130812 0x10cc2c840338066)))) (q (q (q (w 0x84e24185948127 0x4dc11142ab8b2e 0x16ec2954137834a 0xb1c1b8838b026e) (w 0xcc07882810632 0xdbc0ba866a826f 0x4de09b82ad0066 0x8f42e841758892)) (q (w 0x5d42e2866b0aca 0xea4078803306e2 0x8cc10f4033826e 0x10fc1ad837481e3) (w 0x5d60ff827e826f 0x1b2a0ffc2d10565 0x67c3674223834e 0x614235427f8466))) (q (q (w 0x16242a68466830b 0x11c1a842818b3a 0x7ac0f6853e858f 0x73e33481ce83d7) (w 0xc7a18cc1530db5 0xf14287431f85f6 0x16c4177821a86eb 0x12a2177c2410332)) (q (w 0x105c254438b8d12 0x10400444098b82 0x10fe027834c8867 0x7fe1e2830103fd) (w 0x9a6134826b0049 0x11261d581410049 0x33e10280cf0545 0x39e073813902c9)))))) (q (q (q (q (q (w 0x8dc07681990371 0xb16162859482cb 0x4ec1fb84730441 0x17141b78371047a) (w 0x241e2853286df 0xc7c36386bb08de 0x102400b801905f6 0x84420b803306de)) (q (w 0x49a109c6610426 0x86a1b8c1fd01da 0x5cc10e41338266 0x10260d2822082e7) (w 0x129c15180cb0bd5 0x84c2cb44618986 0x25c04c81ba8427 0x3f607e845a88cf))) (q (q (w 0x169c35f81a30e05 0x68c15e86ac8347 0x13ec0c241a38b4e 0x1aca00ec01d0cae) (w 0xcfc18f41858cbe 0xe2435986890936 0x1240668642863f 0xc7c25440cd8402)) (q (w 0xc7e1c485b30066 0x4d418280e70221 0x1264076818d06e2 0x61412283910b8a) (w 0x1240658072826b 0x3409a84a90b66 0xeb2039c1fd048a 0xe342e2839301da)))) (q (q (q (w 0xc7a09ac1fd048a 0x3360c284c9019a 0xc161c885c10945 0x1292111c13b0445) (w 0x16cc1c9831f8b86 0xffc03980cc8713 0x1ce155821307fa 0x158c1c483050ca5)) (q (w 0x842066c4c9091e 0xcc0ff80090446 0x176420f818d01ce 0x158a019c3910b8a) (w 0x334019848f0ca6 0xffc1fe82ab0746 0x101c07841ff8426 0x123c129856300f6))) (q (q (w 0x88e2d9841d095e 0x179c23d81fb03b1 0x16cc06582230a7a 0x1cc066803303fe) (w 0x164421a83e3001a 0xaac2c983a30b1a 0xce10983ff07fa 0x123c12982ef0ac5)) (q (w 0x4d4254841d095e 0x1ce0c284c9048a 0x740a581490d25 0x9fc2ae80570d82) (w 0x11a414481e900f6 0xfb4108808b082a 0x7fc20a841d0b66 0x1cc2ac81e9019a))))) (q (q (q (q (w 0x149428f853909fe 0x14642a384790a5a 0x10d408983e30066 0xe8c2c3858d0b22) (w 0x84c1ff82ab0b26 0x2200ec5970cc2 0x16c0044033807e 0xf14180818880af)) (q (w 0x761d4801c80e7 0xa6a045c2e90ac5 0x7f411c40cd831a 0x7f407481c08227) (w 0x52607681f2826b 0x52e2ac81e50ad9 0x15bc2b080f50aa9 0x1a0408740f58b36))) (q (q (w 0x62618e842c830b 0x796015809100a5 0x12ba0fdc3130851 0x16ba0ffc25f0882) (w 0x59c1e64213886e 0x3dc1e641678872 0x2f41db40f78872 0x8e610286de8447)) (q (w 0x1ba212fc1630d69 0x7c42d0427f8046 0xba61e384188557 0x42214cc2990d35) (w 0x6341b841098786 0x5b60cc816c85df 0x90e12180150a6d 0xd121b8c03b0689)))) (q (q (q (w 0x1b8a01dc03b070a 0xc14250434584e2 0x12bc146846a860b 0xeb605e83b8851b) (w 0x1474288828d0771 0x2fc1db428d8a7a 0x5fc14940bf870a 0x120c2cb417f84b2)) (q (w 0xf3629482848527 0x1a12039c36f00e5 0xc0403985b30932 0x11d40d281a70012) (w 0x170417d86c680e7 0xe2418241a7893a 0x882039c073060b 0x2040d383a70892))) (q (q (w 0x1cc18284730b6e 0xc6c16440738b2a 0x1c3414980728103 0xbc415686e080e7) (w 0x1ce0398708834f 0x159a072c4f701c9 0xc541a040f581ea 0x19d2149c2f305e2)) (q (w 0x5cc1104305834a 0x1ce1d4807282e7 0xdbe196832907b1 0xe261ee81e307b1) (w 0x24e2c780930b2d 0xf741ec817908bd 0xcb4194810882f3 0xcbc19983d88213))))))) (q (q (q (q (q (q (w 0xcce22a84128653 0xe220cac19502bd 0x1ac21c4c36f055e 0x1b0c20943ed88aa) (w 0x1041a743fd8cfe 0x11cc15940418012 0x10661e08474880f 0x88221bc0c30a8d)) (q (w 0x66410b823702a6 0x8de0238578842f 0xf7a220c0c10521 0x1b9c2a243df8206) (w 0xfac2ba444988ea 0x116e34384a487d7 0x9409e85cf0435 0x2f4351413d834a))) (q (q (w 0x63c076812e834b 0x11be25e8480831f 0x1902238c2d30565 0x4ca241c38b0d12) (w 0x814038413384f2 0xfa61f4847a80e3 0x9421efc3f507bd 0x8cc12081630132)) (q (w 0x15b204cc29d0542 0x1c542be423383ba 0xa861f5859284a3 0x191c2a943eb8b22) (w 0xae427144858b22 0x51e0a981468937 0x7be2a881ef0a81 0x1ae402781610035)))) (q (q (q (w 0x1a22253c1990376 0x68400d4397872e 0x32c18a84c78482 0x3432182f305e2) (w 0x17b414d44f7840a 0x8c00f818b025a 0xa6c0e5811089f3 0x4b20e5c4f9025a)) (q (w 0x6a096c1030316 0xc54066c241019a 0xb4c02482f305e2 0x2cc06380090c86) (w 0x81400680ff00b2 0x69c2f7405987ea 0x13dc179804d064e 0x4b402c802505ae))) (q (q (w 0x166102800d07ea 0x90400d818d0395 0x1b8207fc71b0576 0x3a4300802505aa) (w 0xb44178412d800e 0x1a4096871b01fe 0x814006804d0092 0x16c27640ff80b2)) (q (w 0x13dc0c5823901d2 0x17407f84f70c5e 0x66c12285f881ff 0xebc1cc412d81d2) (w 0x69e07480fd004a 0x81402480690199 0x190c06584c6819b 0xb120e5c205019a))))) (q (q (q (q (w 0x72c00b80850b62 0x16402e805b003a 0x5d20e5c0ff07f6 0x9c417783b3067e) (w 0xbb419280250bda 0x740068473055a 0x17402c80ff07f6 0xc84183423985a2)) (q (w 0xb1638782b3061a 0x81402480cb0c85 0xbbc0b7811085af 0xaec120801b01da) (w 0xb4411c82c505da 0xfec00e800d000e 0x17c0d1805901fe 0x69c004416f85ae))) (q (q (w 0x814006842502de 0x17402d801d07f2 0x72c07f83fb00b2 0x69e13885e282df) (w 0x6c00482bb0679 0x664110813b0286 0x9414382d5045e 0xb4411c82b284e3)) (q (w 0x6c00482bb05f2 0x5dc09382ef01d2 0x340d382710316 0xb5c042805f040a) (w 0x16407f83fb003a 0x72c0b7805d00b6 0xe9418e839e824f 0x91425e851b0946)))) (q (q (q (w 0xbbc15d801a82df 0x8c192811105da 0x62c26280ce8223 0x3408880250766) (w 0x5bc122805d00be 0x16c096800905a2 0x740d182d7024e 0x7602c80ff07f6)) (q (w 0x16607480fd0049 0x164276801d06ad 0x34102806f007e 0x16600e8071018e) (w 0x15f42c3835b068d 0xfec17682b50b26 0x1964197832507c6 0x13401a860700b2))) (q (q (w 0x74006820500de 0x1661608352803b 0xb0a02dc25f0df1 0x19c1a680050736) (w 0x6a02ec0b50b06 0x2d4018406f8462 0x1c612e855c8063 0xd5a07ec5c10981)) (q (w 0x12342c0405d80ba 0x652088c59701ff 0x1602014c15f0052 0x7f40b241278752) (w 0x43608683dc82bf 0x165a0b2c1970061 0x12442c7416f891a 0x6560ee866482ef)))))) (q (q (q (q (q (w 0x12ec28083970945 0x30c1b283ba8347 0x72e1a28626834f 0x66411d86f50d79) (w 0x8c602785b2840b 0x9211cc0230509 0xebc1d882d907be 0x17c42f783ee84e3)) (q (w 0xb1618d83508577 0x3142d984c70312 0x10b216bc1fd0b46 0x168c0c4c189058a) (w 0x1432176c3f103fa 0x187c0ce800905fa 0xa64302808f026a 0x114c17685b30492))) (q (q (w 0xfc416b81fd004a 0xf8416f8350811f 0x168c1df841d0c62 0x168c22a81030312) (w 0xa1a0c4c3f103fa 0x129c091829b015e 0x18c415581c10146 0x11bc2d98249083a)) (q (w 0x168c0c4808f05da 0x2bc14d408f83fa 0x78c06281898146 0xff41ee84530232) (w 0x1a7c1a882bd0552 0x4d4253819d0012 0x107431886050382 0x168c1df85b30492)))) (q (q (q (w 0x1aaa0f1c08f03fa 0x168c089842d088a 0x97c162424983fa 0x44e0fe81bb0226) (w 0xfb40f185fd0491 0x4aa047c3bf011e 0xacc23883d70022 0xfb400c83130d56)) (q (w 0x44301412b877e 0x78e18d82bd0036 0xb4c238840507b1 0x6c0c6812f0022) (w 0x7f400481e30256 0x16cc0268047077e 0x23c0d9819b009e 0x32405b829a8257))) (q (q (w 0x2a404c40c98742 0x3241a540998546 0xdd420382fd004a 0xbbc08183d50012) (w 0x16cc00d8011031a 0x7f4047804f009a 0x9041fa819d0336 0x11cc1d4864c8153)) (q (w 0xa7426280d28193 0x92601081c90536 0x3241248489060d 0x4417783d5080e) (w 0x24263818d009a 0x2a421282830852 0x6640cd81fd0482 0xfd41f8819d032e))))) (q (q (q (q (w 0x32633d82b28153 0x6740cd84730012 0x2a605482498626 0xf4c026801105dd) (w 0x109435481bd011e 0xfd418d82c307e2 0x23e118808e837b 0xa0c263804d00b9)) (q (w 0xc6c16f81bd011e 0x7f41f883f50152 0x1340f1408f832e 0xa0c21484c702c2) (w 0xc1a054c1fd0636 0xf641b7845f0752 0x4408182d308e2 0x10a40c6812f0252))) (q (q (w 0x10a42638161009a 0x177405482830492 0x66c239800903fa 0x2a6047812b033a) (w 0xf641c4846d0131 0x63c00882d308e2 0x904263801b009a 0x66c239800903fa)) (q (w 0x10940c9842b033a 0x266054808f0256 0xd4402681b30c6d 0x264189831d08e2) (w 0x240fe84250326 0x4ac0ce819b08e6 0x78a04cc0a9011e 0x10ac263804d0366)))) (q (q (q (w 0x4ac05480990636 0x66c0ce808f0012 0x904037408f83fa 0x106204cc1fd0caa) (w 0x11c0748009011e 0x23c0fe81bb0372 0x40e33486348153 0xc8a094c5c70849)) (q (w 0x6dc008812907e2 0xf042388113009a 0xc6c18981fd0012 0x1b9c054808f0132) (w 0x26418d831d058e 0xf040644011811e 0x9140dc80e90012 0xc4c18e82c70022))) (q (q (w 0x7f404780990636 0x941c4868e8023 0x4640c4408f877e 0x19ec04783dd018a) (w 0x4d40cc819d0012 0x9140fe81c10376 0x2a61df83ed0b66 0x2dc14d811b0525)) (q (w 0x8420282b30592 0x19ec04783d907ba 0x7f40cd81990012 0x131426182450022) (w 0x10c1df83ed083a 0x16cc24c80a9012e 0x1c2204bc3bf08ea 0x4430281e502da))))))))) (q (q (q (q (q (q (q (q (w 0x9140fe85e1097a 0x19ec19481788153 0x17840548473033a 0x12f412281fd012e) (w 0x18c22440978986 0x6e2054c1970df6 0x29c14d812302ca 0x9140fe80670166)) (q (w 0x2ce0cd871e80cf 0x2cc0dc80e90e3d 0x19e12281fd00ce 0x181423a83d10e39) (w 0x19c0018005033a 0x25e0fe80970152 0x58400d831d0be5 0x67430281b90086))) (q (q (w 0x10e04b824503fa 0x26c1ee81190545 0x4d426384730cf6 0xc7431681c10376) (w 0x91400881fd0be6 0x10e0218067012e 0xf8422981f70505 0x40c031857900a6)) (q (w 0x1bec31a82ab04da 0x440218197020a 0xf0c01986048087 0x6e2029c4730782) (w 0x18e0fe82450d3a 0x31c0e485ed05dd 0x634151829d00d6 0x17cc18e84c70036)))) (q (q (q (w 0x7f414180630332 0x33a031c043048a 0xa0c00d839f031a 0x9141d4851b063a) (w 0xcc409182a280cf 0x18d415581f300d2 0x18c0cb81050df6 0x14c122801100ce)) (q (w 0x1bea031c1fd0086 0x6cc23a406780be 0xf8405b85ec80d3 0x13cc35b81c90cf6) (w 0xfc03381fd00d2 0xc4c066835680cf 0x14c033867b0566 0x2403184bd03fa))) (q (q (w 0x124040803f025a 0xfe0088043003a 0x101a031c3eb08f1 0x2040ce86ad0cf6) (w 0x168c0dd813503f6 0x741228011007e 0x1182008c1fd0086 0x130c2f585db0136)) (q (w 0x7612281fd0326 0x48c0908691011d 0xfe151829f0316 0x48404780ad00d9) (w 0xcca033c18b0246 0x2bc14380890602 0x28c033829b0dde 0x2401f84bd0932))))) (q (q (q (q (w 0x4d41558199033a 0x32c02481750382 0x4420e85b3083e 0x9140218053003a) (w 0x9ac10d401183fa 0xfe0b080ee803b 0x1022021c2bd05d5 0x119c06940538286)) (q (w 0x1a619d81a680cf 0xa12035c4590c4d 0x1b6110821b015e 0x872009c2730025) (w 0xcb420840818cde 0x6641104089881a 0x25e0108238811f 0x12602481f50375))) (q (q (w 0x26e1db80bb0769 0x1602054c10d07b1 0xe8c08840af890e 0x81205bc3a50167) (w 0x994110802b0122 0xd3a015c1990476 0xd5c02e80b50b06 0x246244862080bb)) (q (w 0x12ba05ac2dd0c91 0x81205dc26302d6 0x18c41c6804702a6 0xae428a4047813e) (w 0xdec111409f86fe 0xe0018084818b 0x22002c0050109 0x1e4004403d807a)))) (q (q (q (w 0x1e62d484f08013 0x122009c19f0025 0xd7405f4049832e 0x2fe1b185f6810b) (w 0x18a04fc35f013d 0x16c359406388ee 0xcc40e6405b86fa 0x32607581be818f)) (q (w 0xbe01780ad0009 0xbe01780ad0005 0x1602056c197039d 0x7d434540cd8756) (w 0x10e1688042819f 0x189a069c4390425 0x172a081c4b504f2 0xcac012410d80fe))) (q (q (w 0x436086817306ee 0x16442c684310b1d 0x44e137821a8223 0x1034208832d0605) (w 0x12c2d982be8233 0x462025c34d0696 0x128208cc007078e 0x1bcc1be411b863e)) (q (w 0xcd41da411b8236 0xaf4369834e8243 0x4a626284808247 0x16f2057c073015d) (w 0x7f4279412b8602 0x4be15e834e825b 0x1c1209ac2bd0695 0x6a0a9c197048a)))))) (q (q (q (q (q (w 0x44c03640098012 0x6a010c01f0042 0x4ec03e807705f2 0xda403e406d8286) (w 0x1de13d821d09be 0x1f635e831904c9 0x44e356804d025d 0x4be1bd835b0a15)) (q (w 0x58612282430cd9 0x72017c02f06ad 0xf9c2bb4165845e 0x11020b6c2810b32) (w 0x3a409641798456 0x6261e38410825b 0x161c2a385190c29 0x128c1cd85d88317))) (q (q (w 0xf04238418f8bae 0x12641f985b28327 0xefc22984128337 0x68610081a0833b) (w 0x612067c197019d 0x66434b418589e2 0x6ce20385bc834f 0x462069c0d301a1)) (q (w 0xe6c318838d0272 0x91400884a88233 0x4e623786628023 0x158a0dbc2db09d5) (w 0x11bc2cb41398272 0x1a14095810c837b 0x4361c6866d00f6 0x4e407fc23501fe)))) (q (q (q (w 0xa5c03e412b837a 0x107432a804f0132 0x1f60cc84810b66 0xac14b80470c09) (w 0x194c318813b0c7e 0x17740cc810d00fa 0x11bc09484810dee 0x1b0c23a402b848a)) (q (w 0x9c0468074808f 0x1d621b856c804f 0x1f614780a50529 0x712046c6330b55) (w 0x7ba04cc0fb04b2 0x83c25140a583d6 0x113420b832b081e 0x3ee13d8279004a))) (q (q (w 0x43630686f3047d 0xd2c1a682c10089 0x54418484d0808b 0x16ba094c46b08d2) (w 0x177c38c413984b6 0x19c05380ac82a3 0x7c40cb86690536 0xbdc13f800880cf)) (q (w 0x50409d806d004a 0x12e02584328013 0x112036c1350e31 0x113c3574045826a) (w 0x3ba053c4bf0c4e 0x6640df81bb03fa 0x47c08e40ad845e 0x2d616e83e1016a))))) (q (q (q (q (w 0x111c25c80fb0969 0x17d409d863081f7 0x12e4086411d8952 0x1a24024806e821b) (w 0xf1c36b406f832e 0x74406a810e823f 0x195c06940d5832e 0x59c14a807d0182)) (q (w 0xd3203ec18307ca 0x18c4022404b8096 0x5fc11484e2808b 0x34e35181d7052a) (w 0xba057c0af0b29 0x16f41fb85b9055e 0x4ec10d821f08e6 0x12dc0358102805f))) (q (q (w 0x2bc039858102de 0x35c0a3406b8122 0x165c035862a80e7 0x1ae0358563091e) (w 0xd62018c03106ad 0x3040d2409186f6 0x1ab416880308183 0xb6016850281af)) (q (w 0x3b402b86810415 0x6ec0df82ad01b2 0x183a06cc06b069e 0x164a087c1dd0b6a) (w 0x1574119813580d6 0x12d418886f0828f 0x128c359868902cf 0x12e407d844706aa)))) (q (q (q (w 0x174c1c7417f882e 0x55418783db078a 0xea4050824f02b6 0x5fc20b80fb088e) (w 0x1762050c4b90da2 0x184c050824702ce 0x3ec25c84170da2 0x12cc31e40a1888e)) (q (w 0x28405740fb8c4e 0x5560c581348143 0xffa0adc06b0b49 0x1ac200416780d6) (w 0x60e03584c882ff 0x8220c5c06b0415 0x1ac1b341a580d6 0x7060358652837b))) (q (q (w 0x79a0e2c06b0541 0x1ac1f541c980d6 0x73e03582e6839b 0x18a035c06b0909) (w 0x80c0574063826e 0x74628c8134826f 0x17a20ebc1d90269 0x50c00441d98736)) (q (w 0x50e0cc81648013 0x6da0b2c3c10e01 0x7d403741b7878a 0x78e00c821680df) (w 0x35a00ec01d0041 0xf0405a40218226 0x35e231816c816b 0xf0400382dd0151))))))) (q (q (q (q (q (q (w 0x2a617d8580800f 0x16020b6c3010b01 0xbfc2c041e7874e 0x7be1c8858083d7) (w 0x16020f9c38d0b01 0x1ec2c0407f80fe 0x7d61b9858080f7 0x16020fbc3930b01)) (q (w 0xddc2c041fb8b3e 0x21e1b580868403 0xc1a101c36b0605 0xdac002420586d6) (w 0xe1b58002800b 0xeca104c36b073d 0x12f40c7420b86d6 0x83e00c8482831f))) (q (q (w 0xcec1dc83370181 0xc2c00580be8183 0x3441b182e305c2 0x302068c33b029a) (w 0xd8c23580d1059a 0x107c08e40c18676 0xc142e785c1008a 0x1352068c3af03b2)) (q (w 0x141428384cf01ee 0x6d410340f7859e 0x5c18880870952 0x5c435e840f0406) (w 0xf14340818503a6 0x49c22c813f08ea 0x40400f8023032e 0x20c100401784fa)))) (q (q (q (w 0x8e0588086803f 0x128c25081ef0bb1 0x3340f380248107 0x23c0b98072810f) (w 0x4060f7801a80e7 0xe04a800301d6 0x402039c1e500e5 0x1ec100409583ee)) (q (w 0x4760f5840a8203 0x28c01e816d0401 0x32c0fb807b00a6 0xefc229811c807b) (w 0xe0c269822c8147 0x7d407840cb870a 0x3c609d83f704d2 0x11cc1e281fb0441))) (q (q (w 0x47404480f0823b 0x5b41e2840a827f 0x53417481fa829b 0x116c1a5417180f6) (w 0x7cc25581830422 0x5b413480fc830b 0x107403d81010656 0x7cc07ec4a90cda)) (q (w 0x64e15e8192836b 0x12bc10881b50125 0x24e24681850956 0x61404982350421) (w 0x2742544093891a 0x61600d8631069a 0x12c424982710059 0x9c20dac6270966))))) (q (q (q (q (w 0x56c035862708ba 0x156409a814b035e 0x12a41c58035044a 0x7640c78535069a) (w 0x6d4098802c831f 0x12c4313818704e2 0x1ac11381ae8263 0x48c006864a830f)) (q (w 0x3600a813105a2 0xb4432581250371 0x1a2407680210086 0x360ec800d0262) (w 0x48e2b586890bc1 0x4f409a81870ac5 0x156401a83b1075e 0x12740c7412583ae))) (q (q (w 0x48c016812502c6 0x340b381a50086 0xebc0ec8341097a 0x10a40c2400d874a) (w 0x3b400681be805b 0x764010802d0d12 0x147c08880c0801b 0x14b4284852f0a26)) (q (w 0x16340de815b08fe 0x49c2c385750b22 0x96409c4043874a 0x49612581a08247) (w 0x13c00d80ed0149 0x1a2406781bb0372 0x4d40a3819703aa 0x15b40f68546814b)))) (q (q (q (w 0x2941cd86be8263 0xe3a052c1350262 0x8dc06c41318896 0x1b4030800c81b3) (w 0x62c2f0400d820e 0x36252806d001a 0x1752099c1330c4d 0x841b440d981b2)) (q (w 0x4f62a181508273 0x374258817d0c4d 0x188c036815702ba 0x7641d784750852) (w 0x3241e4406d832e 0x59c17a82b10692 0x65c1d780650682 0x3e0678149001e))) (q (q (w 0x189a011c023040d 0x5e0cb85c7002e 0x17202cc04d00b1 0xd2c25486a10552) (w 0x11c1a5405d8d7e 0x11e02e81970952 0x149429c81a90125 0x2fa02ec1cd08fe)) (q (w 0x3262ba859100ea 0x3760df80ed039d 0x11c076c16f03e5 0x5461958204828f) (w 0x3760df80eb01b9 0x15d42c380690b21 0x14bc28985470ada 0x4d405281bd08fe)))))) (q (q (q (q (q (w 0x41c0e6839506f2 0x3d2034c047028e 0x13fc28985750c3a 0x6641f485250a5e) (w 0xb0c2c38475000e 0x4940bf85a70d8a 0x41c034804d019e 0xde409a80a5028e)) (q (w 0x11c1cd8631072a 0x141018130800f 0x4ec0f1801d012e 0xd2a002c1990c7e) (w 0x12a200ec01f0cba 0x60c252401f8bd6 0x3b4059804f003e 0x82a023c34d003f))) (q (q (w 0xd5c10382d50162 0x6fc06e80eb0d02 0x18c41a782bd0d5a 0x7c341804703e6) (w 0x1b4006401f800e 0x41c00384a50952 0x5440c9400d8e1a 0x11e09380610ad6)) (q (w 0x14bc28981550ad9 0xe6c023815b08f6 0x4d4052800d06f2 0x1c341de8107000e) (w 0x10a435680dc808f 0x12a41a882c1057a 0x8601080dc809f 0x41c003804f0c62)))) (q (q (q (w 0x11d2023c0470e1a 0x34318839b001e 0x41c0038047032e 0x10a2006c70d077a) (w 0x13402c84a9041e 0x3641e4400f8226 0x3ac1a782bd08ea 0x44c36a800f0c62)) (q (w 0x1c34083800d009a 0x4240ce400d800e 0x3421f866c801f 0x1c09c856a808f) (w 0x11c02d84990232 0x18c40038021001a 0x5c00f4021808e 0x16c02384990042))) (q (q (w 0x15c0114017801a 0x3ac1a78005057a 0x18c41ce839b0306 0x16c023839503e6) (w 0x3402681bf019e 0x1600b80070226 0xebc313820304a9 0xe6c24c834f057a)) (q (w 0x1409380470c62 0x3402d8017009a 0x8ec0454005800e 0xe6c00e834c800f) (w 0x5bc002823b0d12 0x1a241cd813c801b 0x2aa006c005001a 0x93425d81a3062e))))) (q (q (q (q (w 0x3400286890736 0x161c03a8290802f 0x73423f853109ba 0x8940c8856d037a) (w 0x8ec09a80a503b2 0x3408380050d12 0x1742cb400d802e 0x1411d8135014a)) (q (w 0x36a00bc017037a 0x33404381310e46 0x2a41e383690d02 0x5c04584750842) (w 0x1a24125800d032e 0x8a00bc0050476 0x19dc1b481db0d02 0x760cb824d0476))) (q (q (w 0x140068017000e 0x1e002868903b2 0x7403280430ad9 0x1c093810703b2) (w 0x1a2409a80a5001a 0x1a241cd86bf000a 0x540224005800a 0x112003c66d00a6)) (q (w 0x1c04e823d00a2 0x184425440078cde 0x362e085bd005a 0x5633f86c50821) (w 0xb04003866f0019 0x112a003c34b057a 0x804006c17100fe 0x2a42c240178152)))) (q (q (q (w 0x5040c18131082e 0x21c33081f30236 0x12342cb80b7019a 0x762cb82110b2e) (w 0x1a9a00fc0c90b0d 0x53c145800b022a 0xad40d881af05ca 0xde41a6834b006a)) (q (w 0xd8c26c80bf066e 0x15d42c385910676 0x49c032855d0ada 0x142429384fd0ab2) (w 0x144c29284ff0a5a 0x4340e6847b0a5e 0x1405b814b003a 0x173c0db80408017))) (q (q (w 0x127409d802f002a 0x12c318839d0736 0x7c08d83050336 0x16342c880c10222) (w 0x49c2b685750b0e 0x144c29685090a3e 0x52c23d800b0a5e 0x4340e68005016e)) (q (w 0xb440d94005803a 0x81409985bd057a 0xebc0868127005a 0x342005c1d90b82) (w 0x14005811b0962 0x392002c135003a 0x2e26784cb00fa 0x16002862b0039)))))))) (q (q (q (q (q (q (w 0x9cc21340158afa 0x41403c80c6803b 0x17ea00fc3bf07ea 0x861f1815b05b2) (w 0xdc2011c2d90bfd 0xe0c33c402d8702 0x161a017c6a509c2 0xf8c15d40418166)) (q (w 0x11e0ca855c8087 0xcec17083ad0935 0xf840e685750596 0x6b40bc80f30046) (w 0x77437585590dba 0x13742ae825d091a 0x13f428484ff0a26 0x14b4292852f0a62))) (q (q (w 0xefc0c180470a4e 0x10400a835b0e1a 0x165c21e843b085e 0xeb2011c5910166) (w 0x13a425680bd08ca 0x21a025c43d0876 0x109c0a086670122 0xa3c14a82530186)) (q (w 0x12c01781810452 0x15642478563033e 0x144c26e81370296 0x10c30d852f0a62) (w 0x165c21780230386 0xefc1e580b30306 0x541ad85910e1a 0x127c2ae40238082)))) (q (q (q (w 0x50422a801c805f 0x1234017819f010e 0x8c2478563077e 0x7a00ec70d0b2e) (w 0x1994023806b03aa 0x179c031857d0c36 0x2cc002801d0a7a 0x762b680410e1a)) (q (w 0x2cc0c181370e19 0x165c00e867c803f 0xe0c19c86948047 0x4a4114808c805f) (w 0xcd42d786570d46 0xa340ff8261005e 0x16342ac803b095e 0x8c2c8857d06b6))) (q (q (w 0x14ec28f85390b0e 0x149c29685250bce 0x1400f814b08f6 0x740ad80b30b2e) (w 0x106a00ec1350ada 0x1b6404781f703de 0x84420b800d0476 0xf3200fc01d0e1a)) (q (w 0x5c2e0821d02e6 0x81c01a850b06f2 0x10bc0a6811f0b7a 0x14e40e38055095e) (w 0x3423e852509fe 0x1574386801d082e 0x1c400f814b002a 0x7e2cb82110ada))))) (q (q (q (q (w 0x2cc00f87150029 0x7ac0fb8100803f 0x9d409d80250036 0x67c2e0821d0442) (w 0x7bc00b40138026 0x1c2420b800d0026 0x4d400e870d003e 0x4e312800d82de)) (q (w 0x1dc22b80fb0205 0x34009823b0332 0x5e00681270c52 0x148200ec3a50019) (w 0xefc08780f302ca 0x5ac221401f88a2 0x8601081c48047 0x48c145812909ad))) (q (q (w 0xc2c00f86a301a6 0x14c426e852d0a3e 0x149427f83cb0046 0x84255840308fa) (w 0x15742c885630242 0x14bc28980a1018a 0x12542ac802d08a2 0x49c2c3837b0686)) (q (w 0x15b423e85270a76 0xdb200fc14b0afa 0x135c07084cf054e 0x3dc1e740218452) (w 0x415b809f01f2 0x1254013802109c6 0xd0c27285af09ea 0x3140908099006e)))) (q (q (q (w 0x16442c6837b025e 0xb42b685870aba 0x144c00f815b0afa 0x14ec273851709fe) (w 0x149c29685250a5e 0x52c2ac812708fa 0x1400982510142 0x600b801d001a)) (q (w 0x4e00080650019 0xa9406f81ab0015 0x3cc07183cf022e 0x153c0e98553070e) (w 0x158c0cf827700be 0x13f42c8815b092a 0x14b428b84db0a3e 0x4bc2c6853109ba))) (q (q (w 0x151c1bd8343006e 0x149c29d8587099a 0x5da005c12708fa 0x42ac800b0142) (w 0x5c0a58013002a 0x15b40068127003a 0x4d400e800504a2 0x1638682570003)) (q (w 0x10540bd848b01ad 0x57c31881c10022 0x1c24296851f0002 0x78423f400b800a) (w 0x2e0e685910016 0x2d41a685bd0101 0x10bc0bd82530172 0x153414080930772)))))) (q (q (q (q (q (w 0x70420a848b0b12 0x411a81cd000a 0x3424681f2801b 0x149429c852d0a3e) (w 0x84423e852f0a26 0x4095800b03ae 0x3607f80008017 0x12340f980070699)) (q (w 0x4b402240078016 0x2c000800702be 0x1e00281d10422 0x86423a82dd0061) (w 0x8d407e400b877e 0x39c09f40118002 0x16cc00d813b031a 0x411a81f703de))) (q (q (w 0x1cc30240118022 0x4122819909e6 0x4624680108027 0x32c04d40158422) (w 0xd8430c8085029e 0x157c2a4855b0176 0x414484970916 0x15f42c3859103ae)) (q (w 0x14bc2898015041a 0x13f4292853909fe 0x7240eb847d0a4e 0x563848005000e) (w 0x7f400380110025 0x1e1088001002a 0x16c431f81e50159 0x852009c0010332)))) (q (q (q (w 0x2c00ac58d086a 0x72423c852d0a2e 0x14003800d00d6 0x1e38486610b22) (w 0x2e00082350079 0x28c0f780f10035 0x16cc00083bf0382 0x123408e8088801b)) (q (w 0x50c04782690006 0x17342d98319034e 0x411a824302c2 0x2c00680148007) (w 0x77c2968517091a 0x440358005000e 0x198400380110006 0x2001c2110b22))) (q (q (w 0x2e33080078256 0x942d983c503f1 0x2403f807b03f6 0x67c26f86990282) (w 0x411a826709de 0x4bc24785630cc2 0x15642be803903d2 0x1400585870a8e)) (q (w 0x5a400040098006 0x2610880090006 0x4133802b0025 0x224007803e8017) (w 0x562006c3bf0632 0x3433480670216 0xa2006c1f1032e 0x65c00380d50a86))))) (q (q (q (w 0x512003c00103e2 0xc4401983c502d2 0xaac0a4806f01d2 0x12433685b302a6) (w 0x3e00082450006 0x64208820902d9 0xc6401980ef078a 0x62418881748023)) (q (w 0x3c18c801101d6 0x12406785b30cda 0xaac0cb8245000a 0x3e001800102a6) (w 0x54c074800b0421 0x2400780030002 0x2c00680068017 0x54c1228005001e))) (q (w 0x198400180010012 0x12f40e540038b2e 0xe00186250002 0x108c2f580950c11) (w 0x1600084c30106 0xc0b780a70001 0x400280028003 0xaf026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2176902 : (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1415,(R Z2699 u114 114),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z625,Z1582,(R (R (R Z3101 u108 108) u122 122) u123 123),Z625⟩,⟨Z929,Z1895,Z3602,Z929⟩,⟨Z1178,Z2336,(R (R Z4133 u50 50) u114 114),Z1178⟩⟩,⟨⟨(R u71 Z312 71),(R Z1479 u125 125),Z2793,(R u71 Z312 71)⟩,⟨(R u70 Z679 70),Z1638,(R (R Z3205 u122 122) u125 125),(R u70 Z679 70)⟩,⟨Z989,(R u71 Z1988 71),Z3830,Z989⟩,⟨(R u121 Z1257 121),Z2379,Z4161,(R u121 Z1257 121)⟩⟩,⟨⟨Z451,Z1518,Z2824,Z451⟩,⟨Z755,Z1730,Z3303,Z755⟩,⟨Z1045,(R Z2061 u72 72),Z4019,Z1045⟩,⟨(R Z1321 u122 122),(R u121 Z2528 121),(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R u107 Z513 107),Z1544,Z2857,(R u107 Z513 107)⟩,⟨Z850,Z1820,Z3372,Z850⟩,⟨(R u70 Z1102 70),Z2239,Z4073,(R u70 Z1102 70)⟩,⟨Z1385,(R Z2646 u123 123),Z1385,Z1385⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1423,Z2745,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z632 u69 69),Z1587,(R u61 (R u57 Z3112 57) 61),(R Z632 u69 69)⟩,⟨Z939,(R u6 Z1921 6),Z3656,Z939⟩,⟨Z1191,Z2358,Z4142,Z1191⟩⟩,⟨⟨(R u65 Z396 65),Z1492,(R Z2802 u114 114),(R u65 Z396 65)⟩,⟨(R u71 Z720 71),(R u65 Z1670 65),(R (R Z3209 u122 122) u125 125),(R u71 Z720 71)⟩,⟨Z999,(R u71 Z1997 71),Z3860,Z999⟩,⟨Z1263,(R u111 (R u107 Z2420 107) 111),Z1263,Z1263⟩⟩,⟨⟨Z459,Z1523,Z2835,Z459⟩,⟨Z775,(R (R Z1745 u66 66) u114 114),Z3315,Z775⟩,⟨(R u6 Z1069 6),Z2161,Z4027,(R u6 Z1069 6)⟩,⟨Z1360,(R Z2537 u114 114),Z1360,Z1360⟩⟩,⟨⟨Z554,Z1562,(R Z2881 u64 64),Z554⟩,⟨Z873,Z1837,Z3382,Z873⟩,⟨(R u7 Z1127 7),Z2243,Z4088,(R u7 Z1127 7)⟩,⟨Z1391,Z2656,Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1457,(R Z2751 u125 125),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z664 70),(R Z1610 u64 64),(R u61 (R u57 Z3122 57) 61),(R u70 Z664 70)⟩,⟨(R Z950 u67 67),(R u70 Z1940 70),Z3760,(R Z950 u67 67)⟩,⟨Z1204,Z2363,(R (R Z4149 u50 50) u114 114),Z1204⟩⟩,⟨⟨(R u65 Z408 65),Z1509,Z2807,(R u65 Z408 65)⟩,⟨(R u111 (R u71 Z727 71) 111),(R u65 Z1682 65),(R u111 Z3245 111),(R u111 (R u71 Z727 71) 111)⟩,⟨Z1031,(R u71 Z2003 71),Z3864,Z1031⟩,⟨(R (R Z1293 u25 25) u58 58),(R u111 (R u107 Z2427 107) 111),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z468 u66 66),Z1532,Z2843,(R Z468 u66 66)⟩,⟨(R Z786 u72 72),(R u107 Z1774 107),Z3320,(R Z786 u72 72)⟩,⟨(R u6 Z1076 6),(R (R Z2168 u105 105) u122 122),Z4035,(R u6 Z1076 6)⟩,⟨(R Z1372 u123 123),Z2623,(R Z1372 u123 123),(R Z1372 u123 123)⟩⟩,⟨⟨(R Z578 u108 108),Z1569,Z2909,(R Z578 u108 108)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1849 u108 108),Z3388,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),(R u111 Z2306 111),Z4102,(R u71 Z1148 71)⟩,⟨Z1402,Z2680,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1468,Z2782,(R u70 Z279 70)⟩,⟨(R u70 Z673 70),Z1623,Z3198,(R u70 Z673 70)⟩,⟨Z978,(R u70 Z1949 70),Z3823,Z978⟩,⟨(R u121 Z1249 121),Z2371,Z4153,(R u121 Z1249 121)⟩⟩,⟨⟨Z437,Z1513,Z2813,Z437⟩,⟨Z739,Z1704,Z3292,Z739⟩,⟨Z1037,Z2025,Z3880,Z1037⟩,⟨(R Z1317 u122 122),(R (R Z2460 u47 47) u64 64),(R Z1317 u122 122),(R Z1317 u122 122)⟩⟩,⟨⟨Z501,Z1539,Z2847,Z501⟩,⟨(R u65 Z828 65),(R u107 Z1780 107),Z3333,(R u65 Z828 65)⟩,⟨(R u70 Z1095 70),Z2234,(R (R Z4056 u50 50) u114 114),(R u70 Z1095 70)⟩,⟨Z1379,(R Z2641 u123 123),Z1379,Z1379⟩⟩,⟨⟨Z612,Z1575,(R (R (R Z3073 u58 58) u59 59) u64 64),Z612⟩,⟨Z913,Z1884,Z3512,Z913⟩,⟨(R u71 Z1155 71),Z2329,Z4110,(R u71 Z1155 71)⟩,⟨Z1407,Z2692,Z1407,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1416,Z2700,(R u65 Z31 65)⟩,⟨(R Z627 u69 69),Z1583,(R u61 (R u57 Z3106 57) 61),(R Z627 u69 69)⟩,⟨Z931,(R Z1900 u69 69),Z3619,Z931⟩,⟨Z1181,Z2340,Z4138,Z1181⟩⟩,⟨⟨(R u71 Z313 71),(R Z1480 u125 125),Z2794,(R u71 Z313 71)⟩,⟨Z682,Z1639,(R (R Z3206 u122 122) u125 125),Z682⟩,⟨Z990,(R u71 Z1991 71),Z3854,Z990⟩,⟨(R u121 Z1258 121),(R u111 (R u107 Z2409 107) 111),Z4167,(R u121 Z1258 121)⟩⟩,⟨⟨Z453,Z1519,Z2832,Z453⟩,⟨Z758,(R (R Z1742 u66 66) u114 114),Z3305,Z758⟩,⟨Z1048,(R (R Z2138 u41 41) u58 58),Z4020,Z1048⟩,⟨Z1322,(R u121 Z2529 121),Z1322,Z1322⟩⟩,⟨⟨(R u107 Z516 107),Z1552,Z2859,(R u107 Z516 107)⟩,⟨Z856,Z1824,Z3373,Z856⟩,⟨(R u70 Z1103 70),Z2240,(R (R Z4083 u50 50) u114 114),(R u70 Z1103 70)⟩,⟨Z1386,Z2647,Z1386,Z1386⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1426,(R Z2747 u125 125),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z633,Z1590,(R u61 (R u57 Z3116 57) 61),Z633⟩,⟨Z942,(R u6 Z1924 6),Z3708,Z942⟩,⟨Z1194,Z2360,Z4144,Z1194⟩⟩,⟨⟨(R u65 Z399 65),Z1493,(R Z2804 u114 114),(R u65 Z399 65)⟩,⟨(R u111 (R u71 Z721 71) 111),(R u65 Z1673 65),Z3211,(R u111 (R u71 Z721 71) 111)⟩,⟨Z1001,(R u111 (R u71 Z1999 71) 111),Z3861,Z1001⟩,⟨Z1286,(R u111 (R u107 Z2421 107) 111),Z1286,Z1286⟩⟩,⟨⟨Z460,Z1525,Z2836,Z460⟩,⟨Z777,Z1746,Z3317,Z777⟩,⟨(R u6 Z1071 6),(R (R (R Z2164 u105 105) u108 108) u122 122),Z4029,(R u6 Z1071 6)⟩,⟨Z1365,Z2594,Z1365,Z1365⟩⟩,⟨⟨Z564,Z1563,(R Z2884 u64 64),Z564⟩,⟨Z876,(R Z1846 u108 108),Z3384,Z876⟩,⟨(R u7 Z1129 7),Z2276,Z4089,(R u7 Z1129 7)⟩,⟨Z1393,Z2664,Z1393,Z1393⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1460,(R Z2752 u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z667 70),(R Z1612 u64 64),(R u61 (R u57 Z3123 57) 61),(R u70 Z667 70)⟩,⟨Z951,(R u70 Z1941 70),Z3762,Z951⟩,⟨Z1207,Z2365,(R (R Z4150 u50 50) u114 114),Z1207⟩⟩,⟨⟨(R Z417 u105 105),Z1510,Z2808,(R Z417 u105 105)⟩,⟨(R u71 Z729 71),(R Z1687 u105 105),(R u111 Z3247 111),(R u71 Z729 71)⟩,⟨Z1032,(R u111 (R u71 Z2004 71) 111),Z3866,Z1032⟩,⟨Z1303,(R u111 Z2432 111),Z1303,Z1303⟩⟩,⟨⟨(R Z469 u66 66),Z1534,Z2844,(R Z469 u66 66)⟩,⟨(R Z787 u72 72),Z1775,Z3321,(R Z787 u72 72)⟩,⟨(R u70 Z1089 70),(R (R Z2169 u108 108) u122 122),(R (R Z4041 u50 50) u114 114),(R u70 Z1089 70)⟩,⟨(R Z1374 u123 123),Z2627,(R Z1374 u123 123),(R Z1374 u123 123)⟩⟩,⟨⟨(R Z579 u108 108),Z1571,(R u121 Z2943 121),(R Z579 u108 108)⟩,⟨Z898,(R Z1850 u108 108),Z3390,Z898⟩,⟨(R u71 Z1150 71),Z2311,Z4105,(R u71 Z1150 71)⟩,⟨Z1403,Z2681,Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1476 u125 125),Z2783,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z674 70),Z1634,Z3199,(R u70 Z674 70)⟩,⟨Z983,(R u70 Z1950 70),Z3825,Z983⟩,⟨(R u121 Z1251 121),Z2372,Z4154,(R u121 Z1251 121)⟩⟩,⟨⟨Z440,Z1514,Z2814,Z440⟩,⟨Z746,Z1720,Z3293,Z746⟩,⟨Z1039,Z2028,Z3881,Z1039⟩,⟨(R Z1318 u122 122),(R Z2461 u64 64),(R Z1318 u122 122),(R Z1318 u122 122)⟩⟩,⟨⟨(R u107 Z504 107),Z1540,Z2849,(R u107 Z504 107)⟩,⟨(R u65 Z830 65),(R u107 Z1783 107),Z3335,(R u65 Z830 65)⟩,⟨(R u70 Z1097 70),Z2235,Z4058,(R u70 Z1097 70)⟩,⟨Z1380,(R Z2642 u123 123),Z1380,Z1380⟩⟩,⟨⟨Z616,Z1576,(R (R (R Z3074 u58 58) u59 59) u64 64),Z616⟩,⟨Z916,Z1886,Z3550,Z916⟩,⟨(R u71 Z1156 71),Z2330,Z4115,(R u71 Z1156 71)⟩,⟨Z1409,Z2693,Z1409,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1418,Z2729,(R u65 Z32 65)⟩,⟨(R Z628 u69 69),Z1585,(R u61 (R u57 Z3110 57) 61),(R Z628 u69 69)⟩,⟨Z933,(R Z1901 u69 69),Z3644,Z933⟩,⟨(R Z1184 u8 8),Z2342,Z4139,(R Z1184 u8 8)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1481,(R Z2800 u114 114),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z694 7),(R u1 Z1644 1),(R (R Z3207 u122 122) u125 125),(R u7 Z694 7)⟩,⟨Z997,(R u111 (R u71 Z1993 71) 111),Z3858,Z997⟩,⟨(R u121 Z1260 121),(R u111 (R u107 Z2414 107) 111),(R u121 Z1260 121),(R u121 Z1260 121)⟩⟩,⟨⟨Z454,Z1520,Z2833,Z454⟩,⟨Z768,(R (R Z1743 u66 66) u114 114),Z3306,Z768⟩,⟨(R Z1051 u69 69),(R (R Z2140 u41 41) u58 58),Z4024,(R Z1051 u69 69)⟩,⟨(R (R Z1344 u25 25) u59 59),(R u121 Z2531 121),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u107 Z519 107),Z1553,Z2869,(R u107 Z519 107)⟩,⟨(R (R Z868 u2 2) u50 50),Z1825,Z3375,(R (R Z868 u2 2) u50 50)⟩,⟨Z1105,Z2241,Z4085,Z1105⟩,⟨Z1388,Z2652,Z1388,Z1388⟩⟩⟩,⟨⟨⟨Z187,Z1428,(R Z2748 u125 125),Z187⟩,⟨(R u6 Z638 6),Z1595,(R u61 (R u57 Z3117 57) 61),(R u6 Z638 6)⟩,⟨(R Z945 u67 67),(R u70 Z1935 70),Z3735,(R Z945 u67 67)⟩,⟨Z1200,Z2361,(R (R Z4147 u50 50) u114 114),Z1200⟩⟩,⟨⟨(R u65 Z402 65),Z1505,(R Z2805 u114 114),(R u65 Z402 65)⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),(R u61 Z3226 61),(R u71 Z723 71)⟩,⟨Z1002,(R u71 Z2000 71),Z3862,Z1002⟩,⟨(R (R Z1291 u25 25) u58 58),(R u111 Z2422 111),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z463,Z1526,Z2840,Z463⟩,⟨Z778,Z1752,Z3318,Z778⟩,⟨(R u6 Z1073 6),(R (R (R Z2166 u105 105) u108 108) u122 122),Z4032,(R u6 Z1073 6)⟩,⟨(R Z1370 u123 123),(R (R Z2616 u49 49) u59 59),(R Z1370 u123 123),(R Z1370 u123 123)⟩⟩,⟨⟨Z574,Z1565,Z2887,Z574⟩,⟨Z882,(R Z1847 u108 108),Z3385,Z882⟩,⟨(R u7 Z1130 7),(R (R Z2298 u41 41) u47 47),(R (R Z4095 u50 50) u114 114),(R u7 Z1130 7)⟩,⟨Z1394,Z2665,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1462,Z2753,(R u70 Z277 70)⟩,⟨(R u70 Z668 70),(R Z1613 u64 64),(R u61 (R u57 Z3124 57) 61),(R u70 Z668 70)⟩,⟨Z954,(R u70 Z1944 70),Z3763,Z954⟩,⟨(R Z1212 u72 72),Z2367,(R (R Z4151 u50 50) u114 114),(R Z1212 u72 72)⟩⟩,⟨⟨Z421,Z1511,Z2811,Z421⟩,⟨(R u111 (R u71 Z730 71) 111),Z1693,(R (R Z3259 u123 123) u125 125),(R u111 (R u71 Z730 71) 111)⟩,⟨Z1034,Z2019,Z3868,Z1034⟩,⟨Z1307,(R (R Z2456 u47 47) u64 64),Z1307,Z1307⟩⟩,⟨⟨Z474,Z1535,Z2845,Z474⟩,⟨(R u65 Z821 65),(R u107 Z1777 107),Z3328,(R u65 Z821 65)⟩,⟨(R u70 Z1091 70),(R u111 (R u107 Z2214 107) 111),Z4044,(R u70 Z1091 70)⟩,⟨Z1375,Z2630,Z1375,Z1375⟩⟩,⟨⟨(R Z601 u5 5),Z1572,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z601 u5 5)⟩,⟨Z907,(R Z1851 u108 108),Z3446,Z907⟩,⟨(R u71 Z1152 71),(R u111 Z2317 111),(R (R Z4106 u50 50) u114 114),(R u71 Z1152 71)⟩,⟨Z1404,Z2683,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1477 u125 125),Z2787,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z676 70),Z1635,Z3200,(R u70 Z676 70)⟩,⟨Z984,(R u70 Z1951 70),Z3828,Z984⟩,⟨(R u121 Z1252 121),Z2374,Z4158,(R u121 Z1252 121)⟩⟩,⟨⟨Z448,Z1516,Z2815,Z448⟩,⟨Z749,Z1721,Z3294,Z749⟩,⟨Z1041,Z2038,Z3883,Z1041⟩,⟨(R Z1319 u122 122),(R Z2487 u108 108),(R Z1319 u122 122),(R Z1319 u122 122)⟩⟩,⟨⟨(R u107 Z507 107),Z1541,Z2850,(R u107 Z507 107)⟩,⟨(R u65 Z834 65),(R u107 Z1786 107),Z3339,(R u65 Z834 65)⟩,⟨(R u70 Z1099 70),Z2236,(R (R Z4070 u50 50) u114 114),(R u70 Z1099 70)⟩,⟨Z1382,(R Z2644 u123 123),Z1382,Z1382⟩⟩,⟨⟨Z618,Z1578,(R (R (R Z3075 u58 58) u59 59) u64 64),Z618⟩,⟨Z925,Z1890,Z3564,Z925⟩,⟨Z1158,Z2331,(R (R Z4116 u50 50) u114 114),Z1158⟩,⟨Z1412,(R Z2694 u114 114),Z1412,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1420,Z2736,(R u65 Z33 65)⟩,⟨(R Z630 u69 69),Z1586,(R u61 (R u57 Z3111 57) 61),(R Z630 u69 69)⟩,⟨Z937,(R Z1902 u69 69),Z3651,Z937⟩,⟨Z1190,Z2356,(R (R Z4140 u50 50) u114 114),Z1190⟩⟩,⟨⟨(R u1 Z373 1),Z1482,(R Z2801 u114 114),(R u1 Z373 1)⟩,⟨(R u71 Z717 71),(R u1 Z1647 1),(R Z3208 u125 125),(R u71 Z717 71)⟩,⟨Z998,(R u71 Z1994 71),Z3859,Z998⟩,⟨(R u121 Z1261 121),(R u111 (R u107 Z2419 107) 111),(R u121 Z1261 121),(R u121 Z1261 121)⟩⟩,⟨⟨Z457,Z1522,Z2834,Z457⟩,⟨Z771,(R (R Z1744 u66 66) u114 114),Z3313,Z771⟩,⟨(R Z1053 u69 69),(R (R Z2141 u41 41) u58 58),(R (R Z4025 u50 50) u114 114),(R Z1053 u69 69)⟩,⟨(R (R Z1345 u25 25) u59 59),(R u121 Z2532 121),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R Z521 u67 67),Z1561,(R Z2880 u64 64),(R Z521 u67 67)⟩,⟨Z872,Z1828,Z3376,Z872⟩,⟨(R u7 Z1116 7),Z2242,Z4086,(R u7 Z1116 7)⟩,⟨Z1390,Z2653,Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1456,(R Z2750 u125 125),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z661 70),(R Z1609 u64 64),(R u61 (R u57 Z3118 57) 61),(R u70 Z661 70)⟩,⟨(R Z947 u67 67),(R u70 Z1938 70),Z3756,(R Z947 u67 67)⟩,⟨Z1202,Z2362,(R (R Z4148 u50 50) u114 114),Z1202⟩⟩,⟨⟨(R u65 Z405 65),Z1508,Z2806,(R u65 Z405 65)⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),(R (R (R Z3236 u47 47) u59 59) u64 64),(R u71 Z726 71)⟩,⟨Z1003,(R u111 (R u71 Z2002 71) 111),Z3863,Z1003⟩,⟨(R (R Z1292 u25 25) u58 58),(R u111 (R u107 Z2425 107) 111),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨Z466,Z1528,Z2841,Z466⟩,⟨Z784,(R (R Z1768 u3 3) u43 43),Z3319,Z784⟩,⟨(R u6 Z1074 6),(R (R (R Z2167 u105 105) u108 108) u122 122),Z4033,(R u6 Z1074 6)⟩,⟨(R Z1371 u123 123),(R (R Z2618 u49 49) u59 59),(R Z1371 u123 123),(R Z1371 u123 123)⟩⟩,⟨⟨(R Z577 u108 108),Z1566,Z2891,(R Z577 u108 108)⟩,⟨(R (R Z894 u66 66) u114 114),Z1848,Z3386,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1144 71),(R u111 Z2304 111),Z4098,(R u71 Z1144 71)⟩,⟨Z1395,Z2666,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1466,Z2781,(R u70 Z278 70)⟩,⟨(R u70 Z670 70),Z1620,Z3158,(R u70 Z670 70)⟩,⟨Z973,(R u70 Z1947 70),Z3789,Z973⟩,⟨(R u121 Z1246 121),Z2369,(R (R Z4152 u50 50) u114 114),(R u121 Z1246 121)⟩⟩,⟨⟨Z431,Z1512,Z2812,Z431⟩,⟨(R u111 (R u71 Z732 71) 111),Z1698,Z3291,(R u111 (R u71 Z732 71) 111)⟩,⟨Z1035,Z2022,Z3875,Z1035⟩,⟨Z1312,(R (R Z2458 u47 47) u64 64),Z1312,Z1312⟩⟩,⟨⟨Z480,Z1538,Z2846,Z480⟩,⟨(R u65 Z824 65),Z1778,Z3331,(R u65 Z824 65)⟩,⟨(R u70 Z1093 70),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z4048,(R u70 Z1093 70)⟩,⟨Z1376,Z2639,Z1376,Z1376⟩⟩,⟨⟨Z609,Z1573,Z3052,Z609⟩,⟨Z911,Z1881,Z3488,Z911⟩,⟨(R u71 Z1153 71),(R (R Z2327 u105 105) u125 125),Z4108,(R u71 Z1153 71)⟩,⟨Z1406,Z2690,Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1478 u125 125),Z2788,(R u71 Z311 71)⟩,⟨(R u70 Z677 70),Z1636,Z3204,(R u70 Z677 70)⟩,⟨Z986,Z1952,Z3829,Z986⟩,⟨(R u121 Z1255 121),Z2377,Z4160,(R u121 Z1255 121)⟩⟩,⟨⟨Z450,Z1517,Z2817,Z450⟩,⟨Z752,Z1724,Z3299,Z752⟩,⟨Z1043,Z2048,Z4015,Z1043⟩,⟨(R Z1320 u122 122),(R u121 Z2525 121),(R Z1320 u122 122),(R Z1320 u122 122)⟩⟩,⟨⟨(R u107 Z510 107),Z1543,Z2856,(R u107 Z510 107)⟩,⟨Z847,(R u107 Z1789 107),Z3353,Z847⟩,⟨(R u70 Z1100 70),Z2237,Z4072,(R u70 Z1100 70)⟩,⟨Z1384,(R Z2645 u123 123),Z1384,Z1384⟩⟩,⟨⟨Z622,Z1579,(R (R Z3078 u58 58) u64 64),Z622⟩,⟨Z928,Z1892,Z3572,Z928⟩,⟨Z1172,Z2334,Z4120,Z1172⟩,⟨Z1413,(R Z2695 u114 114),Z1413,Z1413⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2176902 ok2176902)
