import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2302602 : Store4 := (node (node (node (node (node (lf 286739) (lf 864788446912544936) (lf 123709622509721) (lf 3309873)) (node (lf 3246879176145877778452) (lf 532541) (lf 9445746396616225063072) (lf 131954281152576)) (node (lf 10625756967207516225564) (lf 118211393167559) (lf 1957999) (lf 10625756967207516225564)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 884796) (lf 10994520702001000833058))) (node (node (lf 1679533) (lf 279253966913945622) (lf 14765744330) (lf 3277149)) (node (lf 102815008792731) (lf 69823350956079) (lf 1071984270166769830) (lf 1835104)) (node (lf 3422871587) (lf 128107132035271) (lf 140203907735787) (lf 3422871587)) (node (lf 7315234859) (lf 62128917192781) (lf 141304291786976) (lf 7315234859))) (node (node (lf 5570256915) (lf 532537) (lf 14832853197) (lf 117657945423896)) (node (lf 4093911069) (lf 141300197695665) (lf 128108608430249) (lf 4093911069)) (node (lf 56628540137507) (lf 129206375243971) (lf 9372026984762097385646) (lf 56628540137507)) (node (lf 3288719399) (lf 5839151171) (lf 3260685) (lf 3288719399))) (node (node (lf 10256632915856673923090) (lf 279256166205636634) (lf 69825364418591) (lf 131953610063926)) (node (lf 4228112411) (lf 13490495683) (lf 131407411765419) (lf 4228112411)) (node (lf 1384489) (lf 14027432139) (lf 141303419347177) (lf 1384489)) (node (lf 35737416622121) (lf 14497276102) (lf 3277083) (lf 35737416622121)))) (node (node (node (lf 1597603) (lf 417811) (lf 14564270233) (lf 3277119)) (node (lf 101715094462613) (lf 499741) (lf 7181459523) (lf 126457259802696)) (node (lf 123708011454623) (lf 127007486173379) (lf 62129856897103) (lf 123708011454623)) (node (lf 129204227498147) (lf 14027448523) (lf 8523726942) (lf 129204227498147))) (node (node (lf 148439304618014) (lf 12349530278) (lf 14698496154) (lf 3195245)) (node (lf 120409073885339) (lf 69823216705567) (lf 1908841) (lf 1884262)) (node (lf 1351717) (lf 128106595131529) (lf 132507192058063) (lf 1351717)) (node (lf 7315365933) (lf 12396716473473078771788) (lf 3162371) (lf 7315365933))) (node (node (lf 84672462880915) (lf 35737953443865) (lf 53332690034775) (lf 100066832859176)) (node (lf 10805813403) (lf 1153027620096901280) (lf 128108541313192) (lf 10805813403)) (node (lf 10847144912193109418018) (lf 129207314800843) (lf 62129856946257) (lf 10847144912193109418018)) (node (lf 4228243499) (lf 1810649) (lf 3211535) (lf 4228243499))) (node (node (lf 118208171548823) (lf 103366643761306) (lf 436900847076180048) (lf 123157785346106)) (node (lf 6375858207) (lf 1630279) (lf 130857655943338) (lf 6375858207)) (node (lf 3837174995301750325256) (lf 14027432133) (lf 9445818464107210014928) (lf 3837174995301750325256)) (node (lf 62126769446953) (lf 1777753) (lf 3178789) (lf 62126769446953)))) (node (node (node (lf 110512261243017) (lf 32989107339300) (lf 52233044189259) (lf 3211591)) (node (lf 7969822186296669536392) (lf 105565801365660) (lf 495453140528414790) (lf 123159664394326)) (node (lf 123708011454617) (lf 1035945575865442498) (lf 69826438324327) (lf 123708011454617)) (node (lf 129205167055019) (lf 16040714443) (lf 17181958382) (lf 129205167055019))) (node (node (lf 13825851550) (lf 4362543159) (lf 6241869901) (lf 3309935)) (node (lf 120409073868947) (lf 96114251527134608588390430) (lf 7047274537) (lf 128658296356966)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 140203773485287) (lf 95119098552483)) (node (lf 15906218155) (lf 123709085556937) (lf 3227907) (lf 15906218155))) (node (node (lf 1243008891927830546) (lf 106115288719513) (lf 53332690001999) (lf 102266795671606)) (node (lf 10805813397) (lf 4765294659) (lf 59930565173323) (lf 10805813397)) (node (lf 100617059377319) (lf 1053962173263995074) (lf 508967238012370992) (lf 100617059377319)) (node (lf 7449600047) (lf 120960776175764) (lf 3326223) (lf 7449600047))) (node (node (lf 118209782210711) (lf 4362575931) (lf 436899747296051232) (lf 131953878499386)) (node (lf 87971601793174) (lf 56630151028807) (lf 7315742797) (lf 87971601793174)) (node (lf 128105521160357) (lf 15906480325) (lf 9445818464106941382832) (lf 128105521160357)) (node (lf 97318524526761) (lf 5973401625) (lf 3211559) (lf 97318524526761)))) (node (node (node (lf 368669) (lf 32989107224596) (lf 423388948615282714) (lf 3178833)) (node (lf 50031738724379) (lf 35738356244527) (lf 495452590436827174) (lf 131955757547606)) (node (lf 2617548835) (lf 3837319128084159971396) (lf 69826438291535) (lf 2617548835)) (node (lf 1053944579064422562) (lf 53331750412365) (lf 141304358904033) (lf 1053944579064422562))) (node (node (lf 5570207763) (lf 3825655849) (lf 12839366271999406604316) (lf 3219847)) (node (lf 2214830107) (lf 292768064398032928) (lf 62129453998121) (lf 2214830107)) (node (lf 56627600613411) (lf 12175328513094859710530) (lf 140203773485231) (lf 56627600613411)) (node (lf 15906218149) (lf 1008921229322191048) (lf 3178761) (lf 15906218149))) (node (node (lf 1237015) (lf 105565532782744) (lf 69825364451415) (lf 123157516910646)) (node (lf 1302559) (lf 13624713411) (lf 495455339819909162) (lf 1302559)) (node (lf 127005875298467) (lf 6241787981) (lf 132507192074449) (lf 127005875298467)) (node (lf 16040452267) (lf 423386749323591702) (lf 3211543) (lf 16040452267))) (node (node (lf 1253401) (lf 499771) (lf 1013430876934635680) (lf 123158187999296)) (node (lf 53328528777241) (lf 12027664488512367419458) (lf 13429734148749316948012) (lf 53328528777241)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 679987) (lf 8560118005452542083208)) (node (lf 106114751766697) (lf 15101272279) (lf 3244331) (lf 106114751766697))))) (node (node (node (node (lf 141841429446674) (lf 450611) (lf 119311441666201) (lf 3162431)) (node (lf 3246879172297385738248) (lf 4362575917) (lf 7181492323) (lf 117661166649416)) (node (lf 106113677910173) (lf 127007486189767) (lf 62129856929895) (lf 106113677910173)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 753724) (lf 10994736874783114616866))) (node (node (lf 13691617436) (lf 252231819058266134) (lf 14765744282) (lf 3342685)) (node (lf 120407194837147) (lf 69823350956063) (lf 127558852591782) (lf 126458870415456)) (node (lf 11208532131) (lf 128107132035269) (lf 132507192090831) (lf 11208532131)) (node (lf 4094042157) (lf 62128917192777) (lf 141304291786944) (lf 4094042157))) (node (node (lf 10134659219) (lf 3825541145) (lf 14832853149) (lf 123155503644696)) (node (lf 6241394717) (lf 141300197695649) (lf 132506789159081) (lf 6241394717)) (node (lf 56628540203047) (lf 129207314784459) (lf 9372022478413690945710) (lf 56628540203047)) (node (lf 4228259887) (lf 5839151123) (lf 3293453) (lf 4228259887))) (node (node (lf 100615582834835) (lf 270248416591036442) (lf 105784551419033653416149022) (lf 105565599039546)) (node (lf 6375596059) (lf 13758931139) (lf 130857723322570) (lf 6375596059)) (node (lf 26940786647049) (lf 13758980293) (lf 141303419347153) (lf 26940786647049)) (node (lf 62125695688745) (lf 14497276054) (lf 3178785) (lf 62125695688745)))) (node (node (node (lf 13020446866) (lf 3959873587) (lf 123709622395033) (lf 3350935)) (node (lf 101715094446217) (lf 106115557187757) (lf 7181459491) (lf 128656283091016)) (node (lf 106113677893785) (lf 127008023044291) (lf 62129856897071) (lf 106113677893785)) (node (lf 129205167038635) (lf 14027448519) (lf 8523726910) (lf 129205167038635))) (node (node (lf 1433759) (lf 12349530262) (lf 1810525) (lf 3309933)) (node (lf 102815008776339) (lf 69823216672815) (lf 7584161895) (lf 1917034)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 132507192058031) (lf 2751766563)) (node (lf 11879686315) (lf 114912858317001) (lf 3187075) (lf 11879686315))) (node (node (lf 1220629) (lf 4362543129) (lf 53332690034767) (lf 105564391079976)) (node (lf 10537361557) (lf 1153027620096835744) (lf 131957033337000) (lf 10537361557)) (node (lf 96218610196643) (lf 129207314768067) (lf 62129856946225) (lf 96218610196643)) (node (lf 7449468971) (lf 1777861) (lf 3244303) (lf 7449468971))) (node (node (lf 118209782161559) (lf 103366643761306) (lf 436900847076180000) (lf 1523770)) (node (lf 10805829787) (lf 47833655337027) (lf 1941613) (lf 10805829787)) (node (lf 3837174995301750308872) (lf 14832771277) (lf 9445818464107210014896) (lf 3837174995301750308872)) (node (lf 11215908654132681343016) (lf 6510288983) (lf 3195173) (lf 11215908654132681343016)))) (node (node (node (lf 11275534473) (lf 32989107339284) (lf 52233044189211) (lf 3227975)) (node (lf 7969822190145161576584) (lf 103916332482716) (lf 495453140528414758) (lf 1753174)) (node (lf 864779649745649816) (lf 1646665) (lf 61030076833839) (lf 864779649745649816)) (node (lf 129205167022243) (lf 16040714439) (lf 2097407) (lf 129205167022243))) (node (node (lf 1204243) (lf 3825655833) (lf 6241869853) (lf 3342703)) (node (lf 837756402579759250) (lf 1581121) (lf 57731273269289) (lf 131956831289446)) (node (lf 11275640994) (lf 8560262142083443753096) (lf 131407411994831) (lf 11275640994)) (node (lf 11879686309) (lf 132505178579145) (lf 3260675) (lf 11879686309))) (node (node (lf 10268876947) (lf 101717107875993) (lf 69825498701911) (lf 105565330604086)) (node (lf 12684861589) (lf 5033746499) (lf 59930565173291) (lf 12684861589)) (node (lf 127005338443943) (lf 1679437) (lf 508966138500743216) (lf 127005338443943)) (node (lf 11879702699) (lf 1761367) (lf 3178773) (lf 11879702699))) (node (node (lf 819742003801809042) (lf 4362575931) (lf 123709890961617) (lf 139650460008506)) (node (lf 1318945) (lf 56630687899719) (lf 7315742765) (lf 1318945)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 9445818463007429755056) (lf 6789194545579406164104)) (node (lf 106114751783081) (lf 6510288969) (lf 3227943) (lf 106114751783081)))) (node (node (node (lf 147339658756124) (lf 1499191) (lf 423388948615217178) (lf 3211601)) (node (lf 50031738707987) (lf 69823350956091) (lf 131407143297191) (lf 139652339056726)) (node (lf 2885984291) (lf 3837319128084159971336) (lf 69826438291503) (lf 2885984291)) (node (lf 1417261) (lf 62128917192783) (lf 141304358904001) (lf 1417261))) (node (node (lf 1812127763) (lf 3825655833) (lf 15101305051) (lf 92369177608216)) (node (lf 4093878299) (lf 292766964886405152) (lf 7047028777) (lf 4093878299)) (node (lf 30239724216359) (lf 120410416455883) (lf 140203773452495) (lf 30239724216359)) (node (lf 15906349229) (lf 1080978823360118984) (lf 3178765) (lf 15906349229))) (node (node (lf 47832447000599) (lf 1531963) (lf 69825364451407) (lf 1490998)) (node (lf 2214846487) (lf 13624729795) (lf 495454789460115498) (lf 2214846487)) (node (lf 127005875364007) (lf 7315529805) (lf 141303419363537) (lf 127005875364007)) (node (lf 16040452263) (lf 396364601467912214) (lf 3227927) (lf 16040452263))) (node (node (lf 18143619768341) (lf 4094124077) (lf 1153045214430691488) (lf 1572928)) (node (lf 53330676293657) (lf 113812943986883) (lf 132507057873101) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 6577340466) (lf 8560118009301034123400)) (node (lf 132503030833321) (lf 14564384969) (lf 3309867) (lf 132503030833321))))) (node (node (node (node (lf 1335443) (lf 483379) (lf 15101272265) (lf 3211583)) (node (lf 3246879176145877778440) (lf 4362575901) (lf 6913024067) (lf 123158724870216)) (node (lf 106113677910169) (lf 127008023060679) (lf 69826572574827) (lf 106113677910169)) (node (lf 129204361732267) (lf 7449731143) (lf 2089087) (lf 129204361732267))) (node (node (lf 385055) (lf 279253966913847318) (lf 120960977551514) (lf 3318163)) (node (lf 102814874558611) (lf 69823216705591) (lf 1071984270166769830) (lf 128657893703776)) (node (lf 11476983971) (lf 114912455598217) (lf 132507192090799) (lf 11476983971)) (node (lf 7315267629) (lf 12396644407632502292552) (lf 141304291655872) (lf 7315267629))) (node (node (lf 10403094675) (lf 466985) (lf 15101305037) (lf 1245208)) (node (lf 6241361941) (lf 869298094524989600) (lf 131957033582792) (lf 6241361941)) (node (lf 10846928735012546469922) (lf 120410416439491) (lf 1974385) (lf 10846928735012546469922)) (node (lf 7449485359) (lf 6107586627) (lf 3326221) (lf 7449485359))) (node (node (lf 118207768879251) (lf 12617998506) (lf 1843297) (lf 109963645616186)) (node (lf 4228112407) (lf 13758963909) (lf 130857723322538) (lf 4228112407)) (node (lf 3837174995301750325284) (lf 14832738507) (lf 141303419314385) (lf 3837174995301750325284)) (node (lf 35737416605737) (lf 118761685827734) (lf 3211553) (lf 35737416605737)))) (node (node (node (lf 40134926082057) (lf 3959840787) (lf 1008925627905540248) (lf 3178821)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 1892455) (lf 131954818023496)) (node (lf 123705863938201) (lf 127008023109831) (lf 69826572574799) (lf 123705863938201)) (node (lf 102816082649251) (lf 16040730831) (lf 8523595838) (lf 102816082649251))) (node (node (lf 1695903) (lf 12282282134) (lf 53332555817037) (lf 3342701)) (node (lf 120407194820755) (lf 69823216672799) (lf 62129454243913) (lf 1966192)) (node (lf 3020234789) (lf 8560226109437932765320) (lf 140203907735759) (lf 3020234789)) (node (lf 11611234469) (lf 132505178595529) (lf 3195139) (lf 11611234469))) (node (node (lf 1677893651) (lf 3825541145) (lf 69825498701915) (lf 117659019165736)) (node (lf 12684861595) (lf 1153027619828400288) (lf 1925227) (lf 12684861595)) (node (lf 100616656707747) (lf 981897982156300482) (lf 508967238281003088) (lf 100616656707747)) (node (lf 4228243495) (lf 1810629) (lf 3260687) (lf 4228243495))) (node (node (lf 118208171532435) (lf 12550750362) (lf 436900847076114464) (lf 126456320278586)) (node (lf 10805829783) (lf 56629748359235) (lf 7584194667) (lf 10805829783)) (node (lf 101716168335525) (lf 15906513101) (lf 8892402629997261095088) (lf 101716168335525)) (node (lf 11216124835161333678124) (lf 53332287348761) (lf 3227941) (lf 11216124835161333678124)))) (node (node (node (lf 13423018121) (lf 30789681315860) (lf 51133398278171) (lf 3162443)) (node (lf 7969822190145161560200) (lf 105565801250972) (lf 468430992672604198) (lf 126458199326806)) (node (lf 1008911880453079196) (lf 57729796874311) (lf 69826438324303) (lf 1008911880453079196)) (node (lf 837765199746654370) (lf 1071971074416656582) (lf 17181958382) (lf 837765199746654370))) (node (node (lf 1543675923) (lf 466999) (lf 6510321741) (lf 3252619)) (node (lf 981871590655615122) (lf 292768064666533936) (lf 7584161865) (lf 131957099724906)) (node (lf 11544076450) (lf 1663051) (lf 131407411994799) (lf 11544076450)) (node (lf 12685025453) (lf 132506252353741) (lf 3293443) (lf 12685025453))) (node (node (lf 10537345173) (lf 106115288604825) (lf 69825498701903) (lf 109963377180726)) (node (lf 14832345237) (lf 5570650179) (lf 495455339820105802) (lf 14832345237)) (node (lf 127005875314855) (lf 6241755211) (lf 141303419363565) (lf 127005875314855)) (node (lf 16040468655) (lf 52232641470535) (lf 3195157) (lf 16040468655))) (node (node (lf 963857191877664914) (lf 4094124077) (lf 123709890896033) (lf 109964048269376)) (node (lf 53328528793625) (lf 56630687883331) (lf 7584194637) (lf 53328528793625)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 811091) (lf 8560118009301034123428)) (node (lf 132503030849705) (lf 6510288921) (lf 3162411) (lf 132503030849705)))) (node (node (node (lf 1417373) (lf 34638307581975) (lf 414381199000682522) (lf 3342673)) (node (lf 10404224882845128286226) (lf 35738356211743) (lf 130857454854342) (lf 1785946)) (node (lf 6644080675) (lf 3837319128084159954952) (lf 110620845065368920025317422) (lf 6644080675)) (node (lf 3020251173) (lf 53331750395977) (lf 141304358772929) (lf 3020251173))) (node (node (lf 3422740499) (lf 4362543145) (lf 123709890977997) (lf 100065759117336)) (node (lf 6241361947) (lf 141300197728441) (lf 132506789404873) (lf 6241361947)) (node (lf 56628003282983) (lf 129206509478091) (lf 140203773452463) (lf 56628003282983)) (node (lf 8707709976289488486564) (lf 1080987069898670284) (lf 3195149) (lf 8707709976289488486564))) (node (node (lf 47832446984211) (lf 33539064487963) (lf 69825364451359) (lf 126456051843126)) (node (lf 4228128799) (lf 111063963566275) (lf 131407546245323) (lf 4228128799)) (node (lf 1035923583082487970) (lf 6241755205) (lf 141303419363505) (lf 1035923583082487970)) (node (lf 1071953480082866342) (lf 423386749323493398) (lf 3162395) (lf 1071953480082866342))) (node (node (lf 18143619768329) (lf 4094124061) (lf 1153045214430625952) (lf 126456722931776)) (node (lf 10625612834976808796184) (lf 118210990497987) (lf 132507057873069) (lf 10625612834976808796184)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 7315628093) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 14564384921) (lf 3178801) (lf 132504104607917))))) (node (node (node (node (lf 1597587) (lf 417827) (lf 15101272217) (lf 3244351)) (node (lf 3246879176145877762056) (lf 499757) (lf 6913024035) (lf 1638472)) (node (lf 123705863954585) (lf 118211393151171) (lf 69826572574823) (lf 123705863954585)) (node (lf 102815948431523) (lf 7449862223) (lf 69826438225983) (lf 102815948431523))) (node (node (lf 647215) (lf 101717107859607) (lf 120960977551514) (lf 3342687)) (node (lf 120407060603027) (lf 69823216705583) (lf 130857387475110) (lf 131956428636256)) (node (lf 93469629776035) (lf 128107668906181) (lf 140203907735783) (lf 93469629776035)) (node (lf 7315234853) (lf 12396716465226540220488) (lf 141303352131776) (lf 7315234853))) (node (node (lf 10403111059) (lf 466969) (lf 15101304989) (lf 128653061865496)) (node (lf 6241624093) (lf 1153027620096901296) (lf 131957033582760) (lf 6241624093)) (node (lf 10847144907794660253730) (lf 129206509461699) (lf 62129856946281) (lf 10847144907794660253730)) (node (lf 3154468903) (lf 6107586579) (lf 3162383) (lf 3154468903))) (node (node (lf 100615985504407) (lf 12617998490) (lf 53332690051105) (lf 117660227125306)) (node (lf 6375596055) (lf 112163609419970) (lf 129758144315562) (lf 6375596055)) (node (lf 3837174991453258285064) (lf 15906480331) (lf 141303419314353) (lf 3837174991453258285064)) (node (lf 62126769446957) (lf 14430027926) (lf 3277089) (lf 62126769446957)))) (node (node (node (lf 145140366901257) (lf 4093943829) (lf 1794139) (lf 3227973)) (node (lf 7969822190145161576596) (lf 105565801365676) (lf 56631493189671) (lf 119861129461846)) (node (lf 123708011454621) (lf 1035941177416278210) (lf 69826572574767) (lf 123708011454621)) (node (lf 129204361715875) (lf 13893198023) (lf 17181958382) (lf 129204361715875))) (node (node (lf 1695919) (lf 1515577) (lf 6510321755) (lf 3285391)) (node (lf 120409073901723) (lf 96111964126363120197550110) (lf 7047274569) (lf 2080894)) (node (lf 1315075283132653602) (lf 8560262138234951729288) (lf 140203907735727) (lf 1315075283132653602)) (node (lf 12684992683) (lf 132506252353743) (lf 3219847) (lf 12684992683))) (node (node (lf 1946361877) (lf 106115288719529) (lf 53332690034719) (lf 1376296)) (node (lf 14832345243) (lf 9445602263833815416992) (lf 61030211084363) (lf 14832345243)) (node (lf 127004935774371) (lf 1053955576194228418) (lf 508967238281003056) (lf 127004935774371)) (node (lf 7449468967) (lf 1613973) (lf 3293455) (lf 7449468967))) (node (node (lf 118209782145171) (lf 1548349) (lf 436900846807679008) (lf 128655343566906)) (node (lf 10671579287) (lf 47834058006599) (lf 62129722712141) (lf 10671579287)) (node (lf 128104984289447) (lf 14832738501) (lf 9445818464107209818288) (lf 128104984289447)) (node (lf 11216124835161333661736) (lf 5973401673) (lf 3309861) (lf 11216124835161333661736)))) (node (node (node (lf 13423149193) (lf 32988704571412) (lf 423388948615282762) (lf 3195211)) (node (lf 1269787) (lf 35738356244535) (lf 495453140528185382) (lf 128657222615126)) (node (lf 1335331) (lf 44535120453641) (lf 69826438324271) (lf 1335331)) (node (lf 1053937981860438178) (lf 1712209) (lf 2089198) (lf 1053937981860438178))) (node (node (lf 1812111379) (lf 4362543159) (lf 6510321693) (lf 3187075)) (node (lf 1286173) (lf 292768064666533920) (lf 7584161833) (lf 139654083887216)) (node (lf 1368103) (lf 12175256455500821782594) (lf 140203773485263) (lf 1368103)) (node (lf 12684992677) (lf 132506252353737) (lf 3350935) (lf 12684992677))) (node (node (lf 85772108734610) (lf 101717040758936) (lf 69825498701855) (lf 117659958689846)) (node (lf 14832607389) (lf 13356277955) (lf 495455339820105770) (lf 14832607389)) (node (lf 127005338427555) (lf 7315497035) (lf 141303419363561) (lf 127005338427555)) (node (lf 11745452199) (lf 423386749323591750) (lf 3277077) (lf 11745452199))) (node (node (lf 963870386419851410) (lf 4094124061) (lf 1153045214430691536) (lf 117660629778496)) (node (lf 35736342732825) (lf 56630687948871) (lf 7584194605) (lf 35736342732825)) (node (lf 8560081976655523119240) (lf 1695823) (lf 811059) (lf 8560081976655523119240)) (node (lf 132504104607919) (lf 5973286937) (lf 3195179) (lf 132504104607919)))) (node (node (node (lf 1679517) (lf 279253966913945638) (lf 423388398255423514) (lf 3195229)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 130857454854310) (lf 131956025983066)) (node (lf 2886000675) (lf 128106595147973) (lf 132507192090855) (lf 2886000675)) (node (lf 4094009387) (lf 62127843418185) (lf 141303419248833) (lf 4094009387))) (node (node (lf 5570224147) (lf 4362543129) (lf 123709890977949) (lf 102264782405656)) (node (lf 2214830101) (lf 141300197728433) (lf 132506789404841) (lf 2214830101)) (node (lf 56628540153895) (lf 120410282221763) (lf 8855513644349823500462) (lf 56628540153895)) (node (lf 1433647) (lf 6107619411) (lf 3244301) (lf 1433647))) (node (node (lf 47832447049751) (lf 279256166205636650) (lf 69825364418639) (lf 128655075131446)) (node (lf 6375612447) (lf 178125984538690) (lf 130307900137643) (lf 6375612447)) (node (lf 1035927981531652258) (lf 7315628109) (lf 132507191877809) (lf 1035927981531652258)) (node (lf 1450033) (lf 119311441649815) (lf 3195163) (lf 1450033))) (node (node (lf 18143619751945) (lf 4362575917) (lf 1153045214162190496) (lf 128655746220096)) (node (lf 10625756950164884652056) (lf 127007083520195) (lf 131957301805228) (lf 10625756950164884652056)) (node (lf 1400875) (lf 6375989323) (lf 884828) (lf 1400875)) (node (lf 132504104607913) (lf 123709622509769) (lf 3211569) (lf 132504104607913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae634983eb0d41 0x1aee35484ab0d59 0x1af611a82410ca5 0x1afe1f583ef0d09) (w 0x1afc34883f30d05 0x1afe12980928d07 0x1722360c5c90051 0xc01485ad0c72)) (q (w 0x1b160a081430d87 0xbec363c34505b9 0x1b2618283e085f7 0x162a365c2810b01) (w 0xd2421046cd854a 0x16a431b85ba8d9f 0x139a368c0030036 0x16a400146d38696))) (q (q (w 0x16be2d785bc8dab 0x1b662e486d78036 0x1b6e29c85370061 0x8a36ec3430045) (w 0x139427481bb06ce 0x1b7e02d822086cf 0xc2370c0b10845 0x14a401846e3815e)) (q (w 0x14f41c980308dcb 0x81413c82108dcf 0xf961fd83e48dd3 0x128a309c6350c25) (w 0xc141f246eb860a 0x17ce31a85f287cb 0x162a376c2f10921 0x10ec21146ef8a0e)))) (q (q (q (w 0x1bce1fc83e28de3 0x160a37ac44d0b19 0x7fc16646f784e6 0x1bee28685888df3) (w 0x1bf61eb83850b11 0x162a2efc6390bbd 0x177237fc58d070e 0x144424c45dd8c6e)) (q (w 0xdf61be85888933 0x1272380c45508de 0x114c2c64703860a 0x1c1e0aa849e8e0b) (w 0xc3a384c5190b11 0x112420c470b85ae 0x9e4130470d877e 0xa42db85d08e1f))) (q (q (w 0xdf22e8c6270b6f 0xbcc248437d86f6 0x1c4624184ab0c4f 0xabc2e6862f0c11) (w 0xa7c2c645cd8052 0x1c12389c4530c13 0x14a424e4715854a 0x1b9629586e48e2f)) (q (w 0x127238cc5270ad1 0x34043471b8606 0x1c5a38ec243010f 0x93c1144717861a) (w 0x14ac0ab849e8e3f 0xa4400e828e8e43 0xa4631b8614851f 0x14742e786250c61))))) (q (q (q (q (w 0xa042c146158052 0x1c8e17983d68c63 0x1b52392c26f0595 0x16ec00d45ab8b56) (w 0x1c9e0aa822c8dab 0x1ca610282710421 0xcda395c04f0425 0x1cb626d84d706ae)) (q (w 0xa2397c2030441 0x18e42d646d98db2 0x3dc02780808b5b 0x3de1e085aa8103) (w 0x154a398c5110925 0xe8c2a647338746 0x1cde22985888e6b 0x10a239cc5110921))) (q (q (w 0x564251473b869e 0x1cfe0ac84a68e7b 0x6c19b82910b75 0x16ee07a846e8523) (w 0x15b23a0c5050b11 0x16c1ec47438a02 0x1d1e07d846a8e8b 0x1d1a3a4c13f0925)) (q (w 0x80c108474787ea 0xe8c1f984688e97 0x1d3e13c85828e9b 0x1cea3a2c3bf0e89) (w 0x15fa39dc0070162 0x172c014475189da 0x1d4e10e84968b97 0x127a3aac29b0b15)))) (q (q (q (w 0x1cc1f34757829e 0xf9a3acc0070616 0xfec364475b80b2 0x25402180768ebb) (w 0x81410840778126 0x1d8616c834e8ebf 0x19422e3c6370b8d 0x16423b1c2050406)) (q (w 0x9cc33f47658a5e 0x19c11547678cde 0x1dae230858c8ed3 0x304235476d855a) (w 0xf723b7c4370b06 0x564116477185e6 0x1dce0aa871e82b3 0x17f23bac1550451))) (q (q (w 0xd9a2fec0290b8e 0xd9e1368265019a 0x15c62cf83b70ae1 0x1dde248857507b5) (w 0x3c608480af01e1 0x9923bcc1230269 0x11342c4477b8326 0x1dfe28885888efb)) (q (w 0x124a3c0c3b108f1 0x15fa0a0c141090e 0x4941324783885e 0xf7417484a08f0b) (w 0x183a250c5010b0e 0x16bc2ff460f8c6a 0xa2d7c1eb0036 0x53c09a45ad8b5a)))))) (q (q (q (q (q (w 0x1e2627685808f0f 0x170a055c0ab0015 0x99a2e1c01b0c4a 0x314109478b8156) (w 0x13c14482128f1b 0x1e4622b858c8f1f 0x73c10f4793855a 0x10d400d479583a2)) (q (w 0x16042bf8289050e 0x1e6614485828f2f 0xb4416f479b886e 0x1dda168c31b063a) (w 0x171c014479d85e6 0x1e7e06285828b8f 0x1e8627d84fd0045 0x1e8e29285230061))) (q (q (w 0x6a3d2c3b508f9 0x16f43cb84f309e2 0x145401485c90c72 0x2bc13345bd8f36) (w 0x1e5e00880948b93 0xe52119c2330dbd 0x4419847a78692 0xd2429984e28f53)) (q (w 0x15ac1c685728f57 0x5ec0dc8778871b 0x48c0af477982fa 0x57e00880928247) (w 0x4bc2d486370bd1 0x16a624284870006 0x1da22f4c3630ec1 0x120c24c476184a2)))) (q (q (q (w 0x1c4628187108933 0x1dc2040c23f0101 0x16c4001476987de 0x16ce2d980028b63) (w 0x6a001c5b50005 0x16fc00d45b58b82 0x6e2e2801a8b7f 0x17d2014c5cf0051)) (q (w 0x18dc30145c18c6e 0x173e31c85d48b8b 0x17da2eac6390bd5 0x18e430b45eb8c72) (w 0x17de31c861e8beb 0x176a301c6390c51 0x18d42f645db8c6a 0x16c631a85b08bdb))) (q (q (w 0x16d22d9c62f0b65 0x189400145b58c5e 0xa631280288007 0xaea00dc60b0035) (w 0x13a2124c0fb0492 0x13fc305c4e30362 0xb64171861789c6 0xfac1fa864085c7)) (q (w 0x1896037822a8c3f 0x187c34883f10c85 0x1a841fa86448c3f 0x18be27686aa8c53) (w 0x1ab231ac2a50b19 0x140c26a462f8c5e 0x18e624187308c6f 0x1392320c4bd0939))))) (q (q (q (q (w 0x129a321c1930f42 0x340b5473182ae 0x16c1ee4771849a 0xe841cd86d88f5b) (w 0x1ebe0c983668737 0x19223d8c20b043d 0x19ea324c245046a 0x91432547b38536)) (q (w 0xefc1ec464b8482 0x1b042fa83388f6b 0x1ee6122864e8f6f 0x1a4a2efc5df0d81) (w 0x1eee34e86a10892 0x1ef607e85b50bcd 0x2723dfc5db0b95 0x2e606d803b0172))) (q (q (w 0x1b422efc5df0139 0xa9c36c409b8136 0x78c2a847c18552 0x1f161c583b88f87) (w 0x1f1e0f4823d0569 0x5ac0b481190291 0x1f2609682108293 0x1ac115427584ea)) (q (w 0xe761ce84688f97 0x12243e6c3c50af5 0x1f4603583e28f9f 0x3ec04243fd87fa) (w 0x12ec34347d3801a 0xe8c282854c8fab 0x1f6614d858c8faf 0x9d23edc3c70b61)))) (q (q (q (w 0x147c24e4275840a 0xc76006831c8fbb 0x1f7e26b835709b5 0x4ba3f0c00d02d1) (w 0x62427247e38bda 0x1f9e1be84688fcb 0x5920e5c1cb0db1 0xc23f4c1c5039e)) (q (w 0x12f438147eb861a 0x1f9e22a87e68e07 0x1c223f6c18304c5 0x117c37e47ef88be) (w 0xdc2f0809e8dfb 0x81413a82130b6a 0x9d409586d08fe3 0x16f42c446d18ebe))) (q (q (w 0x1b042fd84550306 0x4ac36b85c304c6 0x9e43af82750fe2 0x1e6c15382a9040a) (w 0x1fce207874f086a 0x1fd62e1862b09f1 0xdf421a87bd08dd 0x1fca3fbc4550fce)) (q (w 0x1fdc36047f3848a 0xff432647f78dae 0xfc03047f988a6 0xe723fdc3dd07ae) (w 0x1fcc327439d886a 0x145c28784f88fe7 0x170c360862b0b16 0x160421a82750dae))))))) (q (q (q (q (q (q (w 0x115422b82790e9e 0x18ae122879b0b1a 0x97c2c581a70395 0x160421a82050ebe) (w 0x115c3cd82790e9e 0x1f8c2df41cb88aa 0x72e0e5858c8ffb 0x192412387f90c75)) (q (w 0x1fcc31581cb0b1a 0x188c13a801a8397 0x1882311c35f0872 0x1e3c310c4390b6a) (w 0x1d3c2c0835f04ea 0x1a82315c20504f2 0x3843f841cb8396 0x39406e80848c77))) (q (q (w 0x72e0e586ae8c93 0x3f607e85c70bc5 0x1fce34e842f0e9d 0x104c2c641cb8396) (w 0x72c35047f984c2 0x1ffe1b083b88397 0xc6a400c0ad0015 0x1f0a401c37d070a)) (q (w 0x68412f47c38a1e 0x2a402c27b0b02 0x9dc395480785b6 0x4ac10a472b840a) (w 0x202e13882609013 0x1e32406c35f0dad 0x2a13bc20504ee 0x11402b480f814e)))) (q (q (q (w 0x56c25348118196 0x12ec00688029027 0x11ac3f380fc9007 0x14cc29a8030902b) (w 0xe7c277854c902f 0x13be2e08182873f 0x60a138c2710f8d 0x1ba431d82630256)) (q (w 0x170c2fd8279040a 0x1f1e0e181688c77 0x206623480df08e1 0x206e16c836305cd) (w 0x4e624381390925 0x16023e8c4030fa1 0x18cc13d851d09e6 0xa9c15485b70f82))) (q (q (w 0x16de037800a8a3b 0x1602319c1a70b01 0x9ee13d881d89ee 0xb7e16f860f0b7d) (w 0x10dc40fc27d0b05 0x10d427a857e9043 0x9ec41086d51047 0x12442ba83d6904b)) (q (w 0x209e1ff86c88aeb 0x18723fdc3ef0ff5 0x20ae1d288298036 0x5ac0b381c103d9) (w 0x3e2dc800e82cf 0xb222dcc5050b15 0x162a416c11104a2 0xa9e153882f8a1e))))) (q (q (q (q (w 0x11ea231c5d108c5 0xbbc28e45d18222 0x1624062843105e6 0xefc1f7874f07ae) (w 0x10c421987c08a3b 0x9dc27a87c09063 0x9d413c874f0b02 0x163412285890a1a)) (q (w 0x116c31148338d5a 0xd7c12282770f82 0x188e3a782790b02 0x18ec2e084130fd9) (w 0x9dc10282790daa 0x1fe407187f08827 0x13b4095841304c2 0x844153827709ea))) (q (q (w 0x9143a7858104f6 0x20cc3568279040a 0xa9e01485fa81c7 0x60a08ec11d025d) (w 0x193a0cec11b033a 0x7f42b7441381c6 0x10e02180568c77 0x19ec32d882d0c89)) (q (w 0x2541db80168fdb 0xa4c06b80d30902 0x44412882cd036a 0xa4e22c8692802f) (w 0x16223f8c1ed0291 0x200c418482d88b6 0x188c2c4874f0c56 0x20ce21584769063)))) (q (q (q (w 0x20d62cf83b70e9e 0x9d434383f71061 0x20c62328243106a 0x104c0e5859f0fda) (w 0xa6c33d829b054a 0x20de28f849e906b 0x1a4c311851d0c55 0xfe413a82130d0e)) (q (w 0x8142328243080a 0x101c322427584f2 0x20d413ac2750a3b 0x188e20985450396) (w 0x72a315c45b0e11 0x188c14784131062 0x5c322483184b6 0x167c152865b1062))) (q (q (w 0x72c12d8623051e 0x15140e582750826 0x82410940178826 0xbac1ed4275809a) (w 0x73411142eb8782 0x3a436046238442 0x1ca41ac3831063 0x16742c9407381de)) (q (w 0x20ee36b88349073 0x10a406b83650045 0x15dc108483d8846 0x71c08f8180907f) (w 0x21060758478838f 0x6be13381af04d9 0x11461f684510f59 0xcc216bc2d70621)))))) (q (q (q (q (q (w 0xbdc36147ad876e 0x1742d8484385ea 0x211609f84850446 0x25404880ed0229) (w 0xe9c07c8470908f 0x212628f870281f3 0x162a425c19109c9 0x1602426c2ab0f2a)) (q (w 0x117c37d484f84f2 0x143422a85888df7 0x214e04b826690a3 0x128611181370941) (w 0x163242ac2871039 0x215e156822101ce 0x160a42cc5150b8d 0xbbc1eb485b8856))) (q (q (w 0x17c110485d88be 0x17e1018231053a 0x9b2110c2810569 0xe0c248429d8322) (w 0x9fe13f87c890bf 0x154209dc13b043d 0x70415a47c98746 0x42423c4861839a)) (q (w 0x21962cd859090c7 0x219e12881110589 0x164a3e5c2510f95 0x1632434c5970aae) (w 0x165a435c0dd01be 0x11241ec486d8a6e 0x11642c6486f877e 0xea61be83a890e3)))) (q (q (q (w 0xf62439c3af0ad1 0x77c2b6487588b2 0x21e6288858a90ef 0x160a43ac3bf10e9) (w 0x1c1a43dc2850866 0x3bc03a487d897e 0x212e29a884a90ff 0x1d2a418c37b1061)) (q (w 0x6640de4881846a 0xd601a85aa9107 0x1622046c4090119 0xdc4173488588b2) (w 0x80c118821e86e3 0xedc2cf8480910f 0x21ac0e286c08903 0xada444c58b0dfe))) (q (q (w 0x171436a488b88ce 0x171613c8287055e 0x12fc446c153093d 0xedc2028476911f) (w 0x38405e85de9123 0xe5220fc41f082e 0xf143ed45df8a52 0xdcc06b8022878b)) (q (w 0xcb6009832c81af 0x165a3edc1c3105d 0x7fc2b5482f8a72 0x202610388089127) (w 0x862414c829074d 0x9aa3cfc2890f3e 0xd2c21048958162 0xdec1c3854c912f))))) (q (q (q (q (w 0xe1e139858086f7 0x207244cc51b0b15 0xaac2c542838506 0x79c2a7481d8a1e) (w 0x8dc11241e789ee 0x13de07283d8844b 0x314310489b8b1a 0xefc22c8722913b)) (q (w 0x227e06182b68e47 0xc3a450c50f0aa1 0x6a415d48a385b6 0x1c02b48a5834a) (w 0x8ce101823280af 0x1142453c2030445 0x8a217bc5c705ee 0x64c27248a9829a))) (q (q (w 0x22b61f5886e9157 0x20c2457c4550e11 0x12e43eb48b18dae 0x1f5e3ed88a08973) (w 0x11a2450c20900a1 0x1d2a459c44d085e 0x21fa3a5c2810462 0x1c6c018487f808e)) (q (w 0xcbc1c583328e37 0x1ce02380728717 0x223a451c38f1145 0x120c39c488f8a56) (w 0x1dc625d87708e73 0x72a11ec23d04fd 0x58400b427f8b0a 0xa0414485c4802f)))) (q (q (q (w 0x22d603883e28b8b 0x5ea45bc1db0061 0x440be48b98022 0x13ac271862e9177) (w 0xc0618083e0917b 0xd9a069c0d30529 0x54411443678322 0xe241b083bc917f)) (q (w 0x230e0c682649183 0x19ea462c5390061 0x11c05948c78c62 0x232e3a7866a9193) (w 0xb6e19582db0621 0x10a421080cf0165 0x233e1b2834e919b 0x105c0e883810c29))) (q (q (w 0x802468c58d0b12 0x42423d48d38356 0x1ffe1c487fe91ab 0x15ca036c06d0015) (w 0x47c27748d78986 0x2f427686d510c2 0x1ec4130825f06be 0x82c37b838704f6)) (q (w 0x167c449427384e6 0x1ec626188b889df 0x177e18683af0bbd 0x158e23d856308f1) (w 0x165a430c0ef1191 0x130437548b98a7a 0x10fc05184228dd7 0x65a464c3430046)))))))) (q (q (q (q (q (q (q (w 0x12521a3c009068e 0x65224ac13f0966 0x65627384e303b2 0x12ce22284470045) (w 0x994273c1d90b2d 0x236e067886091b3 0x88a139c23704e5 0x8b224ac4950aee)) (q (w 0x164a46ec591116e 0x8fc13a48df8b32 0x9b406680b4847f 0xe4c01888d903b2) (w 0x1bc038859707c2 0x4d2470c6f307f2 0x11040114135836e 0xc0c25248e38886))) (q (q (w 0x8a472c4bd0a52 0x99c0c588e78152 0x12c435448e984ca 0xa2c01148eb8c9e) (w 0x159423d428d851a 0x63e0c780308acb 0xc2139c29704e5 0x143441648ed8a5a)) (q (w 0x1c7c00b864c905b 0x1a6c2c586cd0cae 0x8143fc874e8c9b 0x111c3d0469b84f2) (w 0x191c125867e8e3f 0x2224061880c8ff3 0xadc3658631034a 0x1b720d2c2810442)))) (q (q (q (w 0x88621184210152 0xade2b385610379 0xc22b3c51710b1 0x20a36ec53b0a7a) (w 0x11e2406c24d001a 0x34600f80d10776 0x65242cc52f11d9 0x149c43241958696)) (q (w 0x17b62f685be90cb 0x1b72444c8b70945 0xfec18048ed80e2 0x2762ee809c8603) (w 0x26a3eac7d50c9d 0x1a401840998132 0x14c629885968137 0xefc22483eb07ad))) (q (q (w 0x7fc25f817a91df 0x4f4289849291e3 0x23ce077826c8a27 0x1a8247ac3590c41) (w 0x23e634988f788a6 0x23ee35584830d51 0x1adc34c84530d4d 0x1a8c22986948d6f)) (q (w 0x23fe2cc847691fb 0x240635585110d51 0xbcc39c49038b16 0x1aac34986a90d0e) (w 0xc9c18f83e0920b 0x1c3e102870e920f 0x19aa065c0cb0165 0x167c2b749098396))))) (q (q (q (q (w 0x1adc28388fc8adf 0x49a35bc58d0b16 0x9e4335418d831a 0x242e31788fd8b02) (w 0x19ea486c1e90cf5 0x18bc2c0490f8502 0x11602280ca9223 0x1d2065c0b10015)) (q (w 0xc1c0054913808e 0xf8c1f0803100de 0xc1e11a865a80df 0x19f2037c3f900dd) (w 0x202a48ac67f10f2 0x1c44340480b840a 0x19d633b86750cfa 0x19de21083490061))) (q (q (w 0x15fa48bc6e10015 0x12400549198c5e 0x19ac37b867a8093 0x2476093800a9237) (w 0x18fe333805b0c7d 0x1e9a21fc43f0045 0x144435a47a78a6e 0x1414358491f8d66)) (q (w 0x19ea48fc91f0a0e 0xdbc2104297852e 0x19ea173c81b05ce 0x246a1b7c66b1016) (w 0x21a4484480b8856 0xc2490c2e70986 0x1ecc3354923815a 0x4cc0cc82b68f67)))) (q (q (q (w 0xa3c01180b3000a 0xbc44884790192 0xe2419384c3005a 0x108c17385e906c6) (w 0x666490843b0842 0xade193832308ed 0x130c484859f0876 0x666434819905ce)) (q (w 0x15ba1c4c9010b11 0xc2295c52b03ee 0x206c271492183ee 0x249e3f2800a924b) (w 0x206c264851f09c5 0x249e49380229253 0x199c33487370ce5 0x29c21146738396))) (q (q (w 0xc400581850046 0x13941a48343031e 0x249a495c7a309c6 0x108c493c0a3015a) (w 0x19ca496c4210686 0xc7c19383e1056e 0x24ac49685010aae 0x66643481991252)) (q (w 0xf340cc84c305cd 0x63e0c784e48333 0x1202339c27904c5 0xe442f449298212) (w 0x24ae2cb84210bd3 0x8a411682531225 0x242a489c03102a2 0x14c4484492d8332)))))) (q (q (q (q (q (w 0x24264968199098e 0x19ea497c4c105cd 0x19ac32d86ad04e6 0x8d413a85a89263) (w 0x1aa432288810926 0x4dc0a685a98cb6 0x4c40de812704de 0x8c005819b03f2)) (q (w 0x3bc05180ad011a 0x13842d3803101d6 0x165c2c985010a72 0x12a42108423079e) (w 0x1e9c172832902c2 0x664262831f0646 0x1e9e4968909125e 0x14e4499c18509c9))) (q (q (w 0x1e9e1e687a6926b 0xdbe35787b306dd 0x2c0c781d50596 0x33405380c90062) (w 0x75604b85a10146 0x51c10e82f50eed 0x17e400185f3028a 0x98408f81830bf6)) (q (w 0x16a4335864d04c6 0x14040ed826f051e 0x61401984e5037a 0x2cc3b181bf03e2) (w 0x58426689130062 0xe254819b012e 0xce0158541124d 0x6f40b98255051d)))) (q (q (q (w 0x13940ed81f10006 0xdba001c031030a 0xc09a8171058e 0x25c2d084c50652) (w 0x664496803103e2 0x452001c0b3000a 0x456046809104aa 0x187a0a3c131024d)) (q (w 0x8c4308003022a 0x108c1a4803303aa 0xf341e783e10842 0xca419382e50f4e) (w 0x242449784c5063e 0x2a001c199125a 0x8d41094033831e 0x196a0b8c661022b))) (q (q (w 0x24d40184115822a 0x3ac06481738046 0xc9c191834308f2 0x1b3c17384210846) (w 0x1b3432d41d58876 0x87635781f18cd6 0xc7e11a82470c79 0x61427285010439)) (q (w 0x8c43080310456 0xd0c23c80c90586 0xc9c19185a30692 0xb9c15b84210846) (w 0x24b400181d50876 0xc8c42041858332 0x6141738423064e 0x1622001c0030876))))) (q (q (q (q (w 0x1cc40054185923e 0x243432741998062 0x5ce407817283ab 0x197432f87110cad) (w 0x8a161c6550cc2 0x7240c143238146 0x27a0c1c26304c2 0x2472193c25f01c2)) (q (w 0x1882194c4e5116e 0x114c333436f84ee 0x156423e45418cd2 0x108c49380eb0aae) (w 0x168607783e68ab3 0x153a023c0470015 0x30c15d45a989da 0x8a4044822c8c7b))) (q (q (w 0x19c437b86808c9b 0x160c2bf876709da 0x12e625c86aa8cab 0xc20c6c18d0061) (w 0xa7c33d46579096 0xa7c481465d8cb6 0x9b232fc65b0cf6 0xa043c446618326)) (q (w 0x1cc6101865a8def 0x49a3bbc4930d51 0x9bc48847a7830e 0xb94011818704ca) (w 0x24bc21180a90996 0xc21180b10016 0x203c25e82e6901f 0x210648b8002901f)))) (q (q (q (w 0x242601880af04d9 0x1eac42588410326 0x239a3d5c003101e 0xd8e210842306c6) (w 0x1abc48185870eed 0x4dc3d3477791f6 0x6dc35783890eee 0x12a41b1818704ca)) (q (w 0x1eac49580031082 0x1b840db8328830f 0x62c132818b015e 0x108421182210692) (w 0xc2001c1870006 0x1d2432741879186 0x5440ee43298cb6 0x19ec304865a83bb))) (q (q (w 0x1dde137858086c7 0x11e214bc2970cd5 0xb6421045658aca 0x7dc16540038006) (w 0x9940e982c685b3 0x1aac37b867a83a7 0x141435647a78d5a 0x19d633a867e8a0b)) (q (w 0x9a2001c3cd0005 0x12e435047ab851a 0x6f225cc64f0d0e 0x4cc407c1fd051a) (w 0x4ce146818b0ef6 0x1d661f084010eb1 0x210601880af0851 0x230e32581a51229))))))) (q (q (q (q (q (q (w 0x160a1a2c3450061 0x148c27148e7850e 0x14941b345238692 0x10f621e843e921b) (w 0x99a17dc2fb0015 0x238a21fc1af107a 0x20f605886e1035e 0x1084054833f0045)) (q (w 0xbf416e49158846 0x247e4718422923b 0x6c614581b104c9 0xa3421384df04d5) (w 0x137e146826684d7 0x1f1a06fc0df0109 0x81412f47c7827a 0x39c06f492784f2))) (q (q (w 0xbcc3a9879c81bf 0x7ac2a8475387de 0x24b624284908f3b 0x2a031c0630015) (w 0x824421433f867e 0x118c1ea857b0242 0x16240e6838301d2 0x103c28886390e72)) (q (w 0x230c47d84650d52 0x23e2090c4a90d56 0x8a4116825900d6 0x14442c4865f0242) (w 0x1aac3548639026e 0x144419441218952 0x1732194c6a911f6 0x21e41c180e9002e)))) (q (q (q (w 0x193c2c487390a26 0xca410d88fb0a22 0xacc25486ab0d52 0x71c26d41218242) (w 0xedc1ff84768653 0x3ac064811287ab 0xcdc2fa861087ff 0xcde3ef82d305f2)) (q (w 0x160a308c86b08dd 0x2a32fc285113e 0x1b4e0c587e50da6 0x1f7e21b82850b05) (w 0x115422b86c10dae 0x3e630c80f88fcb 0x162c0e181cd02c9 0x14c00541658fd2))) (q (q (w 0x44c0c783d100a7 0x167c06480eb0006 0x1b3c44b85610aae 0x10ec37888910aca) (w 0x1b4c11040c9880a 0x62c27241138dc2 0x162c280811311c6 0x11041ba41138242)) (q (w 0x13ec1a183b305ca 0x32606484c886eb 0x155e1ba828d11d1 0x2472135c0a904d5) (w 0x22943f245618696 0x18c41508467086a 0x1a8433d81130d96 0x48406481cb0cd6))))) (q (q (q (q (w 0x882089c64f048a 0x44c099856591c6 0x72c33584c906ea 0x2282089c1210192) (w 0x79411e82190492 0x180c21a84f9025a 0x1b2c14086310b9e 0x146c33d82a30d82)) (q (w 0x16242ab87090b1a 0x914335879b0226 0x151406486a10396 0x1aa409084cd0992) (w 0x9ac33540c98c9e 0x238c365884f0cf6 0x32427584fd0f42 0x326264812106ea))) (q (q (w 0x187436083a70b75 0x11b2089c01b0dae 0x2434018412190d6 0x148c48688408267) (w 0x20f400542498696 0x2254098800a84d7 0x160c33d826f101e 0x2bc09943758c62)) (q (w 0x155e21584230d9e 0x155c010818b06e9 0x92606482490aca 0x13ac2bf842b0441) (w 0xb3a110c24909fa 0x15ba124c2550222 0xb3e08484750f46 0xdd609881890379)))) (q (q (q (w 0x15643d189330ced 0x86010843b112e 0x1d3c42784350fe9 0x19ac01086a11042) (w 0x88426685450336 0xc4292818e8043 0x26004819488eb 0x29c005852308e9)) (q (w 0x10841a180230146 0x8400488e3123e 0x13ac47e40098442 0x1602004c2210012) (w 0xa940e384f3033e 0x17cc396811f028a 0x3a42e585eb0bea 0x7341c1883505da))) (q (q (w 0x1aac31c873910f2 0x23ec35489010d0e 0x584254840f0012 0x241c480c90986) (w 0x22a4312800a8013 0x17d40e3872c8043 0x1dfc35540a78bd6 0x47e14682ca8193)) (q (w 0xa2c146843d0f49 0x2600486ae828b 0x210a0cac915122d 0x81c10484910542) (w 0x84c23081a50aee 0x141c12082810b12 0x1aa4356867b0d26 0xf44190804b07c2)))))) (q (q (q (q (q (w 0x10ec25482b708ee 0x242d184c5080a 0xa8441187e4838f 0x141c35081e70b16) (w 0x1aa433d85070b12 0x2425481c70d5a 0x1bc40888810838f 0xb941d883d108f2)) (q (w 0x22c20f3c4050876 0x162c0d187db06b2 0x68e063854f0a9a 0x108c14680ef0089) (w 0x15401181f9058a 0x254049843b03ce 0x95420580110222 0x15fc0d185808127))) (q (q (w 0x20441e8800309d6 0x24c21d84050846 0x1aa435685070952 0x2426384c5038e) (w 0x1ab435485070b12 0x18043ce40938012 0x1582014c0290736 0x93c01086ab120e)) (q (w 0x20743ed865b0b52 0x162442884570052 0x58425488550f36 0x1ab435485070566) (w 0x71c00484c5098e 0x1622010c0930d42 0x1aa4283802111f2 0x2600480930d5a)))) (q (q (q (w 0x1aba010c60b0ac9 0x206436040098012 0x163a014c50b0a92 0x21a400440938b32) (w 0x213c3658662812b 0x71e3d7800a8347 0x11f20f3c2550599 0x166c2c94221821e)) (q (w 0x861a480208517 0x138a15bc3650851 0xc861a480090a6e 0xc8430b83730841) (w 0x25400485370692 0x101402283d08643 0x24621c1c43b0de2 0xc8448543898856))) (q (q (w 0xe1c3404321812a 0x1d9c26a85030ce2 0x10ac46543878b02 0x209401a88a68737) (w 0x196c1838115090a 0x124c356866b0d42 0x22a40a381370ec6 0x7e40de826f057a)) (q (w 0x2c01181170262 0x28c1a184dd09c2 0x225c2118421015a 0x140429c80310736) (w 0xb1201ac4a90b2e 0xd435443b183f2 0x25426383210b4e 0x5bc1ba40358012))))) (q (q (q (q (w 0x2c1478131024e 0xc1c188c9015a 0x225c37884dd09c2 0x16742cb843b0842) (w 0x13142638009006a 0x10ac2bf4003812a 0x254001890a806b 0x18da001c0090b26)) (q (w 0x63c0b9416f8906 0x10f4464842082e7 0x199c388866e831f 0xc8633686710cca) (w 0xdd6016802b0a7d 0x19ea1c1c7e30bf1 0x1b7c32344758482 0x12142d844c58d2e))) (q (q (w 0x108446d842889c3 0x148e48086ae8a07 0xf8c1f088a30a05 0x1ab428386ae8a4b) (w 0x3de1e180f68aaf 0x1b022acc0370305 0x95445d45618a12 0x35e0dd80d68acb)) (q (w 0x1d920ddc02f068d 0x56c3f543478b36 0x16ee12288088b47 0x19ca2fcc3f907c1) (w 0x14e40e3460b840a 0x144e2418512838f 0x34224ac13f0929 0xc2c3ac40d181aa)))) (q (q (q (w 0x5162cf814481ab 0x200a00bc585002d 0x119413f462587ee 0x198e1fb880c8c6f) (w 0x1d4a338c5850d6d 0x121c4224673895e 0x16f628b85bc8d03 0x1ade20583b70f51)) (q (w 0x8c614f82310349 0xa7e2c485010f5d 0x6440e3834b09d1 0xd2c42041c78a72) (w 0x2bc330802b04d6 0x71c058829c84d7 0x13a61358031038f 0x1532330c26b0061))) (q (q (w 0x24b21d0c4f50742 0x6bc0cb42f585ea 0x198643686608da7 0x108a256c4ad0f91) (w 0xef2214c429119e 0xda6198832f06d2 0xef60fa815102f5 0x2bc0d7843d0845)) (q (w 0x1c4605784228dbf 0x19ea396c48309ad 0xe3c19547538d96 0x10fe057843e871f) (w 0x128e25188b70939 0x141635585050d5d 0x127c0ab81251211 0x666444819882af))))))))) (q (q (q (q (q (q (q (q (w 0x128a363c3090d8d 0x108421180af100e 0x10fe21f80308947 0x2c437082b70e75) (w 0x62c27e84e48163 0x1b860578428856f 0x1a4c32d82330c89 0x75c0ec849e8467)) (q (w 0x1b4e369826c83af 0x1b4a390c7210061 0x56c252473b8056 0x14ec184849c8eb3) (w 0x1d9e45c80308613 0x55e018853d02ad 0x8229ec5351119 0x1b1445340218a6e))) (q (q (w 0x1e9643f822c8f3b 0x210216bc2d706d1 0x7c43043098612 0xda6281834f0852) (w 0x84a214c28d04c9 0x243c08a45038502 0x1ea62d38592822b 0x165c29d88b9087d)) (q (w 0x1ebe2938596887f 0x22e4173881b0611 0xc26363803085cf 0x1ab434387350d41) (w 0x14042cb46c78c5e 0x68a3e4c4a90d8e 0x1f242c9859d0c5e 0x5b40de443f887e)))) (q (q (q (w 0x1a1a3e4c1f9058a 0x1fa635687e3896a 0x108c25180af02ad 0xc24373819882af) (w 0x2bc0d741998a76 0x2c40ab88e30332 0x22e417385970a76 0x14c43d7890b087e)) (q (w 0x5f40dc856c8163 0x13cc355415783f6 0x1e402885d70b6a 0x31401c83d1081a) (w 0x246c1af81150096 0x23ec3b181a30af6 0x6662978596822b 0x140436342e78f52))) (q (q (w 0xc2605885970d76 0x165a173c2e7068e 0x108c05780310722 0x103617383478842) (w 0x165a21fc4af0d0d 0x4dc24944a390b2 0x3bc21f8115045a 0x140429680310d52)) (q (w 0x23ec17384230b2e 0x206c0588309081a 0x456184828b0842 0x4541f380ef0945) (w 0x108421188a30612 0x14b437141158162 0xb9e2cb81af0a5e 0x231a184c3970e85))))) (q (q (q (q (w 0x2462206c1150856 0x103408a842b0516 0xcec0c38194822b 0x1aca0c3c2950046) (w 0x5c20cac67d0dee 0x1bdc10184f1113a 0x19d436586310502 0x101c1e841718586)) (q (w 0x244c11682590112 0xe442f488b70452 0x66c0b840898b2e 0x1194058840f030e) (w 0x108405780890152 0x5c608a843b0de2 0x61e21d881b07a1 0x8fc28482eb0f39))) (q (q (w 0x1314323867300b6 0x12c02f8187080e 0xfbc14082030426 0x1a5c34586b50cfe) (w 0x2c416181710d62 0x108405780890d7a 0x17e08a843b0de2 0x23fc23e840707fd)) (q (w 0x2262cc86f10876 0xebc1a787650689 0x10842cc8089076a 0x17c37880af0876) (w 0xdd42cb405f822a 0x2c40c380450113 0x11621d84210de2 0x13cc33a824106dd)))) (q (q (q (w 0x120c32a838709e2 0xdba0b8c321032a 0xa0c427865509ea 0xc8435a867f0ff2) (w 0x103c022840702e2 0x108419a84650162 0x237c08a805f0876 0x12bc3464045822a)) (q (w 0x20e4022405f8956 0x101c2e84045822a 0x228c2fc804482e3 0x2c408a843b0842) (w 0x45605886a8808b 0x61e18c827b05bd 0x1120cac82f0089 0x61a13dc1950cc2))) (q (q (w 0x13d434982f305ea 0x1ab441083a30a9a 0x1404335805f0d42 0x1a0c2cb81150d0e) (w 0xc3c2d0405f84f6 0xc41e488970846 0x17c29285970a6e 0x65402280b104f6)) (q (w 0x8ec31182f680bf 0x14842cb40b180b6 0x17e022805f022b 0x16740b984eb0345) (w 0x225c1a186cf0b1e 0x1084378827b008a 0x1b3c462805f0876 0x5ce02f843b008a)))))) (q (q (q (q (q (w 0x181411a82410561 0xd7c0e485eb06de 0x213c305870f0306 0x19ac13c82050e9e) (w 0x11942668585081e 0x63c0cd80d9012e 0x2b4005811704d6 0x1b3c3788173112e)) (q (w 0x11602f80450876 0x8ca02fc4c70659 0xb7204bc65b052e 0x1ddc46c411785fe) (w 0x18bc1c887670a7e 0x108421180af0b2e 0x28c01841738712 0x60e17d833f0046))) (q (q (w 0x242a0afc25502bd 0xd2c019417382e6 0x7c00e861709fe 0xc188832a803f) (w 0x13a4430853107c6 0x1b3c20483d100aa 0x10844608173112e 0x1b8a019c0450846)) (q (w 0x108c0b9882f0d9e 0x1a4c0588824830f 0x1a8433586450cb6 0x5343b186a90d5a) (w 0x4c40c481270163 0xc406c80a30046 0x14c4188805f0016 0xd0c44b86cf030e)))) (q (q (q (w 0x5cc41784211182 0xcc40883d107f6 0x19da019c0450846 0x5cc4178033015a) (w 0x71c05940338846 0x20bc0b9405f8056 0x2ce33081728147 0x49e01683491199)) (q (w 0xcc05180b30735 0x28e29881728067 0x49a059c323123d 0x1ba433540218042) (w 0xaf416081bd0252 0x51a047c08f045e 0xb5c04780130162 0x164c1f184dd0b4e))) (q (q (w 0x3bc00181890b2e 0x9ac00580b301d6 0x1084211803101b2 0xf341e583cf105e) (w 0xb840b980a30042 0x86022803305ca 0x20bc36789230845 0xcc0b98021079a)) (q (w 0x14e400f805e8043 0x8ac498401f8056 0xc44197808b0067 0x3bc29886f30006) (w 0x2044018826b1072 0x225c00f840507a2 0x1bc4022843b0d9e 0x25a001c1730042))))) (q (q (q (q (w 0xca02fc147029a 0xf3c046805f04b2 0x11ec37983250b3a 0x3ac077818908f2) (w 0xc4135818f0016 0x225c00f84050006 0x1bc4022843b0d9e 0xc2001c1730042)) (q (w 0x1b3c00180ad105e 0x5cc010843b0de2 0x7e0fa81dc8007 0x8612980110779) (w 0x25a019c4bd0129 0x664001405f87f6 0x2361d6838e8117 0xd1a047c2e711c5))) (q (q (w 0x23e001808f0116 0x165c2ad852705b5 0x15443083e30b26 0x23620483d1011a) (w 0x234408805f07a1 0xc019808f0842 0x60a02fc0450846 0x9640a6816d1106)) (q (w 0x8b411585550aba 0x14b401880ad0b26 0xfec43f805f0b2e 0x108c046881107a2) (w 0x22c02280330842 0xce0478003051e 0xcc215808f1235 0x24ac019c0030516)))) (q (q (q (w 0x14bc2968840808b 0xcc00185970bd2 0xa2c022842b1236 0x45400140338006) (w 0x10fc35440038066 0x11625b864e8067 0x48c2b2405f8d5a 0x23608281e68117)) (q (w 0x16fa047c26f0b91 0x1aba04ac4f109e6 0x6e401140978006 0x26e04d83e28147) (w 0x91c104804d0429 0x2b61e3857a809b 0x1a7c353886f0d31 0x54c0f9817a8163))) (q (q (w 0x2600180088167 0x5ea075c10b0f2d 0x22e12a80110116 0x1592085c1db0b2d) (w 0x7fc12a88f10f0e 0x6dc3e441238022 0x41409181b9035a 0x7fc47885650062)) (q (w 0x48e00882550166 0x1b0a093c5050439 0x1baa098c2ed05e2 0x34c133414782aa) (w 0x10bc34740d3835e 0xc34e41538d22 0x2a0b9c6af02db 0x19603480650e42))))))) (q (q (q (q (q (q (w 0x15ea0c1c4450f01 0x15c20c3c5b1090e 0x6920c4c1ff0986 0xb4c19c418f8482) (w 0xefc22c841f07ae 0x10741ab857e832b 0x16ac00787c68333 0x19cc02d805d1086)) (q (w 0x39424284970272 0x124c2bb8223043e 0x3e09f82390962 0x160202ec4050f59) (w 0x11aa09cc4f3050e 0x95437c41a387d6 0x16240e8858c835b 0x6de2688416835f))) (q (q (w 0x1d120dcc06907c9 0xc0c32041bd87e2 0x55425f8836838f 0x444205815e83b7) (w 0x15b41b084e282bf 0x5d20eec51f09f6 0xf820bac4bf03fe 0xb8419541e78616)) (q (w 0x12143e6423385fe 0x8862cf82208483 0x99c0d880cf0045 0x9ae2838884819f) (w 0x33a13dc24f0455 0x15a2067c37301ae 0x1a7206bc56d057e 0x11343bf42838526)))) (q (q (q (w 0xa4e185849c851f 0x16ba14ac5bd0b11 0xdc42714297886a 0x68a158c81b05c6) (w 0x172a060c0c1018e 0x14cc38d42c18f2a 0x1afa161c53d0062 0x1403a42d38022)) (q (w 0x1600280b480eb 0x2a003c0070169 0xc470400b814a 0x2d6055873a814b) (w 0x11aa16bc5770d01 0x162a16dc45710d6 0xb7e28782dd8542 0xb72171c2a30ed5))) (q (q (w 0x94416642dd8a36 0x123c11142e78222 0x167c0d642eb8aee 0xa8c2c642f18222) (w 0x167c3ff42f788ba 0x12fc0ff88930ada 0xa243c6858285f7 0x1bb2188c203046a)) (q (w 0x80c42b43198a32 0x21ac0804321846a 0x1c2428c885e8203 0xfe418683e08647) (w 0x11c0778006864b 0x1c0778004800f 0xcb6230889a800f 0x882197c40b0901))))) (q (q (q (q (w 0x18ec19d8023087a 0x8862cf83af072a 0x1aac19cc4f30db1 0x17fc3f8864e8677) (w 0x25436b87730be6 0x1aac33d86a909e6 0xf743b48317062a 0xab4072846f0cb6)) (q (w 0x151419d886b05c6 0xfbc0d7858d0c5e 0xc5e28a86aa862b 0xd7c2c48437062a) (w 0x1f9c18a433f91ee 0x1a843b7839d067e 0x15b218ac3ef11ee 0xc34032433f8dca))) (q (q (w 0x223c01840658616 0x1c439085b6868b 0x15aa1a3c30b061a 0xd86372803103ee) (w 0xdbe37282930b6d 0x15ac08f850103e1 0x219435784b303fa 0x11fc1da834708f6)) (q (w 0xd8408486f307be 0x13ac2cf85f9061a 0x21cc1b041f18c5e 0x19121b0c59f0dca) (w 0x111c006837182e2 0x2dc04a860f05a2 0x193c0fe84bb0046 0x1aac27888930ad6)))) (q (q (q (w 0xfbc1da83970b3e 0x13ac31783b70d0e 0x12ca0f8c1f10d26 0x159c39b437383fa) (w 0x3d434e80030d5e 0x1aac234846f085e 0xdf44778172870f 0x18741c383a706f2)) (q (w 0x15143b7801b0daa 0x1aac27884f30c5e 0x114c04b87ba86f3 0xe5c2cd8718812f) (w 0xde418a83870d5e 0x1dbc36a862f09d6 0x1aac27884f30d42 0x15ac1c68542870f))) (q (q (w 0x1df41fc86a08713 0x5c335438d8d3a 0x55400a88f0871f 0x42432781ad049e) (w 0x1b7c3d9838f0b3e 0x162c2c4828311f2 0x1692141c3130c5e 0x15b42b583b71172)) (q (w 0x12f401886e503ea 0x1dd4127815511ca 0xe3e43e862e83eb 0x1c9c19d80590101) (w 0x162c2c482a108be 0x19141f8863106be 0x1dd4127867b04a6 0x140427581f501b2)))))) (q (q (q (q (q (w 0x18bc1c785270d5e 0x2040a386928103 0xf94038836e8103 0x18bc25e83050e7a) (w 0x18bc3728640828f 0x1abc47b858883eb 0x1a4c31784bd00ba 0x4c24e85010a4e)) (q (w 0x18bc25e81f500ce 0x1bc20fac1470102 0x11e40768721008e 0xefc34e84050876) (w 0x11e31783b7097a 0x3b6033872100c5 0xc357804711ed 0xf6c1df869d07ba))) (q (q (w 0x3b4322805907e2 0x7d4174830305fe 0x51c349862f097a 0x3b624d822c808f) (w 0x96411541f5808e 0x13ac0fa85690b3e 0xedc0408047097a 0x23dc1bc41f58c5e)) (q (w 0x23bc34e80030d5e 0x19140fa86a107da 0xba434381470d26 0x16b402885ba83eb) (w 0x1841e085d90b9e 0xf741eb803f01ca 0x1abc47b87050ede 0xfac477869d0006)))) (q (q (q (w 0x193c35080790436 0xfe0a386930102 0x8aa030c80b08f1 0x1ecc0d2436f808e) (w 0x2ac13443798cf6 0x1abc0d581b506f2 0x15a42b685990402 0x8b40ad849b0062)) (q (w 0xedc1b7825102b2 0x13ac17481f5007e 0x2043dc862f097a 0xc201fc687008e) (w 0x1cf4116815b016a 0x200402441ab897a 0x18c4217869d00a6 0x182024c67b0d42))) (q (q (w 0x1241db840b020e 0x8b4128815b0062 0x6ac25e873d0456 0xcea023c62f008e) (w 0x117c32f82b503c2 0x19ec33587d90536 0x12648d835f0afa 0x18bc02487af0d5d)) (q (w 0x1a4c04087b90c9e 0x2d2024c0d9028e 0x18631784bd0e7a 0x1a4c1f88097070d) (w 0x18bc25e80490d42 0x1740a380810f72 0x191431784bd00c2 0x11e04080470026))))) (q (q (q (q (w 0x11c37287590061 0x18bc34384bd007e 0x1cdc02e86a0807f 0x140404080790026) (w 0x149c35781470d26 0x18bc17f84bd093a 0xedc2058232808f 0x1cdc350862f097a)) (q (w 0x51c34980470c8a 0x127429386af0a02 0xfc31782ff097a 0x14a40e3403f8d0e) (w 0xfe3178687007e 0xf4c37285010506 0x11e31785270d5e 0x1a4c03880ed07cd))) (q (q (w 0x11e31786e5008e 0x119c024c1af0675 0x1abc2c180f506be 0x167c2cd826f0d42) (w 0x3cc05f82cd058a 0x5a4041808503be 0xc4006837707ee 0x193c3dc8137044e)) (q (w 0x21f425388130952 0x1ac2db86450526 0x18bc1f3805900e2 0x176023873f007e) (w 0x16403587d30c89 0x20618b833a80c3 0x1292030c06107cd 0x182041c4bf02aa)))) (q (q (q (w 0x1ee4327803f07e6 0x19ec31780470106 0x204c037405d80ba 0x174350873f00e2) (w 0x1bca02ec3e7008e 0x1bcc0e5406180e2 0x8b40aa85850cd6 0x184350408380e2)) (q (w 0x20c370869d089a 0x174185830d0b1a 0x20e05f833a80c3 0x1634042835b01be) (w 0x34331831b0dfe 0x12fc322864f07ee 0xd1c035822f0952 0x8b411481bf00b2))) (q (q (w 0x18bc03085a30062 0x17418682e9007e 0xd6c1be808280c3 0x198c18d80850c92) (w 0x191432783f7001a 0x1ac11784a9097e 0x8a40df8059068e 0x18bc2d18031045a)) (q (w 0x17418682e9007e 0x2d4335406b80c2 0x193c0ac8061002e 0x1ac038822d02aa) (w 0x1aba02ec05d0616 0x176023805d0b2e 0xe3a030c0470b2d 0x1bf419d406b808e)))))))) (q (q (q (q (q (q (q (w 0x20e1af83bf0866 0xea415d816305a1 0x183430c879f0186 0x18bc2a285c70676) (w 0x18c41af84bb0502 0x140c11e889c810b 0x20c042885d0af2 0x18c41af81a50542)) (q (w 0xb8c18a846507de 0x21627886aa8107 0x1ac32787b90105 0x184357803f0cf6) (w 0x512035c05d0d26 0x3432287ed0222 0x70c0e6866b02d2 0x1aac2b3858b0f82))) (q (q (w 0x1a740b281a70daa 0xc542cf81af08b2 0x86c042862f0976 0x20e01382b30d26) (w 0x3140b8871d0c89 0xa242c1842b0186 0xc5404bc62f0b3e 0x18435783ef0106)) (q (w 0x21f43dc864f0d26 0xfc023805d00d6 0x30c38e40838c5e 0x13e144804f0b06) (w 0xcec177837d0635 0xfbc042800d009e 0x176c30340b58976 0x1bfc3fd8017055e)))) (q (q (q (w 0xcea05fc2ef08be 0xc5405a80bf012e 0x1abc10d808507de 0x193c159869300c2) (w 0x174035887d0f72 0x20c317803f008e 0x88440980308107 0xefc1ee869d05d2)) (q (w 0x11842c6832d01ca 0xfbc18a808301b2 0x1abc035887d0f72 0x11c02e869300c2) (w 0xfe31784eb007e 0x19143378111023d 0x18d42c486250a2a 0x117c317859f03ee))) (q (q (w 0x14ac1da83110676 0x21427583150eda 0x1a1c327803f0cb6 0x12fc3dc81bf097a) (w 0xc5c2c440478c5e 0x2194317405d88aa 0x44412b81d280c3 0x14ac1da811f051a)) (q (w 0xcea035c1f70b3e 0x1a841f9876f00ba 0x18d4156866b00d6 0x196c04284eb0b1a) (w 0x6fc25e8687007e 0x18bc25f80610d5e 0x160c13e866a8107 0xcec350843300d6))))) (q (q (q (q (w 0x13ac22d844d08ba 0x18bc25f803f010a 0x20c03086af037e 0xf8c2398420812f) (w 0x1ac06a8369069e 0xac017852b076a 0x2d6188833a80d7 0x1ac350845700ba)) (q (w 0x1a4c04180970d3a 0x13ac03086af008e 0x12fc01f865b010a 0x19aa023c1bf0c5e) (w 0x21422b833b1042 0x88202ec6ff0b1a 0x1a4c34e86a1061a 0x13ac3b6845d0f26))) (q (q (w 0x18601f865b0c5e 0xd441b283f908ed 0x116434980d50bbe 0xebc016869d007e) (w 0x177c349406b8c5e 0x106c20c8335077e 0xcec21985830176 0x1ac0d7858d055a)) (q (w 0x2142cf85950d5e 0xddc34e803f0cb6 0x122035c62f0a52 0x1aba024c0850f26) (w 0x1dbc024808390ca 0xfcc1bb803f0cb6 0x1a8431784bd0d0e 0x1134041409780d6)))) (q (q (q (w 0x18bc03586a1012e 0x145c355406b8d3a 0x2d404bc2ab0b16 0x21443286af08b6) (w 0x1a74317803f0cb6 0x11c035803101b2 0xe0426787b6817f 0x2ec20d841905aa)) (q (w 0x162404084330b06 0x36434e8085035e 0x2fc023806b0062 0x1b62035c62f0106) (w 0x1aac27985150622 0x2142c4858d055a 0x1ac00186af012e 0x2d2040c03f0cb6))) (q (q (w 0x1b94018837700c2 0xc3578097010a 0x196c317804700d6 0x95a023c081007e) (w 0x3c40a282c900d2 0x1a4c10e859f0212 0x115422f85150d42 0x11c06c83110676)) (q (w 0xc3578097010a 0x196c31784bf00d6 0x11e3558081007e 0xa4c06587170e41) (w 0x16f435540618dca 0x1abc35087370eda 0xdac213406b8cb6 0xa3406b83b30ffe)))))) (q (q (q (q (q (w 0x1ac349806104ce 0x11c1b086e5007e 0x18600184eb0c5e 0x1abc35087150cb5) (w 0x176426805c8103 0x82c15286a10f72 0x25e01f865b0cd6 0x82c152805d0d41)) (q (w 0x17601f865b0cd6 0x1b9424e830d0689 0xc35780970c5e 0x18433580810d26) (w 0x11c1b0803f0006 0x1a1a030c4eb0c5e 0xfac1f986930e06 0xe5c45940b58c5e))) (q (q (w 0x18434e81f70ada 0x1a8405a88650d5e 0x1b94275804706c2 0x11c38b40618c5e) (w 0x18603080310c5e 0x2194030806b0d25 0xfc31784eb06c2 0x1f9c0244061808e)) (q (w 0x126226842f0ede 0x1ae05a803f0cb6 0x1ffc1dc836b0841 0x7fc322856d0246) (w 0x18bc27587b90476 0xb4023803f0cb6 0x23c02e40bf80c2 0x119403080bf0b06)))) (q (q (q (w 0x1082047c06b0d3a 0x1a4c3ae809705f6 0x10ac388866b0102 0x1614035869d011e) (w 0x18401f862f09d6 0x1ae317808308ca 0x1a842cf81f10ad1 0x11c31784eb00d6)) (q (w 0x157c1da811e80d7 0x15ca040c1090b3e 0x20423e808386e6 0x140427586cd0cd6) (w 0x196c084862f0b3e 0x1abc0308047007e 0x11e317806b0a4e 0x1154155879b0675))) (q (q (w 0x36404285890b16 0x1404030803f0cb6 0x18bc03585270d5e 0x1b92023c0470d42) (w 0x191434986870372 0xfd41f583f3016a 0x9bc42940618c5e 0xefc48d85830832)) (q (w 0xc34e842f0892 0x1ae33d87130d5e 0xae42c581c50675 0x1abc32e87010cbe) (w 0x21431780fb0f5e 0x18406c867b046e 0x20601f865b008e 0x1a741f3830b0dc1))))) (q (q (q (q (w 0x18bc3d786af0092 0x2043228069005a 0x11c030806b0d26 0x5ca024c03f0cb6) (w 0x8dc48d805d085e 0x196c023867b08ca 0x1b942cb405d807e 0x18602e862f0092)) (q (w 0xc4112830d0eb5 0x1a4c19d81bf039e 0x1e4c32f858b0dfe 0x184357865d0e26) (w 0x8dc042805d0092 0x11c33d803f0cb6 0x196c0e788868093 0xfc32e858b0cf6))) (q (q (w 0x39c397405d808e 0x8dc042805d0676 0x19ec32d86090dfe 0x197c023803f0cba) (w 0xfc32d82370cba 0x1a8201fc0470cf6 0x1abc293862f0126 0xfe3178049007e)) (q (w 0x160a023c4b302e1 0x5c40fe842b0e4a 0x18bc2cf8111008e 0x84c0d3889c8093) (w 0xa9434d85831102 0x18bc1da828d0cd6 0x80c3578465010a 0x216c23e405d84de)))) (q (q (q (w 0x8bc127865b00ba 0x167c16582cd04de 0xcea02ec62f03fe 0x93c32d82ab0512) (w 0x10ac2c1826f058e 0x162c349838d08ee 0x1a7422d888508ba 0x15cc28080090b12)) (q (w 0xfc04284eb0ade 0x18bc0ff86af0b3e 0x1a601f86a880c3 0x118c035c4330f31) (w 0x1ce431380e91076 0x1aac3bf851110f2 0x66c01981bf0646 0xebc01186870062))) (q (q (w 0x21403083b5076e 0x1194034803f11f6 0x43c084862f0d5e 0xedc46b405d80ba) (w 0x3a4027833a80c3 0x14040df85890b16 0x214275856b0712 0x1a4191862f0b3e)) (q (w 0xfdc01f88fb0d5e 0x1b62027c0490c8a 0x8c01880b701b2 0x2060d383b5075e) (w 0x118c2e6820d0159 0x189c24880e90262 0x15a428085890b16 0x46409f813d0102))))))) (q (q (q (q (q (q (w 0x7f40fb877102d2 0x34264804f03be 0xacc04284eb0626 0x1914317859f08ca) (w 0x1a4191864f0092 0x23ac3dc88fb0d5e 0x12cc4484049807e 0xcec28986aa809f)) (q (w 0x15a2040c069010a 0x162c34e85010012 0x23e27580e908ba 0x124343859f009d) (w 0x1732027c62f00ba 0x4f40408433103e 0x124c3a4869d011e 0x140400485890b16))) (q (q (w 0x13c0fe863b0ae6 0xc8c0248687076e 0x1abc02e864f11d6 0x1a401f88fb09d6) (w 0x126317859f0566 0x13e2cf81ff00c1 0x124317859f0b25 0x1b5412e809c8093)) (q (w 0x15ec20c80db007a 0xefc1ec80c10346 0xf62c181a907d6 0xf202ec28b0c5d) (w 0x1a201ec449085e 0x1abc47b80618192 0x242047c04900ba 0x213419c409180a6)))) (q (q (q (w 0xc1c398865b0f36 0x23c34980850fa2 0x1aac3bf8457115e 0x1a8402e86af00d2) (w 0x10dc07c40938092 0x18bc2a2833b0b8e 0xcdc26d4097810a 0x25c0e681c90932)) (q (w 0x115c04986450c52 0x22bc3bf8879089a 0x1abc04786ab0a46 0xfc47d831300ba) (w 0x23e02486a100d2 0x20ec41a8821014d 0x21e43be81cd05da 0x240431c87390efe))) (q (q (w 0xfc47d80850632 0x24e35584f300d2 0x10fc049805d0d5d 0x1a84047868700d2) (w 0xba41f040498092 0x23e46f86a080bb 0x19ec049c42f0c61 0x25e001869d0092)) (q (w 0x25c35088df0c5d 0xfc0198904812f 0x27604b86af0626 0x10cc21b846300c1) (w 0x21419d82850b06 0x23ec18c809d07a6 0xb74189803f0066 0x12433d80970d5e))))) (q (q (q (q (w 0xa8c481406180d2 0xfc024867b00c2 0x150a030c0970d5e 0x19740ab80210726) (w 0x1e5c08688790046 0x16140248069007e 0x1a1c35b8011076e 0x196a010c62f00c2)) (q (w 0x25e024867b0462 0x8c0a681fb0f61 0x94c010805500a6 0xccc17082e5012e) (w 0x18bc1db86ab0022 0x1bc41ff80610d0e 0x10cc20284790d3a 0xedc14285830856))) (q (q (w 0xb743bf87e50d42 0x21403486ab09e6 0x1a1c31780490cf6 0xca424c402180c2) (w 0xcec41d85c106fe 0x1d5415180210daa 0x240427988790efe 0xfc47d80850d56)) (q (w 0x1a4024867b05ba 0x14e15187908043 0x22bc02987df0675 0x12433d82dd010a) (w 0x17a4195405380d2 0x140424882e90842 0x1a7415d81df0ada 0x10ac21980c3080a)))) (q (q (q (w 0x23ec27582850b06 0xedc024867b00d2 0x1a1c31780530d42 0x8447587b900c2) (w 0x140443b4097807e 0xa8c435858b0572 0x23ac04b83230102 0x13ac010864f0f72)) (q (w 0x19ec034803f11f6 0x14c35083b70092 0x8603086870c5e 0x193c17b887b0101) (w 0x2426183230d3a 0x23ec31780210952 0x1843438069007e 0x19ea004c0490cf6))) (q (q (w 0xc34e804910f6 0x20a2010c0090d5e 0x1d1c2258471114a 0x18bc2a2824b01f6) (w 0x12433d8061010a 0xc34e842f0042 0x1a72010c0090d5e 0x2435780030126)) (q (w 0x18c201fc0490cf6 0x1a841db85991066 0x184343862f007e 0x12433d80090d5e) (w 0x18434386450812 0x20cc02488c6807f 0x1a841db8599080a 0x184343862f0042)))))) (q (q (q (w 0x8601f80090d5e 0x18bc01083f5011d 0x2601f80090d5e 0x1582010c7930b79) (w 0x10cc2df403f8a16 0x10b41cc84688093 0x10bc47340538896 0x75c469856c80c3)) (q (w 0x144000855880d3 0xa1c319883e8103 0xbc0a5818c810b 0x25e084811e811f) (w 0x9e413a872b0da1 0x17b408e409d8486 0x1fcc35040a7834e 0x26604c8262815b))) (q (w 0x10541e2811b0c15 0x1f3c2698098816b 0x2b600180ac8133 0x26624584f30131) (w 0x81404c80b50af5 0x10cc04a835f04f2 0x25613c884f0b06 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2089179),(2,981874339568910491),(3,119857237680279),(4,1917037),(5,873801142919995547),(7,495452589698506793),(11,69823216705577),(13,224855228514332),(15,8892402600856377442473),(16,572018182752837687),(20,7950984372632046650567572094386254),(25,15436677225),(26,1810540),(30,4021831614164586127436),(31,1765473183786131486),(33,85772108750997),(34,11275214953),(35,1153045212618391705),(36,1783476585836937260),(38,2416123923),(39,8892393616748611903657),(41,436899197540229197),(43,107212853936277),(46,14497275975),(47,16107503721),(48,6510305325),(49,873798943896707223),(50,72846340961481333786484887),(52,4888650045273936100141338100850856),(53,745501),(54,968380583385489559),(55,8302003207706175094942),(57,100065961246871),(58,963859941059395735),(59,534854781291855223646099546248),(64,49519341050500148519439665023263375381),(65,633898146602654643770476855489),(66,6644236333),(67,26599061508380724706877460),(68,1148549862080168095),(69,4706088541220902511881684694409369),(70,9445602257235738878105),(71,6899870506421901877406),(72,65289152424641976887066760),(73,6510305345),(74,58829979476005),(75,77379554409009875885883551),(77,972895730837864601),(78,342309859523633177),(81,130305819451548),(82,1148541614467539127),(83,4021836106215918444572),(85,873801142920011931),(86,17114595387),(88,72543814300125146389348374),(89,70126220802706440843501704),(90,14647133679324079022117),(92,1270046982970499095),(101,986394983572717723),(103,130306960531643),(104,72543851184601702413344917),(105,105565666885781),(113,131949918642217),(117,534850852614991881575043637396),(123,213860850753570),(126,23576414872910430543773720),(128,10625896596390231154716),(133,17114194087),(137,152462619176793727503579741438399574409241),(138,17114734827),(139,1040442578087477443),(142,1315105519970877477),(143,9445651806178696888480),(144,4685909895569302224927),(145,596757225156414555084433989785),(147,1144046262452437174),(152,31132533399492327435911186),(153,1085496716638511262),(154,12684927138),(156,876589),(157,2287648496959042740265),(160,495453140528062499),(164,5963285945831437142467741565132808),(169,1008926177660477526),(175,8301940162808614428822),(179,6166129849513340479509106300059656),(182,2089050),(183,508966138702258250),(184,1153045214430503065),(185,1032282),(186,72846303896839356083912868),(193,1013428677173125280),(194,1080992568865448030),(195,14647178710371409477650),(196,8892402623947866644649),(199,8523358270),(202,3679795838814065516420644456109508010994679826),(204,414381199000707098),(206,1342130966160039973),(209,436900847076171808),(214,9445818439363701506201),(215,8523595823),(216,130305081434285),(219,32947176633638465185734738),(221,932356736383549611),(222,423388398590812185),(229,139653010489403),(234,105564391481393),(237,1085496718316200105),(238,8892389116999288594608),(243,127008090284227),(280,8523358263),(287,35738154639379),(288,56630956286002),(292,77379554359467530467483801),(309,572019281995980887),(312,508942496182001705),(313,62126769528887),(315,51131250573341),(317,106115154387094),(319,123156577640507),(325,17114734785),(326,112163139592379),(327,572015983461146715),(328,27203708975719462916685852),(330,572015983058468894),(331,240188477508073756567026335772),(334,129205167055002),(335,1058448727709048926),(339,164382223220766),(344,1080994768224846021),(347,1085498367852109997),(352,119687751670344212768243742),(353,8671014676764122488990),(359,596758434229893701691321483425),(360,97926828707913047512522760),(361,65289410674559257953902742),(363,119989688071935325381255209),(364,9445818439364976697504),(365,572010485164736543),(366,69825901109295),(367,69826572197935),(369,69824827367455),(371,9445746381770603233433),(373,3800475174583698645014),(376,1085491218207809689),(378,495453140528324675),(379,69825095802911),(384,14430101705),(387,1491001),(388,8892393620595224207441),(398,31435318297265438351237145),(399,12215058489),(400,8523276319),(402,127008694264015),(403,5719862355572906663225815044677650),(406,572005537026818079),(407,72846082657517008967696537),(415,72846488539946319787458718),(432,72846488539946320928448670),(433,105565331120222),(435,130857655820463),(440,1153045214430502936),(441,1085491220087054513),(442,1080995317913796767),(445,508966138500866127),(449,1346600480524247074),(453,8560262141533687939208),(463,4169459615448221458505),(464,508967238012510285),(472,7121289990348513550496),(490,9445818456959310553289),(510,14429905049),(521,131952670662715),(532,112163139575978),(543,13422633063),(552,3579060206902641614873),(570,1572921),(576,72846082657525255842046112),(586,31132533394994226776055830),(592,315820420537150052491903280136108860915734),(598,4169459613248728408112),(601,15101305004),(604,70730425489613121574019180),(623,112163139575962),(624,1787985683558973458),(627,17114194091),(631,72846562344937564031951017),(635,3468384250458863558687),(642,139654084771951),(654,15101272088),(657,139653682085999),(664,17114685671),(670,1058473471284469929),(672,8265105217605241397306),(683,139654083764327),(689,8892398120349514530976),(691,1751970081485447198),(695,72846562344933714600403120),(696,72846562326919315621159088),(698,33249297426092078463115334),(721,8523364145387386757278),(724,508967238213894192),(728,218257487577106),(729,220456510832658),(730,220457182003228),(732,69826572542014),(733,2751750164),(734,572018182752837662),(735,217708402933788),(737,222656205258780),(738,2804188859519105089566),(739,213860246470686),(741,217708537167902),(742,23576414949485369715179550),(746,3219749),(750,3186971),(762,3219787),(763,3219805),(764,15101255878),(766,167680758104094),(769,3219821),(773,3959767066),(775,3252549),(776,4685909895569033789471),(777,3252551),(778,33854018603831621241389086),(783,123159664853081),(784,3542193746400703250460),(785,252231819058339862),(789,69825901322319),(791,16108044397),(792,753729),(794,69825297080375),(795,92367500353595),(796,572015983528304678),(798,3431387164674863005725),(799,7896044216645155479575),(801,8892402629444485013660),(805,12886278201),(806,100616455266453),(811,8707921675710759395486),(824,8855473106454544638014),(860,15034138713),(861,16108011625),(864,215509513912350),(866,31132717844420014532444178),(868,127008090284233),(869,884801),(873,1053945128820162714),(874,213310356422684),(875,216059135492124),(876,2878034374362090684444),(877,140203773485214),(878,140203773452446),(882,132507192058014),(884,3959881764),(887,69826572509246),(889,15101255830),(890,69825498669118),(893,69826572378191),(894,572005537026818127),(896,572010484896227360),(898,69825498636350),(899,1071984270166646953),(901,1035941177416278213),(902,436899747497435162),(903,4161232922),(911,1085497818096607453),(913,4685936915517530628169),(914,1153027619291398205),(916,35738087784484),(918,495455339820146730),(920,1490995),(921,4169450606599229481008),(922,4169459615997977436233),(923,69826371133527),(928,69826572542046),(933,4362526756),(934,508960090515800137),(936,7584178268),(937,1572972),(939,1071984270166532259),(942,15503909065),(943,32989308715044),(944,106115154305177),(945,12483739699),(948,463922444504735766),(950,69824827285535),(951,53332622901277),(952,328789163828871193),(953,127006546518185),(955,1548396),(956,8744801627218759721096),(957,129205234262179),(958,69826371133531),(961,7248552027),(962,103366643736739),(964,7584178236),(965,873801694353571999),(967,30789681258521),(969,69825498374175),(973,794653),(976,132507057873052),(977,132507192090782),(978,963870936712568984),(979,16108044480),(980,140203840504000),(981,918840439406411930),(983,17114734823),(985,105565599555647),(986,423388398658183190),(988,1376313),(990,22971951954095916701679640),(991,153387106943006),(993,4685981958660092715049),(994,1008921229187940551),(997,118210453495961),(1002,13423149161),(1003,572019282062999599),(1004,69825297129531),(1005,69826572066863),(1006,1085496718383702214),(1008,31434764786843090300485657),(1009,13422698601),(1011,572010485164736591),(1012,16107765865),(1013,1040449724778659998),(1015,69825901289551),(1018,4132561623149539852316),(1019,21103462044717512560569097510841450520),(1021,688323074809494646714309787672),(1022,2804103279580172009500),(1026,34088820293677),(1034,21103462059577629620796900757192540184),(1035,131407411994782),(1037,13624737989),(1038,69826572116015),(1043,127008694264009),(1045,29017208394613598349262876),(1046,69826572410959),(1048,1765463286167887918),(1052,17114603713),(1059,554662426678488025538321612936),(1060,1085496718316462281),(1061,1062978720179380399),(1062,571987942693027887),(1063,884795),(1064,69826572460111),(1066,925741),(1067,571987942693027871),(1070,4685869359323694096457),(1073,8302025743848535761055),(1075,8301904131263756107929),(1077,8523096095),(1079,436899197540294678),(1080,69825095983166),(1082,572007186361409558),(1085,6107439133),(1090,69826371084375),(1093,29319956425899265936031800),(1096,1153054010859290825),(1100,69825901084719),(1106,490928097269751840),(1109,1071986469458370723),(1110,53332421566486),(1111,69825901371471),(1113,572010485097627728),(1114,118761685704863),(1118,131957368897645),(1119,101167352111273),(1123,1572956),(1128,2576143350272859847990536810676254),(1130,9445746396616224940191),(1134,9445881496906249781398),(1135,17114734817),(1141,15436415081),(1142,9408915964910835785879),(1145,102815747006615),(1146,3542193746401038794780),(1148,123159664648287),(1149,15705358435),(1154,8634112172071532355688),(1159,1572925),(1160,16108044348),(1168,1085480772847411358),(1170,1071986469458477253),(1171,4161232938),(1172,72846082657525255842046111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2302602,get4 s2302602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2302602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15ea04cc8390159 0x1fc0a440bf814e 0x7a413882bb0532 0x17c4242867b04e6) (w 0x17bc08e84b70dae 0x17ec10987890102 0xd7c2da85d70b86 0x69c2c18277040a)) (q (w 0x26423a884f0dd2 0x15ec08e809d04f2 0x119431085ef082a 0x17ec10987890102) (w 0xd7c2da85d70b86 0x9e42c18277040a 0x2b423a86e9034e 0x67204ec099109e))) (q (q (w 0x814130860b0392 0x1e2404e80c184f2 0x1ba40d385c30bf6 0x11d413b884f06be) (w 0x27613c80990b06 0x188404e809509f1 0x69c00d862d08ca 0x9dc427835f0dd2)) (q (w 0x26423a82790b06 0x2d405f401b815a 0x10cc427835f040a 0x20204ac2790b06) (w 0x16d42e185d70bf6 0x1d7c10b8247018a 0xd7c42a8789040a 0x26613c8583109e)))) (q (q (q (w 0x304020811b064d 0x17bc2fd857b025e 0x16d42e180a70bc2 0xd7c42a8789040a) (w 0x10642782790b06 0x182c060811b0705 0x21543c48041017a 0x10604c82790b06)) (q (w 0x72c13b84650c41 0x21540208161048a 0x6c2c1884f06be 0x38c357404184f2) (w 0x17bc102857b023a 0x170c2fd80c1082a 0x160c427835f0866 0x6c2a2878910aa))) (q (q (w 0x20204cc04104f2 0x170c2eb85fb048e 0x2643af82170b6a 0x21541af80410866) (w 0x81442785830f12 0x206356804184f2 0x12142d985d700a1 0x98c3548037090e)) (q (w 0xc1c0d0864f03b6 0x1d7c02087f5048a 0x160c062835f0102 0x242668279042e) (w 0x91c102857b109e 0x27a04cc2790ebe 0x1abc13182a9082a 0x17742da81a1100a))))) (q (q (q (q (w 0x6c10285d30bae 0x9e42c1884f06be 0x2741238050813b 0x3143af80990072) (w 0x81413c82170b06 0x2662cf82e68073 0x196432982f1063d 0x276122864f046a)) (q (w 0x15ec00b84d3124d 0x1882056c84f040a 0x25402440b5882a 0x69c13c858306be) (w 0x2b2024c039109e 0x1c3c13b87f5016a 0xd7c0208017048a 0x213c0d382790b06))) (q (q (w 0x12431040178072 0x213c1af81a708ca 0x9dc01c82790b06 0x91c3c787f4812b) (w 0xe40d38041040a 0x213c13c858306be 0x213c00484cd0c8a 0x5c0d6864e8083)) (q (w 0x104232859f0222 0xd7c3fe40ad8102 0x213c0d382790b06 0xaa404f40b58072) (w 0x408d825f04c6 0x584000c049016a 0x16d42f080ad04fe 0xd7c01c81a7040a)))) (q (q (q (w 0x12642782790b06 0x7fc04e80990d41 0x10dc13b80170c9e 0x9e42c180810092) (w 0x127a020c0410566 0x178400040498b46 0xe40d382050b6a 0x213c13c858306be)) (q (w 0x2f43d982608003 0x81412d81610002 0x613c80410b06 0x192c13f80170129) (w 0x9e402085830c6e 0x101424040018002 0x6c00086ae802f 0x6e1fb831c8003))) (q (q (w 0x8a01cc7db03d5 0x7e4046400b8016 0x9540888077008e 0x1c942c040418022) (w 0x5f40a78134808f 0x8a03bc2bf02f6 0x62c05580a10682 0x2ec3fa40818326)) (q (w 0x105c20c81a906ae 0x23621787830b06 0x256182840307c1 0x1e0a04cc4b50e69) (w 0x444197409d8012 0x6bc3b78814813f 0x2ae26082c28143 0x8e400782d70581)))))) (q (q (q (q (q (w 0x242bf400f8aee 0x2d60638620815b 0x2ee32283f10d25 0x141c2a781c10c71) (w 0x67c1aa86d6817b 0x1cb42c0857f018e 0x3a4360850702de 0x1d0425580bd0dde)) (q (w 0x141c1bd8588817b 0x10a05ec4ab017a 0x99a021c3e301a2 0x143436040bf8f4a) (w 0xed404b80308183 0xcca04bc56f075e 0x5ea061c2e50756 0x242064c1790366))) (q (q (w 0xb84064814d00c6 0x94c06180230716 0x19c16940638022 0x7cc32688468123) (w 0x18c018815102f6 0xcc2061c01104a6 0x3aa064c303075a 0x1a02ac05504aa)) (q (w 0x12cc1e840d1819a 0xbdc0d786c081ab 0xf8403283e281af 0xbdc31585c680cb) (w 0x37e0ff824881b7 0x68a071c2030c45 0x9343f040e78892 0x3b607f82ba81d7)))) (q (q (q (w 0xaea078c2850c79 0xfc06ec2b501ba 0x10c40cc403f8a96 0x3e6217874c81eb) (w 0x10bc3c181b70079 0x28616d80a0807b 0x3ee16d87e70b99 0x1b2a083c51f0ad9)) (q (w 0x344132410d8012 0x30c08280908233 0xa42048c40900aa 0x1364244835506fe) (w 0x6ec00540c389ae 0x62c0408031067a 0x724061400b8322 0x80c42640818b16))) (q (q (w 0x346068826c8187 0xfdc043410584ca 0x160668004810f 0xa2066c2ab1131) (w 0x121417c40298a12 0x1b0208dc493092e 0x16c2097c29508aa 0x222c3ec41358412)) (q (w 0xa0433c413d8536 0x6120a2c7830b02 0x3443c24147853e 0x135c35540d1824a) (w 0x52e15381808293 0x7a010c0210e6d 0x2c271401f8322 0x14136400b89ca))))) (q (q (q (q (w 0x3bc018400584ca 0x9bc05882670a5a 0x16400185830ea2 0x1a8c29380b081df) (w 0x136c26c848309da 0x21bc35280ef0822 0x164001869d0f6a 0x54c07740b18a02)) (q (w 0x2c600180b10d2e 0x1a077c8f30009 0x1e3698197003a 0x23ac249809d0d45) (w 0x237c2cb850111f6 0x512002c0050112 0xc34e801d8012 0x462044c27b11be))) (q (q (w 0x522003c6d3000e 0x764082411991f6 0xbc001859111ba 0x42c11641458056) (w 0x9ec04487a68217 0x226085822d02ba 0x224092814d0009 0x8b409b80030d3a)) (q (w 0x2263c186a0800b 0x42e31780030d3a 0x164c085859d0f4d 0x72002c0050f5e) (w 0xc34e81450b36 0x187c058401d91be 0x14b4018806700e2 0x1c077817f0b2e)))) (q (q (q (w 0x1446f8003003a 0x142738104803b 0x20e404440718006 0x1b72058c0030d3a) (w 0x140412c811900ce 0x23b43bb80be820b 0x1ea205fc22904a6 0x2fc1ba8075014a)) (q (w 0x18bc2cb810504a6 0x5fc0688229003a 0x14038800701de 0x7431780b10006) (w 0x5dc12a80148007 0x146428d87be800b 0x12bc17985750ff6 0x56212869c800f))) (q (q (w 0x60a00ec1a70239 0xac0474071880a 0x1d625e80c88057 0x48a02ac40900a9) (w 0x12ec00d408f8982 0x21e12680868037 0x18a058c4bb01d5 0xaf403b40638812)) (q (w 0x106204804080ef 0x30a05fc2ab0275 0xd0c34e40c3846a 0x3461a5869c8193) (w 0x1a72075c3490d39 0x2bc34e40ef8876 0x2a6054869c815f 0x1a72082c4430d39))))))) (q (q (q (q (q (q (w 0x32c34e410b8882 0x466211869c8197 0xd3208ec4210d39 0x13b405e4123881e) (w 0x2e455800a817b 0x154201cc03903dd 0x1e0a092c54f06b6 0xf61df803d09e2)) (q (w 0x52a09dc0af04cd 0x140ba41458392 0x2bc08c400583fe 0x42608486e48293) (w 0x23e20a5c0cb0231 0x53e3a0814d8eba 0xbc1d6833f0115 0x3f2017c4c303fe))) (q (q (w 0x3ac08e408b90d6 0x54627a86d681fb 0xeea0a9c0eb09c5 0x130c3bc415586da) (w 0xab43fb41578022 0xc2423441598556 0x1dc1d8415b8b12 0x10603880230082)) (q (w 0x138c15b80c90045 0x23c016802e8047 0xbe2998152805b 0x20743c980c10b11) (w 0x1de28780c080e3 0x324018828d0f15 0x22ac27180eb01a2 0x20c42c5408f9096)))) (q (q (q (w 0x26a060c81d0b12 0x212c04d40eb8802 0x50c098409b8802 0x13840a084930922) (w 0x44402041318282 0x15404a84c10022 0x25606884e28083 0x2a404a86430195)) (q (w 0x45e17081168283 0x13da0a1c44f0d81 0xdcc173415381d2 0x32400a415d813e) (w 0x50405787a282c7 0x5060648015015f 0x1e2a08bc0d1022d 0x59636d83e105fa))) (q (q (w 0x5a635c87230d21 0xc209ac2070269 0x14d4299816f8292 0x494415855082eb) (w 0x561a78014824b 0x5de34985231109 0x17e254870700bd 0x61a0a1c44b0285)) (q (w 0x1d7402141798482 0x199a021c32507f2 0x5ee31a863f0942 0x46207ec0fd02dd) (w 0x23e431a416f8856 0x5fe05487aa82fb 0x16220bec17d0cb5 0x60e22a81818a2a))))) (q (q (q (q (w 0x19ea0c3c8390d5d 0x40c023410d821a 0x62427587a10f46 0x11e2cf804f03fe) (w 0x2a605487a1015d 0x11842c680e50ed1 0x160c057816e8207 0x2dc03582890f42)) (q (w 0x7fc12a8156815f 0x55e28f808e816f 0xb63b980b70059 0x9e01387db0249) (w 0x191205bc4ad0235 0x74430a411b8f96 0x21c4442832d10ba 0x15c2092c3ef077e))) (q (q (w 0x4c37280751242 0x12f4202809f1252 0xedc25e80688027 0x4942b3888480d3) (w 0xb7c17b85c680eb 0x5c0848188813f 0x3140638218802f 0x4c1db8082818b)) (q (w 0xc2041c59f097a 0x1a4c1fc832511aa 0x20c2cf8687024a 0x13ac356848d0966) (w 0x79a063c009099a 0xddc029812307d2 0xefc30a83530d26 0x2340d787f501c2)))) (q (q (q (w 0x1df403086f50836 0x31c350842f089a 0xadc42584cd091a 0x19ac271833500d6) (w 0x13ac356851f0002 0x1fc28e40538012 0x5ac10c881b07a2 0x4b40f2806901a6)) (q (w 0x10c435087f5114a 0x243c318842b085e 0x139427180530cf6 0x4335800b00d6) (w 0x147c26684eb0c9e 0x2342029c6ad0012 0x1a8435c842f05b6 0x1a63498459077e))) (q (q (w 0x19aa046c06b0fe9 0x4b410087291096 0x41c33d864f0336 0x2341af8630818f) (w 0x20c1db867b018e 0x12a43ea884900d2 0x13ac00484cd00a6 0x21c2029c6ad091a)) (q (w 0xfbc1df807502a6 0x44416c80ea80eb 0x83c0b340838b3e 0x20c322800d010e) (w 0x40403a8693064a 0x1b5c36a86010bca 0x9bc14386870b86 0x10cc35085810026)))))) (q (q (q (q (q (w 0x15fc215842f0862 0xacc32786ad091a 0x22401a8012801b 0x1d4c356800d0faa) (w 0x13ba006c6af00a6 0x12fc27580090a3e 0x10bc275815a806b 0x1f1424e40538f06)) (q (w 0x24083851f03ba 0x1b41f1407589d6 0x1f7429e87570fd6 0x1b625f81e70a3e) (w 0x2cc03380630061 0x1540af80110082 0x6f4322401184aa 0x11642c0826f01be))) (q (q (w 0x167c01a87730cb6 0x1b6422d81808083 0x4e406183210862 0x1aac02ac06b0afe) (w 0x10434983f900da 0x1063b9865b006a 0x1134349803d00d1 0xfcc029403d8d42)) (q (w 0x113401e875d0d0e 0x12340ff80410d42 0x3435684bf0d5e 0x4340ed8362807b) (w 0x106356869308b2 0x1041fc806d0219 0x24c35040418d5a 0x1abc01e867b0082)))) (q (q (q (w 0x5d4047400d801a 0x1e840c8817e807b 0x1060ab80fd09f6 0xf6275803d0011) (w 0x23d41ae801b06e1 0x16041438289016a 0x4335803d0afe 0x3bc2cf80130d0e)) (q (w 0x22009c64f08ca 0x1b6200dc4eb02ae 0x44a01ec32d0dfa 0x59c03f87010ee2) (w 0xf0c09585bb00a2 0x6bc0f6803d01ee 0x1a8434988f90d72 0x175c2e186010daa))) (q (q (w 0x46c32d40538b6a 0x18e4358321010e 0xa542de80810db1 0x15fc21b84350306) (w 0x46a033c581050e 0x7b432d820f0ee2 0x19c012832100c6 0x1d7434380410d56)) (q (w 0xa1c2e1860100a6 0x10ac21a84370b02 0x6c35082b30afe 0x1ec1ee40258d5a) (w 0x1440898701070a 0x3dc1e185d70b76 0x10d401e86d50b6a 0xa1c144857f035e))))) (q (q (q (q (w 0x23e435c87370b02 0x12ec3ae86a10d26 0x19ac00d80250faa 0x1ab432780130396) (w 0xed400a4013801a 0xf8c032847700e6 0xc941fc806d03ce 0x1c14016817a802b)) (q (w 0x1d8c32883b90e6e 0x41c33486670a82 0x2400d81dd005e 0x1dcc0ff84bf09d6) (w 0x28c002401b8d72 0xb2c09b8361021e 0x16c1a982230276 0x9242bf8645016a))) (q (q (w 0x213c13782870cd6 0x7fc25f86930b02 0x11943b987310cb6 0x3bc00b80350b3e) (w 0x12fc077859f002a 0xe1422840058ee6 0x30c30a843502b2 0x1dbc143857f0e0a)) (q (w 0x6c2c0876d0042 0x23e435c817d0e6e 0x196c159848d0d26 0x1ab400286a10ee6) (w 0x1b5c09786aa802b 0x30c21584350082 0xa24335857f0f26 0x1d42c0884f050e)))) (q (q (q (w 0x1435080150eba 0x12fc0ff87730cb6 0x1600680130d5a 0x147c04a88ab0295) (w 0x8c08280fc8027 0x19aa00ac51f1096 0x4e00980178002 0x2200dc02f0cad)) (q (w 0x3bc2c084eb0026 0x543354013921e 0x18c42758009027a 0x243c00986a10b02) (w 0x3400286ad0cf6 0x11742e640058d5e 0x1d042dc8055004e 0x1514355862f0a0a))) (q (q (w 0x2c19e84de801b 0x36440b8031117a 0x186c1d287c30b8e 0x13d442586d50dae) (w 0x21d2005c54509d6 0x219c07286930176 0x117432d858d104e 0x154c03b81df0642)) (q (w 0x1b5c30d83a50a9a 0x15fc2c0843104de 0x1194159800d0016 0x2154035882d0626) (w 0xb7c36c400b8cd6 0x19ec48780dd0862 0x193c00581d5118e 0x104c416806b10aa)))))))) (q (q (q (q (q (q (q (w 0x2e0028545008a 0x1b2434984590379 0x4432287730cb6 0x2e00584c1080a) (w 0x160437d815101ad 0x1a4c22c806b10aa 0x1b24487867b000a 0x122005c4050016)) (q (w 0x352006c8b5102e 0x26c27280430316 0x218c0184011864a 0x440aa8367019e) (w 0x1712008c3250562 0xe7c2d4845d0fb6 0x244402a87410b72 0x1514355862f0a0a))) (q (q (w 0x13d4218857e8027 0xfbc0d7803c802b 0x171a010c3bf08b2 0x196c39880bf10ae) (w 0x1a4c1fc83e1001a 0x1a1c00986d50042 0x2154035882d0c9e 0x2c26587e9002a)) (q (w 0x1542006c0050a8a 0xe432d85010182 0x1fa415987730022 0xfe42ff81610a8a) (w 0x4404f867a8023 0x1b5400980210d26 0x34343866b0dae 0x40358855002a)))) (q (q (q (w 0x151400587e9105a 0x1524090400b800a 0x11343be878300ee 0x5435086d7085e) (w 0x14005806b10aa 0x23d4282854c8017 0x18bc48880ad0512 0x3602288550a8a)) (q (w 0x2d41a981b109fd 0x1b2c2bf85810cf6 0x19ac0a4801b09d6 0x119442a85450826) (w 0x1423280ef001a 0x115c308400d8016 0x12e2008c3a307e6 0x151431786ab029e))) (q (q (w 0x6a009c00d000a 0x13ac010c6d901b2 0x9bc2c18581086a 0x6bc14f80cb04ce) (w 0x8e3508117029a 0x8627584f50041 0x15fc21a80110db1 0x1a1c1d187c30042)) (q (w 0x19ac3cd88510046 0x34009864f0d42 0x1514022841310aa 0x17f2006c00b000a) (w 0x143c286803910ae 0x215405a89108023 0x18bc2bf854d06b2 0x1dcc09340138a8a))))) (q (q (q (q (w 0x21540a240258f66 0xcd426a84d90916 0x1184012825b023a 0x3bc3a085b90df6) (w 0x209c34986ab0c5e 0x151428280130fc6 0x14005800d08ca 0x153400885528027)) (q (w 0x1dcc47a865b0e62 0x1b2c2c0867b0512 0x52400d84eb0afe 0x1400088550cd6) (w 0x3bc232800d02c2 0x2aa008c0130016 0x1f8c00b80ef0292 0x2c00280130022))) (q (q (w 0x1d743494011801a 0x141404c87370d0e 0x4e2a2862f0d42 0x15fc36582970e65) (w 0x1a1c1d187d70042 0x1e6c33588510046 0x6e350800110aa 0x196c21a86d700e1)) (q (w 0x1dbc02f857f10aa 0x1a4c39b85010a8e 0x1f8c3ae814d0d72 0x4400986a10036) (w 0x1514005800d02c2 0x432002c6af000a 0x1429880051072 0x2c04e86a08017)))) (q (q (q (w 0x14298800502da 0x7f4167811e800b 0xf54259844509fa 0x22d418081328017) (w 0x21ec36a400d87f2 0xebc490401181b6 0x167c3d185690ad6 0xf5438f804e8027)) (q (w 0x43c2b1401b8b3e 0x861fc87a1088e 0x10a2011c3ef0e45 0x25c1da80258322) (w 0x58c26f40278ade 0xacc10d80fb0856 0x3f4054829c805b 0x42c27d8140805f))) (q (q (w 0xc405484de8063 0x162422b80668063 0x1abc29186ab0012 0x43358031006b) (w 0xfd40454039800a 0x1fd41ad88b308da 0x1e0c030828f0a36 0xe43be844d085e)) (q (w 0x14354879b115e 0x1a8415986af0a8a 0x4f4017866a8073 0x1abc2c180350856) (w 0x243c002867b0d42 0xe433d80930072 0x15c1e8402f8d42 0x43c1d7870b061e)))))) (q (q (q (q (q (w 0x11ec23b81711122 0x3bc2cf83f90bf2 0xc44488904806b 0x167c35780010cd6) (w 0x224421f403981de 0x1aa407780350072 0xd6017859f000a 0x1bc009801f0991)) (q (w 0x2c01083f9116a 0x167c01340138b3e 0x4fc0588644803f 0x7f432784b302e2) (w 0x196c00f81df03fe 0x162414f85010026 0x2c34380210d52 0x22ac009401f8b3e))) (q (q (w 0x841fc88b50f46 0x4c42c3821e8027 0x125400e40218d8a 0xdc01d821505d6) (w 0x1b6421880f50afe 0x841e3857b010a 0x90436085cb0baa 0x4c32d8731019a)) (q (w 0x2c343801f08ba 0x4035866b0c56 0x167c35780050d52 0x10fa005c035005e) (w 0x1aa400588eb0036 0x1352005c02f000a 0x242c4857f0822 0x2c29188fb0d56)))) (q (q (q (w 0x2e01a86af000a 0x5742e680bb0659 0x1a4c2cf82b30436 0x1db4007857a8027) (w 0x193c009865b0e62 0x21c40118687008e 0x1aa42c485190a36 0x1abc22c802f000a)) (q (w 0xd40058693077e 0xd400581770002 0xf42005c6af000a 0x3402587a3124a) (w 0x69c32d8219116a 0x151405787f50462 0x133401783f9121e 0x1b2c1af84eb0856))) (q (q (w 0x2c33d86310d5e 0x2c08680010cd6 0x1341f88194801b 0x22940d3843901fe) (w 0x180c2f184f90032 0x1b042e385f50bee 0x63c3f782e305ba 0x18c4365835f0002)) (q (w 0x1abc2a280050d52 0x2c33d802f08ca 0x36266800d0d26 0x432007c0ef0239) (w 0xa2c005c00b001a 0x2c08a80090ea6 0x73430980b68017 0xe8436c85bf0fb6))))) (q (q (q (q (w 0x215445787370f36 0x36377858901d2 0x3c07e80c90049 0x17424b401381de) (w 0x1ac41686d9039a 0x21541fc8013002a 0x2f435580010cd6 0x1a84377858901d2)) (q (w 0x1aec3578557001a 0x4a00cc6a90d5a 0x19ac00c869304d6 0x1a8405e86ab0002) (w 0x1aec3578557001a 0xaa009c6a90d5a 0x31406581d50252 0x3f408c80d101e2))) (q (q (w 0x13d4008800f0c42 0x231c16f86cb0856 0x3435080130cf6 0x1abc2ab80bd0d56) (w 0x433588550d76 0x14354800b0d5a 0xfec0b28596801b 0x93c32d400f8ef6)) (q (w 0x78c16280e30c9e 0x3cc3de807d03be 0xa41688471095a 0xe8c1f9844f0286) (w 0x16fc30786d701f2 0x18c442a801500d6 0x46217858304de 0x22b407380b90e19)))) (q (q (q (w 0x44343800f0d26 0x24463858304de 0x19ac3508089085e 0x1ac2da85e10002) (w 0x5b400a86a910aa 0x1ab400286bb001a 0x3441c80098016 0x124409f80a6801f)) (q (w 0x1cc417482230e96 0x2941f080590cb6 0x433583f90de6 0x1b2c487803f0012) (w 0x1ac36b800f0cf6 0x1aec006816d002a 0x1aa400586ad10aa 0x3740764011800a))) (q (q (w 0x5e4053823f03d2 0xbd409a857b0422 0xfc0088693077e 0x3c33d890f0d96) (w 0x1b5c2f3800908ca 0x5403585bf0b6a 0x1aec42a800d02da 0x14354800b0d5a)) (q (w 0x1bd40d780fa800b 0xc1a004c44d085e 0x1912005c00507fa 0x2c006c005048e) (w 0x4626180908017 0x15043328103000d 0x1a12003c6b90cce 0x1c018800902d2))))))) (q (q (q (q (w 0x1e35c82b30436 0x1a5434481250061 0x151400080070cda 0xcc1238905099a) (w 0x4432240078d5e 0x2c23a8307000e 0x1e00287b9048e 0x1ee423a82f10c89)) (q (w 0xa2c0038005048e 0x1ee2003c00508ea 0x1c183800b8ee6 0x1e0028475000a) (w 0x472008c3fd0d71 0xb421580cb01a2 0x6140a381af0142 0x1f2c349867108a6))) (q (q (w 0x4400080090cd6 0x86c03c82b30d42 0x165a000c0070d5e 0x5c00187610db6) (w 0xc1c00240018002 0x1ab2000c00d0002 0x22fc07e4003800e 0x2f400086ab01de)) (q (w 0x5c3dc8003045e 0x1e0b98005060e 0x26002811b060d 0x2428388850d25) (w 0xc0028247000e 0x2c3548001030e 0x12000c00f060e 0x108ea)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h95 h106 h111 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u60 := (R (R (R Z4150 u50 50) u114 114) u124 124)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2302602 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1210 u72 72),Z2256,Z3550⟩,⟨(R Z550 u140 140),(R u62 (R u26 Z1494 26) 62),Z2487,Z4098⟩,⟨(R Z763 u8 8),Z1777,Z2806,(R Z763 u8 8)⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1345 u59 59) u155 155),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3746⟩,⟨Z609,Z1543,(R Z2643 u113 113),(R (R Z4140 u50 50) u114 114)⟩,⟨(R u1 Z806 1),Z1831,Z2834,(R u1 Z806 1)⟩,⟨(R u6 Z1067 6),Z2025,(R (R Z3311 u124 124) u126 126),(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z386 1),(R u60 (R u26 Z1388 26) 60),(R u106 Z2360 106),Z4022⟩,⟨(R u6 Z647 6),Z1631,Z2683,(R u6 Z647 6)⟩,⟨Z913,Z1884,Z2857,Z913⟩,⟨(R u7 Z1116 7),(R u57 Z2078 57),Z3376,(R u7 Z1116 7)⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1451 u61 61) u157 157),Z2401,Z4073⟩,⟨(R u7 Z700 7),(R u106 Z1721 106),Z2742,(R u7 Z700 7)⟩,⟨Z951,(R u70 Z1935 70),Z2896,Z951⟩,⟨Z1168,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3446,Z1168⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u26 Z1226 26) 57),(R u106 Z2264 106),Z3610⟩,⟨Z556,(R u62 (R u26 Z1500 26) 62),(R u57 Z2505 57),Z4107⟩,⟨Z775,Z1784,Z2812,Z775⟩,⟨Z1037,(R u71 Z1988 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1037⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z1370 u89 89) u95 95) u123 123),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3811⟩,⟨Z616,Z1550,Z2647,(R (R Z4147 u50 50) u114 114)⟩,⟨Z845,Z1841,Z2838,Z845⟩,⟨(R u6 Z1077 6),(R Z2035 u8 8),Z3317,(R u6 Z1077 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1392,Z2383,Z4033⟩,⟨(R u70 Z661 70),(R Z1636 u95 95),(R (R Z2697 u114 114) u124 124),(R u70 Z661 70)⟩,⟨(R Z924 u3 3),Z1892,Z2862,(R Z924 u3 3)⟩,⟨(R u7 Z1124 7),(R u122 (R u106 Z2155 106) 122),Z3384,(R u7 Z1124 7)⟩⟩,⟨⟨Z507,(R (R Z1478 u95 95) u125 125),(R (R Z2456 u64 64) u176 176),Z4082⟩,⟨(R u7 Z706 7),Z1746,(R (R Z2752 u113 113) u125 125),(R u7 Z706 7)⟩,⟨(R Z976 u148 148),(R u70 Z1944 70),Z2906,(R Z976 u148 148)⟩,⟨Z1181,Z2223,Z3488,Z1181⟩⟩⟩,⟨⟨⟨Z187,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2278,Z3644⟩,⟨Z577,(R (R Z1530 u90 90) u126 126),(R (R Z2615 u59 59) u179 179),Z4124⟩,⟨Z784,(R Z1798 u67 67),Z2817,Z784⟩,⟨Z1045,(R u71 Z2000 71),(R (R (R Z3259 u95 95) u123 123) u125 125),Z1045⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u26 Z1376 26),(R u62 Z2337 62),Z3824⟩,⟨Z625,Z1559,(R u60 Z2656 60),Z4153⟩,⟨Z872,Z1850,Z2843,Z872⟩,⟨(R u70 Z1093 70),Z2048,Z3321,(R u70 Z1093 70)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1407,Z2387,Z4063⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),Z2706,(R u70 Z670 70)⟩,⟨Z929,(R Z1903 u69 69),(R (R Z2884 u64 64) u184 184),Z929⟩,⟨(R u7 Z1130 7),(R u106 (R Z2165 u105 105) 106),Z3390,(R u7 Z1130 7)⟩⟩,⟨⟨Z519,(R u26 Z1482 26),(R (R Z2461 u64 64) u176 176),Z4086⟩,⟨(R (R Z735 u95 95) u111 111),Z1752,(R u62 Z2761 62),(R (R Z735 u95 95) u111 111)⟩,⟨Z992,(R u70 Z1950 70),Z2910,Z992⟩,⟨Z1190,(R u60 Z2233 60),Z3500,Z1190⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3689⟩,⟨Z590,Z1536,(R (R Z2620 u59 59) u179 179),Z4128⟩,⟨(R u1 Z795 1),(R Z1820 u164 164),Z2823,(R u1 Z795 1)⟩,⟨(R Z1056 u69 69),Z2013,Z3298,(R Z1056 u69 69)⟩⟩,⟨⟨(R u1 Z377 1),(R u60 Z1384 60),(R Z2351 u42 42),Z3868⟩,⟨(R u6 Z635 6),(R (R Z1612 u64 64) u160 160),Z2666,(R u6 Z635 6)⟩,⟨Z902,(R Z1875 u5 5),Z2847,Z902⟩,⟨(R u70 Z1102 70),(R Z2059 u72 72),Z3351,(R u70 Z1102 70)⟩⟩,⟨⟨Z474,(R (R Z1427 u90 90) u124 124),Z2394,Z4069⟩,⟨Z686,(R u65 Z1673 65),(R (R Z2724 u61 61) u181 181),Z686⟩,⟨Z939,(R u6 Z1920 6),Z2891,Z939⟩,⟨(R u71 Z1152 71),(R (R Z2193 u59 59) u171 171),Z3424,(R u71 Z1152 71)⟩⟩,⟨⟨Z527,(R u62 (R u26 Z1488 26) 62),(R Z2483 u111 111),Z4094⟩,⟨Z752,(R Z1768 u3 3),(R Z2776 u50 50),Z752⟩,⟨Z1001,(R u7 Z1965 7),(R u57 Z2928 57),Z1001⟩,⟨Z1200,(R u106 Z2250 106),Z3521,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 (R u26 Z1220 26) 57),Z2258,Z3606⟩,⟨(R Z551 u140 140),(R u62 Z1496 62),(R u57 Z2499 57),Z4103⟩,⟨Z768,Z1778,Z2807,Z768⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R Z1027 u5 5)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1346 u59 59) u155 155),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3749⟩,⟨Z610,Z1544,(R (R Z2644 u113 113) u123 123),Z4141⟩,⟨(R u65 Z821 65),Z1837,Z2835,(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),Z2028,(R (R Z3312 u124 124) u126 126),(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z396 65),(R u26 Z1389 26),(R u106 Z2362 106),Z4024⟩,⟨(R u6 Z648 6),Z1632,Z2692,(R u6 Z648 6)⟩,⟨Z916,Z1886,Z2858,Z916⟩,⟨(R u7 Z1118 7),(R u57 Z2080 57),Z3378,(R u7 Z1118 7)⟩⟩,⟨⟨Z503,(R (R Z1453 u61 61) u157 157),Z2404,Z4077⟩,⟨(R u7 Z701 7),(R u106 Z1724 106),(R (R Z2747 u113 113) u125 125),(R u7 Z701 7)⟩,⟨Z963,(R u70 Z1938 70),Z2899,Z963⟩,⟨Z1170,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3469,Z1170⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1229 57),Z2267,Z3613⟩,⟨Z567,Z1509,(R u57 Z2506 57),Z4108⟩,⟨Z777,Z1786,Z2813,Z777⟩,⟨Z1039,(R u71 Z1991 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1039⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1371 u89 89) u95 95) u123 123),Z2329,Z3816⟩,⟨Z618,Z1552,(R u60 Z2652 60),(R (R Z4148 u50 50) u114 114)⟩,⟨(R u26 Z847 26),Z1846,Z2839,(R u26 Z847 26)⟩,⟨(R u70 Z1086 70),Z2038,Z3318,(R u70 Z1086 70)⟩⟩,⟨⟨Z421,(R u60 Z1394 60),Z2384,Z4035⟩,⟨(R u70 Z664 70),(R Z1637 u95 95),(R (R Z2699 u114 114) u124 124),(R u70 Z664 70)⟩,⟨Z925,Z1895,Z2863,Z925⟩,⟨(R u7 Z1126 7),(R u122 (R u106 Z2157 106) 122),Z3385,(R u7 Z1126 7)⟩⟩,⟨⟨Z510,(R (R Z1479 u89 89) u125 125),(R (R Z2458 u64 64) u176 176),(R (R Z4083 u50 50) u114 114)⟩,⟨(R u71 Z714 71),Z1748,Z2753,(R u71 Z714 71)⟩,⟨(R Z977 u148 148),(R u70 Z1946 70),Z2907,(R Z977 u148 148)⟩,⟨(R Z1184 u8 8),(R u60 Z2229 60),Z3489,(R Z1184 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u26 Z1292 26) u58 58) u154 154),Z2280,Z3645⟩,⟨Z578,(R (R Z1532 u90 90) u126 126),(R (R Z2616 u59 59) u179 179),(R (R Z4125 u50 50) u114 114)⟩,⟨(R Z786 u72 72),Z1799,Z2819,(R Z786 u72 72)⟩,⟨Z1048,(R u71 Z2003 71),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125),Z1048⟩⟩,⟨⟨Z368,(R u26 Z1378 26),(R u62 Z2339 62),Z3825⟩,⟨(R Z627 u69 69),Z1587,Z2657,Z4154⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1851,Z2844,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1095 70),Z2049,Z3323,(R u70 Z1095 70)⟩⟩,⟨⟨(R u106 Z451 106),Z1409,Z2388,Z4064⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),Z2707,(R u70 Z676 70)⟩,⟨Z931,Z1905,(R (R Z2885 u64 64) u184 184),Z931⟩,⟨(R u71 Z1139 71),Z2170,Z3412,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z521 u67 67),(R u62 Z1485 62),Z2472,Z4089⟩,⟨Z739,Z1754,(R u62 Z2762 62),Z739⟩,⟨Z998,(R u70 Z1951 70),Z2911,Z998⟩,⟨Z1194,(R u60 Z2240 60),Z3501,Z1194⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1322,(R (R Z2300 u61 61) u173 173),Z3690⟩,⟨Z599,Z1538,Z2639,Z4131⟩,⟨(R u1 Z798 1),(R Z1824 u164 164),Z2824,(R u1 Z798 1)⟩,⟨Z1057,Z2019,Z3299,Z1057⟩⟩,⟨⟨(R u1 Z379 1),(R u60 Z1385 60),(R u106 Z2356 106),Z4015⟩,⟨(R u6 Z641 6),(R (R Z1613 u64 64) u160 160),(R u60 Z2667 60),(R u6 Z641 6)⟩,⟨Z903,Z1880,Z2849,Z903⟩,⟨(R u70 Z1103 70),(R Z2060 u72 72),Z3372,(R u70 Z1103 70)⟩⟩,⟨⟨Z484,Z1428,Z2396,(R (R Z4070 u50 50) u114 114)⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R (R Z2726 u61 61) u181 181),(R u7 Z691 7)⟩,⟨Z942,(R u6 Z1921 6),Z2893,Z942⟩,⟨(R u71 Z1155 71),(R (R Z2194 u59 59) u171 171),Z3425,(R u71 Z1155 71)⟩⟩,⟨⟨Z528,(R u62 Z1490 62),(R Z2484 u111 111),(R (R Z4095 u50 50) u114 114)⟩,⟨Z758,Z1773,Z2782,Z758⟩,⟨Z1002,(R u7 Z1967 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1002⟩,⟨Z1202,(R u106 Z2251 106),Z3524,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1223 26) 57),(R u106 Z2260 106),Z3608⟩,⟨(R Z552 u140 140),(R u62 Z1497 62),(R u57 Z2502 57),Z4105⟩,⟨Z771,Z1780,Z2808,Z771⟩,⟨Z1034,(R u7 Z1977 7),Z3211,Z1034⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1347 u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z612,Z1547,(R Z2645 u123 123),Z4142⟩,⟨(R u65 Z830 65),Z1838,Z2836,(R u65 Z830 65)⟩,⟨(R u6 Z1073 6),(R Z2033 u8 8),(R (R Z3313 u124 124) u126 126),(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u60 (R u26 Z1390 26) 60),(R u106 Z2366 106),(R (R Z4025 u50 50) u114 114)⟩,⟨(R u6 Z651 6),(R Z1634 u95 95),(R (R Z2694 u114 114) u124 124),(R u6 Z651 6)⟩,⟨(R Z919 u3 3),Z1889,Z2859,(R Z919 u3 3)⟩,⟨(R u7 Z1120 7),(R u57 Z2081 57),Z3380,(R u7 Z1120 7)⟩⟩,⟨⟨Z504,(R (R (R Z1476 u89 89) u95 95) u125 125),Z2435,Z4078⟩,⟨(R u7 Z703 7),(R u106 Z1730 106),(R (R Z2748 u113 113) u125 125),(R u7 Z703 7)⟩,⟨(R Z973 u148 148),(R u70 Z1940 70),Z2902,(R Z973 u148 148)⟩,⟨Z1174,(R (R Z2220 u105 105) u123 123),Z3470,Z1174⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z1235 57),(R Z2274 u124 124),Z3632⟩,⟨Z575,Z1510,Z2594,Z4109⟩,⟨Z778,Z1789,Z2814,Z778⟩,⟨Z1041,(R u71 Z1994 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1041⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1374 u89 89) u95 95) u123 123),Z2331,Z3817⟩,⟨Z619,Z1553,Z2653,(R (R Z4149 u50 50) u114 114)⟩,⟨(R u26 Z856 26),Z1848,Z2840,(R u26 Z856 26)⟩,⟨(R u70 Z1089 70),Z2043,Z3319,(R u70 Z1089 70)⟩⟩,⟨⟨(R u26 Z424 26),(R u60 Z1395 60),Z2385,Z4038⟩,⟨(R u70 Z667 70),(R Z1638 u95 95),Z2700,(R u70 Z667 70)⟩,⟨Z926,(R Z1900 u69 69),(R (R Z2880 u64 64) u184 184),Z926⟩,⟨(R u7 Z1127 7),(R u122 (R u106 Z2160 106) 122),Z3386,(R u7 Z1127 7)⟩⟩,⟨⟨Z513,(R (R (R Z1480 u89 89) u95 95) u125 125),(R (R Z2459 u64 64) u176 176),Z4084⟩,⟨(R u71 Z717 71),Z1749,(R u62 Z2755 62),(R u71 Z717 71)⟩,⟨Z979,(R u70 Z1947 70),Z2908,Z979⟩,⟨(R Z1187 u8 8),Z2230,Z3491,(R Z1187 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R u26 Z1293 26) u58 58) u154 154),Z2283,Z3661⟩,⟨Z579,(R (R Z1533 u90 90) u126 126),(R (R Z2618 u59 59) u179 179),Z4126⟩,⟨(R Z789 u72 72),Z1805,Z2820,(R Z789 u72 72)⟩,⟨(R Z1051 u69 69),(R Z2005 u111 111),(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z370 1),(R u60 (R u26 Z1379 26) 60),(R u62 Z2343 62),Z3854⟩,⟨(R Z628 u69 69),(R (R Z1609 u64 64) u160 160),(R u60 Z2664 60),Z4158⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1852,Z2845,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1097 70),Z2051,Z3325,(R u70 Z1097 70)⟩⟩,⟨⟨(R u106 Z460 106),Z1418,Z2390,Z4065⟩,⟨(R u70 Z677 70),(R u1 Z1658 1),(R (R Z2721 u61 61) u181 181),(R u70 Z677 70)⟩,⟨Z933,(R u6 Z1914 6),Z2887,Z933⟩,⟨(R u71 Z1146 71),Z2181,Z3413,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z522 u67 67),(R u26 Z1486 26),Z2476,Z4090⟩,⟨Z746,Z1760,(R u62 Z2767 62),Z746⟩,⟨Z999,Z1952,(R u57 Z2926 57),Z999⟩,⟨Z1196,(R u60 Z2242 60),Z3517,Z1196⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1339,(R (R Z2301 u61 61) u173 173),Z3696⟩,⟨(R Z601 u5 5),Z1540,(R (R Z2641 u113 113) u123 123),(R (R Z4133 u50 50) u114 114)⟩,⟨(R u1 Z802 1),(R Z1825 u164 164),Z2829,(R u1 Z802 1)⟩,⟨(R u6 Z1063 6),Z2022,Z3300,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z382 1),(R u26 Z1386 26),Z2357,Z4017⟩,⟨(R u6 Z642 6),Z1626,Z2679,(R u6 Z642 6)⟩,⟨Z905,Z1881,Z2850,Z905⟩,⟨Z1105,(R Z2061 u72 72),Z3373,Z1105⟩⟩,⟨⟨Z490,Z1434,Z2398,Z4071⟩,⟨(R u7 Z694 7),(R (R Z1687 u105 105) u113 113),Z2729,(R u7 Z694 7)⟩,⟨(R Z947 u67 67),(R u6 Z1923 6),Z2894,(R Z947 u67 67)⟩,⟨(R Z1158 u95 95),(R (R Z2195 u59 59) u171 171),Z3441,(R Z1158 u95 95)⟩⟩,⟨⟨Z532,(R u62 Z1491 62),(R Z2485 u111 111),Z4096⟩,⟨(R Z760 u8 8),Z1774,Z2783,(R Z760 u8 8)⟩,⟨Z1003,(R u7 Z1968 7),(R u62 Z3178 62),Z1003⟩,⟨Z1204,(R u106 Z2253 106),Z3545,Z1204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 (R u26 Z1225 26) 57),(R u106 Z2262 106),Z3609⟩,⟨(R Z553 u140 140),(R u62 (R u26 Z1499 26) 62),(R u57 Z2503 57),(R (R Z4106 u50 50) u114 114)⟩,⟨Z772,Z1783,Z2811,Z772⟩,⟨Z1035,(R u7 Z1978 7),Z3231,Z1035⟩⟩,⟨⟨(R u7 Z297 7),Z1356,(R (R Z2327 u105 105) u125 125),Z3757⟩,⟨Z613,Z1549,(R (R Z2646 u113 113) u123 123),Z4143⟩,⟨(R (R Z840 u89 89) u113 113),Z1839,Z2837,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1076 6),(R Z2034 u8 8),(R (R Z3316 u124 124) u126 126),(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 (R u26 Z1391 26) 60),(R u106 Z2368 106),Z4027⟩,⟨(R u6 Z653 6),(R Z1635 u95 95),(R (R Z2695 u114 114) u124 124),(R u6 Z653 6)⟩,⟨(R Z921 u3 3),Z1890,Z2860,(R Z921 u3 3)⟩,⟨(R u7 Z1122 7),(R u57 Z2083 57),Z3382,(R u7 Z1122 7)⟩⟩,⟨⟨Z506,(R (R (R Z1477 u89 89) u95 95) u125 125),Z2439,Z4080⟩,⟨(R u7 Z704 7),(R (R Z1742 u66 66) u114 114),(R (R Z2751 u113 113) u125 125),(R u7 Z704 7)⟩,⟨(R Z975 u148 148),(R u70 Z1941 70),Z2903,(R Z975 u148 148)⟩,⟨Z1178,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3472,Z1178⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u26 Z1286 26),Z2276,Z3635⟩,⟨Z576,(R (R Z1529 u90 90) u126 126),Z2610,Z4123⟩,⟨Z781,(R Z1795 u67 67),Z2815,Z781⟩,⟨Z1043,(R u71 Z1997 71),(R (R (R Z3258 u111 111) u123 123) u125 125),Z1043⟩⟩,⟨⟨(R u71 Z313 71),Z1375,(R u62 Z2332 62),Z3823⟩,⟨Z622,Z1555,(R u60 Z2655 60),(R (R Z4152 u50 50) u114 114)⟩,⟨(R (R Z868 u2 2) u50 50),Z1849,Z2841,(R (R Z868 u2 2) u50 50)⟩,⟨(R u70 Z1091 70),Z2045,Z3320,(R u70 Z1091 70)⟩⟩,⟨⟨(R u26 Z433 26),Z1406,Z2386,(R (R Z4041 u50 50) u114 114)⟩,⟨(R u70 Z668 70),Z1639,Z2703,(R u70 Z668 70)⟩,⟨Z928,(R Z1901 u69 69),(R (R Z2881 u64 64) u184 184),Z928⟩,⟨(R u7 Z1129 7),(R u122 (R u106 Z2163 106) 122),Z3388,(R u7 Z1129 7)⟩⟩,⟨⟨Z516,Z1481,(R (R Z2460 u64 64) u176 176),Z4085⟩,⟨(R u71 Z723 71),Z1751,Z2756,(R u71 Z723 71)⟩,⟨Z984,(R u70 Z1949 70),Z2909,Z984⟩,⟨(R Z1189 u8 8),(R u60 Z2231 60),Z3495,(R Z1189 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R u26 Z1294 26) u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3663⟩,⟨Z580,Z1535,(R (R Z2619 u59 59) u179 179),Z4127⟩,⟨Z792,Z1806,Z2821,Z792⟩,⟨(R Z1053 u69 69),Z2011,(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125),(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z373 1),(R u60 Z1382 60),(R u62 Z2345 62),Z3866⟩,⟨Z633,(R (R Z1610 u64 64) u160 160),(R u60 Z2665 60),Z4164⟩,⟨Z898,(R Z1874 u5 5),Z2846,Z898⟩,⟨(R u70 Z1100 70),Z2054,Z3328,(R u70 Z1100 70)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R (R Z1425 u90 90) u124 124),Z2392,Z4067⟩,⟨(R u70 Z679 70),(R u65 Z1670 65),(R (R Z2722 u61 61) u181 181),(R u70 Z679 70)⟩,⟨Z937,(R u6 Z1915 6),Z2890,Z937⟩,⟨(R u71 Z1148 71),(R (R Z2191 u59 59) u171 171),Z3417,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z526 u67 67),(R u26 Z1487 26),(R Z2482 u111 111),Z4092⟩,⟨Z751,Z1763,(R u62 Z2768 62),Z751⟩,⟨Z1000,Z1958,(R u57 Z2927 57),Z1000⟩,⟨Z1198,(R u60 Z2243 60),Z3519,Z1198⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1344 u59 59) u155 155),(R (R Z2302 u61 61) u173 173),Z3743⟩,⟨(R Z602 u5 5),Z1541,(R (R Z2642 u113 113) u123 123),Z4136⟩,⟨(R u1 Z804 1),Z1828,Z2833,(R u1 Z804 1)⟩,⟨(R u6 Z1065 6),Z2023,Z3310,(R u6 Z1065 6)⟩⟩,⟨⟨(R u1 Z383 1),(R u26 Z1387 26),Z2359,Z4018⟩,⟨(R u6 Z644 6),Z1628,Z2680,(R u6 Z644 6)⟩,⟨Z907,Z1883,Z2855,Z907⟩,⟨Z1110,(R u57 Z2076 57),Z3375,Z1110⟩⟩,⟨⟨Z493,(R (R Z1450 u61 61) u157 157),Z2399,Z4072⟩,⟨(R u7 Z695 7),(R (R (R Z1718 u2 2) u42 42) u50 50),Z2736,(R u7 Z695 7)⟩,⟨(R Z950 u67 67),(R u6 Z1925 6),Z2895,(R Z950 u67 67)⟩,⟨Z1163,Z2205,Z3443,Z1163⟩⟩,⟨⟨Z538,(R u26 Z1492 26),(R Z2486 u111 111),Z4097⟩,⟨(R Z761 u8 8),Z1775,(R (R Z2805 u114 114) u126 126),(R Z761 u8 8)⟩,⟨Z1004,(R u7 Z1973 7),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z1004⟩,⟨Z1207,Z2254,Z3546,Z1207⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
