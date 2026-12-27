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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 138553901154406) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 3195163) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 120409073901723) (lf 105563317338136) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 6644080675) (lf 136351925076026) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 53332287332377) (lf 9372026984762365821102))) (node (node (node (lf 13423149193) (lf 141304358904033) (lf 13423149193) (lf 13423149193)) (lf 102815948431523) (lf 56630151028807) (lf 9298167940976811344076)) (node (node (lf 10256777044239291965458) (lf 3244331) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607919) (lf 5167996997) (lf 130857454854342)) (node (node (lf 10805813403) (lf 109962437656616) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 6107619411) (lf 139104396091627)) (node (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 119311441666201) (lf 132507192074449))) (node (node (node (lf 13825851550) (lf 3187075) (lf 13825851550) (lf 13825851550)) (lf 3288703013) (lf 127008023109831) (lf 69825364451407)) (node (node (lf 3246879176145877778452) (lf 3227975) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3959840803) (lf 14832738501) (lf 136905372803303)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 14832804037) (lf 62129856929839)) (node (node (lf 10847144907794660253730) (lf 139652204838996) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 17114259631) (lf 1794139) (lf 9445818463007429755056))) (node (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30790016974870) (lf 13893198023) (lf 61030211084387)) (node (node (lf 10625756967207516225564) (lf 126456051843126) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738222026781) (lf 118761685827734) (lf 140203907735787)) (node (node (lf 57727649128485) (lf 1835104) (lf 57727649128485) (lf 57727649128485)) (lf 12953526449) (lf 14698496154) (lf 16712016089)))) (node (node (node (node (lf 1335443) (lf 1040478) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 138554169589866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 123709890977997)) (node (node (lf 954862087519273109) (lf 3211553) (lf 954862087519273109) (lf 954862087519273109)) (lf 62125695688745) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 981886983952629915) (lf 123155503644696) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 132505178579145) (lf 129758144315562)) (node (node (lf 6644129827) (lf 116561118134336) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 66526963769417) (lf 62129856946281))) (node (node (node (lf 147339658756124) (lf 141304224686273) (lf 147339658756124) (lf 147339658756124)) (lf 129204361715875) (lf 12027664488512367419458) (lf 53332690034775)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 6241787981) (lf 130857387475110)) (node (node (lf 12684894365) (lf 1376296) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 6107586579) (lf 139104127639725)) (node (node (lf 98967590576290) (lf 131954818023496) (lf 98967590576290) (lf 98967590576290)) (lf 12953542815) (lf 123709622493337) (lf 141303419347177))) (node (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (lf 7315234853) (lf 1035945575865450695) (lf 105784551419033653416149022)) (node (node (lf 84122774184073) (lf 3244363) (lf 84122774184073) (lf 84122774184073)) (lf 33538661720085) (lf 1695823) (lf 136904835915945)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (lf 32989308665898) (lf 990910679573102740) (lf 69826572574799)) (node (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 1144019870952112286) (lf 51133398278171) (lf 6577340466))) (node (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (lf 3154468903) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 12416639127) (lf 1712209) (lf 59930564976683)) (node (node (lf 123708011454623) (lf 138550679928886) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 53332287348821) (lf 132507192058063)) (node (node (lf 3837174995301750325256) (lf 136354475212896) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17248559281) (lf 53332555816989) (lf 2072701)))) (node (node (node (node (lf 1122313) (lf 17181958382) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 3227941) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 129206509461699) (lf 495453140528414758)) (node (node (lf 4093878299) (lf 131951596797976) (lf 4093878299) (lf 4093878299)) (lf 66524816023577) (lf 1080978823360118984) (lf 62129722712141)) (node (node (lf 93469629776035) (lf 126456722931776) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138605) (lf 123709622509781) (lf 508967238281003088))) (node (node (node (lf 13691617436) (lf 141303956119745) (lf 13691617436) (lf 13691617436)) (lf 1053937981860438178) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (lf 1080969475564880040) (lf 7315628109) (lf 62129454243881)) (node (node (lf 14832607389) (lf 136350717116456) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 51132995624981) (lf 1135039063399415980)) (node (node (lf 56627600613411) (lf 119860995244116) (lf 56627600613411) (lf 56627600613411)) (lf 17114341559) (lf 123709622395033) (lf 141303419347121))) (node (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 48933166964805) (lf 53332690051105)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (lf 270245118056103956) (lf 7449747535) (lf 132506789159081)) (node (node (lf 35736342749209) (lf 102266795671606) (lf 35736342749209) (lf 35736342749209)) (lf 32438948806682) (lf 52232641372183) (lf 61030076833839)) (node (node (lf 127005875298467) (lf 138552827412566) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 423388948615217178) (lf 2072789))) (node (node (node (lf 10182981059645553156114) (lf 3227925) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11879702699) (lf 8560262142083443769540) (lf 1153045214430691488)) (node (node (lf 87421711769747) (lf 3342703) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 62127843418185) (lf 495455339820105802)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 53332287348809) (lf 140203773485287)) (node (node (lf 128104447402149) (lf 1917034) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 68725718605901) (lf 8389361724)))) (node (node (node (node (lf 145140367032329) (lf 141304359002305) (lf 145140367032329) (lf 145140367032329)) (lf 10994520702001000833058) (lf 116561924391109) (lf 123709890928845)) (node (node (lf 47832446984211) (lf 3227943) (lf 47832446984211) (lf 47832446984211)) (lf 11216124835161333678124) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 6241394717) (lf 98967321215016) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 5839167571) (lf 68727060930637)) (node (node (lf 1315075283132653602) (lf 138551351017536) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 139101174472861) (lf 123709622509769) (lf 508966138500743216))) (node (node (node (lf 148439304618014) (lf 9482770506747171569856) (lf 148439304618014) (lf 148439304618014)) (lf 3288703019) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 963857191877664914) (lf 3227973) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187603) (lf 15906480331) (lf 66528037642313)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 396363501956268052) (lf 1957999)) (node (node (lf 30239724199971) (lf 128657088397396) (lf 30239724199971) (lf 30239724199971)) (lf 12550856863) (lf 8265118743802991411352) (lf 9445818464107210014896))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 3837319124235667931144) (lf 436900847076180000)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 7449862223) (lf 1080992019110232232)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 396364601467912214) (lf 69826438291503)) (node (node (lf 1035927981531660455) (lf 131956025983066) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 292766964886405152) (lf 14765744330) (lf 2039929))) (node (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 120407060603027) (lf 92369177608216) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 12396716465226540220488) (lf 495454789460115498)) (node (node (lf 1008911880453079192) (lf 1523770) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570810925) (lf 48934106505241) (lf 140203773485231)) (node (node (lf 128104447402121) (lf 2080894) (lf 128104447402121) (lf 128104447402121)) (lf 6644359235) (lf 53332555767837) (lf 17249050845))))) (node (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 139653412798566) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 810733705035423890) (lf 3244315) (lf 810733705035423890) (lf 810733705035423890)) (lf 1958063) (lf 12175328513094859710530) (lf 13060772241828601151522)) (node (node (lf 120409073868947) (lf 109961363914776) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 132505178595529) (lf 130857723322570)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 66526426865737) (lf 9372026984762097385646))) (node (node (node (lf 368669) (lf 141304358904001) (lf 368669) (lf 368669)) (lf 129204227498147) (lf 56630687899719) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 6241755211) (lf 130857454854310)) (node (node (lf 10537361557) (lf 116559507521576) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 5839151171) (lf 132507057873101)) (node (node (lf 99517413531813) (lf 1638472) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 136903762043033) (lf 132507192074417))) (node (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 963883583378350274) (lf 69825364451359)) (node (node (lf 3246879172297385738248) (lf 3342663) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959840787) (lf 15906480325) (lf 132506789404873)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 96218610196643) (lf 119861129461846) (lf 96218610196643) (lf 96218610196643)) (lf 17114259615) (lf 52233044189267) (lf 811091))) (node (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 119311039013063) (lf 141302345474265)) (node (node (lf 7969822190145161560200) (lf 3195235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 16040714443) (lf 61030211084331)) (node (node (lf 88521357631641) (lf 128655075131446) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 118761685827734) (lf 132507192090831)) (node (node (lf 2066251531580122365960) (lf 126458870415456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12953526433) (lf 1810525) (lf 16711884985)))) (node (node (node (node (lf 1597587) (lf 8523726942) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 136355548954736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1459208065542299714) (lf 139103322218715)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 129206375243971) (lf 56631493189671)) (node (node (lf 1286173) (lf 1245208) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 132506252353741) (lf 130857655943338)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 53332287234073) (lf 62129856946257))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 12027736546106405347394) (lf 53332690034767)) (node (node (lf 118208171548823) (lf 3309873) (lf 118208171548823) (lf 118208171548823)) (lf 864788446912544936) (lf 7315529805) (lf 1908841)) (node (node (lf 14832378013) (lf 126455112319016) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 102157552558725185994768402) (lf 139104396091597)) (node (node (lf 98967590600869) (lf 136352864600136) (lf 98967590600869) (lf 98967590600869)) (lf 17114341563) (lf 119311307448473) (lf 132507057856721))) (node (node (node (lf 5570207763) (lf 3326211) (lf 5570207763) (lf 5570207763)) (lf 7315365933) (lf 1035945575865442498) (lf 105785658228184424664121374)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524986916) (lf 5436465227) (lf 128108608430249)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (lf 32989308665882) (lf 1761367) (lf 69826572574767)) (node (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 1144019870952046750) (lf 52232909905947) (lf 2072825))) (node (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 128107668906181) (lf 141302345441441)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 12282290327) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 106113677893785) (lf 139650191573046) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 48934106603593) (lf 132507192058031)) (node (node (lf 3837174995301750308872) (lf 138553498501216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 17248559265) (lf 51133398294605) (lf 68726792364093)))) (node (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 112163609419970) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3309861) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 129207314800843) (lf 468430992672604198)) (node (node (lf 6241361947) (lf 136349643374616) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 1080987069898670284) (lf 62129722712109)) (node (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 119311441764553) (lf 508967238281003056))) (node (node (node (lf 385055) (lf 141303419248833) (lf 385055) (lf 385055)) (lf 1053944579064430763) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 118209782145171) (lf 3309885) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 14027432139) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 138549740404776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 51132995510293) (lf 1080994218401956012)) (node (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 17114341551) (lf 136904298930329) (lf 141303419314385))) (node (node (node (lf 3025491222364862709779) (lf 3227913) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686309) (lf 48933703852103) (lf 53332689952801)) (node (node (lf 88520954912905) (lf 3277139) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524872212) (lf 6375989323) (lf 136904835670185)) (node (node (lf 53328528793625) (lf 105565330604086) (lf 53328528793625) (lf 53328528793625)) (lf 12685107371) (lf 423386749323591750) (lf 69826438324303)) (node (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 35738154893360) (lf 414381199000682522) (lf 2072757))) (node (node (node (lf 86321931657363) (lf 3277077) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 7969930299079227113608) (lf 1153045214430625952)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 62128917192781) (lf 495455339820105770)) (node (node (lf 864779649745649816) (lf 117660227125306) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311925) (lf 66526963769431) (lf 131407411994831)) (node (node (lf 101716705222823) (lf 1966192) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 68725718605853) (lf 68726725247036)))) (node (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 1630279) (lf 123709890928797)) (node (node (lf 47832447049751) (lf 3309863) (lf 47832447049751) (lf 47832447049751)) (lf 11216124835161333661736) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 4093878293) (lf 100066832859176) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 6107603027) (lf 68727060930605)) (node (node (lf 1315079681447600162) (lf 139650862661696) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 7084401006900703232156) (lf 136904298930391) (lf 132507192107241))) (node (node (node (lf 1433759) (lf 9482770506746634698944) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 118211393151171) (lf 52232909938767)) (node (node (lf 963870386419851410) (lf 3260741) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959873587) (lf 14027432133) (lf 66528037642281)) (node (node (lf 6375612447) (lf 105565196386356) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594024) (lf 414379549934518292) (lf 62129856929895)) (node (node (lf 56628540137507) (lf 131955623329876) (lf 56628540137507) (lf 56628540137507)) (lf 17114292407) (lf 9150562459341049888920) (lf 8892402629997261095088))) (node (node (node (lf 84672462880915) (lf 3260685) (lf 84672462880915) (lf 84672462880915)) (lf 15906218149) (lf 3837319128084159971336) (lf 436900847076114464)) (node (node (lf 7969714099905612644488) (lf 3244383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 14027448523) (lf 1117020816129196200)) (node (node (lf 53330676293657) (lf 119858981978166) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 423386749323493398) (lf 110620845065368920025317422)) (node (node (lf 1035927981531652258) (lf 136354072559706) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12953559217) (lf 14765744282) (lf 17249018089))) (node (node (node (lf 117110136283283) (lf 3277079) (lf 117110136283283) (lf 117110136283283)) (lf 1433771) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 120409073885339) (lf 98966247473176) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 12396716473473078771788) (lf 131407546245323)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 66526426882073) (lf 140203773452495)) (node (node (lf 101716705222821) (lf 128658296356966) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 68725987057741) (lf 141304224653533))))) (node (node (node (node (node (lf 548899) (lf 8523726942) (lf 548899) (lf 548899)) (node (lf 128104984289417) (lf 131957099724906) (lf 128104984289417) (lf 128104984289417)) (lf 46734143692867) (lf 105181121531399715726917660)) (node (node (lf 954848893111279762) (lf 3277083) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 120410416455883) (lf 1892455)) (node (node (lf 837756402579759250) (lf 116558433779736) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 132506252353743) (lf 130857723322538)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 48933972287513) (lf 9372022478413690945710))) (node (node (node (lf 630813) (lf 141304358772929) (lf 630813) (lf 630813)) (lf 129205167038635) (lf 56630687883331) (lf 9298154428528259072156)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833321) (lf 7315497035) (lf 127558852591782)) (node (node (lf 12684861595) (lf 117659019165736) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 5839151123) (lf 132507057873069)) (node (node (lf 94569275629730) (lf 126457259802696) (lf 94569275629730) (lf 94569275629730)) (lf 12953542839) (lf 123709622493385) (lf 141303419363537))) (node (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 1035941177416278210) (lf 69825364418639)) (node (node (lf 3246879176145877778440) (lf 3162443) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1482805) (lf 15906611405) (lf 132506789404841)) (node (node (lf 10805829783) (lf 1474612) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 14832803989) (lf 62129856897103)) (node (node (lf 100616656707747) (lf 123159664394326) (lf 100616656707747) (lf 100616656707747)) (lf 864793395251757214) (lf 52233044189259) (lf 811059))) (node (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 128107668906183) (lf 123709890896033)) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (lf 30790016876566) (lf 16040714439) (lf 59930565173323)) (node (node (lf 106113677910169) (lf 131953610063926) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 14430027926) (lf 132507192090799)) (node (node (lf 3837174995301750325284) (lf 128657893703776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 17248559289) (lf 53332555817045) (lf 141303956185305)))) (node (node (node (node (lf 1597603) (lf 8523726942) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 138554572243056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1459212463857246274) (lf 123709890977949)) (node (node (lf 17044108140563) (lf 3178789) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605737) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 132506252353737) (lf 1941613)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 66526963769369) (lf 62129856946225))) (node (node (node (lf 1679517) (lf 141303956250849) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 12027736550504854511682) (lf 69825498701915)) (node (node (lf 118209782161559) (lf 3178809) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026328744) (lf 6241755205) (lf 66528037642343)) (node (node (lf 12684861589) (lf 128654135607336) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 1744981) (lf 139104396091565)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 12953510063) (lf 136903762026649) (lf 132507057856689))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 1646665) (lf 1843297)) (node (node (lf 119307817394327) (lf 3178833) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986900) (lf 5436465223) (lf 136905372803273)) (node (node (lf 1302679) (lf 138550545711156) (lf 1302679) (lf 1302679)) (lf 32989308600346) (lf 52232641470487) (lf 69826438324327)) (node (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (lf 1144019870683611294) (lf 423388948615282762) (lf 2040021))) (node (node (node (lf 10182836931263069331474) (lf 3178773) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 128106595131529) (lf 1153045214430691536)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167352037526) (lf 62128917192783) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 66526426882133) (lf 140203907735759)) (node (node (lf 97318121824421) (lf 139653010145376) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 68725718605909) (lf 8389492828)))) (node (node (node (node (lf 145138219417609) (lf 141304359002353) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 116561655931074) (lf 139103053766861)) (node (node (lf 47832447000599) (lf 3162407) (lf 47832447000599) (lf 47832447000599)) (lf 11215908654132681343016) (lf 129207314768067) (lf 495453140528185382)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 94298575369917379513745432) (lf 1080987069898670280) (lf 68726792478797)) (node (node (lf 29139809902627) (lf 131954281152576) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 136903762043093) (lf 508967238280806448))) (node (node (node (lf 647199) (lf 9482770506747171700960) (lf 647199) (lf 647199)) (lf 1053944579064422562) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 13758980293) (lf 66527500754985)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 414379549934633028) (lf 1135037413930401964)) (node (node (lf 56628003282983) (lf 1736788) (lf 56628003282983) (lf 56628003282983)) (lf 17114341535) (lf 136903761928345) (lf 141303419314353))) (node (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 44535120453641) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 3277149) (lf 119307280490633) (lf 119307280490633)) (lf 12685058213) (lf 6375989319) (lf 1117024664621465800)) (node (node (lf 53330676293663) (lf 109963377180726) (lf 53330676293663) (lf 53330676293663)) (lf 12685107355) (lf 3468384250458863616022) (lf 69826438324271)) (node (node (lf 819750800968704162) (lf 123159932829786) (lf 819750800968704162) (lf 819750800968704162)) (lf 35738154893344) (lf 423388398255423514) (lf 1745077))) (node (node (node (lf 99516071190675) (lf 3162391) (lf 99516071190675) (lf 99516071190675)) (lf 1450159) (lf 8560226109437932765320) (lf 1153045214162190496)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 62128917192777) (lf 495455339819909162)) (node (node (lf 1008894837821505688) (lf 119859250413626) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311917) (lf 53332287348761) (lf 131407411994799)) (node (node (lf 97318121824393) (lf 2031736) (lf 97318121824393) (lf 97318121824393)) (lf 5570601027) (lf 53332555767885) (lf 68726725247036)))) (node (node (node (node (lf 11275534473) (lf 141304358969569) (lf 11275534473) (lf 11275534473)) (lf 102816082665643) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 10256632915856673923090) (lf 3162411) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 106114751783081) (lf 1053962173263995074) (lf 128108608413863)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 5704933443) (lf 13429734148749316948012)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 123709622509721) (lf 132507192107217))) (node (node (node (lf 1695903) (lf 9482761497348356702400) (lf 1695903) (lf 1695903)) (lf 4094009387) (lf 127007486173379) (lf 69825364451415)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 14832771277) (lf 62129453998121)) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433594008) (lf 14832836821) (lf 69826572574827)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 17114292399) (lf 9150593986187843141784) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 3837319128084159954952) (lf 436900846807679008)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 14027448519) (lf 1117024664621220008)) (node (node (lf 10625612834976808796184) (lf 123157516910646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738222026805) (lf 14497276102) (lf 110621361574202983892762670)) (node (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 12953559201) (lf 120960977551514) (lf 17249018073))) (node (node (node (lf 99516339658901) (lf 3326231) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 1663051) (lf 6913024035)) (node (node (lf 102815008776339) (lf 100065759117336) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 114912858317001) (lf 131407546245291)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 53332287332425) (lf 140203773452463)) (node (node (lf 97318121808009) (lf 131956831289446) (lf 97318121808009) (lf 97318121808009)) (lf 13624713411) (lf 68725987057693) (lf 16980484317))))) (node (node (node (node (node (lf 141841429446674) (lf 1040494) (lf 141841429446674) (lf 141841429446674)) (node (lf 6789194545579406164104) (lf 136355146301546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 954862087519248530) (lf 3178785) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622121) (lf 129206509478091) (lf 61029942616103)) (node (node (lf 981871590655615122) (lf 117657945423896) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 6644097059) (lf 109964048269376) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 66526426865689) (lf 1974385))) (node (node (node (lf 630829) (lf 141304224686305) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 56630687948871) (lf 9298167940976408625308)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 6107586627) (lf 139104127639757)) (node (node (lf 98967322140834) (lf 128656283091016) (lf 98967322140834) (lf 98967322140834)) (lf 12953542831) (lf 136904298930389) (lf 141303419363505))) (node (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 1035945575462789314) (lf 69825364418591)) (node (node (lf 3246879176145877762056) (lf 3195211) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 33538661834773) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 1319071) (lf 126455917625396) (lf 1319071) (lf 1319071)) (lf 270248416591036442) (lf 14295802005) (lf 62129856897071)) (node (node (lf 127004935774371) (lf 1753174) (lf 127004935774371) (lf 127004935774371)) (lf 1144019870952112302) (lf 52233044189211) (lf 679987))) (node (node (node (lf 46731190542357) (lf 3260687) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 128106595147913) (lf 141302345474209)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 30239925518358) (lf 1071971074416656582) (lf 59930565173291)) (node (node (lf 123705863954585) (lf 136351656640566) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 1777753) (lf 140203907735783)) (node (node (lf 3837174991453258285064) (lf 131956428636256) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 12953460897) (lf 68725987057755) (lf 1153058409375531192)))) (node (node (node (node (lf 13020446866) (lf 17249067247) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034107016) (lf 139654083887216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 3195173) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 120410416439491) (lf 495453140528414790)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 1008921229322191048) (lf 68727060930667)) (node (node (lf 11476983971) (lf 1572928) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 66526426767385) (lf 62129856913457))) (node (node (node (lf 1679533) (lf 141303956250817) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 100615985488019) (lf 3178813) (lf 100615985488019) (lf 100615985488019)) (lf 1080969475564880044) (lf 7315497029) (lf 62129454243913)) (node (node (lf 14832345237) (lf 131952670539816) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 48933972369429) (lf 1135039063399416012)) (node (node (lf 30239321546787) (lf 117661971955796) (lf 30239321546787) (lf 30239321546787)) (lf 12953510047) (lf 136904298930377) (lf 141303419347153))) (node (node (node (lf 3422740499) (lf 3178761) (lf 3422740499) (lf 3422740499)) (lf 11611234469) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 119307280507017) (lf 3211601) (lf 119307280507017) (lf 119307280507017)) (lf 252230719546621972) (lf 6376005711) (lf 136905372803241)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 47834326425623) (lf 61030076833871)) (node (node (lf 127005338427555) (lf 136353804124246) (lf 127005338427555) (lf 127005338427555)) (lf 1144016572148727966) (lf 423388948615282714) (lf 2039989))) (node (node (node (lf 10182981046451145187346) (lf 3195157) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 495422350444281894) (lf 128107668971721) (lf 1013430876934635680)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 48934106603545) (lf 140203907735727)) (node (node (lf 92919941079177) (lf 1884262) (lf 92919941079177) (lf 92919941079177)) (lf 9445602263833815416992) (lf 51133398294557) (lf 8389492796)))) (node (node (node (node (lf 145140366901257) (lf 141304359002337) (lf 145140366901257) (lf 145140366901257)) (lf 58827831861283) (lf 116561924366530) (lf 139103053766813)) (node (node (lf 30238650327059) (lf 3211559) (lf 30238650327059) (lf 30238650327059)) (lf 11216124826914795126824) (lf 981897982156300482) (lf 495452590436827174)) (node (node (lf 4093911069) (lf 139648178307096) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 1080987069898653896) (lf 68726792478765)) (node (node (lf 29140078370853) (lf 136352327729216) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 119311441764505) (lf 508967238012370992))) (node (node (node (lf 647215) (lf 9482770506747171700928) (lf 647215) (lf 647215)) (lf 1417261) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 819742003801809042) (lf 3178821) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187619) (lf 14832738507) (lf 57731273269289)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 414379549934632980) (lf 1135039063399170220)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 12550856879) (lf 9150593986187843240136) (lf 9445818464107210014928))) (node (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 3837319128084159971396) (lf 436900847076180048)) (node (node (lf 101715631349897) (lf 3342685) (lf 101715631349897) (lf 101715631349897)) (lf 12148056213) (lf 7449731143) (lf 1117024664621465768)) (node (node (lf 35736342732825) (lf 116560447045686) (lf 35736342732825) (lf 35736342732825)) (lf 12550758555) (lf 423386749323591702) (lf 69826438291535)) (node (node (lf 1035923583082487970) (lf 1785946) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35737886392352) (lf 121510733373595) (lf 138555109834932))) (node (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 12396644407632502292552) (lf 486447590205374506)) (node (node (lf 1008911880453079196) (lf 123157785346106) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311901) (lf 66526426882121) (lf 140203773485263)) (node (node (lf 128104984289447) (lf 2064508) (lf 128104984289447) (lf 128104984289447)) (lf 6644342851) (lf 68725987057749) (lf 17249050861)))) (node (node (node (node (lf 13423018121) (lf 141304358969537) (lf 13423018121) (lf 13423018121)) (lf 129204361732267) (lf 56629748359235) (lf 139103322218653)) (node (node (lf 10256777031044749778962) (lf 3195179) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030849705) (lf 1679437) (lf 131407143297191)) (node (node (lf 6241624093) (lf 105564391079976) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 5704933395) (lf 13429788191944845393964)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 136903762043081) (lf 141303419363561))) (node (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 15906513101) (lf 66527500509225)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433495704) (lf 14564368581) (lf 62129856929871)) (node (node (lf 10846928735012546469922) (lf 138552693194836) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 17114292383) (lf 9150593986187708924056) (lf 9445818464106941382832))) (node (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 114912455614661) (lf 436899747296051232)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30790016974886) (lf 16040730831) (lf 1925227)) (node (node (lf 10625756950164884652056) (lf 1490998) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026797) (lf 14497276054) (lf 132507192090855)) (node (node (lf 26940786663433) (lf 139652607492186) (lf 26940786663433) (lf 26940786663433)) (lf 17248559293) (lf 120960977551514) (lf 17249018041))) (node (node (node (lf 117108525703317) (lf 3162395) (lf 117108525703317) (lf 117108525703317)) (lf 1433767) (lf 58829979623499) (lf 7181459523)) (node (node (lf 120407194820755) (lf 102264782405656) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 132505178595533) (lf 130307900137643)) (node (node (lf 2885984291) (lf 131953878499386) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 66526963769429) (lf 8855513644349823500462)) (node (node (lf 128105521160357) (lf 136354877866086) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 68725718556749) (lf 16980353213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26f44e7856913d1 0x15fc2b689c4942f 0x26bc2b989b29433 0x278250bca171432) (w 0x27ca50cc9c70ae6 0x286e4fa89ef0d5a 0x287617b82fd1275 0x28744a98307126d)) (q (w 0x15cc2bb89a0943f 0x27142c4899e9443 0x1ab44dd4a219442 0xc3c48d4a23936e) (w 0xc1c4a94a2592a6 0x28a60568560944f 0xe2515c3fd0e05 0x23dc4314a2d90c6))) (q (q (w 0x28be00380391086 0x1002518c1bb037a 0x10e42ae4a33891e 0x28de1b987ee946b) (w 0xc251cc4930bb1 0x278a393c7290e4e 0x23d442a47298d26 0x28ee0038029107e)) (q (w 0x12543844a3d80d6 0x290641f8006947f 0x1a42521c84100c6 0x211442b4a458e76) (w 0x218c523c029108b 0x215c47b88889493 0x102525c02902be 0x293e3bc8a4d8eee)))) (q (q (q (w 0x642528c48d0061 0x12e40184a5384fe 0x2956382870b04ba 0xe3e1c7838d0061) (w 0x102a52bc6150061 0xe44308841116e 0x296e0db82de94b3 0x176a52ec09505c1)) (q (w 0x2645184a5f8206 0x20544084a618136 0x102532c76d14c7 0x29a61df8a67877a) (w 0x3a535c73b13c5 0x2042536c495045a 0xa0c0204a6f9036 0x29ce3b4804094e3))) (q (q (w 0x29d60e386c90d49 0x10253bc22d0e15 0x13945384a7989ca 0xe461c8803094f7) (w 0x29f615a83690595 0x228e44288ed1145 0x158253fc5990ce9 0x23cc4604a818b26)) (q (w 0x1a92541c8651183 0x13643474a858872 0x2a02543c4270aa6 0x23cc44c4a818872) (w 0x2a26210868e9133 0x201a545c5e70fe1 0xe5c0184a8d8e86 0x2a463b78040951f))))) (q (q (q (q (w 0x2a4e19a82a90419 0x178254ac6070bb5 0xd741a44a97892a 0x2a6e15483ee9533) (w 0x202254ec5910abd 0x10fc2b24a9f8c5a 0x2a8e24985e09543 0x2012552c3630fe1)) (q (w 0x135c4024aa78e92 0x23dc4404aa98aa6 0xe407788631103 0x202426c88069557) (w 0x21fe47a887e955b 0x157a557c72d0061 0x13444024ab18b32 0x2ace31b865d09a3))) (q (q (w 0x2ad632087531019 0x1a8255bc27f0081 0x1dec4084ab98872 0x2af631988089577) (w 0x2aba55fc1cd0d45 0x1cac3e04aaf8e56 0x2b0e3ab88049583 0x1112562c2b3059d)) (q (w 0x13d432e4ac787f6 0x2b2e1b4834a9593 0x213601c884d10d5 0x23d446c486b91c2) (w 0x2a6e1958a9a91b3 0x1a3a268c4cf09a1 0x19e43568acd8846 0x2b463b08a6e959f)))) (q (q (q (w 0x1aa2569c1ad0d45 0x18a432c4ad58836 0x2b660e882ec95af 0x1a8256dc1ad0d51) (w 0x10d42b14add8ed2 0x2b860e282ec95bf 0x67c571c1c30415 0x29ce3b58a7295cb)) (q (w 0x1a82573c77b0081 0x16c433a4ae9886e 0x2bb60b880e095d7 0x140c3df4aef8666) (w 0x136c3df4af18eda 0x185c52b4af389c6 0x157c231856494af 0x2bde00980c695eb))) (q (q (w 0x1dac3df4af98612 0x2bf6260841695f7 0x278457fc59b138d 0x2c0e05a80409603) (w 0x1314018861f0e69 0x2b762208adc960b 0x2c1e0b7861f0ce1 0x2c263b581cf0d45)) (q (w 0x832547c399151d 0x2c3618f8b0b839a 0xe761cf802b0739 0xe7e1fe84b5082d) (w 0x23ba462c8f51189 0xe43ad886911be 0x23be03482cc8eb7 0x154a587c3730fe1)))))) (q (q (q (q (q (w 0x21045204b118846 0x290603485369083 0x21540144b138a32 0x2c5e36586a0962b) (w 0xc1c15a835d0595 0x2c6e03282cc9633 0x120258ec74d100d 0x2c7e37c86f3094a)) (q (w 0xe2590c2b305c1 0x23dc4214a499492 0x147428f8a3a9087 0x2c9629188409647) (w 0x1a42593c31707dd 0x13d43cc4b298e9a 0x2cb627a87909657 0x2012597c2bb05c1))) (q (q (w 0x1d343474b318c66 0x2cd624c85e09667 0x1a9259bc4990bb1 0x7443544b3983a2) (w 0x120446288549677 0x146429b48558052 0x2cfe30885d8967b 0x195a5a0c73d1009)) (q (w 0x146429a4b438c52 0x2d1e39c87ba968b 0x155a5a4c2930f25 0x56c32c4b4b812a) (w 0x6dc14981e8969b 0x2d461ad87f0969f 0x3825a9c5871481 0x195a5aac0ad0642)))) (q (q (q (w 0x2d662be8b5789ea 0xb3a5adc1b70d21 0x2a0c01c4b5d80d2 0x2d7e2c68b4c9507) (w 0x195a5b0c2b30595 0x1a3a5b1c4f50b12 0x2d9e39d8b658cf2 0x2d2a5b4c3690fe1)) (q (w 0x40c59a4b6b8a42 0x1c3c3f64b6d8016 0x2dc639c87bc96df 0xe25b9c4230ab1) (w 0x298416f486590ca 0x1d0c4024b7585c2 0x2de639c880696ef 0x2d5a5bdc1c70d45))) (q (q (w 0x1d9c4084b578ae2 0x2dc2b24b7d902a 0x2cd25bfc00b087e 0x159259ac00b00b2) (w 0x164c51a4b818116 0x2e162a8845a9707 0x1e625c3c7711021 0x204c4084b898526)) (q (w 0x38c02a80ba9027 0xad41654b8b81c2 0x219c476887a971b 0x20f25c7c039013a) (w 0x12625c8c8110756 0x23d44304b9387fa 0x2e560a6856490c3 0x1025cbc3c30081))))) (q (q (q (q (w 0xacc4a84b998766 0xf040204b9b856a 0x2e7e1da8040973b 0x1146228844f0cad) (w 0xb7a5d0c51b0f91 0x12fc2874ba38576 0x25f41b18992974b 0x2ea62b48b44974f)) (q (w 0x1cec357870f0f21 0xbc1cd4bab89ea 0x18b45af439b805a 0x187c0184bad8bca) (w 0x15e42ac461d8c3a 0x191c404461f812a 0x1fc408b8658975f 0xec1e34bb18bfa))) (q (q (w 0xaec1a543c78792 0x22fe47a88be8793 0x2ece01c8861114d 0xbc3984bb5852a) (w 0x1c34382472f8e5e 0x20cc28687be8e63 0x2ee629089b0976f 0x5d25ddc4910801)) (q (w 0x20120bac1430242 0x1d344024bbd8c5a 0x6ec33e8690977f 0x2f0e2f387ec9783) (w 0x6a25e2c01b01b1 0x48c0434bc7831a 0x99416f4bc980ae 0x22e647988b89797)))) (q (q (q (w 0xa5401488451151 0x210e4218006908b 0xb8a454c1c70351 0x2f36159809505ea) (w 0x26c2334c6690f81 0x1c3c3f74bcf8bce 0x3f607e800e97a3 0x18f45e9c5210aa5)) (q (w 0xa446f885c97ab 0x2f5e1ff844290bb 0xb325ecc11d0599 0x2022032c06506f6) (w 0x9b416f4bdb8c72 0xde42fd802897bb 0x2f7e3f787ed06f6 0x17f45f0c37b0fe1))) (q (q (w 0x11741f8840c97c7 0x108c5b2440d88b6 0x2186430803896cb 0xc25f2c16f0e4d) (w 0xc25f3c7230e4a 0x1d8c0204be9844a 0x142c3394beb8eca 0x2fbe29089ae97db)) (q (w 0x2f7c38b87150051 0xe443188f710ae 0x10242bcbe30ea6 0x6c071486382d2) (w 0x2fc617a8a5c97bf 0x11e25f9c49309cd 0x1dcc3814bf58036 0x137c3e04bf78926))))))) (q (q (q (q (q (q (w 0x5ac1f74bf98f72 0x2ff6249870297f7 0x19cc33681710b75 0x300622086a897ff) (w 0x11ca601c18b03b5 0x6c0704c0589fa 0x189c01783a2980f 0xc141ea4c098262)) (q (w 0x9341574c0b82b6 0x20fc47a888c981b 0x19ec33e80070332 0x67c0d18230907f) (w 0x2e4e25a8b92981f 0x2c1a5e3c24f178d 0x1cec5674b079056 0x211e4238006959f))) (q (q (w 0x1a424c849000d 0x216c01440079096 0x216642c80289097 0xe2014c85f0051) (w 0x21a401c485b90ce 0x14ae469852a8073 0x1a0a42fc8e50d05 0x23d443a468391c6)) (q (w 0x21a647a889490cf 0x21ba43ac8f51139 0x23dc447486f91ee 0x225647b889e911f) (w 0x1a0a44ec8f7118d 0x23cc429468391ee 0x21c6479887090a7 0x224243cc8f310f1)))) (q (q (q (w 0x23cc423489191e6 0x227e47688ba908f 0x212a424c8ed1091 0x23b442d484b91da) (w 0xe646f803890b7 0x1a43ec8b510f9 0x22d40144007916a 0x22d61388c0c8053)) (q (w 0x22ee15d82f914b5 0x231e38182510e15 0xf4a469c4950801 0xca448542f985f2) (w 0x231c39b48df92be 0x153c17148e38e06 0x6dc3e486930a9f 0x23b65b4894491cb))) (q (q (w 0x275a479c24d0e09 0x242a47ac9e10bce 0x27c247bc9e10b1a 0x1aec4fa4c0d8e1e) (w 0x29ae53589e49823 0x304e27a801308b5 0x1bc2606cc0d13e5 0x19e45944c158e76)) (q (w 0x305e36186a09653 0x1c1260ccbe70e05 0x1aa260dc22d17ce 0x4c0f54c1d839e) (w 0xbfc47c4c1f8626 0xc4c47e4c218602 0x156a610cc211236 0x13b45244c23812a))))) (q (q (q (q (w 0xd8c1e94c2589e6 0x274c31489de984f 0x18cc4e14c2993da 0x18f44e24c2b8c5a) (w 0x30a66148c2b13aa 0x246e48c82f71235 0x246c17f830b126d 0x247c185893a9237)) (q (w 0xc3c18389189857 0x18a44e34c2b9856 0x222a616c9d713c2 0x30c60ae8c2f9096) (w 0x10aa619c87910c9 0x22dc45f88410cfa 0x1f2c4fb4c358816 0x13408680ec986f))) (q (q (w 0x211c441410d8272 0x30ee15a87c89873 0x18c22784a71869 0xfe426685370a6a) (w 0x102c00388bc986b 0x27842b489c6987b 0x18a44eb4c3f936a 0x3ac51d4c41938e)) (q (w 0xa2614487969887 0x143a622c7d113ed 0x2d2c4b24c4789ba 0x312e27284429893) (w 0x3136149830307a5 0x313e2b485711339 0x313c4d9856b1341 0x31464628b14989f)))) (q (q (q (w 0x314e50284f5134d 0x22da594c1b71651 0x65c1654c55917e 0xf4a62cc36518af) (w 0x31345054c5b8526 0x7841e94c5d9262 0x6c451741e19632 0x149c3e44c5f836a)) (q (w 0x157a631c67f18c3 0x319e2cb8c65815a 0x275a634c6bf1345 0x1cf43c84c6b8c5a) (w 0xfc42164c6d89ea 0x31c601488ea98df 0x2902639c529108d 0x147c4204c758b02))) (q (q (w 0x1f2c4fa4c778a3a 0x179428d8c7498f3 0x6540cb8b2298f7 0x31f663c89f69647) (w 0xc2c62cc2b518b1 0x17e42fa8a4698ff 0x320e63588089903 0x1cf44034c8593f2)) (q (w 0x322664289e0990f 0x2aaa645c75f0d41 0xc2c4fa4aab84d6 0x323e3e889b4991b) (w 0x7a2648c01308b9 0x323c4fb4c938026 0x325e4488198992b 0xd9c64cc06b0599)))))) (q (q (q (q (q (w 0x5541ea4c9b856a 0x14642ab4c9d86ba 0x32861118704993f 0x328e4f9873d13e1) (w 0x228e07788a30435 0x195a652c35d131d 0x2aac1a44ca789a2 0x326c16680630696)) (q (w 0x32a61ae82b50b82 0xb845ee8c33013d 0x18dc65488069957 0x14d2654c8090c72) (w 0x14da203c51d080e 0x263a656c51f00c6 0x32b44234ca99952 0x28b458a8c81080e))) (q (q (w 0xd2a657c86110ca 0xd42658c35b01ca 0x221443280ef04d6 0x1f22659c849108e) (w 0x32de29a8cb587ee 0x32ce6568cb30a3a 0xfdc1a482c90a71 0x1d543ac826b10be)) (q (w 0x2c8c42e8a2d0f92 0x65415a85f51902 0x65415a8cb3032e 0x18dc31c88071936) (w 0x32ba42fc57f1012 0x217c4fa4caf8afe 0x9ac524485f8b82 0x32e607285da9967)))) (q (q (q (w 0x5a65dc431001d 0x1afc4418cbd90a6 0x78c1a881e501de 0x32fe133826b04da) (w 0x60c00b829903c5 0x197c1a884ef09e6 0x2204640815d01de 0x213c44388a7162a)) (q (w 0x32fc6578861145a 0x201c40486390c6e 0x1a40318c591936 0x27d415a857f059e) (w 0x32a41e8892910be 0x1020f1c7cb0b82 0x10e42b044ef8882 0x1592654c5a110bf))) (q (q (w 0x1f2c6464cbf89de 0x2b465441e383c6 0x78e0f18928991b 0x302a660c51913a5) (w 0x78c4fc4cc386ba 0x1020f1cc951912 0x168c6324c89875a 0x3316045855e992b)) (q (w 0x220c0774cc785c2 0x8ba441c847027a 0x32042034cc9831e 0x28b44328847162a) (w 0x147c4214ccb90c2 0x78c4fb4ccd8a3a 0x2cf4256853883c7 0x33463a689e4999f))))) (q (q (q (q (w 0x327a0f1c1e313c1 0x10e43544cd38c66 0x2c54203884299ab 0x335e0338061080f) (w 0x320466b8ccd0a6d 0x335e2bf8861145a 0x2ae266ccccd0a69 0x106c22b4cdb8d86)) (q (w 0x78e0f1894499bb 0x101e43084071459 0x2da2653c637194d 0x31944af4cdf8bee) (w 0x19145614ce1938e 0x135e26b855299c7 0x2782554c6451551 0x33960f18cdf99be))) (q (q (w 0x2c52673c6ed0435 0x2da42ff860118b2 0x21fc58a4ce990c2 0x4002852a99d7) (w 0x33b662c8a468a57 0x212c023888501dd 0x33be15a8c59059a 0x33c6292804d0aad)) (q (w 0x3164679c1951475 0x23a438e4cf5971a 0x1b9c10d4cf790ba 0x17ec618865c99f3) (w 0x33ee31b8ca709a2 0x1f0267ec7cd1369 0x33ec5164cff854e 0x14942ab4cfb948e)))) (q (q (q (w 0x319c4924d01808a 0x14404e4c678c66 0x1c72681c55b0aa6 0x23a440387550e96) (w 0x3164523885d145a 0xda45b487ef0bf6 0x2f8c40486370c72 0x341e3e689f49a0b)) (q (w 0x34164da8d050616 0xd2440382491965 0x24c2659c2b5171a 0x17ec65949318f9a) (w 0x2f8c1b48b690fde 0x2162659c6370c72 0x32cc4044c97992e 0xc3463388f89967))) (q (q (w 0x32cc40489311236 0x33940f18d051246 0x180c42588d483c7 0x12c462c80650c07) (w 0xad41b48b690fde 0x24c6089834a9247 0x1fbc2588c590c06 0x319e15a836916d2)) (q (w 0x78e4fc81e313c1 0x4f609e804d01dd 0x32ce0ae8861110d 0x275c672c5e716d1) (w 0xd2c2e388089a0b 0x2f3e2fb8bce9a13 0x342e1b1815b07a9 0x3a686c4b30a1d)))))))) (q (q (q (q (q (q (q (w 0x78c4a24d0f81fe 0xa263a5828883c7 0xdac3f7823f0691 0x344e10887049a23) (w 0x2c6e15a83671635 0xd2a68ac21b06a1 0x12c45234d1786ba 0xd9e1b38bd89a33)) (q (w 0xd24031813f1555 0x2aae15a82cd0696 0x2e8a1b3c2b506cd 0x3e40074d1b836e) (w 0x116c637845c9a3b 0x48c02b808298df 0x348635089ee9a3f 0x1aa2691c3f90aa5))) (q (q (w 0x12540074d2583a6 0x197425486589a4f 0x2b560d68ad49a53 0x102695c0e70b9d) (w 0x1aa4696c7730eea 0x13c438887909a5f 0x2d5c08c865c9a63 0x782699c57109ea)) (q (w 0x13cc61741e186ba 0x196432b813902ba 0x17a62f48d2a985f 0x3a695c8750435) (w 0xeb42774d35887e 0x34e618589289a6f 0x313269dc4e10931 0x2c6c6764c4d86ba)))) (q (q (q (w 0x167c51a4ced8612 0x1c0c3fd85d89a7b 0x35061fc842a9a7f 0x154a6a1cba312a5) (w 0x1d0c4f74d458a32 0x1c6c3c94d4793e6 0x148c2a94d49851e 0x353618488ee9a97)) (q (w 0x33e262fc67b18bd 0x33b45164cf98312 0x3546022809e9a9f 0x1e426a9c51b0a69) (w 0x17826aac4f3095e 0x12d42094d5781ca 0x6c43484d5987fa 0x16846324d5b8cfa))) (q (q (w 0x357e1d78c889abb 0x3a6b0c15b07ad 0x9243f74d638166 0x359e38d87ee9acb) (w 0xa3c3cc4d6986d6 0xdb43f84d6b8e36 0x1fb26b7c5fd1adb 0x2c546b8c5fb0e32)) (q (w 0x154a6b9cd691ade 0x27da6bac68f0f86 0x7844ca4d779056 0xd7462e41e19416) (w 0x1aec0f04c5d932e 0x166451a41e18616 0x35ee03485389af3 0x79c07781871a29))))) (q (q (q (q (w 0x333c15a82c900c6 0x15b455587c9148e 0xc2c15a85191936 0x28b444a888118fe) (w 0x35f61ae8c5a999f 0x27cc1848d7f931e 0x219465e8cce9b03 0x7846be8989197b)) (q (w 0x1cf43a587d118ba 0x191c4f98d81089a 0x786403863d0c8a 0x158c0d680ad1a85) (w 0x262c2d884390d52 0x1d0c6be89011322 0x36040f088070e72 0xc0c4cb41e193e6))) (q (q (w 0x20dc0f08c5d8616 0x333e0f188091aee 0x3126a1c6dd0d41 0x33b40b084f1170a) (w 0x1d2c42d8a2d1116 0x4c3238645100e 0x135422d4b859636 0x4ec6a744d589a2)) (q (w 0x22c22d80c509e2 0x16442ae855f0836 0x222c0b04d4f8026 0x1a457c813b10b6) (w 0x201c3a58d4f137e 0x2c6c5c289d109aa 0x1aec32680130b1e 0x123428844d58616)))) (q (q (q (w 0x181c2ec866f0926 0x6241a84b858b52 0x1074031868301de 0x13c420484570a72) (w 0x146464d87c9148e 0x28b44428b85137e 0x1cf43a58a0910b6 0x18f44ee8807151a)) (q (w 0xad42bb86470c8a 0x316450686bb135a 0x107648a81710616 0x32ac452804d1a29) (w 0x504136873d0072 0x2e8c40381af155a 0x16745aa896905c2 0x24540b8841d13a2))) (q (q (w 0xc2c62c880909aa 0x20ac5088a0d135a 0x1a0e01082b507a2 0x31925c2c5771a05) (w 0x318c0774d038b3a 0x210c45288850436 0x9ac01c885b145a 0x65409f8047021e)) (q (w 0xd2c1a48aad100e 0xd7462c8b19059a 0x317415a8a0b132a 0x10242f5853484d7) (w 0x192428d8a4718b3 0x237642d8a2d11ba 0x31744048d7f04d5 0x78c667868304d7)))))) (q (q (q (q (q (w 0x39c2f58a3a8d07 0x17562ea85cd01d6 0x13dc667c02911a1 0x353e30586709a2b) (w 0xa626bbc6790f91 0x79e0f581e704ca 0x102c302889f11a9 0x2c4c29c83f7095a)) (q (w 0x32f214cc51900d2 0x191c35d88070e96 0xa64643863d0c8a 0x1f2464d856d0c7a) (w 0x323c18582b50a32 0x14a14cc44d0c9a 0x146c15a806301d6 0x1d0c62f869480a7))) (q (q (w 0x41402c855e8d2b 0x182c6a785db02d2 0xe5c30e489f960e 0x27bc029869491ab) (w 0x157c20d84390116 0x190c28d87c90aba 0x166444f89d70c82 0xad435d8341138e)) (q (w 0x27dc0f18299191e 0x1a0c40489f313ea 0x31740f088088533 0x28346be899883c3) (w 0x78c14c8c5d03c2 0x5c42ce8b5483c3 0x1a5620484568533 0x13c42048cdd0d41)))) (q (q (q (w 0x326c4f78a2d148e 0x1ce43a1874b136a 0x15dc1858c7f0d76 0x1f443228647100e) (w 0x201a278c6dd1346 0x326c46e4b558e96 0x1a457c4c5d8b06 0x23742ce813b1216)) (q (w 0xd0432689c7113e 0x26d464d89d70b06 0x227e3e8830b18fe 0x227c3218c5d1369) (w 0x2d5463f864d09b2 0x268c403830b0fa2 0x78c40489f509e2 0x22c26e856289e3))) (q (q (w 0x25a425e82e10a22 0x167414c86710cea 0x245420e817113a2 0x26b4404830b09aa) (w 0xf444f984f11422 0x8434182b503c6 0x30dc494826b03c2 0xffc270844283c3)) (q (w 0x107633f8a2e84d7 0x23ba26ac86b0c91 0x5c433844f1860a 0x3ac073806e8d07) (w 0xd24371880690d7 0x342409f8cee913f 0x1fbc1b387190696 0xda415a830b16d2))))) (q (q (q (q (w 0x33a262ec9f313ea 0xd2c5aa8aad027e 0xd2a62fc369056a 0xda415a8b690b8e) (w 0x337621a8040997b 0x291c674cb551459 0x2da46b486010bfe 0x78462e880899df)) (q (w 0x3386670890a98bb 0x24144d7863d1245 0x19146a689069247 0x193465e8c669a13) (w 0x19146744c6798be 0x18045238ce10c8e 0x33f45b48d690bfe 0x319e63382f30612))) (q (q (w 0x33ba491cc5f1245 0x24144838d090c8e 0xad41b489230612 0x319c2d985a70b36) (w 0x193462e880913e6 0x6620f0c1e103c6 0x10ac2ac41818302 0x5fc11d821a9247)) (q (w 0x8ee2b68c9e8437 0x24a262ec21b0691 0xa9c3de4c5f83c2 0x32f6285803098cf) (w 0x19da670c51b0b9d 0x18f44e34ce98a16 0x3426320880499df 0x353e2c78579139d)))) (q (q (q (w 0x210a6bec5e30cd9 0x1d7c3514d7f8a46 0x360e15a8d4c9b03 0x19045614d8586d2) (w 0x361e0b880e28c83 0xb32522c6791489 0x82a02fc05f0572 0x2da6c4c1cd064e)) (q (w 0xda41664d8b8292 0x23c0488a309b1b 0x1f2417082df0cf6 0x4c425b80309b1f) (w 0xb2a6c8c5db0bc2 0x12a468a4d938f8a 0x1fbc3f6837706ea 0xa4c35d87969a2b))) (q (q (w 0x9a40c182189b2b 0x9a62b78b128433 0x112a589c50d0ced 0x143423c4d9787f6) (w 0x10942138a2e9b33 0x3676366847a9b37 0x367e016802b0e69 0xb8c6d0c099108d)) (q (w 0xf126d1c1b70cf6 0x14645a54da58296 0x1c843814da78ad2 0x36ae28c8b109b53) (w 0xbe26d6c42316cd 0x53406c42f98526 0x36c63af8cda9b5f 0x201a6d9c22b0e09))))))) (q (q (q (q (q (q (w 0xda43f74db597ba 0x36e63148b569b6f 0x2012322c645154d 0x157a553c7490c6e) (w 0x46c59e4dbb8b42 0x45459e4dbd823e 0x4566de83d50232 0x36fe25384a91689)) (q (w 0xf4a6e0c8171021 0x2cf26e1c3d7022e 0x2f2c3cb4dc58ada 0x372628d85369b8f) (w 0x2da6e5c30d11dd 0x1a46c64dcd8b2e 0x373e00c80c29b1b 0x374642588b106f9))) (q (q (w 0x12026e9c09b0aad 0x16cc6c34dd587e6 0x375e2ff87ec9b0f 0xb82458c84b1161) (w 0xde46b34dd98122 0x377602380ec9bb7 0x377e17081411011 0x21826f0c4e10d51)) (q (w 0x7543544de38ea6 0x20bc36687e69bcb 0x37a61b988ee9bcf 0x37ae4048aad09a9) (w 0x33ca64cc3711931 0x26c1704197832e 0x37b615982f119e7 0xf4a6f7c23106b1)))) (q (q (q (w 0x18f44044df186e6 0x37d614183cc9be7 0xdc46fbc15907a9 0x90612083d29bf3) (w 0x315a6fdc36f0596 0x6cc16f4c5786de 0x37fe27a87969bfb 0x17b429b4e018526)) (q (w 0x17b43f84e038a36 0x381e0a786729c0b 0x13e2704c4051475 0x13ea705c65f099e) (w 0x147c3e44e0d899a 0x9941e94e0f857e 0x6140be82ca9c23 0x75e13f81d6830b))) (q (q (w 0x2022709c275055d 0x1b246c44e158276 0x148431485569b13 0x5642780149c2f) (w 0x13ea70cc7390e09 0x56c0604e1b89a2 0x387628287b68183 0x387e290863d0aad)) (q (w 0x38861bb85f30fe1 0x108c29086290aa5 0x38963628abe9c47 0x1162713c1490171) (w 0x38360098c911c1a 0x1f9a6d9c7751b65 0x16bc6f34e298d9e 0x143436184749c57))))) (q (q (q (q (w 0x1fd61b987f49c5b 0x202a717c6330cad 0xbdc5b0480b8c8e 0x49609281049c63) (w 0x2012719c5ab01b5 0xfc46a54e358c7a 0xa461488a489a97 0x38de4e48d1b12e5)) (q (w 0x38e60ac85f90cb1 0x13ce27985f51c5d 0x38ee15982f105bd 0x201c16f873915b5) (w 0x38f62578cf695b7 0x38fe70782bd108d 0x19da720c433001d 0x25a2721c50d1066))) (q (q (w 0x99c5164e4585be 0x391e4038aad1c2a 0x1fc4328c65107a9 0x20a415487c09c93) (w 0x39361d98b9e9c97 0x394640c8e4f9576 0x1a8a729c4330d49 0x395e3628e558396)) (q (w 0x396628685a50cd9 0x31ca72dc76909cd 0x4c40184c738a4e 0x7423a4e5d898a) (w 0x1c641b68b149cbf 0x294a730c7ed0fe2 0x21344784a5384b6 0xe241c5803091e3)))) (q (q (q (w 0x398e11687088717 0x1ee22a7c7c70a9d 0xd8c4a84e658552 0x11e46cb847a9ccf) (w 0x39ae2fb8b6e9cd3 0x13e2736c5771621 0x17dc3f64ccf999e 0x39c608183589cdf)) (q (w 0x1962739c24507a5 0x12542ec4e7582a6 0x133c26c87909cef 0x39ee1ba83d29cf3) (w 0x201a73ec3630fdd 0x136426b4e7f8eb2 0x359e1ba8d6689af 0x238642688e10c95))) (q (q (w 0x1fb423e870d0e05 0xa2c1484e818b9a 0x3a0e17e82e48523 0x3a162ff84090a69) (w 0xdd43f7824507b1 0x3a2630087f09d0f 0x17c45234e8b86ee 0x4743014e8d8be6)) (q (w 0x148431e8b109d1f 0x3a4e08c83d49d23 0x334a74ac3ff0889 0x6ac0c84cd38ad2) (w 0x12c4255865e9d2f 0x91412583d89d33 0x3a761fd84169d37 0x2fc2041c00b0105)))))) (q (q (q (q (q (w 0x23c43ae4bf18566 0x23c615982e28ebb 0x2f7a74fc00d082d 0x3a8619885ab0102) (w 0xdfa751c22d0e09 0x6340d248b19162 0x3a9e2b98e169d4b 0x3aa6123824303c9)) (q (w 0x31b2561c6371585 0x1f0c29b46bd8d7a 0x2b418d82ec98db 0x3ab63198b409d57) (w 0x3abe31685e70cad 0x2d82758c5e71549 0x2ea25b0c37305e2 0x1647134eb38bee))) (q (q (w 0x2ba657480409c4f 0x3a526c5c0591b15 0x9e46644e9589c2 0x8fe11f8cf89993) (w 0x395a67cc7710d51 0x1abc6d64e578ed6 0x2cce33c8b329b5b 0x315a60fc6bf183d)) (q (w 0xc146f44c578606 0x3ad615a8d8c9bd3 0x317a75bc80303c5 0x200c0f04c5f858a) (w 0x38fe3e28e3e83c3 0x188a2eac51b0ba9 0x2972310c621005a 0xb1475b462385f6)))) (q (q (q (w 0x317e4018c5e9d6f 0x30d20f0c1dd03c1 0xaec56d4c358f86 0x3ae65e787ec95b7) (w 0x10275dc0b50abd 0x6c1064ebd8502 0x3b0600d820e9d7f 0x29ea761c3c31739)) (q (w 0x20442ae8ec5829a 0x166c764c55f1d8f 0x1c343818c0c9d97 0x3b3e5d589f09d9b) (w 0x105a765c81d1d95 0x3b4623b84790976 0x10d42ae4ed38896 0x1dfe141877e9dab))) (q (q (w 0x1f2276bc7771021 0xc140604ed98a32 0x2ac2af40c180d2 0x49c26086269db7) (w 0x3b761cf85e10bb2 0x3b7e26d84b30a25 0x49c770c4bd0c4d 0x3b8e76f85e10bb2)) (q (w 0x27c438183bd14f1 0x27844f989a31756 0x299a53ccc3713de 0x4142628a79086a) (w 0x52402c81270c4e 0x1f343e585e10bb2 0x21c0714a798abe 0x3b0c05b4ee5814e))))) (q (q (q (q (w 0x26cc2f689d49dcf 0x1de402049d5979e 0x3ba6587898e979f 0x9ec0204eeb928a) (w 0x342a776c705029a 0x207c7754d0b85f6 0x1f3461b89d50f9e 0x3bc676288109ddf)) (q (w 0x25e2779c0590209 0x3bde4a28ef596d2 0x15742af880f1de1 0x3bee01586269df3) (w 0x8242ed81a9096e 0x3b9c00e8d8b0012 0x1f6c3e687cb0f9e 0x13842af8ef10fbe))) (q (q (w 0x3bb424c4ee78aba 0x6440d5802f04b6 0x3b9c053801b001e 0x3b0c020827b04ea) (w 0x11ec77c814d156e 0x29e42708e9507fe 0x1f6c7778edd1dc6 0x1f3c2ae855f1de2)) (q (w 0x41253cc7cd0f96 0x3b9e2f085d9024e 0x2d0a776c14d0789 0x12dc24c4b438ad2) (w 0x24e415d89369ddf 0x3bf63e789449df3 0x367423c83fb15f9 0x19b419b8335003a)))) (q (q (q (w 0x1b3428685af1bce 0x2bb619b8aec9dff 0x40c0188a53001d 0x3c0624a848d01f6) (w 0x1572781c1d30d45 0x71c1054f058b36 0x3c262cf8e949e0f 0x19c2785c24d0555)) (q (w 0x1f6c3364f0d82d2 0x28c0074f0f8fc2 0x3c4e26d8d0c9e23 0x80400e4f158f6e) (w 0x73e0e780408403 0x3a78bc14d00b5 0x319c30e40b18162 0xaec3e44f198ffa))) (q (q (w 0xfba78ec5191e37 0x1b443e04f1f854e 0x3c8e3b688109e43 0x174c2e6813f1bb9) (w 0x38440c18d2a9bbb 0x12c4089870f162a 0x35a45d1834b0692 0xd8c15d8aa51cfa)) (q (w 0x38460b886749a57 0x81a792c2bb1741 0x20cc7324f278036 0x1dc05380dc9e53) (w 0x3afe3688ebe9e57 0x2b7a796c74d1291 0x9d43dd4f2f815a 0x3cce07d83589e63))))))))) (q (q (q (q (q (q (q (q (w 0x176a79ac14b0bb5 0x46c5234f378a7a 0x3cee2f687ec9e73 0x396a79ec70f1291) (w 0x19ba72dc4410a0a 0x3bca79fc6710f5e 0x2c05c4ef38292 0x2a163658a849e83)) (q (w 0x176a7a1c6c90d45 0xc47a2c60d01ea 0x12441184f47891a 0xffc24b4f49801a) (w 0x20bc7144f4b89c2 0x1adc3494e29866a 0x9ec1174f4d836e 0x3d4617e8b749e9f))) (q (q (w 0x1c24381827d045d 0x186430d803084fb 0x105c01781a88c33 0x2da7a9c00b0012) (w 0x49c7794f5580aa 0x17842b285d91eaf 0x1a8a7adc4e31eb3 0x3b1617686a51d8a)) (q (w 0x15742b285a1016d 0x3d7e39387049ebb 0x3d8612e825b05b1 0x14421d0c1310741) (w 0x3d8e3388675097a 0x278a7b2c2fd1a55 0xb8a7b3c95d036e 0x6a27b4cf4d0f8a)))) (q (q (q (w 0x15dc5b94f6b84b2 0x184c307803096e7 0x27746f98a149edb 0x3dc621b86a69edf) (w 0x28c27b9c6c30ed2 0x27d228ec51d0a3e 0x92c6e84f759dfa 0x24a435a89ee9eef)) (q (w 0x3dee1ab8f4e9ef3 0x39ca120c2470481 0x2ab43ad4e738496 0xc3c4c54f7d900e) (w 0xe0c0184f7f924a 0x1ecc3384383870a 0x3e0633c8c3a870b 0x102114c2290081))) (q (q (w 0x3a347304f838eda 0x2ab43218861145a 0x3a365aa8d691012 0x391a684c7491a11) (w 0x17c42f98e73148e 0x2a9473e83d507a6 0x312c3524f8586c6 0xeec4bd4c4b8d46)) (q (w 0xc444c94f8786ba 0x16542ae4f89921e 0x391c08c8d189f17 0xf5451b8b0f048a) (w 0x294268cc3731be2 0x29462ed85d901f6 0x6b40db8eab12bd 0xe461c983909c8f))))) (q (q (q (q (w 0xe4e3da87a904bd 0xbb27c6c5ed0ba5 0x14642ac4f8f839a 0x36fc34a4f918ada) (w 0x378e3aa8de28d2b 0xb627c9c29f0f75 0x19ac4084f95834a 0x37c06c812102ee)) (q (w 0x3e5e41e88108cd7 0x2ba27ccc4dd0885 0x30a7cdc6a303a6 0xaba061c3130026) (w 0x3e76106820b04a6 0x32e27c1c76f1f05 0x32e6552834b0bc6 0x3e3a65fc1d3197d))) (q (q (w 0x1dec6004f9f8632 0x9f27d0c1d10082 0x224442c4fa3892a 0x1edc12b82aa9f4b) (w 0x2cc2b24fa78f7e 0x90414681ea9f53 0x2104202807083d7 0x90613a87bc80e3)) (q (w 0x73418f86c51d89 0x3eb618f8f8e9f57 0x34da7d7c43f0d51 0x29cc3544d37875e) (w 0x3ece1dc80409f63 0x3ede2208fb5876e 0x3ee62c385831205 0x15927b8c77b1ee1)))) (q (q (q (w 0x81a7ddc0410876 0x1b2c7b84fbd853a 0x3f062c98ed49f7f 0x3b0a7e1c87f01d9) (w 0xbac3544fc59576 0x13bc0078fbb1f8f 0xf041e1880f1f42 0xf041e184ee9f43)) (q (w 0x3e847e24fbb9f52 0x31a44944fa19f76 0x283460989ea98d3 0x11d2609c933122a) (w 0xc3c62d4fbb873e 0x310e0738c429f93 0x11047e5c0ab0081 0xb627e6c55d0abe))) (q (q (w 0xa4c5954fcf8346 0x1dc455c4fd18d72 0x3f5616187c89fa7 0x148431485730aa5) (w 0x2bae2868aea9faf 0x1002783c19f1e0d 0x3f6620784750966 0x3f6e15486c50419)) (q (w 0x1a42674c83319d1 0x38427eec1b50ea2 0x16405d4fdf9066 0x9fc1e64fe18292) (w 0x3f961c58f329fc7 0x3f9e382872317ce 0x3fa6018848d1831 0x180a7f5c24b1491)))))) (q (q (q (q (q (w 0x1f4420b44a98952 0x3fb43ed88369fdb 0x97a7f7c485001a 0x37c19d820303fe) (w 0x19bc05d803102e6 0x151c236835701f6 0x176c2d2855d0faa 0x138426d839f0826)) (q (w 0x2441e85d9090a 0xeac1dd803d001a 0x26242fb898c83ff 0x2042101ca370fda) (w 0x7fc236c5d909c6 0x7fc1aa85da83ff 0x151e1598a5a83ff 0x3fb62ec84851fd9))) (q (q (w 0x241a7f8c5f713c1 0x3fce4e289af0b02 0x3fd62b4856f1211 0x3fd448285751365) (w 0xe7c2ec4ff39fe6 0x3fb40ff87cd1feb 0x18cc4f041ff801a 0x27e27fbc9f91fdb)) (q (w 0x28644fa4ff99012 0x3fde7fb89c69ff7 0x3fb44e34ffd9ff2 0x11ac2ae8ffc9fff) (w 0x138400684850826 0x3fba800c1ff0bb2 0x4004336866f07d6 0x121426d841308d6)))) (q (q (q (w 0x7fe0ff800d0bb2 0x3fbe4f8867913dd 0x27445048dad1401 0x273431989e6a003) (w 0x18cc4e45003941e 0x18cc4f5500593c6 0x2832803ca1513a2 0x151a800c9ad2002)) (q (w 0x27d4494895f1236 0xeec3ea894513de 0x4026410866c9237 0x104c36186d11235) (w 0x246e00685d9090a 0x402e4f8874d13dd 0x403e4fc900d900e 0x121424984130d86))) (q (q (w 0x3fd448d800d0bb2 0x108c599491b83fe 0x27c44e389ef1346 0x104c25a85d89667) (w 0x7fc006891b0d9a 0xb408285de83ff 0xe7c004800d082e 0x26d248dc1ff007a)) (q (w 0x40463f68ff19fe2 0x404e4b9851912e1 0x249a80ac3b11f2d 0x19e44db4f679ece) (w 0x14644e650179372 0xfac33750199376 0x36b449e501b8cda 0x40764a389411292))))) (q (q (q (q (w 0x2b2a80fcdb712f1 0x40864bc8acb856a 0x1f443ea894513ee 0x246c0ff85db01ca) (w 0x273c2b889e883ff 0x41248dca211356 0x78c4bc4a218246 0x409675b8978a047)) (q (w 0x1ef2813ce7d1335 0x9ec38250299066 0x1d0c802502b8506 0x40b640488072006) (w 0x102817cb1d13e1 0x89c0c85031877e 0x25e41b48944a067 0x27dc60690358fde))) (q (q (w 0x40e660689f6a06f 0x263a81dc2b51289 0x2b3c506503d8526 0x26b45048a0113a2) (w 0x41065c985d8a07f 0x68412f504383fe 0x411e1b98944a08b 0x40ac8215049931e)) (q (w 0x7fe0ff8f350082 0x410e23484bb0831 0x269e4d385831371 0x408a825c57f13c1) (w 0x30343f7504d8f9e 0x27dc6069010a09f 0x414e73789e0a0a3 0x415615d85191aed)))) (q (q (q (w 0x1ef2510c0571441 0x287451350579052 0x259c1788996943b 0x40c0074a1d943a) (w 0x41662be89c4944f 0x97a82dc6c91bc9 0xe7412f505d834e 0x1ed43688823034e)) (q (w 0xc43ea8811206e 0x104c007823501f2 0x12d427183fd007e 0x176c0ff85d91726) (w 0x1f5481b505f9fea 0x41866db8944a06f 0xf2c820c03f2081 0x3a831cf3520be))) (q (q (w 0x157402080b30876 0x35642ec50658abe 0x40943688d58a0cf 0x27e43ea89450bb2) (w 0x257a812d05f1fea 0x3a834c94505ee 0x41041e7405580aa 0x20cc72c9066a083)) (q (w 0x40967fa9063204a 0x78a796cf2d128d 0x17646ac86cb0faa 0x165436a506b92f2) (w 0x27e22cad06508d6 0x41ac2ca902da05a 0x41922cac3ad1e6a 0x136c80d50658b22))))))) (q (q (q (q (q (q (w 0x419a80dc5d91726 0x41042ca901b08d6 0x7fc82f9063204a 0x3fd43e88ff51e6a) (w 0x3fd61fe800e8b2b 0x406e41c87bd0da9 0x176c0818ff50bb1 0xf120ffc59503fe)) (q (w 0xad468b4595807e 0x26446d689949a2f 0x26b27fac98b130e 0x317c4a04c139826) (w 0x256471b8924a04b 0x15dc2b6899c9c6f 0x39b628c8e6ca083 0x15942ae85a31b15))) (q (q (w 0x418e1418702a0bf 0x419e4af83011215 0x102835d02b03fd 0x3cd4836c5d90926) (w 0x4120ffd06b03fe 0x27da835c1270296 0x41c681c906f8fda 0x2c839d06b0bc1)) (q (w 0x41de81c87eca0eb 0x41e628c856d0a69 0x7fc57e839f20e9 0x41ee5a289b4a0eb) (w 0x2e4c2f0507d938e 0x3fba83fc03d0296 0xfc1e750818d52 0x421631989c6a107)))) (q (q (q (w 0x902843c05b001d 0x150483a42418506 0x2a944c7507583fe 0xd8c49d508992f2) (w 0x52c843493b86d2 0x2094708508b829a 0x161c2b689069c23 0xf8c1f28674a11b)) (q (w 0x423e141881087c7 0x23fa80ed01d1295 0x25f2848c973012a 0xf4841509396de) (w 0x425658e89b6a107 0x252284bc2b51b95 0x42665b4894b16de 0x42564dc90951381))) (q (q (w 0x25c44e08c5f127d 0x26fc28c89d0a137 0x427e3068030a13b 0x41ce005849520e5) (w 0x2d22850c2ff14b5 0x89412f50a38e76 0x429e0a68040a14b 0x1c1438484930f05)) (q (w 0x7fa854d02b044a 0x1ddc5f950ab95fa 0x7fc2a090aa97e7 0x25a45f88914a157) (w 0x2042856c9d1129a 0x139a857c55d14f6 0xef41df80410eda 0xd5c51f900ea163))))) (q (q (q (q (w 0xfec82190b10bc2 0x1b0c83a90ab07fa 0x42c60ff84c10832 0x42c6858854103fd) (w 0x26d44e3907913e9 0x201c4fc50b38aba 0x178c20190b2a16b 0x130420c846b07f6)) (q (w 0x1782859d0ab03fe 0x42de1fe870906ae 0x42c4859861120e1 0x42ac85b81ff0bc6) (w 0xedc6f750b1a0ea 0x9ec13a825e9bdf 0x13042a08416a167 0x97c3e781a6a173))) (q (q (w 0x49c1ab83550062 0xef41d582b10bc2 0x1b4c363900f001a 0x7fc26084190d9a) (w 0x42ac85b83fd2162 0x69e0ff854120ea 0x7fe4fe874d1409 0x7fc3a1873d13f5)) (q (w 0x2534661891483ff 0xff64c189eb1332 0x104c83ac4c10bb1 0x345c4a244139ab2) (w 0x4222855c979131e 0x181c57e50b18bc6 0x42ee07f8040a16f 0x11a623584690cd9)))) (q (q (q (w 0x27a448985811379 0xa84814446b91ee 0x15dc48150bd8ed6 0xa8402050bf920e) (w 0x430e3e99022a183 0x1025cdcb9b1df1 0x32840074ef9843e 0x3e42ed50c58062)) (q (w 0x3d407f90c4a18f 0x9f2864c5db218b 0x8a438250cb8012 0x433e1b4834ea19b) (w 0x2e4a868c1691c85 0x3fc44fb50d389c6 0x423684689b4a1ab 0x257c4f98f65131d))) (q (q (w 0x43664fb90d792f2 0x1c1286dcef713ed 0x437e3bc90dd843e 0x43864bf8b691295) (w 0x38cc06f833302ed 0x4396866800ea1c7 0x252c873c2f70599 0x439c4a250e992ca)) (q (w 0x70c0c850e792be 0xc486f8040a1d7 0x43be86f8030a1db 0x23f617b830d11f9) (w 0x278a878c7392169 0x2646cd50f38bee 0x40f681e8928a1eb 0x43de29c811d0a69)))))) (q (q (q (q (q (w 0x43e64e285f7135d 0x2622876cd1d21d9 0x25c44dd89571a56 0x255458889609a57) (w 0x43f62118f4ca1f7 0x256287fc33b01b1 0x25944b08963159e 0x3e4877510192aa)) (q (w 0x15bc48951038082 0x423684689cf137a 0x9163cb82450f21 0x44164e48b4b1219) (w 0x25ca883c3670c05 0x642884c9770c66 0x1e84339510b8452 0x176c86281430f3e))) (q (q (w 0x330666089c08f43 0x1592886c1490bb9 0x17dc4b8510f8292 0x252a888c98312ee) (w 0x1640074f3d9e7a 0x25fc62f894aa227 0x353c2bd899e9297 0x2a944ca4d4fa17e)) (q (w 0x1fb45d3870f12fe 0x445680090bf8fe2 0x24ec49c8b0f12d9 0x41e44c551178fe2) (w 0x43cc50051199312 0x28342fb89e6a1e7 0x447687c89d0a237 0x26ba879d0f3136d)))) (q (q (q (w 0x313e627899f20b2 0x27da82cc5f713ed 0x22ec4af511fa22e 0x2512890c929131e) (w 0x44964bc912398be 0x1af44f8512793f2 0x44a688089668d7b 0x418e38190630f05)) (q (w 0x3fa2895ce63001d 0x40cc020512d8ec2 0x26dc2b689c8a067 0x44c66d98040a25f) (w 0x2f42899c5f71371 0x446c4dd513586e6 0x44de4198bfea237 0x40ca89cc2b312bd))) (q (q (w 0x14946bf41cf839e 0x2544784d7f945a 0x40ce59989f891e3 0x44ee4af8b5b1251) (w 0x26d289ecff10fe1 0x247a89fc9a30b06 0x289651282fd05fe 0x26d28a0c5831341)) (q (w 0x27bc4d189c71cda 0x450e1ad87ee9cdb 0x4516211856b1a89 0x451e4ce85891365) (w 0x19ba652cca512f1 0x20144fc4385870a 0x26d42c2890aa293 0x1cf44f9514b9346))))) (q (q (q (q (w 0x44ce89989e48e7b 0x45364ae85f712ad 0x261a7facff51325 0x24844d289551176) (w 0x1af44f0514f92de 0x26b235ec9291346 0x130420c515189ea 0xa9c1c1825ea2a7)) (q (w 0x455e1b18984a2ab 0x1572515c7611455 0x8487f51598cc6 0x15742ce8b7ea1ff) (w 0x10408085e096ff 0x45761c8825ea2b7 0x25a44a6830f0a8d 0x28044998a111332))) (q (q (w 0x457e68c8a088a8f 0x45861ac827b0461 0x458e2f084b70716 0x45068a3857f2281) (w 0x10277dc02f1df5 0x123c0075147891e 0x459e1bc87f0a2cb 0x1c0a8b4c56b1621)) (q (w 0x15928b5c4930ec6 0x534381916d9d2a 0x40ac40380410e72 0x16747ef516fa2d6) (w 0x427e304909ea2e3 0x19c28b9c51916e5 0x427c8bac67308de 0x45e60b8866ea2ef)))) (q (q (q (w 0x297a8bdc4310801 0x418a8b1c10322c6 0x1254200870309ca 0x13fe27f87bca2fb) (w 0x17628bfc76d0f79 0x10040075165a2ca 0x460e7b685daa303 0x201a8c2c83507dd)) (q (w 0x1bfc1ac518783fe 0x13ea8c4c3830bbe 0x116622c845b094e 0x23ea8c5c13b0189) (w 0xd228c6c30b0626 0x462a8c7c369056a 0x84470c518b8282 0x116270cc349100e))) (q (q (w 0x386222cc84d11a2 0x38661b48db70e1a 0x157a8c8c1270bc1 0x1a3a8c9c56508ca) (w 0x29400751958cf6 0x18042ff8b14a32f 0x27946298790a333 0x1d344be4c53940a)) (q (w 0xc4447c519b92f6 0x14146af48f9861e 0x24142c7899ca33b 0x22c062519f9f72) (w 0x319c84f866c818b 0x4686419850d0b32 0x1f228d1c6071cb1 0x166433651a58566)))))))) (q (q (q (q (q (q (q (w 0x4840b951a78a1a 0xe1c40051a98286 0x46b60b88aeaa357 0x10a434951af9066) (w 0x1fc20d8c0050362 0x46c630084299b7a 0x191c2b68a2d148e 0x106c0458562a367)) (q (w 0x46d60db869305ca 0x1972752c24f1d49 0x1c9484f51b79c2a 0x14342cc91a10cda) (w 0xdec74451a19066 0x46e625787ec9d13 0x15b48d985ff20f6 0x77c8c5507b936a))) (q (q (w 0x242c20d85870d26 0xf5c4af8d030aba 0x468470a91b5131e 0x17044e384d50b32) (w 0x1d6439c8aad0c9a 0xa3473d518b900e 0x39ee24684c6851b 0x11a40b78be70062)) (q (w 0xa344c7883322ee 0x462c83d8237213e 0x201c3ac8aad0a1a 0x3f7a234c6ab136a) (w 0xc4c4c7890b0b62 0x11a62868469061e 0x6d47238cd71215 0x33620dacd5b0d22)))) (q (q (q (w 0x230438e81b1095e 0xe44328a2d11d2 0x1fc412581b50eb2 0x18dc31c857f1cde) (w 0x27847f88fff0c66 0x11343c386ab08d2 0x3a1a0d8c9b50dbe 0x16c47ef898f061e)) (q (w 0x14e4030890b02be 0x222c01180270816 0x15b483d88b9108e 0x113426a886510b6) (w 0x6d6286864d136a 0x2cc00782291fcd 0x157c21a843112f2 0xc3c1ea855d06c6))) (q (q (w 0x4684173898f12be 0x271c39c86890b32 0x38543238141100e 0x102173c7c5026a) (w 0x2ab40da4469a2d6 0x19ec3e185c105ce 0x3ce20dace7f0cfa 0x14dc516824b095e)) (q (w 0x15fc73787f10a6a 0x27847f886370c72 0x6c43e18e7f036a 0x6c64fb87d7136a) (w 0x50c2468a8f02e5 0x4a42d885db0bb2 0x143440091750cda 0x4a6390860b104e))))) (q (q (q (q (w 0x1020daca5714a1 0x40ac1ac82e78296 0x6d4112838d22d6 0x1f4c0f141b58e42) (w 0x4a40da90c299af 0x1b6c4f789290362 0x3a4c3f84129a01a 0x182426341b186ee)) (q (w 0x3a4e391848d19b3 0x328479cca3f001d 0xddc3f8507b844a 0x28b452385fd2187) (w 0x357a8bac6370c72 0x13e432f5177886a 0x1c8c0d38e92a317 0x197446684f8a343))) (q (q (w 0x4a60948808a367 0x46d62468509098d 0x43342a48077001d 0x4840a181a702e6) (w 0x39dc3d4879f1066 0x2a5472c83851472 0x29420a1c5a50c0e 0x1c123cfca5f20f6)) (q (w 0x1e7c7b6907b844a 0x403409488070e72 0x104430784c68f3f 0x46ee391848d0a12) (w 0x46220a1c1430db5 0x88c822518981f6 0x46f63ea8128a08b 0x50c0f1879f12f1)))) (q (q (q (w 0x50e8de900d0252 0x25e23cfcf6d14a1 0x28dc6db898f2312 0x27dc7b687d5128a) (w 0x1c34390872517ce 0x403409491bb0286 0xea402041298db6 0x27d28c4c3a70287)) (q (w 0x68c12f41298252 0x46f61c482a5044a 0x2942749c50b1d25 0x47068de91bfa13e) (w 0xc28e1d02b0081 0x3ec2f04fe59fca 0x44ae246912aa38b 0xb628e3cfe51ce2))) (q (q (w 0x40ac8ad51c9825e 0x1c228e5c49522d6 0xd628e6cfe5091a 0x1028e7c0fb0262) (w 0x474e00791d19e2e 0x4bc07d85e10926 0x12340978030a3ab 0x40c2f08aa323a2)) (q (w 0x471c116822b001e 0x3fc43f8835b14a2 0x27dc8e591bd2382 0x39c40ce800ea383) (w 0x1fc44c7835b22aa 0x4048e15155961e 0x471e2f185db1472 0x46fc8e5822522aa)))))) (q (q (q (q (q (w 0x45528ebc9f71d26 0x398a8aac02f044a 0x44ac31351d9891a 0x1782895d1cf1ce2) (w 0x47540818627091a 0x44ac116822b001e 0x1fc41ad915514a2 0x47044a291d71fe2)) (q (w 0x27dc09491cb034e 0x25148e39154a257 0x27dc895879f237a 0x2942895c1292396) (w 0x27dc38687ed0bc6 0x11a2895d12b0e4a 0x2a944c8446981fe 0x470624a88c6a2ab))) (q (q (w 0x471e199817107dd 0x5a43328beb2051 0x1045f590dc8ccb 0x473e2ed8a3901fe) (w 0x47560078b791941 0x143c10f915d2035 0x3fc2498beb20da 0x68c8ea85db0bb2)) (q (w 0x4a4152802f0da2 0x41b210fcefb1cee 0x39dc3d08beb21ba 0x2a6a3d0c02f0c0e) (w 0x2d4484488330cca 0x473c8ea4b518bc6 0x2d461528b511cee 0x36dc74485ff19ed)))) (q (q (q (w 0x26d45a8894516d2 0x8dc36f87870f42 0x87c47647a192f2 0x87e4bc89f71fe2) (w 0x2da46db85fb19ed 0x35bc10f87d5128a 0x27dc4bc87a113c2 0x1b7c0948787046e)) (q (w 0x20cc54d421fa256 0x1043b290cc8f43 0x2d465bc8fe891db 0x15727d1c00d1f45) (w 0x23b27f4c0a70b7e 0x3d167a2901ba2d6 0xc47a290c7001d 0x3a4e0d38e93213e))) (q (q (w 0x67c16c812f16a1 0x16a5a8cfa3001e 0x175c018812f1fd2 0x2d44865848d1d2a) (w 0x422419587f106b6 0x27dc7d18e931fe2 0x3a2ebc1290da2 0xc407a80f92036)) (q (w 0x176c5a8c5d9091a 0x3e8c7498fff0bae 0x38622ebd12b043e 0x27dc2eb8945056a) (w 0x460a2ebd12b12f2 0x3e8c2eb8f6d16a2 0x176a10fd12b043e 0x414c84f86730242))))) (q (q (q (q (w 0x41822ebc9f7136a 0x27dc4bc85d70faa 0x1ea43d5872517ce 0x87e895821f0e1a) (w 0x17640809147001d 0x97c110821d0bb6 0x87652f83890346 0x46f210fc21f2019)) (q (w 0x87c40445d78e4a 0x2d4628591a0843f 0x38662ec8e950ab9 0xf4a749c72122dd) (w 0x345a7a2c35d060e 0x25e42ed898f01ca 0x20044a281b5151e 0x182c41387d316a2))) (q (q (w 0x4a43688e931ffe 0x1b2094c21f0e42 0x4a440441b582b6 0x86610c8b1e8253) (w 0x81a094c1292019 0x21210fc32b0346 0xe5c4004b518012 0x14644ab4e938e5a)) (q (w 0x418613d8f329fd3 0xe4a865c2710f79 0x462a895c2210342 0x291c43088cf02aa) (w 0x1c8c8ec515d962a 0x31dc7ea8840a2df 0xfbc0b58aae9fab 0x27e28c5c8291002)))) (q (q (q (w 0x2a344f941298252 0x2452094c1292343 0x46f647f8901154a 0x3462094c12913dd) (w 0x17ec3f651cf860e 0x475e54689eea3ab 0x8b40c851d993e6 0x477617b8b20a3b7)) (q (w 0x181601488d70c09 0x242a0e1c1c31f79 0x1f544da48d78b0e 0x477e463879e9f7b) (w 0x2f7a094c12913f1 0x16c4198807d02da 0x1214244844aa3c3 0x478e53091dc8913))) (q (q (w 0x39c2799c22d1e65 0xc3447f51e5844a 0xea48e151e79272 0x47a61ad8800a387) (w 0x57a8f5c7c71931 0x479479c51ed8272 0x20844084f39844a 0x4a48f8c76123df)) (q (w 0x47d677d912ca3e7 0x41848b591cb23a5 0x49c09781311e66 0x1d40074f33a3ea) (w 0x474e053800ea0c3 0x27da8facf230081 0x4a479991f7a112 0x406a799d1f30bc6))))))) (q (q (q (q (q (q (w 0xeac3828f4f076a 0x1f4c3b08f331df6 0x3ce2799d1f30252 0x46d4018838b1942) (w 0x69c09487610db6 0x12343814f399e66 0x3ce28dac7610062 0x3ce609491b50bae)) (q (w 0x1c0c1168a5f1a4d 0x3ce4016802b1fca 0x3ce679981290ec2 0x176a8dacff12111) (w 0x437c24a800f08d2 0x44b43b08ca10e06 0x25ca234cf330252 0x47ce88e898b154a))) (q (q (w 0x406a8fcc02b1e9d 0xb479991f92192 0x3ce4234802b1f46 0x11a609487610e0a) (w 0x3932799d1f313a1 0x3b0a79cc8231e46 0x1ea44084fa39e46 0x11a6094876108d2)) (q (w 0x1ea4864c7611021 0x11a63ea8468a3e7 0x41ee094876120f5 0x4a423488150fad) (w 0x47e62f191f688d3 0x4a43b084691021 0x11a483d879e88d3 0x1e7e68e810488d3)))) (q (q (q (w 0x406e862901b21d9 0x20544fb84692161 0x39ec80d44698252 0x11a473b8a390bb6) (w 0x1ecc0d381290ec2 0x4a2234c1292192 0x25b2234c4691e72 0x1fba73dc939146e)) (q (w 0x4a273dce7b1276 0x19ca234c46923e6 0x464c8b6501b82de 0x47ce8108944a0f7) (w 0x25328fdc5db01ca 0x47f64cc89831a2e 0x47ee2ed80e523f6 0x47ea8ffd1b513ed))) (q (q (w 0x1f54094881523f2 0x4a440a882123fe 0x52c83d85e0a3f7 0x1dbc0209201829a) (w 0x25e2901c8111e46 0x481e4c792059cfa 0x32743e481851afd 0x61615a830706ba)) (q (w 0x285a6bfcef10abd 0xb9a764c5671d92 0x176c79188110ede 0x4a48fd90890bc6) (w 0x451c24c520993ee 0x1f4c1cd85d91e6a 0x20443cd876f1002 0x2c644c7479b9e46))))) (q (q (q (q (w 0x97c4a281932417 0x126400682350ffe 0x295c020814b0bc2 0x3c8c408876f0c2a) (w 0x1e6c52b87d30e5a 0x295c1528979241b 0x1b6c90484690f36 0x271a907c12923f6)) (q (w 0x27bc4da92119b56 0x3c8c3b790a6a427 0x32ba90ac8112326 0x4d45438fdd1ab6) (w 0x404c48e8939022a 0x25dc4b9804112e2 0x30ac4bd897d12da 0x1ce43b787a3241a))) (q (q (w 0x1aac7648fef1022 0x1f4c11b86d10fa2 0x4854234879b14ae 0x47ec9048a65241e) (w 0x3b644e347a38252 0x1e6a6adc2b5136a 0x47ec90487a30c16 0x27da3cdc4690252)) (q (w 0x1f5440a87a39dd6 0x1c2764c5e30252 0x1f2429b8535057a 0x31dc0dd82de80e3) (w 0x216443880710f8e 0x1fb41258715162a 0x1fc474582fd1c1e 0x27dc4da898f12be)))) (q (q (q (w 0x27c41dd89ef1346 0x3b248a087a3058a 0x1e6c2348fef0bc6 0x1c609488151042) (w 0x41ec2ae83bb1b99 0x17ec38b8b149b9b 0x2f8c3a8874f10c2 0x2b346f68b0f146e)) (q (w 0x27844e3894512be 0x27bc4d189f7131e 0x40474a8dcd13e2 0x11a47f785db0bb2) (w 0xeec0388a5f1042 0x4a440a86ab0f36 0x3b268998a089b9b 0x373483dd0d50f45))) (q (q (w 0x373609488151042 0xd5c02084851fc9 0xefc2ed85d9077a 0x1a4c16e87c8a1ab) (w 0x373410e90d4a3f7 0x1ea43da86db00e2 0x29a2038c1290f36 0xacc472421d9f82)) (q (w 0x24a44e3894512be 0x30ac7f7821d13de 0x11a4355907b0776 0x4a43cd88151042) (w 0x458a10ec0710da2 0x3d740048a5f1df6 0xefc1de8041086a 0x1c548ae47b58776)))))) (q (q (q (q (q (w 0x1fb426b8ea91d16 0x3f740db85190fe2 0x3fc489d895f061e 0x26d44c789e1138e) (w 0x27c44f7892913ee 0x8743ea87b5142e 0xeec038844d0da2 0x11a47f787870d56)) (q (w 0x4a440a88210f36 0x87690989a280e3 0xefc7918a911021 0x4a4038879b08d3) (w 0x26fc2b689d080e3 0xec48f189688f37 0x239617f8d1a8f6b 0x1c2548c3ab12f1))) (q (q (w 0x344a038c1291e72 0xd8c73e83490e1a 0x3f765f3916a9b9b 0x4322038c07113e9) (w 0xe248954815902a 0x44ae24991dea1ab 0x124c7ee91911471 0x45ae25b85e0a2bb)) (q (w 0x124c09487770e05 0x477e26285d8a323 0x1ddc249919111c6 0x15228c8c0710252) (w 0x178c83751e39442 0x48362f19070a413 0x40de0389191206d 0x26fc4e88f1d12d1)))) (q (q (q (w 0x4644828520f9306 0x265281bd03700e2 0x1bc439d897f1cfa 0x25ea909c7ef174e) (w 0x484c3f7899106c6 0x27dc85885d908fa 0x20948c890391fde 0x40de0948071206e)) (q (w 0x1e628c8ce4d1079 0x40dc8c84bb5976a 0x1fb28c8c12900e2 0x3c6c4b252158bc6) (w 0x67c16c5217a032 0x3b0c4af52198656 0x27cc4bc898f1eca 0x51c0a680e0a437))) (q (q (w 0x40dc038921aa43b 0x40de0949191104a 0x25e48c8c363131d 0x487e15d8f50a437) (w 0x10281bd03713ed 0xa0c9008a7b1eb6 0x40e490a85d8a443 0x435a911c77709c6)) (q (w 0x488c02083b50786 0x1c481b88110506 0x124c47150378252 0x48961418b96a447) (w 0x231a81bd03713ed 0x424c87052278926 0x19e460a5093a132 0x438686690ec982b))))) (q (q (q (q (w 0x2cd42f084b70bb5 0x13947ad4b3580b2 0x427c7a385d89eb7 0x2ff63bb8bfc9e8f) (w 0x25f2876c6630abd 0x25fc4b78973159e 0x167405b496f92f6 0x13942719180a453)) (q (w 0x48ae183898ea303 0x43343cf522d928a 0x28e479a848d2206 0x1fdc69f85db1cee) (w 0x40dc09488110ff2 0x440e40c88108f3f 0x8443808d57068d 0x2c64142819304be))) (q (q (w 0x228a380cf4506ba 0xf4c1ea8263026e 0x25e4380898e826f 0x1ffc4a28ec31736) (w 0x4a43bb8a570ffa 0x102380d0370fa6 0x1ddc38087ff9e6a 0x1c06094879f0ef2)) (q (w 0x1c02451cceb0279 0x1e7c3bb8779173e 0x4142f047018252 0x1e7e01e800b091e) (w 0x165261ccc3901dd 0x2e6c1a54595807a 0xbf44b14d5792f2 0x482c4bc522f9326)))) (q (q (q (w 0xac11981910326 0x2cc1758ef3001e 0x25e2059c9452326 0xf048a380b31ab6) (w 0x1c43808fef0daa 0x1f4c4a288190fa2 0x1fe42ec85db1e6a 0x2ce09490371022)) (q (w 0x3940598ca51aad 0x20643fc89450bb6 0x40dc09487d31022 0x25e46ad89448167) (w 0x48843e887d31fde 0x2ce38090370166 0x1c064e58a5d121d 0x23fa652c4e30931))) (q (q (w 0x25c449c896d0182 0x2641704d5792ee 0x2ce05989f49ab7 0x3d5e2ec8f570bc1) (w 0x1dfa81bc5d921da 0x142c1c850ed9eb6 0x488639c8acca417 0x2042918ca650081)) (q (w 0x15b44dd50eda1da 0x48d63bb8e4ca467 0x27bc7f78acd229d 0x39347d18739138e) (w 0x480c36786cd0d56 0x2cc40d88111e46 0x26e43a689c0a29f 0x48de80589f8a407)))))))))) (q (q (q (q (q (q (w 0x272a796cf2d129d 0x25e291cc9d30e9a 0x3a547ab523b8576 0x166c91ec55f0aba) (w 0x490691b8acca47f 0x1b34355923f2065 0x2da921d14f0166 0x1b3c82652458016)) (q (w 0x41360599243229e 0x78c8a7c7cf0165 0x413456886cf12f2 0x2af449252438166) (w 0x49260c5800ea48f 0xe14052860d010d 0x5c42d980e101c6 0xc8c36686cf0042))) (q (q (w 0x3840a68b8a81c7 0x8419b81710b66 0x38e07186cd0d9e 0x38c4c783031a31) (w 0xad41b48d4d1216 0x25e449487cf128a 0x490c91f86cf136a 0x2cc3e680b30d9a)) (q (w 0x413456889f913ee 0x3ab44e340e38166 0xe164f989f113c2 0x268c4da8fff2421) (w 0x48d44084ad1989e 0x1762908c81f209b 0x29c291ac48d0c12 0x43b440892011dae)))) (q (q (q (w 0x1442538d23d0fca 0x43b2900c4db0966 0x490e059923d0fca 0x27e2925d12112f1) (w 0x2b444fc524d8e86 0x493e262873695a3 0x49464cc8cc31299 0x449a926d24d13e5)) (q (w 0x27e2893c0e3229e 0x49564f99253951a 0x176c2ec8e9520bd 0x2b443f0923ca4af) (w 0x2b4605991270da6 0x27cc4d18dad138d 0x178c5b4525993e2 0x3c3c51c8510a4b7))) (q (q (w 0x3bf492d8978a4bb 0x496491a925d13ee 0x1b4c0718ad1247e 0x2e5a568c0b3224e) (w 0x1f94893c3c11dae 0x48d60599243247a 0x2d42ae84351739 0x2cc91a91930b3e)) (q (w 0x2d9c52689f0973b 0x27cc4d189c70846 0x489291ac3c30782 0x263c5a48c0d1dae) (w 0x1ce435589f31252 0x204491a86d313ee 0xec45ce91ff103a 0x2b4405980e30d56))))) (q (q (q (q (w 0x23be477890a973b 0xf140a38f630b66 0x20742ca88110ef2 0x48444c782f1236a) (w 0x108c1b48b6713e2 0x268c4af8945138e 0x1aac4f989b512f2 0x453c5cd8ad10166)) (q (w 0x48964fb80e3173a 0x35dc4f892112495 0x2e6c4da89c70a32 0x2b4491280b30da6) (w 0x2ca8a7d14f173a 0x207c9254a7194e2 0x464c2cf855d1de2 0x2e748a78a710da6))) (q (q (w 0x1f3407180b315a2 0xf45c540e38166 0x16cc0b883371ec6 0x38c4f74a719062) (w 0x2b4662f89f881c7 0x27845ceccc31215 0x453e4c78979128a 0x32960058ca50bc1)) (q (w 0x2ce05987cb01c5 0x362071c6b71251 0x12f43e046b79792 0x4c409583eea44b) (w 0x48962629224a487 0x490e91292430c4d 0x45564bd91551401 0x15e02b81230109)))) (q (q (q (w 0x3bf43ec8ef518f9 0x2147f88c7c810b 0x43cc8aa40858fb2 0x43ce1828d188247) (w 0x52c0a6916d0bc1 0x25e28aac59f0082 0x108c30f503ba076 0x242c4d185190c3f)) (q (w 0x27bc580895f22db 0x16cc2d7864d136a 0x214059882d0fce 0x496e4168fa2a4b3) (w 0x263c48590f313f1 0x1f9c2d9925b1dfa 0x21492c80b3105a 0xfbc12d8668a1e7))) (q (q (w 0x83c0c58f6b0352 0x24a2334c2a9041a 0xad44da890b1a9a 0x1f3c3348efd06d2) (w 0x43cc2d985af003e 0x214059882d0fce 0xfec85b4f6b92f2 0x19b406b8d9d08f2)) (q (w 0x2bae416850d15d6 0x16cc85bca5d1215 0xbbc85b89c6a1e7 0xce445d8928a4b3) (w 0x263c4af82bb24b2 0x49664bc89ef1ed6 0x237c4a28d831251 0xc9c16d89b511bf)))))) (q (q (q (q (q (w 0x3dac92c831d1276 0x5140b9431d92f2 0x2bac33a866d0256 0x166c2af923f0a1a) (w 0x21441680b3063a 0x3634485431d9ed6 0xcdc5cd8979128a 0x26d418e8323065e)) (q (w 0x188a18ecf6b05de 0x48d4408493b8576 0x42da575c31d24aa 0x257c92582bb0672) (w 0x237a6c1c2ef12f2 0x360c16d87cf064e 0xd8c4f780b30fce 0x495246fc979131e))) (q (q (w 0xc7404288df103a 0xbec87948df93de 0x242c4c789790576 0x207492942fb8b66) (w 0x1abc17d895f15d6 0x271c46f85af1346 0x2144da89ef13e6 0x140402042fb863a)) (q (w 0x1f9c1da83b307c6 0x1f9a1f1c8310b5e 0x237e41885b3066e 0x27e419783352245) (w 0x20c42d783e30fce 0x2d9c90889f0865f 0x108c4f986af24aa 0x25e419789c71346)))) (q (q (q (w 0x21405982fb13de 0x49544f742fb863a 0xbec765831d065f 0x365a042c9f7010a) (w 0xbee23c847b0b2a 0x16cc18ec3390fcd 0x2bae256860487c7 0x4552292c5251649)) (q (w 0x2c964088f230ede 0x360e3e08bf90a1d 0x31226c6d10512c1 0x40644e689112006) (w 0x3c242b24c499fe6 0x3fbc3e44d978abe 0x2163e580849e13 0x3b0a7b5c0470695))) (q (q (w 0x1d145164ff394ca 0x42de0aa8658a007 0x355420550f38c6a 0x3b061998ec0a20b) (w 0x375272ec25d1cb9 0x1f544a244a18942 0x3d2601f8f489bab 0x28726a7c7d91a9d)) (q (w 0x20a47494a1d858a 0x3cae2cb8f2a9d27 0x39da711c5711c45 0x16442ae5073a0e6) (w 0x433e15a90cea46b 0x37e210fc2a3043d 0x17945a1523f860e 0x3062c080c09687))))) (q (q (q (w 0x13ca0f0c2c503c1 0x8b452944f38ad2 0x3da60db8f6894a7 0x3bfa53ccecb14f1) (w 0x20cc78c4eff905e 0x3c0637f8f009e33 0x36aa5bfc43f16fd 0x1f4c4a24dab8afa)) (q (w 0x1a562b58694a497 0x4742871c5ab21c5 0x20cc33451d18206 0x19ae510866a8cd3) (w 0x2042555c4d91555 0x49563b89253903a 0x496636985b50639 0x30a7c6c51b1f19))) (q (w 0x6c87140c38b1e 0x39866b48e60a1c7 0x215a6d1c67d1b45 0x1ac29b48578eaa) (w 0x1ac2fc8536a4b7 0x2b062848ac08bf3 0x2fd62d8850d17e9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(10,213307940339721),(20,224855228514332),(28,222656339492894),(41,3357690259822614855699),(42,106663500767381),(43,116558635663509),(47,270246767524782099),(50,4611938249146934468633),(56,1117025214377279707),(65,878300893853974677),(66,1121522765751025850),(88,968380583385489559),(89,128108541468858),(96,3579051192005664382998),(97,4464440851152175808532),(98,5571313057815966457864),(113,92366024007753),(126,873801142920011931),(134,1270046982970499095),(138,3247018816874069032989),(145,76170813146918422050193510),(146,851282594758877330),(148,1144050660432199899),(155,144294678707935682780698806326829544333330),(158,1270064574820999191),(161,113262651203758),(186,123156108107928),(192,1315105519970877477),(194,20106561352574675077296862045965500455),(203,22972025781609006702493714),(211,129758010237125),(216,68723839270941),(218,683372220534966501408489250834),(225,58337459986447837324140680),(231,8523323606392395554974),(235,126455112851618),(240,1080933733517140009),(241,1144037462735388731),(243,6166129849513340479509106300059656),(245,3837215532096711630856),(255,1080992568865448047),(256,101716705083529),(257,8265096213704387428405),(268,449222240309811765080014312444696746885159),(269,1342130966160039973),(270,8486466160788306116696),(271,7121258459103539544200),(276,1058459173606678686),(285,544987237797502998),(287,1342132618984276011),(288,1153054011597389999),(290,508967238012370989),(308,414379000178581529),(309,117661368910023),(318,8707921659766498492578),(324,4685981958660092715049),(326,562985691307679785),(328,34155032438498081972142108),(332,8302003213204337139848),(371,13825851547),(380,508942496047751209),(381,38552277366826182375792437787069169800),(398,9445854489604351402137),(407,17047617766),(435,418867204697006109),(449,112163139592379),(450,1080992568463507583),(453,112162871140533),(455,139101912670395),(456,112163139592373),(457,77682376290325531360313508),(461,923343489412317364),(462,1135012671898730676),(463,14228742341),(464,9298154414233064259756),(483,139650863153334),(484,32989308706842),(497,9445854489604955381913),(510,76170591641860055002972284),(515,15287907014045036314686852411689238546),(518,802216580775241701820321046536),(521,120409946628290),(526,32342418481323986898894866),(532,4612100397977456779293),(552,3579091739247060246597),(556,18611301549298688783222800738016280584),(564,140754603090107),(565,1117015867118518361),(566,1153061707105132751),(580,8486488679886291034311),(592,1486237360290619461),(596,29017651170518961557438492),(616,8523489359),(618,29017724957496355705962526),(619,499947942988890191),(631,1040449724778659998),(632,3136239259495308869657),(633,4685981954812272091213),(639,77380144857966262764544176),(654,31132976175410885589000222),(658,213860850753570),(661,14757800630218742456355),(675,623996741687014830660478369916),(679,3210107306630955065382),(714,113812339900598),(746,232760233584327519685652611106),(747,8892389092256921264297),(756,3579091738697908314141),(764,3579064713801609158685),(769,29017651170518961221894172),(770,37480242601799905119141916),(780,123709890928812),(782,139103322218668),(783,3800421137436625002521),(784,1135030266232520916),(785,391848905400533017),(800,69825901322319),(802,69826572378191),(808,3579096243395906469944),(818,596758434229893701691321483425),(820,4888635186668365098165617009434760),(821,42373970054555059471681328398789165192),(833,9445746396616224940185),(842,3837314627233580130374),(859,524942193886252037197503053960),(862,70730425489613121574019180),(896,70730056338524775643537458),(915,139104127639708),(916,69521499237614443184046118),(919,138554573168874),(920,130857655681133),(926,131949919068267),(941,33854018603831621241389086),(942,38085258972482823352860702),(959,1080995317913796814),(973,9298122900026426335321),(975,986402130935365788),(976,72846082535912671397879968),(977,138551351476316),(986,347129888856036556790960200110566554378279),(1018,563009333223759925),(1023,120960977584302),(1029,69826371051551),(1033,140204713124078),(1034,140204713058539),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1059,218257487577106),(1060,220456510832658),(1061,220457182003228),(1062,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,1040450275608436886),(1072,213860246470686),(1073,1013423178809458849),(1074,217708537167902),(1075,3186967),(1076,3186983),(1077,83419239239165634297397269),(1079,3219733),(1080,3252501),(1082,3186987),(1084,3252503),(1086,3350807),(1087,3186971),(1088,3219739),(1089,27203266064684668397215762),(1095,3219749),(1096,3252517),(1098,3219755),(1100,3252519),(1102,3219787),(1103,4685963945909508595762),(1105,3320756231030534529047),(1108,8523206504556082290853),(1112,37479504587904174864564252),(1114,131954281685163),(1116,3252549),(1117,463906499706937385),(1119,3187015),(1120,3252551),(1122,3187019),(1123,130857655943341),(1129,1058466322244468931),(1130,1139534415615500477),(1131,83571004612693),(1132,3187039),(1134,130684215265155312346582352351713755906076),(1135,1121523865665151129),(1136,38084705520614419095470110),(1137,9298240007917838893258),(1138,544992183720534057),(1142,8892393622246505341086),(1143,5608193037365137547314),(1144,3209985700644721573913),(1145,1071986469458288813),(1146,123159933067357),(1147,123155503849561),(1148,756688308402659385),(1150,819738703185780789),(1165,1117015867253129305),(1169,6612318097158036910111605876342806),(1176,418867754654122013),(1181,391848905669009433),(1189,8855274923878597517424),(1207,594281949503896141948596985914),(1235,8634031099576356520025),(1258,1008926177526521949),(1291,1117015867253227609),(1292,123159664599129),(1293,136355549855849),(1294,1116998272918429749),(1295,864791196093849657),(1296,102265185853589),(1297,8855473099851233566804),(1298,864791195288543289),(1299,986394983572717723),(1300,972895730301067417),(1301,9408924974860211888323),(1302,215509513912350),(1303,2877989338365145890834),(1304,31132717844420014532444178),(1305,986402131136774339),(1306,127008090284233),(1307,68726725025845),(1308,129207382008015),(1309,2804202360970796040210),(1310,210472778704296257388619669522),(1311,1062978719374139562),(1312,3394597273064513642521),(1313,14351949731601798414357),(1314,508965588745117734),(1315,216059135492124),(1316,2878034374362090684444),(1317,29017023774026831604449304),(1318,1148549312391004318),(1319,140203773485214),(1320,1058466873409495212),(1321,8744815139666842198179),(1322,1071985916615409820),(1323,139103053766828),(1324,23576857711881583510011934),(1325,463901551636135977),(1326,391843957598208025),(1327,120960977428627),(1328,31133049939862585220587543),(1329,140204713058542),(1330,140204713058511),(1331,140201558499486),(1332,17114448059),(1333,8634112177563251892320),(1334,8670956114574864375954),(1335,140204444623086),(1336,5050914270538096378707296476405896),(1337,132507192058014),(1338,1121523314097201315),(1339,1071985917487964323),(1340,9408961005855918719191),(1341,16040648862),(1342,562982392772861988),(1343,9445746393866909065376),(1344,1040449725718405270),(1345,179775386009630),(1346,1040449724912836774),(1347,31435871780660690543067215),(1348,4058752127208774033481),(1349,68725987041340),(1350,8523751527),(1351,139101912703165),(1352,17114341434),(1353,75264524646595421894131848),(1354,123709756711066),(1355,129207314702490),(1356,292766414929281066),(1357,77380144655277889508679840),(1358,123709488275606),(1359,8523620443),(1360,127008023011478),(1361,129207314800794),(1362,68725651284027),(1363,69826572460111),(1364,572005537026818127),(1365,2251582701816766797380479774793756),(1366,1040463),(1367,139104396091548),(1368,123709488177302),(1369,572010484896227360),(1370,69826169757775),(1371,13825794206),(1372,1071984270166909129),(1373,140754603008207),(1374,8523620439),(1375,1071984270166646953),(1376,77380587593332631518388400),(1377,69825901371471),(1378,252231819259576340),(1379,1035941177416278213),(1380,4169401061505166286880),(1381,68723436593178),(1382,4058752127208774099017),(1383,4464621031426389368905),(1384,1144046258022211637),(1385,130857454854183),(1386,130857386434599),(1387,3579082731499056455712),(1388,1040432681274597526),(1389,8523287544602980450359),(1390,1085495069049020623),(1391,972895730905194646),(1392,828762948092846230),(1393,70124486727690471777525896),(1394,70124486754715368412176520),(1395,1148549312122568862),(1396,8781695141206379839646),(1397,37480242601799904649379868),(1398,75263934278727468076679304),(1399,68010047216050380687458440),(1400,77380661380308926490812592),(1401,9445818460806728736944),(1402,118211527385238),(1403,26599061508380724706877460),(1404,26599061494869925824765972),(1405,77380144830941916288123055),(1406,121510263562434),(1407,136904298930262),(1408,136903761068118),(1409,968387181864665239),(1410,1067481769648562348),(1411,1139534415279956125),(1412,1085495069048692899),(1413,70126220762173494508462216),(1414,70126220802705891154796680),(1415,68725651284021),(1416,3800452665933491224649),(1417,77380144799410672119652512),(1418,213310356422684),(1419,1071983718397690025),(1420,544971292999589924),(1421,265743167897444377),(1422,8523702375),(1423,817073675336435017756311044138),(1424,30790016999446),(1425,25692736168629817238134812),(1426,633902378322679176034327929047),(1427,77378373745326066475860128),(1428,4685954937063872061481),(1429,4169450606599229481008),(1430,4169459615997977436233),(1431,32439351566358),(1432,69826371133527),(1433,8634112172071532355688),(1434,1053962723153600659),(1435,8634067138824441004226),(1436,1044962120432017571),(1437,1071983718196240547),(1438,414379550068875284),(1439,139102919499978),(1440,69826572542046),(1441,436899197473169488),(1442,414379550068875332),(1443,8892393620597372223599),(1444,4169459615997977174057),(1445,3468384250458863493145),(1446,3579091739248066830361),(1447,279805884750127966435708051464),(1448,954852741670437013),(1449,4464526443738177118233),(1450,8523751471),(1451,4169401061505434837065),(1452,4169401061505434820681),(1453,4058752127208773836841),(1454,3136198723250170396697),(1455,4464548966684787482649),(1456,562985691240636452),(1457,4464621025928227291209),(1458,4058765638557747568713),(1459,508965588745117766),(1460,68725651234869),(1461,3468397761807836962841),(1462,8634062628077853696147),(1463,68727060914268),(1464,9445818463005818880111),(1465,4464575984433589985302),(1466,31133049939862585287827506),(1467,69826572509278),(1468,1958015),(1469,1071984270166532259),(1470,140204713058535),(1471,8523409190180558913694),(1472,14430027799),(1473,127008023158985),(1474,5638809479717638263097731842293784),(1475,140754603040999),(1476,4169450606598088564777),(1477,534854781291855223646099546248),(1478,270248416993779748),(1479,23576045938027306682605586),(1480,77078319276470424458494139),(1481,128656686538949),(1482,14430027935),(1483,140201558466734),(1484,140201558548638),(1485,102266796671027),(1486,684600474036822069),(1487,140201558548654),(1488,53882177364018),(1489,32439351566374),(1490,1067476271016558792),(1491,8633941019887496151101),(1492,436899747228983364),(1493,4612194984016065863753),(1494,38387859321729511347200025),(1495,8523538463),(1496,563003286044213277),(1497,167680758104094),(1498,18777536198214840650903781958673039390),(1499,72846562326919315621159088),(1500,981901272838471763),(1501,1058459725174702275),(1502,69826371133531),(1503,69826169856094),(1504,495453140528062499),(1505,68726725288027),(1506,60755311598650549368701076),(1507,12080996517),(1508,116560313409685),(1509,252231819058356271),(1510,391843407708078105),(1511,1148549312391266462),(1512,68727060914236),(1513,423388398658183238),(1514,572007186361409606),(1515,963883583579685063),(1516,3431364644477501587485),(1517,8523620383),(1518,499930348655099951),(1519,65289410679062857581273236),(1520,68725651185693),(1521,68725986730013),(1522,9335119983616437264545),(1523,132507057873052),(1524,1058458075168858268),(1525,132507192090782),(1526,9445818456959310471328),(1527,963886874597425235),(1528,47832447229977),(1529,9408897943914786971846),(1530,72846340934452039373889689),(1531,1062978720179642575),(1532,9445818463007429746864),(1533,77378373745326615895974041),(1534,1148547663123931343),(1535,5192910944804508061749052024881345),(1536,1071983719337287846),(1537,1035927981531652261),(1538,65289632134584929007206536),(1539,65289410679062857581273238),(1540,76170591772478738653487284),(1541,436884902009806873),(1542,131957099831405),(1543,8633891473697612832933),(1544,136347026006057),(1545,41875550200187316486993388439153082438),(1546,508966138702258250),(1547,1085498367583789254),(1548,1085498367852232860),(1549,8892402629444485013660),(1550,1071983718196175011),(1551,4464440855001540362265),(1552,819747501359702073),(1553,3468384250458058186777),(1554,34155733437280435375947804),(1555,562985691509096496),(1556,1144037465285902431),(1557,864790095776915513),(1558,123159933796447),(1559,18777313066954026843215237302056058903),(1560,22971951954095916701679640),(1561,153387106943006),(1562,29924308632735136520658997),(1563,2039932),(1564,27203266064685767975985170),(1565,53881573171253),(1566,2804229396314603143186),(1567,123159665344601),(1568,119861129519199),(1569,27505866598602031528951835),(1570,1745020),(1571,1008921229187940551),(1572,628946083771255289301821489264),(1573,8560329699376322068646),(1574,508942495980625961),(1575,1008923978503880793),(1576,181974275031068),(1577,594281949282472113186041315432),(1578,2679109),(1579,292763116193030185),(1580,3357703784917094735945),(1581,508942496047759401),(1582,90068884541281916531621925),(1583,1080956278068961333),(1584,53882177216562),(1585,58829979541554),(1586,118761685704857),(1587,77380144857966262831554733),(1588,109962438058089),(1589,119855291048031),(1590,445906946550833172),(1591,6612323053149471331787553427234824),(1592,200665972703260),(1593,218259165700130),(1594,3579082728200118640665),(1595,213860716535842),(1596,2072696),(1597,436899197338689561),(1598,1015928),(1599,544967994061987881),(1600,1769967986112372780),(1601,14630772833),(1602,17047437409),(1603,8523751531),(1604,113262651170974),(1605,1085496718383702214),(1606,1040449724912951449),(1607,2072660),(1608,31435318297265438351237145),(1609,31434764786843090300485657),(1610,136903627563161),(1611,2804103279580172009500),(1612,3136239257296285614109),(1613,382838407678042141),(1614,3578961116714783645727),(1615,423386749323616278),(1616,1071986469458256035),(1617,131957099847791),(1618,8818597629956185079955),(1619,572010485164736591),(1620,1040449724912705686),(1621,2251560415268212268012421228199954),(1622,414379549934395411),(1623,20106541040451789477260398259482116124),(1624,103914251182130),(1625,23576414872910430543773720),(1626,45084607799346),(1627,3394597273064513757234),(1628,8080236889976359837746),(1629,968384434159239314),(1630,1085491219281576092),(1631,8523364136590219919510),(1632,1144031967324389459),(1633,436884901942698009),(1634,14497275927),(1635,972895720770560050),(1636,102266125508775),(1637,16118674511410608735251731824364453906),(1638,216059739791394),(1639,33852911673072115048087580),(1640,8634085102639039438944),(1641,572010484829167638),(1642,1071983719337238694),(1643,1144053408606781499),(1644,71334925378498971968291012),(1645,1085498367583903945),(1646,968384434159337630),(1647,1008875041712463925),(1648,423388948615307290),(1649,69825901289551),(1650,563003285842649141),(1651,90069069184355891866329122),(1652,72846082657525256110481568),(1653,155585995964444),(1654,14499483147946537852953),(1655,117656267776091),(1656,423386749323141139),(1657,391843957598208031),(1658,1541626556098776884667132072394770),(1659,4132561623149539852316),(1660,1148547113099509926),(1661,172884213550882510722986643721084022784024),(1662,2039892),(1663,77380144848956864553558189),(1664,423386749323091987),(1665,123709488029849),(1666,981853444753547317),(1667,1745016),(1668,69826572410959),(1669,4612122903329330618393),(1670,1008921229322182856),(1671,986394981894971547),(1672,68723436568621),(1673,130857723322411),(1674,37782916792067182656290881),(1675,35738087759898),(1676,572025876515323957),(1677,463903200970727465),(1678,986394981894955163),(1679,98966449619093),(1680,130857454583910),(1681,3652878713343814811715),(1682,1071983718196240559),(1683,1058466322579734674),(1684,436900846807654432),(1685,594275299009809601196945211448),(1686,131407411994782),(1687,1058472919313989790),(1688,4169459615448221458505),(1689,4169401061505099178013),(1690,1040449724778561682),(1691,1040449724778815671),(1692,92367097372725),(1693,1053954476615459010),(1694,136904701567177),(1695,9482765995450090348746),(1696,12027736557651680100423),(1697,74962256325246107747139752),(1698,423386749323616326),(1699,131956831412335),(1700,4612194985665399988265),(1701,423386749323485251),(1702,3136216737648679919641),(1703,963880281621602393),(1704,10256777031044749778965),(1705,414381199403425860),(1706,4169459613798484254789),(1707,4543784695829933517229863572291606),(1708,13624737989),(1709,391843957598208019),(1710,118210990366873),(1711,13826007223),(1712,436884901741330457),(1713,968380584794800279),(1714,68723503636517),(1715,68727060570157),(1716,68727060521005),(1717,4612194982365254492201),(1718,68725651234845),(1719,68725986779165),(1720,68727060832333),(1721,1747465382480584763),(1722,33249297426092078463115334),(1723,58830784970802),(1724,127008694264009),(1725,3247009808025748152345),(1726,1153045214162190429),(1727,1153061706836664519),(1728,1085496718383702182),(1729,633898146602654643219580125360),(1730,4612068856834864521241),(1731,75263934175139728844816520),(1732,9187518980837935972488),(1733,100065961246871),(1734,569517102317923755169482997842),(1735,31132865472416350567022617),(1736,120409208225946),(1737,445889352217042980),(1738,4464621033074113126441),(1739,1121522765482516630),(1740,72846340934460285912662152),(1741,31133049908326391303356434),(1742,75264524574546076341141640),(1743,138554371817629),(1744,14647106643980540198935),(1745,982955524685294185523242745897),(1746,864793395251757211),(1747,3579091736499086352409),(1748,1139543212849717450),(1749,3800466180030908244041),(1750,508965588677877833),(1751,6789122482486937550984),(1752,1085496718316462281),(1753,1062978720179380399),(1754,571987942693027887),(1755,68726724976693),(1756,4169401060405856100425),(1757,118210990121110),(1758,396364601669165085),(1759,396364601669328973),(1760,140204713033953),(1761,35737886392349),(1762,544986138285875220),(1763,279807698175818430521299845167),(1764,414381199403425812),(1765,4464494904794943995929),(1766,8781708593722017931314),(1767,653658939767295677173799763988),(1768,22971952030670855738851356),(1769,3468384250458863493151),(1770,1744948),(1771,68726725189709),(1772,252231819058208793),(1773,68727060471853),(1774,698225990808482368784529850389),(1775,571987942693027871),(1776,1071983718800384166),(1777,1751970081485447198),(1778,71939609554645283163668642),(1779,9187564034978299257016),(1780,4612068860133399478297),(1781,4685905389770248667166),(1782,391848905400557599),(1783,70729097265501268687995034),(1784,562985691307745328),(1785,8523571287),(1786,1144045709878018206),(1787,436884902009831453),(1788,436884901741371421),(1789,292764765661839405),(1790,252231819058339881),(1791,4169459613798484222000),(1792,34156213156237182746763305),(1793,562999987106652180),(1794,68725584339004),(1795,1153045214430625825),(1796,210472778962622732014591377426),(1797,6815166954715717609036165467930656),(1798,55829847710362621287046497584428687385),(1799,53881774465043),(1800,9408852906269245710489),(1801,131954281685164),(1802,8523096095),(1803,436899197540294678),(1804,8486493186235435770056),(1805,12396784036264589008972),(1806,77380144857966264442429647),(1807,572007186361409558),(1808,68725584175133),(1809,463924094040727625),(1810,1085498367583641769),(1811,117658147291287),(1812,1121528812863496361),(1813,9187564039926101582008),(1814,72846304040963891955007624),(1815,4685909894469522219088),(1816,544968543952085028),(1817,64382716206256697879199880),(1818,69826371084375),(1819,69521130672074322757730360),(1820,3579091737048842248221),(1821,35737819324454),(1822,4132561623149070090268),(1823,1787975785739903027),(1824,1040442028197167250),(1825,72846082657525255842046112),(1826,9297978736455274872870),(1827,7932915187347213328423),(1828,4612122919822407729208),(1829,76473450484245892672528553),(1830,17114448065),(1831,140754603008193),(1832,140204712976577),(1833,1044962120633442470),(1834,1071984270166581417),(1835,132506654728361),(1836,9445818456959310536905),(1837,8892371098751414689994),(1838,15906611389),(1839,70125372288515545213763736),(1840,1747465382480543803),(1841,1062978718233223331),(1842,77380144857966264442167465),(1843,6863008519275973943350),(1844,574473699433001613256558190728),(1845,563012083009724501),(1846,8486466160788306337886),(1847,68726725288021),(1848,986391685037899923),(1849,59927746248749),(1850,3579091739248066551833),(1851,129207382008003),(1852,508966138500866127),(1853,864793395117138028),(1854,68726725025851),(1855,8523669551),(1856,71939756799786716026855506),(1857,544971292731031574),(1858,4612082381929344245833),(1859,562985691307679776),(1860,68725181423645),(1861,68725181521949),(1862,572025879736836155),(1863,29017651170518961221894165),(1864,4685936915517530628169),(1865,1139543211641413805),(1866,126457461932231),(1867,6641602579141110317219),(1868,490945691603542048),(1869,490928097269751840),(1870,116561924382917),(1871,116561924366499),(1872,7859218298442515480729),(1873,1071986469458370723),(1874,11476992165),(1875,544988887333396502),(1876,3837197517698202148902),(1877,968374537346662553),(1878,572019282264465495),(1879,4686035998008068997200),(1880,563003285842698299),(1881,563003285574426692),(1882,4612068856835065946137),(1883,1008898684031033397),(1884,981901275388805217),(1885,118761685704863),(1886,131405465313438),(1887,72845197051658138817970329),(1888,70125113998057619821199513),(1889,17114448055),(1890,1044962119492493478),(1891,1153061706836664471),(1892,9298212978621948969053),(1893,140204444491991),(1894,1080994766009639021),(1895,8633639238578811445321),(1896,70125667485961969869537416),(1897,4706088545755149233812123208401032),(1898,118761685901513),(1899,140754603040975),(1900,53881908928562),(1901,118761685508249),(1902,1135030266098254021),(1903,131956429430987),(1904,9298167940976408666268),(1905,9298240000220183822545),(1906,35893517129199707563795977033854673032),(1907,986399381552087186),(1908,105561505628213),(1909,105565196886108),(1910,864793395251757207),(1911,1053963822665654466),(1912,140754602746007),(1913,102265051635863),(1914,102262970744885),(1915,102266662002780),(1916,1058459173740961950),(1917,1135030266232471725),(1918,2039860),(1919,9187564039926839845057),(1920,71637525768281353465749659),(1921,1071984270166646959),(1922,136904298913990),(1923,70126220762172394527023240),(1924,128658296160306),(1925,864788446912536744),(1926,9445746396616224940191),(1927,1121524415421186256),(1928,873787398823288983),(1929,123159329726664),(1930,633898146676459638312316526792),(1931,87421510385811),(1932,76473450493249244509110465),(1933,53881573171255),(1934,441400597942853687),(1935,77380144655277889710039200),(1936,77380144848943669944123561),(1937,140754603090127),(1938,441402796966109239),(1939,60755311630180695435149465),(1940,72846562344937564031951017),(1941,7933059319581545537683),(1942,9371999958213174616116),(1943,7969961827575354810521),(1944,8892402629997261095087),(1945,76170591740953541261869142),(1946,14765744287),(1947,120411087610010),(1948,17114734785),(1949,68726725238869),(1950,8855491096657825472564),(1951,8892398120349514530976),(1952,963877533245440151),(1953,1121527164602491046),(1954,544971292999589936),(1955,1058469622188441759),(1956,932356736383549611),(1957,119860459299015),(1958,3800470672084522426409),(1959,102266125508770),(1960,299612622557001889111479869490),(1961,954871434978828435),(1962,819742003801809045),(1963,120410080755863),(1964,986406529451737274),(1965,1076480721894891706),(1966,7933005284084074922130),(1967,1139541563380416668),(1968,1067454278904684692),(1969,77380107905920325006196896),(1970,4612231016109069262903),(1971,8486511180289757937703),(1972,31132533394994226776055830),(1973,270248416590864403),(1974,121510733455532),(1975,1144052858447954007),(1976,9408884439712907468966),(1977,1085494517682479270),(1978,983092),(1979,32946032777861764011687964),(1980,126455112474729),(1981,94569476931739),(1982,4685977456161453359134),(1983,7896071247043240837177),(1984,481941790480883765),(1985,140203907735710),(1986,4686035994707789045816),(1987,77077507326921327545655349),(1988,8633941001195530043449),(1989,136903627808966),(1990,562999986905235482),(1991,1040432681274646678),(1992,544983389372465174),(1993,72846562344937562890952873),(1994,56826302738952798155849876),(1995,77078319276470424458494144),(1996,963885232645791938),(1997,8781695141206379913374),(1998,594281343638898662748470952072),(1999,1040432131384615062),(2000,140203236450487),(2001,140754603090103),(2002,161083554103324),(2003,633898146676441610717519790248),(2004,118210789040275),(2005,1085494516742807721),(2006,1040437629076971670),(2007,1071983719337189542),(2008,1085494517078212766),(2009,113262248517806),(2010,13825958071),(2011,1040449724778766519),(2012,900803496478711893),(2013,70125519893996081396629640),(2014,1482836),(2015,9408879922918737649830),(2016,118211795869897),(2017,14351828114618972332050),(2018,140754603008183),(2019,1071983718196240535),(2020,544997681681367081),(2021,968387181260513431),(2022,1040450275608215705),(2023,6936804533563641110676),(2024,36574175493945281862967337),(2025,9408897951063156121801),(2026,14352008288843187314722),(2027,544988887333396550),(2028,8560212598639050645640),(2029,72846303896839356083912840),(2030,1085496717511090332),(2031,8892344072205378265241),(2032,117659959255191),(2033,1144019870683553950),(2034,8080592741425252499626),(2035,72846562340426815028764842),(2036,954863182399823926),(2037,32946106618881253572853788),(2038,123153825914967),(2039,15705358435),(2040,123159530414173),(2041,140204713058487),(2042,72544183289049822015258688),(2043,139653010866271),(2044,2080862),(2045,136354475982937),(2046,17047486678),(2047,123159664648287),(2048,76171182126845789596090492),(2049,14462756321575989264414),(2050,8486511197879192567903),(2051,9372081019710214209631),(2052,9408924968811891458256),(2053,128658296529007),(2054,15705358463),(2055,17047568614),(2056,123159530414188),(2057,963886880972759098),(2058,77078319276470424458494135),(2059,1053968770869780564),(2060,1080981572541087827),(2061,9445746396615688069277),(2062,72544183289049822015160372),(2063,102262970875957),(2064,102262970425370),(2065,1144037463138140328),(2066,72543445194081598597414971),(2067,9371810749850529398843),(2068,72846562344933714600403120),(2069,15839617199),(2070,1144046262184313046),(2071,15704514663),(2072,140201558499502),(2073,9371999958215457046632),(2074,102266662002796),(2075,9482639884213821194426),(2076,138554573144173),(2077,12483723315),(2078,105564391481393),(2079,623994323983120708371173310585),(2080,954873080286224471),(2081,128107333427397),(2082,71335294173754012357468323),(2083,98964435640381),(2084,105565196886077),(2085,123153423212629),(2086,140754603040961),(2087,131957099831356),(2088,1135039063198007508),(2089,123153691803733),(2090,3948067150369923751991),(2091,76473450493255290950525104),(2092,138544975421525),(2093,616566079247609626062098907298),(2094,584364524697841972512619298978),(2095,1121514518004285595),(2096,873797844385079445),(2097,76775645045663053291045066),(2098,68010010412641923806544030),(2099,100065759666233),(2100,100067638714425),(2101,121508518387858),(2102,1058466873409388702),(2103,16912318556),(2104,138554573144156),(2105,129207314702522),(2106,120410282213573),(2107,1135039063197196380),(2108,544986138285875268),(2109,1135030265628328116),(2110,963886874664566852),(2111,128657558904991),(2112,1071985367463542883),(2113,139651869786294),(2114,117656267792479),(2115,873787398487720084),(2116,105565599539292),(2117,106663500832916),(2118,1117010369560379481),(2119,17181958319),(2120,7896044216645155479575),(2121,8855491099960051474524),(2122,1144042963649331284),(2123,4464494904795346673689),(2124,8855491096657825333307),(2125,76775644937549720843518036),(2126,1135024768069632083),(2127,123709890977964),(2128,544992183452057641),(2129,34156139382775537094631465),(2130,71335294173757310892351652),(2131,13825851543),(2132,628946084214071732561113473197),(2133,105565599989786),(2134,9298122883537510269052),(2135,1153061706836664478),(2136,121508921294973),(2137,1062952877897916580),(2138,2080878),(2139,3579091739248066830367),(2140,14832672962),(2141,986401579770011795),(2142,72846488535439421625344175),(2143,8855491103258989011036),(2144,1085480772847411358),(2145,68725651283997),(2146,589330793994154389098380648603),(2147,120960977182867),(2148,140754603090155),(2149,77380144857966262831407275),(2150,8781713157804248031390),(2151,562982392571445274),(2152,72846082657525255842046111),(2153,131407344656581),(2154,77682376290324982141395107),(2155,8855301948775836131449),(2156,9298239982625782939769),(2157,138550948823132),(2158,1071986469458272429),(2159,1148547663123570861),(2160,42373970163508593561573356679871053979),(2161,4543787174429467893747834472808596),(2162,71939794188732401953521810),(2163,6715425557287683899412),(2164,594266231623147861246057267220),(2165,788223404620939427),(2166,633902377990606257510164390074),(2167,9408902456310238666908),(2168,2081007),(2169,3579082729849721724959),(2170,255041944849050336551080542231),(2171,396363501956268061),(2172,8265105231898758324310),(2173,569512871077293887491932831798),(2174,3800470679781305147433),(2175,41210124826677110246065858751696650388),(2176,594281949503896141948328550454),(2177,140204713033921),(2178,802219301670082655317312184386),(2179,1947341606001797778069618027831340),(2180,8265105217605241397306),(2181,8670897547437199876254),(2182,990912328102043799),(2183,118210788843675),(2184,9298167936026860560442),(2185,106663500800151),(2186,5111761502069724842976656324247644),(2187,864793395117138012),(2188,64685353633627568779853888),(2189,9298240000219713241181),(2190,9298167937128117018710),(2191,1135012671697354844),(2192,864791195288395835),(2193,1080962877890748475),(2194,1080966177231274111),(2195,140754603040951),(2196,614090803668837666171980791862),(2197,8781708645408997761211),(2198,9408924974309382127772),(2199,8486466160783004581977),(2200,8707921675710759395486),(2201,8634085149369223168093),(2202,563012083009462325),(2203,5030634336814744703033625426854081),(2204,12214247475),(2205,6715371508047794724962),(2206,123159530414140),(2207,116561655308377),(2208,1008922878186299481),(2209,12684599404),(2210,463922444504834121),(2211,986399931912011934),(2212,17046552670),(2213,116561655562329),(2214,8265096208206829166646),(2215,1008911882130981016),(2216,9298059801252393132113),(2217,121510263587013),(2218,75264118759692202355048622),(2219,9371783728252764823613),(2220,1157548814125162694),(2221,986401581649322158),(2222,132506923524303),(2223,76170960283963565231505461),(2224,8633923006041897058458),(2225,70730240963632739168567443),(2226,990912328437612690),(2227,68725651185709),(2228,3800452665383601193033),(2229,121510733389978),(2230,7379382233257868959799),(2231,8892389109850718036131),(2232,8892344071655622451353),(2233,4464575984433791311894),(2234,314474552489445781036144640044),(2235,968384434159493303),(2236,8302025743848535761049),(2237,968384984049549507),(2238,628946084214071732561113546947),(2239,77380661380311125581226160),(2240,1076474123549687954),(2241,120410818838682),(2242,42208100647482002485378846088077115552),(2243,131957100691583),(2244,13826007227),(2245,626470505776470891033460605081),(2246,810731503931039785),(2247,68723436593194),(2248,105561505374267),(2249,128107534688406),(2250,495453140528185411),(2251,873798943896707223),(2252,1747465381138309164),(2253,8634112156673470488634),(2254,1085491219281748151),(2255,954873082366861401),(2256,16107167847),(2257,9445818456959243428041),(2258,53881573138485),(2259,9445818456959310553289),(2260,105563922063512),(2261,9445872506202152771771),(2262,9445818456958035304601),(2263,1085491218744877209),(2264,562998337772101661),(2265,7869852254105567559573379048079392),(2266,1008922877649961085),(2267,4685909895569033789471),(2268,68725651382341),(2269,8892389109851255054537),(2270,9298023806542851833880),(2271,1058469622188564652),(2272,1071985918628880557),(2273,1062978718501707963),(2274,120410080764061),(2275,77379554359467530467483801),(2276,8154307658476785270941),(2277,8892393622247378018491),(2278,71335294313368899676373162),(2279,572025880273494069),(2280,8080601748624037281939),(2281,968380583385440407),(2282,68726725288013),(2283,15436079217),(2284,16108011647),(2285,1058448727910678691),(2286,66524144902166),(2287,130306826412234),(2288,8301940156211544694937),(2289,66498890031618932388118683),(2290,8670956106328527184019),(2291,6862999526923884249145),(2292,1153060608667254845),(2293,3136320327037581959197),(2294,10625756950164750401559),(2295,140203907727585),(2296,140203907703009),(2297,102266662002714),(2298,1153061708514050206),(2299,138551351525468),(2300,138553297731770),(2301,31435871780657390867111959),(2302,9298023806544731144218),(2303,1135030265628328122),(2304,131955422748872),(2305,9371999948312939389012),(2306,102262970875969),(2307,105565599539308),(2308,16913244268),(2309,8892344068356080902325),(2310,138554573144285),(2311,76170222797050573493338210),(2312,140204444573889),(2313,4868357718850088553022947400106058),(2314,14832083052),(2315,72543445338204482248130619),(2316,7121289988698977624212),(2317,105565599539261),(2318,972878685253345416),(2319,299612622557001889111479902263),(2320,8818012098225838415945),(2321,76171182144862937220243660),(2322,9445818460807668277424),(2323,1071985918628978861),(2324,68010084208624867069845650),(2325,105561236906037),(2326,105565196853305),(2327,8633941017688204460089),(2328,1148557009375051934),(2329,8855391985029557723223),(2330,123709488275654),(2331,139653682085999),(2332,9371999949412451016790),(2333,12482699315),(2334,8486488680986473726138),(2335,544988885588287517),(2336,628944270603391340354541903945),(2337,42540407629094653052096358730520002736),(2338,878301993499820183),(2339,963862687757639720),(2340,106663836426386),(2341,2072628),(2342,139654083764327),(2343,1135039063399309484),(2344,76169410996162051631964185),(2345,140204444598497),(2346,1148554809949610209),(2347,75264118764196901493997750),(2348,1153058407294771353),(2349,3394597273064513642525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49762d881670ce1 0x26d292fc08513e9 0x16d46f34cdf99be 0x2e943dc4de7866e) (w 0x337c4fb4ba58f7e 0x13c4485526192f2 0x19a47145263931e 0x16bc5894669866a)) (q (w 0xc76367831c9627 0x499619a86d30fcd 0x257a933c7cf1299 0x76a934c90b1696) (w 0x49ae107820b04e6 0x40a2936c5b31715 0x26c87a502997ce 0x11a640d8468a1eb))) (q (q (w 0x29b424c800d0461 0x189c1ac812f23a2 0x178425b8c091df6 0x29b601d81010bb6) (w 0x3f7624991c51fb9 0x3ba28e2cefb249d 0x49be4f089b50bee 0x493c938c3570e0d)) (q (w 0x1ddc2ec85e11df6 0x12548ad52738926 0x49de9398a68a4eb 0x197283dc7cb20f5) (w 0x10948ca527982aa 0x13d41488796a32b 0x49f614583d6a4f7 0x41ea6ffc6af1bfd)))) (q (q (q (w 0x8ac7f3507b8f9e 0x28c02d47658eca 0x45bc1c5527f80ea 0x1d8c020810106b2) (w 0x1d9611687651fce 0x27844fc81ff1661 0x27dc76789a29fcf 0x3b3e4f989ef13c2)) (q (w 0x24a44f886b12145 0x27e2851c9ef131e 0x1d0c5984cd399a6 0x27844fc89ef13e6) (w 0x1f6492f87cb24ee 0x1f6492f83ab1fce 0xe9492f4fe7a0f6 0x8728b7d07b0fb2))) (q (q (w 0x18cc6d3890b1bce 0x45bc2b4895f13f2 0x26d44f0907b1fce 0x3f9c3ec925f08d2) (w 0x303e6078ea49fcf 0x10627f3cfe7138d 0x2b4570507b8986 0xe8e12e83a295c3)) (q (w 0x1028b7c25b0355 0x176408084931e02 0x6aa93bd1c50bb6 0x362c2f0528184b2) (w 0x15742af83ff2507 0x3160628564a50b 0x3bbe2f08eef0bb5 0x31c438f52879b16))))) (q (q (q (q (w 0x14be29782cc8e3f 0x24244a1835d09e1 0x13c64bb89b3131a 0x11e423b84bb0a25) (w 0x31c61598de88a27 0x15742af8e952505 0x15f42c58904a507 0x26742c089028afb)) (q (w 0x10d4943457d8afa 0x16062ae855f250a 0x4a1601488bd0815 0x257c4858c711289) (w 0x417c2f04c71931e 0x27842fb8b0ea50f 0x1edc13b82aaa513 0x4a2467e528b8f82))) (q (q (w 0x1f2c4fb928d9dfa 0x9ec1ac528f931e 0x4a4e2fb8eeaa523 0xff294ac1c90419) (w 0xe949475297a36a 0x44f61ad913ca533 0x189c07d8d270bc1 0xe9c55180409a4f)) (q (w 0x3c94dc1030752 0x4a3c92b91c522fa 0x45f67f38edd2532 0x20bc15486cf2485) (w 0x1e0a767cecf253b 0x398c3828493074e 0x4a3c8be9277045a 0x4a6492b929d0f07)))) (q (q (q (w 0x3f9c94787cb066a 0x167c76a91889cc7 0x49de7f3917da51e 0x49dc92b8e631d9d) (w 0x4a3c3e583352532 0x349c92b4e639fce 0x1f2c3c14d279fce 0x1c8c8e5800e8f07)) (q (w 0x36449484d279a4e 0x11140c8905f03b2 0x8b43b28fdd0356 0x3bec94d8d27001a) (w 0x4a3c3c18fe724ae 0x1e0e3e58e632532 0x534693c3a70081 0x3f9c8be87829d9f))) (q (q (w 0x40c6c88e708f07 0x451c21d9286a2fb 0x104118917d001e 0x1e0c94783a9074e) (w 0x3f9c94c92571df6 0x168c2ae517d8f96 0x17846cb8e95016e 0xe9c0ec819106ae)) (q (w 0x6ac8be80090752 0x3f9c92b8efb0f9e 0x1f2c7319299251e 0x398e90189b69b2f) (w 0x2ac8bec4351a4d 0x4a3c2c0855d0abe 0x365c2cf87832532 0xac39b47839fce)))))) (q (q (q (q (q (w 0x1a41684d97805a 0x1f2c3c19260a397 0x138c94347839dfa 0x495e01e8a6ca407) (w 0xeec53d920322a9 0xefc3ee8811077a 0x2c948574a7994f2 0x1f3c53c92571036)) (q (w 0x1e0c04283ab0f96 0x428c4f94a799fce 0x49d27f3d039164b 0x176a851c03b007a) (w 0x39741ac50af8202 0xf528aad0a9044a 0x460422452039c2a 0x182420c88e311a6))) (q (q (w 0x112600784951cee 0x11240208a532055 0x112652f8a3914a2 0xe9c02090f12445) (w 0x25628c0c6090752 0x45b44e34fe99fd2 0x5c4936516d93de 0xe8c1ac5261866e)) (q (w 0x96c0d443a384a2 0x49d68e8800ea4db 0x7a071c0e313dd 0x20b4367866907c6) (w 0x257c87e89288cd3 0x43f64e389a313de 0x19ca071c0e31345 0x1efc15383e7213e)))) (q (q (q (w 0x38c81952778a0a 0x40ce8c389f881c7 0x25ac4a78bf1122d 0x42a48df518793a6) (w 0x42bc8aa8f46a51f 0x1bca7a3c3cd0202 0x94473850af8cf2 0x1c348549038a2ab)) (q (w 0x28dc4c7506fa0de 0x182487888e2a153 0x1f2c7da8a390926 0x1824528529994f2) (w 0x3c04948529b805e 0xa0c39b825d11c6 0x4a6494d8f47251e 0x11c2780c7cb14f2))) (q (q (w 0x3c048194f4789c2 0x20b436783e29e03 0x1c948788704a51f 0x3c0453c91bf044a) (w 0xedc0204f01a01e 0x40cc8c08448a533 0x1f2c53c86690752 0x45b2224cf010f9e)) (q (w 0x29e44da895f14e2 0x3c041d284490042 0x46fc39291c294e3 0x112453880e31fba) (w 0x427a071cf0114f2 0x140433685e320de 0x3bfc1d483a70082 0x20c43e580e30b5e))))) (q (q (q (q (w 0x19d2071cf0114f2 0x4a0c020817109ba 0x157c0a683a5074e 0x112476a8d268893) (w 0x157c0a68f011062 0x29e4071859b1e0a 0x242a071c7d924be 0x1fd2224c53700d2)) (q (w 0x40e42ec898f0bc6 0xeac534877709c6 0x29e440e8811010a 0x38c61b8efd0f96) (w 0x216071808508d2 0x38e35184e50d49 0x1fd627184e10d41 0x29c63528ebd0d41))) (q (q (w 0x271c4fc8fff1a89 0x1cf44fc4a79936a 0x1e0482d473d93e2 0x1a8414087809a4f) (w 0xe144fc4ebd8d4a 0x3f7689c89449e03 0xfc01e91470bb1 0x41be3fa85d8a067)) (q (w 0x3b7489cc43d1465 0x27428b6c085001e 0x1aa28c0d0070aa6 0xa0c3c051c384fe) (w 0x2adc53d86a28f03 0x1f3c92b4a7b94e2 0x495e3e5808514f6 0x189c815812f24e9)))) (q (q (q (w 0x176c25b8495238a 0x28fa93ac7cb0bc2 0xd5c0078e77238a 0x49d63e592750206) (w 0x37bc1ff91c31a4d 0x12dc77d8c090932 0x1e043e585e10bb6 0x2143e7925724ea)) (q (w 0x1aa469a83849a4f 0x349c0808103156e 0x21493a89f90f02 0x1f3c5364781a312) (w 0x349e7ee82de94db 0x470e53d83a914d9 0x36ca92bc7cb010a 0x29b402081cf22de))) (q (q (w 0x1e043e580850f9e 0x45be04292570d92 0x6ac0178efb166d 0x2143e78a6d039e) (w 0x1b243c0916f001a 0x46243e5808524ae 0x29b68b58b6c8f03 0x2fdc24991c50bb1)) (q (w 0x3bec6048dee966f 0x2cdc8b6810314be 0x1f3c01f803d079a 0x2db604287810f96) (w 0x45b259bcb370109 0x1e043e585e10206 0x1fd4270905a9bdf 0x2db41d28def09c6))))))) (q (q (q (q (q (q (w 0x2db63c0803f010a 0x2cea6f7c22106b1 0x3a5a59dc4e309c2 0x17642f08efb06ae) (w 0x1dcc53b4e978f9e 0x38c3648e96a0b7 0x2141e681d11676 0x2db43c0803f007a)) (q (w 0x110482f516b8f96 0x2143fa85e11e02 0x1a7434d84e6a2db 0x1a6e04286c91d2e) (w 0x1a6c270855d0709 0x2cdc8b687e113f2 0x1f2c5b687811dc6 0x416a1c2d16b074a))) (q (q (w 0x4c4738469b8926 0x4c677d86270462 0x1f2c04286c12385 0x10f4513469d870a) (w 0x1da43fa86a10bc2 0x2141c286c10d3a 0x27ac2b489d08f03 0x1adc2dc4b37937e)) (q (w 0xf841ed87e706b2 0x1f3c41787bf07ce 0x3e6401083cd0176 0x1a840e381d1031e) (w 0x1da456e80e315d2 0x34584869d007a 0xe1436087810012 0x29b452f4385810a)))) (q (q (q (w 0x43c452a43e18206 0x428c00791e50d3b 0xe148df802b044a 0x1043ba88e28d6f) (w 0x29ea3c0c00f092a 0x19d235bc0850d6e 0x51c04487db0b66 0xec851800f23a2)) (q (w 0x29568df802b0f9e 0x47940208e5d1b65 0x144452a878114be 0xe143e5929b237e) (w 0x1ade04286b70d8e 0x29ec080869d06b1 0xe1404291bf0056 0x36ca34ec6b7045a))) (q (q (w 0x51c02081cf04b6 0x46fc3ed87e11ec6 0x21435b869d0d8e 0x1cf485a469d870a) (w 0x1e0601d8a7a8d6f 0x3c1234ec69d0d6d 0x1c9438247e19a6a 0x1d7c8df8a55844a)) (q (w 0x4a3c403918694db 0x1ce43b583b903aa 0x1f3c3508a710d4a 0xe1453683e10fc2) (w 0x1dae042869d0d82 0x1daa3c0c6c10f01 0x3c3c0915b07fe 0x21434e8a6d07c2))))) (q (q (q (q (w 0x404777476b870a 0x2c245b6c0410f03 0x1b04536876b001a 0x1a761c280850d3a) (w 0x489c3b5d09f0bb1 0x31f2536c4930ee6 0x176472ec5e320ee 0x1a7453687d90fea)) (q (w 0x3a5e1c287cb010a 0x3972771c4411e09 0xe143e58a6d0fb2 0x3c3a536c69d010a) (w 0x3a5c53685d909b6 0x242a536c69d070a 0x39764e3895f17e2 0x6847f24e97928a))) (q (q (w 0x1edc12b876a9e0b 0x1da428287f50f7e 0x1a7453686c1105a 0x1a8a1c2c385010a) (w 0x154a34ec27704e6 0x46023b5c9cd2032 0x2c240204a6d966e 0x2cde52b8c089613)) (q (w 0x29a2604c1d30d4d 0x3f9640e8f0f9576 0x1a8280cc385010a 0x29ec82dc77b087a) (w 0x428e1c28085001e 0x1fd481c92090bb1 0xe143bd88130d36 0x1a6e8518041010a)))) (q (q (q (w 0x124c24288130261 0x297c02085e10ef6 0xe141de80090206 0x1f6c55d4131810a) (w 0xef4098869b0082 0x4c680c8385010a 0x104221877d1839 0xef48fa469b801a)) (q (w 0xefc1c281311036 0x49c3cf4131870a 0x25923cfc5e10bb2 0x1c2a60ec97f1746) (w 0x125477350198eea 0x1fd41ff8a70a147 0x7341938ec494e3 0x45ae3b99222a2b7))) (q (q (w 0x17828b6c7751ca9 0x1ddc534516f8fea 0x254452e88fea303 0x1e428c3cb9b12e6) (w 0x1ddc89551c38e76 0x451c59d800ea3a3 0x8d482e51e59dce 0x41763b38a6e846b)) (q (w 0x3bbc2f083ff0d41 0x72c35352098296 0x3bbc0168ef2a447 0x278292bcf570932) (w 0x49d64fa89a316c6 0x268c4f08fd11251 0x41248734fd193ea 0x1dec53450e793ee)))))) (q (q (q (q (q (w 0x102941c7cd1722 0x4a6e2ec81010fea 0xef494186110bb6 0x181c94d8a94a507) (w 0x455294dd283077a 0x75415287bb04ba 0x178426d84e10d4e 0x39728aac00f0206)) (q (w 0x1f544a281c721fe 0x2405d86a30a8a 0x184c7b6817722aa 0x10482d906f0082) (w 0x20444108823077e 0xef41dd929b0ece 0x44e481845458f9a 0x1a6c007505b877a))) (q (q (w 0x4043e88b910ef6 0x41be3e685db14be 0x18445c8877b16d9 0x1f341de905b20de) (w 0x71c3bd8de096db 0x416e8a3800f0d36 0x2a542ec8a5f0202 0x1b741de8b6d0c0e)) (q (w 0x1cba5b6c5450f9a 0x2db40d38d59167e 0x49241c94b3f8a8a 0x13842428fb10062) (w 0xd541ab91470082 0x17642ed8a5f01f6 0x2db689c80408727 0x251419d8b8b1cb9)))) (q (q (q (w 0x843ea853d1cbb 0x184c0bb83bb0d8a 0x20841d587cd0726 0xef42a283bf1022) (w 0x27da1c9cb3f0ece 0x44ac81845458fe2 0xe4c59fc771077a 0x260c68b89988727)) (q (w 0x28dc6db896ca0df 0x2d8c4d650ffa0de 0x44ae3f68a0d13d6 0x273c4f48b571415) (w 0x27a681c912b1356 0x1f4481c90351889 0x257281ac7d516af 0x1df472a512b9746))) (q (q (w 0x44e617f895e9cab 0x1f4441e51559252 0x1df494dc8110766 0x2aec173529d8f9a) (w 0x268c59689e0a53f 0x4a8e81c92a193e6 0x138406c81f90d51 0x28842a480410b7a)) (q (w 0xed41f283eb1fc2 0x20f49518739202a 0xe4c94e87d1253e 0x176c3e686dd0d56) (w 0x37521f5c5d91ab2 0x176c07283b321fe 0x378402045bd8fa2 0x17640a583c5039a))))) (q (q (q (q (w 0x39f44c74de18bb6 0x40e490389f6a547 0x16f494f8825254b 0x176c1f587d12072) (w 0xecc41e43eb8726 0x4a7e3be85bd9022 0x18d427a87411769 0x27ac4e889ad1412)) (q (w 0x40e495087ed141a 0xed41e880410992 0x1b740ee8811107a 0x178c4f48f6d046e) (w 0x1844303929f0d56 0x26b24f4c7cd07d6 0x1fb450689eb165a 0x27a4950c739176b))) (q (q (w 0x178c30886072072 0x41ba1f5c6ab07d6 0x3944f4c9452042 0x1f44810c5db0faa) (w 0x4aa641191f6a54f 0x3792955c7671022 0x3bbc2f0800d07fe 0x379601e814b0786)) (q (w 0x208c95385e32555 0xfac3b387d11022 0x52c53d43eb8726 0x4a9e2ec87f50bb6) (w 0x424c4fb52ab87d6 0x39541e252ad8faa 0x10427086a69cab 0x395672a83c1039a)))) (q (q (q (w 0x29ea904c03d2411 0x4aa495652af8b2a 0x18442f183931022 0x1ae44d152a9a556) (w 0x27d45da89f3255b 0x1ce43b387cd2072 0x4aac30885e32552 0x2ed430392a6976b)) (q (w 0x4a7417343eb87d6 0x20f25daca390bb6 0x1844913929f173e 0x1dc440887cd1eda) (w 0x88c0ea4bb5976a 0x52c1e187052306 0x2adc13f86c50f52 0x45742218cf90d42))) (q (q (w 0xe4c4089073176a 0x33e21c9c3eb0ee2 0x39dc0a58443156e 0xe4c3038a951472) (w 0x1dec5c8439387d6 0xef408087d10082 0x15921f5c5db0f9a 0x152422085971b16)) (q (w 0x52c1d88a210082 0x1026f0c5db1bc2 0x37843bd8699221e 0x176c6ac83eb253a) (w 0x1f3436e83930bb2 0x110429e855c87d7 0x204441e83b50082 0x18443e68393253e)))))))) (q (q (q (q (q (q (q (w 0x178c30890392542 0x495a1f5c6ab07d6 0x48d4220843f14d2 0xfac9414de1953a) (w 0xfae81a83931bc2 0x10fc92b853d0abd 0x4a0e07f8eeea06b 0x15742cb8d8b1e6d)) (q (w 0xefc02084410aca 0x3cde1c983bd0776 0x25dc4b68c0b11fd 0x43fc83787eb1596) (w 0x1f544a2859723ee 0x3940a58a210a92 0x37842ec85db1ab2 0xe4c3b388111046))) (q (q (w 0x302e1f587d11e6e 0x378655b90350d51 0x11042ca8fa923c9 0x208c6f09035807e) (w 0xfac3b38c0b1022 0x3792605c3931e6e 0x302c01d92090d8a 0x478a1f5c3eb0ece)) (q (w 0x2a7454a8591029a 0x41cc2098bb50c0e 0x104e1f58393167e 0x12340a587a921c1) (w 0x1dc42ec85db254e 0x260a605d15d20e6 0x46f488b89eb24a2 0x1b1419d8f2b1bc3)))) (q (q (q (w 0x1eec3ea83c3028e 0x40ac126800f0082 0x2f9c28787051942 0x178c3098f6d0c1e) (w 0x41cc3b887cd1816 0x45744108815167e 0xfac5c384131046 0x36b44f843938726)) (q (w 0xfae4f789f31346 0x25bc8008acb2039 0x83c12d87ba8827 0x28dc4a24b3f854a) (w 0x3fbc87e4c0b931e 0x6163a781849bcb 0x1f4441e877f1021 0x1d3e01f83930f9a))) (q (q (w 0x1dfe3dd870d21fd 0x1f541de8275128a 0xfc68685db01ca 0x1f3403887d10bb2) (w 0xecc3a7876f0726 0x1042718b908e9f 0x1d3c2ec85db0202 0x104a795c7d10f9a)) (q (w 0x1f442ed80e50faa 0x4052209c3931e56 0x1046c584e30fa2 0x38642b285970292) (w 0x3a542ed87cd0826 0x104e3a783930bb2 0x3112795c6b31345 0x67412f870d1816))))) (q (q (q (q (w 0x45940188de5054a 0xd541ab8041090a 0x3ec52f83930776 0x17643a785db0202) (w 0x40841d584130faa 0xf4c4b6425f8fa2 0x302e87f8acb0fd6 0x208c2ed814b23e9)) (q (w 0x97e209874f04be 0x422456591e71815 0x1cd43dd8285188a 0x176c07287d5128a) (w 0xec41dd8ef30056 0x362c7c1848509b6 0x15942cb81490082 0x1f44038825f1c32))) (q (q (w 0x176c74a874f0826 0x97e1c987cd0bb2 0x18442f187d50f45 0x954738441384be) (w 0x178426d87bb049a 0x95608183e1194a 0x40fa209c3ab0825 0x104c2f1896f2132)) (q (w 0x1d3e12f86110726 0x2d9434987510309 0x260c33c86b30846 0x26b45048999129a) (w 0x445c50089eb13a2 0x148c3da8692830b 0x48845d287c90992 0x253421186b30cf2)))) (q (q (q (w 0x28044e889ad1412 0x1c343f647519046 0x2e6c3a88d830f47 0x61441182a70762) (w 0x183c7b685e30e9e 0x184420983930166 0x13a45a3418584be 0x6163ea81848827)) (q (w 0x1d3e15281a3041d 0x3bac12f861113ed 0xeac3a8c25f0bc6 0x108409d8a2c8f6b) (w 0x291432f8a4704ca 0x2d8c6988dff16ce 0x4ee35984f50e76 0x2c6c09d8f391419))) (q (q (w 0x25344c18915061a 0x28044f589ad1412 0x4ec79c90928277 0x1ed491e85670b2e) (w 0x18442f183930ea2 0x61412f8f6d046e 0x1154062413b8faa 0x13d48e140c58836)) (q (w 0x27ac4d68a09141a 0x286c81c87ed1402 0x4ee09d8d06830b 0x97e018848514d1) (w 0x26444fe9135128d 0x1c5474790e884cb 0x2c3c1b991350566 0x44a47fa901d146e)))))) (q (q (q (q (q (w 0x14b42e0825f046e 0x311407d864d0726 0x181c54a85d90776 0x152212fc7cd0276) (w 0x1c0222ac6071ab2 0xb3402e84550b52 0x25244c983730566 0x31141c9912904be)) (q (w 0x181c2ec83bb143e 0x46a212fc7cd0276 0x181c80486730b52 0x451a380c821152a) (w 0x142c2828499077a 0x40430385d90e02 0x1f5412f4751952a 0x288212fc13b0ea2))) (q (q (w 0x2a5422a87b58296 0x441a22ac6070bb2 0x1c5438b8ff5060e 0x19e488a92131e7a) (w 0x9964b7903f04ca 0x36dc88a8719220d 0x25244c98f891ace 0x9944b7903f140a)) (q (w 0x14b42e084550b52 0x176423e864d0726 0x4ec3e8825f0c0e 0x1dbc0a5914684bf) (w 0x142c28284991022 0x2a5412f88210e02 0x1f5409d86070bb2 0x259c1b183c884bf)))) (q (q (q (w 0x20843a88fa31302 0x273c4cb8dad1416 0x26ac50389ff1422 0x1f441c987cd04be) (w 0x97e09d8a9501ca 0xd9c12487150c05 0xbdc1b48e311b6e 0x9964b79093203a)) (q (w 0x115635686b31351 0x424a132c265207d 0x36dc1248719220e 0x252417b83691c62) (w 0x25bc8948265140a 0x17041d587d5207e 0x19341c987cd0a5a 0x4ec12f83b10fa2))) (q (q (w 0x1a0e2d4868284cb 0x2e7a380c8251021 0x9941d987010eda 0x282a132c13b04be) (w 0x27fc4e78dad1e72 0x97c13289ab140e 0x3a5491a83930f9a 0xe4c09d86070bb2)) (q (w 0x1c1c12687ba8277 0x1de43e88f9684bf 0x9961d987cd0276 0x2e42380c8611ae5) (w 0x40c23a8c7d10f9a 0x99409d87510eee 0x1f443e68f968ea3 0x259e132813b149a))))) (q (q (q (q (w 0x311488b85e31e69 0x2fca4b3c75112ce 0x1e7c30784470a2e 0x4ec1c98a390926) (w 0x259c1328b9e888f 0x304a223c751088e 0x106c0ed820d1dee 0x178c8358f590012)) (q (w 0x10451c8aa30926 0xed41f483e508aa 0x1f3480a881113de 0x1f4405982650276) (w 0x165c00f856712ce 0x111c1c98751247a 0x176c222910e8a2f 0x1ddc020853d1cee))) (q (q (w 0x1d44223923d0a2e 0x996132813b0726 0x111e04a830105c1 0x40c2132c7d504c9) (w 0x14f61de8517a3a2 0x20544fb47518276 0x259e09d82650f3f 0x343439282a50f75)) (q (w 0x39ea4b7c5e12306 0x208c020902b0e1a 0x259c3a887611022 0x42224c0c13b04ca) (w 0x28e42f18f231046 0x4ec13287511302 0x1dc06c496792ce 0x84007833b1bc2)))) (q (q (q (w 0x25bc2f187251942 0xf0c0a685db2306 0x41cc1da81470296 0x1d444b3803d102a) (w 0x1d841c987cd00e2 0x4312132c13b04ca 0x176c24680f517ce 0x9921c9ce770bb2)) (q (w 0x39ec4fb42658faa 0x204441290e10e1a 0x4ec73b848d1472 0x181c2ec8a950ea2) (w 0x28e45e782650fa2 0x1f5413286070276 0x3948f98c448277 0x99454a813b077e))) (q (q (w 0x397a09dcd070faa 0x10cc20042658dae 0x12b425386568daf 0x2e442718a668ea3) (w 0x17642ed81010fa2 0x184490649678f9a 0xccc603496f92ce 0x25be4b78b569303)) (q (w 0x26b627083ff1ddd 0x28245068c151401 0x25be3ea896e940f 0x138433780d308e5) (w 0x40453340d38a02 0x2a543ea8d1f01a6 0x181c2d285d90a92 0x4a92069c13b12de))))))) (q (q (q (q (q (q (w 0x15240698a21076a 0x4ec3e88a950b4a 0x3f9a069c96f0c0e 0x4840b9801b0fea) (w 0x19b43378479104a 0x69c01e850109c2 0x176439780d31726 0x181c2d28a950fa2)) (q (w 0x461a069c13b12de 0x4861fe8a1d1b6e 0x238c39b849521c9 0x27da4b7c02d0056) (w 0x1de494d4a1da03e 0x2cc2258470949b 0x29a47798bb50abe 0x28e42d5854900fe))) (q (q (w 0x176476f80d31cee 0x271a238c13b0bb6 0x2e6c485895f088e 0x88c0c881c513ea) (w 0x10407a8031033a 0x2ed42258265001e 0x123473b8a3912ce 0x34c52685d91dbe)) (q (w 0x347c2a485930f9a 0x67609d85db08e2 0x29340ce80ff20d9 0x6762ed80d30f9a) (w 0x99601d83bd0209 0x16f20cec7d50339 0x34c30887cd0ef2 0x11c628b80d2888f)))) (q (q (q (w 0x145e01e84931dcd 0x25344b4830d11e1 0x436a2dec9d1122a 0x184422384710bc6) (w 0x145a0cec7d5033a 0x29343ff4447a3a2 0x34c3e684470a82 0x42ec2ed4447833a)) (q (w 0x111c2a08a4d1472 0x6760ce80d30f9a 0xec3bc896f04c9 0x1f443038a3905ce) (w 0x996069819d152a 0xecc1e090d913e9 0x99452f80ff0082 0x1f343e88a951472))) (q (q (w 0x34e069819d0c0e 0x37207fcfdd21cd 0xcea0ced0e30676 0x99606e8e330036) (w 0x3a5a223c6c300e1 0x15242d584718b26 0x176c1e083bd1442 0x447a2a0c03b0276)) (q (w 0x178c1d986118fa2 0x6722a0c541077a 0x16020cec1770b56 0x3d1a2c0c13b0b26) (w 0x40402087ff8a06 0x27d2478c5d90bb6 0x2ec06e40ff81fe 0x3fc7e0833b00ba))))) (q (q (q (q (w 0x104281847b0036 0x184c3e885ab02ee 0x15042d588f10776 0x34c09d87cd088e) (w 0x40c3ff85e08677 0xefc19d43e187c2 0x34c22385ab07c2 0x16f219dc7cd0276)) (q (w 0x2c3c4cb43e19dd6 0x3a5a1f0c3e11422 0x23c42c9833b0776 0x34c3e684470a82) (w 0x41242a345bd8276 0x7423a84370a8a 0x25140d683e08a8b 0xa943dd825b0412))) (q (q (w 0x111c02085030a8a 0xefc19e8f6d0bc6 0xcec2c085410fa2 0x4ec06985bd0776) (w 0x1db4818425b8f9a 0xeac2a080d304b6 0x16ac3da854884b7 0x347c23885488677)) (q (w 0x4ec2ed825b0676 0xaac0fa82ec867b 0x13843dd84750402 0xac6cf84990a06) (w 0xa943bf41f5805a 0x13840188475003a 0x7d40208503090a 0x15041e18945228e)))) (q (q (q (w 0x164c71380e50fa2 0x176419d8d1f0a92 0x34c3e6844704b6 0x7d619e85db0276) (w 0x176c0fa876d05cd 0x17820fac0d30a82 0x96c3084201935a 0x34a0fac1f50bc6)) (q (w 0x3fa0fac1f51e72 0x3f8474b819d00ba 0x2e4c08080fb1f82 0x1f343e885d90bb6) (w 0x3fe1dd813b03ea 0x3f8405d83a304a9 0x4ec1de80411f82 0x9561dd80d30fa2))) (q (q (w 0x9540ce85811d2d 0x184c7b68543077e 0x34c22383bb01fe 0x4ec0fa84110f9a) (w 0x3fc3e889e881ff 0x18420cec5db01ca 0x3fe0ce85e301fe 0x2bc43db82a70e69)) (q (w 0x208c8698b930a06 0x2bc483f8040833b 0x6742ec8f6d054e 0x104407f83b31046) (w 0x34c22387d103ea 0x10207fc7cd0276 0x1f5407f419d8a06 0x1ec4138870481ff)))))) (q (q (q (q (q (w 0x2f9c86f912c83eb 0x4ec2d5854900fe 0x2f9c877407f81a6 0x96e15387b884ab) (w 0x438438681211289 0x1f3403f85490b26 0xfc09d91bb0fa2 0x34c3b083c10766)) (q (w 0xec2ed8a211cee 0x29ea03fc0ff077a 0xff2090c03b007e 0x442c0d5801b203e) (w 0x9fc4a2800f05f6 0xac07c870d0f5e 0x14fc12a90e11022 0xef401d803f2376))) (q (q (w 0xf0422381210766 0x176c07f8e770ec2 0x1fc3e680d30fa2 0x1c3450e41218276) (w 0x117c13a89450f76 0x1fc09085930aba 0x1f3409d84470fa2 0x3fc1de80d30ec2)) (q (w 0x2da44a8407f8faa 0x2e6c1708969126e 0x1fc30982548243 0x4ec06980ff2376) (w 0x1d841c9804080ff 0x3fc51c807f01a6 0x140c249825e8357 0x3db43098be70082)))) (q (q (q (w 0x111c03f81ab0ec2 0x3fc3e6813b01a6 0x16ac03b826484ab 0x51c1e18eed1bc2) (w 0x1f4429e8255001e 0x178c03f87cd0276 0x184c5f38ca12382 0x3db406980ff0ec2)) (q (w 0x1ec78b40778356 0x1dc12a800f218a 0x32848e0813b2376 0x3fc3b0861317ce) (w 0x1de0d58f6d01a6 0x2f9c03b882304b5 0x111c0d586131eda 0x3fc3b0813b0f9a))) (q (q (w 0x20848d1407781a6 0x1de09d80d300ee 0x11544d286b913f9 0x26a4228876a80f7) (w 0x285c83e89e124ea 0x34e365922280ff 0x26d207fc73f1b29 0x44ac4bb413b80ee)) (q (w 0x9563e38f508357 0x1b42158d4b0a71 0x28b4432886f1182 0x26404d8b4b1a8a) (w 0x14e212dc5190aae 0x22dc049806d220a 0xb044208d9b10da 0x1cec28c87c90586))))) (q (q (q (q (w 0x72c7a14093884a 0x9960d68e3a84bf 0x292217dcf2b13dd 0xad4784433b86ea) (w 0xd2219ec94712f6 0xe4e3e38525042e 0x2e8a1d1d21712fd 0x39f44b843e185fa)) (q (w 0x1d14291921e87fb 0x26c6cd8d750aa6 0x2e8c17081bb0132 0x26244ab82fd0576) (w 0x19f415e8ed88823 0x155c04c809b1b36 0x25ec4b989510aa6 0x487c4af4447a026))) (q (q (w 0x2a92228c427084a 0x4da22ac969229a 0xd2c5d1818319e2 0xaec0d88d110692) (w 0x25c44ab836305fa 0x4de4d78989137e 0x19f46a290f50475 0x45b20c1c5190f92)) (q (w 0xffc773445f8d92 0x3d7c3fd90c688e3 0x420478e89788a4b 0x1df46a2841b19f2) (w 0x1dc2a58a1712be 0x4ec1e0827f077a 0x2c23886a88a7b 0x7ac64084068a7f)))) (q (q (q (w 0x5c4bc8ba30382 0x28b4432889b10a6 0x26404a81150072 0xd7c52341eb85fa) (w 0x3e440f5895e8a83 0x1a6c20d86ab089a 0x3c3548a7b02f6 0xf0434282610076)) (q (w 0xfc2a5877d04fe 0x291c1af83d282f7 0x5f458c41eb8522 0x17d429b840700da) (w 0x9e42d8873004e 0xd7c1e98239068d 0x24ec0138b148473 0x25e415d8ba30472))) (q (q (w 0x216c430888501de 0x18d428c82fd022a 0x4540f540278c62 0x10c013895e868f) (w 0xf0413085c102f6 0x14f44fa86310c6a 0x14fc09d8a1713c2 0x1df413f803b077a)) (q (w 0xecc4c780770a96 0x954530855682f7 0x3eea12ac425084e 0x465490f453d9dbe) (w 0x1516698927a8a87 0x41e432782451901 0x213451688bd220a 0x114422345478c6a))))))))) (q (q (q (q (q (q (q (q (w 0x497c1e085190aa6 0x152c50b817b0276 0x9a223c26100ee 0x1146318921f0006) (w 0x27bc223897912be 0xef492f83c113c2 0x152c50b817b0276 0x5ee2e0826100ee)) (q (w 0x28b40e084ed01fd 0x19fc3408843112e 0xb843e480990136 0x3fe17e82bb05be) (w 0x151c2ab8e390125 0x3e045b38a87232a 0x1ab433c873b159e 0x1dbc53140938a32))) (q (q (w 0x160615d8f08888f 0xecc4c745bd92c2 0x18d46e9417b82f6 0x156416e86928c23) (w 0x278c35689e68c27 0x1a6e17e8e488c9f 0x1dae4af82fd131d 0x1dbe5048679241d)) (q (w 0x3d723bfc13d0471 0x5ec4e347af8862 0x2514060890a82f7 0x1b8c7e847b1931e) (w 0xaec33583510662 0x13d422d895f0022 0x1b8e4bc898f01ca 0x4449483310cd5)))) (q (q (q (w 0x13d4371845b1c02 0x263c07290ab1346 0x27cc4f089f1255a 0x106c21c85670b7e) (w 0x495c77785650abe 0xecc1e0827f0a7e 0xec01f80770efa 0x4482008c17b077a)) (q (w 0x2dc06780d1041a 0x106c2b2855d166a 0x9fc13a89ef16ce 0xfc059803b12f2) (w 0x11c2067d0ed1032 0x286c06744718016 0x33e1de817b0022 0x243c66187d31291))) (q (q (w 0x157c23884450b42 0xaec170808b0aca 0x25f44c9922f12c6 0xec01f80cf13ca) (w 0x5ec00890ed1032 0xa5c6b040cf877a 0x3942d082391222 0x229c2388eef088a)) (q (w 0x22c63b85650abe 0x1f2460e82e10376 0x19e415d82fd2142 0x25fc4ca8a0512ca) (w 0x33c4dd89e713fa 0x2064130803b00ee 0xef40bd801121da 0x3a008c3c1007e))))) (q (q (q (q (w 0x40aa067c03b2146 0x1de4408827b0a4a 0xfc3fb90cc82f7 0x11c63bc88110076) (w 0x44238817b019d 0xb82008c3bd088e 0x1c5438b834b1146 0xaec17e81b10fde)) (q (w 0x26e44c4895706c6 0x47fa067c9bf12e2 0xd8c65c417b80ee 0xef41d9817a888f) (w 0xaec22340118022 0x111e82589b482f7 0x1eba008c01113e9 0x1f6c95744718016))) (q (q (w 0x1df440883c10766 0x4404281310076 0x4ab44fa401180ee 0x24a229fc9f30a4b) (w 0x1b8e4f9866b9822 0x1dc819915316d9 0x1ed63fc85d88f5f 0x3c0e386a909c2)) (q (w 0x1043d7c8110f5e 0x29223fbc3bf0206 0x18d43a087ff8812 0x27c44c789a3022a) (w 0x132450f807f138e 0x8dc24c89e113ea 0x295c30a914720fa 0x1fdc2ed85e10bc6)))) (q (q (q (w 0xefc4da86dd142e 0x27cc03b801116fa 0x38a03fc7d316fa 0x38ec4a24635838e) (w 0x1a9c0d6895f131e 0x1fde3fb85e1135a 0x3ec30b87f50bb9 0x1fdc0108e5c9147)) (q (w 0x10445181770b6e 0x1fc03b8011077e 0x18442a2407f8fa6 0x25142648519247e) (w 0x1044e389f11346 0x26d44c78a1713c2 0x1fc4af8011077e 0x27cc4fa852500ee))) (q (q (w 0x4457387d316fa 0x1b2c574407f877e 0x6bc65745458022 0x37b43a08c5705be) (w 0x3f744a284c9022a 0x257c4f8898f1252 0x287c4f08041138e 0x1dc50b8011136a)) (q (w 0x1fde1df807f0a8a 0x22cc3cc871306fd 0xf5c12d80390ca6 0xbf43a08fc91b86) (w 0x40f426485190c22 0x27c44f0898f1252 0xb1402089c712be 0x1a143f48a170fee)))))) (q (q (q (q (q (w 0x444da844d0682 0x1fc2a2866b00ee 0x2df44f989f5077e 0x37b40d98c2484b7) (w 0x48fc62b8d951c76 0x263c4948fdd128a 0x271c4fa895f13c2 0xefc03f854504b6)) (q (w 0x1c4438988b086ff 0xbf408a8b491f92 0x257c4f8898f1252 0xdfc16289f5138e) (w 0xd043f48a170cd6 0x1fc2a28077136a 0x2df44f9825b077e 0xeec1df801115ce))) (q (q (w 0x25dc78e895c80ff 0x220c1a8425b938a 0x26410a81b90cfe 0xb8416f80ff1db2) (w 0x278428c81150576 0x17044e3897912be 0x6e603b8685142e 0x6e41bfc2fd12bd)) (q (w 0x1fc4da89f1131e 0x18c46a241b980ee 0x27cc0dc89f48a8b 0x1a0451741b996fa) (w 0xb34023828b0cfe 0x327468b8f451876 0xa2e4a282b506ba 0xa2a389c1cd1f7d)))) (q (q (q (w 0x27c44e384c90a32 0x25e44da87d313c2 0x445cb807700fe 0xc1c925407f8372) (w 0x27cc4fa898f00fe 0x2aec5cf407f96fa 0x1fe008807f1032 0x3b620dcc2b31db1)) (q (w 0x36fc148428b8dc2 0x40c23fbc7930f22 0x151c12a48838022 0x29148ca8b67037a) (w 0x27bc567895f0e76 0x26d444184c913c2 0x1dc50b898f00ee 0x1e1c03f8a1b00fe))) (q (q (w 0x18c42084255938e 0x288c39d8543006e 0x26dc4b8898912ae 0x96a01bc7871366) (w 0x25ea12dc9e30cf2 0x8ea208c5190b7a 0x2b3c0de8a610a8e 0x19e45439195148a)) (q (w 0x24a2a3c73b0a32 0x211c4648b1f042a 0x25443e482c30582 0x4654543854712a6) (w 0x96c208873b0cf2 0x26461c40938a32 0x854170811506a2 0x19fc34080ff0066))))) (q (q (q (q (w 0x258415d82fd1db2 0x1ab4327897b1322 0x1e1c01b85190126 0x285c2e08255138e) (w 0x151201bc07f00ee 0xdc4f84093884e 0x3fe5328a68806f 0x6f414b8393114d)) (q (w 0x30ec1ae8dfb1e8a 0x3fc4b88ba31176 0xbf43e9893f0566 0x405c4c489bb12ae) (w 0x48c212ac077136e 0xe4e4fe8297877e 0x104639c8a6313e5 0x1f4c4a282b316e9))) (q (q (w 0x10460498411232a 0x1a5c16f84251c7d 0x104407f8a1a8a8b 0x1dc50b825513c2) (w 0x4403f80370726 0x3fc3e98a1e81ff 0x3fc14b896481ff 0xcf207fc0370022)) (q (w 0x3b6214bc5190fa6 0xa5c33c87d31736 0xdc03f80ff04aa 0xde4fa89f1138e) (w 0xda07fc24f0461 0x3f240df424f8776 0x232c58f82150686 0x6fe4218007112e)))) (q (q (q (w 0xb0c1608a45232a 0x263428c86790f92 0x26cc4bb89e514d6 0xb040df42558d5a) (w 0x46544bc87c90586 0x146433c873b148a 0x170416d84c90d5a 0x445cb813b13e2)) (q (w 0xdc03f824f13de 0x43dc2fa8b14837f 0x2c7c88282132232 0x1c42088c9117a) (w 0x1f2416182c1108e 0x19e439d8acf232a 0x14640df899312da 0x2e5c26482550276))) (q (q (w 0x442e089ef0d5a 0xdc16d8077142e 0x6fe4e3807f049e 0x27ca109c011172d) (w 0xdc0df821314ca 0x96c4d9403793ea 0x26d42a3895e837f 0x497c4f789f1037e)) (q (w 0xec43c38a1b0756 0x1dc50b807f006e 0x3fbc1d141bf938e 0x93c1da9230849f) (w 0xdc1d883ab037e 0xde03b801100fe 0xf5a03fcd150f21 0xa2c13382bf036a))))))) (q (q (q (q (q (q (w 0x98c6b041b585fa 0x6fe70786f900da 0x1a04127cda105c1 0x6d40df87c50cfe) (w 0x292446588730942 0x1324014884b10b2 0x29a41ba871505fa 0x43cc3f68b0f12be)) (q (w 0x3acc74587f11b8a 0x17044f089f70bee 0xdc4f8898f0276 0x47fc4e38077142e) (w 0x6d61dd8077006e 0x6fe1e18e550bb1 0x24a212ac03713ed 0x46d212dc98f061e))) (q (q (w 0x27d40da825500ee 0x93e1278858836b 0xdc79c903920a5 0xde12a813b036a) (w 0x28020dacfdd0f91 0x300c76042558ede 0x17843fd92708517 0x204402084930bb2)) (q (w 0xdc8c08011077e 0x1ddc8ae8b90852f 0xa5e14b803714d2 0x93c44280ef0471) (w 0xaec17080991092 0x1a342288d448473 0x24c5d18543037a 0x27bc4f0897905fa)))) (q (q (q (w 0x2baa19eca1b0587 0xbe46e2853906be 0x1b2c06d892700ba 0x1aa4221846508ce) (w 0x6ac49d81ad1212 0xbf428c897713ce 0x24bc32987968357 0x2f2c0d98bdd07ae)) (q (w 0x110c6a286cb004e 0x6b404c86a90836 0x25e415d82df05c2 0x1fa42e086ab0356) (w 0x9e17e8115102a 0x38ec5d187d31271 0xbf401386a3035a 0x285c4af9103131e))) (q (q (w 0x51c776907300ee 0x440c0088297078a 0xcf2013c0370276 0x285c14b8037102a) (w 0x440c4c785c100ee 0x9e09d802712be 0x17044af82c3131d 0x1dc50b82970276)) (q (w 0x205401387711436 0x271c1098e4d006e 0x24fc6618904804f 0x20420d5c9b31312) (w 0x84e3bb84931a7e 0x752013c037004e 0x1c1467c82c3831e 0x1b0c36287a90886))))) (q (q (q (q (w 0xf8422a42f98ee2 0x1a8c4c781ad12f2 0xed4839883d05f2 0x443b880411022) (w 0x1dc0138297006e 0x26241b1869a85f3 0x26fc09b897112ae 0x1dfc66541379366)) (q (w 0x6ec51680991102 0xb7c08a82e1037a 0x115404986110576 0x4dc4bc837f0a32) (w 0x3ccc09189e1131e 0x170417c8e4d142e 0x9c14b80370dbe 0x24e0088b9700ee))) (q (q (w 0x48e6b491991cc1 0x27842fb8ecd0fd9 0x208c4fb84930276 0x24c2ca87771022) (w 0x4de01b8297004e 0x145c2f080f91831 0x20f417cc4930eee 0x1ddc40881370762)) (q (w 0xa5c01b80270126 0x1ec44f0402793ea 0x52c1008564806f 0x39ac8a84093829a) (w 0x14944f08c530f22 0x10209bc9f32072 0x9c00880938126 0x2e1c3fc8f34852f)))) (q (q (q (w 0xcf600882970082 0x13c44a28b9d131d 0x36ea1a1cb9b12f2 0x1f4c1a1435f8156) (w 0xd8e28e82de8687 0xf0c1da80770685 0x5342b2844506be 0xa5c8189073067a)) (q (w 0xa5e01380110082 0xed40a591f90bb5 0x440208297077e 0x1dc2df923c852f) (w 0x16843d78d42867b 0x1dec532803d014e 0xd0e220855d0aca 0xd0c05b87f914bd))) (q (q (w 0x206401e80110b2a 0xa5c22085651576 0x1dec2b28fc7004e 0xd0e14b80270882) (w 0x27c44f78b6713e5 0x492a1bfca650836 0xdfc2b2808b23ba 0x29941a18a1b12be)) (q (w 0xeec1bfc297004e 0x355c01b81aa8727 0x22c05685670fa6 0x1ed427085650aba) (w 0xdfc1d8839321da 0xa5c0138a650686 0xde14b821300ee 0x39c20d5c03d2069)))))) (q (q (q (q (q (w 0x3bec1189163166e 0x4403b800f14be 0xb641aa8d908427 0x1f5c06880cb21aa) (w 0x3ec40c580b70d42 0x15745c882130012 0x2aec5b683ab0aca 0xf400884410ef6)) (q (w 0x9c01b8edd052e 0x3cac349423180ee 0x67c0c881ad13de 0x13143dd82ab0fae) (w 0x3ec1ab82130c4e 0x17841d580711df6 0x10ec26e8b910bb2 0x106c21a84e509c2))) (q (q (w 0xdc14b80270022 0x1c61188fef00ee 0xe2c16c8c0f1e09 0x1ce43b681368463) (w 0x12142ec84bd09ce 0x34406589b50462 0x84c00480b71eba 0xf400887d71466)) (q (w 0x1dc01b8edd052e 0x9c038855d0aca 0x2f9c51f40718756 0x3ec0818357001e) (w 0x124c551927314ee 0xa5c03b80710eee 0x612038c3bb006e 0x138422085d90bc6)))) (q (q (q (w 0xdc14b8027086a 0x1a840e386dc816f 0x16fc05386a9001e 0x4de2ae856500ee) (w 0x48447e90931299 0xb6458b81a48243 0x176c2f18efb0242 0x3d746c58f550012)) (q (w 0xdc01e81370b42 0x22c1ef83e500ee 0x3d64247855d0aca 0x20442ca8823016e) (w 0xa5c01380711eb6 0x3b2460a911a8243 0x4844f78a0720ee 0x40e405b8f5908fa))) (q (q (w 0x16544118077006e 0xa5c0388f5b1022 0x493c38140b7804e 0x2dc2498a391df6) (w 0x1654411803700ee 0xa5c0388f5b1022 0x7bc0eb40b7804e 0x3aac18d82d901b2)) (q (w 0x288407c87d702ee 0x3d5c0048efb0742 0xcf477385d90bc2 0xf403b843509c2) (w 0x47f2090c3b10356 0x7f416c8137a36a 0x4940828d9f0f76 0x41600e80e51442))))) (q (q (q (q (w 0x1eec0fe82d91bc1 0xe843138735025e 0x4142ed85e31df6 0x136c19e8475003a) (w 0x3ea405682e9090a 0x3b7409085651eb2 0x6ac0598077007a 0xec401b901505f2)) (q (w 0x9c14b8f5b016e 0x1f2c013c9f500e2 0x3bf46db89f6806f 0x25e481c8037004e) (w 0x9c09880371036 0xac411a407180ee 0x21436481be816f 0x2da082c0770262))) (q (q (w 0xc408287cf073a 0x104007848501f2 0x1dc09885db0bb2 0x207c8fb40b78e5e) (w 0x1dc01380370262 0x2dc59d8ec281f3 0x2db407c85e30bb2 0x206c01b80851dba)) (q (w 0x4440f83c5101e 0x2de03b80270262 0x2140088abb0081 0x2de05b802700ee) (w 0x2dc1da81312549 0x1b248ad40b7806e 0x4165e480dc81f3 0x1c44088767016d)))) (q (q (q (w 0x1c603b8027010a 0x21455d881f0b29 0x1a8205bc0770262 0x41cc05b84430fb6) (w 0x1c43b888110262 0x2de03b8027010a 0x124c5fb91df22d5 0x33243824121972e)) (q (w 0x176c092cefb238a 0x369405b86c70d46 0x207c01b905d0242 0x21403887711022) (w 0x1dc01381310022 0x4943f286a2816f 0x3bb405b85db0abe 0x4c400881211b4a))) (q (q (w 0x204440f905d006e 0x1dc04280710ee2 0x15b44e34011804e 0x4a9201bc9b5004f) (w 0x205c4128821077a 0x205c4fb40718022 0x19f412740b78022 0x1572092ced90cf6)) (q (w 0x5de00885652452 0x25920c2d21b17a1 0x6ae4bf899502f6 0x442ed820122b1) (w 0x1c6038908e837f 0x7be00882831b81 0x8620fecad305bd 0x1f2471f88a11192)))))))) (q (q (q (q (q (q (w 0x1a4421284270a32 0x182c79a42138cf2 0x138c2ec42198022 0x443058dc10463) (w 0x27dc10c80710082 0xa5e0389030846b 0xb92158c56d1369 0xf5a17cc55915aa)) (q (w 0x254148815f82be 0x22244af82f90136 0x13243268d67148e 0x14643bd80110776) (w 0x2dbc2ff8bd11b7a 0x44412898f0276 0x4441089f3046a 0xd5c2ee413b852e))) (q (q (w 0x67c365819120b6 0x297c8b28635038e 0x287c5128071007a 0xa5c1dd88250276) (w 0x1fa483b413b8022 0x4ec19ec5e305f3 0x271c11a80111042 0x1dc158413b93e2)) (q (w 0x1fa09dc13b138e 0x288c387873b159e 0xac64db89bb1312 0x286c39d821316cd) (w 0x359c1a085c113de 0x2094264813b0562 0x1dc008864d1042 0x1fa109c297046a)))) (q (q (q (w 0x258422686ad0e76 0x1c3c1dd82132202 0x208414b84c90276 0x1fe008864d046a) (w 0x84e008882113e5 0x84a1a1c1410c95 0x8f4628407f80fe 0x42bc30085ff0902)) (q (w 0x10945b78bd1182a 0x19e4356873b0d1e 0x1fc4ca89910e1e 0x1dc32685c10562) (w 0x132400888251042 0x271c11a813b052e 0x1f14212861280ff 0x146442c81251c7e))) (q (q (w 0x375a09dce8b0ada 0xd0c8b942138e32 0x1fc4f842b1a28a 0x1fc387920480ff) (w 0x4441089f3046a 0x20840c2899486ab 0x24020c2c011104a 0x6121abc91f0626)) (q (w 0x1fe11a807f06aa 0x27c20c2c7131d85 0x208417c407f80fe 0x13842ec85e3046a) (w 0x10408183bb02ee 0x4403881bf0202 0x1fa4952407f80fe 0x4441288210207))))) (q (q (q (q (w 0x11b203fc23500fe 0xefc0208b6f0bc6 0x109416e855882ef 0x15b428c8e3f0a8a) (w 0x1c5438b8858837f 0xdd42ff885885bb 0x3a2c16e87ef0fda 0xa5c79189f286ab)) (q (w 0x1c411a807f02ee 0xbf4109813a82ef 0x5dc4f8413b8d5a 0x1d9c1e8810282ef) (w 0x8d403f81771022 0xdfe2c0897a852f 0xdfc33c81bf1aed 0x257c28c82fd06aa))) (q (q (w 0x170406788110e72 0x33e03b87e907a2 0x33c4b9817b12b1 0x1fc0388297172e) (w 0x2622067c23502ee 0x40a0bdc041076a 0x20443b38177173e 0x40e038807f046a)) (q (w 0x6fe02083b51315 0x25b44c8905512a5 0x1dc5cb817b173e 0x5dc0818071019e) (w 0x33e03880cf037e 0x17fc092876713f5 0x6c45528d111022 0x264c9178f65140a)))) (q (q (q (w 0x258c15d80771372 0x1044be83c3076a 0x1fc03880cf1396 0x1c4049823502ee) (w 0x8c42f190be80e3 0x1c411a88111e46 0x11b2049c17700fe 0x8d403f8071067a)) (q (w 0x33c3b69276819f 0x1c455d80b30126 0x27d40bb801100fe 0x1fe6b3813a80e3) (w 0x2dc3b88dcd12f1 0x2094534898f2476 0x24e038895f0022 0x8e425784b120f1))) (q (q (w 0x238426b8e79232a 0x26c04c8d9b1a8a 0x391417081bd0376 0x146417e82bb022a) (w 0x26644df89830d5a 0x25a450089d10f36 0x2ce326880321ae 0x16643318e770889)) (q (w 0x33e008855f0aca 0x435c17e8b2f1305 0x170405980cf0116 0x2084412881714d2) (w 0x20944c780770022 0x178c55241038022 0x444a09dc1490bb6 0x178c38685db219a)))))) (q (q (w 0x1043bc8aa51cfa 0x25a44a989510276 0x33c7ab84950206 0x29a403b85c10166) (w 0x444108825102e 0x34442ff8124819f 0x2832081c1b1154a 0x29a404980cf0356)) (q (w 0x205c412882100e2 0x289a049cec30022 0x29dc8df85e12382 0x33e24987770022) (w 0x33c01e81210789 0x33c4bc4121807e 0x92c0710126 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(8,17114595547),(10,213307940339721),(19,117655865073749),(20,224855228514332),(27,117661972242521),(28,222656339492894),(41,3357690259822614855699),(42,106663500767381),(43,116558635663509),(47,270246767524782099),(50,4611938249146934468633),(56,140204377456859),(59,17114554581),(61,1080990367828877417),(63,309521583996816490511754338359),(65,878300893853974677),(66,136904634491092),(73,9482775008145829380217),(88,968380583385489559),(89,23295492565565572230438865016696537121830183247962),(91,141304358723708),(96,3579051192005664382998),(97,4464440851152175808532),(98,532340816249446381798633504793),(103,1148547112294277307),(105,8781690621113876734121),(113,127558852665510),(124,136904701305001),(126,873801142920011931),(127,1053937981793280162),(129,2535556242401824407207165934624818),(130,534854176828936409132056125590),(134,1270046982970499095),(138,3247018816874069032989),(144,631425591217675290137868230848),(145,1747465382480486459),(146,9482775008145828683834),(148,1144050660432199899),(152,136903896236219),(155,76170591731935346488147994),(158,1270064574820999191),(161,113262651203758),(175,713082479246378746993755521048),(186,123156108107928),(192,1315105519970877477),(193,2454426606102948689394905628688430),(194,1148544912062865577),(203,22972025781609006702493714),(206,1085482422651699358),(211,129758010237125),(216,68723839270941),(218,100067638526034),(220,441400597942820917),(225,58337459986447837324140680),(231,8523323606392395554974),(235,126455112851618),(240,1080933733517140009),(241,1144037462735388731),(243,6166129849513340479509106300059656),(245,7971266772260842652904284846538780),(247,140204712878255),(250,9482711952254561558703),(254,8781695141196648079410),(255,1080992568865448047),(256,128657558921370),(257,8265096213704387428405),(265,68727060734029),(268,140204712878239),(269,1342130966160039973),(270,8486466160788306116696),(271,7121258459103539544200),(276,1058459173606678686),(285,544987237797502998),(287,1342132618984276011),(288,1153054011597389999),(290,508967238012370989),(295,1764757822353009011388302630338588),(298,623992510446745275143246233724),(301,105564391546937),(303,1121527164602540201),(306,91813583446069),(308,414379000178581529),(309,117661368910023),(318,8707921659766498492578),(324,4685981958660092715049),(325,38552277329681633377334761016601665689),(326,562985691307679785),(328,34155032438498081972142108),(332,8302003213204337139848),(344,58156280698812752439112313420921815113),(353,819750801170038951),(366,1783494179231195164),(371,13825851547),(380,131957099831388),(381,126457259958377),(398,9445854494552153727129),(407,17047617766),(413,309508586679025420711510655004),(417,105785658228184424664121367),(419,534942657930223198881864003828335069560862),(427,7084306412612870471737),(431,118210990170265),(433,255041340828965975295919538206),(435,418867204697006109),(449,112163139592379),(450,1144051209248342203),(453,112162871140533),(455,139101912670395),(456,112163139592373),(461,923343489412317364),(463,14228742341),(483,139650863153334),(484,32989308706842),(496,544971292999606310),(497,9445854489604955381913),(501,1080992568866046039),(510,7822257225510265978945),(515,15287907014045036314686852411689238546),(518,802216580775241701820321046536),(521,8892393620595224207441),(526,32342418481323986898894866),(532,4612100397977456779293),(547,123159530381401),(548,5608224577957638324277),(556,18611301549298688783222800738016280584),(559,1121525515335098537),(564,140204444623035),(565,1117015867118518361),(568,968384433890967710),(580,8486488679886291034311),(596,29017651170518961557438492),(616,8523489359),(618,29017724957496355705962526),(619,499947942988890191),(631,1040449724778659998),(633,4685981954812272091213),(639,77380144857966262764544176),(649,594281344819634416248291901576),(654,31132976175410885589000222),(658,136352864542825),(661,14757800630218742456355),(663,26901735806749787940102194),(670,594281344819616400200514977928),(671,136355549610089),(672,14499483151245609754652),(679,3210107306630955065382),(702,954873082366664793),(714,113812339900598),(746,232760233584327519685652611106),(747,8892389092256921264297),(756,3579091738697908314141),(764,3579064713801609158685),(769,29017651170518961221894172),(770,37480242601799905119141916),(776,3579064714901120802847),(780,123709890928812),(782,139103322218668),(783,3800421137436625002521),(784,1135030266232520916),(785,391848905400533017),(794,1044962121035882659),(800,69825901322319),(802,69826572378191),(808,3579096243395906469944),(818,596758434229893701691321483425),(820,75264524615074074403963049),(821,136350717059177),(833,9445746396616023613593),(842,3837314627233580130374),(846,127558852419759),(859,17047617770),(862,70730425489613121574019180),(875,1040442578087477443),(881,136355549347945),(896,37783101264009868836454430),(911,4575283480918569091100),(915,139104127639708),(916,69521499237614443184046118),(919,138554573168874),(920,130857655681133),(926,139654084771951),(935,72846340749793457857699976),(936,436900846807654469),(941,33854018603831621241389086),(942,38085258972482823352860702),(946,8892389109849510027427),(949,105565331071033),(960,8634062628077182607519),(961,9372067512210538848468),(975,140203907702908),(976,72846082535912671397879968),(977,15905824860),(1008,9187519003930767147154),(1018,127558852665547),(1019,153825908923963983400827662629241190858780),(1023,210473383425532540429361463324),(1029,69826371051551),(1033,140204713124078),(1034,140204713058539),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1059,218257487577106),(1061,220457182003228),(1062,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,1040450275608436886),(1072,213860246470686),(1073,1013423178809458849),(1074,217708537167902),(1075,3186967),(1076,3186983),(1077,83419239239165634297397269),(1079,3219733),(1080,3252501),(1082,3186987),(1084,3252503),(1086,3350807),(1087,3186971),(1088,3219739),(1095,3219749),(1096,3252517),(1098,3219755),(1100,3252519),(1102,3219787),(1103,4685963945909508595762),(1108,8523206504556082290853),(1114,131954281685163),(1116,3252549),(1117,463906499706937385),(1119,3187015),(1120,3252551),(1122,3187019),(1123,130857655943341),(1129,1058466322244468931),(1130,1139534415615500477),(1131,83571004612693),(1132,3187039),(1134,130684215265155312346582352351713755906076),(1135,1121523865665151129),(1137,9298240007917838893258),(1138,544992183720534057),(1142,8892393622246505341086),(1143,5608193037365137547314),(1145,1071986469458288813),(1146,123159933067357),(1147,123155503849561),(1148,756688308402659385),(1165,1117015867253129305),(1169,6612318097158036910111605876342806),(1176,418867754654122013),(1181,391848905669009433),(1189,8855274923878597517424),(1216,65289410719595254227607702),(1235,8634031099576356520025),(1258,1008926177526521949),(1291,1117015867253227609),(1292,123159664599129),(1293,136355549855849),(1296,102265185853589),(1298,864791195288543289),(1299,986394983572717723),(1300,972895730301067417),(1301,9408924974860211888323),(1302,215509513912350),(1303,2877989338365145890834),(1304,31132717844420014532444178),(1306,127008090284233),(1307,68726725025845),(1309,2804202360970796040210),(1310,210472778704296257388619669522),(1312,3394597273064513642521),(1313,14351949731601798414357),(1315,216059135492124),(1316,2878034374362090684444),(1317,29017023774026831604449304),(1319,140203773485214),(1320,1058466873409495212),(1321,8744815139666842198179),(1322,1085498367852109997),(1324,23576857711881583510011934),(1325,463901551636135977),(1326,391843957598208025),(1327,120960977428627),(1332,17114448059),(1334,628949710548714133185452720198),(1335,140204444623086),(1336,1044962120767660190),(1337,132507192058014),(1338,1121523314097201315),(1340,9371954913422955184198),(1341,127558852657310),(1342,562982392772861988),(1343,9445746393866909065376),(1344,1040449725718405270),(1345,179775386009630),(1346,1040449724912836774),(1347,31435871780660690543067215),(1348,4058752127208774033481),(1349,68725987041340),(1350,8523751527),(1351,139101912703165),(1352,17114341434),(1353,75264524646595421894131848),(1354,123709756711066),(1355,129207314702490),(1356,292766414929281066),(1357,77380144655277889508679840),(1358,123709488275606),(1359,8523620443),(1360,127008023011478),(1362,68725651284027),(1363,69826572460111),(1364,572005537026818127),(1365,2251582701816766797380479774793756),(1366,1040463),(1367,139104396091548),(1368,123709488177302),(1369,572010484896227360),(1370,69826169757775),(1371,13825794206),(1372,1071984270166909129),(1374,8523620439),(1375,1071984270166646953),(1376,77380587593332631518388400),(1377,69825901371471),(1378,252231819259576340),(1379,1035941177416278213),(1380,4169401061505166286880),(1381,68723436593178),(1382,4058752127208774099017),(1384,1144046258022211637),(1385,130857454854183),(1387,3579082731499056455712),(1388,1040432681274597526),(1389,8523287544602980450359),(1390,1085495069049020623),(1391,972895730905194646),(1392,7932928714643200041113),(1393,70124486727690471777525896),(1394,70124486754715368412176520),(1396,8781695141206379839646),(1398,75263934278727468076679304),(1399,68010047216050380687458440),(1401,9445818460806728736944),(1402,118211527385238),(1403,26599061508380724706877460),(1404,26599061494869925824765972),(1405,77380144830941916288123055),(1406,121510263562434),(1407,136904298930262),(1408,136903761068118),(1409,968387181864665239),(1410,1067481769648562348),(1411,1139534415279956125),(1412,8892375605648972603550),(1413,70126220762173494508462216),(1414,70126220802705891154796680),(1415,68725651284021),(1416,3800452665933491224649),(1417,77380440019376194557911200),(1418,213310356422684),(1420,544971292999589924),(1421,265743167897444377),(1422,8523702375),(1424,30790016999446),(1425,25692736168629817238134812),(1426,8855491124150112944236),(1427,77378373745326066475860128),(1428,4685954937063872061481),(1429,4169450606599229481008),(1430,4169459615997977436233),(1431,32439351566358),(1432,69826371133527),(1433,8634112172071532355688),(1434,1053962723153600659),(1436,1044962120432017571),(1437,1040445327000658083),(1438,414379550068875284),(1439,596759038582046463027678879880),(1440,69826572542046),(1441,436899197473169488),(1442,414379550068875332),(1445,3468384250458863493145),(1446,3579091739248066830361),(1447,279805884750127966435708051464),(1448,954852741670437013),(1449,4464526443738177118233),(1450,8523751471),(1452,4169401061505434820681),(1453,4058752127208773836841),(1454,3136198723250170396697),(1455,4464548966684787482649),(1456,562985691240636452),(1457,4464621025928227291209),(1460,68725651234869),(1461,3468397761807836962841),(1464,9445818463005818880111),(1465,4464575984433589985302),(1466,31133049939862585287827506),(1467,69826572509278),(1468,1958015),(1469,1071984270166532259),(1470,140204713058535),(1471,8523409190180558913694),(1472,14430027799),(1473,127008023158985),(1474,5638809479717638263097731842293784),(1475,140754603040999),(1476,4169450606598088564777),(1477,534854781291855223646099546248),(1478,270248416993779748),(1479,23576045938027306682605586),(1482,14430027935),(1484,140201558548638),(1485,102266796671027),(1487,140201558548654),(1488,53882177364018),(1489,32439351566374),(1490,633898146676441619514552549552),(1491,8633941019887496151101),(1492,436899747228983364),(1493,4612194984016065863753),(1494,38387859321729511347200025),(1495,8523538463),(1496,563003286044213277),(1497,167680758104094),(1499,72846562326919315621159088),(1500,981901272838471763),(1501,1058459725174702275),(1502,69826371133531),(1503,69826169856094),(1504,495453140528062499),(1505,68726725288027),(1506,60755311598650549368701076),(1507,12080996517),(1510,391843407708078105),(1512,68727060914236),(1513,423388398658183238),(1514,572007186361409606),(1515,963883583579685063),(1516,3431364644477501587485),(1517,8523620383),(1518,499930348655099951),(1519,65289410679062857581273236),(1520,68725651185693),(1521,68725986730013),(1522,9335119983616437264545),(1523,132507057873052),(1524,1058458075168858268),(1525,132507192090782),(1526,9445818456959310471328),(1527,963886874597425235),(1528,47832447229977),(1529,9408897943914786971846),(1530,72846340934452039373889689),(1532,9445818463007429746864),(1533,77378373745326615895974041),(1534,1148547663123931343),(1535,5192910944804508061749052024881345),(1536,1071983719337287846),(1538,65289632134584929007206536),(1540,8781695141206178586799),(1542,131957099831405),(1547,1085498367583789254),(1548,1085498367852232860),(1549,8892402629444485013660),(1551,4464440855001540362265),(1552,819747501359702073),(1553,3468384250458058186777),(1555,562985691509096496),(1556,1144037465285902431),(1557,864790095776915513),(1558,123159933796447),(1559,18777313066954026843215237302056058903),(1560,22971951954095916701679640),(1561,153387106943006),(1562,29924308632735136520658997),(1563,2039932),(1565,53881573171253),(1566,2804229396314603143186),(1567,123159665344601),(1568,119861129519199),(1569,27505866598602031528951835),(1571,1008921229187940551),(1572,628946083771255289301821489264),(1573,8560329699376322068646),(1574,508942495980625961),(1575,1008923978503880793),(1578,2679109),(1580,3357703784917094735945),(1581,508942496047759401),(1582,90068884541281916531621925),(1583,1080956278068961333),(1584,53882177216562),(1585,58829979541554),(1586,118761685704857),(1587,77380144857966262831554733),(1588,109962438058089),(1589,119855291048031),(1590,445906946550833172),(1591,6612323053149471331787553427234824),(1592,7084369478402897322069),(1593,218259165700130),(1594,3579082728200118640665),(1595,213860716535842),(1596,2072696),(1597,436899197338689561),(1598,1015928),(1599,544967994061987881),(1600,1769967986112372780),(1601,14630772833),(1602,17047437409),(1603,8523751531),(1604,113262651170974),(1605,1085496718383702214),(1606,1040449724912951449),(1607,2072660),(1608,31435318297265438351237145),(1609,31434764786843090300485657),(1610,136903627563161),(1611,2804103279580172009500),(1612,3136239257296285614109),(1613,382838407678042141),(1615,423386749323616278),(1617,131957099847791),(1619,572010485164736591),(1620,1040449724912705686),(1621,2251560415268212268012421228199954),(1622,414379549934395411),(1623,20106541040451789477260398259482116124),(1624,103914251182130),(1625,23576414872910430543773720),(1626,45084607799346),(1627,3394597273064513757234),(1629,968384434159239314),(1630,1085491219281576092),(1631,8523364136590219919510),(1632,1144031967324389459),(1634,14497275927),(1635,972895720770560050),(1636,102266125508775),(1638,216059739791394),(1639,33852911673072115048087580),(1640,8634085102639039438944),(1641,1143967637505220630),(1642,1071983719337238694),(1643,1144053408606781499),(1644,71334925378498971968291012),(1645,1085498367583903945),(1646,968384434159337630),(1647,1008922873152626741),(1648,423388948615307290),(1649,69825901289551),(1650,563003285842649141),(1651,90069069184355891866329122),(1652,72846082657525256110481568),(1653,155585995964444),(1654,14499483147946537852953),(1655,117656267776091),(1656,423386749323141139),(1657,391843957598208031),(1658,1541626556098776884667132072394770),(1659,4132561623149539852316),(1660,1148547113099509926),(1661,172884213550882510722986643721084022784024),(1662,2039892),(1663,77380144848956864553558189),(1664,423386749323091987),(1665,123709488029849),(1666,981853444753547317),(1667,1745016),(1668,69826572410959),(1669,4612122903329330618393),(1671,986394981894971547),(1672,68723436568621),(1673,130857723322411),(1675,35738087759898),(1676,572025876515323957),(1677,463903200970727465),(1678,986394981894955163),(1680,130857454583910),(1681,3652878713343814811715),(1682,1071983718196240559),(1683,819754091986477094),(1684,436900846807654432),(1685,594275299009809601196945211448),(1686,131407411994782),(1687,1058472919313989790),(1689,4169401061505099178013),(1690,1040449724778561682),(1691,1040449724778815671),(1692,92367097372725),(1693,1053954476615459010),(1694,136904701567177),(1696,12027736557651680100423),(1698,423386749323616326),(1699,131956831412335),(1700,4612194985665399988265),(1701,423386749323485251),(1702,3136216737648679919641),(1703,963880281621602393),(1704,10256777031044749778965),(1705,414381199403425860),(1706,4169459613798484254789),(1709,391843957598208019),(1710,118210990366873),(1711,13826007223),(1713,968380584794800279),(1714,68723503636517),(1715,68727060570157),(1716,68727060521005),(1717,4612194982365254492201),(1718,68725651234845),(1719,68725986779165),(1720,68727060832333),(1721,1747465382480584763),(1722,33249297426092078463115334),(1723,58830784970802),(1724,127008694264009),(1725,3247009808025748152345),(1726,1153045214162190429),(1727,1153061706836664519),(1728,1085496718383702182),(1729,633898146602654643219580125360),(1730,4612068856834864521241),(1731,75263934175139728844816520),(1732,9187518980837935972488),(1733,100065961246871),(1734,569517102317923755169482997842),(1735,31132865472416350567022617),(1737,445889352217042980),(1739,138554573168797),(1740,72846340934460285912662152),(1742,75264524574546076341141640),(1743,138554371817629),(1745,982955524685294185523242745897),(1747,3579091736499086352409),(1748,1139543212849717450),(1749,3800466180030908244041),(1751,6789122482486937550984),(1752,1085496718316462281),(1753,1062978720179380399),(1754,571987942693027887),(1755,68726724976693),(1756,4169401060405856100425),(1758,396364601669165085),(1759,396364601669328973),(1760,140204713033953),(1762,544986138285875220),(1763,279807698175818430521299845167),(1764,414381199403425812),(1765,4464494904794943995929),(1767,653658939767295677173799763988),(1768,22971952030670855738851356),(1770,1744948),(1772,252231819058208793),(1773,68727060471853),(1774,698225990808482368784529850389),(1775,571987942693027871),(1777,1751970081485447198),(1779,1121528811856863385),(1780,4612068860133399478297),(1781,4685905389770248667166),(1783,846779545894019226),(1784,562985691307745328),(1785,8523571287),(1786,1144045709878018206),(1787,436884902009831453),(1788,436884901741371421),(1789,292764765661839405),(1790,252231819058339881),(1793,562999987106652180),(1794,68725584339004),(1795,1153045214430625825),(1796,210472778962622732014591377426),(1797,6815166954715717609036165467930656),(1798,55829847710362621287046497584428687385),(1800,9408852906269245710489),(1801,131954281685164),(1802,8523096095),(1803,436899197540294678),(1804,8486493186235435770056),(1805,12396784036264589008972),(1806,77380144857966264442429647),(1807,572007186361409558),(1808,68725584175133),(1809,463924094040727625),(1810,1085498367583641769),(1811,117658147291287),(1812,1121528812863496361),(1813,9187564039926101582008),(1814,72846304040963891955007624),(1815,4685909894469522219088),(1816,544968543952085028),(1818,69826371084375),(1819,69521130672074322757730360),(1821,35737819324454),(1822,4132561623149070090268),(1824,1040442028197167250),(1825,72846082657525255842046112),(1827,7932915187347213328423),(1828,4612122919822407729208),(1829,76473450484245892672528553),(1830,17114448065),(1831,140754603008193),(1832,140204712976577),(1833,1044962120633442470),(1835,132506654728361),(1836,9445818456959310536905),(1837,8892371098751414689994),(1841,9371999958215322099796),(1842,77380144857966264442167465),(1843,6863008519275973943350),(1844,574473699433001613256558190728),(1846,8486466160788306337886),(1847,68726725288021),(1849,59927746248749),(1850,3579091739248066551833),(1854,68726725025851),(1855,8523669551),(1856,71939756799786716026855506),(1857,544971292731031574),(1858,4612082381929344245833),(1859,562985691307679776),(1860,68725181423645),(1861,68725181521949),(1862,572025879736836155),(1864,4685936915517530628169),(1865,1139543211641413805),(1866,126457461932231),(1867,117659959459992),(1868,490945691603542048),(1869,490928097269751840),(1870,116561924382917),(1871,116561924366499),(1872,7859218298442515480729),(1873,1071986469458370723),(1874,11476992165),(1875,544988887333396502),(1876,3837197517698202148902),(1877,968374537346662553),(1878,572019282264465495),(1879,4686035998008068997200),(1880,563003285842698299),(1882,4612068856835065946137),(1883,1008898684031033397),(1884,981901275388805217),(1885,118761685704863),(1886,76775645036654204835971270),(1887,72845197051658138817970329),(1888,70125113998057619821199513),(1889,17114448055),(1890,1044962119492493478),(1891,1153061706836664471),(1892,9298212978621948969053),(1893,140204444491991),(1894,1080994766009639021),(1895,113262651203735),(1896,70125667485961969869537416),(1897,4706088545755149233812123208401032),(1898,118761685901513),(1899,140754603040975),(1900,53881908928562),(1901,118761685508249),(1902,1135030266098254021),(1904,9298167940976408666268),(1905,1121523315909517519),(1906,35893517129199707563795977033854673032),(1908,105561505628213),(1909,105565196886108),(1911,1053962723153952922),(1912,140754602746007),(1913,102265051635863),(1914,102262970744885),(1916,1058459173740961950),(1917,1135030266232471725),(1918,2039860),(1919,9187564039926839845057),(1920,1144046262452748502),(1921,1071984270166646959),(1923,70126220762172394527023240),(1924,128658296160306),(1925,864788446912536744),(1926,9445746396616224940191),(1927,140754603008187),(1928,873787398823288983),(1929,123159329726664),(1930,633898146676459638312316526792),(1932,76473450493249244509110465),(1933,53881573171255),(1935,77380144655277889710039200),(1936,77380144848943669944123561),(1937,140754603090127),(1938,441402796966109239),(1939,60755311630180695435149465),(1940,72846562344937564031951017),(1941,109959283810407),(1942,9371999958213174616116),(1943,7969961827575354810521),(1944,8892402629997261095087),(1948,17114734785),(1949,68726725238869),(1951,8892398120349514530976),(1952,963877533245440151),(1953,1121527164602491046),(1954,544971292999589936),(1956,932356736383549611),(1957,119860459299015),(1958,3800470672084522426409),(1959,102266125508770),(1961,954871434978828435),(1962,819742003801809045),(1963,120410080755863),(1967,1139541563380416668),(1968,1067454278904684692),(1969,77380107905920325006196896),(1971,8486511180289757937703),(1972,31132533394994226776055830),(1973,270248416590864403),(1975,1144052858447954007),(1976,9408884439712907468966),(1977,1085494517682479270),(1978,983092),(1979,32946032777861764011687964),(1980,126455112474729),(1981,94569476931739),(1982,4685977456161453359134),(1983,7896071247043240837177),(1984,481941790480883765),(1986,4686035994707789045816),(1987,77077507326921327545655349),(1989,136903627808966),(1990,562999986905235482),(1991,1040432681274646678),(1992,544983389372465174),(1993,72846562344937562890952873),(1994,56826302738952798155849876),(1996,963885232645791938),(1997,8781695141206379913374),(1998,594281343638898662748470952072),(1999,1040432131384615062),(2000,140203236450487),(2002,161083554103324),(2003,633898146676441610717519790248),(2005,1085494516742807721),(2006,1040437629076971670),(2007,1071983719337189542),(2009,113262248517806),(2010,13825958071),(2011,1040449724778766519),(2012,900803496478711893),(2014,1482836),(2016,118211795869897),(2017,14351828114618972332050),(2018,140754603008183),(2019,1071983718196240535),(2020,544997681681367081),(2021,968387181260513431),(2022,1040450275608215705),(2023,6936804533563641110676),(2025,9408897951063156121801),(2026,14352008288843187314722),(2027,544988887333396550),(2028,8560212598639050645640),(2029,72846303896839356083912840),(2030,12215287859),(2031,8892344072205378265241),(2032,117659959255191),(2033,1144019870683553950),(2034,1148554809681125563),(2036,963886880704323638),(2037,32946106618881253572853788),(2038,123153825914967),(2039,15705358435),(2040,123159530414173),(2041,140204713058487),(2043,139653010866271),(2044,2080862),(2045,136354475982937),(2046,17047486678),(2047,123159664648287),(2049,14462756321575989264414),(2050,8486511197879192567903),(2051,9372081019710214209631),(2053,128658296529007),(2054,15705358463),(2055,17047568614),(2056,123159530414188),(2058,77078319276470424458494135),(2060,1058472919582498986),(2061,9445746396615688069277),(2065,1144037463138140328),(2066,72543445194081598597414971),(2067,9371810749850529398843),(2068,596759038692803501859083255964),(2069,15839617199),(2070,1144046262184313046),(2071,15704514663),(2075,9482639884213821194426),(2076,138554573144173),(2077,12483723315),(2078,105564391481393),(2080,954873080286224471),(2081,128107333427397),(2082,71335294173754012357468323),(2083,98964435640381),(2084,105565196886077),(2085,123153423212629),(2086,140754603040961),(2087,131957099831356),(2088,1135039063198007508),(2091,76473450493255290950525104),(2092,138544975421525),(2094,140204444623079),(2095,1121514518004285595),(2096,873797844385079445),(2097,76775645045663053291045066),(2098,68010010412641923806544030),(2099,100065759666233),(2100,100067638714425),(2102,1058466873409388702),(2104,138554573144156),(2106,120410282213573),(2107,1135039063197196380),(2108,544986138285875268),(2109,130306356609221),(2113,139651869786294),(2114,117656267792479),(2115,873787398487720084),(2116,105565599539292),(2117,106663500832916),(2118,1117010369560379481),(2119,17181958319),(2120,7896044216645155479575),(2122,1144042963649331284),(2123,4464494904795346673689),(2125,76775644937549720843518036),(2126,1135024768069632083),(2127,123709890977964),(2128,544992183452057641),(2130,71335294173757310892351652),(2131,13825851543),(2132,105561505759285),(2134,9298122883537510269052),(2135,495455339820146730),(2136,121508921294973),(2137,1062952877897916580),(2138,2080878),(2139,3579091739248066830367),(2140,14832672962),(2142,72846488535439421625344175),(2144,1085480772847411358),(2145,68725651283997),(2148,140754603090155),(2149,77380144857966262831407275),(2150,8781713157804248031390),(2151,562982392571445274),(2152,72846082657525255842046111),(2155,8855301948775836131449),(2158,1071986469458272429),(2165,788223404620939427),(2168,2081007),(2172,8265105231898758324310),(2173,569512871077293887491932831798),(2180,8265105217605241397306),(2182,990912328102043799),(2184,9298167936026860560442),(2185,106663500800151),(2187,864793395117138012),(2189,9298240000219713241181),(2190,9298167937128117018710),(2193,1080962877890748475),(2194,1080966177231274111),(2195,140754603040951),(2199,8486466160783004581977),(2200,8707921675710759395486),(2201,8634085149369223168093),(2203,5030634336814744703033625426854081),(2204,100063678767145),(2205,6715371508047794724962),(2206,123159530938493),(2207,116561655308377),(2208,1008922878186299481),(2209,12684599404),(2212,17046552670),(2213,116561655562329),(2214,8265096208206829166646),(2215,1008911882130981016),(2217,121510263587013),(2218,100066833408057),(2219,9371783728252764823613),(2223,76170960283963565231505461),(2224,8633923006041897058458),(2227,68725651185709),(2228,3800452665383601193033),(2230,1058473471284469929),(2231,1044962121841500314),(2232,8892344071655622451353),(2234,314474552489445781036144640044),(2235,968384434159493303),(2236,8302025743848535761049),(2237,968384984049549507),(2238,7933005284634569171102),(2239,77380661380311125581226160),(2240,140203773485243),(2242,42208100647482002485378846088077115552),(2244,13826007227),(2245,626470505776470891033460605081),(2246,810731503931039785),(2247,68723436593194),(2248,105561505374267),(2249,128107534688406),(2250,495453140528324675),(2251,873798943896707223),(2253,8634112156673470488634),(2254,1085491219281748151),(2255,954873082366861401),(2256,16107167847),(2258,53881573138485),(2259,9445818456959310553289),(2260,105563922063512),(2261,9445872506202152771771),(2262,9445818456958035304601),(2263,1085491218744877209),(2264,562998337772101661),(2265,7869852254105567559573379048079392),(2266,1008922877649961085),(2267,4685909895569033789471),(2268,68725651382341),(2274,9298240007367345021140),(2275,77379554359467530467483801),(2276,8154307658476785270941),(2277,3136216737648679878681),(2278,71335294313368899676373162),(2279,572025880273494069),(2281,968380583385440407),(2282,68726725288013),(2283,15436079217),(2284,16108011647),(2285,1058448727910678691),(2286,66524144902166),(2287,130306826412234),(2288,8301940156211544694937),(2292,1153060608667254845),(2293,3136320327037581959197),(2294,10625756950164750401559),(2295,140203907727585),(2296,140203907703009),(2301,31435871780657390867111959),(2304,131955422748872),(2305,571992890830946335),(2307,105565599539308),(2309,8892344068356080902325),(2312,140204444573889),(2314,14832083052),(2316,7121289988698977624212),(2318,972878685253345416),(2322,9445818460807668277424),(2323,1071985918628978861),(2325,105561236906037),(2326,105565196853305),(2329,8855391985029557723223),(2330,123709488275654),(2331,139653682085999),(2332,9371999949412451016790),(2333,12482699315),(2336,628944270603391340354541903945),(2337,42540407629094653052096358730520002736),(2338,878301993499820183),(2339,963862687757639720),(2340,106663836426386),(2341,2072628),(2342,139654083764327),(2343,1135039063399309484),(2345,140204444598497),(2346,1148554809949610209),(2347,8634062628077182599319),(2348,1153058407294771353),(2349,3394597273064513642525),(2350,9445746396615218028697),(2352,616562149537548458132774264968),(2353,7084234318181099282482),(2354,9445854480807251943593),(2355,138555176222772),(2356,6715299441656589901906),(2357,574473698252265855907775398024),(2358,130304208838818),(2359,1008922877649461301),(2364,3579091737048506703903),(2365,18777576763039185889032050067512737820),(2366,508942495779250208),(2367,815238954064486547),(2368,103915929796773),(2369,8634062628077182378131),(2370,2804229396314603225116),(2371,9187464955236808442038),(2372,1008875041712513077),(2373,633898146602654634422681567400),(2374,136904231067713),(2375,1121528813467279513),(2376,103366643802266),(2377,864790092891037781),(2378,70124486763723117825433736),(2379,76170591731935346488148120),(2380,113262248517790),(2385,105561505759291),(2386,1135039063197745338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ee73e870d17f9 0x1c404980b7024a 0x5de81b8010824b 0x106c7c883431a89) (w 0xac44c3850117e6 0x4844c8812311b2 0x262c4b689890ada 0x200c2e080b7024a)) (q (w 0x205c41288210c9a 0x440bb84c900ee 0x1c40498493019e 0x283409d8994816f) (w 0x24c06780b712fe 0x444108825102e 0x864020409380e2 0x166474a40b783de))) (q (q (w 0x52c2af85650bc2 0x448478041029a 0x48605b89f6819f 0x33c7618e4d0165) (w 0x1e1c5c38a69016e 0x24c2e080770022 0xbf408140b380e2 0x27f44bf89650576)) (q (w 0x2de4dd8995139a 0x40e39288f30f71 0x33c03b90c9016d 0x3b0c0908b8714d2) (w 0x393403880930166 0x27d403880931dae 0x1f2c82e92a480e3 0x1c404292550262)))) (q (q (q (w 0x212049c0770022 0x4440e80771c9e 0x2622008c09300e2 0x27e2038c98b0ada) (w 0x4e417040778022 0x2ce0d686a68127 0x157a05bc5ed04d1 0x46c51d40cf9f96)) (q (w 0x137c33a41218092 0x28c0b28bc4824b 0x5de0a683ce8277 0x41da0bdc9d513ed) (w 0x6fe12a81ab93aa 0x7be225800b0175 0x8660cf81c50415 0x7ba118c00f0176))) (q (q (w 0x7be0ed803f0076 0xc211acae50081 0x12ec11cc3911f9e 0x2f7c23c847702d6) (w 0x83212ac3330036 0xfc01d829d156e 0x83417581da852f 0x17944ee42b1852e)) (q (w 0x334c4f0433d93aa 0x16c404589c7136a 0x1fc21a1c5a10b56 0x385c4ee435593aa) (w 0xe541aa89d113d6 0x16c42b3808b06b6 0xd0c00885a10b56 0xe4e4118a9a86ff))))) (q (q (q (q (w 0x1ddc2438ef109cd 0xe740d589f6873b 0x1884099803109fa 0xec40208fe10fa6) (w 0x441f7829d076a 0x6ae1c982d90346 0xc42738487037d 0xac4099846f08ca)) (q (w 0xec41f480411fc2 0x486440783b3076a 0x18841c982d90346 0xdfc00881ab1032) (w 0x16ac2d080cd0036 0xd0c19985b10196 0x3a0d5c3430756 0x3dc402080a31ca6))) (q (q (w 0x203c1da8ae88147 0xa5c05181ed07de 0xccc00d8f07019a 0x271a051c1ab0d96) (w 0x6fe4eb89e11c2e 0x441a1c35513ed 0x16c4051835b072a 0xe541a140a38b56)) (q (w 0x4405182d906b6 0x16ac06585b10666 0xd6c2ef83428147 0x1da48c24343873e) (w 0x10407186a103da 0x1f4c1a182d9052e 0x1304007813b00b2 0x16c42da840f08c2)))) (q (q (q (w 0x6c78380cd0b56 0x6ac05186cb0666 0x13f423a40598196 0x1a921a1c43701c7) (w 0xa5c853435583da 0x6ac36583330036 0x72c14e820c852f 0x6c02c834286ff)) (q (w 0x20d202cc1ab0d96 0x105c1f784750a06 0x2c3405d800b0fa6 0x1b2c1bf8041086e) (w 0xd5416c43938722 0x10dc02c83910726 0x16ac2d885b50082 0x28c06580cd0b42))) (q (q (w 0xccc0d586cb06fe 0xf414b40598036 0x2ae405d405980b2 0x11e403a84df157e) (w 0x534020843704aa 0xccc00d86cb06fe 0xa8c15840a380b2 0x6ae02a840f0062)) (q (w 0x10411884351da1 0xa5e006819f15c6 0x10405d829d2529 0x6ac23b842f0862) (w 0x1d403e829700aa 0x164199801b0102 0x29c65d40bb8146 0x8340cf81c903de)))))) (q (q (q (q (q (w 0xccc00d829d1d82 0x6ae02c82550146 0x2940ed83e70419 0x10d421782310012) (w 0x2f7c12a81ab0082 0x164199801b0176 0xb5c93540a58146 0x28c054801b0177)) (q (w 0xccc052816517be 0x3476941ab80b2 0x2ac0b28ea10356 0x16400d80a5007a) (w 0x14644e140a58146 0x72629c81ab8a36 0x7be0d5833d0a6d 0x7bc4d78e171361))) (q (q (w 0x271a118ca1713c2 0x106c4da89f51f22 0x4a6008812884ab 0x5c40dfca17037d) (w 0x6c0a68b8b0563 0x4a402c808b0666 0x1f5405180a50da6 0xccc1588bde867b)) (q (w 0x1b4c09480590116 0xac63ea80a3014a 0x1b4c094808b0461 0x1743ea80a3014a) (w 0x95423942318562 0x2943ea86d30116 0x322212ac01b00b2 0x15b40e443558a02)))) (q (q (q (w 0x100c4da89f5138e 0x1f4c118835504aa 0x2a43ea82b100ba 0x2943698129067a) (w 0x3b5402041c98146 0x9560cf81c30463 0x3a158c21f0061 0x136c24d425584aa)) (q (w 0xcf682184010966 0xccc03e816b17bd 0x87c85981da86ab 0x103c1c880310346) (w 0x34218833d08e6 0x29436981290036 0x72405687d50146 0x1cbc12a805906aa))) (q (q (w 0x29c36883330036 0x16405281c90156 0x8c61d9823083b7 0xc4007840f1809) (w 0xe041ac8225045a 0x95602083cf086a 0x3c207848b22f5 0x81c10f819f0062)) (q (w 0x8c412a829d04fe 0x41c05683330036 0x1b4c094805906aa 0x2ac05380a3014a) (w 0x1663e981db0392 0x28e0cf81c30081 0x26fa052c51b13ad 0x70e0f7865913aa))))) (q (q (q (q (w 0x72650b81ef1379 0x26bc4d885511fad 0x27840e481c303de 0x2bbc0dfca17037e) (w 0xccc06f808100ba 0x1644c0814f0036 0x70e1628efd0fa6 0x7260d182a31d81)) (q (w 0x10dc23c84fd0062 0x76e1aa801b0d96 0x68c2178fd90061 0x834760818b001e) (w 0x1e0c094807506aa 0xccc06f80810022 0x76c02c801b15de 0x121483a847a843f))) (q (q (w 0x87c151803109fa 0x70c00887830252 0x37c040835515de 0x76c00d833300b2) (w 0x158a0e1c05915be 0x3b8473441db9976 0x443c181290bb2 0x1041d680ba843f)) (q (w 0x594051800f0866 0xccc06f80750386 0x2ee02c89810036 0x2ec0dfc6d3037d) (w 0x3c21983ff043e 0x20402e835515de 0x28c0ed87d3029e 0x1d44c081650386)))) (q (q (q (w 0x16400d833301be 0x12ec3a780308177 0x87e73484770a26 0xdfc02041bf837e) (w 0x6c19986cb0463 0x70c02c898102ca 0x1e0c094821e84ab 0x2ec12a81bf0022)) (q (w 0x1f4c0e180a303b6 0x20403a814f02ca 0x2bbc1aa898100ba 0x164199801b01be) (w 0x28e207800e8103 0xc400d850908ea 0x2ee199801b0e9e 0xccc00d828b0419))) (q (q (w 0x1f40b58bc4837f 0x14da0e1c0590666 0x271c4f0851920b2 0x16842d88567136a) (w 0x3b020edc0810b56 0xccc5e282d907da 0x2af44fc421f80b2 0x38a145c9e104ab)) (q (w 0x103c55b80e3885e 0x70c11c801b001e 0x76c02e8bc502ca 0x10219ec0590666) (w 0xa74007840f01c6 0x87c0cf833d041a 0x5940e182390036 0xccc0ed805d178a))))))) (q (q (q (q (q (q (w 0x310432c40e380b2 0x179456b421f93aa 0x87c4df89d113ba 0x38c094c12913c2) (w 0x16d42d085b10ace 0x2f140a780810b56 0x16419981db00ba 0x53c10f89e081c7)) (q (w 0x159c2d585a1178a 0x17404085b100b2 0x40b210fc33303b6 0x16c42d0821f0022) (w 0x1eea10fc9f70102 0x112c24484e523be 0x14240058edd08ea 0xe9413f81be867b))) (q (q (w 0x3afc02d833d0212 0x38c094821f0552 0x8e45e2814f02ca 0xccc00d81db00ba) (w 0x16ac2d8856700b2 0x2042da85a10386 0x1b2c0e440e38fa6 0x14f436b410981c6)) (q (w 0x38c36585ab0b62 0x3c1c00780810036 0x38c199801b0d96 0x1b2c78380a31c82) (w 0xc407183330036 0x4142051c1c30212 0x10dc3e986a10ee6 0x10404085ab0b62)))) (q (q (q (w 0xdfc05180750276 0x6c07186cb0666 0x1da426187ba8103 0x4922051c5090686) (w 0x36403a80bb0866 0x3b04051804102ca 0xc404082a91fb6 0x1b2c1bf8f070212)) (q (w 0x6c02c81c301c6 0x22a476040598666 0x16415483331fb6 0x1e9460b40818036) (w 0x118c59f40a388ea 0x21c7a980a30d3e 0x48740a685ab01b2 0x204015825907de))) (q (q (w 0x3f6c760804102ca 0xccc1bf80590552 0x1fd424c40818036 0x2ee81389848147) (w 0x1c74071c6810f91 0x19fc38e4109856e 0x26842c289088253 0x1084517413b8afa)) (q (w 0x73454241c3883e 0x2542ba8e168393 0x58c03e80d883b7 0x166c2af41638152) (w 0x96634e8afa843f 0xcf64cc85ed1311 0x3e9a1aac1ab1771 0x17b44da437f8ed2))))) (q (q (q (q (w 0x2e8c84882e48727 0xd540d589ae872b 0x3e6401f837e8357 0x52c6fa43558886) (w 0x399c4b4437f86b2 0x440d5439d92a6 0x14644d943a19982 0x2a7c4ee43a3938a)) (q (w 0x455c4cd43df942a 0xfa60ef82e487cb 0x275a1b0c3610a81 0x103e4fc83ed8022) (w 0x1046287802f0555 0x18a44b5801112b5 0x134c24144258c66 0x11c7c68ce1084f))) (q (q (w 0x424420442f8006 0x110e29a84af195a 0x11c3e486e51f19 0x1c74221806d0092) (w 0x146c29a84af080a 0x1146001840a8897 0xb1c22181290f91 0x23ac225845100da)) (q (w 0x212c0148873117a 0x92c08d84af162a 0x146c70287ed0a6a 0x20c42d792648253) (w 0x19d409581728887 0x2ac539412b8cda 0x3a225cca919b6 0x114605580a71612)))) (q (q (q (w 0x10465d284111f4d 0x11564e085f71429 0x2ac0538297001d 0xa5e2d0801b0662) (w 0x1186423867d0f91 0x27aa231c59910bd 0x19fc3e443df87be 0x153440644658a46)) (q (w 0xac1128f5e88cf 0x11be286847288db 0x11ce2d786cd1b31 0x2eda23ac6cf1525) (w 0x11e223bc2a90da2 0x1fb2240c50d0da2 0xaba244c5d3094a 0x1f1416f449b84ae))) (q (q (w 0x6dc17f86b50d22 0x12962d28d988943 0x116225dc7c72141 0x1d4429a44f18026) (w 0x17fc38a87ec89fb 0x1c5c1bc87ee8a13 0x56c2c5865e8a27 0x148e01f83cc8a2f)) (q (w 0x45a22a0c63d0aa5 0x1022a1c51b0c7a 0x15cc32c45459dae 0x1b043648c5e8a8f) (w 0x15f60558a808ac7 0x210c66683f10a71 0xa5e21882968b03 0x12062d8801b0901)))))) (q (q (q (q (q (w 0x2cba2deccc5165d 0x25622a6c8090a9a 0x2daa2e9c9730576 0x130c13e45df8af6) (w 0x752309c00d005e 0x10dc60b46318d8a 0x19c428685ba8c97 0x17b44ed464f8ce6)) (q (w 0x1b146c04663937a 0x142c3db4697839a 0x12cc381469b8e46 0x1a763af87230f76) (w 0x2742356c6fb0d41 0x822369c7ed1ede 0x16fa36bc6c50552 0x1b962b2855f0872))) (q (q (w 0x1be648b830112d5 0x1c4e0a3908314f5 0x50e7a7827b0285 0x1c2c39c87712169) (w 0x3c200843d0286 0x52c93f473ba432 0x50c80c80408ea3 0x1b4c2f689c28edf)) (q (w 0x7c435447779f22 0x1ddc4fa41f18d42 0x29c4fb81f10836 0x26d452f805b0116) (w 0x1c2c7a78f7b0756 0x1f3c3a8876f0ee6 0xcac16c92190e76 0x1f5402c907b0e1a)))) (q (q (q (w 0x8e425c8f61249e 0x16e19587d31b2e 0x100400781c70321 0x1bec37e807505ae) (w 0x16c3ea805920f6 0x7c62f689d6814f 0x25c2369c9f70da6 0x1bee4dd89b11d1a)) (q (w 0x16744fb89f90da6 0x5941da83ef106a 0x10490e88d30752 0x71c0fb81f9001e) (w 0x1a8435486c90396 0x41ec195870d014e 0x1d43ea80590fa6 0x2eec00740a780b6))) (q (q (w 0x29c3b986a9038e 0x1d43ea805920f6 0x380c4eb40a780b6 0x50a0fcc9f703ef) (w 0xffc006870b118e 0x30a20a1c0a7087a 0x12fc2ec91490cde 0x3541518737249e)) (q (w 0x104105820902ca 0x1dc43ba86990d3e 0x1f4c19581430e72 0x10f41ff843f00b6) (w 0x7dc37d40d5814e 0x26d20a1c9f713f2 0x3520fbcc4f03ee 0x27da06ac05b05ae))))) (q (q (q (q (w 0x7de5c3882503ee 0x50c2b391791235 0x7e44da414383ee 0x11041148edb0ace) (w 0x493c2ec84bf0286 0x94437f822d0e6e 0x1f3c0e3819f0322 0x1d405380d5001e)) (q (w 0x1643ea805b00ba 0x31ac4f0405b8fa6 0x3d2c356407593f2 0x16144d540a78972) (w 0x10e48cf8913137a 0x159c2ae40d5a11a 0x26ea06ad08d01aa 0x26aa0a1c9110b0e))) (q (q (w 0x353c4e789130af2 0x8a621f855c83ef 0x406a128c67b18c1 0x8b41ac45799066) (w 0x19c0308e088d33 0x161470185351d0a 0x18e438046ad8a36 0x436675810c8da7)) (q (w 0xf3237dc7431c69 0xf2a37ec3590296 0x125a380c03d007e 0x1cee382870b0972) (w 0x1c223a8c7731801 0x148a3b7c70509c6 0x346254523807a 0xfbc13a82ac8eef)))) (q (q (q (w 0x1de638c8c42855b 0x66a03cc079001d 0xaac3dd417d82fa 0x1e0e3148daa8eff) (w 0x19da3cdc82b1001 0x3c7a3d2c1710b62 0x32fa1cbc61d072e 0x1ea675580ad075e)) (q (w 0x1ebe0b8883307dd 0x3a3d8ccef13ad 0x2af44e340af815e 0x26d23f2c9e10f6b) (w 0x1fee4eb87f98a36 0x20364f792372275 0x9ec6928bd72031 0x217e0e38a849093))) (q (q (w 0x1122441c62d177d 0x51c7b1413b8276 0x225e63a890a8893 0x762122c74b0489) (w 0x10fc35041d984fe 0x228e73789b49143 0x43c2453c0111e01 0xf494148a98022)) (q (w 0x1fd494348b18016 0x22c6458804109de 0x1104459cb790d41 0x231e00889f9010a) (w 0x1ada464c73d100d 0x7cc3df48d38022 0x14343f38b790d46 0xe148a785af105a)))))))) (q (q (q (q (q (q (q (w 0x234c04286c90022 0x242a0f9c7cf00ee 0x23665cd898f1bd2 0x26bc482862312ad) (w 0x2e6c4fb88d91312 0x94c0d448d9928a 0x7346c48b0b0eee 0x7cc00f88d9064e)) (q (w 0x1b2400883850f96 0x4a5a0f9c7cf010a 0x3d0c3d387e70b36 0x7cc36487cb03da) (w 0x441c280850f9e 0x166c8a741ed91a6 0xe144588d350aba 0x71c193c0850022))) (q (q (w 0x1b2414f81ed0416 0x1f3c0f980f911a6 0x72c19341ed810a 0x7cc07c86c9038e) (w 0x4a5a3bbc0850f9e 0x1e9e00883850f96 0x157c3f08ee31669 0x1e9e04287a70b36)) (q (w 0xe143f192570abd 0x1e9c00686350022 0x2140f986c9041a 0x18d600f87770f9e) (w 0xa9411987770321 0x234c14f8011070a 0x18d400f81ed03f6 0x1b2431a829f064e)))) (q (q (q (w 0x1f3c0f980f911a6 0x2140f98d3d010a 0x1a7c82f85da83db 0x490c00f8ba508ea) (w 0x1b242cd859f15ba 0xaa441783351c52 0x16e20f9c08501f2 0xb9a0fdce290cd2)) (q (w 0x176c2ec823395e6 0x7cc0fd84432486 0xcd441782a91cae 0x1f2c3e788d303da) (w 0x8ca0f6c0850d92 0x490c2ec85db1cae 0x237c19c882f0552 0x229a0f9c0850d92))) (q (q (w 0x7cc04286c911be 0x495a0f9c7cb03da 0x15742af88c7087e 0x441c281f30b46) (w 0x7ce0f680850d92 0x3ff20fdc5a31db5 0x8ce0f681fb0022 0x3af410081490209)) (q (w 0x16cc94781670f9e 0x1b24008803d0466 0x4160f68339010a 0x3d5c510866701b9) (w 0xf8c3fa916f0bb2 0x52636483390b66 0x1f2c8b780e5026d 0x41402081490f9e))))) (q (q (q (q (w 0x21436481ed03e6 0x22a412f8011070a 0x10944ac4105810a 0xbc6c1413792ba) (w 0x20120a4d26d0352 0x17ec42241a990ae 0x7ce3e6810483db 0x8064f18cd113d9)) (q (w 0xbc3848f4b0a79 0x22d413982af0936 0x32fa119c20f0416 0x34dc1d786a505d6) (w 0x179c09481ee84bf 0x26ec4ec8a0d13ce 0x45c08f854683df 0xa7e5ee886484e7))) (q (q (w 0x1f0c3e28da309ae 0x12847b48f4d0136 0x22fc21542af85fe 0x352c0ae84cd110e) (w 0x35145d485470cae 0x15fc29b415d8ae6 0x2b7a193c7c705cf 0x1dcc57443858b32)) (q (w 0x16c433743e38082 0x15b4554442582e2 0x2d5436944438a32 0xf8a24dcb770c6e) (w 0x17dc63a43e3a2da 0x14f622a89ec89af 0x15161df83bd0a89 0x25448145b9903a)))) (q (q (q (w 0x363487d85571622 0x18d602e8e02812b 0x27744f5862913a1 0x8ee04d823a8ccf) (w 0x129c29a469f8c7e 0x3162369c51b0bd6 0x179485b47778a36 0x3e1c84b897a8f4f)) (q (w 0x27fc4db890d1322 0x161c6bd47c3928e 0x2e600480b88fc3 0x21a004c009020d) (w 0x10c007400b8016 0x1ce039800e8087 0x3a043c0f1001d 0x1dc4381400f81ee))) (q (q (w 0x3de1628efc81e3 0x2b22083c27703e9 0x1ad459441f58b12 0x211615d8a5c84ef) (w 0x356a3bbc5830eed 0x152c04a48a78566 0x22a63e28da2812b 0x2aaa458c80314d9)) (q (w 0x15b40c148b59936 0x113c22985348307 0x114e0b48672889f 0x1bdc3a0873f0839) (w 0x205c893441d8dea 0xae403182ce8def 0x4a60948e028e7f 0x19623a0c6391ce9)))))) (q (q (q (q (q (w 0x201a45fc6391c2a 0x234e58a88c79bc6 0x41e2284ce8b0a12 0x14da46cc5ff2372) (w 0x2386300806780ce 0x1cb45578b050af1 0x1b443e0872d8e42 0x120a478c2a90a1a)) (q (w 0x173421780ed006a 0x218201ac51b0b9e 0x25ca479c4d904ce 0x1a2c17148fd8ada) (w 0x3bc47c5468b8f8a 0x2d6a480c81d153a 0x1ac63588a5b0f8a 0x2e2481c63924f1))) (q (q (w 0xc7c76240b9829a 0x2094727490d839a 0x246e1b98e049227 0x3c4a48fc6431011) (w 0xaa473287bb1066 0x40c664492f8d8a 0x1fc249cc75f1b02 0xacc17b837b17b2)) (q (w 0x256e3ab8a88929b 0x258617b82b31bbd 0x15724b3ce1502c1 0x261e2c8896f8882) (w 0x264636185030f6d 0x24a418483131ee9 0xc0c7ba43099216 0x264e494898f061e)))) (q (q (q (w 0x27e24cacc2d0439 0x15ac21185410762 0x275c0d589c713de 0x379c4d18c95010a) (w 0xbcc4af87cd136a 0x24a44a2830b13ea 0x150618489932072 0x3c0c35084dd0081)) (q (w 0x1b041d78a730f6e 0x257c4fa882f0a82 0x1c344a282f30616 0xbce49489932072) (w 0x16c472140f781ee 0x15ae2b68fbc8a83 0x257c4c983b1201d 0x24a407b89f505fe))) (q (q (w 0x26b65bc87ba9357 0x270e75580ad197d 0x257c4c987a91355 0x24a407b89f505fe) (w 0x20cc3f2830905e6 0x257c1d889f92072 0x24a407b89f505fe 0x427c5ff49cb9326)) (q (w 0x2c9c3f282a70a0a 0xf6c27f49cf8faa 0x5c47ff43db8722 0x37cc40489d7139e) (w 0x26441d889f9138e 0x29cc6af89cb07b6 0x27d417f895f075e 0x26ac184892901ee))))) (q (q (q (q (w 0x1c3481c899305e6 0x257c4c982f30f52 0x24a407b89f505fe 0x15e207bc9ab0612) (w 0x319c179c031213e 0xbca184c83319b2 0x14142738c67090a 0x179c4f042f39066)) (q (w 0x121638b8a4887b7 0x3fb440444ff93e2 0x264e1838dd49323 0x11424d5c0ad1f1d) (w 0x102228c43f0882 0x12f428749cb9cae 0x27562f68128939f 0x1b5a4d5c3251355))) (q (q (w 0xaf407146d7833e 0x1fec2f686ad01c7 0x26d44f8871713ae 0x10415087b88d5b) (w 0x1c345ca89db94e6 0x1da470e49e3981a 0x3034386883313c6 0x29cc4508d6293c7)) (q (w 0x2f741b688dc9143 0xaec44f880909b2 0x1ab43c08979100e 0x26d409a89f10e2e) (w 0x242c69b895f0602 0x159c2ce859113ea 0x152c326855f043e 0x10e44d1843f0882)))) (q (q (q (w 0x276c0a683b513f2 0x20cc38689e30882 0x361449446ad981a 0x4c405b89d691bb) (w 0x113433488dd12f2 0x30343e78945138e 0x3bfc4d149e3936a 0x237c3e6890b13c6)) (q (w 0x231a4f1c6ad181a 0x1c5c4708b15175e 0x15bc28c89f10e2a 0x15be4e383ab13f2) (w 0x20cc5398e1d13b5 0x7a446e817c93b7 0x15bc0098c1f12f2 0x1fa407b89f10e2e))) (q (q (w 0x36ba0bec9290d7e 0xb322b7c32d00fa 0xda415a84651486 0x23741d4897891bb) (w 0x242c2b789450212 0x5a43c3851902fa 0x1fa407b8b150042 0x271c606850d1346)) (q (w 0x217447482dd1122 0x27c438b87150216 0x5f6341890a8213 0x26d4206861b0026) (w 0x42c16e88b90212 0xa1415386bf0062 0x1c5473287b91252 0x142c274883313e2))))))) (q (q (q (q (q (q (w 0x27d428689a30aee 0x1c3460689db13c6 0x2cc2084c6ad138e 0x275c00889f91bc6) (w 0x195c32e85e702a6 0x3f5c207410b93e2 0x42c27c84cd09a2 0x2ec40148b1511a2)) (q (w 0x1c5438b8c0d0f0e 0x414811410b93e2 0x54e00887cf0262 0x27c43e78fdd1aed) (w 0x1f3404287fb13de 0x3e044bc440d93ea 0x27c43e789450776 0x1f3404287fb13de))) (q (q (w 0x16d4042899489a3 0x159c2d985a30b5a 0x201463287b089f3 0x21426889f9246e) (w 0x1f6420684f90f9a 0x20b4417926e881b 0x1f3c4a286c10fce 0x4a44eb44d1981a)) (q (w 0x3fc4606878702a6 0x13442b385b3136a 0x134620680bd0f9a 0x452c3e78a411289) (w 0x242c60683231c56 0x275c2f687fb081a 0x6d43e689b5010a 0x1f3404287fb0f9e)))) (q (q (q (w 0x1b044f143239fde 0x1fea191cc0d0646 0x31d44a2415382a6 0x26d43e781531fe2) (w 0x13420a9c32313c2 0x54e0a9890b066e 0x275a191ce2313dd 0x7cc4eb440d9516)) (q (w 0x440f144f999ca 0x103427c82c50c9a 0x2fe43c2440d86d2 0x208c8bf44f98f72) (w 0x16b654f89e08adf 0x16d64f78e7f09a9 0x43c232ece251819 0x303432e86ad8ece))) (q (q (w 0x1e1621c85648cbb 0x2ce43c280b51141 0x208e60686c30872 0x22466068a73182d) (w 0x22864fc8fed1009 0x387c2f1910d13ad 0x26d41cf840320f2 0x129471689f5211a)) (q (w 0x303436188a108e6 0x1d9c4fc808b138e 0x2a400e86a10e72 0x197460686c31122) (w 0x444c54a44a59046 0x181c33781451612 0x14844da89d70b4a 0x303428686c30a32))))) (q (q (q (q (w 0x2a458491969123 0x27e44488fec9143 0x14844eb855b0022 0x156e045857b0ab2) (w 0x275c31485210aa9 0x271c4f085751dde 0x2bf433645558116 0x143441687cd1b3a)) (q (w 0x27d42aa88918b5e 0x242c00e8e270ab6 0x106c21b84331142 0x197460686c3094a) (w 0x3032252c823138e 0x1fac29b45558d5a 0x15641eb83d3017e 0x19ba2adc57b0a32))) (q (q (w 0xf5c4eb814f0c0e 0x156c4da85a51be6 0x2084142898f13f2 0x15543db87bb1066) (w 0x1b0c386889113ea 0x208c4e387e901ee 0x197400e890b0836 0x135a2adcc0d0a1a)) (q (w 0x25143e689b50a32 0x208c4e389e10f9e 0x27e47f6810a89af 0x27d47eb89d70022) (w 0x156c4f0857509ae 0x268c41189c71216 0x4412a410b8836 0x27844fa8fd713ae)))) (q (q (q (w 0x29ec1dc897884ab 0x9543e78945081a 0x271c60686c313c2 0x42c433742559046) (w 0x357c55b81670772 0x16c428684a505da 0x1296606841b04aa 0x59c33785e3222d)) (q (w 0x29cc798804089af 0x156c1dc84d68ab7 0x16c428686c30e1a 0x129418d8321181a) (w 0x268c20d810b04aa 0x37cc77789d68217 0x271c1e1814b13f2 0xa1c27f42559046))) (q (q (w 0x302402044a587a6 0x1b0c085825514e6 0x1a82085cc0d1346 0x303421986c30d5a) (w 0x192a085c9a30216 0x268c08582558ed2 0x1f340a9410b981a 0x135e7e3856482a7)) (q (w 0x734353455b8aaa 0x10344a246a78d8a 0x13fa411c7cf12f2 0x2ab43f584b12406) (w 0x3dc4c781b12112 0x224660686c50fd2 0xf041db89f90d46 0x34dc2aa826103a6)))))) (q (q (q (q (q (w 0x155435141d38ab6 0x202446d86489143 0x28443c8e03155a 0x242c4fa89b50186) (w 0x1934681821f0b22 0x159c09a854b05b6 0x20e2324c0b50abe 0x19244f084111046)) (q (w 0x24a4021908700ba 0x303445081cd03a2 0x10fc2aa810b089a 0x27e40a583b9016a) (w 0x11040e980410786 0x10462ad8d370fd2 0xa1c84487eb07a5 0x1b1449480f71122))) (q (q (w 0xf0c1dc89f90822 0x34dc4c781d30082 0x156c2208c0d0fd2 0x1fac25884a483a7) (w 0x10464c790890362 0x422409c87eb07a9 0x3dc208863f0aae 0x15dc29087e91252)) (q (w 0x3f5c4f04411931e 0x1a9c20d88111042 0x132482e89f50822 0xf0c1e083bb0082) (w 0x303400889d70762 0x74c4e385550216 0x12963e681308823 0x2f4c4bc855b93ae)))) (q (q (q (w 0x27847f681e30ae2 0x106c21e8355105a 0x10444fc810b089a 0x1b0432e81d3138e) (w 0x15543508c0d0f9e 0x3eca2b8cc0d0d82 0x303436085551e06 0xa146f845718ae2)) (q (w 0x25e40f1882d0f72 0x1f3c36089450ae2 0x263c2aa8c0d0e1a 0x1fa432e80f70822) (w 0x201c3aa84fe8ae3 0x1fa40d8915f155a 0x19265d78b0f0962 0x3ef2353c4431f79))) (q (q (w 0x12c435384ff1d16 0x1c544f84823975e 0x208c86184fe8e2b 0x208e3538baf0e2a) (w 0x9b40f480131495 0xf5c0d88807051a 0x19244a28823050e 0x1afc4c8864d175e)) (q (w 0x24a407b857113ea 0x42c38a898f0cba 0x271c3f4841113f2 0x54e0a981e983a6) (w 0x4743418af91215 0x1fc44da85e30232 0x3034419837b1d12 0x26d428c88e0851b))))) (q (q (q (q (w 0xc222b8c5770faa 0xbcc28284e1034e 0x275c1d7804113b6 0x9844c888090c7a) (w 0x7a44e3841113f2 0x1c34606855503a6 0x178c21489b48c93 0x20cc7ef86730b52)) (q (w 0x15dc8ce8171181a 0x10444fc89c71322 0x7a4606810b03a6 0x10a42b8890a8853) (w 0x192438a86a709fe 0x74c20889f9138e 0xa3427f44298216 0x26442148945155a))) (q (q (w 0x10444fc87150aee 0x7a47128929138e 0x3034085855503a6 0x54c4fa8baf0c92) (w 0x74c4e3841113f2 0x13fc6b789788217 0x2ab440487150c72 0xdb444f8f7c82a7)) (q (w 0x25e415d8ddf09fe 0xe9c1d989f9155a 0x1a1438a878704c2 0x1b1407b810b12be) (w 0x12120e9c7e9181a 0x227c5568db506da 0xaec40183cf026a 0x310c1b6834a83d3)))) (q (q (q (w 0x2e8c0d981af090a 0xa3638b82bb18c6 0x5043f586e90ba1 0x3a4170834b06a2) (w 0x275c02084c9051a 0x7a44fc8011076a 0x257c4bc82bb0e2a 0x3dc0e9810b13e2)) (q (w 0x303436289290fd2 0x278422082f283d3 0x190c5ed89c713ae 0xa36606870d175e) (w 0x141417984e10611 0xb841938fbc85e7 0x1fc42b2811b0116 0x27847ff85fd0882))) (q (q (w 0x251438681a705e6 0x201c3aa8485129a 0x29cc404828d0e2a 0xea402084c913e2) (w 0xeac085895f13f2 0x1fa407b81d303d2 0x19ca0d3cc0d0d8a 0x1ef424e83e7096e)) (q (w 0x20cc2828b7f1cb6 0x20240d380750f62 0xea44fc8a730082 0x42c38681e90756) (w 0x27c203acc0d03a6 0x2b747fe41a78eaa 0x1d44ed83a70082 0x74e008870d181a))))))))) (q (q (q (q (q (q (q (q (w 0x3dc0a9cdb502a5 0x257c4bc82bb13c2 0x27820f4c7e90216 0x257c4bc82bb02a6) (w 0x11044e541538216 0x7a46068a730d42 0xa2c4e3801113f2 0x1d44ed801103a6)) (q (w 0x2784641870d181a 0x271c66d89a283a7 0x7a660685730b12 0x276c79c81d313f1) (w 0x74e03a8c0d0e1a 0x4a63ea81291369 0x3c4c28784bd0bb1 0xaa448587bb0102))) (q (q (w 0x303438680f70602 0x1d43f4810b12be 0x54a145c1d3007a 0x19340e9828b0752) (w 0x27e2145ca9f13ae 0x74e0e9828b076a 0x278441981090f6d 0x1d4606870d03a6)) (q (w 0x271c76d890a80eb 0x4262b385770b1e 0x1d660686ad00e9 0x26d44d1857d14e5) (w 0x16240f4890b138e 0x30342c685730afe 0x179c1df908883a7 0x2af44fc801113ae)))) (q (q (q (w 0x201c13384fe83d3 0x27e455981b107ae 0x342c0ad8979077e 0x4d44c782fd0e2a) (w 0x42c4af807503a6 0x159421f87808517 0xefc4fc8a9f13ae 0xa2c48580ab007a)) (q (w 0x7a603a81e9138e 0x42240a985e7081d 0x1d44c7864d05fa 0x17420a9c10b12be) (w 0x4a4427f80e50996 0x37f2145c71504c2 0x1b142e689290f8e 0x139c27f86a108fa))) (q (q (w 0xa2c02084c90882 0x195c32c84e902aa 0x7a453982fd0e2a 0x1fc41bb835b181a) (w 0x275c2f3810b12be 0x4403a898f03a6 0x1e1c094428b82a6 0x179c6068b0f128a)) (q (w 0x275c03a898f03a6 0x1b14494428d8022 0xa1414384e90f76 0xa340ad83d70cbe) (w 0xa2c315862f09fe 0x29cc17e87150e1a 0xddc0a98c0d03d2 0x74c4eb85e70fe2))))) (q (q (q (q (w 0x263c008810b12be 0x4342e7428780ea 0x18a42908e170cb2 0x92c1bb8287138e) (w 0x444eb85e70fe2 0x1d44c781d30e2a 0x2e02086c1530682 0x9b40208e830882)) (q (w 0x2ab44e384ff04c2 0x2af45ed81b1100e 0x54c0f4810d13f2 0x42c4af82fd0e2a) (w 0x1172086c075131e 0x1afc0ef845b07e2 0x210446781c11c36 0x54e58a8a4710d2))) (q (q (w 0xaf40a98d791345 0x271c1eb8e83057e 0x2ebc70a81411bbe 0x1c54606878709fe) (w 0x4344f082fd0d0a 0x1d44c78809155a 0x201c0d3810b12be 0x1044c389c682a7)) (q (w 0x11340848577134e 0x271a084c10d13c2 0x4244d18cdb0ad6 0x1d541368e3b128a) (w 0x263c4af8c0d04c2 0x1d408588070e72 0x268c2c18fbc8213 0x271c5908cdb128a)))) (q (q (q (w 0x42427f8baf0282 0x2ab417e8715181a 0x1ce44c7895f1012 0x42603a810b100e) (w 0xbf40848e7302a5 0x1d4085898f12be 0x42c4af82fd0362 0x278203ac075131e)) (q (w 0x27e43b38c0d23de 0x1d6606810d00ea 0x303403a8a6f13e9 0x27d42068efc8213) (w 0xbd475a410d80ea 0x26d4085895f02a7 0x27d43e789450f9a 0x99435141a780ea))) (q (q (w 0x242c0e9c8df131e 0x27843e78945034e 0x1b04085895f021a 0x436606807513ea) (w 0x42c4af86c103a5 0x27d460687cf128a 0x1a470141a780ea 0x275c0d3890b0b0a)) (q (w 0x26d409889451346 0x1edc3e687cf0a1a 0x25e460686c10e1a 0x69e03a89f5021a) (w 0x271c4da8fed1b4d 0x1d44fa8d3d0f9a 0x74e4f0810b12be 0x268c2c58eaf0ab5)))))) (q (q (q (q (q (w 0x278403a89f503a6 0x13420e9c9f91216 0x77e03a89f50fc6 0x1f9c19b8e3b131d) (w 0x251435181ad03be 0x25e40d381d30f9e 0x1c343db84e9021a 0x303403a89f50d82)) (q (w 0x426085895f0212 0x20bc4da87cf2525 0x3034084882d13c2 0x27d43e6807513ea) (w 0x1d660686ad00ea 0x1b44f8887105b9 0x1f2408d8049058e 0x275c702851b1c06))) (q (q (w 0x268c2c180751fde 0x42e63386188213 0x27e4086c0752019 0x74e03a89ee834f) (w 0x3c820efc5f317c1 0x186472c41e98a1a 0x20cc15481e884cb 0x2c541a28fc283d3)) (q (w 0x1f242e78139009e 0x14842ab82730a8e 0x9ce3f8824b0ae6 0x9ca143cf391819) (w 0x27e2139c6290bce 0xa1e0e98287205e 0x4244da85970ab9 0x4902084c90b0022)))) (q (q (q (w 0x212145c9d70022 0x26d2146c0750f9a 0xa1c4c787cd1236 0x1f3c4a2828d13ae) (w 0x142c260866c851b 0xbce1b98dd4858f 0x263a184c011034d 0xa344fa82871326)) (q (w 0xbce17987f087e3 0xc244eb851b136a 0x48da184c287131e 0x157420d868f0776) (w 0x1d417d81d31fde 0x103614689f5089a 0x275a208c5c31011 0x27e420884299c32))) (q (q (w 0x1d418485e30776 0x480c2da4411889a 0x256c7c288091c92 0x1d417d8fef03a6) (w 0x263c14689f5089a 0xd2a22dc979050e 0x27e400889d70b92 0xfc4208897908b6)) (q (w 0xc243f5854b0f8e 0xc44206845a87e3 0x4468189f91216 0x146c2fb89d713c2) (w 0xa1c4c783f1136a 0x1fac2a5828d13ea 0x39cc52443f18612 0x256c6ef8db50362))))) (q (q (q (q (w 0x1f1c0e98fef0e2a 0x1d417d895f05fa 0x263c14689f5089a 0x2084763440d850e) (w 0x26d44f08411953a 0x444eb851b0bce 0xc241f8840d13f2 0x14841454309981a)) (q (w 0xbec0e98fef138e 0x113403a828d13ea 0x1a4c136868e8517 0x31606284ff07e3) (w 0x56c3f8862f06ee 0x145c5af862b0622 0x165c4f0890b0bce 0x275c28d89b50b22))) (q (q (w 0x159c08689f90022 0x3fbc38a828b0612 0xbec143898f03a6 0x113403a828d13ea) (w 0x13ac31780c48517 0xc440ad851716be 0x179c0e98fef0e2a 0x113403a82fb0b12)) (q (w 0xa1c4c7828d13ea 0x271c3f883770252 0x179c5878273128a 0x1c5460687870b12) (w 0x27d4143898f1fde 0x444eb8075051a 0x4242ce8d7e818b 0x113414689f51216)))) (q (q (q (w 0x3144f08c0d1042 0x13fc0de895e8213 0x1a4409a83c30842 0x1ce402081b10d1e) (w 0xc44408908f1e46 0x74c7f787150212 0x27d417d8287131e 0x20842268075051a)) (q (w 0x31660680c513c2 0xddc0ab831107a9 0x13c31f84ff171e 0xfc45b98b1123f6) (w 0x15dc21187c9150e 0x444eb80c5138e 0x263c0e98fef0e2a 0xa344fa82fb050e))) (q (q (w 0x69c145844d00ea 0x41848cb80de809f 0x16c45fa847b07f6 0x31600d82190a1a) (w 0x38483081670469 0x6c2b3829701be 0x263a06fc431086a 0x444eb82871c42)) (q (w 0x242a084c10d13f2 0x159c2c3867502ce 0x208402789a30a1a 0x4a608689f9181a) (w 0x18ac32f8e9b199d 0x1e1c188815b16be 0x263c0278715181a 0x275c2f38109050e))))))) (q (q (q (q (q (q (w 0x69e08689f90022 0x444eb85e705e5 0xa1c4c7810d13f2 0x86614287bc83a7) (w 0x1f544a28d7d161d 0x74c4f0850d1042 0x27e402789a3181a 0x74e143898f021a)) (q (w 0x423c79181290081 0x26d42bf89e11042 0x27e4606856703a6 0x16ac0e94129821a) (w 0x242c09489d5136a 0x13c4d18c0d0f0e 0x4344fc801113ae 0xa1c179898e8253))) (q (q (w 0x143441085a51afa 0x268c60681a713c2 0x4a408689f9009e 0x278420889c6834f) (w 0x69c2b3858d0af6 0x4a408689f9181a 0x37741f9840a834f 0x2c54014887f117a)) (q (w 0x2a9429a85370496 0x17b428d85871c0a 0x42409481a7136a 0x4344fc801113ae) (w 0x13c143898f0e2a 0x263c5878f75009f 0x2144eb85ed050e 0x13c4fa80750a5a)))) (q (q (q (w 0x26d40278d068213 0x1b2455f404f8212 0x19341f58b008213 0x2074408876d0b72) (w 0x3f941df83bd0082 0x187c485410d8b5e 0x16cc4d189ef12be 0x200c2d383a10b5e)) (q (w 0x17b455241298b36 0x43479192a4834f 0x10440e91270762 0x1f2c09483c10786) (w 0x2e6c52e412995fe 0x257c57f890b05ea 0x3f1408685b31dfa 0x4363e78129103a))) (q (q (w 0x1fec2908901138d 0x74e2dc904e8253 0x4a6008812913ad 0x19f468b8779146d) (w 0x27bc09487c90cf6 0x35a400889d71fba 0x74c4bc87cf128a 0x495482741d393e6)) (q (w 0x1f3c4c7904903a6 0x346c4f741d3986e 0x25144c7895f05e2 0xc7482e892912f2) (w 0x33f44e380b71216 0x2514086881d1d96 0x27dc3e7801113ae 0x29a205bc1d30f96))))) (q (q (q (q (w 0x2dc11ad1ef0eda 0x1f2c83840b783a6 0x1db426f866d0bc6 0x10440e9127021a) (w 0x204405b83c10786 0x4a478440b7903a 0x10490892530ef6 0xecc1d883b51736)) (q (w 0x2de05b87cf0756 0x1122086c283214d 0x1d1c8014129807a 0x9ce2f3916683a7) (w 0x18a470b80bf0a8d 0x1b2c55f428b8b1a 0xa5e7b5806e851b 0x364a179c6cb1615))) (q (q (w 0x421a17ac3791aca 0x1d7c382430980f2 0xef6460842c863b 0x11042af814d14f5) (w 0x207c40843c18d42 0xb1c3e684168787 0x74239847b07f6 0x143441686cd0b5e)) (q (w 0xfae06b8674858f 0x20b43f3850d1b3a 0xfc616385af0d9a 0x42e41fd83eb08e5) (w 0x20b43f382c70a1a 0xfae1f885af0d9a 0x2c4c06b8e9d08e5 0x1b3441687e707d6)))) (q (q (q (w 0xfc43e682c70b5e 0xbc261928a81af 0x20b428683f101ae 0x2b444bc40d78d9a) (w 0x1bf413f86a2858f 0x138c24b437f86fe 0x87a1f5c7050e12 0x120c7c643f18156)) (q (w 0x46c06343fb918a 0xfcc6ee40c7822e 0x212c42c8885108e 0x104616087c8881b) (w 0x120a20bc62f0f4d 0x6bc171442187e6 0x13b43158656885b 0x25ac17f89348863))) (q (q (w 0x75e0eb8eaa8893 0x116e2058c550855 0x1176017802b0c49 0x39921fac3f51969) (w 0x2fac40844738d8a 0x5fc64b447d876a 0xc0e16682d10606 0xd040ee8c4d1295)) (q (w 0x12160bf8199058a 0x3bc019823f0f91 0xc1403781a70a62 0x21c443f8485171a) (w 0x216458a8893114a 0xda4181804710ba 0x12c48c782b51a22 0x2c3c5658113146e)))))) (q (q (q (q (q (w 0x1c7436f804e8607 0xad4688885d11d2 0x2b2c0898a370962 0xc0e1818787161e) (w 0xc164da83691c09 0x275a242c17b16d1 0xc0c4c74305860a 0xbbc19b88ee8607)) (q (w 0x24a224ec369056a 0x7c4af81931b12 0x16bc0a991cb1a9a 0xad446f87e71216) (w 0x448a0a9c83106d2 0xb140a986c10d92 0xc0c1828085093a 0x54e3e68cdf136a))) (q (q (w 0x27e20c9c03301dd 0x54c03b430382a6 0x1fa405b848480ef 0x38144e0430580ee) (w 0x54c1b4830513be 0x3e940c0415380ee 0x34144f043058492 0xc0c03b80b7090b)) (q (w 0xc0e86489f280ef 0x433a1a7cc43069d 0x12762e48c7302fe 0xd3e63186e7069d) (w 0x11f2242c0110909 0x7c44da447d9042 0x1a0438b834e83e3 0x13c8f88484869f)))) (q (q (q (w 0x12743e444cb9b6e 0x12c41b482b5069e 0x36dc3f885f305ba 0x132c82742dd86d2) (w 0x3b5c5cf434f86d2 0xecc1a784d1904a 0x1dc4fa434f890a 0x13ae4128b8689d3)) (q (w 0x1f22268c3b309a1 0x348c67a44ed860a 0x1f240c0834b0b8e 0x217444985210af6) (w 0x12c415a8a7d0492 0x17c3f883671b6e 0xda41a784e92456 0x604626898e80bf))) (q (q (w 0xd9c258885d1126 0x36dc53e82490fe2 0xda41a784e92456 0x193430185c90f92) (w 0xd9c15a84b10a5a 0x29f412483690fe2 0x36dc24284e92456 0x1c7227fcacb069e)) (q (w 0x14b430184ff05ba 0x92401488eb0c9a 0xd9c6db84b114fa 0x13a491583690fe2) (w 0x26ea16ec485069e 0x463a242c9d91c0a 0x1f0a019c0330436 0x33d4695867b1f42))))) (q (q (q (q (w 0x2f402f8181135e 0x38142e4886b0f92 0x2b2c023803301de 0x229416e848517a2) (w 0x217444288731126 0xb341b382491096 0x12c4274922b14fa 0x132c1a78db70fe2)) (q (w 0xad416283410022 0x13b2019c07706d2 0x36dc25882b5093a 0x17e1b487f10be6) (w 0x2e34168830d052d 0x216443981e100be 0x17cc33189c11096 0x376c15a85c11c0a))) (q (q (w 0x1e1c3f88db70962 0x17e1b480770066 0x463c5658193047d 0x3be29880630f92) (w 0x221443988a5052e 0xc3408e884b10ba 0x376c15a8b8d05a2 0xda43f88db70962)) (q (w 0x36dc15a80ee8327 0x3be74483690fe2 0x66410dc17f0691 0x3bc166830b047f) (w 0x217443f88751126 0x376c15a8e890246 0x36dc1b487f10962 0x224c11f42dd8326)))) (q (q (q (w 0x12c46ed82b510ba 0x8fe6db83690fe2 0x44e11f81131595 0x64c16e89c103c2) (w 0xcc3c383690fe2 0x3bc16842dd80be 0xda415a81e1047e 0x21fc7448a1300be)) (q (w 0x1e1c4de812310ea 0x17e03b82dd0066 0x64c1b481130fe1 0x193430140ef89d2) (w 0x77418581e306ce 0x376c16284e901de 0xcc3f88db70962 0x3be02f852d06d2))) (q (q (w 0x1f240c081e113f1 0x2b2c2e48893056a 0x36dc25885f310ba 0xcc3c38ddb0fe2) (w 0x27d2089c0ef06d2 0x212c4398297061a 0x17cc0898b8d05a2 0x12c402f852d01de)) (q (w 0xad46db87f11bb6 0x33da02fc07706d2 0x12c402f80ef9a22 0xda416887f1023a) (w 0xad46db804f0dbe 0x1f24373918e8227 0x180a0c9cdb7056a 0x16c4010423f8b92)))))))) (q (q (q (q (q (q (w 0x8fa14bc0d901ba 0xd9c67b81930a62 0xad41858acb059a 0xda43f884b100be) (w 0x64e0898db70492 0xad4186806519ed 0x12c4089824900be 0x242c6db83690fe2)) (q (w 0x36dc02786df09d2 0x172463b860280bf 0x1f248c78acb02fe 0xad43268193060a) (w 0x1fc42588249162a 0x1960898db706d2 0xda43f884b1192d 0x86c0898db70492))) (q (q (w 0xad40328eb703ba 0x1fc449883690226 0x27e42748369056a 0x163c64840338066) (w 0x83c0c5814880cb 0xaa436784750f9e 0xd62089c335105e 0xcb43d74149844a)) (q (w 0x62e705865882ff 0x24e20c9cb550529 0x136c15580410752 0x1ee43db810304e2) (w 0x1d7c39087050e06 0x1a42c28af88437 0x19cc262856e847f 0x20cc1d983b50082)))) (q (q (q (w 0x2dc440342958a16 0x3c01842d1898a 0xaa41998ebe801f 0xc2e282866c85bb) (w 0xf02119c01b0465 0xcd63b88b870fba 0x1b2419a81db138d 0x2dc4f0434f9216)) (q (w 0x15d432c434f869e 0x25744ac85e702b6 0xcd41a7813712a6 0x1b243b883c30212) (w 0x444eb890b016e 0x25a45e69266826f 0x6b4485813713a2 0x204c08486a3066a))) (q (q (w 0x154a084c6c90ee2 0x2dc62789c7185a 0x4de40183a10022 0x8cc5e3926d0e09) (w 0xce453787cf026e 0x71c19a81090f9a 0xf0c35086a30836 0x1b2400880b70ee2)) (q (w 0x1f9c10f883a8213 0x4de3e585a30156 0x3baa119d09d1161 0x4dc27741f183e2) (w 0x27746f989d0826f 0x1dc63e433583e2 0x1f6419a813112f2 0x1f2c3e687cf1dfa))))) (q (q (q (q (w 0x263a09bc9f9026e 0x1f344fc8233251a 0x7ec27742338f96 0xce409b928f0466) (w 0x106c084845f0d92 0x1edc3868202826f 0x421c044802d0a1e 0x30645f38f14805b)) (q (w 0x157c3ee802d010e 0x1f3c3e68efd07be 0x2c410f875f1a7a 0x4c41e3402d8f96) (w 0x1b246c081c7005a 0x10407c87cd0212 0x4c494b402d88be 0x5ec77583de810f))) (q (q (w 0x1f2c3e787cd010e 0x1f7c7ce40878212 0x2c40a281c71ec6 0xb4043859b043e) (w 0x110469e8041003e 0x4dc22f86c9087e 0x24545f889d0805b 0x21e4bc807712d2)) (q (w 0x27e404384a50669 0x1f3c77e8137005a 0x1f2c08487cd01f2 0x1ce408490b4805b) (w 0xb6364802d0d42 0x15946c58a970161 0x29444b89e0810f 0x166c043817b136a)))) (q (q (q (w 0x1a843b980410aba 0x3e477e845f14ea 0x21e36487cb0f9a 0x33f40bd80a50275) (w 0x2263e587cd1dfa 0x5a42cd88311ec5 0x19a408940898112 0x25e403b8efc814b)) (q (w 0x22409887d918fa 0x21c2208041014a 0x1f343e7845f003e 0x3f3203bcd3d005a) (w 0x1de22f80770b46 0x3fe2043c553138d 0x4244fc8fff0212 0x9a4485408980ee))) (q (q (w 0x2964e389d70bda 0x3bf425289b513ee 0x22446f87cb0f9a 0x44e01680770d92) (w 0x44c4bc805f2159 0x1dc3e587cf1dfa 0xb404488df01f2 0x1b44732402d8d92)) (q (w 0xf47da86fc80bf 0x122c01840778076 0x8b411280fd01e6 0x267c2c189ae8113) (w 0x38144ba40f3a082 0x212207cc9711306 0x3f638083cb0506 0x2b82089c6c304b1)))))) (q (q (q (w 0x16842ae4137864a 0x3e6a0a2c4390277 0x80e1d781fb94e6 0x24a2119c6b91659) (w 0x5c42a0426980b2 0xfbc12b82ac866b 0x9a689c82688673 0x19ba1a7c8252359)) (q (w 0xb9a1b3c5070c12 0x291a173c51b0bca 0xa3c6e843c19ad6 0x1fb43f78799023e) (w 0x321c4be902b0e1a 0x1aec42688d109ee 0x25fc5d7844311b2 0x260c4b9891d12e2))) (q (q (w 0x4f2147c26107a2 0x339c1a483510222 0x1f240188187046e 0x153403e8885114a) (w 0x37ac06e885b0072 0x377c088c08b155a 0xaec5978ba3100e 0x9842e082c5051e)) (w 0x11344fc832d074e 0x46bc3ea864d00b2 0x9a40b885b106ce 0x9ec7d312be))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,224854557343762),(4,981874339568910491),(5,954870335467126933),(7,7527145383217088184475),(8,2089179),(10,213307940339721),(19,117655865073749),(20,224855228514332),(22,136904970133673),(25,8389091381),(26,30146615845181663144001649294737274715635636731925),(27,117661972242521),(28,222656339492894),(33,13020446739),(39,15704498285),(41,3357690259822614855699),(42,106663500767381),(43,116558635663509),(44,905329640121639065),(45,4868365159487937339417254643966105),(47,77380144857966262361792681),(50,36573843326437971049390105),(51,3394597273064513445913),(56,7896161332229927804992),(57,873787398689071253),(58,128658363621485),(59,9371810783939551117471),(60,873797844385112213),(61,1080990367828877417),(63,309521583996816490511754338359),(64,596757225156414555084433989785),(65,878300893853974677),(66,136904634491092),(67,963822003210043462),(68,8670884048183659585691),(73,252231819058225183),(74,569512871077555099568922353746),(81,8634121188616904990914),(82,8043744270028894806069),(83,8744815164409612288203),(87,873798943896756375),(88,968380583385489559),(89,1071984270166769703),(91,17114800353),(92,117658684162199),(93,9371810782835945480300),(96,3579051192005664382998),(97,4464440851152175808532),(98,4888635186667774761822311968743577),(99,3246901707338422624264),(103,972895730837864601),(105,8781690621113876734121),(106,1117019715409215577),(107,9187564039926101573800),(111,315819425401255356970568266193768551751769),(113,58829375463459),(119,309518863766161909756258041884),(120,1148547663124029642),(121,963886881912594521),(123,1135035760232996921),(124,9298140914429096067130),(126,5152313940969350606445678016520350),(127,1053937981793280162),(129,9445818464107142906029),(130,1121524964774281385),(131,1157557611157397679),(132,1148554809949610153),(133,5192893617573557325527650999599297),(134,16040706199),(136,728002489986494056965131454480539175843461582086704716769065804480535),(137,9445818460257040015535),(138,3247018816874069032989),(144,22972025817643301749407765),(145,1747465382480486459),(146,9445809449759787311264),(148,9445813953359414624415),(149,77379554463061318086934680),(152,136903896236219),(155,968374536541331609),(157,118210990489753),(158,345764273771432531929887684928569389293689),(161,8855392002072592121945),(162,127008023060633),(164,1058449279075852442),(169,1121512863836889141),(174,1349333935835602666158116729670945336230903832),(175,713082479246378746993755521048),(177,55617340025842873998188680),(186,123156108107928),(187,1144016572148727959),(189,1135030266031145053),(190,9445746396616023613464),(191,72846082535912671397937305),(192,1315105519970877477),(193,299612622815296848984749260846),(194,1148544912062865577),(197,831929559901807484198086836256),(201,91883048272648485057429544),(203,22972025781609006702493714),(206,1085482422651699358),(211,562999986905161787),(212,38388006940721396436082718),(213,119861130461267),(216,68723839270941),(218,100067638526034),(220,441400597942820917),(223,4706088541220902511881684694409369),(225,31132533399492327435911186),(228,1040449724912951465),(231,8523323606392395554974),(233,1765473183786131486),(235,69521167552051121539530905),(236,126456052383911),(237,436899197472923673),(239,68725584076829),(240,1080933733517140009),(241,1144037462735388731),(243,6166129849513340479509106300059656),(244,8892393616748611903657),(245,7971266772260842652904284846538780),(246,2535541388933966876749973437087772),(247,5111761499046967572088906058498072),(248,981901279885688957),(249,136904902926505),(250,4464621025928227135520),(251,1117010368755073113),(252,1135026958771068948),(253,8892375605648637223070),(254,8781695141196648079410),(255,1080992568865448047),(256,9371999958216127406176),(257,8892375605648637305015),(265,68727060734029),(268,9445818464107209818161),(269,77380587593334282598015144),(270,8486466160788306116696),(271,136904298913942),(276,127008090284227),(280,574474001295427046650863141000),(281,4464621033075992436809),(282,140203907621051),(284,61662338072320388378099860),(285,4464535452037144829983),(287,3136275284443231682585),(288,1153054011597389999),(290,4685981958660092715053),(295,1764757822353009011388302630338588),(296,56630956286002),(298,132506654990537),(300,9445818460808339390639),(301,105564391546937),(303,1044962121572950199),(306,9445818456958840676524),(308,60755643698602216168300601),(309,117661368910023),(313,563003285842599981),(315,4686017989107922690089),(318,8707921659766498492578),(323,128655813484653),(324,4685981958660092715049),(325,36573585126074031523700757),(326,1071983718397567145),(328,34155032438498081972142108),(330,77077913344498766945058976),(331,68008866511834724789567636),(332,8302003213204337139848),(335,119687751670344212768243742),(342,633897842784581568847280406688),(343,299612622593935913504171548713),(344,61662338058802992224895112),(353,819750801170038951),(355,1144046259231064117),(360,77380144781389675802001535),(366,8892235973167320187033),(371,544988887333380116),(377,69822882502625414641688712),(378,563004383005417517),(380,131957099831388),(381,126457259958377),(385,140754603040880),(386,4021836106215918444572),(388,7158151941202839290006),(389,9445818456959310561487),(398,1085497268340842666),(401,1035881246716780617),(403,4464548965584805978132),(407,17047617766),(410,8892344074403931758745),(412,633897844407917567531686363296),(413,309508586679025420711510655004),(414,9298113881829974696000),(417,70126220865768382243831944),(419,534942657930223198881864003828335069560862),(423,9408924968810616201369),(426,42540184500305789576100482492153725096),(427,7084306412612870471737),(431,118210990170265),(432,1769956439361036347),(433,255041340828965975295919538206),(435,8302021240248707129504),(447,628943666177771384689799905450),(449,112163139592379),(450,1013428127551529110),(453,112162871140533),(455,139101912670395),(456,112163139592373),(457,116556621914203),(458,7896044216645021261862),(459,633901773564549400996802396320),(461,923343489412317364),(462,9298023806544864845878),(463,14228742341),(464,117661972283475),(465,1008923978503028819),(478,14647174208971610841154),(480,973058653979604432237592125468),(483,139650863153334),(484,32989308706842),(493,123153691680859),(496,544971292999606310),(497,8671014676764122488990),(498,9371810782835945480253),(500,2066283061175761682441),(501,8707921668563799654570),(502,2089050),(504,1121520016703086745),(506,4631060530),(509,7890166852870213050042148180213786),(510,7822257225510265978945),(515,15287907014045036314686852411689238546),(518,125239032658703183214094897747641415933970),(519,1032282),(520,53881573171235),(521,8892393620595224207441),(523,3579078226249960136735),(526,279807093823562058353214734354),(528,12175328513094859710533),(530,8302025739450019487897),(531,12175328522440708546626),(532,8486493184586101096538),(534,2066283061725517602838),(535,6693504686254801415542853827993619),(536,4169401060405856108623),(545,572023678968701007),(547,123159530381401),(548,9371765736944067092537),(549,1085494518219350169),(551,3394583760616297144391),(552,72846340961481333786484887),(553,9445746396615688069279),(554,9372081013107238641757),(556,18611301549298688783222800738016280584),(557,30830486434561701509111874),(558,1135028616763703469),(560,14647178710371409477650),(561,1040455223410761878),(562,58829711106098),(563,572017631654731799),(564,140204444623035),(565,1117015867118518361),(566,1139541563380555949),(567,72846082639502610794053768),(568,968384433890967710),(569,77380144857966264375058601),(571,8892402623947866644649),(574,1148550411903049921),(576,8892344063958369771673),(580,4612100399626388611098),(589,4686036006804967399483),(592,544996034964021289),(596,29017651170518961557438492),(605,544992185331146793),(616,140203504967873),(618,29017724957496355705962526),(619,1071983719337214135),(629,1148547113099731137),(631,1040449724778659998),(632,152463782291854858512161183645830108921881),(633,4685981954812272091213),(636,5192925804921273150664215358734510),(638,29319919527920164816961613),(644,38388006940714797420085278),(649,68726657818669),(654,31132976175410885589000222),(657,139651869835446),(658,136352864542825),(661,14757800630218742456355),(663,26901735806749787940102194),(670,9372081019710080008285),(671,136355549610089),(673,4685936915517463502921),(674,140754603040955),(679,3210107306630955065382),(689,9187528014422650347573),(700,8892344074404401520797),(704,118780208786939292567109650),(714,113812339900598),(726,15033426011),(734,972895720971894839),(745,963872587053187123),(746,232760233584327519685652611106),(747,8892389092256921264297),(751,4464535454236302303257),(756,3579091738697908314141),(764,3579064713801609158685),(769,29017651170518961221894172),(770,37480242601799905119141916),(776,3579064714901120802847),(777,8670893063630996660410),(780,123709890928812),(782,139103322218668),(784,1135030266232520916),(785,391848905400533017),(792,72846377854951337586122914),(794,671105070062567509),(800,69825901322319),(802,69826572378191),(805,1085498367583838409),(807,5192910949640395834671003363180696),(808,3579096243395906469944),(818,596758434229893701691321483425),(819,9298167939327274745951),(821,136350717059177),(833,9445746396616023613593),(837,3800475174583698645014),(842,3837314627233580130374),(843,1085496718316200105),(844,1058449279075770522),(845,77380144857965714686615757),(846,8892389116999288594608),(847,4464521941238262718495),(856,4169459613245976797225),(859,17047617770),(862,70730425489613121574019180),(873,409875950307254349),(875,596756921522908011636685324451),(881,136355549347945),(882,74961924220793590903931030),(891,1148557008972816567),(892,9371765728147974070329),(893,572019281995980887),(894,76773873942032803559751850),(896,139651869835450),(905,9371990951564078923937),(911,4575283480918569091100),(915,139104127639708),(916,69521499237614443184046118),(918,9335137999114458497217),(919,138554573168874),(920,130857655681133),(925,8781708644858772078762),(926,139654084771951),(927,382836758209134611),(928,4685909894469521760281),(935,72846340749793457857699976),(936,1058472920455176358),(941,33854018603831621241389086),(942,38085258972482823352860702),(946,8892389109849510027427),(949,105565331071033),(951,129758144356522),(955,544985588395778121),(959,4888650045273935996549749370355880),(961,3800466178381640802377),(962,127008023060630),(973,9335115474518916210876),(975,140203907702908),(976,72846082535912671397879968),(977,15905824860),(978,77379554481075717200683161),(980,8523364142088851988633),(983,72846082535912671599263897),(986,14362337377),(1008,4464494916890578559001),(1010,15034138751),(1018,127558852665547),(1019,153825908923963983400827662629241190858780),(1020,14227824723),(1023,210473383425532540429361463324),(1029,69826371051551),(1030,76775423657683429792481378),(1034,140204713058539),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,391845606932799513),(1059,218257487577106),(1061,220457182003228),(1062,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,1040449724912836771),(1072,213860246470686),(1073,1013423178809458849),(1074,217708537167902),(1075,3186967),(1079,3219733),(1080,3252501),(1084,3252503),(1086,3350807),(1088,3219739),(1089,572015983461146715),(1095,3219749),(1098,3219755),(1100,3252519),(1102,3219787),(1105,116556622037089),(1107,391843957598232595),(1108,119989688071935325381255209),(1113,127558852591743),(1114,274851404030367040695859347509),(1117,463906499706937385),(1119,572010485164736543),(1120,3252551),(1122,3187019),(1123,213863535304734),(1124,139654084771967),(1129,4685954921666749644828),(1130,1139534415615500477),(1131,83571004612693),(1132,563016479713960013),(1135,1121523865665151129),(1136,4612082381929343852569),(1137,9298240007917838893258),(1138,544992183720534057),(1142,8892393622246505341086),(1144,77380587593328782959190185),(1145,1751961284318208030),(1146,123159933067357),(1147,123155503849561),(1148,756688308402659385),(1150,7896044199604805869626),(1153,4685909892269961912351),(1158,1044962120096473257),(1161,140203236532417),(1165,562999986905161781),(1167,8523571231),(1169,6612318097158036910111605876342806),(1175,596759038729724008855957414057),(1180,77380144844453266469634219),(1181,391848905669009433),(1197,4685941425714898788425),(1200,572023676820955167),(1203,10625896596390231154716),(1207,127008090284239),(1216,65289410719595254227607702),(1219,1040455223410860239),(1237,1040449723704877209),(1238,8892393620597372223615),(1249,8523364136591159443609),(1253,1085494517615108254),(1255,1008927826593300680),(1258,4612190471619338739736),(1261,72846488539946320928448670),(1291,1117015867253227609),(1292,123159664599129),(1293,136355549855849),(1298,864791195288543289),(1299,986394983572717723),(1300,972895730301067417),(1301,9408924974860211888323),(1302,215509513912350),(1303,2877989338365145890834),(1304,31132717844420014532444178),(1306,127008090284233),(1307,68726725025845),(1310,210472778704296257388619669522),(1312,3394597273064513642521),(1315,216059135492124),(1316,2878034374362090684444),(1319,140203773485214),(1320,1058466873409495212),(1321,8744815139666842198179),(1322,1085498367852109997),(1324,23576857711881583510011934),(1325,463901551636135977),(1332,17114448059),(1336,1044962120767660190),(1337,132507192058014),(1340,9371954913422955184198),(1341,127558852657310),(1343,9445746393866909065376),(1345,179775386009630),(1349,68725987041340),(1350,8523751527),(1351,139101912703165),(1352,17114341434),(1356,292766414929281066),(1357,77380144655277889508679840),(1358,123709488275606),(1359,8523620443),(1360,127008023011478),(1362,68725651284027),(1363,69826572460111),(1364,572005537026818127),(1366,1040463),(1367,139104396091548),(1368,123709488177302),(1369,572010484896227360),(1370,69826169757775),(1371,13825794206),(1372,1071984270166909129),(1374,8523620439),(1376,77380587593332631518388400),(1377,69825901371471),(1378,252231819259576340),(1379,1035941177416278213),(1382,4058752127208774099017),(1385,130857454854183),(1388,1040432681274597526),(1389,8523287544602980450359),(1390,1085495069049020623),(1398,75263934278727468076679304),(1401,9445818460806728736944),(1402,118211527385238),(1403,26599061508380724706877460),(1409,968387181864665239),(1410,1067481769648562348),(1411,1139534415279956125),(1413,70126220762173494508462216),(1415,68725651284021),(1418,213310356422684),(1420,544971292999589924),(1421,265743167897444377),(1422,8523702375),(1424,30790016999446),(1425,25692736168629817238134812),(1426,8855491124150112944236),(1427,77378373745326066475860128),(1429,4169450606599229481008),(1431,32439351566358),(1432,69826371133527),(1433,8634112172071532355688),(1436,1044962120432017571),(1437,1040445327000658083),(1438,414379550068875284),(1440,69826572542046),(1441,436899197473169488),(1442,414379550068875332),(1445,3468384250458863493145),(1446,3579091739248066830361),(1447,279805884750127966435708051464),(1448,954852741670437013),(1449,4464526443738177118233),(1450,8523751471),(1452,4169401061505434820681),(1453,4058752127208773836841),(1454,3136198723250170396697),(1455,4464548966684787482649),(1456,562985691240636452),(1457,4464621025928227291209),(1460,68725651234869),(1466,31133049939862585287827506),(1467,69826572509278),(1468,1958015),(1469,1071984270166532259),(1470,140204713058535),(1471,8523409190180558913694),(1472,14430027799),(1473,127008023158985),(1474,5638809479717638263097731842293784),(1475,140754603040999),(1476,4169450606598088564777),(1478,270248416993779748),(1482,14430027935),(1484,140201558548638),(1485,102266796671027),(1488,53882177364018),(1489,32439351566374),(1491,8633941019887496151101),(1493,4612194984016065863753),(1494,38387859321729511347200025),(1495,8523538463),(1496,563003286044213277),(1497,167680758104094),(1499,72846562326919315621159088),(1501,1058459725174702275),(1502,69826371133531),(1504,495453140528062499),(1505,68726725288027),(1514,572007186361409606),(1515,963883583579685063),(1517,8523620383),(1518,499930348655099951),(1521,68725986730013),(1522,9335119983616437264545),(1523,132507057873052),(1524,1058458075168858268),(1525,132507192090782),(1526,9445818456959310471328),(1527,963886874597425235),(1532,9445818463007429746864),(1533,77378373745326615895974041),(1548,1085498367852232860),(1549,8892402629444485013660),(1551,4464440855001540362265),(1552,819747501359702073),(1553,3468384250458058186777),(1555,562985691509096496),(1556,1144037465285902431),(1557,864790095776915513),(1558,123159933796447),(1559,18777313066954026843215237302056058903),(1560,22971951954095916701679640),(1561,153387106943006),(1562,29924308632735136520658997),(1565,53881573171253),(1566,2804229396314603143186),(1567,123159665344601),(1569,27505866598602031528951835),(1571,1008921229187940551),(1572,628946083771255289301821489264),(1574,508942495980625961),(1575,1008923978503880793),(1581,508942496047759401),(1582,90068884541281916531621925),(1583,1080956278068961333),(1585,58829979541554),(1586,118761685704857),(1587,77380144857966262831554733),(1588,109962438058089),(1590,445906946550833172),(1591,6612323053149471331787553427234824),(1592,7084369478402897322069),(1593,218259165700130),(1596,2072696),(1597,436899197338689561),(1599,544967994061987881),(1600,1769967986112372780),(1602,17047437409),(1603,8523751531),(1604,113262651170974),(1605,1085496718383702214),(1606,1040449724912951449),(1607,2072660),(1609,31434764786843090300485657),(1612,3136239257296285614109),(1613,382838407678042141),(1615,423386749323616278),(1617,131957099847791),(1619,572010485164736591),(1620,1040449724912705686),(1621,2251560415268212268012421228199954),(1622,414379549934395411),(1623,20106541040451789477260398259482116124),(1624,103914251182130),(1625,23576414872910430543773720),(1627,3394597273064513757234),(1630,1085491219281576092),(1635,972895720770560050),(1636,102266125508775),(1638,216059739791394),(1642,1071983719337238694),(1643,1144053408606781499),(1645,1085498367583903945),(1646,968384434159337630),(1648,423388948615307290),(1649,69825901289551),(1651,90069069184355891866329122),(1652,72846082657525256110481568),(1654,14499483147946537852953),(1655,117656267776091),(1656,423386749323141139),(1657,391843957598208031),(1659,4132561623149539852316),(1660,1148547113099509926),(1661,172884213550882510722986643721084022784024),(1663,77380144848956864553558189),(1664,423386749323091987),(1665,123709488029849),(1668,69826572410959),(1671,986394981894971547),(1672,68723436568621),(1673,130857723322411),(1675,35738087759898),(1676,572025876515323957),(1678,986394981894955163),(1680,130857454583910),(1683,819754091986477094),(1684,436900846807654432),(1686,131407411994782),(1687,1058472919313989790),(1689,4169401061505099178013),(1691,1040449724778815671),(1692,92367097372725),(1693,1053954476615459010),(1696,12027736557651680100423),(1698,423386749323616326),(1699,131956831412335),(1700,4612194985665399988265),(1701,423386749323485251),(1702,3136216737648679919641),(1704,10256777031044749778965),(1705,414381199403425860),(1706,4169459613798484254789),(1710,118210990366873),(1711,13826007223),(1713,968380584794800279),(1715,68727060570157),(1716,68727060521005),(1718,68725651234845),(1719,68725986779165),(1720,68727060832333),(1721,1747465382480584763),(1722,33249297426092078463115334),(1723,58830784970802),(1724,127008694264009),(1728,1085496718383702182),(1729,633898146602654643219580125360),(1731,75263934175139728844816520),(1733,100065961246871),(1735,31132865472416350567022617),(1743,138554371817629),(1747,3579091736499086352409),(1748,1139543212849717450),(1752,1085496718316462281),(1753,1062978720179380399),(1754,571987942693027887),(1755,68726724976693),(1756,4169401060405856100425),(1758,396364601669165085),(1759,396364601669328973),(1760,140204713033953),(1762,544986138285875220),(1763,279807698175818430521299845167),(1764,414381199403425812),(1765,4464494904794943995929),(1767,653658939767295677173799763988),(1768,22971952030670855738851356),(1772,252231819058208793),(1773,68727060471853),(1774,698225990808482368784529850389),(1775,571987942693027871),(1777,1751970081485447198),(1779,1121528811856863385),(1783,846779545894019226),(1785,8523571287),(1787,436884902009831453),(1788,436884901741371421),(1789,292764765661839405),(1793,562999987106652180),(1794,68725584339004),(1795,1153045214430625825),(1798,55829847710362621287046497584428687385),(1800,9408852906269245710489),(1801,131954281685164),(1802,8523096095),(1807,572007186361409558),(1808,68725584175133),(1810,1085498367583641769),(1811,117658147291287),(1815,4685909894469522219088),(1816,544968543952085028),(1818,69826371084375),(1819,69521130672074322757730360),(1821,35737819324454),(1822,4132561623149070090268),(1825,72846082657525255842046112),(1827,7932915187347213328423),(1829,76473450484245892672528553),(1831,140754603008193),(1832,140204712976577),(1835,132506654728361),(1836,9445818456959310536905),(1841,9371999958215322099796),(1846,8486466160788306337886),(1847,68726725288021),(1849,59927746248749),(1854,68726725025851),(1855,8523669551),(1856,71939756799786716026855506),(1857,544971292731031574),(1858,4612082381929344245833),(1859,562985691307679776),(1860,68725181423645),(1861,68725181521949),(1862,572025879736836155),(1864,4685936915517530628169),(1865,1139543211641413805),(1866,126457461932231),(1867,117659959459992),(1868,490945691603542048),(1871,116561924366499),(1873,1071986469458370723),(1874,11476992165),(1875,544988887333396502),(1876,3837197517698202148902),(1877,968374537346662553),(1878,572019282264465495),(1879,4686035998008068997200),(1880,563003285842698299),(1884,981901275388805217),(1885,118761685704863),(1889,17114448055),(1890,1044962119492493478),(1892,9298212978621948969053),(1894,1080994766009639021),(1895,113262651203735),(1898,118761685901513),(1899,140754603040975),(1900,53881908928562),(1901,118761685508249),(1906,35893517129199707563795977033854673032),(1908,105561505628213),(1909,105565196886108),(1913,102265051635863),(1914,102262970744885),(1916,1058459173740961950),(1917,1135030266232471725),(1918,2039860),(1919,9187564039926839845057),(1921,1071984270166646959),(1923,70126220762172394527023240),(1924,128658296160306),(1925,864788446912536744),(1926,9445746396616224940191),(1927,140754603008187),(1928,873787398823288983),(1929,123159329726664),(1932,76473450493249244509110465),(1933,53881573171255),(1938,441402796966109239),(1939,60755311630180695435149465),(1940,72846562344937564031951017),(1941,109959283810407),(1942,9371999958213174616116),(1943,7969961827575354810521),(1948,17114734785),(1949,68726725238869),(1951,8892398120349514530976),(1952,963877533245440151),(1954,544971292999589936),(1956,932356736383549611),(1957,119860459299015),(1962,819742003801809045),(1967,1139541563380416668),(1968,1067454278904684692),(1969,77380107905920325006196896),(1971,8486511180289757937703),(1972,31132533394994226776055830),(1977,1085494517682479270),(1979,32946032777861764011687964),(1980,126455112474729),(1982,4685977456161453359134),(1983,7896071247043240837177),(1990,562999986905235482),(1993,72846562344937562890952873),(1994,56826302738952798155849876),(1999,1040432131384615062),(2000,140203236450487),(2003,633898146676441610717519790248),(2005,1085494516742807721),(2006,1040437629076971670),(2007,1071983719337189542),(2010,13825958071),(2011,1040449724778766519),(2012,900803496478711893),(2016,118211795869897),(2019,1071983718196240535),(2020,544997681681367081),(2022,1040450275608215705),(2023,6936804533563641110676),(2025,9408897951063156121801),(2026,14352008288843187314722),(2027,544988887333396550),(2030,12215287859),(2031,8892344072205378265241),(2032,117659959255191),(2033,1144019870683553950),(2036,963886880704323638),(2037,32946106618881253572853788),(2039,15705358435),(2040,123159530414173),(2041,140204713058487),(2043,139653010866271),(2044,2080862),(2045,136354475982937),(2046,17047486678),(2047,123159664648287),(2050,8486511197879192567903),(2051,9372081019710214209631),(2053,128658296529007),(2054,15705358463),(2055,17047568614),(2056,123159530414188),(2058,77078319276470424458494135),(2060,1058472919582498986),(2065,1144037463138140328),(2066,72543445194081598597414971),(2068,596759038692803501859083255964),(2069,15839617199),(2071,15704514663),(2076,138554573144173),(2077,12483723315),(2078,105564391481393),(2082,71335294173754012357468323),(2083,98964435640381),(2084,105565196886077),(2085,123153423212629),(2086,140754603040961),(2087,131957099831356),(2091,76473450493255290950525104),(2096,873797844385079445),(2097,76775645045663053291045066),(2098,68010010412641923806544030),(2099,100065759666233),(2100,100067638714425),(2102,1058466873409388702),(2108,544986138285875268),(2113,139651869786294),(2114,117656267792479),(2115,873787398487720084),(2116,105565599539292),(2117,106663500832916),(2118,1117010369560379481),(2119,17181958319),(2122,1144042963649331284),(2125,76775644937549720843518036),(2128,544992183452057641),(2130,71335294173757310892351652),(2132,105561505759285),(2135,495455339820146730),(2137,1062952877897916580),(2138,2080878),(2142,72846488535439421625344175),(2144,1085480772847411358),(2149,77380144857966262831407275),(2150,8781713157804248031390),(2152,72846082657525255842046111),(2155,8855301948775836131449),(2158,1071986469458272429),(2165,788223404620939427),(2168,2081007),(2172,8265105231898758324310),(2180,8265105217605241397306),(2184,9298167936026860560442),(2185,106663500800151),(2187,864793395117138012),(2189,9298240000219713241181),(2190,9298167937128117018710),(2194,1080966177231274111),(2199,8486466160783004581977),(2200,8707921675710759395486),(2201,8634085149369223168093),(2203,5030634336814744703033625426854081),(2204,100063678767145),(2205,6715371508047794724962),(2206,123159530938493),(2207,116561655308377),(2208,1008922878186299481),(2209,12684599404),(2213,116561655562329),(2214,8265096208206829166646),(2217,121510263587013),(2218,100066833408057),(2224,8633923006041897058458),(2230,1058473471284469929),(2232,8892344071655622451353),(2234,314474552489445781036144640044),(2235,968384434159493303),(2238,7933005284634569171102),(2240,140203773485243),(2244,13826007227),(2245,626470505776470891033460605081),(2246,810731503931039785),(2248,105561505374267),(2249,128107534688406),(2250,495453140528324675),(2253,8634112156673470488634),(2254,1085491219281748151),(2256,16107167847),(2258,53881573138485),(2259,9445818456959310553289),(2260,105563922063512),(2261,9445872506202152771771),(2263,1085491218744877209),(2264,562998337772101661),(2265,7869852254105567559573379048079392),(2266,1008922877649961085),(2267,4685909895569033789471),(2274,9298240007367345021140),(2275,77379554359467530467483801),(2276,8154307658476785270941),(2278,71335294313368899676373162),(2279,572025880273494069),(2281,968380583385440407),(2282,68726725288013),(2283,15436079217),(2284,16108011647),(2285,1058448727910678691),(2286,66524144902166),(2288,8301940156211544694937),(2292,1153060608667254845),(2293,3136320327037581959197),(2294,10625756950164750401559),(2296,140203907703009),(2301,31435871780657390867111959),(2304,131955422748872),(2307,105565599539308),(2309,8892344068356080902325),(2312,140204444573889),(2314,14832083052),(2316,7121289988698977624212),(2318,972878685253345416),(2322,9445818460807668277424),(2323,1071985918628978861),(2326,105565196853305),(2329,8855391985029557723223),(2330,123709488275654),(2331,139653682085999),(2332,9371999949412451016790),(2333,12482699315),(2338,878301993499820183),(2339,963862687757639720),(2341,2072628),(2342,139654083764327),(2348,1153058407294771353),(2349,3394597273064513642525),(2350,9445746396615218028697),(2352,616562149537548458132774264968),(2353,7084234318181099282482),(2354,9445854480807251943593),(2356,6715299441656589901906),(2365,18777576763039185889032050067512737820),(2366,508942495779250208),(2368,103915929796773),(2370,2804229396314603225116),(2372,1008875041712513077),(2375,1121528813467279513),(2376,103366643802266),(2377,864790092891037781),(2380,113262248517790),(2385,105561505759291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36d45d18111100d 0xcb415d89f9165e 0x46c41e041118b82 0x213451688d109ee) (w 0x110c2b688d90d76 0x24744b8897f16aa 0x4444c1898512e6 0xa3e09a83a90223)) (q (w 0x3747528fe106b1 0x37144e343c185b2 0xcb41e0805d136a 0x104280866f0bc6) (w 0x46bc1c887d3051e 0x257c32687d506ce 0x4f4226805904d2 0x377a09ec1710b62))) (q (q (w 0x27e45d7828f8ba6 0x164226813d0222 0x1f54326895f04d2 0x5c41b387d3235e) (w 0x18d406e41118b62 0x15b470f808b13ee 0x27e44e389b513ae 0x1f540888171065a)) (q (w 0x572088c7d30b62 0x4f62f4861111ca 0x5760888c291ff1 0xd9e4d78abd1365) (w 0x2d141fb8dbf0815 0x218445b8ed91c5e 0xf066da8ddf194e 0x14d41fa84af0815)))) (q (q (q (w 0x333404f842c8787 0x274473783c30a3e 0x22dc43c83c1124a 0x329c4308865145a) (w 0x3faa1e0cdb51bbe 0x23643f887ed2362 0xf044e289eb0886 0x47321e0cddf1b6a)) (q (w 0x3e547528765238a 0x14dc4bc805d05b2 0xd9c1e087c70576 0x1f6450b85e31df6) (w 0x1ce49138a5087bf 0xea41d388070082 0xf0415d8979085b 0xaec216911088bf))) (q (q (w 0x1b47ff8d00885b 0x10b46da886110da 0x110c5d782c5023a 0x47688e87d9142e) (w 0x2962216c0991245 0x110c5d78db507ea 0x28b42c08a7887eb 0x41b223ac2bf057a)) (q (w 0x44441d4847504c2 0x14e425683f50576 0x110c5d78519023a 0x285c1ef845f223a) (w 0x4761b3844d0fb2 0xaec1a580e50bb9 0x260a1a5c5e32222 0xd9c3f883c10576))))) (q (q (q (q (w 0xe441c0848d0696 0x285c226811d06b6 0xa1c3f6411d8fb2 0x11d2143c809200e) (w 0x1d546f1886d00da 0x285c05e82c5100e 0x2ebc30082bf0fb2 0x2aa455e89b313d6)) (q (w 0x44743ec8a170f8e 0x10b4423434b9d92 0x19e442688651186 0x3b6422185190d02) (w 0x46ca1b3cdb5175e 0x17ec3a98de31966 0x3ab43198b310bfa 0x11941b389b3137e))) (q (q (w 0x3b245d7834b1b6a 0x1f4c08e8287223a 0x11343ec8a1713f2 0x16419680bd07a2) (w 0x574088895f04d2 0x48cc4e641118faa 0xab422e8670823b 0x141c708415d8022)) (q (w 0x20941a7815d0722 0x16419681710b62 0x4f44f5415d8faa 0x277449989d1137e) (w 0x5ec3ec8a170356 0x3e43f88667027b 0xf0c4d940f982f6 0x1c640148c2f117a)))) (q (q (q (w 0x22f41e142878aae 0xd2e4d782ad8052 0x35a41b68719050e 0x285c0d5813d0fda) (w 0x3e415d817b0fb2 0x18a44d9413d8682 0xd2c15682879362 0x1fb46b4836d0e32)) (q (w 0xaec07c813d0cce 0x1f6450b81ab0682 0xf440f78a9102f6 0x4f63ec8a170022) (w 0x7be0d981bd1255 0x1b432c8537050d 0xa1e430886d1966 0xa1c01281170315))) (q (q (w 0x2640f78861119a 0x3dcc7b38e370c22 0xaec5d182e1035a 0x1f6450b81ab089a) (w 0x1044bc84c90f0e 0xeac07c83b3076a 0x11340ae817b027a 0x16405e82c507a2)) (q (w 0x257c08887d50022 0x339a07cc7d304d2 0x1f241e48351047a 0xe4028804d114a) (w 0x36d46ef84d91956 0xaec4038809165e 0x4460008caa80a3 0x20240288ddf09b2)))))) (q (q (q (q (q (w 0x27e44bc82bb100e 0x4f41d4917c827b 0x152c4af8269017a 0x4ee09d80f8827b) (w 0x15741af84351731 0x3a7c0d2415d8b42 0x3e40ae813c8317 0x3242af40f98276)) (q (w 0x4ee36583e28193 0xaba09ec8091405 0xbb20aec5770846 0x90415540b98172) (w 0x160c4d141a58f7a 0x1d603a87ec8357 0x35e9478de701ad 0xa7a0f7c2230061))) (q (q (w 0x1f1417f84a11152 0xa1e02787ec84d3 0x4a4214fc11f0c05 0x11047b142ad8716) (w 0x3f2449442af8aba 0x242c47b8b4c8697 0x20244a7434f93c2 0x29cc781804086cf)) (q (w 0x4461643b395ba 0xf061988fce876b 0xf0e01f876d0efd 0x1e6a1e4c72b1001) (w 0x3c4406d43df951e 0x10ec83140db82ce 0xea45f543e387fe 0x10b63a48a2c87eb)))) (q (q (q (w 0x1b0c3b381131f4d 0x31636880c488bb 0x83222fc7430d61 0x11e2105c20b04a6) (w 0x1fc2106c4370a06 0x10ec5dd425391ea 0x11e61288b7488eb 0x28f21dac3b51fed)) (q (w 0x9e4161448580c6 0x10dc219873b04f3 0x443b886a30d42 0x54c4bc41098212) (w 0xb0e5bb89ee82a7 0x7ca21bca9f13f1 0x2143e781e3005a 0x3214296813112f2))) (q (q (w 0x10dc4f041f393c2 0x11c08780ec886f 0x43e8248e0481db 0xec400889d70f9e) (w 0x30d45a1448b83e6 0x21a24ec5691a8a 0x1a8420d852d189e 0x4240278eb8810f)) (q (w 0x444f0852d0d8e 0x3bd2084c48b03e6 0x7cc4f085f71e1e 0x1f6c04344a59dfa) (w 0x146c1da84a5101e 0x4240f9801113ae 0x3ebc39d8286810f 0xfc3be827f04f6))))) (q (q (q (q (w 0x17dc04385a31f9a 0xfe0f9801113c2 0x122c01f87cf18e1 0xfc40f8e4e807f) (w 0x369c485403f83e6 0x122c4f089c712be 0xfcc9424087876a 0x14d46ed82130b9a)) (q (w 0x15a428d85f71d12 0x12969448efc8213 0xc8c4d18de7131d 0x7cc00889d713c2) (w 0x129404389f3007e 0x1e0c0844087938e 0x21c4e3894513de 0x444eb89e1076a))) (q (q (w 0x13a043c03f03e6 0x25e41b487f30606 0x1e1c4f085f708d2 0x4264a281f31036) (w 0x25e201fc03f13dd 0x3b5c4c788bb14d2 0x24a46bb89f12422 0x275c28d895f1fba)) (q (w 0xfc24581f30022 0x499492c8c708607 0xc0c043848b0b3e 0x2044086855e8607) (w 0x484476b8c710b46 0x268c4f98bab13e2 0x7cc4f0803f0606 0xfe08480870916)))) (q (q (q (w 0x7cc01f881f2525 0x87a01fc7cf13c2 0xfc2d78ed51d9e 0x4c44eb85ed1dd2) (w 0x4aa043cefd0a5a 0x20b477f8675028e 0x35e2d780d70a1a 0x4c4084c10f13ad)) (q (w 0x87e3e781f38a5a 0x1b1c4e386fb13dd 0x275c4fc88df13e6 0x2dc04380d70262) (w 0x35e01f821f0a5a 0x1f3c06b80a51289 0x54c2968131010e 0x21e3e789450a5a))) (q (q (w 0x296042802d0209 0x3bf45b483a512f1 0xad462680ee81af 0x13c09886df12f2) (w 0x2c3c51b89d70bfe 0x3bf4744898f1236 0x24e418e40ef8a5a 0x36dc62f870d009e)) (q (w 0x21409889790ac6 0xfc05b89f90a5a 0x3bc41881f91dfa 0x14b48a587e9007e) (w 0x3bf44858069010e 0x452c52040ef9252 0x275c28d85ed1216 0x21c29680ef014a))))))) (q (q (q (q (q (q (w 0x3a5476640ef9dfa 0x498402081250aba 0x471c06b83a9040a 0x20c446f8171074e) (w 0x1fc4775897906b6 0x16cc77e808716d2 0x17b4077803f251e 0xb429680a513ae)) (q (w 0x2944eb8f3b009e 0x237c0f8402d8a5a 0x14b401f80850db2 0x296077802d010e) (w 0x27e489283a503e5 0x35e016803f016e 0x7cc93083372439 0x16cc77e80b7058e))) (q (q (w 0x21c0168021007e 0xaba082c0d701de 0x54e2d9883102e2 0x2dc1e3813103e1) (w 0x294082815301ae 0x14b401f808701de 0x1574228855e814b 0x2942d986c101af)) (q (w 0x43a082c03f01de 0xb401085b315da 0x275c01f80ef010e 0x4c62968105010a) (w 0x9ec0c8800b23a5 0x1ebc940812d03b2 0x45c2005c0ad0542 0x2c096c0410a0a)))) (q (q (q (w 0x4c408783371b0e 0xfc4082808513ae 0xb401080ef0a5a 0x2e01f80a5010e) (w 0x4162d985051fbd 0x41490e8c8924c1 0x382082c5b3066e 0x1ef2087c1670152)) (q (w 0x422098c7051e16 0x2940058105010a 0x21c077802d0042 0xd52042c52d007e) (w 0x1a8c35081d5001a 0xfc05b90f08213 0x1a8c13f8108816f 0x1b043f38329016e))) (q (q (w 0x20b40058105010a 0x16cc0168021014a 0x2e043803f01de 0x2a016c04505c1) (w 0x1fd45eb400b8f9e 0x242c422895e807f 0x2e00589b4808b 0x21648f864110c1)) (q (w 0x142005c7cd0015 0x471a043cba3035e 0x3c6472140a58552 0xccc5fd40b78a1a) (w 0x11fc2f585cc81df 0x4263288808820b 0x2ce41148d630ac1 0x324a0a9c4390d86))))) (q (q (q (q (w 0x6dc74141918626 0x54e2cc815283b3 0x51c0b78ab70561 0x142c41983911536) (w 0x1e341e941f18a0a 0x24e04983d483e7 0x38f20fcc1bd05bd 0xc94242058496)) (q (w 0x87e47c83568007 0x2d8a13dc5f10911 0x1d7c3dd427f8bce 0xac61758ec4855f) (w 0xb1e55488d91491 0x3742181c04f146d 0xaa43d7431d8236 0x2d5443081228647))) (q (q (w 0xa5614a83908247 0x20ac4008be50ce5 0x128c26988548653 0xcde37986f50cfe) (w 0x1042438f49001d 0x3e11582250112 0x3c644008579155d 0xacc6da40899066)) (q (w 0x37640478a3086ab 0x2fb41ef408f965e 0x1e7439643579066 0xed65f483ea86d3) (w 0xf1e286882108b9 0x11621f5c58f15ed 0x108c00ac861002a 0x1166236861c87e3)))) (q (q (q (w 0xf6444682930331 0x14dc20281191082 0x1f1c15b82b90a72 0xdc464c806b05a6) (w 0x8e2c183070046 0x1ae38b836b0fdd 0x239c1be80250e39 0x474a012c24b115e)) (q (w 0x6b416f411988e2 0x357a149d1890ea2 0x4772169c1cd0ea2 0x18dc51643079702) (w 0xae442341a98352 0x92464c871e86e3 0xaec088805086fb 0x147c6554051955a))) (q (q (w 0x4462bf8537064e 0x21846a8826d05c9 0x12401642e590ce 0x1b408d8df6805b) (w 0xb6172886d005a 0x2c52024ce9923a9 0x1b92172cbb11a52 0xc9e05e80c10116)) (q (w 0x11760568fb70ac9 0x1c1437e84e31f69 0x2922234d02b0e12 0xbc41ec927d06de) (w 0x2c4fb42f18522 0xdcc4c6400b8f96 0xdbe5e187ef1286 0xdce26284b70e0d)))))) (q (q (q (q (q (w 0x19ba1eccbd5138d 0x29c80c447189be 0x3fa053c22b1b66 0x1cc84340ff831a) (w 0x1c14007870280e7 0x63603482e6801f 0x1fb2244c00b13e9 0x474c2b2448b87b6)) (q (w 0x10424884e10947 0x12961df8ea30456 0x271a1dac1330769 0x27da23cc2b308f2) (w 0x3ce44c744cb954a 0x29c56e804089a7 0xdbc3ea817a814f 0x444eb879f0fda))) (q (q (w 0x1c3440a84d307a2 0xd3c244436fa3e2 0x1f540bd9088869f 0x445a26cc3d10022) (w 0x444fb84d911ea 0x20548f884d307a2 0xfe01f86a089b3 0x9ac67c83bb03a9)) (q (w 0x36cc078803f0d8a 0xdbc3b084d91d46 0x1d843258a68807f 0x33e201fc03f09b2) (w 0x13bc05383bb0c62 0x3a8c6d9803f077e 0xdbc3b0801109b2 0x1fc41ad83b4807f)))) (q (q (q (w 0x25a2053c491090e 0x29c500893303b2 0x444c02a83c50912 0x188427384911ac6) (w 0x164c0bc804102f6 0x15745ca808b0b42 0x1b6c1e880112326 0x2e541e240a78016)) (q (w 0x5ec265897881e3 0x3a8c0788ec31f82 0x443d986db014e 0x20548f884d307a2) (w 0x1d84408803f06de 0x136c1e140a78016 0xf443b0870314aa 0x1364534836f09a6))) (q (q (w 0x9341e140a7814e 0x137436d87070f76 0xf443b0843509c2 0x2c01f836f09a6) (w 0x1d841b7870281e3 0xbc259877e83ab 0xf4400881d51e96 0x1d84053836f09a6)) (q (w 0x7548c986da83ab 0x29c0788041029a 0x40aa01fc00b007e 0x94a01fc03f06de) (w 0x29e4fb8011208e 0x3c640a91f109a6 0xc40bc80790265 0x3c1a98487094a))))) (q (q (q (q (w 0xefc75187050e06 0x175c00888150c42 0xdbc26c80f1007e 0x1d848f884d307a2) (w 0x3c5158474801f 0x1f541b784d914d2 0x1f54053400f81e2 0xfe40a91f109a6)) (q (w 0x27846168b5f13a9 0x27dc0058a17136a 0x440bd89d70f0e 0x134c007803f13ea) (w 0x3e00591f1102a 0x43aa008c0b515b1 0x2c50d403f833e 0x29e00586da80f3))) (q (q (w 0x1b52078c00b0db9 0x2c2df41798016 0x75600585ba82f7 0x1f5a0ecc00b1079) (w 0x2c41c424d8016 0xd4e005883484a7 0x265a1b7c00b1415 0x2c41b43b58016)) (q (w 0xcfe005833e8787 0x423221ac00b0b6d 0x2c7fd44758016 0x12960059136890f) (w 0x19aa265c00b2029 0x2c29244d38016 0x11ae005846a89b3 0x7da06ac00b01a9)))) (q (q (q (w 0x2c29f41f78016 0x1386005864e89bf 0x1b8a271c00b0dc9 0x2c19344e98016) (w 0x1ce8e980728017 0x159426e8af50889 0xbcc1058e12864f 0x1d64619420b839a)) (q (w 0x108c6ba8b850eae 0x17844eb42f38d66 0x13de3bd8ec289db 0x82a27fc5dd13ad) (w 0x1222105c01b0d96 0x1c41da450fa0d2 0xed600789f880e3 0x6020a1c14306dd))) (q (q (w 0x166476a41818492 0x8e6195823886df 0x23c225ac4b50c25 0x1b0c10645179056) (w 0x2063658080841b 0x3121cbc82b072d 0xea403b40c58636 0x19635f806480ef)) (q (w 0x6421f5c31307d5 0x146c08241918d7e 0x147e86b8488820b 0x80a292c58711c1) (w 0x39b424442038d86 0x121e2438a788a63 0xd52217c5ed085d 0xcc406f42f785ee)))))))) (q (q (q (q (q (q (q (w 0xb4625e82d081bf 0x127201ac5ed0069 0x12344eb43558bca 0x125624a89d6891b) (w 0x275a249c49313ad 0x18244eb449d8c0e 0x150630589d68a7f 0x275a2a3c60d13ad)) (q (w 0x4044eb454d8c2a 0x3ee07d89d68203 0x275a07ac0f513ad 0x183c4eb45538c2e) (w 0x123e24789d68aab 0x275a2abcd1d13ad 0x343c4eb455b944e 0x15a62ed89d68ac7))) (q (q (w 0x125a2b5c5d913ad 0x170400444978b82 0x15be2e086248013 0xac20b1c31b02c5) (w 0x10fc1f142b185d2 0x64e0c9829a85d3 0x19ba14dc62906a9 0x1021aac16d0a8e)) (q (w 0x1b4c26a43e386de 0x3b12267c4cf1b7e 0x1b0c762457183a2 0x26e04d82688aeb) (w 0x9a62f6851b1d01 0x28b42e6889d0841 0x129c0aa86550ca6 0x27467885ce82ab)))) (q (q (q (w 0x148421588c310fa 0x205c5c3409d899a 0x10ae4c38a688843 0x129e4c7834b0911) (w 0x1f544c781a71369 0xec41f683bb12f2 0x69e4a287d313ee 0xd32266c0e91459)) (q (w 0xd84266434d86b6 0x11ca266c34906a2 0x22c060457b9052 0x20a48d540c189c6) (w 0xec07f80768afb 0x159c6328c3e8077 0x2f6c5568a2c8b03 0xd6494880fe8b0b))) (q (q (w 0x162e2a6803081ff 0x31942af835f0231 0xd7e2a9858a8233 0x13b42b484b70145) (w 0x12de65885688147 0x45c21ffc3ff1a75 0x452a2c5c3910a16 0x46222c7c5671db6)) (q (w 0x200430e82a717f2 0x19ca2cbc82b070e 0x4042b4459b8a0a 0x168e28285788b3f) (w 0xc22d3c16914e5 0x10022d4c53f0a8e 0xac2b745ab887e 0x10447ea402b805e))))) (q (q (q (q (w 0x16be2ad85688823 0x16ce2f18dc90a81 0x3ffa2dac5410ad5 0x16e65a085b79706) (w 0x4e461882451965 0x34cc0fa8645193e 0x18cc2b986b909ea 0x3ec27f41f589e6)) (q (w 0x2abc54780ee848b 0x20a41548e4b0e56 0x20ac30e867689e7 0x6fc3b480808ae7) (w 0xb7436882a90502 0x6fe70a8cb28103 0xe6455788d506ad 0xb76246856a8503))) (q (q (w 0x144426d84710e0d 0x124c2b545bb8cde 0x170607d85688b7f 0x124c38145c38062) (w 0x17261cc80ee8b8f 0x976151825d238d 0x26022e6c4bf0a21 0x174605585cf8b42)) (q (w 0x97439984bf0ae5 0x9760b8872f1056 0x172225fcb070e4d 0x17261548aaf1052) (w 0x104e40284130cad 0x174e2218baf1459 0x176641585411001 0xc2040c08100bd)))) (q (q (q (w 0x1c0c52a85db891a 0x35bc6598e988bbb 0x39bc12580250e3a 0x178642688eb10c2) (w 0x471c40082a30c39 0x176c38145e99056 0x171e3b985c68bfb 0x2d545ed842d1009)) (q (w 0x10b63a5842c8c07 0x1c0c303c4932311 0x33e2ce80ce8c13 0x211c33d841f0d1d) (w 0x291c42c81d31782 0x1abc07480e701d6 0x18243b9918881cf 0x1e942838a8e81d3))) (q (q (w 0x107e41585e911aa 0x168400d8ee50b9d 0x173e3b791888a0f 0x9022e8c1650ba1) (w 0x420c1e78801139e 0x1c0a120c82907ba 0x24bc38143dd892a 0x12f40a584fe8c17)) (q (w 0x52e15487c11b06 0x3ec1ee8c1b0ab5 0x85e10b8350897b 0x7a306c48d0e11) (w 0x82610382090da2 0xa9c392866507dd 0x183e29f85a90722 0x184e0b783e72051)))))) (q (q (q (q (q (w 0xa4230ac62f1459 0x9d41e5415782ae 0x7141768207029a 0x2e60e280b8840f) (w 0x7164c783111215 0xf2e4cd830f1269 0x274a103c19f040d 0x201a30bc6290c5a)) (q (w 0x3be2100c9ed0402 0x2fac60c8f5f0922 0x37bc03b80088923 0x24ec4e940098442) (w 0x266c48b896b130a 0xf540a8815680ef 0x12642b5415187a6 0xc41c780090a46))) (q (q (w 0x55e192820a8013 0x82e4a0863d06cd 0x18f44e49239100d 0x4045f542219012) (w 0x123427f8325897a 0xdc615b837086cf 0x93a25ecdf3138d 0xacc0718c631bf6)) (q (w 0x19e2f78066849f 0x4542a8869503d5 0x148e1b0815083d7 0x15466798bdd0eb5) (w 0x10439390dd0061 0x15a42df848d01f6 0x4d448f85410b6a 0x16bc07d86988c3f)))) (q (q (q (w 0x123424a838f0062 0x11b4310c5410b6a 0x17f639385fc8c4b 0x189211dc6470475) (w 0x18c639c89c71be6 0x2562147c23b051d 0xbf41474635975e 0x7ac17046358c6a)) (q (w 0x257c15d880905fa 0x10b44bc89a3138e 0x3cc3a486310c6a 0x53407e41eb8fa2) (w 0x73407846319f3e 0x18fe4f78d210d52 0x37cc31f826b0b69 0x1ce426f81eb138e))) (q (q (w 0x1adc4f989b50e86 0x135440441eb8fa2 0x37ec52346498c9a 0x1f4c4a28fdd0046) (w 0x8e23686210eee 0x192402887770a45 0x1ce44af802312f2 0x10b42a5874b0e92)) (q (w 0x544681890a8047 0x25e4324877706c2 0x8c31f84411f6a 0x152c3a587490e72) (w 0x7ac4d1874313de 0x10b43e886b7136a 0x340c4af402393e6 0x54618882fd1216))))) (q (q (q (q (w 0x15a40728d172495 0x247c30f854112f2 0x1ce40f581510046 0x167c02040238d6e) (w 0x7ae3ba877302a3 0x201a188c5410c4a 0x12244fc898f0046 0x148e64389f08047)) (q (w 0x22d4403461f93e6 0x27bc6f983108c43 0x27cc35b8743138e 0x192624684c68c4b) (w 0x1cfc65684b106f9 0x326433e87f71086 0x28b443283710f92 0x202c28c844316aa))) (q (q (w 0x2d121bec56d232a 0x27ba325c4af0962 0x38d4188807906fa 0x1f4c4e38945245a) (w 0x1fa44f98625191e 0x12244c786b70dbe 0x7060c381c086fb 0x257c15d83e10f92)) (q (w 0x1e645c4903d051a 0x15b44c7864b099e 0xd1a267c9ef0a32 0x24a4146895f05fa) (w 0x263c26783611f92 0xe444d89ef0ada 0x188c8f683d68073 0x3b646a08559022a)))) (q (q (q (w 0xa344af82fd0576 0x230c01c84e90f1e 0x10b4430884d110e 0x11343268baf1012) (w 0x1d244bc898f0e72 0x14642b689f30e96 0x26d44e3924d13de 0x201c1be80230fa2)) (q (w 0x1b2c0e68ec48073 0x27e401c8488822b 0x1aac55c80788073 0x166451a8078851b) (w 0xe46bc8022868f 0x8e4fc89f323ae 0x1e5201cc49909fd 0x1bd431d840704c6))) (q (q (w 0x11fc08285eb1b7e 0x93c6fd80990e22 0x38c34f856d23ba 0x2022127c2b31932) (w 0x3ac41f42638c42 0xf4c285821881d7 0x866400835b071e 0x15042b480fb155e)) (q (w 0x201c39c84bd104e 0x8c3e9850f131e 0x345c56d893686c3 0x15a42b580e504d6) (w 0x2024677854112f2 0x1f4c4c7850f06c2 0xd7445a437d93f2 0xd84796919b0442))))))) (q (q (q (q (q (q (w 0x263c4049095100e 0x1f443e9850f06fa 0x15042cf437d93f2 0x19cc8d48568880f) (w 0x95412c804124ba 0x1b0c28688270a82 0x40341be8023097a 0x17ac242425993f2)) (q (w 0x1a6c362813086fb 0x1874400838f0a16 0x1c844138db314aa 0x2a6449f447f8ebe) (w 0xd744a8449992e2 0x99c6da83d3126e 0x143c24c86350eb6 0x15444a943d39736))) (q (q (w 0x201c55683d31316 0x27e41e9cb9b0a1e 0x1d7c382821108fe 0x1b7c3c387d10d0a) (w 0x8c12c87d30e42 0x25642a189568933 0xd844fc44cf92aa 0x200425b897886c3)) (q (w 0x12de39088270a82 0x37cc4ac84791391 0x2e6c55684b70416 0x27e401187d30a1e) (w 0x96612c849906c2 0x19b4339859d02e5 0x3ec2ad80090a16 0x1504203856916fe)))) (q (q (q (w 0x268a004c023104e 0x37ec64c8a490eee 0x26d47ee8db5128a 0x2ab448f873919b6) (w 0x257c4c7850f100e 0x1f4c12c87d10012 0x16746c540098046 0x3a540b9c55d0aca)) (q (w 0x15042da8569234e 0x46947964361904e 0x3fbc84a88070a36 0x1f44004836112be) (w 0x27e401187d304b2 0xe6e1cd83c88013 0x15a41cd83ff02e5 0x209c3e985410b6a))) (q (q (w 0x31cc2e5821682e7 0x1d5415d88650f92 0x1f2210bc9b912e2 0x85e10b851b2476) (w 0x25e44d187770999 0x36d47be86ed136a 0x2ab448f82170f8a 0xbf434288071012)) (q (w 0x201c39c8cdb131e 0x5cc3e8895f0f0e 0x2412c802313f2 0x146c78d919a82e7) (w 0x1f447f79095100e 0x8c12c83610012 0x264fc895f02e6 0x5ce48f8db51ef9))))) (q (q (q (q (w 0x4fc3ad8db5126d 0x201c4048aad06ba 0x143c3c3834906a2 0x263c4bc8b9b0d0a) (w 0x11fc382821113f2 0x1f4c39086df0ebe 0x86209fc0230012 0x201c39c8a550c3a)) (q (w 0x143c10bc721104e 0x31cc8fd42198fa6 0x6ec34686890d0e 0x39fc17082df10ca) (w 0x5cc4038aad123e 0x1e1c10c8b9b12be 0x243e9850f0dbe 0x8c12c813f06c2))) (q (q (w 0x2624489f9131e 0x4fe2a085c1155d 0xe341c7850b0349 0x29cc712813f1002) (w 0x5ce4138541080e 0x13c443284050779 0x24a448587550fc2 0x3ee44a289f11346)) (q (w 0x1ce47128d0318d2 0x54c48f8807155a 0x1e1c3268df3097a 0x5cc3e9851b0d0a) (w 0xffc2b54173991e 0x150436281cd0d4a 0x25141318978834b 0x323c4bc894506ba)))) (q (q (q (w 0x15041cd81a51856 0x263c3e9882702e6 0x30ec3768348834b 0x2514403835d056a) (w 0x26d428d89f112f2 0x5cc0d287d3131e 0x5ce00480230fa2 0x48b42858e0707a9)) (q (w 0x20041c7898f06b6 0x8c3e98827027e 0x345c79641a58a82 0x15a44bc80e5100e) (w 0x6940b985410fa6 0x17bc92d41a5931e 0x8840d241bb8a36 0x39fc0e1421982e6))) (q (q (w 0x48dc4f789a30d1e 0x1f244a282b70572 0x70e48f851b1fde 0x16641b78ebb2531) (w 0x6940b981c30443 0x243e98219191e 0x70c11082fa8387 0x70e0b980090432)) (q (w 0x2c744a482b512f9 0x146c7f787c913de 0x88661d89788433 0x1f443e982191369) (w 0x5ce0e181a502e6 0x27e20d2c52f0f91 0x104458a417382e6 0x19b20e1c409080a)))))) (q (q (q (q (q (w 0x3941a642198a16 0x3962a085691002 0x24f4681819111f5 0x9b47a2820b1232) (w 0x39448f875b04ce 0x209c3c38807155a 0x1f4c39086df0012 0x25e44c7802302e6)) (q (w 0x1c1410d82110d86 0x1a143af847f0d2e 0x240b98721104e 0x48b410b40098046) (w 0x3920c8c98f0fa6 0x25e440387391a26 0x3d12072c721104e 0x251c7be880704ce))) (q (q (w 0x317458c420b92f6 0x251410bc2b506ba 0x28b444a89790437 0x247c1058e7f0c82) (w 0x1f4c36f878701ca 0x8c0b980090322 0x2624489f9131e 0x25c430402393c2)) (q (w 0x27e43da8022812f 0x115c48187fe81cb 0x137c4d1841b09ea 0x37e40d68cd50d52) (w 0x25147ee8e3b1bf6 0x3944af82fd0fa6 0x1ce40118c8f0afe 0x27cc4fc874b0e92)))) (q (q (q (w 0x85c22e897881cb 0x10b400588951216 0x2514404874b0c72 0x1f4407287d30fca) (w 0x1adc36f800913f2 0x3960118c8f13e6 0x30622e80c11215 0x3964fc80e5100d)) (q (w 0x11b42fe85530b81 0x351c072898e82e7 0x47ac2fc40e593f2 0x27e407288068323) (w 0x153416e40e58912 0x96684280228417 0x14404580bd09c5 0x465742b7965e))) (q (q (w 0x257c7ee8dfb1956 0x6462bf89450322 0x64406089ab2045 0x18cc3aa800b1216) (w 0x26d44a286390c6e 0x27c43e9922d100e 0x96401180090fa2 0x2e404900d131e)) (q (w 0x30629b80ed19c1 0x2e244800b13f1 0x306440851b0181 0x257a076c5f509f9) (w 0x16ba0c8c68907c2 0xf7475185dd0aa6 0x394390875f04b3 0x2a644a142b98016))))) (q (q (q (q (w 0x3d1449b42e192ee 0x3df45ee826712a2 0x48b440382e117b6 0x18e415b42679736) (w 0x152c4c6895312da 0x201c40483d304ce 0x1d7c38282110572 0x1c8436f87870d0a)) (q (w 0x1f4c91680e50016 0x962108c7d10012 0x39439088070e72 0xd8c49b42598016) (w 0x22540c882170f92 0x27bc3ac8a2d12f2 0x2e6c4038bdb155a 0x26d44c7922d13c2))) (q (q (w 0x1f443e9821104b2 0x27e400586df0012 0x8468258c8e8323 0x85e4ab857f12b9) (w 0xc424985530489 0xd641dc82250082 0xd9a12cc3b7071e 0x1c8419282590a9a)) (q (w 0x25e434b8cd684b3 0xd74131426784b2 0x48b4133894712f6 0x64412c80090fa6) (w 0x98e64780e50016 0x39fc2c288950435 0x8c13187d312f2 0x2c0c882590dbe)))) (q (q (q (w 0x12244c789f901ca 0x8e43d809e8017 0x27e400485ad0015 0x2e27b8dc08013) (w 0xa2c6a5844f0139 0x18a47eb8ea71686 0x2762f285350a6e 0x1f4401b409f882e)) (q (w 0x3963158614806f 0x10720c8c8171e1d 0x1bac37686810dc2 0x93c45380930372) (w 0x27c44e3895f13e6 0x2e6c4a2922d06ba 0x2df44c783ed0a36 0x10840c889790fa6))) (q (q (w 0x498a049c009191e 0x4a42ce898f06ba 0x2df408683c508c6 0x323c0498811211e) (w 0x2e6c2ca8945102e 0x240c889790fa6 0xe847f781b48127 0x2440187d10253)) (q (w 0x255a0c8c0930fa6 0x146c0da421b860e 0x29a4272821b036b 0x1f4c4a283ed0fa2) (w 0x205c40880931fde 0x26d20c8c0090322 0x6445cd821b9742 0x241f687d11fde))))))))) (q (q (q (q (q (q (q (q (w 0x15120c8c0930fa6 0x3ac68b424f902e 0x25e452d8dfb1632 0x86c4c7895f13de) (w 0x1f440c8824f1736 0x244a2922d07da 0x86a049c0930fa6 0x2c7f783ed0fa2)) (q (w 0x1bdc1dd8979056a 0x243e989450126 0x27c4ac400b8912 0x1f24159895312ba) (w 0x271c14d89e08127 0xe844da80938126 0x25141f688030fa2 0x1a143e9800b0012))) (q (q (w 0x21dc6a88b20813f 0x318c0718cad1086 0x17941738c7b082e 0x146c4f089f112be) (w 0x3ae9168fdd131e 0x152c3e9800b128a 0x241f6809f191e 0x3aa04fc00b0422)) (q (w 0x27c0948c8f0a96 0x200c3e989450016 0x3ae00483ed0fa2 0x85c159809f1e11) (w 0x25143e8800b01d6 0xfb43e887f90fa6 0x2f743ae409f8012 0x61c0c4826e81d7)))) (q (q (q (w 0xbc43cb8c3d02aa 0xfdc6aa829124f6 0x4a414684d88253 0x32b429a843101d6) (w 0x27cc2f284170f92 0x1b7c4f08fdd12be 0x1a14049898f0376 0x3b422d4093a45a)) (q (w 0x18a47eb8db91a96 0x3ae2f284310a6a 0xfb440180931369 0x1fe43b8800f128a) (w 0x944230409387da 0x7e4656886501db 0x27bc2f284170862 0x27847ee895f13e6))) (q (q (w 0x24c4da851b131e 0x3c916894507da 0x243e8809f088e 0xe82049c7d30016) (w 0x271a04fc8031f42 0x278420b809d1f42 0x1a1404f8c8f131e 0x2c00483ed0fa2)) (q (w 0x25e204ec09305b6 0xfb428d8c3b0776 0x355493d840a813f 0x210c00381d3117a) (w 0x10c404f867b0cfa 0x146c29a89f300f2 0x27bc20b85e5195a 0x3fcc1f681bb13c2))))) (q (q (q (q (w 0x2746478093128a 0x263c004800b0fa6 0x122400587d1088e 0x2b6c135856a800f) (w 0x143c188897912be 0x27e435b87d3097a 0xf7c07a87268013 0x1a005c20b0ad2)) (q (w 0x146c5f740938752 0x1ce436581fc813b 0x257c4bc90b518be 0x2d545418d40813f) (w 0xc445ea84430372 0x25147ee823b013e 0x1f444da895f138e 0x11343e9850f0d0a))) (q (q (w 0x2635b89f30012 0x27e2005c00b000d 0x12f42a040098012 0x357a004c9f90012) (w 0x1c464809f8b7e 0x2732004c5410012 0x12f400441299be6 0x6e44e3400993f2)) (q (w 0x107a0aac9b512be 0xe94003418784ba 0x6462a085be8313 0x264fc800923b1) (w 0x35e42888a8f0651 0x15042da8191091a 0xd1c26f4191800e 0x7840e08ba28373)))) (q (q (q (w 0x70414989788383 0x2d544b088651132 0x3f744af8d090f92 0x25140c886850a1e) (w 0x7064f980070fa6 0xb4c6bc80f104bd 0x6444da851b0382 0x2435b80070fa2)) (q (w 0xd42004c9f923b2 0x1a042ea8c430dde 0x30ec2328c7f020a 0x11d2082c2b50c7a) (w 0x159c00380f3030e 0x1c12e85e8830f 0x19b425983fe8323 0x20ac2a085b50aba))) (q (q (w 0x5144d141c1800e 0x74e2c385831216 0x243e88187136a 0x11d425f841e830f) (w 0x1c3e8856701e6 0x7f68c4800683f3 0x2e6c0e98cc712ad 0x1f440fc896f03fa)) (q (w 0x159c3e9850f030e 0x11b42b941878012 0x1c0fe87730a02 0x25e42b6902483a7) (w 0x5c40e981f9a136 0x242b380f308ea 0x74e00387d10fa6 0x161c49b80871231)))))) (q (q (q (q (q (w 0x7f44bc909b18be 0x143c0e9854b12de 0x61c30f87d30fa2 0x22043c0090ace) (w 0x321c4874037806e 0x26a20c3c9b50b0e 0x50c2c1825d083e 0x61c2b380071376)) (q (w 0x26d20a1c0090fa2 0xe1c4a28b9b034a 0x143c0a1819106b6 0x242b380070fa6) (w 0x50e3e880871fde 0x258c4968b5b13f5 0x7fc0a189f3190e 0x50e04380791fde))) (q (q (w 0x141c74a84dd20c5 0x2c1c2ae86750e4e 0x161c48581710666 0x242b3882b136a) (w 0x1f4c01b80870fa2 0x19c201bc0070286 0x20ac0fe812508b2 0x242c0b89125000e)) (q (w 0x1f4401b89b50b0e 0x159c00381430fa6 0x20ac33840378012 0x46344944087800e) (w 0x61e76a8d5e8287 0x1c3e983a503f1 0x317c47d41918012 0x69684d89790b0e)))) (q (q (q (w 0x11d48a58ebb07c5 0x1ff404341d38ace 0x5c468180f3083e 0x1f442b383ad03a6) (w 0x7f40d24087800e 0x644681914b06de 0x243e987d1010e 0x160c4d44009806e)) (q (w 0x244fc40379376 0x21e11285ce8013 0x154c2a687270062 0x124c0204191800e) (w 0x1c9c1d38093048a 0x201a049c191000e 0x13b20d2c54b056e 0x15742af8e951b16))) (q (q (w 0x1254174840083a7 0x5462df815083f3 0x24e0c880932056 0x2c40c8c49509d9) (w 0x217c3c2813b1b16 0x24242ef89c483ff 0x1d0c89d421192ba 0x178c2b4421793de)) (q (w 0x2f6c06086028437 0x26d42bf862d0bca 0x24c4f083410fa2 0x3064f988c90012) (w 0x1f4440486390349 0x143c54689ef0fca 0x3044bc800913c2 0x9164f987d312be))))) (q (q (q (q (w 0x14ec05084091b9d 0x29246408abd0002 0x213c43c83650332 0x21946e58b5d111e) (w 0xad45538a2d10c2 0x7845aa8bdb1636 0x25e2000c30d00d2 0x26d400080a18312)) (q (w 0x11ac4f0890b128a 0x91416d80090fa2 0x7862d08a288003 0x7842e883ad19b9) (w 0x271c0fa89a283c3 0x278405e89ab022a 0x78c3e891d7136a 0x241e880c112f2))) (q (q (w 0x1c12280010642 0x142000c9f30fa6 0x2f6c4bf8807157a 0x44fc400992ca) (w 0x30607589c68003 0x3ae0008e51000d 0x7d600388192099 0xfb40dac1b51369)) (q (w 0x3ac00081f51fde 0x400383b10fa2 0x242c2f28b528003 0x2075c9e1136a) (w 0x11ca0fac4890fa6 0x1c414875f0e42 0x26ac00f8b0a848b 0x3d4557424f863e)))) (q (q (q (w 0x5a42a0856906ae 0x6b45d14259800e 0x16cc1ab83690d46 0x251403481fd12f2) (w 0x163c067895f1216 0x395c56e804102d2 0x1b1428b824f0a1e 0x26d400381f50552)) (q (w 0x362c051425d8fa2 0x1b142ae843f09c6 0x242c0c689448147 0x914051418d93c2) (w 0x1b14127817b031a 0x52a051c0070552 0x15ec7898a73086e 0x20a405185c909e6))) (q (q (w 0x1c0fa86c51ca2 0x28e4da825d0912 0x6720a5c14d09c5 0x52c53987bf01a6) (w 0x20a405181450872 0x7d436280070552 0x47a2051c7d104ba 0x242c03482cd0b66)) (q (w 0x143c3e28945136a 0x2e8c4ad808e81a7 0x26744ab89b7120a 0x25e43e4851b0a4e) (w 0x143c01e81fd1736 0x49143308560807b 0x141424b8e9507be 0x2fac82b87030a16))))))) (q (q (q (q (q (q (w 0x452c41480d3007a 0x1c63c82fb0e42 0x1042829056807b 0xaa41d683af17d6) (w 0x27e2069c0070e42 0x11f40698361007a 0x1c28b80a30552 0x6d41b0403d83ea)) (q (w 0x28c0fa803d1fde 0x63628d8f088297 0x26d40c681892075 0xf60a580a3007a) (w 0x62477985a30081 0x15a474a8565075a 0xebc01e85410b6a 0x1c28b80a30296))) (q (q (w 0x3ce4003403d83ea 0xe5c67483de8297 0x5c42e483330b3a 0x1f4401e418d800e) (w 0x251201ec1f5031a 0xf44da851b01d6 0x2fac6d440eb98f2 0x15740e980b51d2a)) (q (w 0x28c0fa80eb0abe 0x4032075c03d02f6 0x52c4fc80eb0146 0x53457a40eb83ea) (w 0x1c8402f8e4b17d6 0x63600386d11052 0x7d405180eb201a 0x3ae0fa814b13f2)))) (q (q (q (w 0x2fac056832720ad 0xd7c0b282410922 0x2a3c8c580ef07de 0xaa441480930416) (w 0x1c19985c90296 0xf407585ad031a 0x52c4fc81f50146 0x52c85a403d83ea)) (q (w 0x7d4051803d2016 0x1f440fa814b13f2 0xa04052403d8fa6 0x8844a2409382e2) (w 0x28e4e38fef0a42 0x1ef402f8f131b51 0x1c8400382a91052 0xebc5f5405f81a6))) (q (q (w 0x7d4003805f01a7 0x5d457984ec80bf 0x2a3c2e483ef1abe 0x20a43688ac109f2) (w 0x1c1d6831f0552 0x1a14319853081d7 0x5d456689a082eb 0x271c34282fb1fde)) (q (w 0x1a1401e880301d6 0x1f4c34280a281d7 0x3ac02f8189007a 0x122402f87d103ea) (w 0x3ae7d580068147 0x3ac40192370145 0x3ac4f781f500be 0x1414252405f83ea))))) (q (q (q (q (w 0xf42a083ad0082 0x28e00383af0a2e 0x28c4da85431345 0x7d4003805f0a2e) (w 0x27bc01e89c70fa2 0x87202fc1f501d6 0x3a5a051ca191ffe 0x1c8441480a30102)) (q (w 0x122401e87d1048a 0x7d402f80070fa6 0xe645f585fc8103 0x15042ec8e930016) (w 0x60a005c0070e42 0x2e8c4e381bd0c7a 0x143c5cd8979136a 0x14143b18f188147))) (q (q (w 0x28c075c1fd0afa 0x20428b800b099e 0x1f443908489007a 0x17c00381f50fa6) (w 0x2060fa824513de 0x119a051c03d0fc9 0x3fa428c8b2f1cc6 0x5d64018fef0f92)) (q (w 0x24e00388290125 0x395c18582590081 0x2e6c4bc81d502ea 0x1f4c2a087d10a1e) (w 0x1c28b8829007a 0x7d402f80a30126 0x7dc93440818102 0x145c01e805f0126)))) (q (q (q (w 0x14840fa80070146 0xf44e380810c7a 0xe1c09f85d88103 0x7dc04a413f800e) (w 0x1ff418540958c7a 0x20a4362859703fa 0x2544e34175800e 0x75409f8175013a)) (q (w 0x145c04980810fa2 0xf4003805f0146 0x3fcc4fc405f83ea 0x103a040c05f03ea) (w 0x17c4fc409380be 0x2e6c7288f08812b 0x148400380950756 0x17c0408093076a))) (q (q (w 0xf43e989c703ea 0x17e5cd8f08807b 0x1c1d8803d2045 0x11aa040c007074a) (w 0x1f4c04040938b02 0x40a584368103 0x28e7f7880c812b 0x15f20a5c03d1ef2)) (q (w 0xfbc15387ad06be 0x15940bd80cd01a2 0x110456e82550aba 0x25e41c3814b2312) (w 0x4003882903c6 0xf4040809507da 0x1c1fa8172819b 0xf406680d1a046)))))) (q (q (q (q (q (w 0x336000809507da 0x38c04c8443145d 0x18440aa82f707f2 0x121c7ff8519193e) (w 0x271c4a289f112be 0x286404a83ed13c2 0x27e44da8081019a 0xfb4068809507da)) (q (w 0x1f44000803d012a 0x14d463f837c8003 0x146c0718c630a72 0x600084888103) (w 0x25623580f92281 0x257a000c7d30001 0x58411f40998312 0x22240298003011a))) (q (q (w 0x31fc1678ced032e 0x17bc2f58c630a72 0x1a42c3851b16a6 0x26d44bc8003856a) (w 0x193400383d1128a 0x404c803d0286 0xf449489f11216 0x271c08280a080a7)) (q (w 0xe5c19a80210532 0x257c4da83210a36 0x5c401e894513e2 0x24a4000800700a6) (w 0xda467f4053807a 0x143436180b70c3a 0x1c0b8882b066a 0x1414092808880d3)))) (q (q (q (w 0x5c4415859d019e 0xc485408d800e 0x1c000864d07a2 0x1a62d880688007) (w 0x2c540d98097108d 0x2ad45d18b2f10b2 0x2040dd8c7f0812 0x160c5d086810cfe)) (q (w 0x27bc00180691346 0x222001c00104ee 0x3c248c485050ed2 0x1c1c382db1fba) (w 0x146c00189790002 0x25144f88fdd136a 0x24a402982db0a1e 0x244c02f4003807a))) (q (q (w 0x27e428d83ab1fe6 0xc0008007136a 0x11d419a80f28007 0x150400385670382) (w 0xf469c924a80a7 0x5bc2cd8d5e80bf 0x1c41585d9155e 0x2c8c65b40698a82)) (q (w 0xb340ca8605090a 0xad463f8c9b0596 0x1fa41ad8a8f093e 0x4fc4bc864d000e) (w 0x1eac2bc40818002 0x9dc2cd89ef14f6 0x1a4557895f02de 0x27c44da80810bb2))))) (q (q (q (q (w 0x1504003882b128a 0xc02f825900a6 0x24a4001840f0002 0xf7a001c489007a) (w 0x1c84003882b0432 0x20ac8ce867480a7 0x1c840754069800e 0x2fac0444081800e)) (q (w 0x199403483af0cc2 0x187415388d50e42 0xfe41ec4069800e 0x18c48588470b3a) (w 0xb346a68859032a 0x30ec0dd8b8d18fe 0x127c2b3851b056a 0x20041ef805306b6))) (q (q (w 0x25e463c800b0e42 0x11f44fc882b0102 0x2e8a029c0070002 0x10242028485035e) (w 0x46bc83c8dc51346 0x242c815808d138e 0x1a45a9823712be 0x14c2f188d50c3a)) (q (w 0x1c844a289b50a36 0x17c04089790016 0x1c000800318f2 0x1f440fa803d1252) (w 0xe4fb80018fa6 0x27da003c0010499 0x2e000898f0606 0x16ba01ec4950b55)))) (q (q (q (w 0xb1a029c56b092a 0x2c14336405f975e 0x14343df87b704ae 0x1d9c00786c30b62) (w 0x2f9c19240639042 0x1d7c304406981f6 0x22628d80ec8103 0x23628686c30f6d)) (q (w 0x29cc10690c1176d 0x169419a90d1003a 0x247c43040978d86 0x45c7bb409996aa) (w 0x2de28291888143 0x102066c91f118d 0x271c2c889871e1a 0x27cc30c88331be6))) (q (q (w 0x25e452a8db30b5a 0x1c344f9875f0066 0x34600089f7009e 0x1c0688d19131d) (w 0x33a068c00113ee 0xb240f340e3874e 0x38c485801307d6 0x259c6f989c7130e)) (q (w 0x217452388ab1112 0x1fbc04b83791346 0x179c2f885f313c2 0xcc3f689790bc6) (w 0xf4449489f313ee 0x485404b40138002 0x31a4245800113ee 0x44f989f70026)))))))) (q (q (q (q (q (q (w 0x27dc4fc80d12152 0x4e0008945000e 0x1c34027875f1e51 0x1c3420940d18d8a) (w 0x1a82071cbc30bce 0xabc3af869d188e 0x157a075c70d009e 0x45b45bd84ef0162)) (q (w 0x1b14114875f1916 0x2942ef890a8163 0x257c31e87ef06b6 0x20cc4fb80d11f56) (w 0x2ad452440a58002 0x144c17b89610be2 0x44fb81df0fda 0x271c2c880b113e2))) (q (q (w 0x27dc00380d1014a 0x2960008fab12be 0x2e0c4d1858901c5 0x2944f0862d097a) (w 0x27dc4a280070552 0x4c4f986c513f2 0x2c400540a58002 0x27cc00384bd0b22)) (q (w 0x27842f38b0e81c7 0x27e4052898f01c6 0x44a2801313ee 0x2960f586088027) (w 0x13a071c3a702a1 0x5f2052c70d014a 0xa7c25484ad00ca 0x1fb43f7837906f6)))) (q (q (q (w 0x268c0198979014a 0x193424e8833012e 0x449489f70a5a 0x1c34040804e80cb) (w 0x25841d2895e8103 0x27dc42b8806812f 0x27c404b80a58002 0x27843f685e301c6)) (q (w 0x44fb89f30102 0x25e5c187e48103 0x1940f1808112f1 0x1c009894513e6) (w 0x362c285803880cb 0x8a42af80d70cda 0xe64c385910162 0x25dc040cabd12e5))) (q (q (w 0xd6c8e38e968163 0x20cc7d582a90fde 0xe400089f701a2 0x1b14003849d1066) (w 0x27cc3f280399f56 0x291c0d489f081db 0xbdc2f185fb01c6 0xdec4bc87ed17b6)) (q (w 0x3ac3f78db706f2 0xe44f080ed1706 0x1b141548fab12be 0x1c03289f713e6) (w 0xe60008013128a 0x1d7c1ee8ea30b5d 0x1eec0838f0a80cb 0x1c14361850d011a))))) (q (q (q (q (w 0xaaa076c75f01c7 0x1c1408187b904e2 0x3c4c865813081f7 0x1c1438180fb0d86) (w 0x3ee386804f0ebe 0x194081c03312f1 0x4162e3913080cb 0x1fbc3868065009d)) (q (w 0x41244a28007093a 0x2c3a032c00113ee 0x412403289e10212 0xe44fb89f3131e) (w 0x27e40008013128a 0x1c642f887ec8027 0xe404c8b148073 0x342400181df1bb6))) (q (q (w 0x1e42032c013128a 0xa1c1bd84a90e7a 0x1c2969039209e 0x42698ddb0f0e) (w 0x127c30388e28133 0x1fb43f7898f053e 0x34b4082870d146e 0x1e1c62f89790b3e)) (q (w 0x264000864d1bb6 0x2514296864d093a 0xc00380650026 0x162431c91b68133) (w 0x16e435e410789ea 0x1e1c003903913e2 0x45e00080990026 0x1c6452481350209)))) (q (q (q (w 0x41c52441258e1a 0xa2409287ed0bf6 0x2a9c04b89a309ea 0x24a44f0897917c6) (w 0x317c6ed8099022e 0x1e1c4a2800709a6 0x26600180650026 0x1d240c98ddf1765)) (q (w 0x148c00941078e96 0x1e440838798822f 0xe94254895f1fba 0x28dc3f7898f06f6) (w 0x167c082870d0fda 0x14b40198ddb12f2 0x7740018013128a 0x19424e864d0132))) (q (q (w 0x4ea083c117000e 0x40c003849d0b3e 0x251408b810709b2 0x26400180650026) (w 0x268c5c189c6820f 0x278439e82331662 0x45e00087872072 0x1fb451b81ed1655)) (q (w 0x25c4d18b55024a 0x376c5f18979154e 0x180a04bc9e10066 0x1fb46ed85fb148e) (w 0x271c59887891762 0x13645c185b71432 0x41c08b89e1012e 0x194001809903ba)))))) (q (q (q (q (q (w 0x27e40098945000e 0x1961df813a8027 0x4c4a289130015 0x3c1a589f28017) (w 0x349c4af4097931e 0x9ac67c863f035a 0x25e476680650856 0x1a1400380330fde)) (q (w 0x41243b8800f128a 0x25c00089f709d6 0x4c00584eb2092 0xa1a005c00113ee) (w 0x412204bc9e10bce 0x25143f880331522 0x2c04cc9e10bce 0x400983ed13ee))) (q (q (w 0x143408591a68017 0x469c30c872507ea 0x2147108b148027 0x186c0b78f3e810b) (w 0x3a42083c59117ce 0x2fc8ee410b8aee 0x10e0c88042817f 0x13b208bc3b702a1)) (q (w 0x1a48c481258926 0x155439183668263 0x163405f8e988277 0x664562804b00de) (w 0x29242fd87ed0976 0x28b4447886f17c6 0x39fc6ef885b0a56 0x44fb87c91586)))) (q (q (q (w 0x1fbc1248e308097 0x257c7ee804b06f2 0x27bc4a280070a5a 0x12e00089f70016) (w 0x27c440286390149 0x210a037c9f9246e 0x19ec33e8a2d0086 0x3f740258e7f1bbe)) (q (w 0xe941c1869912be 0x152c037813b00d2 0x25140198979000e 0x27dc00589ef1586) (w 0x6fa021c00113f2 0x12ac757865b0b1a 0x9cc441875919ee 0x2ef431685e71786))) (q (q (w 0x25145f18ac30086 0x27e43c3800b13de 0x278400083d113ee 0x1fc2021c9f90fca) (w 0x44fb89f90212 0x10c824898f13c2 0x1522021c00113ee 0x141456384450106)) (q (w 0x19b43418e5902de 0x20cc2c892350ce2 0x181c27f404b893a 0x3964599406f80d2) (w 0x27e4019897900de 0x424e883313ee 0x1bc72c8f2a80df 0x2514003849d0096))))) (w 0x10c419800b13de 0x97 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,124),(3,1736884),(4,594267440622781473770317479960),(5,127005673594936),(7,17114734827),(8,8523364137141049516191),(9,5192893616666457087406662382788795),(10,152463782291854858512161183645830041813016),(17,14757782585029880373266),(18,960675324430271927756261900340),(19,117655865073749),(20,224855228514332),(21,1135028616360730715),(22,151101489546825934089980311943207238959125),(25,8389091381),(26,3680006817038777239257711377067613293386104853),(27,8855392028460871188569),(28,68727060783181),(29,9371999935123900637343),(30,8671010164368066764890),(31,815247751231381667),(33,9372031480112031408184),(34,819738700904095800),(36,563003285641469984),(37,76775681745466172847636536),(39,15704498285),(40,314470320843086619630050197528),(41,1058466871261806682),(42,106663500767381),(43,116558635663509),(44,905329640121639065),(45,4868365159487937339417254643966105),(47,21104030033894085026360798732645400604),(49,9408924972110761762969),(50,9408897950511386812585),(51,3357703784917094342681),(52,1085496715363180634),(53,68726657867821),(56,963886881375461440),(57,7932973739093796274329),(58,128658363621468),(59,76774685616785895533510782),(60,16108011625),(61,1080990367828877417),(63,309521583996816490511754338359),(64,963872583362289722),(66,314474552710788695522149777452),(67,1062978717629243565),(68,14647178715320486871058),(70,77380144857966264375320777),(71,2089281327771703564663349313855513),(73,123159530889305),(74,67707668187201282421760089),(75,128657893859419),(76,1148541062362407003),(77,299612622999764285873554006039),(78,117661971996755),(79,1058466871664631898),(80,32946032777861764011687969),(81,9371999958213309300840),(83,128108541313192),(87,873798943896756375),(88,1008923976758452282),(89,1071984270166769703),(91,1085491219281748155),(92,7896035226495780937880),(93,9371810782835945480300),(96,4340735270826882509554745837527122),(97,4464440851152175808532),(98,72846082571938719637774489),(99,3246901707338422624264),(100,972895727280889993),(102,213863535304795),(103,1013428127484199065),(104,72846304040959491961757805),(105,1085498917607973047),(106,127007821332569),(107,8892375605649644118169),(109,557138306830746684840423358600),(111,38552175952301679317696319906783633497),(113,4888650045274046780615126811148456),(114,1765464386619269166),(115,2292167328366598176369898273734683),(116,8707921675709886980186),(117,596757225156495619326829633645),(118,596758434229920725488645963944),(119,77378373745322217379700889),(120,131957033337000),(121,963886881912594521),(122,87421711769690),(123,1135035760232996921),(124,7416460412427028340857),(125,633898146418151156090863067245),(126,5152313940969350606445678016520350),(127,1053945679448416410),(128,102815008776282),(129,12483272757),(130,8707921675709484089434),(131,72846525446941968023855297),(133,4686017986908094390345),(134,16040706199),(135,68010047175525681025196168),(136,1349346186000771240267708915155114798233092116),(137,9445818460257040015535),(138,1040442027190706345),(139,1058466871261978714),(140,972895730502221977),(142,8855401042257195696217),(144,22972025817643301749407765),(145,38388006967736396056846366),(146,129206509060186),(148,1080981566836834395),(149,77379554463061318086934680),(150,72846082634994611509248153),(152,1085496715766095962),(155,968374536541331609),(158,139653412601950),(162,127008023060633),(164,1058449279075852442),(168,1058466871261904986),(169,8892371098751414640823),(171,72544072477968894795260057),(174,4464575984432985858089),(175,713082479246378746993755521048),(177,6752323569931961704584),(187,1144016572148727959),(188,131957033582792),(189,1008925627771322520),(191,72846082535912671397937305),(192,1315111021220003877),(194,1148544912062865577),(195,972895730502475959),(197,7822338329890272903333),(210,4685791280568720514058132872683550),(211,17114259508),(213,109959283679317),(216,68723839270941),(220,131956496588905),(225,242661940399196173548466307100),(226,105563317805113),(228,1040449724912951465),(231,8523323606392395554974),(234,977398781112287384),(235,69521167552051121539530905),(236,1157563658807279808),(237,436899197472923673),(239,68725584076829),(240,7933005281335363051673),(244,8892393616748611903657),(247,1058458074095050908),(248,72846082607973014214877320),(249,4169464120144743071800),(252,628946084214071724313232826458),(253,8892375605648637223070),(255,581901641863216749324537102426),(256,1144042963649429600),(257,1085494517279760567),(258,4132561623149070229532),(259,5152207464524449711865793783029896),(260,72844569826326987182211224),(262,8892371093803075444872),(264,554661821846499202316188237915),(265,68727060734029),(267,69519949999358571793154146),(269,10335527002),(271,864783497633407033),(280,574474001295427046650863141000),(282,140203907621051),(284,7527140876318724554900),(285,4686017978111598452767),(295,574474001627499970123768660137),(296,56630956286002),(297,1157564759124213952),(298,132506654990537),(301,105564391546937),(303,1044962121572950199),(306,9445818456958840676524),(308,8781708593723964350549),(309,117661368910023),(316,100067035119783),(317,562999986703933466),(318,8707921659766498492578),(319,37783396483983089936851017),(323,15704498268),(327,4340896223886882442629611839217695),(330,631422266118079853419707105440),(331,68008866511834724789567636),(342,918837140468916378),(343,72846488553457669969150128),(344,127558852468887),(353,126452360945758),(355,172884214037660344535947663217831121764380),(360,9445818454759280345215),(361,8671010164367865340073),(366,129207381893210),(370,117270416625538304141787168),(377,21103948859691642431037325390442119192),(378,563004383005417517),(380,131957099831388),(381,126457259958377),(386,4021836106215918444572),(388,7158151941202839290006),(398,22971952030670855738851349),(401,72846082535912671599206553),(407,17047617766),(411,2231332483792440363723157412331548),(412,633897844407917567531686363296),(413,309508586679025420711510655004),(414,9298113881829974696000),(415,864792845495894168),(417,70126220865768382243831944),(421,756671265435557948),(423,1008889885723689025),(425,1157564759124345056),(426,8302007725048556888154),(440,218257487732787),(441,1071985918763180202),(447,628943666177771384689799905450),(450,1013428127551529110),(453,112162871140533),(456,112163139592373),(457,116556621914203),(458,7896044216645021261862),(462,9298023806544864845878),(463,14228742341),(465,1008923978503028819),(473,8892375605649576747166),(474,16175161470),(480,6936791018366443921556),(481,1157564759124345024),(483,77077913371531360362561704),(485,9371810772940340797497),(493,123153691680859),(494,1071986469458436186),(497,1013428127148654750),(498,9371810782835945480253),(500,2066283061175761682441),(501,4464440851152645595156),(502,2089050),(504,1248983305698111781283287339926624826879623192),(509,7890166852870213050042148180213786),(510,7822257225510265978945),(518,125239032658703183214094897747641415933970),(519,1032282),(530,8302025739450019487897),(531,12175328522440708546626),(532,8486493184586101096538),(535,817078208771333556521991839763),(536,4169401060405856108623),(538,1008925627905638600),(539,17047486555),(545,572023678968701007),(548,9371765736944067092537),(549,1085494518219350169),(552,72846340961481333786484887),(553,9445746396615688069279),(554,9372081013107238641757),(558,1040449723973427353),(559,4685981958108726353961),(564,76775497467183221668536490),(565,123159530635353),(567,72846082639502610794053768),(568,8818557098110100299936),(570,117661972496473),(571,8892402623947866644649),(576,8892344063958369771673),(580,120),(582,129206375243866),(583,113813078171738),(585,129206509461594),(586,129206240960602),(589,4686036006804967399483),(592,544996034964021289),(593,968382784556253337),(594,596755109130437894707107922113),(595,105564391481404),(602,1058458625595957434),(605,544992185331146793),(606,14362337371),(613,9408974516655337767095),(616,140203504967873),(617,11275214953),(618,29017724957496355705962526),(619,1071983719337214135),(623,16107765865),(624,633898146196772224905419948184),(628,16107503721),(629,1148547113099731137),(630,13557252186),(639,120959836307546),(644,38388006940714797420085278),(647,12215287865),(654,31132976175410885589000222),(655,1080969476168925309),(658,4612231000717047078937),(670,9372081019710080008285),(671,123709890863194),(674,140754603040955),(675,123709890469978),(679,3210107306630955065382),(683,873787398689087578),(685,873801142919979098),(689,873787398823305306),(692,14765211738),(693,14765604954),(695,9298154425229186924635),(696,1044962119492493475),(698,8892371085555194585254),(700,8892344074404401520797),(709,72846082634994612516069529),(717,9445818456959310487712),(719,120958829715546),(723,8892407130847639511201),(724,123709890592858),(726,15033426011),(727,990898583200088154),(733,39881627104113766640356597568703381664),(734,972895720971894839),(735,129207381909594),(737,990904080758308954),(739,1062978720179544154),(742,1080994216724250824),(745,14462819377467257167918),(747,8892389092256921264297),(749,1058457524406288474),(750,72846562344939210748952666),(752,11419230527674639012351532873689474039944281571352),(773,596759038729742038647629684905),(774,1062978718434410586),(775,5192893616666457114417263889784922),(777,72846562340430114973032609),(779,1144031959606616155),(783,16108044415),(792,42207755804420920168002994311334895785),(800,69825901322319),(802,69826572378191),(804,71335294317884045786644570),(837,3800475174583698645014),(843,1085496718316200105),(844,1058449279075770522),(859,17047617770),(875,596756921522908011636685324451),(892,9371765728147974070329),(894,76773873942032803559751850),(896,139651869835450),(905,9371990951564078923937),(916,69521499237614443184046118),(919,138554573168874),(920,130857655681133),(928,4685909894469521760281),(935,72846340749793457857699976),(941,33854018603831621241389086),(949,105565331071033),(955,544985588395778121),(976,72846082535912671397879968),(977,15905824860),(980,8523364142088851988633),(983,72846082535912671599263897),(1010,15034138751),(1058,391845606932799513),(1061,220457182003228),(1065,3252489),(1068,217708402933788),(1069,220457316237342),(1072,213860246470686),(1073,1013423178809458849),(1074,217708537167902),(1080,3252501),(1095,3219749),(1105,116556622037089),(1113,127558852591743),(1119,572010485164736543),(1120,3252551),(1122,3187019),(1123,213863535304734),(1129,4685954921666749644828),(1131,83571004612693),(1132,563016479713960013),(1142,8892393622246505341086),(1145,1751961284318208030),(1150,7896044199604805869626),(1158,1044962120096473257),(1161,140203236532417),(1167,8523571231),(1207,127008090284239),(1237,1040449723704877209),(1238,8892393620597372223615),(1249,8523364136591159443609),(1253,1085494517615108254),(1258,4612190471619338739736),(1261,72846488539946320928448670),(1292,123159664599129),(1298,864791195288543289),(1302,215509513912350),(1304,31132717844420014532444178),(1307,68726725025845),(1315,216059135492124),(1316,2878034374362090684444),(1319,140203773485214),(1321,8744815139666842198179),(1322,1085498367852109997),(1336,1044962120767660190),(1337,132507192058014),(1341,127558852657310),(1343,9445746393866909065376),(1349,68725987041340),(1350,8523751527),(1352,17114341434),(1358,123709488275606),(1359,8523620443),(1360,127008023011478),(1362,68725651284027),(1363,69826572460111),(1364,572005537026818127),(1366,1040463),(1368,123709488177302),(1369,572010484896227360),(1371,13825794206),(1374,8523620439),(1377,69825901371471),(1385,130857454854183),(1389,8523287544602980450359),(1390,1085495069049020623),(1409,968387181864665239),(1410,1067481769648562348),(1418,213310356422684),(1422,8523702375),(1426,8855491124150112944236),(1427,77378373745326066475860128),(1431,32439351566358),(1433,8634112172071532355688),(1437,1040445327000658083),(1438,414379550068875284),(1445,3468384250458863493145),(1447,279805884750127966435708051464),(1448,954852741670437013),(1450,8523751471),(1452,4169401061505434820681),(1456,562985691240636452),(1468,1958015),(1469,1071984270166532259),(1489,32439351566374),(1491,8633941019887496151101),(1494,38387859321729511347200025),(1495,8523538463),(1499,72846562326919315621159088),(1505,68726725288027),(1517,8523620383),(1518,499930348655099951),(1523,132507057873052),(1525,132507192090782),(1526,9445818456959310471328),(1548,1085498367852232860),(1551,4464440855001540362265),(1552,819747501359702073),(1553,3468384250458058186777),(1555,562985691509096496),(1560,22971951954095916701679640),(1567,123159665344601),(1572,628946083771255289301821489264),(1581,508942496047759401),(1587,77380144857966262831554733),(1588,109962438058089),(1590,445906946550833172),(1591,6612323053149471331787553427234824),(1605,1085496718383702214),(1606,1040449724912951449),(1617,131957099847791),(1619,572010485164736591),(1620,1040449724912705686),(1625,23576414872910430543773720),(1630,1085491219281576092),(1636,102266125508775),(1649,69825901289551),(1652,72846082657525256110481568),(1659,4132561623149539852316),(1660,1148547113099509926),(1661,172884213550882510722986643721084022784024),(1665,123709488029849),(1668,69826572410959),(1672,68723436568621),(1686,131407411994782),(1687,1058472919313989790),(1691,1040449724778815671),(1700,4612194985665399988265),(1705,414381199403425860),(1710,118210990366873),(1711,13826007223),(1713,968380584794800279),(1715,68727060570157),(1716,68727060521005),(1718,68725651234845),(1719,68725986779165),(1720,68727060832333),(1721,1747465382480584763),(1724,127008694264009),(1728,1085496718383702182),(1735,31132865472416350567022617),(1743,138554371817629),(1752,1085496718316462281),(1753,1062978720179380399),(1754,571987942693027887),(1758,396364601669165085),(1763,279807698175818430521299845167),(1768,22971952030670855738851356),(1773,68727060471853),(1774,698225990808482368784529850389),(1775,571987942693027871),(1777,1751970081485447198),(1785,8523571287),(1793,562999987106652180),(1794,68725584339004),(1798,55829847710362621287046497584428687385),(1802,8523096095),(1811,117658147291287),(1822,4132561623149070090268),(1827,7932915187347213328423),(1847,68726725288021),(1849,59927746248749),(1854,68726725025851),(1855,8523669551),(1857,544971292731031574),(1858,4612082381929344245833),(1859,562985691307679776),(1861,68725181521949),(1862,572025879736836155),(1866,126457461932231),(1873,1071986469458370723),(1876,3837197517698202148902),(1877,968374537346662553),(1878,572019282264465495),(1880,563003285842698299),(1885,118761685704863),(1894,1080994766009639021),(1917,1135030266232471725),(1923,70126220762172394527023240),(1938,441402796966109239),(1939,60755311630180695435149465),(1943,7969961827575354810521),(1948,17114734785),(1949,68726725238869),(1952,963877533245440151),(1962,819742003801809045),(1968,1067454278904684692),(1972,31132533394994226776055830),(1979,32946032777861764011687964),(1980,126455112474729),(1982,4685977456161453359134),(1983,7896071247043240837177),(1990,562999986905235482),(1993,72846562344937562890952873),(1994,56826302738952798155849876),(1999,1040432131384615062),(2005,1085494516742807721),(2006,1040437629076971670),(2007,1071983719337189542),(2012,900803496478711893),(2019,1071983718196240535),(2025,9408897951063156121801),(2030,12215287859),(2033,1144019870683553950),(2039,15705358435),(2040,123159530414173),(2046,17047486678),(2047,123159664648287),(2050,8486511197879192567903),(2053,128658296529007),(2054,15705358463),(2055,17047568614),(2056,123159530414188),(2069,15839617199),(2071,15704514663),(2076,138554573144173),(2078,105564391481393),(2082,71335294173754012357468323),(2084,105565196886077),(2087,131957099831356),(2096,873797844385079445),(2098,68010010412641923806544030),(2099,100065759666233),(2113,139651869786294),(2115,873787398487720084),(2116,105565599539292),(2117,106663500832916),(2128,544992183452057641),(2130,71335294173757310892351652),(2132,105561505759285),(2135,495455339820146730),(2137,1062952877897916580),(2138,2080878),(2142,72846488535439421625344175),(2150,8781713157804248031390),(2158,1071986469458272429),(2168,2081007),(2172,8265105231898758324310),(2180,8265105217605241397306),(2184,9298167936026860560442),(2189,9298240000219713241181),(2199,8486466160783004581977),(2201,8634085149369223168093),(2204,100063678767145),(2206,123159530938493),(2207,116561655308377),(2208,1008922878186299481),(2209,12684599404),(2213,116561655562329),(2214,8265096208206829166646),(2217,121510263587013),(2218,100066833408057),(2224,8633923006041897058458),(2230,1058473471284469929),(2234,314474552489445781036144640044),(2235,968384434159493303),(2240,140203773485243),(2244,13826007227),(2248,105561505374267),(2250,495453140528324675),(2254,1085491219281748151),(2256,16107167847),(2259,9445818456959310553289),(2260,105563922063512),(2263,1085491218744877209),(2264,562998337772101661),(2266,1008922877649961085),(2275,77379554359467530467483801),(2276,8154307658476785270941),(2279,572025880273494069),(2281,968380583385440407),(2283,15436079217),(2285,1058448727910678691),(2288,8301940156211544694937),(2304,131955422748872),(2307,105565599539308),(2309,8892344068356080902325),(2314,14832083052),(2316,7121289988698977624212),(2322,9445818460807668277424),(2326,105565196853305),(2331,139653682085999),(2339,963862687757639720),(2342,139654083764327),(2350,9445746396615218028697),(2376,103366643802266),(2385,105561505759291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164475d83b720c9 0x164475d8beb1d46 0x28c416f406f820e 0x1a2c7b481808107) (w 0x1fb4023804d059e 0xbd452485f104f6 0x223c04185290f92 0x3f7473f8251145a)) (q (w 0x2024321806f12be 0x25e432080131346 0x2514003803303be 0x27dc4fc800b13de) (w 0x402580431066 0x1fb42e286f08027 0x3fbc4f8804f100a 0x27e40058013246e))) (q (q (w 0x4e000804b13ee 0x10e4e38df313f1 0x27e2009c04b0026 0x2514009898f239e) (w 0x3ce4009c00113ee 0x4c007804f2152 0x4e000894513ee 0xfb2023c00b065e)) (q (w 0x44fb80470132 0x25140198a908097 0x136000804713ee 0x2d8434781b70609) (w 0x257c7ee841b05c6 0x2a741dd855d0116 0xcc4bc80070b22 0x28dc82481f30096)))) (q (q (q (w 0xe40ef804d131e 0x251403c804707da 0x27bc4fb801313e6 0xc12003c0010016) (w 0xdc43e482cb18b6 0x1c4e38521232a 0x263c8248a3703e6 0xe40ef8859009a)) (q (w 0x1e46ed804707da 0x25144f7801313e6 0x1e000800b13ee 0x1cba005c0011265) (w 0x439b40138002 0x11e00087348067 0x2452025c0010c4d 0x40ec404d8002))) (q (q (w 0x20e000899880df 0x94a045c00112d1 0x41a940998002 0x2fe00083c2814b) (w 0x40e2083c0011b3d 0x488841098002 0x4fe000911a8277 0x132a0a1c0011df5)) (q (w 0x422a414b8002 0x586000839c82ab 0x14f20b9c0010679 0x407b41758002) (w 0x5f6000856e81ef 0x1efa000c0010055 0x20cc15486c5016e 0x2af44c5402b8ebe))))) (q (q (q (q (w 0x1ad43598920816f 0x2d44768d628303 0x15ac74a84950aca 0x2c7467b41838b7e) (w 0x29fa0c4ce7d1ce6 0x6360b488330a1a 0xbca0c8c5e71365 0x16a20c9c577175e)) (q (w 0x1fba0cac151044a 0x65e38d87930486 0x40c00383a50a1d 0xb8a081c003128a) (w 0x12843e487450136 0xe4524409b836e 0x35c452340399a12 0x25620cccaa7145a))) (q (q (w 0x17b44d9419d957a 0x371a0d4cbc30fda 0x109c01a41af97ba 0x6ce8d8805e806b) (w 0x170a0dac5010849 0x12220ddc5a905ba 0x48b400341038206 0xb14003c4890206)) (q (w 0x6f62c981868207 0xb920dfc7d5000d 0x23a0e0d17510c2 0xaec5d1805104a2) (w 0x247c320895f216a 0x23e24984e680a3 0x74e38184931abd 0x1c3431689f301a6)))) (q (q (q (w 0x39bc404849b050e 0x27844bc89b51fe2 0x46d40df89ef13f2 0x60a0ecc003037e) (w 0xc5c386804f0c1e 0x469a0c1c0071066 0xc5c41981830c1e 0x61a0c1c007009e)) (q (w 0x2fac3de41878b32 0xebc0efc70d009e 0xf8a0f1d19d1066 0xbec1d681e7831a) (w 0x16fc81741eb80f2 0x1043f68f3b0bc6 0xeb415483af03c6 0x12bc52441eda342))) (q (q (w 0x17b41b6836b0a6a 0x3814320851b123e 0x38320f9c9ef0306 0x53c46883eb0a66) (w 0xdac33980291346 0x178c2ff8601030e 0x161c0f987ed0fde 0x340c419919d1216)) (q (w 0x24a473f864d0f0e 0x26d48d089ef03da 0x7ac4f789f912f2 0x6220a7c1d9037e) (w 0x2a3455281b10bfe 0x27e44c78979136a 0x6fc0a7818993de 0x377c26a414f8006)))))) (q (q (q (q (q (w 0x178428e8d8e83b3 0xaec5d1874d0fe2 0x39fc5ed849b1586 0x257c85a89b51fe2) (w 0x27bc4fc89e112f2 0xf440a781bf012a 0x380a0f5c0070206 0x7b60818e05063a)) (q (w 0x7c4307845303bd 0x20cc027832b0552 0x2ab40ec41df800e 0x76615d88091b6a) (w 0x27e44bc895f00a2 0x152c0f5864d13de 0x6fc0018189029e 0x26cc1d181b280a3))) (q (q (w 0x35b20a7c9c5187e 0x497427041898c02 0x2fac25a841502d2 0x16a42468703098e) (w 0x15e401841b39066 0x27c48ce870d0366 0x1ac4f985a90fde 0x17c091823706d6)) (q (w 0x338c0c48e7f175e 0x37cc2b6851913c2 0x271c0df89b5157a 0x1444f789f912f2) (w 0x4f6802813c80d7 0x12920d9c1d912b1 0x37cc0f5c53f0a16 0x1f5407c91c70722)))) (q (q (q (w 0xaa441988451216 0x4284546892913e6 0x271c4af87e50576 0x1ac4f789f912f2) (w 0x146001800700a2 0x2c7473984b119ed 0x263c0d890891cfa 0x1444f78a8d12f2)) (q (w 0x1e8a028c00313f2 0x1d0c0cb406b8bc6 0x7d6746896483e7 0x6044d286bf1255) (w 0xcb42ce80e08303 0x2ada0fbc00702e2 0x6a41f641fd870a 0x866007820b809e))) (q (q (w 0xcac0b882950645 0x26d210ec0070552 0x8864bc895f1e4a 0x6fc1d88fef07da) (w 0x8ce028800f0453 0x481a10cc1bf0431 0x8cc007823f809e 0x39f40b9423380a2)) (q (w 0x9164ea89048483 0x9264c48eb11365 0x922119c2330005 0x1f544bc90890bda) (w 0x1c02883ed00b2 0x1f140d780e48493 0x2d6427a8a4712be 0x275474285350386))))) (q (q (q (q (w 0x35bc4da836b0a36 0x1441f685e71516 0x45044d180e593c2 0x1441d88979037e) (w 0x8cc124807b017a 0x70e1ed908880f7 0x1ee02883ed00f6 0x6a40278a4f0295)) (q (w 0xfb407c83af037e 0x69c072414b800e 0x52c4d181bf2282 0xfb47bc89790386) (w 0x1ec05e823300a2 0x27544dd407b8206 0x197c3178c3081cb 0x1ee03d80028297))) (q (q (w 0x4841a283f31f19 0x231421780890582 0x14d42578b1510b2 0x26d4125851b1c06) (w 0x27842f38d6f1516 0x27bc0d4804f0dbe 0xfb40df897908d6 0x1ee001807b00a2)) (q (w 0x22600383190171 0x14205cc5e3050d 0x1ec02884d10452 0x4861c9908880f7) (w 0x6fc02883ed00f6 0x1ee08e89d480a3 0xdc072411d9376 0x1460288002806f)))) (q (q (q (w 0x1ce420d80b30a9d 0x25cc4028b4b1846 0x261447f910912a2 0x242455e89068167) (w 0x39bc48240e5922e 0x2440d241a79212 0x4ec8a68b2f034e 0x144143804f02ea)) (q (w 0x14410180f91b62 0x2572048c007037e 0x27e4422813b833a 0x4ec4b5419d938e) (w 0x3960ce80e48277 0x3e404a80910166 0x14436181bf0406 0x8640df91b5000e))) (q (q (w 0x2ce10180508123 0x1fb40b785e309c1 0x1d7c046870d17ce 0x6766bc8833037e) (w 0x1c23b85a70f41 0x20cc0b484e0834b 0x1042618342834f 0x41c15082a70062)) (q (w 0x1b0c53989db176e 0x69400e81a70387 0xa1c3f785e306b6 0x6fc0ce8d79009e) (w 0x14404880b301f2 0xc642ba40b3800e 0x1a820cec007039a 0x374830843321e2))))))) (q (q (q (q (q (q (w 0x7ec2b881670152 0x24436185b10636 0x2f9a114c00700a2 0x3b42b49087025e) (w 0x10cc057819d0ac6 0x36040e881fb1916 0x1c3407140af8d86 0x1d7c05783930fda)) (q (w 0xcda057c1bf033a 0xb1c4048755042a 0x262c4c48baf0a32 0x47c4bc8e7d06d6) (w 0x2e9c05d80e38fde 0x13c84487ef0726 0x8a406a8153015e 0x2cc0288091037e))) (q (q (w 0x2ee6f989ae815f 0x1020a9c5ed1382 0x360210aca731f26 0xa943af87051992) (w 0x143402886c3055e 0x418406d42298122 0x3c1c1068433042a 0x16c4198801b0902)) (q (w 0x36e003850d0d86 0x2446bc80e300ed 0x1440df80d5015e 0x17b41fe40778166) (w 0x2e9c844807702e6 0x13c06d820d8fde 0x2cc04880510452 0xa3c4d740db837e)))) (q (q (q (w 0xe541368f7d175e 0x47843f7880702c2 0x1b7c6d883b517ce 0x2443c380510d0a) (w 0x1c340df80b3015e 0x11a10ac00701b6 0x6c3a7847b0986 0x1c28685b10662)) (q (w 0x36c3868215041a 0x2cc04880510d86 0x23f44b84047837e 0x1fb407183e481b7) (w 0x38e02787ef174e 0x309c4fc82851359 0x484071807101b6 0x6fc28686c30896))) (q (q (w 0x244059804701da 0x35e4071420d80a2 0x354023809101da 0x2cc02881bf041a) (w 0x25e41209088841b 0x3b41068215809e 0x11c0df80b30122 0x39f406d404780a2)) (q (w 0xd545f340db80e2 0x8a61c987ec841b 0x38a106c70d041a 0x16c4106870d01b6) (w 0x6fc02880470896 0x36e048850d0166 0x112c06d81530fd9 0x11c3868051037e))))) (q (q (q (q (w 0xe540d68d8081b7 0x1fbc0b086c31b62 0x1c3402880db015e 0x1da057c0b3008e) (w 0x1fb40578ba7042a 0x11c38680db0fde 0x1382023c0b3037e 0x9941e28147160a)) (q (w 0x1efc0c2806304ae 0xf1c0898d79011a 0x11c00787671042 0x1b0c048850d0166) (w 0x3a344fc404780a2 0x47403bc97900c7 0x2f40238c8d0b8e 0x3ab40a7408d80a2))) (q (q (w 0x4fc87c913316aa 0x25e41b581b513f2 0x13c82787ed0bc6 0x357c6ae8047037e) (w 0x26ea048c00701f2 0x2be4bc89c11d1a 0x357c0df808d0121 0x357a046c00701f2)) (q (w 0x4a450740918b8e 0x35e403bc0770167 0x2440238051086e 0x3944bc40db80a2) (w 0x22fc653812281c7 0x45344ae895712ca 0x25e47fe843915b6 0x14406a804713f2)))) (q (q (q (w 0x2444422896481cb 0x255c42289048227 0x2ebc08986450246 0x35e44bc89f90366) (w 0x11c06d80e50c9a 0x2360468051037e 0x2a7c4bb8e8d13cd 0x2b6c0fa411393f2)) (q (w 0x10e44fc805112f2 0x23403b804700a2 0xa1a03bc04701b6 0x11c35b408d9fe2) (w 0x178c04f407780ee 0x1dc06dc70d0fda 0x1446bc80e48253 0x27e402281b281cb))) (q (q (w 0x394071864d12f2 0x1c0df812901f2 0x4e03b80470026 0x1fb42f681bf015d) (w 0x11c03b80130e1a 0x271c0ed895e8027 0x6a203bc9e11216 0x1b2c7e9804f1af2)) (q (w 0x9e439840af87da 0x1dc467c80e38352 0x6a2072c3ed09d6 0x394094c04f1226) (w 0x2be1f68439015e 0x13ac072c393050d 0x6fc1f680af00ee 0x14400983b101f2)))))) (q (q (q (q (q (w 0x86c8444013800e 0x1c18c811480ef 0x129c02389f2815f 0x2bc00989792322) (w 0xac47cf411580a2 0x454023851e828f 0x5140ff40138026 0x4560df8120808f)) (q (w 0x7ba06dc0db0121 0xcb416c906100fa 0x3df20a2c0070722 0x54e15d8db51bbe) (w 0x1a144bc895f13f2 0x1443c383ed0dbe 0x6160a9895e82c3 0x36e02880db02c1))) (q (q (w 0x422a0b0c75f0c15 0x3aac0e88ab720c2 0x43342ab41b5800e 0x1020edc3dd01ea) (w 0xc486e82230ac6 0x1dc0edc3dd03b6 0x171c3818705091a 0x1de02880db0ebe)) (q (w 0x25e403b870d2545 0x4114830407781b6 0xe4401882390546 0x3d402040db800e) (w 0x5ac03e829d0266 0x19241c880db01de 0x1c1f680a50a2a 0x1dd40ed85ba81df)))) (q (q (q (w 0x16740b8856905ba 0x33e2e380ef019e 0x3be0bd85bd12bd 0x245ed8aa70245) (w 0x3bc4f089b5017a 0x27e2004c01313f2 0xfb4077c95f03b2 0x3ba07ac64d0a96)) (q (w 0x1f544bc80090c9a 0x152c1f680770122 0x8e2077c00700a2 0x27c004413380ae) (w 0x1fb42f181bf12f2 0x1dc1f680ef0e1a 0x16fc6af80f48013 0x1fb42f189790012))) (q (q (w 0x2592004c0ef0e1a 0x48c4da40ef82a6 0x6cc5d780ef0c8a 0x3ff4326897913f2) (w 0x1a1404881bf01eb 0xfb403b86df00a2 0x27c07a40918012 0x1b7c02886850faa)) (q (w 0x1c343f685e30012 0x1c1f680770122 0x3e7c8158b028013 0x16748d44091800e) (w 0x147a04fc6730cda 0x1a048c5c70122 0x6ce28f80f58c62 0x4c00480510122))))) (q (q (q (q (w 0x263a048c07707da 0x25e48c889f30696 0x1dc004809103b7 0x15a42e6809e8123) (w 0x2fc0df91b50b7e 0x2440d985e307da 0x1dc1f680092112 0x240ed80510026)) (q (w 0x17b40c8400980ee 0x270454f89b280ef 0x4459d90cc8123 0x42f43818705045e) (w 0x10dc419919d18ce 0x3ce43af8009062e 0x255a008c00700a2 0x1a144e0897102a6))) (q (q (w 0x1a140c2409f80a2 0x1b7c4bc89f90f0e 0x460288f390022 0x2c9c1d787ad0765) (w 0x2421b883302de 0xe445f380511e72 0x5be00380110e46 0x5bc3f685ed013d)) (q (w 0x1b7c0df80110e1a 0x4679c87870012 0x4479c80430011 0x25e474680ee8023) (w 0x1b7c028868513f2 0x3bc4bf40438012 0x18c0288685141e 0x292204fc0090dbe)))) (q (q (q (w 0x10c431784f5035e 0x9a43bb824b13e6 0x1fc44f082bb0312 0x1dc0d4895f136a) (w 0x1dc427589a32282 0xb4c0df8979013e 0x4c00884df0012 0x97c021409f80a2)) (q (w 0x44009809f01e2 0x38c351404380a2 0x10c3b884eb0faa 0x2404f80f104be) (w 0x1c009801100a2 0x18e03180b28087 0x26d44f080c113e5 0x2744bc806309d6))) (q (q (w 0x2434281bf01e6 0x10c009801100a2 0x10e0df89b48023 0x2600480110229) (w 0x2922008c15312c5 0x2f6c3a987550bf6 0x444af90b503b2 0x2408f80510d0a)) (q (w 0x1fb4022801186d6 0x8c2022c009009e 0x7c0b48063a106 0xa1c7f883230f42) (w 0x4c12787ef06b6 0xcac0df8009009e 0x1c15480510d8a 0x69c00f8062813b)))))))) (q (q (q (q (q (q (q (w 0xa1c2f18ff10646 0x2743f7835b121a 0x6fc004804f0026 0x1c02886c50656) (w 0x27669b84d680c7 0x4674339816914e6 0x443f7409f9066 0x3fc404f8009009e)) (q (w 0x27e403a85e30f0e 0x240df89790a96 0x6fc03a839300a2 0x1292008c00900a2) (w 0x1f465e409fa33a 0x1040a680d9094a 0x5c415082a70b36 0x1c419832d02fe))) (q (q (w 0x3fc404f80450167 0x1d42f180210f0e 0x13c3f7835b00a2 0x2403189f912f2) (w 0x4e0df80130022 0x4400985ed0175 0x24028807513f2 0x46004823f037e)) (q (w 0x4600880090d6d 0x142009c04f0351 0x441f680090252 0x2411f4011837e) (w 0x146402f40098022 0x1163aa88068023 0x358a004c0090005 0x26ac7d7801f040e)))) (q (q (q (w 0x1c18c81cd1f3e 0x18e0df809280a3 0x18c00381bf0129 0x1d63b1808e80c7) (w 0x17ec1b58bdb11a5 0xa1c3f781552266 0x152047c04f1ade 0x12e4247823916a2)) (q (w 0xaa43dd84e7020e 0x140c878800700ea 0x6f42b280b50082 0x7848bb86d1075a) (w 0x24e3868bc280eb 0x24c28187630f75 0x6fc03b89e1050e 0x357c15486d100ea))) (q (q (w 0x24e1b982dc80eb 0x2567f7808f0e51 0x8e40178cc90126 0x139483090870aae) (w 0x6b42b2841b0876 0x357c75580ad026e 0x67c104402f800e 0x157c21d8d6305d6)) (q (w 0x6fc017817b0aba 0xbec6af82a905de 0x1c004897900ea 0x1c2c04a402f886e) (w 0x159420d8e9509ca 0x35740d6818f0302 0x3aac0568d5f03ae 0x1c0178979037e))))) (q (q (q (q (w 0x249c189890880eb 0x13b40938be6812b 0x1d8c24981d30b7e 0x6fc04fcd5f011e) (w 0x25e40048075012a 0x2754048402f805e 0xba04ac1bf00eb 0x49c60c402f886e)) (q (w 0x124c27685bf016b 0x13b405a856a8177 0x125474a84a2816b 0x49c5f3827c8183) (w 0x304276856b0286 0xe44065921881c7 0x1114246855d0aca 0x1c00680bb016a))) (q (q (w 0x3e40df80e321e2 0x25e40478007005e 0x257a065c9e1037e 0x25406540e38602) (w 0x1e1c0049067017a 0x2d2031c02f00c6 0x1c3445140958182 0x11142b280ab219a)) (q (w 0x1ce405d8095001a 0x6fc4bc808f216a 0xbc0048c2101f2 0x364f0800700c6) (w 0x25649382ff12b9 0x112404a8a9f0019 0x36004802f00c6 0x340df809f0101)))) (q (q (q (w 0xc4c494402f93c2 0xbc4fc40639216 0x278430b8808805f 0xbe4fc800d005e) (w 0xc5467d82bb1a21 0x218465988ad0092 0x2c46b78e7f17b6 0x28641e88009017a)) (q (w 0x206081813d1586 0x278204fd0670011 0x27c4fc80818102 0x27e017800d03ba) (w 0x112461091390101 0x34017809f0012 0x178c2df900c801b 0x357c15481e30fda))) (q (q (w 0x6fc15481e30452 0xc8a017c9f9001a 0x16a2040c0070b16 0x469c0f48f551ec2) (w 0x2044198ab1031a 0x184c91b409f800e 0x5a41e788070506 0x20cc3f685e30ce6)) (q (w 0x1c006801f03e2 0x27c00f81df0df2 0x3400482ef0102 0xc04482409f805e) (w 0x2de423b40b192ae 0x3ee407182448183 0x1be40df80b10182 0xbbc017809f0102)))))) (q (q (q (q (q (w 0x27e00687870012 0x19cc1f38b790f7d 0x467441987ed0bc6 0x2c60c18187014e) (w 0x30649a8313122d 0x4722065c833234d 0x13041c8817d0316 0x45dc23780cb0002)) (q (w 0x340c00e81bf0b32 0x34c3db4001800e 0x29c114870d01ee 0x340c06080b10002) (w 0x24177919d037e 0x604f800d1066 0xfbc1c882d119d1 0x384055812d0542))) (q (q (w 0x16740b88021014f 0x4610844901f2 0x20cc00482ef013e 0xe42000c007001a) (w 0x3e43ea832303d6 0x4006800905de 0x218a04fc007005e 0xe443d090830506)) (q (w 0x27c83340b1800e 0x26ba04fc02f0012 0x27e440489d50c7a 0x3e43ea80f30183) (w 0xbc0008787017a 0xbc8338007013e 0xa9c0bf402f8012 0x19cc29f85a90722)))) (q (q (q (w 0x1c8ce883302e2 0xbc0068063013f 0x482c25240cb8012 0x1f5415385a90166) (w 0xb445f640b3800e 0x34e05987af0722 0x112407c81710042 0x2417780cb1842)) (q (w 0xbc000800d1066 0x46bc00640cb800e 0x267431e8192801b 0x3cc4ea89b7135e) (w 0x2672070c78713f2 0x27544db89af0216 0x3407040e381e6 0x32c00080bd0faa))) (q (q (w 0x22006c00705b6 0x36006802f00c6 0x2f407c87d501c5 0x32c0068c210892) (w 0x1e1c0048001005e 0x22000c003000e 0x6fc8da400d838a 0x249a017c0030002)) (q (w 0xc3c00540cb957a 0x340c0e240838106 0x3860048001005e 0x110c3268baf07e1) (w 0x39fc4da89c71346 0xbec4f789f901e6 0xbc3c380bd018a 0x1c07081bf03ba))))) (q (q (q (q (w 0x22006c001001a 0x36000800d04b6 0x37a017c76b0011 0x31600384810da2) (w 0x6000800d005d 0x1b140e482a9049d 0x18c3d48006801b 0x1f940048001001a)) (q (w 0x1da404e400d93f2 0x27544da402f9abe 0x37e0798787013b 0x2f4101809f0006) (w 0x6fc000800d005e 0x40048fab00c6 0x144380810c801b 0xbe003819d1f3e))) (q (q (w 0x1c040568aa10369 0x4004802f043e 0x1b140a3402f801a 0xc3c4c74051800e) (w 0x1447bf83cb0196 0xbc004800d0002 0x418421988b2813f 0x15c40b380a901ba)) (q (w 0xbbc36185b103f6 0xf7483040cb800e 0xbb414b8be703a2 0x3f40b380a902c6) (w 0x8406f823f0ebe 0x20c05e83cb0196 0x14404f821f037e 0x341778001005e)))) (q (q (q (w 0x2b72006c0070012 0x6a42b1402f8d8a 0x2a840039061210e 0x1b14075802f1396) (w 0xbe00382a900b2 0x14600381c70dad 0xbbc028802f0005 0x29cc350402f8012)) (q (w 0x1b1401780ab08a2 0x241778081037e 0xc04026402f8002 0xbc833404d8116) (w 0x22a017c009001a 0x1c12005c00b05fe 0x1f416b8be7028a 0x1040b280ab01b2))) (q (q (w 0x1d6c24a848d04c2 0x1b7c3af80bb016a 0x18e431b808f216a 0x1e1c0df8809153e) (w 0xbbc22489790d0a 0x308407c80210002 0x3401780950016 0x29a040c0070012)) (q (w 0x20441981710b3a 0x308422480f90042 0x3400482ef005e 0xc24003402f800e) (w 0x2400690668103 0x20e003800d01f2 0x5ac06e916d02ed 0x1b140b08be700fa))))))) (q (q (q (q (q (q (w 0x234001407d800e 0xbc0df843500fa 0x20c00482ef001a 0x2400690670002) (w 0x142c91284a480fb 0x1643ea83230722 0x1c41982a90d8a 0x3448a181a48107)) (q (w 0x5a40ea8ce88117 0x29cc05887d5098a 0x7c0f887bf0f82 0x20cc041804d0116) (w 0xbbc36282a900fa 0xbc00680010012 0xbfc9234001800e 0xbc04a84490276))) (q (q (w 0x1f6000800d0012 0x2f417780df01a5 0x20cc01084490016 0x3e403e87d502e2) (w 0x3400480011842 0x343b58007005e 0x3619780018012 0x1ce47ff8d371f8d)) (q (w 0x27e47d68809100e 0x11c046402f801a 0x3e402681bf0226 0xbc00680010012) (w 0x4864039404d800e 0x33c06d812f024e 0xe4420c805b007a 0x43c4381403d800e)))) (q (q (q (w 0x450c02d407d891a 0x23401e807d0e1a 0x13400681bf0226 0x419c00180070002) (w 0xbe7fe802f0012 0x151c29f813309d9 0x13600385bf0926 0x218403ecbaf138d)) (q (w 0x44fc89f316aa 0x2f46818315115a 0xbc0ee83d10012 0x40c6af84c905b6) (w 0x3a34026861e8107 0xbc4bc8d5f13e6 0x27e40418001037e 0x14fc16e404d8006))) (q (q (w 0xf60038059007a 0x164041c1ab0085 0xf430f408b800e 0x3401789bb13aa) (w 0x6fc000808b017a 0x3a3401e86b6811f 0x340178979011e 0xbe4fc8001037e)) (q (w 0x62452385d3138d 0x35a45aa89b50426 0x25e44fc803d93e6 0xbc001408f8002) (w 0xbc0478002805f 0x240269067037e 0x16847978d5e805f 0x1a82026c00701f2))))) (q (q (q (q (w 0x201c39c800d1a6e 0x13401780f113f2 0x1c4c19c408f8002 0x9e404987050722) (w 0x1ce492689ef0d46 0x25454f808d216a 0x134078808f0016 0x27e4017800905de)) (q (w 0x1c0df8001014a 0xbc00480631ffa 0x23e00089f2809b 0x23c4bc807d0245) (w 0x340c6af84c9136a 0x27e400181bf009a 0x34b405c847080fb 0x29ec07884410d42))) (q (q (w 0x5c42ce81f70156 0x24005800d009a 0x1f407c80f10042 0xf40038001005e) (w 0x1f44bc84490016 0x401781bf0012 0x2e017800900c6 0xc00580f5047d)) (q (w 0x400689ab02ae 0x24005876b0016 0x96c004800b038a 0xec4000c0090016) (w 0x3603b82f88017 0x874001820b0001 0xbe0df8001001e 0x35cc33d843107f5)))) (q (q (q (w 0x257c4d1822101ce 0x1c6438d89e113de 0x340d489b50dbe 0x27cc4bc914100ee) (w 0xbe2006c00107da 0x344da85ed09a2 0x6fc005800107da 0x360038059005e)) (q (w 0x13d413f81890295 0x1c6438d89e11346 0x1dc01b81a9136a 0x41f6914112f2) (w 0xf44000800d1226 0x16401780bd037e 0x2c8338003000e 0xec48aa400b8012))) (q (q (w 0x2600580010012 0x43ea812107d9 0x600180070012 0x2344ea80098262) (w 0xc4da91410f0e 0xe0405e80590646 0x1c00087d5065a 0x41d280f88017)) (q (w 0x2ac096400d800e 0x450407981f7074e 0xbe00380010faa 0x1e1c04680750011) (w 0x4b406080b2807b 0xf40bf83a70752 0x2f40068021005e 0xeac3c387d50702)))))) (q (q (q (q (q (w 0xc00380010016 0x3654f83b48017 0x1c1c0805b01d1 0x9473f8860805f) (w 0x329c000834113fa 0x475c012c1030bee 0x17dc73788bf0fe2 0x45044fc89b513c2)) (q (w 0x164005808d0dbe 0xf600383d10faa 0x23401e8437005d 0x1c00580010faa) (w 0xf04064820e807b 0x16740dd81a30546 0x136003832d0702 0x108c73f8a8d0029))) (q (q (w 0x27e45548baf13de 0x268c02689c70a32 0x77405e802f02f2 0x22c32684df136a) (w 0x2c00087d5007a 0x27ca00ac00700b2 0x17fc6e88ca3032e 0x27e4143904f0c02)) (q (w 0x26d41e88341002a 0x16426f80010faa 0x5600381030016 0x10240f6871b1e75) (w 0x41a085351346 0xbe0d585ed0a36 0xf4405e8015006e 0x2c02c87d5136a)))) (q (q (q (w 0xc00083ab000e 0x84c050865e802b 0x27cc73784f50fe2 0x41a089e11fe2) (w 0x3e40d5403d8206 0x1360038001074a 0x1c34074845f13dd 0x1ce456989ee80b3)) (q (w 0x37446a481f31d52 0x3c41a080590fde 0x84c49482ff09d2 0x257c07c89f913e6) (w 0x541d289b50c02 0xf4400087d50016 0x374202cc103000e 0x1648278ca3032e))) (q (q (w 0x27e427483410c02 0xf444da89f30426 0x54000800b0faa 0x85a02cc0070206) (w 0x3ddc074811b18da 0x1fc43f682870e1a 0x27e44f9821300b2 0xf441a089b5009a)) (q (w 0xe9400584e90faa 0x40c00380150002 0xdc01789b4802b 0x2f41d280f9002a) (w 0x2c00087d507a2 0x41d58003000e 0x5609280408017 0xbe00080690772))))) (q (q (q (q (w 0x1a641c587230c19 0x2042ee404d845a 0xba02cc4950dfe 0x16e000802f876e) (w 0x162031c1bf011a 0x201c276814d0e72 0x44f41ac9291079a 0x13202cc00100d2)) (q (w 0x164026c00700d2 0x27e404680758002 0x1de0058063037e 0x1f544da80c5004d) (w 0xe7c2b54027800e 0x14343a7847b0b52 0xcc400d86d10b62 0x1f600380770faa))) (q (q (w 0x13fc0a8848d0559 0x175c03485a90117 0x178c214408f800e 0x23c599859d050e) (w 0x167406b40938002 0xdd428440958d8a 0x27e4f889c7175e 0x254050c9b5131e)) (q (w 0x1f5400580930fde 0x1c000808f009e 0x271c32388c68127 0x17fc58a880913e2) (w 0xddc1ba8287136a 0x263c17d80950fde 0x13c3ea800b0126 0x27e40038001011e)))) (q (q (q (w 0x1de001807700fa 0x2f404e407d886e 0x9c2f68d528127 0x11ec20187d5136a) (w 0x1b4428685b10036 0x6e03e8077000e 0x1e1c013c0830125 0x1dc00d80070faa)) (q (w 0x2dc4c6401b8006 0x1f61dc81fa80ef 0x1d40278e6f0401 0x3ec8084083936a) (w 0x6c0df80630106 0x1f2031c00b0132 0x16b4031407d8d86 0x1a4045406393f2))) (q (q (w 0x1c2f1900d0117 0x4a440ca83588127 0xa1c1ad809580d2 0x404980a58fe2) (w 0x178c08b900c814f 0xbc14340a98002 0x27e400080a9005f 0x1a054c00100fa)) (q (w 0x24c000408b8116 0xdd411d85088127 0x263c4af89c713e2 0x13c3f7800b136a) (w 0x2c600085e30116 0x1fb4143870d01d9 0x29c22580b10167 0x2a44fc800b037e))))))))) (q (q (q (q (q (q (q (w 0x271a054c0630036 0x39fc04289b511b2 0x44bc3f687f10496 0x7f2038c39300e2) (w 0x1c75580ad0772 0x2f4038809c810b 0x15b44ea40718016 0x21403889d31382)) (q (w 0x2f4000807d037e 0x1f605480630f0e 0x3a0c42d82bf0045 0x247c73f864105be) (w 0x24a44f7895f1c8e 0x2f4038854b131e 0x8e003800b144a 0x1e1c01183930165))) (q (q (w 0x1f40df89f90016 0x8e031801b0152 0x1fba017c02f0001 0x178c08b804f0142) (w 0x6fc4fc8001005e 0xbe031800b1a06 0x1c60df8d0300e1 0x159c079810f1385)) (q (w 0x1c404e80070636 0x27e40df8021017a 0x18c00d8787005e 0xfa41eb40218046) (w 0x174c70a814118de 0x23044688de309f6 0x291c58a8aad0eaa 0xdd440388590052)))) (q (q (q (w 0x257c4d1880913e2 0x1a1489f898f1252 0x47c4da85ff0126 0x178c045804f0fde) (w 0x289432687870002 0x40528c690016 0x840318787004e 0x27e40df801b0046)) (q (w 0x16a4045401b8006 0xc10c801a8043 0x6e00d8001046a 0x1a011c331000d) (w 0xcac00340278632 0x18e16a8006805f 0x1a038c19f000d 0x684003407d8346))) (q (q (w 0x24e1c08006810b 0x1b204ec389000d 0xb64003406d8206 0x296081819a8143) (w 0x3dda054c38b000d 0x3d8400340ad8206 0x2ce7cf80068163 0x1a05ac1031ba1)) (q (w 0x3e5400340b78e9e 0x2ee1e080068173 0x1a016c1030059 0xfb41974007807e) (w 0xb4088403f8036 0xb605e82fd100e 0xfc21b85450025 0x6c0378001037e))))) (q (q (q (q (w 0x10bc03640138016 0xa442c88cb10e2 0xfe05e85370236 0x422036c45d0001) (w 0x17a060c70d020a 0x26cc1d18b5506ea 0x43e408f8abd131a 0x3043f787ed027e)) (q (w 0x6c1dd89f91432 0xee400581bf00da 0x10da02fc0010026 0x17e02f80010776) (w 0x2af4653802d12b1 0x286402f800b00ee 0x1ca016c1bf136a 0x1234054804b0d32))) (q (q (w 0x32a48a984ed03f2 0x3fc401681510156 0x3046d981350202 0x4c386810913c2) (w 0xfb44fc8001037e 0x6fc7f840138036 0x2a7c009c0130fda 0x4244f0854513f2)) (q (w 0x2c00d806f0002 0x4e0df80130352 0x6ec112809d08d1 0xb61f6870d0212) (w 0x8e011807d1e4d 0x28c029808523b5 0x1047f182750046 0x480425984db0062)))) (q (q (q (w 0x167c338866d02da 0x42ce85e30ad6 0xfb403c800b017e 0x1fb400d80131a06) (w 0x2c00d8013005a 0x3c41bf40238002 0x73c113806300e2 0x10fc055804123a6)) (q (w 0x35e42ae855f12de 0x41f68d030046 0x4c2ce801b0016 0xc668180128047) (w 0xe202fc59d0231 0x3a8c02f803716aa 0x92c48f88070e72 0x263c17e81b10fe2))) (q (q (w 0x1c34009800b017a 0xc44af80010212 0x6fc00d89b50bda 0x3a8a018c9f90046) (w 0x1fc201cc1192302 0x1c6438d913f007e 0x42436f80bd006e 0x6c4da85ed0a36)) (q (w 0x401c8030806f 0x42438680130b3a 0x6fc011801b006e 0x8e01181bf0452) (w 0x2cf4054805d0175 0x45c2f1853f0b52 0x4c00089c70ada 0xb0c4ea40318046)))))) (q (q (q (q (q (w 0x271c4fc863d0ada 0xe64da8023017a 0x26d408480310776 0xc600d8001037e) (w 0x212c479888b02bd 0x8ec4038e73162a 0xbf40d8880911b2 0x271c4af89f9131e)) (q (w 0x8c326800b017a 0xc400981bf136a 0x6c05e807a8027 0x1fc4f7405d8046) (w 0x1744c789c712be 0x26d4018801307da 0x4e011800b037e 0x27cc38d8b55058d))) (q (q (w 0x14644c78e8b175e 0x271c4da89f90ada 0x2c00d83ed037e 0x6fc01c40318046) (w 0x223c05240398062 0x5c0f282bd10a2 0x5745a781b70136 0x257c4f789290a42)) (q (w 0x1c6c81e898f138e 0x6c05e8a2513e6 0xc400980230016 0x4e00080390776) (w 0x8c00d80bd0239 0xc600d8078802f 0xcea01cc01b13e5 0x110c5d7805d96aa)))) (q (q (q (w 0x15b43f78dbd131e 0x2c01882130026 0x8c4e389b5081e 0x8a202fc039037e) (w 0x17c0df80310026 0xc601189c68027 0x2ebc02e800b131d 0x1fbc2218dbd0426)) (q (w 0x10c20780310ada 0x15b4008405d8072 0x263c4e38e8b16aa 0xfb44da89f90e36) (w 0x17401181bf0016 0x6fc00b40398072 0x37cc01840178072 0xfc1a540318072))) (q (q (w 0xdc2f6856d00ca 0x27e44c781bf136a 0x1c64387800b0212 0xc44e385210e36) (w 0x6c0118013002e 0x6fc11480390002 0x1fc2005c0030072 0x27847f88741004a)) (q (w 0xa8c85240138b0e 0x31a00bc09300fa 0xf405688530032 0x1fc438c8b5510ca) (w 0x3fc40098741154e 0x419c2c381bb13c2 0xd0409889f91216 0x26d41e881dd0016))))) (q (q (q (q (w 0x5c1d286df037e 0x7b2009c0010e1a 0x1fc429a824b095e 0x146c2f680010682) (w 0x2c00988d7002f 0x4e0df89b507a2 0x41d3921502a1 0x26d40098f3b0033)) (q (w 0x402c8574013837e 0x8f44f789f913e2 0x18042ff87ef016a 0x13c00083410fda) (w 0xf440df89b50026 0x17b400b87ec8027 0xee41db8014802f 0x5402c89f8802b))) (q (q (w 0x6fc034808f009a 0x38f200ac0010026 0x6e00b8d531d16 0x26d4011c00b11ad) (w 0x1fb4125801b0063 0x544da85ed1c0a 0x5636f81bf0f0e 0x56c4f9878b0cbd)) (q (w 0x263c4f08ff1100e 0x161c00089f9005a 0x6e005890b136a 0x544115800700a5) (w 0x400d87ed0bc6 0x4e0098015037e 0x2ab400284831bb9 0x212c20688cb110a)))) (q (q (q (w 0xdd44fc84af0052 0x1fb46a9852500c2 0x146c70180171c0a 0x26d42c380130bda) (w 0x2c00083411216 0x14a002c6df037e 0x1480740138bc6 0x37741f98034800b)) (q (w 0xa442588cb110a 0xdd470187ed095e 0x5c3f8853506ee 0x146c2f680010682) (w 0x1b7c0218023002b 0x8e002801b87da 0x1401180e507d9 0x18f44f64005837e))) (q (q (w 0x8e0058211138a 0x2c23580150121 0xd600a89b48053 0x1b7c0df800b2296) (w 0x4c401483a703ce 0xa600086df037e 0x27e40df805b0105 0x522014c029006f)) (q (w 0xa40dd8039813a 0xd2014c00100d2 0x1b7c01480318062 0x2401b4029837e) (w 0x22c01c85a8806f 0xde0008069006e 0xdc00584750069 0xa636f81bf0052))))))) (q (q (q (q (q (q (w 0x27f201bc0490381 0x2acc01b8e7f16aa 0x27e40ad8bdb1d0e 0x263c005890b13c2) (w 0x27bc25d85248073 0x945aa89290332 0x27841d2874112be 0x41e8890b0b0e)) (q (w 0x2c3f689f90496 0x9404381ba804b 0x178c3f887ed0e1a 0x436f83a702a2) (w 0xa400281bf136a 0x5445298052804b 0x8943f685e308d2 0xe40dd802d013a))) (q (q (w 0x26d42c38025043e 0x242c0008005037e 0x542012c00b0052 0x161c00a40298bc6) (w 0x242c01281bf136a 0x234012c00b0dbe 0xe64fc81bf014e 0x13c01c81bf0451)) (q (w 0x3aa2012c32f004a 0x24a44f7895f036e 0x17cc2f88341016a 0x30843f783ed0fda) (w 0x2c00080250776 0x39201cc04f000a 0x941f6800f037e 0x6e00d8024807b)))) (q (q (q (w 0x2c9400d83d10071 0x1401e801b009e 0x26d400a8008800b 0x2c00281bf01aa) (w 0x10f455b40158dbe 0x156c53986a10d46 0x8dc8b081010037 0x14400b85ff016a)) (q (w 0xd04362802f136a 0x47c000809307a2 0x35402787ef050e 0x232012c00b000a) (w 0x268a01cc1bf002a 0x70c4858929183e 0x17fc05a8243048e 0xd0401c859f136a))) (q (q (w 0x47c2f183d10002 0x1402787ef050e 0x6fc00a8025003a 0x5c4da40158016) (w 0xf440df80d5002a 0x1d200ac0050016 0xed434b8001011e 0x5401a8005004b)) (q (w 0x140df80d50dbe 0x16c02c40398016 0x26407d87ed02ea 0x295400a804d0042) (w 0x140df80010ebe 0x6fc06a80350072 0xe6002800b0dbe 0x29c45398b7b0b5d))))) (q (q (q (q (w 0xfe362856b0b3e 0x1414385e30002 0x6fc04640438072 0x4e446340498072) (w 0x383429980c307d6 0x242c49489f11346 0x233c3c38d7913f2 0x263c1ba8b15148e)) (q (w 0x17fc08f80150086 0x1fbc024864d136a 0x140df80d5050e 0x10e01c804f0016) (w 0x27e4027809f0fdd 0x6fc4da8015131e 0x2c52021c0430072 0xdd44e089b9019a))) (q (q (w 0x10c2f881730bda 0x6fc3f78287023e 0x5600a8039009e 0x10422090f11f8d) (w 0x405983b70772 0x1ac0a84039800a 0x5c021c3a701d2 0x1406a83d1136a)) (q (w 0x5e00081bf0016 0x27e44f98ca30f25 0x47c2ff80b50486 0x5c027904f050e) (w 0x41a083d1136a 0x157a00bc015037e 0xb4060817b029a 0xb6002800b0002)))) (q (q (q (w 0x1c9488faf0ab5 0x5443ba81cb0456 0x1fbc3f6835b0bc6 0x400581ff005a) (w 0x35436f8035000a 0x5c00a8005037e 0x5435b80390016 0xb60218000800f)) (q (w 0x3b34276812b0351 0x34b40ea826b09ba 0x10471380af1a5e 0x2c05983b9076e) (w 0x28201cc1cd0002 0xe4827835b01fe 0x389c1dc8f4100aa 0x401380b30112))) (q (q (w 0x71c8ed40278016 0x204025403980e2 0x5342d4848d092a 0x1bf4112805309da) (w 0x40401487f106b6 0x9c38680c11b66 0x540df8007017e 0x40028039002e)) (q (w 0x1c00987ec800f 0xc400080050072 0x5435b81bf0dbe 0x4e1d28000800f) (w 0x14074870d0031 0xee406040178002 0x45a00cc001000a 0x400c87ed0bc6)))))) (q (q (q (q (q (w 0x13b409785da8033 0x1a6411280530172 0xa43f8835b0dfa 0x1c340608db30202) (w 0x6419f80050002 0x1c00b800b002a 0x12340588032804f 0x5442b580571b66)) (q (w 0x178c000800b0ad2 0x6419f80270fda 0x140df8015002e 0x1b7c01a80070016) (w 0x2c00281bf01aa 0x1c00a86b6800f 0x561d481c2800f 0x1c1f686df0069))) (q (q (w 0x2c00281bf01aa 0x1c1f681bf01ca 0x27404a40058006 0x161c03340078042) (w 0x12bc05640178a36 0xdc0ac81988033 0x359c0a78aa717b6 0x2c624807716aa)) (q (w 0x3cec00b82048043 0x17b44ea8d531c0a 0x1e00086df000e 0x1403c803d0005) (w 0x9e005890a802f 0x4622014c02d002d 0xb6000801704aa 0x6a011ca9f0045)))) (q (q (q (w 0x24c00491610076 0x2dc00b80510002 0xbc005801f041e 0x2615480050d56) (w 0x4015800d13c1 0x242f68287002e 0x260df89b5005a 0x240df8025002d)) (q (w 0xa1c2f1803e801b 0x3600b8001001a 0x9c5d6800713c1 0x1e1c1da898f136a) (w 0x2c00b81bf01aa 0x34072800d0012 0x3c04b4009837e 0x24006c3ed046a))) (q (q (w 0x46c00c40098002 0x17b470287ed1aa6 0xd041e880291c06 0x2c00b80d50002) (w 0x1c3485986fc801f 0x1fb4054822500fa 0x14c2f1853f0b52 0xe400480470042)) (q (w 0x5c06a80af0002 0x6e42d640198016 0x3c4fc8019097a 0x1426f81bf136a) (w 0x3e00486b70012 0xa1c00b80650001 0x137c0df89b50bda 0x3c1f68009000a))))) (q (q (q (w 0x1c01180288013 0x36c44fc84d30026 0x5c06a84e918d2 0x140df89b50016) (w 0x3ffc1a7400f8012 0x3c00380771fe2 0x36c40df80d5136a 0x31a427480170016)) (q (w 0x2400289f909a6 0x39bc00a89e0800f 0x31a4274801d0002 0x2c00b8007009e) (w 0x2400281bf136a 0x27c40228010801f 0x35e44c78375138e 0x1fbc14389e1023e))) (q (w 0x3544da800f1cde 0x27e4003804f037e 0x1463480170016 0x4274800d0012) (w 0x12240018009000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h95 h111 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1534 95)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3208 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z994,Z4156,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),Z2348⟩,⟨⟨Z463,Z3443,Z463,Z463⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,Z1385,Z2042,Z2742⟩,⟨⟨(R u1 Z802 1),Z4087,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,Z2236,Z2856⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3298,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1035,Z1752,Z2376⟩,⟨⟨(R Z500 u3 3),Z3521,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1198,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4036,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,(R u57 Z2076 57),Z2781⟩,⟨⟨Z876,Z4105,Z876,Z876⟩,Z1531,Z2258,Z2891⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3318,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1069 6),Z1789,Z2396⟩,⟨⟨(R Z550 u140 140),Z3645,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2678⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u122 Z2160 122),Z2810⟩,⟨⟨(R Z921 u3 3),Z4122,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u95 Z1578 95),Z2276,Z2911⟩⟩,⟨⟨⟨Z425,Z3382,Z425,Z425⟩,Z1110,Z1827,Z2472⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,(R (R (R Z1345 u31 31) u59 59) u155 155),(R u71 Z1997 71),Z2701⟩,⟨⟨(R Z763 u8 8),Z4071,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1484,(R (R Z2220 u105 105) u123 123),Z2834⟩,⟨⟨Z964,(R (R Z4140 u50 50) u114 114),Z964,Z964⟩,(R u95 Z1618 95),(R (R (R Z2328 u105 105) u111 111) u125 125),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4160,Z999,Z999⟩,Z1704,Z2357⟩,⟨⟨(R Z473 u66 66),Z3470,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1170,Z1883,Z2607⟩,⟨⟨(R Z630 u69 69),Z4024,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,Z2049,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4091,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2240,Z2860⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3305,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1043,(R Z1768 u3 3),Z2383⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,Z1207,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),(R (R Z4041 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u57 Z2083 57),Z2788⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4109,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u95 Z1563 95),Z2262,Z2896⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1076 6),(R Z1797 u67 67),Z2404⟩,⟨⟨Z555,Z3665,Z555,Z555⟩,Z1286,Z1958,Z2682⟩,⟨⟨(R u71 Z723 71),Z4058,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R (R Z1450 u31 31) u61 61) u157 157),(R Z2165 u105 105),Z2814⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,(R u95 Z1583 95),Z2283,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z437,Z3388,Z437,Z437⟩,(R u7 Z1122 7),Z1837,Z2479⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R u95 Z1354 95),Z2011,Z2710⟩,⟨⟨Z775,Z4075,Z775,Z775⟩,Z1488,Z2224,Z2838⟩,⟨⟨(R Z976 u148 148),Z4144,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u95 Z1622 95),Z2333,Z3158⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3258 u111 111) u123 123) u125 125),Z141,Z141⟩,⟨Z1004,Z4165,Z1004,Z1004⟩,Z1730,Z2361⟩,⟨⟨Z480,Z3491,Z480,Z480⟩,Z1178,Z1890,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z4028,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1394,(R Z2060 u72 72),Z2756⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4096,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1518,Z2250,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3309,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1053 u69 69),Z1774,Z2387⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,(R Z1214 u72 72),(R u6 Z1925 6),Z2654⟩,⟨⟨(R u70 Z679 70),Z4045,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2124,(R Z2801 u114 114)⟩,⟨⟨Z902,Z4114,Z902,Z902⟩,(R u95 Z1567 95),Z2267,Z2900⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),Z1801,Z2439⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),Z2692⟩,⟨⟨Z745,Z4063,Z745,Z745⟩,(R (R (R Z1454 u31 31) u61 61) u157 157),Z2188,Z2819⟩,⟨⟨Z939,Z4130,Z939,Z939⟩,Z1587,(R (R Z2300 u61 61) u173 173),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3415,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1139 71),Z1846,(R Z2484 u111 111)⟩,⟨⟨Z607,Z3825,Z607,Z607⟩,Z1376,Z2023,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,Z1493,Z2228,Z2843⟩,⟨⟨Z981,(R (R Z4148 u50 50) u114 114),Z981,Z981⟩,(R u1 Z1644 1),Z2337,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3294,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1025 u5 5),(R (R Z1745 u66 66) u114 114),Z2366⟩,⟨⟨Z490,Z3501,Z490,Z490⟩,(R Z1187 u8 8),(R Z1901 u69 69),Z2626⟩,⟨⟨(R u6 Z648 6),Z4032,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,(R u57 Z2067 57),Z2767⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4100,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1523,Z2254,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3313,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1060 6),Z1780,Z2392⟩,⟨⟨(R Z522 u67 67),Z3635,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2664⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R (R Z2141 u58 58) u170 170),Z2806⟩,⟨⟨Z909,Z4118,Z909,Z909⟩,(R u95 Z1572 95),Z2271,Z2907⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1100 70),(R Z1823 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,(R Z1316 u89 89),(R u7 Z1978 7),(R Z2696 u114 114)⟩,⟨⟨Z755,Z4067,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),Z2824⟩,⟨⟨(R Z949 u67 67),Z4136,(R Z949 u67 67),(R Z949 u67 67)⟩,(R (R Z1613 u64 64) u160 160),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3052⟩⟩,⟨⟨⟨Z453,Z3425,Z453,Z453⟩,(R u71 Z1148 71),Z1850,(R u57 Z2499 57)⟩,⟨⟨Z613,Z4015,Z613,Z613⟩,Z1380,(R Z2034 u8 8),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z790 u72 72),(R (R Z4083 u50 50) u114 114),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1499,Z2232,Z2847⟩,⟨⟨Z987,(R (R Z4152 u50 50) u114 114),Z987,Z987⟩,(R u1 Z1656 1),Z2342,(R u122 Z3196 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z4157,Z995,Z995⟩,Z1693,Z2351⟩,⟨⟨(R Z468 u66 66),Z3445,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u95 (R u71 Z1156 71) 95),(R Z1875 u5 5),(R Z2511 u50 50)⟩,⟨⟨Z625,Z4020,Z625,Z625⟩,Z1386,Z2043,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2237,Z2857⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3299,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1037,Z1754,Z2378⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,Z1200,(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z4037,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,(R u57 Z2078 57),Z2782⟩,⟨⟨Z882,(R (R Z4106 u50 50) u114 114),Z882,Z882⟩,Z1533,Z2259,Z2892⟩⟩,⟨⟨⟨Z368,Z3319,Z368,Z368⟩,(R u6 Z1071 6),(R Z1794 u67 67),Z2398⟩,⟨⟨(R Z551 u140 140),Z3651,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2679⟩,⟨⟨(R u71 Z714 71),Z4055,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2161,Z2811⟩,⟨⟨Z925,Z4123,Z925,Z925⟩,(R u95 Z1579 95),Z2277,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z431,Z3384,Z431,Z431⟩,(R u7 Z1113 7),Z1830,Z2473⟩,⟨⟨Z579,Z3767,Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),Z2704⟩,⟨⟨Z766,Z4072,Z766,Z766⟩,Z1485,(R (R Z2221 u111 111) u123 123),Z2835⟩,⟨⟨(R Z972 u148 148),Z4141,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u95 Z1619 95),Z2329,(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4162,Z1001,Z1001⟩,(R (R Z1716 u2 2) u50 50),Z2358⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,Z1172,Z1884,Z2610⟩,⟨⟨Z633,(R (R Z4025 u50 50) u114 114),Z633,Z633⟩,Z1390,Z2051,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4092,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2241,Z2862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,(R Z1769 u3 3),Z2384⟩,⟨⟨Z507,Z3550,Z507,Z507⟩,(R Z1210 u72 72),(R u6 Z1921 6),Z2647⟩,⟨⟨(R u70 Z674 70),Z4042,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,Z2086,Z2793⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4110,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u95 Z1564 95),Z2264,Z2897⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3327,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1077 6),(R Z1798 u67 67),Z2406⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2683⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z4059,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,(R (R (R Z1451 u31 31) u61 61) u157 157),Z2170,Z2815⟩,⟨⟨Z931,Z4127,Z931,Z931⟩,(R u95 Z1584 95),Z2289,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z440,Z3390,Z440,Z440⟩,(R u7 Z1126 7),Z1839,Z2480⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,(R u95 Z1365 95),Z2016,Z2712⟩,⟨⟨Z777,Z4076,Z777,Z777⟩,Z1490,Z2225,Z2839⟩,⟨⟨(R Z977 u148 148),Z4145,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u95 Z1623 95),Z2334,Z3178⟩⟩⟩,⟨⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z1013,Z4166,Z1013,Z1013⟩,(R (R Z1742 u66 66) u114 114),Z2362⟩,⟨⟨Z481,Z3495,Z481,Z481⟩,Z1181,Z1892,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z4029,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R Z2061 u72 72),Z2757⟩,⟨⟨Z845,Z4097,Z845,Z845⟩,Z1519,Z2251,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3310,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1054 u69 69),Z1775,Z2388⟩,⟨⟨Z516,Z3603,Z516,Z516⟩,(R u57 Z1220 57),(R u70 Z1935 70),Z2655⟩,⟨⟨Z682,Z4046,Z682,Z682⟩,Z1418,Z2135,(R Z2802 u114 114)⟩,⟨⟨Z903,Z4115,Z903,Z903⟩,(R u95 Z1569 95),Z2268,Z2902⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3353,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1095 70),Z1804,Z2444⟩,⟨⟨Z564,Z3703,Z564,Z564⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1973 7),Z2693⟩,⟨⟨Z746,Z4064,Z746,Z746⟩,(R u95 Z1456 95),(R (R Z2191 u59 59) u171 171),Z2820⟩,⟨⟨Z942,Z4131,Z942,Z942⟩,(R (R (R Z1609 u31 31) u64 64) u160 160),(R (R Z2301 u61 61) u173 173),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z448,Z3417,Z448,Z448⟩,(R u71 Z1142 71),Z1847,(R Z2485 u111 111)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,Z1377,Z2025,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z786 u72 72),Z4080,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1494,Z2229,Z2844⟩,⟨⟨Z982,(R (R Z4149 u50 50) u114 114),Z982,Z982⟩,(R u1 Z1647 1),Z2339,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3295,Z187,Z187⟩,(R Z1027 u5 5),Z1746,Z2368⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,(R Z1189 u8 8),(R Z1902 u69 69),Z2627⟩,⟨⟨(R u6 Z650 6),Z4033,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,(R u57 Z2070 57),Z2768⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4101,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1528,Z2255,Z2886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3314,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1783,Z2393⟩,⟨⟨(R Z526 u67 67),Z3637,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2665⟩,⟨⟨(R u7 Z695 7),Z4050,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1423,(R (R Z2143 u58 58) u170 170),Z2807⟩,⟨⟨Z913,Z4119,Z913,Z913⟩,(R u95 Z1573 95),Z2273,Z2908⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3376,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1102 70),(R Z1824 u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z575,Z3753,Z575,Z575⟩,Z1322,(R u71 Z1988 71),(R Z2697 u114 114)⟩,⟨⟨Z758,Z4068,Z758,Z758⟩,Z1481,(R (R Z2195 u59 59) u171 171),Z2829⟩,⟨⟨(R Z950 u67 67),Z4137,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u95 Z1615 95),(R (R (R Z2325 u105 105) u111 111) u125 125),(R u122 Z3089 122)⟩⟩,⟨⟨⟨Z457,Z3427,Z457,Z457⟩,(R u95 (R u71 Z1150 71) 95),Z1851,(R u57 Z2502 57)⟩,⟨⟨Z616,Z4016,Z616,Z616⟩,Z1381,(R Z2035 u8 8),Z2729⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,Z1500,Z2233,Z2849⟩,⟨⟨Z988,Z4153,Z988,Z988⟩,(R u65 Z1670 65),Z2343,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z996,Z4158,Z996,Z996⟩,Z1695,Z2353⟩,⟨⟨(R Z469 u66 66),Z3446,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,Z1880,Z2594⟩,⟨⟨(R Z627 u69 69),Z4021,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,Z2045,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2238,Z2858⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3300,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1760,Z2380⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,Z1202,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4038,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R u57 Z2080 57),Z2783⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4107,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u95 Z1561 95),Z2260,Z2893⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),(R Z1795 u67 67),Z2399⟩,⟨⟨(R Z552 u140 140),Z3661,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1269,(R u70 Z1951 70),Z2680⟩,⟨⟨(R u71 Z717 71),(R (R Z4056 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,(R u122 Z2162 122),Z2812⟩,⟨⟨Z926,Z4124,Z926,Z926⟩,(R u95 Z1581 95),Z2278,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z433,Z3385,Z433,Z433⟩,(R u7 Z1116 7),Z1833,Z2476⟩,⟨⟨Z580,Z3773,Z580,Z580⟩,(R (R (R Z1347 u31 31) u59 59) u155 155),(R u71 Z2003 71),Z2706⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,Z1486,(R (R (R Z2222 u105 105) u111 111) u123 123),Z2836⟩,⟨⟨(R Z973 u148 148),Z4142,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u95 Z1620 95),Z2330,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3237 u31 31) u59 59) u61 61) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4163,Z1002,Z1002⟩,(R (R Z1718 u2 2) u50 50),Z2359⟩,⟨⟨Z475,Z3488,Z475,Z475⟩,Z1174,Z1886,Z2613⟩,⟨⟨(R u6 Z635 6),Z4026,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,Z2054,Z2753⟩,⟨⟨(R u65 Z824 65),Z4094,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2242,Z2863⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3307,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,(R Z1772 u3 3),Z2385⟩,⟨⟨Z510,Z3581,Z510,Z510⟩,(R Z1212 u72 72),(R u6 Z1923 6),Z2652⟩,⟨⟨(R u70 Z676 70),Z4043,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,Z2117,Z2794⟩,⟨⟨Z898,Z4111,Z898,Z898⟩,(R u95 Z1565 95),Z2265,Z2898⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1799,Z2435⟩,⟨⟨Z560,Z3689,Z560,Z560⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2690⟩,⟨⟨(R u95 (R u71 Z729 71) 95),Z4061,(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,(R (R (R Z1452 u31 31) u61 61) u157 157),Z2183,Z2817⟩,⟨⟨Z933,Z4128,Z933,Z933⟩,(R u95 Z1585 95),(R (R Z2297 u61 61) u173 173),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3412,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),Z1841,(R Z2482 u111 111)⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1372 u89 89) u123 123),Z2019,Z2713⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1491,Z2226,Z2840⟩,⟨⟨Z978,Z4146,Z978,Z978⟩,Z1627,Z2335,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3292,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,(R (R Z1743 u66 66) u114 114),Z2363⟩,⟨⟨Z484,Z3498,Z484,Z484⟩,(R Z1184 u8 8),Z1895,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1396,(R Z2062 u72 72),Z2761⟩,⟨⟨Z847,Z4098,Z847,Z847⟩,Z1520,Z2252,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3311,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1056 u69 69),Z1777,Z2389⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2656⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,Z1419,(R (R Z2138 u58 58) u170 170),(R Z2804 u114 114)⟩,⟨⟨Z905,(R (R Z4116 u50 50) u114 114),Z905,Z905⟩,(R u95 Z1570 95),Z2269,Z2903⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),Z1806,Z2450⟩,⟨⟨Z568,Z3746,Z568,Z568⟩,(R u122 Z1313 122),(R u7 Z1976 7),(R Z2694 u114 114)⟩,⟨⟨Z749,Z4065,Z749,Z749⟩,(R u95 Z1457 95),(R Z2192 u171 171),Z2821⟩,⟨⟨(R Z945 u67 67),Z4132,(R Z945 u67 67),(R Z945 u67 67)⟩,(R (R (R Z1610 u31 31) u64 64) u160 160),(R (R Z2302 u61 61) u173 173),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨Z450,Z3422,Z450,Z450⟩,(R u95 (R u71 Z1144 71) 95),Z1848,(R Z2486 u111 111)⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1378,Z2028,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z787 u72 72),Z4081,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1496,Z2230,Z2845⟩,⟨⟨Z983,(R (R Z4150 u50 50) u114 114),Z983,Z983⟩,(R u1 Z1649 1),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3296,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1032,Z1748,Z2369⟩,⟨⟨(R Z495 u3 3),Z3517,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1194,(R Z1903 u69 69),Z2630⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,(R u57 Z2072 57),(R Z2776 u50 50)⟩,⟨⟨Z872,Z4102,Z872,Z872⟩,Z1529,Z2256,Z2888⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3316,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1065 6),Z1784,Z2394⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,(R u57 Z1231 57),(R u70 Z1946 70),Z2666⟩,⟨⟨(R u7 Z697 7),Z4051,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1424,(R u122 Z2155 122),Z2808⟩,⟨⟨Z916,Z4120,Z916,Z916⟩,(R u95 Z1575 95),Z2274,Z2909⟩⟩,⟨⟨⟨Z421,Z3378,Z421,Z421⟩,(R u70 Z1103 70),(R Z1825 u164 164),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,Z1336,(R u71 Z1991 71),(R Z2699 u114 114)⟩,⟨⟨(R Z760 u8 8),Z4069,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1482,(R (R (R Z2217 u105 105) u111 111) u123 123),Z2832⟩,⟨⟨Z951,Z4138,Z951,Z951⟩,(R u95 Z1616 95),(R (R Z2326 u111 111) u125 125),(R u122 Z3090 122)⟩⟩,⟨⟨⟨Z459,Z3430,Z459,Z459⟩,(R u71 Z1152 71),Z1852,(R u57 Z2503 57)⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,Z1382,Z2038,Z2730⟩,⟨⟨(R u1 Z795 1),Z4085,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,Z2234,Z2850⟩,⟨⟨Z989,Z4154,Z989,Z989⟩,(R u65 Z1673 65),Z2345,(R u122 Z3201 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64) u191 191),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z998,Z4159,Z998,Z998⟩,Z1698,Z2356⟩,⟨⟨(R Z472 u66 66),Z3469,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1168,Z1881,Z2601⟩,⟨⟨(R Z628 u69 69),Z4022,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,Z2048,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z808 1),Z4090,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,Z2239,Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3304,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1763,Z2381⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,Z1204,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,(R u57 Z2081 57),Z2787⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4108,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u95 Z1562 95),Z2261,Z2894⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),(R Z1796 u67 67),Z2401⟩,⟨⟨(R Z553 u140 140),Z3663,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1275,Z1952,Z2681⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z4057,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,(R (R Z1449 u31 31) u157 157),(R u122 Z2163 122),Z2813⟩,⟨⟨Z928,(R (R Z4125 u50 50) u114 114),Z928,Z928⟩,(R u95 Z1582 95),Z2280,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z434,Z3386,Z434,Z434⟩,(R u7 Z1120 7),Z1835,Z2477⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,(R (R (R Z1348 u31 31) u59 59) u155 155),(R Z2005 u111 111),Z2707⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,Z1487,Z2223,Z2837⟩,⟨⟨(R Z975 u148 148),Z4143,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u95 Z1621 95),Z2332,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u95 Z3246 95),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1003,Z4164,Z1003,Z1003⟩,Z1720,Z2360⟩,⟨⟨Z477,Z3489,Z477,Z477⟩,Z1176,Z1889,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,(R Z2059 u72 72),Z2755⟩,⟨⟨(R u65 Z830 65),(R (R Z4095 u50 50) u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2243,Z2866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3308,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1773,Z2386⟩,⟨⟨Z512,Z3598,Z512,Z512⟩,(R Z1213 u72 72),(R u6 Z1924 6),Z2653⟩,⟨⟨(R u70 Z677 70),Z4044,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,Z2121,(R Z2800 u114 114)⟩,⟨⟨Z900,Z4113,Z900,Z900⟩,(R u95 Z1566 95),Z2266,Z2899⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3351,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1089 70),Z1800,Z2437⟩,⟨⟨Z562,Z3690,Z562,Z562⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),Z2691⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),Z2185,Z2818⟩,⟨⟨Z937,Z4129,Z937,Z937⟩,(R u95 Z1586 95),(R (R Z2299 u61 61) u173 173),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3413,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1132 u31 31) u151 151),Z1842,(R Z2483 u111 111)⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,Z2022,Z2719⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,Z1492,Z2227,Z2841⟩,⟨⟨Z980,(R (R Z4147 u50 50) u114 114),Z980,Z980⟩,Z1639,Z2336,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3293,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1022,(R (R Z1744 u66 66) u114 114),Z2365⟩,⟨⟨Z486,Z3500,Z486,Z486⟩,(R Z1186 u8 8),(R Z1900 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z4031,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,(R Z2063 u72 72),Z2762⟩,⟨⟨Z856,Z4099,Z856,Z856⟩,Z1522,Z2253,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3312,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,Z1778,Z2390⟩,⟨⟨(R Z521 u67 67),Z3632,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2657⟩,⟨⟨(R u7 Z688 7),Z4048,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R (R Z2140 u58 58) u170 170),(R Z2805 u114 114)⟩,⟨⟨Z907,Z4117,Z907,Z907⟩,(R u95 Z1571 95),Z2270,Z2906⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),(R Z1820 u164 164),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z570,Z3749,Z570,Z570⟩,(R u122 Z1315 122),(R u7 Z1977 7),(R Z2695 u114 114)⟩,⟨⟨Z751,Z4066,Z751,Z751⟩,(R u95 Z1468 95),(R (R Z2193 u59 59) u171 171),Z2823⟩,⟨⟨(R Z947 u67 67),(R (R Z4133 u50 50) u114 114),(R Z947 u67 67),(R Z947 u67 67)⟩,(R (R (R Z1612 u31 31) u64 64) u160 160),Z2311,(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨⟨Z451,Z3424,Z451,Z451⟩,(R u71 Z1146 71),Z1849,Z2487⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1379,(R Z2033 u8 8),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z789 u72 72),Z4082,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1497,Z2231,Z2846⟩,⟨⟨Z984,(R (R Z4151 u50 50) u114 114),Z984,Z984⟩,(R u1 Z1650 1),Z2341,(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3297,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1034,Z1749,Z2371⟩,⟨⟨(R Z496 u3 3),Z3519,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1196,Z1905,Z2639⟩,⟨⟨(R u6 Z653 6),Z4035,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,(R u57 Z2074 57),(R Z2778 u50 50)⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1530,Z2257,Z2890⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),Z1786,Z2395⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2667⟩,⟨⟨(R u7 Z701 7),Z4052,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1426,(R u122 Z2157 122),Z2809⟩,⟨⟨(R Z919 u3 3),Z4121,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u95 Z1576 95),Z2275,Z2910⟩⟩,⟨⟨⟨Z424,Z3380,Z424,Z424⟩,Z1105,Z1826,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,(R (R (R Z1344 u31 31) u59 59) u155 155),(R u71 Z1994 71),Z2700⟩,⟨⟨(R Z761 u8 8),(R (R Z4070 u50 50) u114 114),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1483,(R (R (R Z2219 u105 105) u111 111) u123 123),Z2833⟩,⟨⟨Z957,Z4139,Z957,Z957⟩,(R u95 Z1617 95),(R (R Z2327 u105 105) u125 125),(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z460,Z3441,Z460,Z460⟩,(R u95 (R u71 Z1153 71) 95),Z1860,(R u57 Z2505 57)⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,Z1384,Z2040,Z2736⟩,⟨⟨(R u1 Z798 1),Z4086,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2235,Z2855⟩,⟨⟨Z992,Z4155,Z992,Z992⟩,(R u65 Z1679 65),Z2346,(R u122 Z3203 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
