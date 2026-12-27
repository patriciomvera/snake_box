import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (lf 286739) (lf 1482805) (lf 14430027926) (lf 3260687)) (node (lf 100615985504407) (lf 68723570810925) (lf 1008928926708908190) (lf 3424599)) (node (lf 1318945) (lf 1613893) (lf 59930565173291) (lf 1376296)) (node (lf 1044931881915957412) (lf 15906513101) (lf 991336) (lf 126458199326806))) (node (node (lf 1679517) (lf 11437260579666835947542) (lf 68725987057755) (lf 3277089)) (node (lf 88520954912905) (lf 9298023808194401697948) (lf 1153045214564843680) (lf 3391851)) (node (lf 2617548835) (lf 118210990497987) (lf 132507057873069) (lf 105565330604086)) (node (lf 7315234859) (lf 14966972615) (lf 138554170359994) (lf 1917034))) (node (node (lf 10134659219) (lf 66524279136297) (lf 139103322218715) (lf 3506485)) (node (lf 4093878299) (lf 106115691405471) (lf 130857454854342) (lf 3449251)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 7449927727) (lf 123157785346106)) (node (lf 7449468971) (lf 132506252353737) (lf 141304224751809) (lf 7449468971))) (node (node (lf 117108525670547) (lf 11584834534455804051498) (lf 6510338139) (lf 3408193)) (node (lf 14832607389) (lf 141300197744829) (lf 136905372803303) (lf 116558433779736)) (node (lf 127005875298467) (lf 58829979607107) (lf 13577312605488510795824) (lf 119860189937736)) (node (lf 62126769446953) (lf 1531274456545771588) (lf 3293443) (lf 62126769446953)))) (node (node (node (lf 1597587) (lf 33538930286629) (lf 52233044189211) (lf 3195157)) (node (lf 118209782210711) (lf 139101174472891) (lf 1585320401457348688) (lf 3391835)) (node (lf 10625756950164884652056) (lf 112713432342723) (lf 13355938164705535475786) (lf 102266661453876)) (node (lf 32438613270563) (lf 6376005711) (lf 8121024568) (lf 123159932829786))) (node (node (lf 647199) (lf 12752183446) (lf 68725718605901) (lf 3211559)) (node (lf 87971199090824) (lf 35738356244535) (lf 6913024035) (lf 3342701)) (node (lf 87650737709102135901454371) (lf 127008023060679) (lf 1135039063399415980) (lf 119858981978166)) (node (lf 11879686315) (lf 1712209) (lf 208915598639164) (lf 128658296356966))) (node (node (lf 1220629) (lf 66524816023605) (lf 121510733455517) (lf 3424567)) (node (lf 6241394717) (lf 105015911309471) (lf 130857387475110) (lf 3391869)) (node (lf 1368103) (lf 128106595147913) (lf 132507192058063) (lf 131953878499386)) (node (lf 12819243183) (lf 1080987069898653896) (lf 141303956250849) (lf 12819243183))) (node (node (lf 117110136316053) (lf 855787295844155546) (lf 6376087639) (lf 3195205)) (node (lf 6375596059) (lf 869299194305052832) (lf 136904835915945) (lf 1245208)) (node (lf 1035927981531652258) (lf 129206509461699) (lf 141303419363561) (lf 131954818023496)) (node (lf 106114751766697) (lf 121510330671253) (lf 3514795) (lf 106114751766697)))) (node (node (node (lf 110512261243017) (lf 11363464594523139899412) (lf 12765561280206010400794) (lf 3375385)) (node (lf 1253401) (lf 106115557138589) (lf 1585320401323032608) (lf 3375457)) (node (lf 106113677893785) (lf 112163609419970) (lf 68727060930667) (lf 117659824472116)) (node (lf 129204227498147) (lf 7449862223) (lf 2040040) (lf 136354072559706))) (node (node (lf 1695903) (lf 35737953558581) (lf 53332555767837) (lf 3195179)) (node (lf 10404224882845128286226) (lf 4362592287) (lf 61029942616163) (lf 3441009)) (node (lf 93469629776035) (lf 127008023109831) (lf 7584211051) (lf 128655075131446)) (node (lf 12685025453) (lf 62128917192781) (lf 7449862207) (lf 138554169589866))) (node (node (lf 29139004497941) (lf 35737953443865) (lf 139103322218701) (lf 3359035)) (node (lf 10805813403) (lf 35738356260921) (lf 62129454243881) (lf 3506557)) (node (lf 96218610196643) (lf 936859236700815496) (lf 1080995317913796814) (lf 117660629778496)) (node (lf 12819226791) (lf 5704933395) (lf 1157563659344281792) (lf 12819226791))) (node (node (lf 1237015) (lf 33539064504365) (lf 123710025195727) (lf 3195211)) (node (lf 12819112095) (lf 1153027620231053472) (lf 132506789159081) (lf 138548666662936)) (node (lf 57728185999397) (lf 7315529805) (lf 9445818464107210014896) (lf 1736788)) (node (lf 1080961229026328744) (lf 14295793812) (lf 3195149) (lf 1080961229026328744)))) (node (node (node (lf 368669) (lf 12148048020) (lf 14967070875) (lf 3195163)) (node (lf 10330428900450345598984) (lf 139100905971885) (lf 1153045214564942032) (lf 3514795)) (node (lf 864779649745649816) (lf 1630279) (lf 68727060930605) (lf 126455917625396)) (node (lf 1053944578930204834) (lf 16040730831) (lf 2072763) (lf 128657893703776))) (node (node (lf 1812111379) (lf 35737953558569) (lf 68725718556701) (lf 3375413)) (node (lf 837756402579759250) (lf 4228309023) (lf 13208337187768711561254) (lf 3391859)) (node (lf 1315075283132653602) (lf 1646665) (lf 7449960551) (lf 105565599039546)) (node (lf 15906349229) (lf 132505178595529) (lf 7382745150) (lf 15906349229))) (node (node (lf 10182836931263069331474) (lf 1531963) (lf 9298167940976811278492) (lf 3277117)) (node (lf 12684894365) (lf 11806208975238779568160) (lf 66528037642313) (lf 98966247473176)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 1076488969238724782) (lf 128655746220096)) (node (lf 1450033) (lf 6107586627) (lf 3195139) (lf 1450033))) (node (node (lf 10256632915856673923090) (lf 68723570860061) (lf 122610245099727) (lf 3490133)) (node (lf 12819095703) (lf 13356277955) (lf 1925227) (lf 105564391079976)) (node (lf 128104447402149) (lf 13758980293) (lf 9445818463007429755056) (lf 136353669906516)) (node (lf 3557187619) (lf 1540282755446259734) (lf 3326221) (lf 3557187619))))) (node (node (node (node (lf 548883) (lf 33538930286643) (lf 122060220711062) (lf 3293455)) (node (lf 118208171548823) (lf 68723570810909) (lf 1008928926440472734) (lf 3473751)) (node (lf 53330676293661) (lf 46734143692867) (lf 61030076801099) (lf 126455112319016)) (node (lf 1044928033423917192) (lf 14832738501) (lf 8121024568) (lf 128657222615126))) (node (node (lf 1679533) (lf 11437260579666835849238) (lf 51133398294605) (lf 3506467)) (node (lf 87971199107220) (lf 9298023808194401632412) (lf 1153045214430625952) (lf 3457387)) (node (lf 2885984291) (lf 127007083520195) (lf 139104396091597) (lf 109963377180726)) (node (lf 7315267629) (lf 16040714439) (lf 2072701) (lf 1966192))) (node (node (lf 10403094675) (lf 66524279136281) (lf 123709890977949) (lf 3522869)) (node (lf 6241361947) (lf 106115691372719) (lf 130857454854310) (lf 3187075)) (node (lf 94569275629730) (lf 114912455614661) (lf 110620845065368920025317422) (lf 1523770)) (node (lf 7449600047) (lf 1008921229322191048) (lf 141304224686305) (lf 7449600047))) (node (node (lf 117110136283283) (lf 11584834534455804051482) (lf 6510338135) (lf 3440961)) (node (lf 4228128799) (lf 106115691323553) (lf 132506789404873) (lf 117657945423896)) (node (lf 127005875364007) (lf 12175328513094859710530) (lf 141303419363565) (lf 1638472)) (node (lf 106114751783081) (lf 1531274456545771540) (lf 3350935) (lf 106114751783081)))) (node (node (node (lf 1597603) (lf 11363464596172608782372) (lf 51133398278171) (lf 3227925)) (node (lf 819742003801809042) (lf 103916399665325) (lf 1585320401457348640) (lf 3490139)) (node (lf 106113677910169) (lf 117111478853827) (lf 13355938164705535475754) (lf 105565196386356)) (node (lf 58827831877675) (lf 7449747535) (lf 17181909224) (lf 1785946))) (node (node (lf 647215) (lf 12282282134) (lf 68725718605853) (lf 3227943)) (node (lf 1269787) (lf 4362592315) (lf 7181459523) (lf 3285391)) (node (lf 11208532131) (lf 118211393151171) (lf 1135037413930401964) (lf 123157516910646)) (node (lf 11611234469) (lf 53331750412361) (lf 17249050845) (lf 131956831289446))) (node (node (lf 29138736029715) (lf 31339638497305) (lf 123709890928845) (lf 3473719)) (node (lf 4093878293) (lf 864796144299262110) (lf 1908841) (lf 3416479)) (node (lf 56628540153895) (lf 128107132035269) (lf 132507192058031) (lf 138550948364346)) (node (lf 16040468655) (lf 5839167571) (lf 141303956250817) (lf 16040468655))) (node (node (lf 117110136348821) (lf 1548349) (lf 6376087631) (lf 3342661)) (node (lf 4228112407) (lf 1153027620231151792) (lf 128108608430249) (lf 126454038577176)) (node (lf 1384489) (lf 981897982156300482) (lf 141303419347121) (lf 117661971955796)) (node (lf 132503030833321) (lf 14765695172) (lf 3547567) (lf 132503030833321)))) (node (node (node (lf 11275534473) (lf 103915996881045) (lf 12765570287405265141786) (lf 3424537)) (node (lf 31337759301653) (lf 139101174472885) (lf 141302345490653) (lf 3408225)) (node (lf 123705863938201) (lf 116561655931074) (lf 68726792478797) (lf 119858847760436)) (node (lf 837765199746654370) (lf 14027448523) (lf 17181909224) (lf 138553095848026))) (node (node (lf 1695919) (lf 31339772813353) (lf 68725987057741) (lf 3244331)) (node (lf 10404368998033204142098) (lf 4228341815) (lf 61029942616135) (lf 3457393)) (node (lf 1351717) (lf 963883583378350274) (lf 7584211047) (lf 131953610063926)) (node (lf 15906250925) (lf 62128917192777) (lf 901214) (lf 138554572243056))) (node (node (lf 46731190542357) (lf 66524816023593) (lf 139103322218653) (lf 3391803)) (node (lf 10537361557) (lf 35738356260897) (lf 66527500755017) (lf 3539325)) (node (lf 100616656707747) (lf 8560226109437932765320) (lf 1080995317913796782) (lf 123158187999296)) (node (lf 16040452263) (lf 6107619411) (lf 1157563658807279808) (lf 16040452263))) (node (node (lf 30238247673875) (lf 33539064504349) (lf 123710025195679) (lf 3375445)) (node (lf 14966595743) (lf 1153027620096835744) (lf 136904835670185) (lf 98967321215016)) (node (lf 89464347826474012186542088) (lf 7315497029) (lf 8892402629997261095088) (lf 126458065109076)) (node (lf 1080969475564880044) (lf 120960574849172) (lf 3244301) (lf 1080969475564880044)))) (node (node (node (lf 630813) (lf 103366241058964) (lf 999920078253801626) (lf 3244315)) (node (lf 10330428900450345582600) (lf 139100905971869) (lf 1013431976714698912) (lf 3408231)) (node (lf 1008894837821505688) (lf 56630687899719) (lf 13429734148749316948012) (lf 128654940913716)) (node (lf 1053944579064422562) (lf 13893198023) (lf 1925339) (lf 131956428636256))) (node (node (lf 3422724115) (lf 35737953558553) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 981871590655615122) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3424627)) (node (lf 95119098552483) (lf 57729796874311) (lf 7449960527) (lf 116560715481146)) (node (lf 8707709976289488486564) (lf 132506252353743) (lf 7382745150) (lf 8707709976289488486564))) (node (node (lf 10182981046451145187346) (lf 34638710399019) (lf 9298167940976408625308) (lf 3277119)) (node (lf 14832378013) (lf 11806208975238511067168) (lf 66528037642281) (lf 100065759117336)) (node (lf 127005875314855) (lf 58829040083011) (lf 1974385) (lf 131954281152576)) (node (lf 62125695688745) (lf 6107586579) (lf 3219847) (lf 62125695688745))) (node (node (lf 87421443301523) (lf 68723839311925) (lf 122610245099679) (lf 3539285)) (node (lf 14966579351) (lf 13624713411) (lf 61030211084387) (lf 116559507521576)) (node (lf 128104447402121) (lf 15906480331) (lf 679987) (lf 119861129461846)) (node (lf 3959873587) (lf 122609976533143) (lf 3162383) (lf 3959873587))))) (node (node (node (node (lf 141841429446674) (lf 31339638579221) (lf 122060220711062) (lf 3326223)) (node (lf 118209782161559) (lf 95507501207548606221221916) (lf 1843297) (lf 3490135)) (node (lf 53330676293657) (lf 46734412161093) (lf 61030076801067) (lf 138549740404776)) (node (lf 1044931881915957384) (lf 15906480325) (lf 991288) (lf 131955757547606))) (node (node (lf 13691617436) (lf 105015642742935) (lf 68725718605909) (lf 3227941)) (node (lf 84122707067016) (lf 9298010295745849426076) (lf 7181492323) (lf 3195245)) (node (lf 6644080675) (lf 118211393167559) (lf 139104396091565) (lf 116560447045686)) (node (lf 7315234853) (lf 16040845519) (lf 208915598770268) (lf 2031736))) (node (node (lf 10403111059) (lf 35737953542185) (lf 121510733455565) (lf 3359031)) (node (lf 2214830101) (lf 106115691372703) (lf 1071984270166769830) (lf 3219847)) (node (lf 98967590576290) (lf 128106595147973) (lf 132507192090855) (lf 126456320278586)) (node (lf 11879702699) (lf 1080978823360118984) (lf 141304224686273) (lf 11879702699))) (node (node (lf 99516339658901) (lf 11584825526706189451290) (lf 6510338127) (lf 3522881)) (node (lf 6375612447) (lf 141300197744801) (lf 132506789404841) (lf 119856968712216)) (node (lf 819750800968704162) (lf 113813212455107) (lf 132507192107217) (lf 126457259802696)) (node (lf 132503030849705) (lf 1531270608053633044) (lf 3416479) (lf 132503030849705)))) (node (node (node (lf 13020446866) (lf 11363464596172608782356) (lf 12765570287955625001034) (lf 3277077)) (node (lf 963857191877664914) (lf 103916399665309) (lf 12986944728738600452128) (lf 3277149)) (node (lf 123705863954585) (lf 117111747289283) (lf 1071986469458493610) (lf 109963242962996)) (node (lf 10994736874783114616866) (lf 7449731147) (lf 17181909224) (lf 126458467762266))) (node (node (lf 148439304618014) (lf 104465886920854) (lf 53332555767885) (lf 3424553)) (node (lf 50031738724379) (lf 4362592311) (lf 7181459491) (lf 3309935)) (node (lf 11476967587) (lf 127007486173379) (lf 1957999) (lf 1490998)) (node (lf 12684992683) (lf 62128917192783) (lf 141304224522429) (lf 138553901154406))) (node (node (lf 46730922074131) (lf 66524279119913) (lf 139103322218709) (lf 3506487)) (node (lf 6241361941) (lf 860289795624386718) (lf 66528037642343) (lf 3441021)) (node (lf 10847144912193109426215) (lf 128106595131529) (lf 131407411994831) (lf 109964048269376)) (node (lf 11745452199) (lf 6107603027) (lf 141303956119745) (lf 11745452199))) (node (node (lf 810733705035423890) (lf 35738222026805) (lf 6376087583) (lf 3342663)) (node (lf 10805829787) (lf 1153027620231151776) (lf 136905372803273) (lf 131951596797976)) (node (lf 26940786663461) (lf 1053955576194228418) (lf 141303419314385) (lf 119860995244116)) (node (lf 132504104607917) (lf 120960574849172) (lf 3383707) (lf 132504104607917)))) (node (node (node (lf 13423018121) (lf 12617949348) (lf 14967087323) (lf 3522841)) (node (lf 10330428900450345598996) (lf 139101174472877) (lf 141302345490593) (lf 3440993)) (node (lf 123708011454621) (lf 116561924366530) (lf 68726792478765) (lf 123157382692916)) (node (lf 1053937981860438178) (lf 14027448519) (lf 2072811) (lf 1835104))) (node (node (lf 13825851550) (lf 31339772813337) (lf 68725987057693) (lf 3260715)) (node (lf 120407194820755) (lf 4228341807) (lf 13208364209916567371846) (lf 3482023)) (node (lf 29139809902627) (lf 1035941177416278210) (lf 7584211023) (lf 136351656640566)) (node (lf 12684992677) (lf 114912858317001) (lf 901182) (lf 12684992677))) (node (node (lf 46732801155093) (lf 66524816023577) (lf 139103053717709) (lf 3440955)) (node (lf 12684861595) (lf 35738356228129) (lf 66527500754985) (lf 3383707)) (node (lf 127004935774371) (lf 1044945627757707400) (lf 1080995317913600174) (lf 1572928)) (node (lf 16040583343) (lf 5839151171) (lf 3162371) (lf 16040583343))) (node (node (lf 47830433718291) (lf 68723570860085) (lf 123710025162959) (lf 3391829)) (node (lf 10671579287) (lf 6644342851) (lf 1117024664621465768) (lf 100066832859176)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 9445818464107209818288) (lf 128657088397396)) (node (lf 3691421747) (lf 1540282755446358086) (lf 3260685) (lf 3691421747)))) (node (node (node (lf 147339658756124) (lf 1499191) (lf 1810525) (lf 3277083)) (node (lf 88520954929301) (lf 7084401006900703232156) (lf 1153045214564941984) (lf 3424615)) (node (lf 1008911880453079196) (lf 12027736546106405347394) (lf 139104396091627) (lf 131953475846196)) (node (lf 1417261) (lf 14966972619) (lf 1925307) (lf 136354475212896))) (node (node (lf 5570207763) (lf 66524816023607) (lf 123709890978005) (lf 3424565)) (node (lf 2214830107) (lf 106115691405495) (lf 128108608413863) (lf 3539315)) (node (lf 99517145063587) (lf 57729259970569) (lf 7449960495) (lf 117660227125306)) (node (lf 7449485359) (lf 132505178579145) (lf 141304224751857) (lf 7449485359))) (node (node (lf 99516071190675) (lf 34638710399003) (lf 1826911) (lf 3350935)) (node (lf 12684861589) (lf 106115691421873) (lf 62129453998121) (lf 105563317338136)) (node (lf 100617059360931) (lf 58829979623499) (lf 13577312605488510992464) (lf 136352327729216)) (node (lf 62125695672361) (lf 1744981) (lf 3227907) (lf 62125695672361))) (node (node (lf 100615582834835) (lf 68723839311917) (lf 1008928926708973774) (lf 3359063)) (node (lf 14966841503) (lf 13624729795) (lf 61030211084331) (lf 117659019165736)) (node (lf 128104447385737) (lf 14027432133) (lf 203416228479026) (lf 123159664394326)) (node (lf 3691405347) (lf 14899929286) (lf 3211535) (lf 3691405347))))) (node (node (node (node (lf 1335443) (lf 33538661834773) (lf 1794139) (lf 3178773)) (node (lf 118209782145171) (lf 106115557187765) (lf 53332690051153) (lf 3359067)) (node (lf 10625612834976808796184) (lf 1459208065542299714) (lf 58830516477995) (lf 100067638165556)) (node (lf 1044931881915941000) (lf 15906611405) (lf 8121024568) (lf 136353804124246))) (node (node (lf 385055) (lf 12752183462) (lf 51133398294557) (lf 3309861)) (node (lf 87971199107208) (lf 1564735) (lf 6913024067) (lf 3309933)) (node (lf 6644129827) (lf 127007486189767) (lf 1135039063399416012) (lf 117659958689846)) (node (lf 7315365933) (lf 8781650092566125297862) (lf 208915598770236) (lf 2064508))) (node (node (lf 84672462880915) (lf 35737953542169) (lf 139103053766869) (lf 3408183)) (node (lf 4093911069) (lf 105015911309487) (lf 127558852591782) (lf 3375485)) (node (lf 98967590600869) (lf 114912455614601) (lf 132507192090831) (lf 128655343566906)) (node (lf 11879702695) (lf 1080987069898670284) (lf 141304224555201) (lf 11879702695))) (node (node (lf 117108525703317) (lf 11584834533905444192282) (lf 6510338079) (lf 3547567)) (node (lf 4228112411) (lf 141300197728417) (lf 136904835915977) (lf 123155503644696)) (node (lf 1035923583082487970) (lf 120410416455883) (lf 132507192107185) (lf 128656283091016)) (node (lf 132504104607919) (lf 12544200348022960848916) (lf 3449251) (lf 132504104607919)))) (node (node (node (lf 40134926082057) (lf 11363446580124630417428) (lf 12765570287955625000986) (lf 3277079)) (node (lf 963870386419851410) (lf 106115557138605) (lf 1585320401457250336) (lf 3318163)) (node (lf 123708011454623) (lf 117111747322053) (lf 1941613) (lf 116560312827956)) (node (lf 102815948431523) (lf 7449731143) (lf 2097401) (lf 131956025983066))) (node (node (lf 1433759) (lf 104465886920854) (lf 68725987057749) (lf 3162411)) (node (lf 50031738707987) (lf 4362592303) (lf 1892455) (lf 3408241)) (node (lf 11476983971) (lf 127008023044291) (lf 62129856929895) (lf 126456051843126)) (node (lf 11879686309) (lf 53331750395977) (lf 1153060608667254972) (lf 131957099724906))) (node (node (lf 46732801122323) (lf 66524279119897) (lf 123709890928797) (lf 3522871)) (node (lf 6241624093) (lf 1581121) (lf 62129454243913) (lf 3473789)) (node (lf 10847144912193109418018) (lf 1044949476249747652) (lf 131407411994799) (lf 116561118134336)) (node (lf 16040452267) (lf 5704933443) (lf 141303419248833) (lf 16040452267))) (node (node (lf 954848893111279762) (lf 68723839311931) (lf 6376054815) (lf 3424585)) (node (lf 10805829783) (lf 9445602264933595480224) (lf 136905372803241) (lf 136349643374616)) (node (lf 31338833158153) (lf 5436448843) (lf 9445818464107210014928) (lf 123159530176596)) (node (lf 132504104607913) (lf 14765695124) (lf 3178765) (lf 132504104607913)))) (node (node (node (lf 13423149193) (lf 12617949332) (lf 14967070923) (lf 3162395)) (node (lf 10330428896601853558792) (lf 139101174472861) (lf 141302345474209) (lf 3490145)) (node (lf 123708011454617) (lf 116561924391109) (lf 68727060930637) (lf 1474612)) (node (lf 1053944579064430763) (lf 14966989007) (lf 2072795) (lf 126458870415456))) (node (node (lf 1543675923) (lf 66524279136309) (lf 68725718556749) (lf 3309867)) (node (lf 120409073868947) (lf 4228341791) (lf 13208364209916567371814) (lf 3359091)) (node (lf 29140078370853) (lf 1035945575865442498) (lf 7584210991) (lf 138550679928886)) (node (lf 15906218149) (lf 132505178595533) (lf 770110) (lf 15906218149))) (node (node (lf 46732801187861) (lf 66524279021593) (lf 139103053717661) (lf 3506491)) (node (lf 10805813397) (lf 11806208975238779568176) (lf 57731273269289) (lf 92369177608216)) (node (lf 100617059377319) (lf 1044949476249747592) (lf 1080995317645164718) (lf 126456722931776)) (node (lf 8781505959783715651750) (lf 5839151123) (lf 3187075) (lf 8781505959783715651750))) (node (node (lf 47832447000599) (lf 68723570860077) (lf 123710025162911) (lf 3424597)) (node (lf 12819095707) (lf 6644392003) (lf 1080992019110232232) (lf 102265856147496)) (node (lf 89464347826477860678565896) (lf 14027432139) (lf 9445818464106941382832) (lf 131955623329876)) (node (lf 3959857203) (lf 1540282755446358038) (lf 3293453) (lf 3959857203)))) (node (node (node (lf 1417373) (lf 11437260579666835947558) (lf 53332555817045) (lf 3178785)) (node (lf 84122774184073) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 3457383)) (node (lf 1008911880453079192) (lf 113812943986883) (lf 132507057873101) (lf 102266795671606)) (node (lf 3020251173) (lf 16040714443) (lf 1794235) (lf 1884262))) (node (node (lf 5570256915) (lf 31339772715033) (lf 123709890977997) (lf 3473717)) (node (lf 1946378261) (lf 106115691405487) (lf 131407143297191) (lf 3252619)) (node (lf 99517413499043) (lf 12101532530700077023300) (lf 7449927759) (lf 119859250413626)) (node (lf 4228243499) (lf 132506252353741) (lf 141304224751841) (lf 4228243499))) (node (node (lf 117108257235091) (lf 34638576115739) (lf 53332690034775) (lf 3375425)) (node (lf 14832345237) (lf 106115691421857) (lf 66527500509225) (lf 109961363914776)) (node (lf 127005338427555) (lf 58829979639883) (lf 13577312605488510992432) (lf 138551351017536)) (node (lf 62126769446957) (lf 51132995624981) (lf 3260675) (lf 62126769446957))) (node (node (lf 118207768879251) (lf 68723839311901) (lf 1008928926708973726) (lf 3408215)) (node (lf 8191210140627843104918) (lf 111063963566275) (lf 59930565173323) (lf 123156577386536)) (node (lf 792726454291169416) (lf 14832771277) (lf 2039929) (lf 1753174)) (node (lf 3691405331) (lf 14899929238) (lf 3244303) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e943cf84cd0f45 0x1c8412986f48f6b 0x133626685808f6f 0x10023dcc06907e1) (w 0x179c36647bb810a 0x1ef62fe802c8bcf 0xb42ec86c50bf9 0xca41fe47bf800a)) (q (w 0x1f0e13d85a68f83 0x19123e2c2b30b69 0x1b0c2f747c78daa 0x1f26002801d0baa) (w 0x17c22eac5d50009 0x17f42edc01d0bb6 0x1f2e2f686728be3 0x17962f2863b0419))) (q (q (w 0x8823e5c7cb0cf9 0x1241f147cd80ee 0x1a7e35a869e8f9f 0xd23e8c1d50069) (w 0xe8c3e847d38a92 0xa3e14780248fab 0x1f5e0fb82750415 0x131a31ac6ab0c69)) (q (w 0xca420047d98652 0x19462f686508fb7 0x1afc31547dd84c2 0x1f7e21085a88c57) (w 0x19023f0c6cb0ce9 0x1002320c6790d32 0x17042c747e38632 0x1f9e14a80248fcb)))) (q (q (q (w 0xbca321c5eb0c85 0x11ec20247e983de 0x1fb623085b68fd7 0x1b223f7c5cd0b15) (w 0xcbc20246c98d96 0x4b609681948fe3 0xfaa3f9c4e90b19 0x9bc2d447f5861a)) (q (w 0x1fe60f782f08fef 0x18623fdc5350b65 0x2cc2fe86198d8a 0xe442da45fd805a) (w 0x13cc2c847fd8b6e 0x185e36186168fff 0x200632286d50cbd 0x162a401c30f07d5))) (q (q (w 0x14cc2da480589da 0x20262928024900f 0x16ca31dc6cb0c75 0x18ec330438b8716) (w 0x2036270858a9017 0x19e42d485e90da1 0x19e60e880348bd3 0x16da407c3290981)) (q (w 0x56c261481188c6 0x205615e82289027 0x18f240bc5e70ced 0x148c40445e78bce) (w 0x18b6360862c9013 0xcd229fc53f0b65 0x1b2c349481985f2 0x9d413146758cea))))) (q (q (q (q (w 0xb42f186049037 0x18160f782e88bc7 0xe2a40ec2870429 0x1aac32d43898712) (w 0xaee01682bb0c02 0xfd21c5c1e102ed 0x1b04340465b8f96 0x1f2e15685b68d03)) (q (w 0x16d240fc1490455 0xacc4084821855a 0x125624a80a69047 0x100a412c5490981) (w 0x20a623a8827864a 0x1612415c1510305 0x7bc175482d847a 0x1f4e2a587d2905f))) (q (q (w 0x85a418c3270981 0x45c05348338526 0x20de2a58576906b 0x1e8c3b184dd0e01) (w 0x20ee1c183149073 0x14aa41ec0890069 0x20fe1c3802508a6 0x130a412c3311049)) (q (w 0x1f9a420c54b02be 0x56c0c247e7852e 0xa8400f829e9087 0xbec1bc8314853f) (w 0x16e615585b88543 0x150c301868f0d59 0x1541064543805a 0x211613d85a88d5b)))) (q (q (q (w 0xf8a2eac5d70ba9 0x211e1e585d780aa 0x72424c24f0b09 0x14410645ef8bde) (w 0x21360fa82209097 0x17622f8c5f10059 0x1b5430845d98d8a 0x16f42c646118c8a)) (q (w 0x1dc15482208c8b 0x21461ea85d4909f 0x157225bc539096d 0x118c2d948538766) (w 0x215e29c84b490ab 0x131a2f5c5eb0cc9 0x584264466582c2 0x216e1e583e290b3))) (q (q (w 0x16ca42ec2a70b6d 0xf2c1f0485f8a62 0x218e0f0855e90c3 0x1dc2f6867d07ed) (w 0x1dc1fb45ed8ce6 0x219626f85868cfb 0x5d2433c1050915 0x196c42d486983c2)) (q (w 0x21ae12a85848cb7 0x21b633f86cb0d71 0x193634286990c99 0x1a72342c085014d) (w 0x1b04324469d8d82 0x21be1d984888c93 0x1f8a438c055041d 0x129425a47e380e2)))))) (q (q (q (q (q (w 0x1b2434948738a5e 0x21de24585a910eb 0x16ca43cc0690151 0x9d42d4487b8a66) (w 0x21fe28885a490fb 0x122234bc6990d2d 0x17fc016433b8676 0x220632682208bff)) (q (w 0x1aca441c2ab0b69 0x14b42da46b38d6a 0x221e0aa84c2910b 0x12d4341c69f0d05) (w 0x199c327488987ea 0x19be360866e8c9f 0x2032445c5cb0b1d 0x1b04309488d8b96))) (q (q (w 0x19de36086768c27 0x183a447c1f70415 0xb403c86010d56 0x15f443683f480f3) (w 0x21b617d836c8c1f 0x1c7a2fdc6c30bf5 0xa72448c1f703ea 0x1ae42be48938362)) (q (w 0x2256277858c8d73 0xb1444bc0810451 0x85406e806e9133 0x14442ae489b8432) (w 0x22761d9852f099e 0x89a44fc0fd0595 0x114c01248a185c2 0x1154012445188a2)))) (q (q (q (w 0x11bc2db445788ae 0x31c24548a38572 0x1b3434a84350b52 0x229e2698580914b) (w 0x22a607c80fd07fd 0x1c82455c161045d 0x1f142da88ad8556 0x7ec1598262915f)) (q (w 0x22ce0ad82269163 0x149e29380230a51 0x157c2d386c90d5d 0x173c1e085768a53) (w 0x3b4068811a916b 0x22e60a4817e916f 0x16ca45dc4610b65 0x10842d248bd8a72))) (q (q (w 0x22e609988b8917f 0x12334c6c50cd1 0x5540a245d98bb2 0xe1c06d80249183) (w 0x230e17582ed0366 0x23162b883810aed 0x169a3b6c4210ed9 0xf4c1fa48c78a22)) (q (w 0x1a3c2fb48c988d2 0x33410645f7803a 0x144141820c9197 0x233623385b680a3) (w 0xa0c2d448cf8572 0x17ec01648d1886a 0x147c29080248bf7 0x234e1df849e8a43))))) (q (q (q (q (w 0xbb246ac3d30ed5 0x1b2c35048d781a2 0x236608780348d43 0x2a231ec6c10c79) (w 0x1ad435148db8022 0x1ad600883568d47 0x23762b883990af1 0x237e1d283970aed)) (q (w 0x29a470c11105e5 0x6a40f948e38022 0x21b61bc886c8353 0x12472c24f0b0d) (w 0x177c00245dd8bba 0x162f080048bbf 0x722f0c5f50039 0x17e400e45f38be6))) (q (q (w 0x17d6300802c803b 0x4a2016c6030059 0x1adc2be41298c46 0x180635d857c8bf3) (w 0x1a2a2bec6bd0af9 0x199c30a46038d32 0x188e36a86868c2b 0x194a2fcc6d50bf1)) (q (w 0x1b2c34446538d96 0x1a1e36586b88ccf 0x18ba300c6c10c01 0x1b14304462f8d86) (w 0x18c636286308c13 0x1a92338c6c50ce1 0x1afc30546898d8a 0x189635f86248c17)))) (q (q (q (w 0x177a2eec6bf0bb9 0x1aac2f045df8d56 0x17d635585f48bc3 0xb2002c68f0009) (w 0x197400e402d8d1e 0x6a60e281a8803b 0x19763a084210e7d 0x52c10f880105ad)) (q (w 0x1a2e0fd82a90472 0x1692347c4e70b21 0x6d40a1465d8cba 0x18c34cc219042e) (w 0x1aae26d85828d4b 0x1c5a35bc0210171 0x1c35246b990fa 0x1c5421087128d4b))) (q (q (w 0x1ae635c85a704ea 0xfaa35dc0870451 0x197206fc3f101be 0x14443d0465d8d72) (w 0x2a41a680168d73 0xfbc1c1845901b6 0x136c3d246bd87e2 0x1afe185835089b7)) (q (w 0x11f2360c30f06a1 0x16da23ec47f0062 0x1ae43d1447f8566 0x1ce43e5871e8d73) (w 0x1ccc42f87308d87 0x11fc45646c588fe 0xacc39046cb8b6e 0x1b2c36146d58556))))))) (q (q (q (q (q (q (w 0x12de25284b68d87 0xe761d0839d05fd 0x1322365c4e30981 0x74c098471582be) (w 0x90436b473f839e 0x95c36d48018486 0x85a37ac8010dea 0x17c2400c06b0522)) (q (w 0xb5a1d6c3b1075a 0xd5a1d8c2a904de 0x87a456c3970742 0x118c3bd48e783f6) (w 0x11a43be48e988c2 0x1d52474c8e90f12 0x93438548eb8556 0x92437948ed8df2))) (q (q (w 0xfda476c8ed04a6 0x93438b48ef87a6 0x18643de48f18e02 0x23d630f810691e7) (w 0x23de08385e10c41 0x1a1a479c8f30161 0x78434548f983ee 0x23ee273858a8d17)) (q (w 0x161247ec0af0f91 0xad42f848ff849a 0x23fc3804901856e 0x240e1ca83c291ff) (w 0x186a482c2b30441 0x186e059805b0c16 0x241e0f0824505ad 0x1d9a484c6970911)))) (q (q (q (w 0x12da3b3c7af0766 0x4840a744b78296 0x82a0a7c17702ea 0x8a20bac271026e) (w 0x78416b4177810a 0x24361d784889217 0xffa248c1070921 0x137c3b1490f810a)) (q (w 0x244e230878a9223 0x1e8248ac58f0f49 0xaac2db49178b2a 0xf6e1ed85dc9233) (w 0x246e22e807107fd 0x175248ec86f0dd9 0xc1a48fc3cf07a2 0x14cc3e2492185ea))) (q (q (w 0x5d60fb81749247 0x10b42ed4925849a 0x23fc48a442d8862 0x249e29887c4922b) (w 0x1c5a494c5450981 0xe430d4915922a 0x17f60e085fc8c37 0x1e8a495c5970f4d)) (q (w 0x41c246492d90be 0x99401c80b2891b 0x24be30c8631031a 0x24c610680bf04c5) (w 0x4e2499c0f305dd 0x15c10649358c4a 0xfda49bc1f704e6 0x12ac30049398796))))) (q (q (q (q (w 0x76c1d6493b879e 0x1d6a0edc55f0aba 0x1e8249ec7590a62 0x1d5a49fc7a30a62) (w 0xe2424449418a66 0x25162c287a49287 0xd24a3c3210019 0x11e401a49498662)) (q (w 0x25364a484051297 0x16da4a7c2c30069 0x254632382211236 0x17620c9c12f0325) (w 0x203a1e7c3cf07a2 0x11944a1495389c6 0x25561c783f49287 0x255e1e8804f07c5))) (q (q (w 0x8441f18135079d 0x83402780b292b3 0x84249bc1f7126e 0x243c3a8495b80ae) (w 0x194449b826292bb 0x7dc36686c70c7a 0x6843ee8638926f 0x10e42f7863982ea)) (q (w 0x24dc43e85a7086e 0x9d42fa85fb0c3a 0x24de3fe87dd83ee 0x4dc059804f0421) (w 0x49c282818d0032 0x1804328826304c2 0x7dc36686c70c7a 0x258609a87c892bf)))) (q (q (q (w 0xe4300850504c9 0x1834497805b007a 0x1daa282c5f50f7a 0x258e39286e1121e) (w 0x25962fb86a70a35 0x123a4b3c5010319 0x250c1c4843311ee 0x12ac284496988ca)) (q (w 0x176c497835b0a26 0x16c42ff87bd0bba 0xadc0fb827508ca 0x4dc108435b856a) (w 0x1834000805a8a13 0x1ef2282c5f50a0a 0xfda4b4c5db12d2 0x243201bc03707ae))) (q (q (w 0x7dc31c490d8866 0x14f429b851a8c73 0x17dc3de86a70b6a 0x169c21986390bb6) (w 0x1194233827510fa 0x16d402585fc92d7 0x1944106826304c2 0x25ac36686c70c7a)) (q (w 0x119423381f704ea 0x23442f380508bfb 0x25be364895092db 0x7dc231896b0ed6) (w 0x194449849718b6e 0x234436686c70c7a 0x25ce4b585b69263 0x24c60fb82751261)))))) (q (q (q (q (q (w 0x24c44b9496b92d6 0x25d649a85f292e7 0x10ee21d85e10d19 0x98c106863d0ca9) (w 0x18e421d80c3019a 0x9d443e85a706ea 0xbdc3df463983ee 0x17ec30f468d871a)) (q (w 0x2a23dfc1070c3f 0xf6420640db81b6 0x1ef42ed85d906de 0xdbe23089430912) (w 0x122c2fd80c511e9 0x49434648f59286 0xf340278601081a 0x1db6217876c8d1b))) (q (q (w 0x25de137810505b1 0x17c24bcc3770785 0x12244a1827706e2 0xad415b85a90b4a) (w 0x2d4006497b8b6e 0x25de1558976816b 0xd02482c1fb1209 0x1ef21a0c389071e)) (q (w 0x9821c4c2b7056a 0xe3e13b85a70342 0x212a248c3ad0921 0x632425c1f704e6) (w 0xdd42ed497d8c62 0x9ce13988ca92ff 0x232e399890f0f09 0x2606390895d0db9)))) (q (q (q (w 0x1e2a139c1f704e5 0x10c03649838b2e 0x574113498581a6 0x26260068035130f) (w 0x1322355c24d0d55 0xeb4246498b82c6 0x21bc064848e891b 0xcbc006498d8766)) (q (w 0x26461618948931f 0x1e924c9c24d0e01 0xe6c1b648ff91fe 0xbe420d80210b36) (w 0xfbc1f5898500da 0xbe41a2831086db 0x7dc1388508932b 0x241e13689068a13))) (q (q (w 0x92c42581750bb5 0x123c4c681069097 0x188424641078766 0xece3de85f5085a) (w 0x14dc298892f0f79 0x2fc09a80e908c2 0x98c2db85b50ffa 0x194c106888f02ea)) (q (w 0xb5c33186610c7a 0xaac136824503c2 0x17042de87a30eaa 0xf2c1fa442d83ee) (w 0x245421687a6891b 0x1e7a216c70111fe 0x26363d1848f8a66 0x17ec21985190bdd))))) (q (q (q (q (w 0x9d4366887d0b4e 0xadc0fb824b12da 0x242432b4997856a 0xeb4425892f0866) (w 0xad415b896d0712 0x5d413a81f7041a 0x195e12587d7026a 0x1e82484c68f0f3d)) (q (w 0x172c3d1885f0b36 0x99409a818c9333 0x7dc06280bd0422 0x266448a40bd8032) (w 0x4d41b740c591fe 0x8343eb81750096 0x1b4431e86230d2e 0xadc15a86cd0d8e))) (q (q (w 0x1e3c21087ed10fa 0x7dc125896d04ea 0x21f443a848886df 0x5d41d686570842) (w 0x92c4b689970c7a 0x14d415a82b703ee 0xdbc2db85b310be 0x172c3d1436f8b96)) (q (w 0x24021d6c91511fe 0x234432e84330a32 0x41a32bc25910fa 0x24242fa87610c42) (w 0x1a5c15a82b70842 0x1efa083c6570da2 0xe24318848b017a 0x18f43288697020e)))) (q (q (q (w 0x195c36686c70da2 0x24541b782cf04ea 0x217c47f842d018a 0x14d42db82b5056e) (w 0x2f61d685b30a66 0x176c3b483af067d 0x6743378301068a 0x1b401286cd07e2)) (q (w 0x1074222844910fa 0x21c2c8836d0996 0xacc1c483190e66 0x1e142fe83fd07fe) (w 0x118c232846108ba 0x7dc125896d0122 0x12c09a835a818b 0x18fc3598560820f))) (q (q (w 0x240442581dd0a32 0x10cc24381dd8712 0x7dc125896d08ca 0x11841ad433f8b62) (w 0x1f5c0ba804b026a 0x18f43518651041a 0x21f436686cf0d8e 0x7dc4b68275067e)) (q (w 0x14c40c6433f8496 0x187431a85b50a6e 0x98402581350166 0x8343eb817504c6) (w 0x1b34363863d0ca2 0x25b4062833f12d6 0x172c13a81f70496 0x1bb2025c46708c2)))))))) (q (q (q (q (q (q (q (w 0x132c2c840c59196 0x1dfc487872c867f 0xacc231845d0dd2 0x8cc4b7896a86b7) (w 0x11740fb8785018a 0x14642ed436d88c6 0x1a5c284896886df 0x169c36686d10c7a)) (q (w 0x9d429b87bd06de 0x10d41f780490b6a 0x1194233841d0866 0xe4284818c86df) (w 0x4d410843ad8002 0x2cc00c80bf031a 0x17d431b861d075a 0x16d429b8531005a))) (q (q (w 0x18f4328826304c2 0xdbc43e86cd0d8e 0x1184167827503ee 0xd6c1b6846508ce) (w 0x76a025c5cb0096 0xcfc42581750a2e 0x1b34367863d0d66 0x17f42d886570712)) (q (w 0x119c0fb824b12da 0x25420edc46108ca 0xacc119820d0c76 0x243c35e87290092) (w 0x1e3c0ed86e50b22 0x1174230804b11d2 0x7dc48a85cb017a 0x23fc21682750b46)))) (q (q (q (w 0x2f647585b68097 0x92c4b684610bf9 0x8cc4c041db83ee 0x186c131433f848a) (w 0x1b1c31e8651041a 0xcfc49889730d9a 0x119c23188eb03b6 0x12c05e845d08c2)) (q (w 0x10b413a81f707ba 0x14643fd89008097 0x169c219842f0eee 0x92c4b6827510fa) (w 0x1543b8433f83ee 0xcfc366863d041a 0xcfe13a81f70496 0xd6e43e842f0ee1))) (q (q (w 0x10bc48085350eed 0x14d4282436d8866 0x15c3b8436f8eee 0xad415b836e875b) (w 0xebe29a87a286df 0xe24497893b0bb1 0xadc1b7804f075e 0x16cc0fb8275056a)) (q (w 0x7dc31e820d075a 0x1a343b8436f84ea 0x5d409a836f0842 0xad415b87d7041a) (w 0x1b3431e86230ca2 0x1b1c2d981f704ea 0x10d41b6436f86b6 0xebc1d987a286db))))) (q (q (q (q (w 0x16cc15582b5056e 0xf8c1e78388875b 0x24841f343418682 0x19dc33483cf0c02) (w 0xecc1d783888767 0x5c40b781350682 0xeb400d80570422 0x19bc33b836d0ee2)) (q (w 0x7dc13a86cd0c7a 0xd6c36886970b66 0x16c01b876a8037 0x14d41c4860902ee) (w 0x10bc39287770dc2 0x142447a82b3054e 0xad415b801b0032 0x1b34340863d0556))) (q (q (w 0xd6c36886970b66 0x1dda00cc33f06de 0x10cc217848703ba 0x92c4b685b108ca) (w 0x5d4083401b83ee 0x1a8c32887d7041a 0x1b3436786c70c7a 0x118413a801b10fa)) (q (w 0x6e0fb824b12da 0x258a01bc5e70419 0xaac2484107885e 0x17d431086d10d2e) (w 0xadc02b8465056a 0xbd41f0416f90fa 0x6241e785dd0c02 0x15c059826502de)))) (q (q (q (w 0x17fc30c8959009e 0x119415a82b70712 0x18f436386510cee 0x7dc13a887d0d9a) (w 0x11742308463018a 0x6c08389630566 0x172c00c845d08c6 0x92c35640198566)) (q (w 0x1174231895c8037 0x250c1c4895911ea 0x18f434b801b0dba 0x21f436686d10cee) (w 0x643a786d5085e 0x7dc15b82b50556 0x76c2db401984ea 0x8cc49889708037))) (q (q (w 0x16dc231845d12c6 0x4d44ad401b8036 0x257c1e883cf0166 0x17d43de86370c3a) (w 0x98c366863d005a 0x1b1c32882610382 0x10bc43e85b503ee 0x16dc23384650036)) (q (w 0x12c00c87ed04ea 0x1c0421688ff122a 0x1ef4298897c8033 0x4d407481c10037) (w 0x1e52016c7fd0b6a 0x49c4b340198032 0x31630f81088097 0xc42083c0190e2d)))))) (q (q (q (q (q (w 0x253a084c2fb06f2 0x21c0064127858a 0x5c628c85a682df 0x9e42d4418984ee) (w 0x9444bb41c1886a 0x776270859083b7 0x982119c26d1215 0x5d44478263005a)) (q (w 0x198c330863d0ca6 0x6e074801a805b 0x1f2213bc85f122d 0x103405780ad0846) (w 0x9dc3d342f58826 0x14c42da42778f46 0xd0622683ee867f 0x1e921adc29508a1))) (q (q (w 0x1a121b6c7a30d56 0x45c176436f822e 0xad429b85b4875b 0x96e12d85b4875f) (w 0xd2016c02d0465 0x1c021d9c47708ea 0x14cc3d443cf86da 0x163a1e8c5b310be)) (q (w 0x10f41f743e78b9a 0x10ce17c8310885b 0x163a119c2ab0465 0x91401644878b7e) (w 0x1ecc3af82ab04da 0x41c13b83e7090e 0x1ab2016c3cf03ee 0xb43804277848e)))) (q (q (q (w 0x1b1c311840c805b 0x1ff407487dc879f 0x7dc3288263075e 0xebc3de40e984ea) (w 0x624214842b0bb6 0x10a6236846b10fa 0x12462c785cd0ea9 0xf9c47545059232)) (q (w 0x10a621486388a13 0xebc2da81350035 0x1f5c0ba826104c6 0x1b34363863d0ca2) (w 0x12143fe84290037 0x24da09ac27503ee 0xa6014802b08d6 0xae43e842501d1))) (q (q (w 0xac32f82330921 0x7dc014801b026a 0x124200dc13504ea 0x1e8c284801b048a) (w 0xb4083836d0a0a 0xa609281388037 0xae091819f0319 0xeb2016c01b0e01)) (q (w 0x3a63af86f10b9e 0x103a092c04100d9 0xeb43744135879a 0x3a42e181758eaa) (w 0x3a615582a71092 0x11440cfc3bf0945 0x1ba414a87e7022e 0x212415585c30eaa))))) (q (q (q (q (w 0x2a41e080168467 0xa9407080dd0946 0xdb608b82f10362 0x8cc3af86f10b9e) (w 0xa9c12c80e91092 0xb408387a50556 0x8ce234877e81d3 0x3a41d6c5c90b1d)) (q (w 0x2062074c02d020e 0x10a620083af8742 0x1d8a282c24b1289 0x14140ba450990ca) (w 0x41c2e782ab054e 0x5d61558755005a 0x14fa2b0c5450985 0xdb4374446b88d6))) (q (q (w 0xa7c2e782a70a0a 0x96407485a302ea 0xa3a074c02d020e 0x19041f141759002) (w 0xa7e13a8425041a 0x191a1b6c0f30231 0xbe419b45058bca 0x179620f85d68b63)) (q (w 0x193c2be45e7879a 0xa6414d80248beb 0x8400f852a8533 0x17f603482168537) (w 0x2222304c0f30239 0x17e4363461b894a 0x188633a848a8c3f 0x2a405280ef0239)))) (q (q (q (w 0x18d618d88728c63 0x47231cc5330a51 0xb0c116463f8106 0x78c0eb464182ae) (w 0x32c42d41d782b2 0x31c16b40cf819e 0xf341f1464f85b6 0x197615b88cc8caf)) (q (w 0xa162f086590509 0x196603b88810cf9 0x20ba32fc4370b49 0xa040b846698b8a) (w 0xa0629d85fa82e3 0x169a2fdc1650991 0x172c402466f806e 0x211c23485ec8ceb))) (q (q (w 0x13a42c845ed879a 0x1a8e077808e8d1b 0xb5a09bc13712c1 0x11a42db46ab84f6) (w 0x87c0b686aa8d5b 0x18f432485eb0416 0x82e217887c82db 0xf8a35ec5c91019)) (q (w 0x16a2376c3cd084a 0xc0c3e446f1884a 0x198636486608e4b 0x1ca60f0827b0a51) (w 0x20523b0c1d102cd 0x7240f94777810a 0x38c07285b68f1f 0x396217886081c7))))))) (q (q (q (q (q (q (w 0x1efe1e9845f07ed 0xfda3e4c3bb0add 0x1c440f47d788d2 0x1fee29c85b48fbb) (w 0x204a3ebc3d30fad 0x159424f480d89ca 0x212e234885e903f 0xd4a42dc2bd1165)) (q (w 0xb32439c3c109c6 0x35c10b48758b32 0x35405c48898526 0x233623485b29197) (w 0x122a47ac3850621 0x128a081c1030862 0x1ef2218c3c10b9e 0x16d43fe80e3037a))) (q (q (w 0x23fe0f78578837b 0x31c2f8490b8b8a 0x2434244848b0756 0xeae0ac84c2818f) (w 0xf0424c490d89ca 0x39c06188f2922b 0xeca209c413081a 0xca426083fd0a96)) (q (w 0x34405c48f389c6 0x34620d859f01da 0x921ecc3d907b5 0x17ba1edc38701c2) (w 0x16942d4851704f2 0xa2c146802484f3 0x2486004806e922f 0x1d8611587610451)))) (q (q (q (w 0x12de38f84b70e8d 0x852497c1ef0ae1 0xba42ce81c5025a 0x85c06980d704d2) (w 0xd62096c2bd003e 0xfba0e2c3570b62 0x1b2443f45b180d2 0x1abe44e842f0d5e)) (q (w 0x220a3e6c2ad0f99 0x9441c5487f8a62 0x25521c5c4dd001e 0x14143e643918722) (w 0x8ec02a827b03ea 0x14640ef855e89bb 0x10dc18283e08a0b 0x1f3621c85a88abf))) (q (q (w 0xfda44ec2a70b69 0x1f2a075c5b701d6 0x4ac0a143f788c2 0x24de004806c9263) (w 0x24ee003812b1135 0x89a4a2c06911b5 0x9d42d3494f82a6 0x2566034821892ab)) (q (w 0x19ba29fc4650a7d 0x2405c466f84ea 0x2576003806c92b7 0x217a4afc0850455) (w 0x1084244496188c6 0x1f740b9496388c2 0x266309862d0132 0x9ac0b9c049042d))))) (q (q (q (q (w 0x259e15988e68fbb 0xd62418c8310069 0x64a4b4c355072a 0x6840254193839a) (w 0x152e2a5890c8097 0x215a267c4cf0c69 0x8040164635894a 0xa7e0fb829e805b)) (q (w 0xbd2074c16b01d1 0xcc2a942f5879a 0x80400c45518aa2 0xa7e1e6829e8033) (w 0x3a200dc16b0035 0x2241ff40e98402 0x215e0e980348aa7 0x61a486c0110309))) (q (q (w 0x3e43ea496b8022 0x25b635787a08fab 0xd541ab837d0629 0x2924b9c33712e3) (w 0x47408f80d70022 0x25f60ab8226823f 0x26061c98377078d 0x1e224cbc37f08b5)) (q (w 0x1db63b6876f084a 0x16923c4c0450171 0x7ec383461f8c3e 0x58c11349998e12) (w 0x70c1c685429337 0x188c2db85b3081a 0x267623880348a87 0x60a4cfc3a10cf1)))) (q (q (q (w 0x1ec00649a182aa 0xacc0fd88809347 0x25e61c989789103 0x15e24d2c1ed05e5) (w 0x45c25049a789e2 0x9f40ef82d69353 0x26ae2e7892e83bf 0xff24d6c4f11219)) (q (w 0x3f401a49af864a 0x16924d9c1d51363 0x35c08c49b5884a 0x1e2607a8788936f) (w 0x130a3ecc4eb0fb1 0xbf41b549b989d2 0x1a0c1fc436b8736 0x225218dc31b099e))) (q (q (w 0x135c25c43f98b96 0x113c01246838296 0x10404549bb8896 0x16024dfc3ff137b) (w 0x1f5426149c18f6a 0x207a3eac22b098e 0x19410b45638ac6 0x6e40db821a903f)) (q (w 0x6d407082a29387 0x20162e4880481c3 0x21624e2c2ad0eb5 0x17f24e3c3a1074a) (w 0x111401249c981b2 0xc9c26249cb8892 0xa124e6c4e30a92 0x107c3c849cf834e)))))) (q (q (q (q (q (w 0x13543cf479d8f3a 0x94c3a844d58e02 0x15b424e46fd8dfa 0x27460a9800c8adb) (w 0xdb6251836d0931 0x274e12a82430e41 0x274c36e823d0db5 0x6f4064897e93a7)) (q (w 0xb643e188450346 0x9ec33186cd0d56 0x68e03380248193 0x10420dec291051d) (w 0xb54245428f884a 0x1b4434b85851022 0x204216cc42f08c6 0xb642d4858505a2))) (q (q (w 0x56c11542d9885e 0x1aae272890a8823 0x186a140c53d0501 0x1e7c3bf83cd0a66) (w 0x1e843d1878b0ee2 0x183e1e5860e8a7b 0x20c230dc3950665 0x50a485c4c302c6)) (q (w 0x226e44d806f003e 0xd941d3837d05fd 0x25fe0f0852886cb 0x65a312c6250be5) (w 0xe944d9419783d2 0x27560e485749367 0x13944ebc7d51165 0xcbc26449d982b6)))) (q (q (q (w 0x2646162899093b7 0x277616382c90069 0x5fa4efc0810459 0x124c1f549e183c6) (w 0xfc406f806c93c7 0x279e212884493cb 0x1ca2488c9110e01 0x2b447e45118a22)) (q (w 0x23f60a0821a8e53 0xfbc1c184570532 0x12824f4c7b900d2 0xe0c0de49eb8782) (w 0x268609e89a093db 0xc241a9837705fd 0x7bc272818486a7 0x67e2e7819e93df))) (q (q (w 0x27c612784d30b0d 0xa924d4c5cf1351 0x23a152c0210046 0xd24f9c0f5008a) (w 0xdc44e749f588f6 0x27de4db849a86e3 0x1e524fcc42f0f29 0x27f63bf89fb88c6)) (q (w 0x27fe3d084a50f3d 0x28063d088bd0f3d 0x1e6e3c284630f35 0x280e3cb84630f01) (w 0x1e921e8c3d10f45 0x14e43cf4a058b02 0x28262da8a078f42 0x106c505c45d0b6d))))) (q (q (q (q (w 0x2e4507c2a7141b 0x2c18a8a118042 0x167c01882a1000e 0x27e64fc87709427) (w 0xd141fe4a158b4a 0x28660de8214942f 0xb9624c82e50935 0x283240dc1f71035)) (q (w 0xc4401083790172 0x167c0058007054e 0x1fec3a34a0d8062 0x5fa50dc1070e8a) (w 0x2e20cbc131032e 0xe7c20d40b981a6 0x92069c859138e 0x271e50c806b027e))) (q (q (w 0x13c450d85cf1229 0x4ec0d1808c943b 0x1c0a9822b032e 0x65e50e84f48277) (w 0xf9c27ac1070e85 0x271c1fe813b032e 0x4ec27a419787de 0x271c0cb847908e2)) (q (w 0x1c1f780b901a6 0xb2c15380330062 0x166c0188033059a 0x28341a68345061e) (w 0x106a069c59f1426 0x1d0a09dc0fd01ee 0xa9c50440bd817a 0x28362e78574832f)))) (q (q (q (w 0x16d43cd85331405 0x1fec3d04a138b6e 0x1cb449387a0943b 0x28863a18a1f8f46) (w 0x2172511c6b90f4d 0x28441884a2588ba 0x21b4017800b000e 0xd1438a4a1181a6)) (q (w 0x1c560cb81d51422 0x1d52508c5d30b1d 0x166c38a4a2783c2 0x106c2cd886c8e2b) (w 0xc6a514c0fd01ee 0x1c5401a431b80ee 0x6ea069c0d31452 0x9ec38b4715827e))) (q (q (w 0x167c0694a2b8eaa 0xd1417c831281a7 0x8401182a2945b 0x28b42648a088547) (w 0x28be0e881d5054e 0x28c61a5837d062d 0xc4c18b80090d6d 0x286e2788a1a8d6f)) (q (w 0x2a2519c6b90b4d 0x28d6022808d0172 0x15d2021c0430171 0x138c50d40b98b8a) (w 0x283e1508a0e9437 0x15a424c86991435 0xa9c2788035074e 0x1140688a348ad3))))))))) (q (q (q (q (q (q (q (q (w 0x15a42a884bb0456 0xff407b82cd0086 0xd3401a83a70832 0x283c07b84190d6e) (w 0x28c451682a101a6 0x2dc0064419945e 0x12ee27485fa816f 0x1ba220cc59f0831)) (q (w 0x1e843cf877f0636 0xfba18dc7630e5a 0x21b42b4c41b0086 0x17ee20c8033005e) (w 0x2f2507c0311451 0x28942fd4a1b88ba 0x28d650782cb1453 0xfbc51bc0630019))) (q (q (w 0x17ee50585fa9473 0xd4043832b0019 0x13d2195c3ff07fa 0x106c0218a3b8d32) (w 0x283c27184e50212 0xa9c50582a71412 0x8dc3964a3d81a6 0x1040064a3f8e2e)) (q (w 0x290e1dd80349483 0xb8c01a85491419 0x28242e78a43093e 0x28f41618a0f054e) (w 0x283c161899d146a 0xb32171ca3d146a 0x283c15382e30bf6 0x13ac352810685c7)))) (q (q (q (w 0x15a417d8109001a 0x284a2fdca0f0e86 0x283c15385fb0656 0xe4c17245fb8586) (w 0x17ec507856910da 0x13a41e842e5944a 0x18c4c784008bf7 0x28362d883ef137a)) (q (w 0xb8c1728a290599 0x106450780d3146a 0xb438840d38b3e 0x10c20d42e38e7a) (w 0xb9650c83790432 0xde63a285330e91 0x1bda20cc3c9074d 0x100225bc745096e))) (q (q (w 0x1cb2507c3ef0082 0x28963a18a1388fe 0x28a639682430dd1 0x65a069c59b01a5) (w 0x12843ca4a3589c6 0x59407882c50ba2 0x14b41d384c9006a 0x1dfc2db85b508c6)) (q (w 0xa9c51a8a0909d6 0x65a250c3fd0016 0xc5c51784a109ce 0xa845168a311076) (w 0xa9c50580d30706 0x2e60f680b8832f 0xb320cbc597032d 0x27f42db44a18066))))) (q (q (q (q (w 0x10f4505c2a70ba3 0xe0c4ca819707fa 0x11c006419781a6 0x86c09f800c808f) (w 0x27560ea89d48437 0x34e0698415032d 0x65e3a187f70ea9 0x28b613a826f0e15)) (q (w 0x28be07c80f7008d 0x1282069c59b01a5 0xb438744a18062 0x110c012470f8e76) (w 0x1cee07c80348887 0xc4251aca3f0b05 0x252c1fe4a3d89da 0x1eac29c87ae9297))) (q (q (w 0x14cc29887a89487 0x290e2da87a99486 0x20ea36ac6d50e85 0x85c27a4a45887a) (w 0x106c3c483fe948f 0x1d1c15587589493 0x29362658a049497 0x1d0a527c6d51109)) (q (w 0x294650488eb91d6 0x106c24d80ed0ad1 0x1cdc29c87c481db 0x1eb63a587ad0f62) (w 0x292529c9fd1449 0x1a8e05486a50d46 0x1cb452ac2b30e85 0x262635d898894af)))) (q (q (q (w 0x1cb252cc47908f6 0x204252dc7431162 0x29763c187991496 0x266252fc4631179) (w 0x21543a948919122 0x220c3a147538ea2 0x290420047538ea6 0x298613a82649333)) (q (w 0x6f401287150019 0x10c238ac06b00c6 0xab438f4a63821e 0x1b143a1471f8e72) (w 0x2676239899c8d8b 0x862532c45d0b65 0x5e40a9800d0082 0x1d0a533c229044e))) (q (q (w 0x1044e84a69945a 0x8524e8c229044e 0x1f143964a6b8282 0x289c3804a6d8e86) (w 0x19563248654944f 0x63206ac0d511ad 0x6361328263037e 0x235e13080e70165)) (q (w 0x106a4a0c9410eb5 0x1d5a537c0fb01ea 0x1cf2538c7450556 0x1d1c3a0874514be) (w 0x116022800c94bf 0x1c6e3a3802d0e35 0x29ce3a4802d0e39 0x29c253ac3a10669)))))) (q (q (q (q (q (w 0x29de2db8a4b0a72 0x1e0c3cc80e50ee9 0x25042d940e58f62 0x20401a49419232) (w 0x1c24422873894f3 0x29c253dc5a9145a 0xe5c2b44a71917a 0x100253ec3c50062)) (q (w 0x11ec23c89bd066a 0x27da540ca4914ff 0x21b420b80310726 0x1d1c29985108727) (w 0x1d143a487090e72 0x1a2c38345118dee 0x1c7438c86f30e16 0x1446288802d145a))) (q (q (w 0x1a2e4c28a7f0835 0x1c7438c89230e0d 0xa8c10a46f7805a 0x8c11383e71262) (w 0x1c7652b8a088e13 0x34c18a87090b36 0x293418984e709e6 0x11742cd83d08e73)) (q (w 0x89c537893105ca 0x12da172c2a10452 0x1b3434e872d0f8a 0x1cb41598a08896f) (w 0x1ea425b8a1490db 0xb942cd8a230f5a 0x132c39c80231422 0x13b418a883b01a6)))) (q (q (q (w 0x293418984e709e6 0x1c6c53885b6896f 0x8a43c4841b08ba 0x14443d647398b36) (w 0x1ce626587390a23 0xa8441d80d30b36 0x13cc27683150042 0x12dc526831309ce)) (q (w 0xc5637b87428543 0x13d452683e70541 0x293418984f3096e 0xe4c53280ec8543) (w 0x16c41a5859b0f52 0xf9c150842d148a 0x8a42884313949a 0x105c1c9849b013a))) (q (q (w 0x34c265859b0e72 0xd2c150842d148a 0xe4e52684f30626 0xd400689870629) (w 0x35c24d847108e6 0x2914069839300c2 0x13cc1a582a1085a 0x29341f38313149a)) (q (w 0x11741f380bc80c3 0x424188837d01da 0x29341508a4500c2 0x1b0a030ca4d075a) (w 0x3b422e870907ce 0xc4e016871681db 0x138427483158e86 0x424188837d01da))))) (q (q (q (q (w 0x291403084e709d2 0x18652682a101a6 0x3b60308a111499 0x8540d581af0e29) (w 0x6f41f7806b004a 0x6ae07682a1061e 0x6ac1f4821b1395 0x293427981bd0d4a)) (q (w 0x13d407682a1061e 0x3b60308a4d09e6 0x1e8c3bf89fb0635 0x16c42cd8a671502) (w 0x841c184f707de 0x2f20d5c1090622 0x27f41e8421b93fa 0x100404e82e88637))) (q (q (w 0x11e401a833503c6 0xc6c3458a4908f6 0x13dc1f7859b13a2 0xe4e2cd831a8697) (w 0x6ac152834b1421 0x42418880210706 0x293415080d301da 0x14e450140ed80c2)) (q (w 0x6ae3a98a5d0d86 0x166c10a8931044e 0x100452c808a854b 0x292423d8479066a) (w 0x17f41f78063054a 0x8c01081090546 0x28f4277888b0706 0x41c52f42a589da)))) (q (q (q (w 0x214361434b8b36 0xcd42008a0f00da 0xd2c524847908ba 0xe0c152888b07de) (w 0x13bc51e81090042 0xa8406980ed09da 0x232076c061149a 0x14c43a342a594de)) (q (w 0x1cb452b85b51162 0x9ac2d386c70ca2 0x2ac01781f105d2 0x1e6c20d856901a2) (w 0x1ec20f8c6c508ba 0x1d2c3d98737124e 0x86c152822903e2 0x166c51180630b62))) (q (q (w 0x89c36241f187de 0x3422e803502be 0x7c4524847b08f2 0x18e1f780630b36) (w 0x18a0afc59b1441 0xe0c01184e109d2 0x139c08483110042 0x18407684e909ea)) (q (w 0x165c52680d30542 0x18e217877480c3 0x3b639682ad0ea9 0x2822084c2870bf9) (w 0x7c63968755055a 0x231a030c59f00c1 0xab4397421b84f6 0x173c24c42a18eae))))))) (q (q (q (q (q (q (w 0x10b64e28732882f 0x1d62238c1f50e59 0x1cc225bc731055a 0x15d2288c7590f96) (w 0x1be2298c397074a 0x15a63db823d0482 0x1a2e3aa87cb0e59 0x16dc288885f0859)) (q (w 0x1c2653b85b28def 0x126a38ac97d1449 0x14e4288456d8ada 0x138452845118b66) (w 0x29342cd859f1116 0xf444cd86f68e5f 0x2c25d83d08e63 0x13a418d473385f2))) (q (q (w 0x18e03187988637 0x252a39cc3a50aa9 0x25843a0478988f6 0x41c171871b14e6) (w 0x8a415285b105c7 0x1e2439c84f70976 0x2418587890636 0x267417c82fb0016)) (q (w 0x1c6e23c89f4854b 0x1b3433b892d01c9 0x50c10a826b0b4e 0x288c18b82e30046) (w 0x89a072c3010f4e 0x394273874182ce 0x17ec072c00b0e66 0x267439c82a50e36)))) (q (q (q (w 0x117439842a588ba 0x1c6e152858f0b9a 0x13dc4cd8a0d0629 0x1c6c24185fb005e) (w 0xcc22e800b0616 0x1b122fdc2a5005e 0x1b1638a84f71336 0xb9400f806f0d31)) (q (w 0x21427a858f0ba6 0x13cc27384010e3a 0x17ec38d84830d8a 0x34c1528033005e) (w 0x293417c800b0012 0x1cbc22e80610b36 0x6c401242a58b3e 0x172c06a82ed05e2))) (q (q (w 0x232c10b834a81ab 0x1384277841b0086 0x59c11781aa85cb 0x354172802f14de) (w 0xbe41fe830d0ada 0x167c20d800901a2 0x138427782fb0016 0x8bc270871c81ab)) (q (w 0x1adc0178a6f02ce 0x13b427784e101aa 0xbec005859f0836 0x59e53e849a81ab) (w 0x106c02188cb148d 0x155411484ba8357 0x6ac018802f14de 0x232c10b41ab89ee))))) (q (q (q (q (w 0xc6c0d540438086 0xc2c1fe830d02ce 0x167c00480d105f2 0x59e06a82fb0016) (w 0x6ae0688a310935 0x29bc3f5822914a5 0xbc07242e58d6e 0x154427a89fd0086)) (q (w 0xb9427984e7142e 0x167c06a81670356 0x166c2cb82a50836 0x2417d82f9149a) (w 0x1054021c0d300c2 0x73c0e684c880c3 0x356276831681a7 0xff2072c4e7062d))) (q (q (w 0x167c51d4167932a 0xe0c2778a3d0016 0x2934021843d07d2 0x26541fe83928357) (w 0x10f403083830356 0x211438b41ab8086 0x1ea447585b4854b 0xbee1f389fc85cb)) (q (w 0x167c2cd82e507a2 0xc5c5268a1701aa 0x1840d580430706 0x167c34c82e281ab) (w 0x10f41fe800b0b36 0x3944ca831107d2 0x293427384e109d2 0x10c1c1806101aa)))) (q (q (q (w 0x18606487b08087 0x110a06ac43d07d5 0xedc2ba40e5887e 0x10b429982a08357) (w 0x1b62171c5b70b66 0x982172c24d04ae 0x3218dc27503ee 0x9bc4bf434b80fa)) (q (w 0x10e421b85ee8727 0x1e643b3855c87d3 0x14e43a344158f5e 0x95436b442d8e8a) (w 0x49c114443784a6 0x10f63e287368873 0xff221fc087128d 0x16ba221c31908ba))) (q (q (w 0x45c4f544bb8b86 0x16022aec5cf0aa3 0xa0c3e6456d8996 0x10d413f85a88507) (w 0x119423387bd0bb6 0xc84093898884ff 0x1c404a4465864a 0x17e02f800c812b)) (q (w 0xafe15f82c10069 0x1fa20ddc1410375 0xbca233c5cf021e 0x173c3f445fb822e) (w 0xa2e1458a6a8d6f 0x7bc2e781bd05d5 0x253c35d800c8d8b 0x1c6e0a0817e8e2b)))))) (q (q (q (q (q (w 0x16ba037c00700dd 0x17e238ec525052a 0x3f4499472f83ee 0x35c06c82168e63) (w 0x1cce43d87a281b3 0x5444f047378f3e 0x16c44f685fc82a3 0x227411347458f72)) (q (w 0x1d9e4fe85b28e8f 0x19e23c4c9c31395 0x257c0bb847908f6 0x6c40bf4799921e) (w 0x174006479b836a 0x1ebe03f800c8f5b 0x169a3dbc9f9032d 0x45424f45a7945a))) (q (q (w 0xa9615287548f9b 0xba2031c0630f61 0x3e405347b183d2 0x24d4319483b81e2) (w 0x1c5c12487548c67 0x22c61df81bc90bf 0x1dd20bac17514d5 0x163c52645398a72)) (q (w 0x1e8447587fa8eeb 0x1e7c3ba8a4d0b96 0x1a8e03486a28eeb 0x1dfa3bac59b0ee9) (w 0x1e8c3d0879512c2 0x8623fdc7750b36 0x124210cc1330092 0x166c3a18a071106)))) (q (q (q (w 0x1fee3fd8a4d0923 0x1d52465ca410d31 0xff4441808908ca 0x13dc2cd83ff10da) (w 0xf9c3ca486d8eea 0x220c35787551247 0x13cc3b1859b0f42 0x1e8c3b8853310da)) (q (w 0x1fec52687750e86 0x96c28546af8f4e 0x1a6c36486a1118e 0x174a12dc4a5099e) (w 0x163c22289cb02ea 0x10c06a84f707d6 0x1d020bac59b0a4e 0xff2252c02f058a))) (q (q (w 0x1d84252808d08ca 0x1a9422285d3138e 0x1ee41f583f10b1e 0x10c06a81750ffe) (w 0x1abc3ba859b0a4e 0x1ea45364175949a 0x5d63ba81750b36 0x1eca252c5330f45)) (q (w 0x5d418a44cf8a66 0x96c3bf450b8eea 0x1ea43d087a30ec6 0x166c3d387431446) (w 0x293428584f30eea 0x10c2cd852684b7 0x12e2285c4f501aa 0x18f434e82111172))))) (q (q (q (q (w 0x1d0c2d282750d9a 0x1d2c267843c8973 0x174c38b81e90972 0x243c2c7809f1122) (w 0x272c024804113ca 0x3541f583f1083a 0x149c4ff8a230086 0x1dd426584f70b36)) (q (w 0xff418c83ff02ea 0x27e52686af04b6 0x1dd404f84f30a15 0x1e7c52686af02ea) (w 0x135c380409f8b2e 0xe1c1bf857882eb 0x10f63e7821684b7 0x1dfa25cc23112a1))) (q (q (w 0x27c2c844cf90aa 0x8c411a86dc89af 0x16362e4858c8a17 0xd3a08cc0ef0231) (w 0x213a34dc3190752 0x220a350c1fb0476 0x8ec36c46a5894a 0xf5c428423b8a16)) (q (w 0x1fdc330897687af 0xffc21f83fc8cc3 0x63601c818c887f 0x25f20dcc1b907b5) (w 0x111c1f543db8586 0x1abe2e2871c888f 0x252211dc2cf0475 0x7dc530471d82c6)))) (q (q (q (w 0x2e629280b88e83 0x253238dc1e90e35 0x7dc337474b82c6 0x6e100801a8cdf) (w 0xa3a096c28d0259 0xa4440f428d879a 0x1dd62428018851f 0xf8a13cc18904f1)) (q (w 0xf0435a405780ae 0x1ece48c874e8d6b 0x7dc3aa82770dd1 0xb4279859284ef) (w 0x19f432686a08b27 0x60c0e381688c9b 0x286c26b46a1830e 0x1fee2cd8a328f9f))) (q (q (w 0x196a40fc4ed0b21 0x1ea42dd465b8796 0x1e9c4b68762909f 0x21463d1879f0f2a) (w 0x13440f0852f0a51 0x1d5438087a70f42 0x19dc42341e18f3e 0x14a6252885489a3)) (q (w 0x8aa01bc0370b51 0xe1418b452f8cf2 0x213c45e84b6862f 0x213225bc84f0542) (w 0xab438b88478462 0x8c411c86f2909b 0x21b6163897c909f 0x165c2cd88510ee1)))))))) (q (q (q (q (q (q (q (w 0x1cb4426875490a3 0xd541be83c6909b 0x13bc2c843c786ae 0x1f3e2cf87ce9173) (w 0x794493c1570309 0x214297817683cb 0x8d611a88708a5f 0x1dca0a3c1470e7d)) (q (w 0x222c42845398a72 0x260417f473f8f9e 0x1cfc33a83d090a3 0x135c22e87cf0b36) (w 0x7843d1473f8b3e 0x8c401b41e19446 0x167c248403783ea 0x6c42bc44918e7e))) (q (q (w 0x1d8c0ba879e8363 0x1f3e436803482eb 0x131a438c4f31219 0x13021d1c4c30746) (w 0x13021cdc39f0736 0x12321cfc4c710ae 0x24363b8877f13fa 0x1fca238c4710e2d)) (q (w 0x7542aa492d8b82 0xd0e1a1849a8aab 0x130a499c33107f9 0x130a0e7c1cd039e) (w 0x13020e5c1cb038e 0xd249ac3a1074a 0x36408e48419082 0x1e0c031865a9293)))) (q (q (q (w 0x196e44d869880c7 0xeaa44dc15b13ad 0x10c2c843ab8a9e 0x1a43c487b91297) (w 0x28ac0f047898b62 0xde13d803683c3 0x1d0a36bc2450dad 0x1302337c7170cde)) (q (w 0xbf426043338666 0x25860ac84c4929b 0x1cb24b6c10b05d1 0x13643b1497f8482) (w 0x26064e9858489b3 0x61a269c4d30ec5 0x7920c3c1eb0282 0x212437441eb8022))) (q (q (w 0x261e26a85829093 0x1e7a4b0c4eb12c1 0x8f43aa498989a6 0x270e2c2899d8e5a) (w 0x13663d184d90f49 0x136e3d184db0e01 0x27163aa82530e01 0x9e24e8c0b304c9)) (q (w 0x89a0c4c18907d2 0x145c32f427982c2 0x1be412b86dc87d3 0x144c28a85f28a2f) (w 0x274e2cf87428cbf 0x1d541c9c3930e01 0x27862e1891493af 0x2114064816d0da5))))) (q (q (q (q (w 0x2a2064c27b055a 0xb320b6c06b1392 0x1db43d3427b81f2 0xcdc004808e93d7) (w 0x27b652a85b6866f 0x27d609e81530305 0xcda4fbc00d011e 0xcde0b48033005e)) (q (w 0x23f60de88fd0049 0xd5c1aa811106fa 0xba2501c01111b6 0xbc0f181850cf2) (w 0x8940b44a0d8066 0x2836506818505d2 0x1e4e3b6841f0f25 0x612507c7b51409))) (q (q (w 0x9250ac15903c6 0xd541be81bd0f62 0x236c191806506ae 0x1ec07c810b001a) (w 0x1ee27580111342 0xe64409880f011d 0xc9c501835700ba 0x13ac50a807b006a)) (q (w 0x7a4506407b8022 0x290418481bd004a 0x27dc19289709027 0x2c09e882b006a) (w 0x23c0f189269057 0xd5418f8321006a 0x2744158a411026 0x44034805d00ca)))) (q (q (q (w 0x1fc4a3408f80f6 0x61409e8157066e 0x1ec00881e312d6 0x7bc507409d9406) (w 0x1c03e8169030a 0xd4192831f13ee 0x23c50187ff013a 0x283a03ec07b0022)) (q (w 0x3e410986050ffe 0x4403d80810d42 0x23e03e810b11b6 0x2514047800b12e5) (w 0x1f401880830216 0x85203dc07b0022 0x23e09e807d8526 0x2761e683cb0ef5))) (q (q (w 0x27604e879307c5 0x1ec109c4f31499 0xcde38d802480f7 0x19438dc11111b5) (w 0xd4427888508ef7 0x2862184c30906aa 0xc241a8c0250282 0x1dec047800d106a)) (q (w 0x4403d80a500ba 0x1ed42ca853c8613 0xbac2e088e90a7b 0xc8c18c8293106a) (w 0xc7c01a81e30642 0x1a4047800d0216 0x238c00880a500ba 0x21c429e479380f6)))))) (q (q (q (q (q (w 0x20d43c9867911d2 0x78c19083230632 0x238c085831f006a 0x174034808f001a) (w 0x14f603d8011014a 0x14f44d681d10cd1 0xc7c01a81e30b2e 0xa4c471810b0612)) (q (w 0x29402e808f001a 0x92047c01100f6 0x1004241430994d6 0x4f40a880348a7b) (w 0x42c41a853c82a3 0x251c008807b11c6 0x17441a848302a2 0x238c0858011014a))) (q (q (w 0x84c456453d80f6 0x1882109c0110a7a 0x1e1c3ce809d08be 0x2762c087790f22) (w 0x27222fc4cb0f2a 0x3204ec7950f6a 0x25ac1ab812b063e 0x440f783b9030a)) (q (w 0x12441a845f013a 0x44052805d00d2 0x23c03d88e30202 0x7a44b5453d8ffe) (w 0xd5c1da80250282 0x1dec00884eb064e 0xc7c1a980248c43 0x25ac095800d0282)))) (q (q (q (w 0x293402e877b030a 0x20d405280690e7e 0xc7e310807b0022 0xd9c1ac838301a1) (w 0xc7c0f48025076a 0x20d429e873f149a 0x17403488e30ef6 0x84c008807b014a)) (q (w 0x84c03d88270c42 0xc7e4a3840283d3 0x293406889970389 0x22f403140d18e7e) (w 0x143447487710f3e 0x215c0e680250702 0x71435081850282 0x19040f183190092))) (q (q (w 0xc8c17e80d1006a 0x42c0a8831f001a 0x1a4047821303d2 0x29402e88350ef6) (w 0x18e03d88e30022 0x34403184f308bd 0x20d4006832305fa 0x40403480490ef6)) (q (w 0x7a40a8831f011e 0x17410988e30216 0x18e03d8011014a 0x27627884f30139) (w 0xf1c1be81870049 0x274068c1c506aa 0x13ac50a8034813b 0x1ec471810b0022))))) (q (q (q (q (w 0x293406841c583d2 0x18c0e2809d0e7e 0x84c0f48151063e 0x174080810b011e) (w 0x1dec471804900d2 0x1ec00880a5106a 0x18e294879e80bb 0x25aa03dc77f0f2a)) (q (w 0x1740f789ef1182 0x20ec3d8408f8022 0xd4085808f036a 0x4450a81ef12d6) (w 0x1e4001831c811f 0x19b41e5893907ea 0x20ec4a440798bc6 0x346274889a813b))) (q (q (w 0x89c450809d0151 0x25642c8817902fa 0x2762fe858f00d2 0x7e428d84ad0d0d) (w 0x5e6255851a82a3 0x1f620bec349002d 0x29d420041c582b6 0x2794020800907fe)) (q (w 0x13bc32241cd87e2 0x2422a831083c7 0x22e4de808b07de 0xc407d881907f9) (w 0x10a41ff41e98116 0x11742ca8a0083f3 0x1b41f7421389d2 0xff44ca802108aa)))) (q (q (q (w 0x7e40f480870426 0xb2a036c4f309d2 0x34019894f0b32 0x227a109c2f91032) (w 0x34240894f0066 0xe1418680430b32 0xbf414c830885fb 0xff42df83ef00d6)) (q (w 0x7e404380890426 0x163c2e084f309d2 0x115c2d68a6a810f 0x7e40f4806d010e) (w 0x1b6274858f09e6 0x1b4043c5ab07d5 0x2654043406d8b1e 0x165425b40878046))) (q (q (w 0x170404383fd08ba 0x12d415085b4810f 0x12dc22e83fd0632 0x21343d4864b0d3e) (w 0x7e4038859513fe 0x1704043845707d6 0x5ec11640878996 0x182424086851152)) (q (w 0x7e41d080df088e 0x21c042890f0f76 0x13cc274806d13d2 0x163c2df85c103c6) (w 0x22bc38f85b480db 0xff407d808a810f 0x1b42c8408b8802 0x30606089ce80db))))))) (q (q (q (q (q (q (w 0x1e9a06fc1cb106d 0xab4356417b8dda 0x1cb41fb878a8397 0x10432d41e38eaa) (w 0xe6c19940418d32 0x14b426041e9929a 0x86404d42138b66 0x122c34a86130132)) (q (w 0x1f541134099801e 0xd2116c1610433 0xe0c22c42a1939a 0x5b43c487b90b62) (w 0xc26234887a85fb 0xdcc4ab81510ba9 0xa320a8c7e107c2 0xec01c868709fe))) (q (q (w 0xc0c28d815100b2 0xf341f083730cce 0xc183403b8fc2 0x5440bc86868007) (w 0xec0018059040e 0x74306866b0d52 0x32c1b985ef0bc2 0x1bc42d283e1034e)) (q (w 0xe36487e1079a 0x1a140bb80f11291 0x2a42e0863e803b 0x5b403482fd014a) (w 0x8a40b080408077 0x3ec1cf40a9844e 0x210400640cb87f6 0xd02006c08300fe)))) (q (q (q (w 0xeca0a8c80900d6 0x130426387c103a6 0x13bc2e941798652 0x1a1a103c58f0b22) (w 0x22d2146c3d50956 0xd5a183c1ef09e2 0x7ca18ec3c109e2 0x22b41e341b38366)) (q (w 0x7ce19484e70f82 0x16da18fc8cd0e4d 0x47a199c5b30386 0x243c042868501e6) (w 0xf3430f411f8022 0x4ae09581648693 0x241218ec0110639 0xd8420943539236))) (q (q (w 0x7f60fe81ff0bba 0x11844678333018d 0x20c420898e818f 0x20941fe83ff00fe) (w 0x7fe19386ca80ff 0xc9e3bc84250f21 0xd560ad84e50ac1 0x167428681930ac1)) (q (w 0xd5e32a82608327 0x147c2b983770325 0xd420c9c5450046 0x13642c043519002) (w 0xd9e356878a86c3 0xd441c2838707d5 0x13940f7818086e7 0xdde51485848303))))) (q (q (q (q (w 0x1e2a1c0c5991441 0x244c3ca4385884a 0x50e0db81428737 0x6de035844f07dd) (w 0xe7e20080cb07f9 0x8c0c7891704d1 0xff423a839e831f 0x173c3e643c7865e)) (q (w 0x10841e788be8797 0x14c0268724879f 0xf3437683e10abe 0x36606c811a87ab) (w 0x26d41fac8170dd9 0x8d60fa823487ef 0x1d8a201c4610f29 0x304207441390de))) (q (q (w 0x1e9c2af85a50de2 0x1a4c33b86c90cce 0x1bc2060c3cd0d2a 0x19dc364817b0fba) (w 0xb2a214c6950d26 0x239a223c0310066 0x174a22bc1fb0bea 0x11662c8858f09da)) (q (w 0x19f206dc06501b5 0x1de03b823f1102 0xa4c11fc5c70b5d 0x12d622684ba88bf) (w 0x7b4404845108bd 0x171414982f3051e 0xa544d2428f822e 0x22643a5429588a2)))) (q (q (q (w 0xbca25bc95f010a 0x1a2a25dc1170b9e 0x100422e84bd0456 0x121c3d344c787fe) (w 0x131e26384f689ff 0xca43e083a5073d 0x71c2b8439f89ce 0x11a432641c783a6)) (q (w 0x147e119878a83a7 0x22c07d89bd07e1 0x163a045c3fd0802 0x5543ec40fb8b7a) (w 0x1e5c2f287188a53 0x1c2a29ec6eb0f1a 0x1bca11dc23b0a16 0x1be2285c70b04a2))) (q (q (w 0x142e285824b048e 0x142c36e86d70db1 0x146413e86388a17 0xfd61fa884484fb) (w 0x91406445198eda 0x11b429b80c48193 0x1ff42da82db0c9e 0xab436985eb0f96)) (q (w 0xb6e49a8482818b 0x13d2241c32f0981 0x1a3424845ab8b3e 0xe7e1cf880e8b5b) (w 0x16f639584630e4d 0x1b6c38382470e41 0x1f4c262423b8476 0x17763d488548b83)))))) (q (q (q (q (q (w 0x110e45e84430c69 0x1d8c20a88530f56 0x1a743598a230f52 0x10742d286cd0d9e) (w 0x24ac2ee877f07d6 0x165c06a87951446 0x164426584f30086 0x1a342d685970a4e)) (q (w 0x13ce0348630882b 0x22aa20ac59b0829 0xba22eec98f07f6 0x3f429745e38522) (w 0x17963dd8331121e 0x1eec2f286bb0bb9 0x125c43c45dd921e 0xe7a01dc5b10076))) (q (q (w 0x19c08e439f89ce 0x8a405380a51076 0x125c0be8590892f 0x11620bec0850f76) (w 0x2140bb89dd1052 0x1a8c01d858e892f 0x15ec1f1403b802e 0x1b9c23086e48bcb)) (q (w 0x17d636f86e7123a 0xde62d9894106f1 0x2ea046c0070119 0x2405d4007800e) (w 0x2ee22689e08013 0xd82304c57f01d1 0x168c0f043618afe 0xe5423a83fc83c3)))) (q (q (q (w 0xc3764395878a 0xabc2da40038fc2 0x1f4417742af8a6e 0xf2c08a83a50e62) (w 0x14742928809107e 0xf0427883070af2 0x55c1d943c583de 0xbc2292c95f121e)) (q (w 0x1e242484621822e 0x8ac07c808c8c6b 0x644098408d844e 0x3544dd85a1027e) (w 0x6460b0808c827f 0xb9c08e85bf0545 0x5b443c8081004a 0x17f400b80a5036a))) (q (q (w 0x1a342c7806912b2 0x11743e0411d8d1e 0x45c2e787f88b43 0x11b415885b68c73) (w 0x15cc2e789788563 0x11b627281ef125e 0x2602280f50011 0x1e00480f5000d)) (q (w 0x15ba004c46108fd 0x92022c4e30772 0xbb4175811503da 0x288a07ac5cf037a) (w 0x95c3d2863f9116 0x9443aa87010dd2 0x133a320c7010dd2 0x17245038795003a))))) (q (q (q (q (w 0x207c00b858f1446 0x1e94396871703ba 0x1d541298239048a 0x19163208a230e02) (w 0x1c5c126888b0f49 0x192e3228a230e02 0x3aa31fc63f0c89 0x13542c040eb88de)) (q (w 0x193631f87a508df 0x1f6c3b184df0b01 0x904396864d010a 0x1904380863f0f4a) (w 0xa9c51185cf0ba2 0x39424c464f8c8a 0xbcc2e881ed0776 0x6f416e81aa81cb))) (q (q (w 0x39408b89fc8357 0x1ab42db878b08ba 0x193c0d582a70efe 0x1cb444c87d3024e) (w 0x1c0431f87a50482 0x1914325864d0c82 0x1e52072c50f1446 0x12dc1b7878b0fda)) (q (w 0x193c022801701ca 0x1f4c28782a7024e 0x90439686451132 0x1904380863f0f4a) (w 0x1302022ca230c9a 0x5841a5832d0ada 0x8a44cd8227006a 0x193444c87d3008a)))) (q (q (q (w 0x18fc3d282410e5a 0x288c32086450e02 0x1e8428a85f0808b 0x6ae29d87a081cb) (w 0x824101814d0251 0xae4075862b07ae 0x197c2f78901050a 0x168c022816b01ca)) (q (w 0x39628982d1034e 0x1dc4459810906ed 0x234406787430e2e 0x13ec3aa80e50382) (w 0x1e843cf82d109fa 0x1b242c085a909a6 0x1a4c34b86770d02 0x161402283390d2a))) (q (q (w 0x16dc15383330b46 0x1e544fd85b30356 0x1d540f78572819f 0xea416a85810996) (w 0x14b406784890916 0x1ae428785b70b66 0x161402289fb0f2a 0x22cc39640cf8b46)) (q (w 0x17bc15382811146 0x33c21a85b70b66 0x144c28a879513f6 0x1e7c26f87010f42) (w 0x1042072c33909a6 0x11742024129810a 0x22c42bc414d8426 0x536265814c8357)))))))))) (q (q (q (q (w 0x120c26281550f5d 0x1ae40a680830fa6 0x320a6c6e90996 0xd2006c32f0662) (w 0x42c05141c18a96 0x8f451f87550f5a 0x4a439685910f4a 0x1394374800d065e)) (q (w 0xdfc1e142098d72 0x8f609e81808427 0x1f4c01a81e70ae1 0xa0635e86b88483) (w 0x902142c59f0f15 0x9062e787d30f92 0xae602288650e01 0xf043b185cf125e))) (q (q (w 0x143c35c82810f4a 0x77424842d18b46 0x21540be877e85bb 0x13bc503879503e2) (w 0x163c2c885c90b96 0x7c20bec6b903ba 0xbce3d286b91116 0x147a1b7c4250005)) (q (w 0x281c2d9845d121e 0x15fc179817d0922 0xbce0ee86b882fb 0x23fc26a417d82fa) (w 0x15b42b943d78996 0x126635c81ef0a1e 0x7bc23385cf0355 0x20b451f875501ca)))) (q (q (q (w 0x1cb435c850f0b0a 0x112072c4df0e02 0x16042c284cb1136 0xd1c2b941ab8b46) (w 0x1f4c0e481e512c2 0x22cc20880f9006a 0xd1e0ad89cd09c6 0xd1a233c80d0d71)) (q (w 0x16ca1a3c6b90a1e 0x7743d244b793f6 0x11435c8585098b 0x8ba1a3c5a3068e) (w 0x14b4117c4bf113a 0xd1e1a3876289bf 0x16ca0ffc54903fd 0x6ac3d244ef8a3e))) (q (q (w 0x20408680a68357 0x6ae14081aa89f7 0x6ae0d5852d096d 0x22ec3c5822f0fd5) (w 0x6ac3bf80890a5a 0x137a117c6b90fa6 0x1f4c0d5877f0112 0x1e5423b84050d72)) (w 0x6ac3bf8089045e 0xd5c6b90fa6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,126035128885297260758999064),(2,222655534088210),(3,119857237680279),(4,53332421337143),(6,72846340961481333786484887),(12,123156577083445),(13,131945355190313),(14,67707778863162674807775368),(20,1315105519970877477),(21,1342130966160039973),(22,131952670105653),(27,4612100385330925314068),(29,75263491484806059574755481),(32,7822234731155253559447),(33,129758010237125),(34,1135035760232996921),(35,873787398487720084),(37,1342132618984276011),(40,93091900048575593386844185),(43,12544200348022960726045),(46,905329640121639065),(47,959373384130699413),(48,1039945803959908796348131377205),(49,131956831166551),(54,1139547609352544425),(55,954852741670437013),(59,28412966863740219796299801),(60,465523227511552005697920345700783280603160),(61,131956832207062),(62,139101174407332),(63,8892375605650046771353),(67,105565600006254),(69,76472491149953675489099928),(70,963870936712634520),(71,596757225156414555084433989785),(74,10330856755609555116052),(76,249116768479142376537361039785547775868953),(78,75263897371723026096529561),(79,1049465171914481850),(84,69823288358016634351583384),(90,986394981894971547),(91,986394983572717723),(92,9335137999663073337517),(93,9335137992517187444937),(94,12886425694),(96,58657296713990069150020216914182619188),(98,7727877862457742198403311069429784),(99,7139717694815055070730179637076012),(100,37782326356630940173090857),(101,8560329704325131124887),(103,579423642843687401798431858761),(104,136904701305001),(105,127006881996971),(106,123709756711108),(108,1008905833139126424),(109,995395033988538504),(111,9445818460808339390639),(112,9298154414233064259749),(113,270367),(114,38884624846395070183413827761204813897),(116,1116927346164015145),(117,188022327492639),(118,12886392895),(122,8892344065607301841077),(125,16980582641),(129,12986944728738130567197),(131,123157383282747),(132,959372836052836505),(140,864779649611399319),(142,75264155626141707432009881),(143,67707778903700019390783641),(146,810733705035440277),(147,113262651236535),(148,1040449723704877209),(149,819750800968704165),(150,869297544702107805),(154,12765570287955625025562),(155,22972025781609006702493714),(157,990912328102305951),(159,5111724359938910097449867795546275),(161,130303403532450),(163,8818354411384903893155),(166,4746655840539709201007231137292312),(167,49187399129987718734583328971937882120),(168,9335137999114458538165),(175,131956093698230),(179,1049460773398085829),(182,959366236969574536),(183,968380584794800279),(184,1711436585461260333),(185,12617949205),(186,126457260343401),(187,118210252169369),(188,1044962122244219081),(189,1531362417878671380),(190,1121524960344383597),(192,8892371081156141301924),(195,8892375578158967365768),(196,14316384837784073576507),(198,52178243255081260601996605983754985491),(199,7010605020657361379482),(200,1040449173949014168),(201,8892389116999288594608),(203,1711473424000327772),(207,8892344074404200194208),(209,959378882359926933),(212,131954281685163),(213,8818597636551845322861),(216,77380144848956864553525421),(217,1080994215583162542),(219,123709353795741),(220,15906611389),(221,71333560148283137287602345),(222,112163139592373),(224,1085494517615108254),(226,1040449724912951465),(227,9445818463007429484711),(229,50033618067511),(230,69521167687169557600305304),(231,127558852403371),(233,27506272499032546718703641),(235,71939609532131683140452521),(237,96718677692073663306997785),(238,16712081639),(239,96718677764131257546375213),(240,72544183289037726044979325),(241,119859653820513),(242,8892375579258613211272),(244,8781695141207252492488),(245,72846340826355751168843929),(248,128658297061558),(249,75264487748620720365183112),(252,1035946125218586774),(254,4427168890484478487884139451902799893477351470),(255,132506654990537),(259,1135044010328981673),(260,318542681257587507251386792422101588844568),(261,14020088499304699224117),(265,1008927826593300680),(268,127558852468902),(269,14020088508102268690485),(278,127558852468899),(281,14362075227),(282,11363577185613537116185),(285,864791196094103609),(286,72846303896837706816471203),(287,9335115474518916210876),(288,72846488539946320928448670),(301,9445818460807668277424),(313,11363613216609780801565),(315,93094372344644627551707189),(316,127006345191587),(317,860289795624386711),(318,37783101295548810526064685),(319,940872212367848200135101497388),(321,1711436583582212125),(322,1531994),(325,102816485318825),(326,1878059874324602930),(327,9335137992515241025689),(330,77380587593328784301367456),(332,139101912670389),(333,138554371817629),(335,37782289553216984526004244),(336,8892371085554523357342),(337,1135019818925662394),(338,1711473423597674588),(343,7583834159),(344,6107439135),(348,9298212947829516509257),(349,23576414949485369715179550),(351,113262651236539),(360,4827792911733704065703472618512493),(364,4612231007314452848705),(365,8560329704875423875230),(366,136905372688596),(369,1080990367292506206),(370,810731503931039785),(377,1121524965578874989),(378,7017946483097062294205434597572642),(381,136903560536159),(382,76171514123193772030501000),(387,8892402623947866644649),(388,62129319927895),(393,131953476304955),(394,131953879056552),(395,130306356609221),(397,11585118262331840045098),(398,8892344063958369771673),(399,963870383198134326),(403,9150566961835326505053),(405,8191322743263917785246),(409,770095),(411,61662338058802992224895112),(413,106389346379243693456040007),(415,7584178238),(416,139103322153108),(417,68010268698594050414518432),(419,8634116658623696183368),(420,37782916801080430097506354),(421,873798943896707223),(424,959378883769442473),(425,11437949651850568859703),(426,1085496718316200105),(427,11474154070013546741802),(429,1139534415615500477),(432,16107765881),(434,8781650092016235233475),(435,14630445118),(437,119860459299015),(438,77379554481075716596400280),(439,15385147569005946118168),(440,32946217245302501107204124),(441,1067470222628659369),(443,12215058553),(444,1080990367292538974),(448,139104328958134),(450,119855156797525),(452,215509514051643),(453,89464679944441726964629529),(455,114859537981652103437107245),(456,1540292101295194191),(457,415985636301210345525792481339),(458,8855450583508270547144),(461,15034171487),(462,122609439637699),(463,136904701567177),(465,127558852665510),(469,1058473471284469929),(470,16712081633),(471,1035950523265114309),(472,96718677547955176495046704),(473,123710025162926),(482,633901773564549390001686151337),(483,1044962122244219075),(485,72846082666534654589804701),(487,37782916796577929981739082),(488,131957100691550),(490,6896328778060040830614779828912153),(491,633898146602645627223493517417),(492,218259165700130),(493,106115154436265),(499,16711950529),(500,1711436585461522509),(506,37782326473741023964471316),(507,563009333156814868),(508,136905372475561),(513,15033163867),(520,127005875314838),(521,12987408609945915736156),(522,136905305579689),(523,8892344075504718577857),(524,4868367632043137927903439725592774),(532,13024536322659232473173),(534,1053968769125048378),(536,8892344074403931758752),(537,112163609436357),(539,756688308402659385),(540,113262651170966),(541,29017651170518961221894172),(542,12544632746364417777746),(543,999917328266616994),(545,1612406871280124007),(547,113812339941562),(552,139103322218668),(555,29621708125842119395303462),(556,1135044010329055424),(559,9335115474518916210869),(562,7933005284634569138334),(563,71939720383729062544121965),(565,6912958543),(566,596759038729724008855957414057),(567,15436415097),(568,12215287859),(574,123160269373654),(575,6308716599),(577,1071984270166909123),(579,16980582625),(582,1540282755446382662),(583,15435964527),(584,136904634491092),(586,9482639886408683274376),(587,623997043365107950001159856281),(588,589330188535003288967081566317),(592,113812272791734),(594,16107036775),(602,9335137998564702724284),(604,125736217632641193607602226),(605,8892344059559652229273),(610,16175128696),(611,72544146327999983067136150),(614,8121098343),(615,14362198113),(616,15532572889063621042201),(617,109959283810407),(618,126455112474729),(619,1121522765952409786),(620,136355549610089),(621,136355549347945),(622,37782141979267693317365785),(631,14631485550),(633,67707705076185278780219528),(634,123157786034344),(637,1013410532143865992),(639,16711950460),(642,111225787599531549473120301),(644,109959283408937),(645,864790095777169465),(648,1053947878135619678),(651,7084306412612870471737),(652,4543799557152783136232113650966548),(655,14631485535),(656,132507057873052),(658,1013428125940654233),(659,138554573168874),(660,1040449724912836771),(663,968387181864534169),(664,9445818463006825767088),(668,1053968770869878868),(670,6896588785367528708635392838639698),(671,6913007695),(673,8376912496917237589239450678476830),(677,132506654728361),(680,77380144799411770624581785),(681,122060220588191),(682,1080995317913600191),(686,8892344075503443386521),(687,12544348966810664149065),(688,1085496718383702182),(689,72846599242925462586622112),(692,864791195288543289),(702,237501088940082),(710,136905372795105),(713,9445854494001390379061),(720,127008023060575),(723,14020390286112150356027),(725,123160000626856),(726,136903896236201),(728,120960574726297),(732,60479448293435),(734,1008923976489754678),(736,8892375605648435757214),(746,213859441066002),(747,12544200348022960726041),(748,216058464321554),(749,216059135492124),(750,127008022913177),(751,220456510832658),(752,220457182003228),(753,7121298995898702102685),(754,1531274456545517588),(755,12544222869319833788441),(756,187475121897532),(757,3547457),(758,27808651550417786673471513),(759,213310356422684),(760,2878034374362090684444),(761,217708402933788),(762,871582331471207830981475794968),(763,222656205258780),(764,227055728476210),(765,9445746381770938777753),(766,117110606307481),(767,217708537167902),(768,231453774987314),(769,3514715),(770,8892199942722308874400),(772,544970193487962153),(773,3252501),(775,3615985224646505578546),(776,2547993),(777,3449113),(778,3547417),(779,3186971),(780,3219739),(781,963885232645791938),(783,4612172461069388365874),(784,9445746381771072995481),(785,3383643),(786,161083554103324),(790,3449129),(791,3186987),(792,8265006121922510094472),(793,1346600480524247074),(794,1121522765750771865),(796,8892344059559786389657),(797,3416373),(798,3449141),(801,3547445),(804,3449143),(808,3383611),(809,3416379),(811,1531274456948449300),(812,232759024547773391920865624089),(814,6510043167),(816,37782510945674365168451609),(818,1044962120432017571),(819,3416411),(823,6862999512079604842516),(824,3219787),(826,136905372541121),(827,3449173),(828,113262516822174),(832,3449175),(833,108202661326181395658629161),(834,968374535937269896),(835,229254751731762),(836,3219821),(837,12886392926),(838,16711999657),(839,16711999689),(843,3514721),(844,99517077930132),(845,1044945627622547527),(846,3449191),(850,131948308078651),(853,76473450484245342916714665),(854,6107619390),(855,1139543211641413805),(857,3481969),(858,72846340934452039373889689),(859,8892344059559652171936),(860,131957099831405),(862,136905372786913),(863,7859249834636969795720),(864,7859249836836194402440),(865,105565600006238),(866,72846082585455016682102953),(868,3416445),(874,105565600006207),(886,1531292598890307604),(888,1711436583985127484),(890,819747501359702073),(891,1080992566315761758),(894,7896071247043240837177),(900,1053968769528315998),(903,8855392020768249675860),(906,968380585264734377),(909,7416460405278592147604),(910,8523364145387386757278),(916,27505866598602031528951835),(919,1860040527677186101),(921,16106971230),(923,16108011614),(924,1080995317913739438),(925,113262516879511),(928,11585118260682169860122),(930,117110941851801),(931,12282282094),(937,1008923977161588846),(944,1035928530884771990),(947,15034138734),(954,92365486776373),(955,968380035307593881),(964,1121516718034165913),(967,1080969476504428716),(972,120410953146521),(973,851275448671584392),(980,131957100691567),(982,873797844385079445),(985,954868680427733051),(986,136355549855849),(987,14020534418896909189245),(988,117111143178393),(989,118210789040281),(990,215509513912350),(991,1540284404982276118),(992,127008492937417),(993,1711436585125814325),(994,7382458423),(995,3383607),(999,927844339857825950),(1001,132507192058014),(1003,188022595969046),(1005,127008023060630),(1006,12147204117),(1007,1711436584387829820),(1008,3416405),(1009,14428987415),(1010,16980582593),(1011,139101912703165),(1012,9445818439364976648352),(1014,6510305342),(1015,136904768757953),(1016,1040453574143271062),(1017,140754200354985),(1018,120960574922947),(1019,1711436584052072507),(1020,9445818439365110866080),(1021,1711499814493986876),(1023,16711753897),(1024,117110941851805),(1025,120960574922953),(1026,136905372737737),(1027,7584145470),(1028,139104396091548),(1029,2629941),(1030,1085498367583641769),(1032,6510272574),(1034,106115422937238),(1036,1035941177416278213),(1037,11585118262331840045082),(1038,106115422920868),(1039,16712081609),(1040,7382507575),(1041,53332152901687),(1042,1085495069049020623),(1046,8120705079),(1047,9445818439365111021737),(1048,8781695141206379839646),(1049,139101174407316),(1052,131954818482281),(1054,968387181864665239),(1057,8560329682332281020552),(1058,1711436584052072501),(1059,11437274093764252966934),(1060,10201538613),(1061,62129588363351),(1063,810740296265965623),(1066,7382769751),(1067,131405465313438),(1068,1071983718196240547),(1069,1040437629345521833),(1070,1564766),(1071,105565196853305),(1072,1531274456680013892),(1073,111225344864161882050142249),(1074,66525352886313),(1075,12986944728738600329241),(1076,732894659248564768110910160904),(1077,8120705049),(1078,102816619552937),(1079,12987016787982040137801),(1081,72846304040963891955007624),(1082,1139515721300426910),(1083,4612122919274463854624),(1085,7584145502),(1086,1711436584052023349),(1087,62129588150331),(1089,7382507579),(1090,1957950),(1091,1071984270166532259),(1092,1139516820744839325),(1093,16712081601),(1094,136905372786881),(1095,11363464597822077575204),(1096,102266796671027),(1097,7084401006900703273116),(1098,140754200436905),(1099,104465886863513),(1100,106115154305177),(1101,127558852468905),(1102,1564782),(1103,1004408282839204014),(1106,1891580569482674205),(1107,8121016393),(1108,14429970591),(1110,1044957722989633672),(1113,127006345191593),(1115,123156108107928),(1116,16712081577),(1117,7382769755),(1118,7181492318),(1119,1711436585126076507),(1121,9445800440359965671612),(1122,9445818464106941358256),(1123,1711436585461702716),(1124,188022595969094),(1125,873797844787806359),(1126,7382720599),(1127,6510010399),(1128,1711436584387518493),(1129,77380144799411771899748512),(1130,963886874597425235),(1131,52177918696913520918137652931048202258),(1132,1013423178809458849),(1134,9445818463007429746864),(1135,9445818460807802511536),(1136,9445602263833278390425),(1137,905316444572688534),(1138,66527433236505),(1140,123159933796447),(1141,12886425663),(1142,864790095776915513),(1143,1540282755714834454),(1144,98967321780281),(1145,1085494518890553545),(1146,130305551278274),(1147,22971951954095916701679640),(1148,1878054926186668085),(1149,140754200355017),(1150,7527140876318724554900),(1153,1008921229187940551),(1154,1396148323836420118),(1155,96718234826099056934559785),(1156,16711753830),(1157,8781695141206379913374),(1158,1540354232226054214),(1159,122060220588185),(1160,109962438058089),(1162,9445818456959444811977),(1164,6308765755),(1167,213860716535842),(1168,954870333856481429),(1169,16711688288),(1170,11363739317399145783337),(1172,1085496718383702214),(1174,1139547610426122409),(1175,77380144857966264442167465),(1176,94569275646117),(1177,127008492937423),(1178,127558852796623),(1179,878300893853974677),(1181,954862638013374616),(1182,1080992566315180096),(1183,16108044399),(1184,1080990367291785275),(1185,193520556802127),(1186,7859218298442515480729),(1189,136905037144261),(1191,104465886945443),(1192,15348659377334850609202),(1193,1085498367583903945),(1194,1711436585125765173),(1196,117110136406169),(1197,878304192523108507),(1198,810737553594581141),(1199,118209782268057),(1201,1585335794821455952),(1202,4132561623149539852316),(1203,1396148323836420134),(1204,1044948926493917320),(1206,7121298999746992791705),(1207,14057387292175181996082),(1210,2804103279580172009500),(1211,96718677692073663307120665),(1212,123159329726664),(1213,940940819941138015565172400156),(1214,104465886994601),(1215,100063678767145),(1216,105565331325049),(1217,2072666),(1218,98966449619093),(1219,126455112474680),(1220,126457259958377),(1221,1071983718196240559),(1222,16108011631),(1224,8523364145388058042551),(1225,92367097372725),(1226,128106796474565),(1228,968382784556253333),(1229,127006345191599),(1230,105565331071033),(1231,1004412131129745566),(1233,873787398823288983),(1235,77380144848943669944123561),(1236,8892344075503913148569),(1237,72846562344937564031951017),(1238,8892235963821471350937),(1239,122060220784841),(1240,122609372487854),(1241,16040845503),(1243,864779649745617045),(1244,1121527164602491046),(1245,123709890928812),(1246,819742003801809045),(1247,8191322742713088147605),(1248,136355549855865),(1249,12886392953),(1250,105564391546937),(1251,7859231815839272689813),(1252,959366237238042777),(1253,121510733455532),(1254,1085494517682479270),(1256,52177918696913520918137652931182428178),(1257,1794106),(1258,9445818463005819003055),(1259,475419754582204825652270268475),(1260,132506654793897),(1261,1071983719337189542),(1263,855784545655709849),(1265,1157548814259364036),(1267,14020088496006164389941),(1269,1135030266031145053),(1270,12483018807),(1272,544992184660041753),(1273,117659959255191),(1274,8560113508450185797768),(1276,123159530414173),(1277,15033163863),(1278,15034138719),(1279,15705358435),(1280,15705358430),(1282,2031720),(1283,15705358447),(1284,15705358398),(1285,15034138815),(1288,1135044011402985664),(1289,12214583355),(1292,112163139526820),(1294,15704318014),(1295,131957100298299),(1297,138554573144173),(1298,12483739742),(1299,105564391481393),(1300,100065759666233),(1303,873803341943267476),(1306,100067638714472),(1307,959373385405841557),(1308,990909029030469794),(1311,100067638714425),(1312,106663500767381),(1313,131957100691518),(1317,1053947878404079679),(1319,131404525945014),(1320,128658297061562),(1322,12482764855),(1325,1414232549790023706),(1329,8892344074403931758751),(1330,1826926),(1332,864793395117137981),(1333,103366241132713),(1335,990912328102043799),(1337,1080966177231274096),(1340,927842140230459543),(1341,14020390289414376366172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1322117c5a30571 0x1c741134225844a 0x6ae0d584668503 0x1e8215cc6bd020d) (w 0x21943d244678a26 0x6ac380804505e6 0x160a0d5c5a3068e 0x1ae427282f3808a)) (q (w 0x16121a3c5a30996 0x1cb225bc72d046e 0x254a26fc7951046 0x1d0c26f877f0fa6) (w 0x1ae41a382410b3e 0x70227ec1ab0a1e 0x1ae43e984c10662 0x1dfc27e8763045e))) (q (q (w 0x6ac2cf874309be 0x143c35c83470482 0xcc4004878a8663 0x1ae41a382410f2a) (w 0x260d5872d0a1e 0x4243b180c10ee1 0x5643748717135a 0x16140228243046e)) (q (w 0x79c2b983a912c6 0x108416781ab0e5a 0x1d0c198878b08c2 0x9043ca85a30012) (w 0x1ae43e9850f068e 0x1ae41a388248183 0x207227ec0c1006a 0xee44e684990256)))) (q (q (q (w 0x12dc06787170ec6 0x30401a84fd0efe 0x1e2c21080090e86 0x1f4c12087950662) (w 0xd1c0d586b90a1e 0x1ee400187708013 0xf0c4b1837d0d26 0x1c5c2b9808f0752)) (q (w 0x90c11b81ef0dd2 0x143c2108585008a 0x6ac39686b90ab6 0x2401883470b46) (w 0x221c05a4003890a 0x11ec24180ff0183 0x33c537813b0efe 0x25e41e1876306fe))) (q (q (w 0x1ba42b9810b011e 0x143c022824303de 0x168c0d5872d0d72 0x16140048031068e) (w 0x33e001878b090a 0x8bc23680c10835 0x11ec24187c10ec6 0x167c3a184df0efe)) (q (w 0xc3c580cf083a 0xd1c0d586b90a1e 0x15ba001c4850012 0xc3ca85cf05a2) (w 0xe1a386b90a1e 0x53410484bf0479 0x39402282430efe 0x1cb42c28581147e))))) (q (q (q (q (w 0xc00483470356 0x1ba2001c5a30d72 0x1141218763011e 0x6ac39685850006) (w 0x1ae40048031068e 0x6ac4e140038b46 0xe35c84c50006 0xc004c9890b01)) (q (w 0x1ae42e78551011f 0x14b418382f28183 0x23c35c85a30b66 0x1562047c0c108ba) (w 0x1fe4497839903aa 0x23c26584d507ae 0x1ae42e780030a1e 0xc504408f822e))) (q (q (w 0xf5c2c140c1854e 0x1ae42e780030a1e 0x396001879e819f 0x33c1e089890b11) (w 0x1602067c6b90006 0x1c5c0de83bf07ae 0x143c067824f05d6 0x23c37485cf0006)) (q (w 0x269a047c6b903de 0x30404740cf8782 0x23c0228986811f 0x33a047c0030b46) (w 0x28fa060c5cf03de 0x1e82067c37700ba 0x3fe4fd80e5117a 0x22b401a408f811e)))) (q (q (q (w 0x7ac342810b121e 0xe944d7412b8022 0x1dfc28783b90ae6 0x13540f784cb011e) (w 0x4ee2c086b90006 0x49c21c897d1079 0x1354047877f0276 0x292047c0030b02)) (q (w 0x33c2c2413b80be 0xc2c084d5011e 0x23c2698580811f 0x222c35c408f81ca) (w 0x1ae2047c08f0f4a 0x162a067c0ff075a 0x1f8c11140ff8086 0x1c04022814b0d06))) (q (q (w 0x33c3bf800313fe 0x1cb434e864901ca 0x22e404785a301da 0x10c06a414b8d72) (w 0x252a0a6c58d0087 0x150413f41ab8a1e 0x52c28885b50d9a 0x1d54072846701da)) (q (w 0x143c0a68795011e 0xfac4e5819d0d72 0x39600184910356 0x184c331897713a5) (w 0x1ba4082800f0136 0x11402480e50f32 0x6ac45c83f10e02 0x168c248814d0f2a)))))) (q (q (q (q (q (w 0x1d5400186b90a1e 0x26e067877f011e 0x108437481050131 0x5d43ca801d08c2) (w 0x17243808045002e 0xc35c858f1172 0x1dfc19c808f0eaa 0x168c04d878b019e)) (q (w 0x15421283f4803b 0xc37481cd0ee2 0x1dfc19c808f0eaa 0x1c5c04d878b019e) (w 0x3cc2974045803a 0x1eec00b80a70742 0x11445c890f010a 0x33c3bf83390d72))) (q (q (w 0x1a5c230848a808b 0x108408288450da2 0x26c3c5808f0eaa 0xdb200ec01d0e2e) (w 0x26601083bf0706 0x1ba400e83ad0f29 0xebc3dd401d8d72 0xc022801d121e)) (q (w 0x76067877f0672 0x74047800303e1 0x7400487a4803b 0x16c200ec3390006) (w 0x27240c386311376 0x1164a2801100d2 0x26ba04dc4770aa5 0x11438b40a788ea)))) (q (q (q (w 0x161412a82490dd2 0x1ae42c084cb09aa 0x1d5400e87630006 0xd2c0524045811e) (w 0x1ad41ac82f90f5a 0x29600889f50782 0x1e5416c811f0efd 0x9243968717014a)) (q (w 0x161441684cb09aa 0x1d8c00186b90b02 0x1dc443586e9003a 0xe0478755008a) (w 0xc3d2881f0d71 0x1d9a001c01d0ec6 0x10941ea401d940e 0x23e21287f6808b))) (q (q (w 0xfaa067c1d50e75 0x10ac2f940e586fa 0x3ce24a83fe81db 0x7d4156896f0f85) (w 0x213c2ce8a230e2e 0x17743d3872d0eaa 0x52e18a859109ee 0x5363cf84a50b69)) (q (w 0x14ba0bac21d0daa 0x1cb404d890f08ea 0xf9c0a584e902ea 0x11d43e741758b22) (w 0xb8a0cec09b121e 0x167403041ab88ba 0x1c44238649067e 0x8c43d181ab07fe))))) (q (q (q (q (w 0x67439682ad0e2e 0x52c274875502ea 0x18624383e70b22 0x1924482807101e5) (w 0x1e9c39683b10cc6 0x1d0c2df87a3144e 0x1c02079c5dd09d2 0x5c079872d0472)) (q (w 0xf9c3aa85dd09d2 0x16d2079c5910b1e 0x1e8c3aa82ab091e 0x3ce3a180f307ce) (w 0x5320a5c59d02f9 0x14943968755055a 0x5362c883e709ee 0x1094062814b0b49))) (q (q (w 0x1cb43b8878b0472 0x12143aa8a270e02 0xf9c3d1859f0122 0x17742c884e901e6) (w 0x163c2df87a7029a 0x124c2258166818b 0x164406285b10f72 0x126a030c0610b1e)) (q (w 0x6dc1f383ff0232 0xcd427484c6818b 0xdf4062847507f6 0x1844ca82f90896) (w 0x63c09f40c587ce 0x16fc19784bd146e 0x1ea404340f39376 0x6cc0d4850c810f)))) (q (q (q (w 0x5a40bf80870aae 0xcd414581410016 0xbc45480f309ee 0xf9c00a89bf0062) (w 0x6dc1ff80071376 0xbe06a844b06d6 0x1e6c0ab81530655 0xb1c09f403194d6)) (q (w 0x12f401a80f3146e 0xc427b8933065e 0x26ec003802f0136 0xfc406a83eb07fe) (w 0x18400a80c513c6 0x1e2c885bf036e 0x4f4012830d02dd 0x25f40e4817f0282))) (q (q (w 0x33c264402f82ae 0xbc27b81631336 0xd41f789bd0b22 0x11d423b849313c6) (w 0x5400383fd0802 0x1e2c781b700c2 0x16ca017c137041d 0x21e2ce8031927e)) (q (w 0x31649b895d1331 0x9a43d38a230cdd 0x262c069854f0aaa 0x2614024850b09ee) (w 0x83440582d681a7 0x1d5413682ab048e 0x1ba43a181d903ee 0x21b40ab817f0e2e))))))) (q (q (q (q (q (q (w 0x1644024801501a6 0x26f4188800b028a 0x8400f80dd006a 0x1004062847508ee) (w 0x163c2df85cd07fa 0x18400383ef07d6 0x11740438314818b 0x844ae8a4107fe)) (q (w 0xfbc03080070622 0x1a341f580c505f2 0x844ae8a4103f2 0xfbc06282f90622) (w 0x316003806107d6 0xff4092843307e1 0x124c225844f07fe 0x184003858f018a))) (q (q (w 0x16c000818c800f 0x34e2758842818b 0x13ca021c0430b21 0x1a3c01d40d582da) (w 0x3ce01687428077 0xdb208cc5cd020d 0x1bb209bc3bf0896 0x123209fc6f10fba)) (q (w 0x218418084890d36 0x52e2e688fa828b 0x1e7a0a6c2a70151 0xe6c39b416790f6) (w 0xf9c2c884e70922 0x125c49d874682d3 0x1d544418743087e 0x5b4410872c82db)))) (q (q (q (w 0x1e7c0b487550a66 0x1e8c22e84910a3e 0x8a20b6c68f0e6e 0x27520bac99b14f2) (w 0x45c25d82f10372 0x24ba0bec1e70b9e 0x48c4ba418d89ca 0x63e1068211048a)) (q (w 0x14dc05984090b71 0x29cc10d802b004e 0x30c100825902d6 0x6760918139108a) (w 0x2cc013804b0d0d 0x91c02d808f07be 0x182c30b819d111e 0x17cc2f786270c6e))) (q (q (w 0x9d40c780390bee 0xc6c0fb838f0c76 0x206c06187c306ea 0x1b2442286530556) (w 0x146c27c8002811f 0x7dc1c785f70d4e 0x206c06187c306ea 0x1b2442286530556)) (q (w 0x1bc2047c08f0ab6 0x1e2c3b886c904ea 0x6760478754831f 0x1fbc27084e90625) (w 0x6740c784910402 0x1dc41058794831f 0x1e2a0c7c6c9031e 0x9d43ca87df0ff6))))) (q (q (q (q (w 0x9c059419d8d92 0x12407f83f2804f 0x172c4b281a50422 0xc27c87550f16) (w 0x63c047863b03ee 0x23443ef819d0ab6 0x10744aa83750a1e 0x1e5436482750b52)) (q (w 0x23e047875507ce 0x3fe0d286250051 0x102c1ec81230e81 0x6761c28770831f) (w 0x1a1a0d4c08f0f49 0x6fc01541ab81fe 0x9d40fb82630e82 0x7dc0c781aa8057))) (q (q (w 0x10ac4aa83750ca6 0x63e36482750b52 0x223c108824f0189 0x183431b801b031e) (w 0xc9c2f085f70be6 0x7dc20386f10856 0x5c446386530c76 0x156c2d4895506ea)) (q (w 0x6ae3648275011e 0xc6c40d80270095 0xadc02589d0804f 0x1a1c013804b856a) (w 0x314013c3df009e 0x17dc30e860d0c6e 0x84412780cd0bc2 0x194c31d81f7111e)))) (q (q (q (w 0x25541ba8171118e 0x13e36482750b52 0xac01f812311ad 0x189c31b86870272) (w 0x17842fb80ff0c3a 0x5c4463865303ee 0x255413a85a906ea 0x48c319403f8d92)) (q (w 0xfc06187410056 0x194c027801b0273 0x5c413a88c70b52 0x6ce0d586c90ab6) (w 0x6c01f80270421 0x2554329863b03ee 0xa0c0d582750b52 0x1de40c4862f0c2e))) (q (q (w 0x1b2404781b30ab6 0x231c3298138804f 0x1b2413a85a902e2 0x10ea01fc1a9009e) (w 0x9340838273090a 0x8040d4803f02d6 0x25541ba81710c76 0xf7436482750b52)) (q (w 0x6c014403f804e 0x102c31381f70d0e 0x10ac2fb86370056 0x5c42d4895506ea) (w 0x1b2413a855b118e 0x1e9200dc03f0ca6 0x18dc0628029849e 0x8442f085f70c1a)))))) (q (q (q (q (q (w 0xfc215801b111e 0x5c41ba802707ba 0x7dc4aa85a9118e 0x194c31d86c904ea) (w 0x9e3d1801b811e 0x18dc02586f100b5 0x177c002861d0c1a 0x1e7c01c84a9094e)) (q (w 0xe3c380835504ca 0x25941268a3f0342 0x23c32982010f4a 0xdd4013888f0036) (w 0x9d410885a9019a 0x255400184f90c76 0xa40fb86870d92 0x18ec13a888f011e))) (q (q (w 0xadc20580b2800b 0x17840d0838f04ca 0x7dc303860d0c2e 0x16a44aa83750ca6) (w 0x16a015c6c904ea 0xf7c01e802b0052 0x334447808f000a 0x9d410886c90b52)) (q (w 0x1882002c63b03ee 0x140418d40298b9e 0x194c0fb868701d2 0xae3648955011e) (w 0x15dc46f81b90ac5 0x10ea01ec3bb11ba 0xf425d403f8816 0x63c076403d822e)))) (q (q (q (w 0x69413a85a906ea 0x12e00286c912aa 0x259401583df007d 0x93440d820d04e6) (w 0x194c31d81f70c12 0x9d42d483750036 0x143648955034a 0xf7c025843a8057)) (q (w 0x694242863b041a 0x25541ba80ff0d0e 0x1436482750b52 0x259201fc27303ee) (w 0x18ec0fb824f00a2 0xdd400281a50036 0x1b244aa82750b52 0xc27c81a90dd2))) (q (q (w 0x10ea00dc6c912aa 0x206c091840b123e 0x1c043fc82a70636 0x45c01580ff0d0e) (w 0x194c0fb84850b9e 0x6942f780270036 0x255413a85a906ea 0x25d2027c0050d92)) (q (w 0x69413a85a906ea 0x14600286c912aa 0x98413282b70165 0x12c02880010246) (w 0x13c00c816b0003 0x194c0fb85e10c3a 0x16a41ba8005034a 0x12e364895504ea))))) (q (q (q (q (w 0xa9c0f780290f29 0x30c01582630e02 0x16a4013804b086a 0x194c364827503ee) (w 0x200dc1a90036 0x194c0fb85e10c3a 0x16a41ba8005034a 0x6364895504ea)) (q (w 0x406188eb04c5 0x194c0fb825902d6 0x1b2413a801b0b52 0x64015803e8003) (w 0x18ec100877511da 0x1b2413a801b0b52 0x1fca000c0010352 0x200a002c1dd0ba6))) (q (q (w 0x20c200cc0251376 0x148c3f3401b81be 0x26b2013c0c1078a 0x112c0cf402983de) (w 0xfe0ce82a48057 0x12e3e285bd0b65 0x13e207825d0b6d 0x242a028c475121d)) (q (w 0x2ce44c805b8fa6 0x10c2061c05d0e01 0x25fc06140c5822e 0x20c05140c38b0a) (w 0x13c41a740cd8216 0x1de234807681bf 0x2661f580990621 0x1e9a074c3d303a5)))) (q (q (q (w 0x11c43aa87010192 0x674064c7170e5a 0x1374356871281db 0xc2d240ff855a) (w 0x4e609e881c8247 0xfac024809503f1 0x1a74221409587de 0x3f44cf416b8d62)) (q (w 0x8ac114840102e3 0xd4c23f418987fe 0x117420d88e8831f 0x5460a884b4833b) (w 0x1f6c27185490195 0x8fa065c9530f82 0x13c405241a18fce 0xc3c1da8358814b))) (q (q (w 0x60c0d78184834b 0x54c1a5813a8307 0x944b4830b0306 0x238a09dc011034a) (w 0xdfc1f541858102 0x60c012830f06b2 0x4409d803502ae 0x4406d84f28277)) (q (w 0x55e033871a81b7 0xfb20d2c8bb0f29 0x3f433c41a9869a 0x10620d5c3a10456) (w 0x7ca0d9c36906ca 0x2644140414b8296 0x940d782e8836f 0xe741868a19037a)))))))) (q (q (q (q (q (q (q (w 0x266c13c803502de 0x2240db83fd1002 0x49c2a68738835f 0xff40d782c3044a) (w 0x62404480d9036e 0x52e009814b000e 0x62615883330f79 0x6be1108611012d)) (q (w 0xa0dbc5990f4d 0x167427a41bf8b3a 0x1e2c2308736839b 0x7661ee81d38922) (w 0x7620f3c59d0245 0x76634787950cea 0x78a0f5c4610d15 0x1e5434783dd0922))) (q (q (w 0x167c0cb41d983b2 0x8e4002870083c7 0x1d543bf81fb12a2 0x1b5436488110e5a) (w 0x12442cf81e30e86 0xf7421781eb0f16 0x57a002c7950b46 0xf742cf849103ba)) (q (w 0x1a5c20987a282bf 0x1cb421480c683c7 0x16a42d281a70ec6 0x2952063c42f0b46) (w 0x1a5c43787230b3a 0x16dc3d180c70da2 0x118421781dd0062 0x10bc0f186d0818f)))) (q (q (q (w 0x23442f841e388c2 0xfa43968717119e 0x16a42d281a70a6a 0xccc0f187a3085e) (w 0x31e06384610b66 0x25e40b2812f0a19 0x15142b0856f038e 0x1694091850f07f2)) (q (w 0x1802097c5cb09c2 0xe3428185ff03fa 0x22ec2db83330a86 0x103439688cf08fe) (w 0x4bc36686c70c46 0x10bc25780c70ab6 0x11841e6800503b2 0x163ca815f0f16))) (q (q (w 0x146c36881a70b51 0xd8c20683cf0c06 0x1ef418186710d12 0x1e7c2af853f07c2) (w 0xccc1e6855b0ec6 0x16cc50384f9119e 0x26343ca842f08c2 0x31e3ca84610b66)) (q (w 0x31c33b86cd03cd 0x1184217847f0e86 0x1e2c002872d0f2a 0x2c2002c1d902be) (w 0x1c32058c039017e 0x17d423085e710de 0x59a05fc78b0f46 0x17743d184150736))))) (q (q (q (q (w 0x21ec29e40c7800a 0x21bc34a8677025f 0x11841e6842f0f46 0x1e541ee84910f16) (w 0x1d9443d876882bf 0x12443c5846102be 0xf743ff80c701a2 0x48a063c0050f2a)) (q (w 0x57e3ca842f039a 0x163c2e9877709e9 0x57e063815e82cb 0x118409785a302c9) (w 0x12443c587a3079a 0x31c002879507ba 0x4be0af86cd0cee 0x177434785ab017d))) (q (q (w 0x1b4433b8697025e 0x10bc063815f0d9a 0x16d205fc0050f2a 0x24fc00283dd029a) (w 0x1e54230878b0b36 0x142ee80bf01a2 0x31c42e80a8818f 0x2fc1ee80d10bba)) (q (w 0x1e541ee81d3000a 0x2fe031877e8153 0x8a203dc0a900f5 0x16dc0c882a70082) (w 0xea42148962818f 0x11f41b4832d074e 0x5842cd834b0f16 0x24fc114822702ea)))) (q (q (q (w 0x16dc2d982a70a5a 0x144fe8795018e 0x2a41ee85a300f6 0x1ee002807b01a2) (w 0x13a40ad83a3024d 0x56c3f985d3044e 0x23343bf40c78b46 0x31c2ce8314825f)) (q (w 0x4ba0a6c00500f6 0x1e2c0a6812f927e 0x1ec06383150b3e 0x1d0a03dc0050152) (w 0x1ec05f40c78b3a 0xaea03dc7950152 0x103420780e7071a 0x2c428c40a98666))) (q (q (w 0x103c1c687bd0c32 0x188c19982b1081a 0xf7442286c70b66 0x2fe23083cd085e) (w 0x188c2db80a90b65 0x122c07188f68153 0x234440f874d0abe 0x11841e6807b0bce)) (q (w 0x16a40d386910ce6 0x1e5421786c70b4a 0x38c21e870a81c7 0x19cc36385a904d6) (w 0x1410e842f0152 0x163ca8461079a 0x16a453d826b0879 0x1e5421786730d8e)))))) (q (q (q (q (q (w 0x150c25485d88153 0x1ef42fc850305ee 0x103c1c680af04be 0x16cc199865d081a) (w 0x96405486230b6e 0x10bc1e68461000a 0x1603d855b0f2a 0xf7400282dd0f15)) (q (w 0xf7416e400580f6 0x2fc38b40a980f6 0x2a43c584611232 0x162057c795000a) (w 0x103c43381030072 0x19dc311869707c6 0xf3436686c70da2 0x10bc36481e68073))) (q (q (w 0x1bc4305803880b3 0x122c4a182d30bfe 0xccc15880590d26 0x804230842f0b6e) (w 0x118448c8743015e 0x1e5400280a90f16 0x14445807a800b 0xe64eb87a2800b)) (q (w 0x5b202cc6230269 0xf9c0f0407b900a 0x1403d859d073e 0x12e203dc5a307ba) (w 0x1ea054c1f5055a 0x1ee00288050ffe 0x2be21285a30191 0x21e3bf8469010d)))) (q (q (q (w 0x201405fc59f0f16 0x3ca03dc00500f6 0x5b438b807b0ffe 0x1440285a307ba) (w 0x1d442f6872080f7 0x1b3426887268193 0x15406489e7006e 0x72c36d4037884a)) (q (w 0xde01b86e30dba 0x1c4436c80ff0e0d 0xde20380370e16 0x1b243aa80a90e59) (w 0x225424880ec8153 0x168c1ee85c90d7a 0x14b40a489b88193 0xfc054803681c7))) (q (q (w 0xb201bc3dd0f16 0x1cb410f87c501c6 0x224436a808f0c8e 0xdc248859f0e86) (w 0x147a016c3dd0476 0x3cc34686c30922 0x1c5c016806107ba 0xb8a01bc07b000a)) (q (w 0x1e2c057868d0a3e 0xb403080370b3e 0x32438b807b000a 0x166c3c5402d800a) (w 0x141f3802c806f 0x18405f8314805b 0x1ec002858f0b92 0x1dfc184879e811f))))) (q (q (q (q (w 0x23c2d6868d0f16 0x163c2e487a300c2 0x23e03d83dd000a 0x19dc366887d018d) (w 0x1541fb817b0006 0x1e2c3748717084a 0x23c1ee85a30b5a 0x1ba433b85d68153)) (q (w 0xf9c1ee803f0d9a 0xf3404780050e2e 0xc5201fc78b084a 0xfe054803f0b3e) (w 0x1b3431e82770e2d 0x166c53480030b4e 0x167c27087430fde 0x1404783dd0922))) (q (q (w 0x20543aa40a9807e 0x1b3404b884500e2 0x1d0c33d86770c2a 0x154125829f02f6) (w 0x1d8c3748701001e 0x2a43c584250e2e 0x23c01f85c9112a 0x1ec00285a3005a)) (q (w 0xfe28f868a805b 0x65a047c3ad0009 0x4fa04bc1230b3a 0xb601687e10d92) (w 0x166c49f88830ea9 0xfc047859f0e86 0xc49f8392807f 0x16b43a1859b1072)))) (q (q (q (w 0x23c03d83dd0b3e 0x19fa054c75506ce 0x23aa016c7d7005a 0x1c4016878b0b3e) (w 0xfc05482a70452 0xb63bf808f0f46 0x53a01fc425012d 0x77c3148537055a)) (q (w 0x1142ec827d0a0a 0x3c1c588690242 0x20e43808a2704a2 0x3e3d187550ec6) (w 0xac415785050be1 0x1e7c26584a508d6 0x14c007868d0b22 0x5ec2af8303009a))) (q (q (w 0x1d543d186e907c2 0x18b435985eb0ec6 0x1b3436786d30cee 0x168c1e68425007e) (w 0x23c002802d00c2 0x20e401c400f80f6 0x1d0c2cd893f0006 0x1e2c248859f0d1a)) (q (w 0x23c03d83dd001e 0x3c1f38004801f 0x2462007c771000b 0x15ac176402d8a3e) (w 0x68c1f7403985d2 0x45c226802b0d5e 0xfe0f785fa8057 0x3d2022c0b908a1))))))) (q (q (q (q (q (q (w 0x1361df83bb024e 0x14e1ae84230819 0x19941e3816f0801 0xcda030c32909c6) (w 0x1fa407881150cf2 0xefc2e786c5037a 0x10dc28b407b8776 0x16a44bd8370811f)) (q (w 0x1b3445284890b4a 0x3c43e940978d2a 0x7bc17587e9125e 0x7bc0c983508153) (w 0x2e62a28572815f 0x2fe13481cf0329 0x612063c1ef0975 0x3260ab813b0216))) (q (q (w 0x28e206dc0db0b61 0xf2c40440e38fea 0x39e2e780450b5e 0x3b62e788d30341) (w 0x45417789b3093d 0x148c40487e708a6 0x3ce2b285670b9e 0x58434c87f10f59)) (q (w 0x3fe00787a681eb 0x118443d41038b32 0x1c184877e822b 0xeb43d1879f0ffe) (w 0x5ac2ce87a08243 0x6fc18488630efe 0x1e8c26581210e02 0x1e7c1d68591094a)))) (q (q (q (w 0x40c1f3878b0eaa 0x1a3c00380868243 0x1e2c08181210d7a 0x1e542308030810f) (w 0x774043878b0b3a 0x1e542308a008063 0x21c018878b0b3a 0x3fa018c59f036e)) (q (w 0xc418a408781f6 0x1d0c352879e81ff 0x40e34787550062 0x168c2cd85270085) (w 0xc43a1802d09fe 0xeb43aa8103000e 0xb400784fe805b 0xb601884f4801f))) (q (q (w 0xe6c48c4043801e 0x28742cd81038eaa 0x23ac00780310e86 0x184c04a41218062) (w 0x76c3308663083a 0x41412880310e86 0x1d5c3cb87030dd6 0x3c02182fd0242)) (q (w 0x1dc407d87a7002e 0x10e07d87a7000a 0x6a204ac00f0f29 0x256400b821701c2) (w 0x3c01880d500d2 0x1b410340178b22 0x116402140d5801e 0xea090c00f01f6))))) (q (q (q (q (w 0x1d0a01dc11d0d1a 0x2842081c00f0206 0x4ee0ee811d801e 0x1d5415584610b75) (w 0x1e2c04a80310e86 0x53609d813f8b2e 0x24fa0a7c8bb0f15 0x4ec0a680fb0b2a)) (q (w 0x4842ca85d28277 0x486007813b0b1e 0x5c0a6c0050f65 0x165401887430f4e) (w 0x3c090859b11d2 0x11840188378802f 0x1e9a0abc0950243 0x2740ab80fb029a))) (q (q (w 0x118400780310e86 0x25409d86350f16 0x18d43c584610d86 0xc409d8095002e) (w 0x27f401880bc802f 0x354021409d801e 0x4ec00785d3013a 0x116204ec5950b1e)) (q (w 0x27604e800f0b2a 0x25424881210f15 0x53609d809d0243 0x9bc082846110ed) (w 0x27ac002874f0dc2 0x3c0a680fb0f4e 0x12443c58017012a 0xc43a1813b013a)))) (q (q (q (w 0x13b409d8156802f 0x165c22c409d8b22 0x2743c54105801e 0x24fc09f409d820a) (w 0x41608e801701f6 0x10c00ec00f0039 0x4ec00b809d020a 0x5c09d801c8087)) (q (w 0x7645c8042802f 0x5c00e80d50241 0xb400bc13b0086 0x3c103401d801e) (w 0x1c5a007c0fb003a 0x34400e4043802e 0x1d0c2318940813b 0x27404a800f0062))) (q (q (w 0x3c3d140fb8efe 0x3ec06a8770820b 0x454082401d803a 0x274248878b0f3e) (w 0x7600e809507ba 0x241c3318649031d 0x8c401887430552 0x3c3d1801d0e5a)) (q (w 0x1e9c0008950801f 0xaa400b889100da 0x1cb411880310e86 0x10c0078701003a) (w 0x4ec3cf400f8eaa 0x12bc2488102802f 0x3e018800f002e 0x1d0c00788230efd)))))) (q (q (q (q (q (w 0x7439680950062 0x19d43478062801f 0x3a00bc00f0ec6 0x5e00b801d9246) (w 0x10e01885930e85 0x3c01881190e85 0x3c33a87170086 0x19d43d140438ffe)) (q (w 0x1cb41598807001e 0x1a3c3cf80310e86 0x119453283fc80c7 0x3c29982290112) (w 0x1afc4e38a4080db 0xe5c10b84010d82 0x49c17089af064a 0x3c3a280130b1e))) (q (q (w 0x1b43d140898ffe 0x10c03189090112 0x5c3b186750efe 0x19d40b44017801e) (w 0x5e3b18017001e 0x1e2c00e84610e65 0x21ba021c00f1116 0x1c643d580010d26)) (q (w 0x222c3d384210086 0xc43a184610fca 0x743c58017001e 0xc422e84d68003) (w 0x2021c3d10002 0x3c44580430b36 0x27f401889ec8003 0x1d0c34681068087)))) (q (q (q (w 0x444680070062 0x1e00b8339001e 0xc43a182b901fd 0x10c39640638002) (w 0x18c27480d10fde 0x1e0038001001e 0xc43874043810e 0x10c00387a7000a)) (q (w 0xb2031c0010d1a 0x3c0318001125a 0x43f9870e805b 0x14021800f0b9a) (w 0xc401684ff000e 0x143f287a68003 0x3a002c00f0ee2 0x27c1cd40079116))) (q (q (w 0x3c1f380310b22 0x12bc003873308ba 0x10e17d800e805b 0x1a340a5859b143d) (w 0x11843c58789013e 0x117400e80430b22 0x3c00080310e86 0x284a021c007000a)) (q (w 0x1d0c01d868d0296 0x1402180070062 0xb43cf800f0002 0xb6016879e80c7) (w 0x1b601880431449 0x1c2cd893f099d 0x3c1f3879500c6 0x1c49f814f010f))))) (q (q (q (q (w 0x21c2774089803a 0x6cc21c409580c6 0x23243eb831900e2 0x21c23e878b000e) (w 0x3441f38699146e 0x14b40c8800f0112 0x18c00b8339012a 0x14018802d0076)) (q (w 0x13c3ef40018002 0x433f86c90cce 0xc4021874307a6 0x16543d3801d0842) (w 0x1dfc043878b0112 0x1e94000c06d00c6 0x1e00087b4800b 0x1e1a007c0010ddd))) (q (q (w 0x439a40178002 0xb6000875c803b 0x2812018c0011381 0x426c403b8002) (w 0x600084da8087 0x34c0c1878f1165 0x794150404f82b6 0x1e2a031c4eb009e)) (q (w 0x13ac027406d8836 0x44031404f8022 0x1f4c406406382b6 0x4427d8062810f) (w 0x18e51f80048023 0x9a044c3391311 0x6e446140278b8e 0x276275889a812b)))) (q (q (q (w 0x4aa04fc5c70529 0xf3402940d189e2 0x34e1ca83c880a7 0x2ca06ac021026d) (w 0x173c01e40b389c6 0xee003803a807b 0x1e2a07dc4790f15 0x11cc3c540ff8882)) (q (w 0x41623d878a8207 0x1e2a083c4490f15 0x2dc3c54115888a 0x2d605a878a816f) (w 0x2a208cc4070901 0x7440bb40a989ca 0x138c10c411d92be 0x1eec0d5890e8243))) (q (q (w 0x227c07a412b810a 0x5dc08e895f010a 0x41407d803481eb 0x16602c867281f7) (w 0xa6205bc0b7008d 0xefc4d440d581aa 0x43c3e94105837a 0x276c08e8098826f)) (q (w 0x26c01a87d302c6 0x1f4c4c540cb8196 0x354092413b806a 0x3742e184010f76) (w 0xd140d840d58682 0x35440c80190782 0x16bc1a083eb01ba 0x195c07f40198b86))))))))) (q (q (q (q (q (q (q (q (w 0x1641f040d5883a 0x3b202cc427015a 0xefc25089d51362 0xa5c144880906b6) (w 0x2382056c5cf0fce 0x7bc40485c5052e 0x3fe01b800281bb 0xb342d7821313a9)) (q (w 0x4fe2e282df0942 0xffa056c0ad0c71 0xf43e980cf08ee 0x13940f786391356) (w 0x52e160896c807b 0x103a0a6c4250691 0xb2a0a7c57b04be 0x8ac0bf80f90392))) (q (q (w 0x23207cc153129e 0x504047415382a6 0x85c10a806b004a 0x1ae00282990bfa) (w 0x55e3aa82550dd1 0x55c03584550b61 0x226c044406b800a 0x4f407c40898996)) (q (w 0x1fb4356877c81f3 0x57e156833e827b 0x58e3c187270f0a 0x1d220b2c4690ded) (w 0x1ab448c8a4b1096 0x21fc39e416788d2 0x59e0b387830f0a 0x1d643a8884b0eb5)))) (q (q (q (w 0xdf4069416782ce 0x246449e85b281a7 0x2243b241698e86 0x1fb2044c4d31136) (w 0x1d420b5c79511d6 0x260a0b1c16502c6 0x1ac2c2416582ce 0x11843be406b800a)) (q (w 0x260a0b3c8cd0b66 0x1614002416382c6 0x1d0c074801682db 0x28d2007c01d001e) (w 0x5e002804300d6 0x7603580630b09 0x170c04c82f90115 0x260a045c44d07d6))) (q (q (w 0x22c00e802d001e 0x58a007c0170b32 0x1684521401d8b2a 0xb62cc86d50dee) (w 0x76007801d0b2a 0xdb425180d707dd 0x742e1808b8782 0x15c2007c44d001e)) (q (w 0x224c2c184cb149e 0x18c0338809096a 0xfbc2cc806b0b86 0x1400b800f089a) (w 0x16542cc8164802f 0x740168016803b 0x215c098402d8b2a 0xd04298857500be))))) (q (q (q (q (w 0x224c0d681b50616 0x202425a83eb053a 0xf042518113021a 0xb42e185990176) (w 0x1134035800f002e 0x11742ca8168801f 0x11341f580d30936 0xd0404d89b70b32)) (q (w 0xde200bc00f003a 0xb63ed83ff08ba 0xca4294814710b1 0x34e1a183fc8177) (w 0x5bc00f80bb06f1 0x34c22e802d024a 0x5c053830b006a 0x1ac22683eb0b32))) (q (q (w 0xd04007809b136e 0x5741154017803a 0x14401a834100be 0xfac3dd82f90136) (w 0x7400b8085089a 0x8cc05e4017801e 0x22a00ec9830b32 0x1c2200fc5c3089a)) (q (w 0x12741dd845d0276 0x2644db82f90946 0xd042cc85c30b2a 0xfac00b800f0136) (w 0xcd2016c44d003a 0x1eec02882f90196 0xb422683eb0b86 0xb600e800f002e)))) (q (q (q (w 0x29c00c80671011 0xd042268061003e 0x3c00b801d005a 0x16640b58982801f) (w 0x1594260400f801e 0x35c47a84a305f2 0x2024226834107d6 0x1e8c0af872c802f)) (q (w 0xcfa00cc7550f42 0x1e842cc87a311d6 0x270c002401f8b2a 0x24440478586805b) (w 0x1842cc89d901ea 0x76016801f003a 0x7600e885f0b09 0x7e1e6842700ad))) (q (q (w 0xb63bf8a071199 0x2942028c12b02ed 0x142ca8599003a 0x742018982803b) (w 0xf8c058813480af 0x1a5434986770cce 0xb540c4848b0c32 0x16dc15889190a76)) (q (w 0x161420f83cd0b66 0x3c3ca87710f42 0x1d544c18057003a 0x4ba007c595000a) (w 0x235200ec9830b2a 0x7140214057879a 0xe0400e85810002 0x99a00ec5950062)))))) (q (q (q (q (q (w 0x1ca41af85070712 0x14c25682f50bb6 0x23e4146801f124a 0x1f8431d86530cce) (w 0x1c0202fc1f708d2 0x100c4f6406185ca 0x7400240678e5a 0x151428e818c80d7)) (q (w 0x602045c00f0b8a 0x5442140998266 0x52404c409b8252 0x190c4b38099846a) (w 0x29e339867b0f8e 0x259c138818b06ad 0x130c2ea81490bde 0x3b40d780f300e6))) (q (q (w 0x7c06a8305067a 0x139415980a707ca 0x7e02a83cd001e 0x1ce00780dd0079) (w 0x161c01a810f003d 0x1394256854b104a 0x1541e683e50606 0x7e007806b014e)) (q (w 0x15f422b86430131 0x7c2a583b28133 0x1ac00783cd0132 0x16643a189830566) (w 0x1ba423887170ec6 0x18c045872d0f42 0x140f784e50136 0x1ac007802700e6)))) (q (q (q (w 0xefc0d0401f8ee2 0x7c22680170d56 0x139400785c5004e 0x19c4c1401780d6) (w 0x226c033c599003f 0x5e035801709ca 0x1ce08782c505e1 0x1ba438b89f10ec5)) (q (w 0x3c00280270f3e 0x682045c01700d6 0x45c06e809f033e 0x22e035808b001e) (w 0x165450381a51305 0x4fa00bc08b002e 0x114406c805d00a2 0x20242d782150282))) (q (q (w 0x1fa42cc888901e2 0x3c2e28293105e 0x196200bc06b002e 0x2b401f40518566) (w 0x5c016403f822e 0x1ac2ca89d91306 0x3c1498150805b 0x1664016801e8117)) (q (w 0x3c2e2803e803f 0x1cb402886e8807f 0xfc44880630e86 0xf4c035801f005a) (w 0x21d2028c98308d2 0x1ec087880913aa 0xa4c3f4882f1112 0x1dfa04cc00f0b8a))))) (q (q (q (q (w 0x5404c801700a2 0x7c0078027007e 0x5e2cc802d00d6 0x1fb200fc59909ea) (w 0x7b44984027854e 0x171400b822705d6 0xb6007807d0526 0x7c4c18795004e)) (q (w 0xba00fc06700d6 0x1cbc32180530956 0x164339867b0c46 0x1d4439830107ca) (w 0x19fc46488ef0632 0x23cc3bf846900be 0x7dc4c388e51222 0x1dc43a183cd00aa))) (q (q (w 0x5c03080130e2e 0x1e84374801f0b32 0x1422009c0170e02 0x1c5c4c9809f018a) (w 0x3c0098117002e 0x260c00b8701003e 0x1f4c1e0801a8027 0x6e26584d51222)) (q (w 0x1ac2ca80130009 0x13540bc89108027 0x298c00d40278996 0x11342e380171222) (w 0x1842c3401b801e 0x6c00b800f0056 0x1400f8013003a 0x1142a487608027)))) (q (q (q (w 0x49c03789211196 0x5c0168833009a 0x6e229800f051e 0x13416183b301cd) (w 0xae0078293005a 0xac0a189310119 0x1abc147801700fa 0xae007845f01e6)) (q (w 0x1dc3bf80270b0d 0x9e3808257079a 0x9c396801b0055 0x22c3b887430dd2) (w 0x5c00e8599051e 0x7c0098983001e 0x1394421400f800a 0x24442c0401383de))) (q (q (w 0x6e00787a6802f 0x173c0f78073010d 0x161442f80631326 0x18e200ec0050e2e) (w 0x157418e802902e2 0x21242c2885f1326 0x1400e80090e2e 0x80c2f485e4803b)) (q (w 0x183a00fc42f040a 0x16042d984b30962 0x1e7c068877f13fa 0x264c127809d0dd2) (w 0x1e9c3ca8717003e 0x1614031801d10be 0x277a00ec771001e 0x540ad8087058a))))))) (q (q (q (q (q (q (w 0x229c3cf40138026 0x1c5c3b189930026 0x742c2885f00c6 0x2744c94013800a) (w 0x1c5c2c2801d80c6 0x4c01d801306c2 0x7e04e83608027 0x1302009c0130009)) (q (w 0x2e42a281931206 0x1c12013c50f0006 0x3c2954029801e 0xb6007845a8057) (w 0xa6a017c00f0ebd 0x3c151403b801e 0x3e00780e0807f 0xc7c46687c50e79))) (q (q (w 0x136210876e808b 0xc8419281270e29 0x1ba427880c880a3 0x217c03180130012) (w 0x1c5c0b68993049e 0x27644784013800a 0x140b6801300c6 0x1e7c26687a30027)) (q (w 0x1694212876e80a7 0x4c1b04055917e 0x1c5c2c28053003a 0x761008013800a) (w 0xf6c02880fb07f9 0x41c08a88fc80a7 0x16600980690b62 0x17e18381370d6d)))) (q (q (q (w 0x173c08781030939 0x18e0ad812080c3 0x28ba033c9f90245 0x257c0b086790f5a) (w 0x132035c01302ee 0x1394057404d884a 0x240c494406f8026 0x7bc4d581930ae6)) (q (w 0x462039c54509ca 0x1a403f80cd126a 0x4c2728373007a 0x1d61a88012807b) (w 0x276c00a80f902dd 0x4c0ad84110252 0xef418780de80ef 0xe203ec01306a2))) (q (q (w 0x1184153848b0202 0xa4436886970fda 0x4c2878521117e 0xee42a3857280ff) (w 0x22e41e8438810f 0x14e203fc07f010d 0x22ec230814f029a 0x48c36386230fda)) (q (w 0x1e5403f89ff0006 0x144029807d009a 0xf6c04581ef09e2 0x13623787430012) (w 0x28a4028c0c30011 0x136009804d0b0a 0x14e009805d0011 0xd4408a815301c5))))) (q (q (q (q (w 0x10bc0a2407d8026 0x1a0434b88550a72 0x19c36686d10cee 0x13c43bf803708c6) (w 0x24026805300fa 0x1c0201bc46f0f2a 0x59a03ec6e904ae 0x7bc29085730a5a)) (q (w 0x188c0a7813c80ff 0x187c45d86c7085a 0x1fc4ff80030246 0x132c4c483d3077a) (w 0x118421085810efe 0xd44400804d006e 0x1bb43b8407f8026 0x19dc34087d70126))) (q (q (w 0x1fc04b877f0dd2 0x16143ca84610842 0x13401b8053059e 0x4a00ec46f003a) (w 0x7600e837700a2 0xde0098105018d 0x6f41df817d033d 0x31c01b80fd059a)) (q (w 0xde00981170c72 0x117415380951229 0x30429685b30b6a 0x7400485cf060e) (w 0x75446c401d88de 0x6f436286b70942 0x7400d404d8026 0x4c06d8008803b)))) (q (q (q (w 0x14600e858502ae 0x14e00e811f0011 0x55a03fc1570b09 0x14e00e858500a6) (w 0x1d5a043c4b31219 0x1e5c3b9878105b2 0x1b343408753010e 0x14402985810f6e)) (q (w 0x1bea028c01b003a 0x14e37c86ff05b2 0xa2028c05108dd 0x22014c02f04a6) (w 0x1fc0098051014a 0x27142c24009803a 0x744e1801d0012 0x276405980168013))) (q (q (w 0x242c289d900fa 0x1dc22380ce803b 0xbe03188b30822 0x227c04287f100d5) (w 0x23c0bb811d088e 0x740048585005e 0x14c1298754805f 0x48418883ea80a3)) (q (w 0xfc007800b02c2 0x1a42fe89590d32 0xa437e808f00a2 0x161400e800913b2) (w 0x1302005c013005e 0x28c3d68323110a 0x5d40868081054e 0x138c0ff805b045a)))))) (q (q (q (q (q (w 0x2c04780170026 0x161400e800913b2 0x3e01e80588017 0x296a00ec4e51049) (w 0x15413586c70ca2 0x2ac07b80b512da 0xa600987ad008e 0x120c202852d14c9)) (q (w 0x740e08029065e 0x7bc02e84e5004e 0x55411e401d8026 0x7400d40278026) (w 0x1f4c260401d804e 0x74006c083001a 0x2c01b800f09ca 0xedc2b9400f8012))) (q (q (w 0x3c514401d8a92 0x5a007c5850016 0x3c014c6f50186 0x3e00985850016) (w 0x30c2c2800b1451 0x392017c0130016 0x12842f1403786fe 0xdc47e83c30222)) (q (w 0x25b201bc01300d2 0xf600981bd113a 0x268c02380450169 0x45201fc01300d2) (w 0xfc18683eb008a 0x15cc29687d3007a 0x7bc2728373006e 0x3c004802f004e)))) (q (q (q (w 0x9ea01bc0130016 0x4442f180a30756 0x1394039852100ca 0x9201ec01303de) (w 0x66c30281110376 0x15cc1e180330942 0x9600981bd03de 0x1b41fb86ad0ed5)) (q (w 0x7a415380fd01ee 0x2840ac8039059a 0x5040c380490302 0xec01588fd005a) (w 0x9c27281bd004a 0x6c01b803d0006 0x24005800f005e 0x6742db40258026))) (q (q (w 0x1704153861b12b6 0x139401a815903ae 0x1eb44d180a28057 0x1a04486402d8026) (w 0xbfc18c80670d9a 0x42c01680338036 0x664010802b005b 0x3c01b803d0046)) (q (w 0xbc23680270016 0x15cc1be837f003a 0x940f7800909ca 0x8e16d806c8043) (w 0x4c05182e7042d 0x1efc23f87268057 0x1b343ca87430d02 0x27cc0ce802300aa))))) (q (q (q (q (w 0x9c3d6802b00e2 0xdec0f784e5118a 0x6c0018021070e 0xdc005800f007a) (w 0x4c0128009005e 0x841bd83170066 0xdc005800f007a 0xb40128009005e)) (q (w 0x94010831706f6 0x2c007803d004e 0x86004802f006e 0x84296804b0e85) (w 0x2c514800b001e 0x3f420b40218b0a 0xefc462825b0fa6 0x139431c80c7037a))) (q (q (w 0x8e00985cf03de 0x14b43e9804500c1 0x30418381bd070e 0x67a012c01300be) (w 0x1f4c0268387021e 0x5403d85770af2 0x842e78023004a 0x2c00484e503de)) (q (w 0x1612004c013001e 0x4c004800b0052 0x262c2800b133a 0x241b0400b8062) (w 0x5602e8360801f 0x7e0058009003d 0x28a400980090029 0x4a00fc585003e)))) (q (q (q (w 0x862c2807d0e8a 0x7c011c0010b01 0x13c007401f8012 0x267400f80090016) (w 0x7c0ab8585003e 0x161400f89c50b0a 0x2da005c2850013 0x4c241800d0f5a)) (q (w 0x1d8c19d890c801b 0x1a0434b800d13fa 0x3fc2d286cd0da2 0x9c3ca89f90996) (w 0x31c2c089890fa6 0x7bc0a5805d0212 0x360098009050e 0xfda007c59d0011))) (q (q (w 0x34007800302e6 0x2414381090ee2 0x11ba006c01b0026 0x4c00680c30166) (w 0x54006c00d002e 0x3600680230026 0x1e200ac4cb0111 0x3ac1c881c3010e)) (q (w 0x15c09e816708d2 0x16041b7877f0cfe 0x24410e811f0ee2 0x3406d83390ab6) (w 0x1e5200fc0130016 0x2c00f800d03d6 0x7c00a8580803f 0x9600689c2803f)))))))) (q (q (q (q (w 0x294012401f803e 0x270a00fc01f0026 0x7c0068581002a 0xb2444b40158036) (w 0x2423784e300b6 0x15a42c2401f802a 0x7e00a801f001a 0x5600f8015002d)) (q (w 0x4a00bc2870025 0x4b4009401f842e 0xa61458012804f 0x4a015c0410025) (w 0x4e4009402d86e6 0xbe00a80308027 0x282a011c0150045 0x8c01788b30252))) (q (q (w 0x440214023804a 0x8c00a800d0002 0x60128581005e 0x173c05f88b70c09) (w 0xb400e80a9057e 0x4c03a802903de 0x2400b800109ca 0x460008156801b)) (q (w 0x2052009c00106ed 0x18142e7811b01de 0x401382bd105e 0x1c0098009002e) (w 0x1612003c58109aa 0x1e00380118022 0x36003806f0019 0x1c2c084cb1135)))) (q (q (q (w 0x3600680011302 0xc1fb8049003d 0x1dc400b800b001e 0xe0088009001a) (w 0x1c004885b06ed 0x27400c400b8002 0x1604021800f0016 0x1612001c003000e)) (q (w 0xc010400b8dea 0x3e0478584801b 0x360018001001a 0x440a822d0055) (w 0x2400385810996 0xc00680010016 0x6c0018001001e 0xa))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h50 h58 h59 h63 h64 h92 h108 h114 h125 h188 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1269,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3386⟩,⟨Z506,Z1499,(R Z2432 u127 127),Z3719⟩,⟨Z739,Z1693,Z2707,(R (R Z4041 u50 50) u114 114)⟩,⟨(R Z999 u92 92),(R u70 Z1947 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z4126⟩⟩,⟨⟨(R u70 Z278 70),(R Z1345 u59 59),Z2332,Z3472⟩,⟨Z564,Z1530,(R Z2486 u108 108),Z3803⟩,⟨(R u1 Z795 1),Z1774,Z2783,Z4064⟩,⟨(R u6 Z1067 6),(R u71 Z2002 71),(R (R u125 Z3155 125) u127 127),(R (R Z4148 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z396 65),Z1384,Z2358,Z3569⟩,⟨(R u6 Z641 6),Z1563,(R (R Z2641 u113 113) u123 123),Z3861⟩,⟨Z882,(R Z1824 u44 44),(R u63 Z2824 63),Z4082⟩,⟨(R u7 Z1126 7),Z2054,Z3303,(R u7 Z1126 7)⟩⟩,⟨⟨Z454,(R Z1450 u61 61),(R u63 Z2385 63),Z3615⟩,⟨(R u70 Z679 70),Z1617,Z2678,Z4021⟩,⟨Z939,Z1869,(R Z2883 u64 64),Z4104⟩,⟨Z1181,(R (R Z2138 u44 44) u58 58),Z3325,Z1181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,Z2280,Z3413⟩,⟨Z519,Z1511,(R (R Z2456 u44 44) u64 64),Z3735⟩,⟨(R Z761 u8 8),Z1720,(R Z2721 u61 61),Z4049⟩,⟨Z1009,(R u7 Z1967 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z4132⟩⟩,⟨⟨(R u7 Z296 7),(R (R (R Z1371 u89 89) u92 92) u123 123),Z2337,Z3500⟩,⟨(R (R Z579 u92 92) u108 108),Z1535,(R u57 Z2503 57),Z3817⟩,⟨Z814,Z1780,(R Z2801 u114 114),Z4068⟩,⟨(R u70 Z1086 70),Z2011,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4153⟩⟩,⟨⟨Z421,Z1388,Z2362,Z3575⟩,⟨(R u6 Z648 6),Z1572,(R (R Z2646 u113 113) u123 123),Z3874⟩,⟨Z898,Z1835,Z2838,Z4086⟩,⟨(R u71 Z1144 71),(R Z2063 u72 72),Z3307,(R u71 Z1144 71)⟩⟩,⟨⟨Z463,(R Z1475 u89 89),(R u63 Z2394 63),Z3633⟩,⟨(R u7 Z701 7),(R Z1634 u92 92),Z2682,(R (R Z4025 u50 50) u114 114)⟩,⟨(R Z950 u67 67),Z1890,Z2890,Z4109⟩,⟨Z1200,Z2161,Z3337,Z1200⟩⟩⟩,⟨⟨⟨Z187,(R Z1294 u58 58),(R Z2301 u61 61),Z3432⟩,⟨Z527,Z1519,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z777,(R (R Z1742 u66 66) u114 114),Z2755,Z4053⟩,⟨Z1037,(R u7 Z1978 7),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4137⟩⟩,⟨⟨(R u71 Z312 71),Z1376,Z2342,Z3519⟩,⟨(R Z601 u5 5),(R u63 Z1544 63),Z2595,Z3828⟩,⟨(R (R Z840 u89 89) u113 113),Z1789,(R u63 Z2808 63),Z4072⟩,⟨(R u70 Z1097 70),Z2025,(R u63 Z3231 63),Z4160⟩⟩,⟨⟨Z433,Z1392,Z2369,Z3589⟩,⟨(R u70 Z661 70),Z1588,Z2654,Z3878⟩,⟨Z925,(R Z1847 u108 108),(R Z2853 u127 127),Z4092⟩,⟨(R u71 Z1153 71),(R u57 Z2074 57),(R Z3312 u127 127),(R u71 Z1153 71)⟩⟩,⟨⟨Z474,Z1486,Z2410,Z3663⟩,⟨(R u71 Z720 71),(R Z1638 u92 92),Z2692,Z4030⟩,⟨Z966,(R u6 Z1921 6),Z2907,(R (R Z4116 u50 50) u114 114)⟩,⟨(R Z1212 u72 72),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3373,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z1319 u89 89) u92 92) u122 122),(R u125 Z2318 125),Z3443⟩,⟨(R Z552 u44 44),Z1525,(R Z2482 u108 108),Z3763⟩,⟨(R Z786 u72 72),Z1746,Z2768,Z4057⟩,⟨(R Z1055 u69 69),(R u71 Z1994 71),(R u125 (R u121 Z3138 121) 125),Z4142⟩⟩,⟨⟨(R u1 Z373 1),Z1380,Z2348,Z3563⟩,⟨(R Z627 u69 69),(R u63 Z1553 63),(R Z2618 u59 59),Z3835⟩,⟨(R (R Z868 u2 2) u50 50),Z1799,(R u63 Z2817 63),Z4077⟩,⟨(R u70 Z1103 70),Z2043,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z1103 70)⟩⟩,⟨⟨(R Z442 u2 2),Z1428,Z2379,Z3602⟩,⟨(R u70 Z673 70),(R Z1610 u64 64),Z2664,Z4016⟩,⟨Z931,(R Z1851 u108 108),(R Z2858 u127 127),Z4097⟩,⟨Z1163,(R u57 Z2081 57),Z3319,Z1163⟩⟩,⟨⟨(R Z495 u3 3),Z1491,Z2419,Z3713⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),Z2700,Z4035⟩,⟨Z981,(R u70 Z1938 70),Z2911,Z4120⟩,⟨(R u57 Z1225 57),(R (R Z2195 u44 44) u59 59),Z3380,(R u57 Z1225 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1270,(R (R Z2221 u108 108) u123 123),Z3388⟩,⟨Z507,Z1500,(R Z2433 u127 127),Z3721⟩,⟨Z755,Z1695,Z2712,Z4042⟩,⟨(R Z1001 u92 92),(R u70 Z1949 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z4127⟩⟩,⟨⟨(R u70 Z279 70),(R Z1347 u59 59),Z2334,Z3485⟩,⟨(R (R Z576 u92 92) u108 108),Z1531,(R Z2487 u108 108),Z3806⟩,⟨(R u1 Z798 1),Z1775,Z2793,Z4065⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),Z3158,(R (R Z4149 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z399 65),Z1385,Z2359,Z3570⟩,⟨(R u6 Z642 6),Z1565,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨(R (R Z894 u66 66) u114 114),Z1826,Z2829,(R (R Z4083 u50 50) u114 114)⟩,⟨(R u7 Z1130 7),(R Z2059 u72 72),Z3304,(R u7 Z1130 7)⟩⟩,⟨⟨Z457,(R Z1451 u61 61),(R u63 Z2388 63),Z3616⟩,⟨(R u7 Z694 7),Z1621,Z2679,Z4022⟩,⟨Z942,(R Z1875 u5 5),Z2887,(R (R Z4106 u50 50) u114 114)⟩,⟨Z1194,(R (R Z2140 u44 44) u58 58),Z3328,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1291 u58 58),Z2283,Z3415⟩,⟨(R Z521 u67 67),Z1512,(R (R Z2458 u44 44) u64 64),Z3739⟩,⟨Z771,Z1721,(R Z2722 u61 61),Z4050⟩,⟨Z1013,(R u7 Z1968 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨(R u7 Z297 7),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2339,Z3501⟩,⟨Z580,(R u63 Z1538 63),(R u57 Z2505 57),Z3823⟩,⟨(R u65 Z821 65),Z1783,(R Z2804 u114 114),Z4069⟩,⟨(R u70 Z1089 70),Z2016,(R u125 Z3187 125),Z4154⟩⟩,⟨⟨Z424,Z1389,Z2366,Z3577⟩,⟨(R u6 Z650 6),(R Z1584 u127 127),Z2647,Z3875⟩,⟨Z907,Z1837,Z2839,Z4088⟩,⟨(R u71 Z1146 71),(R u57 Z2067 57),Z3308,(R u71 Z1146 71)⟩⟩,⟨⟨Z466,Z1481,(R u63 Z2396 63),Z3641⟩,⟨(R u7 Z703 7),(R Z1635 u92 92),Z2683,Z4026⟩,⟨Z951,(R Z1900 u69 69),Z2900,Z4113⟩,⟨Z1202,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3339,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1312,(R Z2302 u61 61),Z3434⟩,⟨Z530,Z1520,Z2464,Z3759⟩,⟨Z778,(R (R Z1743 u66 66) u114 114),Z2761,Z4054⟩,⟨(R Z1051 u69 69),(R u71 Z1988 71),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4138⟩⟩,⟨⟨(R u71 Z313 71),Z1377,Z2343,Z3521⟩,⟨(R Z602 u5 5),(R u63 Z1547 63),Z2600,Z3829⟩,⟨Z845,(R Z1794 u67 67),(R u63 Z2811 63),Z4073⟩,⟨(R u70 Z1099 70),Z2028,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4163⟩⟩,⟨⟨Z434,Z1393,Z2371,Z3591⟩,⟨(R u70 Z664 70),Z1590,Z2655,Z3879⟩,⟨Z926,Z1848,(R Z2854 u127 127),Z4094⟩,⟨(R u71 Z1155 71),(R u57 Z2076 57),(R Z3314 u127 127),(R u71 Z1155 71)⟩⟩,⟨⟨Z477,Z1487,Z2412,Z3707⟩,⟨(R u71 Z721 71),(R Z1639 u92 92),Z2693,Z4032⟩,⟨Z975,(R u6 Z1924 6),Z2908,Z4117⟩,⟨(R Z1213 u72 72),(R (R Z2168 u105 105) u122 122),Z3375,(R Z1213 u72 72)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z1321 u92 92) u122 122),(R Z2324 u105 105),Z3445⟩,⟨(R Z553 u44 44),Z1526,(R Z2483 u108 108),Z3786⟩,⟨(R Z787 u72 72),Z1754,(R Z2776 u50 50),Z4058⟩,⟨(R Z1056 u69 69),(R u71 Z1997 71),(R u125 (R u121 Z3148 121) 125),Z4143⟩⟩,⟨⟨(R u1 Z376 1),Z1381,Z2351,Z3564⟩,⟨(R Z628 u69 69),Z1555,Z2627,Z3837⟩,⟨Z872,Z1805,(R u63 Z2820 63),Z4079⟩,⟨Z1105,Z2045,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z1105⟩⟩,⟨⟨(R Z443 u2 2),Z1430,Z2381,Z3610⟩,⟨(R u70 Z674 70),(R Z1612 u64 64),Z2665,Z4017⟩,⟨Z933,Z1858,Z2859,Z4098⟩,⟨Z1170,(R u57 Z2083 57),Z3320,Z1170⟩⟩,⟨⟨Z501,Z1494,Z2421,Z3715⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),Z2701,Z4037⟩,⟨Z987,(R u70 Z1941 70),(R u57 Z2928 57),Z4123⟩,⟨(R u57 Z1229 57),Z2214,Z3382,(R u57 Z1229 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1272,(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨Z510,Z1502,Z2435,Z3722⟩,⟨Z758,Z1704,Z2713,Z4046⟩,⟨(R Z1002 u92 92),(R u70 Z1950 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z4128⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1365,Z2335,Z3491⟩,⟨(R (R Z577 u92 92) u108 108),Z1532,(R u57 Z2499 57),Z3811⟩,⟨(R u1 Z802 1),Z1777,Z2794,Z4066⟩,⟨(R u6 Z1076 6),(R u71 Z2004 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4150 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z405 65),Z1386,Z2360,Z3572⟩,⟨(R u6 Z644 6),Z1566,(R Z2643 u113 113),Z3868⟩,⟨(R (R Z896 u66 66) u114 114),Z1828,Z2833,Z4084⟩,⟨(R u71 Z1139 71),(R Z2060 u72 72),Z3305,(R u71 Z1139 71)⟩⟩,⟨⟨Z459,(R Z1453 u61 61),(R u63 Z2390 63),Z3619⟩,⟨(R u7 Z695 7),Z1623,Z2680,Z4023⟩,⟨(R Z945 u67 67),Z1879,Z2888,Z4107⟩,⟨Z1196,(R (R Z2141 u44 44) u58 58),Z3331,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1292 u58 58),(R Z2297 u61 61),Z3417⟩,⟨(R Z522 u67 67),Z1513,(R Z2459 u64 64),Z3746⟩,⟨Z772,Z1724,(R Z2749 u113 113),Z4051⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4134⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1373 u92 92) u123 123),Z2340,Z3510⟩,⟨Z590,(R u63 Z1541 63),(R u57 Z2506 57),Z3824⟩,⟨(R u65 Z824 65),Z1784,Z2806,(R (R Z4070 u50 50) u114 114)⟩,⟨(R u70 Z1091 70),Z2019,Z3200,Z4156⟩⟩,⟨⟨Z425,Z1390,Z2367,Z3578⟩,⟨(R u6 Z651 6),(R Z1586 u127 127),Z2652,Z3876⟩,⟨(R Z923 u3 3),Z1841,Z2844,Z4090⟩,⟨(R u71 Z1148 71),(R u57 Z2070 57),Z3309,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z468 u66 66),Z1482,(R u63 Z2398 63),Z3651⟩,⟨(R u71 Z714 71),(R Z1636 u92 92),Z2690,Z4028⟩,⟨Z952,(R Z1901 u69 69),Z2902,Z4114⟩,⟨Z1204,(R (R Z2165 u105 105) u108 108),Z3341,Z1204⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u125 Z2305 125),Z3439⟩,⟨(R Z550 u44 44),Z1522,Z2471,Z3760⟩,⟨Z781,(R (R Z1744 u66 66) u114 114),Z2762,Z4055⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),(R u125 (R u121 Z3136 121) 125),(R (R Z4140 u50 50) u114 114)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1378,Z2345,Z3522⟩,⟨Z619,(R u63 Z1549 63),(R Z2615 u59 59),Z3830⟩,⟨Z847,(R Z1795 u67 67),(R u63 Z2814 63),Z4074⟩,⟨(R u70 Z1100 70),Z2038,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z1100 70)⟩⟩,⟨⟨Z437,Z1394,Z2372,Z3593⟩,⟨(R u70 Z667 70),Z1593,Z2656,Z3881⟩,⟨Z928,(R Z1849 u108 108),(R Z2856 u127 127),(R (R Z4095 u50 50) u114 114)⟩,⟨(R u71 Z1156 71),(R u57 Z2078 57),Z3317,(R u71 Z1156 71)⟩⟩,⟨⟨Z478,Z1488,Z2413,Z3708⟩,⟨(R u71 Z723 71),(R u1 Z1650 1),(R Z2695 u114 114),Z4033⟩,⟨Z976,(R u6 Z1925 6),Z2909,Z4118⟩,⟨(R u57 Z1220 57),(R (R Z2191 u44 44) u59 59),Z3376,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1322,Z2329,Z3446⟩,⟨Z554,Z1528,(R Z2484 u108 108),Z3787⟩,⟨(R Z789 u72 72),(R Z1769 u3 3),Z2781,Z4059⟩,⟨Z1057,(R u71 Z1999 71),(R u125 (R u121 Z3149 121) 125),Z4144⟩⟩,⟨⟨(R u1 Z377 1),Z1382,Z2356,Z3566⟩,⟨(R u6 Z635 6),Z1561,Z2630,Z3841⟩,⟨Z873,Z1815,(R u63 Z2821 63),Z4080⟩,⟨(R u7 Z1120 7),Z2049,Z3301,(R u7 Z1120 7)⟩⟩,⟨⟨Z450,Z1431,Z2382,Z3613⟩,⟨(R u70 Z676 70),Z1615,Z2666,Z4019⟩,⟨Z935,Z1860,(R Z2880 u64 64),Z4099⟩,⟨Z1176,Z2117,Z3321,Z1176⟩⟩,⟨⟨Z503,Z1496,(R Z2429 u127 127),Z3716⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),Z2704,Z4038⟩,⟨Z993,(R u70 Z1944 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4124⟩,⟨(R u57 Z1231 57),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3384,(R u57 Z1231 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1275,Z2276,Z3412⟩,⟨Z516,Z1508,Z2437,Z3733⟩,⟨(R Z760 u8 8),(R (R Z1716 u2 2) u50 50),Z2719,Z4048⟩,⟨(R Z1003 u92 92),(R u70 Z1951 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z4129⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R Z1370 u89 89) u92 92) u123 123),Z2336,Z3495⟩,⟨(R (R Z578 u92 92) u108 108),Z1534,(R u57 Z2502 57),Z3816⟩,⟨(R u1 Z811 1),Z1778,(R Z2800 u114 114),Z4067⟩,⟨(R u6 Z1077 6),Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4151 u50 50) u114 114)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1387,Z2361,Z3574⟩,⟨(R u6 Z647 6),Z1571,(R (R Z2644 u113 113) u123 123),Z3873⟩,⟨(R (R Z897 u66 66) u114 114),Z1832,Z2835,Z4085⟩,⟨(R u71 Z1142 71),(R Z2061 u72 72),Z3306,(R u71 Z1142 71)⟩⟩,⟨⟨Z460,(R Z1454 u61 61),(R u63 Z2392 63),Z3620⟩,⟨(R u7 Z700 7),Z1629,Z2681,Z4024⟩,⟨(R Z947 u67 67),Z1880,Z2889,Z4108⟩,⟨Z1198,(R Z2142 u58 58),Z3333,Z1198⟩⟩⟩,⟨⟨⟨Z161,(R Z1293 u58 58),(R Z2299 u61 61),Z3427⟩,⟨(R Z526 u67 67),Z1518,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z775,Z1730,Z2753,Z4052⟩,⟨Z1035,(R u7 Z1977 7),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4136⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1374 u89 89) u123 123),Z2341,Z3517⟩,⟨Z599,(R u63 Z1543 63),Z2594,Z3827⟩,⟨(R u65 Z830 65),Z1786,Z2807,Z4071⟩,⟨(R u70 Z1095 70),Z2022,(R Z3210 u122 122),Z4158⟩⟩,⟨⟨Z431,Z1391,Z2368,Z3579⟩,⟨(R u6 Z653 6),Z1587,Z2653,Z3877⟩,⟨(R Z924 u3 3),(R Z1846 u108 108),Z2845,Z4091⟩,⟨(R u71 Z1152 71),(R u57 Z2072 57),Z3310,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z469 u66 66),Z1485,(R u63 Z2401 63),Z3654⟩,⟨(R u71 Z717 71),Z1637,Z2691,Z4029⟩,⟨Z965,(R u6 Z1909 6),Z2906,Z4115⟩,⟨Z1207,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3372,Z1207⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z1318 u89 89) u92 92) u122 122),(R u125 Z2316 125),Z3441⟩,⟨(R Z551 u44 44),Z1523,Z2477,Z3762⟩,⟨Z784,(R (R Z1745 u66 66) u114 114),Z2767,(R (R Z4056 u50 50) u114 114)⟩,⟨(R Z1054 u69 69),(R u71 Z1993 71),(R u125 (R u121 Z3137 121) 125),Z4141⟩⟩,⟨⟨(R u1 Z370 1),Z1379,Z2346,Z3524⟩,⟨Z625,(R u63 Z1550 63),(R Z2616 u59 59),Z3833⟩,⟨Z856,(R Z1798 u67 67),(R u63 Z2815 63),Z4075⟩,⟨(R u70 Z1102 70),Z2040,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z1102 70)⟩⟩,⟨⟨Z440,Z1395,Z2374,Z3595⟩,⟨(R u70 Z670 70),(R Z1609 u64 64),Z2657,Z4015⟩,⟨Z929,(R Z1850 u108 108),(R Z2857 u127 127),Z4096⟩,⟨Z1158,(R u57 Z2080 57),Z3318,Z1158⟩⟩,⟨⟨Z484,Z1490,Z2415,Z3710⟩,⟨(R u71 Z726 71),(R u1 Z1659 1),(R Z2696 u114 114),Z4034⟩,⟨Z977,(R u70 Z1935 70),Z2910,Z4119⟩,⟨(R u57 Z1223 57),(R (R Z2193 u44 44) u59 59),Z3378,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1344 u59 59),Z2330,Z3469⟩,⟨Z555,Z1529,Z2485,Z3789⟩,⟨(R Z790 u72 72),Z1773,Z2782,Z4063⟩,⟨(R u6 Z1063 6),(R u71 Z2000 71),(R u125 (R u121 Z3150 121) 125),(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z386 1),Z1383,Z2357,Z3568⟩,⟨(R u6 Z638 6),Z1562,Z2639,Z3854⟩,⟨Z876,(R Z1820 u44 44),(R u63 Z2823 63),Z4081⟩,⟨(R u7 Z1124 7),Z2051,Z3302,(R u7 Z1124 7)⟩⟩,⟨⟨Z451,Z1440,Z2383,Z3614⟩,⟨(R u70 Z677 70),Z1616,Z2667,Z4020⟩,⟨Z937,Z1866,(R Z2881 u64 64),Z4100⟩,⟨Z1178,Z2124,Z3323,Z1178⟩⟩,⟨⟨Z504,Z1497,(R Z2431 u127 127),Z3718⟩,⟨Z735,(R (R Z1687 u105 105) u113 113),Z2706,Z4040⟩,⟨(R Z998 u92 92),(R u70 Z1946 70),Z3052,(R (R Z4125 u50 50) u114 114)⟩,⟨(R u57 Z1232 57),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3385,(R u57 Z1232 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
