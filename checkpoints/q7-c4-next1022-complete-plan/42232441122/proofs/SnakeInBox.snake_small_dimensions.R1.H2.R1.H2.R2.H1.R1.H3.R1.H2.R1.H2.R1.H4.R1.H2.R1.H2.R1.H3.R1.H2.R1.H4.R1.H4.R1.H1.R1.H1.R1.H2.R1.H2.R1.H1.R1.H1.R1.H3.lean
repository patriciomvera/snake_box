import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (lf 62126769446953) (lf 7315628109) (lf 69826572574823)) (node (node (lf 84122774184073) (lf 123157785346106) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 119311307415701) (lf 25233924152)) (node (lf 1318945) (lf 864795044384964764) (lf 53332555767837) (lf 3178761)) (node (lf 128104984289445) (lf 117111747322053) (lf 1925347) (lf 3506497))) (node (node (node (lf 1679533) (lf 3342715) (lf 1679533) (lf 1679533)) (lf 1482931) (lf 6375989323) (lf 132507192058063)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 999917878962176150) (lf 1040443)) (node (lf 1008911880453062808) (lf 106115691405471) (lf 53332690001951) (lf 3522835)) (node (lf 15772000427) (lf 127007486189767) (lf 1044962122311188646) (lf 3162443))) (node (node (node (lf 29139004497941) (lf 102265856147496) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 53331750412361) (lf 9372022478413690945710)) (node (node (lf 4093878293) (lf 126458199326806) (lf 4093878293) (lf 4093878293)) (lf 4228358203) (lf 123709622493337) (lf 140754602934462)) (node (lf 1315079681447624741) (lf 1581121) (lf 140202699612375) (lf 3309863)) (node (lf 12684992683) (lf 114912455614601) (lf 1117020816129196200) (lf 3490135))) (node (node (node (lf 47832446984211) (lf 128654940913716) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 1080978823360118984) (lf 132507057856721)) (node (node (lf 6375612447) (lf 131957099724906) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 121510733439179) (lf 1157564758318907584)) (node (lf 127005338443943) (lf 7121298999747529801888) (lf 1585320401323032608) (lf 3522869)) (node (lf 7449600047) (lf 1663051) (lf 62129722712141) (lf 3457381)))) (node (node (node (node (lf 145138219417609) (lf 3482023) (lf 145138219417609) (lf 145138219417609)) (lf 106114751783081) (lf 15906480331) (lf 69826572574767)) (node (node (lf 119307280507017) (lf 136351925076026) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 990910679573217428) (lf 25233924152)) (node (lf 53330676293661) (lf 35738356244511) (lf 123709890977997) (lf 3195149)) (node (lf 6789194545579406164104) (lf 14228750533) (lf 23891312676) (lf 3490115))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 14027448523) (lf 140203773485287)) (node (node (lf 50029859659795) (lf 131954818023496) (lf 50029859659795) (lf 50029859659795)) (lf 101716973658265) (lf 123709622509781) (lf 1702429935492874298)) (node (lf 1859749) (lf 140200686117047) (lf 69825364418639) (lf 3490073)) (node (lf 129205167055019) (lf 126457663258823) (lf 132506789404873) (lf 3211601))) (node (node (node (lf 99516339658901) (lf 126455112319016) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103861798) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 10537361557) (lf 1753174) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 136904298930377) (lf 141304358969585)) (node (lf 99517413531813) (lf 11806208975238779568160) (lf 140202699579599) (lf 3457321)) (node (lf 15906250925) (lf 119311039013061) (lf 13355938164705535279146) (lf 3211615))) (node (node (node (lf 118209782161559) (lf 139650057355316) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813353) (lf 14430150867) (lf 9445818464107210014928)) (node (node (lf 6375858207) (lf 136355548954736) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 122610245001371) (lf 3195139)) (node (lf 127005875364007) (lf 9445602263833815416992) (lf 141302345474265) (lf 3473719)) (node (lf 11745452199) (lf 120410416455883) (lf 7584194605) (lf 3408231)))) (node (node (node (node (lf 11275534473) (lf 3424633) (lf 11275534473) (lf 11275534473)) (lf 132503030833321) (lf 14832738501) (lf 69826438291535)) (node (node (lf 119307280490633) (lf 117660629778496) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 1761367) (lf 136904835801273)) (node (lf 123705863954585) (lf 69823350956087) (lf 1008927827197264028) (lf 3326221)) (node (lf 8560118009301034123400) (lf 56630151028807) (lf 196819964190758) (lf 3211591))) (node (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 1387139475112755220) (lf 13893198023) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 123709622509769) (lf 8523604031)) (node (lf 1466539) (lf 105015911309471) (lf 123710025195735) (lf 3277083)) (node (lf 3288703013) (lf 44535120453701) (lf 128108608430249) (lf 3424597))) (node (node (node (lf 98966516727957) (lf 139649252048936) (lf 98966516727957) (lf 98966516727957)) (lf 1396149973036613654) (lf 123709085573321) (lf 132507192107241)) (node (node (lf 12684894365) (lf 131956428636256) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 8265118743802991411352) (lf 141304358904001)) (node (lf 56628003282983) (lf 106115691389105) (lf 1843297) (lf 3309867)) (node (lf 8707709976289488486564) (lf 128106595131529) (lf 131407411765419) (lf 3408225))) (node (node (node (lf 117659959230615) (lf 123157516910646) (lf 117659959230615) (lf 117659959230615)) (lf 35737953558553) (lf 51132995510293) (lf 9445818464106941382832)) (node (node (lf 14966595743) (lf 2080894) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 999920078253801626) (lf 3326211)) (node (lf 10920724719606218145828) (lf 1613893) (lf 9445746397716005191888) (lf 3178813)) (node (lf 16040452263) (lf 119860593524939) (lf 131957302051020) (lf 3539303)))) (node (node (node (node (lf 630829) (lf 3539321) (lf 630829) (lf 630829)) (lf 1080961229026328744) (lf 1695823) (lf 140203907735787)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 188022327394326) (lf 136904768684216)) (node (lf 864779649745649816) (lf 69823216672815) (lf 53332690034767) (lf 3260687)) (node (lf 11745468587) (lf 56630687883331) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 46730922074131) (lf 136349643374616) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447589) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 119311441666201) (lf 141304358756543)) (node (lf 29140078370853) (lf 140200551833775) (lf 140202833862871) (lf 3227941)) (node (lf 7315234853) (lf 128106595147973) (lf 136904835670185) (lf 3359063))) (node (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841239) (lf 132505178579145) (lf 141303419363537)) (node (node (lf 14832607389) (lf 131956831289446) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 1794139) (lf 141303956119745)) (node (lf 11745435815) (lf 141300197744801) (lf 1585320401457348688) (lf 3391797)) (node (lf 7449485359) (lf 8560226109437932765320) (lf 1062978719843958954) (lf 3514795))) (node (node (node (lf 10330428896601853558792) (lf 1490998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136281) (lf 1531274456545656852) (lf 1728691)) (node (lf 12819095703) (lf 864795044787683500) (lf 53332555817045) (lf 3482023)) (node (lf 101716705222823) (lf 5167980613) (lf 9445746397715736690848) (lf 3375425)) (node (lf 62126769446959) (lf 5436448837) (lf 1957999) (lf 3309933))))) (node (node (node (node (node (lf 17314627602) (lf 3408241) (lf 17314627602) (lf 17314627602)) (lf 11215908654132681343016) (lf 14027432139) (lf 62129856897103)) (node (node (lf 101715094462613) (lf 126456320278586) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 121510330671253) (lf 25233924152)) (node (lf 53328528793625) (lf 1564735) (lf 12839366271999406604316) (lf 3211529)) (node (lf 128105521160357) (lf 116561924391109) (lf 7315431461) (lf 3522881))) (node (node (node (lf 13691617436) (lf 3416479) (lf 13691617436) (lf 13691617436)) (lf 12550856883) (lf 6375989319) (lf 132507192058031)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 972895731106496662) (lf 876635)) (node (lf 1368229) (lf 140200686117051) (lf 69825498701903) (lf 3375385)) (node (lf 129205167038635) (lf 127008023060679) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 62128917192783) (lf 1974385)) (node (node (lf 6241361941) (lf 128657222615126) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 136903762026697) (lf 1153061708313116862)) (node (lf 11611218085) (lf 35738356260913) (lf 122610245099679) (lf 3375401)) (node (lf 15906218155) (lf 128107668906183) (lf 1117024664621220008) (lf 3539287))) (node (node (node (lf 47832447049751) (lf 131953475846196) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 1080987069898670284) (lf 141303419347121)) (node (node (lf 2080595991) (lf 136355146301546) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 121510733439131) (lf 1157561459784024256)) (node (lf 12282355879) (lf 9445602264933595545776) (lf 123710025179345) (lf 3359031)) (node (lf 11879702699) (lf 58829040083011) (lf 7315742797) (lf 3506533)))) (node (node (node (node (lf 145140366901257) (lf 3252619) (lf 145140366901257) (lf 145140366901257)) (lf 132503030849705) (lf 14027432133) (lf 69826438324327)) (node (node (lf 119309428007063) (lf 1523770) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023577) (lf 972894631594852500) (lf 141303956185305)) (node (lf 53330676293657) (lf 69823350956091) (lf 123709890977949) (lf 3244301)) (node (lf 8560118009301034123428) (lf 116561924391109) (lf 1892455) (lf 3178821))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 33538661720085) (lf 14027448519) (lf 131407411994831)) (node (node (lf 10404368998033204142098) (lf 136352864600136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 119311441764553) (lf 2089087)) (node (lf 1400999) (lf 140200686117039) (lf 69825364418591) (lf 3522841)) (node (lf 15772115115) (lf 126458200129735) (lf 132506789404841) (lf 3342673))) (node (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103861782) (lf 62128917192777) (lf 1657386792662171696)) (node (node (lf 12684861595) (lf 1785946) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 123709622395033) (lf 141304358969569)) (node (lf 98967590600869) (lf 11806208975238511067168) (lf 140202699579551) (lf 3522857)) (node (lf 12684992677) (lf 128107132035269) (lf 131407546245323) (lf 3318163))) (node (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 1966192) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 120410684874907) (lf 3219847)) (node (lf 1035927981531660455) (lf 4765294659) (lf 123709890961569) (lf 3506487)) (node (lf 12819226795) (lf 129206509478091) (lf 13429734148749316948012) (lf 3424615)))) (node (node (node (node (lf 13423018121) (lf 3449251) (lf 13423018121) (lf 13423018121)) (lf 132504104607917) (lf 15906480325) (lf 69826438291503)) (node (node (lf 119309428007061) (lf 123158187999296) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 52232641372183) (lf 140754200363224)) (node (lf 123708011454623) (lf 69823350956079) (lf 1008927826794610844) (lf 3162383)) (node (lf 8560118009301034107016) (lf 56630687899719) (lf 196819494158374) (lf 3227975))) (node (node (node (lf 1234000593027235859) (lf 102264782405656) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674136010772) (lf 14966972619) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 126458065109076) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 136904298930391) (lf 1720444884026638398)) (node (lf 1859755) (lf 140200551866551) (lf 123710025195727) (lf 3277089)) (node (lf 4094042157) (lf 1477224663142154308) (lf 136905372803273) (lf 3473749))) (node (node (node (lf 116558702772373) (lf 100067638165556) (lf 116558702772373) (lf 116558702772373)) (lf 105015777091763) (lf 132505178595529) (lf 141303419363561)) (node (node (lf 14832378013) (lf 136354475212896) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 9150593986187843240088) (lf 141304358772929)) (node (lf 56628540153895) (lf 106115691389089) (lf 53332690051153) (lf 3211569)) (node (lf 1433647) (lf 128107668971721) (lf 1071986469458690250) (lf 3440993))) (node (node (node (lf 117659959279767) (lf 128655075131446) (lf 117659959279767) (lf 117659959279767)) (lf 66524816023607) (lf 186923151433796) (lf 9445818463007429755056)) (node (lf 10671579287) (lf 103916399665309) (lf 990912328639266970) (lf 3350935)) (node (lf 10920724715757726105608) (lf 4899512387) (lf 8302034753247350751392) (lf 3277117)) (node (lf 16040583343) (lf 128656686547147) (lf 131957302050988) (lf 3391851)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564880040) (lf 5436465223) (lf 132507192090831)) (node (node (lf 7969822190145161576596) (lf 136352327729216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 1540282755446259734) (lf 1153058409375531192)) (node (lf 1008894837821505688) (lf 96114251522628260181950494) (lf 53332690034719) (lf 3293455)) (node (lf 102816082665643) (lf 56630687948871) (lf 131407143297191) (lf 3424585))) (node (node (node (lf 29139004465171) (lf 1245208) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 2214830101) (lf 1736788) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594008) (lf 136903762043033) (lf 140203773386943)) (node (lf 3020234789) (lf 140200551833759) (lf 140202833862863) (lf 3326245)) (node (lf 7315365933) (lf 110514274869385) (lf 1117024664621465800) (lf 3408215))) (node (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530086) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 6376104027) (lf 141303419248833)) (node (lf 12282306727) (lf 106115557171361) (lf 1585320401457348640) (lf 3424565)) (node (lf 3154468903) (lf 8560262138234951729288) (lf 1071985919098699946) (lf 3375461))) (node (node (node (lf 10330428900450345598984) (lf 105565599039546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542185) (lf 1531274456545656852) (lf 15168323762)) (node (lf 14966579351) (lf 864795044787683484) (lf 53332555817037) (lf 3514795)) (node (lf 128105521160359) (lf 5704851525) (lf 9445746396616225063072) (lf 3408193)) (node (lf 35737416605737) (lf 6241787981) (lf 62129856929895) (lf 3342701))))) (node (node (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 13758980293) (lf 62129856897071)) (node (node (lf 119307280507029) (lf 128655343566906) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 990910679573217476) (lf 25233924152)) (node (lf 53330676293663) (lf 35738356244535) (lf 12839352759550854397980) (lf 3227913)) (node (lf 101716705222793) (lf 13691846853) (lf 23891640388) (lf 3547567))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 1499315) (lf 7449731143) (lf 140203907735759)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 999917878962077846) (lf 876603)) (node (lf 1400997) (lf 106115691372719) (lf 69825498701855) (lf 3424537)) (node (lf 12550791339) (lf 127008023109831) (lf 1071983720075411622) (lf 3342667))) (node (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 6241624093) (lf 131955757547606) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 119311307448473) (lf 1153061708313116862)) (node (lf 12148088997) (lf 35738356162593) (lf 140202699612367) (lf 3408169)) (node (lf 11879686309) (lf 119310502125705) (lf 1925227) (lf 3277149))) (node (node (node (lf 100615985504407) (lf 136351522422836) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 1080987069898670280) (lf 141303419314385)) (node (node (lf 4228112407) (lf 1917034) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 121510733373595) (lf 3162371)) (node (lf 15503581351) (lf 9445602264933595480224) (lf 123710025113761) (lf 3408183)) (node (lf 12819243183) (lf 12175256455500821782594) (lf 7315742765) (lf 3539301)))) (node (node (node (node (lf 145140367032329) (lf 3375481) (lf 145140367032329) (lf 145140367032329)) (lf 132504104607919) (lf 14832771277) (lf 61030076833871)) (node (node (lf 119307817394325) (lf 109964048269376) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 990909030104334484) (lf 141303956185273)) (node (lf 10625612834976808796184) (lf 35738356211759) (lf 121510733455565) (lf 3260685)) (node (lf 8560081976655523119240) (lf 1630279) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 13825851550) (lf 92369177608216) (lf 13825851550) (lf 13825851550)) (lf 1387141674337476644) (lf 14966989007) (lf 131407411994799)) (node (node (lf 10404369013426501156891) (lf 1638472) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 136903762043093) (lf 8523735135)) (node (lf 1466535) (lf 140200686117023) (lf 105785658228184424664121374) (lf 3162395)) (node (lf 1417261) (lf 126458200178887) (lf 136904835915977) (lf 3375445))) (node (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501730326) (lf 12396644407632502292552) (lf 1657386792661942320)) (node (node (lf 14832345243) (lf 126458870415456) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 136904298930329) (lf 141304358969537)) (node (lf 1368103) (lf 11806208974138999439392) (lf 8265145767599913156766) (lf 3162411)) (node (lf 15906218149) (lf 114912455598217) (lf 130307900137643) (lf 3342687))) (node (node (node (lf 100066162573463) (lf 105565330604086) (lf 100066162573463) (lf 100066162573463)) (lf 66524279136309) (lf 14698602707) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 139654083887216) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 999920078253867210) (lf 3227907)) (node (lf 1384489) (lf 5033730115) (lf 123709622460577) (lf 3522871)) (node (lf 16040452267) (lf 129207314784459) (lf 132507057873101) (lf 3457383)))) (node (node (node (node (lf 13423149193) (lf 3473785) (lf 13423149193) (lf 13423149193)) (lf 132504104607913) (lf 15906611405) (lf 110621361578709332567638062)) (node (node (lf 101715631349897) (lf 126456722931776) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297269) (lf 188022797295686) (lf 140754200363192)) (node (lf 123708011454621) (lf 69823350956063) (lf 1826911) (lf 3211535)) (node (lf 1400875) (lf 47834057990211) (lf 131407277777123) (lf 3342663))) (node (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 16040714443) (lf 140203773452463)) (node (node (lf 102265185861787) (lf 128657088397396) (lf 102265185861787) (lf 102265185861787)) (lf 136901614182553) (lf 123709622509721) (lf 141304358887647)) (node (lf 1017911383730471076) (lf 140200551866543) (lf 140202833862875) (lf 3178789)) (node (lf 7315267629) (lf 1477224663142154248) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 116560313417877) (lf 102266661453876) (lf 116560313417877) (lf 116560313417877)) (lf 105015777091751) (lf 132506252353743) (lf 132507192074449)) (node (node (lf 12684861589) (lf 1835104) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 9150593986187843141784) (lf 141303956250849)) (node (lf 56628540203047) (lf 141300197744825) (lf 53332690051105) (lf 3309873)) (node (lf 3288719399) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 3473761))) (node (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 186923151433748) (lf 1859795)) (node (lf 12819095707) (lf 106115557138605) (lf 999919527894007962) (lf 3416479)) (node (lf 10920724719606218145800) (lf 46734412128323) (lf 9445746397716005191840) (lf 3309887)) (node (lf 8781505959783715651750) (lf 1679437) (lf 130307833036972) (lf 3441003)))) (node (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 12282405043) (lf 6376005711) (lf 132507192090799)) (node (node (lf 7969822186296669536392) (lf 1572928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 999917878962176198) (lf 1040491)) (node (lf 1008911880453079196) (lf 106115691405495) (lf 53332690001999) (lf 3326223)) (node (lf 129204361732267) (lf 12027664488512367419458) (lf 1071984270166999238) (lf 3457353))) (node (node (node (lf 46731190509587) (lf 98967321215016) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 4093911069) (lf 139652204838996) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 123709622493385) (lf 140754603065566)) (node (lf 3557105701) (lf 7084410014100092207262) (lf 140202833862815) (lf 3162407)) (node (lf 11879686315) (lf 119311039013063) (lf 1117024664621465768) (lf 3424599))) (node (node (node (lf 30238650327059) (lf 123157382692916) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552530070) (lf 132506252353737) (lf 132507191877809)) (node (node (lf 1302559) (lf 1884262) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 122610379350219) (lf 1157564758855909568)) (node (lf 15503532199) (lf 141300197728441) (lf 12986944728738600452128) (lf 3473717)) (node (lf 4228243495) (lf 8560262142083443769480) (lf 1941613) (lf 3391845))) (node (node (node (lf 10330428900450345582600) (lf 109963645616186) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953542169) (lf 121510599237829) (lf 2039929)) (node (lf 14966841503) (lf 864795044787617948) (lf 53332555816989) (lf 3547567)) (node (lf 128104447402121) (lf 5704884293) (lf 15772475619) (lf 3440961)) (node (lf 62125695672361) (lf 6241755205) (lf 69826572574827) (lf 3285391))))) (node (node (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849709) (lf 14832738507) (lf 69826572574799)) (node (node (lf 101715631349911) (lf 131953878499386) (lf 101715631349911) (lf 101715631349911)) (lf 35737953443865) (lf 8117540287063797563540) (lf 25233924152)) (node (lf 53328528777241) (lf 35738356244527) (lf 123709890978005) (lf 3178765)) (node (lf 128105521225897) (lf 14228717765) (lf 23891640356) (lf 3457347))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 7449862223) (lf 140203907735727)) (node (node (lf 32437673615379) (lf 128656283091016) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184565) (lf 999917328870719638) (lf 745531)) (node (lf 1466533) (lf 106115691372703) (lf 52232909938719) (lf 3473689)) (node (lf 15772016811) (lf 117661570236615) (lf 136905372803303) (lf 3178833))) (node (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 10805813403) (lf 136353804124246) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 136903762026649) (lf 140203706269886)) (node (lf 12148121765) (lf 11806208975238779568176) (lf 140202699612319) (lf 3424553)) (node (lf 12685025453) (lf 128106595147913) (lf 7449976939) (lf 3342685))) (node (node (node (lf 118208171548823) (lf 1474612) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558581) (lf 1080987069898653896) (lf 141303419314353)) (node (node (lf 6375596055) (lf 139653681234026) (lf 6375596055) (lf 6375596055)) (lf 11658630518499585654812) (lf 122610245066907) (lf 3187075)) (node (lf 15503646887) (lf 9445602264933327044768) (lf 123709890961617) (lf 3424567)) (node (lf 16040468655) (lf 12175328519692063703115) (lf 7584194637) (lf 3359079)))) (node (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766697) (lf 15906513101) (lf 61030076833839)) (node (node (lf 101715094446217) (lf 116561118134336) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 990910679573102740) (lf 141303956054201)) (node (lf 10625756950164884652056) (lf 35738356211743) (lf 121510733455517) (lf 3293453)) (node (lf 8560118005452542083208) (lf 47833655337027) (lf 196819964190790) (lf 3162439))) (node (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 1387141674337476628) (lf 16040730831) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 117661971955796) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 119311441764505) (lf 8523735103)) (node (lf 1859751) (lf 105015911309487) (lf 105785658223678075989245982) (lf 3195163)) (node (lf 3288703019) (lf 1646665) (lf 136904835915945) (lf 3391829))) (node (node (node (lf 117110136348821) (lf 1376296) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 12396716465226540220488) (lf 1657386792527724592)) (node (node (lf 10805813397) (lf 128657893703776) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 136903761928345) (lf 141304358904033)) (node (lf 30239724216359) (lf 141300197744829) (lf 9371954918370892693662) (lf 3195179)) (node (lf 15906349229) (lf 128107668906181) (lf 131407411962059) (lf 3375457))) (node (node (node (lf 117658348617879) (lf 116560447045686) (lf 117658348617879) (lf 117658348617879)) (lf 35737953558569) (lf 1744981) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 2031736) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 999920078253867162) (lf 3260675)) (node (lf 26940786663461) (lf 1450199766641705027) (lf 141302345375905) (lf 3391803)) (node (lf 12819226791) (lf 129207314800843) (lf 132507057873069) (lf 3506535)))) (node (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 864788446912544936) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 188022797295638) (lf 140754200232120)) (node (lf 123708011454617) (lf 34638576148511) (lf 53332690034775) (lf 3244303)) (node (lf 1342104577880981547) (lf 56630151012419) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740181) (lf 14966972615) (lf 9372026984762366017742)) (node (node (lf 119857371906203) (lf 131955623329876) (lf 119857371906203) (lf 119857371906203)) (lf 7084382990303170461848) (lf 136903762043081) (lf 141304358887615)) (node (lf 1351717) (lf 140200551866527) (lf 123710025195679) (lf 3195173)) (node (lf 4094009381) (lf 1477224663142137864) (lf 132506789159081) (lf 3539285))) (node (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 123709085556937) (lf 132507192074417)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 9150593986187708924056) (lf 141303956250817)) (node (lf 1324087980348211239) (lf 106115691323553) (lf 53332555735073) (lf 3375413)) (node (lf 4228259887) (lf 7969930299079227113608) (lf 1071986469458493610) (lf 3490145))) (node (node (node (lf 10330428900450345598996) (lf 136351656640566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136297) (lf 186922681532436) (lf 1859763)) (node (lf 14966579355) (lf 106115557138589) (lf 1810525) (lf 3449251)) (node (lf 10920724719606218129416) (lf 5704818755) (lf 9445746397716005126304) (lf 3350935)) (node (lf 1450033) (lf 5167996997) (lf 131957301805228) (lf 3178861)))) (node (node (node (node (lf 1679517) (lf 3309947) (lf 1679517) (lf 1679517)) (lf 12550840499) (lf 5302214727) (lf 140203907735783)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 8191327264458147414166) (lf 1040475)) (node (lf 1008911880453079192) (lf 106115691405487) (lf 69825498701911) (lf 3358995)) (node (lf 12550774955) (lf 118211393167559) (lf 1071984270166999206) (lf 3490121))) (node (node (node (lf 46732801122323) (lf 100066832859176) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 6241394717) (lf 123159664394326) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 136904298930389) (lf 140754603065534)) (node (lf 3557138469) (lf 9371810785588483047582) (lf 122610245099727) (lf 3211559)) (node (lf 11611234469) (lf 128107132035271) (lf 1080992019110232232) (lf 3473751))) (node (node (node (lf 47830836371475) (lf 126455917625396) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 1008921229322191048) (lf 141303419347177)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 122610379350171) (lf 1157564758855778496)) (node (lf 100617059377319) (lf 141300197728433) (lf 1585320401457250336) (lf 3506485)) (node (lf 7449468967) (lf 8560262142083443753096) (lf 7584194667) (lf 3424613))) (node (node (node (lf 88520954929301) (lf 117660227125306) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 121510599237781) (lf 3080313)) (node (lf 8191210140627843104918) (lf 851282596235411612) (lf 53332555767885) (lf 3383707)) (node (lf 101716705222821) (lf 11953868503918762827842) (lf 1892579) (lf 3473729)) (node (lf 62126769446957) (lf 7315497029) (lf 62129856929871) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce136827310ad 0x23cc436827f10a5 0x23de132823d11eb 0x21b247cc289107d) (w 0x9cc34348fb84fe 0x23f6026848a8d0f 0x1c5247fc7150049 0xc01286e9103a)) (q (w 0x1272481c1551203 0xbac16949058746 0x15142764907843e 0x1f9c2c7490987de) (w 0x243640d87a69217 0x243e37f880d0cfd 0x243438949118f72 0x177409b8586921b))) (q (q (w 0x245641387629227 0x1a141248917901a 0x246e40d87069233 0xc48ec01b0dca) (w 0xa490c047123f 0x1b9c01f86e58dca 0x24962fd85909247 0x6c375c6eb0e11)) (q (w 0xb238ac7150e13 0x24a631889278c5e 0x24ae0a681370269 0x8a496c1ef0269) (w 0x17542ed81cf0812 0xc09f891c925f 0x242e37f890a923b 0x11d2498c6ff0f59)))) (q (q (q (w 0x15f433d4933807e 0x1bd43ac822e926b 0x24e62a2802c926f 0x24c43dc493b8a8e) (w 0x11424b84751263 0x54c124493d80b6 0x25061bd8472927f 0x1f824a1c05b0495)) (q (w 0x152c36349458df2 0x20243f64947866e 0x240a4a5c7691293 0x203a4a6c06300c2) (w 0x25463ee894f9046 0xb24a9c57f0cf5 0x255e19b8955866a 0x13ba4acc19b05a9))) (q (q (w 0x1d0a4adc6790592 0x25760b887e7104e 0x8040a9813d0b22 0x1024279495f84ce) (w 0x258e0d282d892c3 0x259620481c30045 0xb24b3c6c90d79 0x185c2ed496983e6)) (q (w 0x5742d785a092d7 0x25be0d585da92db 0x25c631a84390059 0x12824b9c43912d1) (w 0x16224bac469095a 0x209c3f3497786f6 0x8c42c9875712f3 0x97a4bdc26902a6))))) (q (q (q (q (w 0x1d624bec21d052a 0x25fe342894f929e 0x260623484ab0945 0x1c5c3c9c80b0f25) (w 0x1ef440988289307 0x1254213858e930b 0x1bec3cf49878736 0x26263ee85888f3f)) (q (w 0x1a224c5c29b0d2d 0xa6c34a498d901a 0x203c37a8988931f 0x26462a084a69313) (w 0x264e40888131009 0x26562c789791019 0x1d724cbc8271049 0x266e2c48999928a))) (q (q (w 0x1eba4cec2ab0d31 0x26863cc899f9046 0x1ed44d1c7d90ebd 0x20243d949a58462) (w 0x269e23b87e18fc2 0x1a0a37dc6fb0f69 0x1ebc37a89a9901e 0x1d8637e87609357)) (q (w 0x8b24d6c50709dd 0x11ac4d649af92fe 0x26c62a184a6935b 0x1afa4d9c9150ead) (w 0xfbc27a49b58c3e 0x1be43a449b78a7e 0x87414a825c8df3 0x20544a485908e93)))) (q (q (q (w 0x189422a866e9373 0x26f6111825c9377 0xb2397c81d0e5d 0x16e44ce49bf8a92) (w 0x2044409877c9383 0x1cb640d872c9387 0x1de24e2c6f71021 0x1a4a4e3c763104e)) (q (w 0x1f6439449c98b66 0x92448a87428e53 0x273641187dc9397 0x1d624e7c5310941) (w 0xa9c34b49d19046 0x1dc63b882e693a7 0x1a5a4eac9d10ef5 0xe342c749d7852a))) (q (q (w 0x276e2d3869293b3 0x158437bc6f70fa5 0x7bc01649dd8f62 0x2096487882493bf) (w 0x1af21d1c3a30b39 0x278e2a489e18c66 0x2796111833305a5 0x16424dec31d1379)) (q (w 0x18042c749e78c02 0x27ae29186b293d3 0x1d1a4f6c9a712ed 0x1bf43a547479026) (w 0x1bfc3f385928e97 0xa5434c498d931a 0x155e2ab83b693df 0x27c63d788230fa1)))))) (q (q (q (q (q (w 0x1a5a4eec9dd08f5 0x11b44e749f384ca 0x1f9c4138796939f 0x94379871c93eb) (w 0xd8238ec7cd0de7 0x8f21b0c2a3042a 0x19ea4fbc21f05d6 0xe4c2c749f98b02)) (q (w 0x27f64bc87da93f7 0x1ef24ffc8270f71 0x261424a47bd9026 0x28064118744930b) (w 0x1a62501c61912cd 0xab434a4a058976 0x28261568696940f 0x1e72505c99f101d))) (q (q (w 0x203c33f479d9012 0x283623b87af0dea 0x1a0a507c9510cfd 0x16a42cf4a1184fe) (w 0x1d6650087589427 0x1b02500c3a10b39 0x114c3384a158652 0x189c3624a178c4a)) (q (w 0x1c03e46c58656 0x188c3384a198502 0x287620883889437 0x96a1c1c4110705) (w 0x5942cf4a1f852e 0x13ba311c6231443 0x95c1204a2388d6 0x7417c42578246)))) (q (q (q (w 0x10141c442f985f6 0x1e8640d87a085f7 0x26da4ccc9990b0d 0x1f8423949b788da) (w 0x8ba3f0c37b0b0a 0xe4c24a4a25808a 0x1b9637386e4944f 0x1612373c9a70b09)) (q (w 0xdec2c24a29941e 0x28b602284749457 0x25da517c2850d05 0x1c1c00d4a31827a) (w 0x28ce2ef8a2a8e0f 0x28d613f82dd0459 0x28de2fc814d0b21 0x1f9a51cc2dd0691))) (q (q (w 0x11423b490f921e 0x106020822e9477 0x28f6082830f0695 0x28fe18780630495) (w 0x2906324890b1001 0x1262521c05b0499 0x246c39e4a4580b6 0x1c54012491b8036)) (q (w 0x1ba640e86e88e2b 0x1c8a523c5df0b09 0x1612391c763104e 0x92a3b1c5e306fa) (w 0x245e1828685122e 0x92a524c1530b25 0x293602d8a4b860a 0x193a527c28f06d1))))) (q (q (q (q (w 0x87411e4a518896 0x1bf43c14a53852a 0x1e0e14586848dfb 0x161a52ac3f309e9) (w 0x1a0c40786f50fba 0x295e0b385a48fbb 0x157a52cca0f0b0d 0xaac34a41038206)) (q (w 0x2976507897694b7 0x1d5a52fc5f90d79 0x4a433d4a6193fe 0x2996100864a94c7) (w 0x11424b8a61045d 0x1ee424b4a6180b6 0x16c24b4a678dfe 0x29ae4d5847494d3))) (q (q (w 0x156a536c9ff1019 0x4f41184a6f8216 0x1bfc3e7855a94e3 0x16c08584970f72) (w 0x1ee61c683d68dff 0x2042539c20102e9 0x1a0c2ad86f78dee 0x11ca408c28b0216)) (q (w 0xe4c1bd84951262 0x1f043ec876a9263 0x11e601a847894eb 0x29aa53bc57d0ba5) (w 0x204c3f54a79808a 0x1d9a53dc8290fd7 0x112c2ac47679026 0x29fe0a9859094fb)))) (q (q (q (w 0x1a62540c0450461 0x1bdc33f4a83896e 0x260c01246f794fa 0x2a162ee85849307) (w 0x1bd637a87af1281 0x161a3d7ca7d0fa2 0xdc42454a87827a 0xae402682bc9513)) (q (w 0x2a362fc86be9517 0x1afa544c0351511 0x16044b74a8f8606 0x2a462fd858e92df) (w 0xb4a549c13d0459 0x209c4004a95843e 0x1f3e4ff87ce9003 0x161a54bca630481))) (q (q (w 0x89c33d4a998bbe 0x2a7611382d09537 0x163a3ebc7d90fad 0x12543df88090fda) (w 0xd9a54fc3930fdb 0x265433f4aa18d22 0x2a8e1c98498932b 0x92238bc7170049)) (q (w 0x203a552c24b129a 0x11ca37ac67f0dea 0x268c11749ab9356 0x11a424e47b58f6a) (w 0x19fc50584729347 0xe4c22583b29417 0x201e4048806954f 0xeb41ee477f8efe))))))) (q (q (q (q (q (q (w 0x2aae4a487be9553 0x2ab6225837b0765 0x2abe2bf82250cf5 0x92a558c6290d79) (w 0x1e143b64ab384e6 0x1e6e409879a8edb 0x1a5a55ac2b70d31 0x204c3924ab78d9a)) (q (w 0x1f7e40987de8e4b 0x1ec255cc2230cf5 0x88c13147b19026 0x2af6270867a9577) (w 0x11ca55fc2010c9d 0x26861bd83b31342 0x8b2560c44b0726 0x1b8a561c13905c6))) (q (q (w 0x2b1636386bd0646 0x1612563c1ab0ba9 0xe4c4fec58f13fa 0x1c4e40d87129593) (w 0x1b02565c3f309e1 0x1222566c33b0a96 0x1b02567c469095a 0x12dc4e44ad18676)) (q (w 0x82c313867095a7 0x189c19a86be95ab 0x2184352885495af 0xec61d8855895b3) (w 0x92252dc5b514b5 0x2b761378adb860a 0x97256fc40f08bd 0x14a570c32700ca)))) (q (q (q (w 0x2b8e120823d01aa 0x96a572c6c90d25 0x12521a7c35d069e 0x2b9e28e855f0836) (w 0xe4c33f8a6d0935 0x3e407e897495d3 0x1e3e40d878e95d7 0x17ca576c1ab05b1)) (q (w 0x1c022f8c5f10042 0x24ba2f9c0250e26 0x2bbe16c82d10196 0x125a533ca671019) (w 0x56c12d4af18a3e 0x2bd62dc869a95e7 0x19243f3c8010fcd 0x2bde21f83d69003))) (q (q (w 0x2be608980b301fd 0x2bee07580c70235 0x19ea57bc38d15ed 0x15043634afd88da) (w 0x2c062dc869895ff 0x92581c1ab05a1 0xe22486c44f121a 0x2c161ee83db0816)) (q (w 0xb42583c5f90d8d 0x133c34c4b09837e 0x3c267809e9617 0x2c3e09582d0961b) (w 0x32402a4b11825a 0x2c562dc8b0a9627 0xb4258bc94d092d 0x7541244b198352))))) (q (q (q (q (w 0x1bac3a94b1b83ae 0xa375c2030036 0x103c33846e98dd2 0x19e4169440f8cd6) (w 0x6c3e5870e963b 0x7840ef82488e1f 0x14e629c86c083c3 0x8a389c7130049)) (q (w 0x1fca58fc5ed0bde 0x204c3ad47f39046 0x204e00780a08eb7 0x1272590c26b1285) (w 0xfbc21e4b2388da 0x2c9e00783dc964b 0xfbc2be862b0ba5 0x19ac21786729653))) (q (q (w 0x10ec21686709657 0x2cbe1f785d2965b 0xc02598c3ef0bb1 0x3642898b338042) (w 0x42c13e8348966b 0x2ce620283f2966f 0x25b259dc2a713ed 0x15f44b5496d8afe)) (q (w 0x188e2bf862292d7 0x2b82362c6d10d89 0xad45864ae18532 0x2cf62fd89fa961b) (w 0x29e212bc22504ad 0x1bb40014a79850a 0x1bbe37780028ddb 0x6a001c6f10005)))) (q (q (q (w 0x1c2c00d46f18e1a 0x6e388801a8e17 0x92386c7190049 0x1c7c01940258e36) (w 0xce39080328e23 0xdba38cc78906dd 0x207c354436f8f0e 0x1aa641086a88e37)) (q (w 0x1f021b7c80906dd 0x1f6438c471f8fb2 0x1c863c2872a8e33 0x1c42019c7850065) (w 0x208c3b74711904e 0x1cf640d873c8e57 0x1cda3a6c81b0e99 0x20743a74737903a))) (q (q (w 0x1dbe40e87a28e9f 0x1ce2382c80b0e09 0x202c37647399016 0x1bbe3fe86ee8ddb) (w 0x1c32378c7fd0de1 0x1f2c012470d8ffa 0x1cee3bb873a804b 0x6a001c7770005)) (q (w 0x4ec2c3401b8eee 0x5d4534800a8eef 0xd1a3c2c26f02a6 0x54c1248787938e) (w 0xd323c4c30504de 0x176a3d1c10b050e 0x2a4a3e0c5d30386 0x16b434c47cb84f6)))))) (q (q (q (q (q (w 0x13741c284848fb3 0x8a3fec46b07da 0x202626e850f0f82 0x202e2e987c10bed) (w 0x167c2d283c30b85 0x202628688089037 0x207624580d70909 0x8f240fc221047d)) (q (w 0x2086110867b0252 0x932411c0fb00e5 0x2a4e24b882794ea 0x174a59fc0fb00dd) (w 0x19ea5a0c6530cbe 0xed25a1c5810442 0x2d25a2c44b000e 0x10dc1d64b4781ee))) (q (q (w 0x2d2e58f85d29693 0x2d360d58b1f0ba9 0x4d25a7c1650b49 0x46a5a8c1ed03e2) (w 0x16c24d4b5381e2 0x1124221871496ab 0x2d660d58aee96af 0x2d6e216843707b9)) (q (w 0x1f2a5aec19d0bad 0x9b441f47cb85ba 0xa0c429483f907a 0x20fe340883f04ee) (w 0x2d7e421828310ad 0x2d7c144827f1079 0x13fc1be847296bf 0x2d8e2f2877696c3)))) (q (q (q (w 0x1a5a5b2c2a10d29 0x8043c44b678566 0x2d9e2638b668f13 0x1a525b4c2a10d2d) (w 0x9ec1a34b6b8b4e 0x110438a4b6d8402 0x238422588a68883 0x2dc6100864c96df)) (q (w 0x9725b9c2010f45 0x8041a34b7580d2 0x13ec222855896ef 0x2de616e822e89f7) (w 0x12825bdc1511201 0x2a241184b7d80d2 0x2a264e689d10b12 0x12b43494b7f827a))) (q (q (w 0x2e0e5af86809703 0x1fee2f5801b0ff5 0x28b25c2c05712e9 0x1f2a5c3c045134a) (w 0x13fc38449b39366 0x12ec34b4b898a02 0x2e3630b859c9717 0x19225c7c4331671)) (q (w 0xeda5c8c5e70892 0x11c1174b93800e 0xd225cbc2e1172b 0x2e6e16e8b99820a) (w 0x2e762c081a10ba9 0x11459b89d5045d 0x2e8625b83de973f 0x11ca5c5c2b31715))))) (q (q (q (q (w 0xfc535437586ea 0x2e241ba86ed1747 0x1c4c38b88ff0e0e 0x2e241be847a974b) (w 0x2e9e38988ff0e0e 0x1a0c407899f1749 0x7640ef8170974b 0x1ed63da847483b3)) (q (w 0xdd25d4c2dd173d 0x1c5c37687071712 0x28625d5c71311fe 0x1c1bd89410aae) (w 0x1bec3ae879d008a 0x28b22abc75f0e52 0x1a8447846fb9712 0x1c1c1ba86e89433))) (q (q (w 0x2e2453580430072 0xe8a1bac71311fe 0xf437443a38b52 0x11cc1be83770e0e) (w 0x1c4c47f8b8914d6 0x2eb6212849494d7 0x1f125d7c22504b9 0xc405547c58de2)) (q (w 0x100c22f403181c6 0x24660a9891881c7 0x1025d8c46d16f9 0x2e2447f404185c2) (w 0x2ece064805085c3 0x16925dac16304b5 0xfec2ad4bb782d2 0x1c343994bb98abe)))) (q (q (q (w 0x13ca086c10d0e1b 0x8944fc473381ee 0x111c2f086489777 0x29f405f855e977b) (w 0xb7459b4a7d8896 0x2efe0238474966f 0x1ccc2764bc18a02 0x2f0e1dc83848e67)) (q (w 0x13ca5e2c5e90c95 0xb745b64bc7968e 0x1f6626787d896db 0x1e5a5d4c27d1751) (w 0x1c340874bc993fe 0x11a42558484821f 0x2f2e01a848c8e1b 0x2f3608480c30ab5))) (q (q (w 0x15821c7c38f0929 0xeca5e7c55901c2 0x1c143854bc99792 0x2f4e202838497a3) (w 0x2df623684b916f9 0x2f56143810b0695 0x2d5c38485e70c9d 0x8945da4bd791fe)) (q (w 0x24162588904976b 0x11825ecc2dd16ed 0x248c383446187da 0x6c3d549238462) (w 0x2f76380800a97b7 0x201c3244bdf8e26 0x2a6609e8a9897c3 0x2f8e23585070911)))))))) (q (q (q (q (q (q (q (w 0x262a512c27d1449 0xfc3764be58db2 0x28bc4a7822e97cf 0x84c337494f808a) (w 0x2fae109836497d3 0x2fb625184370751 0xf6a5f7c68111dd 0x7741264bf1801e)) (q (w 0x3cc0364bf38496 0x152431986c697eb 0x2fe615289f697ef 0x2e325fdc29504b5) (w 0xccc1684b8d8afa 0x2ffe078811897fb 0x92c5f9830f0e25 0x300e4e688029803))) (q (q (w 0x76c0cb4c0594ca 0x19244c9868083b7 0xb4c0e082d89327 0x24de49b8764980f) (w 0x14745aa4c098496 0x302e27c8a2c96ab 0x24061cc839b1201 0x93a606c5b307bd)) (q (w 0x1db40ba807b068a 0x1efc3e186f90e42 0x16c1c98007148a 0x27d41da417582a6) (w 0xd165558592849f 0x27d600f801d0be9 0x161a522c04d047d 0x3c408e4c0f827e)))) (q (q (q (w 0x304607a833c81e3 0x247a609c43309e5 0x4fc023837d06ee 0x1b343604c159266) (w 0x16b41d34c178646 0x306e31486be9833 0x42c51689f10ab5 0x274076811c983b)) (q (w 0x1a2c2b940ed8142 0x8040b84c1f8aee 0x308e15a86969843 0x155e09e85570461) (w 0x274a3c0c79f0f01 0x27143c14c258db2 0x271608583490efa 0x11ea613c13d0fb9))) (q (q (w 0x92223dc2310b06 0x6a42ea4c298622 0x57c19282609857 0x30b629a86c0864b) (w 0x11d2617c4b90941 0x11d2618c0c50182 0x30c41a480bf0176 0xfe41fd84728177)) (q (w 0xd2c05e83469867 0x181e30389ea817b 0x2e6a4a7c285129d 0x79c10c49eb8612) (w 0x30d6257806c9737 0x9dc4dcc9b90d01 0xd7c0c44c3782a6 0x1b4c29e86c086bf))))) (q (q (q (q (w 0x151c3604c39865a 0x30f603184969877 0x15d261fc39b0b1d 0x1db41264c4186a6) (w 0xdb61b683e49887 0xb9c622c6f10ee5 0x311e235848c85cf 0x1a6a536ca6d0931)) (q (w 0x155a624c6d70b66 0x7b416c4557808a 0x313628b8a689897 0x28e2627c5af0d31) (w 0xd2251cc267060a 0x1af24e1c6831386 0xb945ca4c518d9e 0x28fe1338a3e972b))) (q (q (w 0x22629c1f3067d 0xb8c1174c5597a2 0x31662d5859e98af 0x270a62dc6190dc5) (w 0xca4e1c2e50212 0x5842d14c5d807e 0x8b40d8834698bf 0x112c3264c6185c6)) (q (w 0x28aa632c20118c7 0xa4412d4c678bba 0x31ae0ea834698d3 0x31aa48dc91b02ad) (w 0xca435f41dd83ba 0xa640374c6b8da2 0xccc363429984c6 0x1a425a89ce98db)))) (q (q (q (w 0x1b1c32986c098df 0x18bc2a286c698e3 0x13b421d85d298e7 0xfbc30d85d298eb) (w 0x12fc365869698ef 0x31ee085807698f3 0x5c263ec3030d81 0x31420fdc1fb0276)) (q (w 0x149c24b4c518a6a 0x145c24a452780b2 0x269c5184c7f8726 0x3cc03749a786f6) (w 0x15f43168c2a9463 0x32062da869a9857 0x1da4d3c045134d 0xa5c1304c8380b6))) (q (q (w 0x321e09d891e990b 0x38403b4c898b0e 0x164202cc059092e 0x1c220ecc15103b2) (w 0x2dec47f8171036a 0x126421184969917 0x32240ec8c8a8847 0xf9c38c4499990e)) (q (w 0x2472644c9870732 0x156248ec37d06ee 0xc543594c8b8a3e 0x18a42d24c8d8a56) (w 0x9b44d74c8f8afa 0x324e069811a9923 0x2d264ac0cf06c9 0xa2c4e24c978196)))))) (q (q (q (q (q (w 0x32662628098938b 0x205264dc4c500a1 0x104c1c24be197c2 0x32764878b3c8827) (w 0xb5260acc1508e9 0x3264fc0d9019a 0x315c03e86fb0e06 0x125237dc0450216)) (q (w 0x7fc38a4c5786d6 0x328e34881889943 0x98a1c1c3cf0705 0x2182652c6c1167e) (w 0x3540284ca78bf6 0x97c07c806e9953 0x156a655c67904b6 0x322a656c1090a02))) (q (q (w 0x922645c44909fe 0x27c423a4caf84ce 0x288a4f8c047195a 0x291a609c46b1826) (w 0x21e2658c68112a2 0x32ce44e888b15b6 0x18d465ac32b0d7d 0x32e619686c0996f)) (q (w 0x5842cf4cbb8a96 0x117425e8570997b 0x330610f8a44997f 0x330e20a80d90045) (w 0x331623484ad0909 0x172c0e6892d15dd 0x1bcc3ff492d8b02 0x331e0e780228fff)))) (q (q (q (w 0x332617882f30045 0x331a665c21f047a 0x331e120823d01aa 0x14b2666c1ab0bb1) (w 0x78448046b18d62 0x39440a89490b22 0x245412680610492 0xa7c34a4ccf901a)) (q (w 0x1f2a669c5b519a3 0x96a4ccc13d1332 0x2c3e18e828f161e 0x27a66ac04d0911) (w 0xabc04f4cd780e6 0xc6430486b299b3 0x192460185848633 0x2dca304c44b06f6))) (q (q (w 0x2f6c2274cdb8dfa 0x26264c4867e97b7 0x296266ec1b5068d 0x8041a64cdf8bbe) (w 0x1074213864899c3 0x1ac638e86b099c7 0x14b238ec4271759 0xb62296c6f30f9a)) (q (w 0x7e465047cd8256 0x32861508698975b 0x1282630cc610e29 0x1db46144ce5895e) (w 0x9bc0a985910fe2 0x2bf61118afc9853 0x2fea673c2890d01 0xa840374ce9843a))))) (q (q (q (q (w 0x2e4c2c18a5099d7 0x1d1c3cd880702ee 0x112c2af87d30faa 0x1c143810b0402) (w 0x33be10e867a99db 0x33c65b389d300a1 0x284a679c13714b1 0x177c3254a138c3e)) (q (w 0x287e1948a1e99eb 0x167a67bc15d0b3d 0x55c2c94cf98256 0x33f619186be99f7) (w 0x2d56389839b16a9 0x204a67fc21f0cf5 0x204e15484c5009a 0x11ca38dc70f0e35))) (q (q (w 0x11b44c84d01933e 0x340e26284889323 0xba21cbc3970b1d 0x4ac2ea4c45988a) (w 0x2d9e3668b669a0b 0x902621cc430fe1 0x8745714d078552 0xb8630282e09a13)) (q (w 0x342e111833304b5 0x8b2686c4690cf5 0x1c843db4d0f84ce 0x2322689c0771a23) (w 0xb2578c8f115e2 0x10ac1ef4a019402 0x10c41d44d1587b6 0x2ff61118bfc9a2f)))) (q (q (q (w 0x3332192c2970649 0x15fc5a74ccd8b02 0x2b0e13d8ac2969f 0x309a530c26b14c1) (w 0x9bc0ba4c278506 0x18dc015863882eb 0x18e606480228c6f 0x155a68cc5e5181d)) (q (w 0x1ac25045578502 0x34760f8802c9a37 0x64268fc0f912e5 0x24dc4a14d2183ca) (w 0x348e352888a926f 0x232a692c1f30c75 0x2f2451346a38d46 0x2f261c9837b0896))) (q (q (w 0x1afa693c6a71195 0x18bc35e4d298c62 0x34a2696c5491a57 0x27545ec4d2f8672) (w 0x9f463d4bd98f96 0x57c12d4c7b808a 0x34ce03384a09a63 0x13b406684110a25)) (q (w 0x118a69ac2fb09ea 0x144a201c4290806 0x13d427680cd081a 0x6941684d378806) (w 0xeec1e084169a73 0x218c653885e8783 0x1b0468f86bc994f 0x34ee00e85129a3f))))))) (q (q (q (q (q (q (w 0x13d427680cd0169 0x34fe07c833c9a7b 0xfca6a0c13d1081 0xdec5644d43880e) (w 0x4450e8c0c9a8b 0x31242b882b30562 0x1642606c45d0992 0x20f40a98a691556)) (q (w 0xacc1588853105e 0x24b40114d478536 0x1272496c3ed0162 0x2c7c3374d498966) (w 0x85a2b2c565022a 0x426a5c66b037a 0x189435e4185830a 0x111c1bc83b29a9b))) (q (q (w 0x353e0a98140888f 0xb5a6a8c39f0939 0x33c08c4d538162 0x355e07980b49aab) (w 0xca6acc6350d8d 0x1c24374803d014a 0x356e2d7859e8067 0x8c28580af09dd)) (q (w 0x10c41f84d5d87da 0x2cf4555849a9abf 0x1b5c640449b8726 0x147c5134aab8562) (w 0x222a640c7ef0e3e 0x8fa6b0c6a1063a 0x16045a54d6381ae 0x9cc5524d658c32)))) (q (q (q (w 0x174a6b4c3051acf 0x7fc5e24d6b8b02 0x35b603880fe978b 0x23c434fc69f1195) (w 0x35c618886b29adf 0x16426b9c50d09e5 0x2f5a53dc6b314f6 0x164c2c884250c0a)) (q (w 0xb7c3b488071292 0x28f41a380bd0492 0x4dc4e5817097af 0x2f5c445821f047a) (w 0xab41a382db02a6 0x272e1008bd51076 0x122424684bd0709 0x304389877097af))) (q (q (w 0x109407281b30686 0x7640b8822d0462 0x16442c98249049a 0x25e448a874b0ec2) (w 0x4f42c487db0fca 0x14a0d9c26902a6 0x76603684a108d2 0x13b41a1c0cd1aad)) (q (w 0x1d8623684f51322 0x12e40364771886a 0x2f6a6bac49d094e 0x9125edc559179a) (w 0xbf26bbc1cf039a 0x34741314d7981b2 0x7341214d7b8d7e 0x291433c84889afb))))) (q (q (q (q (w 0x34e02680d101a6 0x35fe23484af0915 0x3606287850d0045 0x284c2ce83a113bd) (w 0xe842d14d838c3e 0x161c0dd822c9b0b 0xffc3854d87827e 0x8b411885890182)) (q (w 0x362e0cf82d09b13 0x92266ec1bb19b9 0x10242fb492b9256 0x19d44b785d5039e) (w 0xbbc17680229b1b 0x364633285749b1f 0xb26c9c6350d7d 0x69c0164d958656))) (q (q (w 0x365e0a2823c834f 0x3fa5eac20117a9 0x446088833b00ca 0x366626185b315c9) (w 0x2ffe2bd8bff0ae1 0x366e145827910d9 0x366c41a82731061 0x130c14f86989b37)) (q (w 0x12b44d14d9d8b72 0xd1c4ea822c9b3f 0x282426785be93ab 0x4ac2ed4a07940e) (w 0x2c41f680229b43 0x11ac5118da389da 0x368e6d184ee9b4b 0xbde17b82f50045)))) (q (q (q (w 0x369e333865f03a1 0x369c10d85f103a1 0xa401180b707de 0x18940164da78056) (w 0x36ae56b86bf1b53 0xb9a536ca6d0cfd 0x140427f8c7b027e 0x24f402d8a8114c2)) (q (w 0x4b4093818c9b5b 0x1874105866c9b5f 0x357629b8d5c9b63 0x1af26d9c015013d) (w 0x18d40164db58dc6 0x71410c4db78c66 0x8741488d308433 0x36ee31786c69b73))) (q (q (w 0xb419c8d1d0d8d 0x36fe3138da89b7b 0x1b0a6e0c6e30d81 0x1c2a6e1c61f0da2) (w 0x72410b47398e72 0x25a26e2c6710cd2 0x19ba6e3c43b01fa 0x2d4c1b24dc983ca)) (q (w 0x37363c9870a9b97 0x98262cc61f18b1 0x36126e7c33b00ca 0x373a6c2c5b10c66) (w 0x2142424dd1853a 0x57c1304dd3891a 0x122c40e80509bab 0x37660af82629baf)))))) (q (q (q (q (q (w 0x35426edc0130311 0x13dc5e54d518956 0x23ac5a288d49797 0x177c6024ddd9076) (w 0x14f43634ddf9532 0x152c4df4de18676 0x2dde1448b76937f 0xc6a6bfc04d1afd)) (q (w 0x42c62a431b8eea 0x18a436347758212 0x378e20882f698ab 0x186c6f2c61d0059) (w 0x25fe4bf822e9bcf 0x13ca6f4c48d006a 0x37ae2358c131672 0x260a6f6c7bb14d1))) (q (q (w 0x9240f0839d01ca 0x203448a8ccf049a 0x20544a48591084a 0x183c2c841e182a6) (w 0x8417f442582a2 0x3cc0394983803e 0x37be0f7833e999f 0x37c607c80f305b1)) (q (w 0x2c7c6a9ccc91aa5 0x37ce10f85d50bda 0x2d2e01183ed1695 0x37d605880d505ad) (w 0xb431b83ef1999 0x15cc2b880ef0d6e 0xe2231bc1f31b8e 0x4a46d34df788d6)))) (q (q (q (w 0x2c436e85b90cf6 0x37dc27782cf058e 0x32c26fbc3e9044e 0x214c431886111e6) (w 0x239413f8cb09bf3 0x37e46fdc8eb113a 0x35540268dfd91de 0xe1425e8be30ae6)) (q (w 0xfa41f7842905f6 0x1514199802906e2 0x10f26aac3230dc6 0xe241c3840b0772) (w 0x35546ffc4ed08d6 0x4d26aac5450d6e 0x19d4167823d02f6 0x89c17d8d3509e2))) (q (q (w 0x61c0e8417b828a 0xb3c0588ccb0046 0x5140bd8c130702 0x37e66fc88649c03) (w 0xdc417d8ccd1bf9 0x13b421a86bc9c07 0x380a702c54508d6 0x38141e7857102f6)) (q (w 0x27842de85bb0796 0x151419183331aaa 0x13c460982fa82f7 0x5ee2a2817b058e) (w 0x16144e586fd0fc9 0x239442788d50bbe 0x23ac44e887911ba 0x1a5c09a82650296))))) (q (q (q (q (w 0xb3c35b863702d6 0xf3c2d685b90cea 0x333427684f11bfe 0xbec1c380210816) (w 0xac18183710712 0x5ec1918333044e 0x16e46d346378a8a 0x10d409483850d7a)) (q (w 0x2c4276867b07d2 0x304c23582cf058e 0x5ec19182270c6e 0x291c461417b8a8a) (w 0x1a744724637918a 0x14a6aac8f10fcb 0x369e11e82430552 0x2392701cccd1aa9))) (q (q (w 0xbec7014e0599be 0x5ec7014e0782f6 0x23bc6fd88669c13 0x38040a181d1041e) (w 0x89c1b889530b7a 0xe14058802307de 0xb1c70484e907d2 0x381c2358c13059e)) (q (w 0x15cc1ac8df69bf7 0xe141e78dfb0ae2 0x38241f484e90852 0xd660bd8e071826) (w 0x22a26fbc16b0269 0x2cf2454c8d90726 0x239446a88dd1902 0x1426fdc8f11192)))) (q (q (q (w 0xd5c18e8b3b19ae 0xa40e8821b06a2 0x147c46a4e018056 0x219a704c8f11192) (w 0x237442788790366 0x38065318e008367 0xf3c1e885b90912 0x10c41c280231b3e)) (q (w 0x2c416784ed07d2 0x381c2358c13058e 0x23aa705c22706b2 0x365a6fdc8ad1bf6) (w 0x38040114d978556 0xf442dc83810912 0x14cc6668dfb079e 0x5ec705853f0866))) (q (q (w 0x304c16380b1059e 0xd64703846b12a6 0xa4c19f417b844e 0x8f4121805317f2) (w 0x19ba1acc02b0052 0xd625fcc2170dbe 0x2fe418e81b314c6 0x37ee11382bf0056)) (q (w 0x37ea700c98911dd 0xb1c29985450876 0x37fa6fdc4f309da 0x2272703c5450c4a) (w 0x205447788671422 0x25242c888dc9c17 0x5ac18e8e0b1c1b 0xac1ac8135029a))))))))) (q (q (q (q (q (q (q (q (w 0x4dc7004e0b844e 0xb3c16385f91c16 0x37ec33a84f11bfe 0x102c1c385a90b6e) (w 0xdc41c4801f0042 0x37fe0bd82fb1c0e 0x4d40b5831d17f1 0x6ca162c227058a)) (q (w 0xb141ac8bf9063a 0x10ec11382bf0056 0xb5c1758bf8858b 0x139c162814b024a) (w 0x381c6ff85330876 0x16a42db8dfb0cea 0xe1c00f80210816 0xac1b8838905f6))) (q (q (w 0xe1a162c17b044e 0xb160bd82c50b66 0x335c5d981471995 0xc8c08e84891516) (w 0x15c21acc3330046 0x16dc24e83590d9e 0x10a41c283cf07a2 0x151470383e90862)) (q (w 0x304c058846b0052 0x13b41f78d5486b3 0x5ec162835908d6 0xa961528a448853) (w 0xd6421484331c05 0x380a162c2c502f6 0xe1420283599c0e 0x5ee0bd82c50b66)))) (q (q (q (w 0x3552162c54509e1 0xb14278843b1ad6 0xe2417d801f016a 0x230a214c17b0052) (w 0xca46da4a8b944e 0x27c067805497f3 0x4b433d4dfb813a 0x291c4724dff8b4a)) (q (w 0x382e4e68e0191d6 0x2622707c3cf0911 0x2d46094e11826e 0x5ec2148385003e) (w 0x28644454e138052 0x385e06480b49c2b 0x122270cc1470045 0xa42358c131c2e))) (q (q (w 0x5ec2148e13079e 0x10a619c802c82f7 0x3d42784c138676 0x1a944724e1381fa) (w 0x7cc2e98e1b9116 0x5ec17d8e13005a 0x7cc0f585d49c3b 0x3886350888a9c3f)) (q (w 0x7c5e3cbc709d9 0x387433a838905f6 0xb419a8d549c3b 0x333427880b31c47) (w 0x389e6cd86809c4b 0x3f401683351c05 0x23942ef88ea9c53 0xbec7148e249c57))))) (q (q (q (q (w 0x4d270ece1d02f6 0x383c1c24e25834a 0x37ac05a8e17003e 0x38a60138e1d08d6) (w 0x38a4716c5811c3d 0x38be1368cb09c53 0x38c607e80f51445 0x23744648c9d11d5)) (q (w 0x126a64ec8ad11ca 0x23ac41d887900b6 0x22b447288dd1192 0x38c4714802c8937) (w 0x388a714c17b1c3a 0x38a40bd8e1d1c62 0x38a634688209c47 0x38c40168e2d1c45))) (q (q (w 0xbf20bdc17b1c3a 0xe2a70ec01f0042 0x213a1c5c3cb0816 0x222c433889d0f96) (w 0x23ee47988fa9c47 0x23ec43b82671135 0x38b60a9892491f7 0x229c545ca8b11ad)) (q (w 0x38d659c84ec9c67 0xcf271bc21d0481 0xb744a74e398056 0x2cf444c494f90ce) (w 0x2256448888d112a 0x310271dc2f70485 0x12ec5fa4c4186aa 0x35aa71ec4a7093a)))) (q (q (q (w 0x385c7074e3f83e6 0x11ac27684ef17a6 0x19d416784f29c83 0x90a721c5d30bae) (w 0x3d405a4e459992 0x282c4774e47819a 0x2ce427a4e499176 0x213a725c02901ea)) (q (w 0x227446e88eb0f12 0x2fa23c4c88b10f2 0x7cc6e44e4d8dae 0x393e20883849b93) (w 0x23744778919109d 0x2e746c04e5190f2 0x104430c83891ca7 0xb272ac17b1c36))) (q (q (w 0xce472bc927164a 0xb744e24e598676 0x227447788671076 0x2645a1888b11aa) (w 0x7cc19e8d3f01de 0x11ac18186e30d7a 0xb743c449c58a0e 0x222c44e88671cb7)) (q (w 0x2645a182b69cbb 0xcf469f869701de 0x16e472981f30d6e 0x27162358e59138a) (w 0x2714196832b1cad 0xf3c2088bc31caa 0x287424183cb07a2 0x27160bd8e1b1c9e)))))) (q (q (q (q (q (w 0x68401685811661 0x27164e28e149663 0x38fc70a80fd1271 0x386c0bd89c509ba) (w 0x38fe1498e36938b 0xd4e1a983550af1 0x23aa1aac1f30d79 0x22b446488dd167a)) (q (w 0xa4471b4e5391ca 0x35c06c82429cab 0x396628580229caf 0x18fa1c1c47d0705) (w 0x397e2ea85d907de 0x5ea730ce1f0346 0x87c7224e63943a 0x39962a08b229c8b))) (q (q (w 0x6ca6fecb311bf9 0x399e15f85a90b6e 0x16f42ca893b1589 0x15143178b249cd3) (w 0x39147338dfc964b 0xccc19b8323066a 0xaf46678c989bfb 0x399c10f823f05ae)) (q (w 0x39a454d4ccf8b6e 0x72c0df8ccf0286 0xe141e88e651bfa 0xe0c20883711786) (w 0xcd46c0848308d6 0x143c19b811d0666 0x398c28389c50646 0x2c8441d438382f6)))) (q (q (q (w 0x333e464886710f2 0x150473289730d79 0x399e0a38e449bfb 0x3552734c53f0059) (w 0x2a6a735c3311662 0x3f47258e6d8b02 0x1b7c6e48e6b067e 0x3604283846b138a)) (q (w 0xe141e583831cc6 0x6ca36fc17b0822 0x1b7c18e8e67057e 0x10441b883850b52) (w 0x398c6c08483138a 0x15f46aa46df82f6 0x35542be8a9a9b93 0xe0c36f846b0b7a))) (q (q (w 0x392a36fc9c51cc6 0x16dc1c24e4b81fa 0x39862c08e609cd7 0xe142d88d811aaa) (w 0x104436f8e6b138a 0xe0e0bd8e630706 0xe1236fc1a30bb1 0xccc0d94e638b66)) (q (w 0x16e42d68e671aaa 0xe241c284831b02 0xe0c4e282bf06e2 0x367a735c17b0822) (w 0xcdc5984e699cd2 0xcbc0164b31866a 0x2cc47304e6f8662 0xe241c28d810b5a))))) (q (q (q (q (w 0x10441c18e63138a 0x10f20bdce6b02f6 0x182c47043838a66 0x17f446b460b91b2) (w 0x7d22fec60b0c02 0x4bc31386bf0cce 0x2ce2305c133005a 0x27162768e410052)) (q (w 0x227413b83051ca1 0x222c477884f10f2 0x39462838a1c9663 0x19ba730c5470059) (w 0x4f44334e6b841a 0x222c185889c9ce3 0xe1420884ec8617 0x12a44e74e7397a6))) (q (q (w 0xf3c1e585709ceb 0x23cc47d88529cef 0x39e60b4826291e7 0xb273dc0f71c2d) (w 0x22b273ec25b02c6 0x39fe46488dd144e 0x3a0633f880d13fe 0x90a4fcc9f91c35)) (q (w 0x4c42ea4e839c2e 0x386c30c89f90cee 0x3a160bd8c7093f3 0x2f4c2e0861714ed) (w 0x13b473d84f29d0f 0x2bc5ce80229d13 0x16040d385d49d17 0x27e64fc8e149d1b)))) (q (q (q (w 0xbec2e986191c29 0x386c4fc867508d6 0x3a3e21a8b3893f3 0x27146f58e7b0911) (w 0x39ee51488ee938b 0xd8a6fcc8fb1bf1 0x3ac08c4e918412 0x268a749c6dd0aee)) (q (w 0x52411e4e958a62 0x38ac1b88e7a9d2f 0x1b1c74784ec9d33 0x98c14e806e9d37) (w 0xb474ec15f04b6 0x15cc07580b49d3f 0x1ccc0d34ea189e2 0x2ca450e82fb0bb2))) (q (q (w 0x7a40164ea38afa 0x151c35a8c8f0baa 0x31542be8b291836 0x170c2de83b91c2a) (w 0x3a9670d89f902f6 0x39cc6b9801f168d 0x3a8c753cbd3070a 0x33643714ea38b62)) (q (w 0x3ac5a186c11766 0x5ec2448e4101e6 0x16ec1e78d3507a2 0x13bc7528ea313f2) (w 0xd740c44cd99c36 0x4c40a1812d03a2 0x1b8c33d835d841e 0x33646c085810d82))))))) (q (q (q (q (q (q (w 0x16ec69a83d102f6 0x27e470d8ea51d46 0x274157811c99b3 0x50c09a409d9932) (w 0x336666c8e149d53 0x22ec4338a3b1075 0xb43188e8c9477 0xf2c5928cd90a8e)) (q (w 0x3a9475185bb0772 0x336670a89f91c36 0xbec2b980eb1c81 0x13b427783cf0796) (w 0x394672885351ce6 0x3a8e13682851061 0x3a962e981ed0bb1 0x336666c8e511c29))) (q (q (w 0x2d40d3843b09e1 0x3aae3148e149ca3 0x26451d82a30481 0x3ab633f880f133e) (w 0x15402982a3013d 0x1b8c07580f31d5a 0x23bc2a386c109e2 0x19e475585bd0c7e)) (q (w 0x3aae014812508d6 0x394475585371d41 0xf442e985d91d4a 0xe2c17d801f079e) (w 0x11ac50e8389070e 0xdc470d8cd90cea 0x238a1c5c9f902f6 0x29a441a49f98d4a)))) (q (q (q (w 0x1844804cd99122 0xb2750c1551ca3 0x27e44444eab969e 0x28340618a0a93f3) (w 0x17a439c81409d5b 0x325239cc9890b0a 0x19e45a84c9581aa 0x19e40b182629d5f)) (q (w 0x3ace11082b89d63 0x1b0a75ac2b9012d 0x151c7424eb78c32 0x3ae605780229d0b) (w 0x3aee2e881a109e2 0x3af632681b50c91 0x3afe44086a5119d 0x622758ceb10059))) (q (q (w 0x2ce2760c0130576 0x3b0e27784f30a8a 0x4d2762cd1d04c1 0x13b2763c5d51a3a) (w 0x1932764c3ef0a66 0xa4411e4ecb8aa6 0x69c09a4ecd843a 0x3b1e0d38ec69d9f)) (q (w 0x15da63ac3ef18e9 0x3b4629b84f101d6 0x129a769c0f309e1 0x1e745c94ed581e6) (w 0x3b4e07d8ed29daf 0x90a4d8c46d1361 0x130466a4ed9806a 0x96c04182628983))))) (q (q (q (q (w 0x39607288fe8107 0x3b6e236853109d9 0x23ac46a8aa71159 0xea2553c8dd1192) (w 0x3b767328aff0872 0x30b256ec15315b9 0x19e45e34c2d8d96 0x8f41568052978f)) (q (w 0x2e6c1b34edf8486 0x1afc1208ae3011a 0x387436682a713a6 0x236010801f1dbe) (w 0x386a72dce5b1139 0x23604681250bb2 0x3a24770c1290485 0x7c5e3808d0cea))) (q (q (w 0x266c3e5408d9c3a 0x213c44e8867027a 0x236445808d1337 0xd8c1b282b30235) (w 0x1afc4c185471736 0x23436689d30d82 0x841e785b30b72 0xe241c382fb003e)) (q (w 0xe2c6168371143a 0x298c71b408d82f6 0x27124c1c21d052a 0x272a4e2c46b1686) (w 0xc1413787670efa 0x298e43c8add13a7 0x22744e284831306 0x235446e88eb109e)))) (q (q (q (w 0x11ac1e785b91116 0x3a2411f49c5985a 0x104470e82ab178e 0x2f4c1c285bf003e) (w 0x2d24e2c46b138a 0x2f4c00f8d730a8e 0x11ac2d98e6318e2 0x16e44cd888a9737)) (q (w 0x2345cd89c506e2 0x1afa4cdc17b0716 0x11ac75349c58d16 0x35ce2e7867a9737) (w 0x20ec09e8a891bd9 0x213c464886710f2 0xa9c14d86c10a2a 0x2adc3668b6704ca))) (q (q (w 0xee42dc899b1cca 0x2342358b9b079e 0x2712046c17b0716 0x3a2433d84890b2a) (w 0x7c208846b178e 0x16b45e98385070e 0x2361c5817b011a 0x37ac59c80291c2d)) (q (w 0x38521c5c46b1d12 0x18046144595811a 0x23ac427889d10f2 0x3a24244499b91ba) (w 0x18645a549c588d6 0x139c4b1802c9697 0xb25cdcc710a8a 0x38940164bc78166)))))) (q (q (q (q (q (w 0xa547698e7c9853 0x14dc2784ded8e92 0x333474c4e258166 0x33fa71bc59505f6) (w 0x381c7428b9b0c16 0x165417d8e37043e 0xbec6668d5502f6 0x49476f4b9b8b2a)) (q (w 0x3a1610f82d11cc7 0x239444e85fb14c9 0x200c42788dd11d6 0xbac7158585139a) (w 0x16e42d68ccd1d0a 0xe1c00f8b9b0b66 0x5ec17d83710712 0x14d46384b9b8b2a))) (q (q (w 0x2e6e50e8b9a9d0b 0x3a9e6648d8b0045 0x87c2dd8ed38702 0xb4411d81889dc7) (w 0xb40d281590416 0x3b4a772c21f028a 0x30a2769c04f043e 0x87c2bf814502ba)) (q (w 0x3a9e10f8ea69dcf 0x1ccc77183591dc9 0x10141c080130b82 0x3354244804f1d4e) (w 0x16545cd846b02f6 0x3a9e10f895286b3 0x2e6c235859506b2 0x16ec7428e0286b3)))) (q (q (q (w 0x16541ac83cf17a6 0x3b9c2e14e8582f6 0x3a1c29a8d548b87 0x14cc74285c30b56) (w 0x16547398bd30e66 0x2e6c2358359079e 0x13542a08d548b57 0x33340a285c11a0e)) (q (w 0xa922e1c21f0b82 0x3a9a742c21f05d6 0x39cc2d585c308d6 0xd641e7848117a6) (w 0xd662ca8b9b08d6 0x37b4666860b0935 0x87c76e85450cf6 0x1454235873319aa))) (q (q (w 0x3b4c7398bd31c06 0x2e6c235817b0912 0x87c4a983590b2a 0x16ae2ca8b9b08d6) (w 0x16ac2408691152d 0x11ac2ca821f06b2 0x2c2472243599736 0x10442418d811992)) (q (w 0x5ec10f8b9b06b2 0x16c68943598b2a 0x213c61388668903 0x170e2358e368b57) (w 0x31c427389631275 0x39c442746918cf2 0x170c3488d5492c7 0x1654666817b0b2a))))) (q (q (q (q (w 0xe1a2e1c46b05f6 0x2d4431d46918b5a 0x2a5e36086bf0a8a 0xc045888d0b0365) (w 0xafc54b868d0d9a 0xdc40a586790cea 0x1a442ca835902f6 0x16cc1c48021003e)) (q (w 0x170c23583870b72 0x11ac17d8ccd1aaa 0x67c09a42fb8b2a 0x30a40b2802c8b87) (w 0x2a6a348c2270afe 0x258c4c44a978afe 0xbec54b85949613 0x344e05982d89737))) (q (q (w 0x89c0d58ded805a 0x8a71bcc2b1c07 0x13b427784050162 0xbec0bd8e9a880b) (w 0x189c3688e6a9ce3 0x7d40b181b29cd7 0xb447358301040e 0xdc449d8627034a)) (q (w 0x3b0c0588227057e 0x5ec2e083cb1ce2 0x165417d8b9b06b2 0x82c0fa4b9b9d32) (w 0xb431381a502b2 0x2e6c2db8bd31c0e 0x5ec76180b31d32 0x4d25cdc2fb0b2a)))) (q (q (q (w 0x60e0ad825b0306 0x7d25cdcb9b1aa9 0x2d440164e0782b2 0x256c0e5858116b2) (w 0x13b41f7817b153a 0x368c0d184ef0166 0x2a765cd859505f6 0x2c0a576c22715d9)) (q (w 0x13a45764b03844e 0x5ec54e8e71999a 0x2c0a54ecb9b0b2a 0x16525cdc59502f6) (w 0x3b1a738c17b1ce2 0x2cc0e583ef0b02 0x13b42778da312b6 0xbec2ca8b9b1ce2))) (q (q (w 0x89c69c802c9737 0x2e3c3998d550a8a 0x10141138d8a9a73 0xbec2ca817b1a72) (w 0x2ae46fb4d399736 0x39c65cd8d549bef 0x376a743c6c915ad 0xc045b382090562)) (q (w 0x376e1c285bf0042 0x122465480830365 0xdc46ed83cf0b72 0x1b344c581b28107) (w 0x841e785b90602 0x4bc0418389070e 0xb4743867b0252 0xdc44a98e710a8a)))))))) (q (q (q (q (q (q (q (w 0x2a7415f835902f6 0x13cc16480b10e66 0x34e417d8b9b171e 0x3a6c6aa40838b2a) (w 0xbec0bd8b9b0106 0x229c4888a8a8107 0xbee66482d08593 0x3a0a1accd910ae5)) (q (w 0x325467843cf992e 0xb440f183628913 0x78e10f82eb054e 0x20ea44ac895112d) (w 0x22ec42788d50aae 0x29944274557915a 0x262e36a8ed09223 0x301a2abc55710cd))) (q (q (w 0x137c6c08a8b844e 0x16542088389153b 0xb525cdc08302f6 0x112c4564cf19b1e) (w 0x36464a58adc9a73 0x17646edc4e51515 0x363c5814e719b02 0x68c2c08e709d07)) (q (w 0x1b7c6aa4e719b02 0x3a9e0ac8ea89d33 0x5ec2ca8e711aa9 0x2e6c6384e718106) (w 0x2372761ce7102f6 0x3b1e46488ad13f6 0x67c1688d8f1b81 0x39c47618595044e)))) (q (q (q (w 0x36045cd841102f6 0xbea2cac0830a0e 0x6fe722821f037e 0x1bc113825d0365) (w 0x2a2c059811d0142 0x6fc1c283d10b72 0x143c23e8371057e 0x1a342838d810906)) (q (w 0x39c40bd86c10d9a 0x20c2088bc31b3e 0x39c404685951736 0xbee22a8382811b) (w 0xe0e664821f1dbd 0xf4629c85691cc9 0x11f633c84e3180d 0x3ad22cacbeb0045))) (q (q (w 0x2341c44beb802a 0x20a046c0830822 0x15fc74c4389943a 0xe2404680831b02) (w 0x5ec1c48d811bb6 0x13d21c4ce150106 0x28742358ddb978e 0x18cc6ac80831c36)) (q (w 0xe2462a86c71d1e 0x20e0bd808d1736 0x24620bdc1cb0601 0x23bc44e88790512) (w 0x34ea1c4c8dd109e 0x301c6c04a1d8042 0x123402684d49737 0xa3441d4d3b890a))))) (q (q (q (q (w 0x3a6628384849ce3 0x396275acd17094d 0x387c58c4e598a12 0x3b0e4a48ec69633) (w 0x19e416c4ed1902a 0x3b462fc8ed09da7 0x39642bb83d30ae9 0x123464d848487a7)) (q (w 0x23aa771c46b1b02 0x1232772c8e51522 0x7d45e34ee79b02 0x2322774c22705b2) (w 0x3532775c8ad0726 0x2c41804d4d8a8a 0x3bbe6c08a229ddb 0x1b742b884cb1d25))) (q (q (w 0x18046b84e9389e2 0x23ac46e8879113a 0x19e42e682d69de3 0xb5a779cda309e2) (w 0x13cc33c8ef58356 0x3be611382d69def 0x3bde6c78ef70b9a 0x130623585070981)) (q (w 0x3b9a074c0e916f5 0x19325bdc46b009e 0x33427a4ee78406 0x129c1e184a09df7) (w 0x4ac0b18e5e8787 0x23f623588fc9cbf 0x14dc5654efd898a 0x2dbc3244eff8052)))) (q (q (q (w 0x12125b7c8e1119e 0x12ac5914f018952 0x3c1672c85709e07 0x462783c507197d) (w 0x8c2784c0eb018e 0x2b0c5f3cd8917ce 0x16241bb89d1184e 0xa0c340880f139a)) (q (w 0x361c2f54d89827a 0x1fde14187130fee 0x27446138d8717cd 0x203c4e6858906ee) (w 0x2f9e09e82830d02 0x1fe438780470461 0xdb22f5c2830bd6 0x4242b044218842))) (q (q (w 0x29ae2928a6a8ff3 0x1c140bb87a30015 0x1ddc09d81b50376 0x148c1898a6b0e2e) (w 0x1dda382c2890a4a 0x2e6447f4f0b99ba 0x2325ccc709188a 0x3a62046c371150a)) (q (w 0x317274cc46b097a 0x2b639686e5015a 0x22ea396c3ed082d 0x2c0a786c86717ce) (w 0x142420b4f0f85b6 0x3c4e2f683ed1e23 0x2c3a78ac1a30045 0xf4a587c2f7043a)))))) (q (q (q (q (q (w 0x2fa21e9c023022a 0x117436d83d30bde 0x2fa6200858487a7 0x3c5e45d837d1c92) (w 0x1bf440789cd1e15 0x2ec38a4f0b9032 0x22ec4648f170a56 0xe34356858e9e33)) (q (w 0x3c6e28a84b11646 0x3c6c46485291e31 0x206437e899f1e16 0x20544a4880f139a) (w 0xc2c6648b028a53 0x184c2c8430b8606 0x44c5274f1982a2 0x187453f802d10f2))) (q (q (w 0xf4c2fc86570c36 0x14a2089c6db05ee 0x44c44e830b0512 0x2347868f131e32) (w 0x203c40a89cd1292 0x170422e85151aaa 0x3c2c53543d38cfe 0x22ec46a85230e0a)) (q (w 0x1bf437c899f075e 0x3c6440789cd1032 0x29aa294c8151292 0x3c64407899f0a46) (w 0x3a3232bc8151292 0x1da382cb23073e 0x97c2aa8a4f80ae 0xe410e828f08ea)))) (q (q (q (w 0x1fdc24c887910ce 0xddc005814d02a6 0x1c042c4817702e2 0x643bb813b036a) (w 0x149432b8713002e 0x22ec44e88d50a46 0x17141d786430a52 0x1ca437c89d1133e)) (q (w 0x3c6440789cd102e 0x20ea00cc8151292 0xa34704887916fa 0x35542e0801904ee) (w 0x6633f83d30a2a 0x1c142f7865f1e09 0x12c44e7806b1bce 0x6442741b588ba))) (q (q (w 0x17b40418f128033 0x6600c88dc851b 0xa3e1858d8910cd 0x1c241a480df11fd) (w 0x3c5c24b80bb188a 0x184443c81b51192 0x219c18586b31232 0x267c22e828d1b12)) (q (w 0x273440c86fd13fe 0x20544a48f19101e 0x20344cb86a10682 0xa3c78540df8d02) (w 0x1a0422e828d01be 0x3c5206fc8bb0682 0xb4c0dac2d10162 0x44c5f38866851f))))) (q (q (q (q (w 0x252422e828d113a 0x37c45d8681102a 0x37e6aa85c10032 0xb4448c832f10f1) (w 0x6a4664821f0616 0x38846c4802d10ce 0xd921e9c8bb0682 0x1874106831f0aca)) (q (w 0x227401686db1b1e 0x6d448344999c42 0x12620dac2f7043e 0x37c29b853307a6) (w 0x35542e0845d051a 0x2274089886681bf 0x20544a4845d051a 0x14cc24c41138cfe))) (q (q (w 0xa2414181130a6e 0x170422e828d01be 0x18445cc40df9aaa 0x206437e86b31e16) (w 0x44e40689970d42 0x13dc2ac841b1219 0x17b41f68459082e 0xc54357830b0b1e)) (q (w 0x219c6568b610226 0xebc32188d51b12 0x1f5c4cf82890682 0x252478c880f102e) (w 0x23445d8ce7102a 0x1704673880f139a 0x6606f80191aaa 0x2c3c181891910f1)))) (q (q (q (w 0x361c2f541b5836a 0xc564338963150e 0x17b41e9c3ed1999 0x190c18a81b50933) (w 0x203c4e889cd0b8a 0x14a61758b02862b 0xa0c43c8867063a 0x267c5b0831504ee)) (q (w 0x235433f889d101e 0x6406f8d551c42 0x105a00cc84f1176 0xb5a06fc3ed08b2) (w 0xffc3fd427789ca 0x8b4561858905ca 0x339c40789cd13a2 0x237218acc270512))) (q (q (w 0x3ac74640198032 0xd64764865f0ca6 0x12f428389ad197e 0x9dc2eb435988d6) (w 0x369213bcd810346 0x3c0c7044555973a 0x3a2c70b45658a2a 0x89c13b45eb988e)) (q (w 0x9de28a85551b1e 0x20542b2894913b1 0xc84741455599ce 0x9dc30d861d005a) (w 0x1ab44278555113a 0x6428a83591c42 0x311a13bc5c11aaa 0x3bbc31c8a0f011a))))))) (q (q (q (q (q (q (w 0x145413b85ef1b02 0x105a13bcd550032 0xfb422c83810a1a 0x9dc46e43598bda) (w 0x17046aa801906b2 0x20c74c85c084ef 0x87c664828e8aab 0xd2406281128caf)) (q (w 0x20ec408810b1772 0xa24114830b1dfa 0x206437e88170fae 0x316427889d19ce) (w 0x31443389630629 0x339c40a89491e32 0x171446a884f113a 0x3bf473881b4818b))) (q (q (w 0xffc06082e68227 0x16246c38231045a 0x1a0440789cd13a2 0x219c4b18283184e) (w 0x3884350884f0226 0xd6432180c50682 0x155404182770b82 0x30646e8d550032)) (q (w 0x12f42bd80cf17c5 0x2dec0278e0e8227 0x3bda0dacd8108d6 0x309c42042838162) (w 0x254404642e790aa 0xb9c14180c51706 0x6d450c8d810bba 0x309c42f40c58b82)))) (q (q (q (w 0x44c0da80c51092 0x197c3308b1f1b02 0x9dc06085dd0bde 0x355400c83590c86) (w 0x36046d240198b82 0x113c082855c8183 0x113c08140c591fe 0x184461f410391fe)) (q (w 0x1c243d581028227 0xfb46c741038036 0x2d6213bcccd1606 0x3bba141c581044e) (w 0x23ba173c0b3180e 0x11c45ed40198032 0x106c3d480c48617 0x742062c5590e12))) (q (q (w 0x3bd218ac1a30292 0x332418a80230162 0x19d4563441b843e 0xbc410883148aab) (w 0x6040c38cca862b 0x116c789441b8836 0x106e041841b0abb 0x22ea2bdc14303a1)) (q (w 0x1b7a356c8ad0dea 0x15ea270c67509c2 0x23cc4dc457b9b1e 0x4d42fc814d02b6) (w 0x16040a18227173a 0x68c0adc2110af6 0x3b442ea457b8aba 0x19d4236867f0356))))) (q (q (q (q (w 0x106c2bd8e591b46 0x20c28a80190b6e 0x28dc754441b91ba 0x68c2c08227173a) (w 0x354c011457b91ba 0x19d427a46af843e 0x176430d861d178e 0x13d236dc3ed0bae)) (q (w 0xfb42ec46df8162 0x36477c46f58d5e 0x1b6c28947058162 0x1b6e0d585150e0a) (w 0x1b6c6d1846d1c11 0x19fc40a89490af6 0x106e00c85150836 0xc540d1802102b5))) (q (q (w 0x106c46e85150182 0x3442bb415b8032 0x106e0588e591de6 0x15ee4568a2b1175) (w 0x1b6e33f880f139a 0x56c2ee85ef0182 0x56e28a80190b6e 0x1c160a181a103a1)) (q (w 0x3a320adc15b1c41 0x31dc3bbc02d0c3a 0x5246d347a98b02 0x1fde00e821f05e2) (w 0x8f20adc15b1aa9 0x21261788149043e 0x23ba18ac5ef0629 0x10043fd415b82b6)))) (q (q (q (w 0x203c4cf89411d5a 0xdec52e867f0372 0x190c45688bb0db6 0x1b6e2e280190b6e) (w 0x23ba146c45b0519 0x363c14746db8db6 0x141c2358f008ff7 0x24362f78b9c90ab)) (q (w 0x277c61449199b02 0x3042c38543026e 0x17541f7801d0bba 0x6ac4b78227169a) (w 0xc0c35985f90b02 0x1b6c40789cd1cfe 0x20344ff80190b6e 0x1ea200cc15b0cfe))) (q (q (w 0xa0c57686510166 0x215200cc8250032 0x56e2838edb17a6 0x98200cc0191c41) (w 0x89457946db8606 0x355400c88ee904b 0xb7413f83468033 0x254613f8de890ab)) (q (w 0x283e58f861d16b9 0x10f2515c19b05a1 0x2d42784a378ca2 0xfa451b841694bb) (w 0x29ae0418416946f 0x1ea2579c1eb05a5 0x89c2e14b0f963e 0x4a409286f48b87)))))) (q (q (q (q (q (w 0x2d762628cd496b3 0x253200cc01911e1 0x38c2eb4b7d8c1a 0x52476c40e38cde) (w 0x142472c84751992 0x90a5dcc21f09ee 0x5140d58da71bea 0x35525edcd55043e)) (q (w 0xbcc22b8e9307da 0x22ec5dc8bdb1992 0x16ec33f880f133e 0x2ee600c88ef0b7a) (w 0x33e06780d1047d 0x24825dccbb91c41 0x267c23a88671266 0x282c407837d06ee))) (q (q (w 0x13dc72c81ad0cfe 0xefc5914bdb91de 0x2f6c36e84b10ae2 0x248a1dfc0190b76) (w 0x4d46c38b95026e 0x9fc11385810356 0x3c5c4338399029a 0x1f944f489e7113a)) (q (w 0x27344e8894911d6 0x232433f880f102a 0x6447788bb077e 0xefe46e8e211772) (w 0xb40a6832f04c1 0x15c4758e2113ce 0x27fc77884970522 0x20544068949132e)))) (q (q (q (w 0x248e47788c90cfe 0x74c6c38b950e29 0x219c0168c8d04fe 0x23ac300889d1e2e) (w 0x27444a489970226 0x203c40a880d139a 0x248c45d88c90cfe 0x14c4299853711ba)) (q (w 0x23bc2de83bf0a2a 0x72c58c43bf8032 0x141c73b8e989247 0x13c1e58bfe9633) (w 0x11ac2608be3090a 0x3a7a5dcc4bd0a0e 0x3bc41978bdb8446 0x2844710880d132e))) (q (q (w 0x2ee444e8867005a 0x145429885330a6e 0x16ec2de83bf1632 0xefe00c86dd11de) (w 0xc0c1888c6910f1 0x17a401e87068dbb 0x1bcc0fc864b0dd2 0xe743c887950f1e)) (q (w 0xf623a8a0b06ee 0x5240d185810269 0x1f9401e84f71b46 0x1b7435986070a4a) (w 0x2e441d7849108da 0x87c0a688eb0c02 0x1acc14886da8c0f 0x2bc470480571de2))))) (q (q (q (q (w 0x279c710814d0c0e 0x25244cb89ff13d2 0x2054406899f100e 0x19fc46a8601101e) (w 0x181e45d88eb113a 0x1acc0a6821f0db9 0x25244cb89e71c42 0x19fc3008815101a)) (q (w 0x181c28a88eb113a 0x7e4765460791ba 0x148c2928713007a 0x2bf201ec6011722) (w 0x124401e8ef10b02 0xc4c389403d875e 0x23243598113191a 0x361c383803d1c12))) (q (q (w 0x219c13f87e5172a 0x23543008b91113a 0x265c71088eb13d2 0x267c4e888071292) (w 0x203c40a880d139a 0x181c46e88bb0cfe 0x16f42dd88ef077e 0x12ac24f403d8032)) (q (w 0x3d40368ef11c12 0x68c32b829105ae 0x304010884905e2 0x1aca089c21f08d6) (w 0x1f9408985150dba 0x3bf41c6814d043e 0x2344f489e71c42 0x20344e68949132e)))) (q (q (q (w 0x180444e880f102a 0x60a089c67f11d6 0xc0c11185810356 0x1f942b28ef10d66) (w 0x265c4f48e21071a 0x284440a880d1292 0x2274300811310ce 0xefc01e88dd11d6)) (q (w 0x6447785bb0b7a 0x44e0d58134807b 0x27da0c1c26d0495 0xa8c350888b028a) (w 0x14542588b22877f 0x140e3e38502893f 0x2e475e86078036 0xd402a843f08ea))) (q (q (w 0x132c00780a107ae 0xabe2a882af022e 0x3435080ad0e01 0x28b403b8079017e) (w 0xabc41d8045050a 0x3c5c29584930732 0xefc433849f1192 0x1ca404689e9071a)) (q (w 0x27344cf88071292 0x203c40a88171032 0xebc2de816d09b2 0x180401e88ef0b76) (w 0x19fc00c88bb11d6 0x23474c407791de 0x1dc33f880f139a 0x1de00c88ef0b76)))))))))) (q (q (q (q (q (w 0x11b429884b10939 0x91c642887880f3 0x2b6181814d00ae 0xe3403c88c9092e) (w 0x27fc4f489e70d66 0x20544068949132e 0x1dc33f88eb0c02 0x6447785bb0b7a)) (q (w 0xa9203bc8dd007a 0x1e66bf8b5d1bc6 0x2344f48d370f71 0x203c40a89cd1292) (w 0x145423688eb0cfe 0x88403c88dd0972 0xe7203cc46d001e 0x5c3c9873906ee))) (q (q (w 0x9e40aa83750e2e 0x8746b0825a802f 0x21246c08484817f 0x5c44588bb0956) (w 0x53405f88790d42 0x2345c889e913ce 0x27344cf88071292 0x149433f880f102a)) (q (w 0x180446a883b0a46 0x11b424883af02da 0x23ac46e82a30452 0xc0c294401780f2) (w 0x265c35987e51c42 0x2374300867f101a 0x333200bc01711d6 0x10fc20186490bba)))) (q (q (q (w 0xe343f28e2107ae 0x201c4a4808d13d2 0x12e44078815139a 0x23ac46e8601001e) (w 0x642de85bb00ee 0x150c192802c80f3 0x21e45d880690a7e 0x219c03c868104da)) (q (w 0xf403b80170972 0x642de85bb11de 0x160c2a9899280f3 0x1145068a8114f2) (w 0x27a41c685651176 0x203c40a89d11292 0x20ec4338285145e 0x2fe46e860111aa))) (q (q (w 0xb6c09a8137135d 0x160458181ab044e 0x1acc0a68e210606 0x239430089e7050a) (w 0x1a7446e883b10ce 0x20544068949132e 0x19fc00b88eb017e 0x23bc2dd85bd00f2)) (q (w 0x5e00c8077007a 0x279c53380ad0d65 0x237470488c90c02 0x20344cb88151292) (w 0x16f400b88eb0cfe 0x1dc01e801911de 0x2d5c3aa8ee6802f 0x35dc6c04019804a))))) (q (w 0x1de3e080c0807b 0xeb200bc01711e1 0x243c4f3407987d2 0x163c57b8648815b) (w 0x1f6c4e689791006 0x5fc6010b0e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27448066066),(11,1144050660432199899),(12,500914421684367120500512171738295867523100),(13,224855228514332),(18,222656339492894),(24,1270064574820999191),(25,1072174854119205257769203892246),(30,71637009259452786955165844),(32,11363460092572981239833),(44,103373488145576027773673492),(59,589330491430671611160809783483),(60,8486488679886291034311),(65,129758010237125),(70,1603409575885365445),(78,304928894237698004548296326711805285138568),(86,572023680713678886),(93,102770500966292360578662429),(94,11806208975238511067165),(95,4381498185526936781967276615983140),(98,3925083617560566476540705699522339165423632412),(103,828761849185181853),(105,65289853400927223747420313),(111,596758434229871182594478514372),(113,42540184515162581979670905412962877610),(114,1765453939110952983),(116,255044362958993531783583424530),(118,554662426678488025538321612936),(120,1008928924963709084),(129,479136183784248833237107495046275626401817),(134,23576414872910430543773720),(135,29017097570010325697396760),(136,77077323035165512447508633),(137,8670987630975558926500),(173,1013430327111753928),(186,31133049917344037327937561),(189,864795044384907420),(193,11437526295343385714710),(194,101716705083529),(211,129206442090654),(217,8486322028005896519738),(218,70428009625833667906863261),(223,7527127368819182772372),(236,549710667369887725729822736533),(237,1342104577746755623),(238,11806208974138999431207),(240,933437922117682742450549350441),(241,77380439803184168775884975),(253,10920765256401179451430),(268,1080961229026295973),(295,1616836251590639624),(299,824258248819531924),(315,8707921669112817238203),(321,130857655845051),(326,8892389117548641870029),(327,71032472495102539003814066),(332,529896674495535178072458576030),(354,9408830389920309264538),(356,70730646913609992655159390),(368,2292187139034779054635567727083550),(371,67103463621887390765170847),(379,112163139592373),(380,105565801365684),(381,72846562295390820097409222),(389,3925083617560566459210149760015281021025353749),(394,8892389092256921264297),(396,14093884491595489140783),(397,122106156644342787438133278),(417,121508518387863),(418,188573156950054),(423,9482495752530923241638),(425,68010268680583499793031353),(426,1153061707239121071),(428,8892389109851255054537),(430,77682191642735861367644296),(431,636359517837179882269350068360),(432,72844901930781155104465056),(438,12175256455500821782597),(439,1914070528260866115),(442,56494644232607026623507984249256132633),(449,75263454609335059444170908),(452,9150620994039564271678),(453,70730278001253668527489173),(455,1540282755446284355),(459,1612349146651025475),(465,8892402627248079429833),(472,106389051217826614434390085),(480,71334740848004541286244489),(481,8597182655677521797270),(487,6863004044820049281179),(488,77077323030681707787894974),(489,1062978719374221499),(513,131956429430987),(514,67103500542408131735937196),(519,9445818464106941358256),(521,15906439365),(525,42540103378093202111635124928386531485),(528,12175278980096028401733),(529,188022327468054),(530,1612347497383321641),(532,1148531167496429726),(544,240184851173444856839588266012),(547,1477242805352472646),(560,72544220132995625156960456),(572,1531305793096949828),(573,841892318023973499345259896852),(574,8154447284909244899501),(576,103064136107847780455882772),(580,633900563716338524093257482389),(588,1085496717511073979),(589,594281949503896141948328804446),(608,1013430326977274009),(624,71335294322393693130547373),(637,12986944728738533318729),(641,15052975560844552798236),(659,1540281106178498585),(662,38084705520614419095470110),(668,1153061707440644286),(682,1071986469458567355),(683,8265096218106125418648),(686,8892389113150192591044),(701,195727298461804),(714,633898145421887363423929630876),(725,98967321780332),(737,1017916331734122660),(757,39549320105166026477949128570595393691),(760,16108069098),(761,145690525548574),(766,1080992568865448047),(771,3542193746400703250460),(772,4169459615997507575881),(773,77077913380539659464458398),(785,132506722295983),(795,13135162773048992120900),(796,112161730027669),(811,8670956115124821647541),(835,206716306726967),(840,1040444776170946718),(847,1785983),(849,1785963),(852,1837537924313989178),(854,116561655308380),(855,8080592741425252499626),(856,29017724957491956652818462),(866,1148550411030372527),(879,8191340772507713495197),(882,26105888786),(883,59379332710420),(884,26374324242),(885,22971951976621062603735068),(886,26642759698),(887,26911195154),(888,220457182003228),(889,224855362748446),(890,584378731273516561667997401258),(891,4464621025928227291209),(892,3481897),(893,462835199969628904653715635879836150726681),(894,3547457),(895,29319919527919613718749209),(898,8707921652069246017705),(899,213310356422684),(900,216059135492124),(901,217708402933788),(902,990910129817329860),(903,222656205258780),(904,1860000941231734803),(905,213860246470686),(906,2878034374362090684444),(908,1932084926770348099),(909,38085074432970197226061852),(910,188023938146383),(911,3514711),(912,3547417),(913,2547993),(914,3449113),(916,3514649),(917,3416379),(918,71335294317890093301997764),(919,3219739),(921,990912328639266975),(923,3219749),(924,881449882146540569877635465244),(925,3350821),(926,3186983),(931,3449129),(932,1121500773102297238),(933,3547433),(934,3186987),(935,3219755),(940,2531625),(941,3449141),(944,77077212341207866380173498),(945,195720251088973),(947,3449143),(950,3547447),(951,3219787),(952,631421661544606689548570247354),(954,29319255323512129057988617),(955,1085497268340637854),(959,3023169),(960,2695489),(961,206716306726937),(962,465555464738499039330294502794114902655017),(963,11474167581912007639088),(964,72544035543945052127821884),(967,3187015),(973,3449161),(974,3481929),(975,3514697),(976,3187019),(977,96717644530287597978984473),(980,1085497268340744350),(983,4169401061505434820681),(984,3449173),(986,3394583748519991353364),(988,7969930299079092404295),(990,3449175),(992,1071985919098699949),(994,191869879681052),(997,1387144423317872681),(998,855786745484337306),(999,2892119),(1003,3514721),(1004,1121523314298650777),(1006,66527701696548),(1007,3449189),(1008,59379802611785),(1010,1917055),(1011,3023207),(1013,3449191),(1014,495452590168531014),(1017,3416427),(1019,954865937487863977),(1020,12986944727638283395101),(1021,71032472495104188405473458),(1022,71032620136623418419798216),(1023,201765618565150),(1024,1616854396015837264),(1027,3481969),(1028,71939757254721205549359317),(1029,8855509141299683492042),(1032,4464548966684787482649),(1033,7859218298442515480729),(1037,614090803816416128959495078054),(1038,972894631594852509),(1039,103366442524820),(1040,115461338890421),(1041,122609909285015),(1042,104465954169001),(1043,1544765462204956694),(1055,1693453527530406009),(1060,842274297536159913),(1066,96718529974004236287385648),(1098,886437612311621326649788203072),(1108,8855473093253559672903),(1145,9150449851756031451193),(1146,864791196093849657),(1147,58035376137026914900451385),(1148,6715371514092491055158),(1149,9150449851756030926901),(1150,8080646798915438813337),(1151,215509513912350),(1152,3800421131387498905618),(1153,31132717844420014532444178),(1154,8523409194030192017609),(1155,869299194237984922),(1156,9408897944465281007823),(1157,227056533954630),(1158,132507124981933),(1160,13577560305117418061889),(1161,23892697253),(1162,3383607),(1163,4464404832252842139670),(1164,8892402629446767173845),(1165,22971583028227689750519836),(1166,3136257270044453732370),(1167,342309858516893714),(1168,25692477869176789231902738),(1169,584378731273372441531716575397),(1170,1612350796187099174),(1171,1148549312391004318),(1172,140203773485214),(1173,767591135233550533251700285477),(1174,4807512974080088863470573134889115),(1175,8781708649255677542556),(1176,3800452668132514504777),(1177,1531274456545533971),(1178,129208120131762),(1179,215420307399721715249061240852),(1180,1148540515224240286),(1181,140202699612334),(1182,28413151353713248679927833),(1183,11437445230550160171049),(1184,186923151433801),(1185,11437373172956122243097),(1186,3481957),(1187,1148548761293119647),(1188,3481959),(1189,2941239),(1190,31133049939862585220587543),(1191,6641372848823957151769),(1192,544758000333977082968960106549),(1193,15503868082),(1194,1148531167496462494),(1195,140201558532283),(1196,7010609527555657932954),(1197,8191345281054270775475),(1198,13245014472893621649444),(1199,34156213151715989725290537),(1200,8744747603266966757530),(1201,12080971813),(1202,130305752391836),(1203,1148554810352320734),(1204,131405465510046),(1205,1085496718316355754),(1206,136904701427881),(1207,130857655943355),(1208,1148549312122773662),(1209,131404995747998),(1210,1121518367436087446),(1211,195718774595620),(1212,3383655),(1213,31132422646974139901181972),(1214,1121496924677259414),(1215,544968544019193876),(1216,968391031363518614),(1217,1121511768218574996),(1218,210562785665094),(1219,1612476689999913039),(1220,8120729636),(1221,616566985646776903805343187103),(1222,544992184458739750),(1223,1153058409375342775),(1224,1148538315932745878),(1225,4464621033075992297528),(1226,66527836299334),(1228,486424497843773481),(1229,8855473088860211445887),(1230,1121523865061073065),(1231,3416405),(1232,414377900331573318),(1233,999917878962200774),(1234,1535758262815981588),(1235,382846104058011673),(1236,27918278712),(1237,544986138151518264),(1238,1013431976647631002),(1239,544968544019193892),(1240,986406529182982294),(1241,1400655222199984169),(1242,1153061708514517182),(1243,1058466323385409690),(1244,544996034964029478),(1245,77380661380311126722076848),(1246,869297544769233046),(1247,140202699579566),(1248,1121515067961417897),(1249,36573585004460896585949213),(1250,8117553799512148492474),(1251,2629943),(1252,1153058409979510985),(1253,435602805551565982582913287379059521019945),(1254,3416421),(1255,1013430327178879126),(1256,3416373),(1257,51678789104298364001248999207747379241),(1258,19647332235249631598346276),(1259,1153058408301519029),(1260,196825936937063),(1261,1153058409979633880),(1262,29319845709414273399390228),(1263,113262516822174),(1264,1153061707843354831),(1265,1153061707843297487),(1266,1148521271623344282),(1267,1612358493171146790),(1268,1612358493171146822),(1269,96717644530287048760139807),(1270,382846105064603668),(1271,1121523865061089461),(1272,29319919527918514207105053),(1273,140754200231993),(1274,15906717853),(1276,136355146842232),(1277,1612349146651091017),(1278,495455339551440964),(1279,3383639),(1280,71939646596776409353797790),(1281,1148554810352296158),(1282,1121523864993988761),(1283,77380440014875341092094105),(1284,1153058408301502617),(1285,66526628192324),(1286,66526158290964),(1287,8892389100502855819420),(1289,9408924972110828871846),(1290,1153061707239137463),(1291,77380661380308926490812592),(1292,2080827),(1293,77380144830941916288123055),(1294,123160135106733),(1295,9408708772937214533798),(1296,1071984270166999215),(1297,999920078253891738),(1298,11363577191111565156377),(1299,1540287703718486089),(1300,8121057348),(1301,7010609527555859275949),(1302,1531274456545533977),(1303,206716306628633),(1304,117658147291287),(1305,1603343596932210761),(1306,11363739320698083385380),(1307,40047719724170117953834380880804102340),(1308,11806208973589176557600),(1309,1531340433619353668),(1310,96717644530285399425548319),(1311,11437373174605322559519),(1312,4169459615997910188102),(1313,11437373169657520111641),(1314,7859159753297432559769),(1315,195720653922372),(1316,1612345296145539113),(1317,11437274092115052650518),(1318,93694961046369001632358425),(1319,10330856755609555116052),(1320,13577312604388260913200),(1321,1121499673590669476),(1322,70730351788228314702381210),(1323,1071983720075411639),(1324,8121057316),(1325,1153058409979224233),(1326,67103500542403732950991004),(1327,140754602934383),(1328,28412966877251568434323481),(1329,5050770656191628579629649661222953),(1330,13577312605488510672937),(1331,207264250781718),(1332,1540282755446136857),(1333,71335220530913798463791306),(1334,66526292525078),(1335,12986944728738600329241),(1336,1387139475112796180),(1337,89464679908407982143356936),(1338,2810167),(1339,1071986469458731210),(1341,4685968447312394436646),(1342,12987016787982039982109),(1343,1612349146650828841),(1344,11363577186163292930073),(1345,1121523864994128056),(1346,23892697156),(1347,195720317935657),(1348,126038486647647107098779684),(1349,104466155413658),(1350,140754602672239),(1351,140754603065407),(1352,1612350796187099206),(1353,3468379729814993813526),(1354,855787295844245658),(1355,15503868091),(1356,1603343596931948585),(1357,15168323771),(1358,8228243272802927886523),(1359,495452590168531017),(1360,633900564343545836997891719328),(1361,1540287703248609302),(1362,767553957406875633023147507767),(1363,99140772681506046871142468),(1364,574473699433001613256558190728),(1365,1121528812863496361),(1366,12101573072443377524806),(1367,15503868087),(1368,1153061708111864030),(1369,11437526296993122934806),(1370,616564265231515256430517354648),(1371,1148554808674230456),(1372,124258908332215),(1373,855786745819873430),(1374,1017935026519105714),(1375,13577312604387119996969),(1376,34155954870292205582065737),(1377,1387144422915153961),(1378,77078171666487937311948987),(1379,1071986469458690235),(1380,4058770141606545268804),(1381,70730351792736862132076698),(1382,1153061706769293471),(1383,1121517267924459668),(1384,1153061707239055519),(1385,1153058409979502793),(1386,77380661380308926557708457),(1387,1153061708514156719),(1388,128655344173108),(1389,11437274092115052650534),(1390,11437445232199628939305),(1391,1067476271016558792),(1392,869295345343127705),(1393,7822248249102035091608),(1394,1148554810352271576),(1395,12988048112296238112800),(1396,4464575988282216226838),(1397,1121514519010992287),(1398,129205368479898),(1399,71939757254703061325463722),(1400,1540370724899528726),(1401,6936818042713390014618),(1402,9445854480807251869865),(1404,557140121141952939102823506070),(1405,123156108107928),(1406,1017933926738911415),(1407,1148548761561784510),(1408,1121515067961442473),(1409,129205368488123),(1410,8560262144282467025032),(1411,140202632265839),(1412,98967321780292),(1413,1121523864054464665),(1414,9187383865151929393302),(1415,1085496717510688924),(1416,104466222637223),(1417,116560313409685),(1418,1121506820483260569),(1419,846782120179434926642609709095),(1421,1396146674501820463),(1422,950363987597811866),(1423,132507057873052),(1424,11437373172956055117849),(1426,9408897943914786971846),(1427,70125667467947571359850649),(1428,1062978720179642575),(1429,9445818463007429746864),(1430,9445818460807802511536),(1431,8781713157805590667471),(1432,9150620994039832821928),(1433,923343489412268188),(1434,8265136757100646998196),(1435,96717644530288698228908057),(1436,128656686538949),(1437,1121502422638174372),(1438,13208377722364716834889),(1439,122609909039255),(1440,9482711950605160300746),(1441,15772303541),(1442,99136086609449551411879961),(1443,122608030023835),(1444,126458804224199),(1445,77077913389546309835653276),(1446,8892402629447102455964),(1447,130857387475119),(1448,1076484567702298788),(1449,1008928922883293336),(1450,7890704117940789910293919891177497),(1451,34155733437280435375947804),(1452,71335294313368899676373157),(1453,8560293671679284551816),(1454,8117526774615043907737),(1455,864790095776915513),(1456,186923486978125),(1457,195720250761257),(1458,1153058409375260825),(1459,1148554808472903833),(1460,1153058408301519001),(1461,1153058409979633848),(1462,96718234826099056934559785),(1463,911196413097301902847384584298),(1464,13577312605486631624745),(1465,96718234970215894344867865),(1466,7932955736791659724953),(1467,96718530190178667869995049),(1468,11363487115820214427668),(1469,8080633278769701159069),(1470,274855031287450240997352857623),(1471,126038486647647107098779689),(1472,1153058409375523029),(1473,1693459025088544889),(1474,1121518367436087319),(1475,3394583746320766631961),(1476,1769967986112372780),(1477,1153058408234492057),(1478,1085496718383702214),(1479,128657827389637),(1480,1657386792662081613),(1481,12101424440460393652249),(1482,11363577191111296720925),(1483,11363577187812761837597),(1484,3568251274284779609753291598113765404778528796),(1485,66801232166983733471494298),(1486,130857723322541),(1487,240186059693386569948638650393),(1488,75264192528649149941842056),(1489,4464526443736432287763),(1490,20106541040451789587972388999313735708),(1491,6896259451301740873991538648252436),(1492,29319587364915352709799961),(1493,6896259451301740873991538648252434),(1494,34155032438498081972142108),(1495,104465954168982),(1497,98966449619093),(1498,104465954169007),(1499,8781690634857772146863),(1501,15772303543),(1502,13577312605488443662409),(1503,1531274456545533981),(1504,1531277205324603421),(1505,128106796474565),(1506,1657386792661819437),(1507,986401580642582683),(1508,34155954870293305093693513),(1509,959382182504931349),(1510,12986944728736788094997),(1511,1585320401323032607),(1512,145690391314460),(1513,13624737989),(1514,96718234970215894479085593),(1515,8302025742199402627220),(1516,34154552760098472675680297),(1517,64685132263727775001944222),(1518,213310087823369),(1519,2878016359962641629193),(1520,1697919189308506192),(1522,1121520016770474167),(1524,195719311499332),(1525,41210124826677110246065858751696650388),(1526,69521462848593783112138902),(1527,25234964536),(1528,70125667436420724566597785),(1529,1396146674501804054),(1530,100065961246871),(1531,1148544913002586302),(1532,631424382291869182459486134455),(1533,9187334333254019203238),(1534,1148521271623344298),(1536,117579473290164895983525910),(1537,3023205),(1538,13171484235866900537385),(1539,855786745484386458),(1540,18740564065547416613601300),(1541,12544222869319833788441),(1542,633900564638729786918658711745),(1543,195720317935661),(1544,7084410014100092207259),(1545,140201558532279),(1546,12544200348022088310821),(1547,1148554809076883643),(1548,9187528014428490023111),(1549,1153061708111863998),(1550,29319919527918514207105049),(1551,75264229467180991491211424),(1552,89464679908407982143356964),(1553,1153058408301404313),(1554,1121520016770474165),(1555,66527701671977),(1557,1062978720179380399),(1558,1148554809278423230),(1559,8191322758109136625814),(1560,186922681475101),(1561,186922681638989),(1562,8006855319020033523863),(1563,544996034964021289),(1564,140202833617055),(1565,1153061707037786271),(1566,1540282755446136863),(1568,68010268698602296349024441),(1569,1616823056242884630),(1571,990912328840544404),(1572,9187564034978299257016),(1573,8818399453978650075290),(1574,12618009845614806229017),(1575,1121523315305283753),(1576,1148550412104376539),(1577,9372022455321329320094),(1578,1148547113099706558),(1579,1540282755446251587),(1580,9408924972110828609702),(1581,77682892866741631346016448),(1582,15975263202939601338387),(1583,8781695141206178521257),(1584,435612606518855088112360182187737722634268),(1585,13577312605487772540976),(1586,111225344864155832655814697),(1587,195728975241289),(1589,1148550412104114359),(1590,1148548761762881719),(1591,1013430327111508121),(1592,1148550411768807614),(1593,1148547112294277310),(1594,71335294344912241560273103),(1595,8892393622247847977167),(1596,1148554809278374072),(1597,84628386424216047893815318),(1598,140754602934335),(1599,12618036870511374032969),(1600,13245334258707493216329),(1601,84628017358724685541613588),(1603,2804202359321729925138),(1604,583984031526542935203597562128912775413827),(1605,106390158108042179646234701),(1606,14093884489945752018975),(1607,1148547113099509926),(1608,544968543952085028),(1609,1008927823371681944),(1610,9445602264932790018197),(1611,103916332368027),(1612,64382716206256697879199880),(1613,8006846305223574782101),(1614,8855491124151589601401),(1615,995399983804268701),(1616,1121523865061089433),(1617,616564567499791583493427069064),(1618,633902377031177381452388286616),(1619,8855491124149307170868),(1620,103915929665685),(1621,7896156824236415303832),(1622,12986944728738130567197),(1623,11437274093764252966950),(1624,544997684500004920),(1625,11437846119095172792358),(1626,1153061708312879279),(1627,1153061707843117231),(1628,1153061707239137439),(1629,1153061706769375391),(1630,8781695141208057569449),(1632,7859159754946901352601),(1633,130306960498860),(1634,1121517267924459716),(1635,8744675526429528965284),(1636,112162871140533),(1637,918837140670292132),(1638,129758144315579),(1639,11437945196087818256446),(1640,1153058409375260841),(1641,1153058409979240617),(1642,8117540287063797440665),(1643,534854781291855223646099546248),(1644,103371053648289039773073463),(1645,130870389374329168530317337),(1646,11806407135271785529389),(1647,66528037658660),(1648,96718234826097957221507104),(1649,1657386792527847503),(1650,8191322759759008047254),(1652,1121500773102297254),(1653,9187442420744721776791),(1654,34155733495842075348115481),(1655,124258908299445),(1656,7527140881267734954138),(1657,11073953900),(1658,1657386792662163504),(1659,1071984270166999209),(1660,1071984270166999211),(1661,108209708004933900502941736),(1662,1153061708312879291),(1663,124258908332213),(1664,229254349103172),(1665,8117526774615043678356),(1666,1071986469458690215),(1667,6678523088336269287572),(1668,7822248250201748045976),(1669,1148520721666203814),(1670,124259244089522),(1671,11363487116369903132708),(1672,2793753),(1673,8080529691030267969695),(1674,8560262141533687939208),(1675,126457461932231),(1676,195720250826797),(1677,8191327264458147291295),(1678,131405465313438),(1679,1153061707239186583),(1680,70124745022643199228035208),(1681,1523819),(1682,8855513644349823500479),(1683,1785915),(1684,1153061708111528111),(1685,1153061708111790287),(1686,1153061708111732943),(1687,1153061708111470767),(1688,7010591510958326538409),(1689,8191327264458147094681),(1690,8265141264549907415237),(1691,72543814318142300389785809),(1692,109958746873937),(1693,5030592245342030360152408197726389),(1694,8191340772507713487006),(1695,7084410014100092207255),(1696,837761893560393765),(1697,128657693196491),(1698,4058770141606545367113),(1699,5050797892083890572844701569441844),(1700,9187491980683735875782),(1701,5192893617573557357036902855041192),(1702,1153061708514418895),(1703,88255385108873683681992741),(1704,8191322759759008489673),(1706,2081002),(1707,102265051635863),(1708,1148544913472209071),(1709,9187550532427431878822),(1710,71032693923596414051778719),(1711,119860459299015),(1713,8154307658476785385629),(1714,1148550411902861468),(1715,6287846589754574833312759378591799),(1716,6287846589754574833312759378567223),(1717,130857723322570),(1718,549710061984640715829470773400),(1719,2080986),(1720,14093884489946221781047),(1721,1076489517652336818),(1722,67103316034430050258829470),(1724,995401083450245292),(1725,633902376736029476273035395222),(1726,8744603467186022228116),(1727,968391031027835033),(1728,121510733455532),(1729,631422266376505427579788320926),(1730,9408879922918737649830),(1731,1603450795893104685),(1733,855787295844221101),(1734,72544330885518759822844074),(1735,112163139592379),(1736,13245226151423164997673),(1737,1153061707843092655),(1738,1148531167630712990),(1739,1121499673456427177),(1740,1148554810352115913),(1741,864791194214801465),(1742,1121513418693992617),(1743,1121518367436087494),(1744,1071985919098699943),(1745,71032583247640519694049452),(1747,64080005230596461482508444),(1748,1148550412171067550),(1749,9445881516148173267102),(1750,419274400994075149621299616567896236793881),(1751,1044933531653185672),(1752,72846488553457668425375913),(1753,65289373785574160406356118),(1754,77078171666487937311948992),(1755,140203773452446),(1756,855784546662473897),(1757,1148547112495603902),(1758,9408839389971127525534),(1759,140203907735710),(1760,77078171666480240596091070),(1761,9408924972110560370878),(1762,633898146676441610717519790248),(1763,16040845503),(1764,17047544035),(1765,5192851523077163221408974619508888),(1766,179775251775516),(1767,9408668240539762811033),(1768,9408663729243554046105),(1769,8117526774614708134039),(1770,7010591510958125162646),(1771,7969952822025031942296),(1772,7010587004609718722710),(1773,67103463608385388982788270),(1774,99140772654444857224904745),(1775,4169459615445604016169),(1776,1148548761964175519),(1778,1085498917608079518),(1779,132507192090782),(1781,8634067138824910708890),(1782,66196289538246061134823594),(1783,9371810785588482990238),(1784,842270998262964375),(1785,596759038692808011505621967018),(1787,4665513821213146603180123837759652),(1788,614090803668666511792611557433),(1789,65289816507438526035574920),(1790,77380661281220939132428446),(1791,1071983720075509958),(1792,195729177788484),(1793,8670956116224333275310),(1794,128650981548068),(1795,8781505959783715651753),(1796,139653010866271),(1797,229264282435652),(1798,233661656842278),(1800,11073953860),(1801,990912328102305951),(1802,2080954),(1803,102265185853589),(1804,112162334089372),(1805,1917114),(1806,112712828297402),(1807,1062978719843868847),(1809,1387214250830102696),(1810,8302025745497400500383),(1811,1693459025222631545),(1812,9482747978301123821749),(1813,16108044397),(1814,13208377722364716572713),(1815,4464621031424040296501),(1816,990912328840503455),(1817,103371791689222865969561694),(1818,70730351792736862400528581),(1819,71335294367429689068732603),(1820,7637816842660053696670),(1821,7527140876319328600212),(1822,75263823593768775060996251),(1823,824258248618221716),(1824,576947161807529617883995259038),(1825,589330793994158900944882360507),(1826,918837140468826260),(1827,121508854186139),(1828,136353669677124),(1829,8634062630276407222431),(1830,75264524673640661775818925),(1831,14832697541),(1832,31133049908331339910987799),(1833,13208949749344905117896),(1834,824258248953856148),(1835,995395035397914781),(1836,123709890977964),(1837,594280739175997867031116865589),(1838,72544035543945052127920296),(1839,5152326321881675633144492010692775),(1840,1148540515224502446),(1841,75263454537274166670090396),(1842,1148538315999994054),(1843,918837140468899988),(1844,75263712913305982071062686),(1845,9408924974858399916207),(1846,15772303547),(1847,113262516986039),(1849,999919527893991621),(1850,1013430327111753878),(1852,8523251546600273993878),(1853,16643883076),(1854,7600914343464887795870),(1855,1540357530760839262),(1856,1035945575462150238),(1858,959372836052836505),(1859,1148554810351902895),(1860,8117553796212875280533),(1861,71939794188739549450199195),(1862,1071986469458526366),(1863,131407344656581),(1864,77378373754336014710988969),(1866,8302021240249378316486),(1867,6936804533563976687785),(1868,1013430326977437892),(1869,631420150387336677060953809086),(1870,64684541936387270565503134),(1871,64685132263725575643144350),(1872,31133049908331339441225751),(1873,819738703185780789),(1874,1062978719843958959),(1875,8338730058269267935401),(1877,1071983718733234334),(1878,66526158290973),(1879,1076484569916891300),(1880,7785453845094555959446),(1881,9150449853405433585832),(1882,69521425950599286816833686),(1883,9445881516151193452734),(1884,986400480124199067),(1885,591806371361659411921072644255),(1886,1657386792661942317),(1887,128657894359136),(1888,41210124826677110246101892497390469272),(1889,1914156299832590446),(1890,72240918636317558076326038),(1891,1612415124798767214),(1894,846777347407683748),(1895,71032730758520171645927582),(1897,950363987530563738),(1898,8191322758108935348379),(1899,15680092790760046665753),(1901,1013430877136019658),(1902,77077507489113596361244862),(1903,75263454537274166670033052),(1904,1022420481654276244),(1905,66196547842207636906147996),(1906,1612420623698288710),(1908,589325654989379256912983703718),(1909,117661166788679),(1910,66195773024908397774209179),(1911,999919528095088794),(1913,4807512974987410561600737579991194),(1916,103366643761306),(1917,8191349784655307554973),(1918,8080633281519486935193),(1919,70730462473201304254800026),(1923,77380144799411771832705225),(1924,105563922063512),(1927,129205368479805),(1928,71334925378498971968291012),(1931,195729714479181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x622060c51f1ae1 0x340a123c1cb038e 0x131424242a588d6 0x1aca192c46b055f) (w 0x140c49943bf9052 0x4fc1be891d0036 0x267c4e687dd0b0a 0x161224fc681101e)) (q (w 0x311a25cc587123a 0xfc48e45039d12 0x1c4c51f81568a47 0x2f3c47f45258e7a) (w 0x1b92294c6050c8a 0x104383452b9912 0x16440ea864a8a87 0x154e4a488070c0a))) (q (q (w 0x17c02e839d19f5 0x180c5ab80a718ba 0x154c101864b0c9e 0x1cfc3a987910d52) (w 0xdf41bb87090036 0x252409f85850972 0x206452c89cd100e 0x29e33f880f102a)) (q (w 0x3142152c04b0549 0x2d2a1bec0170c32 0x159650e85538b02 0x17540928eb30485) (w 0x36440f82930b02 0x5c30c856501ae 0x5a2b2c5b706fa 0x359234eca1d0aa6)))) (q (q (q (w 0x304c63846a187da 0x137412286a9857a 0x31dc2ea85d3024a 0x1a7406b80d90b02) (w 0x5c30c85b70aca 0x514122456586fa 0x1b6e1bd88ac8d3b 0x22ec27b85651416)) (q (w 0x1b0c19687a88acb 0x1b442c085d309ba 0x159600b86190aca 0x5c36ec6191739) (w 0x170406f80230e2f 0x1afa06fc5650106 0xfb43968e430cca 0x1cf604186190046))) (q (q (w 0x5c39e831501bd 0x6ac35740df8aca 0x37e06f801f003a 0x235218ac9411159) (w 0x39c213883b06ea 0x232455189fb144e 0x203c4cf88dd115a 0x20344ff88151292)) (q (w 0x154a1bac67f1b36 0x2cc2213c0170e2e 0x49406f80491c7e 0x5c30c85810baa) (w 0x1aa457140df884e 0x37c11087a90a8e 0x16042ea8c77024a 0x341a06fc0170c32))))) (q (q (q (q (w 0x154e0248221028a 0xdd22b2c6db08ed 0x22742c98cdd03ba 0x237423883930b0a) (w 0x90c16d8315115a 0x267c4e68565006a 0x206437e88151292 0x22ec33f880f1192)) (q (w 0x31c413282910606 0x5143d4854715c6 0x154c26b8e650442 0x31dc06f85b70752) (w 0xdf400b84270b02 0xcb42a386c281bf 0xdf636887a906eb 0x37e00b861901be))) (q (q (w 0x331c12180490579 0x2c435789e5024a 0x17bc58f821f05e6 0xcec01640498bda) (w 0x154e2a086bc884f 0x2cc435f8d4d1825 0x186406f865f0092 0x277c7674049802e)) (q (w 0x2c9435f86bd0a8e 0x8840a285810756 0x154c33080490b6e 0x5c30c80df0cbe) (w 0x1afc6a68d948093 0x197c024861906ea 0x8a024c01701be 0x1cf428140df8dba)))) (q (q (q (w 0x37c01083ed0a1a 0x37e041846b002e 0x37c281c01d16f5 0xe1206fc0490106) (w 0x17bc2f68503036a 0x12602480df163e 0x137414786771681 0xcdc3d440df8d72)) (q (w 0x5c06f8c71036b 0x255c35f40df87a6 0x396459a80df1a9a 0x2bb206fc0170c32) (w 0x2c43d485ed866e 0x1c5c00b80df0e7a 0x4c455e40df8092 0x18642c085d50ba6))) (q (q (w 0x31c419d8b308263 0x5c06f87a90a8e 0x1aa62a387a881bf 0x5c06f861906f9) (w 0x18640da828281bf 0x159445d41b5802e 0x3bc5a580db006a 0x1ea42c08b9d1d16)) (q (w 0x20c30c81310e5a 0x267c0da82f90cca 0x16dc00b867f101e 0x2372024c04901be) (w 0x15044648131944e 0x22b40248c710a2a 0x5c33f880d13fe 0x1af2024c0df0b6e)))))) (q (q (q (q (q (w 0x145409841b58c32 0x27fc46488ad036a 0x37c2db867f101a 0x5c30c80490aa6) (w 0x26ec6ca86c28093 0x186436883750a6a 0xdf600f86a08263 0x4c40da854508bd)) (q (w 0x1b4410a866f06fa 0x186406f85b70092 0x151c3bb4049802e 0x1c5c6c08da31212) (w 0x37e024846b002e 0x4c602487171b01 0x17aa1bece17188d 0x186409884ef0e5a))) (q (q (w 0x1242358083002e 0x5c35480df0cca 0xb2024c017036a 0x1aa402440df8416) (w 0x1b4465a4049802e 0x2cc4697802c8263 0x14542a38e810b6e 0x197c2a98d4d0d7a)) (q (w 0x6d602480170c32 0x1af22f5c3350505 0x6d456b86191276 0x6d600b80490cbe) (w 0x1af42a28cb50059 0x197c0da801706ea 0x12600b86190092 0x320a0dac3c31d69)))) (q (q (q (w 0x3ab438a46658216 0x1794290859303be 0x39fc1c989fb06f6 0x261c3b188ad0af6) (w 0x386a2bdc8dd1176 0x6d427a46a18092 0x1aa62a080f901ea 0x31c431386dd805a)) (q (w 0x11b42a085531a9a 0x1cb605a8a548e2f 0x3b0239ec6270059 0x53425084af0286) (w 0x219c1258caf00ae 0x2454235889d10f2 0x17044798681101a 0x391423f81d88eab))) (q (q (w 0xc0c3aa8d7f0292 0x5c4a38aff18da 0x14346c0850f0b82 0xdbc1f1870683b3) (w 0x554552871306e6 0x270c20c8a3f195e 0x21e443388c90726 0x227446a88ad005a)) (q (w 0xcd419b88e511ba 0x31b463888f30606 0x25321b7c6cf0ca6 0x171c551858506e6) (w 0x20344ff880f139a 0xe4c2c989fb0c1a 0x23241f1c8151292 0x1d5646e88ad10f2))))) (q (q (q (q (w 0x203448a836f1029 0x2324332883a86df 0x1dde44e88d510f2 0x3b3413282a9006a) (w 0x52466488491c8a 0x19fc40b872906de 0x360428681ad03b2 0x5c36786a10092)) (q (w 0x197c04186670ca6 0x76627b86ad0b82 0x1a021b7c3e310f1 0x1ab647283e38eaa) (w 0x224094812f0311 0x19ec24e806d0116 0x13b41668d17036a 0x11b44a38aff09de))) (q (q (w 0x23941f1818998da 0x31b4333804911e6 0x170400b86a10ca6 0x62469d41b583b2) (w 0x1aba0c4c01708d6 0xcd4167802d07d2 0x251c57f84ef09da 0x15ec46a43e388da)) (q (w 0xf8c472857b9192 0x20344e6894913fe 0x19fc3fb880f102a 0x17040ec81b50312) (w 0x20c33386cf0092 0x5c35086530cbe 0xb41cf8d748313 0x11b44a38aff066a)))) (q (q (q (w 0xe640f041b598da 0x213c13981530b26 0x237444e88c910f2 0x16dc1d7865318da) (w 0x6d400b88151292 0x194c35081890cfe 0x27fc7194189802e 0x17045ed8755101a)) (q (w 0xb945e68234836b 0x315c1bf878d0036 0x346461389890bc6 0x219c464884f12c6) (w 0x150428a889d11aa 0x23941d7846f16be 0x27fc3eb81b50b6e 0x203440b89cd13a2))) (q (q (w 0x1a84024867f101e 0x151c2a285150d9e 0x5c0c486b90a82 0x34644c3830a836b) (w 0x3c5c4278b0914e2 0x22ec46a88671192 0x2d7c47288dd113a 0x1f5c74083af0b6e)) (q (w 0x27344e8894913fe 0x203c40a880d102e 0x12432181b50cfe 0x6242a085150d9e) (w 0x137c5cd41b5802e 0x11ac305867a83b3 0x5c35c85470a8a 0x15ec16441e1843e))))))) (q (q (q (q (q (q (w 0x20544a4880f139a 0x8d633f880d13fe 0x2d8c38480e51731 0x125c1448425130e) (w 0x232478b884f195a 0x237444e88bb11aa 0x1bf411a85b711ca 0x27344a489ff0fae)) (q (w 0x205440688171032 0x8a40f0867f101e 0x62428a8541036a 0xafc02480170d9e) (w 0x88c6bd40498d42 0x62656b802c81cb 0x1cf435e41b58d42 0x1a8463883371a9a))) (q (q (w 0xb20f0c0170092 0x15140da42359a9a 0x5c02481e10a8e 0x151c2a281888093) (w 0x7861998daa836b 0x22b44648a8d13f5 0x2524350832311ba 0x1c5c2db867f102a)) (q (w 0xa2600b80490da2 0x1b0c43c85f914fd 0x20544a481b5142a 0x1b4446e884f0cfe) (w 0x5c35083230512 0x1a9443f40498092 0xa2658f8c76836b 0x23ba164c5211205)))) (q (q (q (w 0xfbc03b40498092 0xa2477d890880ef 0x189c2f5430b87de 0x3a146e543e39276) (w 0xdf4511442585d6 0x311c07a8e1686fb 0x39c296457b9446 0x3ac06380b48b6f)) (q (w 0x2b744a58a488b83 0x28b443345e38726 0x18bc6b5460b9176 0x2972333c3ef002e) (w 0x202a350c01f082a 0xa433386a10b02 0x5c1f7862f0092 0x121e70b84868ccf))) (q (q (w 0x1ee2357ce0511d5 0x199c70d473d801e 0x1b7619586dc8ccf 0x16042e5835d1a19) (w 0xb407984f51dde 0xf1c36e8aff0c62 0x11ac25583c31cca 0xf1e196802c86bb)) (q (w 0x1d5637186dd8656 0x1b1a3c8ce4106f9 0x89412d47938dba 0x5044c44297852e) (w 0x1e2c388837f0076 0x6438980a50e6a 0x20340aa894d1206 0xe6c4038b910b22))))) (q (q (q (q (w 0x20544a4858f0732 0x6646488d50cfe 0x37400c829710f1 0x18c42c8802d029a) (w 0x36040d687930bf2 0xd0423783af02da 0x20544a4888b11d6 0x1b7446e835d0cfe)) (q (w 0x21e40d680188077 0x37405782970046 0x18c42c8802d029a 0x13b41f686c70bf2) (w 0x252436e803b1446 0x2374445867f102a 0x1b8c1a0835d11d6 0xebc2de816d002e))) (q (q (w 0x11bc33380490b76 0x141c3c8403b88d6 0xd7607a86c6814b 0x20c74c40a5814a) (w 0x11ac28384ed0b96 0x5c01d89ad014a 0xee70d80490b76 0x199c00b87550d8d)) (q (w 0xb0455240a58092 0xddc60a826d135e 0x1a76151869c8583 0x11b427780f30785) (w 0x29c022847a8e6b 0x36413c869d10ce 0x144c41d80b901ae 0xa5c1f6806710f2)))) (q (q (q (w 0x13642368761094e 0xd041d7816d0d56 0x13dc46a88bb0b8a 0x1a74007835e814f) (w 0x219c41d82a3028a 0x21e448182c10072 0xd40a680dd052e 0x39241cd839908ea)) (q (w 0x245427b80a71192 0x5341c688bb1116 0xa8e0d8864a814f 0xb0601985e914b2) (w 0xe6c1cc88ff129a 0x29c0aa87351192 0x163c0a6829710f2 0xb42c88b9101ba))) (q (q (w 0x237444588bb11aa 0x2744403894911d6 0x20544068819133e 0x18c435b867f101e) (w 0x16f400b80a50bf2 0x1b8c01d86670b76 0x10a2052ce1b0092 0x3e404f40a79bc2)) (q (w 0x70417e435f81de 0x2acc43c4429925e 0xc0c354802d0672 0x15c2c785f90d8e) (w 0x12c473284a1071a 0x20544a488dd08da 0x181a23dc80d122a 0xddc50587391b0e)))))) (q (q (q (q (q (w 0x21e41398d670176 0x15443638303014e 0x96c148894e814f 0xb46e882251076) (w 0x35a443c8e1b0c62 0x163c2c88399029a 0x136405385f90d6e 0x227444588eb02da)) (q (w 0x3c5c4c388dd0da6 0x27fc37e847b1192 0x267c4e88949122a 0x20544068819139a) (w 0x199c2de85bb101e 0x227401d88bb0092 0x237400b80a50da6 0x1dc4016403b8cfe))) (q (q (w 0x7cc23686a912e6 0x29e3178e1a814b 0x202a23dc3991299 0x1af400b466787de) (w 0x12ac73247358076 0x1b040f984268e73 0x1e2c1bf85848eab 0x6600c87130bd2)) (q (w 0x9e44338efd1075 0x6418b8aa50306 0xe646b4894d02aa 0xe3439c88c90736) (w 0x2345c885910b1e 0x27344038949122a 0xebc4078815101a 0x19fc23788dd11aa)))) (q (q (q (w 0x17e4053875510f2 0x5b42dd80170e6a 0x124475803b0b7a 0x29436040199116) (w 0x148416088fe814b 0xe6c1cc894d092e 0x21e40aa80a51192 0x16442c780a70eaa)) (q (w 0x27fc35e85f91722 0x203440c88071292 0x6445d867f102a 0x23ac46e888b11aa) (w 0x6601d8049002e 0x18c401680dd0a59 0x5544a68e1b092e 0x29c1cc875510f2))) (q (q (w 0x27fc4c385910b1e 0x232440a880d1292 0x1af42fc80a50cfe 0xec00c855111ba) (w 0x5e00b86ab09b2 0x1f0200ccbf90d8d 0x10e43b8403b87de 0x39646ae84ec814f)) (q (w 0xc5e3178b2e8583 0x18ea2ddc4b500d9 0xfca39ac029004e 0xa4c03747399c3a) (w 0x1e4e1fe8be88ee3 0x1e560e580cb0045 0x1ee66538cf510c5 0x38e23e3c3390d8d))))) (q (q (q (q (w 0x199441947f78052 0x220443d886b10fe 0x23042fd88c48ccb 0x20ce66f8886903f) (w 0xfca479cd250d81 0x28d444b490f886a 0x5c477494190c2 0x18401f8c08802f)) (q (w 0x1cee39d81409297 0x13d24a7c0470a45 0x34921a1c4ed0686 0x1cd41ba4997814e) (w 0x30e061860686eb 0x265e35e89970d81 0x213c44e85e310f1 0x29722f1c88b115a))) (q (q (w 0xa400f850907d2 0x127468b83429377 0x11cc061847693cb 0x279425040c3933e) (w 0x48c655447388da 0xd409b89ec88ef 0x27961bd823f047a 0x342202ac50b00a9)) (q (w 0x13345b4447788ee 0x27de256847293db 0x3852508c9c715b9 0x5c511ce1b1406) (w 0xa54503847694ab 0x1b3450a4a5d9686 0xcac196892694f3 0x2a8e36686c10d7a)))) (q (q (q (w 0x39f409180651a11 0xa54609874917f6 0x1a843334ab3843a 0x18bc1f78317157b) (w 0x2d0c33a8ab30052 0x3854551889d14c6 0x23ac4458017109e 0xb8218bc8d514aa)) (q (w 0x25dc2c289fb0372 0x1e643cb89cd12f2 0x2a9c4d0851d0a42 0xdec1c9844b1792) (w 0x235446488eb115a 0x16e418b8e1a85c3 0x295400b88bb05c2 0x29943f38a7e862f))) (q (q (w 0x17a42f380c28f33 0xdec4fd8ac90fd2 0x1f9e6c88a7e8187 0x30944eb889d10f2) (w 0x22b42dc84c9109e 0x1b2c35e85f90186 0x23ac45d88c91c2a 0x136418b85511116)) (q (w 0x90a18bca55002e 0x38a24d0c1c5038e 0x19ec36685810e72 0x8841a1839f1a3e) (w 0x16fc25b83c3093a 0x1ce6236801714aa 0x1af43548d2d12d1 0x11cc34586c1132e)))))))) (q (q (q (q (q (q (q (w 0x295439c85b90d53 0xc5c70a846d002e 0x93e127858e862f 0x5c239868b132d) (w 0x25a62358b428e73 0x11ac28384bf0909 0x17f42fd88e6932f 0xc5c4b48e1a93af)) (q (w 0x298e1538ab6862f 0x208433d812f048d 0x258c05f42478442 0xb8445d40bf91e2) (w 0x2b2620a85f69043 0x2322305c60b1075 0x23ac45d88ad0186 0x23ac30088f095ef))) (q (q (w 0x22b446480c30c03 0x345c71e4b0991d6 0x2c6623684ef09da 0x5dc4c387a317bd) (w 0x27fc3bd8309060e 0x27444ea86f91292 0x80416e875d0eae 0x258c44e87cb04f6)) (q (w 0x213c46a88c910ce 0xebc2dc888b11d6 0x34b421348219042 0x11cc34586c11a5e) (w 0x2ed239cc0170e72 0xb43468b238672 0x1ac24e839f1a3e 0x11b439c83c3096e)))) (q (q (q (w 0x17e457b4739802e 0x26643178e2a95ef 0x213c433889d0eaa 0x1af457b85b91116) (w 0x1ce441085510d96 0xc5c52a84d914f2 0x30a57bce15002e 0xb842a886cb14be)) (q (w 0x23ac45d88ad1192 0x385400b8a5509b2 0x22744d98cb294bf 0x9a40a98e1b1546) (w 0x222c427887910ce 0x385400b8a5f0b72 0x5a4d9c31715ee 0x222a354c46d0d52))) (q (q (w 0x1b3472e4a5f9cb6 0x12dc24e8d1f165f 0x11b435485b90786 0x5c70a8af71366) (w 0x1cca1e1c31714aa 0x141c4cb879117a6 0x2344cb473388d6 0x1fa464089cd11aa)) (q (w 0x23c4464839313d2 0xf0c52a88eb115a 0xdcc55249b3802e 0x27343b6858506e7) (w 0x1e424f4c7e90fe2 0xeac21e4af79c62 0xb428683ef08ce 0x239419c833b15ee))))) (q (q (q (q (w 0x1ccc2fc85fb0d8e 0x23ac00b83c31366 0x2f2c2b04b4b94aa 0x3af42c187750466) (w 0x23455384470c92 0x27443cf87d7100a 0x1fa43f787eb139a 0xb745a589fb049e)) (q (w 0x5b42358a79113a 0xc5c43383930b7e 0x235422588c91116 0x5c1e189b30e66) (w 0x2364568a5511d6 0xc0c20c826b13d1 0x38ac6928e531076 0x2a8c5b386c10d7a))) (q (q (w 0x8ce46488ad0d9a 0x1e7448a8373154d 0xd4117875d0eae 0x1a2c57b8e4f0916) (w 0x17e430186bd0d8e 0x232439988eb08d6 0x99c16e8305115a 0x26cc4458233113a)) (q (w 0x21e400b8a550786 0x93e18b8867011a 0x343c55385830c91 0x1fac4e8879f100a) (w 0x93c4fd87e90fde 0x21e4119889d05ba 0x219c46a844b011a 0x222c47588ad1192)))) (q (q (q (w 0x295400b89b30e66 0x1e42046c3c3062e 0xf2c60f89ad01d6 0xb2119c5071d32) (w 0x18c40a6883b1b9e 0x1b1c0b887a30d1a 0x1be43bd8c730d82 0x1d744e88e2b0606)) (q (w 0x266410082dd13aa 0x29e444e87cb04f6 0x38b2127c8d511d6 0x2a8c54488e50fd2) (w 0x93c43c8a5f04d2 0x23ac427886712c6 0x16e41198e151116 0xc5c52a808d0986))) (q (q (w 0x23600b83c308d6 0x1aa468f85b9165d 0x25d46cf8e150e72 0x295400b83c3011a) (w 0x18bc3aa4017862e 0x1e043d1408d8d7a 0x80446a883b1bba 0x1e1c657423391d6)) (q (w 0x5e00b88dc849f 0x161a18bc20113a9 0x239c2ef8a651806 0xf0e2678b6886e7) (w 0x39fa1e5c2951a11 0xeb41ec44479c12 0x1cce15a86988d53 0x260c39cc0c900a5)))))) (q (q (q (q (q (w 0x11b458c878189de 0x5c34c84bb096e 0x1e7e0e580228f0f 0x8fc1208e1d0f29) (w 0x280c70d47958e72 0x3e475a84f48f47 0x11b425b802d01ea 0x35e46b185129307)) (q (w 0x1e5427a8a1d080e 0x1e0610e84770f02 0x80412e8daf109d 0xd3402b800503ee) (w 0x1ca43bd8c7b00fa 0x8bc43c875f13a2 0x42c13e8303060a 0x22ec00b8ba9008a))) (q (q (w 0x219c16e88eb11aa 0x133c17047959116 0x2f424d9c8dd0976 0xd2405d800d05be) (w 0x1df45b0807b1396 0x1dac3b3899f0e52 0x250c02d83af0eca 0x42c47588c905c2)) (q (w 0x9c418288dd11aa 0x91409b897693ab 0x27743e980350fbe 0x112c1bd8d790ac2) (w 0x1e1c45684f7143a 0x235408588eb1506 0x22ec4d9883b0f2a 0x288c44e80170d32)))) (q (q (q (w 0x27543c08878848b 0x26cc41d8795048a 0x222c51180170d32 0x213a122c89d1176) (w 0x274414f877b19c2 0x114182822f10f2 0xb74132810b1752 0xad415087888f03)) (q (w 0x222c16e87811076 0x1e06475889d11aa 0x20ec1828a1117a9 0xaac1568879109e) (w 0x9143c08867052a 0x22ec46a889d11d6 0x916511888b11ba 0x38541228aa31c35))) (q (q (w 0x99c1358834848b 0x1e561388a4c8f0f 0x1a6a4bbc2950d29 0x277636c84cd0566) (w 0x12846a486cb1a3d 0x23aa259c46d0966 0x132445680c30f46 0x1b2c35e85f90d26)) (q (w 0x9142a8801709b2 0x232470a88dd1176 0x1e8e2598e148187 0x21e4427896312f5) (w 0x9143d180c292f7 0x9164e387948187 0x2e223d1c7f70d8d 0x2b9c1a688ff03fe))))) (q (q (q (q (w 0x27444ff87d70ef6 0xc2418387570ebe 0x9f45d48a250f6a 0x1d7e16e810b008a) (w 0x1ed63c38271105d 0x1a6a4f4c2b50d35 0x27a2508c4cd055a 0x9ac49b49e9899a)) (q (w 0xff43034937808a 0x288e36686948c0f 0x260a512c3a91321 0x1af43608d4d0c4e) (w 0x22ec3c088669307 0x2cdc4e38b208f03 0x29362ef8608938f 0x22364498897111a))) (q (q (w 0x183c52ac1550b21 0xc4c30986b28c1f 0x1c1c3d2852a8627 0x2d846c385230036) (w 0x8bc5cb8523807e 0x14741f3422f946a 0xf9e38f8719092a 0x1642295c60311fd)) (q (w 0x156a0eec60503ba 0x1b92309c521020a 0x2e943838603072e 0xe5e6c384b90bce) (w 0xdb225cc1cf1985 0x19d4757436d87ee 0x23ee11488fa8e33 0x12ca1fbc3f70841)))) (q (q (q (w 0xd043da44218a62 0x1ed62c08b4c8967 0x44251ac57f14ad 0x8846cb41118a7a) (w 0x2a262548e9494af 0x17aa4ebc58b13ad 0x7450745eb8c62 0xa9628782a4941f)) (q (w 0x360a4e1c27f1385 0x15043b04aa78b52 0xe2e241838a8ec3 0x78a0dfc021037d) (w 0xc9c14b41e3863e 0xc2e2a2830a852f 0x3032193c50113e1 0x173449649f18dae))) (q (q (w 0x24b60d58d8c8b9b 0x3a72573c57f1bfd 0x7420d4af7804e 0x93e133824e8837) (w 0x27258cc27d173d 0xa9c6a3409d898a 0x2d2e4a98df6965f 0x36b23c2ca270f09)) (q (w 0x9f437d426b84d6 0x387c2048d5e8df7 0x169401681eb0bb6 0x1afc07e8b4d93be) (w 0x1af429a857d0a76 0x2d325b1c6290d96 0x306c4f186bd0a96 0x154e31485530afa))))))) (q (q (q (q (q (q (w 0x11da4ebc64313ad 0x1ac6de447788da 0x276007809c93c7 0x272a5a5c2271695) (w 0x30c47749cb84de 0x2da62f48c0e969b 0x2dee3848b89177d 0x2c9a5cbcb6116d2)) (q (w 0x2482593c4cb08ba 0x396423a8933035a 0x16d4335492189ee 0x16cc2678ae49737) (w 0x2c643138a8e95cb 0x227441d802d05ba 0x1b242a3854511aa 0x273454280e29633))) (q (q (w 0x1eec0f281eb1c36 0x189c1bd8a270d7e 0x2b94464802d115a 0x151445d85151632) (w 0x28645a686c90a8e 0x16e466840e39116 0x17ec2ef8a409633 0x23ac3af883a9483)) (q (w 0x1d7e46a889d1192 0x22ea5cfc27d1061 0x22b23afc0e30ebe 0x1e245e489b31602) (w 0x8a446a88eb0f02 0x26cc34c478185ba 0x8a43c082a11042 0x17ec5264781913a)))) (q (q (q (w 0x1d7c3c088c88f13 0x2d3407188bb0a2a 0x189c35f40e39116 0x1e06195875f8d92) (w 0x208615984cf1891 0x1b7435f86311c35 0x151c2a286cd005a 0x2e961958d28949b)) (q (w 0x38c4458a4d1431 0x19aa071c8dd169a 0x2e6a56fc67115be 0x445544b9b8416) (w 0x1176264845d1556 0x38c555c5351431 0x16e434940e3969a 0x38e071888a969b))) (q (q (w 0x23ba57ac2b115e9 0xa746ea40e381c6 0x28fc48084949753 0x2a4a5d8c91513fe) (w 0x21e441d815300b6 0x1a5413288c9109e 0x2ed63648ae50b66 0x2ed42f1c5e31191)) (q (w 0x2ee619c875e976b 0x17743354bbf805a 0x296c5df8bb49797 0x151c2a2851510ce) (w 0x2ed650c86c90186 0x270426789d51075 0x1e1451e85f293ab 0x1c7c3be8987179b))))) (q (q (q (q (w 0x1dac3b386f91292 0x80456e826f0ed2 0x2408285f295bb 0xed42af87950c06) (w 0x1e743b687d30fda 0x1f0c3de83930896 0x275473f88ad0f7e 0x21e40e98add109e)) (q (w 0x2274433802d11d6 0x2c8a004c8c911aa 0x24433802d052a 0x151c2a28bb50a2a) (w 0x29d43ca40098186 0x253449245f394d2 0x22ec0048a1893ab 0x151c5df400981c6))) (q (q (w 0x25244f340e38a8a 0x244454add8f7e 0x2934061400991ba 0x26004888b1432) (w 0x9c43ca87231905 0x2447747238216 0x222c55580c28013 0x1b244ab86c09433)) (q (w 0xb5c0d583f2949b 0x13bc27a8407166a 0x1b7c1444aab8166 0x398452646df87de) (w 0x293674386c91a9a 0x2c2a591c67d0012 0x2cc6f24b0b8b66 0x12540aa8900976b)))) (q (q (q (w 0x1ef44998a3f195e 0x2a92499c7b10ece 0x1eb448a8bb10002 0x1c4c3d3844f1866) (w 0x184c18986b30c22 0x24cc3e988290ab2 0x613383111262 0x32bc1258ea10929)) (q (w 0x99c3b387bd147e 0x4143ab8c609263 0xb6c4a583491762 0x175400e80b11de6) (w 0x1acc2fc86110f6a 0x24c43be88290626 0x13dc27f85810356 0x190c18882670002))) (q (q (w 0x2ed45764001864e 0x443c8e6f0506 0x22ec44e8e090fca 0x232447888d511ba) (w 0x219c591867d0012 0x88c3e682628003 0x23c457687e489ff 0x153c07b861181fa)) (q (w 0x19f40048b230002 0xfbc30d896e8003 0x19f400488f10fca 0x2b22000c0011646) (w 0x2f1438346b3943a 0x322c1898c8d0e26 0xe6c3e988051052 0xe641bf43138fda)))))) (q (q (q (q (q (w 0x1d5e4fd858f1722 0x1d5c1cd85250f15 0x2bb2292c58f0b22 0x18bc4b747b58166) (w 0x17ac70147cd87de 0x24c63e6882992ae 0x1cca499c5eb0059 0x252e26787338b72)) (q (w 0x16e441d89b317e1 0xdc442786fb071a 0x23947008a991522 0xebc46e88eb11aa) (w 0x1d6c39287b10fbe 0xcdc3da46fb8fd6 0x2492591c02d154b 0x1eb42e4897903b6))) (q (q (w 0xc9c5e086e707ee 0x2d5c3a7876f008e 0x11e22185fb11fe 0x1e941f281970b91) (w 0x1c3c00d83990ea2 0x11c29083270fda 0x19240ff81f90886 0x1fd44028b910c96)) (q (w 0x239471586fb0bf6 0x227447582e11262 0x232446a88dd1176 0x19f400482bf09b2) (w 0x99454040478002 0x2c6412f883b12c6 0x53443c82230786 0x2bc44f38057129a)))) (q (q (q (w 0xe643ad87bd0fd6 0xb843f683130736 0x23ac4788e09064e 0x237445d889d0c02) (w 0x11c46a86e11192 0x219c000867d0012 0xddc01c82c88003 0x320c53484230b22)) (q (w 0x1c943de87eb0b0a 0x11d2023c05b0fbe 0x184c5ab80430902 0xc3c5ab41db8216) (w 0x112c4008b3c8593 0x301454343138bf6 0x27344cf8b968787 0xfde3fc870887cb))) (q (q (w 0x156a240c1050abd 0x30ec0164107820e 0x1bee6a686e792ae 0x1c96325877f0699) (w 0x1d3e2a383370d81 0x2d123b7c3990b1d 0x4e40bb477f8726 0x2e38087070016)) (q (w 0xd2a09cc22304b5 0x2d5a3d6c30d03f2 0x1ffc30a47df85c6 0x1fd66398e028c2b) (w 0x23ac456831311c9 0x25823ffc8dd0ff3 0x23c2400c5f71592 0x51452e89619336))))) (q (q (q (q (w 0x28224cdc0010dc2 0x87c1558ae31366 0x282645d867d0012 0x5ac0f781f115dd) (w 0x266c09a8a0914ba 0x410f81ab0dc2 0x24c42c0867d0012 0x37ca4cdc67d0012)) (q (w 0x3322504c61d0352 0xb405982d70932 0x6ac5048df30c36 0x266c504c21f0b02) (w 0x266e33e80090002 0x297644e891111d5 0x1922540c99b1aa9 0x1df440283490592))) (q (q (w 0x1c9402381f903fe 0x21e441d82710216 0x133c46a8501113a 0x17ec6a288ad1382) (w 0xb2646e88eb11ca 0x7fc3e981db0ac1 0x42c392804703f2 0x227443c883b04e2)) (q (w 0x11c2fd88e4808f 0x23743fc89c1099e 0x38ac16d82c911d6 0x11e46a80011336) (w 0x295c02383331049 0x19f400482ab1176 0x29aa023ca810002 0x2146368699085e)))) (q (q (q (w 0x34242a283e909c6 0x2acc33d82d91996 0x4ac091812f04ae 0xa541998d0b0e92) (w 0x454085f1043e 0x64cd867d0012 0x17ec44e8799109d 0x38ac042c87911ca)) (q (w 0x40edc8dd11d6 0x296a000c0471336 0x293454040478d92 0x2324000867d0012) (w 0x2c0fe87068003 0x2f0464583190e26 0x267c3eb874b1056 0x1fbc3f889490736))) (q (q (w 0x1fb402d80630fd2 0x54c5498591153e 0xa6c685400b84d2 0x53456e8af083fb) (w 0xa6c4de813900ae 0x9aa12bc8f1063a 0x1eec3e189d10e42 0x2c54427426b94d2)) (q (w 0x9ac41d82b30016 0x2f24456825710f2 0x23c470488eb0c02 0x2415f88dd10ce) (w 0x22ec46a80010cfa 0x19f400489310017 0xbbc4d9811a84af 0xc8c55b836306ce))))))))) (q (q (q (q (q (q (q (q (w 0x9ac41d42c98d9a 0xacc597826b90f2 0x1afc2fc82bf0592 0x145446e86cd0646) (w 0x235436683230d82 0x18ec0fe81e71176 0xdd435f85451a3a 0x2c36683230d82)) (q (w 0x433e800904ae 0xc0c3de83be8017 0x1ce441d890714d2 0x54c1818a7a83fb) (w 0x2c54092884f05a2 0x21e430082e103fa 0x8fc59d88f11c12 0x19f4004821f05d6))) (q (q (w 0x400588bb054e 0x95e09282d083fb 0x2cec46e81fd063a 0x19f4004821f05d6) (w 0x8620fec00b0002 0x288c0f183630302 0xa9c0fe86cd0646 0x240058b3b05d6)) (q (w 0x1fea005c0010cfa 0x4111831d0932 0x16120c0c67d0012 0x8542da85f91796) (w 0x1eec0d98a9f139a 0x2084456844706f6 0x1b5c4338e0904d6 0x433e8009057e)))) (q (q (q (w 0x22ec46a800b0302 0x245268d5511ba 0x22b20c0c00b0cfa 0xb5c39c882113ca) (w 0x8fc0058b3b024a 0x19f4004821f05d6 0x22ec0c08001054e 0x277c12f40019192)) (q (w 0x6060e788008017 0x6420fec1cf0601 0x345c276425f83ce 0x52a135c46d093a) (w 0x7cc31f42c9839a 0x33342ea813907de 0x13d2177c1ab1cbe 0x223444c431997ea))) (q (q (w 0x99c137883c8693 0x88c1978d3086eb 0x111e0978262877f 0xdcc43481370795) (w 0x214447389d71bbe 0xdce46f889f11da 0xf2e27a8d4309dd 0xa7c580449997ea)) (q (w 0x228c51988ce8c03 0xad4502467d91a2 0x102c23147258b72 0xc62205c3dd07b6) (w 0x11b424e84a11a2e 0x12841cf84989057 0x39b224cc46d093a 0x3554000885188da))))) (q (q (q (q (w 0x22b41bd81b290d3 0x2bcc16b488d9176 0x21a64348e149147 0x237e105815f0321) (w 0x1a4150800b16e9 0x239e25b8b008017 0x182647586091159 0x23b600f801d0bed)) (q (w 0x251c19b87b50e69 0x235430488ba9337 0x17ac57f8e2b0bf2 0x30c4cd802d066a) (w 0x26ce00088690a82 0x23ac456878911c9 0x1f3445d88dd11aa 0x21a42a080c31366))) (q (q (w 0xc8c36049b38002 0x1c5c4c18692937b 0x21a42a089b30d92 0x1a345d049838002) (w 0x2c3008d0b0022 0x214475400b896e 0x2c036872511ba 0x34741138d351c56)) (q (w 0xb419a85eb15fe 0x347c3648d371336 0x12dc73284a1073e 0x15040618c171306) (w 0x6000846d10d2 0x3bfc674801f0601 0xb4c72c81ab0256 0x88c19882d9180e)))) (q (q (q (w 0x5d443c400b8166 0x2374456883b109e 0x2c2446e40859192 0x384c230857282eb) (w 0x28c2230c0ef0052 0x19e473e8eb10542 0x13fc67581388e4b 0x4e611182d90256)) (q (w 0x22ea434ce591b45 0x1364000855102ea 0x260e1588e9082eb 0x46427780d11639) (w 0x19a24d9c5771e12 0x15b44c58eff0812 0x190407f86930ad6 0x27a466987b500e2))) (q (q (w 0x2cc01486d50b6a 0x219c49b883a8ad7 0x21e42b6c8c91176 0x19e416b893785b6) (w 0x19cc2b384ef1d76 0xc0c05986d50cd6 0x157600083870aba 0xb0433a86790225)) (q (w 0x1574108817f02f2 0x27a466986930d2a 0x40ba86d50b6a 0x5e600081750ad6) (w 0x39640bfc9371de5 0x27a466981790bde 0xc0c05986d50b6a 0x5e600081750ad6)))))) (q (q (q (q (q (w 0x15762da86d50d25 0x24de22d85671dfd 0x19a433881c91cb1 0x19042ae89370aee) (w 0x2cc2b580ef02f2 0x16d400086d50052 0x4b4168417982ea 0x70c0e681fd031a)) (q (w 0x142c72c82111656 0xcfc01684551366 0x27a40098cd302f2 0x40ba86d50b6a) (w 0x40ba86d514b6 0x634058817a82f3 0x7b468e82d905a2 0xb522aec0270056))) (q (q (w 0x7b42ae856712b6 0x16d436a8b9b0ce6 0x3b4c27745678416 0x12e44ac456b834a) (w 0x159e2b3856b1cb2 0x2e6c30ec61d1aa9 0x355249bc0010daa 0x159c0588937163e)) (q (w 0x16d44f480130d26 0x5d40bc80010daa 0x17d4058817e8acf 0x6340e68e590046) (w 0x314c6f78b9b081e 0x4c66985670606 0x436a85b513d2 0x5d40bc820b004e)))) (q (q (q (w 0xaac0ac819082ff 0x4c0bc820b02fe 0x5d436a85b513d2 0x89c2ae41798002) (w 0x1b5434985630ce2 0x1a4a0bfc20b0b6a 0x5fc62986710ac6 0x14dc016820b0026)) (q (w 0x16d44f481790a66 0x5d400086d519a6 0x158c0f8867082ff 0x5fc155869b0322) (w 0x14cc29b802d0416 0x16d44f4801302f2 0x5e60ba80010daa 0x5fe01487b50c81))) (q (q (w 0x85c0de81c705a1 0x1b5426686928abb 0x22b22b1c1750002 0x232445d88dd1a8a) (w 0x213c4d3883a8acf 0x1a6e45d88ad10ce 0x3b7a2b1c1790ac6 0x195c2fa89f5039a)) (q (w 0x87c207866b1992 0x396402981be8caf 0x2cac30d89b313ea 0x195c0bf802d08aa) (w 0x284410f81790aba 0x40ba86d50ac6 0x396477985f480a7 0x332416b8d4b0386))))) (q (q (q (q (w 0x6fe10f8dc508b6 0x6fc32bca090c81 0x14c19f80290166 0x436a856312ee) (w 0xb2029c17902ea 0x2c420dfc5330a6e 0x98c4d9866f0972 0x1574016806f08aa)) (q (w 0x1b5411189ed0016 0x106c58f45378002 0xbee1d582fa8837 0x15c22b1c965005a) (w 0x223249bc9b3099a 0x5e40df82bf0a6e 0x111a29bc00102ea 0x88c4f68ab900de))) (q (q (w 0x24dc72c847d111a 0x1b5429b865502fe 0x5e40df8053057e 0xbea29bc00102ea) (w 0x46416b8c1f09ca 0x27d42b181fd12b3 0x1b544f682230836 0x25622b1c4550016)) (q (w 0x85c0e3801d037a 0xb422a85630cde 0x1b5411189ed0016 0x155427741bd8002) (w 0x22322aac0b31dfe 0x6fc02982bf037a 0x6f6000817502f2 0x5e436a89ed0d35)))) (q (q (q (w 0x39b22b1c00102ea 0x190460f8e5909c2 0x158c19f802901de 0x14dc0de86550ca2) (w 0x40ba81bf00a6 0x34240948ab8837b 0x44f6829508ee 0x39644b28e2489c3)) (q (w 0x301c16c866f05e6 0x2cc10f855d152a 0x39640a383828a6f 0x3bc60f85090a16) (w 0xe0a29bc6d50a6e 0x14242858e59039a 0xcfc2ae89370cde 0x14de10f86d50a6e))) (q (q (w 0x155416b850b1cc5 0xb4664821f0166 0x14dc22d84550cc2 0x6f427081bf00a6) (w 0x40ba86d502f2 0x14de014865688b7 0x142c66482570705 0x14dc19f89370a12)) (q (w 0x87c270845b0caa 0x1b540df8053037a 0x3552029c1750002 0xcbc44641bd8506) (w 0x14c0bc82bf037a 0x98c51882d882f3 0x5d430e817884af 0x2c4731405380a6))))))) (q (q (q (q (q (q (w 0x5e610f8a9505a2 0xb1c25c840909e1 0x28246aa43839992 0x19a2029c17500a6) (w 0x1ed401684550836 0xfa417d445b837e 0x19c433482130bea 0x1c457c802d08aa)) (q (w 0x27744c781bf08b6 0x380a17dc0010daa 0x19dc33c81bf0dbe 0x8a146c28d0ff6) (w 0x15dc1d58115146e 0x1b5472680831cb2 0xa346aa411588aa 0x5d4000805305f6))) (q (q (w 0xb430d8d54851b 0x5fe0ba828d02fe 0x5d40bf861d0379 0xd5c72c857682ff) (w 0x115429986710426 0x355430d841b022a 0xc7c01681bf08aa 0x436a817f0642)) (q (w 0x450c805302ea 0x7f472f8d5480a7 0x2c4409c812f0162 0x88c150825b0016) (w 0x4bc23e8b4a822b 0x48c09583010ae6 0x98c0588f091622 0x14cc228806f09fe)))) (q (q (q (w 0x88c08a800b005a 0x39b208ac4c90c02 0x88c0d482d90e4a 0x4546aa80270056) (w 0x1cca08ac00100a6 0x14c4b080010992 0xc442b64139822a 0x15bc66b4175913a)) (q (w 0x3c4f482b51552 0x21e20bfc4c90b72 0x4e408a8f0f02ea 0x45647887e511e2) (w 0x227443383c3109d 0x17e42ee813991d6 0xfbc33a896f05de 0x17f409c41bf9cda))) (q (q (w 0x6fc6aa428d9c56 0xcbc19882a1005a 0x42648601022a 0xb2409a42ef80a6) (w 0x19d412a8ccd0356 0x88c73683ef037e 0x6fe198832f005a 0xbbc0df828d06e5)) (q (w 0x402984c90c02 0xac0bf41bf822a 0x3c15a835f067e 0x181c51d417f8992) (w 0xb8c3b2899f0c16 0x20ec0ba8b2105ca 0x23c444e887910ce 0x89c45141759192))))) (q (q (q (q (w 0x154426c817484ab 0x6fc08a83030002 0xa340bf8960851b 0x40298115037e) (w 0x14c26489c0822b 0x39f20bfc1150002 0x90403f8c1f0a66 0x142422b812315c6)) (q (w 0x96c12e81791992 0x132414a8699043e 0x15ca0bcc00100a6 0x48c271897d00fe) (w 0xe0c11e82d7047e 0xfbc23b8ccd0356 0x14cc14a821f1686 0x39bc2288d550002))) (q (q (w 0x14c264800b02f2 0x2582005c1150002 0x2722005c00b02fe 0x14c264800b0daa) (w 0xdc405f400b8002 0x4446e88eb0366 0x2f9415f86970566 0x2bd413b85dd00ff)) (q (w 0x436c80530992 0x38ac03f40bf8016 0x132436c8af5017e 0x1fe005800100a6) (w 0x14cc22883530d2d 0x1fc190831f005a 0x2c36c80530992 0x1ce416b407f8002)))) (q (q (q (w 0xda411f8125022e 0xbac15381e30432 0x2bd403f821f1676 0x2c36c80530992) (w 0x14cc4f8407f8002 0x1fc41085b308ba 0x286400080530016 0x2144061400b8002)) (q (w 0x3554000800b0a62 0xb640e38eec8017 0x14e1138ee905a2 0xefa03fc43107a9) (w 0x2e7a05fc02d053e 0x38ac2b341158966 0x1af42fc89570c5e 0x1b2c61684210a6a))) (q (q (w 0x400585350186 0x2c29a80c3149a 0x2541eb41178002 0x17c428580830232) (w 0x114431785710af2 0x1a4c34b85b312ae 0x25cc60b81170992 0x30b419b86cb0d7a)) (q (w 0x2c00085350186 0x167c21c85a08003 0x10d4218859c8017 0x30e1d3896c812b) (w 0x45e2d08d1d0b39 0x3020bccaad114d 0xf140c840c1930a 0x147c060417f8d32)))))) (q (q (q (q (q (w 0x22bc45888bd10de 0x20d428f8a608183 0x224c44f885710da 0x344a0dfc88f1122) (w 0x71e2d28eab0256 0x167c0b2812b1bd9 0x78e316802c82cb 0x9de1d382199d56)) (q (w 0xa363da81e30505 0x105c3cf42e38002 0x1c6405884eb05a2 0x71c31e856b034a) (w 0x411383870cf6 0xe9c23282e30be2 0x16740f8863c838f 0x8e40bd42ef8b42))) (q (q (w 0x15ac0d280b105a2 0x19ec0b2863d0e32 0x71c2d68695044e 0x8e6370800105c6) (w 0x355400087b504ed 0x138c625863c85f7 0x38dc113867b02ca 0x8e435982fb0b5a)) (q (w 0x8e6000857f0002 0xbee6aa862b0505 0x2ca211cc0010472 0x93a197cd550d66) (w 0x11b454b424f8402 0x8e6000823906a7 0x8e46d182ed1605 0x298443343579aaa)))) (q (q (q (w 0x382446488791076 0x52c158819086bf 0xbac6c782ed0782 0x7b42b582d109d6) (w 0x166c31e81e70e32 0x71c2d682ef02ca 0xd5c33c82e30be2 0x20e3c2390002)) (q (w 0xbec0e342398afe 0x38da0e3c0010472 0x35540e380010d66 0x71e00081c7065e) (w 0x1acc27685cb0505 0xb8e23680011c6e 0x5e6467817911c1 0xb8e0e382e31aa9))) (q (q (w 0x129c25d8afd00d9 0xb8c01483a5093a 0x411c81c708da 0xb8e5858ae2838f) (w 0x1c6038812101fd 0xc0467482e3055a 0x7c06c8aca81ff 0x4ac2d083a701fe)) (q (w 0x301c16982d9024a 0x59401686170166 0x42d382270c46 0xacc1ad8d6c81ff) (w 0x2cc169898f0d2a 0x1b5c1138623005a 0x3fe00085a701fe 0x15fc07f86210379))))) (q (q (q (q (w 0x41a981c70002 0x277c4b9859e81ff 0x33fc5554121822e 0x22741278866837b) (w 0x5344758879109e 0x3020e3c5a112da 0xe9c26781bf06be 0x24b42fc81c7071a)) (q (w 0x1a4c23683ed1992 0x30616d86e10002 0x30470984b90bb1 0x89c18181ab05ae) (w 0x48405983211cde 0xc840de8d550002 0x3fc11380010242 0x1a441648c2a8183))) (q (q (w 0x467f81bd005a 0xe0c37a41bd844e 0x166409a81cb0296 0x9dc05982d7125a) (w 0x3fc0d581bd08da 0x3042d685af044e 0xb2060cd550002 0x3040a5c321063e)) (q (w 0x25ba060c23901fe 0x35540dfc3ef0c56 0x3060608001038f 0x227424a8a75195d) (w 0x2324704887910ce 0x57419081bd08da 0xe340908e6f029a 0x185c5c681bf0b3e)))) (q (q (q (w 0x169c07f83031412 0x2cca060c0c10002 0x2cd456580ff803e 0x3060608d54837b) (w 0x3020e5c3950dc9 0x2060c0010afe 0x26211cc22712a6 0x1a6c266846100aa)) (q (w 0x3e400080c3002a 0x2c340ba405581de 0x22744b1831682eb 0x5d4475884f10ce) (w 0x154264869904ca 0x3e4181855109b2 0x5d6000812101de 0x5d41c183d31991))) (q (q (w 0xc8405982d705b6 0x8e423681210662 0x30414681ab044e 0xbc45ac41758002) (w 0x166402a81350706 0x89c05982d7125a 0x11b42d6828d0356 0x40608175152e)) (q (w 0x2a5c23683a70432 0x355400081750b5a 0x1a4c26483a680ab 0x68c2f785d482eb) (w 0x21a423681748347 0x169c30b8b8d0346 0x1540608d550daa 0x372400081c70002)))))))) (q (q (q (q (q (q (w 0x60412a40558002 0x18b40d485db09d2 0x2cc30840c19856 0x16b41d38b4e82eb) (w 0x69416c812103e6 0x12544624181805a 0x5e60bc88b48347 0x71e21b843b0b39)) (q (w 0x86644e831110f1 0x406081bf0059 0x602060cd5500aa 0x11b433c80010a66) (w 0x6fc2a7418189ce 0x3554060846d0302 0x1540ba80550002 0x71c311802c8183))) (q (q (w 0x402a80c10b4e 0x46e4805502ea 0x30636b898e80ab 0x14d436589e112a9) (w 0x5d602a8c2d0002 0x1a6a0c0c40d08c5 0x134455a41c79bf6 0x2c4c08e80988473)) (q (w 0x2cd416b40998162 0x1a3c04b424f89e2 0x2c45898099023a 0x89c0ba8239049e) (w 0x54095809513c2 0x1cc005815d1402 0x154319859d074a 0x25e01680010afe)))) (q (q (q (w 0x26605882c71dbd 0x227442782331159 0x8e651988ac8467 0x1ecc4a2879d02f2) (w 0xd445d88eb0aca 0xb6c11982ad0482 0x89c04b809905ae 0x4ac091815d037e)) (q (w 0x28041c686c70016 0x15fc02a86330b3a 0x2e0ba802d0002 0x1a6a04bc3351ab1) (w 0x47404f8739047e 0x26600a80b1058e 0x8ca0bcc015038d 0x169416b838d05b6))) (q (q (w 0x15fc5718123024a 0x402a8633044e 0x33e067811c838f 0x5e4067809f038d) (w 0x19ec23680730132 0x2784363868b0d1a 0x15fc113802d0c66 0x2c2d785ad002a)) (q (w 0x5d402a8001012e 0x255c31a81648017 0x2662bf8227005a 0x1f62067c2ab02fd) (w 0x2640004165855a 0x5d602a800b0a8a 0xb41d38635169d 0x2354676883a82f3))))) (q (q (q (q (w 0x5fe44e884f115a 0x15140ba85ad02f1 0x154000800b0a82 0x305c6c989388017) (w 0x15400086cd0646 0x167c34686be82eb 0x15fc0b38db71a16 0x40ba800b0666)) (q (w 0x3a1c11a400b80aa 0x2e02a800b0d92 0x15943d988071221 0x22ec71588eb0692) (w 0xab40618241006a 0xbcc674807102ca 0x11b40de81250256 0x89c4a982d305b2))) (q (q (w 0x315461686c90bf2 0x2cc3a78c170d8e 0x2c0148547066e 0x199a005c00100aa) (w 0x18b465e40558c56 0x1b342a38cb88187 0x16c6218a4882eb 0x71e1c9815304ea)) (q (w 0x8ce194829b175d 0x1b346a687810059 0x3445a9423582ea 0x260c10486c106ce) (w 0x82615886cd0656 0x150435f8b3f1d89 0x1b3453c83290536 0x324c550424f82ea)))) (q (q (q (w 0x20a12ac48d0916 0x11ac12a82778be2 0x1a4c261849a84ab 0x1514695428d84aa) (w 0x142158cba5005a 0x15040f3828d192a 0x30b436086bf0a2a 0x89411a8b670656)) (q (w 0xac4235867b0442 0x34f2028c6cd02ea 0xac635e828d886a 0x89c028802d0a8a) (w 0x5d4366846b0cf6 0x30b46208c7880a3 0xb2628384bf0a6a 0x952028c58100a1))) (q (q (w 0x126c261840b0912 0x14542a081e7075a 0x82436086bf0022 0x1b34127802d0656) (w 0xb2411a817516ce 0x305c158405180a2 0x1b3423580510a8a 0x15144f0405182ea)) (q (w 0x14465b802d0413 0x2d32028c6cd02ea 0x145424d41758986 0xf5c0c08484846b) (w 0x8d4261840b0106 0xeb423580110be2 0x14542a0849a8303 0x150433b8ca5046b)))))) (q (q (q (w 0x9c0f98d1d0d82 0x19dc652818102ea 0x7cc68e86c10a82 0x32a416a4181804e) (w 0x8d611a86c0849f 0x7cc11a82231c35 0x8d623581810cf6 0x20c6eb82370915)) (q (w 0x130c34986970be2 0x11ac0c0867b046a 0x11ac13b848a8303 0x2d241eb42358d26) (w 0x20c242850d08c6 0x308c23585bf0be2 0x8d434b808f0d26 0x1b042a08181098e))) (w 0xcd470d408f83e6 0x38d2047c08f0d7e 0x11ac28389970a6a 0x303)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904634491092),(1,27448066066),(4,69521499755592179791642744),(5,136903896236219),(11,1049465171914481850),(12,77078171666487937311948983),(13,224855228514332),(18,222656339492894),(24,1270064574820999191),(25,1072174854119205257769203892246),(29,8781708649257691111597),(30,71637009259452786955165844),(32,11363460092572981239833),(35,1148554810351853737),(36,1117025214377279707),(40,1148554808875720897),(41,4827755765673068673124304206250150),(42,72544220187048167406690508),(44,103373488145576027773673492),(56,37222887106806027376207464398301905048),(59,589330491430671611160809824443),(60,8486488679886291034311),(63,70125667467950870230540484),(65,129758010237125),(66,69521130735124717541457985),(70,1153061708111790263),(71,348491517920320904038714283611434698522799),(74,1044962122311262411),(75,1148544913472184495),(76,77077581330134735391252638),(78,4543787174429467893747834472808596),(82,5192928280196778113133111506821306),(83,77077839544019371282784442),(86,572023680713678886),(93,102770500966292360578662429),(94,11806208975238511067165),(95,9187406393047214530718),(96,1121528813937238199),(97,8671014676765800259753),(98,3925083617560566476540705699522339165423632412),(103,616564264678144458866598158502),(105,65289853400927223747420313),(111,1085480771773603998),(113,9408961006405204795575),(114,633902376736029478472394195094),(116,255044362958993531783583424530),(118,554662426678488025538321612936),(120,1008928924963709084),(127,112712828297396),(129,479136183784248833237107495046275626401817),(131,12986944728738600034329),(134,23576414872910430543773720),(135,29017097570010325697396760),(136,9408852888124015198361),(137,8670987630975558926500),(138,6715425574330449731637),(139,8560329705973794521246),(144,8560329705973794463902),(152,1148550412104114351),(156,8855301945476361601132),(165,113262651236539),(173,1013430327111753928),(178,1121523314298626201),(186,1153058408100339881),(188,9408879926767364145310),(189,864795044384907420),(191,67707225460832215237533790),(192,77078208532947339805630670),(193,11437526295343385714710),(194,101716705083529),(196,9445881516149247008926),(209,12618653927983163359302),(211,129206442090654),(217,8486322028005896519738),(218,117660227297366),(222,38884462686171581210291398041903988890),(223,1058472920723611835),(227,3800421132487614603289),(229,1751948089105113106),(236,67405768890801585246396594),(237,8855491124150113058984),(238,886461786363329514319882158127),(240,9445881516147971907742),(241,1076489519061647518),(253,10920765256401179451430),(254,1067458677488124060),(260,1153061707843330255),(268,105565331120191),(279,1445874430563115757657303187567410306300680302091593836225669464784949),(281,1148554807130644630),(282,633900564601876829518887035028),(284,1603391426090852437),(290,11843201544227201146905),(291,7748461272806861381768),(295,57430876324719854921908373),(299,529895767690480992709749555352),(303,72241877839982844467003528),(309,69521425973122233628549320),(321,130857655845051),(324,8892389113699948421276),(326,72241509062746601237725342),(327,71032472495102539003814066),(331,869295344739205279),(332,529896674495535178072458576030),(337,13577312605488510509093),(338,986405429872664729),(343,8117526774615044030617),(352,71032693937112161205977247),(354,9408830389920309264538),(368,72544035688075634573893717),(371,67103463621887390765170847),(379,112163139592373),(380,105565801365684),(389,77077913389546309835964623),(393,34156139382774986936344649),(394,186930399248469),(396,67103463608383188617068695),(397,122106156644342787438133278),(402,8117553797862075695257),(403,3579091735398232530973),(417,8191340772507713486999),(418,188573156950054),(423,9482495752530923241638),(426,1153061707239121071),(428,8892389109851255054537),(430,1148548761762652315),(432,72844901930781155104465056),(438,1486237360290619461),(439,13909664745539968360521),(442,810740296265965623),(446,67103500542409780936261790),(452,9150620994039564271678),(453,8634062631925674623125),(455,1540282755446284355),(459,267919925962115269901733113935080825090463623868022802),(465,8892402627248079429833),(472,106389051217826614434390085),(483,1148531167630713006),(485,8634076146023964197018),(487,6863004044820049281179),(488,77077323030681707787894974),(489,1062978719374221499),(497,9408924974309650948283),(498,15386354534256239878197),(499,71286544731607926836138617457999380547),(507,973127259929517708889022799916),(513,131956429430987),(514,67103500542408131735937196),(517,594281344819634416248291901576),(519,9445818464106941358256),(521,15906439365),(529,188022327468054),(530,42539839677054165849569870919394263196),(531,1148531167496429742),(532,71939757254704160971374748),(544,240184851173444856839588266012),(547,1022421581300121750),(569,69521425968616984666505402),(572,1531305793096949828),(573,31133049939865333999656983),(576,12986944728737795022879),(579,544758907139085350017688649883),(588,579423041849193380587272323224),(591,299614134046371854365005094940),(601,810731500172943415),(604,15906611389),(608,1013430326977274009),(637,12986944728738533318729),(639,855786745819775126),(641,986405429537317021),(657,176498343574599091510901247596159293439327922955799723870821515285),(658,275402997055244014870129410431159217632305836061999144),(659,1540281106178498585),(660,7951576108575361786147479936008270),(661,14462756321575989264414),(662,38084705520614419095470110),(668,1153061707440644286),(673,960734560577736262139922186265),(681,1153061708111864023),(683,8265096218106125418648),(701,67103500542409780936302778),(714,633898145421887363423929630876),(725,98967321780332),(731,38084705520614419095470103),(733,8302012232498152718487),(736,12483567771),(737,1017916331734122660),(742,586854611093760847591622697115),(753,64684910911805539919134823),(757,140203504656559),(758,1148547110146400410),(760,16108069098),(761,3468379734763064713241),(768,1121515067961434281),(772,8855337935786446954581),(775,1612347497383387183),(777,12986944727638753157151),(778,38085295888491167932071966),(785,132506722295983),(795,13135162773048992120900),(796,112161730027669),(818,46527523642119645642301005270222307348),(819,72544330885527008173482188),(830,107603253436822848663191637),(835,206716306726967),(840,1040444776170946718),(846,869298094323605652),(847,1785983),(848,71637046152936537535758494),(849,1785963),(852,574473699359187614264108548232),(854,70730646913609996748922936),(855,131957099798564),(856,29017724957491956652818462),(857,1080994217731006676),(866,1148550411030372527),(877,13422469189),(878,140201558548671),(882,26105888786),(883,9445881504054619103406),(884,26374324242),(885,22971951976621062603735068),(886,26642759698),(887,26911195154),(888,220457182003228),(889,224855362748446),(891,4464621025928227291209),(892,3481897),(893,9445881516150119424174),(894,3547457),(895,29319919527919613718749209),(898,8707921652069246017705),(899,213310356422684),(900,216059135492124),(901,217708402933788),(902,990910129817329860),(903,222656205258780),(904,1860000941231734803),(905,213860246470686),(906,2878034374362090684444),(907,77380661380309477790277847),(909,38085074432970197226061852),(910,188023938146383),(911,3514711),(912,3547417),(913,29319661151889998011899924),(916,3514649),(917,3416379),(918,4746633558828370772311303246823580),(919,3219739),(921,1121515067961319577),(922,1080995317913796767),(923,3219749),(924,116558635663509),(925,1842000837849972773),(926,65289669010055927191248967),(931,3449129),(932,1121500773102297238),(933,3547433),(934,3186987),(935,1153061707037761695),(938,9445881515050809278647),(939,61151749710963539121665049607547813957),(940,2531625),(941,3449141),(943,1148554810351927471),(944,9408825884121323061434),(945,195720251088973),(947,3449143),(950,3547447),(951,1612349146651091011),(952,7896039730096213573783),(954,29319255323512129057988617),(955,693314129741782627919195471892),(959,812122821726079749789688602649),(961,206716306726937),(962,56830501066711308511998836824147886121),(963,864774695164502069),(964,4169446102449846394953),(967,3187015),(968,70428120337833205308014750),(969,23891517517),(970,11437373174605591011353),(972,34156213174254879254175785),(973,3449161),(974,3481929),(976,3187019),(977,77077802650524625250238646),(980,1085497268340744350),(982,96718234826095758131191840),(983,4169401061505434820681),(984,3449173),(986,1058466321707524255),(988,911196413097328913449830744112),(990,3449175),(992,1071985919098699949),(994,191869879681052),(995,1148548761762848943),(997,1387144423317872681),(998,1148547112294277307),(999,2892119),(1003,3514721),(1006,66527701696548),(1007,2292152470063406320353910269919260),(1008,59379802611785),(1011,4058747602715808292905),(1013,3449191),(1014,495452590168531014),(1017,3416427),(1018,9408897943913578848430),(1019,932350688801276086),(1020,72544183153883552567533655),(1022,71032620136623418419798216),(1023,72544183289042119259070551),(1024,8855504628902889095322),(1027,3481969),(1028,71939757254721205549359317),(1029,8855509141299683492042),(1032,4464548966684787482649),(1033,7859218298442515480729),(1037,614090803816416128959495078054),(1038,972894631594852509),(1039,8855473100950074122326),(1041,122609909285015),(1042,104465954169001),(1043,1544765462204956694),(1044,1148547112294269115),(1045,569519521534910338388012220568),(1049,8855274891438910292004),(1055,1693453527530406009),(1060,842274297536159913),(1066,96718529974004236287385648),(1098,886437612311621326649788203072),(1108,8855473093253559672903),(1135,72846340749794557503545480),(1139,1121514518205628585),(1142,16108069021),(1145,633902377990628777708062752974),(1146,864791196093849657),(1147,58035376137026914900451385),(1148,6715371514092491055158),(1149,1116998272918429749),(1150,8080646798915438813337),(1151,215509513912350),(1152,3800421131387498905618),(1153,31132717844420014532444178),(1154,8523409194030192017609),(1155,869299194237984922),(1156,9408897944465281007823),(1157,227056533954630),(1158,132507124981933),(1159,131407344664779),(1161,23892697253),(1162,3383607),(1163,4464404832252842139670),(1164,8892402629446767173845),(1165,22971583028227689750519836),(1166,3136257270044453732370),(1167,342309858516893714),(1168,841867236945859125454842642485),(1169,584378731273372441531716575397),(1170,1612350796187099174),(1171,1148549312391004318),(1172,140203773485214),(1173,767591135233550533251700285477),(1175,8781708649255677542556),(1176,140203504918715),(1177,1148547111421698206),(1178,129208120131762),(1180,1148540515224240286),(1181,140202699612334),(1182,28413151353713248679927833),(1183,11437445230550160171049),(1184,762641793444602143909542846500),(1185,11437373172956122243097),(1186,3481957),(1187,1148548761293119647),(1188,3481959),(1189,136902687924377),(1190,31133049939862585220587543),(1191,382843905034723349),(1192,544758000333977082968960106549),(1193,15503868082),(1194,1148531167496462494),(1195,140201558532283),(1198,13245014472893621649444),(1199,34156213151715989725290537),(1201,12080971813),(1203,1148554810352320734),(1204,129207314849973),(1205,1085496718316355754),(1207,130857655943355),(1208,1148549312122773662),(1209,131404995747998),(1210,1121518367436087446),(1211,1153058409375260853),(1212,3383655),(1213,55012766376993529832841236),(1215,544968544019193876),(1216,968391031363518614),(1219,1612476689999913039),(1220,8120729636),(1222,544992184458739750),(1223,1153058409375342775),(1224,1148538315932745878),(1225,4464621033075992297528),(1226,66527836299334),(1228,486424497843773481),(1229,77077876473536315720687775),(1230,1121523865061073065),(1231,3416405),(1232,815249400968618132),(1233,999917878962200774),(1234,1535758262815981588),(1236,27918278712),(1237,544986138151518264),(1238,1013431976647631002),(1239,544968544019193892),(1240,986406529182982294),(1242,1153061708514517182),(1243,1058466323385409690),(1244,544996034964029478),(1245,8302034752696990933178),(1246,1153061707239137467),(1247,140202699579566),(1248,1121515067961417897),(1249,4464548950739855515677),(1250,8117553799512148492474),(1251,240186664156296376713403080729),(1253,53174170599556394358265782150764093481),(1254,3416421),(1255,1013430327178879126),(1256,3416373),(1257,51678789104298364001248999207747379241),(1258,7261382444898742603541810717843479),(1260,196825936937063),(1261,1153058409979633880),(1263,113262516822174),(1264,1153061707843354831),(1265,77077212323188518793044119),(1267,1612358493171146790),(1269,96717644530287048760139807),(1271,1121523865061089461),(1273,140754200231993),(1274,15906717853),(1275,616563660990087993334540337338),(1276,136355146842232),(1277,1612349146651091017),(1278,495455339551440964),(1279,3383639),(1281,1148554810352296158),(1283,77380440014875341092094105),(1285,66526628192324),(1286,66526158290964),(1287,1085496716369977517),(1289,9408924972110828871846),(1290,1153061707239137463),(1291,77380661380308926490812592),(1293,77380144830941916288123055),(1294,123160135106733),(1295,9408708772937214533798),(1296,1071984270166999215),(1297,1148554809747972280),(1298,77077507489113046001451158),(1299,1540287703718486089),(1300,8121057348),(1301,7010609527555859275949),(1302,1531274456545533977),(1303,206716306628633),(1305,1603343596932210761),(1306,130857387475127),(1308,11806208973589176557600),(1310,96717644530285399425548319),(1311,11437373174605322559519),(1312,508965588677820486),(1313,11437373169657520111641),(1314,7859159753297432559769),(1315,195720653922372),(1316,1612345296145539113),(1317,11437274092115052650518),(1318,1148554810352165051),(1319,10330856755609555116052),(1320,13577312604388260913200),(1321,1121499673590669476),(1322,1612349146650828847),(1324,8121057316),(1326,13577884607725190365292),(1327,72544035543945052127821877),(1329,1148554808674230453),(1330,13577312605488510672937),(1331,207264250781718),(1332,1540282755446136857),(1334,66526292525078),(1335,12986944728738600329241),(1336,1387139475112796180),(1337,89464679908407982143356936),(1339,1071986469458731210),(1342,12987016787982039982109),(1343,1612349146650828841),(1345,1121523864994128056),(1346,23892697156),(1347,195720317935657),(1348,1013430327111753926),(1349,104466155413658),(1350,140754602672239),(1351,140754603065407),(1352,1612350796187099206),(1353,3468379729814993813526),(1354,855787295844245658),(1355,15503868091),(1356,1603343596931948585),(1357,15168323771),(1358,8228243272802927886523),(1359,495452590168531017),(1361,1148554809949536449),(1362,1148547112294113439),(1363,77077913371531910118367390),(1366,12101573072443377524806),(1367,15503868087),(1368,1153061708111864030),(1371,1148554808674230456),(1372,124258908332215),(1373,855786745819873430),(1374,326710621584488502368468679596648783364254),(1375,13577312604387119996969),(1376,34155954870292205582065737),(1377,1387144422915153961),(1378,77078171666487937311948987),(1379,1071986469458690235),(1380,131957301944492),(1382,1153061706769293471),(1383,1121517267924459668),(1384,1153061707239055519),(1385,1153058409979502793),(1386,77380661380308926557708457),(1387,1153061708514156719),(1388,128655344173108),(1389,11437274092115052650534),(1391,633898146676441619514552549552),(1392,869295345343127705),(1393,7822248249102035091608),(1394,1148554810352017561),(1395,130857387573446),(1396,4464575988282216226838),(1397,1121514519010992287),(1398,129205368479898),(1399,71939757254703061325463722),(1403,7896062248094149238953),(1405,123156108107928),(1407,1148548761561784510),(1409,129205368488123),(1410,8560262144282467025032),(1411,140202632265839),(1415,1085496717510688924),(1416,104466222637223),(1419,846782120179434926642609709095),(1421,1396146674501820463),(1423,132507057873052),(1425,9408897943914652590254),(1426,9408897943914786971846),(1427,72846340934452039373889689),(1428,1062978720179642575),(1430,9445818460807802511536),(1432,9150620994039832821928),(1435,96717644530288698228908057),(1436,128656686538949),(1437,1121502422638174372),(1438,13208377722364716834889),(1439,122609909039255),(1440,9482711950605160300746),(1441,15772303541),(1443,122608030023835),(1444,126458804224199),(1447,130857387475119),(1448,1076484567702298788),(1450,7890704117940789910293919891177497),(1451,34155733437280435375947804),(1453,8560293671679284551816),(1454,8117526774615043907737),(1455,864790095776915513),(1456,186923486978125),(1457,1148554809949610209),(1458,1153058409375260825),(1459,1148554808472903833),(1460,195720653479981),(1461,1153058409979633848),(1462,96718234826099056934559785),(1463,911196413097301902847384584298),(1464,13577312605486631624745),(1465,96718234970215894344867865),(1467,96718530190178667869995049),(1468,11363487115820214427668),(1469,118789506000003337109807148),(1470,274855031287450240997352857623),(1471,126038486647647107098779689),(1472,1153058409375523029),(1473,1693459025088544889),(1474,1121518367436087319),(1475,3394583746320766631961),(1476,1769967986112372780),(1477,1153058408234492057),(1479,128657827389637),(1480,1657386792662081613),(1481,12101424440460393652249),(1482,11363577191111296720925),(1484,3568251274284779609753291598113765404778528796),(1486,130857723322541),(1489,4464526443736432287763),(1490,1153061708111552687),(1491,6896259451301740873991538648252436),(1492,7010587002960048496790),(1493,6896259451301740873991538648252434),(1494,34155032438498081972142108),(1497,98966449619093),(1499,8781690634857772146863),(1500,1148554810351870127),(1501,15772303543),(1502,13577312605488443662409),(1504,1531277205324603421),(1505,128106796474565),(1507,986401580642582683),(1510,255944016036587544484001965058831065670571072084623401),(1512,145690391314460),(1513,13624737989),(1514,96718234970215894479085593),(1515,8302025742199402627220),(1516,34154552760098472675680297),(1518,213310087823369),(1520,1697919189308506192),(1525,41210124826677110246065858751696650388),(1526,69521462848593783112138902),(1527,25234964536),(1528,70125667436420724566597785),(1529,1396146674501804054),(1530,100065961246871),(1531,1148544913002586302),(1534,1148521271623344298),(1536,117579473290164895983525910),(1537,3023205),(1539,855786745484386458),(1541,12544222869319833788441),(1544,7084410014100092207259),(1545,140201558532279),(1546,12544200348022088310821),(1548,9187528014428490023111),(1549,1153061708111863998),(1550,29319919527918514207105049),(1552,89464679908407982143356964),(1553,1153058408301404313),(1559,8191322758109136625814),(1560,186922681475101),(1561,186922681638989),(1562,8006855319020033523863),(1563,544996034964021289),(1564,140202833617055),(1566,1540282755446136863),(1571,990912328840544404),(1574,12618009845614806229017),(1575,1121523315305283753),(1578,1148547113099706558),(1579,1540282755446251587),(1580,9408924972110828609702),(1581,77682892866741631346016448),(1582,15975263202939601338387),(1583,8781695141206178521257),(1585,13577312605487772540976),(1586,111225344864155832655814697),(1587,195728975241289),(1589,1148550412104114359),(1590,1148548761762881719),(1591,1013430327111508121),(1593,1148547112294277310),(1594,71335294344912241560273103),(1596,1148554809278374072),(1598,140754602934335),(1599,12618036870511374032969),(1601,84628017358724685541613588),(1603,2804202359321729925138),(1607,1148547113099509926),(1608,544968543952085028),(1609,1008927823371681944),(1611,103916332368027),(1612,64382716206256697879199880),(1613,8006846305223574782101),(1614,8855491124151589601401),(1615,995399983804268701),(1616,1121523865061089433),(1617,616564567499791583493427069064),(1619,8855491124149307170868),(1622,12986944728738130567197),(1623,11437274093764252966950),(1624,544997684500004920),(1625,11437846119095172792358),(1627,1153061707843117231),(1629,1153061706769375391),(1632,7859159754946901352601),(1634,1121517267924459716),(1635,8744675526429528965284),(1636,112162871140533),(1637,918837140670292132),(1639,11437945196087818256446),(1641,1153058409979240617),(1642,8117540287063797440665),(1643,534854781291855223646099546248),(1644,103371053648289039773073463),(1645,130870389374329168530317337),(1647,66528037658660),(1649,1657386792527847503),(1650,8191322759759008047254),(1652,1121500773102297254),(1655,124258908299445),(1656,7527140881267734954138),(1657,11073953900),(1659,1071984270166999209),(1660,1071984270166999211),(1662,1153061708312879291),(1664,229254349103172),(1666,1071986469458690215),(1669,1148520721666203814),(1670,124259244089522),(1671,11363487116369903132708),(1672,2793753),(1674,8560262141533687939208),(1675,126457461932231),(1676,195720250826797),(1677,8191327264458147291295),(1678,131405465313438),(1679,1153061707239186583),(1680,70124745022643199228035208),(1681,1523819),(1682,8855513644349823500479),(1683,1785915),(1685,1153061708111790287),(1686,1153061708111732943),(1687,1153061708111470767),(1689,8191327264458147094681),(1690,8265141264549907415237),(1691,72543814318142300389785809),(1692,109958746873937),(1693,5030592245342030360152408197726389),(1694,8191340772507713487006),(1695,7084410014100092207255),(1696,837761893560393765),(1702,1153061708514418895),(1703,88255385108873683681992741),(1704,8191322759759008489673),(1706,2081002),(1707,102265051635863),(1708,1148544913472209071),(1709,9187550532427431878822),(1711,119860459299015),(1715,6287846589754574833312759378591799),(1716,6287846589754574833312759378567223),(1719,2080986),(1721,1076489517652336818),(1722,67103316034430050258829470),(1725,633902376736029476273035395222),(1726,8744603467186022228116),(1727,968391031027835033),(1728,121510733455532),(1730,9408879922918737649830),(1731,1603450795893104685),(1733,855787295844221101),(1735,112163139592379),(1740,1148554810352115913),(1741,864791194214801465),(1742,1121513418693992617),(1743,1121518367436087494),(1744,1071985919098699943),(1747,64080005230596461482508444),(1748,1148550412171067550),(1751,1044933531653185672),(1752,72846488553457668425375913),(1753,65289373785574160406356118),(1754,77078171666487937311948992),(1756,855784546662473897),(1757,1148547112495603902),(1759,140203907735710),(1760,77078171666480240596091070),(1761,9408924972110560370878),(1762,633898146676441610717519790248),(1763,16040845503),(1766,179775251775516),(1769,8117526774614708134039),(1771,7969952822025031942296),(1772,7010587004609718722710),(1773,67103463608385388982788270),(1775,4169459615445604016169),(1776,1148548761964175519),(1779,132507192090782),(1781,8634067138824910708890),(1784,842270998262964375),(1788,614090803668666511792611557433),(1790,77380661281220939132428446),(1792,195729177788484),(1795,8781505959783715651753),(1797,229264282435652),(1798,233661656842278),(1800,11073953860),(1801,990912328102305951),(1802,2080954),(1803,102265185853589),(1804,112162334089372),(1805,1917114),(1806,112712828297402),(1807,1062978719843868847),(1809,1387214250830102696),(1811,1693459025222631545),(1813,16108044397),(1815,4464621031424040296501),(1816,990912328840503455),(1817,103371791689222865969561694),(1821,7527140876319328600212),(1826,918837140468826260),(1827,121508854186139),(1829,8634062630276407222431),(1832,31133049908331339910987799),(1834,824258248953856148),(1835,995395035397914781),(1836,123709890977964),(1838,72544035543945052127920296),(1840,1148540515224502446),(1843,918837140468899988),(1844,75263712913305982071062686),(1845,9408924974858399916207),(1846,15772303547),(1847,113262516986039),(1849,999919527893991621),(1850,1013430327111753878),(1852,8523251546600273993878),(1853,16643883076),(1854,7600914343464887795870),(1855,1540357530760839262),(1856,1035945575462150238),(1860,8117553796212875280533),(1861,71939794188739549450199195),(1862,1071986469458526366),(1863,131407344656581),(1867,6936804533563976687785),(1868,1013430326977437892),(1869,631420150387336677060953809086),(1871,64685132263725575643144350),(1873,819738703185780789),(1874,1062978719843958959),(1875,8338730058269267935401),(1877,1071983718733234334),(1883,9445881516151193452734),(1884,986400480124199067),(1886,1657386792661942317),(1887,128657894359136),(1888,41210124826677110246101892497390469272),(1889,1914156299832590446),(1891,1612415124798767214),(1898,8191322758108935348379),(1899,15680092790760046665753),(1901,1013430877136019658),(1902,77077507489113596361244862),(1903,75263454537274166670033052),(1904,1022420481654276244),(1905,66196547842207636906147996),(1906,1612420623698288710),(1909,117661166788679),(1911,999919528095088794),(1916,103366643761306),(1918,8080633281519486935193),(1923,77380144799411771832705225),(1928,71334925378498971968291012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x386a11bc5e311b9 0x23e0c0808f15ae 0x23e04786e71c35 0x7420c0c7171701) (w 0x9562f8821b0252 0x232213bc2ab1091 0x8d426188d50ffe 0x131c61142359766)) (q (w 0x95413b82350563 0xb1c1678e2b0cf6 0x36042838e1b059a 0x10d473484ed09ea) (w 0x353436086bd12e6 0x23c014802b0a8a 0x8da047c05108d6 0x38c6cc818100a2))) (q (q (w 0x38e526808f1406 0x38c2da80df15bd 0x186450185470a6a 0x37e0478d4d1b32) (w 0x2e042a080a50d79 0x38e4b4808e814b 0x14407180df1cb9 0x37e047846b1cda)) (q (w 0x34f20c0c33b1271 0x5c34a82531ae6 0x34bc19d81810d7a 0x1b046398e608303) (w 0x23c06f8d2f0302 0x31cc016418188d6 0x6043a78333046b 0x37e04780df1a5e)))) (q (q (q (w 0x36bc0938ca30909 0x3a3433d88090826 0x794009846b0b02 0xcf406f87f713be) (w 0x23c35d80510a8e 0x219c4e388c8824f 0x227446a88791076 0x5d409341819116)) (q (w 0x49e06f82b101be 0x49c35f86310059 0x49e04785450a8e 0xc0c34984bf0301) (w 0x38c09386c1002e 0x37c1588051014a 0x38e3e7855e814b 0x23c093c46b1cd9))) (q (q (w 0x1a5449d8016846f 0x8dc0528d2f053e 0x2702047c08f01be 0x17cc46440a58986) (w 0x227444588791076 0x37e2a0851500a2 0xab447e80830d31 0x134156803d098e)) (q (w 0xf6263846b19aa 0x8160ce820503e9 0x3c4102817d19ad 0x1ff44e2850f1b02) (w 0x112c1c98a4111ca 0xad43998699115a 0x2354464802d14be 0x131c43388dd11d6))))) (q (q (q (q (w 0x1ae435a80df007a 0x1442a085450a8e 0x37e04786c90d96 0x1fdc19e89df1a41) (w 0x3d41238eee82fb 0x5c23582ab02fa 0xb468e825e82fb 0x8163638017051a)) (q (w 0xaac1028b430e69 0x1fdc63942058d8e 0x213c0be8204846f 0x1df403d89cb000a) (w 0x6043b587670e52 0x42c138879500b6 0x21e441d88c9060a 0x2374475889d11aa))) (q (q (w 0x1b2c028846b1116 0x5f606f808f0d92 0x213c43381f7019d 0x2f5451c834b029a) (w 0x1d9c4a4877d0b26 0xc14085824b0ed2 0x227446a88791076 0x99444588dd11d6)) (q (w 0x27dc34c8057071a 0x5f425689751b3e 0x23c36486cb00a2 0x3972067c0df002e) (w 0x23c02886c9007a 0x5c2638699056a 0x1fe201ec0cf01be 0x1b2446e88c91c56)))) (q (q (q (w 0x33e04786cb11aa 0x28fc3bb80371205 0x25e448a87290b22 0x1f6c3f183990736) (w 0x20ec1b88e0113fa 0x1ccc43381151bae 0x227471581db014a 0x237447285fb10f2)) (q (w 0x33c26188c911d6 0x1b24365805108d6 0x37e047803d024e 0x1fac4028e2b0c91) (w 0x17ec456844b1522 0x45647588dd11ca 0x45424c873303b5 0x15042568d9f071a))) (q (q (w 0xf446a812701be 0x23c36486cb00a2 0x57c59f8260807b 0x15142a386b9005a) (w 0x45613d882c81bf 0x33c01e846b1775 0x2ae40978d0a819f 0x88c0ec415f802e)) (q (w 0x12140af86b91c36 0x130c23586990106 0x1b242f8803d019e 0x4bc12b40cf811e) (w 0xccc55c82230266 0x11ac06782a11c36 0xf42358bbb007a 0x4ce1d6840a819f)))))) (q (q (q (q (q (w 0x213c4458bd910cd 0xccc76e415f913a 0x1504256803d13ee 0x17e409c417d819e) (w 0x2eec57f8ce91c56 0x35446ce8c1313c6 0x33c2a0897502fa 0x11ac04786c9007a)) (q (w 0x11ac557403d80a2 0x2cc038408f807a 0x2a5c01e40cf866e 0x187c4b3417d88d6) (w 0x76e2358a968303 0x1e8a102c6c916d5 0x9145ea42478c66 0x94e0be8e1a848b))) (q (q (w 0x5e62a2854702f1 0xe9c5734255807a 0x49c12a8629048e 0x144235808f04a6) (w 0x7c6ab408f807a 0x9561a183f30796 0x227443c837502bd 0x277c6ad825791d6)) (q (w 0x8841818aeb04b2 0x15f4314893518aa 0x347c364817d04aa 0x15044ba8d9f074a) (w 0xf4028846b011e 0x222c122883a80a3 0x235443c88c9109e 0x24d4096859e811f)))) (q (q (q (w 0x11ac129857d0c52 0xf6028803d0b5a 0x18cc371874f0131 0xf2a028c03d158a) (w 0x2cc04c417d8166 0x15fc04a409989de 0x18cc173802c812b 0x25c63683330446)) (q (w 0x66c67886e2848b 0x66e6c0850d09be 0x21e443389631921 0x53c1bc871484a7) (w 0x258c2c489c3147e 0x2274433884f195e 0x235443c88c9115a 0x203448a880f139a))) (q (q (w 0x76c70d42598cfe 0x177c5f0867e84bf 0xa364e88e2284ef 0x184c08484450881) (w 0x232444e855b0ab2 0x205c3eb88ad11aa 0xb262bd86c68563 0xb5635e832b0dc5)) (q (w 0x21e2171c6351ab2 0xb9e464889d0f2a 0xa361468b5f1351 0x7a460d865f0ba9) (w 0x15f41d38c8f13be 0xf1c37142ed8c52 0xf46c0803b05c6 0x18a435e8c550afa))))) (q (q (q (q (w 0xbbe62a857b0077 0x3d42ea81a11ddd 0x323c2ce89df0cbe 0x39cc177830b074e) (w 0x11ac0bc8c550d7a 0x97c314857d03b6 0xe9c4ef8c8e83b7 0x26b44848c5501ea)) (q (w 0x97c0ed85070a6a 0x18cc56241db88d6 0xf404b80b3005a 0x97e235854109de) (w 0x1e42164c5410591 0x97c16485971daa 0x11ac27684ef17a6 0x2dba12fc1db0a82))) (q (q (w 0x1fcc40381950b92 0x203c40a8cf107c2 0x2cc33f86e309ea 0x23bc016874f066e) (w 0x11ac56285f90c66 0x15041718e2b0a1a 0x386c01e825f03b6 0x9544ab8afe84bf)) (q (w 0x2a2407983a512e2 0x15042358e75135a 0xb2601e8ac484ab 0x25c408b42fb8a82) (w 0x2cc54541178c66 0x2646c08117066e 0x11ac17d86330afe 0x76c12a825f0a82)))) (q (q (q (w 0x30d424e40999c36 0x251c01683a5094e 0x15042358097048a 0x386c04c81db0c3e) (w 0x1dc4a3802c8133 0x18a42be8541012e 0x12a407c848680ef 0xbbc2838e75135a)) (q (w 0x315403b846b1ce6 0x45e04c81db0a82 0x219a122c57b18a9 0x2354445889d166e) (w 0x97e58f8b9c84ab 0x18a473989190489 0x45c235854100ee 0x242a03bc1db0132))) (q (q (w 0x236a04cc80d0bf6 0x238c46988e90626 0x38ac64e88ab118e 0xf429a8541022f) (w 0xb744a841db80ee 0x9844a68878848b 0x27fc306814d071e 0x9fc406890b131a)) (q (w 0x19fc1c98ae9066a 0x239444e802d10ce 0x98646e88c9115a 0xb40d2895705a1) (w 0xbee07f82ef844e 0x8440c981cd0cd9 0x374c04982608327 0x1454623848509aa))))))) (q (q (q (q (q (q (w 0x34ec03b85470a8a 0x14d42a0803d08d6 0xe3c5be85928127 0x21e41c98ae913f6) (w 0x237446488ad11ca 0x151417d838484c3 0x252413042fb8a8e 0x19fc40a880d13fe)) (q (w 0x98c1498b3e84c3 0x4bc19a82611cfa 0xbec10f867b1276 0x151c2a2851508d6) (w 0x24e04980770a82 0x151404986d10311 0x2b7a049c1db0a8e 0x62631386d1041a))) (q (q (w 0x386c01e809311dd 0x74c158867e8127 0x13dc2a085151276 0x14d40498d81035a) (w 0x24c0c4802c8127 0x12429a85450a8e 0x23bc0ed8077007a 0x4145d64093807a)) (q (w 0x193c2af87930bfe 0x177c37b8a7d04ee 0x235c46688d90896 0x201c40789cd114a) (w 0x19fc40a88170fae 0x76e19a86c08313 0xf437188f30d79 0x986015809300ee)))) (q (q (q (w 0xac631383350d8d 0x98613080931c36 0x1b1417dc0771939 0x2ff2180c09304c2) (w 0x386c185c223069e 0x1b045fa8d1d03da 0x9ac25384af15fe 0x9c130832b0602)) (q (w 0x13b468b84ef0056 0x98603b846b0126 0x2cc01684351589 0x11ac04984ed09de) (w 0xc0670d803d04c2 0x632188c0930d8d 0x19ec5d9812f0122 0x50c2358c47090a))) (q (q (w 0x8c0d682590422 0xb34016841907d2 0x36a463683110606 0x2cc05880770092) (w 0x24c276826109de 0xf4180846b1a76 0xc8c6d486c28123 0x2cc5e980910da2)) (q (w 0x11ac04984ef09da 0x22b2048c30104c2 0x386a12cc8c913f6 0x1b4436040918122) (w 0x36fc6368e1a84c3 0x129c25780f317ea 0x345c180809104d6 0x1dc23584ed09de))))) (q (q (q (q (w 0xdbc47240918126 0x9ae46e88c9115a 0x2f1a180c8f50d59 0x31b460386270c4a) (w 0x33246c543118446 0x24c1888301043e 0x1dc180431380ee 0x63415480128603)) (q (w 0x5341088e970292 0x9cc524898d109e 0x22b444e88790726 0x20544a488dd1192) (w 0x389c1328cc08027 0x332410f80130d06 0x12418983330602 0x14346c0807705f6))) (q (q (w 0x982009c03d0122 0x4c64e82a98646 0x4e70d80770126 0x10d425384af0631) (w 0xccc69289731bfa 0x1b8c562899b0d82 0x62a17dc03d08d6 0x129c24e8ec10116)) (q (w 0x29fc1c6814d109e 0x17e432d858f0b22 0xf42358aff0d82 0xc0643c807711ba) (w 0x53402b8ce51d81 0xe2465781830422 0x12423583010606 0x1dc433889d007a)))) (q (q (q (w 0x39c297430190f2 0x163c1c883b11802 0x1c2438387c90b8e 0x162452c82e506f2) (w 0x21e418081371a1e 0x12440d686ab09b2 0x252440789d1139a 0x1f5c4068915102a)) (q (w 0x1dc46e8685102e 0x2274433827f115a 0xc06199831081cf 0x13dc46a80e711c9) (w 0x1dc00982fb0602 0x386c04980911b02 0x23ac225827681cf 0x17e446a88ad11ca))) (q (q (w 0x24c19182a915fe 0x23fa188c0e70026 0x1c240ea839101c2 0x318c54889250ac2) (w 0x112c2fd86f7177a 0x1b046a686dc81c3 0x10407088eb0da2 0x274440389490fae)) (q (w 0xa144078815102e 0x219c445883b145e 0x237446a88ad11ca 0x39c1888473095e) (w 0x6b427b809300ee 0x38600980911b02 0x391411f81490579 0xe146bf882b08fe)))))) (q (q (q (q (q (w 0x1dc01e82fb0602 0x14346648d810126 0x4c070821f0122 0x4c1918d8a8027) (w 0x14346c0821f1992 0x4e70d80e10122 0x4c048c03d11dd 0x17e4636826a8027)) (q (w 0x19fc40a894913f6 0x1dc46e88ad1192 0xf44778e1b0126 0x141c2768d171512) (w 0x24c03b846b0026 0x24e149825c8027 0x1504070c5151d01 0x17743d440e780ee))) (q (q (w 0x39c47741498b0a 0x18c46da40e7807a 0x9ae01e80e70026 0x18c4135832b0d8d) (w 0xb22135c0e70026 0x18bc59142c981ce 0xb2613580130592 0xf437180e70d79)) (q (w 0x9ac009892705f7 0x17e44fd88c88623 0x237433f88151292 0xc4e456807705f6) (w 0x1b0407c83a91361 0xbec31783110626 0x4c03b803d0dc6 0x119c59242fb81ce)))) (q (q (q (w 0x11ac484850d0756 0x1b1a188c01300ee 0x9ac0168313865a 0xc4618882fb01ce) (w 0x96218bc07711b9 0xc5c33f88151292 0x26da12cc3110bf2 0xcb401689091c8e)) (q (w 0x9ac009846b15fe 0xbee12c82c905f6 0x75438383910e25 0x318c4dc8b910b1e) (w 0xa14020844b1d7a 0x22b4475888b1076 0x10606e886711aa 0x11ac2778bb3188d))) (q (q (w 0x201c4a4804083ab 0x19fc407881513a2 0x17e4317802d11ba 0x96423984af05f6) (w 0x39c00980770592 0x2fcc5aa404184d6 0x4a12cc05b04f2 0xcb4371426b92d2)) (q (w 0x10213ccaff0d7a 0x49c009404184d6 0x1f344ab86c684d7 0xb2600980e70c32) (w 0xdf217dc90d1ddd 0x246423583119ce6 0xb2400980e70c32 0x3d417d42c98082))))) (q (q (q (q (w 0x10430c82c901ce 0x2c7c74542c98026 0x13b427783ed015e 0x39c16486c6815f) (w 0x4e00980410c32 0x11ac283826b0621 0x3b1a020c0e70026 0x252407a86c70bf2)) (q (w 0x1dc0ad867f102a 0x39c00989ad0082 0x353a009c03d11de 0x17ec492864b0362) (w 0x1de6c782ee8083 0x11ac2428c9b188d 0xcd437186be81cf 0x3b8a135c03d02b7))) (q (q (w 0x4c1c08021003e 0x15142a380768593 0x1dda03bc26b0592 0x1ca43718d7b1b36) (w 0x9da135c67f102e 0xb2647588dd0bf6 0x13a420b843f11ca 0xd44a9826b120e)) (q (w 0x15141c08c47167e 0x87c2f883350a8e 0x1504235801316ba 0x332417742fb807a) (w 0x151403b82fb0623 0x39a03bc93b0a8e 0xf6217dc01f0702 0x386a18bc5bd0022)))) (q (q (q (w 0x3c2de407780ee 0x167a18cc3d507ae 0xcbe2d881610afe 0xd261fe83f90ab1) (w 0xf419a819b0d7d 0xd4e2bf8a208337 0xb403b819b1c35 0x93a03bc5470a8a)) (q (w 0x121462384c51766 0x7b400986bb08d6 0x107c1b6419b80ee 0x66e0cd8e1a849f) (w 0x1a045c18e9f11e9 0xbbc6c78e0b101e 0xdc41c08e1b044e 0x151c2a285410336))) (q (q (w 0x66e03b80130d76 0x386a1abc58f11b9 0x1dc35d819b153a 0x87c212826a8337) (w 0x311c01a8b3f1c36 0x3bf40f386bb0a8a 0x1dc35a85470a06 0x66c2a0803d0026)) (q (w 0x76610f81d883cf 0x1aec0f3826b9c36 0xf3a0f3c19b00ee 0x88433d81290622) (w 0xd6c13584f286b7 0x66c0f38381171e 0x1aec2a3854508d6 0x1514016801300ee)))))))) (q (q (q (q (q (q (q (w 0x227203bc0910a8e 0x9c4641419b9022 0x3a3c56241e78216 0x13b4009803d01ce) (w 0x11ac03b84ef0162 0x5f404b802c84d7 0xf42358ac50c66 0x237439e8ee486b7)) (q (w 0x20544a48e2b0b56 0x131401584630cfe 0xd6c009826b0a1a 0x18ec562435f80ee) (w 0xc621b4c03d00ee 0xda45628439085e 0xf40098077098a 0xc6603b835b06be))) (q (q (w 0x33c41f081950b91 0x203c02884f50fe6 0x19fc2d883370166 0x11ac47285ab005a) (w 0x25c715850d0026 0x9ac56286330bf2 0x162028c077007a 0x1b94389839d006e)) (q (w 0xdac1bf878b0f1e 0x25244ff87291dca 0x205c0aa84430892 0x264c6588815101a) (w 0x17ec7518a2f1372 0x219c41d88dd10f2 0x38ac47288eb11aa 0x14400983af08de)))) (q (q (q (w 0x67c5fe40378632 0xccc36086e31b1e 0x360403b803d006e 0x21e201bc26b0a1a) (w 0x239447588671c5e 0xdc1b88a2880a3 0x2cc60340379c56 0xdc4774059866e)) (q (w 0xbac6e04037807a 0x18e41f4895705de 0x2cc2768c47007a 0x2b12135c46b09de) (w 0x9ac0108319921e 0x1dc01b846b09da 0xcd4515426b807a 0x11fc0c38d1486b7))) (q (q (w 0x3914191821b030a 0xb416881d11996 0xbc41ad819f028e 0x36042868059043e) (w 0x4c77e85f104d6 0x13b20c2c037043e 0xe0401e846b0632 0x33cc72241878026)) (q (w 0xe0471581870906 0xdc03b8013030a 0x75201bc03d11de 0xd7203bc46b055e) (w 0xdc70d41858e6a 0x61e21883ca806f 0xda0eac22504c5 0x23ba135c0131d32))))) (q (q (q (q (w 0x37e40e881370fba 0x17c463682cf058e 0x86c74d80b51c56 0x46401184c1001e) (w 0x15cc1ee86d3018e 0xac22884310ae2 0x3a3c59c80830052 0x17c413583710702)) (q (w 0x14d425e89ad09da 0xf423580370a0e 0x79c42b40378026 0x2174417885310b6) (w 0x91466c886c818f 0x27fc47a8665018e 0x19fc40b8729101a 0x231c3918838818f))) (q (q (w 0x234c444889b10ee 0x24cc01b40c7818e 0x206a08cc5470a8a 0x121449a832f025a) (w 0x15f4009803d08d6 0x3a320f3c0370c52 0x1dda10dc01d1002 0x79c49d424591ea)) (q (w 0x2ecc10d80e683cf 0x11ac24284c5188e 0x9ae19c8dd88437 0x4c2a385450435) (w 0x86e49d80370c62 0x7c00e85f71d19 0x16041108ea6803f 0xf418b802d033a)))) (q (q (q (w 0x151c2a280370026 0xfb42018b490046 0x2d742818c471d12 0x4c23581e70436) (w 0x46608c8541006e 0x24ec31885811011 0x219210dc03703cf 0x462157c8fb11ea)) (q (w 0x1dc00941198436 0x2d210dc11900ef 0x86a167c0270bd6 0x86e01b846b1686) (w 0xf7c04084a10759 0x11ac262848b07aa 0x1b1a040c0170026 0xf416ac63105aa))) (q (q (w 0x24c401b42f1806e 0x20544a483568633 0x23bc1aec67f06b7 0xfbc69e435f8bf2) (w 0x118c04043698052 0x1434235831906d2 0x46410d80370076 0x21e41428a428103)) (q (w 0xdb6464883b10ce 0xc4e0c583130575 0x19fc406891506d9 0x724189814d11de) (w 0xeb418b8b9d0286 0x5c6c080130032 0xb401d850d08c6 0xc64235803706d2)))))) (q (q (q (q (q (w 0xf410d811905e2 0x2e4414285428393 0x20ec433887904b2 0x23ac46a888b1192) (w 0x24544ff88dd04b3 0x205440689d1100e 0x2eec477867f101e 0xb406e81c90bf2)) (q (w 0xec1788d81035a 0x12ac18c8369007a 0x4640408dd70026 0x20610d846b006e) (w 0x20408cc969006d 0x72625c8d7c8103 0xd4a10dc2e71115 0x18a4755893b0772))) (q (q (w 0x39ea142c5470a8a 0x18c474682e78bba 0xdc42a385451276 0xbc601e80370102) (w 0x38c40908bc31d55 0x31542be86291212 0xe0401b846b0076 0xb9c2ea403b8026)) (q (w 0x160401681a70c62 0xf40408371006e 0xc4e5428b9c85cf 0x203c4e689630b11) (w 0x4cc00788ef107e 0x4ce00b8371098a 0xaea18cceb91ddd 0x50c0c6818f041e)))) (q (q (q (w 0xc4c2fc82588287 0x201c48a89ff11ba 0x205440689cd13a2 0x3741b8867f101e) (w 0x6b61c08319035a 0xf42628d330265 0x2eec55282f10076 0xdc009808105ce)) (q (w 0xd6c41f413388d6 0xeec2fc812d0286 0x127413c8d0d071a 0x23bc09981ad0956) (w 0x5c2c08bbb0632 0xdc23582e7154a 0x204178803b0702 0xda201dc03d0026))) (q (q (w 0xbc401d846b0f9a 0xb3a01dc119006e 0x7e0138631003e 0x20601d8e990025) (w 0x1c140fb864d11d5 0x201c18985f90b96 0xae44078815139a 0x2ecc47a809f0d02)) (q (w 0x13b41f68bd71776 0xf447780f30582 0x1b4c17c8573087e 0x12f44d680eb0aea) (w 0xdc2838aa50026 0xf3401d853508d6 0xdc401680eb0ae6 0x242400f84bd0102))))) (q (q (q (q (w 0x26b4009846b0a0e 0x2d0c01b803b0a6a 0x1dda00fc03708d6 0x389c01bc8170e52) (w 0xfcc279403b91de 0x39c17d8c470192 0x2062a2801308d6 0x39e0c5812503e9)) (q (w 0x20604083351539 0x27604e82b90135 0x3ae14e800f11bd 0x151401680811c35) (w 0x5640d940818a8e 0x5ec029869102c6 0xcd417780b1034a 0xdc42a38545057e))) (q (q (w 0x14e6f5801f0c4e 0x46619c816303a9 0x4c404080531c35 0x7d2029c01f0c4e) (w 0x2a2a040c33902c6 0x360426f8e1b066a 0x151c2a2802d00a6 0x389c6cd803680a7)) (q (w 0x7a4168403791de 0xdc12e82630476 0x386c01a8335043e 0x3bf42a08b3f007a) (w 0xde0298c470026 0xcac1b3823b06c9 0x311c01b86d1041a 0x4c77e811b003e)))) (q (q (q (w 0xde02985030a8e 0x2352098c33503b1 0x4ce4fc883b0336 0x1b4419582f506c9) (w 0x360410381310266 0x145400f803709ee 0x4c77e811b007a 0xb402985030a8e)) (q (w 0xaf201bc5470a8a 0x8fc1e481451cd6 0x325c4e283cf13ea 0x2d7459f8119168e) (w 0x7c01e846b1bd6 0xe2c1108b8f0a82 0x151c00983810622 0x3264099411b8a8a))) (q (q (w 0x19b40788823079a 0x72471d80810106 0x360410381470332 0xe2c08d84f70a1e) (w 0xf431382210622 0x15142a08515003e 0xdc1c080530a8e 0x151c2a2802d0026)) (q (w 0x226c4cc884c806f 0x122029c8651112 0x3c0c640818b52 0x1de01b80768107) (w 0x3c600f80370561 0x2fc208dc28d11dd 0x86c41d4131898a 0x23bc713880d122a))))))) (q (q (q (q (q (q (w 0x4c403689910267 0x61c3e386c50236 0x3c469e850f016a 0x1dc013803708d6) (w 0x4c00f80810c4e 0x131404e40f1807a 0x12ac24c409d823a 0x4c6099811b8026)) (q (w 0xb403fc45300fd 0x11ac27684ef0166 0x219c4bd88dc8267 0xd4039809a8287) (w 0xe840a18d510572 0xf7c1ea800f071a 0x131408e802d08a6 0x47619b86c68137))) (q (q (w 0xc04287846b0135 0x3c426281331b02 0x7c009803d0102 0x19641ea409b806e) (w 0x47427a86c1030e 0x131404d80b3066e 0x4c00f808108d6 0x3be204dc037007a)) (q (w 0x7f40e1843d09ca 0x8440c9866d078a 0xc0c1c4413388a6 0x23bc12982db05a2) (w 0xf641d08227033e 0x4cc6eb41438022 0x11ac01684530286 0xaec6c0850f0102)))) (q (q (q (w 0xc0404d80f1023a 0x7c01b80771b02 0xb2099c03d0026 0x46c0998625019e) (w 0x1dc2878d810602 0x3c401b801f0136 0x386c01b801f0552 0x26e0c384f480ef)) (q (w 0x1af2067c4ab1a35 0x4ce00f80f18da2 0x13141ee800f0365 0x50e2358e9a801f) (w 0x389c4068915199d 0x50c0b1c30311de 0x2542298d51001e 0x11ac2768b390862))) (q (q (w 0xdc401e801f0102 0x31b415f801300ee 0x2bfc039400f806e 0x3544039409598da) (w 0x11ac04a8335005a 0x1b1a039cc6d0026 0x1cc04e811b02c6 0x3c2878483023a)) (q (w 0x1dc01e803718da 0x18946ed400f8026 0x11ac0078e8f0c4e 0x386c03b8037003e) (w 0x1ce154801e801f 0x285c33482130be9 0x1b447478b3908a6 0x3c0398e1a80ef))))) (q (q (q (q (w 0x2554363400f806e 0x25623584ef0166 0x3a5c01dc2650075 0x8c664809d8022) (w 0x114c1f4843107b2 0xf400f8081012a 0x1c342818b5d09da 0x311c01a846b0026)) (q (w 0xdc636800f043e 0x2f1c70d40959c36 0x7c04a86270c4a 0x256235803709de) (w 0x90c11e80350075 0x10146368cc9028e 0x35447478381043e 0xdc27680951672))) (q (q (w 0x11ac007801316ba 0x3b84677403b807a 0x3a6c19e8c97043a 0xa4015803b0716) (w 0x13b427780951672 0xee007803708d6 0xd423f809d07bd 0x7240e2866c812b)) (q (w 0xc4422980951c8a 0xc44312821f1992 0x87c18080590236 0xdc01e801f0102) (w 0x3bf401d850d1b02 0x4c204ac013001e 0x4c0078efd006e 0x4204ec03d012a)))) (q (q (q (w 0x51c1ec847f1caa 0x2d40c3807f023b 0x114c77e8d811a7a 0xcec396850f08d6) (w 0x7c009846b0d8e 0xf5203fc50d0a1e 0x33c1d640b5823a 0xcec3608659016a)) (q (w 0x1fc30f86250e5a 0x7c040846b013a 0x36042878037007a 0x3c77e803b0a1a) (w 0x1cb203fc0950026 0x256235850d0a1e 0x11ac04a8e4b0d8d 0x143403f84831cce))) (q (q (w 0xdc007803b1b02 0x1fc2418e670f46 0x3c01d8d810a1a 0x204c5984095806e) (w 0x187c74784f50b82 0xf400f846b012a 0x4c03f84831cce 0x3c01d8d810a1a)) (q (w 0x399c01e8131006e 0x3604286807f0906 0x25601b800f0076 0x19b472584530e59) (w 0x7c009846b0d8e 0xd0c6098446813b 0x268404e8e8f0c4a 0x25410e8cef0392)))))) (q (q (q (q (q (w 0x143403f84831cce 0x11ac01d850f1b02 0xf4009801f0102 0x1aa201dc00f006e) (w 0xd9400886250cba 0xbac1b08dc30d86 0x3bf400f86d10646 0x854008407f8026)) (q (w 0x102403c867307b2 0xbdc2ca407988b2 0x4cc2bd861f00f2 0x13b42778afb00fe) (w 0x140c01e808108d6 0x4c0078efd0236 0x7c01d86d1142a 0x324c1b24079806e))) (q (q (w 0xbd410f832300b2 0x1e46c082131c36 0x1b4400780131dfa 0xd9203cc01f0076) (w 0x360410985c11c8e 0xbdc03b84ed09ea 0x1b4403c838100e6 0x20401b800f0076)) (q (w 0x7c009803d08d6 0x53413289b8801f 0x7c1f1800e806f 0x1ce33187a88077) (w 0x31a03bc3250025 0x11ac24680351776 0xec2a08515007a 0x2cc203bc00f00ee)))) (q (q (q (w 0x13a42ed81e901ce 0x1ca4122803501b6 0xaec17c867f102e 0x3c0f3807680f3) (w 0x1fe1528b0e80ef 0x8c0ce8e1103a1 0xbe41b88359163e 0x7c00780770076)) (q (w 0x2eec03c40958026 0x11ac04a82850b02 0x150401e80810c32 0x47c01d80730d72) (w 0x7c007807700fe 0x14a03cc5470026 0x1ea40d38e070bba 0x186401e807300f2))) (q (q (w 0xec2a38545001e 0x19aa039c6b9003e 0x1e658f8023040e 0x642029c5ab00a5) (w 0x2b541058159079a 0xaec3d485dd00a6 0x34bc01d80770a8e 0x4c01e808100e6)) (q (w 0x1e4152801f001e 0x3c1ac861900e6 0x7c009803d0102 0x360426e8a0e8077) (w 0x3c00f893b0076 0xec5a1800e8077 0x1b445d2403b88d6 0x3c01d893b003e))))) (q (q (q (q (w 0x13bc70b848c8077 0x17ac013846b0076 0x15f4090403d801e 0x14e013802b18aa) (w 0x389c40789cd0291 0x1b141b8802700fe 0xec00786190f8e 0x244009803d003e)) (q (w 0xf42878b0e807b 0xf600f800f004e 0x7c30c80af0059 0x3c484803d0076) (w 0x143c12f403b88d6 0x360400f800f0c32 0x1b3c783400f8076 0x4c00f800f0a6a))) (q (q (w 0x4e33e88b0801f 0x22dc4508b3d1165 0x93c2c2401f915e 0x18d408b403b8b92) (w 0xf670d854102b6 0x233c42e8a99108d 0x2a64197884480e7 0x273431a88b510b2)) (q (w 0x168a03bc67f101e 0x16c40b08495071a 0x203c4e688bf00e6 0x2622039c80d13fe) (w 0x1e609e8a7108e2 0x56a03fc5b118bd 0x1a946a040918c6a 0x12540da409599be)))) (q (q (q (w 0x16c40b085a3071a 0x19fc40689ff012a 0x23fc01f81ca812b 0x1c1c38489eb12fe) (w 0x9fc16e813f16c2 0x22144a08bc1092a 0x74c04a88c3112e 0x27fc40789d1133e)) (q (w 0x19fc40c86fd101a 0x18d403b807315b2 0x221a01fc5150cfe 0x1de47080738d4a) (w 0xf40078541007e 0xfe04889f90122 0x2a1c65885fb0a49 0x223c459827f0bbe))) (q (q (w 0xea04ac8b1115e 0x1e845d381970bfe 0x2474383805f0e9a 0x125c4a788d51782) (w 0x27fc3f9899f092a 0x346452382bf101a 0x203c4e685df0ec6 0xe7204eccdf0cfe)) (q (w 0x32b422187070f1e 0x207c4488a9104ee 0xddc04e88c1117e 0x27345238d190ec6) (w 0x1f5c40a8949101e 0x273404a867f102e 0x20544a48807101e 0x27633f880d122a))))))))) (q (q (q (q (q (q (q (q (w 0x2f045b48b610e35 0x1aac04e88b5119e 0x19fc407899f139a 0x17c372409d857e) (w 0x125c0ff8bad0e0e 0x1dbc4858cad0736 0x217c42d87b91722 0x218442e8ca710ae)) (q (w 0x2524403809d10b2 0x1f5c40689ff102a 0x21d204ec67f102e 0x1c4c4258ba9147e) (w 0x15c3838079106e 0x9fc68c80c50206 0x2f045b08497130e 0x226443188d90346))) (q (q (w 0x22dc46888c511c2 0x27340e98335013a 0x252440789d1133e 0x20344ff8915102a) (w 0x1e633f88170fae 0x1cfc03081571249 0x1a945c4891d1106 0x125c60a8ebf1782)) (q (w 0x9fc5bc409d93fe 0x27443f8891129e 0x337c5238a991a32 0x27444cf89cd101a) (w 0x19fc40a8949101e 0x201c40789cd012a 0x203448a88151292 0x148c4bf40958cfe)))) (q (q (q (w 0x25045e0827f05ba 0x230c44b88d7110a 0x273404a88b5119e 0x252440789d1133e) (w 0x205c40689ff102a 0x1e403b8ad90cfe 0x39443c407783a6 0x136403b40798dc6)) (q (w 0xf41d7800f0a2a 0xea01ec541007e 0x1c3c3d28751032e 0x1fcc68c87630036) (w 0x177c46d85fb139a 0x2aec43b403b91d2 0x249402b814d129a 0xe6c3dd87e9092e))) (q (q (w 0xec2fd87ed0732 0xc9c0e984d90fda 0x22e428a8541118e 0x23a446d85fb001e) (w 0x226c0048335057e 0xf447188d310ca 0xee0078541007e 0x294428281ff0f89)) (q (w 0xa01ec6f714fa 0x87473c400380c2 0xfe02b800310de 0xc01f833910dd) (w 0xf41bf878d14ce 0x177c523834918ae 0x2054403880f139a 0x205c3eb880d13fe))))) (q (q (q (q (w 0x22c4457888f0cfe 0x3c28a854109b2 0xf635288808007 0x2afc09d805f16ad) (w 0xddc03f8841190e 0x28cc523876310fa 0x1a940e988330bbe 0x273431a803d195a)) (q (w 0x205c3eb8815100e 0x125c24a838d101e 0x145433f880d13fe 0xe01d80910006) (w 0x24400186a510f5 0x1cc0488541036a 0x27e2001c8e50122 0x246a001c0030122))) (q (q (w 0x2994325894d03fe 0xe642ef85fb124a 0x32b43b189871152 0x38cc00f8495092e) (w 0x273400988950312 0x20544a48807101e 0x205c3eb880d13fe 0x7fc39d401f8cfe)) (q (w 0x1d5c532864b0f1a 0x177c66f8a470bf6 0x22d444788b71166 0x201c40789cd1162) (w 0xf633f88151292 0x1e401fc98713a9 0x151419a805711ba 0x21aa02fc0030a8e)))) (q (q (q (w 0xfe3528883007e 0x16f4269801107b5 0xce412e826b0526 0xddc02f803f043a) (w 0x25244e68a4706e2 0x203c0e9801f102a 0x125c02b8495071a 0x145401d8229007a)) (q (w 0x150433f880d13fe 0xfe4758003001e 0x102a02fc0631ca1 0xa4c2de84d30022) (w 0x87419c825d1b72 0xfc46b805f10e6 0x125424b838d00ae 0xec0e98545003e))) (q (q (w 0x150433f880d13fe 0x7e00785150006 0x192c1ce81ff1b99 0x2e442ef83770886) (w 0x1e246568a9104ee 0x231440f88910c6e 0x230445788bf1186 0x201c4a487d7003e)) (q (w 0x203c40a8817139a 0xc00785150cfe 0x11ec49240038a82 0xc477401f930e) (w 0xee6018a508007 0x3c01fc00b1c35 0x5e2001c00300e7 0x20431140778a82)))))) (q (q (q (q (q (w 0x232203bc00300ee 0x20344ff8079892a 0x150403b80e080ff 0x113c240408191de) (w 0x6c38487ab11fe 0xc9c1cd87631a32 0x2394433889d11ba 0x273404083af03a6)) (q (w 0x125440b87d711aa 0x22ec407880d13fe 0xc00785150c86 0x3ac06f401b80ee) (w 0x1a0c13288f503c2 0x1242a3801b1706 0xc040854100ee 0x7ec081883a8037))) (q (q (w 0x213c1328293029a 0x21e4135825d04c6 0x32b41cd876300be 0x239444e88dd11aa) (w 0x125424b805703a6 0x273437c89ff0fae 0x203c40a880d102e 0x19fc19a821f1176)) (q (w 0x1dc32185150036 0x3c0018081075e 0x386c47785411192 0x2b7c1de8a1a8037) (w 0x7bc0f289db0b46 0x43af86c90b4e 0x3c00186270036 0x3c45d40038a8a)))) (q (q (q (w 0x12541c68b4e8037 0x1de28a880d13fe 0x2324477867f0c6a 0x7c43c40818a82) (w 0x53455d401f91ba 0x15c46e8925003e 0x27fc24b84951c36 0x19fc40a880d1292)) (q (w 0xcac28a88eb11ca 0x432048c0810006 0x157c53480630a02 0x235443c839b0ab2) (w 0x1f5c24b849511ba 0xd04406881713fe 0x73c06882fe812b 0xd8c1b38d8f05ee))) (q (q (w 0x99404a8682813b 0x19c421f88bb013a 0x124635840f0cd6 0x24431386d1041a) (w 0xc19581d30a2a 0x15044648081001e 0x1b3465b408191de 0x3c00180810002)) (q (w 0x20613982488007 0x24626980111609 0x21c41cd83991ad1 0x35a443c4095919a) (w 0xe6c1cc889d1116 0x203403f89151192 0x46203fc8dd0cfe 0x20344ff849700ae))))) (q (q (q (q (w 0xc3188076813b 0x23bc2a088c90cfe 0x125402f849680ef 0x21e433f880d13fe) (w 0x14540e9805f91ba 0x150400780770012 0x150446480030bd6 0x2bc04e867e815f)) (q (w 0x150403b85eb0012 0x232428a8003001e 0x306464740098a82 0x15040f7812100ef) (w 0x42be85470a8a 0x16bc061409d801e 0x18c45a740af8afa 0x36ca05ac00f0002))) (q (q (w 0x167c0b282ad0d16 0x53402b88670202 0x9241258b6d0696 0x12543e1876d0dfa) (w 0x80404780b5071a 0x21e4427830504de 0x23ac464889d1116 0x18c42f585410a2a)) (q (w 0x306c366875f0afa 0x3c00080af013a 0x167a047c0030012 0x15040b48bb71832) (w 0x42be86310a8a 0xc004808f001e 0xe2a28547005a 0xb7c1a381af0585)))) (q (q (q (w 0xe641cd8b168013 0x252448a8524811f 0x20346ef8a29100e 0x19fc01e85df102a) (w 0x17ec45c83411162 0xf645988b5116e 0x252448a876f1ad1 0x9cc3448815101a)) (q (w 0x96c3b88262813b 0x261c2db40af843a 0x220404a849514da 0x245440a8949119a) (w 0x25633f880d13fe 0x50205ac37707cd 0x1bac3a98bc10e6e 0x192c0b781b10406))) (q (q (w 0x273466f85df0ec6 0x2054403880f133e 0x25242fd89250cfe 0x240a061c67f102a) (w 0x124c0308593016a 0x9cc47c40b58a42 0x14c50982ec818b 0x7bc013802b0afa)) (q (w 0xb8c04b8e1b1ab2 0x30f2063c4910006 0xcd46e040cf8a42 0x239406188ea81a3) (w 0x237446a80d10682 0xc2f580c703a6 0x6dc52c40c38036 0x267c61887070376))))))) (q (q (q (q (q (q (w 0x2dea068c67f101e 0x1b1a06dc7631a32 0x30c19a80030c4e 0x30c16a8e1a8187) (w 0x185404e40df8006 0x21e444e851d0a42 0x1fc46e88d51116 0x1b143e38e1b0b8a)) (q (w 0x1aac06f86430c4e 0xc061849103a6 0xc4004407f818e 0x1fe03f88ee8063) (w 0x276001809711b9 0x163c1c68d750c11 0x19fc40a89491c56 0x9c2fc846d1176))) (q (q (w 0x17ac04e88c915fe 0xc19a800f00fe 0x7b4371830b11aa 0x232457f86c11a3a) (w 0x1fc013802b0006 0x2bfc464409d866a 0x1fc19a809d0c4e 0x21c41828892813b)) (q (w 0x27470d40c39102 0x37e00182d5018f 0x15f4029865f1c3d 0x6344898db081c3) (w 0x12841d483c5077a 0x9cc12580571322 0xac43c889d1662 0xc0c23686c50f8e)))) (q (q (q (w 0x38400b81e503de 0x27343188aff0d7a 0x23244068915101e 0x27406380df00fe) (w 0x1fe477867f0006 0x14a01fc00f007e 0x7bc015803f00ee 0x3c03f80011ab2)) (q (w 0x746ab40778006 0x10242fb84a109de 0x387c2ed868b0d66 0x11b401f857d00a6) (w 0x7ac4b386bd00ee 0x40058d590c6a 0xfe001800f00fe 0x346432581d716ad))) (q (q (w 0x1252029c5df04ee 0x18421140778a3a 0x24a03fc7130dca 0x2952032c21d00ca) (w 0x223c437803d0bf6 0x2eb201ec6431166 0x24e32586491866 0x177c66f83e50081)) (q (w 0x33c0aa88ff0e6e 0x25244c38925101e 0x2054403880d13fe 0xe6c03b40418cfe) (w 0x278401f86e680ef 0x386c04ec6e30006 0xf445a40c78c86 0x1060208878807b))))) (q (q (q (q (w 0x235401e88dd11ca 0x31c33f88151292 0x2a9a01ec8c9001e 0x31e1bd88ad0afe) (w 0x2c6c1a3822b05d1 0x2e2437888ff0ee6 0x26242c28a0d0372 0x106405d80c71416)) (q (w 0xb413980cf0ec6 0x24544e6830310f2 0x206437e880d13fe 0x235433f880f133e) (w 0x1b1c19b82bf007e 0x227400d80030c3e 0x386c464809d11ca 0x3b1c041884e813b))) (q (q (w 0x1b042fc865b14fe 0x49409580710d8e 0xcdc16982d905e6 0xfc001802d0166) (w 0x179452c4071843e 0x2ec1a38b990362 0x1c431286c70606 0x1c4c06d80d110ce)) (q (w 0x33c3b1860f11fe 0xc46a88e500ee 0x273446e82bf11d6 0x206437e88151292) (w 0x20344ff880f133e 0x227443c82730d06 0xf447580490036 0xcdc169403d813a)))) (q (q (q (w 0xf446440718166 0x2c14761403d9c36 0xa443418011102a 0x19468584d304ca) (w 0xb640de83ad0256 0x189401680b300e2 0x1b0437186530c3e 0x31b419982230bf2)) (q (w 0xf4007803f0006 0x3c201ec8ef1c36 0x1840c140658c3e 0x144357891d00a6) (w 0x219c43c88eb11ca 0xc0328ac50bf2 0x245440a8807139a 0x33c407899f1782))) (q (q (w 0x9b4341880d13fe 0x386c46a887910ce 0x18cc038802c80a3 0xfc56282eb043e) (w 0x2fca029c00300ca 0x1c1c376807f00c2 0x14c70d407f8e16 0x6c464803d00a2)) (q (w 0x1c40b3834e80a3 0x18cc0168e1b0446 0xfc0288a150032 0x66001803d00ca) (w 0x2374020826111d5 0xc8c00188d511ca 0x3c01e80191176 0x342a020ce1b1192)))))) (q (q (q (q (q (w 0x14611183290532 0x14e33f8e0d1029 0x1cd4028814d0bf2 0x285436883290d8e) (w 0xf402080190006 0x8d200cc8ef1c36 0xf600c87b5007e 0xf419b803f0059)) (q (w 0x1fd201ec0190f9a 0x2ac00440418666 0x184377807f0e62 0x55412440098496) (w 0x224c061809504e6 0x19fc4068915119a 0x1c62138c5480a3 0x323a03fc3cf0589))) (q (q (w 0xe9c041c5d50256 0x15f431485a90cbe 0x203448a8cb2812b 0x21e204ec8f50d06) (w 0x20640689150102 0x204341815d0189 0x2542cf889d029a 0x1af4181832d0dc6)) (q (w 0x3154314857d005a 0x20600c803f0006 0x2eaa028c05110e1 0x23fc030872f0062) (w 0x2b6c05d824b02aa 0x21e403b80cf060a 0x1cac48a89ff0dfa 0x203c4068819133e)))) (q (q (q (w 0x9cc43c40318d06 0x227445d888b0062 0xc646488dd00a2 0x2952028c6d11d6d) (w 0xa8c2c340958c0a 0x2c1c019c0330bd2 0x1e9405a8a6d0732 0x25402f86f311fe)) (q (w 0x23ac43c80cf16c2 0xc00c85c509b2 0x201c4e68819102e 0x27fc03b88151292) (w 0x237446a888b101a 0xf433f880f133e 0xf401880510036 0xc00c84d90d56))) (q (q (w 0x1b744648081001e 0x1aac26c80810062 0x1b0200dc00f007a 0x304c018c6c718b6) (w 0x1de00180190036 0xa5c1128ae10121 0xb842c8838d029a 0x20544a4802d06ae)) (q (w 0x237445d80170cfe 0xca402886c70bf2 0xc00d807100ee 0xf400c800f007e) (w 0x2ca40328abc8037 0xfbc31780290afa 0x6401e801b046e 0x163401940658006))))) (q (q (q (q (w 0x2d453682510732 0x17c37988ff0f4a 0x205c4458b61012a 0x203c4cf89cd1032) (w 0x245440a8949100e 0x19fc40689ff019e 0x235443c88dd11d6 0x171400784d91176)) (q (w 0x1b4463983030832 0x8dc032862f0d7a 0x6401e801b0006 0x2d0467c40339192) (w 0x17e1f7857d12d6 0x205c13f82dd045d 0x203c4e8899f139a 0x20344ff88151292))) (q (q (w 0x395c03f40658cfe 0xa42ed8289024a 0x219a03bc3ef0c5e 0x227446e888b00ca) (w 0x1dc46488bb11aa 0x89402f83690cea 0x1af401983290dc6 0x136400d862f18e6)) (q (w 0x642e2800f0006 0xb200cc8ef007a 0xc01f846d02fa 0x26c4c8401b8032) (w 0xce23680f901ea 0x201c0098d390c91 0x19fc4078815139a 0x386a009c8eb1c56)))) (q (q (q (w 0x19c617401b8036 0x2fac0a68c58807b 0x144c06b8b43013a 0x13d427784d707da) (w 0x3d413c83a30942 0x1c419680f901de 0x3c62a86290afa 0x64236802d154a)) (q (w 0x17e00d8003007e 0xc0c2368b4304a9 0x389c41d88190dfa 0x17c4c883a9007a) (w 0x6c01880f9154a 0xc236803f005a 0xf451240318032 0x11ca01ec46d00ce))) (q (q (w 0xe5a032c00f09ae 0x219c1368bf31746 0x1a7447588d510f2 0x144c05c80d901ae) (w 0x15c07984ef09ee 0x1d844d8831707da 0x237445d835d071a 0x27344e88949122a)) (q (w 0x19fc4078815101a 0x2bfc2fc8d3701ba 0xcb4028803d00ca 0xb4552805f0062) (w 0x11b40018d35007e 0x6e00c801b001e 0xe3419d835f15fd 0x17c00d806b1322)))))))) (q (q (q (q (w 0x6e00c803f005a 0xc605387f715fd 0x6c1d2863315cd 0x1c2201ec01908da) (w 0x41447f88671b0e 0xd2c05e81df11aa 0x1bf444e89950b26 0x23744e689d11292)) (q (w 0x1a0c40788151032 0x19ec09488f71b4e 0x105433681f7042e 0xb34163851307ea) (w 0xc8c0248a1d0162 0x2b1427684f50606 0x10e4218842b15fe 0x11b401f8003071a))) (q (q (w 0x3c00d84190032 0x63c1c4405f807a 0x89c33d8129025e 0x2bfc56283030092) (w 0xf4036808b0112 0x12744c8801b0052 0x64001846d00be 0x17e43128012807b)) (q (w 0xa40078d75007a 0xc236805f0036 0x35d4009403d8032 0xc8c57f85f90c4a) (w 0xc007805f007a 0x6c014801908da 0x287a009c01b0f9a 0x88c18b8053029a)))) (q (w 0x135c2088c6d0bf2 0x127405880690a26 0x1b8c27684f51322 0x189421a8439085e) (w 0xccc63686c117ee 0x6423680030026 0x9c00f0036 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136904634491092),(1,140202766754011),(4,2096693381018222624009188228817433494367231043443104137244),(5,136903896236219),(7,17114554581),(9,9408956493459459891321),(11,1049465171914481850),(12,1148554259455500502),(13,9408956493459460046969),(15,7261949458614118963530742387761175),(18,222656339492894),(24,631416523499174844134757712054),(25,77077655076578634187137183),(27,833257748405534823),(29,13171484234766650777648),(31,140202766721199),(32,9408897943913377489070),(35,1148554810351853737),(40,9408924974309583626430),(42,72544220187048167406690508),(44,9408825868726549455007),(56,77077692010600826915971246),(57,140204444565723),(60,188030850416710),(65,77077802713590415813787846),(66,69521130735124717541457985),(70,1153061708111790263),(71,103366958029716177098825767),(73,61151384105179070044934180042745036828),(75,1148544913472184495),(76,1697919189107138630),(77,8634076146023964139674),(82,1121513418693976233),(83,77077839544019371282784442),(86,572023680713678886),(87,7896062248094350491806),(93,102770500966292360578662429),(95,9187406393047214530718),(96,1121528813937238199),(105,65289853400927223747420313),(113,1544788004810915872),(116,255044362958993531783583424530),(118,554662426678488025538321612936),(127,112712828297396),(131,12986944728738600034329),(135,29017097570010325697396760),(136,9408852888124015198361),(137,8670987630975558926500),(138,6198790591647723200536),(147,129207314849979),(156,8855301945476361601132),(165,113262651236539),(175,58035302341037919826329656),(186,1153058408100339881),(191,67707225460832215237533790),(192,1148554810352263390),(194,77077876491556762013655195),(217,8486322028005896519738),(223,1058472920723611835),(227,3800421132487614603289),(234,104465886920854),(237,1153061707239088303),(238,886461786363329514319882158127),(240,9445881516147971907742),(241,1076489519061647518),(253,10920765256401179451430),(254,1067458677488124060),(258,1148554810352263352),(260,1153061707843330255),(268,105565331120191),(281,1148554807130644630),(284,1603391426090852437),(291,77077544396107593316516022),(299,72542633564371653280202814),(321,130857655845051),(324,8892389113699948421276),(327,71032472495102539003814066),(343,1116998272919437369),(356,1080990362527162448),(394,186930399248469),(397,122106156644342787438133278),(418,188573156950054),(423,9482495752530923241638),(426,1153061707239121071),(427,196828017311814),(436,8670969634171383308474),(488,77077323030681707787894974),(489,1062978719374221499),(507,973127259929517708889022799916),(517,594281344819634416248291901576),(521,15906439365),(532,71939757254704160971374748),(572,1531305793096949828),(591,299614134046371854365005094940),(601,810731500172943415),(604,15906611389),(637,12986944728738533318729),(639,855786745819775126),(659,1540281106178498585),(660,7951576108575361786147479936008270),(661,14462756321575989264414),(662,38084705520614419095470110),(668,1153061707440644286),(681,1153061708111864023),(683,8265096218106125418648),(733,8302012232498152718487),(737,1017916331734122660),(742,586854611093760847591622697115),(757,140203504656559),(758,1148547110146400410),(760,16108069098),(768,1121515067961434281),(775,1612347497383387183),(819,72544330885527008173482188),(835,206716306726967),(847,1785983),(848,71637046152936537535758494),(849,1785963),(856,29017724957491956652818462),(857,1080994217731006676),(877,13422469189),(878,140201558548671),(884,26374324242),(892,3481897),(893,9445881516150119424174),(894,3547457),(895,29319919527919613718749209),(899,213310356422684),(900,216059135492124),(904,1860000941231734803),(905,213860246470686),(910,188023938146383),(911,3514711),(912,3547417),(917,3416379),(922,1080995317913796767),(924,116558635663509),(931,3449129),(932,1121500773102297238),(933,3547433),(938,9445881515050809278647),(940,2531625),(941,3449141),(945,195720251088973),(947,3449143),(950,3547447),(951,1612349146651091011),(954,29319255323512129057988617),(959,812122821726079749789688602649),(961,206716306726937),(962,56830501066711308511998836824147886121),(963,864774695164502069),(970,11437373174605591011353),(972,34156213174254879254175785),(973,3449161),(974,3481929),(982,96718234826095758131191840),(983,4169401061505434820681),(984,3449173),(990,3449175),(992,1071985919098699949),(995,1148548761762848943),(997,1387144423317872681),(998,1148547112294277307),(1007,2292152470063406320353910269919260),(1008,59379802611785),(1011,4058747602715808292905),(1013,3449191),(1014,495452590168531014),(1017,3416427),(1019,932350688801276086),(1027,3481969),(1029,8855509141299683492042),(1038,972894631594852509),(1042,104465954169001),(1043,1544765462204956694),(1044,1148547112294269115),(1045,569519521534910338388012220568),(1066,96718529974004236287385648),(1139,1121514518205628585),(1142,16108069021),(1152,3800421131387498905618),(1154,8523409194030192017609),(1162,3383607),(1163,4464404832252842139670),(1167,342309858516893714),(1168,841867236945859125454842642485),(1169,584378731273372441531716575397),(1172,140203773485214),(1173,767591135233550533251700285477),(1175,8781708649255677542556),(1182,28413151353713248679927833),(1183,11437445230550160171049),(1185,11437373172956122243097),(1186,3481957),(1188,3481959),(1189,136902687924377),(1198,13245014472893621649444),(1199,34156213151715989725290537),(1201,12080971813),(1203,1148554810352320734),(1207,130857655943355),(1209,131404995747998),(1210,1121518367436087446),(1211,1153058409375260853),(1212,3383655),(1216,968391031363518614),(1219,1612476689999913039),(1223,1153058409375342775),(1224,1148538315932745878),(1225,4464621033075992297528),(1226,66527836299334),(1230,1121523865061073065),(1231,3416405),(1233,999917878962200774),(1234,1535758262815981588),(1237,544986138151518264),(1239,544968544019193892),(1242,1153061708514517182),(1243,1058466323385409690),(1244,544996034964029478),(1245,8302034752696990933178),(1246,1153061707239137467),(1247,140202699579566),(1253,53174170599556394358265782150764093481),(1254,3416421),(1255,1013430327178879126),(1256,3416373),(1257,51678789104298364001248999207747379241),(1260,196825936937063),(1263,113262516822174),(1267,1612358493171146790),(1271,1121523865061089461),(1273,140754200231993),(1277,1612349146651091017),(1279,3383639),(1281,1148554810352296158),(1283,77380440014875341092094105),(1297,1148554809747972280),(1299,1540287703718486089),(1302,1531274456545533977),(1305,1603343596932210761),(1306,130857387475127),(1308,11806208973589176557600),(1310,96717644530285399425548319),(1314,7859159753297432559769),(1316,1612345296145539113),(1317,11437274092115052650518),(1319,10330856755609555116052),(1320,13577312604388260913200),(1321,1121499673590669476),(1324,8121057316),(1326,13577884607725190365292),(1327,72544035543945052127821877),(1329,1148554808674230453),(1332,1540282755446136857),(1335,12986944728738600329241),(1337,89464679908407982143356936),(1339,1071986469458731210),(1343,1612349146650828841),(1345,1121523864994128056),(1347,195720317935657),(1350,140754602672239),(1351,140754603065407),(1353,3468379729814993813526),(1354,855787295844245658),(1356,1603343596931948585),(1357,15168323771),(1359,495452590168531017),(1361,1148554809949536449),(1366,12101573072443377524806),(1368,1153061708111864030),(1371,1148554808674230456),(1372,124258908332215),(1375,13577312604387119996969),(1376,34155954870292205582065737),(1377,1387144422915153961),(1379,1071986469458690235),(1380,131957301944492),(1382,1153061706769293471),(1383,1121517267924459668),(1384,1153061707239055519),(1385,1153058409979502793),(1391,633898146676441619514552549552),(1393,7822248249102035091608),(1394,1148554810352017561),(1398,129205368479898),(1399,71939757254703061325463722),(1403,7896062248094149238953),(1409,129205368488123),(1411,140202632265839),(1416,104466222637223),(1427,72846340934452039373889689),(1428,1062978720179642575),(1430,9445818460807802511536),(1432,9150620994039832821928),(1437,1121502422638174372),(1441,15772303541),(1448,1076484567702298788),(1453,8560293671679284551816),(1457,1148554809949610209),(1458,1153058409375260825),(1459,1148554808472903833),(1460,195720653479981),(1464,13577312605486631624745),(1465,96718234970215894344867865),(1467,96718530190178667869995049),(1471,126038486647647107098779689),(1474,1121518367436087319),(1475,3394583746320766631961),(1477,1153058408234492057),(1480,1657386792662081613),(1481,12101424440460393652249),(1482,11363577191111296720925),(1490,1153061708111552687),(1500,1148554810351870127),(1501,15772303543),(1510,255944016036587544484001965058831065670571072084623401),(1512,145690391314460),(1513,13624737989),(1514,96718234970215894479085593),(1518,213310087823369),(1526,69521462848593783112138902),(1527,25234964536),(1530,100065961246871),(1534,1148521271623344298),(1536,117579473290164895983525910),(1541,12544222869319833788441),(1544,7084410014100092207259),(1549,1153061708111863998),(1550,29319919527918514207105049),(1552,89464679908407982143356964),(1563,544996034964021289),(1564,140202833617055),(1574,12618009845614806229017),(1575,1121523315305283753),(1578,1148547113099706558),(1582,15975263202939601338387),(1585,13577312605487772540976),(1586,111225344864155832655814697),(1587,195728975241289),(1590,1148548761762881719),(1591,1013430327111508121),(1594,71335294344912241560273103),(1596,1148554809278374072),(1598,140754602934335),(1599,12618036870511374032969),(1607,1148547113099509926),(1614,8855491124151589601401),(1615,995399983804268701),(1616,1121523865061089433),(1625,11437846119095172792358),(1629,1153061706769375391),(1634,1121517267924459716),(1635,8744675526429528965284),(1636,112162871140533),(1639,11437945196087818256446),(1641,1153058409979240617),(1645,130870389374329168530317337),(1649,1657386792527847503),(1652,1121500773102297254),(1657,11073953900),(1659,1071984270166999209),(1662,1153061708312879291),(1664,229254349103172),(1666,1071986469458690215),(1669,1148520721666203814),(1671,11363487116369903132708),(1672,2793753),(1675,126457461932231),(1681,1523819),(1683,1785915),(1685,1153061708111790287),(1686,1153061708111732943),(1687,1153061708111470767),(1694,8191340772507713487006),(1695,7084410014100092207255),(1706,2081002),(1708,1148544913472209071),(1711,119860459299015),(1715,6287846589754574833312759378591799),(1719,2080986),(1727,968391031027835033),(1730,9408879922918737649830),(1735,112163139592379),(1740,1148554810352115913),(1742,1121513418693992617),(1743,1121518367436087494),(1744,1071985919098699943),(1757,1148547112495603902),(1762,633898146676441610717519790248),(1763,16040845503),(1776,1148548761964175519),(1779,132507192090782),(1784,842270998262964375),(1790,77380661281220939132428446),(1792,195729177788484),(1801,990912328102305951),(1802,2080954),(1804,112162334089372),(1805,1917114),(1806,112712828297402),(1807,1062978719843868847),(1813,16108044397),(1836,123709890977964),(1846,15772303547),(1847,113262516986039),(1855,1540357530760839262),(1874,1062978719843958959),(1899,15680092790760046665753),(1901,1013430877136019658),(1903,75263454537274166670033052),(1909,117661166788679),(1916,103366643761306),(1928,71334925378498971968291012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6c23683691c35 0x4e00980030032 0x23ba00cc7f30b91 0x6e03980138026) (w 0x410486cd048d 0x155a01ec00f0016 0x5404f812315c6 0x16bc345868d025a)) (q (w 0xe9c0778c8f0b3a 0xfc01e8d3f067a 0x1b340058c550afa 0x400d86290d7a) (w 0xf600780130006 0xfbc59486a100a9 0x15f462a80710676 0x14e3598d048093))) (q (q (w 0x73c76f800b04ad 0x48c2ea85f7003a 0xfb433c815d0256 0x167c0298e1309de) (w 0xc0c2be803d0b5a 0x604024833d1822 0x315431486bd0d9a 0xfc00180010036)) (q (w 0xf600780130016 0x1284029868b0b3d 0x34fc01e846d09de 0x2c01f80491822) (w 0x1b342be8c550302 0x400d86290d7a 0xe0098003001e 0x386a009c54715a1)))) (q (q (q (w 0x6e0018535012e 0xf62268c010f4d 0xcd400185350d8d 0x1d8c00f803c807f) (w 0xd5c519898704e6 0x237444e88eb0592 0x20544a489cd11ca 0x203c40689ff122a)) (q (w 0x154445d88790cfe 0x6c00786d30d9e 0x232401f85f90006 0x2dda00fc8ef1c36) (w 0xe642c8849701d2 0x27fc37e8c5d0736 0x203440c89951292 0x219c4278683102a))) (q (q (w 0x232446e889d11d6 0x2bdc477800f1176 0xb6c13280570146 0x342c13182d9015e) (w 0x1b3c013822317fa 0x17e419c801b0da6 0x7c3e381f103da 0x6e70d80030a6a)) (q (w 0x14d44c885bb0939 0x1a1a00fc46d0006 0x237444e88eb0132 0x7c1c688e510f2) (w 0x25c013801b007b 0xc36786d30a6a 0x12c411c403f9c36 0x26544e6838d093a))))) (q (q (q (q (w 0x23ac46e8681101e 0x14d400788bb11ca 0x994024c00308da 0x17e46ac86cf1a16) (w 0xc29a87c703e2 0x6e01f83390036 0x227441d828b0091 0x386a01fc00318de)) (q (w 0x15a424e401b8036 0xc29a84ef0136 0x6c477404988da 0xc29a81da8037) (w 0x14e200dce1b0036 0x43c1a5405386aa 0x8e202ac201029e 0x53402a884f1b0a))) (q (q (w 0x92c124894300c6 0xcdc05d802d0832 0x14d42a886c70606 0x1b3c47588e50036) (w 0x2454407899f139a 0x1a0c40c86fd101a 0x1b4c44e887904e6 0x3c00188bb1192)) (q (w 0x1965ca849e80bf 0x65478883e10b91 0x87c54a82d91992 0xdc421f806510ce) (w 0x38ac2f88e011326 0x1adc319802d0166 0x27443f9805f0bf2 0x9cc341880f139a)))) (q (q (q (w 0x6c2a884d910f2 0x23ac47286d3113a 0x3c00188bb0d9e 0xf8400c880e80bf) (w 0x65427887831c56 0x44416c8e591076 0x18cc01680b300b2 0xccc63682230bf2)) (q (w 0x1b4c44e86cf0a6a 0x7a00cc00311ca 0x124059802d074a 0x386c00d801900be) (w 0x359c18786b08033 0xe641cd860f011e 0x1784490401f8b22 0x132c0438a5d0ae6))) (q (q (w 0x2bc0378867053a 0x18ec39a8263085e 0xccc63682231a16 0x154426c801f10f2) (w 0xe6464e80030a6a 0x267c46488bb132a 0x20344ff8915101e 0x16440a6889d100e)) (q (w 0x3c33f88151292 0x23ac47288dd0bf6 0x3b6a00fc8e51a46 0x31b421a843907a2) (w 0x14d40c2803d0666 0xfc018403d8006 0x1240c2802d007a 0x6446e85fb003e)))))) (q (q (q (q (q (w 0x1b3c36988e511d6 0x6600d80030a6a 0x1b0401683371c35 0xc600185350412) (w 0xc29a89bd003d 0x6c00c86fb0062 0xccc5fa401f9c36 0x29c4c884f5096a)) (q (w 0xb44b984351bfa 0x11b429c86bd0066 0xc29a8019003e 0xccc36040198036) (w 0x4e009802c8037 0x90200cc01911dd 0x10745b8401f88f2 0x16c442780550e3a))) (q (q (w 0x167c1c683a7092a 0x2ec0a68063191e 0x1bf43ca8cb31496 0x267c403891513fe) (w 0x203c40a880d1032 0x22ec44582730d06 0x18a443c88c9113a 0x315418185510afa)) (q (w 0x1b4c00788290a6a 0x387a018c0190006 0x15a42778c1118ce 0x24545258057139e) (w 0x19fc407880d139a 0x22ec44588ad04e6 0x1b4c0078879113a 0x11b44828c550afa)))) (q (q (q (w 0x20a401880030a6a 0xc36788eb0032 0xffc20089aa8063 0x1c74671876f0012) (w 0x18448084950a5a 0x32cc125815500c6 0x24544ff86fd0176 0x267c39588071292)) (q (w 0x203c40a880d1032 0x222c33f830504e6 0x2374464889d1176 0x262a886ab10f2) (w 0x273c4c884b10751 0x245c44540338006 0x24019805704e6 0x3c00186d31052))) (q (q (w 0xc369889d09b2 0x6401888eb10f2 0x102018c0030d9e 0xce4038403d8bd6) (w 0x18c43e3403f98aa 0x125c02b81d48083 0x261c2c8852d029a 0x3742a886ab09b2)) (q (w 0xc6f085f90676 0x219c14888248093 0x7e40a88855109e 0xcec2c88049060e) (w 0x1bf40018de10bf2 0x203440c894913fe 0x2324016867f102a 0x222c020803f11ba))))) (q (q (q (q (w 0xc40018535007a 0x1ac016403d8032 0x14d4020803f0066 0xf444e40338006) (w 0xc401980030da6 0xc36788eb0032 0x199c33a8d3c8063 0xfbc31780290d9e)) (q (w 0xc29a87cd1376 0x345a018c0190062 0x273c4c884f50962 0x14c01680f901ea) (w 0xc29a846d0a72 0x4e69780128067 0x245d28c390059 0x2ac441480330026))) (q (q (w 0x136400780030a6a 0x39fa004c0190062 0x5544c38b270a5a 0x292c659883b00c6) (w 0x252448a89ff0f2a 0x1a0c40a880d075a 0x227443c8b3104e6 0x23446e888b1192)) (q (w 0x154435584d911d6 0x20a400b80090066 0x14d400c80311562 0x1b7402840138006) (w 0x4c001853511d6 0xc469580190012 0x23bc00c80030a6a 0x2c5b18e1a8013)))) (q (q (q (w 0xc004800f0002 0xedc3ba85608003 0x1ecc4cf879d0fa2 0x54c4ae8a7e8007) (w 0x34c050400984de 0x3e02782ad098e 0x4e23a84f91195 0x153a00bc5490939)) (q (w 0x3ec00cc54d0002 0x235427c88ba8063 0x13f408340339196 0x1e5c4ff8c7e807b) (w 0x3ec1d48d9e807f 0x2fb44ba40418052 0x35fa024c4ad08d2 0x1b2027ccc90702))) (q (q (w 0x344403e40298052 0x38540058d6e80a3 0x14e60087068017 0x29a200ec01d0a21) (w 0x85a02ac7d30f7a 0x318a02cc45f0042 0x201c53983b50b1a 0x1f4c3ea87470f36)) (q (w 0x112c003810b0ac2 0xfc3bf405f8402 0x2b7c02c8dc4807f 0x10dc1cf882a80b3) (w 0x18e2348e6c80c3 0x28f43d687df0699 0x1d9c3be834a80cb 0x1be28b86fe80d3))))))) (q (q (q (q (q (q (w 0x1582038c4f9170d 0x32ec01640738216 0x1de3668ba51a5a 0x102a03ec4f90f5d) (w 0xa1c0b8407f96b6 0x10ec36040818402 0x34aa043c7f70d7e 0x263a044c02d0a76)) (q (w 0xa24564408b8d9a 0x18ac2be8b290f82 0x14fc23684ed019a 0x33da046c9b707de) (w 0xc0c141408f8afa 0x25619082d08123 0x323a04bc1cd0bed 0x2662be86291b42))) (q (q (w 0x1ca04dc1ab1df1 0x3d419f40738896 0x18204ec2d705a2 0x11a425684a3011a) (w 0x32439c8bf5016e 0xb5c18e831f005a 0x49411f82d1012a 0x87c59d82eb054e)) (q (w 0x1ce42348b4280c3 0x19d421885da811b 0x34b434784a1094a 0x2fd401685490c5e) (w 0xb4416b809d01ea 0x18410f82950356 0x49404682d680c3 0x87c030823d047e)))) (q (q (q (w 0x176c20483f080c3 0x19d4236808d8baa 0x6a416881f31cda 0x186030821f0056) (w 0x19d42ea84350bb1 0x27629e802c812b 0x1cd404fc43b0031 0x272050c6c10d7e)) (q (w 0xa4252409d8a76 0xb2014c07f0816 0x28e6968d2f159a 0x259a053c6cd19f9) (w 0x2ae01680190c4e 0x289a057c0451349 0x28d205ac393068a 0x3f400c8087086e))) (q (q (w 0x21e60d86291562 0x2e6259878710ad 0x20ec46a80731159 0x22ea039c8eb113a) (w 0x20f205dc83b145a 0x210a05ec857050e 0x2f605e828104fa 0x2f441a8115105d)) (q (w 0x30e0f7816a817b 0x1afc48a8303127d 0x257c0b885f90e86 0x8040a98267027a) (w 0x31e35188e4818b 0x8042ef803b1531 0x15602a855e8077 0x32606380011aa9))))) (q (q (q (q (w 0x33626382b5189d 0x20c4429827d10d9 0x13407640b98172 0x2b0c3ac81fa809b) (w 0x13c52240cf84f6 0x9a45bf404f843e 0x2f4c20985d281a3 0x35e2fc89fa81a7)) (q (w 0x3665768dc712dd 0x1b0435f86310139 0xcd4044409d8d96 0x226365809d066e) (w 0x20ea042c0851139 0x27646a889d0216 0x232206dc21911e1 0x37e46588d50a2e))) (q (q (w 0x29da02fc28700bd 0x112c47540e18c52 0x14423a40e591aa 0x31e4256801880a3) (w 0x34044018a5081cf 0x3a61bd85e903fe 0x334a075c4f91581 0xa1c53940ed8d92)) (q (w 0x306c194808681df 0xfdc29440878aa6 0x2da078c6030c8a 0x22444540b781e6) (w 0x446580c90d4e 0x23743f3884e8113 0x322079c89d10f2 0x181429540f58c32)))) (q (q (q (w 0x1afc19a89be81f3 0x2cc0f141018d7a 0x40e5768283037e 0xab4263800f0099) (w 0x1366268878801f 0x14a083c2a71445 0x2dca029c05b04e2 0x39bc168410b85b6)) (q (w 0x43e5a8863e821b 0xfc207fc0ff0219 0x4362ea85d9086a 0x6ac086809501fd) (w 0x2a4a04acab90446 0x23c207fc05b04ea 0x18bc018410d8002 0x32018c6bf0466))) (q (q (w 0x1bc464411197a2 0x232c44e88791076 0x18a4047411591aa 0x357c405408f8b5e) (w 0x466693888a822f 0x46e49781ab0851 0x1a5434b84b70b7d 0xb6407b809e823b)) (q (w 0x71c41d409f8d7e 0x47e42788c9115a 0x1762090c915127d 0x209c62641298b02) (w 0x4a4715412d80b6 0x8400e412f8bba 0x1642168dc4803b 0x12202cc6c912ce)))))) (q (q (q (q (q (w 0x4c65678035149e 0x262020c0410091 0x62024c433086e 0x289a00cc02b004e) (w 0xca4018402781c6 0x13fa015c0770112 0xccc0f080fb01ee 0x2f5409087788063)) (q (w 0x23c06440e384e2 0x331440e851081ef 0x3e2090c469095a 0x160406940f98e12) (w 0x160408d4133998a 0x26621980988237 0x306c196804901cd 0xa9c53184c30b7e))) (q (q (w 0x12655186cd020e 0x1c0443c87ad0e25 0x239c00686fd053e 0x146428d80510f6e) (w 0x30740228c0b01be 0x446580331176 0x5b41d7808911aa 0xdc476b400d84fa)) (q (w 0x23240988cc50e4e 0x17c01f84f70066 0x39400088cb11ba 0x22446a88ad11d6) (w 0x15f4041403f850e 0x23942ee85f9071a 0x28cc55f8c650766 0x1ecc4a288070f3a)))) (q (q (q (w 0x23ac07283150db6 0x235445d80010066 0x213a022c8ad0112 0x2a6a022c04501ee) (w 0x37c03c405188d2 0x222c2d2838d00a2 0x1ef461087cb029a 0x9ec40287470eb6)) (q (w 0x235401d88e50afa 0xfac1d3405191d6 0x4ac0d080230b4a 0x12e2be848f0096) (w 0x101c08b812b0b49 0x17e314857d0002 0x175402f8cc50095 0x14455f85dd01c2))) (q (q (w 0x23942be862901a6 0x3c43389630076 0x334263884f002a 0x22b40728001008a) (w 0x22446a88eb0682 0xd5c5b480f8802b 0x14007886711ba 0x25243e983b509f6)) (q (w 0x1efc3de89cd0f3a 0x31fc08481050f76 0x37c4648eeb004e 0xd0407280011196) (w 0x5446e808911aa 0x25d2002c8ad11d6 0x18bc4df802d00ce 0x101c56485d31d4a))))) (q (q (q (q (w 0x40908cc50042 0x104494400f8112 0x142c0800f01a6 0xa002c0c9002a) (w 0x1ecc2f3880718ca 0xc5436d87e101d2 0xcc0728003915a 0x23ac00080051176)) (q (w 0x3e456808911aa 0x267c2f387d101e1 0x3c18a87e101d2 0x237400280331176) (w 0x22446a8001002a 0x2322002c8eb115a 0x1b344758b8b01d6 0x22ec456808911aa))) (q (q (w 0x232c002889d16ce 0x26436e400f8002 0x23941c68aa31836 0x25143ce8a33155a) (w 0x3c46e83150f66 0x1b345b380331176 0x23540008005113a 0x1647588ad0112)) (q (w 0x2e4c472808f109d 0x1ecc4a2879d1466 0xcc45d83150db6 0x22441d80e50002) (w 0x3e47588ad000a 0x219c4b1828102e5 0x3bc44e4015909e 0x323c0a680150092)))) (q (q (q (w 0x1be43ce83b5071a 0x1c475808901ca 0x132003c08f109e 0x1dc05388c9010e) (w 0x1efc3ea80730d9a 0x44658629000e 0x20ec456808911aa 0x2374064800f000a)) (q (w 0x34c66280de800f 0x15f4047862902fe 0x1447580890002 0x1c27b88dd001e) (w 0x31c08c8629014e 0x2a7a003c00111ba 0xc8c06f88c9151a 0x31c04486cd00ee))) (q (q (w 0x2322007c0010232 0x5646a80df004e 0x128c2a580bf00d9 0x163c1c68d9f002e) (w 0x1f4c25684690fd6 0x232c03e855f1176 0x367a00bc0010232 0x1f4c45d87eb13b2)) (q (w 0x145426d80730006 0xfc42788cb002e 0x27400a858b113a 0x20ec00388eb001e) (w 0x22b407288d5000a 0x22ea001c0010112 0x1d9c18a824b170a 0x21e43e982710f62)))))))) (q (q (q (q (q (q (q (w 0x2c1c63680730606 0x464465851509b6 0x3c04e8015113a 0x394002883b000e) (w 0x17e40008089115a 0x9c412540178006 0x25d4181887900ae 0x862fc8b0718da)) (q (w 0x327c2eb84070a21 0x844df86b90352 0x4cc3b3801d1592 0x1f42af88bb0fa6) (w 0xc2fc8101002e 0x3c44e809d002a 0x446580c70232 0x22446a883b01ca))) (q (q (w 0x1400388eb115a 0x408081188007 0xc07a80030d92 0x259c0188118800b) (w 0x1fb40a985f910f2 0x213c46e8eeb016a 0xc36485b50b4e 0x14464800101be)) (q (w 0x162003c089115a 0x22430f81810032 0x2d945248878801f 0xc364884f1dd6) (w 0x35c02c4015800a 0x252400a80851772 0x3c46e8e7f0f7e 0x232400080df0006)))) (q (q (q (w 0x1c04488ad000a 0xacc08f8878801f 0x1b2446e86950182 0x2cb200ac0050006) (w 0x26d410286dd06a2 0x1b2400780150302 0x3dc007c0070006 0x17e45478cce802b)) (q (w 0x1f0c3f682b50eda 0x39fc775869501da 0x3c023801511ba 0x37c00186c9000e) (w 0x22400288c90002 0x160008d268007 0x6c05081ab013d 0x1444583330446))) (q (q (w 0xc2d685b30112 0x1405180c8800b 0x5dc5b98bdc800b 0xc2437c877b0e26) (w 0x1f2c0af875d13a2 0x258c10082bf05ba 0x2274427886704f6 0x3e1998282800f)) (q (w 0x176200ac0071116 0x331c31781c107e2 0x35470e842905fa 0x8740008a530482) (w 0x102404b40178cea 0x33a435b85db0baa 0x2d0c33a81250246 0x1d2405b8aec8037))))) (q (q (q (q (w 0x90400b80d50666 0x8745a1801b14a6 0x32c0fe40178002 0x16045888aed012a) (w 0x46400083331a16 0x1434685b3002e 0x1606480030002 0xca436680890141)) (q (w 0x6c0158aa28037 0x14366829b023a 0xc2d685b30b72 0x133c07f883a800b) (w 0x2374002887902a6 0xc2dc884f0b5a 0xacc096883a8037 0x232400d8ab713e6))) (q (q (w 0x232c366807701be 0x54c04488d50002 0x16b446e800510f2 0x6e00185b9109e) (w 0x1be43b681fb00a5 0xfec3df87c30886 0x454626805509fa 0x54c46a883b013a)) (q (w 0x213c43c889d04de 0x219a00ec8c901be 0x22400e82ad018a 0x237447580011196) (w 0x6c44e85b30b5a 0x16e4427800510f2 0x402010c68d0006 0x258c52f80090bf2)))) (q (q (q (w 0x80443c88dd10ce 0x9e42788eb113a 0x40418180691965 0x31f2015c89d0d7e) (w 0xac31880e3137e 0x9c503883b013a 0x22446a868d0042 0x8042d688dd02a6)) (q (w 0x227413785b311d6 0x213c00288790036 0x182010c0030b72 0x222c4b186fd0216) (w 0x29fc07980090fe2 0x2274100887911ba 0x46a013c83b109e 0xc6030802b85e6))) (q (q (w 0x222c659830500d1 0x34201dc89d10f2 0x1c43a288bb08d2 0xc443389630102) (w 0x27401385f90076 0x235400088cb1076 0x16b446e81530112 0x9bc2d988eb0402)) (q (w 0x1443c801b113a 0xc25b85b9109e 0xdac017891e8063 0x164c12685e705ca) (w 0x24545438d0f0462 0x6cc4e689d112f2 0xafc06787450e86 0x219c4b18a5f1842)))))) (q (q (q (q (q (w 0x9bc47588dd02a6 0xbe4278879113a 0xfac4768e190269 0x25bc04685d50186) (w 0x87c2c081ab0506 0x274c659403b8002 0x227413781531116 0x267c00f403f90f2)) (q (w 0x243f48583026e 0x22ec2fc8a7f0f32 0x87c027803b0066 0x4018802f007e) (w 0x16b446e808911aa 0x2274100800510f2 0x213c2d988eb0036 0x2601080030b72))) (q (q (w 0x1c0418684430e25 0x1e144e5801f8c9a 0x1c7c3a586fd100a 0x1fbc3f887eb01ba) (w 0x18c43178a7f005a 0x16b446e88d50bf2 0x2274100800510f2 0x213c2d988eb0036)) (q (w 0x22406f80030b72 0xc600080091192 0x1e144e58a3d003d 0x1c7c3a586fd100a) (w 0x29fc3f787f10fd6 0x2f3200fc26f0402 0x1fc438f874b0dfa 0x272a01dc26f0fde)))) (q (q (q (w 0xbc018803f0122 0x1443c801b113a 0x22446a85b9109e 0x16b446e85b311d6) (w 0x2a438840318006 0x1ba4389803500ba 0x4dc38087030482 0x1d1c3de8c210f0a)) (q (w 0xe64018877d0ef2 0x180c302803b0b26 0xbc01f821f003e 0x16b446e815311aa) (w 0x9bc2d988eb0402 0x1443c801b113a 0x8400185b9109e 0x24464808901be))) (q (q (w 0x1606480011196 0x24f444e810710cd 0x235400088cb00de 0x232004c0050112) (w 0x167c2ce83a10256 0x324000857d0c52 0x24a00dc003000a 0x201c00985270086)) (q (w 0x1f4c3ea87b10f7a 0x22ec41d839b14de 0x130c26787ed0066 0x37c00188d51196) (w 0x237446480890002 0x27bc09c401f8036 0x1404580030c02 0x8425b801e8043))))) (q (q (q (q (w 0x22c44e88eb0006 0x11a45dd401f800a 0x22ec05780ba8043 0x219c4b180210066) (w 0xa8414f82951076 0x2240008a8304ca 0x8600280c90006 0x247a018c4cf1941)) (q (w 0x1ec400980430072 0x1fb41cc8a6f0fa6 0x37c46a80331176 0xccc0af40139192) (w 0x102c03f8dbb0606 0x27bc00880bd071a 0x4c2618d9d0fda 0x37c46480311076))) (q (q (w 0x7c2f485e70042 0x224000808b113a 0x23ac06480050006 0x1ea009c01b11ba) (w 0x2e404e8b690222 0x5d405286cd10ce 0x1d400183af0112 0x2445d401f909e)) (q (w 0xf400f80218066 0x1c843e98b9114fe 0x1ef44e688071292 0x16c3dd87bf0f86) (w 0x232c06f88c9189a 0x237404488d50002 0x1b200fc8790036 0x1d44d189810a96)))) (q (q (q (w 0x39b44454035896e 0xd5c3f886fd1472 0x11a443c8035071a 0x2a0c1558867001a) (w 0x2354013889d000a 0x1dc04e801b0006 0x7c03a80890192 0xba00fc8eb0026)) (q (w 0x1a4c34c86cd055a 0x20ec013c4cf1296 0x140018013003e 0x9c00140138036) (w 0x1fc200fc01b000a 0x1842c982db19b6 0x54c014803f071a 0x213c008801d056e))) (q (q (w 0x22446a80011196 0x21e447580c90006 0x1a6400f883b11ba 0x1434986cd113a) (w 0x1bf4032401d8036 0x13f402a87c30c8e 0x37c4648115189a 0x227441d887911aa)) (q (w 0x18c08c4027813a 0x2674433800d004e 0x99444e809d003a 0x22434986990d9a) (w 0x1400180011196 0x20ec47580130192 0x84464400d803e 0x3425b84c301be))))))) (q (q (q (q (q (w 0x443c801f1076 0x5a006c0030112 0x30744338977052a 0x22c44e80331176) (w 0x20ec00080c901be 0xc002800d0062 0x1fa00bc08911aa 0x222c6368b5b075a)) (q (w 0x36744f78011000e 0x22446a80170986 0x181430185f9075e 0x22c46e88eb0026) (w 0x1400d800d0062 0xa5400a40078006 0x22c0038a83053e 0x17e43018605001a))) (q (q (w 0x22446a88eb0026 0x23740028003075e 0x3712003c0c90036 0x21e4229808b01da) (w 0x6407e80090156 0xcc45d80df1192 0x280c30c86bf1076 0x1b245728d9915a6)) (q (w 0x22400080c9000e 0x322001c0050006 0x35bc0018e15024e 0xe001800b0006) (w 0x44a002c0250635 0x16045634007844e 0x1e2c080068013 0x277c0df80ad11b9)))) (q (q (q (w 0xa3c0e685c3029a 0x105425c88eb0046 0x16044b781291bce 0x23c447782270356) (w 0x470a80b30162 0x3852005c00309ca 0x26a006c00101b2 0x13c40d581290972)) (q (w 0x360008e15001a 0x20344d789151255 0x23bc43388790d06 0xcc4008c003055e) (w 0x52c16d8cc9005a 0xb6416b8e1f0606 0xfbc2e785d10b96 0x3854113800d07da))) (q (q (w 0x6ac008400d8002 0x36c0008e150b02 0xb6c0008e15044e 0x2bb41f78e6e8023) (w 0x470a801112de 0xfb44b74011801a 0x340008e151b1e 0x385401580108027)) (q (w 0x26c0008013001a 0x2372006c0011c2a 0x53401689e7037e 0x252409b800716a2) (w 0x43433f881514b2 0x379c4758581044e 0x470a800d0166 0x4e00188ee8023))))) (q (q (q (q (w 0x6ac275812f0021 0x340598de70026 0x2d42008c0011c2a 0x31d4011802d1246) (w 0x43a00ac58107a6 0x371c21d810319e6 0x542ee85cb09da 0x160411380b10022)) (q (w 0x38540598de70026 0x2e006800b0002 0xfbc0a58e6f067d 0x176c57780090b9a) (w 0x89c0d585810016 0x470a800d0166 0x4dc0a680068003 0x273448a85870492))) (q (q (w 0x1774343880f101a 0x23bc44e82730606 0x46b781190646 0x21e414180090006) (w 0x408c8d6f001e 0x260018bee800f 0x23bc12e803704c5 0x55a005c0030bf2)) (q (w 0x94002874116ee 0xd3c4c3889d03ba 0x5344a489ff0dfa 0x26e440a880d1032) (w 0x1ac3aa88c90012 0x17e4353869f01f6 0x23ac49480dd0c5e 0x18a446e88ef0c32)))) (q (q (q (w 0x232c43c82db000e 0x2c00180011ade 0x464494833710f2 0x35bc003862911ba) (w 0x6ac6f840058002 0x89c6b780071252 0x24a2004c0010232 0x4646b780070bda)) (q (w 0x8b4433400d8002 0x274409a8137028a 0x26e4407884f029a 0x17e44778689186e) (w 0x35bc003862911ba 0x3416580030002 0x408c8227000a 0xbac433400585b6))) (q (q (w 0x21e4139826d113a 0xcdc47780050016 0x1c31488dd1252 0x408c82271ade) (w 0xcdc58180030012 0x35bc08c80071252 0x6485810002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h81 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1181,(R u6 Z1925 6),Z2811⟩,⟨⟨Z555,Z4082,Z555,Z555⟩,Z1389,Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z739,(R Z1533 u126 126),Z2342,Z3351⟩,⟨Z990,Z1730,(R u121 (R u81 Z2532 81) 121),Z3618⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3872,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u81 Z1251 81) 121),(R u7 Z1973 7),Z2838⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,Z1411,(R Z2219 u123 123),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R Z791 u72 72),Z1563,Z2389,Z3410⟩,⟨(R u81 Z1037 81),Z1778,(R Z2644 u123 123),Z3661⟩⟩,⟨⟨⟨Z433,Z4034,Z433,Z433⟩,(R Z1319 u122 122),Z2016,Z2858⟩,⟨⟨(R u6 Z650 6),Z4126,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u61 Z1432 61),Z2262,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z866 u2 2) u17 17),Z1587,Z2420,Z3505⟩,⟨(R u70 Z1091 70),Z1832,(R Z2697 u114 114),Z3722⟩⟩,⟨⟨⟨Z490,Z4058,Z490,Z490⟩,(R Z1373 u123 123),(R Z2060 u72 72),Z2897⟩,⟨⟨(R u7 Z695 7),Z4158,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2307,(R Z3314 u126 126)⟩,⟨Z931,Z1634,(R (R Z2461 u44 44) u64 64),Z3570⟩,⟨(R u7 Z1130 7),Z1852,Z2756,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3830,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1194,(R u70 Z1941 70),Z2815⟩,⟨⟨Z562,Z4087,Z562,Z562⟩,Z1393,(R Z2166 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z755,Z1537,Z2357,Z3373⟩,⟨Z998,(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,(R u71 Z1988 71),Z2843⟩,⟨⟨Z593,Z4109,Z593,Z593⟩,Z1415,Z2250,(R (R u61 Z3129 61) u62 62)⟩,⟨(R u81 (R u65 Z828 65) 81),Z1567,Z2399,Z3437⟩,⟨Z1045,(R (R Z1795 u67 67) u97 97),Z2679,Z3690⟩⟩,⟨⟨⟨Z459,Z4042,Z459,Z459⟩,(R (R Z1344 u25 25) u59 59),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),(R (R Z4130 u62 62) u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2266,Z3295⟩,⟨Z882,(R Z1610 u64 64),Z2425,Z3512⟩,⟨(R u70 Z1099 70),Z1836,(R Z2723 u49 49),Z3752⟩⟩,⟨⟨⟨Z510,Z4062,Z510,Z510⟩,Z1377,(R u121 Z2093 121),Z2906⟩,⟨⟨(R u7 Z706 7),Z4162,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1506 u62 62),Z2317,Z3319⟩,⟨Z942,Z1639,Z2473,Z3577⟩,⟨(R u71 Z1148 71),Z1880,(R u50 Z2766 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3860,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1202,(R u70 Z1949 70),Z2823⟩,⟨⟨Z568,Z4092,Z568,Z568⟩,Z1403,Z2170,Z3098⟩,⟨Z772,Z1541,(R Z2379 u126 126),Z3380⟩,⟨Z1002,Z1752,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4017,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1997 71),Z2847⟩,⟨⟨Z616,Z4115,Z616,Z616⟩,Z1419,Z2254,(R u61 Z3227 61)⟩,⟨(R u81 (R u65 Z835 65) 81),Z1572,Z2409,Z3446⟩,⟨(R u6 Z1069 6),Z1800,Z2683,Z3710⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z4047,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R (R Z1348 u25 25) u59 59),Z2042,Z2886⟩,⟨⟨(R u70 Z673 70),Z4143,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2271,Z3299⟩,⟨Z905,Z1618,Z2435,Z3524⟩,⟨Z1105,Z1841,Z2742,Z3759⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u73 73),Z4069,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1381,Z2135,Z2910⟩,⟨⟨(R u71 Z721 71),(R (R Z4167 u62 62) u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2326 u125 125),Z3327⟩,⟨(R Z973 u52 52),Z1693,Z2482,Z3598⟩,⟨(R u71 Z1155 71),(R (R Z1900 u69 69) u97 97),(R (R Z2800 u114 114) u126 126),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3864,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1212 u72 72),Z1958,Z2834⟩,⟨⟨Z575,Z4098,Z575,Z575⟩,Z1407,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z786 u72 72),Z1552,Z2384,Z3386⟩,⟨(R u81 Z1031 81),Z1760,Z2627,Z3653⟩⟩,⟨⟨⟨Z425,Z4029,Z425,Z425⟩,Z1306,(R u71 Z2003 71),Z2854⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,Z1423,Z2258,Z3247⟩,⟨Z856,Z1578,Z2414,Z3491⟩,⟨(R u6 Z1076 6),Z1828,Z2693,Z3716⟩⟩,⟨⟨⟨Z481,Z4052,Z481,Z481⟩,Z1360,Z2049,Z2893⟩,⟨⟨(R u70 Z679 70),Z4154,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2276,Z3309⟩,⟨(R u81 Z925 81),Z1623,(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨(R u7 Z1120 7),Z1848,(R Z2751 u125 125),Z3763⟩⟩,⟨⟨⟨(R Z551 u44 44),(R (R Z4075 u62 62) u126 126),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1385,(R (R Z2142 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨(R u71 Z729 71),(R Z1529 u126 126),Z2330,Z3335⟩,⟨Z982,(R u50 Z1705 50),Z2486,Z3614⟩,⟨Z1172,(R u6 Z1918 6),Z2806,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3827,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R Z1184 u8 8),(R u70 Z1935 70),Z2812⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,Z1390,Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z746,Z1534,(R Z2353 u62 62),Z3352⟩,⟨Z992,(R (R Z1741 u66 66) u97 97),(R u50 Z2560 50),Z3619⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3875,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1255 121),(R u7 Z1976 7),Z2839⟩,⟨⟨Z580,Z4105,Z580,Z580⟩,Z1412,(R Z2220 u123 123),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u81 (R u65 Z821 65) 81),Z1564,Z2390,Z3432⟩,⟨Z1039,Z1780,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨Z434,Z4035,Z434,Z434⟩,(R Z1320 u122 122),Z2019,Z2859⟩,⟨⟨(R u6 Z651 6),Z4127,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1449 u25 25),Z2263,(R Z3261 u125 125)⟩,⟨(R u81 Z872 81),Z1589,Z2421,Z3508⟩,⟨(R u70 Z1093 70),Z1833,(R Z2699 u114 114),Z3724⟩⟩,⟨⟨⟨Z493,Z4059,Z493,Z493⟩,(R Z1374 u123 123),(R Z2061 u72 72),Z2900⟩,⟨⟨(R u7 Z697 7),Z4159,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2309,(R Z3316 u126 126)⟩,⟨(R u81 Z935 81),Z1635,Z2466,Z3572⟩,⟨(R u71 Z1139 71),Z1858,(R u50 Z2759 50),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3854,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1196,(R u70 Z1944 70),Z2817⟩,⟨⟨Z563,(R (R Z4088 u62 62) u126 126),Z563,Z563⟩,Z1394,(R Z2167 u122 122),Z3095⟩,⟨Z758,Z1538,Z2359,Z3375⟩,⟨Z999,(R (R Z1745 u66 66) u114 114),Z2594,Z3632⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1286,(R u71 Z1991 71),Z2844⟩,⟨⟨(R Z602 u5 5),Z4110,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2251,Z3211⟩,⟨(R u81 (R u65 Z830 65) 81),Z1569,Z2401,Z3439⟩,⟨(R u81 Z1048 81),(R (R Z1796 u67 67) u97 97),Z2680,Z3696⟩⟩,⟨⟨⟨Z460,Z4044,Z460,Z460⟩,(R (R Z1345 u25 25) u59 59),Z2028,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),(R (R Z4138 u62 62) u126 126),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2267,Z3296⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1612 u64 64),Z2427,Z3515⟩,⟨(R u70 Z1100 70),Z1837,Z2729,Z3756⟩⟩,⟨⟨⟨Z519,Z4063,Z519,Z519⟩,Z1378,(R u121 Z2096 121),Z2907⟩,⟨⟨(R u71 Z714 71),(R (R Z4163 u62 62) u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2320,Z3320⟩,⟨(R Z949 u67 67),(R u1 Z1644 1),Z2474,Z3578⟩,⟨(R u71 Z1150 71),Z1881,(R Z2777 u62 62),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3861,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1204,(R u70 Z1950 70),Z2824⟩,⟨⟨Z569,Z4094,Z569,Z569⟩,Z1404,Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨Z775,Z1543,(R Z2381 u126 126),Z3382⟩,⟨Z1003,Z1754,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4018,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1999 71),Z2849⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,Z1420,Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u81 (R u65 Z837 65) 81),Z1573,Z2410,Z3472⟩,⟨(R u6 Z1071 6),(R (R Z1820 u44 44) u52 52),Z2690,Z3712⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z4048,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1349,Z2043,Z2890⟩,⟨⟨(R u70 Z674 70),Z4144,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2272,Z3300⟩,⟨Z907,Z1619,Z2437,Z3546⟩,⟨Z1110,Z1842,(R Z2747 u125 125),Z3760⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u73 73),Z4072,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1382,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2911⟩,⟨(R u71 Z723 71),Z1513,(R Z2327 u125 125),Z3328⟩,⟨(R Z975 u52 52),(R u50 Z1696 50),Z2483,Z3602⟩,⟨(R u71 Z1156 71),(R (R Z1901 u69 69) u97 97),(R (R Z2801 u114 114) u126 126),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3866,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1214 u72 72),(R u7 Z1965 7),Z2835⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1408,(R (R Z2195 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨(R Z787 u72 72),Z1560,Z2386,Z3388⟩,⟨Z1032,Z1763,Z2639,Z3654⟩⟩,⟨⟨⟨Z427,(R (R Z4030 u62 62) u126 126),Z427,Z427⟩,Z1307,(R u71 Z2004 71),Z2855⟩,⟨⟨(R u6 Z644 6),(R (R Z4121 u62 62) u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1424,Z2259,Z3257⟩,⟨(R u50 Z858 50),Z1579,Z2416,Z3496⟩,⟨(R u6 Z1077 6),Z1829,(R Z2694 u114 114),Z3718⟩⟩,⟨⟨⟨Z484,Z4053,Z484,Z484⟩,(R Z1370 u123 123),Z2051,Z2894⟩,⟨⟨Z682,Z4155,Z682,Z682⟩,Z1481,(R u61 Z2279 61),Z3310⟩,⟨(R u81 Z926 81),Z1625,(R (R Z2458 u44 44) u64 64),Z3566⟩,⟨(R u7 Z1122 7),Z1849,(R Z2752 u125 125),Z3775⟩⟩,⟨⟨⟨(R Z552 u44 44),Z4077,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1386,(R (R Z2143 u44 44) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z730 71),(R Z1530 u126 126),Z2331,Z3337⟩,⟨Z986,(R u50 Z1707 50),Z2487,Z3615⟩,⟨Z1174,(R u6 Z1920 6),Z2807,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z1190,(R u70 Z1938 70),Z2813⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,Z1391,(R Z2164 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z749,Z1535,(R Z2354 u62 62),Z3353⟩,⟨Z994,(R (R (R Z1742 u66 66) u97 97) u114 114),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 (R u81 Z1257 81) 121),(R u7 Z1977 7),Z2840⟩,⟨⟨Z586,Z4107,Z586,Z586⟩,Z1413,(R Z2221 u123 123),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1565,Z2392,Z3434⟩,⟨(R u81 Z1041 81),Z1789,(R Z2646 u123 123),Z3670⟩⟩,⟨⟨⟨Z437,Z4037,Z437,Z437⟩,(R Z1321 u122 122),Z2022,Z2862⟩,⟨⟨(R u6 Z653 6),Z4128,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2264,(R Z3262 u123 123)⟩,⟨(R u81 Z873 81),Z1595,Z2422,Z3509⟩,⟨(R u70 Z1095 70),Z1834,Z2700,Z3746⟩⟩,⟨⟨⟨Z506,Z4060,Z506,Z506⟩,Z1375,(R Z2062 u72 72),Z2902⟩,⟨⟨(R u7 Z703 7),(R (R Z4160 u62 62) u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,Z2311,Z3317⟩,⟨(R u81 Z937 81),Z1637,Z2470,Z3574⟩,⟨(R u71 Z1144 71),(R Z1874 u5 5),(R u50 Z2760 50),Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3858,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1198,(R u70 Z1946 70),Z2818⟩,⟨⟨Z566,Z4090,Z566,Z566⟩,Z1395,(R Z2168 u122 122),Z3096⟩,⟨(R Z760 u8 8),Z1539,Z2360,Z3376⟩,⟨Z1000,Z1746,Z2613,Z3641⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4015,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1993 71),Z2845⟩,⟨⟨(R Z604 u5 5),(R (R Z4111 u62 62) u126 126),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1417,Z2252,(R u61 Z3225 61)⟩,⟨(R u81 (R u65 Z832 65) 81),Z1570,Z2406,Z3441⟩,⟨Z1057,(R (R Z1798 u67 67) u97 97),Z2681,Z3707⟩⟩,⟨⟨⟨Z463,Z4045,Z463,Z463⟩,(R (R Z1346 u25 25) u59 59),(R Z2033 u8 8),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4141,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,Z2268,Z3297⟩,⟨Z898,(R Z1613 u64 64),Z2430,Z3517⟩,⟨(R u70 Z1102 70),Z1838,Z2736,Z3757⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u73 73),Z4064,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1379,(R u121 Z2102 121),Z2908⟩,⟨⟨(R u71 Z717 71),Z4164,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,(R Z2323 u125 125),Z3321⟩,⟨Z951,(R u1 Z1647 1),Z2479,Z3579⟩,⟨(R u71 Z1152 71),Z1886,Z2782,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3862,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1207,(R u70 Z1951 70),Z2830⟩,⟨⟨Z570,Z4096,Z570,Z570⟩,Z1405,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨Z781,Z1544,Z2382,Z3384⟩,⟨Z1004,Z1757,Z2621,Z3651⟩⟩,⟨⟨⟨Z421,Z4019,Z421,Z421⟩,(R Z1295 u58 58),(R u71 Z2000 71),Z2850⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4118,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1421,Z2256,Z3245⟩,⟨(R u81 Z840 81),Z1575,Z2411,Z3488⟩,⟨(R u6 Z1073 6),(R (R Z1824 u44 44) u52 52),Z2691,Z3713⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u73 73),Z4049,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1353,Z2045,Z2891⟩,⟨⟨(R u70 Z676 70),(R (R Z4145 u62 62) u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2274,Z3307⟩,⟨Z916,Z1620,Z2439,Z3550⟩,⟨(R u7 Z1116 7),Z1846,(R Z2748 u125 125),Z3761⟩⟩,⟨⟨⟨Z527,Z4073,Z527,Z527⟩,Z1383,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨(R u71 Z726 71),Z1518,(R Z2328 u125 125),Z3331⟩,⟨(R Z976 u52 52),Z1698,Z2484,Z3611⟩,⟨Z1158,Z1905,(R (R Z2804 u114 114) u126 126),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1246 121),(R u7 Z1967 7),Z2836⟩,⟨⟨Z577,(R (R Z4100 u62 62) u126 126),Z577,Z577⟩,Z1409,(R Z2217 u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨(R Z789 u72 72),Z1561,Z2387,Z3390⟩,⟨Z1034,(R Z1768 u3 3),(R Z2641 u123 123),Z3656⟩⟩,⟨⟨⟨Z428,Z4032,Z428,Z428⟩,(R Z1317 u122 122),Z2005,Z2856⟩,⟨⟨(R u6 Z647 6),Z4122,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2260,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u50 Z860 50),Z1581,Z2418,Z3498⟩,⟨(R u70 Z1086 70),Z1830,(R Z2695 u114 114),Z3719⟩⟩,⟨⟨⟨Z486,Z4055,Z486,Z486⟩,(R Z1371 u123 123),Z2054,Z2895⟩,⟨⟨Z686,(R (R Z4156 u62 62) u126 126),Z686,Z686⟩,Z1482,Z2304,(R Z3312 u126 126)⟩,⟨(R u81 Z928 81),Z1626,(R Z2459 u64 64),Z3568⟩,⟨(R u7 Z1127 7),Z1850,Z2753,Z3776⟩⟩,⟨⟨⟨(R Z553 u44 44),Z4078,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1387,Z2154,Z3052⟩,⟨(R u71 Z732 71),(R Z1531 u126 126),Z2333,Z3339⟩,⟨Z987,(R u50 Z1710 50),(R u121 Z2525 121),Z3616⟩,⟨Z1176,(R u6 Z1923 6),Z2808,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3829,Z161,Z161⟩,Z1193,(R u70 Z1940 70),Z2814⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,Z1392,Z2165,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨Z752,Z1536,Z2356,Z3372⟩,⟨Z995,(R (R (R Z1743 u66 66) u97 97) u114 114),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3627⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u81 Z1260 81) 121),(R u7 Z1978 7),Z2841⟩,⟨⟨Z592,Z4108,Z592,Z592⟩,Z1414,(R Z2222 u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u81 (R u65 Z826 65) 81),Z1566,Z2395,Z3436⟩,⟨(R u81 Z1043 81),(R (R Z1794 u67 67) u97 97),Z2678,Z3689⟩⟩,⟨⟨⟨Z440,Z4040,Z440,Z440⟩,Z1339,Z2023,Z2869⟩,⟨⟨(R u70 Z661 70),Z4129,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u81 Z876 81),(R Z1609 u64 64),Z2424,Z3510⟩,⟨(R u70 Z1097 70),Z1835,(R u61 Z2702 61),Z3749⟩⟩,⟨⟨⟨Z507,(R (R Z4061 u62 62) u126 126),Z507,Z507⟩,Z1376,(R Z2063 u72 72),Z2903⟩,⟨⟨(R u7 Z704 7),Z4161,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u62 62),Z2315,Z3318⟩,⟨(R u81 Z939 81),Z1638,Z2472,Z3575⟩,⟨(R u71 Z1146 71),(R Z1876 u5 5),(R u50 Z2765 50),Z3784⟩⟩⟩,⟨⟨⟨⟨Z187,Z3859,Z187,Z187⟩,Z1200,(R u70 Z1947 70),Z2819⟩,⟨⟨Z567,Z4091,Z567,Z567⟩,Z1402,(R Z2169 u122 122),Z3097⟩,⟨(R Z761 u8 8),Z1540,Z2362,Z3378⟩,⟨Z1001,Z1748,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3642⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1994 71),Z2846⟩,⟨⟨Z610,Z4113,Z610,Z610⟩,Z1418,Z2253,(R u61 Z3226 61)⟩,⟨(R u81 (R u65 Z834 65) 81),Z1571,Z2408,Z3443⟩,⟨(R u6 Z1060 6),Z1799,Z2682,Z3708⟩⟩,⟨⟨⟨Z466,(R (R Z4046 u62 62) u126 126),Z466,Z466⟩,(R Z1347 u59 59),(R Z2034 u8 8),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4142,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2269,Z3298⟩,⟨Z903,Z1617,Z2433,Z3519⟩,⟨(R u70 Z1103 70),Z1839,Z2738,Z3758⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u73 73),Z4066,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1380,Z2117,Z2909⟩,⟨⟨(R u71 Z720 71),(R (R Z4165 u62 62) u126 126),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R Z2325 u125 125),Z3323⟩,⟨Z952,(R (R Z1661 u41 41) u49 49),Z2481,Z3591⟩,⟨(R u71 Z1153 71),Z1892,Z2783,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1210 u72 72),Z1952,Z2833⟩,⟨⟨Z574,Z4097,Z574,Z574⟩,Z1406,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨Z784,Z1546,Z2383,Z3385⟩,⟨(R (R Z1025 u5 5) u17 17),Z1758,Z2626,Z3652⟩⟩,⟨⟨⟨Z424,Z4028,Z424,Z424⟩,Z1298,(R u71 Z2002 71),Z2853⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4119,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1422,Z2257,Z3246⟩,⟨Z845,Z1576,Z2412,Z3489⟩,⟨(R u6 Z1074 6),(R (R Z1825 u44 44) u52 52),Z2692,Z3715⟩⟩,⟨⟨⟨Z474,Z4050,Z474,Z474⟩,Z1356,Z2048,Z2892⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2275,Z3308⟩,⟨(R (R Z919 u3 3) u17 17),Z1621,Z2450,Z3563⟩,⟨(R u7 Z1118 7),Z1847,(R Z2750 u125 125),Z3762⟩⟩,⟨⟨⟨(R Z550 u44 44),Z4074,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1384,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨(R u71 Z727 71),Z1519,Z2329,Z3333⟩,⟨(R Z977 u52 52),(R u50 Z1701 50),Z2485,Z3613⟩,⟨Z1163,(R u6 Z1912 6),(R (R Z2805 u114 114) u126 126),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3871,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1249 121),(R u7 Z1971 7),Z2837⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,Z1410,Z2218,(R u61 (R u57 Z3117 57) 61)⟩,⟨(R Z790 u72 72),Z1562,Z2388,Z3401⟩,⟨(R u81 Z1035 81),Z1777,(R Z2642 u123 123),Z3658⟩⟩,⟨⟨⟨Z431,Z4033,Z431,Z431⟩,(R Z1318 u122 122),Z2011,Z2857⟩,⟨⟨(R u6 Z648 6),Z4124,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2261,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u50 Z863 50),Z1585,Z2419,Z3500⟩,⟨(R u70 Z1089 70),Z1831,(R Z2696 u114 114),Z3721⟩⟩,⟨⟨⟨Z487,Z4057,Z487,Z487⟩,(R Z1372 u123 123),(R Z2059 u72 72),Z2896⟩,⟨⟨(R u7 Z691 7),Z4157,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,Z2306,(R Z3313 u126 126)⟩,⟨Z929,Z1628,(R (R Z2460 u44 44) u64 64),Z3569⟩,⟨(R u7 Z1129 7),Z1851,(R u50 Z2754 50),Z3778⟩⟩,⟨⟨⟨Z554,Z4080,Z554,Z554⟩,Z1388,Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z735,(R Z1532 u126 126),Z2340,Z3341⟩,⟨Z988,(R Z1715 u2 2),(R u121 (R u81 Z2529 81) 121),Z3617⟩,⟨Z1178,(R u6 Z1924 6),Z2809,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
