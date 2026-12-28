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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 15906349229) (lf 8560226109437932765320) (lf 7584194637)) (node (node (lf 116560313417877) (lf 100065759117336) (lf 116560313417877) (lf 116560313417877)) (lf 1396146674501730326) (lf 8855378520966094717072) (lf 1728691)) (node (node (lf 8117414157133615939732) (lf 116561655005256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 121510733439179) (lf 3244301)) (node (lf 10846928735012546469894) (lf 141300197728417) (lf 123710025113761) (lf 3408201))) (node (node (node (lf 92369178460297) (lf 1523717) (lf 92369178460297) (lf 92369178460297)) (lf 16040452263) (lf 7315628109) (lf 140203907735787)) (node (node (lf 117659959279767) (lf 117659019165736) (lf 117659959279767) (lf 117659959279767)) (lf 35737953558569) (lf 119311307415701) (lf 136904768684216)) (node (node (lf 14966579351) (lf 14631485526) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 6510321693) (lf 3473689)) (node (lf 22542605918217) (lf 5704884293) (lf 23891640388) (lf 3408215))) (node (node (node (lf 1433759) (lf 14362001415) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 6375989319) (lf 9372026984762366017710)) (node (node (lf 101715094446217) (lf 17047126068) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 999917878962176198) (lf 141304358969585)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 1576312102153994270) (lf 3506473)) (node (lf 101716705222793) (lf 127007486189767) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 29138736029715) (lf 14362001425) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476628) (lf 62127843434569) (lf 132507191877809)) (node (node (lf 1286173) (lf 1786042) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 136904298930389) (lf 3195139)) (node (lf 1017911383730471076) (lf 35738356162593) (lf 9371954918370892693662) (lf 3277117)) (node (lf 15772115115) (lf 110514274869385) (lf 1117024664621220008) (lf 3342703)))) (node (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (lf 4228259887) (lf 181424653697099) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 14430150867) (lf 25233924152)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 122610245001371) (lf 3211535)) (node (lf 11745435815) (lf 9445602264933595480224) (lf 123709622460577) (lf 3195211))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 35737416622121) (lf 15906480331) (lf 132507192058063)) (node (node (lf 10330428900450345598996) (lf 15704850472) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136297) (lf 990910679573217428) (lf 761917)) (node (node (lf 53328528793625) (lf 131955757547606) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787617948) (lf 123709890978005) (lf 3277089)) (node (lf 10920688686960707141640) (lf 13691846853) (lf 1892455) (lf 3539287))) (node (node (node (lf 1187857) (lf 10201735192) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 999917328870719638) (lf 141304358904001)) (node (node (lf 8265006124671624773776) (lf 17047535718) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309487) (lf 123710025195679) (lf 3375413)) (node (lf 8560081976655523119240) (lf 126457663258823) (lf 132506789404841) (lf 3457381))) (node (node (node (lf 29139004497941) (lf 15033171985) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447573) (lf 62128917192777) (lf 141303419347121)) (node (node (lf 6241361941) (lf 16107651184) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 136903762026649) (lf 3350935)) (node (lf 3557138469) (lf 11806208975238779502624) (lf 53332689952801) (lf 3375425)) (node (lf 7315267629) (lf 128107668906183) (lf 131407411962059) (lf 3457393)))) (node (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 7449600047) (lf 119860593524939) (lf 130307833036972)) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 51132995510293) (lf 25233924152)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 999920078253801626) (lf 3326223)) (node (lf 127005338443943) (lf 1450199766641705027) (lf 9445746397716005191840) (lf 3342673))) (node (node (node (lf 1679517) (lf 1916933) (lf 1679517) (lf 1679517)) (lf 91880723694654925561987088) (lf 14832738501) (lf 140203773485287)) (node (node (lf 88520954929301) (lf 12483723316) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 1761367) (lf 141304358756543)) (node (node (lf 53330676293661) (lf 15436824678) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211759) (lf 121510733455517) (lf 3162407)) (node (lf 101716705222823) (lf 47833655337027) (lf 196819494158374) (lf 3211615))) (node (node (node (lf 663569) (lf 1523729) (lf 663569) (lf 663569)) (lf 1482931) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 7969822190145161576584) (lf 15704965174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 119311441764505) (lf 141303956119745)) (node (node (lf 1400997) (lf 17047617648) (lf 1400997) (lf 1400997)) (lf 140200551866527) (lf 122610245099727) (lf 3506485)) (node (lf 102816082665643) (lf 44535120453641) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 83417800140907063963435012) (lf 1916945) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 828761849185206420) (lf 123709085573321) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 116561118134336) (lf 12684861595) (lf 12684861595)) (lf 9150449853405299277976) (lf 136903761928345) (lf 3514795)) (node (lf 12148121765) (lf 106115691389105) (lf 12986944728738600452128) (lf 3522881)) (node (lf 11611234469) (lf 114912455598217) (lf 1071986469458690218) (lf 3375481)))) (node (node (node (node (lf 79790579942186610048679940) (lf 10200743941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 6241787981) (lf 62129856897071)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 1531274456545656852) (lf 136904835801273)) (node (node (lf 10671579287) (lf 15705210964) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 53332555767885) (lf 3277077)) (node (lf 15503646887) (lf 5167947843) (lf 15772475619) (lf 3473749))) (node (node (node (lf 9961593105864873607174) (lf 1187847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 1695823) (lf 140203773485231)) (node (node (lf 119307817394327) (lf 14631206964) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 188022327394326) (lf 140754602934462)) (node (node (lf 88521357631641) (lf 2080986) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405495) (lf 1826911) (lf 3326247)) (node (lf 101716705222821) (lf 56630687883331) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 1712273) (lf 13422362641) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 16040845519) (lf 141303419363561)) (node (node (lf 120409073885339) (lf 12886425664) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 136903762043081) (lf 1157564758318907584)) (node (lf 1466535) (lf 9371810785588483047582) (lf 140202699612319) (lf 3424567)) (node (lf 129205167038635) (lf 1477220814650114056) (lf 1117024664621465800) (lf 3539303))) (node (node (node (lf 117110136316053) (lf 2080785) (lf 117110136316053) (lf 117110136316053)) (lf 31339772698647) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 126456722931776) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 9150593986187843141784) (lf 3211529)) (node (lf 30239724216359) (lf 106115557171361) (lf 141302345490653) (lf 3227973)) (node (lf 12685025453) (lf 128107668971721) (lf 1941613) (lf 3473785))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3375485) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 7584194605)) (node (node (lf 1237015) (lf 12483493912) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 8855446076609906966672) (lf 15168323762)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 121510733439131) (lf 3260685)) (node (lf 10847144907794660253702) (lf 7121298999747529801888) (lf 123709890961617) (lf 3424585))) (node (node (node (lf 109961364504713) (lf 12885426181) (lf 109961364504713) (lf 109961364504713)) (lf 16040583343) (lf 14027432139) (lf 132507192090831)) (node (node (lf 1253401) (lf 14631108648) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 123159664394326) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 6241820749) (lf 3490073)) (node (lf 26940786647049) (lf 97926090784102505085681668) (lf 23891640356) (lf 3424599))) (node (node (node (lf 1695903) (lf 1785863) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 119307280490633) (lf 12483739702) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 999917878962176150) (lf 141304358969569)) (node (node (lf 123708011454617) (lf 17047486560) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 123710025195735) (lf 3211569)) (node (lf 128105521225897) (lf 127008023060679) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 46730922074131) (lf 14362484822) (lf 46730922074131) (lf 46730922074131)) (lf 1387139475112755220) (lf 62128917192783) (lf 141303419347177)) (node (node (lf 2214830101) (lf 15033909344) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 123709622493337) (lf 3219847)) (node (lf 1351717) (lf 35738221944865) (lf 1843297) (lf 3244351)) (node (lf 1417261) (lf 119311039013063) (lf 131407546245323) (lf 3375473)))) (node (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (lf 7449485359) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 14630977560) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841239) (lf 14698586323) (lf 25233924152)) (node (node (lf 4228112407) (lf 15705112648) (lf 4228112407) (lf 4228112407)) (lf 4362575925) (lf 120410684874907) (lf 3244303)) (node (lf 12282306727) (lf 9445602264933327044768) (lf 141302345375905) (lf 3342667))) (node (node (node (lf 1417361) (lf 1785861) (lf 1417361) (lf 1417361)) (lf 62126769446959) (lf 14027432133) (lf 132507192058031)) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136281) (lf 972894631594852500) (lf 208914457788476)) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (lf 851282596235411612) (lf 123709890977997) (lf 3178789)) (node (lf 10920724715757726105608) (lf 14228717765) (lf 61029808136231) (lf 3195229))) (node (node (node (lf 139273) (lf 11275477032) (lf 139273) (lf 139273)) (lf 8855301943827497287824) (lf 14966989007) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 14631223350) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 123709622509781) (lf 141304358772929)) (node (node (lf 8265006124671624741008) (lf 16108044400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309471) (lf 140202833862871) (lf 3391797)) (node (lf 8560118005452542083208) (lf 126458200129735) (lf 136904835915977) (lf 3506533))) (node (node (node (lf 46731190542357) (lf 15033573472) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 101553310987325458780586000) (lf 141303419314385)) (node (node (lf 6241624093) (lf 16644522104) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594024) (lf 136904298930377) (lf 3416479)) (node (lf 10773132750418941878276) (lf 11806208975238511067168) (lf 53332555735073) (lf 3408193)) (node (lf 4094009381) (lf 119310502125705) (lf 131407411765419) (lf 3482023)))) (node (node (node (node (lf 581639) (lf 57349) (lf 581639) (lf 581639)) (lf 11879702699) (lf 128656686547147) (lf 131957301805228)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 186923151433796) (lf 141303956185305)) (node (node (lf 10805829783) (lf 14631469140) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 990912328639266970) (lf 3522835)) (node (lf 127005875314855) (lf 1613893) (lf 9445746397716005126304) (lf 3375445))) (node (node (node (lf 1679533) (lf 16107044869) (lf 1679533) (lf 1679533)) (lf 91882494582086001678942224) (lf 15906480325) (lf 131407411994831)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 52232641372183) (lf 140203773386943)) (node (node (lf 53330676293657) (lf 1917146) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 1008927827197264028) (lf 3211559)) (node (lf 128104984289447) (lf 47834058006599) (lf 131407277777123) (lf 3318163))) (node (node (node (lf 1187977) (lf 1523857) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 16040714443) (lf 1657386792661942320)) (node (node (lf 7969822190145161560200) (lf 131953610063926) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 123709622509769) (lf 141303419248833)) (node (node (lf 1466533) (lf 17047683192) (lf 1466533) (lf 1466533)) (lf 140200551833775) (lf 140202699612375) (lf 3522869)) (node (lf 129204361732267) (lf 44535120437257) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 83418980732527781374738436) (lf 1917073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846776247694688404) (lf 132505178595529) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 117660629778496) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 8265118743802991411352) (lf 3547567)) (node (lf 99517413531813) (lf 106115691389089) (lf 1585320401457250336) (lf 3547567)) (node (lf 12684992683) (lf 128107668906181) (lf 1071986469458493610) (lf 3408249)))) (node (node (node (node (lf 79791760533807327459983364) (lf 11274616837) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 7315529805) (lf 1648379043718479918)) (node (node (lf 100066162573463) (lf 12483625000) (lf 100066162573463) (lf 100066162573463)) (lf 31339772813353) (lf 121510599237843) (lf 140754200363224)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 6510321749) (lf 3375385)) (node (lf 1035927981531660455) (lf 5704818755) (lf 1892579) (lf 3490133))) (node (node (node (lf 1302673) (lf 1523719) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 5436465223) (lf 140203773452495)) (node (node (lf 119307280507017) (lf 15704948788) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 1540282755446259734) (lf 1153061708313116862)) (node (node (lf 106113677910169) (lf 126458870415456) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 53332690001999) (lf 3408169)) (node (lf 128104984289445) (lf 56630687948871) (lf 1071984270166999238) (lf 3440993))) (node (node (node (lf 1543675923) (lf 13422960712) (lf 1543675923) (lf 1543675923)) (lf 31339638464533) (lf 8781650092566125297862) (lf 132507192074449)) (node (node (lf 120409073901723) (lf 13423296584) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 119311441666201) (lf 1157561459784024256)) (node (lf 1859751) (lf 9371806279240076607646) (lf 140202699579599) (lf 3473719)) (node (lf 12550791339) (lf 1477224663142154248) (lf 1117024664621465768) (lf 3162479))) (node (node (node (lf 117110136348821) (lf 2080913) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 15705047104) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 9150593986187708924056) (lf 3227913)) (node (lf 56628003282983) (lf 141300197728441) (lf 123710025179345) (lf 3342661)) (node (lf 15906250925) (lf 128107668906121) (lf 925805) (lf 3506553))))) (node (node (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (lf 1433647) (lf 8560262142083443769480) (lf 893005)) (node (node (lf 30238247673875) (lf 105563317338136) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091763) (lf 8855446076609906933904) (lf 2039929)) (node (node (lf 2214846487) (lf 14631370824) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 121510733373595) (lf 3326221)) (node (lf 88859811120685952419553286) (lf 9445602264933595545776) (lf 141302345474265) (lf 3457353))) (node (node (node (lf 109962438246537) (lf 13422362629) (lf 109962438246537) (lf 109962438246537)) (lf 8781505959783715651750) (lf 13758980293) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 123156577386536) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 990910679573217476) (lf 893021)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864795044787683500) (lf 6241820701) (lf 3522841)) (node (lf 89462576903014139050622984) (lf 117111747322053) (lf 23891312676) (lf 3473751))) (node (node (node (lf 1695919) (lf 1916935) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 119309428007061) (lf 105565330604086) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 972895731106496662) (lf 141304358969537)) (node (node (lf 7084274890716363292816) (lf 15705358438) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 123710025195727) (lf 3309873)) (node (lf 6789194545579406164104) (lf 127008023109831) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 46731190509587) (lf 1785873) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608667668) (lf 53331750395977) (lf 132507057856721)) (node (node (lf 6241394717) (lf 15436562534) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 136903762026697) (lf 3227907)) (node (lf 3020234789) (lf 11806208975238779568176) (lf 53332690051153) (lf 3277119)) (node (lf 3288703013) (lf 128107132035271) (lf 130307900334251) (lf 3408241)))) (node (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 4228243495) (lf 129207314784459) (lf 131957302051020)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530086) (lf 14698602707) (lf 25233924152)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 4362575917) (lf 999920078253867210) (lf 3260687)) (node (lf 15503532199) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3178833))) (node (node (node (lf 1679505) (lf 15033171973) (lf 1679505) (lf 1679505)) (lf 62126769446957) (lf 14832771277) (lf 140203907735759)) (node (node (lf 10330428900450345598984) (lf 17047027752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542185) (lf 990909030104334484) (lf 141304358887647)) (node (node (lf 35736342732825) (lf 17047404630) (lf 35736342732825) (lf 35736342732825)) (lf 864795044384964764) (lf 123709890977949) (lf 3195173)) (node (lf 10920724719606218145800) (lf 14228750533) (lf 196819964190790) (lf 3277149))) (node (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 12282405043) (lf 16040730831) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 123157516910646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184567) (lf 119311441764553) (lf 141303956250849)) (node (node (lf 8265006124671490523280) (lf 16644915320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866551) (lf 140202833862863) (lf 3424565)) (node (lf 8560118009301034123400) (lf 126458200178887) (lf 136904835915945) (lf 3539301))) (node (node (node (lf 46732801155093) (lf 15435874321) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571364) (lf 101553901283135817486237712) (lf 141303419314353)) (node (node (lf 10805813403) (lf 2080954) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594008) (lf 123709622395033) (lf 3449251)) (node (lf 11611218085) (lf 11806208974138999439392) (lf 1585320401457348688) (lf 3440961)) (node (lf 7315365933) (lf 128106595147913) (lf 129207851638955) (lf 3506545)))) (node (node (node (node (lf 1122313) (lf 139269) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1679437) (lf 1957999)) (node (node (lf 118208171548823) (lf 17046896664) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 186923151433748) (lf 141303956185273)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 11658630518499183001628) (lf 999919527894007962) (lf 3195157)) (node (lf 12282355879) (lf 4899512387) (lf 9445746397715736690848) (lf 3391829))) (node (node (node (lf 112161730035856) (lf 16643981317) (lf 112161730035856) (lf 112161730035856)) (lf 106114751783085) (lf 15906611405) (lf 131407411994799)) (node (node (lf 101715094462613) (lf 109963242962996) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 188022797295686) (lf 140754603065566)) (node (node (lf 87045020344130017658339344) (lf 16107913328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1432179870104141854) (lf 995415378645057692) (lf 3227943)) (node (lf 128105521160359) (lf 56630687899719) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 1319057) (lf 12885426193) (lf 1319057) (lf 1319057)) (lf 1499315) (lf 14966972615) (lf 1657386792527724592)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 136904298930391) (lf 1157564758855909568)) (node (lf 1859749) (lf 140200551833759) (lf 122610245099679) (lf 3359031)) (node (lf 12550774955) (lf 1477224663142154308) (lf 132506789159081) (lf 3457383))) (node (node (node (lf 99516339658901) (lf 16107315312) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 14631305280) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 9150593986187843240088) (lf 3383707)) (node (lf 98967590600869) (lf 141300197744825) (lf 1585320401323032608) (lf 3490115)) (node (lf 15906218155) (lf 119310502109321) (lf 1062978719843958954) (lf 3424633)))) (node (node (node (node (lf 79791760605864921497911300) (lf 12080021509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 6241755205) (lf 1648378493358686254)) (node (node (lf 117658348617879) (lf 105564391079976) (lf 117658348617879) (lf 117658348617879)) (lf 31339772813337) (lf 121510599237829) (lf 140754200363192)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 53332555767837) (lf 3408153)) (node (lf 1384489) (lf 5167980613) (lf 1925347) (lf 3539285))) (node (node (node (lf 1433745) (lf 12885426183) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 6376005711) (lf 140203773452463)) (node (node (lf 119309428007063) (lf 131953475846196) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023577) (lf 118211661586583) (lf 1153061708313116862)) (node (node (lf 123708011454623) (lf 15705309280) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 53332690001951) (lf 3424553)) (node (lf 128105521160357) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 3473761))) (node (node (node (lf 1234000593027235859) (lf 14227767313) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 33538661720085) (lf 1712209) (lf 132507192074417)) (node (node (lf 102265185861787) (lf 14228602964) (lf 102265185861787) (lf 102265185861787)) (lf 136901614280873) (lf 136903762043033) (lf 3162371)) (node (lf 1466539) (lf 1581121) (lf 140202699579551) (lf 3506487)) (node (lf 15772016811) (lf 1477224663142137864) (lf 1080992019110232232) (lf 3211631))) (node (node (node (lf 98966516727957) (lf 92369177608216) (lf 98966516727957) (lf 98966516727957)) (lf 1396149973103861798) (lf 132506252353737) (lf 1859795)) (node (node (lf 14832345237) (lf 136352327729216) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 122610379350219) (lf 3178765)) (node (lf 56628540153895) (lf 106115557105825) (lf 141302345490649) (lf 3227975)) (node (lf 12684992677) (lf 8560262142083443769540) (lf 7584194637) (lf 3539321))))) (node (node (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (lf 3288719399) (lf 8560262142083443753096) (lf 892973)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091751) (lf 8855446076609772716176) (lf 3080313)) (node (node (lf 4228128799) (lf 123158724870216) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 122610245066907) (lf 3162383)) (node (lf 10847144912193109417990) (lf 9445602264933595545760) (lf 123709890961569) (lf 3490121))) (node (node (node (lf 9887797121271134814212) (lf 14227767301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 14832738507) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 126455112319016) (lf 18143619768329) (lf 18143619768329)) (lf 31339772715033) (lf 8117540287063797563540) (lf 892989)) (node (node (lf 1318945) (lf 15705227350) (lf 1318945) (lf 1318945)) (lf 864795044787683484) (lf 12839366271999003951132) (lf 3211553)) (node (lf 10920724719606218145828) (lf 116561924391109) (lf 195720318058532) (lf 3490135))) (node (node (node (lf 113261375897744) (lf 2080775) (lf 113261375897744) (lf 113261375897744)) (lf 7084346957107568115856) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 101715631349897) (lf 109963377180726) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297269) (lf 999917878962077846) (lf 141304358904033)) (node (node (lf 8264866511433774596240) (lf 131956831289446) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 140202833862875) (lf 3326257)) (node (lf 8560118009301034123428) (lf 117661570236615) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 46732801122323) (lf 1786001) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447589) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 4093878293) (lf 1917114) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 119311307448473) (lf 3260675)) (node (lf 3557105701) (lf 11806208975238779568160) (lf 53332690051105) (lf 3350935)) (node (lf 4094042157) (lf 114912455614601) (lf 130307900137643) (lf 3441009)))) (node (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 7449468967) (lf 129207314800843) (lf 131957302050988)) (node (node (lf 47832446984211) (lf 15704719384) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530070) (lf 1744981) (lf 25233924152)) (node (node (lf 6375858207) (lf 17047289928) (lf 6375858207) (lf 6375858207)) (lf 4362575901) (lf 999920078253867162) (lf 3293455)) (node (lf 100617059377319) (lf 4765294659) (lf 8302034753247350751392) (lf 3211601))) (node (node (node (lf 1417373) (lf 15435874309) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 15906513101) (lf 140203907735727)) (node (node (lf 10330428900450345582600) (lf 100067638165556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953542169) (lf 990910679573102740) (lf 141304358887615)) (node (node (lf 53328528777241) (lf 15034171488) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 121510733455565) (lf 3227941)) (node (lf 10920724719606218129416) (lf 1630279) (lf 196819964190758) (lf 3162463))) (node (node (node (lf 401425) (lf 12215001142) (lf 401425) (lf 401425)) (lf 12550840499) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 7969822186296669536392) (lf 126456051843126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 136903762043093) (lf 141303956250817)) (node (node (lf 1368229) (lf 2081002) (lf 1368229) (lf 1368229)) (lf 140200551866543) (lf 140202833862815) (lf 3473717)) (node (lf 8560118009301034107016) (lf 1646665) (lf 128108608430249) (lf 3359079))) (node (node (node (lf 46732801187861) (lf 15436226662) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571348) (lf 114912858317001) (lf 132506789224625)) (node (node (lf 10537361557) (lf 109964048269376) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433495704) (lf 136904298930329) (lf 3482023)) (node (lf 12148088997) (lf 141300197744829) (lf 1585320401457348640) (lf 3473729)) (node (lf 11879686315) (lf 128107132035269) (lf 1071986469458690250) (lf 3252619)))) (node (node (node (node (lf 40134926082057) (lf 1187845) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 5436448837) (lf 62129856897103)) (node (node (lf 118209782161559) (lf 98967321215016) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 186922681532436) (lf 141303956054201)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 1810525) (lf 3227925)) (node (lf 15503581351) (lf 46734412128323) (lf 9445746396616225063072) (lf 3424597))) (node (node (node (lf 647215) (lf 2080773) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 8707854109071898132676) (lf 140203773485263)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 188022797295638) (lf 140754603065534)) (node (node (lf 87046200935750735069642768) (lf 16644784248) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1432179319744348190) (lf 1008927826794610844) (lf 3309863)) (node (lf 128104447402121) (lf 47834057990211) (lf 131407277777063) (lf 3375457))) (node (node (node (lf 1450129) (lf 12886089792) (lf 1450129) (lf 1450129)) (lf 1532083) (lf 16040714439) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 17047142454) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 123709622509721) (lf 1157564758855778496)) (node (lf 1400999) (lf 7084410014100092207262) (lf 140202699612367) (lf 3408183)) (node (lf 15772000427) (lf 12101424440460528091144) (lf 136904835670185) (lf 3506535))) (node (node (node (lf 117108525703317) (lf 16644186232) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 123158187999296) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 9150562459341049888920) (lf 3178761)) (node (lf 1368103) (lf 106115691323553) (lf 123710025212121) (lf 3178821)) (node (lf 11879686309) (lf 128106595131529) (lf 1071985919098699946) (lf 3449251)))) (node (node (node (node (lf 110512261243017) (lf 12214255621) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 7315497029) (lf 132507192090855)) (node (node (lf 117659959230615) (lf 116559507521576) (lf 117659959230615) (lf 117659959230615)) (lf 66524279136309) (lf 121510599237781) (lf 140754200232120)) (node (node (lf 12819095703) (lf 17047388244) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 6510321741) (lf 3424537)) (node (lf 26940786663461) (lf 5704851525) (lf 7315431461) (lf 3359063))) (node (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 7449747535) (lf 9372026984762366017742)) (node (node (lf 119307817394325) (lf 136351522422836) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 122609976533143) (lf 140203706269886)) (node (node (lf 106113677893785) (lf 131956428636256) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 1576312652513787934) (lf 3457321)) (node (lf 128104447385737) (lf 118211393167559) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 1220629) (lf 14228267092) (lf 1220629) (lf 1220629)) (lf 1387141674337476644) (lf 53331750412361) (lf 141303419363537)) (node (node (lf 119857371906203) (lf 14362820694) (lf 119857371906203) (lf 119857371906203)) (lf 136901614280857) (lf 123709622493385) (lf 3187075)) (node (lf 1859755) (lf 35738356260913) (lf 8265145767599913156766) (lf 3522871)) (node (lf 129205167055019) (lf 128106595147973) (lf 1117020816129196200) (lf 3285391))) (node (node (node (lf 116558702772373) (lf 98966247473176) (lf 116558702772373) (lf 116558702772373)) (lf 1396149973103861782) (lf 8265082710607389065360) (lf 1859763)) (node (node (lf 14832607389) (lf 17047224384) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 122610379350171) (lf 3195149)) (node (lf 56628540203047) (lf 141300197728433) (lf 123710025179297) (lf 3375433)) (node (lf 15906218149) (lf 7969930299079227113608) (lf 7584194605) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255614f82a51165 0x255446282b1115d 0x256614b826d12af 0x9c24adc2b11189) (w 0xa94347495d80f2 0x257e03c84aa8d1f 0x20224b0c16f04e1 0x1c2401c49638dda)) (q (w 0x1b84400870892cb 0x5fc4b3c0030072 0x25ae1e184c092d3 0x25b6127831705f9) (w 0x25be20785570a19 0x1a1a4b8c7cf0b59 0x1e7c4b9c6f50fe2 0x25de0b185a292eb))) (q (q (w 0x1fc44bcc8110ea9 0x1bf24bdc68d04fa 0x25f601386dd0ffe 0x1b74001497f8006) (w 0x1b8e37186fe8dbb 0x1c263848981804e 0x260e31c8637008d 0x58c0b049859286)) (q (w 0x18dc4a1498782ee 0x46c4358223008e 0x262e10f81609313 0x103c01a804703fe) (w 0x17dc214892f01b2 0xbec08d89890be2 0x262612b859d10d6 0x17dc10084290069)))) (q (q (q (w 0x16744c2898d8be2 0x2624078892f01b6 0x95c181498590d6 0x250c4c283511313) (w 0x11c1a78988931f 0x17dc4c2892f081e 0x21ac4a1898f1306 0x11c207892e9313)) (q (w 0x21ac4a18351069e 0x26144c4867f0606 0x24bc2ab8514931f 0x21ac1a8834f008e) (w 0x262433f83030cfa 0x26164a1898f130a 0x25f6001816912f9 0x1e4a4b8c6f512e1))) (q (q (w 0x19c24a49898dea 0x1bac3ca8494931f 0x264e2cc86829323 0x2656375874b04c1) (w 0x265e2ac8557008d 0x17ba2f2c5e50d05 0x26243cf4999886a 0x1b425b84951313)) (q (w 0x5f413e499b811a 0x267e1cf8492933b 0x1f224d0c08d04fd 0x1fe42d089a38dde) (w 0x26160f08984934b 0x143a4d3c33d05f9 0x1afa4d4c2fd0246 0x12524d5c3510aba))))) (q (q (q (q (w 0x1fac3ea49ad80be 0x2440478968935f 0x26ce40387f29363 0x166c34149b58f8a) (w 0xd441a78046936f 0x26ee0e882fe9373 0x26f634082f50a1d 0xc0a4dfc4290a25)) (q (w 0x261449e49c183b6 0x10a40fa8034930b 0x271636086b49387 0x16fa4e3c223008d) (w 0x17da4e4c18d0b9a 0x115c02349cb83c2 0x115c4e349cd8c7a 0x122426784c2938f))) (q (q (w 0x18043018026939f 0x1b0c277869e93a3 0x27561cf85a493a7 0x13124ebc8110f9d) (w 0x172c26c85bf0cfa 0x10ec1ee49d98786 0xb1c14849db87b2 0x144ed49dd849a)) (q (w 0x26cc3a549db8016 0x13124efc68d1367 0xf624f0c489099a 0x1df24f1c825076a) (w 0x1a723bec70b0fde 0x16b24f2c2d90d9e 0x279e1dd84b5088a 0x1e1437787f90d21)))) (q (q (q (w 0x1e1e378878693d3 0x98c40e49eb87b2 0x1f142d249ed85b2 0x27861e189e093df) (w 0x98a4f8c2cd0d3d 0x1a424f9c009000e 0x27cc40e49f58fe2 0x27de4f6869c93e7)) (q (w 0x1cd24fcc2cd0d39 0x61c38587358fde 0x61e40a88130072 0x27ba409c6c3106d) (w 0x27be3f988158dd6 0x27ee00580090d1a 0x1f9a4fec5530991 0x28063fa89ff8fee))) (q (q (w 0x1fc2501c9b50d19 0x281e2d68a0593ae 0x1694504c9a30e9d 0xb743504a0b84c6) (w 0x283e4038794941b 0x1f043a84a118f02 0x2856131879b1427 0x1e6250bc6c5106d)) (q (w 0x125c50cc7c90fd6 0x2876378879a9437 0x287e12682c30521 0x1bac510c7f30d15) (w 0x1bcc3a94a238f2a 0x2896294850e8ea7 0x2892513c9df04bd 0x9141c64a258916)))))) (q (q (q (q (q (w 0x28ae2aa84c89453 0x28b612682c1051d 0x1a72517c33f12d9 0x205439d4a3185b2) (w 0x2c00384969467 0x1a6c1f283c8946b 0x152c2ca84c70892 0x1a7a1f2c4d50d86)) (q (w 0xdbc03f8a37899e 0x53c13682710646 0xb3412689dd145a 0x28ee26786a09473) (w 0x1fcc51ec8071009 0x290631386b6947f 0x1734521c2e30d39 0x291e0d5881a948b))) (q (q (w 0x1452524c33f1041 0x1cfa525c551081e 0xb1c1474a4d8dde 0x125c4134a4f849a) (w 0x1fe44d785ae94a3 0x18b423a867694a7 0x295e129828e94ab 0x2966410834d106d)) (q (w 0xbf252dc2450715 0x2976129828f06f6 0x168a52fc5d31065 0x17144194a618bf6) (w 0x5f40d7882f045e 0x11a531c009000a 0x175c5064a658ab6 0x1bb43fa868894cf)))) (q (q (q (w 0x29ae0be881a94d3 0x20ba536c82f0bae 0x29ae2e285d314d6 0x29b2537c6ed0fe9) (w 0x1da24ecc17713b2 0x1a6a536c7551022 0x1f043914a718ba2 0x29d640387c494e7)) (q (w 0x276434d4a778f02 0x27b434f49d989b2 0x29e62a184c293db 0x29ac1ee84691065) (w 0x27da535c00b000a 0x1d2a4fbc009000e 0x1fec3454a7b900e 0x1c4f64a7d8de2))) (q (q (w 0xb6434f49ed8012 0x142eb8a4694ff 0xb1c34f4a478012 0x2a0e1d785ac9503) (w 0x1eea542c5c50d35 0x87c0234a878dda 0x2a2e1e185ba9513 0x156c546c63b0d69)) (q (w 0x2a4653a873a951f 0x20cc1178a33035d 0xb342e8881b1046 0x1434f869b05a2) (w 0xbf2519c00b0012 0x16f2549c253069a 0xce452b4a958326 0x175c4f1882e952f))))) (q (q (q (q (w 0x278e0058005148a 0x209454cc3b50b61 0x5dc0c985d7105e 0x2a764b187969537) (w 0x2a6c1da89eb0fad 0x2a6e4b1874c93d7 0x1692516c3431459 0x1f1454fc00b0012)) (q (w 0x1a1c3f98aa18dd6 0x2a9650d89d49547 0x133c26c8827104a 0x20744118a1714fe) (w 0x24003829d0546 0x1fdc39e4aa78016 0x1bd43e785b08e7b 0x2a4454f49f593ea))) (q (q (w 0x2aa629c85729523 0x28cc52389d9103d 0x1cfc3c283d9104a 0x13141d7800b000a) (w 0xf924ecc69b0912 0x1ad44e385b5022a 0x152c263869b0d72 0x1d3c4f643e5902e)) (q (w 0x125a2dac9d90dde 0x98c3a886f10f36 0x2400385b5104e 0x16d653f881d0016) (w 0x297a4f6c56b07b9 0x6ac1ee881b08d2 0x2c004800514d6 0x27dc52fc7810e76)))) (q (q (q (w 0x207c52789f293ef 0x1bac378875113ee 0x27ce51a87950f36 0x207440d818b13b9) (w 0x1e5440387b893ef 0x2aae14b869e94d7 0x2a7c53bca7707b9 0x2ab62e9883308d2)) (q (w 0x1415c881b0d3a 0x135441682970016 0x2abe55584d9104a 0x206c51c82a7103d) (w 0xf7423488330ba6 0x12643ca86eb0f02 0x2c00380050a36 0x209c26a882d0146))) (q (q (w 0x2aac26c8825099e 0xa5c34e8aaf1046 0xacc556881a9473 0x1434e8a39103a) (w 0x135441682970016 0x28e655584d9104a 0x4cc0578aa10e39 0x20b2550c007000a)) (q (w 0x208c5508aab9026 0x27645284aa1942e 0x1c8437586ef0f2a 0x276600580070e3a) (w 0x2bc09985b51045 0x2a84003800513b2 0x27cc52488368b6b 0x1c7405781331046))))))) (q (q (q (q (q (q (w 0x209424b87950dd6 0x16d426784d9104e 0x2a840058007000a 0x27662468a788b6b) (w 0x20b426a83e5106d 0x27da1f2caa10b6a 0x285c41182af0572 0x28e41f28aa7103e)) (q (w 0xf96041882907ca 0x6bc11483b5030d 0x206c4ed83d90356 0x1a7c51982d1104a) (w 0x1cfc40f800b0012 0x2bc39086ef0f0a 0x208a0c3c005000e 0x207c0c3822993e2))) (q (q (w 0x1bbc3e48a9e830f 0xd8c132874f0b6b 0x9921b1c009000e 0x1cec375874b0616) (w 0xb4440d8363035e 0x2400380050d3e 0x61c1148a81103a 0x27ac4174187903e)) (q (w 0x1453385cd104a 0x20543c042298016 0x2c004869d13c6 0x1cfe52c8a4e86c7) (w 0x1c7405781331555 0xabc131874b0dd6 0x285c411873f103a 0x20560048007000a)))) (q (q (q (w 0x208c1668a971041 0x209c270882d0266 0x1c743cd80af146a 0x1d2c3a886eb0de2) (w 0x1c0028263030e 0x1cfc40e88150012 0xd8c40d4187903e 0xa5c15782b31046)) (q (w 0x205439f881d030e 0xf94046808b103e 0x1ba438841878106 0xf963da83638072) (w 0x1ba616a82450705 0x1c46127831704d9 0x28a239fc7ff0f5d 0xb5452d47af85aa))) (q (q (w 0x276e2ce8682902b 0x1d924f1c3b50b59 0x20d23b2c70d0fbe 0x5220c3c1871546) (w 0x334254855d01f2 0x137403c8489139e 0x291a4e9c2df13a6 0x275c3e149eb9522)) (q (w 0x27de53181aa93e7 0x5f4514c9dd103d 0x27ac40d882f02ee 0x297a4f5ca670b96) (w 0x299c4128a9f14ea 0x1e5c543856c9467 0x209451a851b08d2 0x28e627484f1104e))))) (q (q (q (q (w 0x1e62523c8110f3d 0x292651a85b58b6a 0x9923d1c7f70f45 0xc2c1b242659412) (w 0x8bc0d2827b14b3 0x2400286c11066 0x2400289f6834b 0x296e31089c493ef)) (q (w 0x33c07a81150291 0x16c252fc02501a2 0x20941da8a9f13e6 0x206c2e68a67105e) (w 0x12d213cc2790542 0x209a417c6f50f3e 0x20da531c4e91492 0x1bac39d876b034a))) (q (q (w 0x207c40d82630e96 0xb7c16982e7103a 0x61c40c8009000e 0x69641a8a171046) (w 0x28e423484b307ad 0x209400286c11066 0x20a4277882d09e2 0x1e54375878109ba)) (q (w 0x20d42748827092e 0x2c00381871032 0x20d41ebc6a1106e 0x29e62748a509473) (w 0x20da0d2c1a51471 0x2064041881713a6 0x16924e9c835030e 0x2a463cc86ef0f92)))) (q (q (q (w 0x2c00389d314a1 0x274e41a8a170b6a 0x9451981b71451 0x125c4138079019e) (w 0x205c005800713d6 0x20b40c388190106 0x16d434a86931026 0x20720d2c835034a)) (q (w 0x2400381a51416 0xb7c34e41a58016 0x1a6c3cd8a78836f 0x207413187510de2) (w 0x2c0048007036e 0x27ae16f869e8b6b 0x207c41189f71035 0x1cec16982e505ce))) (q (q (w 0x98c3a586eb0d3e 0x16d453189eb103a 0x20640d28009000e 0x6a20d2c835030e) (w 0x207c39d89dd02ee 0x1f14150822f0dd6 0x174454f881b1066 0x6a6004800514ce)) (q (w 0x293c4ee822914bd 0x274c4148279103e 0x205c51c86930352 0xa5c0c388190106) (w 0x204c50b8823034a 0xa5c1eb41a9906a 0x29da114c835034a 0x209441985a508d2)))))) (q (q (q (q (q (w 0x206c11485d70ba6 0x140d4881d055a 0x208c0d2800b0012 0x20d4409882d142e) (w 0x6a4531869e8353 0x206441a81a5052e 0x283c3f941a5830e 0x8a61d785c28353)) (q (w 0x131a13cc24f1325 0x1fe434343d7877e 0x16d63f58784898f 0x1a1a3c2ca6f0d0d) (w 0x1e54409c6eb0fe6 0x6240e5481b892e 0x69655181a4903b 0x1a2a40fc9b50d0d))) (q (q (w 0x171c2de48238562 0x20a61e085ba904b 0x342416c4ed0b29 0x1ae2419c2e10286) (w 0x11cc33c48358686 0x18bc35e49d38c5a 0x5c05746bd868a 0x184433d49f78566)) (q (w 0x282e015802d00b2 0xeb250bc62b0cf1 0x10c41d34a298862 0x28ce164828c874f) (w 0x18ae31581970b79 0x143a51cc1930399 0xa241384a518916 0xbc1924a5f829e)))) (q (q (q (w 0x10941d64325864e 0x292e2468a4a864f 0xe7c2d08a190925 0x204e409880494c7) (w 0x29de42783430715 0x1b7253cc3b50969 0x286c2d046dd8dbe 0x2a8640f85a08dbf)) (q (w 0x212a551c39f0b41 0x1252553c5cf057e 0x2a8c42d4aab80da 0x7340c9884e955b) (w 0x2ac619f8388955f 0x218a559c2b70d15 0x59c4ea4ab58aa6 0x1bf637e8026956f))) (q (q (w 0x2ae61cf85cf10b5 0x2aee30a81770b5d 0x25ce2d789730f9d 0x215a55ec06d092d) (w 0x154158829f14ee 0x5dc4b94abf80ae 0x4ac199836a92e7 0xccc048827e9583)) (q (w 0x193c4b887e29587 0xa02562c3b508d2 0x7941b64ac7811a 0x184433a4ac983d6) (w 0x15c016802b0c4e 0x23425c4acb80b2 0x2b3e29c856e959b 0x4c4384c7090071))))) (q (q (q (q (w 0x193455486be95a3 0x20043704ad38c2a 0x4b403480a88dc3 0x216c1cf885e825b) (w 0x1c7a56ac4d9099e 0x1ac4bf49ff93fe 0x20e440b804900c6 0xa403f827495af)) (q (w 0x2b6e551885e95b3 0x1a4256ec17d0b61 0x6840554adf852e 0x2b861ce85a08343) (w 0x16ba571c5af10dd 0x64c0e24ae58c2a 0x73a573c05700a6 0x2ba602b805305a2))) (q (q (w 0x193a575c4690ca9 0x2bbe4358aed88d2 0x168a4b1c9630f8d 0x2024578c6ed0f8e) (w 0x1bce379877095e7 0x168a3b8c2bd0d19 0x1a2c3f986eb0f8a 0x207e40f85a295eb)) (q (w 0x14c14b82ab155d 0x278c4374aaf80ae 0x2be616e869c95ef 0x14e457dc6150d69) (w 0x2bfe523874895fb 0x15c02982d11471 0x2c0630a85ac9473 0x164a581c1550d05)))) (q (q (q (w 0x8bc3284b058a8e 0x2bfe57f8260960f 0x2c26046806d096e 0x29f625b8a7d0f4d) (w 0x1252585c08d096d 0x26844274a239446 0x2c3e52387f0961b 0x27405082c501a5)) (q (w 0x2c4602a80530076 0x15ba589c39f10b5 0x1edc2b74b158266 0x4cc25b879f0dea) (w 0x8bc0d64b17811a 0x2a1e54387f49633 0xaf4099868b0ade 0xa5c1558a769637))) (q (q (w 0x212253bc05700aa 0x14c14b82bd01a2 0x26242494b1d80aa 0x26261da839f096a) (w 0x2c7e3d387c10eb9 0x1bc657586f10fd9 0xa429b85470a69 0x342590c87b005a)) (q (w 0x17ba591c849012e 0xadc5914b258b32 0x2c8e02a8053052e 0x2752593c06d1445) (w 0x27560b3825f1412 0x1d623e9c7f70fa5 0x11a42b647598fee 0x2cae0be85ae9653)))))))) (q (q (q (q (q (q (q (w 0x1a82596c5d71096 0x2a1c3434b2f89b2 0x1df401c4a879652 0x2cc62fc85a08efb) (w 0x2cce3758795133d 0x19e259acb290f72 0x13744f54b378b8a 0xb42a585329673)) (q (w 0x9f259dc5530052 0x1bbe3ea86ef0eb6 0xbba59ec1670b45 0x1ada59fc2eb00f2) (w 0x1bc43df4b418c2a 0x2d0e2ce89ca8de3 0xffa5a2c32f04f9 0x17344254b478946))) (q (q (w 0x2d2e0b3825e9693 0x21ea5a6ca3d0f71 0x29a44044b3b9676 0x2d4603c80d2969f) (w 0xaac426884909a2 0x1540298297053e 0xcbc182838296a7 0x2d5e12782fc96ab)) (q (w 0x1f8a5acc5fb10e9 0x1d4c12f4b5b9022 0x216a5aec167101e 0x21ca5afc86b150e) (w 0xd0c35b8b618c42 0x2d3e14b8b4e96c7 0x17e443986210ced 0x16402b86ab16cb)))) (q (q (q (w 0x21bc0be828096cf 0x212c4248627011a 0x1d5417182e50d6e 0x200c5a786f510ee) (w 0xe2414b830516ce 0x213c02b80550716 0xcfc4294b4f96c6 0x1bba5a7cb4f16c7)) (q (w 0xed435b85b1065e 0x212c42d817d0542 0x17142e985d110de 0x1bbe02c80570cf2) (w 0x1bba5b4ca470f6d 0x15c50546ef96c2 0x13fc2f283009417 0x21cc433824f0916))) (q (q (w 0xc14185884d10a6 0x1fcc375880516ce 0x21dc5b086770d0e 0x215c02c80570dde) (w 0x2cec431887b169e 0x1ada2f2c5171642 0x213c5b08853069a 0x12da2f2c87b0bca)) (q (w 0x93414786ef8106 0xcb45498852969f 0x1bd43cf8b4f16cf 0xac01486870fe2) (w 0xb145b34b4f90c6 0x1ac45a7802b0052 0xec01f855f09fe 0x21ac59d8b1b1092))))) (q (q (q (q (w 0x1b2442b85170af2 0x21ec2f286c110ee 0x19fc17e4b4f8a72 0x17e443988530bde) (w 0xcb41858b678d56 0x215c0158029109a 0xc0c0af868296d7 0x20145b58853049e)) (q (w 0xa9434587f30dd6 0x13f427f8b4f109e 0x157c43b88570916 0x1ac435686c10d92) (w 0xfc01d85e50af2 0x21ec59d8b210a2e 0x9cc0a883008bcb 0xc2c4268079049e))) (q (q (w 0x21242fd86ab060a 0x151c27f886b1636 0x21d4590853910ce 0x21ec28b88530bca) (w 0x2dae2458682969f 0x2c7442480791621 0x216c42484e7057a 0x21ac5438b1b0d16)) (q (w 0x14e428b88670a8e 0x179443a887b1642 0x201437587f31676 0x208c4264b11969e) (w 0x201437587f31622 0x1bbc52e4b11969e 0xe0c27f8a5d8656 0x213c2bc86b10abe)))) (q (q (q (w 0xa414b829f157e 0x15401f803b0056 0x218c43d853900ae 0x1e7c58888571676) (w 0x213434387f10dea 0xe2c52e8382963b 0x15c02a802b0052 0x2941304a5d8686)) (q (w 0x21245498305096e 0x21344298a5d0596 0x139c5a380ca94bb 0x2c2c04183af1092) (w 0x15402984b7096a 0x218c590853900b2 0x216c52e884f1676 0x157c543856f09fe))) (q (q (w 0x14e401f803b10d6 0x2cec43185e510ea 0x1d2c3f886f50f3e 0x2c743fa86ed0f76) (w 0x145c34387f30dd6 0x2976588885710f6 0x2c84543c52910cd 0x139c5af4a5d94ba)) (q (w 0x1e416b80d30aee 0x14e428b805500a6 0x215c2f288751642 0x2c2a2bbca5d1622) (w 0x1bd43cf8b1d8a72 0x15dc42486870fe2 0x28b25a3cb3b10c6 0x15dc5a3884f013a)))))) (q (q (q (q (q (w 0xec588885714ba 0xe2a2bbc87b1676 0x15c02a8343059a 0x17ec3554a5d8d8a) (w 0x179443a85171623 0x21344258b5d060a 0xa5c16c82e3060a 0x15c02a838b0712)) (q (w 0x21ec2bb88770d8a 0x21aa5a3c87b16c6 0x13a42708849162e 0x1aac4178802969f) (w 0x21bc42d85fb076a 0x12da5aec5cd0bae 0x1dac0d3836504f6 0x1bd4375879f0e76))) (q (q (w 0x59c12f87490e96 0xa645ae884b045e 0x17ec328473b8616 0xcbc5afc6b70c2a) (w 0x1bac3b587e506ca 0xa841178b11100a 0x21225aecb5d1096 0x57c1804b6d9616)) (q (w 0x219c24584ff0d06 0x2d741828853049e 0x179443a873b109a 0x21dc43d8b4710ae) (w 0x2c8459d88630aee 0x1a6a5aec5170a72 0x14e428b8b5d169e 0x215c2bb88771642)))) (q (q (q (w 0x2d3e59d8863168e 0x32c1d780830975 0x216c42484e5080a 0x984234813300be) (w 0x1ee43a6856d0ade 0x1bd437586ed0f3e 0x2d9c40188051012 0xcb418582990e76)) (q (w 0x14c0158029109a 0x1bae42b805900aa 0x212427282df16a1 0x15bc234813310b6) (w 0x1cee02a80530ada 0x14c16f84e916a1 0x1e7c5b6880380aa 0x1bac39d87b70dea))) (q (q (w 0x157c27e84ff10ae 0x15e435886ad10d6 0x145c01f803b169e 0x21ec59d88630a72) (w 0x15dc43b85e510ea 0x37a2bccb471642 0xcb44298a9309fe 0x21ec01d802b0052)) (q (w 0x17962bc884f168e 0x126c375cb0304e1 0xb1c5908a81093e 0x1794126857710ee) (w 0x293a24dc579109e 0x200c24d86b1013a 0x21dc2bc884f0bca 0x2c8459d887b0aee))))) (q (q (q (q (w 0x2d8435f449b8076 0xc5c36d849b0aef 0x166c2ce86428af3 0x1796341803f007a) (w 0x15e436086f58d7e 0xa429b85330916 0x16822bcc49b005a 0x784439473b8bf6)) (q (w 0xa429a85030606 0x1afc54385e5005a 0x14d62bc86c70936 0x14dc299848b0de9) (w 0x14d419686c90d96 0x126c016802b0052 0x28fc355453584ae 0x37c28185e48af3))) (q (q (w 0xa435f825705fa 0x14d629a849b0076 0x1bb402f874d04c1 0x126c2bb85348bcb) (w 0x15de12b86828a6b 0x216a376c25705f5 0x167443946f587fe 0x21ca590c577147f)) (q (w 0x28fc2bb85011396 0x272e43385350d5e 0x212a3dfc7c10f7d 0x16b2557c2bf155e) (w 0x12d43d287eb0faa 0xe2a5a3c3b51677 0x13b45894b4f8d32 0x2d7653b88569627)))) (q (q (q (w 0x12e2503ca070d0d 0x1c2c01c4b67876a 0x9fc4d8827c8e17 0x1a1c59987f296db) (w 0x2dc6318887296df 0x284c1304af795ee 0x1224260479b8f36 0x1a1c0d484929427)) (q (w 0xed423483d48353 0x2dd63f587e896e7 0x2c8e5a98b23109d 0x17e433a861f10e5) (w 0x10125a9c05900ae 0x14c01f8b77879a 0x26bc3d24b7980b2 0x2df61cf83d496f7))) (q (q (w 0xe7c24c4b7f88d2 0x166c12a86828933 0x2e0e4ed88729703 0x1f145c2c5fb1545) (w 0x2e263f98b87900e 0x18c435a4b8b8d0e 0x2e2e5c5885a971b 0x2e3e01d802901b9)) (q (w 0x193a2f6c5ed0605 0x1afc30a8b918bf6 0x1ad44e588529727 0x2e56152827e9397) (w 0x1e0a3afc7730ebd 0x1b0c43d47838fee 0x2e6617486a0972f 0x219c431848d1705))))))) (q (q (q (q (q (q (w 0x2e6e362869e9707 0x2e0c5cec25710a5 0x1c7e3fb871e9707 0x1a0a5cfc7f70f8d) (w 0x1b0c5c64ba184a6 0x1e5e3fb87969747 0x126c4398ba310f5 0x122c5ce86829747)) (q (w 0x219c014802d0a6e 0x2e8e5d188730b32 0x16825d2c5010d05 0x1f1e3fb83930f8e) (w 0x21d442585d30cf1 0xf645c28615002e 0x1f3c3c087c90b5a 0x1e6440888070fd6))) (q (q (w 0xe7c24987930f2a 0x216c1da805900ae 0x165427784eb1092 0x145c42f8537172e) (w 0x16402a8029005a 0x2e0c5d1886f0936 0x122c59088528f2b 0x1bd23cac8670f2a)) (q (w 0x16402983af076a 0x1f2611786548deb 0x124a5bcc5d116f1 0xed41cf83d51422) (w 0x2a442494b9788d2 0x1f6e3ff87da9523 0x21ec24d86271395 0xcfc36d49cb90de)))) (q (q (q (w 0x17c25d1c6bf0d6a 0x28fc3188ba783c2 0x272c309885310e6 0x21bc43d802b005a) (w 0x16b44f985a09397 0x24dc272890493e7 0x27ce1da89f29753 0x1c1a5d5ca0904bd)) (q (w 0x104c28847078ffe 0x59c5d58b3c975b 0x26e42ae86b89757 0x133c25449b9808e) (w 0xd5435c4baf8912 0x59c1cf8a909763 0x8ec31786789767 0x18bc1a786b6976b))) (q (q (w 0x16841cf8904976f 0x2eee2e98af89773 0xa3a5dec42f08fd 0x1fa1a0c3410126) (w 0x2efe138826d01f6 0x12d25e0c6c10d35 0x2f0e29d85730876 0x2f1608f8123139d)) (q (w 0x247a5e3c1930519 0x7841814bc98d8a 0x2f3628786811797 0x24645e680db1305) (w 0x1aac28b891311ba 0xcc3074bcd90be 0x154c489460d8c1a 0x88410f86bf0c1f))))) (q (q (q (q (w 0x2f3c54c8910979f 0x1fe43f587d502ee 0x227c0c889170d22 0xc5c1c14bcf923e) (w 0xa5c14f88b717a3 0xbec078898c97a7 0x14e425b4bd58606 0x2f6657286be97af)) (q (w 0x1ae422c8121008d 0x62c1464bdb8d6e 0x2f7e164825317bb 0x1f3a5f0c5d70d45) (w 0x2d6e32787cf96b6 0x2f8e1c9845d07fd 0x7c0a184ed01a1 0x4f406d812497cb))) (q (q (w 0x4440768146827b 0x2fa6246868297cf 0x2fae48c89130b3a 0x89c5f6c1770389) (w 0x2fc62a986be97df 0x217c48c89131306 0x16bc0b18bee9307 0x1fa43ea85a30ca2)) (q (w 0x1fe440387eb0f8a 0x26ac4c14bef8fe6 0x2fce30786b89307 0xdfc12f8163038d) (w 0x91448d437f860a 0x2fde2eb86a097eb 0x11a5f5c25717d5 0x78417d4bf988b2)))) (q (q (q (w 0x2fae5f5891097f7 0xe141c5831b028d 0x15742a589b90472 0x2ff635b86b908b2) (w 0xcd601c87650669 0xeb25ffc6170c32 0x300620284030856 0xbea601c1770501)) (q (w 0x13c43504c0583e2 0x5a412788b6980f 0x1c0410c802705f6 0x1de448987ef132e) (w 0x119c2b783a30a42 0x1afc32a83b90a72 0x5dc30a8ad30b62 0x209c42f81c517de))) (q (q (w 0x1fac3ea87e910ba 0x1fd43fb87bb0ff2 0x17ec2d181630b42 0x2b4e3f988070f8a) (w 0x221c04682ab0159 0x24525f7c015003e 0xe0c09386cb15a6 0xe0c0938bef123e)) (q (w 0x246c2e78917079e 0x1fec3e087230baa 0x2fac2eb891d0d0e 0x1ca569cbdf1192) (w 0xe8c00083b9159a 0x1f7c3f787190ef2 0x3a401387030e02 0x10542d086ab02d2)))))) (q (q (q (q (q (w 0xd42fd826104be 0xe0418c88b717a6 0x2b4c18283170636 0x1f14402874b0f3e) (w 0x1fcc3f888071022 0x245c48e891b0d0e 0x217c2e785d70baa 0x2fac1e7885d104e)) (q (w 0x246a569cbdf1192 0x201c3e286c914c2 0x73c0b1891f0fe6 0x1fec3e0872317de) (w 0x49c5e4891d0d0e 0x2f7c4648beb0706 0x23444347c595a6 0x5dc0e78281003e))) (q (q (w 0x1d5412f837f02c6 0x1fc440388110e96 0x24745e986870fe6 0xc5c1c088b71792) (w 0x2fac56987c5060a 0x244a1bfcbdf1192 0x194430a86bf132e 0x1fac3f4885f0bf6)) (q (w 0x13c406847c58ff2 0x1f1448f4ad3803e 0x89c5e4891d0d0e 0xdfc122891b0472) (w 0x5640ab82fa86ff 0x302600f80c88f8b 0x301a605c0ef0101 0x2ffc2d74c0d8bae)))) (q (q (q (w 0x246c140827d0122 0x173c2ea8177122e 0x97c0b181cf038a 0x20443a587d50eaa) (w 0x1fe43f888070fd6 0x247414f86870fe6 0xc1418b88b7181a 0xd7442e883f070a)) (q (w 0xdfc5ef88c917d6 0x13c43514c0f803e 0x2f6c48f4c118bae 0x12da5edc37f10be) (w 0x16b423183b91362 0x185429c86530b5e 0x209c41f86b70d72 0x1f543f4891f10ba))) (q (q (w 0x20443cf87f90fd6 0x247448a86870fe2 0x1adc31889189827 0x304c60ac917123e) (w 0x246c6088bdb17ca 0x303c11382450472 0xdfc5ef88c917d6 0x2f962eb869c97b7)) (q (w 0xa045f7816317d9 0x1d2c3aa872304be 0x1fec40388110f82 0x247434687f30fe2) (w 0x49c45b829d17ca 0xe141c58305062e 0x2f6c443808d06fe 0x2f6e5ef88c917d6))))) (q (q (q (q (w 0x2fe25f2c37f17c9 0x247c35b86b90a9e 0x2f7c464885f1826 0x8e448d8be5182a) (w 0x2fac5ed8227048a 0xc1417d437f86fe 0x824103827c97b7 0x20043a1823117cb)) (q (w 0x119c5f5c0270dfe 0x194432783130622 0x260c30a86ad179a 0x209c36589150bf6) (w 0x20141ae819d10ba 0x1fac3f487f3100e 0x1fc440887550ff2 0x232416a88b70d12))) (q (q (w 0xa5c171891d17be 0x260e488837f123e 0x1c043bcc7ef0ef1 0x247a5f6c0270746) (w 0x260c5f7c91b0d92 0x2fe658e86be9307 0x1d0a607c615123e 0x1b8e11880270dc6)) (q (w 0x2f3423383130622 0x1ab42fd86510c9e 0x1b2c5fc891b122a 0xd7442e88270d92) (w 0x9fc1068c0f123e 0x6744c1808d0502 0x201c40282e1110e 0x1fe43f587e90fe6)))) (q (q (q (w 0x1fc4408879f0eaa 0x232416a88b70d12 0xa5c171891d17be 0x2fcc488480586fe) (w 0x2c7658e86b89307 0xe2370c6e10005 0x1e7c58e47658eca 0x260c34687f11022)) (q (w 0xb844438805123e 0xdfc14b82e3123a 0x2fca1bfcbdf1192 0x2d1a402c91f1792) (w 0x1adc35c86150a72 0x24042e68917123e 0x2f24402891106fe 0x20145e48a42900b))) (q (q (w 0x19cc2178678900b 0x11a43078b92885f 0x1a1c3fc87eb0fd2 0x24741bf8901122a) (w 0x77c48c460f900a 0x8e45e98bcf044a 0x15cc0938913132e 0x67442f86bf0a72)) (q (w 0x1fd43fb87bb08d2 0x24741bf89010d0e 0x260e5ef88c9100a 0x18c45c9c9e3122d) (w 0x24444c186151232 0x1fe43f587d50c1e 0x240436589150d0e 0x183e402891d06fe))))))))) (q (q (q (q (q (q (q (q (w 0x247a4c1c68105f9 0x17ec575460f8c1e 0x4a41d983349793 0xcd25e6c5730976) (w 0xcd65e6853d0a76 0x2f36034831304c1 0x2f3e108820f04f9 0x1aea307c60f17dd)) (q (w 0x194c2b986150a72 0x1fac3fb87e90f76 0x11a434387f90fea 0x24542a686b897a7) (w 0x49c48d804717a6 0x44411382450472 0xc5c4b68385070e 0x183c1bf890110be))) (q (q (w 0x2aa25e9c805123a 0x18541c586bb024e 0x11a4575864f044e 0x2fbe31086b69553) (w 0x183c554891b1232 0x1eec3fc87eb0fd2 0xa7c34487f50fee 0x2f7c4648bd3116e)) (q (w 0xdfc4808805123a 0x29925f9c5fb1553 0x2ff409d86b9176e 0x15ca532c2450716) (w 0x1aec33b853908ba 0x18543138b9297f3 0x49c532891117f2 0x2fcc48d82450716)))) (q (q (q (w 0x240442f8aa90bf2 0x1fac3ea860f06fe 0x1fd43fb87bb0ff2 0x2f4c45b829f0d12) (w 0x201448e8bdf1192 0x152e2a586b894cb 0x58c0468c030389 0x50c12f88870046)) (q (w 0x217c1c2838b060a 0x89c5af8bf49553 0x24542a589111552 0x1d2c3f4875514ca) (w 0x1fc440387eb1022 0xa7c34487f30ff2 0x24741bf8bd3116e 0x183c5ef88c9100a))) (q (q (w 0x1bfc5e689d094cb 0x2f9411887431002 0x11a4327865303d2 0x221c1ae885d104e) (w 0x2edc2ad89b883d3 0xf4425d46ff8d72 0x49c35c80ad0a72 0x17245c943d18712)) (q (w 0xc1412f81630392 0x8340bb833507a2 0x2444046827f0502 0x7a448d82450dfe) (w 0xd740ce885d107e 0x183c5a0885f0046 0x1fcc403874b052e 0x1fe43f587d50fd2))))) (q (q (q (q (w 0x1d543fa87f70f76 0x1c8c3f888110f3e 0x232455987fb0f82 0x221c16a88b717be) (w 0x240448f8a6505c2 0x7a6402891d06fe 0x24542a58b1d1221 0x1fc4408879f03d2)) (q (w 0xb5444388b71566 0x201448e8a6505c2 0x247c3078bdf1192 0xcd6383803883d3) (w 0xdfe304860b0069 0x1d321e8c11d05f9 0x7c069460f8fee 0x1c1e14e89a08dff))) (q (q (w 0x7a60f4833f123d 0x116a391c48d0981 0x16642e1474b881e 0x166431985ee8e9b) (w 0x113433d4755881e 0x103c2f7479f8ce6 0x1fa620785f48fab 0xcb23f5c01f01a1)) (q (w 0x3fc29b87f58066 0x4cc15783668fef 0x201e2128412900b 0x522408c05517cd) (w 0x1540a3414980aa 0x53602a814c828f 0x5120a5c0550295 0x15c125414580aa)))) (q (q (q (w 0x91e02b82468497 0x1202124c0570491 0x164241448180b2 0x11fe02c847e8907) (w 0x1212243c059090d 0x173451c448580b2 0x26e602c8bbc904f 0x1c24e8c2d90e21)) (q (w 0x1400e4071800e 0x11b6028846c803b 0x6a00cc0050031 0x166c4e4401b800a) (w 0x11ae028846a9393 0xef21d1c00b0745 0x440c243bd8026 0x6060088180830b))) (q (q (w 0x5aa0c1c0110305 0x13c118416b8012 0x1ce00380728463 0x4d209bc04d026d) (w 0x13c1194135809a 0x28e614b8abe8467 0x1af2315c59b0c55 0xb2c1a046bd8d92)) (q (w 0x29961738ad28683 0x297a554c2e71821 0xabc0964a5f84aa 0x2afe2728b78825b) (w 0x25a2569c2b7164d 0x3c4d849698022 0x1b9637280029363 0x9a001c6e70005)))))) (q (q (q (q (q (w 0x1c0401346e78e06 0x9e38280268e03 0xe2381c70d0071 0x1c4c02e40398e1e) (w 0xe463ba839080bb 0xe42382c7c10f4d 0x1dcc39243918f82 0x1763b9805c8e1b)) (q (w 0x1c52387c7ff0e61 0x200439647139002 0x1c9640087888e2b 0x1bea396c8010f55) (w 0x1fbc38b46fb8fde 0x1cbe3f7872e8e2f 0xa372c7ef0dc9 0x1f7c37340038fbe))) (q (q (w 0x1c0e3ef87028dcf 0x1ce201cc7b30071 0x1d9c3a347318ece 0x9e3b380268e73) (w 0x6200ec00d0039 0x3400d4019801a 0x76025801c8037 0x6a00cc04b0031)) (q (w 0x5942d1401b8096 0x1d9e53683648e8f 0x1dce09982b906d9 0x1dd62f781f50bed) (w 0x12923c4c5cb0d41 0x122c20684fd0752 0x14c43ba80348f4f 0x1dd430947ab89fa)))) (q (q (q (w 0xfa42f047b38bde 0x1eaa3e0c5bd0b86 0x12923d5c49b0a5e 0x17da3efc4ab01fa) (w 0x232a3f7c15d0822 0x22023ffc88b011a 0x21f2400c2b90542 0x200640088990546)) (q (w 0x9ba012c0530049 0x5541364b1d84a2 0xa02593c2510d06 0x27258fc4b7163e) (w 0x198c2f74b5f8242 0x9443414b798cb2 0x15825dec59d1727 0x2f4e22c86470082))) (q (q (w 0x22b44a48add11ad 0x2f962fd894a97bf 0xf325f3c11d01b9 0x112c2424bf388aa) (w 0x2fe62e385ba97eb 0x17c25fec37f0bdd 0x170a601c1e106fe 0x8840b04c0f832e)) (q (w 0x45c0a34c11843a 0xaac154887c9827 0x226415f888090fb 0x23425d487d90fa) (w 0x119c23187088977 0x305e0f08bd4982b 0x306622584550809 0x226260dc1d30be5))))) (q (q (q (q (w 0x22ba60ec897053e 0x307660e82a9056a 0xad44594c1f8d12 0xac444b4c21913a) (w 0x124a610cc210576 0x309628c8c238742 0x11a613c2e50d3d 0x1342b94c2990ce)) (q (w 0x13a46134c2b80a2 0x30b6169869e984f 0x171434e4c2f89d2 0xe00187189863) (w 0x2ca2619c22f15d5 0x242a594c4b516d2 0xa3a61ac94b08d2 0x25c2614c37812e))) (q (q (w 0x30ee267869a9873 0x2aaa61ecc210d11 0x260250ac06d142a 0x16ea28cc51d0a32) (w 0x11444034c3f8c3e 0x17f4233864e9883 0xf7600b83dc8bfb 0x17c2621c06f04c1)) (q (w 0x101a622c59d03ae 0xe7c2d34c4789b2 0xe5e1cb84929893 0x69e105820f034d) (w 0x1252625c40f0bed 0x27b44fb4c4d8f36 0x1b400b839f133e 0x29cc50e874f0b6a)))) (q (q (q (w 0x146455549ed8ea2 0x1bf41cb86e093ef 0x1464511806b00c6 0x2a2a28cc33512ca) (w 0xebc1ea4c4f8b8e 0x123426e8c3898a3 0x140c380aa9873 0x9541474187800e)) (q (w 0x15ca62ac09718a7 0x16c25b4c5788be 0x149c37387ac98b3 0x43c29d89648f5b) (w 0x42c08380ac98b7 0x117c1d983da98bb 0x317e28d89128767 0x11fa630c84d008d))) (q (q (w 0x5f44bd4c638846 0x3196303874692f7 0x1f2633c5fd0df9 0x6541464c6981de) (w 0x15cc20c856e98d7 0x1c0e381872898db 0x4742894729826a 0x8a60bb822898df)) (q (w 0x1252638c25513b5 0x1ca639c51d00de 0x31bc2864c758e2e 0x2ebc6348a5098df) (w 0x31e61ef83a898ef 0x1e2263dcbe70a25 0x291c3bf478989e2 0x30560288c1498fb))))))) (q (q (q (q (q (q (w 0x4da54dca9b04c1 0x133425247038e06 0x3a42b74c7f8912 0xec425a4c818262) (w 0x119c20f864e9907 0x31f663e83d4883f 0x2602642c6fb0e01 0x10941d447478e8e)) (q (w 0xae4099836a990f 0x82c10781ac9913 0x31ae12a8c6a9917 0x12024b5c4d312d5) (w 0x9c3c84481881a 0x12e2647c46b191b 0x1652648c013001e 0x165a649c05500b2))) (q (q (w 0x324c02a80590936 0x14402786528937 0x122c29484a89927 0x325e36889f0992b) (w 0x1b455989b304c1 0x2ace12186769367 0x129264cc2430711 0x11541e44c9b8726)) (q (w 0x1841304c9d898a 0xec61d884b8993f 0x328613f820d0501 0x328e220810f12c9) (w 0x288a652c1190135 0x32a60318ca78a36 0x32ae2ad863b0d7d 0x328a656c2d70e21)))) (q (q (q (w 0xa32651c0131302 0x166461f4caf858e 0x32c61aa809c987f 0xbea659c98511c5) (w 0x45c0a24cb5869a 0x32841998334822f 0x29d43f24cb784fe 0x168265dcb071973)) (q (w 0x2bc264dc67d1936 0x28043444cbd82ce 0x2ffa660c64f197f 0x16bc140827d0216) (w 0x1f0c18589d712f2 0x330e59e8bab02fa 0x331617e81f30605 0x12ea4cac9950ead))) (q (q (w 0x2e7c2d04cc78a76 0xed45664cc99012 0x1b43cd84969997 0xee41dd8966999b) (w 0x33462e88406999f 0x6b405683610505 0x1ea4526870d0ebe 0xed400b8acd0f4a)) (q (w 0x16c21b0c17d011a 0x1ea625c87a596f6 0x334e018802f0c21 0x168a66ac07904dd) (w 0xc343554cd782d2 0x46c1ab4cd98c0e 0x3376228851299b7 0x337e1d0839b12fd))))) (q (q (q (q (w 0x124c4c7816900de 0xcfc36286b899c3 0x33962e583c699c7 0xcbc673c6310d6d) (w 0x2aac535856e99d3 0x44c0a44ceb8266 0xd92676c0d3019e 0x59c1178af10eda)) (q (w 0x164c349858e99df 0x2d2e1858b4a99e3 0x1a7a679c30b13a9 0x27b41314cf585ce) (w 0x1b4453f49ed82ce 0x1db4537877099ef 0x2f5a67cc13306ce 0x59c57a4bd7948e))) (q (q (w 0x33f6248826299f7 0x1ae267fc1df0be1 0x2f3c3284d018a8e 0x136c2614d038456) (w 0x341e07384949a0b 0x38c24a4d0981d6 0x342e684836701ca 0x106620b84190925)) (q (w 0x1afa686c2b71365 0x922687c32f0a72 0x134404d4d11842e 0x294e52986889a27) (w 0x1ae268ac17d0552 0x345e1a386cb0a9e 0x1ae268cc5590a19 0x1d8418a4d1b8ab2)))) (q (q (q (w 0x25e41404d1d8dce 0x12da68fc68d0fe2 0xdcc2c84d218122 0x348e3af828086e7) (w 0x12e2692c48b0959 0x34a63458d27961e 0x34ae36785d10d45 0x2aaa4f6c06d13d9)) (q (w 0xc0a3cdc06d0f36 0x14ec62b4d2d843a 0x1b428d8c4c98af 0xc2c4d94d2f8616) (w 0x34c62e686a09367 0x1ad2587cb0f14f1 0xc246214d338d8e 0x2b0e14c8ac28613))) (q (q (w 0x16f2621c22306b1 0x188436d4d358b92 0x176033805c9a6f 0xc1c12f81e506c9) (w 0x34e61978366860f 0x11b269dc5f91545 0x4cc58d8575087a 0x1b241a186b69a7b)) (q (w 0xa54165809c9a7f 0x35061a686be8597 0x350e04b84d713b1 0x1ae26a2c097152d) (w 0x1afa6a3c6bf0cb2 0x17ba6a4c6370aae 0x124a6a5c40f0c46 0xed43d44d4d8a36)))))) (q (q (q (q (q (w 0x1384361869e9a9f 0x354e35281a89aa3 0x2cf26aac51b1521 0x2dd45834d579412) (w 0x34ce2a38d329ab3 0x289a3b2c765066d 0x286c55b4d5b8616 0x46404e4a1b873e)) (q (w 0x35761888a26956f 0x357e2cc863519fd 0x1a8a2c0c58107fd 0x1b450d4d618ba6) (w 0x358e275869a9437 0xa4a6b2c08d0151 0x25fa6b3c3430592 0x68c055416582ca))) (q (q (w 0x12dc08480a88347 0x69c2d74d698116 0x110425b417b82f6 0xe6c4be41a78972) (w 0xc2c35544418742 0x166431885c292fb 0x35b614f8a269ad7 0xe226b7c0f9028d)) (q (w 0x3c406e4d7181ea 0x33e615e8cf89ae7 0x16826bac4e70195 0x139c03e4d7794ea) (w 0x10ce21983a89af3 0xa0465185ab083d 0x2c2c13f8ca11a52 0x107e14f808d179a)))) (q (q (q (w 0x1f2661c29b1985 0x35ee34084ad184e 0x35f607f80f305fd 0x35fe02c80551609) (w 0xfc6c0c48b1851 0x31a26c1c03d0076 0x28c2568873177a 0xe3c25a4d8594a2)) (q (w 0xe8c36e87769b0f 0x14e458d841d1b0e 0x123c41c88171b0a 0x13e41e787f1148e) (w 0x12c434280a30ac6 0x29cc02f80a9010e 0x12b4099868b0ff6 0xfc6148393094a))) (q (q (w 0x35723bbc03d0076 0x8b43844d5d82d2 0x362634c81c49b0b 0x362e02b80530392) (w 0xe7c42f8d5115dd 0x1f4c53a87e70b42 0xfcc1d34aef8fa2 0x363607d807c874f)) (q (w 0xa34148811f0139 0x14742b742918d02 0xa6413e4d8f8262 0x363c53584949b23) (w 0x33745284a6b80de 0xc242204cdd8916 0x25f44c78a271aa6 0x28f450782b10616))))) (q (q (q (q (w 0x242d3430994f6 0x48404d400b8016 0x29163628a448b4f 0x1ada3a2c7450461) (w 0x364e31e8d53868a 0x15746cac3470d71 0x2b863028ae09b2f 0x366623e84df0b19)) (q (w 0x33526cdc0ed01bd 0x3fc01a4d9d849e 0x133c2524d9f886a 0x28043284da18912) (w 0x82500c22f0d12 0x2f526d1c2dd05be 0x16742f181ff1316 0x36961b187e09317))) (q (q (w 0xd26d3c2010069 0x9b46d4c31d063e 0x3ec6d34dab849e 0x17d26d3c27104da) (w 0x146c6704dad83c2 0x2f3c6674ce1941e 0x42c3fc89af0b5e 0x25e4140808f04fa)) (q (w 0xb4434e4daf8fe2 0x1545e84db18ba6 0x1e42544bd180ae 0x36d605080d09b67) (w 0x14c0c982cf0399 0x2840654db780ae 0x30a26dcca2300be 0xcfc1954dbb8a8e)))) (q (q (q (w 0x29d43d04dbd8716 0x2c1c3e78b2c9b7f 0x215c42585dd109e 0x192c16c82dd058e) (w 0x1545584b2d90de 0xc2c12f4ab180ae 0x16402b8b649b83 0x370e28d8a6296cb)) (q (w 0x371634b8693039d 0x30a26e3c5fb1541 0xf401d803f0aa6 0x146c6dd886a9b93) (w 0x372e01e803b007e 0x38c646cc8d08d9 0xec01f8dba9b9b 0xc2c1304dbb807a))) (q (q (w 0x2c3e58786869b9f 0x289a6e8c9b51935 0x27bc3434dd38626 0xa540da828e93df) (w 0x22409480ac9bab 0x3766117836c9baf 0x193a6edc01d015d 0x2e3a21ec43d088a)) (q (w 0x93c5c74ddd84ae 0x2e3e51f850f0d06 0x2c36197834d1619 0x216c16185db0801) (w 0x5dc1d783b5051a 0x18c443785af0b5a 0x16402986bf0c2a 0xf961f2853e9bbf)))))))) (q (q (q (q (q (q (q (w 0x32844d081a7021e 0x213c6f0c08d1616 0x124c1c98b0d1bbe 0x26bc4bc8a47049e) (w 0x1fe43f8884d141e 0xaf43b889b30fe6 0x1b2c361885710ee 0x214c43986c70a8e)) (q (w 0xec01f8c2910f6 0x158c41c8049007a 0x37826efcb831092 0x323a6f0c8390092) (w 0x279c328864f045a 0x1afc30a863110de 0x26bc4bc8a47161a 0xf3c3fc87f116ea))) (q (q (w 0x21dc27b82bd0ee2 0x1b0c43a858f10ae 0x21cc36385470d96 0x205c352887b10a6) (w 0x158c02c80550092 0x2e0c42484b1091e 0x30a429185250a2e 0xec01e803f1bbe)) (q (w 0x1a9665e880889ef 0x1dfa647c1570605 0x21ea417c3b5105e 0xd344294ddf9b76) (w 0x377c6f2c6b91bc7 0x2e0c4248b0b109e 0x1fc4523887b09ee 0x21dc1558de09bcf)))) (q (q (q (w 0x1fc452389790ac6 0x37944278b831092 0x13dc43d8de70a72 0x379c29c85930f2a) (w 0x378627b805900aa 0xfc3ca8d7f1851 0x21ec27b803d0076 0x1dc45ae868a9aff)) (q (w 0x21246f08d7f10ee 0x2cda27bc87b09ee 0x1dc602c80570c4e 0x15428b8dcb0b25) (w 0x2dbc42d4b3780b2 0x126c277887709da 0x32a24dcb3709ee 0x125425c805f0106))) (q (q (w 0x283c02a80530dea 0x1a1c3f88a470fe6 0x1b0c0d488768deb 0x13dc5898b378936) (w 0x9dc1528db89627 0x12c402a80530076 0x12e41d7874c96bb 0x2dc4041828910e6)) (q (w 0x17c52380cb01a6 0xaec3438a230fe2 0x2d74427805500a6 0x212c55c8db68513) (w 0xa265ae884f0512 0x2c4c14486f510dd 0x1b2c42b8b370726 0x13dc5c186c310ee))))) (q (q (q (q (w 0xd3452b42898936 0x163c2768b8a8deb 0xa2428b80591b96 0x21dc363887500aa) (w 0xa2624d84f70d86 0x126e301822d0ca1 0x1a8227bc22b1b09 0x204069474d85a6)) (q (w 0x295e02a80530052 0x2f42144c28910f5 0x2a1c42f4ab98672 0x377c2c94a878512) (w 0x2c4e543805900aa 0x28fc01f802d0fdd 0x215c365887a8fdf 0x1fbc3414b379626))) (q (q (w 0x2d7624585768fdf 0x2d0a5b7c10f12d1 0xfc016848b0822 0x217c30a8b211717) (w 0x2d42590c8730512 0xac4424884d09c6 0x1540298297057a 0x1fba5a8c28910be)) (q (w 0x1ab42a388731716 0x28fc02c80550b1e 0x2c4c543828910be 0x2bdc35f47ef90f6) (w 0x1fe44d78b21161a 0x2e0c34387f112f2 0x21ec361887716a2 0x2124589857d166e)))) (q (q (q (w 0xa2442f87ef09c6 0x98403c884c8afb 0x3941b347ef80be 0x15f62be885295ef) (w 0x216c26f8dbb0b1d 0x164144885f0afa 0xa2643d8055150e 0x36822becaa7155d)) (q (w 0x2a1e3ca802d0752 0xec01481e101b9 0xc145fd8852954f 0x2c4e1298be8961b) (w 0x9b2590c2bb0d11 0x2cde2d1830502c6 0x17ec43a85c516a5 0x2e0e1268cae96a3))) (q (q (w 0x2725f4ca3f1741 0xabc6974d7f85a6 0x3ae07589809b0b 0x15d26dbc16713dd) (w 0x6a26dcc4210836 0x167c5754dbb8742 0x1e0c5ba81af07ba 0x15cc3dd87bd0e7a)) (q (w 0xae4099822f08d2 0x93434141af802e 0x377e6e1885a9b97 0x37866138a7f00f9) (w 0x207a6f3c3a9095d 0xb0455c4de982c6 0x37ae34388769573 0x20c3f78b5504fd)))))) (q (q (q (q (q (w 0x15402980d101a6 0xce41c14b5580ae 0x37b602b80550592 0x20c04689e110c5) (w 0x2096313882493c3 0xebc1e184bb10c5 0x18c435f85c30a72 0x1a443f88a4710e6)) (q (w 0x16f26f7ca3f10f6 0x28fc43d85cb16e2 0x37ce5b885c29be3 0x21da6fac8630786) (w 0x9fc1978df11bde 0x291443b4def82ee 0xa9c15588571096 0x12e44314a458546))) (q (q (w 0x37ba1e1c3af0786 0x37d26f7c87b148a 0x21ec51f8177011a 0x172c1e185be9beb) (w 0x1c143fe868b10ee 0x37d46f7875d0ebe 0x28fc43d8177148a 0x28fc6f9887a8ebb)) (q (w 0x20c6f182948ebf 0x1d7c1e18def84aa 0x21dc34587f1148e 0x21dc2be887b1be2) (w 0x5dc3ae884f1be2 0xd0c1268bc68787 0xadc4258857109a 0x15f614b82bf057a)))) (q (q (q (w 0xd9c02f830504dd 0x1ff453986f30152 0x215c34581330ff6 0x20c146832f0686) (w 0x21ac0bb8a1f0586 0x1d7643d857d0512 0x37c04e848d17d1 0xd9c429830505fa)) (q (w 0x4cc051803b0052 0x21ec6f1828910d6 0x1c040b485a48ebf 0x205c2b98c6d07a6) (w 0x287e144886b0092 0x1d8c50f810f066d 0x1d7c10681850e6a 0xa5404180ad025a))) (q (q (w 0x29cc3df86f31bc6 0x1fcc3fd87fd14ea 0x5dc2d481330d22 0x216c13b828910d6) (w 0x318443d857d0786 0xf401d884b0eba 0xd0c5194185807e 0x21ec0c28857066f)) (q (w 0x61612a884b02ee 0x1fec5398def0159 0x21ac0bb81330d22 0x5c43d857d0512) (w 0x1d761e1885b030a 0xbf406f8b130139 0xa5451f803b0052 0x168a3afc87b0686))))) (q (q (q (q (w 0x1d7c1bd8a4116b2 0x59c0518a7510a6 0xd0c14682c118c2 0x1d7442b817710f6) (w 0x61401f803d0076 0x95443d857d1442 0x1f9c2fd87c8830b 0x21d423483db0f06)) (q (w 0x170c2de83af0b8a 0xa244358177147e 0x5c43d8a5d10ae 0x61443b88271096) (w 0x21ec5b883c310b6 0x15f65b8887a830b 0x1a2c00b8b4910ed 0x29143c18a6f07b6))) (q (q (w 0xebc2de8185109e 0x28fc43d857d0b86 0xf0c42d846902ee 0xf1a3aec28910d6) (w 0x67c624885f150e 0x11a42e1803f0caa 0x212c144886b10b6 0x5dc51f85bd0b9a)) (q (w 0xf6c3c08a7516a2 0x16f42e6884b002e 0x28fc2be85c3075e 0xf0c42d846902ee) (w 0x1d743f3828910d6 0x3ac1b3419f90ea 0x1afc30e832f0fba 0x15cc2ba8539087a)))) (q (q (q (w 0x12440b8133045a 0x21ec2d4828910d6 0x369430e40eb8caa 0x29c2b9843d0ebf) (w 0x21ac41c80490112 0x25dc0e240a78512 0x14e435a86bf06ea 0x178402b80530ae6)) (q (w 0x215c3f98a750b7a 0x1db41ea839d01d6 0x1fe42da8cc1041e 0x170c1d78a450d16) (w 0x5dc51f887b0afa 0x1eec3f3819f10ee 0x213c43a84690eba 0x21ac1e1885b030a))) (q (q (w 0x1243af40eb8512 0x2ef442647639072 0x1b840f38c9f0f03 0x12240c187331302) (w 0x4bc3b18cc710c6 0x195410780eb0252 0x20e402488171982 0x6743ae87e70b52)) (q (w 0x1fcc53d85bd0bc2 0xe741ca87f1148e 0x16d41ea839f10be 0x67c43b868b0ff2) (w 0xebc0c2884f148a 0x5dc51f857d0b86 0xa24435887508d2 0x3ae43d83c310b6))))))) (q (q (q (q (q (q (w 0x12242a98aa70a1d 0x17bc2f883c70822 0xb407585f903cf 0x217c2d489cb007e) (w 0x1fe42da83d5073e 0x29140cf88770d16 0x170c1d78185109e 0x5dc51f887b0afa)) (q (w 0xa24435887508d2 0x3ae43983c310b6 0x23425d85690159 0x4bc3a38964833f) (w 0x20e402488170252 0x21ac34687f314ea 0x2144b345698512 0x20e402488170112))) (q (q (w 0x17e43648676810b 0x2b4099856910ae 0x117c2328395010a 0x16d453983db07b2) (w 0x5c34687f90ff6 0x1714425887702f2 0x16f41d780eb0b92 0x16402b857d0b86)) (q (w 0xf0c42d8177147e 0x213c522828910d6 0x1dc2042c87b030a 0x264c43940eb8d82) (w 0x217c2448251030b 0x67c1cf884d10c6 0x6ac1ed83d902ce 0x29342da8a4714e6)))) (q (q (q (w 0x1a343fc87f10ff6 0xafc144886b010a 0x21320cfc3af002e 0x6ac6c181671b96) (w 0x28fc34687f9149a 0xf621e1c39f10be 0x67c42783c313d2 0x5c15f8085075e)) (q (w 0x122c2af86b4833f 0xec01f81850912 0x56456d887b0512 0xafc0cf85c31406) (w 0x19dc2e485f91096 0x28fc02c80570cf2 0x21ec07588770c4e 0x67e28d899e830b))) (q (q (w 0x264a1e1c28910d6 0x214c439824f1716 0x59c42683c310be 0x189c04280170356) (w 0x1fe452687f3141e 0x1b2442b82bd0d22 0x61443d80eb10ee 0xf0e56485a28357)) (q (w 0x217a22fcd831325 0xbb4128845f033e 0x2d4c2d18163039e 0x212c2e48acb152a) (w 0x1fcc53a8a0f0356 0x1b2442b82bd0d22 0x189c0758877030a 0x28c51f805700a6))))) (q (q (q (q (w 0x616144886b10f6 0xe7c42f81e710e5 0x18542dd83af07aa 0x1fe45ba85b50c9e) (w 0x28fc01f8aaf0d22 0xf3c2d489cb10f6 0x184c144886b08d2 0x21d42fd802b005a)) (q (w 0x375c3b1419f830a 0xa2443583db0886 0x6ac05382808357 0x16d44bc8a730f7e) (w 0x1a2c3fc87f10ff6 0x2142d4887b148a 0x17ec144886b08d2 0x272053c18510ea))) (q (q (w 0x359c2e186bf097e 0x28fc01d81930686 0x82c05341938c62 0x1fe45ba8cc10caa) (w 0x64c4278a450d16 0x21ac23480a310f6 0x178443a85fb0512 0x1a141e78185033e)) (q (w 0x2bf42b940a790e6 0x2dd43df864f0327 0xaf434887f90ff6 0x29c42b86db0266) (w 0x1a14234887b0bf6 0xa24435818510ea 0x67e5b1887a814f 0x21ec3628ce710e5)))) (q (q (q (w 0x67e0538877033e 0xe740f682111945 0x322432a865301ce 0x2bc1ee83db0ee6) (w 0x29cc3c3876f0fce 0x6b43a08a4d0e7a 0xae400b822f035e 0x4cc2348049102e)) (q (w 0x16f20d5c28910d6 0x28fc31881ad831a 0x6ac42585cd10e6 0x29c43b819f10ae) (w 0x21443d818510ea 0x17c40ab85bc814f 0x3ac30988730c62 0x28fc015802d0b96))) (q (q (w 0x3ae053885b10f6 0x213c52289e11a3d 0x20943d9418584aa 0x122c20885f702ae) (w 0xfc01681851326 0x29c42d8085147e 0x21ec31880eb10ee 0xeb4203408590e6)) (q (w 0x14c0168a8b09ea 0x2dc41448a3f00b2 0x29c42d887b0146 0x5920c2c0eb010a) (w 0x207c6548a2300d6 0x17ec6a683a10736 0x20e402488170a36 0x1fcc507808510be)))))) (q (q (w 0xafc2e388750d16 0x216c0c285cf1096 0x21ac0758877014e 0xfc1e640858512) (w 0x1be40948dda814f 0x168c0b489f70a32 0x20e40248817167a 0x1b43fd8a73141e)) (q (w 0xa2443586870fe6 0x1944231820701d7 0x16bc5ba8aa30c9e 0x21ac34387f9135e) (w 0x596042886f0512 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1247533381873352708),(5,23891640325),(12,145138219417609),(13,145140366901257),(14,145140367032329),(18,13423149193),(19,15089778950057228369924),(28,14942214005766452543494),(46,15975263202939601338387),(56,10182836931263069331474),(57,10182981046451145187346),(66,15503335449),(83,126458200121489),(117,484586185207278956354931269099132836757529),(139,1004408280825692312),(150,10330469444392132485142),(154,10625612834976808796184),(155,10625756950164884652056),(158,557140121141952939102823506070),(162,864779649745649816),(163,1008894837821505688),(164,1008911880453079196),(165,1008911880453079192),(166,1008911880453062808),(178,59153587061436931556667158042545397785),(181,1315079681447624741),(189,108209781791902498289950756),(192,1324087980348211239),(193,1324114368627277863),(195,153935386189829),(201,106394918007532041049604128),(208,693263348474096233524249149460),(209,693263348769253145902856716308),(210,188421),(211,188022327468054),(212,66526628192324),(213,43827730253989475619487769),(214,1071984270166999209),(215,34155733495842075348115481),(219,1153058409375244441),(244,954869236425367636),(276,1071983720074371111),(280,11215908654132681343016),(281,11216124826914795126824),(291,864788446912544936),(292,1080961229026328744),(293,1080969475564880040),(306,13171245515396144726036),(316,1058472920119468213),(324,1843345),(328,7896156824236415303832),(357,529896674495535178072458576030),(387,96725429056287803458363437),(388,8458064414020683719204644927356932),(402,105565801365684),(403,14228742341),(410,14351918195407746891782),(411,9408708772937214533798),(416,869295345343127705),(432,255041944922882354341159968793),(433,15089787958356128956422),(441,633893310382813303044700627129),(447,1085497818096042128),(456,1932084926770348099),(459,1531274456545730627),(465,11953868503918762827842),(467,1049460223776555205),(472,1540278906216013846),(473,12101501009351378804744),(478,12027664488512367419458),(481,107606204348333668304265248),(488,8228103644170304241823),(491,8191327264457946112150),(498,29017724903431166723489798),(524,186922681638989),(527,18481884194875967837719238595849808266892066102046334470193156),(535,9445818464106941358256),(537,15906439365),(542,1657386792527847503),(544,1724175668055445663579429754945540),(565,12396644407632502292552),(566,12396716465226540220488),(575,1008921229322191048),(576,72544220132995625156960456),(577,1080987069898670284),(578,1080987069898670280),(579,1080987069898653896),(588,1531274456545697812),(589,1657386792661819437),(605,12617996332615760011289),(611,3473529),(635,18776927656597554358921924727409786884),(666,9482774993300476092561),(677,1153061707440644286),(699,15168323771),(700,207265190346812),(704,557140423262763411513529344136),(723,122607761555607),(730,3481929),(754,1896097360766238773),(758,71032767638504118662086810),(766,1657386792662081613),(774,16108069098),(775,3449141),(789,132506722295983),(839,206716306726967),(850,209464213282857),(862,1148550411030372527),(878,1751936540138848260),(879,59379332710420),(880,1769950938648330244),(881,1541621601013594069809542570573828),(882,1787965337157812228),(883,14794631044877875544068),(884,72844901930781155104465056),(885,945857088965722260),(886,104466222637226),(887,188026622558295),(888,13023910282176974364720),(889,3547457),(890,1148520721666203798),(893,3252489),(894,14315015698961427202052),(895,65289410679062857581273236),(896,14610163604140780027908),(897,1947304454500553425822304321011718),(898,3514711),(899,11437373172956055117849),(900,1582216129875072045039775274549252),(901,14610172612439680614406),(902,3547417),(903,3186983),(904,869297544769216676),(905,3219733),(906,3219749),(907,3252501),(911,3449113),(913,999919528296767686),(914,3219787),(916,1582186419313723367543556622385158),(918,3219805),(919,3252517),(920,3350823),(922,3252519),(924,3350833),(925,23891681348),(927,3187039),(930,14905257468874591666216),(933,71939757236704607144108230),(934,1121523865061089433),(937,3547445),(938,1062978720179642575),(940,3449143),(943,33551454981403058062360582),(946,23576378015458226969116678),(947,11474167581912007639088),(953,96717644530287597978984473),(954,1071985919098699949),(955,299483877845478677184714371255516789145625),(956,3252549),(958,12064521930267762491398),(960,129206710313012),(961,3449161),(962,3448953),(963,3514697),(964,1121523314298650777),(970,16711917713),(971,3449173),(973,3394583748519991353369),(975,9445818463007429746864),(977,3449175),(978,188573156950054),(979,71032620136623418419798216),(980,463918595072901142),(981,71939757254721205549359317),(982,237712598167494355054963589124),(983,77380144655277889508679840),(985,8855509141299683492042),(991,3514721),(992,614090803816416128959495078054),(994,104466222637223),(995,28254445676),(996,13577312604387119996969),(999,3023207),(1001,3449191),(1002,8781713157805590667471),(1005,3187055),(1007,972894631594852509),(1012,8707921672962852905130),(1013,65289410679062857581273238),(1015,93095147112434513056596024),(1018,923343489412268188),(1019,8265136757100646998196),(1023,981884784526155799),(1024,819747501359243321),(1025,1121513417351569553),(1026,96717644530288698296016921),(1027,128656686538949),(1032,123156108107928),(1033,3121273),(1034,77380144655278989020307616),(1037,66526158290964),(1038,8560118008751278293128),(1039,8121057316),(1041,206716306726965),(1042,9408924972110828871846),(1044,8781695141208057831625),(1046,77379554490082916455153817),(1047,1481740908562669641),(1049,68010047216050380687458440),(1050,1153061707239137463),(1086,819747501359702073),(1194,864790092622274615),(1195,864791196093849657),(1196,58035376137026914900451385),(1197,7084369445960928378933),(1198,7859141737249454194841),(1199,7969952822025031950489),(1200,828761849185247380),(1201,3121509),(1202,14462598659850004201478),(1204,2089281327771555914135819929124868),(1205,8523409194030192017609),(1206,869299194237984922),(1207,9408897944465281007823),(1208,227056533954630),(1209,91817341993063),(1210,2809977),(1211,23892107372),(1212,3383607),(1213,4464575970687949660201),(1214,1711427238203236405),(1215,188186834870841032338734891012),(1216,14499483139698522718212),(1217,950363987597811866),(1218,15033917536),(1219,1017911383729430565),(1220,3800452668132514504777),(1221,4807512969243795248667651682418832),(1222,71939757254702510428618896),(1223,1531274456545533971),(1224,229254349103124),(1225,129208120131762),(1226,1400652473219588116),(1227,1148540515224240272),(1228,8781708649257825312970),(1229,28413151353713248679927833),(1230,11437445230550160171049),(1231,186923151433801),(1232,11437373172956122243097),(1233,3481957),(1234,25300926532),(1235,7121289991998116454554),(1236,544759813722670512407171031194),(1237,1148548761293119647),(1238,186926976696405),(1239,3481959),(1240,2089303614319446410256819423412228),(1241,4464494907543924416537),(1242,3088741),(1243,15503868082),(1244,1067476271016558792),(1245,7010609527555657932954),(1246,8191345281054270775475),(1247,8744747603266966757530),(1248,855786745484402842),(1249,1067464723593920656),(1250,1148554810352320734),(1251,1076469725167599760),(1252,136904701427881),(1254,9408915964909761839248),(1255,1121518367436087446),(1256,1121502422638174372),(1257,77380661380308926490812592),(1258,3136275288292529184809),(1259,3383655),(1260,1013430327178879126),(1261,15772303538),(1262,1121496924677259414),(1263,20737630264),(1265,1612349146651091017),(1266,1121528813937238197),(1267,1612476689999913039),(1269,1153058408301502617),(1270,29319587400940850791129113),(1271,8120729636),(1272,1153058408301600951),(1273,4058770141606545268804),(1274,544992184458739750),(1276,1153058409375342775),(1277,8120631301),(1278,9408825884121859932310),(1279,3023129),(1280,36574175502958527894716457),(1282,3088743),(1283,66527836299334),(1284,2924853),(1285,1153054011463368849),(1286,1121523865061073065),(1287,3416405),(1288,2793801),(1289,999917878962200774),(1290,3394583746320766631961),(1291,77380144830941916288123055),(1292,2924885),(1293,382846104058011673),(1294,3514709),(1296,27918278712),(1297,544986138151419924),(1298,1013431976647631002),(1299,544968544019193892),(1300,14832795845),(1301,8080642293666678038678),(1302,1148524020133961878),(1303,1148524020402397338),(1304,1153058409375342773),(1306,22817710085),(1307,1153058408234655928),(1308,9445881463366983557173),(1309,1121523864994226360),(1310,3416445),(1311,1859729),(1312,1153061708514517182),(1313,1153058409375342761),(1315,3383639),(1316,696325),(1317,1058466323385409690),(1318,3481897),(1319,1121500773102297238),(1320,999920078253891738),(1321,544996034964029478),(1322,77380661380311126722076848),(1323,7969948304130679447697),(1324,11806208975238511108144),(1325,1148554810352296158),(1326,1148554807130644625),(1327,824258248819531924),(1328,23891681316),(1329,59379802611785),(1330,9187383865151929393302),(1331,1121515067961417897),(1332,28253823032),(1333,29319919527918514207105053),(1334,2629943),(1336,1153058409979510985),(1337,3514649),(1338,3416421),(1339,77380661164088309848678425),(1340,1540287703718486089),(1341,3416373),(1342,544987237797265430),(1343,1153058408301600949),(1344,1153058408301519029),(1345,196825936937063),(1346,1153058409979633880),(1348,927846537807249552),(1350,1153061707843354831),(1351,1153061707843297487),(1352,50583239688228),(1353,1148521271623344282),(1355,869297544769233046),(1356,1612345297286537254),(1357,1715904447135522836),(1358,3121493),(1359,2916357),(1360,8121057348),(1362,382846105064603668),(1364,1153058407294771353),(1365,1531274456545533977),(1366,1603391428238344277),(1368,9445881489759759982737),(1369,77380144857966262831554733),(1370,1148540515224002646),(1371,117658147291287),(1372,869297544702107793),(1373,196828621758567),(1374,1531270607113986073),(1375,75264524637599770464559249),(1376,96717644530285399425548319),(1377,11437373174605322559519),(1378,34156213174254881401921609),(1379,11437373169657520111641),(1380,11806208971939237896224),(1382,1540278906014588953),(1383,1585389670891225120),(1384,132042519879907102740454599140095184388100),(1385,544986138151395353),(1386,1121515618656460869),(1387,43826697249832696723742741),(1388,64080005244108909296418961),(1390,1612345296145539113),(1391,25234448505),(1392,23891386441),(1393,1612415120167518246),(1394,196828621234214),(1395,8523224525001905701009),(1396,9187523484437563342993),(1397,13577312604388260913200),(1398,13577312605488510935113),(1399,7282016472393406552051128764039241),(1400,28253716516),(1401,25569361956),(1402,66527701696548),(1403,96717496956336108619628573),(1404,1153058409375244457),(1405,140754602934383),(1406,140754602025055),(1407,1544767661295443988),(1408,196828621234246),(1409,14094319781),(1410,77380661308244736188481696),(1411,13577312605488510672937),(1412,232759024658444849163868217369),(1413,1540282755446136857),(1414,1058450377983270973),(1415,544992186069606473),(1416,208914793332796),(1417,1017933926738911415),(1418,12986944728738600329241),(1419,29319919527919613718749209),(1420,89464679908407982143356936),(1421,4464548966684787482649),(1422,103366442524820),(1423,3468379729814993813526),(1424,206716306726953),(1425,65289927318488113884897333),(1426,1071986469458731210),(1427,115461338890421),(1428,34155733495852522185236550),(1429,1612349146650828841),(1430,5050896940887633661150673373085804),(1431,1121523864994128056),(1432,23892697156),(1433,229254349103177),(1434,4169401061505434820681),(1435,13134910542330385498173),(1436,1153058408234393753),(1437,495452590168531014),(1438,195720317935657),(1439,74961259993875254596665493),(1440,140754602672239),(1441,130857655943355),(1442,1396220891603853350),(1443,495452590168531017),(1445,1387144423116546089),(1446,3121505),(1447,633900564343545836997891719328),(1450,51513832353677894181963816004928077879),(1451,855787295844245658),(1452,16107315309),(1453,1616854396015837264),(1454,124259512524987),(1455,122609909039255),(1456,140203907735697),(1458,1153061708513812589),(1459,1540287703248609302),(1460,2892119),(1461,124259512524978),(1462,421967250557172199599835668075926960259076),(1463,17115737467781734501407227864221351940),(1465,99136086636484344456749124),(1466,3481969),(1467,574473699433001613256558190728),(1468,9482711950605160300746),(1469,2941271),(1470,1477227412391010374),(1471,12101573072443377524806),(1472,15503868087),(1473,1121500773102297254),(1474,195720653742153),(1475,229255758389321),(1476,207265525833801),(1478,1153061708111864030),(1479,8191345281055680012433),(1480,202317723713616),(1481,15168323765),(1482,11437526296993122934806),(1483,34155954870292205582065737),(1484,616564265231515256430517354648),(1485,1148554808674230456),(1486,1466513),(1487,3449189),(1488,124258908332215),(1489,77078171666487937311948987),(1490,1017935026519105714),(1491,1071986469458690235),(1492,981904030073552968),(1493,486421748863377449),(1494,70730351792736862132076698),(1495,1121517267924459668),(1496,1153061707239055519),(1497,414377899861647401),(1498,77380661380308926557708457),(1499,1153061708514156719),(1500,1603401327533981781),(1501,1153058409979224233),(1502,15772303541),(1503,7822248249102035091608),(1504,1148554810352271576),(1505,12988048112296238112800),(1506,1121514519010992287),(1507,8523251547150365376681),(1508,1657386791789469744),(1509,1058450378587521178),(1510,1387139475112697881),(1511,1396176911138742319),(1512,7121298999197774028945),(1513,76775645059171102991573206),(1514,589330491430527478378198810768),(1515,227064117125142),(1516,13209017296739560644646),(1517,855786745484361789),(1518,855785096552530089),(1519,13209012797537443446854),(1520,9445854480807251869865),(1521,7969898772228406386757),(1522,16108044397),(1523,122608030023835),(1525,421962763946136531938021967906628434001924),(1526,1703910595355922394420617379184644),(1527,1153061708514549950),(1528,1148548761561784510),(1529,126458804224199),(1530,1080987070838218952),(1531,1121515067961442473),(1532,8892402627248079315142),(1533,1058450378654703794),(1534,72846562340430664325890192),(1535,279808000370307792283749187590),(1536,8560262144282467025032),(1537,72846562340430663319257232),(1538,7010609527555859259557),(1539,1121523864054464665),(1540,60755311598650549368701076),(1541,116560313409685),(1542,1121506820483260569),(1543,1071983720075411631),(1544,1076484567702298788),(1545,1008928922883293336),(1546,2292152470062705267505270049783812),(1547,71939757254703061325463696),(1548,8560293671679284551816),(1549,8781713157803979694253),(1550,819754099503210553),(1551,1693453527530406009),(1552,864790095776915513),(1553,186923151433805),(1554,186923486978125),(1555,1153058408100274329),(1556,119860593279134),(1557,193520556818449),(1558,1153058408301519001),(1559,1153058408100192409),(1560,1153058409979633848),(1561,111225344855148633401073705),(1562,1080992566851936337),(1563,7932955736791659724953),(1564,9187478468235586101401),(1565,1153058409375523029),(1566,1693459025088544889),(1567,1085496718383702214),(1568,128657827389637),(1569,9372022455321329320094),(1570,130857723322541),(1571,75264192528649149941842056),(1572,1603340846676647972),(1573,8781708649257691111594),(1574,3394583748519991353364),(1575,8892402627248079429833),(1576,1477290084553793604),(1577,104465954168982),(1578,968378385838825625),(1579,12986944724889437282336),(1580,1540282755445858323),(1581,970574310756137012088499470342),(1582,10330460438842279403528),(1583,119860995301469),(1584,927840490963058740),(1585,1008921229322182856),(1586,23891124265),(1587,7870486084241975289056704531136516),(1588,98966449619093),(1589,104465954169007),(1591,990912328639266975),(1592,15772303543),(1593,1531277205324603421),(1594,14647093112288856678418),(1595,616561243064661787781352554648),(1596,128106796474565),(1597,67405731997311789365149852),(1598,1544778657552711748),(1599,990910129817329860),(1600,12986944728736788094997),(1601,1540282755446284355),(1602,9777116656828877504516),(1603,13624737989),(1604,96717644530288697490612249),(1605,10920972421984172711944),(1606,2271830445472209030954462866440196),(1607,855786745484337306),(1608,22951944199),(1609,202317723713553),(1610,1013430327178862740),(1611,1121520016770474167),(1612,77380144655278989490102432),(1613,13135104218557390168172),(1614,69521462848593783112138902),(1615,11363464596172608577555),(1616,1396146674501804054),(1618,100065961246871),(1619,544988886930489364),(1621,1148544913002586302),(1622,869297544567750809),(1623,9187334333254019203238),(1624,9408803352927771230359),(1625,1835104),(1626,9408686257138436554922),(1627,7890624882221308542132586534797318),(1628,3023205),(1629,13171484235866900537385),(1630,231454445838377),(1631,24764162104),(1632,4464621033075992297528),(1633,279807093675902543418401882118),(1634,855786745484386458),(1635,103366736637257697078992921),(1636,25569361988),(1637,12618036865012607672345),(1638,3136252770294392332313),(1639,2089303612203088243566733959413764),(1640,75264524574546076341141640),(1641,15906717853),(1642,7859159753297432559769),(1643,195720317935661),(1644,208913383825453),(1645,7084410014100092207259),(1646,990912328840634522),(1647,210470662272342588258800156676),(1648,8458004990781997118886749549936644),(1649,1148554809076883643),(1650,9187528014428490023111),(1651,1153061708111863998),(1652,1153061708111863871),(1653,29319919527918514207105049),(1654,554662426678488025538321612936),(1655,279807092273981522863165186089),(1656,75264229467180991491211424),(1657,3136275291041308254249),(1658,1153058408301404313),(1659,1121520016770474165),(1660,4464548950739855573017),(1661,544994932298260521),(1662,93090719587568061665157156),(1663,8781713157805590405295),(1664,1153061707440677054),(1665,911217564834510601242796285999),(1666,8191322758109136625814),(1667,1531274456545599517),(1668,186922681475101),(1669,102770500966292360578662429),(1670,544982288182976537),(1671,140203705229375),(1672,1080995314088116392),(1673,8006855319020033523863),(1674,544996034964021289),(1675,140202833617055),(1676,9408830389920510591135),(1677,1153061707037786271),(1678,188186231035228624215785734148),(1680,1540282755446136863),(1681,1950089428668301334),(1682,990912328840544404),(1683,207263780880406),(1684,544983388365717526),(1685,9187564034978299257016),(1686,8818399453978650075290),(1687,3579051192005865938969),(1688,1121523315305283753),(1689,1148550412104376539),(1690,8892402627248079052966),(1691,77682892866741631346016448),(1692,11806776430441095692320),(1693,195728975241289),(1694,58492847003778468378123916322892423193),(1695,1148550412104114359),(1696,1148548761762881719),(1697,1013430327111508121),(1698,7932969249239876427929),(1699,1148550411768807614),(1700,1148547112294277310),(1701,8892393622247847977167),(1702,186923486978116),(1703,463918595274227734),(1704,1148554809278374072),(1705,1153061708312879279),(1706,53332018757668),(1707,169881794682921),(1708,15680241429891399557161),(1709,544971292798263332),(1710,66524212011053),(1711,1062978720179380399),(1712,9445854494552153850025),(1713,1153058409375604937),(1714,84628017358724685541613588),(1716,103373488145576027773673492),(1717,1148547113099509926),(1718,544968543952085028),(1719,1008927823371681944),(1720,77378373754336014173970581),(1721,103916332368027),(1722,64382716206256697879199880),(1723,27985281092),(1724,8006846305223574782101),(1725,5192913419173171022499042888671388),(1726,995399983804268701),(1727,9187442420744721776791),(1728,959382732932497566),(1729,14295916689),(1730,436895897461628953),(1731,1540282755446251587),(1732,616564567499791583493427069064),(1733,9187455922746370064529),(1734,103915929665685),(1735,12986944728738130567197),(1736,11437274093764252966950),(1737,1153061707843117231),(1738,1153061707239137439),(1739,1153061706769375391),(1740,77380144799411771899814089),(1741,119857573249179),(1742,7859159754946901352601),(1743,1067474620406661264),(1744,1121517267924459716),(1745,1121498024188706953),(1746,13540261456164526620678),(1747,71636381912510701283606672),(1748,918838240383246480),(1749,7527113856371033145488),(1750,1062978719843958971),(1751,62641958604976363967882956909662224388),(1752,1153058409979240617),(1753,8117540287063797440665),(1754,534854781291855223646099546248),(1755,66525017317417),(1756,1585326998728319008),(1757,66526628192333),(1758,42540468357468222807226073644224741532),(1759,2924887),(1760,1387144423116546084),(1761,59380138156105),(1762,77682671366166519336960136),(1763,8121098308),(1764,140202699579537),(1765,124258908299445),(1766,18610835009308336381578962550992797700),(1767,1387144423116546068),(1768,13909867469653191336044),(1769,544966344794472477),(1770,8597038522895112151190),(1772,96718234826097957221507104),(1774,12013756561),(1775,900799647315664981),(1776,77380439906779604991574165),(1778,1153061707239055505),(1779,8117540287063394943124),(1780,11073953900),(1781,25234964625),(1782,7121289991998452080785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10043d483b510b5 0x2b5443183cd011a 0xfc0bb81b50d36 0x214437805900a6) (w 0x379a0c2c84f0726 0x216c1cf885f00fa 0xb40e48d8b0bae 0x67e02b80530052)) (q (w 0x214a0c2c2d10309 0x64a0f3c16313a2 0x16c43eb8aef0f7e 0x216c4318469076a) (w 0x1a7c0bb85d715aa 0x14c16e81c50d3a 0x21ec144886b00ae 0x125454e8b108423))) (q (q (w 0xe6c28d830515ae 0x139442f8ad90742 0x21ac34e869f0bba 0x192c04280a30512) (w 0x2341d787a887bb 0x2b5434c88630802 0x214437805900a6 0x1bcc644445f8726)) (q (w 0x16c435b87d9065e 0xffc59683af0c2a 0x6ac42d845f080e 0xf74163884f02fa) (w 0x844425822f18ca 0x14c0f388570266 0x58c144886b00b2 0x17ec2d0839314c2)))) (q (q (q (w 0x6ae43d808510de 0xc2c64f8bcd12fd 0x20e40248817055e 0x1a0c6bd885683cf) (w 0x1f4453d8d8303ce 0x2b841ca83b50b62 0x2b5442d84f310c6 0x61434e869f0bae)) (q (w 0x5a4425819f02ee 0x1e540d58c61167a 0xf401d8029007e 0x58c14480a3147e) (w 0x17ec2d0839314c2 0x8c20c2c08510de 0x33043a181ab8c32 0x2b842348aeb1302))) (q (q (w 0xa244358049102e 0x6042d842118bf6 0xe8c056838f0112 0x185c19a80eb0252) (w 0x26bc2d088390c32 0x1c3c3fd8a730ff2 0x74013877b0dfa 0x1246ae89810df2)) (q (w 0x29ec15b8bcd102e 0xa2443586870fe6 0x17ec042886f167a 0x16b41c783a281d7) (w 0x9c3bd80eb02ca 0x17ec2d08049102e 0x2f346ae87f9135e 0x1a1c3f98a7b056e))))) (q (q (q (q (w 0x2ac2075c08510de 0x5963558853060a 0x215c10880eb083a 0x1fe45ba85a110f6) (w 0x2f342fd8b3d1aba 0x1fcc51e8a7b056e 0x3184042886f0d0e 0x84601f803d0076)) (q (w 0x147c075839503cd 0xadc6ae821112fa 0xf401d803f18c2 0x29ec51e85fb0b42) (w 0xa2443586870fe6 0x11a40c98cc08423 0x1fec3df85fb10f6 0x64e144886b0d0e))) (q (q (w 0x31fc245877710c5 0x145c28d885f1852 0x21ac01e803b007e 0x8c615e83930512) (w 0x119c37e810d196d 0x37944278d03182a 0x15d429c843d061e 0x216c1188b1b1622)) (q (w 0x4cc15e8ac90326 0x21ec41c8049102e 0x28f42fd85a114c2 0x25e43fc8b750fe6) (w 0x1bcc3fd87bf0fe2 0xa2443586870ffa 0x21ea0c9c18510ee 0x2c2a0b2c5fb02ca)))) (q (q (q (w 0x213c04680a90ace 0xec431809d145a 0x29cc3f88a470146 0xa2443586870ff6) (w 0x8c42a98b8e8463 0x30a424584ad00be 0x59428b851b10be 0x8440c9885714ee)) (q (w 0x21dc34387f3147a 0xf401d803f030a 0xe4c144886b10f6 0x1f20b2c5fb0b42) (w 0x6160148553171e 0x2741558a2d109d 0xf3c075884d0462 0x12b402f818509f2))) (q (q (w 0x217c614848b094a 0xfc28b851b0a3e 0x21ac051803d0076 0x17ec2d083930512) (w 0x59443d86c510ee 0x318420f884e81d7 0x205c01f82d51bda 0x21ac024803d0076)) (q (w 0x2b3442741858512 0x213442d8ab9076a 0x212c2ed81670802 0x14c43180a7030a) (w 0x29ec1c9864b00b2 0x25e43fc8b750fe6 0x21dc34387f1148e 0xcfc1c1808510de)))))) (q (q (q (q (q (w 0x61602a805710f6 0x12342878ddd0d05 0xcfc29a81850aa6 0xc140f58c2910a6) (w 0x1fcc51e80eb0d56 0xfc36288770d0e 0x21ec51f803d0076 0x5942fd85a114c2)) (q (w 0x21341288bbe81d7 0x1a542eb884b02ce 0x217c6e1885b080e 0x1640298ad51b42) (w 0x58c051828910d6 0x2efa0c2c7950726 0x84634081939b06 0x1004427836110b5))) (q (q (w 0xae41088695058e 0x846051805900a6 0x84442582dd0325 0x217a0c9c6810146) (w 0x175c42d839f1b06 0x216c0468d4e8423 0x8445748401109e 0x2cf4425819f02ee)) (q (w 0xec01f819318c2 0x28c02c8053007a 0x1e5442b839302c6 0x3ac36d818510c6) (w 0x29842d081650c96 0xa24042886f0bf6 0x1b6c0c2803f079a 0x16840b2864b01d6)))) (q (q (q (w 0x21414485fb14c2 0x64e1278852830b 0x37120cfc167109a 0x101a108c05700a6) (w 0x217c6e1885b0bae 0x67c4258211094a 0x1b6c3ca81850d06 0x164029816501d6)) (q (w 0xa24435864b147e 0x16841c98a6102c6 0x34f418a40eb8bf6 0x2604373878f0ec2) (w 0x7ac24a8aab00d6 0x168c2d086ab0742 0x3ac02488171b86 0x1fcc51e8a0f0a36))) (q (q (w 0x21ac34387fb0f7e 0x1ac51141658512 0x267c69e406b857a 0x215c03589810f1e) (w 0x181c3028b650d92 0x1fec50787bf02ca 0x205c43b86870fe6 0x3ac43a887b0092)) (q (w 0x217c144886b0a36 0x19e43108a0a82cb 0x61643d805900ae 0x2d940c285d11559) (w 0x21d443d81650d82 0x1ada0b2c85f01d6 0x1884364819f867e 0x8243a182328463))))) (q (q (q (q (w 0xae61b3836d1302 0xd9c1b682090465 0xc2c5e682b88467 0x4cc024881702ce) (w 0x29ec15e86050c0e 0x1a1c3fe86f30fe6 0x1b0443b828910d6 0x3ac43a887b16ca)) (q (w 0x28fc2458b928573 0x17bc15c884d0822 0x28fc01f802d0bf2 0x21ec439862102ca) (w 0x1afa15cc0eb10ea 0x1bcc1b3832f159e 0x25f4406880f0f7e 0xc2c144886b0c42))) (q (q (w 0x320c55f885a862b 0x1e8c4318a6910ee 0x37742878dc90a72 0x8cc3b6860f03ce) (w 0x147c29089810e86 0xc2c43383150a2e 0x31840b38169055e 0xfc15c86830326)) (q (w 0x12401e803b102e 0xa244358133147e 0x21d40b288731b06 0x79e43d808501d6) (w 0xcd4119c3bb198d 0x214c18b8ab08573 0x3ac43a86c9062b 0xf7643d81e710ae)))) (q (q (q (w 0x1b745588305193d 0x29ec5e686fd10a6 0xadc57083950fe6 0x175443b885b0d0e) (w 0x59c0b4884b0ba6 0x6142d083dd18c2 0x79c42b86c916ca 0xf401d8817007e)) (q (w 0x21d443d88390092 0x2d942d1418581d6 0xaf46ad41e790f6 0x93c34143dd90ae) (w 0x360c1ee8780883f 0x1b04364887710e6 0x21d40b2818503ce 0x217a075c87b01d6))) (q (q (w 0xec01f851b1b02 0x596144886b007a 0x78458686af0be1 0x1a0c0b286ab10e6) (w 0x6164298a3f0326 0x58c02f82110951 0x97c130884b10be 0x25f45d58d2f02ca)) (q (w 0x61463082af0616 0x21d430988570bf6 0x21dc3ca86c10d8a 0xac01f802d0d0e) (w 0xa24435803d0076 0x1fe43e6875310f6 0x61607589a31016 0x212c0f3c5fb1985))))))) (q (q (q (q (q (q (w 0x1adc31082e310ea 0xcfc439884f0716 0xa4196832b14ba 0x15c02a80490056) (w 0x1a1c43b81851072 0x21bc07589a30ff2 0xec630887b010a 0x25c2108c03f007a)) (q (w 0x1adc4318615199e 0x824199805f175e 0x327c130885f065e 0xc2c697880506da) (w 0x205c55888570266 0x1d4c3e188390092 0x1e540c287cd0de6 0x268c3fc868710ee))) (q (q (w 0x21ac042886f01d6 0x3184108887b0512 0x21601f803d0076 0x21ec2fd8b6510e9) (w 0x213c14e80848413 0x1a0c127825318c2 0xfc355816510a6 0x202c51f803d0076)) (q (w 0x61410480eb1346 0x36b42858300810b 0x296c5c7861303c2 0x15bc42685390326) (w 0x2ac442b81330616 0x1aa44398c2910a6 0xec015803f005a 0x1f2c3df8a3f007a)))) (q (q (q (w 0x1fe434388770f2a 0xa2443580eb1346 0x214182818510f6 0x3ae3f784ac810b) (w 0xb6c27380790dfd 0x64e5078492830b 0x2cf2108c4890141 0xe321eeca750412)) (q (w 0x15401580291b7a 0xf74510402980ae 0x212401482e11096 0xec6308a39010a) (w 0xa643d803f007a 0x213c43782cf15cd 0x69c25c8cb7076a 0x16c26883a310c6))) (q (q (w 0x17c03984a70002 0x217c3bd87190726 0x9c37385a104c2 0x147c29081650dfa) (w 0x58c0b485170a36 0x25e452385a312fa 0x1fc453a8a3d14f6 0x33ec42586870fe6)) (q (w 0x28e401488570616 0xec40b803f18c2 0x21ec41c8049007a 0x21ac10480851092) (w 0x2b9435b40298512 0x21ec573834d10de 0x14c02b81c502ee 0x1e4653885e87bb))))) (q (q (q (q (w 0xa0404180c900be 0x7140bb83dd109e 0x15402985a302c6 0xa24435820900ae) (w 0x214c042884905b6 0x1fc453a89af12f2 0x117e34887f30ff2 0x26bc4298de907b9)) (q (w 0xa9442786870ff2 0x21442482db08be 0x185457143dd8412 0xa3435b8ce702ee) (w 0x9f222fc87b069a 0x11960bb819b19d2 0x14e42a984b510c5 0x18c42e186b5075e))) (q (q (w 0x36bc55a44bf947e 0x9f430a832f0d76 0x21bc0be85af13ea 0x117c4278465097e) (w 0x205c01f88731852 0x20e4024803d0076 0x26bc1ee884b0576 0x1fc452389790ff2)) (q (w 0x117e429824f10f6 0x20c28cc48d13f9 0x36bc1408c2910c6 0xf401d8817007e) (w 0x25e443d88390092 0x27d41d7817d0fe2 0x594341453582fa 0x12fa2b4ca3f0acf)))) (q (q (q (w 0x21bc4398c2908ca 0x117c162884f0a6a 0x212401e803b007e 0xf7442582bb010a) (w 0x21ec3f88a4712f2 0xf7442582bb0d22 0x21ec014831510ae 0x25dc0e7402990ee)) (q (w 0x212402b805305b6 0x1f1218aca75010a 0x189c2de8177168a 0xc54425853510de) (w 0x28fc182830b109a 0x1fcc42987f112f2 0x215c43b82a50d0e 0xc5643d80290d92))) (q (q (w 0x168442f839301d5 0x1aac28b851b02ca 0xa2443582a5062a 0x28f453a80851092) (w 0x215c34387f314f6 0x21dc43d80290d92 0x1aac586887281d7 0x213c129834d0ad2)) (q (w 0x1fcc51e885301d6 0x3ae43b887b0d0e 0x15c2fc8b610ce9 0x3ae075887b00b2) (w 0x198c51f8ba710e5 0xa442980eb0cb2 0x59667d884a81d7 0x12a2075c0eb10e9)))))) (q (q (q (q (q (w 0xcfc5e8431589ce 0x212443d82d710a6 0x3ac32586db010a 0x2d521eec0290512) (w 0x3154268884f1646 0x1ca22fc0851092 0xa7c140826100b6 0x29c27383fe88cb)) (q (w 0x11944278ae70bb2 0x73c0e2817708be 0x1b9c42583930e32 0x59c0b485a110be) (w 0x146c28f852102c6 0x29ec4bc86ab0b46 0x1fcc3f88a75147a 0xcfc1c183051bd6))) (q (q (w 0x14c024881710a6 0x21ac02c805700aa 0x21dc042884910f6 0x3ac32586db0bf6) (w 0xf7463080290512 0x12601f803d0076 0x12414b82e102c9 0x17ec36d83dd18c2)) (q (w 0xec01f80eb0c96 0x2144248289007a 0x32a014c02910ee 0x14c01d84a90422) (w 0x55c2f8404980aa 0x21ec3608b58814f 0x377a075c2090052 0x27ac0b2c85f09e2)))) (q (q (q (w 0x2124144886b1006 0x8260758029010a 0xa2443584e902c9 0x3ac01480851092) (w 0x846352897c82cb 0xb9417388571096 0x21ac42f8a570a36 0x3ac04288490512)) (q (w 0xf401d820918c2 0xf760148165007e 0xc2c4258d570fdd 0x12442b829705ce) (w 0xf746178c270d3e 0x1e54042884902ca 0x82463080eb0052 0x12601f803d0076))) (q (q (w 0x2024104ccbd1095 0x318452b897d05ce 0x212401e803b007e 0x1b1442b80eb010a) (w 0x21ac42f851b02ca 0x21ec01480490512 0x1a0c25e83cc87bb 0x172c2d0839307fe)) (q (w 0x16401f8aeb10b6 0x2e74144886b147e 0x15402980d101d6 0x21442482df0d42) (w 0x1b0443a822f02ca 0x21ec02486c510ae 0x2cdc58840558052 0x2e7402a87e5147a))))) (q (q (q (q (w 0x21ac42f851b01d6 0x21442482df0512 0x21ec02486c110ea 0x17c202ac02907ba) (w 0x21cc30a826d02a2 0x1f945888b07060a 0x1544d18a751016 0x21d40758b9d147e)) (q (w 0xac01686c10c26 0x217c28d86c510ae 0x21ec024828910d6 0x212401483dd05be) (w 0x175c6ef4055810a 0xb7c35080551096 0xa24435885f07ba 0x59407580851092))) (q (q (w 0x159c4be40558052 0x215c0758b9d147e 0x318443d80490d8a 0x212401480551006) (w 0xfc01e803b010a 0x185405381c480b3 0x168c327816310e6 0x1a842eb885b08d2)) (q (w 0x28fc02b805305ce 0x214424828910d6 0xac016861301d6 0x124360887502ca) (w 0x20245cf802910f6 0x82402c880b16ea 0x200c63080591012 0x212401480eb00aa)))) (q (q (q (w 0xf401d803f010a 0xae3628c268053 0x9c2016cd230fb1 0xf603c803b85b6) (w 0xfe036829d04c1 0xa32024c24d177d 0x356a029c253069a 0x122434140558562)) (q (w 0x1660958ad080af 0xc2c042c29904bd 0x5960148a8881d7 0x20a4023c029008d) (w 0x100c22484068413 0xf7622783c88513 0x36b222fc2531969 0x166c60744658b3a))) (q (q (w 0x12fe0268728897b 0x33ea29ac29d1611 0xaf44d94567856a 0x15f60098cce8ad3) (w 0x11021b0c2a106c1 0xab467740098012 0x1a960038ce08883 0x18fe31f80450c81)) (q (w 0x190601480ef0069 0x11a159c2b313d9 0x7c0e647298442 0x1d0600f81ce8e7b) (w 0x1ad23a1c16314c1 0x47c4e347478d86 0x1d8610a81cc8ebb 0x26823b1c3cd1801)))))))) (q (q (q (q (q (q (q (w 0x88c3214771932a 0x11a463e8a788eef 0x1ada3c0c3b5073e 0x18dc35a47958c72) (w 0x1e523ecc55b0faf 0x63c14647ef86a6 0x205e04a84c29007 0x143407984310a6d)) (q (w 0x120a413c3270a2a 0x14da211c4470846 0x145428680f3085a 0x76c17d48298846) (w 0x5dc11381c69073 0xf9c21b484982c6 0x317c49743e787c2 0x1ae43ae86b49097))) (q (q (w 0x17ec474475d8052 0x213e0178536909b 0x145428680f301b9 0x215e08f835690a7) (w 0x79a42dc1671135 0x239442888c31076 0x104a42fc8e91136 0xe7c4f94863884e)) (q (w 0x845148cd090cf 0x34ac2c682e505c6 0x21ae014847d09d6 0x5f45858b7b0b5d) (w 0xb8c457887f112e 0xd2437c2cd05ca 0xa420680d91316 0x21d626a84c090e7)))) (q (q (q (w 0x91a43bc18d0395 0x8243dc67303de 0x2ddc0e0c0290382 0x25c62ea867a92cf) (w 0xcd24c5c62d0d69 0x1aaa4cac6fd1a06 0x1fcc51e830f15ee 0xd924d9c7fd0de6)) (q (w 0x5aa4e5c30d045a 0x1cbc13e89e182fa 0x18642be49e98e02 0xe001807093db) (w 0x130239ec5d50e79 0x36418049f7877e 0x280e07a814493fb 0x372505c1630405))) (q (q (w 0x18f435f4a1f8232 0x28ce2e685bc9443 0xd429680d70a1d 0x104251cc029081a) (w 0x1b3c6b04a3f889e 0x3f41374a4585c6 0x18842ce8bfc94af 0xa945b64a5d8052)) (q (w 0x29be2ce85ee94d3 0x144a53bc09f0249 0x137c1d44a878a5e 0xf42544c4a9095a) (w 0x87435f43d18246 0x1fa545c34f05f6 0x2a5604d84c30912 0x143454ec0f3143d))))) (q (q (q (q (w 0x2a8e24685150a32 0x2c144524aa788a6 0x26a452c51b1146 0x136e26084c909b6) (w 0x2ab62b68c811919 0x4d403887130e4d 0x15bc62c80e3014a 0x7fc13a4135892a)) (q (w 0x3fc19447138402 0x2ac60148da8955f 0x2ad635b87290529 0x9ca4cbc029132d) (w 0xabc64f4ab983fe 0x335434084a8957f 0x2b2e03c80f701f2 0x2b3e24484d10955))) (q (q (w 0xa4298852f0069 0x2636014898c95a3 0x271a01ac0290069 0xa401149c78052) (w 0x8601480208047 0x27324e1c0291385 0xa41bf49cd8052 0x2b560148bd486ff)) (q (w 0x305a56bc02917f9 0xa46014ad98052 0x2b8e0148daa95b7 0x368a573c0291b4d) (w 0xa46cf4ae98052 0xa5c1388c1c8053 0x2bde0ea82fa95df 0x2c161368b3f04e5)))) (q (q (q (w 0x184a4c3c98704f9 0x2d0c2f882010852 0xc6401a4b098cfa 0x18f435b4b0d8636) (w 0x2cb61a280469647 0x1ad435b81230a9a 0x7760ee8046966f 0x32225a4c16f04d9)) (q (w 0x17445e04b51845e 0x45c2c64b5389ca 0xaac46241178b2e 0xa944404597857a) (w 0x1a822cbc597110a 0x2d562eb84e505a2 0x17725acc4cf1425 0x27ae0db89eb09e2))) (q (q (w 0x143406c840d0069 0x2d8e2458a5116c3 0xd25b0cb610a1d 0x80a5b2c3230642) (w 0x80a5b8c66d0cc6 0x103c5b8824b0c1a 0x114021803501be 0x2dee316804696e3)) (q (w 0x1a1a5c5cbb70d6e 0x54c0e44b8f9a4e 0x152451c4b9382b2 0x2e7636d86b49473) (w 0x2f4631d863d008d 0x9225eac449078d 0xb0c4014be983ee 0x18dc35f4bfd849a)))))) (q (q (q (q (q (w 0xd4c39486be9807 0x18bc5bd4c0f808e 0x307636d86b8982f 0x2f1a191c323028d) (w 0x1aea613c24d0586 0x1c02614c6270d92 0x7ec123472f8e5e 0x11a617c6790ce2)) (q (w 0x11640918c558446 0x31b610a867698b3 0xbf263ecc130711 0xc2c1b34c818672) (w 0x32363138d349907 0x1292651c2390389 0x1f2653c4ad016e 0x712654c4ab0fbe))) (q (q (w 0x13344fb4cb58046 0xd542a786be93ef 0x15742ad80469987 0x32fe65f8aea998f) (w 0x12fa667c079159d 0x5cc13a40e381c6 0xaec1178cbe99c3 0x33a631886be997f)) (q (w 0x21da416c47d1059 0x1894023487782de 0x277c1304cef8c46 0x347e256805f13bf) (w 0x122c66e88070a25 0xef4085877c9a47 0x36bc140827d179e 0x16bc22187f112f2)))) (q (q (q (w 0x42e0be87f9135e 0x2b21dec5fb103d 0x4a6094856f021a 0xcaa3bec25711d9) (w 0x282195c0310066 0x87c1ac4d278232 0x27f655889fc9a5f 0x93c2f8860906fe)) (q (w 0xd42068ad69a6b 0x34f64b4827c95af 0x18fc6a7c40f08c9 0x163408a86af008e) (w 0x18fe1118c590b1e 0x2f9447d8dd11045 0x280c03c894d1176 0x137c64a86830b1e))) (q (q (w 0x111c19383a90916 0x95c021840b081e 0x280e19f86db0aae 0xeac21583df08b5) (w 0xf7e286848b075a 0x280e2ab86af1406 0xbe413681b502c1 0xc9c41385110cfa)) (q (w 0x24aa0dac16f04ae 0x1a1c46a88930e0e 0x35da383c7570fe6 0x22ec3838d5797ca) (w 0x52404080a10196 0x209c0188465091a 0x1c1e1c983ad064e 0x122c28684530d69))))) (q (q (q (q (w 0x6d43834d5b8aae 0xfbc6ad83f30b1a 0x2a342ed85d907ee 0xd34021832f1406) (w 0xc9a0dac557067e 0x6d4179851119ba 0x355449f41b58aae 0x32e42d247079236)) (q (w 0x146c45288f7160e 0x23ec6ac88a8914b 0x229645284930f32 0x16845a886f30f99) (w 0x23c44438915113e 0x2f9430a8707114a 0x5840b1817513d6 0x1abc31f819b0292))) (q (q (w 0x172c2eb867d05f2 0x143428883df07e6 0xc4019842b08ca 0xe4c1d683270756) (w 0x95c0228043065e 0x155c0da833f069a 0x1ad42eb8b708c7f 0x102c22981550752)) (q (w 0xbcc06c850d0d06 0x18fc66e848b05f2 0x155c0da833f04ae 0x9cc16d807e836b) (w 0x1a1c4a9463f84da 0x16844d187f90e0f 0xc9c2328be5110f 0x253a452c393036a)))) (q (q (q (w 0x24fe0da891588ca 0x5843438be51ba1 0x5b410181b3129a 0x103c12b89b70bb6) (w 0xea406c803507e6 0xbe4179893f0816 0x6ce452848b19ba 0x247a452c51b0351)) (q (w 0x245249fc9431a9a 0x582501c1b5064e 0x36d403e4b518336 0xdc41bb833913a2) (w 0x11402182030496 0x23040f388d686e3 0x21e442388ad1292 0x12a4581837096e3))) (q (q (w 0x2d641f983f70bae 0x102c22783a9006a 0xbcc06c82f90a1a 0x6cc501848b19ba) (w 0xb745a441b384ae 0x280e228891486e3 0x23020d9c1b50366 0x36dc45641b58ace)) (q (w 0x18b41ef4cb992a6 0x355648a83df8aae 0x23026acc1b3064e 0x22944a14cb99972) (w 0x2b8a452c953123e 0x2cfc6da8c6902e2 0xd419f81490952 0x1b1c2c64b3f869a))))))) (q (q (q (q (q (q (w 0x17542608b3f1ab7 0x111c1d483f307ee 0x155c1ef840b089e 0x337406c848b0086) (w 0x1434207894e888f 0x6cc6ac84470916 0x335616b8cd4967f 0x6cc2238a03167d)) (q (w 0x59c45444479ab2 0x2e7c501c5a51176 0xea42128d54967f 0x6ce0d984470ba2) (w 0x23b4223c5570a21 0xeb4193803101ba 0x249a6acc1b30086 0xd0c5ce4d6194f2))) (q (q (w 0x34407a80809acf 0x5643414d77819e 0x29d45014d7b8b86 0x360e1f984a89b03) (w 0x243a4f7c16313dd 0x2a6649689491532 0xea401880dd19b9 0x362e02181b31ab2)) (q (w 0x12a46cfc0ef01b9 0xfcc021848b19ba 0x6ce0d98d591b16 0xd5466ec353008d) (w 0x48c08d85109ab3 0x368e36986769b17 0x11c11185ef11cd 0x369e0d983271b16)))) (q (q (q (w 0x36a6111821b0be1 0x23ac46e8d0d1105 0x31ee63d850c9b57 0x19f41d683270062) (w 0x2c8447f4da79b4e 0xd3c4a74b21915a 0x144406d8dad808e 0x165c3444daf88ca)) (q (w 0x11c1a789149b6f 0x6cc1938daf0246 0xd440234da79b4e 0x5826dec34f1b5f) (w 0x95c10f8dc583b6 0xc46c183a89b93 0x122c69180dd1b3e 0x36a26e8c0411b4e))) (q (q (w 0x37466e88dd78b3a 0x376e091811b14a1 0x369c6ed8dd1008d 0x376c6d64dd18366) (w 0x36b66e881b31b4e 0x2eaa6e8c695164d 0x375c6d64ddd8616 0x6cc6d38ddb008e)) (q (w 0xc401983288367 0x256e4aa895a9b4f 0x256c46a829911f9 0x35866b0894492b7) (w 0xc2c2204dad9216 0x377e403850c9baf 0x378e46b829f1181 0x9c242dc85b1161))))) (q (q (q (q (w 0x1141ab4de5849a 0x61e0c388189bcf 0x32921b9c37506e5 0xdd626484c109ba) (w 0x360a40cc22314dd 0x14342878c871b3e 0xbe42894deb8916 0x37b62f785f30cfa)) (q (w 0x9ca5b8cb7112a1 0x46c06e4def9562 0x124c48e4df181e6 0x268c50e87f90d0e) (w 0x201c28a491d8f96 0x2aca6f9c0430236 0x88c6364ab38d9e 0x37d621883a898db))) (q (q (w 0xeb46fbcc4515a1 0x6cc47384310c42 0x37ee3a580469bf3 0x37ec6fec637008d) (w 0x37fe1aa83531bf7 0x22c467cc30b19f1 0x238c46c888311d6 0x215c08a80cb177a)) (q (w 0x1b6c35a822306ae 0x3806294848b065e 0xba242fc85f1161 0x1a7c08a80cb177a) (w 0x88c357835710ae 0x37fc70085d71bee 0xd146fd4df78916 0x31e46fc8df7068e)))) (q (q (q (w 0xfbc1fb83f30862 0x239c6fa8a290946 0x16743f44df78366 0x23b23f4c1d7008e) (w 0x155c0234df79bee 0x206447681231bf3 0x239c0d98df709fa 0x37de1628de49033)) (q (w 0x1ad26fdc1a911b9 0xb0c6f24dff8446 0x3f407f82729c03 0x381629680349c07) (w 0xe9a703c2a912f5 0x103c32343a7893a 0x76424ec5f10bea 0x28a40d94e099b52))) (q (q (w 0x37be1278dee9c17 0x1fca391c5530e45 0x25343438d819b02 0x2f944d286889c1b) (w 0x1fa445d895b129a 0x17543f48e0c934b 0x16cc4cb8ba29c1b 0x18dc3a54e0f8bb6)) (q (w 0x38344d2474b8aae 0xd4419f834f1bde 0x349c6ba49a5869a 0x93c137830105de) (w 0x15da706c5d51c1a 0x7c4706816d1c1e 0xfdc39189a503fa 0x10c41c98c790752)))))) (q (q (q (q (q (w 0x2b44251848b074e 0xd440a4834d069e 0x14a440c833f0a62 0x1ad21d3c1b31c16) (w 0xfde2a98723138e 0x253a4d2c1711bdd 0x15da706c34b0fd2 0x48c6f98e0f8b3a)) (q (w 0x1b5c6368e0d06b2 0x2b44294848b1032 0xea41f783a71c16 0x307a636c1b30862) (w 0x26943f4894d1b02 0x31b419d833d0672 0x128c40c84310726 0x31b60d98e0b15a2))) (q (q (w 0x15da6f9c599129d 0x122c2ed894f0b32 0x206470583a718da 0x38362ea83a898db) (w 0x23fc4608cf91129 0x254267cc94312a6 0x16747044e118e76 0x173c568894f1c27)) (q (w 0x31b470688190752 0x6cc70583a70862 0x31b60ec85f4874f 0x24765f2891d0b41) (w 0x23ea705c5d10751 0xcfc66488bb12fa 0x2b445f289a5129e 0x145c1c983ad0946)))) (q (q (q (w 0x10c41d38e0b1032 0xd443f44e0d8366 0xd240234e15869e 0x38547094e178696) (w 0xeb41d48ad10b96 0x10c41d38e0b1032 0x116a0d9ce0d0366 0x19b411243a78a8a)) (q (w 0x11c0ad862f0d6e 0x14a4514481982be 0x384e2ac80469c1b 0x143270ac23d0ced) (w 0x386664383a90862 0x163270dc4cb13b1 0x22ba70ec3f307de 0x367a4aac95512b6))) (q (q (w 0x6540234e1f823a 0x29e44724e21851a 0x236c712c8df1c47 0x389e34387f1148e) (w 0x9ca4edc9db11cd 0x5742f84e299b3e 0x239c31089db0cfe 0x38ae0d98d4693b7)) (q (w 0x321c2ef861f1649 0x143470f8512964b 0x35c62280349c3f 0x16740eb85f49c5b) (w 0x16740ee85f09c5f 0x276e4ed88ec9c63 0x77445285491c39 0x17d45bc86210c46))))) (q (q (q (q (w 0x28a41d583270bde 0xe4c4ed867d0916 0x114c40349db91ce 0x38ce12889b69c3b) (w 0x22ea71acaa11299 0x8e41c24e3792b6 0x284e2a18a129c73 0x38d271dc17304d9)) (q (w 0x143271acbe50726 0x27271ec6bf1c3a 0xa34167c295059e 0x39060238e3f831e) (w 0x3864543803117cd 0x7125f3cc870752 0x5b40ac820306f6 0x23a2721c23f02ba))) (q (q (w 0x2134355473b8e76 0x1fcc53a873a9c8b 0xb840a44e478d0e 0x5826bacd75019e) (w 0xadc4404e4982da 0x8742fa4e4b853e 0x391c4754e4d8bde 0x15f24edc9db0726)) (q (w 0x12f40234e47811e 0x1cbe397816a9c9f 0x24426d5cdab1161 0x21a2728c9230a36) (w 0x3ec6b848699856 0x35c63408c1081f7 0x394e34081950529 0xbaa72ac3b515b9)))) (q (q (q (w 0xbac0644e5784a2 0x396e31086ba9cb3 0xf52715c5591c55 0x11a41da8d4d1422) (w 0x397606b80349423 0x397e2f581d70a22 0x223a729ce53008d 0x712730c9271616)) (q (w 0x241a731c02305da 0xe2732c93b13c6 0x32442d789e702fe 0x144c2ab88069ccf) (w 0x1ca41494e698a1e 0x17c439481609cd7 0x103c2a2850c9cdb 0x934161826c9cdf))) (q (q (w 0x230415888fe9ce3 0x39d60ee81609ce7 0x80a736c1dd1cd9 0x4442c94235846a) (w 0x144273bc5490a22 0x237273cc1210232 0x28aa73dc8e30a36 0x1e1c3f64a2b891a)) (q (w 0x39f602f82728fdb 0xb541364e7f860a 0x353448c4e8196ca 0x3941b64e83927a) (w 0x3a162718db281cb 0x3a1e14680b50529 0x3a2624685430a19 0xf22745c093008d))))))))) (q (q (q (q (q (q (q (q (w 0x3a363918bf108ae 0x31ea680c6c31a01 0xb7c03f4c7b8d02 0xe2a747c27304da) (w 0x9c45df80bf1a22 0x1b1416c8a7f0d6e 0xcc0188e8f1b4e 0x23a450888de817f)) (q (w 0x236c47188e511ba 0x5442fa88e69423 0x55413940bf817e 0x2fc33e8e1f1d23) (w 0x2fe6d3803118f6 0x2372749cd011cf5 0x3a4c05f885b1522 0xe241728146817f))) (q (q (w 0xcac2ac8d11070a 0x1b1453f86b90d6e 0xfcc2e885d7017e 0xeac19380310066) (w 0x34041c98a29075a 0x239a05fc1b313b6 0x2c0c6f2432b977a 0xcaa53fc24d058e)) (q (w 0x156406e432b8916 0x351c6438031150e 0x2a1e24585d11c16 0x298418582ad04c9) (w 0x216c47488b111b2 0x122c254805f1136 0x175c1f98a870656 0x29844b1897c84cb)))) (q (q (q (w 0x23a442688b111b2 0xcac132851710b6 0x175c0d980bf150e 0x1a4c35b426593b6) (w 0x2f9e2458be69607 0x217a688c5e90d05 0x9945cd82d9059a 0x2a1c5f383f30bae)) (q (w 0x2fe0d989db017e 0x1a0c25485b31605 0x10c42458c7b1c3e 0x321c1d483ab0062) (w 0x276c0d980bf0b96 0x201c0218d9e817f 0x9962458e1f1a46 0x12a22d9c0bf11d9))) (q (q (w 0x188456b49db9c3e 0x2b5e2a38d5a950f 0x155c28389c1008d 0x36c0234b039a8e) (w 0x31ee6e2804697cf 0x348e06d85490a21 0x16cc19384651c69 0x2c0c40c841e9ab7)) (q (w 0x356c12783df1c56 0x253c0d985b3064e 0x2c0e2d9832708ca 0x24626e2cd011229) (w 0x1aac4c28e0b8a36 0x3a4e0a88e8e9c57 0x38aa74ac24f05f6 0x2f942d089a31016))))) (q (q (q (q (w 0x119474a83051c57 0xc458185d11b8a 0xc9c1c983ad0756 0x31ea581c5b30366) (w 0x351a6e2c0470312 0x28a45814e958a8e 0x2ac457b80349607 0x176474cc3a51d2f)) (q (w 0x9a40e24e9b849e 0x76c0c4823b05f6 0x3a76127816f008e 0x3a6603d824f1d31) (w 0x166c0b7818d18f5 0x93c74b4e9f849e 0x3a6c6aa8e9c9d2f 0xe9401185df18de))) (q (q (w 0x12a403d8e97084a 0x2c0c24581b31b66 0x93c4db4d558b66 0x122c2d98d551d2f) (w 0x1c343e64d559606 0x176474a89148e1b 0x16cc6aa83f3190e 0x3a7c2f04e958366)) (q (w 0x2c942a3894e8bc3 0x151474a85e10b92 0x16cc70c8c8718de 0x2c0c2458d5507e6) (w 0x13e42a9894e8b93 0x11940b785df0076 0x335201dc24f0bbe 0x3a5a2f0c24f062e)))) (q (q (q (w 0x38642e4803b0916 0x35541f984a1190e 0xee2d98b030916 0x1f0c2e4ca471b59) (w 0x119440c8be51936 0x93c74685570d06 0x245429c848b18de 0x12a474c8e19190e)) (q (w 0x16cc581848b0366 0x2c0c245824f136e 0x1a6437549158b66 0x93c01d89150942) (w 0xee581848b0b66 0x2b445588c051bdd 0x2c0c01d84310946 0xee2d981b3049e))) (q (q (w 0x252c47d8dd91151 0x1a0433e8dc48943 0x1bae2458d5a8d33 0x351c28389c1132d) (w 0x16cc375894f0d02 0xc9c2d984650366 0x172c1d546eb8916 0x1f2c50e8e82922b)) (q (w 0x34042458be50b42 0xeac2e881b30726 0x11944a786eb0916 0x1bae2d9848b064e) (w 0x11a4e0c1d502c1 0x95c2cd8c7b032e 0x15de2cd85769607 0x22a446881671ad9)))))) (q (q (q (q (q (w 0x16ca592c94d1176 0xc0a602c6eb0aee 0x356e0238d5581b6 0x357c6e2c25703c2) (w 0x109406c80349bb3 0x38f2212c50d0a1e 0x385274ac6eb0366 0x2c9270ac62f0d92)) (q (w 0xcb411b8225032a 0x76c17d83051c2a 0x36412b89970c5e 0x177c1f78e951cd2) (w 0x1bac602803b0366 0x892602ce350b66 0x18bc0ed81890476 0x175464383df008e))) (q (q (w 0x39a406d8e35180a 0x253c37585b30366 0x301653c892c87bf 0x167456c8c11008d) (w 0x6cc37689bd03fa 0x143c06d850d081e 0x16cc3758b6103b2 0x95c5e546ed87be)) (q (w 0x2fee12b8bfa9797 0x17b633f85090bd9 0x385623285091795 0xf7c2d981b30dda) (w 0x1bb63608bee87bf 0x2fbe2d981b317f5 0x38560d98e150b65 0x7f4207859d1cd9)))) (q (q (q (w 0x143c5b089bd01b6 0x16cc5f78e150a1a 0x20e40234bef8dd6 0x31bc4a7855704ae) (w 0x95c57b48399882 0x16cc0d98839084a 0x2d4241ccbef0dd6 0x2fbc4a74b519742)) (q (w 0x249c29a888e9c2b 0x1b045db4e6991a2 0x8e41718cb49cdb 0x1774019832d0056) (w 0x79c4a54cb58752 0x21144a288a911a2 0x363474388bb10e2 0x32d41f985d70952))) (q (q (w 0x22ec7348918996b 0x1b144f88b9b05ca 0xeac01983f3065a 0x5540ad8cb5075a) (w 0x154c0238e6d0d06 0x6cc4db8e150aae 0x14e418283df0076 0x144c17a80d918de)) (q (w 0x20e43758bef1882 0x38f44a7403b8b66 0x1bac0d98bef0076 0x242c4ba8d608077) (w 0x8d60e8823485eb 0x38a21efcab105f5 0x3ec6f043f39ae6 0x2c3411a803481f7))))) (q (q (q (q (w 0x246450d888e846b 0x1bae48588a91176 0x20e617d82130709 0x25d6127831705b2) (w 0x39924f8ce0b1279 0x36ca5f7ce510a36 0x1b3473b4cb589d2 0x378612b8cc49ac3)) (q (w 0xeb4705c4ff15a2 0xec0d985b30862 0x332666486aa9c2b 0x3782714cb0d05fd) (w 0x167456885f50a0a 0x3922728cad103b2 0x39444a74e658312 0x394601d81b30b66))) (q (q (w 0x39440d98e151a8d 0xbec5868c1c9cd3 0x39a42d9825703aa 0x385421881b31ca2) (w 0x16ce01d852915a2 0x37bc12781f107bd 0x1aac59f880887bf 0x95c0ea82fb060a)) (q (w 0x37842828e2f17ca 0xe4c1ef83a90bae 0x351c56884a30a2e 0xec2188e510366) (w 0x394405f85b31c2a 0x6ce23a83a6817f 0xe9e4a681a91231 0x16ce558824f1d1d)))) (q (q (q (w 0x2cfe2a585850e45 0x378634085031989 0x396264ccc990069 0x2fc1d64e15804a) (w 0x145201dc03b0862 0x7f419640bf97ce 0x213e019884e9ca3 0x37ba72cccc515a1)) (q (w 0x1e427c4e698a5e 0x129273bc4a5095a 0xf742644e878a52 0x38162958e049d2b) (w 0xc0a67fc62519fd 0xfe42c84e978d02 0x3a6670283f98b26 0x2b442568d790949))) (q (q (w 0x2b442564e9b8916 0xc0c1128be69d3b 0x155c4c54e9f84ae 0x240428d89069d43) (w 0x241e06c832c9203 0x250a751cad114a1 0x94c6404ea58a36 0x1a042f383009903)) (q (w 0xc02753cb610a22 0x95c1804ea983c2 0x3ab65868c809d57 0x3a1624585291d09) (w 0x3abe08681090159 0x3a76245807b1d39 0x130a079c0f30a29 0x12721f4c4c907d2))))))) (q (q (q (q (q (q (w 0x257a24ec157032a 0x3ac6273895f8916 0x3ace02185491759 0x252c49e8c350c9d) (w 0x251c576893a9d6b 0x132c2524eb79212 0x36662948d989d73 0x44475dc0ed0289)) (q (w 0xe8430285a09d7b 0xe4c598803a9d7f 0x122c26f8e869d83 0x3b0e20684369d0f) (w 0x3b1600980110b61 0x1824206852b086d 0x3b260ec80349d8f 0x2a2210c4210b41))) (q (q (w 0x11b42ba4ecb8106 0x3b3e75f89809d9b 0x3b46304803b1d8d 0x36e42ba84170b41) (w 0x1efc3f98a750266 0x3647644db98ff6 0x2b72764c2fd05f6 0x1034232410b8216)) (q (w 0x10da76ac6091da7 0x16b276bc40d08f2 0xcbc7644ed98876 0x3b6e1b58ab1049e) (w 0x3b766928e2d1b3d 0x3b7e026804f06d5 0x11e41d2852f086d 0x3b22770c609081a)))) (q (q (q (w 0x360a771c24f1562 0x2b442458e9d00f6 0x22c42b3889a9b07 0x26d64da8ec09dcb) (w 0x15c25b1cad116c5 0x15c64b2846d0256 0x11945fd840d1619 0x167412b8ad89dcf)) (q (w 0x36c6628ea295b3 0x10ec3c785709dd3 0x80a2b8c56d1302 0x2e9a775c1d902e6) (w 0x9047754eed8cfa 0x11ec7634eeb863a 0x19f42808c6c9d8f 0x93c4fe803498db))) (q (q (w 0x3bbe06c851493fb 0x3bc64fe840d0be9 0x381475380f70b25 0x75c1014ef381b2) (w 0x1b4c3d74ef582da 0x11c3128e308f5f 0x380c0de826e9def 0x352c77b4ef981fa)) (q (w 0x5cc31f4efb8b3a 0x3bf6127826c8c7f 0x3baa77fc31d02e6 0x11ec7684eeb8c16) (w 0x3c065868ec89da3 0x12c43083b507b5 0x122c75c404b80a2 0x182c62240518a52))))) (q (q (q (q (w 0x3bea781cad110c3 0x321c0284f0581b6 0x2f72028c5291d12 0x189460d4bdd84aa) (w 0x26d41ff4c1b86fe 0x50c14b80210d1a 0x15fe1c483850afe 0x116a346c1d105f5)) (q (w 0x37428849b58cae 0x102c4da84369e0f 0x3c2601d8436936b 0x212785c21b05f9) (w 0x3aa2504c5a51412 0x1e144a94ea9849e 0x3c361bf8efa8f0b 0xc0408d8f0f81b2))) (q (q (w 0x3c460f0825717f6 0x22b2789c8ed129e 0x97c48781670baa 0x1fcc5078a7b133e) (w 0x3c564608e730d12 0x3c54558842708c9 0x253c28b80ff06fe 0x167c4be4f15860a)) (q (w 0x250c6b688a50a36 0xd2c460859311ae 0x196c1818ab1022a 0x17c406d840d0cb2) (w 0x247c4a98efb08ca 0x253c0f0859d137a 0x3bcc7524f17860a 0x1994100837f0d56)))) (q (q (q (w 0x3c5478b85f90cc6 0x253c47f8953123e 0x14147174ea5860a 0x5dc12b89c09c5f) (w 0x19dc30a85e914a6 0x38bc28a840f08fe 0x97c0b388ad0baa 0xcc24585290dae)) (q (w 0x29ec4a78b630c16 0x27064a986890fe6 0x39cc4e08f0514a1 0x7f40fc831d1182) (w 0x254c7528b630c16 0x3c4c4768305129e 0x27064a487851012 0x3b3267ec16719f9))) (q (q (w 0x260419a878f0256 0x5447784ea58dfa 0x38bc1804ecd82aa 0x2b444a7837f03b2) (w 0x1a9c5134e2f8a62 0x1754456856702ce 0x1fcc4608b33121e 0x2c32599c9530d0e)) (q (w 0x27044a78f111daa 0x3c162738db29383 0x306a4e0c9c111d9 0xc044fe850901b2) (w 0x3c461278ed103be 0x230465c8cfd0611 0xaec423883710f2 0x32e653d88ad12a6)))))) (q (q (q (q (q (w 0x3b4465c8ab11e21 0x1524023891f129e 0x1fcc47f8e870a8a 0x3b6265cc9531642) (w 0x26043c7846d087e 0x146c6c7856d19fb 0x20dc43c891f1d7e 0x33f42b94f118a72)) (q (w 0x2c6c099851f0a42 0x3ac45a588c099fb 0x250c7888cfd112a 0x26bc7608c651972) (w 0x1fcc3fc8a7514f6 0x1e1459082bb0f76 0x20dc43c864b11fe 0x270429c894912a6))) (q (q (w 0x1e162ef83cf115a 0xebc3fc89af17bd 0x20e42bf8adf0582 0x11c19d824f062e) (w 0x368a2bfc5450a92 0x8f42fc894f0c4a 0x22b42bf81b495bf 0x11f4023823d15be)) (q (w 0x254c2a285490da6 0x6d63c285df1382 0x154408281351259 0xaa40be80470506) (w 0x2d5c46b832f0676 0x9641ae85391902 0x3c3c127831707a2 0x283c127831707a2)))) (q (q (q (w 0x1fc452389790fe6 0x4d634387fb0f7e 0x4d446082b51665 0x1fec3df856f129e) (w 0x254c48f851b0d0e 0x4d64e085391292 0x114422c8b43129d 0x29d47608c7f0ac2)) (q (w 0xf443438e2f0fe6 0x3bea1e8c24f062e 0x374c5f6457f8aaa 0x15fc4968d8715bf) (w 0x1fc453a8a470b4a 0x17e430286070fe6 0x59c15a85670d12 0x123c1e888c1129e))) (q (q (w 0x1e140da8943026a 0x14e44a9883710f2 0x177c1e788ad1382 0x14e4587413591da) (w 0x25242a1892d12a6 0x4d44e085d5121e 0x247c1cf88a4836b 0x122c5de894e87a3)) (q (w 0x15fe2ea890f07a2 0x1e1633b8c630be5 0x1e141bf85311a3d 0x11c11d862503be) (w 0x253c24585510aaa 0x23047398c050616 0x3b043f88a470afe 0x29d447f83d10dae))))) (q (q (q (q (w 0x254c34387f31292 0x4d42ea890f036a 0x6d647689c10a72 0xf464a7862515b1) (w 0x15442aa80470676 0x1fc45238539180a 0x254c4a4890f0d0e 0x4d42ea81b511da)) (q (w 0x2ac431f41359382 0x93c296852b1c0a 0x16746e48bfa836b 0x44418e8173008e) (w 0xfe42878b611cde 0x16320dac48d036a 0x253a1fcc52b08ee 0x3dc13741b5836a))) (q (q (w 0xfbc08b455581ea 0x3a1464a84a500f6 0x45e26f85290916 0x5821f7c59d02c1) (w 0xa7c13f457f83c2 0x1b5e0c48ca28c7f 0x23b2452cc69094d 0x176c36a8117036a)) (q (w 0x6d609a85d90a86 0xb544e0c71111d9 0x58c2ed81b5161f 0x4d44a88a7514c2) (w 0x3a424887ac836b 0xc2c4be89df083a 0x20dc43c88ff1ce6 0xcbc5ed4b219182)))) (q (q (q (w 0x9fc4ef877d03c2 0x235c6f1805f0106 0x7c6a180d301a2 0x230426982e10286) (w 0x193c0d586548efb 0x1ed44c08739082e 0x1aa456941ab8f62 0x229451247399a1a)) (q (w 0x225439c891f0a52 0x23b4590894f0efa 0x134c0da88c102d2 0x17642ed848d0a86) (w 0x28f42b185fb12a6 0x298470887f112f2 0x29d4760813512a2 0xfe457141b58fe6))) (q (q (w 0x3421fcc4ed05b6 0x12d404183af0b02 0x7c1fc8539096e 0x3aba1fcc2db09da) (w 0x1cfc37c853f003a 0x1aa2c0c6fd1302 0x49c74c406b8a4a 0x14e42c081e31592)) (q (w 0x33023bec563079e 0xcd43c7861908d6 0x126a3c7c6fd1302 0x22c043878f13da) (w 0x1ac3be84b7096a 0x279c1fc8895057a 0x45c476891f1d7e 0x176c0ce88ff0daa)))))))) (q (q (q (q (q (q (w 0x21e44a985d9079e 0x158c2fd8847106e 0x291c3fc89af16ea 0x1bcc3fd8a730fe2) (w 0x29840b18ec10ffa 0x4d44a887f314ea 0x2c3c0da892d1292 0x29d453081630bb6)) (q (w 0x21e09a89510fe6 0xc44ef8ead1bc5 0x125460580810d52 0x22e02f88c1091e) (w 0x34c0458e87123d 0xb840a184ed003e 0x320458588d68117 0x277c6b483050a7e))) (q (q (w 0x137c253805f18d2 0x6ac48f848b0a52 0xadc5e6873913ce 0x2c841ae808b112a) (w 0x21c460816911da 0x298476081b5125a 0x26bc5238a731c22 0x283c51e8a7b16ea)) (q (w 0x1fe43f887fb14ea 0x176c0ce85d90fe6 0x252441b887912a6 0x158c09a89510bf6) (w 0x9d2043c9530d0e 0x2c44182808b935a 0x2b4208bc91f0a36 0x3ac408b41ab8e26)))) (q (q (q (w 0x29d45078a3d1d82 0x1a1c1de87f302c6 0x254c2ec85db05b6 0x21c4a1813512a2) (w 0x150400e8128822f 0x1c0421e873f0df6 0x1ac75f8b1b0dfa 0x4a615e85fb0a36)) (q (w 0x36e400e830f1909 0x17c28b80af1622 0x247c26684ab18fe 0xf3c258848d0252) (w 0x1fe45ba883710f2 0xf0c3fd87bf14e6 0x17ec15e87fd0de6 0x1fcc53a8a3d0266))) (q (q (w 0xb0c46b41298d0e 0xc1429e8275132a 0x279c5888b1b00be 0x146c0358ebf092a) (w 0x58c423883710f2 0x26bc5ba8a0f077a 0x1fc452389790ff2 0xaf43fe86f30786)) (q (w 0x29d451e81330bf6 0xdb2035c6870fe6 0x39c419a83050456 0x35a400e88d70dee) (w 0x21e40ce80af1aca 0x39a469241b5908e 0x247c4f381b500be 0x23b4094892d00d6))))) (q (q (q (q (w 0x291c53986f31d82 0x1ff40b18a75135e 0x1fcc3fc87f10ff6 0x4cc34382bd077a) (w 0x176c0ce8117112a 0x25244a985d9079e 0x21c4a1813512a2 0x16c41068c5a80d7)) (q (w 0xe3c67c892d096a 0x129c1d184e7099a 0x260402f848b0ef2 0x14844ef891f0e02) (w 0x25f428b851b0a3e 0x26bc5238e111d82 0x1fc40b48a75147a 0xc2c57a87f30ff2))) (q (q (w 0x1ac4608e731046 0x254c2ec83cf11fe 0x2524423883710f2 0x250c09a89510bf6) (w 0x58c4e0406b810e 0x25444a982d5077a 0x125412e86aa810f 0xef43f98a0f147a)) (q (w 0x45e2fd851b0d0e 0x185413e832f15a9 0x62c2d788d71bc6 0x78412b816102ee) (w 0x1dd45b141298b3a 0x6d64b4828082d3 0x253a1fccd290772 0x29840b188ed0252)))) (q (q (q (w 0x1fc453a89af12f2 0x1ac04387f30ff2 0x254c4a889490bb6 0x1ae4a98687026a) (w 0x712043c40b0799 0xc52094c1fd03f2 0x139c25241358916 0x220a29fc48b062b)) (q (w 0x2db22a0c8b1056e 0x12a236ac2a50666 0x242d0471398d2 0x387c692473f8b46) (w 0x2603380088efb 0x18642d782070ca1 0x4d2033c9af16ea 0x1884699413580ee))) (q (q (w 0x279c556420780d6 0x1e3e61589fb18ca 0x213c3d8c59d150d 0x54472b82728f6b) (w 0x2c74162859d0be2 0x18843da80fd01fe 0x23144bd889c914b 0x81c452806a918b)) (q (w 0x1ec403548a58baa 0x103452e497b909e 0xbbc6ac8d46935b 0x54427e82751383) (w 0x16746a585f10bde 0x22944bd80fd01fe 0x81c03586210baa 0x25ee0b78274914b)))))) (q (q (q (q (q (w 0x93c3da80ff1df1 0x6a41cf88da93db 0x1ac45285df13da 0x1ed2452c2070a2e) (w 0x23741278ecd1c06 0x2294103884f00d6 0x1aec27f896c8f6b 0xd1c77d48a5867e)) (q (w 0x16742f784fd0d76 0x1ac31087b50d92 0x27b63108c448f6b 0x3b5c01a89fb80d6) (w 0x29763da803b0bbe 0x3b0c6f6866b0d6d 0xec3108035081a 0x2b4c7758a5c95a7))) (q (q (w 0x27f252ec7b500d6 0x2974018802f03c2 0x3a940bd889a94bb 0x279c75f8edf1a16) (w 0x28d447288e3118a 0x146c65948c59922 0x2c3c4cf88da961f 0x2c7634387f3141e)) (q (w 0x1ec603589fb0f61 0x1aac2cf86071189 0x29345078a751bf6 0x1fc452387f9135e) (w 0x1ff437987fb0f7e 0x1a243f98a3d11be 0x351c19788dd161e 0xc142468df715de)))) (q (q (q (w 0x4e471681010a1e 0x1d41288efb0ab2 0xc43da82070c96 0x16742f8815114ba) (w 0xf3c3d8806b0c42 0x27045df41398bbe 0x4e41288efb0ab2 0x16742f88d4b02a2)) (q (w 0x240209cc06b0c42 0x125e24a8497073e 0x4e42ea8b1d11b9 0x1aea09cc20714ba) (w 0x3bec3d8c3470ab2 0x188409c87b58d92 0x1d4177413980d6 0x2a4c0a88ae704e6))) (q (q (w 0x93c18f80d913fa 0x2316304860b06fe 0x230c085c39b0215 0x3b1442888dd1136) (w 0x29d44728a9f0b42 0x1a243fc89af0fe6 0x27061aa80469203 0x238a52ec5530d69)) (q (w 0xb144804a9f8ade 0x1aaa480c275052e 0x37a44804ae79cf6 0x2fcc35a490180ea) (w 0x240401084f507fe 0x23141d68ae7060a 0x19942fc85df079e 0x1fcc51e860906fe))))) (q (q (q (w 0x4e43318a5d0d0e 0x81e03582070c42 0x1ad42ac81651ce9 0x16741e5874b0d6e) (w 0x81c2ea825102de 0x4e43318a5d0cca 0x2cb2103c06b0c42 0x18843d886b71d42)) (q (w 0x1ac09c8663040e 0x81e6c180348273 0x1df21d6c9ed0069 0xcc206852f15a6) (w 0xec245806b075a 0x1df60178e9c875b 0xeb609c803b075a 0x18243be8d830751))) (q (q (w 0x4e41d6837f0c16 0xeb62f68d468273 0x13f4764867f16f1 0xd4477d45ed8d62) (w 0x1ac2f68d470c13 0x36f435b45ed9da6 0x38143fb85ed1d42 0x2f2a2f6c06b0c42)) (q (w 0x2b4c06c8efb06a2 0x4e44fd806b0bda 0x17bc0ae8ba48bdb 0x576310859d0be2) (w 0x216c458805511b1 0x2f6c1390bda 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163423802254450952530827460612),(4,210470662604424519480112185350),(5,23891640325),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(19,15089778950057228369924),(20,130306960498860),(21,1148554808472903833),(22,1616823056242884630),(26,13691617436),(28,14942214005766452543494),(29,129758010237125),(30,7859128224800700661913),(31,11363577188362450542617),(35,13825851550),(36,7822248250201748045976),(37,1477298332434505745),(40,1013430327111753928),(41,1148520721666203814),(42,66524815990820),(43,124259244089522),(44,16118471665027722502496899308154044420),(46,15975263202939601338387),(51,1914091971288031279),(53,1144050660432199899),(56,10182836931263069331474),(57,10182981046451145187346),(66,11363487116369903132708),(67,8486488679886291034311),(69,102765631471777042886525013),(83,1071986469458690215),(95,67103463608385388982788270),(113,193137990638882247014325854214),(114,96717496956335008839499805),(117,1387144423049437220),(121,8191349784655307554973),(125,633900563716338524093257482389),(133,4204177771387987874890486396220778568199749636),(139,544997683829055541),(148,6973698017312745242760),(150,10330469444392132485142),(154,8117553797862075375769),(155,10625756950164884652056),(156,614091105937199577572943765625),(158,557140121141952939102823506070),(162,864779649745649816),(163,1008894837821505688),(164,1008911880453079196),(165,1008911880453079192),(166,1008911880453062808),(174,9408924974860212084955),(178,113262516822174),(180,589330491430671611160809783483),(181,1315079681447624741),(189,108209781791902498289950756),(192,1324087980348211239),(193,1324114368627277863),(194,7859218298442515480729),(195,153941828894725),(201,229254349103172),(207,1153061708312879291),(208,693263348474096233524249149460),(209,693263348769253145902856716308),(210,188421),(211,188022327468054),(212,66526628192324),(213,71637009259452786955165844),(214,1071984270166999209),(215,34155733495842075348115481),(217,72846562295390820097409222),(218,421967250374600799583454864568467130023940),(219,1153058409375244441),(224,101716705083529),(238,129206442090654),(243,34155954681119577668190214),(244,954869236425367636),(259,70428009625835318516555948),(260,71939646596776409353797790),(264,486439341653401641),(276,1071983720074371111),(280,1148550411902787771),(281,103366958043226976517808153),(282,71334150498142738969821340),(291,864788446912544936),(292,1080961229026328744),(293,1080969475564880040),(306,70730278001253668527489173),(316,1058472920119468213),(324,8560262141533687939208),(328,7896156824236415303832),(345,3579051196403711025177),(348,529536189515128430142486870003925446164486),(357,529896674495535178072458576030),(359,529895767616694016414844240030),(378,8634112172071532306526),(387,96725429056287803458363437),(388,8458064414020683719204644927356932),(394,8117526774615044030617),(401,67706967192911531851628696),(402,105565801365684),(403,14228742341),(405,120410818953397),(410,14351918195407746891782),(411,9408708772937214533798),(416,869295345343127705),(432,31133049917344037327937561),(433,15089787958356128956422),(440,1121499673456427177),(441,68010268698602296349024441),(442,75263823593768775060996251),(447,132507057873052),(456,1932084926770348099),(459,1531274456545730627),(465,11953868503918762827842),(467,1117021364676165700),(470,5172611207063100618934388681851067),(472,1540278906216013846),(473,12101501009351378804744),(478,8121098276),(481,107606204348333668304265248),(488,1144046809255469231),(491,8191327264457946112150),(494,126457461932231),(495,7527127368819182772372),(498,29017724903431166723489798),(499,71334740848004541286244489),(500,8597182655677521797270),(503,1058443780376805540),(505,6863004044820049281179),(507,77380661281220939132428446),(508,3456780219553411529656235283804788206629683204),(524,186922681638989),(527,124258908332213),(528,195719311499332),(529,131956429430987),(530,67103500542408131735937196),(535,9445818464106941358256),(537,15906439365),(542,1657386792527847503),(544,34156139193601260115107881),(547,9408830389920309264538),(559,1148521271623344298),(562,129758144315579),(565,12396644407632502292552),(566,12396716465226540220488),(575,1008921229322191048),(576,72544220132995625156960456),(577,1080987069898670284),(578,1080987069898670280),(579,1080987069898653896),(587,12544794893000681103380),(588,1531274456545697812),(589,1657386792661819437),(590,5152326321881675633144492010692775),(592,792354169325761263673450889248),(605,12617996332615760011289),(606,130857387475119),(607,193137990638882247014594314246),(611,3473529),(621,67103316034430050258829470),(635,18776927656597554358921924727409786884),(652,1148538315932745878),(666,28412966877251568434323481),(671,8117553797862075695257),(672,837768496938950713),(677,1153061707440644286),(682,828761849185181853),(691,66527701671977),(692,544982288518520857),(696,2157837538750464552444964120602783940725047704969470328836),(699,15503868091),(700,207265190346812),(702,255041944849009795357267329028),(703,8670987630975558926500),(704,25577349218380591483032207502624218130492153790468),(715,864791194214801465),(723,122607761555607),(729,75263454609335059444170908),(730,3481929),(740,15238064573655094460510),(752,959372836052836505),(754,1896097360766238773),(758,337600155766174545055012667771694236369017),(766,1657386792662081613),(772,77077913394054857265504443),(774,16108069098),(775,3449141),(789,132506722295983),(799,11437526295343385714710),(800,112161730027669),(838,7010609527555859275949),(839,206716306726967),(844,7785453843444349042846),(850,1032471312351318007676605169670),(862,1148550411030372527),(874,3456780219553411529659257967401301192109768708),(875,7121271971001933267080),(878,1751936540138848260),(879,59379332710420),(880,1769950938648330244),(881,1541621601013594069809542570573828),(882,1787965337157812228),(883,14794631044877875544068),(884,72844901930781155104465056),(885,8634031099580316450968),(886,1148554810352296126),(887,188026622558295),(888,13023910282176974364720),(889,3547457),(890,1148520721666203798),(893,3252489),(894,14315015698961427202052),(895,65289410679062857581273236),(896,14610163604140780027908),(897,1947304454500553425822304321011718),(898,3514711),(899,25235013880),(900,1582216129875072045039775274549252),(901,14610172612439680614406),(902,2924825),(903,3186983),(904,869297544769216676),(905,66498890031626628566835352),(906,3219749),(907,3252501),(911,3449113),(913,1148538315999994054),(914,3219787),(916,131405465313438),(918,3219805),(919,188182603630526434778317717508),(920,3350823),(922,3252519),(924,66526158168089),(925,195729177395268),(926,72845197051658138817970329),(927,881445952104505549421138804742),(928,70125113957525223174865049),(929,23892107377),(930,14905257468874591666216),(931,1148554810150887646),(933,9408897943914786971846),(934,1121523865061089433),(937,3547445),(938,1062978720179642575),(940,3449143),(942,1153061707239186583),(943,33551454981403058062360582),(944,70124745022643199228035208),(945,574473699433001615455581446280),(946,23576378015458226969116678),(947,11474167581912007639088),(952,215420307399721715249061240852),(953,96717644530287597978984473),(954,1071985919098699949),(955,8855513644349823500479),(956,3252549),(958,986405429537317021),(960,34155954870293305093693513),(961,3449161),(962,42540184515162581979670905412962877610),(963,3514697),(964,1121523314298650777),(967,147290537223999969415414963418826919347632808975361148595755884565),(970,1153061708111528111),(971,3449173),(973,3394583748519991353369),(975,9445818463007429746864),(977,3449175),(978,188573156950054),(979,71032620136623418419798216),(980,463918595072901142),(981,71939757254721205549359317),(982,237712598167494355054963589124),(983,72846082535912671397879968),(984,9445881514500852031647),(985,8855509141299683492042),(986,77077913403062607350030529),(991,3514721),(992,614090803816416128959495078054),(994,104466222637223),(995,28254445676),(996,13577312604387119996969),(999,3023207),(1001,3449191),(1002,8781713157805590667471),(1003,1153061708111790287),(1004,1153061708111732943),(1005,3187055),(1007,972894631594852509),(1012,8707921669111542030494),(1013,65289410679062857581273238),(1014,3023177),(1015,1153061708111470767),(1018,923343489412268188),(1019,8265136757100646998196),(1023,981884784526155799),(1024,819747501359243321),(1025,7010591510958326538409),(1026,96717644530288698296016921),(1027,128656686538949),(1032,123156108107928),(1033,3121273),(1034,77380144655278989020307616),(1035,8191327264458147094681),(1036,77077913380539659464458398),(1037,66526158290964),(1038,8560118008751278293128),(1039,8121057316),(1041,206716306726965),(1042,9408924972110828871846),(1043,8265141264549907415237),(1044,72543814318142300389785809),(1046,77380144799411770624311449),(1047,1481740908562669641),(1049,68010047216050380687458440),(1050,1153061707239137463),(1052,633883637795520634162293129391),(1060,8560118005444689322021),(1061,123159933780061),(1062,16107651181),(1063,123160135106733),(1065,8191340772507713487006),(1067,7084410014100092207255),(1069,102266662354981),(1071,8855473085561676660904),(1072,132507124981933),(1073,128657693196491),(1075,4058770141606545367113),(1076,193529079644177),(1077,633900564638729786918658711745),(1079,5050797892083890572844701569441844),(1081,4807512974080088863470573134889115),(1082,9187491980683735875782),(1083,8560329682882372378760),(1085,5192893617573557357036902855041192),(1086,819747501359702073),(1091,139654620610628),(1106,633902377916760728371111354549),(1155,66195773024908397774209179),(1162,1121524415823773893),(1166,9150666053127594803268),(1183,1531363526316818500),(1194,9150449851756031451193),(1195,864791196093849657),(1196,58035376137026914900451385),(1197,9150449851756030926901),(1198,7859141737249454194841),(1199,8080646798915438813337),(1200,828761849185247380),(1201,3121509),(1202,14462598659850004201478),(1203,38552277366826182375814960732941197464),(1204,2089281327771555914135819929124868),(1205,8523409194030192017609),(1206,869299194237984922),(1207,9408897944465281007823),(1208,77380144848943669944123561),(1209,91817341993063),(1210,77380439803184168775884975),(1211,23892107372),(1212,3383607),(1213,846777897163497620),(1214,1711427238203236405),(1215,188186834870841032338734891012),(1216,14499483139698522718212),(1217,950363987597811866),(1218,15033917536),(1219,767591135233550533251700285477),(1220,3800452668132514504777),(1221,1153061708514443471),(1222,8781708649255677542556),(1223,1531274456545533971),(1224,229254349103124),(1225,129208120131762),(1226,2256065416017525220485614090073118354050607751473861279748),(1227,140202699612334),(1228,8781708649257825312970),(1229,28413151353713248679927833),(1230,11437445230550160171049),(1231,186923151433801),(1232,11437373172956122243097),(1233,3481957),(1234,918837140468899988),(1235,7121289991998116454554),(1236,544759813722670512407171031194),(1237,1148548761293119647),(1238,9408924974309382398108),(1239,3481959),(1240,2089303614319446410256819423412228),(1241,13909331456075047043101),(1242,40047719724170117953834380880804102340),(1243,15503868082),(1244,1067476271016558792),(1245,7010609527555657932954),(1246,8191345281054270775475),(1247,8744747603266966757530),(1248,1148531167496429742),(1249,130305752391836),(1250,1148554810352320734),(1251,131404995747998),(1252,136904701427881),(1253,11806425149670295011373),(1254,1148549312122773662),(1255,1121518367436087446),(1256,1121502422638174372),(1257,77380661380308926490812592),(1258,3136275288292529184809),(1259,3383655),(1260,1013430327178879126),(1261,66499000725603520987349178),(1262,1121496924677259414),(1263,544968544019193876),(1264,88255385108873683681992741),(1265,1612349146651091017),(1266,1121528813937238197),(1267,1612476689999913039),(1268,3456755714736341621603019487393064056269176836),(1269,77380440014875341092094105),(1271,11073953860),(1272,128657894572125),(1273,4058770141606545268804),(1274,544992184458739750),(1275,8191322759759008489673),(1276,1153058409375342775),(1277,614091105974102074569623560365),(1278,8080592741425252499626),(1279,3023129),(1280,36574175502958527894716457),(1281,1603410122285318212),(1282,3088743),(1283,66527836299334),(1284,2509049960989318357028),(1285,8707709976289488486437),(1286,1121523865061073065),(1287,3416405),(1288,594280740356715605032917483588),(1289,8302021240249378316486),(1290,3394583746320766631961),(1291,77380144830941916288123055),(1292,2924885),(1293,382846104058011673),(1294,3514709),(1295,102265051635863),(1296,1148544913472209071),(1297,544986138151419924),(1298,1013431976647631002),(1299,544968544019193892),(1300,14832795845),(1301,986406529182982294),(1302,1148524020133961878),(1303,1148524020402397338),(1304,1153058409375342773),(1305,9187550532427431878822),(1306,22817710085),(1307,1153058408234655928),(1308,71032693923596414051778719),(1309,1121523864994226360),(1310,3416445),(1311,119860459299015),(1312,1153061708514517182),(1313,1153058409375342761),(1314,1121528812863496361),(1315,3383639),(1316,696325),(1317,1058466323385409690),(1318,3481897),(1319,1121500773102297238),(1320,999920078253891738),(1321,544996034964029478),(1322,77380661380311126722076848),(1323,8154307658476785385629),(1324,11806208975238511108144),(1325,1148554810352296158),(1326,1153061708313092311),(1327,824258248819531924),(1328,23891681316),(1329,59379802611785),(1330,9187383865151929393302),(1331,1121515067961417897),(1332,3456780219553411529659257967432839583640895492),(1333,29319919527918514207105053),(1334,2629943),(1335,130857723322570),(1336,1153058409979510985),(1337,3514649),(1338,3416421),(1339,549710061984640715829470773400),(1340,1540287703718486089),(1341,3416373),(1342,544987237797265430),(1343,1121511768218574996),(1344,1153058408301519029),(1345,196825936937063),(1346,1153058409979633880),(1347,77077913389546309835653276),(1348,8302025742199402627220),(1349,9408839380075791401135),(1350,1153061707843354831),(1351,1153061707843297487),(1352,50583239688228),(1353,1148521271623344282),(1354,549710667369887725729822736533),(1355,869297544769233046),(1356,13209012797539591192614),(1357,1715904447135522836),(1358,121508518387863),(1359,12987516736468945698848),(1360,8121057348),(1361,77077212341207866380173498),(1362,382846105064603668),(1363,631421661544606689548570247354),(1364,1153058407294771353),(1365,1531274456545533977),(1366,32154284995056160575826414059606857065925531795460),(1367,995401083450245292),(1368,112162871140533),(1369,75264524673640661775818925),(1370,633902376736029476273035395222),(1371,117658147291287),(1372,8744603467186022228116),(1373,196828621758567),(1374,1531270607113986073),(1375,11363487116369768685587),(1376,96717644530285399425548319),(1377,11437373174605322559519),(1378,34156213174254881401921609),(1379,11437373169657520111641),(1380,11806208971939237896224),(1381,65289853400927223747420313),(1382,1540278906014588953),(1383,968391031027605652),(1384,121510733455532),(1386,71939757254703061325463722),(1387,77077913344507015027425488),(1388,130857655845051),(1389,8892402629447102455964),(1390,1612345296145539113),(1391,1349309432015514599690473125900184764840804356),(1392,23891386441),(1393,918837140670292132),(1394,196828621234214),(1395,14020534418896505897020),(1396,136901614280841),(1397,13577312604388260913200),(1398,13577312605488510935113),(1400,28253716516),(1401,25569361956),(1402,66527701696548),(1403,855787295844221101),(1404,1153058409375244457),(1405,140754602934383),(1406,140754602025055),(1407,1544767661295443988),(1408,196828621234246),(1409,1040444776170946718),(1410,5030565002197725974164590453653668),(1411,13577312605488510672937),(1412,72544330885518759822844074),(1413,1540282755446136857),(1414,112163139592379),(1416,208914793332796),(1417,1017933926738911415),(1418,12986944728738600329241),(1419,29319919527919613718749209),(1420,89464679908407982143356936),(1421,4464548966684787482649),(1423,3468379729814993813526),(1425,1153061707843092655),(1426,9150639002940381397052),(1427,115461338890421),(1428,34155733495852522185236550),(1429,1612349146650828841),(1430,1148531167630712990),(1431,1121523864994128056),(1432,23892697156),(1434,4169401061505434820681),(1435,1153061708313141441),(1436,1153058408234393753),(1437,495452590168531014),(1438,195720317935657),(1439,77077323030681707787894974),(1440,140754602672239),(1441,130857655943355),(1442,1396220891603853350),(1443,495452590168531017),(1444,846777897163571369),(1446,3121505),(1447,633900564343545836997891719328),(1448,4665513821213146603180123837759652),(1449,1148554810352115913),(1450,1121513418693992617),(1451,855787295844245658),(1452,1121518367436087494),(1453,1616854396015837264),(1454,124259512524987),(1455,122609909039255),(1456,71032583247640519694049452),(1457,8670969634171584471212),(1458,112163139592373),(1459,1540287703248609302),(1460,2892119),(1461,124259512524978),(1463,17115737467781734501407227864221351940),(1464,9372026979811073622184),(1465,99136086636484344456749124),(1466,3481969),(1467,574473699433001613256558190728),(1469,1148550412171067550),(1470,1477227412391010374),(1471,12101573072443377524806),(1472,15503868087),(1473,1121500773102297254),(1474,195720653742153),(1475,229255758389321),(1476,207265525833801),(1477,9445881516148173267102),(1478,1153061708111864030),(1479,66526292525078),(1480,202317723713616),(1481,1044933531653185672),(1482,11437526296993122934806),(1483,34155954870292205582065737),(1484,616564265231515256430517354648),(1485,1148554808674230456),(1486,77078171666487937311948992),(1487,3449189),(1488,124258908332215),(1489,77078171666487937311948987),(1491,1071986469458690235),(1492,981904030073552968),(1493,486421748863377449),(1494,70730351792736862132076698),(1495,1121517267924459668),(1496,1153061707239055519),(1497,414377899861647401),(1498,77380661380308926557708457),(1499,1153061708514156719),(1500,1603401327533981781),(1501,1153058409979224233),(1502,15772303541),(1503,7822248249102035091608),(1504,1148554810352271576),(1505,12988048112296238112800),(1506,1121514519010992287),(1507,8523251547150365376681),(1508,1657386791789469744),(1509,129205368479898),(1510,1387139475112697881),(1511,1396176911138742319),(1512,140203773452446),(1513,76775645059171102991573206),(1514,117661771563207),(1515,227064117125142),(1516,13209017296739560644646),(1518,104465954169001),(1520,9445854480807251869865),(1521,7969898772228406386757),(1522,16108044397),(1523,986401580642582683),(1524,1080961229026295973),(1525,421962763946136531938021967906628434001924),(1527,7261672158233111346455430577234005),(1528,1148548761561784510),(1529,126458804224199),(1530,1080987070838218952),(1531,1121515067961442473),(1532,8892402627248079315142),(1533,129205368488123),(1534,855784546662473897),(1535,279808000370307792283749187590),(1536,8560262144282467025032),(1537,1148547112495603902),(1539,1121523864054464665),(1540,60755311598650549368701076),(1541,116560313409685),(1542,1121506820483260569),(1543,9408839389971127525534),(1544,1076484567702298788),(1545,1008928922883293336),(1546,2292152470062705267505270049783812),(1547,140203907735710),(1548,8560293671679284551816),(1549,8892389100502855819420),(1550,77078171666480240596091070),(1551,1693453527530406009),(1552,864790095776915513),(1553,186923151433805),(1554,186923486978125),(1555,1040435979809628329),(1556,9408924972110560370878),(1557,193520556818449),(1558,1153058408301519001),(1559,633898146676441610717519790248),(1560,1153058409979633848),(1561,111225344855148633401073705),(1562,1080992566851936337),(1563,7932955736791659724953),(1564,9187478468235586101401),(1565,1153058409375523029),(1566,1693459025088544889),(1567,1085496718383702214),(1568,128657827389637),(1569,9372022455321329320094),(1570,130857723322541),(1571,75264192528649149941842056),(1572,1603340846676647972),(1573,8781708649257691111594),(1574,3394583748519991353364),(1575,8892402627248079429833),(1576,1477290084553793604),(1577,104465954168982),(1578,131405465510046),(1579,12986944724889437282336),(1580,16040845503),(1581,970574310756137012088499470342),(1582,10330460438842279403528),(1583,119860995301469),(1584,927840490963058740),(1586,23891124265),(1587,7870486084241975289056704531136516),(1588,98966449619093),(1589,104465954169007),(1590,71335294322393693130547373),(1591,990912328639266975),(1592,15772303543),(1593,1531277205324603421),(1594,14647093112288856678418),(1595,616561243064661787781352554648),(1596,128106796474565),(1597,68311909709055914700734622),(1598,5192851523077163221408974619508888),(1599,990910129817329860),(1601,11806208975238511108128),(1603,13624737989),(1604,96717644530288697490612249),(1605,10920972421984172711944),(1606,9408924972110828609702),(1607,855786745484337306),(1608,22951944199),(1609,202317723713553),(1611,1121520016770474167),(1612,633898145421887363423929630876),(1613,13135104218557390168172),(1614,69521462848593783112138902),(1615,11363464596172608577555),(1616,1396146674501804054),(1618,100065961246871),(1619,8117526774614708134039),(1620,7969952822025031942296),(1621,1148544913002586302),(1622,869297544567750809),(1623,9187334333254019203238),(1624,9408803352927771230359),(1625,1835104),(1626,9187469457737460916377),(1627,7890624882221308542132586534797318),(1629,13171484235866900537385),(1630,231454445838377),(1631,36574175493945281862967337),(1632,4464621033075992297528),(1633,1148548761964175519),(1634,855786745484386458),(1635,140202699579566),(1636,59379802472508),(1637,12618036865012607672345),(1638,3136252770294392332313),(1639,968391031027835033),(1640,75264524574546076341141640),(1641,15906717853),(1642,7859182273494592667801),(1643,195720317935661),(1644,208913383825453),(1645,7084410014100092207259),(1646,1148531167496429726),(1647,210470662272342588258800156676),(1648,6936804533563641110676),(1649,1148554809076883643),(1650,9187528014428490023111),(1651,1153061708111863998),(1652,1148547113099706558),(1653,29319919527918514207105049),(1654,554662426678488025538321612936),(1655,132507192090782),(1656,75264229467180991491211424),(1657,3136275291041308254249),(1658,1153058408301404313),(1659,1121520016770474165),(1661,544994932298260521),(1663,8892393622247847714991),(1664,1148554809278423230),(1665,911217564834510601242796285999),(1666,8191322758109136625814),(1667,1531274456545599517),(1668,186922681475101),(1669,102770500966292360578662429),(1671,140203705229375),(1672,1076489517652336818),(1673,8006855319020033523863),(1674,544996034964021289),(1675,140202833617055),(1676,9408830389920510591135),(1677,1153061707037786271),(1678,188186231035228624215785734148),(1679,544758000333977082968624529461),(1680,1540282755446136863),(1681,8302025745497400500383),(1682,990912328840544404),(1683,117659959255191),(1684,544983388365717526),(1685,9187564034978299257016),(1686,8818399453978650075290),(1687,9371810785588482990238),(1688,1121523315305283753),(1690,596759038692808011505621967018),(1691,77682892866741631346016448),(1692,11806776430441095692320),(1693,195728975241289),(1694,421967250374600801396880600072947041959940),(1695,1148550412104114359),(1696,1148548761762881719),(1697,1013430327111508121),(1698,7932969249239876427929),(1699,1148550411768807614),(1700,1148547112294277310),(1701,8892393622247847977167),(1702,186923486978116),(1703,1062978719374237883),(1704,1148554809278374072),(1705,1153061708312879279),(1706,8080529691030267969695),(1707,229264282435652),(1708,140201558532279),(1709,66196289538246061134823594),(1710,66524212011053),(1711,1062978720179380399),(1712,616566985646776903805343187103),(1713,1153058409375604937),(1714,84628017358724685541613588),(1715,631424382291869182459486134455),(1717,1148547113099509926),(1718,544968543952085028),(1719,1008927823371681944),(1720,1076484569916891300),(1721,103916332368027),(1722,304928894237698004548296326711805285138568),(1723,65289816507438526035574920),(1724,8006846305223574782101),(1725,1071983720075509958),(1726,995399983804268701),(1727,9187442420744721776791),(1728,1697985714460098628),(1730,436895897461628953),(1731,1540282755446251587),(1732,616564567499791583493427069064),(1733,990912328102305951),(1734,103915929665685),(1735,12986944728738130567197),(1736,11437274093764252966950),(1737,1153061707843117231),(1738,1153061707239137439),(1739,1153061706769375391),(1740,77380144799411771832705225),(1741,119857573249179),(1742,7859159754946901352601),(1743,102265185853589),(1744,1121517267924459716),(1746,13540261456164526620678),(1747,112712828297402),(1748,1062978719843868847),(1749,9150539925947602370620),(1750,12618626915188338131038),(1751,1148531167496462510),(1752,1153058409979240617),(1753,8117540287063797440665),(1754,534854781291855223646099546248),(1755,1693459025222631545),(1756,13909281931323559649305),(1757,66526628192333),(1758,140201558532283),(1759,2924887),(1760,1387144423116546084),(1761,59380138156105),(1762,8670956116224333275310),(1763,8121098308),(1765,124258908299445),(1766,18610835009308336381578962550992797700),(1767,1387144423116546068),(1768,9482747978301123821749),(1769,544966344794472477),(1770,8597038522895112151190),(1771,4169450585156403765289),(1772,71335294367429689068732603),(1773,990912328840503455),(1774,486424497642446889),(1775,70730351792736862400528581),(1776,8154447284909244899501),(1777,1144014372990820409),(1778,828762948898160788),(1779,7637816842660053696670),(1780,11073953900),(1781,576947161807529617883995259038),(1783,918837140468826260),(1784,121508854186139),(1785,17047544035),(1786,14832697541),(1788,1148540515224240286),(1790,1148549312391004318),(1791,1153061707239121071),(1792,824258248953856148),(1793,995395035397914781),(1794,123709890977964),(1795,544992183921860649),(1796,42207857228854686786719678552132247725),(1797,8228243272802927886523),(1798,123709890977989),(1799,15772303547),(1800,195730117361732),(1801,1148540515224502446),(1802,41210124826677110246065858751696650388),(1803,113262516986039),(1804,999919527893991621),(1805,1013430327111753878),(1806,131407344656581),(1807,8117553796212875280533),(1808,7600914343464887795870),(1809,12618608876592518848585),(1810,12618608891991855710281),(1811,8486466154190297047134),(1812,7527140881267734954138),(1813,72544183262027123865976892),(1814,71939794188739549450199195),(1816,1071986469458526366),(1817,15503868085),(1818,136355549888709),(1819,9150639008438073851961),(1820,77378373754336014710988969),(1821,6936804533563976687785),(1822,631420150387336677060953809086),(1823,64684541936387270565503134),(1824,64685132263725575643144350),(1825,77682191642735861367644296),(1826,1711499812279124028),(1827,2089303612203420357024252308881412),(1828,8338730057169554972838),(1829,819738703185780789),(1830,1062978719843958959),(1831,1071983718733234334),(1832,864795044384907420),(1833,7785453845094555959446),(1834,13208332675371313324073),(1836,66801232166983733471494298),(1837,9445881516151193452734),(1838,986400480124199067),(1839,591806371361659411921072644255),(1840,12618626906388083490871),(1841,41210124826677110246101892497390469272),(1842,8338730058269267935401),(1843,8215262357914271178641069148717072),(1845,72240918636317558076326038),(1846,1148554810351902895),(1847,8670983145520625238223),(1848,846777347407683748),(1849,1144019870548959289),(1851,5030592245342030360152408197726389),(1852,990912328102043799),(1853,123159530913885),(1854,846776247694688277),(1855,815249400095285269),(1856,7527140876319328641188),(1857,1531352531200540740),(1858,1013430326977274009),(1859,1013430326977437892),(1860,1013430877136019658),(1861,927842140230459543),(1862,77077507489113596361244862),(1863,75263454537274166670033052),(1864,1022420481654276244),(1865,75263454537274166670090396),(1866,69521425950599286816833686),(1867,950363987530563738),(1869,66196547842207636906147996),(1871,589325654989379256912983703718),(1872,1153061708514418895),(1873,999919528095088794),(1874,263407902679497342852045049120144949721053499408564228),(1875,4807512974987410561600737579991194),(1876,1058449279075917978),(1877,103366643761306),(1880,8080633281519486935193),(1881,70730462473201304254800026),(1882,111230030895666736187424876),(1883,911196412949727950257708171366),(1884,8302025743299115630788),(1885,864779649745641624),(1886,105563922063512),(1887,23891451981),(1888,195728707903685),(1889,71335294317890093301997764),(1890,24025817095),(1891,8892389113150192591044),(1892,71032472495102539003814066),(1893,10330856755609555116052),(1894,71335294313368899676373157),(1895,118790096241747957077114884),(1896,8892389117548641870029),(1897,1062978719374221499),(1898,1085496717511073979),(1900,1612349146651041871),(1901,53173886739932892382396287346805178400),(1902,39549320105166026477949128570595393691),(1903,1441187619047669777),(1904,8892389109851255054537),(1905,8670956115124821647541),(1906,837768498012692588),(1907,8707921669112817238203),(1908,67103463621887390765170847),(1910,1071986469458567355),(1911,8191340772507713495197),(1912,584378731273516561667997401258),(1913,42540103378093202111635124928386531485),(1914,8707921652069246017705),(1915,1085497268340637854),(1917,1085497268340744350),(1918,846779546632364196),(1919,842274297536159913),(1920,71032472495104188405473458),(1921,8892402629446767173845),(1922,8117526774615043907737),(1923,67103500542403732950991004),(1924,71335220530913798463791306),(1925,6936818042713390014618),(1926,1085496717510688924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed2462c5591df5 0x17b603585ed0c42 0x1ac310860915b1 0x17c24b88dc8c13) (w 0x38b408a8a870202 0x3b0c77d859d188a 0x19ac01d862102ba 0x1fcc5078609064a)) (q (w 0x175403586c70d0e 0x38920aec1390bda 0x5746a385390aa6 0x1a1c3f88a4711b6) (w 0x18242f685d500d6 0x1ed631086b482bb 0x236c3da85391c45 0x1a1c3f88a4711be))) (q (q (w 0x297430485ed0baa 0x576035862102ba 0x151c52a8b2d0d75 0x182631086c90f62) (w 0x11fa480c0311359 0x240430487b50aae 0x57436482450cee 0x1ac31085ed0baa)) (q (w 0x25bc2ac8ef682bb 0x1ac4fd8ad116c2 0x2b422f6c15d0916 0x3492304c15d13f6) (w 0x3b0c76e49019b3e 0x1ac31086090a1e 0x19ac0ae848b0076 0x1ed403588c50bda)))) (q (q (q (w 0x8ec023415d80d6 0x1ac462815c8bdb 0x18263648d5282bb 0x14e471385d51dc9) (w 0x29742fc81390d6a 0x57403586210cc6 0x19ae1a78ad88273 0x2edc31089970d69)) (q (w 0x1ac0ae86630272 0x5761f48e948273 0x23443dac1331ac9 0x231647d893d111e) (w 0x14524d6c13911cd 0x154c08f811b02ba 0x18bc4fdc04713db 0x154c52e8ea11a8e))) (q (q (w 0x2a1e1a986b694ab 0x242a52ac48d14a9 0x2bbe48c8ad3933e 0x162587c62f008d) (w 0x320c5708d9102fe 0x23ec49e890b11a2 0x22ec43888451062 0x25e43798059928a)) (q (w 0x1fcc3f887fd14ea 0x10e40f189550d12 0x127c54a4b1d808e 0x2c7466781731bde) (w 0x2fc46a0832f069e 0x14c42ef806b1356 0x16254ac52f15a2 0xcbc4a2892713ce))))) (q (q (q (q (w 0x19646a08d4712aa 0x1fcc53a89af0d8e 0x1fc452389790ff2 0x249a02cc7fd0de6) (w 0x2c7602f88c5918a 0x37bc738829705b6 0x1640b98ab11dfe 0x2a5434387fb14e6)) (q (w 0x4e4568852f03c6 0x196403586c7135a 0x2a562ef86630076 0x20c447d83091231) (w 0x2c8645d8871108a 0x1a1c3f98a0f15dd 0x2a5609c8517152a 0x5742608d411a25))) (q (q (w 0x1a1c6ae8058965b 0x2cb445d88fb0562 0x294428680db07ba 0x196454a81390916) (w 0x71202cc06b135a 0x2f405d815502b6 0x57434184c10136 0x143c28682f707ba)) (q (w 0x350424689ab17e2 0x1644f88b2082bb 0x4e44aa86890fe6 0x26b432c8d410d8e) (w 0x57473b405980d6 0x2bba0aec06b0916 0x1a1c3f98a0f13e2 0x177c54a805902ba)))) (q (q (q (w 0xec33686c70272 0x1ac4d686590cc6 0x23ec1858b2480b3 0x17546a0815d9176) (w 0x4e44d6865900b2 0x26c1f4466d80d6 0x2b4254acd411356 0x2c74692827102e2)) (q (w 0xbbc43e8a73152a 0x122c3438eb10ff6 0x3504331803b0d8e 0x21f612785d50cb2) (w 0x27c41d382a50215 0x23ec48c88a911a2 0x251443888451062 0x21f434387f9135e))) (q (q (w 0x1641e785d50cda 0x1b1c4d681391a82 0x1fc202cc06b0cb2 0x181456f410b8b92) (w 0x319467d81671b0e 0x20c445489271406 0x308453a88bb10e2 0x291c08583cf0baa)) (q (w 0x123c34387f30fe2 0x1642a985390272 0x27c418445c980d6 0x211441888fb1232) (w 0x1fec3df88691176 0x4e42e486870fe6 0x1ac02c85390d8e 0x19b627f8e588b93)))))) (q (q (q (q (q (w 0x155c24588190d05 0x93c03586b10ab2 0xaec3c784949033 0x22a449389f11d7e) (w 0x251447d893d1232 0x26bc3f98a0f14ea 0x1efc3f88a470ff2 0xf3c2ea86870ff6)) (q (w 0x154c2e4881905ea 0x1ac36380590a72 0x1664d681390c96 0x1fe44d78afb13c5) (w 0x1e3e5db80468b93 0x15941d34819935a 0x36b41da839f16fa 0x24f448c890b124e))) (q (q (w 0x2c3c35a43a7928a 0x26b46a383511d42 0x11a43ec06b00b2 0x155c40c4a959d42) (w 0x1ac02c887d0ab2 0x2066048857c80b3 0x216243ec34d1715 0x42a025c86d0096)) (q (w 0x239c19f86bb0a72 0x175448589e30c2a 0x1a1c3fc89af128a 0x1b2409c8a55124e) (w 0x16b2085c06b00b2 0xe8c1c789e70c36 0x260401387dd0ef6 0x159c6e9817b0c0a)))) (q (q (q (w 0x22ec50182b502ce 0x26bc526883110e2 0x31943f88a470ff2 0x1a1c3f98a751152) (w 0x142421b4027928a 0x1aec452820702f7 0x199c32e866f0486 0x17844b688110712)) (q (w 0x239c19f8027062e 0x3b0408585df079e 0x192c34387f314ea 0x1b2452a8927091e) (w 0x9e09c806b00b2 0x366448585c90d0d 0x251449380270a8e 0x1643648a550272))) (q (q (w 0x1854595402780d6 0x42e41a86bb11a2 0x14e42b78dcd0ad9 0x279c4548c650216) (w 0x3afc24a839f0baa 0x24f44f88e83074e 0x21c44188919124e 0x29d4364864b128a)) (q (w 0x26bc2da87f3141e 0x1efc3f88a470ff2 0x295409c86870ff6 0x26b419f80270d92) (w 0x242a013c05900d6 0x42c4f188a90baa 0x249c34387f9135e 0x1b2435d8615128a))))) (q (q (q (q (w 0x9c2a389ad067e 0x1643648a550272 0xdfc6a5402780d6 0x42e6fa8dea80b3) (w 0x253209cc02711d5 0xd4402386631a9e 0x1ac0138139069e 0x5a62078168840f)) (q (w 0x103c02c80f312dd 0x11c1038ea081e7 0x1ac09c834f06a2 0x19aa103c06b1a8e) (w 0x17ca1c7c9970c5e 0x18bc1a78cff075a 0x198c5db43a783be 0x81c4cb894d074e))) (q (q (w 0x9e013806b0272 0x4e618b85e118f9 0x367a103c90114a1 0xe9e5288d250236) (w 0xeb608880ed01b9 0x103c035863714dd 0xc421a8f068b93 0x177c2ce87b28bbf)) (q (w 0x18dc01380430b92 0x129a2e4c06b081e 0x172447345f39b3e 0x19761a289fa8b93) (w 0x16742f18e4300ad 0x11c08c85151d46 0xfb432e8bf10c72 0x122c26683e90e46)))) (q (q (q (w 0x199e1a380468cbb 0x1dee36d866f868a 0x314a3eecdeb040d 0x216616483830226) (w 0xc14568823f1de9 0x145c3f98a3d1c8a 0x1944733874490db 0x214446f88c302fe)) (q (w 0x21b42fc85af11d2 0x291c722830510b2 0x1fc451e8b75135e 0x67434387f30ff2) (w 0x145c081861506ba 0x11c568823f03c6 0x12923a2c6bf0c72 0xdec4b9812907f6))) (q (q (w 0xec0b6823f0406 0x10342f185eb006a 0x1d145288d1901ae 0x1afc30a8639008e) (w 0xe0a1fdc65d0916 0xfec472465d847e 0x17642e486db0ef6 0xfee03580270bb6)) (q (w 0x1afa3a2c5290fb9 0x3a1a3a2c7450236 0x14a428685e30076 0xfec51287450916) (w 0x239c01385d900d6 0x1ac3bd86be87f7 0x1dee20689988e8b 0x1d1242cc0e71a39))))))) (q (q (q (q (q (q (w 0x34723a2c0270b92 0x17f408b886d83d6 0x214447188dd14c2 0x229630a882111d2) (w 0x2292480c2d512f5 0x237473d8e451a0e 0x283c53a86db06ba 0x1fe45ba87f3147a)) (q (w 0x9c1fd87450d0e 0x23645ca88c28e8b 0x712452c7f112f2 0xa5c4aa81c582de) (w 0x8541a988a50d12 0x594041804707da 0x134c4f683e90e46 0x17642ed806b091a))) (q (q (w 0x33721f6c32f004e 0xe6c53488c31986 0x213446f85a113ce 0x208442888dd11b2) (w 0x1fcc53a832f1d8a 0x291c4bc87f9135e 0x3424aac6bf0fe2 0x1a1a4b9c115023e)) (q (w 0x9c35f83ed12aa 0x1d1436583fb0b92 0x149472243ed80d6 0x1954116835f132a) (w 0xccc1b1879108d6 0x279c152839b14d2 0x230c0338ebf0b42 0x237446c884d11be)))) (q (q (q (w 0x3b1441088e910a2 0x2dd43f98a3d14ea 0x291c4bc87f9135e 0x7cc19449558fe2) (w 0x2a0c39141f3931a 0xca63fc89af09a6 0x17ac0eb8e051cf1 0x37540de859d02c2)) (q (w 0x5dc0238255051a 0x255431c86150b5e 0xf3c3fc89af0652 0x1abc34386150ac6) (w 0x9c2ec85db07da 0x1d1436583fb0b92 0x6f647288e700d6 0x27b44e38aa7008d))) (q (q (w 0x239a194c223091a 0xee44d843ed8c6e 0x214446f88c30776 0x69447285af0b5a) (w 0x1a1c3fc88a5135e 0xfb4023834706aa 0xca41118615065e 0x1ac0de86b90d6a)) (q (w 0x6f620787b2834b 0x1dd2194cd670d7d 0x214468e43ed881e 0x172622b8aa687f7) (w 0x17667028a390a19 0x26a357c6370fa9 0x104321474589ae 0x114c32147758086))))) (q (q (q (q (w 0x22966d384128fab 0x10824aac2c50139 0x3c401a4421883a 0xd4c35f497b83fa) (w 0x26b60218de69333 0x220a4d8c49511b9 0x236446188df0f6a 0xa9446847b591c6)) (q (w 0x1ddc35c49fb91f6 0x24f4099888e9407 0x249c4d0888e9507 0x2b7e2298412954f) (w 0x1eca577cd9f0a29 0x140633e85010ef6 0x220d2c1a511d5 0x1dee24a800980de))) (q (q (w 0x1ece04682a70501 0x2a762868a9d0a29 0x12aa2e4c5c90eed 0x1dd43d84aef95de) (w 0x1ad42e486b88f63 0x14ac2058f068b93 0x2a7257dc0430062 0x276458ec4c107ba)) (q (w 0x130a590c4d5091a 0xa4258ec48d163a 0x58c5524291829e 0xe7c137826d00be) (w 0x2062968080954b 0x30b2148c2910091 0x133c58e4b2d89de 0x239c52d88ec9667)))) (q (q (q (w 0xa425b6c1a51697 0x27ae5de82c713d6 0x2de60b1805f1bc9 0x312a5bec6c51069) (w 0x1afc1368d5902a2 0x2c1c5888615060a 0x2e2e12687e71012 0x1e5c5308b791361)) (q (w 0x19f446c8b8b173e 0x226c1638bbd16fa 0xd141a38dfc96f3 0x2e2e36286b90d6a) (w 0x336430c830f1829 0x2b0458387c91622 0x8bc3b687e71012 0x2d1435f4ac18542))) (q (q (w 0x1d643e98b2b0c2a 0x2e2c46c82a11582 0x39ec5bc88c302fa 0x23b441d884d11c6) (w 0x69441088e91136 0x17ec6e14b4596da 0x248c481891116f3 0xe7c50849039252)) (q (w 0x2d142eb88dd11b6 0x24464738b6d034a 0x38840a780930091 0xb1c6ac8a4f195e) (w 0x1f3c5954b45849a 0x236446187cf960e 0x1854474884d1136 0x1b0c67b8a810d6a)))))) (q (q (q (q (q (w 0x6942ee84eb11da 0x236a540c91116da 0x17ec46e88df10ce 0x1ad45cac61511d2) (w 0x2a042eb88ed0d86 0x244648881a516da 0x2a0648f839f121d 0x1b142ce88a51ba1)) (q (w 0x2a741df875d0d06 0x13641f484c104a2 0x12340d28b6d0bba 0x27b43ec8c54914b) (w 0x1a4c35c85c90d6a 0x22942eb89ed963a 0x23b424681a516da 0x1a4c2e448a59222))) (q (q (w 0x2ef22e4c1a5163a 0x138425249118916 0x22925d2c48b0a52 0x56c094432b8656) (w 0x4a61288b270d06 0x2432452c4350c25 0xdd2593c91b14c6 0x1234287850d07ba)) (q (w 0x238c6e188da97b7 0x2f7e46e88e90bf6 0x22c25f6c80912f9 0x39ec44d88d90422) (w 0x2f7c2eb88e90bf6 0x1fbc3ec89c08423 0x172458e86930d72 0xd4c63545c9834a)))) (q (q (q (w 0x1d74023869517bf 0x136404c84c1077e 0x69424685c907d2 0x23646eb88b087d3) (w 0x175c47485fb1136 0x1b0c19786b5172a 0x2df41f482111a02 0x23b40d2832b16da)) (q (w 0x27cc30a87468423 0x237446d839f1422 0x2db447485fb11be 0x217a2e4c8ed034a) (w 0x17240d287478bae 0x1726195821116da 0x1d1c24689ed0349 0x23b410885c90e8f))) (q (q (w 0x8461958b6d034a 0x2e943ee8c8718dd 0x23a22e4c48b0a52 0x103c57749ed96da) (w 0xd4c1aa80470216 0x1ad435f88e70d26 0x278a085c48b0c2a 0x11a408589f396b6)) (q (w 0x17ec2e488db11c6 0x69410888ed11be 0x2e2c473410b93da 0x2bbe6ed87dc9423) (w 0x2c4425585e51011 0x1a4c57785171bea 0xc2c24586b50d7e 0x179430a89f28bcb))))) (q (q (q (q (w 0x11a450888d90532 0x230c46d88b111c6 0x42c46f85fb0b92 0x69410888ed0656) (w 0xab46ee410b93da 0x2df444d88b111b2 0x175c47688e90bf6 0x6945b6832b0216)) (q (w 0x69408585d710be 0x1d1a085cb6d0656 0x69408588ed07d2 0xf6a085c32b16da) (w 0x1d9c6c841a58fda 0x42e08588e48423 0x23044878bb31159 0x22dc53188b48657))) (q (q (w 0x17261e6840087d3 0x1fa2f2c2e70d41 0x143c53f80ef81de 0x1d9e0fe80348e8f) (w 0x9bc1388da712f5 0x3a5428a47ed81de 0x1364023811b023e 0x301c44148b5891a)) (q (w 0x22c46e18d8511b6 0x42c46e884d11b2 0x236a4bdccb31696 0x220a4f6c8e916f2) (w 0x2bbe46c88b11b0a 0x2bbc17382d310bd 0x2d2c4bd8cb311ba 0xe6c0318b6e92f7)))) (q (q (q (w 0x9fc5e18b0b15df 0x1efc2d089b10502 0x2e7c3cb87590f46 0x21444108809101a) (w 0x2bba406c8df011a 0xa0413f8b0b034e 0x1d643d185a11362 0x21444108b9f0f2e)) (q (w 0x1d6a577c8df011a 0x1bf460a8cb700ce 0x15bc23184670a7a 0xc3c57787bb0aea) (w 0xa8c4068e4519b2 0x2144410851b011a 0x4cc474884d1076 0x14da3adc8df11b2))) (q (q (w 0x213c2138aaf14ae 0xa443a387ed0a2a 0x2cbc3ad88c3049a 0x21344418dc311b6) (w 0x23744bd810b1696 0x2e5c46d474791ca 0x239428d890311d2 0x1d1c26e84f111ba)) (q (w 0x32cc08586a11696 0x220c3ad88c28e8f 0x311c4f647ed91ba 0x1fb424688271052) (w 0x237416f8ae90216 0x2d2c4bd8747058e 0x23b450888e511c6 0xa6414e88848e8f)))))))) (q (q (q (q (q (q (q (w 0x42c366869c8fdb 0x182c324480d8e8e 0x1044b3867b0cf2 0x3e470281450086) (w 0x1b3423e85950b1a 0x31c7068cd092cf 0x1b3423e882d0b1a 0x283c55e88b0905b)) (q (w 0x2b3444d87a105ba 0xd861cf83b506c2 0x27147508115161d 0x11f44b385951a02) (w 0x220c1b088db09d6 0x237c47286cd0216 0x33cc46d436191b2 0xb9c41688b11136))) (q (q (w 0x230c1b084ef05be 0x203446e829711b2 0x358c46d43618e8e 0x22c444d88831436) (w 0xd8416382d105a6 0x203446e86cd0216 0x44c0a243618e8e 0x20b42ca858d01f2)) (q (w 0x13542618b2108fa 0x1d1c3668361091a 0x286c46d4361901a 0xb94458889b1106) (w 0xd8443582d905c6 0x1d1c366880d11ba 0x2036163869c86c3 0x13ac47686c30d35)))) (q (q (q (w 0x1ad430a886711b6 0x213447688df0d86 0xd843a3810b11ca 0xb94351436191ba) (w 0x1d72416c6d109de 0x25ee47689678d86 0x1354261896710e9 0x25ec2614967891a)) (q (w 0xd84246887509aa 0x26b435f43618e8e 0x10141e684570e8f 0x25ee0a885f490eb) (w 0x1fb63f682a310fd 0x144243fc2e70d45 0x1d324f6c5931d76 0xb7c351474d89de))) (q (q (w 0x13bc43f4a1189de 0x1b414e87709437 0x295e362869c8ee3 0x22d2557c3c90a31) (w 0x1ad435c8ea10c5e 0x250c5cb890e916b 0x247c4a8892d1292 0x18bc3168e8a957b)) (q (w 0x152574c6bf051e 0x5fc2d74aef8d4a 0x12d429d84089643 0x25921c8c7050722) (w 0x4ac2b744098c2e 0x147462647058a7a 0x13c1b6406f80de 0x118c2b6404d809a))))) (q (q (q (q (w 0x118e1708740809f 0x366a014c2010051 0x19f46b847418222 0x256e12c895a965f) (w 0x1fb24b3c54312cd 0x167456d47ed86ba 0xdc6128837095b7 0x19aa509c4cb1425)) (q (w 0xbc60d466b8c72 0x4d629881349697 0x31ea551c5531545 0x128c1324b5b84ae) (w 0xf7e01983de84cb 0x3ca4bac33b12e9 0x147453540f38aae 0x21ae367886a8a3b))) (q (q (w 0x2c222f3c5e710e5 0x166c6bd487383c2 0x2c260208e3e94d7 0xfea41cc33b1071) (w 0xbc77943fb9042 0x84614c821096db 0x21ba5b7c4e71ae9 0x181c1e1486f85b2)) (q (w 0x181e4db8b508787 0x2ab25a8c48f17dd 0x2c4ca4aad9856 0x2440478d3c8017) (w 0x10a451f499584fe 0x11c10d85f71b52 0x48c51fc1650b86 0x151c2cc854d0d6e)))) (q (q (q (w 0x2de631886c30d6a 0x2a3c35a855d147d 0x18c452e859919ce 0xa4624682908abb) (w 0x33ea500c2bb1401 0x2646074a3f855a 0x2a3e00f8b6e94bb 0x2b02303c2570c0d)) (q (w 0x1c5564ac18bf6 0x2ab61b088ea800f 0x19ca2ffc5ff19ad 0x17e45d54b6f8ba6) (w 0x174455486731136 0x230c14c898911b6 0x18bc35b821506a6 0x155c2ac86c1008e))) (q (q (w 0x14e467588830616 0x236473d88ed11c6 0x1cfa5cac8df11ba 0x20245cf8797131e) (w 0x214441d884d1c8a 0x236473d851d0616 0x14e45ca88dd11c6 0x17442788bc08a3b)) (q (w 0x22061578880972b 0x1ada28ec51d1559 0xd145d9c6c10c5e 0xb942788d2a97df) (w 0x1adc31c88e6980b 0x155c36280470cde 0xd143ca4c0f8ab2 0x147460788ec8f2b)))))) (q (q (q (q (q (w 0x19ca28ec8e5155a 0x2dba4dcc6791372 0x17ec4a84b6f8476 0x29140108b769837) (w 0x1a6a522c4eb08fa 0x151c4764c218bae 0x1476556851d1857 0x2f8243fc5d310fd)) (q (w 0x14744754aad85c6 0x11c1a98bb28a3b 0x2e544c488da97c3 0x2c5c44188ed0a72) (w 0x23641b085391cf6 0x230c46f88dd11c6 0x13c43ad8882972b 0x23743c088db14ce))) (q (q (w 0x1d6e47188e911be 0x12dc25a805b1031 0x2b043cb87a31362 0x2144410883b1cf6) (w 0x1d6c44d88df11c6 0x155c2ac8047040a 0x230c46c83610a72 0x1d6e4768b9511d2)) (q (w 0x1e062ab855917c1 0x155c2ac8bdf008d 0x1d6c47682c706c2 0x1476472851d1162) (w 0x14744768c0f06c1 0x30ac1b0451d91d6 0x1b046de86b88eb7 0xc040f084129033)))) (q (q (q (w 0x143c28a84270fee 0x3bbc02c49b181b6 0x36bc35c4b95881e 0x3a84709881897bf) (w 0x147440cce6d0d82 0x2412f4be18d0a 0x211c3cb860f127e 0x250c28d8c4d10f2)) (q (w 0x10ec59d493f923e 0x15b420d8007087e 0x1a9412f441b9312 0xcc46c8875714f6) (w 0x1bf429d833502fe 0x1aac66c841b0c0a 0x24fc3dd88090e0a 0x24b414c8c4d00de))) (q (q (w 0x146c43c8847106e 0x1be48f89430616 0x72a12fc5d1180d 0x2a641ec8177002a) (w 0x58c2e989d70b6a 0x2a4419587930f32 0x243c1da839f133e 0x1bc46b82d304be)) (q (w 0x23fc28d8d85112a 0x252448f892d1286 0x2f844608be10c96 0x94c647829480df) (w 0x106e42788a487b3 0x203c12d86f30099 0x17ec5888a610e7e 0x1dec530404d8616))))) (q (q (q (q (w 0x20245cf87971c22 0x146c18585fb0d56 0x211c43c88ff12a2 0x2f2a12dc943123e) (w 0x18dc5a1460581b6 0x19ac6e2473f881e 0x267e39f884f9b7a 0x275e342851d1232)) (q (w 0x252a548c66b008d 0x32440264a99933e 0x2e7c24a8c73131e 0x13628d87a30f2e) (w 0x13c42f2c5d70bc9 0x240c45088891677 0x2e7c59e8d85009a 0x1dea026c9850bf6))) (q (q (w 0x23dc41e88550a36 0x1e5c53085a1009a 0x2fea026c5fb173e 0xc1447d873f1b7a) (w 0x32cc28d86ab12fa 0x2a642fd804d1012 0x1bc4eb86850a3a 0x1dee1a88604809b)) (q (w 0x13412d483d808e 0x1dec630404d80de 0x230445d866b0e7e 0x136342851d009a) (w 0x4c00780110f51 0x96e115865080df 0x11a42accbb1679 0x25f2444cdbd1a36)))) (q (q (q (w 0x119c28f856d169a 0x148428f84f688cf 0x240e29e85729143 0x275e2ac83510d71) (w 0xa3254cc3b90b59 0x8ac1b54b4d84a6 0x369430d4be18662 0x301e6a48dc48c37)) (q (w 0x146c58b4c0f8cd6 0x184c45289be9857 0x30b628d891e937f 0x2fec1828af30d56) (w 0x2f4c28880db1886 0x17e445284291686 0x5c44f58ecd13fa 0x250c0f0816302de))) (q (q (w 0x1a1428e804d0db2 0x250c28d8abc95e7 0x93c16e8bbf1552 0x2f4e48f86850a3a) (w 0x66c10f822115a9 0x2bcc0b08bd313d6 0x13412781e10db2 0x267c2ce86850a3a)) (q (w 0x34d20cdc6850a3a 0x2ac24f5c62503be 0x11c06d83011daa 0x7844f58d350c46) (w 0x66c4f5c24f0b3a 0x66e342851d009a 0x253a135c26b0601 0x298c4854af38336))))))) (q (q (q (q (q (q (w 0x16bc424865097a7 0x2e7c3e98b7514c2 0x212635588091016 0x14e43798d390d7d) (w 0x1aac1518b17101e 0x23ec4478a8311a2 0x299c27888490c2a 0x251416e8bd30bae)) (q (w 0x2f9418289f11296 0x2614026819b15e6 0x2462424c6850a3a 0xd345ee4bd38336) (w 0xb745e983711092 0x2bcc02686850a3a 0x1a842268f089093 0x102c28180b71a82))) (q (q (w 0xc0c57180490aae 0x56c52f8b450d06 0x14c5278157029e 0x183412782c7069a) (w 0x1a1428e804d15e6 0x20243554a5f8336 0x2d164f884950f2e 0x1bcc47d8a830941)) (q (w 0x38ac24886ab101e 0x2592248cbe5168a 0x14f430c8b9f1d9e 0x2c5c3e78ac10a76) (w 0x22a4468830d061e 0x1bc47d888f10e2 0x25da037ca490a36 0x17c4048271173e)))) (q (q (q (w 0x12524bbcb450d56 0x58c02f8a611432 0x25dc182826d04de 0x1bc24849778a36) (w 0x93c4bb829705be 0x251449e894b17ca 0x1a1428e804d14be 0x66c48c88490336)) (q (w 0x1be3608bba809b 0x1a1428e881915e5 0x267c493404d809a 0x1a1428e804d15e6) (w 0x66e1668052809b 0x25fa248c33917b9 0x31cc4c786ab0622 0x1f2c4d18a1d1016))) (q (q (w 0xee424888ad167a 0x21e44a885fb0f52 0x23044a48837108e 0x3c040418177082a) (w 0x94c1668a97169a 0x10564a1851b0672 0xc4c18880670e11 0x14ec29e87990742)) (q (w 0x266c55586df189a 0x303444a806d053a 0x2af446b85fb05c6 0x20dc423887912a2) (w 0x1054460894916e2 0x247c28d86850a3a 0x14744cf804d1286 0x10564a783118d0a))))) (q (q (q (q (w 0x51c5a384f11215 0x2e6c1c2838b0636 0x1b1419f86b70c2a 0x23444cd888e8923) (w 0x1244172886f0a36 0x1b1419f86b70c2a 0xcfc35c8539128a 0x79c46444918d8a)) (q (w 0x7a445b891b113e 0x7a648b885d107e 0x85c0f484911279 0x155c39486430336) (w 0xcfc35c87b10d6e 0x147418884150d8a 0x25420cdc04d0d0a 0x1e644d181e994c2))) (q (q (w 0x27440b1851b092a 0x93c18b826f00be 0x250c16c86850a3a 0xc46026819b123e) (w 0x2fa220ac15105f5 0x295c4ba83850376 0xb6418886c5067e 0x14740cd89d1062e)) (q (w 0x3c020cdc04d0d0a 0x13412983391daa 0x290a0ddc6850a3a 0x2252188c6cf0ba6) (w 0xa6c1958a15180a 0x230445688d702ce 0x6ec026851b0622 0x1a1428e89850336)))) (q (q (q (w 0x147440c894f123e 0x243a0ddc19b0d0a 0xc040778c05154a 0x9bc0cd89d102a2) (w 0x1a1428e824f062e 0x247c0dd804d05b2 0x66c19f84148337 0x6ec12789d1062e)) (q (w 0x66e02686850a3a 0x303c49341bb925a 0x1340cd81bb067e 0x385a026c6850a3a) (w 0x30e41698c370aa2 0x8044df419b84a6 0xa6e100832c8377 0x123426083dd0a19))) (q (q (w 0x15460ff81748923 0x2d3420782230c8d 0x78424e84650be2 0x1ea665285148dbf) (w 0xa8614c82a1112d 0x1ec612983491005 0x242c44781af1151 0xa520d7c93d1296)) (q (w 0x2154454480382b6 0x15ca41fc8bb1296 0x212649e8a83186a 0x217628a88630a1d) (w 0xb445fb4863994a 0x100c215848290df 0xf743d44897880a 0x227e24684c10986)))))) (q (q (q (q (q (w 0x130426183bf10c5 0x1e442364863891a 0x12341ba851488db 0x1e462468e0e86eb) (w 0x22ca45bc94f009a 0x23bc442889d0566 0x544077826a8567 0x66c163804914fe)) (q (w 0xc020cdc48d049e 0x22dc476426b9e16 0x220c0998a9e910b 0x21c4384489d8a36) (w 0x2f72459c831108a 0x154c1b0834d05a2 0x26c245bc04d110a 0x1a5c39148c98086))) (q (q (w 0x350439483c900a6 0x245e2a9834d0d72 0x1cfc5f2883f11f5 0x22dc0cd88c9122e) (w 0x12341298d410c2a 0x134442855306c2 0xd4430287748337 0x1f9c75a483f9356)) (q (w 0xdd41d785ad0fa6 0x25146be8537084e 0x2fc45f28615043a 0x2f6c023834f0cd6) (w 0x154c1b0883f0336 0x24f20cdc04d110a 0x2f9448c890b1b86 0x154c1b0819b0e7e)))) (q (q (q (w 0x1ae20cdc04d110a 0x22d434d4375867e 0x338c0cd86c114aa 0x134442855306c2) (w 0x28f44f886aa8337 0xc144a285ad0fa2 0x185412b8a8b17ca 0x11c1a7866b17e2)) (q (w 0xefc3ae86c1107e 0x136439184c3075e 0x22142a983610336 0xcb2026c04d091a) (w 0x55c7598b830062 0x331417e8e0503c2 0x36c129834b0606 0x362c240858e8337))) (q (q (w 0x383a240c1150086 0x21cc18045018a02 0x36c28781e10d02 0x10c02086470a02) (w 0xb4c55b4501929e 0x191e3408e211ca6 0x62c14885dd0e99 0x119414d8b83058e)) (q (w 0x2f2c5fd80d90a16 0x219c4874723809a 0x18543a6c949125a 0x11942fb88b58bf2) (w 0x7843918e17081e 0x1c8e48f8e0f0cfa 0x55c1ec8d7f1699 0x253a45bc2530606))))) (q (q (q (q (w 0x17ec53147238e46 0x11942fc874c9193 0x2f2c56c850b0c2a 0x21cc285826a8e9b) (w 0x1d3462183590bee 0x383c33e868103c2 0x1404391894f123e 0x1c8e7028b608a03)) (q (w 0x247c77388b515a9 0x1d360f0859d04ae 0x103c23288b51685 0x1d3419e833b008e) (w 0x14064a7891f0a02 0x2e123a6c7711129 0x243c4a88a791b7e 0x14e448f8949125a))) (q (q (w 0x177434d45018a02 0x38e245ac4ef19ea 0x14043ad491785c6 0x3dc4c14501809a) (w 0x164c75e81450a1e 0x3acc21486709237 0x1a6c2c385891ac2 0x181404f8649024a)) (q (w 0x1b342e98a1b1b62 0x23022c3c0db0086 0x247c49688d70e9a 0x1a041808589860a) (w 0x19ec2c1850f1cbe 0xcbc06d86cd0ce6 0x1d3602683ab1d8e 0x176433e86810afd)))) (q (q (q (w 0x1d3412081b90362 0x286c6d8869b0d3a 0x13428086cd0ba6 0x6c602685010b0e) (w 0x182c70285891d4d 0x174c50d8db10362 0x161c19780db0d9a 0x1a6a0d8c04d0a02)) (q (w 0x3aca0dcc5d30d9a 0x38122c4c47b0b06 0x164c338867903f6 0x6c432481b90b12) (w 0x10c06d8587022a 0x14042e9804d0d9a 0x7240ac82fa8363 0x1e7c0fa81ff0536))) (q (q (w 0x246c2968e050482 0x6c41ac804708ea 0x174c50d80231b62 0x2eec02685010d9a) (w 0x6c602685010d9a 0xbec0e480d91ca1 0x11410e87290606 0x26f417f41b98082)) (q (w 0x19ec10e81b90b06 0x8ec2e986cd16de 0x76c74b850e8b07 0x381401489ba8b0f) (w 0x253a2c1c5830b0e 0x1b345b785898c4a 0xdfc4a74625809a 0x1a6c2c180d90c4a))))))))) (q (q (q (q (q (q (q (q (w 0x1b342e98a1b0046 0x160e28081b1009a 0x235c460839f1411 0xc1448f890f11fe) (w 0xd430880d91d4e 0x7240b181ff1c0a 0x310c6978b6f085e 0x286c0118db10b06)) (q (w 0x10402686cd0ba6 0x160e28081b10476 0x160c16e81890399 0x286c01181b10476) (w 0x13428086cd0ba6 0x19e412b81b88363 0x174c366869b0af6 0x15ec34d45838476))) (q (q (w 0x8c2c18c430cf2 0x15142a480470476 0x36c42e98a1b0362 0x160e280804d0d9a) (w 0x7342bd82210cf1 0x8ec2c182dd0d46 0x6c42a28549008e 0x1b342e98a1b0046)) (q (w 0x19220d8c501009a 0xbea2bdc0430c0a 0x160e12381ef03f2 0x13436684ef0d35) (w 0x219c47746258a02 0x1a8e47888f911e6 0x30bc3a6c623129d 0x1b340cd804708ea)))) (q (q (q (w 0x219e280804d0362 0x189443382e90d39 0x6c4280804d0d9a 0x334c0ff8e8e8c4b) (w 0x19cc5588ee30c22 0xf7a217c24f085e 0x246c6698e0500fe 0x11c23a879f0c46)) (q (w 0x6c42c1842f0af6 0x1b343128a11049e 0x184203fc04d0a02 0x21ec0fa8e051d4e) (w 0x30bc23d8ab10602 0x27ac32443df849e 0x10c06d83df085f 0x1894406807f06b2))) (q (q (w 0x6c4280804d0d9a 0x15142a4804680ff 0x19dc01487c487bf 0x27423a82951236) (w 0x2cb40cd8583008e 0x189602686cd04a6 0x6ca3cfcb6d06fd 0x270c02381b38796)) (q (w 0x246c277858c90cf 0xc2c15089d490f7 0x23fc46b88c1115a 0x1894477c91f121e) (w 0x13428081b107be 0x2e8404e88028c4b 0x37844778253165a 0x196c2bd887b1c0a))))) (q (q (q (q (w 0xf7c03f86cd0c4a 0x189602685010362 0xc0467885050365 0x219c14d8803828a) (w 0x2cb4129879f19a6 0x219e23a819b0d9a 0x7e401781ef1005 0x11d44338677048e)) (q (w 0x94c596819b008e 0x143a123c04d0d9a 0x200e06d8eb31dda 0xf7c03f824711dd) (w 0x91e02685010362 0x27b428b832b123d 0x2cb40cd804708a6 0x1fc123865b0d9a))) (q (q (w 0x13428081b107be 0x38146368e0e8657 0x10c08a864919e2 0x196c32b832b06b2) (w 0xf7c03f8625048e 0x2e82123c04d0a02 0xb1c148804902aa 0x348a024c04d165a)) (q (w 0x19dc18f8e051386 0x160c5ab8cc50606 0x16ca195c0db049e 0x14ac2968e0502e2) (w 0x1b34195811519e2 0x18960ff85b28657 0x19dc295852d1c0a 0xcac1ac858310f6)))) (q (q (q (w 0x3a4a195c24f0d9a 0x36c40183010a5a 0x19940238ab1049e 0x1fc195847b08ea) (w 0x6c4123804907be 0xcae02685010d9a 0x16ca217c043085d 0x14ac2968ab1082a)) (q (w 0x196c217835910f6 0x91c12780490656 0x13436683df00fe 0x2b644a740498a02) (w 0x1fc1a488ee80ff 0xc0a0d8c0490362 0x6c2123c295156e 0x12602485010b12))) (q (q (w 0x2d5c17d80d91d25 0xbc31241b1849e 0xa421485108657 0x253a217cab105e6) (w 0x126280804913d6 0x11c23a879f0ce1 0x6ca2c1c3df0c0a 0x19c412186110816)) (q (w 0x4f402384750cf2 0x27e41ef8583013e 0x4f602686cd105a 0x1a041ef8b951b89) (w 0x6ce7688f010cfe 0xf2c0a089b50069 0x2acc01d8e050b26 0x253a0a0c4750d9a)))))) (q (q (q (q (q (w 0x134024813d0366 0x1d34023413d8a02 0xf44280813d0af6 0x38142c9413d8a02) (w 0x151433c824306ee 0x188c3cf814108ea 0x11c1ef8475129e 0x1b3409e833d0676)) (q (w 0x1d6c0248501009a 0x12744a74049809a 0x22dc0ad80d90536 0xb4c146819b0f8a) (w 0x3784303413d84a6 0x55c196858f02b6 0x36475e87c5029e 0x11c404e83d9052a))) (q (q (w 0x4f40cd80470a8a 0x4f6275886f04a6 0x77c18186471c1d 0x253c020804504a6) (w 0x4f60268049027a 0x2dc402684eb0bc9 0x36d20a0c13d0092 0x286c1738b770b16)) (q (w 0x6ce27585d7003e 0x29cc2ff843d0b01 0x1d3c3a889a316ea 0xfc29a83a10a4a) (w 0x17ec1858ccd0f36 0x23fc46088950fda 0x24b441b887912a2 0x247c1e78563033a)))) (q (q (q (w 0x134024814111ae 0x4f609e8b71027a 0x23fc46088551159 0x1b7c30a85f912a2) (w 0x383c207867d1686 0x7842a881608283 0x50433e828708ca 0x11c1298e0f081e)) (q (w 0x21bc4a7834b0692 0x4f4026804909d6 0xd6402281b28283 0x13ac00f82e712e6) (w 0xa1e12b826a8367 0x230444a830b0ee1 0x247c49688ff11ae 0x50409e832f0693))) (q (q (w 0xddc0d98b7086ef 0x134024813d0282 0x1242758a66827b 0x38820a0c13d009a) (w 0x9c40588cf10a8a 0x14ac23b814f177e 0xa3414781b11562 0x13ac16386a1049e)) (q (w 0x163a0d9c04d0092 0x53c28189dd0162 0x10bc136830104de 0x103c148846503c2) (w 0x1514163824f177a 0x385c238894f009a 0x124275819b0366 0x2b62058c13d009a))))) (q (q (q (q (w 0x23fc45687cf0c2a 0x3b4c2fc894912a2 0x6c4558894f11ae 0x5060588141027a) (w 0x167470481e11de1 0x348c6218b428337 0x184a0d8c52b081a 0x1340cd81b10656)) (q (w 0x4f40588141129e 0x2c43668a708163 0x2c6026804909d6 0x13ac5568c9716e1) (w 0x2c402686d10092 0x50610982fa827b 0x5440a180ef0601 0x25d45f4838d04de))) (q (q (w 0x93c4e8831705b2 0x1242758aad027a 0x4f602680b10da2 0x1744522854510d5) (w 0x124058813d180a 0x126026875b009a 0x1242a1879106c1 0x241a024c94f009a)) (q (w 0x3a7c17d830303f2 0x113c1fe40b184ae 0x66e3f68880827b 0x246424a806d111d) (w 0xfa44be88090f2e 0x2f944f686a30a2e 0x36f431b8453089a 0x151c35a861506a2)))) (q (q (q (w 0x6ce1a780468363 0x2bc43f38b071151 0x2c9c2d9816302e6 0x145c295852d1c0a) (w 0x11345f289ed0d46 0x6c46de863708a6 0xd446718967116a 0x1b0c35a86151a02)) (q (w 0x134024854706c2 0x1242a383611032 0x31c1ff41b1809a 0x1834296803b028a) (w 0x11c431b858d0b2a 0x1a6c34f85d11b7a 0x271c67181b109d6 0x34041a886c30d6a))) (q (q (w 0x124026854706c2 0x16f422b85be8093 0x114c22785ba809b 0x6c61e389c8818f) (w 0x7e62df87290b75 0x23da148cb7f1215 0x55c6aa42b38566 0x356a195c5c31c9e)) (q (w 0x65e2de819702ae 0x393c1b0c635008d 0x2b621c6c3c706ef 0x1241b0c60506c2) (w 0xbec21b876687a3 0x76c59780d90a16 0x1a0c19586450b0e 0x183402482570756))))))) (q (q (q (q (q (q (w 0xcae1e3848507a2 0x16fc2dd82210c89 0xbec1338e508757 0x2cbc2c381db01b2) (w 0x95c34181970c8a 0xf4419585cb0d3a 0xe32133c6d90092 0xf7e4a780490c0a)) (q (w 0x65c2818d2d0c89 0x172c6ec82570d06 0x124133841b07be 0x2b62133c0490b36) (w 0x312448543df8c66 0xf7e1ef894e87d3 0x1d52133c04904ce 0x84224ec94f0836))) (q (q (w 0x12342bb4211845e 0x99e02482670a03 0x99c5b0831917f5 0xb8c0e64503929e) (w 0x2c3418c83e702ea 0x161c17d850b062e 0x191410b8b2f043a 0x172c1d581970b72)) (q (w 0x1a041e8860d0656 0x99e13380490a06 0x99a195c59b0091 0x99e024832b07be) (w 0x99c024841b1bb1 0x124133849d129e 0x14342f18ad884cf 0x12340248dd90836)))) (q (q (q (w 0x24f4148894a8757 0x99c1d5894e8523 0x1374589809a8757 0x10c1e284c10992) (w 0xcac133848d0756 0x97c5df42678092 0x27c0a6812484bf 0x2e0c12f82df013f)) (q (w 0x3fc5d64125865a 0x16fc1e381250062 0xbf4181815102ae 0x11c30f80db198a) (w 0x171412b862b032e 0xde453b41258092 0xbf44fc869d05ca 0x95c315804701b6))) (q (q (w 0x1242e281250d9e 0x494314807e824b 0x140413380490b36 0x844456407f8092) (w 0x254447f88c111ae 0x5944e385bc824b 0x107c4d8414d83f2 0x27240bb81248423)) (q (w 0x13c41a441258b7e 0x10345588125078e 0x1b64024869b091a 0xa42fa4125860a) (w 0x78418081251b16 0xcf470b8257065e 0x253c024814d01b6 0x1240a6833d0422))))) (q (q (q (q (w 0x357a092c07f04ae 0x8440238b030aa2 0x84612b8049083e 0x7f40ba842f1de1) (w 0xc0443985b702c2 0x844246838d01b6 0x173412b807f03c2 0x253c02481250b96)) (q (w 0xcf419d8046824b 0xcac03f812502eb 0x103c3198b42824b 0x124108c94f03fb) (w 0x24fc5f64125824a 0x230446b82a10a36 0xc1448f894311fe 0x6342fc8301067a))) (q (q (w 0x17c406c814d1c2e 0x78456d81fd0b7a 0x171403f89eb0c3e 0x1fe12b81250092) (w 0x2eb4092c0310fe9 0x1fc4a7425f8fee 0x110203fc0490b36 0x254447f88ad0bf6)) (q (w 0x95c4db804884cf 0x120404080ca85cb 0x6c4012834909de 0x45408f832f0092) (w 0x6c653283488103 0x2040d882671181 0x53408a811f065e 0x3b4c55841b18092)))) (q (q (q (w 0xc0418281b1085e 0x5341a5833d01b6 0x78412b82e5091a 0x6c6024807f06c2) (w 0x584217831d1d99 0xc0443985b70102 0x78412b80db067a 0x12342e583611c2e)) (q (w 0x12403f81b10aee 0x15dc24683c706ee 0x253c02481b10b96 0x1a6c27583c68103) (w 0x76430585f08363 0x1c8c24681b083b3 0x171430f8c3f03b2 0x20403f894f0d9a))) (q (q (w 0x1fe02482110092 0x1fa040cde11c09 0xa1a03fc0491be6 0x77c2fb85090376) (w 0x253a0d8cd5f0c6a 0x6ee06d81231796 0x88c2e583c70979 0x11c0ed8303029a)) (q (w 0x846148891883b3 0x99e22a84590b75 0x1240d881fd008d 0x7620d8c94f00fe) (w 0x123434080490a8a 0x7f42b041d98a0e 0x253c0d8848d03b2 0x1fc0dd807f0092)))))) (q (q (q (q (q (w 0x99c31580468363 0x12403f81b10b8a 0x1246f9807f0376 0x6c6014867480ff) (w 0x151c3618a8d0365 0x6ee03f8d010092 0x1baa0ecc42d0905 0x13cc5cc42679aee)) (q (w 0x302c0a480ca850f 0x1fdc18040cb81b2 0x1a5c06442918a22 0x36460580cb0292) (w 0x95c0dd82870522 0x940ab80c7151a 0x284026818d0412 0x1fc31d85bb078a))) (q (q (w 0x32602380490b36 0x32e06c82f31d1d 0x1aac40487830421 0xc0428b830517ca) (w 0x95c06480cb0a22 0x55c0a781fd018e 0x8241d786bf009a 0x166c03f863b0b76)) (q (w 0x1360dd80470092 0x1baa064c34f1441 0x52406880ef04de 0x32e01280d905e6) (w 0x1aaa077c02504cd 0x10dc28b83e912c6 0x27f4224844f060a 0x5440b885c30602)))) (q (q (q (w 0x166c5df8163029e 0x7f403f863b04ae 0x15540a4418d8092 0x7f40c689188413) (w 0x3bc10480d10092 0x183424680a10196 0x1a4c34a868317ca 0x18ec54681fd0d7e)) (q (w 0x166c12b8047122a 0x1342e685cb004a 0x6ec03f80490192 0x36f431e8196809b) (w 0x32e2cd8257008e 0x122077c2df0f11 0x1fc02685570196 0xf1c31e84bc8197))) (q (q (w 0x6bc47d418d808e 0x32c2e5818c832f 0x12402685530aae 0x2c8c6fc404d80fe) (w 0x124362833f19c6 0x1a5435b40cb80fe 0x6645e880530b7a 0x32c026834d0b36)) (q (w 0x2a52026c07f0092 0x1fc02686c11cda 0x32e5ba8eb4809b 0x24645f284970f32) (w 0x3bc16f827100be 0x55c18f8b83013e 0xc0c246825f02a2 0x185412b89b705fa))))) (q (q (q (q (w 0x1afc6748d010d82 0xd4406d89d719c6 0x1fc02680430ab2 0x18cc0de404d8092) (w 0x1b142ac8d9480ff 0x2340168adc835f 0xb61da817d054e 0x6ee1a182cd18a5)) (q (w 0x1b147508bef008d 0x29d459e4209835e 0x234459588bb0fa2 0x8465f288a9128a) (w 0x304a133c5dd1462 0x8e435c838b01ee 0xb8c3628345122e 0x1adc5af8e6a81ef))) (q (q (w 0x2df41a182cd0aa6 0x2d3a143c1af0d8a 0xa4625684ab1ade 0xa44153c60d0075) (w 0x155c3eb42918916 0x842166c795008e 0x340435b80f70c2a 0x954104802b068a)) (q (w 0xb34245868304a2 0x214a108c6c5035e 0x155c166c6b508a6 0x1a0c12b8211008e) (w 0x8460d786c50916 0x151c68083731aa1 0x842172c52909c2 0x3ec14842118b3a)))) (q (q (q (w 0xf3413384e5112e 0x842a98615042e 0xd1407b86b90d6e 0xac3628287008e) (w 0x8441728209035e 0x155c67182cc81ef 0x6bc362848b01ee 0x3ee2ab8a8c81ef)) (q (w 0x6bc07b8d93008e 0x139461040f78d8a 0x65e29c8196835f 0xec1ff81d90949) (w 0x18340cb84e5112e 0x65e1e6848b0042 0x6e46c6803b1a49 0x2ac20dcc2170446))) (q (q (w 0x14240dc8af91e12 0x239c33682fb0606 0x19fc0cb8023090a 0x183407b86b90aa6) (w 0x65c0d78223043a 0x88c35c855301ee 0x6e66c682fe832f 0x122c341825711cd)) (q (w 0xa9c2554197832e 0xffa0ecc69b0916 0x1294297848317e6 0x122c2ee860d0076) (w 0x1a7c060869b19ea 0x154c0cb84e903b2 0x239a060c2230d72 0x30606086b7069e)))))))) (q (q (q (q (q (q (w 0x14a45d285471bbd 0x2edc47341978916 0xd5a060c1970182 0x65e4e286b70ab2) (w 0x76613f8a6d1905 0x306060888911cd 0x22aa104ca551875 0x5541014211805a)) (q (w 0x3bfa111c60d0496 0x89c505426785ba 0x1bcc4688365010a 0x25f4404880f0c1e) (w 0x23ec45d830b0336 0x66e2748cf4810b 0x1a0c1118267010a 0xbcc17c8be50c1a))) (q (q (w 0x2b44473834d05ee 0x114c28685150a2e 0x3a8435c86b5065e 0x122c06080450aae) (w 0x25f4458408581ee 0x236c01688828183 0x239446f88c31136 0x10cc25284e90447)) (q (w 0x8543c2860b15a2 0x3dc24581970436 0x188435b82091d42 0x21452d854716a6) (w 0x20640428a5b0f02 0x4cc04681d8832f 0x174c2f689b88413 0x296c2ac8547032e)))) (q (q (q (w 0x2147508b530c42 0xa1e4888084832f 0x383c143819710bd 0x37e2148c0850916) (w 0x344442942a786aa 0x1ad4085869d050a 0xa163f78355054e 0xa1435c8d491c25)) (q (w 0x122c04282910fde 0xa9e6a48046850b 0x1fbc14289d7069a 0x1292142c0850522) (w 0x10cc5c981531b12 0x167471886830f56 0x373c45841538916 0x54a148c8090c1e))) (q (q (w 0x26b40b282150046 0x3dc2ac8357050a 0xa140d780850d66 0x11a0a9c2850336) (w 0x54c35b82cd8c72 0x54e04285570ab2 0x238a172ca591161 0x2dd447488db1792)) (q (w 0x22c2172c2e50ede 0xcae404860f1b82 0xcb647485fb0181 0x89c10181630656) (w 0x145c46c832505ca 0x143c75185e30bd6 0x138414b811b0a2a 0x18e434d869d06ae))))) (q (q (q (q (w 0x1ae435a810b065e 0x3dc245828702a6 0xa140d78197010a 0x65e5b4857282a7) (w 0x4cc1da84690976 0xb962458e0e850f 0x265c0854349810a 0x54c3f782d10d3a)) (q (w 0x21604282850692 0x220a0a9c4e514cd 0x239446188db050e 0x2c7a142ccb311be) (w 0x1394533889b02fa 0x361c4bf4287811a 0x1a40308ac90b42 0xcac5cf87a30de6))) (q (q (w 0xcae404880f0522 0x12a4585805f15fd 0x119c19580c10a2e 0x4cc14388b10616) (w 0x239446188830546 0x208441d885111be 0x2134659828509ca 0x3dc46c848b11d2)) (q (w 0x154c29c86c10d86 0x145c4ed4285810a 0xec35042879652 0x6ac27482df12be) (w 0x122c6d9807905be 0xed414341ab89d2 0x237c47288e911b6 0x13a429c848b0f4e)))) (q (q (q (w 0x179442f428791ce 0x6ac2748cb3050e 0x1b043618553050a 0x5943b04285810a) (w 0x3a8a143c9ad06ae 0xb74143811b0252 0x22c2094c10b0916 0x237c46188830412)) (q (w 0xcbc14382970657 0xc2c4028882850f 0xd2640786f31162 0x46c28785170182) (w 0x122c1978129050e 0x236a094c84d0216 0x185446f88e5158a 0x213411181290d7e))) (q (q (w 0x23a4011828501ee 0x1b0c47180850d82 0x4a607b88d9010a 0x120c111c9ad1a91) (w 0x21d4211850d0a5e 0x3dc245802111ce 0x42c04286c10d86 0x1c4a143c4e5050a)) (q (w 0xd862458ea315a2 0x1dd44298e1d1951 0x1c3405643738916 0x220c04681330b42) (w 0x541c988df1186 0xf34241889707fa 0xcbc35f83731a92 0x54c1b080330656)))))) (q (q (w 0x1a8414b884d050e 0xa14085812909ca 0x32cc04286c30d82 0x3dc46c80850d86) (w 0x9fc3ac8ac0802b 0x20ec47288c31136 0x1afc19788e91042 0xba412886830bd2)) (w 0x94c6a1052e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,163423802254450952530827460612),(3,479136183784248837468421668702466146140181),(4,25692219556204164505796614),(5,2256099855298882340245098690839372538149239665133755695110),(10,5172631012592055343116341900394648),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(19,1117025214377279707),(20,15906611389),(21,1148554808472903833),(22,3800421132487614603289),(26,13691617436),(28,14942214005766452543494),(29,129758010237125),(30,7859128224800700661913),(31,11363577188362450542617),(35,13825851550),(36,136904634491092),(37,1477307135977652241),(38,136903896236219),(39,12987016787982040137807),(40,1013430327111753928),(41,1148520721666203814),(42,66524815990820),(43,124259244089522),(44,8892389113699948421276),(46,15975263202939601338387),(51,1914091971288031279),(53,1144050660432199899),(55,1148554810351853737),(56,10182836931263069331474),(57,10182981046451145187346),(63,72544220187048167406690508),(64,8302030249097631875259),(66,9445881520548904394965),(67,8486488679886291034311),(69,102765631471777042886525013),(79,37222887106806027376207464398301905048),(83,1071986469458690215),(88,4827755765673068673124304206250150),(95,67103463608385388982788270),(96,14020363264513245151297),(99,1044962122311262411),(100,1148544913472184495),(101,128457223825175201926987884),(113,193137990638882247014325854214),(114,96717496956335008839499805),(117,1387144423049437220),(119,1121523314298626201),(121,77077913389546309835964623),(123,1148554808875720897),(125,1153061707843330255),(133,1049465171914481850),(139,544997683829055541),(146,112712828297396),(148,7040620500808465939709938116602243687895781980925031194362423859638444054),(150,10330469444392132485142),(154,986405429872664729),(155,10625756950164884652056),(156,42539839677054165849569870919394263196),(158,70125667467950870230540484),(160,7010609527555859292335),(162,864779649745649816),(163,1008894837821505688),(164,1008911880453079196),(165,1008911880453079192),(166,8560329705973794463902),(169,1121513418693976233),(174,9150639008438073852072),(178,113262516822174),(180,589330491430671611160809824443),(181,1315079681447624741),(186,113262651236539),(189,584375104274696800442441564315),(192,1324087980348211239),(193,1324114368627277863),(194,7859218298442515480729),(195,153941828894725),(198,9408879926767364145310),(201,229254349103172),(203,1544788004810915872),(205,1153058408100077721),(207,1153061708312879291),(208,693263348474096233524249149460),(209,693263348769253145902856716308),(210,1661872247864344584),(211,188022327468054),(212,66526628192324),(213,1121516718034165913),(214,1071984270166999209),(215,1153058408100339881),(216,72846562326917117067632816),(217,1148531167496462494),(218,421967250374600799583454864568467130023940),(219,1153058409375244441),(220,57430876324719854921908373),(221,1148554807130644630),(222,72544330885527008173482188),(224,101716705083529),(226,6789217067426035056776),(236,19647332217234683332919318),(238,129206442090654),(243,34155954681119577668190214),(244,195730117361700),(249,71939757254704160971374748),(252,8560329705973794521246),(254,1058472920723611835),(259,67103500542409780936261790),(260,240186664156296375064135639065),(264,594261997873940937483131215897),(273,77077691956549384110817462),(276,1071983720074371111),(280,1148550411902787771),(281,103366958043226976517808153),(282,71334150498142738969821340),(291,529895767690480992709749555352),(292,1080961229026328744),(293,1080969475564880040),(301,13577312605488510672943),(303,38884462686171581210291398041903988890),(306,8634062631925674623125),(307,1121499123700572329),(309,846779546229661850),(316,1058472920119468213),(322,631424684154321647898795131062),(324,8560262141533687939208),(328,14057256752657778278420),(333,1067458677488124060),(336,810740296265965623),(339,9408897943913578741918),(345,554657590975191559220115447872),(348,529536189515128430142486870003925446164486),(357,529896674495535178072458576030),(358,1148549312391266462),(359,529895767616694016414844240030),(370,129207314849979),(378,8634112172071532306526),(387,96725429056287803458363437),(388,8458064414020683719204644927356932),(392,136905372475561),(394,8117526774615044030617),(401,67706967192911531851628696),(402,105565801365684),(403,14228742341),(404,77078171666487937311948983),(406,14020606462196489879617),(410,14351918195407746891782),(411,9408708772937214533798),(416,869295345343127705),(420,115157047317820351164457022),(433,15089787958356128956422),(440,136901815607465),(441,326710787677128366062568413911367720272024),(442,1153061707239137467),(447,132507057873052),(455,9408924974309650948283),(456,1062252293666034688023736123459),(459,1531274456545730627),(465,11953868503918762827842),(467,67103500542409780936302778),(470,12483567771),(472,1540278906216013846),(473,12101501009351378804744),(478,8121098276),(481,13135522968099845677088),(491,8191327264457946112150),(492,855786745819775126),(494,126457461932231),(498,29017724903431166723489798),(502,8781708649257691111597),(503,1058443780376805540),(505,6863004044820049281179),(507,77380661281220939132428446),(508,3456780219553411529656235283804788206629683204),(509,56217854805443375222063132),(516,970579147049783329211019296774),(522,855787295844221093),(524,186922681638989),(525,1080994217731006676),(528,23891517517),(529,131956429430987),(530,67103500542408131735937196),(537,15906439365),(542,1657386792527847503),(547,9408830389920309264538),(559,1148521271623344298),(561,70125113998057619821199513),(562,129758144315579),(565,12396644407632502292552),(566,15053047611840715653192),(575,1008921229322191048),(577,1080987069898670284),(579,1080987069898653896),(584,69521425973122233628549320),(588,1531274456545697812),(589,1657386792661819437),(592,792354169325761263673450889248),(605,12617996332615760011289),(606,130857387475119),(607,193137990638882247014594314246),(611,3473529),(621,67103316034430050258829470),(635,18776927656597554358921924727409786884),(652,1148538315932745878),(654,69521499755592179791642744),(671,8117553797862075695257),(672,837768496938950713),(677,1153061707440644286),(686,1153061708111864023),(691,66527701671977),(692,544982288518520857),(696,2157837538750464552444964120602783940725047704969470328836),(699,15503868091),(700,207265190346812),(702,255041944849009795357267329028),(703,8670987630975558926500),(715,864791194214801465),(723,122607761555607),(730,3481929),(740,574473699359187614264108548232),(748,71032693937112161205977247),(751,71637046152936537535758494),(752,959372836052836505),(754,1121515067961319577),(755,586854611093760847591622697115),(761,544758907139085350017688649883),(766,1657386792662081613),(767,195720653479981),(770,1058466321707524255),(772,1148550412104114351),(774,16108069098),(775,3449141),(781,33854018477700042127966214),(789,132506722295983),(799,11437526295343385714710),(800,112161730027669),(814,58337681405931763935813792),(819,1148531167630713006),(821,140203504656559),(822,67405768890801585246396594),(823,140201558548671),(838,7010609527555859275949),(839,206716306726967),(844,7785453843444349042846),(850,1032471312351318007676605169670),(855,9408902456311715422415),(862,1148550411030372527),(874,3456780219553411529659257967401301192109768708),(875,7121271971001933267080),(878,1751936540138848260),(880,1769950938648330244),(881,1541621601013594069809542570573828),(882,1787965337157812228),(883,14794631044877875544068),(884,72844901930781155104465056),(886,1148554810352296126),(887,188026622558295),(888,13023910282176974364720),(889,3547457),(890,1148520721666203798),(893,3252489),(894,14315015698961427202052),(895,65289410679062857581273236),(896,14610163604140780027908),(897,1947304454500553425822304321011718),(898,12986944727638753157151),(899,25235013880),(900,1582216129875072045039775274549252),(901,14610172612439680614406),(903,3186983),(904,869297544769216676),(906,3219749),(907,3252501),(911,3449113),(914,3219787),(916,131405465313438),(918,3219805),(919,188182603630526434778317717508),(920,3350823),(922,3252519),(924,66526158168089),(925,195729177395268),(926,72845197051658138817970329),(927,1148547112294277307),(928,14631051419),(929,23892107377),(930,8302012232498152718487),(931,77077802650524625250238646),(933,9408897943914786971846),(937,3547445),(938,1062978720179642575),(940,3449143),(942,1153061707239186583),(943,33551454981403058062360582),(945,574473699433001615455581446280),(946,23576378015458226969116678),(953,96717644530287597978984473),(954,1080995317913796767),(955,8855513644349823500479),(956,3252549),(957,1148547112294113439),(958,986405429537317021),(963,3514697),(967,9445881516149247008926),(970,1153061708111552687),(971,3449173),(977,3449175),(978,188573156950054),(980,67103463608383188617068695),(981,71939757254721205549359317),(982,237712598167494355054963589124),(983,72846082535912671397879968),(984,842274297670394025),(985,11437373169106824773657),(986,5679629350844683305944946932383764),(991,3514721),(992,614090803816416128959495078054),(995,28254445676),(996,13577312604387119996969),(1001,3449191),(1002,8855513644349823475886),(1003,1153061708111790287),(1004,1153061708111732943),(1005,3187055),(1006,70428120337833205308014750),(1007,972894631594852509),(1012,8707921669111542030494),(1013,65289410679062857581273238),(1014,810731500172943415),(1015,1153061708111470767),(1023,981884784526155799),(1024,819747501359243321),(1026,96717644530288698296016921),(1027,128656686538949),(1030,1153058409375260853),(1032,123156108107928),(1033,3121273),(1034,77380144655278989020307616),(1035,8191327264458147094681),(1037,66526158290964),(1038,8560118008751278293128),(1039,8121057316),(1041,206716306726965),(1042,9408924972110828871846),(1043,8265141264549907415237),(1044,72543814318142300389785809),(1047,1481740908562669641),(1049,68010047216050380687458440),(1050,1153061707239137463),(1052,77378373745328265700458671),(1054,9408897943914652590254),(1055,77077876473536315720687775),(1060,871582331840169734053431066689),(1061,123159933780061),(1062,16107651181),(1063,1148547112294269115),(1065,8191340772507713487006),(1067,7084410014100092207255),(1068,188186231035228624215315972100),(1069,102266662354981),(1070,8634076146023964197018),(1071,8855473085561676660904),(1072,132507124981933),(1073,579423041849193380587272323224),(1076,193529079644177),(1078,188186231035228620367495036932),(1079,1121515067961434281),(1083,8560329682882372378760),(1086,9445881516147971907742),(1087,9445854494552153727129),(1090,9372067512210538848468),(1091,139654620610628),(1092,9445881504054619103406),(1099,594281344819634416248291901576),(1102,871577494365679528658703392833),(1103,569519521534910338388012220568),(1104,18777313064473914675658036467709558788),(1106,131957301944492),(1113,70725038481830168810995740),(1122,5679654112668595246347858836127764),(1124,62128581681225),(1152,869298094323605652),(1153,12986944724889504055327),(1160,129207314849973),(1166,9150666053127594803268),(1194,7896039730096213573783),(1195,864791196093849657),(1196,58035376137026914900451385),(1197,1116998272918429749),(1198,7859141737249454194841),(1200,828761849185247380),(1202,14462598659850004201478),(1203,1148554809278423255),(1204,2089281327771555914135819929124868),(1205,8523409194030192017609),(1206,869299194237984922),(1207,9408897944465281007823),(1208,77380144848943669944123561),(1212,3383607),(1213,1062978719843958949),(1214,1711427238203236405),(1216,14499483139698522718212),(1218,15033917536),(1219,767591135233550533251700285477),(1220,3800452668132514504777),(1221,1153061708514443471),(1222,8781708649255677542556),(1223,1531274456545533971),(1224,229254349103124),(1225,129208120131762),(1226,51509674140279809521464314950674677764),(1227,140202699612334),(1228,1148548761762848943),(1230,11437445230550160171049),(1231,140203504918715),(1232,11437373172956122243097),(1233,3481957),(1234,918837140468899988),(1235,7121289991998116454554),(1236,544759813722670512407171031194),(1237,1148548761293119647),(1239,3481959),(1241,13909331456075047043101),(1243,15503868082),(1244,633898146676441619514552549552),(1247,8855504628902889095322),(1248,1148531167496429742),(1250,1148554810352320734),(1251,131404995747998),(1253,11806425149670295011373),(1254,1148549312122773662),(1255,1121518367436087446),(1257,77380661380308926490812592),(1259,1153061707037761695),(1260,1013430327178879126),(1262,1121496924677259414),(1263,544968544019193876),(1264,88255385108873683681992741),(1265,1612349146651091017),(1266,1121528813937238197),(1267,1612476689999913039),(1268,3456755714736341621603019487393064056269176836),(1271,11073953860),(1272,128657894572125),(1273,34156213174254880730775625),(1274,544992184458739750),(1275,8191322759759008489673),(1277,1053947878135767097),(1279,3023129),(1280,4464621033075992174633),(1281,633902377990628777708062752974),(1282,3088743),(1283,66527836299334),(1286,1121523865061073065),(1287,3416405),(1289,1013430327111753926),(1291,77380144830941916288123055),(1295,102265051635863),(1296,1148544913472209071),(1297,544986138151419924),(1298,1013431976647631002),(1299,544968544019193892),(1300,14832795845),(1301,986406529182982294),(1302,1148524020133961878),(1303,1148524020402397338),(1305,9187550532427431878822),(1306,22817710085),(1307,1153058408234655928),(1308,71032693923596414051778719),(1309,1121523864994226360),(1310,3416445),(1311,544994932902240297),(1312,1153061708514517182),(1315,3383639),(1317,1058466323385409690),(1318,3481897),(1319,1121500773102297238),(1320,999920078253891738),(1321,544996034964029478),(1323,1148554809747972280),(1325,1148554810352296158),(1326,77077212323188518793044119),(1328,23891681316),(1331,1121515067961417897),(1332,3456780219553411529659257967432839583640895492),(1333,130857387573446),(1335,130857723322570),(1337,3514649),(1338,3416421),(1340,1540287703718486089),(1341,3416373),(1342,544987237797265430),(1344,139652205445189),(1345,1053965468308086817),(1346,1153058409979633880),(1347,1153061708312797359),(1348,8302025742199402627220),(1349,9408839380075791401135),(1350,1153061707843354831),(1351,4543787174429467893747834472808596),(1352,1148547111421698206),(1353,1148521271623344282),(1355,869297544769233046),(1356,1612349146651091011),(1357,1715904447135522836),(1358,8191340772507713486999),(1360,8121057348),(1361,9408825884121323061434),(1363,93700385060214144412090423),(1364,1153058407294771353),(1367,77077507489113046001451158),(1368,112162871140533),(1370,633902376736029476273035395222),(1371,117658147291287),(1372,8744603467186022228116),(1373,196828621758567),(1375,11363487116369768685587),(1376,69786761946038263904615441868477480964),(1377,11437373174605322559519),(1378,34156213174254881401921609),(1379,11437373169657520111641),(1381,65289853400927223747420313),(1382,1540278906014588953),(1383,968391031027605652),(1384,121510733455532),(1385,1531352529588944981),(1386,71939757254703061325463722),(1387,77077913344507015027425488),(1388,130857655845051),(1391,131407344664779),(1392,23891386441),(1393,918837140670292132),(1394,196828621234214),(1395,14020534418896505897020),(1396,631422266007385875429922848921),(1397,13577312604388260913200),(1398,13577312605488510935113),(1399,8458064415531840993722931731365894),(1402,66527701696548),(1403,855787295844221101),(1404,1153058409375244457),(1405,8302034752696990933178),(1406,140754602025055),(1408,196828621234246),(1410,5030565002197725974164590453653668),(1411,13577312605488510672937),(1412,7896062248094149238953),(1413,1540282755446136857),(1414,112163139592379),(1415,1148550412171329694),(1416,208914793332796),(1418,12986944728738600329241),(1419,29319919527919613718749209),(1420,89464679908407982143356936),(1421,4464548966684787482649),(1422,69521425968616984666505402),(1424,1612349146650828847),(1426,9150639002940381397052),(1428,34155733495852522185236550),(1432,23892697156),(1433,616563660990087993334540337338),(1434,4169401061505434820681),(1435,1153061708313141441),(1436,1153058408234393753),(1437,136902687924377),(1439,77077323030681707787894974),(1440,140754602672239),(1441,130857655943355),(1444,846777897163571369),(1445,1085496716369977517),(1448,886434589628065343306000474197),(1450,1121513418693992617),(1452,1121518367436087494),(1453,8338856165655434264734),(1454,124259512524987),(1455,122609909039255),(1457,8670969634171584471212),(1458,112163139592373),(1459,1540287703248609302),(1460,2892119),(1461,124259512524978),(1465,99136086636484344456749124),(1466,3481969),(1468,1148554809949610209),(1469,1148550412171067550),(1470,1148554809076883639),(1472,15503868087),(1473,1121500773102297254),(1474,195720653742153),(1475,229255758389321),(1476,207265525833801),(1477,1148554809949536449),(1478,1153061708111864030),(1479,66526292525078),(1480,202317723713616),(1483,34155954870292205582065737),(1486,77078171666487937311948992),(1487,3449189),(1488,124258908332215),(1489,77078171666487937311948987),(1491,1071986469458690235),(1492,981904030073552968),(1493,486421748863377449),(1495,1121517267924459668),(1496,1153061707239055519),(1497,1148554810351927471),(1498,77380661380308926557708457),(1499,1153061708514156719),(1500,1603401327533981781),(1501,1153058409979224233),(1502,15772303541),(1503,7822248249102035091608),(1504,1148554810352271576),(1505,12988048112296238112800),(1506,1121514519010992287),(1507,8523251547150365376681),(1509,129205368479898),(1510,1387139475112697881),(1511,1396176911138742319),(1514,117661771563207),(1515,227064117125142),(1516,13209017296739560644646),(1518,104465954169001),(1519,9445881505703886545070),(1520,96718234826095758131191840),(1521,7969898772228406386757),(1522,16108044397),(1523,986401580642582683),(1525,421962763946136531938021967906628434001924),(1527,1148554810351952047),(1528,1148548761561784510),(1529,126458804224199),(1530,1080987070838218952),(1531,1121515067961442473),(1532,8892402627248079315142),(1533,129205368488123),(1534,855784546662473897),(1535,279808000370307792283749187590),(1536,8560262144282467025032),(1537,1148547112495603902),(1539,9408897943913578848430),(1540,60755311598650549368701076),(1544,1076484567702298788),(1546,2292152470062705267505270049783812),(1547,140203907735710),(1548,8560293671679284551816),(1549,17047617645),(1550,77078171666480240596091070),(1551,1693453527530406009),(1553,186923151433805),(1554,186923486978125),(1555,1040435979809628329),(1556,9408924972110560370878),(1557,29319919505400516070268953),(1558,139652204601437),(1559,633898146676441610717519790248),(1560,1153058409979633848),(1561,111225344855148633401073705),(1562,1080992566851936337),(1563,7932955736791659724953),(1564,9187478468235586101401),(1565,1153058409375523029),(1566,1693459025088544889),(1567,1085496718383702214),(1568,128657827389637),(1569,9372022455321329320094),(1570,130857723322541),(1575,8892402627248079429833),(1576,1477290084553793604),(1579,12986944724889437282336),(1580,16040845503),(1581,970574310756137012088499470342),(1582,10330460438842279403528),(1583,119860995301469),(1587,7870486084241975289056704531136516),(1588,98966449619093),(1589,104465954169007),(1592,15772303543),(1593,1531277205324603421),(1594,14647093112288856678418),(1595,616561243064661787781352554648),(1596,128106796474565),(1599,990910129817329860),(1603,13624737989),(1604,96717644530288697490612249),(1605,10920972421984172711944),(1606,9408924972110828609702),(1608,22951944199),(1609,202317723713553),(1612,633898145421887363423929630876),(1613,13135104218557390168172),(1614,69521462848593783112138902),(1615,11363464596172608577555),(1616,1396146674501804054),(1618,100065961246871),(1619,8117526774614708134039),(1620,7969952822025031942296),(1621,1148544913002586302),(1622,869297544567750809),(1624,9408803352927771230359),(1625,1835104),(1626,9187469457737460916377),(1627,7890624882221308542132586534797318),(1630,231454445838377),(1631,36574175493945281862967337),(1632,4464621033075992297528),(1633,1148548761964175519),(1634,855786745484386458),(1635,140202699579566),(1636,59379802472508),(1637,12618036865012607672345),(1639,968391031027835033),(1642,7859182273494592667801),(1644,208913383825453),(1645,7084410014100092207259),(1647,210470662272342588258800156676),(1648,6936804533563641110676),(1650,9187528014428490023111),(1651,1153061708111863998),(1652,1148547113099706558),(1654,554662426678488025538321612936),(1655,132507192090782),(1665,911217564834510601242796285999),(1666,8191322758109136625814),(1668,186922681475101),(1669,102770500966292360578662429),(1671,140203705229375),(1673,8006855319020033523863),(1674,544996034964021289),(1675,140202833617055),(1678,188186231035228624215785734148),(1679,544758000333977082968624529461),(1680,1540282755446136863),(1682,990912328840544404),(1683,117659959255191),(1684,544983388365717526),(1688,1121523315305283753),(1691,77682892866741631346016448),(1693,195728975241289),(1695,1148550412104114359),(1696,1148548761762881719),(1697,1013430327111508121),(1698,7932969249239876427929),(1700,1148547112294277310),(1702,186923486978116),(1707,229264282435652),(1708,140201558532279),(1710,66524212011053),(1714,84628017358724685541613588),(1717,1148547113099509926),(1718,544968543952085028),(1719,1008927823371681944),(1721,103916332368027),(1724,8006846305223574782101),(1728,1697985714460098628),(1731,1540282755446251587),(1733,990912328102305951),(1735,12986944728738130567197),(1736,11437274093764252966950),(1737,1153061707843117231),(1739,1153061706769375391),(1740,77380144799411771832705225),(1742,7859159754946901352601),(1743,102265185853589),(1744,1121517267924459716),(1748,1062978719843868847),(1749,9150539925947602370620),(1752,1153058409979240617),(1754,534854781291855223646099546248),(1755,1693459025222631545),(1756,13909281931323559649305),(1757,66526628192333),(1758,140201558532283),(1761,59380138156105),(1763,8121098308),(1765,124258908299445),(1767,1387144423116546068),(1773,990912328840503455),(1774,486424497642446889),(1777,1144014372990820409),(1780,11073953900),(1783,918837140468826260),(1784,121508854186139),(1790,1148549312391004318),(1791,1153061707239121071),(1792,824258248953856148),(1793,995395035397914781),(1794,123709890977964),(1795,544992183921860649),(1797,8228243272802927886523),(1799,15772303547),(1802,41210124826677110246065858751696650388),(1803,113262516986039),(1804,999919527893991621),(1805,1013430327111753878),(1806,131407344656581),(1807,8117553796212875280533),(1808,7600914343464887795870),(1811,8486466154190297047134),(1812,7527140881267734954138),(1814,71939794188739549450199195),(1816,1071986469458526366),(1817,15503868085),(1818,136355549888709),(1819,9150639008438073851961),(1821,6936804533563976687785),(1822,631420150387336677060953809086),(1824,64685132263725575643144350),(1826,1711499812279124028),(1827,2089303612203420357024252308881412),(1828,8338730057169554972838),(1829,819738703185780789),(1830,1062978719843958959),(1831,1071983718733234334),(1834,13208332675371313324073),(1837,9445881516151193452734),(1838,986400480124199067),(1840,12618626906388083490871),(1841,41210124826677110246101892497390469272),(1842,8338730058269267935401),(1846,1148554810351902895),(1847,8670983145520625238223),(1849,1144019870548959289),(1851,5030592245342030360152408197726389),(1852,990912328102043799),(1853,123159530913885),(1854,846776247694688277),(1855,815249400095285269),(1856,7527140876319328641188),(1857,1531352531200540740),(1858,1013430326977274009),(1859,1013430326977437892),(1860,1013430877136019658),(1862,77077507489113596361244862),(1863,75263454537274166670033052),(1864,1022420481654276244),(1869,66196547842207636906147996),(1872,1153061708514418895),(1873,999919528095088794),(1874,263407902679497342852045049120144949721053499408564228),(1876,1058449279075917978),(1877,103366643761306),(1880,8080633281519486935193),(1881,70730462473201304254800026),(1882,111230030895666736187424876),(1883,911196412949727950257708171366),(1884,8302025743299115630788),(1886,105563922063512),(1887,23891451981),(1890,24025817095),(1891,8892389113150192591044),(1892,71032472495102539003814066),(1893,10330856755609555116052),(1900,1612349146651041871),(1901,53173886739932892382396287346805178400),(1903,1441187619047669777),(1904,8892389109851255054537),(1908,67103463621887390765170847),(1914,8707921652069246017705),(1917,1085497268340744350),(1918,846779546632364196),(1920,71032472495104188405473458),(1921,8892402629446767173845),(1922,8117526774615043907737),(1926,1085496717510688924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c25583930e75 0xcb44048291173e 0x273c041812902a6 0x32cc26786a1052e) (w 0x218c287851711b2 0x273c5998ca5153a 0x3dc2458015099e 0x42c04286c10d86)) (q (w 0x6ac42f4015850a 0x1a8417380850d82 0x54142810b09d2 0x24a4108890c802b) (w 0x4a64a3889111a6 0x249c485802d1151 0x2b2108c88f11a2 0x5c0468aeb13fe))) (q (q (w 0x24244678133045e 0x2234453893b124a 0x20043618be50422 0x383c04286c10252) (w 0x265a094c0150916 0x1f9c3e442118cd6 0x226423485fb197a 0xa1646688c7115e)) (q (w 0xa1e4248b690975 0x3a8c35f82f306e1 0x2b1430a82870a72 0x99c36086c3076a) (w 0x1b045f28927111e 0x544a5893d1216 0x1b0c36088d10252 0x343c0ec4129810a)))) (q (q (q (w 0x2b1404682870c2a 0x223c4938133076a 0x22ec4a5893d1216 0x1b0c46881290fda) (w 0x4a604286c117ca 0x15d4575853d1141 0x1ee43f28c570ae6 0x4a44a2426788d2)) (q (w 0xa1e570800a8253 0x542458e0f0251 0x2f945d588a88253 0xba654d897c8523) (w 0x1294255851700be 0xa4417386a10076 0x18345f284e90916 0x22ec46882990616))) (q (q (w 0x3e425442918356 0xa4207ac14901ea 0x1b0424581291c1e 0x23ea07cc015010a) (w 0x122c07c81299c1e 0x326a07cc01501ee 0x1d6453a8ac10a2e 0x249c04682810eae)) (q (w 0x24f44188845111e 0x234427288a902fa 0x1a0c4a589451002 0x2f94245824f02a6) (w 0x17c28b84a88523 0x2a0c45d8d6512fa 0x29cc405888f124e 0x23442d087cb1346))))) (q (q (q (q (w 0xa5c5f28ca90726 0xa44654803b0d42 0xa46245860d09ca 0xa8445e8ddd1155) (w 0x22a40f388ba8657 0x2344195884510e2 0xa440d585e5128a 0x122c70784e517ca)) (q (w 0x5404286c10d86 0x3dc245812901f2 0xa6454d40f9802a 0x234445d830b12fa) (w 0x2b3c02f8be511f6 0x6ac28b848b1c32 0x133c07b889f0922 0x154c04286c105ca))) (q (q (w 0x2512094c01501f2 0x1aac40487d30b5a 0x494209850d0a2e 0x2fc417d8615060a) (w 0x2f941a781db04ae 0x218c4fb81ab008e 0x20fc1d782e50252 0x3e42a984cf16b2)) (q (w 0x21436080f70916 0x32c41464015802a 0x3e6163824d13ba 0x122c126868302b6) (w 0xabc5d54129802a 0xc2c5f2888f1152 0x63c5af82928523 0x155c2ac86b1008e)))) (q (q (q (w 0x1dd404e828e8527 0x239c6a0834d04a6 0x22ec14882d10526 0x1b0447d80150252) (w 0x2f7204ec0f7010a 0x16bc75b41298d62 0x3504029861502ee 0x1f4c5ba81290216)) (q (w 0x145c4be88091016 0x22ec2ee803b094a 0x13a40d582d30d42 0x122c5f2860d013a) (w 0x1b0c36088fb002a 0x5463880f7010a 0x56c029409d8916 0x19b2094c10b1742))) (q (q (w 0x4a435888e704a6 0x122c350803b094a 0x183400a809d09ca 0x91a04ec0850d82) (w 0x2e84129815f02b6 0x27416988e7069a 0x122c63880150916 0xf3444b409d802a)) (q (w 0x2ccc1a68e8c8253 0x2742a984cf002a 0xe4c1828cc882bf 0x31dc654845f0a2e) (w 0x2e0c10e8be506e6 0x29740238c7117e2 0x2640af89f71ab2 0x154c61c84cf139e)))))) (q (q (q (q (q (w 0x2143608015013a 0x122c5c040158916 0xc2c1744085802a 0xd4406d809e813b) (w 0x122c2bb8014813f 0x6ae31389c482bf 0x30c2123c48b0aed 0x18ec3a342918d82)) (q (w 0xb4e0af88e68527 0x6362ab85590319 0xf1c53542e9802a 0xb9417486310526) (w 0x3dc245808505a6 0xc450f4085802a 0xba654e841310ba 0xa14150809d1161))) (q (q (w 0x145c02f88e911b2 0x1f742fc802501a6 0x3d404d8a330d2a 0xa2c0b2814d1c62) (w 0x264c6748251178a 0x57c17485990c62 0x2d641e2875d0d82 0x259c2a984cf139e)) (q (w 0x5407b848b010a 0x32cc1a4832c810b 0x264c0ac85bc813b 0x122c16985990c62) (w 0x5604280150b96 0x8dc23f81b105fd 0x2b4429784ff03a2 0x3d618589de810b)))) (q (q (q (w 0x11a07bc0db10b9 0xd34129863b1dd2 0x1b6a0afc0c91a82 0x14bc27f81d11c52) (w 0x91c47341b195a2 0x226c51f88b083a3 0xd1436d428591b2 0x18f4510828b8d6a)) (q (w 0x339c33185f08543 0xf1c6b581650432 0x1b6a169c6310b32 0x2b441f682a10cce) (w 0x1ad46748599002a 0x33a41d382ff8c62 0x17c40eb8ea28657 0x16ec0b286630236))) (q (q (w 0xcac07983c71ad6 0x63467486b51c32 0x18c42cc82470916 0x5946b540f383a2) (w 0x25bc674811b078e 0x3cc2948547144a 0x1fe2079c48b03a2 0x2534065c6870196)) (q (w 0x154c5f28ba30c2a 0x746473801501e6 0x27341748dbd17e1 0x28945098119078a) (w 0x75e2a9848b1c36 0x742123c0151745 0x13020e8c0f303ae 0x11c1e284c91a26))))) (q (q (q (q (w 0x122c064815f1356 0x74407986270aa6 0x26ac02341d191ce 0x16642a980c902d2) (w 0x47c2f941698c62 0x14a470d8a250996 0x5a42458e190656 0x744079855319d2)) (q (w 0xba61d38ce883af 0xba2195c37f1889 0x5a43188e191e06 0x7440eb848b0aa6) (w 0x155c6de40f381e6 0x8d40bd82fc82d3 0x347c0b188fb060a 0x22ec14f826301ea))) (q (q (w 0x234434387f314f6 0x1dc147860d129a 0x17c27c8ca7018a 0x122c73b8d25094a) (w 0x5a42a38bf50aa6 0x2d744cb867f002a 0x15b20b4c0151c6a 0x26143fd87bf186a)) (q (w 0x5a428b894d0d0e 0x239c00a85470a72 0x76c6de82fa82d3 0x22a20bdc257008e) (w 0x2514493890b1caa 0x75e092817a83a3 0x9040e781ff0ce9 0x11fc587815d039f)))) (q (q (q (w 0x1bd40eb803503ae 0x329c03b80c50186 0x155c69284a509f2 0x5a407980270ab2) (w 0x154c00a848b1cee 0x75c1d440778a8e 0x2342062c5590aae 0x1a1c3fc89af03a2)) (q (w 0xa541628b5e83af 0x19d411d81d71c42 0x56c317834f0856 0x1a0c4cb83a90866) (w 0x155c24580c5049e 0x5401385530ab2 0x1de03b816901e6 0x155c03b86c90f1d))) (q (q (w 0x544a681690ab2 0xd3c042407791ce 0x239c2a385570c5e 0x540138077132e) (w 0x1ae203bc16901e6 0x280c35a4085869e 0x1dc07980150db6 0xd3c35f40c5808a)) (q (w 0x1dc47381698c5e 0x185475a40c5818a 0x1a1c3fc8b751746 0x1dc06286bd17ca) (w 0x2e8a062c8e7002a 0x143c06d804708a6 0x31424580770a1a 0x1afa174c8e7002a))))))) (q (q (q (q (q (q (w 0x30c0e4432d80ee 0x12943418c6902b6 0x9040b6848b1a4a 0x11c205803502ba) (w 0x2dec6a0832d05ee 0x36c06c80f3004e 0x1dc28680c50a1e 0x54174848b1cee)) (q (w 0xcfc5bd86ba8187 0x36c64380c30d92 0x122c03b850f0a1a 0x30e47382e9018a) (w 0x239a062c6c90d71 0x4646528c171a82 0x30c24884c909a2 0x143428783dd05d2))) (q (q (w 0x30e03b80f30916 0xa1a174c0770d71 0x242c4a5809113ce 0x9fc4a28845124e) (w 0x25e4523804b1366 0x29d45ba85b5135e 0x1fcc3fc87f1054a 0xd345f2868711a2)) (q (w 0x1b6c47d82e9065e 0x30c56881e301e6 0x278c4854287802a 0x1fe44d78945124e) (w 0x279c5e7861a85d3 0x249c45d88d11586 0x3b143f88a4712f2 0x255c34587f9135e)))) (q (q (q (w 0xba44a2804b11f6 0x1a2c3fc85b50c96 0x18b45f3404b92ae 0x94c6a08cc50c5e) (w 0x93c5588af685d3 0x3cc03b82e90096 0x12e079804a865b 0x5cc0e482db0045)) (q (w 0x27d40bb82411c76 0x27ec46883b503a2 0x26bc4a289271216 0xa5c6ce41d18ff2) (w 0x93c0e8868b1b6e 0xcb41a6804b1562 0x2b440798287004e 0x12e00a80c30a5e))) (q (q (w 0x19c2ba8091097d 0x2d9c4f383b5159a 0x249c485894b186a 0x1aac76289850626) (w 0x291c3df88bb128a 0x1fc43fd8a3d135e 0x2f9434387f30ff2 0x3120e8c35d11a2)) (q (w 0x2f9406540c5867e 0xca4143c6150197 0x12c062851703a2 0x5407980770186) (w 0x28b474081d683a3 0x25b417d8ab703e2 0xc640e8824f0bc2 0x2b44079804b067e))))) (q (q (q (q (w 0x12e47380c30a5e 0x114c26484d10f51 0xd343bb89c707ee 0x1b6c5d1883f0d72) (w 0x71a0e8c0150916 0x13242608e63017a 0x7c61a682e883af 0x16bc1d7817703ad)) (q (w 0x16ac1ea41d78b5a 0x19d4197845d1b22 0x75a16dc61517e2 0x17e42cf82db02c6) (w 0x5744be80550482 0x242c45d88fb11a2 0x9c03b848b128a 0x1fcc51e80f3002a))) (q (q (w 0x25e43fc89af0b6a 0x7c44ab868b0fe2 0x145c03b80f303a2 0x239c061804b15a2) (w 0x3141438bf080ab 0x1540258077067e 0x5cc177405591ce 0x227c24f8def04de)) (q (w 0x7440f883a9199e 0x2b4403b80f3002a 0x93c061852f1562 0x2bda025c04b00aa) (w 0x93c558804b067e 0x154061852f15a2 0x544a6404b91ce 0x138c253404b8096)))) (q (q (q (w 0x390414a82f1016a 0x114c70e8729051a 0x1561298d41069a 0x14a42458c87094d) (w 0x185c1d881b4816b 0x223c4f1808d157e 0x17c56180b509c6 0x29ec4d78979148e)) (q (w 0x1fcc3fc87f113be 0x22ec47d88230616 0x21c4493890b1296 0x3cc46889451062) (w 0x143406d805512ae 0x1dc0258529144a 0x3af202ac48b002a 0x14a456b859309c6))) (q (q (w 0x104a05ac6c7144a 0x143405a847b08ea 0x1f5205ac48b0a52 0x2342061cd411516) (w 0x5ec1348ccb18d6 0x34942058dbd008e 0x14a42868425006a 0x289406c80db0916)) (q (w 0x291c447892700ee 0x12c74286870fe2 0x23420dac0f3128a 0x6d418e8ccb0186) (w 0x223c34387f1148e 0x14a42868945124e 0x154742824f0916 0x3cc03b804b016a)))))) (q (q (q (q (q (w 0x544a688e71216 0x239c365837480ab 0x284c025807700aa 0x12c294850d07ba) (w 0x12e03b80f30916 0x23aa02ac2c5051d 0x2d64cb80778cd6 0x156429c8a911c4d)) (q (w 0x12c2ab80f30aa6 0x16842fc8efa8187 0x30c05a804a836b 0x18e45ce40b5802a) (w 0x30e00a80b50096 0x18e406183450d7d 0x91a061c0b50096 0x18dc41e41d1816a))) (q (q (w 0x746061804b03a2 0x5436d80b50d69 0x30c0258dfd03af 0x9be4f188de848f) (w 0x185434387f9135e 0x3cc0e881d711ca 0x28aa143c1d111b6 0xa1c35c811f0792)) (q (w 0x1b6c0eb8637048e 0x2d402580f3002a 0xf2c243874a83af 0x3cc245896f0a5e) (w 0xd1c35f42478096 0x2d40618047050f 0x2392123c24703ae 0x248a16dc0f303a2)))) (q (q (q (w 0x11a45c842e993c6 0xbbe34387f916ea 0xba417789e31251 0x185434387f9135e) (w 0x74412382db11b6 0x25bc6f88a4a848f 0x122c5f88347008e 0x7440eb80c30096)) (q (w 0x213432740c3848e 0x75e47188e908d2 0x122c2878c691a49 0x236c30a81d6848f) (w 0x30c34387f916ea 0x103c5a140c383a2 0xaac65082b883a3 0xd1c36d41d7811a))) (q (q (w 0x12a15ccbf10d6a 0x36f435f42db85ca 0x12c05a86210e7e 0xba64308ea285cb) (w 0x122c103ce19040d 0x12c05a86211e06 0xba2172c0c305ca 0x188417280b50236)) (q (w 0x38b2172c04b0186 0x143c20680d706fe 0xb9435f40d78a1a 0x12c0618621016a) (w 0x14a416d82068187 0x81e05a80c30916 0x236a172ca471995 0x1afc30a88e504de))))) (q (q (q (q (w 0x1fe44d7877b0236 0x81c07980510d0e 0x2d4061804b144a 0x14639f883c8097) (w 0x5402582db11d5 0x2d6586817a8097 0x122c2528d791a49 0xd3c36d86b68187)) (q (w 0x36d2103c01501e7 0x3a6a137c37b0702 0x12c1d280330062 0x155c2ac80b485b7) (w 0x231205ac20705b6 0x29cc36d8ab50b2e 0x68a103c6870ff6 0x22a41de8655011a))) (q (q (w 0x252c493888f11a2 0x11741c1829705aa 0x142417d84370426 0x81c4b68a2d062e) (w 0x1fe43fd8b7514e6 0x34945af805f0d0e 0x155c01883a5028e 0x2f94306834f0ab2)) (q (w 0x122c0258f05049e 0x5ea0d1c0150aa6 0x2d40d182139562 0x2d64cb85590aae) (w 0x68e2ed80210801 0x176a05ac0b511cd 0xb6e1fe83ff003e 0x173c0c8859b0b79)))) (q (q (q (w 0x107420b856c8323 0xd3c0d886b685d3 0x11c05a88e7002a 0x6e205ac5590aae) (w 0x129469284e718d2 0x87402586b30916 0x255a0d8c8e7016a 0x1fcc3448c3d1c82)) (q (w 0x95c0bd8b0d1aae 0x6c41c983a511ce 0x1acc2ac85570aa6 0x239a0d8c0b50096) (w 0x2d435981b11c16 0x93c09c82068363 0x349402f8b5f11ce 0x3ac410b86b30aae))) (q (q (w 0x2d435685590efa 0x6c42a980150096 0x6e6127866c8273 0x1acc09c820791ce) (w 0xfca09cc1b1016a 0x94434181550426 0x85c1038512842f 0x6c409c83a51882)) (q (w 0x1acc2ac85570916 0x155c023804b016a 0x2d600a894d0ab2 0x4e609982a31ac9) (w 0x540618e1d1745 0x143c06c850d0096 0x11a0d8c48b016a 0x2e8c31d80f70192)))))))) (q (q (q (q (q (q (q (w 0x8d2103c0150916 0x252c47d83bd02c6 0x1fcc51e88bb12fa 0x14bc5f2860d0d0e) (w 0x85e0d885170a62 0x5405a86431745 0x115c22682da846b 0x2d427382351746)) (q (w 0x81c10b80150096 0x159c5f54207816a 0x252c46886510bfa 0x392c4c2818710e2) (w 0x1aac45d897d0626 0x28f45ba897914e6 0x1fcc3fc87f10ff6 0x2e8c30a82178d0e))) (q (q (w 0x145c05a801502be 0x6c45f28ad103c6 0x39840878bfe82bf 0x21c44a588d1154e) (w 0x392c4a2897d1d8a 0x28f44d78979148e 0x1fcc3fc87f11176 0x32a42668687042e)) (q (w 0x78c28b804b0916 0x57c0d88be515a2 0x75422f415f840e 0xd3435c86db161a) (w 0x2b4405a801502be 0x2a820afc1b10a5e 0x57e5f2815f0726 0x6c61a880db1989)))) (q (q (q (w 0x57e00a815f1299 0x36f40bd83171839 0x349400a86410816 0x122c28780db0a1a) (w 0x85e56f8ba2840f 0x122c28682070066 0x81e00a80b502be 0xa2211ac34f0d19)) (q (w 0x92c0e0849f0386 0x80c5718def067e 0x7540b8804705f6 0x6c4127831d046a) (w 0x18341038ad10a5e 0x57c127804b1d62 0x122c10b850c8383 0x70e02583a5002a))) (q (q (w 0x70c2518de91bdd 0x12c0e083a517ca 0x544a6815f016a 0x122c18a8246816b) (w 0x70617087ea82bf 0x217205ac0b511cd 0x95414a41c3889e 0x12c74380b483ab)) (q (w 0x58c57a894c840f 0xbe41798e370406 0x3745f2860d1a82 0x3a1400f824b1c7a) (w 0x1b2c0768145006a 0x113c2c6858f080a 0xec021804508e2 0x81c1d28e1d100e))))) (q (q (q (q (w 0x137c512850d0c1a 0x122c05a85290a8e 0x1ed201dc04b002a 0x1fec53980b592ae) (w 0xea076c8eb0d0e 0x5162ac85571522 0x264c0c881590f81 0x12c00a848b094a)) (q (w 0x64601d86310b32 0x81e01789bf1c61 0x30a0c8c191132d 0x139c6928c69040e) (w 0x15642ab848b094a 0x265c01d86390096 0xbc3098e308187 0x94473240318062))) (q (q (w 0x68c02381d30b3a 0x155c01d804b002a 0x108c5f980350ab2 0x1df46928e1f081a) (w 0x122c0c880c31e0a 0x5142a9803b0096 0x18e42ce87aa8187 0x64601d8145932e)) (q (w 0x81e4ad8957117d 0x12a061c1910185 0x646061815f82be 0x376020866b01b9) (w 0xec2458bbd0321 0x2cc26183cc8323 0x139c25583fd080e 0x2ce085804b0916)))) (q (q (q (w 0x85e31c828b0d7d 0xea11ac03b002a 0x16b44724247933e 0x1a1c125c7f9135e) (w 0x1854145c8eb0513 0x10c20788528547 0xb6c24180b285b7 0xbfc297848b048e)) (q (w 0x2ce06181910076 0x220c4618541158d 0xa1c17642ef91be 0x25e41774287838e) (w 0x5dc47586870fe2 0x31140b681fb050e 0x12c19483cd0346 0x14bc241810b15a2))) (q (q (w 0xec16d804705fe 0x30c11a82470916 0x319a0fdc0150322 0x220c46181d70626) (w 0x324c41088b111be 0x75e47188e91c8a 0x2dd44bc8a4711ca 0x1fcc3fc87f1147a)) (q (w 0x4c63888eb0d0e 0x40c0fd86150516 0x2b440f18517008e 0xb6c00a82ff046a) (w 0x32a402584cd048e 0x122c01d80c30166 0x244401d40b38322 0x2ae2059c0b30187)))))) (q (q (q (q (q (w 0x2a8447541918052 0x18e471881fb8bf2 0x8442ac8557132e 0x5401d80b30726) (w 0x53463c8e4e8423 0x1664318896f1bb6 0xec24582ff19d2 0x17c211ac04b074a)) (q (w 0x11c0ee863903f6 0xe4c01d8a910b3a 0x31120eec0150166 0x216c2d241fb9662) (w 0x23ac60f87f314ea 0xe4c2738129003e 0x397475141298216 0x72c11f82ec848f))) (q (q (w 0x12a20b6c16d0392 0x217c28b816d07ea 0x16bc0bb801103ae 0x291c47281fb0c2a) (w 0x28f45ba89af12f2 0x1fcc3fc87f114ea 0x40c1c9848b0d0e 0xe9412381e30216)) (q (w 0x139c40b81288023 0x1dec1088235002a 0x12c05981dd18e2 0x307a094c48b0076) (w 0x18540ac816d0496 0xae402b83af07c2 0x1f400884cd0982 0x91c01788eb0252)))) (q (q (q (w 0x1dec085859d18e2 0xe9401d848b03ba 0x12c0598211046a 0x1cfc16d4011802a) (w 0xec10880110916 0xc406e40118186 0x12a018c0410c72 0x23a202bc0111d0e)) (q (w 0x178c77a82270ca6 0x29d45ba81fb0c2a 0x1a2417587f30ff2 0x31c4634895701a2) (w 0x1764286840d1512 0x117400a88eb0232 0x164436583250b1e 0x12c26f8a250222))) (q (q (w 0x122c01d85290ef6 0x163c1f880110a8e 0x15c1c980470222 0x14a44b7803109be) (w 0x151c512804b0916 0x122c5de803b0022 0x29cc46240118076 0x25346db80318ff6)) (q (w 0x71c0a882248077 0x2a3c17580cc80af 0x6540c48b2480fb 0x5ec0ed83050162) (w 0x18bc2ac8557069e 0x752058c0150022 0x239a059c353032a 0x4431786090162))))) (q (q (q (q (w 0x2c62ac8557008e 0x25346db85970061 0x9a410c82fa8063 0x93c018828f052a) (w 0x54473805f069e 0x12c758855316be 0xe22018c0b11a4a 0x8f41a2838b04d2)) (q (w 0x4469280310d92 0x15640258eb1028e 0x6e2018c0b10efa 0x2c401888e7069e) (w 0xc62ac8557008e 0x15642ab821311cd 0x12c01883a50162 0x2c62e380268063))) (q (q (w 0x5a2061c03102bd 0x33647380110062 0x1f60a484e700f9 0x37602584cd10c5) (w 0x36c02384730279 0x42e245850d0a1e 0x11cc203801f02b9 0x1afa088c4e7008e)) (q (w 0x7c4088412986a2 0x334273810b15a2 0x4402580150162 0x197c1fe410b8062) (w 0x4a428a86b90386 0x139c08580db06a2 0x12c00880b10916 0x3aaa085c031002a)))) (q (q (q (w 0xa6c0fa845b0a0a 0x9040e7867507d6 0x11c0ae8ca908e6 0x2b4429880b10916) (w 0x42c066812905da 0xc40618ad103e2 0x44600a804b0022 0x444316809f008d)) (q (w 0x14c456881f101ba 0xc4008810b0186 0xc400880c5019a 0x70c28a409f91ce) (w 0x33636486b48187 0x3604344410b8022 0x101400f894d12ae 0x122c71e411189ce))) (q (q (w 0x25e455388d0827b 0x51e4ab8db70fe2 0x224c46a895b0411 0x250445f892b11fa) (w 0x44409e832f028e 0x201c227847313ee 0x44058848b0a1a 0x12c04f8393002a)) (q (w 0x282088c0311a82 0x28209ecd4117e2 0x4f41a7804713ee 0x4f66a0804b0916) (w 0x1afc19781471299 0x4a409e807d01ba 0x350408885310946 0x12c04f80150062))))))) (q (q (q (q (q (q (w 0x18bc31680be80fb 0x44245807d1c3a 0x1f6473809f0062 0x184204fc0c50021) (w 0x11cc4e986710486 0x2fe3648e1d100e 0xc403e809f11cd 0x36c0d986be80fb)) (q (w 0xea088c48b0a1e 0x8471d803b852e 0x100401a8ab1027b 0x444239840b089e) (w 0x143400a80110162 0x12c63f877d1e0a 0x93c692805f0916 0x239c0188d4100fa))) (q (q (w 0x18b45f388e68223 0x143c00881110c5e 0xea088c48b0062 0x5c4139826d00be) (w 0x93c2128d411562 0x201c4fb8e1d074a 0x3c14018850d0222 0x54245807d0096)) (q (w 0x9347488dca8077 0x99471e83571ae6 0x201c02180450076 0x122c286850f0222) (w 0x101a01dc07d0062 0x44602f849f027a 0x37bc0c881f70ce9 0x2ac410984730222)))) (q (q (q (w 0x374109862d049e 0x2c412781f10362 0x2b4401880150022 0x1f4758803b0a5e) (w 0x239a088c8e70096 0x14bc08884a3134a 0xee03e803b15a2 0x8431686610b91)) (q (w 0x1ba461486bb0712 0x44364833f062e 0x82088c04b1d62 0x21c33d8401048a) (w 0x3262043c4790852 0xe9c313808716ca 0x143c40881110216 0x54058848b0a1a))) (q (q (w 0x1f475880dd0efa 0xec36488350096 0xe22043c0310022 0x93c19f81b11ade) (w 0x2b4412188e70642 0x1f40258eb1010e 0x21e008803b0d92 0x90c1d68df10711)) (q (w 0x2fc286851515a2 0x21c1d2809f16ca 0xc403e803b0d92 0x12c00a848b0162) (w 0x441c780318022 0x1f63348efa8077 0x3b2043c53f0095 0x122c256805f18e2))))) (q (q (q (q (w 0x21c01d8553002a 0x15c14240878062 0x17dc72682190bf2 0x2d402f81010a12) (w 0xc9434387fb14e6 0x514043405785da 0x4d478640878062 0x74c4f78202813f)) (q (w 0xe4c770837f006a 0xc4043803b064a 0x15a05ac04b0022 0x122c05a859d18e2) (w 0x154c00a80b10c42 0x52c01d807d0d62 0x12c0088031013e 0xec00a88eb0ab2))) (q (q (w 0xd411b867280af 0xa14475407d86fe 0x6241f881cc816b 0x17e405a8bb50476) (w 0x21c2ac82ed1df6 0x2c402b87ef0076 0x44018804b002a 0x188402b807d026a)) (q (w 0x5405880311dc2 0x2d2a01dc0110096 0x265c01d8ad109fa 0xc201dc0310022) (w 0xee245803b177a 0x265c00886c90f29 0x12b201dc0310076 0x122c01d850f1b3e)))) (q (q (q (w 0x15e018866b0082 0x11467485990299 0x29d40da407d8082 0x10404f8db70fe6) (w 0x18844cc86bd0726 0x15c008803b0062 0x5447540578096 0x5602b80310cd6)) (q (w 0x10400a85311e19 0x11a00ac0110062 0xec008862101ae 0x122c018896f002a) (w 0x1884298832a802b 0x5456880110062 0x151c3638d98802b 0x460258011002a))) (q (q (w 0x56473863d01e5 0x22ec48c81171279 0xc64a680111296 0x225a01dc0911c8d) (w 0xb142ed84f50042 0x9341a9828f17fa 0x20c4a2803b11a2 0x28d425a84b7075e)) (q (w 0x8142ab82f51232 0x291c3f98a0f0062 0x1fec3df88690fe2 0x14e400a85530d0e) (w 0x25342a989270022 0xc602688e6802b 0x5600a803b8022 0x18aa025c5530319)))))) (q (q (q (q (q (w 0x12e00a804b0162 0x1fc452384b511bd 0x12c29c82f480af 0x15c2025c94d0aa6) (w 0x27c46c78ebf19b2 0x3244434893d11f6 0x291c3df8a35096a 0x1fec53a8a0f147a)) (q (w 0x246410287f30fe2 0xf3c32585390d0e 0x249c00880150096 0x1bf2025c94d0aa6) (w 0x363c3828335061a 0xf8c50b40878a36 0x85454285c11372 0x2ecc36085c5043e))) (q (q (w 0x54317804b0092 0x246200ac5570022 0xebc25e404b8022 0x14e43f88a47096a) (w 0x2534343863d013f 0x38a058c553124e 0x15bc05283bb020a 0x1efc24a84b7096a)) (q (w 0x1fc43fd8a0f148e 0x25144f886870fe6 0x12c1ae8845127a 0x4400a82050a72) (w 0x25342a989270162 0x1243628d92814b 0x560088015014a 0xebc02b868711d5)))) (q (q (q (w 0x1b6c673821f1ad6 0x542a9866b0a72 0x2c600888dc814b 0x154c61f8bf905a5) (w 0x166431c85590aae 0x14e402b8686816b 0x2d41d7866b0aa6 0x19ac05288eb002a)) (q (w 0x180c57340a5802a 0x15b41748c15010e 0x39ec6c78d4d0e0a 0x21e51a88e311d2) (w 0x237c1dd88d910d2 0x283c51e87bf0026 0x1a1c3f987fb00ae 0x2d610288e511ba))) (q (q (w 0x15b41b182e908d9 0xeec1da8d4d0e0a 0x1fec02b8a0f0f7e 0x39ec461868f0fe6) (w 0x238c41d885111ca 0x237c46c864b040a 0x19ac46e405791ba 0x2ca05fc011002a)) (q (w 0x1fc452384b70106 0x147405a80570167 0x154c00a866b014a 0x147434380110a72) (w 0x154c05280150cd6 0x5433588df0022 0x18e404f40a58aa6 0x19ac46f8687002a))))) (q (q (q (q (w 0x5403b80150aa6 0xeec04880e280ef 0x12d425b8b0b0ade 0x283c52387bf092a) (w 0x1a1c3f987f10ff6 0x146c41d88e51186 0x14e4659835d040a 0x4403b851d014a)) (q (w 0x2fc00a866b0aa6 0x54335855311be 0x27c0598686813f 0x154c03b866b0a3a) (w 0x237c29c80150022 0x1de00a866b0aa6 0x53404fcce51ad5 0x15642ab8553043e))) (q (q (w 0x29600880490b32 0x7e42e58b3511b5 0x13c04340b391d2 0x1e8c5078a3d0f76) (w 0x2cc1d784b50f42 0x23a446c88df1cf6 0x2fc471883b10a2 0x2945d98ce70d8a)) (q (w 0x19ac03b80490b32 0x155c2ac8205002a 0x11c00885390aa6 0xa5200ac5570ab2) (w 0x13e126828d12aa 0x5aa03bc39b0721 0x1dc4b440878e2a 0x14f4259808f0b62)))) (q (q (q (w 0x1f441282d280ef 0x87c02080450b32 0xa8406488e71442 0x3482052c4b1002a) (w 0x19ac02540b38a7a 0x27c4588894a816b 0x35e1a78c1c817f 0x207c08b8d0910d9)) (q (w 0x27c44a583a10d56 0x35c1ae88711d06 0x283c51e8a35130a 0x445f286870fe6) (w 0x2d605a80150cd6 0x1bf40f681eb103d 0x1fcc5078a351a12 0x18bc35f40d78d0e))) (q (q (w 0x2d605a834f002a 0x7ac1fd40dd8162 0x38e75f8a61022e 0x5405a821711cd) (w 0x1de03b83f881db 0xd8c15280650f16 0x336442888c31d4a 0x25e43fc89af147a)) (q (w 0x14ec51a87fb0f7e 0x1fc45238c910a7a 0xe841cf851b092a 0x1a1c3f98a0f1a9a) (w 0x2394079ccb311b2 0x18bc35e899900ae 0x81406e80ed0c96 0x5405a84b10022))))))))) (q (q (q (q (q (q (q (q (w 0x16ac1404057814a 0x19ac4a640dd971e 0x12c405280570a3a 0x136c06540578022) (w 0x40605a88e6814b 0x166403e86631b51 0x4460208efa8217 0x17e44d989e9103d)) (q (w 0x3afc66c83090222 0x39ec46c88c3054a 0x2394410883b10a2 0x2c435a810b0022) (w 0x266435e8bf1065e 0x28f453a80150c72 0x237c3f889790fe6 0x2d408080ed00ae))) (q (q (w 0x18bc36d40578d0e 0x23aa05ac6b90d7e 0x15c00a80b5069e 0x1afc31c894c816b) (w 0x5402b80b5068a 0xc6008803100af 0x114018809f00f9 0x15c0248a21043e)) (q (w 0x287a04fc0150022 0x184c261850f005e 0x17dc349841b0852 0xc42cc807d1b52) (w 0x271435a809f091a 0x134510863d0436 0x5400880570092 0x3c5c788408063)))) (q (q (q (w 0x14ec25a40578026 0x1b7404781a680fb 0x12e4420409f866a 0x152007c013001e) (w 0x13da009c24d0126 0x28d4328864f0832 0x13dc1b240559926 0x1f61dd807c8127)) (q (w 0x5454680311111 0x192c47380b58db6 0x3afc03388b281db 0x2fc382830f061a) (w 0x25144f389f111f6 0x192c5f289851232 0x26bc3f98a3d14ea 0x1efc3f88a470ff2))) (q (q (w 0x4407686870ff6 0x1c205fc8e7124e 0x1c6413f89a1011e 0x283c6128cd90dce) (w 0xc24038cd0b147a 0x23ec46889fb092a 0x28d4438893d13e2 0x1ff450789790de6)) (q (w 0x1a1c02b87f30fe2 0x5431386bf065e 0x249c00880b50096 0x19403b40b591ce) (w 0xcc462d88b30e4a 0x25e43fc89af0ff6 0x288c3f88a470166 0x146c66c8c2510e2))))) (q (q (q (q (w 0x1a2c3f98a0f147a 0xe7c0038071054a 0x21c41848c2519b2 0x261428d8d4d1446) (w 0x1fe44d78a3d13ce 0x1efc3f88a4712f2 0x28d43fe86f30ff6 0xa9434587f3141e)) (q (w 0x1a2c3f88a47001e 0x23ec4688945054a 0x1e05a80bf0096 0x3e06d835105f9) (w 0x1e4738007124d 0x283c4d78b5115a5 0x843f987f91802 0x246414b82c30d16))) (q (q (w 0x55c009805309ea 0x3c181825f079a 0x189c316804701b6 0x185435c86db0cb2) (w 0x546a0834d04a6 0x239c00380110062 0x4e1aa8012800f 0x332003c0071299)) (q (w 0x3c02340658c4e 0x27c0478ca080ef 0x27e38086fd0dca 0x26144a581171175) (w 0x1da05ac01500ca 0x18ec05a8317049e 0x1c03280311746 0x12e473804b002a)))) (q (q (q (w 0x29841d081eb1165 0x234407380b300ce 0x12544a286ab00fa 0x29d45078a3d148e) (w 0x24743f987f90fe2 0x146c3258be50d0e 0x440258919130a 0x194062894a80cb)) (q (w 0x1964938015000e 0x239a03bc14f08c5 0xb2c029406580ca 0x2512059c2530686) (w 0x1a1c3fc89af0b5e 0x2cc0bb8615016b 0x1b241a186bf0eea 0x1940258015106a))) (q (q (w 0x1e4a688e7000e 0x1c3028031054d 0xd4401880468097 0x12e003873f0096) (w 0x33a2032c34d180d 0xfcc22340b39382 0x17c40ab8d6a817f 0x18c42e38663078e)) (q (w 0x9f446140c58b32 0x255c34587f112f2 0x25e43798070819b 0x1fc43fe8a23141e) (w 0x230c34782a50fe6 0x238c41088511cf6 0x5dc066825900e3 0x237c06285bd11b2)))))) (q (q (q (q (q (w 0xcbc1a386db11ba 0x18c42cc80470d6a 0x1c018801519d2 0x3ca062c0110096) (w 0x260406b8d8f1622 0x1c41988965066a 0xe8466c807d15de 0x6a451e8a470f7e)) (q (w 0x288c3f987f10ff6 0x11c152868f0206 0x20ec4288e7b1186 0x236446e88e31042) (w 0x38a038c8df11ca 0x29d472288e901ce 0x1f634387f3147a 0x125206bc6c91cb5))) (q (q (w 0x2c8203ece7b00fa 0x1f465940ed8c32 0x2c4079c35d00fb 0x35c34387f3141e) (w 0x1c018804b00e2 0x19bc0628011002a 0x12c01880c500e2 0x34dc35c40718022)) (q (w 0x1c46ac80c58d7e 0x3ca080c015000e 0x1a1c3f988dd141e 0x1c4080834301ae) (w 0x12c0038011002a 0x283c03e80b080e3 0x1ad436486870fe6 0x54111835d0c6e)))) (q (q (q (w 0x44003804b00e2 0x54470180be80fb 0x18dc02185f700b2 0x204c0604059881e) (w 0x1642fc8e7b11b2 0x95416d867d0d5e 0x1ad403e83430db6 0x5403886371a92)) (q (w 0x23ac02580070022 0x3dc02340078096 0x1c00a8031091a 0x254682404b91ce) (w 0x38540bb8c8c80b3 0x14dc07e8bbd019a 0x145428784fb081a 0x46c15c8c4f0986))) (q (q (w 0xcbc1a3811f022a 0x33a431885990166 0x1234023877b0022 0x12c00a8031000e) (w 0x11141078ea480e3 0x22746dc89f519b2 0x238c41d885111b2 0x1fcc51e88830f7e)) (q (w 0xa243fd8a73030e 0x145c1d782b90c96 0x2c46db88e5079e 0x14641e480590b2e) (w 0x3843bd8071023e 0x143c28a840d0a6e 0x11c02580c50236 0x1c24680150062))))) (q (q (q (q (w 0x1fe44d78b010022 0xf2402c88e51b6e 0x31408f8519075e 0x1c24680470ef6) (w 0x1c402580150062 0x25402c8aae80fb 0x13ec58e4059891a 0x38c6d540b18022)) (q (w 0x1fcc53a88e311d2 0x3fc07e89010d0e 0x464287853701c2 0x2a8c51581a3081a) (w 0xd7446e8289075e 0x2c45f886151052 0x1f41a380d700b2 0xc4023877b00e2))) (q (q (w 0x442468015104e 0x2fc202cc0070096 0x14641d783550546 0x1dec03880590132) (w 0x1c01880470096 0xf1431d8a6a8097 0x166003848d0096 0x83c4c2812b0c35)) (q (w 0x3b142d8836b1dbe 0x26bc37988fb140e 0x1a2c3fc87fd128a 0x89c341815512b2) (w 0xbcc29b84350cea 0x192c01380d905ee 0x143428a832f067e 0x113c2248bf11746)))) (q (q (q (w 0x123400a83af08ae 0x440258439000e 0x9c40ae407180b2 0x1a0c0aa815b0396) (w 0x2ec5d1802704ae 0x16404d80b7017a 0x130428c804b0086 0x1c00a848d00e2)) (q (w 0x185431680ca804f 0x12c02184db004e 0x1c00a848d00e2 0x185431680a4804f) (w 0x1c4013833f17e2 0x10c003848d002a 0x9e025873f0096 0x68c05a8177066d))) (q (q (w 0x10c46a0861504a6 0x36404b853709f6 0x143428a85190982 0x114c22b844d0db6) (w 0x350435c8cab0c5a 0x540138065069a 0x12c003848d0062 0xb6c47340278022)) (q (w 0x54003804b091a 0x1444a68007804e 0x1e00388eb0062 0x364445840278076) (w 0x173457c403b9186 0x3ec36282928097 0x146008804d0092 0xacc659851b0139))))))) (q (q (q (q (q (q (w 0x3440a788dd177e 0x1a4c34a8159004a 0x4546b585bb0b9a 0x14442b8357078e) (w 0xcbc2cc81ab0062 0x1ad4362804d19d2 0x5402480270c62 0x1fa012c011000e)) (q (w 0xd5420787550bbe 0x1462cc8ce90166 0xea02cc41b014d 0x2024060403b8eb2) (w 0x13446c8e7b0076 0x184c01782011d1e 0x55c0a785f10bf2 0x362c287840d0d02))) (q (q (w 0x172c2de817700b2 0x336c1978599004a 0x1b140d5805106ae 0x9c67486310d6a) (w 0x13401880150092 0x16f2012c011000e 0x143c26180590d26 0x336c42b8025091a)) (q (w 0x6ac026803100a2 0x1ad4362859919d2 0x4402480270c62 0x2a1a003c007002a) (w 0x15645d840158c5e 0x151c06488e6804b 0x151c35f4027800e 0x277a018c34f000e)))) (q (q (q (w 0x207c2d0830b0012 0x255c43888fb1176 0x1b54005403b849e 0x251424d8a9913ce) (w 0x21c44a588fb13f6 0xc1435585250a46 0x29d45f2803b1516 0x1fe44d78b75147a)) (q (w 0x28d43f88a4712f2 0x234434387f3141e 0x1b2c363891900ae 0x1c2a380270022) (w 0x239c49380310c2a 0x4242be4031929a 0x12dc02e88710942 0x1bcc51a88bb128a))) (q (q (w 0x1fc43fe8a0f148e 0x8143458d290fe6 0x253449380111232 0xa5c04180d51612) (w 0xa54181804f060a 0x104129845f00a6 0xd4c01386cb0d8e 0xc44cc8221043a)) (q (w 0x9e47380070a8e 0x151c28c87450981 0x1a3a018c48d000e 0x23ec4a285ad140a) (w 0x185401883af11a2 0x151c1a780c917e2 0x9c00386cb0082 0x2f94583403b91ce))))) (q (q (q (q (w 0x1ce445d8bfd1152 0x223c34487f916ea 0x350c365891911f6 0x18541108053052e) (w 0xec2a383531332 0x1c3638011004e 0x239c00386c71296 0x30c2c284c0804f)) (q (w 0x123400385470a1e 0x9e013894c8077 0x9c00385470109 0xccc04f402791ce) (w 0x106429289e714d2 0x2a6424d864f0d56 0x13e6ff854a8083 0x8bc0bc870306d5))) (q (q (w 0x115c59f8e8880a3 0x15e1a68d4108a6 0x168c12c85250e5d 0x3c18281250d56) (w 0x151c759850f0d02 0x3e06d80070d96 0x25f40d8824f1175 0x106400785171c0a)) (q (w 0x2f94500849b1982 0x1b1c4a588711062 0x2dd400386cb11f6 0x1fe453a8a0f147a) (w 0x23ec4fd868f0fe6 0x151c35f861511a2 0x9c02383511232 0x3e00880070d96)))) (q (q (q (w 0x252c47d8a011151 0x3acc0928be5184e 0x3c5498ba10102 0x185406d86cb0d8e) (w 0x151c1a8859b0d7e 0x3e0138047000e 0x3c3218129008d 0x1c36380270a8e)) (q (w 0x34a41148282801f 0x13dc09b836a80b3 0x3b7c02c8091011a 0x1fc44bc89810e4e) (w 0x1a3c3fe86f31396 0x288c4be800280bb 0x1743008523072e 0x166c02c808d011e))) (q (q (w 0x25e451e84390ac6 0x1ff43798d0b0fe2 0x1c2a386bf065e 0x1a3c3f98a0f0c76) (w 0x234449388fb13f6 0x20c442288711296 0x1b2c36380111232 0x18ec00385471a82)) (q (w 0x24465b4003801e 0x211441886fd1166 0xd7c4ca405d90e2 0x17420c83970caa) (w 0x20c4355830f061a 0x16c2038cd0310e2 0xccc047827b0afa 0x17402089cb01ba)))))) (q (q (q (q (q (w 0x1c429285230d52 0x211441884391a06 0x1fcc51e8a0f10e2 0x25e43fc89af16ea) (w 0x1ff437987f1148e 0x10600889190d0e 0x5dc45482cf00a5 0x94c30a85af160e)) (q (w 0x104468834d1a82 0x2dd402180070a8e 0x249c34387f9135e 0x252c36588fb17ca) (w 0x350202ec0070d8e 0xa5c4fd80531576 0x1a1c3fc89af00ba 0x151c0078003128a))) (q (q (w 0x230a001c0070d96 0x11c45888830026 0xe00188e6801f 0x4e003854700ad) (w 0xefc3448b891215 0x11c009803113f6 0x246401d86cb01b6 0x1c363894b0022)) (q (w 0xe013800311ce 0x102009c34d0d71 0x25144a582a517ca 0x4c4688ea1124e) (w 0x11c07d80070a8e 0xc6001802713ae 0x151c018837511f5 0x1ea2018c003000e)))) (q (q (q (w 0xfdc229851909ae 0x152c35a8047138e 0x275c0098031091a 0xc01380070a8e) (w 0x4e01280468007 0xe4a6800311cd 0x173c21e80511135 0x16f41d783c7096a)) (q (w 0x3b7c6b5884d1366 0x268404881771922 0x291c379805904fa 0x1fc43fe8b7512f2) (w 0x18c42b1868b0ff2 0x151c674832f0b32 0x236446f82a5000e 0xc36586c7109e))) (q (q (w 0xc42788c3000e 0x336c69d8da8804b 0x20c4ec85850a1e 0x1fc453a897904fe) (w 0x1b2c46d868f0fe6 0xa94674832f0b32 0x151c246896b11ba 0x213c46c8011000e)) (q (w 0x9446180070d96 0x213c4748003109e 0x9600180070d8e 0xf9425b8e470969) (w 0x279c2b183330662 0x291c42888211076 0x1fe44d788df0fe2 0x9e47282a50d12))))) (q (q (q (q (w 0x2441dc83e50969 0x9f413f899502fe 0x237c47289e7004e 0x158c410883b10a2) (w 0x291c4bc87f9135e 0x236415286890fe2 0x134c1e440279186 0xc600389d90a32)) (q (w 0x15a472482511161 0x11c51c80951106 0x226c31c85e90bd6 0xcbc0bb817d17e2) (w 0x2a74041827f0502 0xa9424680070a8e 0x239434487f112f2 0x9c01888dd054a))) (q (q (w 0x4400386cb109e 0x1c365884f11b2 0xc012884f1186 0xee3358064804b) (w 0x10667483530165 0x279c2d7820d0ec9 0x185431c80470206 0x214441d832f0d7e)) (q (w 0x1fc452387f9135e 0x18e44cc40518d0e 0x1804353809280af 0x208468589e700aa) (w 0x11c08188511076 0x1fc452387f3141e 0x26bc5ba87fd0de6 0x3a02ac6870ff2)))) (q (q (q (w 0x185402a82b1057a 0x239402380511986 0x10413b88dd11be 0x9401d801100ae) (w 0x3e00385470006 0x1040188099008d 0xc6003854700ae 0xec365800f11b1)) (q (w 0xc0128031000e 0xc012803b11d2 0x214a007c0070d8e 0x10c36381bd0cfa) (w 0x1cfc57d840f0c6e 0xc00780070a8e 0x145426983dc801f 0x47c08d89d90a32))) (q (q (w 0x12342a5804f008e 0x4a012c0070a8e 0x345c02340138fde 0x9400980270f2a) (w 0x1c2a38b8d109e 0x3c3eb8003001e 0x3e00180070a8e 0x3c475884f0005)) (q (w 0x4c39f88ea8027 0x239a001c003001e 0x44024804d16f2 0x9fa001c0070006) (w 0x12d2003c107020a 0x1b8401c853b076e 0x3e0c187330e6e 0xb7c2748acb01a5)))))))) (q (q (w 0x173c43b401180f6 0x96170801f0027 0x2840b7818b0395 0x2d946708034804f) (w 0x1014201813f0856 0xc6170801f0dfe 0x1a1c3f98a7503d1 0x1dc39e403992a6)) (q (w 0xee17082450baa 0x13c401d81630071 0x9d418b88ec8073 0xe617080b70072) (w 0x1fcc51e884b1c89 0x10634389368077 0xc2ea803b8076 0x9f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2089179),(3,1396146674501689375),(4,25692219556204164505796614),(5,2256099855298882340245098690839372538149239665133755695110),(7,3813566280273094432525897847180533213025058820),(8,9187437914944326279304),(9,8523301086746132160648),(10,1153061708514123951),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,8523301091693934485657),(19,574468862548982893791046459528),(20,15906611389),(21,1148554808472903833),(22,3800421132487614603289),(24,4706053878899987038217068958916756),(26,13691617436),(28,628939131599147685157950136471),(29,74962256262188566943580220),(30,7859128224800700661913),(31,11363577188362450542617),(32,25234964698),(35,13825851550),(36,136904634491092),(37,1153058409308135593),(38,136903896236219),(39,5172628537618855595493704754077756),(41,1148520721666203814),(51,1914091971288031279),(53,1144050660432199899),(55,1148554810351853737),(57,10182981046451145187346),(59,70125113998057619821224089),(67,1769943243812044837),(69,102765631471777042886525013),(99,1044962122311262411),(114,96717496956335008839499805),(117,1387144423049437220),(118,1612350795918270511),(119,1121523314298626201),(122,544971292798263316),(124,77078208442852254963515544),(139,544997683829055541),(150,10330469444392132485142),(156,84628386433223247282774036),(160,7010609527555859292335),(169,1121513418693976233),(178,113262516822174),(181,1315079681447624741),(186,113262651236539),(192,1324087980348211239),(193,1324114368627277863),(194,7859218298442515480729),(201,229254349103172),(203,1544788004810915872),(205,1153058408100077721),(207,1153061708312879291),(208,693263348474096233524249149460),(210,1661872247864344584),(212,66526628192324),(213,1148554810352263390),(214,1071984270166999209),(215,1153058408100339881),(219,1153058409375244441),(221,1148554807130644630),(224,65289410719595254227607702),(226,6789217067426035056776),(232,1071985918628978875),(236,19647332217234683332919318),(243,34155954681119577668190214),(249,71939757254704160971374748),(254,1058472920723611835),(259,1116998272919437369),(280,1148550411902787771),(281,103366958043226976517808153),(292,1080961229026328744),(301,13577312605488510672943),(307,566248636092622488998591976605337516032004),(309,846779546229661850),(311,5213114122920103227108708471480456),(316,1058472920119468213),(328,1148554810352263352),(358,1148549312391266462),(370,15237474523479364001817),(387,96725429056287803458363437),(392,136905372475561),(401,67706967192911531851628696),(403,14228742341),(410,14351918195407746891782),(411,9408708772937214533798),(416,869295345343127705),(440,136901815607465),(442,1153061707239137467),(447,132507057873052),(465,11953868503918762827842),(473,12101501009351378804744),(478,8121098276),(481,13135522968099845677088),(491,8191327264457946112150),(492,855786745819775126),(503,1058443780376805540),(516,970579147049783329211019296774),(522,855787295844221093),(528,23891517517),(529,131956429430987),(537,15906439365),(542,1657386792527847503),(559,1148521271623344298),(561,70125113998057619821199513),(562,129758144315579),(565,12396644407632502292552),(584,69521425973122233628549320),(588,1531274456545697812),(589,1657386792661819437),(611,3473529),(635,18776927656597554358921924727409786884),(686,1153061708111864023),(691,66527701671977),(700,207265190346812),(702,255041944849009795357267329028),(703,8670987630975558926500),(723,122607761555607),(730,3481929),(752,959372836052836505),(754,1121515067961319577),(755,586854611093760847591622697115),(767,195720653479981),(770,1058466321707524255),(775,3449141),(799,11437526295343385714710),(814,58337681405931763935813792),(839,206716306726967),(844,7785453843444349042846),(850,1032471312351318007676605169670),(875,7121271971001933267080),(878,1751936540138848260),(880,1769950938648330244),(881,1541621601013594069809542570573828),(886,1148554810352296126),(887,188026622558295),(888,13023910282176974364720),(889,3547457),(893,3252489),(894,14315015698961427202052),(895,65289410679062857581273236),(896,14610163604140780027908),(899,25235013880),(900,1582216129875072045039775274549252),(901,14610172612439680614406),(903,3186983),(904,869297544769216676),(906,3219749),(907,3252501),(911,3449113),(916,131405465313438),(918,3219805),(919,188182603630526434778317717508),(920,3350823),(922,3252519),(926,72845197051658138817970329),(928,14631051419),(929,23892107377),(937,3547445),(940,3449143),(943,33551454981403058062360582),(945,574473699433001615455581446280),(953,96717644530287597978984473),(956,3252549),(958,986405429537317021),(963,3514697),(970,1153061708111552687),(971,3449173),(977,3449175),(978,188573156950054),(982,237712598167494355054963589124),(983,72846082535912671397879968),(984,842274297670394025),(985,11437373169106824773657),(991,3514721),(995,28254445676),(996,13577312604387119996969),(1001,3449191),(1003,1153061708111790287),(1004,1153061708111732943),(1005,3187055),(1007,972894631594852509),(1012,8707921669111542030494),(1015,1153061708111470767),(1023,981884784526155799),(1026,96717644530288698296016921),(1030,1153058409375260853),(1034,77380144655278989020307616),(1037,66526158290964),(1038,8560118008751278293128),(1039,8121057316),(1047,1481740908562669641),(1049,68010047216050380687458440),(1050,1153061707239137463),(1052,77378373745328265700458671),(1061,123159933780061),(1068,188186231035228624215315972100),(1079,1121515067961434281),(1083,8560329682882372378760),(1086,9445881516147971907742),(1087,9445854494552153727129),(1090,9372067512210538848468),(1091,139654620610628),(1106,131957301944492),(1124,62128581681225),(1152,869298094323605652),(1153,12986944724889504055327),(1198,7859141737249454194841),(1200,828761849185247380),(1202,14462598659850004201478),(1208,77380144848943669944123561),(1212,3383607),(1213,1062978719843958949),(1214,1711427238203236405),(1216,14499483139698522718212),(1219,767591135233550533251700285477),(1220,3800452668132514504777),(1221,1153061708514443471),(1222,8781708649255677542556),(1223,1531274456545533971),(1224,229254349103124),(1230,11437445230550160171049),(1233,3481957),(1235,7121289991998116454554),(1236,544759813722670512407171031194),(1239,3481959),(1243,15503868082),(1250,1148554810352320734),(1255,1121518367436087446),(1257,77380661380308926490812592),(1264,88255385108873683681992741),(1265,1612349146651091017),(1266,1121528813937238197),(1273,34156213174254880730775625),(1280,4464621033075992174633),(1286,1121523865061073065),(1287,3416405),(1297,544986138151419924),(1299,544968544019193892),(1300,14832795845),(1302,1148524020133961878),(1303,1148524020402397338),(1307,1153058408234655928),(1309,1121523864994226360),(1310,3416445),(1311,544994932902240297),(1312,1153061708514517182),(1315,3383639),(1318,3481897),(1319,1121500773102297238),(1320,999920078253891738),(1321,544996034964029478),(1323,1148554809747972280),(1325,1148554810352296158),(1328,23891681316),(1331,1121515067961417897),(1335,130857723322570),(1337,3514649),(1338,3416421),(1340,1540287703718486089),(1341,3416373),(1342,544987237797265430),(1344,139652205445189),(1350,1153061707843354831),(1355,869297544769233046),(1364,1153058407294771353),(1368,112162871140533),(1376,69786761946038263904615441868477480964),(1377,11437373174605322559519),(1378,34156213174254881401921609),(1386,71939757254703061325463722),(1388,130857655845051),(1392,23891386441),(1394,196828621234214),(1396,631422266007385875429922848921),(1397,13577312604388260913200),(1398,13577312605488510935113),(1404,1153058409375244457),(1406,140754602025055),(1410,5030565002197725974164590453653668),(1411,13577312605488510672937),(1413,1540282755446136857),(1414,112163139592379),(1416,208914793332796),(1418,12986944728738600329241),(1419,29319919527919613718749209),(1420,89464679908407982143356936),(1421,4464548966684787482649),(1428,34155733495852522185236550),(1435,1153061708313141441),(1436,1153058408234393753),(1437,136902687924377),(1440,140754602672239),(1441,130857655943355),(1444,846777897163571369),(1450,1121513418693992617),(1452,1121518367436087494),(1453,8338856165655434264734),(1457,8670969634171584471212),(1458,112163139592373),(1461,124259512524978),(1465,99136086636484344456749124),(1466,3481969),(1470,1148554809076883639),(1474,195720653742153),(1475,229255758389321),(1477,1148554809949536449),(1479,66526292525078),(1480,202317723713616),(1483,34155954870292205582065737),(1487,3449189),(1491,1071986469458690235),(1492,981904030073552968),(1495,1121517267924459668),(1499,1153061708514156719),(1500,1603401327533981781),(1501,1153058409979224233),(1504,1148554810352271576),(1505,12988048112296238112800),(1507,8523251547150365376681),(1509,129205368479898),(1510,1387139475112697881),(1514,117661771563207),(1515,227064117125142),(1516,13209017296739560644646),(1518,104465954169001),(1519,9445881505703886545070),(1520,96718234826095758131191840),(1521,7969898772228406386757),(1522,16108044397),(1527,1148554810351952047),(1531,1121515067961442473),(1533,129205368488123),(1534,855784546662473897),(1536,8560262144282467025032),(1537,1148547112495603902),(1540,60755311598650549368701076),(1544,1076484567702298788),(1546,2292152470062705267505270049783812),(1548,8560293671679284551816),(1549,17047617645),(1553,186923151433805),(1557,29319919505400516070268953),(1558,139652204601437),(1559,633898146676441610717519790248),(1561,111225344855148633401073705),(1563,7932955736791659724953),(1565,1153058409375523029),(1567,1085496718383702214),(1569,9372022455321329320094),(1576,1477290084553793604),(1579,12986944724889437282336),(1580,16040845503),(1582,10330460438842279403528),(1583,119860995301469),(1593,1531277205324603421),(1594,14647093112288856678418),(1596,128106796474565),(1599,990910129817329860),(1603,13624737989),(1604,96717644530288697490612249),(1605,10920972421984172711944),(1614,69521462848593783112138902),(1615,11363464596172608577555),(1616,1396146674501804054),(1620,7969952822025031942296),(1622,869297544567750809),(1625,1835104),(1626,9187469457737460916377),(1627,7890624882221308542132586534797318),(1630,231454445838377),(1631,36574175493945281862967337),(1635,140202699579566),(1637,12618036865012607672345),(1639,968391031027835033),(1642,7859182273494592667801),(1644,208913383825453),(1647,210470662272342588258800156676),(1651,1153061708111863998),(1654,554662426678488025538321612936),(1655,132507192090782),(1665,911217564834510601242796285999),(1674,544996034964021289),(1675,140202833617055),(1678,188186231035228624215785734148),(1683,117659959255191),(1688,1121523315305283753),(1695,1148550412104114359),(1696,1148548761762881719),(1698,7932969249239876427929),(1702,186923486978116),(1710,66524212011053),(1714,84628017358724685541613588),(1718,544968543952085028),(1731,1540282755446251587),(1739,1153061706769375391),(1744,1121517267924459716),(1748,1062978719843868847),(1752,1153058409979240617),(1754,534854781291855223646099546248),(1757,66526628192333),(1758,140201558532283),(1761,59380138156105),(1763,8121098308),(1767,1387144423116546068),(1777,1144014372990820409),(1780,11073953900),(1790,1148549312391004318),(1792,824258248953856148),(1794,123709890977964),(1795,544992183921860649),(1799,15772303547),(1803,113262516986039),(1812,7527140881267734954138),(1817,15503868085),(1830,1062978719843958959),(1846,1148554810351902895),(1847,8670983145520625238223),(1849,1144019870548959289),(1852,990912328102043799),(1854,846776247694688277),(1855,815249400095285269),(1858,1013430326977274009),(1859,1013430326977437892),(1876,1058449279075917978),(1877,103366643761306),(1880,8080633281519486935193),(1884,8302025743299115630788),(1887,23891451981),(1891,8892389113150192591044),(1892,71032472495102539003814066),(1893,10330856755609555116052),(1900,1612349146651041871),(1901,53173886739932892382396287346805178400),(1904,8892389109851255054537),(1918,846779546632364196),(1920,71032472495104188405473458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf440a834702c9 0xec12286c913a6 0x13c41828317009e 0xb8405c84e709da) (w 0x2dc48080390006 0x2d9432e80348073 0x9c1df8c00809f 0x1e40b7881d008e)) (q (w 0x14601c82e1003e 0x15611c816f08c5 0x15402383bf004d 0xb8400f80510062) (w 0x6143b140278072 0x9c02180950276 0x9e0128039003e 0x11dc1ff8a290b1d))) (q (q (w 0x237440d89368063 0xea028c25105fa 0x39e40288305062e 0x349c1c983271452) (w 0x212c24a403b823e 0x1a1c3f98a0f1226 0x10b473c8051926e 0xc401d83ff0846)) (q (w 0x13c09085d70baa 0x1d41e6805f023e 0x7c021813b0dfe 0x9c012803905c2) (w 0xee001806a8063 0x212c6a68be30ae9 0x1fcc5078b8f075e 0x248434387fb0f7e)))) (q (q (q (w 0x50c4898cb3126e 0x7c0188db5024e 0xec01c808305c2 0xc601280270bae) (w 0xc40c2813b0141 0x24e41a18bdc8063 0x9c2eb803b05c2 0x254a018c031004a)) (q (w 0x239a027c91f1036 0x24e42ad8c03195a 0x7c0b786d7008e 0x9404a803b05c2) (w 0x15601880270bae 0x15e023816f0dad 0xb8403a813f0dfd 0x24e419f88e680b3))) (q (q (w 0x9c2eb80250076 0xdbc5a4405d80aa 0xd1402387d904a2 0xd6c18b8ea880cb) (w 0x8e410f81c480d7 0xb8400f806500d6 0xe402c80df012e 0x9401385d70076)) (q (w 0x15402e8031012a 0x157c0018560804b 0x7c1708056804f 0xc601281c10276) (w 0x1fec3df884b0add 0x175c01d8cb30082 0x14e40188c190b9e 0xb8406780791066))))) (q (q (q (q (w 0x940e08127003e 0x17c41980508063 0x7c17080cf00f2 0x9bc1b84039804a) (w 0x7c01c886f1552 0xe601281c10276 0xd40b9823f08c5 0x173c1e0840508de)) (q (w 0x732020c059003e 0xc442803b00ee 0x20cc17080cf00f2 0x1560208025003e) (w 0x11bc2038393009d 0xec02a823f006a 0x20cc01c8003110a 0x33c03c805f00b2))) (q (q (w 0x10400f82e1004a 0x15c018802507ae 0xb8400f81c10276 0x146c24a4031804a) (w 0x250c34387f3141e 0x144001891f12a6 0xc427384ed09e2 0x9d41be84628073)) (q (w 0x5bc01282e11812 0x2382020c03900be 0xec3a08939145e 0x302401884f10082) (w 0x94170803900be 0x4e170801f0026 0x1a7200fc121004d 0x1e8c66540258b9a)))) (q (q (q (w 0xe62448ca88063 0x10c09083c916b1 0x122464e89ce8077 0x31445ac4041899e) (w 0xee01d809a8087 0x2832027c18f066d 0x135434d40518ba6 0x18a461740558d9a)) (q (w 0x1663ff892080af 0x166c2dd8627129d 0x15a02ec5c5187e 0x1741e38bd5008a) (w 0x279402a869b09d6 0x1162e286cd15f2 0x156476804d1271 0x15e02a80031095))) (q (q (w 0x12244db405d808a 0x122c719406584a2 0x1c602e806b9272 0xecc1e18cb70df9) (w 0x29d42da89790eda 0x1c74390871b0e3e 0x5c099808d015a 0x222c47a88a31242)) (q (w 0x210c41588cb10ca 0x1a14290851f1752 0x112c01340178006 0x1d64e28c2f06a2) (w 0x5c4718e6d1482 0x189c14b82df1876 0x1c414886c11782 0x1142e289e500ba)))))) (q (q (q (q (q (w 0x54c0118876802f 0x5c03788ec80e3 0x1c616e807080ef 0x1dc038804d1095) (w 0x1362e28045002e 0x11402684e900ad 0x5e00b85c5141a 0x5c16382911271)) (q (w 0x93402e859b16d6 0xa440354017802e 0x1341488054809b 0xbe0178532809b) (w 0x15e3dd87a31615 0x189c73680750d6d 0x15c46b88c30d82 0x17144f281330ade))) (q (q (w 0xb741638017008a 0x23d200bc4b1009a 0x279400b88ff0006 0xc44540178b8a) (w 0x5c02682df112a 0x24842ae8932802f 0x13600b80030d82 0x12244768279129d)) (q (w 0x5c0268055125a 0x6ac0358054802f 0x11465980170a72 0x21940018878802f) (w 0x1362bc8686808b 0x1d0a02bc00300a9 0x17634387f314ea 0x11a035c1330ae9)))) (q (q (q (w 0x1e543ec80719b2e 0x125448940758d8a 0x11c2a687d680ef 0x1fe1628c3680fb) (w 0x2b62040c5990359 0x7847554085865e 0x1ae234806a811f 0x24e4a188ff12a2)) (q (w 0x11a04ac7ff0971 0x1ad435b8bb70246 0x17dc2148410812f 0xe644c040998be2) (w 0x3b64327409b8dc2 0x153c023409d8c2e 0x9e22c8026813f 0x11a04fc54d013d))) (q (q (w 0x1bc403540a18a9a 0x20d468b80a0814b 0x29e00188ac8143 0x2c612981410491) (w 0xe0c05881ef05f5 0x5405040b184a6 0x2ce362819e802b 0x2d61da87a514f1)) (q (w 0x24ca05bc6370599 0x156c4c540b98c72 0x24cc001894e8177 0x2fe16e8960817b) (w 0x250c4568c33121d 0xb9c69840c191fe 0x133c02840c389d2 0x31603c8cec80a3))))) (q (q (q (q (w 0xe1a064c0031269 0x3244a840cb867e 0x321c21985ee8193 0x2f2c62c8b42819b) (w 0x3466168942819f 0x1ae435b8639013d 0xd3c03e40d38d86 0x1f636180d306a2)) (q (w 0x282069ccc717bd 0x1fa050c6cb0fde 0x94405f407f849a 0x13628d804c817f) (w 0xe1206ac00311c1 0xc8a06bc3430592 0x28b406b88150226 0x35e12286c90686))) (q (q (w 0x23b206ec4211b75 0x13a435040d581aa 0x3ce3608db081c7 0x1c65f780bb00e1) (w 0x1b4c122847d12e1 0x39b405d80d281ef 0x18b45ef40bb8d82 0x34fc22c801e81a7)) (q (w 0x2f207dc1bb16fa 0x27a03ec0d500fa 0x3f635b86b5069e 0x122080c6190811) (w 0x24e42a184910a52 0x12603284d500fa 0x63c5fe82150389 0x41e360893880cb)))) (q (q (q (w 0x19540f2820b0dc5 0x17c4c841098c9e 0x44606d89a88217 0x143c2898451008d) (w 0x243a088c11104d6 0x4406240938126 0x295a008c2df09d2 0x1ecc46b40c585b2)) (q (w 0x2bb44a14113925a 0x2634047411592a2 0x46c06f411983c2 0x2d642d384c48237) (w 0x294208fc489099e 0x48e29480db0a92 0x1cba092c5fb147d 0xf444a80930a42))) (q (q (w 0x21e441b88c1049e 0x24e0b183cf1286 0x110c25b853d09ed 0x6426883db125a) (w 0x1bec64f805b112a 0x1bf438084af0dba 0x3d428b852100be 0x211c158830b12fa)) (q (w 0x32fc2348879106e 0xef4049822d0bf6 0xe4c5408395073a 0x32fc476822d1b8e) (w 0x17ec57581150182 0x29ec51e83cf11fe 0x1fe42da8b750fe6 0x1fec3df87f1148e))))))) (q (q (q (q (q (q (w 0x254c4a189510d0e 0x1f242b28d868127 0x1bec3bc801d0746 0x17c1e180af0e02) (w 0x12b415e8133125a 0x20dc758889518fe 0x145c1c9890f10f2 0x122c28f85210a36)) (q (w 0xdb462e84f68183 0x24b409988051786 0x12bc00084cd00e6 0x1de402f801d0746) (w 0x1c0407a86fb0e2e 0x39cc18581250bfe 0x148428f80c11182 0x211c28b80d10a36))) (q (q (w 0x243c4a18879106e 0x1fe45ba87f314ea 0x1efc53987f1148e 0x1a1c3fe86f30ff6) (w 0x3b6a000c39311fe 0x2d8c086803309ee 0x14e421e80a9082e 0x4cc58d805f0aea)) (q (w 0x9b444a8273052e 0x21e441b88471d62 0x125200ec24f0726 0x93c00e891f1cfa) (w 0x58c4608305061e 0x207c4be86ab129e 0x23b449c88870002 0x2dd453987bf0de6)))) (q (q (q (w 0x1fec3fe8a0f147a 0x250c34387f30ff2 0x243c60d88ff12a6 0x3c02000c9510126) (w 0x7619d8e4d081a 0x122c4768e0f129d 0x44c04681a080e7 0xb0402f88ad11ae)) (q (w 0x1c44139829705aa 0x24b44768317049e 0x1cc49c408d82c6 0x125408b88588127) (w 0x13440f80dd03d6 0x283c049891f01a2 0x17ec38387f314ea 0x25444a18879106e))) (q (q (w 0x6000835d12a6 0x269a049cc7319bd 0x1cc02b40a981b6 0x39c39740578006) (w 0x3afc24a86ab0012 0x29d45078a3d0326 0x11434383bd0fe6 0x254c28b8837108e)) (q (w 0x17ec48f81e300ae 0x254470285290006 0x15c0008003033a 0x24c0d440738006) (w 0x1a1c3f98a0f131e 0x6ec31b801e8127 0x345c6fe401f8d6e 0x1b2c3ca86cb166e))))) (q (q (q (q (w 0x43612b81108183 0x2542088c0571271 0x3de2fc85fb01ee 0x378c1558e851129) (w 0x254c14b87b111ae 0xe4c74341138222 0x1a243f98a750b42 0x3dc73780470226)) (q (w 0x4444a985290246 0x24e4245894f11da 0x3b8412b8ec881ef 0x33bc0e88046822b) (w 0x2c3408a833d0676 0x44407b80011dc2 0x3de49c894f11da 0x103c58680a9008d))) (q (q (w 0x95c00e8465081a 0xdfc00041158b3a 0x16841c98e870efa 0xafc34487f314ea) (w 0x159c46085e1112a 0x4444a980f7115a 0x253c49c81150bf2 0x14a475c40f791da)) (q (w 0x1ec1c9837f0002 0x29cc13985a1011a 0x1fec0b18a7512f2 0x1a4440f87f30fe2) (w 0xc5c1278895057e 0x122c2b388c10bc2 0x253c47681150bf2 0x23608889531272)))) (q (q (q (w 0x2ba08bc2d50e21 0x9744b280ab020a 0x424355846107a6 0x2f346ae87ad1302) (w 0x44c13040ab856e 0x12bc1c1805f060a 0x14a427182e10286 0x38a2057c2390676)) (q (w 0x2544763837f01b2 0x230405788950156 0x2b840b18393022e 0x2dd453985a30b42) (w 0x1fec53a8a3d14f6 0x211c43c87f30ff2 0x17e4247835d106e 0x243c0888953022a))) (q (q (w 0x158c04688ad01ee 0x11c19d81df040a 0x122c4a785291cde 0x2ae47689390246) (w 0x11c05581130d11 0x122c29481231cde 0x254c49c894f11da 0x23604688ad0222)) (q (w 0x14c406c831b0219 0x454046800106fe 0x253c47681110916 0x24c68e408d9272) (w 0x6a402683a103d6 0x17e41bf80e1103e 0x254c41b884710f2 0x1a9c6b640938222)))))) (q (q (q (q (q (w 0x1fcc53a86a50b46 0x36404740ab8d0e 0x23b4057c9390636 0x2a43f440d9929e) (w 0x16745868035003a 0x24e400ec465081a 0x235c05588c0806b 0x125401a8253049e)) (q (w 0x36434387f3141e 0x250c00080d10126 0x4444a9884710f2 0x247c4a788ed06ba) (w 0xcf43024035811a 0x24e68a88ac811b 0x39bc3948de916b5 0x16742fc8029131a))) (q (q (w 0x185404940a983c2 0x7f45a1894900e6 0x235c023840f1cde 0x2a45fd83390676) (w 0x1ce088895306fe 0x7f45a18ae51291 0x2fec04781650a16 0x16bc4a4409382ee)) (q (w 0x263430a87290c66 0x26bc0b081770126 0x1a1c40f87f902c6 0x95c2ce81e100e6) (w 0x23408889530bf2 0x253c01a80af1272 0x95c00e403591da 0x253c49c80af006a)))) (q (q (q (w 0x1f4088401d91da 0x1ce0b7803c806b 0x1c22046c29903b1 0x160228005001a) (w 0x202006c5231845 0x24c2040c5cd0c62 0x7840f940938b5a 0x20e466340a9931a)) (q (w 0x2ae18b824f06ea 0x2be42380031085 0x4c05380131145 0xaa400188ca81a3) (w 0x34415488d701a2 0x232c00188d681a3 0x3861288cd481b3 0xa4213897b1265))) (q (q (w 0xe9425584af0cfa 0x94413880e116ca 0xc16b84e700f2 0x35418b80ca81c3) (w 0x32e16b81430d96 0x93c19f841504e9 0x17c07bc0d5062e 0xc42589131446)) (q (w 0x7407082d70196 0x114404c40cb81a2 0x47401340998bee 0x34602286fc804f) (w 0x1c02070c0451301 0x2bc19a4105808a 0x114385410d808a 0x1144b24113815e))))) (q (q (q (q (w 0x2bc36e4115815e 0x48e0578c14822f 0x79a092c0450f59 0x15f2093c0af008a) (w 0x2bc0054129808a 0x11468e400b808a 0x1140578008826b 0x4de0578ac08013)) (q (w 0x4ee057804509ed 0x4f602280af04cd 0x3a09fc0450e5d 0x1d7a007c0af008a) (w 0x26a0a0c045015e 0x40204dc045015e 0x422057c0af008a 0x29e44824045808a))) (q (q (w 0x7841f741019262 0x51630c825a8213 0x51e4a98a531291 0x2f940a4c59d0be9) (w 0xcc017414b8bf2 0xce0be80b4805f 0x267419786ed0221 0x17c7658040829b)) (q (w 0x31e408f414f975e 0xec020411f8862 0x44c39a81808077 0x55607588b88083) (w 0x7a0abc19714f1 0x7e03a807d0686 0x21f4090811d07b1 0x2ea44894121869a)))) (q (q (q (w 0xce019892082b3 0x35473680d30d69 0x23d41718a5681a7 0x24d42fd897d0222) (w 0xfc07988ca82b7 0xc4447a830b0222 0x1e5c3a9880902b6 0x1b424a803f8f3a)) (q (w 0x2e1449a40f38bae 0x12643cc89a30622 0x56e03680f3120a 0xc2c2e98b111269) (w 0x23d43cb8809007e 0x3cc482849902b6 0x232449a403f80da 0x24d4037893880db))) (q (q (w 0x3ce01f88b91192 0x56e08880810179 0x232c04a80ed0251 0x58c02f80631c02) (w 0x1e8c3e985a3092a 0x28c4158b9f0f2e 0x48a031c53d0bf6 0x5145888cd9061e)) (q (w 0x1eec3f388090aea 0x4cc415853d00c6 0x1bbc52740638bf6 0x1eec06a834d0f46) (w 0x18c6158b151196 0x23d449a815b1262 0x24840888a5700de 0x299c27584d9125e)))))))) (q (q (q (q (q (q (q (w 0xb7407989050bae 0x248201fc03f1172 0x2cec4824063972e 0xfc44585fb1b86) (w 0x24d204ac035125e 0x25604a80ed820e 0x402079c6c10221 0x34c080c0810a72)) (q (w 0x202458889351266 0x124c3c98797148e 0x2aa4482839f1242 0x44401f888b012a) (w 0x21fc03641298616 0x2aa4482812909ba 0x1b601f888b012a 0x23d408880750179))) (q (q (w 0x4041ba407580da 0x1e4c52380d51266 0xe7c03a89210926 0x222c04a8aa9120a) (w 0x1b447a8111007e 0x24c4031893480db 0x22e40258bbb1672 0x254554890500da)) (q (w 0xfc4458035125e 0x2ca457e8ac4807f 0x24d408883b50bf6 0x1384031c92f0097) (w 0x1a7c5dd89211262 0x241416e8a37004a 0x9601f891302a6 0x2b84588830f01c1)))) (q (q (q (w 0x4f41168a75147a 0x1b62fd8133014a 0x1b44458079017d 0x2ca44f9853d015e) (w 0x44436288f50bf6 0x11a4012882b076a 0x244c0a98905125e 0x204499406d807e)) (q (w 0x2061ae86d900eb 0x24d40368931004a 0x23d4362811080db 0x2484012806d012b) (w 0x1b60128107006a 0x23840b183051df9 0x2e7c51e8a611622 0x9d2052c7bb0f72))) (q (q (w 0x6fc218853301fe 0x446678079196a 0x23d4052806b1116 0x24d449781110d8a) (w 0x14424480491476 0x54c482802500da 0x4601f891305ba 0x133c6d087df0a65)) (q (w 0x38405740258912 0x2b844f1812b0262 0x2fda024c5fb027a 0x1b634289051752) (w 0xbc452842714dd 0x18544908da1004a 0x20ac57680491266 0x44403e892f0bf6))))) (q (q (q (q (w 0x27408a4025926a 0x2014034809b0666 0x222c4658dcf193e 0x1b42f28b55052e) (w 0xe4c01289051752 0x1bcc2ff85a1028a 0x2e7c30787d316ea 0x2024405880f147a)) (q (w 0x24bc47a830b12fa 0x20ac088807d0d8a 0x22e401f89130d0a 0x9649a85fb0022) (w 0x158c01280811261 0xd44974025812a 0x38a012c025005f 0x3cc012403585ce))) (q (q (w 0x34c29c8b16804b 0x24842708939125e 0x30ec34d88f51196 0x222c2e983111b62) (w 0xfc48980250336 0xa04030800e8093 0xc409c8ac31942 0x1eec38f87590f46)) (q (w 0x23d4465805900d6 0xa5c17182d1125e 0x1a6c34e892109c2 0x22e40ce882b1876) (w 0x24d40cd888b0022 0x940d789050092 0x47a007c03f1226 0x28dc01c814f05a2)))) (q (q (q (w 0x17340cd81af099e 0xe402589208073 0x1ac09987bb0e3e 0x24d400888b9055e) (w 0x3c2e689310092 0x66c44581af120a 0x4601f8913004a 0xb8c51b80631241)) (q (w 0x1242b1801111ea 0x244c01281af120a 0x3c2e68931007e 0xabc6e7400f805e) (w 0x1f34362875311ea 0x3b42fd85a10222 0x36845d7839300be 0x12008c00f0a2e))) (q (q (w 0x1e8c2ff80ad0466 0x2e42012cb9f0e3e 0x8b409d81230c2e 0x943b687e706da) (w 0x16404683310666 0x2484051882b1196 0x9618582af0266 0x1afc0bb85390169)) (q (w 0x35430a8053069a 0x94168806d158a 0x23d428f85210bf6 0x41c49a81110d8a) (w 0xbc0088921001e 0x440ad89308023 0x9603a89388023 0x315c57589030275)))))) (q (q (q (q (q (w 0x11a42fd87bb0fce 0x23d449a81330062 0x148449c86c500de 0xbc007882b0a3e) (w 0x1b401289311196 0xc600888b905ba 0x94018803b1241 0x4445c81530146)) (q (w 0x331c3c38042804b 0x168403281110f96 0x24d41c984690bf6 0x3c28b80511b42) (w 0x3e2018c2dd00da 0x9401889390316 0x22e405181530046 0x2b2008c02f0022))) (q (q (w 0xccc1e18c57000a 0x1edc3b4871b0662 0x4cc172808d0f86 0x147c290892100b2) (w 0x174c1888c3b11ea 0x241401780a3001e 0x232c14e8011035e 0x12011c15b1262)) (q (w 0x2f8409680ad0a7a 0x17fc2108c570ae6 0x1f0c3db87690e36 0xa7405187ff05ca) (w 0x1609984691196 0x98c097859f0089 0x342012c29d1aca 0x940308069022e)))) (q (q (q (w 0x17fc2108b73072a 0x1f8c3a4871b0efe 0x248417280050f86 0x8c49a84690076) (w 0x3c0ce882b1196 0x56c498802f0146 0x22e400881af120a 0x8e1a680d4800b)) (q (w 0x8c5a085fb1589 0x28dc49a89210222 0xbc00282d11b62 0x24c400881af120a) (w 0x2b1449a400582b6 0x9619f80d48047 0x9447a813302ad 0x18545a086b50a72))) (q (q (w 0x11a408885fb0046 0x2eec51b89351242 0x56c498800505ba 0xbc00881af120a) (w 0x248429e8a78800b 0x2bac1c9813b1b42 0x2e7c3d18b750b42 0x17ec41587bb0f7a)) (q (w 0x6437d81128023 0x15cc41783db0256 0x332011c469076a 0x692012cda10b3a) (w 0x4ec37b8aeb0032 0xed4011853d021a 0x185c00880251242 0x20ac30a80bd0c32))))) (q (q (q (q (w 0x24c459d8517033a 0xb9c03684690186 0x148428f86c511ea 0x24d40cd85fb001e) (w 0x1444580350ba6 0x1f9c3e38da08023 0x445628aed1242 0x1b400785170bf6)) (q (w 0x24d4061893105ce 0x1444580350ba6 0x152002c02f0222 0x14007884b00fa) (w 0xcc6158158800b 0x34c05d85391242 0x1a6c44588cb01aa 0x228c34281b7101a))) (q (q (w 0x1b0403e892f000a 0x3e00b89311272 0x331c09080331195 0x228c5db80d30a72) (w 0x24c449c86c1000a 0x3c2e88905002e 0x1c2007c8f501aa 0x4649c800f0d82)) (q (w 0x248407d802d1195 0x1f400288a30022 0x174448280171262 0x4649c800f018a) (w 0x262405e85391715 0x2ce4489884b1242 0x2414008888b0056 0x24c400780c50ba2)))) (q (q (q (w 0x24e4360807d002e 0x24cc11880d4801f 0x25e40a640119272 0x3ac2e287491262) (w 0xd3422588cb185e 0x1adc06a8bb7012e 0x24e4360862114b6 0x4447a82ad02ce)) (q (w 0x14451800f1172 0x9c059400f817a 0x1f451783750156 0x2fea008c2d90d8a) (w 0x167403d81190236 0xc142d1816304e6 0x16740544017849e 0x9c402f80768033))) (q (q (w 0x22e40b1824f05be 0x228c5cf8cbd0b46 0x3c49a85fb000a 0x24e403e884b01aa) (w 0x4dc22f88ca8047 0x3bc136893102a2 0x22e4182824f05be 0x20ac404897d0d56)) (q (w 0x1f449780051146 0x3c49a85fb1272 0x8a012c0d511ea 0x1f442580250f2e) (w 0x64c3f240239272 0x9e2fd8aeb073e 0x212c01380231209 0x24e403e892f1226))))))) (q (q (q (q (q (q (w 0x1445188f5045e 0x2572011c00f126a 0x22e40b1824f05be 0x228c5cf8cbd0b46) (w 0x3c49a85fb000a 0xda2011c02301aa 0x185406a80bd010a 0x942b586a9160e)) (q (w 0x24bc1178aeb120a 0x1f401187e70f92 0x3c49a85fb1272 0x1db400288a311ea) (w 0x368449040238046 0xebc28b8565096a 0x2ea400b83ff0d56 0x8406a80bd0d0a))) (q (q (w 0x1dac51e87a30046 0x16841c98cbd1172 0x2c1c30a876d173e 0x2bac48287c908ba) (w 0x24bc2fd876f16ea 0x23d4117893900fa 0x3c49a80051146 0x1aac73f8494802f)) (q (w 0x93c00b89131096 0x28f42d188b902c6 0x1dac5cf8797197a 0x1f400288a30eda) (w 0x3c49a85fb1272 0xcbc5fd401781aa 0x5c3b98c89060a 0x8bc06a80231116)))) (q (q (q (w 0x24bc00288a311ea 0x2f4007807d126a 0x49c46540179272 0x2cc3188931003e) (w 0x3c49a80051146 0x24e400b8b8b0d8a 0x352002c0d5017a 0x5c00288b90022)) (q (w 0x3f449c40059272 0x24e408580f6801f 0x244c42586870fe6 0x2782008c005126e) (w 0x2b6200bc5af0936 0xc7c00c401f869a 0x860c581088033 0x2014082805b18e9))) (q (q (w 0x1fc44bc83070c7e 0x29ec13087fd0de6 0x2c2011c2a50fe6 0xc5c19c83870da6) (w 0x392012c143058a 0x18840074027861e 0x3e49c89330d8e 0x25e4199800706cd)) (q (w 0xae3fe86f30fe2 0x454327843b0125 0x11aa016c5a9015e 0x1954086878d170a) (w 0x38424d822d0c2e 0x20ac62f802b005a 0x29d448985250a46 0x1fe45ba8145135e))))) (q (q (q (q (w 0x1449b86890fe6 0x29c451402f8bf6 0xce12b857e8063 0x24413f810f14f9) (w 0x25240018930806b 0x2f1c04f817717b2 0xd3416187b1051a 0xd40054039849e)) (q (w 0x32c5dc4035854a 0xa9445c888b11ea 0x1449b829f0556 0x125201dc27714ea) (w 0xb1413a805f0d52 0x1fcc507830502c6 0xfe00289370d0e 0x10e00681eb027d))) (q (q (w 0x10fc645817d0c39 0x10c58387c91632 0x3843ed86f90036 0xec47a830f01a2) (w 0x3401f88cb0196 0x2e1c5ba8a4d120a 0x1a1c3f987f9141e 0x1449b882b0bf6)) (q (w 0x36051825903d6 0x6e49980a11271 0x4d2007c00f11c1 0x212c1d0849501ce) (w 0x2c1201dc82b1226 0xc14006891300e6 0x14470824f06ba 0x8bc0c1400d82c6)))) (q (q (q (w 0xccc398836b04fa 0x18740a087e1000e 0x2dd415285fb1a06 0x1bcc3f889790ff2) (w 0x1449b868f0ffa 0x2c1c3e4843f000f 0x1a3c3fc8b750bf6 0x1b6a01fc005126e)) (q (w 0x2b5467381df013e 0x60c13e832f0d7e 0x93c0b5872b0e1e 0x339a021c59904b2) (w 0x8c2b1832f0db6 0x240748421024a 0x22e418580f512fa 0x192c2d185a10086))) (q (q (w 0x29d447082a506ba 0x1fc44bc87f3147a 0xdc30a803f1262 0x8b441589391266) (w 0x17ec003843f0caa 0x24dc34787f916ea 0x18c40214007800a 0xd742d189331272)) (q (w 0x25e43f98a75054a 0x8ac24d803f0fe2 0x1fe45ba80070ca2 0x17ec47089310d1e) (w 0x8e3258005126e 0x2407481230249 0xc2c07a897d0056 0x168401184171172)))))) (q (q (q (q (q (w 0x19445c8822b0b46 0xa942fd80070936 0x1fcc51e8a751056 0x24dc34787f916ea) (w 0x3a40054007800a 0x29d415285ff01ea 0x2743f889790fe6 0x1fe45ba85fb135e)) (q (w 0x15ac29340098d1e 0x1934247836d004e 0x1cb40048017005e 0x1aa4015802d0e2a) (w 0x1bcc4d78b75054a 0x168c3fc80670ffa 0x29d400385a1082e 0x1449b868f0fe6))) (q (q (w 0xccc08a400b8bf6 0xc3c09f80e1133a 0x2c5888cd912fa 0x28f4152882b082e) (w 0x168403387f112f2 0x1fe45ba89af013a 0x1fcc53a80070b46 0x1449b85fb0d1e)) (q (w 0x25f4187813e8017 0x21a00bc5fb1622 0x1aa4015802d0012 0x2dd451e82a5002e) (w 0x168c3fc8067135e 0x17ec34787f314ea 0x222c044810c8013 0x5ac006827f0e56)))) (q (q (q (w 0x2c444be835f1172 0x195411680090842 0x9dc415800b0f92 0x1fc44bc8a3d054a) (w 0x2dd44d7809d00ce 0x29d400385a30ff2 0x24dc2fd868f0fe6 0x131c49b4007800a)) (q (w 0x2f5c6014009800a 0x1a1c04180470fe2 0x94c0278a970682 0xa5c47089390672) (w 0xad445182b111ea 0xadc445829f1196 0x24cc00289371242 0x3600d88ca8017))) (q (q (w 0xa5c0058d4511c1 0xa7c46582b111ea 0x1449b82b71116 0x174388400b9172) (w 0xa5c0028937002f 0x23d200dc8e10016 0x1449b82bd002e 0x238200bc00b052e)) (q (w 0x24e2011c00b0bc2 0x8e005802301ae 0x23d415e80731115 0x93400289370046) (w 0x1d0c01e40238016 0x5c47040278016 0x1fcc53a80271116 0x93401189350d0e))))) (q (q (q (q (w 0x5e0058005126e 0x23d444585e101a9 0x232c15282ab0047 0x2c49b8017004f) (w 0x1b241c24017800a 0x238449c8317067e 0xa5c2fd8935048a 0x7ac01d402b8016)) (q (w 0xac026881f0326 0x212c005825911ea 0x24dc34387f3141e 0x24bc00280171226) (w 0xc140b1808a8057 0x1fcc507804d103e 0x1bbc490402d8d0e 0x2ba403f828f0a72))) (q (q (w 0x17ec49a8939069a 0x222c470824d005a 0xac15282bd1196 0xa5c34387f1148e) (w 0x5c489884b0016 0x5e0028937125e 0xaac47a80131115 0x4e0028937054a)) (q (w 0xaec47a80230021 0x24dc00b88a3057e 0x460058297000a 0x222c47a80251195) (w 0x228c15f82bb0552 0x24d200bc005126e 0x24143d7839f1b8e 0x24e2011c143062e)))) (q (q (q (w 0x1a1c3fc89af0072 0x4400b8005126e 0x8c47a40258016 0x9446582a50026) (w 0x4400b8005126e 0x3447a40138016 0x4c44582bd0556 0x3540088005126e)) (q (w 0x24dc00a8026801b 0x1ca009c6c7000a 0x228c465888b049a 0x24dc15d82a5057a) (w 0x4c49c4015800a 0x34489801511ea 0x23d2008c00b0022 0x3448980150036))) (q (q (w 0x2e00889350016 0x3649c80c11265 0x4649c80b9013d 0x23d446580071269) (w 0x7c4994013801a 0x4c49c801111c2 0x3c49a4011801e 0x3447a88cb000e)) (q (w 0x35043188932800f 0x1c008893911c2 0x294c08180408027 0x350430a80b71402) (w 0x19c49c809d11c2 0x17ec0048b75135e 0x23d413b80110016 0x24dc4988935001a))))))))) (q (q (q (q (q (w 0x4c0078933000a 0xc3c3554007800e 0x198c36d40098a4a 0x2642f88a8d018e) (w 0x2d0c0f0833f1b7a 0x1674003800515b2 0x1e49c88e10c62 0x2f2c08e80f101bd)) (q (w 0x2382006c8e117f6 0x5dc53081630066 0x185431085af126a 0x342ce89390d7e) (w 0x1fe44d787f314ea 0x1c498800b0d12 0x552006c005126e 0x5dc019816302de))) (q (q (w 0x23d4703827d1146 0x3541a6833f1196 0x1449b832f0b3a 0x25e43f98a7b0016) (w 0x24dc005868b0fe2 0x340038931000a 0x2e9a002c9331272 0x4444a940078b3a)) (q (w 0x362ce80328017 0x12007c0b71885 0x33c476401180ae 0xa404740138006) (w 0x4c28881e10292 0x261a009c00311da 0x1a3c3f88a2712f2 0x36400588ff1182)))) (q (q (q (w 0x560018011040e 0xc1455880470696 0xc046d4832f02ea 0x17a42f585e30606) (w 0x95c009840d081e 0x52009c00311da 0xc476859d03c2 0x2f2c2078e16802b)) (q (w 0xc00e40179686 0x5c19780148037 0x6c18282571796 0x6400188ed0026) (w 0x4c00188ed0036 0x4e00188ed011e 0x66401882bb028d 0x3401088ff02ee))) (q (q (w 0x7fc005801d001e 0x95c01488a517f6 0x4c06d8cef0c2a 0x36008800311da) (w 0x126c21c803511ad 0x1a6401080dd0012 0x29d451e8b7512f2 0x1fe43f8803102c6)) (q (w 0x1a1c50083bd0fe6 0x7448f892d11fe 0x1234245861504ae 0x4c06d8cef0192) (w 0x142c0a5800311da 0x36c677800b03c2 0x2600188ed0026 0x39bc023805d1821))))) (q (q (w 0x24000800b0b3a 0x36c67780c904ae 0x4400188ed0026 0x141400681488003) (w 0x23b400981e10002 0x385c1ac40018006 0x1c2f3840f02ea 0x167400085f715aa)) (q (w 0x4c06d825703c2 0x2f4002800311da 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h81 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),Z1848,(R u62 Z2767 62)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4017,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R (R Z1346 u25 25) u59 59),Z2060,(R u121 Z2944 121)⟩,⟨⟨Z682,Z4102,Z682,Z682⟩,(R Z1479 u125 125),Z2307,Z3375⟩,⟨(R Z919 u17 17),Z1629,Z2470,Z3653⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z3911 u29 29),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2834⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4038,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1380,Z2158,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),(R Z4123 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,(R u62 Z2345 62),Z3436⟩,⟨Z954,(R u50 Z1710 50),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3959,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u7 Z1976 7),Z2854⟩,⟨⟨Z567,(R Z4062 u63 63),Z567,Z567⟩,Z1402,(R Z2217 u123 123),Z3295⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,Z1566,(R (R Z2408 u45 45) u63 63),Z3514⟩,⟨Z994,Z1778,(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨Z424,Z3995,Z424,Z424⟩,(R (R Z1292 u25 25) u58 58),Z2017,Z2895⟩,⟨⟨Z633,(R (R Z4081 u29 29) u45 45),Z633,Z633⟩,Z1418,Z2261,Z3319⟩,⟨(R u81 Z840 81),Z1595,Z2433,Z3602⟩,⟨(R u81 Z1048 81),Z1829,(R Z2699 u114 114),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3876,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R (R (R Z1876 u5 5) u45 45) u53 53),Z2782⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,Z1356,(R u121 Z2093 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4107,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2317,Z3384⟩,⟨(R u81 Z925 81),Z1637,Z2479,Z3663⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1168,(R u70 Z1941 70),Z2838⟩,⟨⟨(R Z550 u44 44),(R Z4043 u53 53),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1384,(R Z2166 u122 122),(R u62 (R u61 Z3168 61) 62)⟩,⟨⟨Z746,Z4128,Z746,Z746⟩,(R Z1531 u126 126),Z2356,Z3472⟩,⟨(R Z974 u52 52),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2594,Z3724⟩⟩,⟨⟨⟨Z315,Z3980,Z315,Z315⟩,Z1212,(R u71 Z1991 71),Z2858⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1406,(R Z2222 u123 123),Z3299⟩,⟨⟨Z789,(R Z4157 u63 63),Z789,Z789⟩,Z1571,Z2412,Z3563⟩,⟨Z1000,(R (R Z1795 u67 67) u97 97),Z2680,Z3780⟩⟩,⟨⟨⟨Z433,Z3999,Z433,Z433⟩,Z1307,Z2028,Z2900⟩,⟨⟨(R u6 Z651 6),(R Z4086 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,Z2265,Z3328⟩,⟨(R u50 Z863 50),(R Z1611 u64 64),Z2444,Z3614⟩,⟨(R u6 Z1073 6),Z1833,Z2738,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),(R (R Z1900 u69 69) u97 97),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,(R Z1372 u123 123),Z2135,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4113,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1499 62),(R Z2326 u125 125),Z3390⟩,⟨Z931,(R (R Z1661 u41 41) u49 49),Z2484,Z3696⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3929 u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1184,(R u70 Z1949 70),Z2843⟩,⟨⟨Z554,(R Z4049 u29 29),Z554,Z554⟩,Z1388,Z2170,Z3247⟩,⟨⟨Z755,(R Z4134 u45 45),Z755,Z755⟩,Z1539,Z2362,Z3498⟩,⟨Z982,Z1748,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3752⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3987 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u81 Z1251 81) 121),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z578,(R Z4072 u53 53),Z578,Z578⟩,Z1410,Z2253,Z3309⟩,⟨⟨(R u81 (R u65 Z824 65) 81),(R Z4164 u63 63),(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1576,Z2419,Z3569⟩,⟨Z1032,Z1806,Z2690,Z3786⟩⟩,⟨⟨⟨Z442,(R Z4005 u53 53),Z442,Z442⟩,(R Z1319 u122 122),Z2042,Z2906⟩,⟨⟨(R u70 Z667 70),Z4091,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1427,Z2269,Z3337⟩,⟨(R u81 Z876 81),Z1618,(R Z2459 u64 64),Z3619⟩,⟨(R u70 Z1089 70),Z1838,(R Z2748 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨Z162,Z3903,Z162,Z162⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2813⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,Z1376,(R (R Z2143 u44 44) u58 58),Z3098⟩,⟨⟨(R u71 Z723 71),(R Z4118 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,Z2340,Z3417⟩,⟨(R u81 Z939 81),(R u50 Z1699 50),(R u121 Z2525 121),Z3712⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3940,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,Z1958,Z2847⟩,⟨⟨Z560,(R Z4054 u45 45),Z560,Z560⟩,Z1392,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z766,(R (R Z4139 u45 45) u63 63),Z766,Z766⟩,Z1561,Z2382,Z3506⟩,⟨Z988,Z1760,Z2639,Z3759⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3991,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R u71 Z2004 71),Z2890⟩,⟨⟨Z616,(R Z4077 u29 29),Z616,Z616⟩,Z1414,Z2257,(R Z3314 u126 126)⟩,⟨(R u81 (R u65 Z832 65) 81),Z1585,Z2424,Z3575⟩,⟨Z1039,(R (R Z1823 u44 44) u52 52),(R Z2694 u114 114),Z3792⟩⟩,⟨⟨⟨Z463,(R Z4013 u63 63),Z463,Z463⟩,Z1330,Z2049,Z2910⟩,⟨⟨(R u70 Z674 70),Z4096,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2274,Z3352⟩,⟨Z903,Z1625,Z2464,Z3635⟩,⟨(R u70 Z1097 70),Z1842,Z2753,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3873,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1105,Z1849,(R u62 Z2768 62)⟩,⟨⟨Z474,(R Z4018 u29 29),Z474,Z474⟩,(R Z1347 u59 59),Z2061,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z686,Z4103,Z686,Z686⟩,(R Z1480 u125 125),Z2309,Z3376⟩,⟨(R Z921 u17 17),Z1634,Z2472,Z3654⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3913,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2835⟩,⟨⟨Z527,(R Z4039 u45 45),Z527,Z527⟩,Z1381,Z2161,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z732 71),Z4124,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R u62 Z2346 62),Z3437⟩,⟨Z963,Z1715,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3719⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3961 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R u7 Z1977 7),Z2855⟩,⟨⟨Z568,(R Z4063 u29 29),Z568,Z568⟩,Z1403,(R Z2219 u123 123),Z3296⟩,⟨⟨Z784,(R Z4146 u63 63),Z784,Z784⟩,Z1567,Z2409,Z3546⟩,⟨Z995,Z1780,(R Z2646 u123 123),Z3775⟩⟩,⟨⟨⟨Z425,Z3996,Z425,Z425⟩,(R (R Z1293 u25 25) u58 58),Z2019,Z2896⟩,⟨⟨(R u6 Z644 6),(R Z4082 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,Z2262,Z3320⟩,⟨Z845,Z1601,Z2435,Z3609⟩,⟨Z1057,Z1830,Z2729,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),Z1880,Z2783⟩,⟨⟨Z481,(R Z4023 u45 45),Z481,Z481⟩,Z1360,(R u121 Z2096 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4108 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 Z1494 62),Z2320,Z3385⟩,⟨(R u81 Z926 81),Z1638,Z2481,Z3670⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3921 u45 45),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1172,(R u70 Z1944 70),Z2839⟩,⟨⟨(R Z551 u44 44),Z4044,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1385,(R Z2167 u122 122),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z749,Z4129,Z749,Z749⟩,(R Z1532 u126 126),Z2357,Z3488⟩,⟨(R Z975 u52 52),(R (R (R Z1743 u66 66) u97 97) u114 114),Z2613,Z3743⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3982,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1214,(R u71 Z1993 71),Z2859⟩,⟨⟨Z575,(R Z4068 u45 45),Z575,Z575⟩,Z1407,Z2250,Z3300⟩,⟨⟨Z790,(R Z4158 u53 53),Z790,Z790⟩,Z1572,Z2414,Z3564⟩,⟨Z1001,(R (R Z1796 u67 67) u97 97),Z2681,Z3782⟩⟩,⟨⟨⟨Z434,Z4000,Z434,Z434⟩,Z1312,Z2033,Z2902⟩,⟨⟨(R u6 Z653 6),(R Z4087 u29 29),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1423,Z2266,Z3331⟩,⟨(R Z866 u17 17),(R Z1612 u64 64),Z2450,Z3615⟩,⟨(R u6 Z1074 6),Z1834,Z2742,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R (R Z1901 u69 69) u97 97),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,(R Z1373 u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3095⟩,⟨⟨(R u71 Z717 71),(R Z4114 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 Z1500 62),(R Z2327 u125 125),Z3410⟩,⟨Z933,Z1693,Z2485,Z3707⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3931,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1186,(R u70 Z1950 70),Z2844⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,Z1389,Z2188,Z3257⟩,⟨⟨Z758,(R (R Z4135 u45 45) u53 53),Z758,Z758⟩,Z1540,(R Z2379 u126 126),Z3500⟩,⟨Z984,Z1751,Z2621,Z3756⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3988 u29 29),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1255 121),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,Z1411,Z2254,Z3310⟩,⟨⟨(R u81 (R u65 Z826 65) 81),(R Z4166 u63 63),(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1578,Z2420,Z3570⟩,⟨Z1034,Z1812,Z2691,Z3787⟩⟩,⟨⟨⟨Z443,(R Z4006 u53 53),Z443,Z443⟩,(R Z1320 u122 122),Z2043,Z2907⟩,⟨⟨(R u70 Z668 70),Z4092,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2271,Z3339⟩,⟨Z882,Z1619,(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨(R u70 Z1091 70),Z1839,(R Z2750 u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨Z163,Z3905,Z163,Z163⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z4034 u29 29),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1377,Z2144,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4119,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1510,(R u62 Z2341 62),Z3432⟩,⟨(R Z949 u67 67),(R u50 Z1701 50),(R u121 (R u81 Z2529 81) 121),Z3713⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3951 u29 29),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R u7 Z1965 7),Z2849⟩,⟨⟨Z562,(R Z4058 u53 53),Z562,Z562⟩,Z1393,(R (R Z2195 u44 44) u59 59),(R Z3261 u125 125)⟩,⟨⟨Z771,Z4141,Z771,Z771⟩,Z1562,Z2387,Z3509⟩,⟨Z990,Z1763,(R Z2641 u123 123),Z3760⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3992,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1283,Z2005,Z2891⟩,⟨⟨Z622,(R Z4078 u29 29),Z622,Z622⟩,Z1415,Z2258,(R Z3316 u126 126)⟩,⟨(R u81 (R u65 Z834 65) 81),Z1586,Z2425,Z3577⟩,⟨(R u81 Z1041 81),(R (R Z1824 u44 44) u52 52),(R Z2695 u114 114),Z3818⟩⟩,⟨⟨⟨Z466,(R Z4014 u63 63),Z466,Z466⟩,Z1339,Z2051,Z2911⟩,⟨⟨(R u70 Z676 70),(R Z4097 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2275,Z3353⟩,⟨Z905,Z1626,Z2466,Z3641⟩,⟨(R u70 Z1099 70),Z1845,(R u62 (R u50 Z2764 50) 62),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,Z1850,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z477,Z4019,Z477,Z477⟩,Z1349,Z2062,Z3052⟩,⟨⟨(R u7 Z691 7),(R Z4104 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2311,Z3380⟩,⟨Z923,Z1635,Z2473,Z3656⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3915,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1158,(R u70 Z1938 70),Z2836⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,Z1382,(R Z2164 u122 122),(R u62 (R u61 Z3166 61) 62)⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,(R Z1529 u126 126),(R u62 Z2348 62),Z3439⟩,⟨Z972,Z1730,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3969 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,(R u7 Z1978 7),Z2856⟩,⟨⟨Z569,Z4064,Z569,Z569⟩,Z1404,(R Z2220 u123 123),Z3297⟩,⟨⟨Z786,(R Z4153 u53 53),Z786,Z786⟩,Z1569,Z2410,Z3550⟩,⟨Z998,Z1789,Z2678,Z3776⟩⟩,⟨⟨⟨Z428,(R Z3997 u45 45),Z428,Z428⟩,(R Z1295 u58 58),Z2022,Z2897⟩,⟨⟨(R u6 Z648 6),(R Z4084 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,Z2263,Z3321⟩,⟨(R u50 Z858 50),(R Z1609 u64 64),Z2437,Z3610⟩,⟨(R u6 Z1069 6),Z1831,Z2733,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z1886,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,(R Z1370 u123 123),(R u121 Z2102 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 Z1496 62),(R Z2323 u125 125),Z3386⟩,⟨(R u81 Z928 81),Z1639,Z2482,Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3923,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1178,(R u70 Z1946 70),Z2840⟩,⟨⟨(R Z552 u44 44),(R Z4047 u63 63),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1386,(R Z2168 u122 122),Z3245⟩,⟨⟨Z751,(R Z4131 u63 63),Z751,Z751⟩,(R Z1533 u126 126),Z2359,Z3489⟩,⟨(R Z976 u52 52),(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3746⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1246 121),(R u71 Z1994 71),Z2869⟩,⟨⟨Z576,Z4069,Z576,Z576⟩,Z1408,Z2251,Z3307⟩,⟨⟨Z791,(R Z4159 u53 53),Z791,Z791⟩,Z1573,Z2416,Z3566⟩,⟨Z1002,(R (R Z1798 u67 67) u97 97),Z2682,Z3783⟩⟩,⟨⟨⟨Z437,Z4003,Z437,Z437⟩,(R Z1317 u122 122),Z2034,Z2903⟩,⟨⟨(R u70 Z661 70),(R (R Z4089 u29 29) u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1424,Z2267,Z3333⟩,⟨(R u81 Z872 81),(R Z1613 u64 64),(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R u6 Z1077 6),Z1835,Z2745,Z3831⟩⟩⟩,⟨⟨⟨⟨Z141,Z3899,Z141,Z141⟩,(R u71 Z1144 71),Z1905,Z2806⟩,⟨⟨Z507,(R Z4031 u63 63),Z507,Z507⟩,(R Z1374 u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3096⟩,⟨⟨(R u71 Z720 71),Z4115,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1502 u29 29),(R Z2328 u125 125),Z3413⟩,⟨(R u81 Z935 81),(R u50 Z1696 50),Z2486,Z3708⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3933,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1191,(R u70 Z1951 70),Z2845⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,Z1390,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z760,(R Z4136 u45 45),Z760,Z760⟩,(R (R Z1558 u29 29) u63 63),(R Z2380 u126 126),Z3501⟩,⟨Z986,Z1754,Z2626,Z3757⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3989,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u81 Z1257 81) 121),(R u71 Z2002 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,Z1412,Z2255,(R Z3312 u126 126)⟩,⟨(R u81 (R u65 Z828 65) 81),Z1579,Z2421,Z3572⟩,⟨(R u81 Z1035 81),(R (R Z1820 u44 44) u52 52),Z2692,Z3789⟩⟩,⟨⟨⟨Z459,Z4008,Z459,Z459⟩,(R Z1321 u122 122),Z2045,Z2908⟩,⟨⟨(R u70 Z670 70),(R Z4093 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2272,Z3341⟩,⟨(R (R Z897 u66 66) u114 114),Z1620,(R (R Z2461 u44 44) u64 64),Z3629⟩,⟨(R u70 Z1093 70),Z1840,(R Z2751 u125 125),Z3860⟩⟩⟩,⟨⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4035,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1378,Z2154,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4120,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2342,Z3433⟩,⟨Z951,(R u50 Z1705 50),(R u121 (R u81 Z2532 81) 121),Z3715⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3953,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,(R u7 Z1967 7),Z2850⟩,⟨⟨Z563,Z4059,Z563,Z563⟩,Z1394,Z2211,(R Z3262 u123 123)⟩,⟨⟨Z775,(R Z4142 u53 53),Z775,Z775⟩,Z1563,Z2389,Z3510⟩,⟨Z992,Z1768,(R Z2642 u123 123),Z3761⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3993,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1286,Z2011,Z2892⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R Z4079 u29 29),(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1416,Z2259,Z3317⟩,⟨(R u81 (R u65 Z835 65) 81),Z1587,Z2427,Z3578⟩,⟨(R u81 Z1043 81),(R (R Z1825 u44 44) u52 52),(R Z2696 u114 114),Z3820⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z4015,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R (R Z1344 u25 25) u59 59),Z2054,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z677 70),Z4099,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2304,Z3372⟩,⟨Z907,Z1627,Z2467,Z3645⟩,⟨(R u70 Z1100 70),Z1846,(R u50 Z2765 50),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),Z1851,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,Z1353,Z2063,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4105,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2315,Z3382⟩,⟨(R Z924 u17 17),Z1636,Z2474,Z3658⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3917,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u70 Z1940 70),Z2837⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1383,Z2165,(R u62 (R u61 Z3167 61) 62)⟩,⟨⟨Z739,(R Z4127 u53 53),Z739,Z739⟩,(R Z1530 u126 126),(R Z2351 u45 45),Z3470⟩,⟨(R Z973 u52 52),(R (R Z1741 u66 66) u97 97),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z3977 u63 63),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1210,(R u71 Z1988 71),Z2857⟩,⟨⟨Z570,Z4065,Z570,Z570⟩,Z1405,(R Z2221 u123 123),Z3298⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,Z1570,Z2411,Z3551⟩,⟨Z999,(R (R Z1794 u67 67) u97 97),Z2679,Z3778⟩⟩,⟨⟨⟨Z431,(R Z3998 u45 45),Z431,Z431⟩,Z1306,Z2025,Z2898⟩,⟨⟨(R u6 Z650 6),(R (R Z4085 u29 29) u53 53),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2264,Z3323⟩,⟨(R u50 Z860 50),(R Z1610 u64 64),Z2439,Z3613⟩,⟨(R u6 Z1071 6),Z1832,Z2736,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),Z1892,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z490,(R Z4027 u53 53),Z490,Z490⟩,(R Z1371 u123 123),Z2117,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4112 u63 63),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 Z1497 62),(R Z2325 u125 125),Z3388⟩,⟨Z929,(R u1 Z1644 1),Z2483,Z3690⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3927,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,(R u70 Z1947 70),Z2841⟩,⟨⟨(R Z553 u44 44),Z4048,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1387,(R Z2169 u122 122),Z3246⟩,⟨⟨Z752,(R Z4132 u45 45),Z752,Z752⟩,Z1534,Z2360,Z3491⟩,⟨(R Z977 u52 52),Z1746,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3750⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3986,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,Z1409,Z2252,Z3308⟩,⟨⟨(R u81 (R u65 Z821 65) 81),(R (R Z4161 u53 53) u63 63),(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1575,Z2418,Z3568⟩,⟨Z1003,Z1799,Z2683,Z3784⟩⟩,⟨⟨⟨Z440,Z4004,Z440,Z440⟩,(R Z1318 u122 122),Z2038,Z2904⟩,⟨⟨(R u70 Z664 70),Z4090,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1426,Z2268,Z3335⟩,⟨(R u81 Z873 81),Z1617,(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨(R u70 Z1086 70),Z1837,(R Z2747 u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨Z161,Z3900,Z161,Z161⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2812⟩,⟨⟨Z510,Z4032,Z510,Z510⟩,Z1375,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3097⟩,⟨⟨(R u71 Z721 71),Z4117,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,Z2329,Z3415⟩,⟨(R u81 Z937 81),Z1698,Z2487,Z3710⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3937 u63 63),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1193,Z1952,Z2846⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1391,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z761,(R Z4137 u45 45),Z761,Z761⟩,(R (R Z1560 u29 29) u63 63),(R Z2381 u126 126),Z3505⟩,⟨Z987,Z1757,Z2627,Z3758⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3990,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u81 Z1260 81) 121),(R u71 Z2003 71),Z2886⟩,⟨⟨Z610,(R Z4076 u63 63),Z610,Z610⟩,Z1413,Z2256,(R Z3313 u126 126)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1581,Z2422,Z3574⟩,⟨(R u81 Z1037 81),(R Z1821 u44 44),Z2693,Z3791⟩⟩,⟨⟨⟨Z460,Z4010,Z460,Z460⟩,Z1322,Z2048,Z2909⟩,⟨⟨(R u70 Z673 70),Z4094,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2273,Z3351⟩,⟨Z898,Z1621,Z2462,Z3632⟩,⟨(R u70 Z1095 70),Z1841,(R Z2752 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨Z187,Z3909,Z187,Z187⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2833⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4037,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1379,Z2156,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),(R Z4122 u63 63),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u62 Z2343 62),Z3434⟩,⟨Z952,(R u50 Z1707 50),(R u50 Z2560 50),Z3716⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3957,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u7 Z1968 7),Z2853⟩,⟨⟨Z566,Z4060,Z566,Z566⟩,Z1395,Z2214,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z777,Z4143,Z777,Z777⟩,Z1564,(R (R Z2406 u45 45) u63 63),Z3512⟩,⟨Z993,Z1777,(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨Z421,Z3994,Z421,Z421⟩,(R (R Z1291 u25 25) u58 58),Z2016,Z2893⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R Z4080 u29 29),(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1417,Z2260,Z3318⟩,⟨(R u81 (R u65 Z837 65) 81),Z1589,Z2430,Z3579⟩,⟨Z1045,Z1828,(R Z2697 u114 114),Z3823⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z4016,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R (R Z1345 u25 25) u59 59),Z2059,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z679 70),(R Z4101 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2306,Z3373⟩,⟨Z916,Z1628,Z2468,Z3652⟩,⟨(R u70 Z1102 70),Z1847,(R u50 Z2766 50),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
