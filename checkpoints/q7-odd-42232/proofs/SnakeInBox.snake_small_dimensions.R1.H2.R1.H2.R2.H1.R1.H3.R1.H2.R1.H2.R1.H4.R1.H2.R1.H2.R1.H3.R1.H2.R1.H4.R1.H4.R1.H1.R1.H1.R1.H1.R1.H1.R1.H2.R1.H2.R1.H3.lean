import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 846777897163571364) (lf 14295834777) (lf 3449251)) (node (lf 10330428900450345582600) (lf 1548349) (lf 1585320401457250336) (lf 3473785)) (node (lf 15235063971) (lf 11806208975238779568176) (lf 68727060930667) (lf 138550948364346)) (node (lf 11879686315) (lf 1053955576194228418) (lf 206716307046456) (lf 11879686315))) (node (node (lf 148439304618014) (lf 855785096552431766) (lf 53332555817045) (lf 3326223)) (node (lf 120407194820755) (lf 139100906021021) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 98967590600869) (lf 15235326147) (lf 62129856897103) (lf 128656283091016)) (node (lf 11879702699) (lf 8707854109071898132676) (lf 141304224653533) (lf 11879702699))) (node (node (lf 29139004497941) (lf 66524816023577) (lf 139103053766813) (lf 3391803)) (node (lf 10805813397) (lf 35738356244511) (lf 66527500754985) (lf 139649252048936)) (node (lf 1035927981531652258) (lf 1468216364308684866) (lf 140203773485287) (lf 139653010145376)) (node (lf 11215908654132681343016) (lf 53331750395977) (lf 141304358756543) (lf 11215908654132681343016))) (node (node (lf 30238650343447) (lf 9150449853405433495704) (lf 140202833862875) (lf 3514795)) (node (lf 14966841503) (lf 140200686117047) (lf 1117024664621220008) (lf 123157516910646)) (node (lf 102815948431523) (lf 15638012103) (lf 13577312604388730732592) (lf 139654889193596)) (node (lf 12148170915) (lf 121510330671253) (lf 141304224751857) (lf 12148170915)))) (node (node (node (lf 13020446866) (lf 846777897163456660) (lf 1794139) (lf 3227913)) (node (lf 10268876937) (lf 33539064504349) (lf 141302345490593) (lf 3219847)) (node (lf 12013887651) (lf 141300197744829) (lf 132507057873101) (lf 123158187999296)) (node (lf 11879686309) (lf 7315497029) (lf 1040509) (lf 11879686309))) (node (node (lf 13825851550) (lf 66524279136309) (lf 51133398294557) (lf 3277079)) (node (lf 981871590655615122) (lf 139101174472877) (lf 131407143526567) (lf 139648178307096)) (node (lf 56628540137507) (lf 46734412128323) (lf 69826438324327) (lf 1736788)) (node (lf 11745452199) (lf 14027448523) (lf 140754468831452) (lf 11745452199))) (node (node (lf 10182836931263069331474) (lf 101717107974297) (lf 139103053717709) (lf 3440961)) (node (lf 14832345237) (lf 69823350956087) (lf 66527500509225) (lf 116560312827956)) (node (lf 128105521160359) (lf 127007486189767) (lf 140203773485231) (lf 2031736)) (node (lf 132503030849705) (lf 132505178595529) (lf 1153061708313116862) (lf 132503030849705))) (node (node (lf 10268893331) (lf 105016045559979) (lf 140202833862815) (lf 3342701)) (node (lf 53330676293661) (lf 105015911309471) (lf 131407546245291) (lf 131953610063926)) (node (lf 129204361715875) (lf 8560226109437932765320) (lf 141303419314385) (lf 129204361715875)) (node (lf 12282388627) (lf 1843413) (lf 141304224686273) (lf 12282388627)))) (node (node (node (lf 11275534473) (lf 1396146674501730326) (lf 121510733373595) (lf 3260685)) (node (lf 10404224882845128286226) (lf 106115557187765) (lf 15504007363) (lf 3441023)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 139104396091597) (lf 131954281152576)) (node (lf 15906218149) (lf 14832738507) (lf 1040491) (lf 15906218149))) (node (node (lf 10134659219) (lf 66524279136281) (lf 123709890978005) (lf 3162407)) (node (lf 1286173) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 105564391079976)) (node (lf 100616656707747) (lf 117111747322053) (lf 140203907735787) (lf 1785946)) (node (lf 16040452263) (lf 14966972619) (lf 139104060407996) (lf 16040452263))) (node (node (lf 117108525670547) (lf 106115288703129) (lf 1826911) (lf 3342663)) (node (lf 4228128799) (lf 69823216672815) (lf 136904835915945) (lf 128654940913716)) (node (lf 8560081976655523119240) (lf 15503777987) (lf 9372026984762366017710) (lf 131956831289446)) (node (lf 132504104607917) (lf 1008921229322191048) (lf 141304359002337) (lf 132504104607917))) (node (node (lf 100615985488019) (lf 105015911276699) (lf 140202699612367) (lf 3441009)) (node (lf 1008911880453079196) (lf 140200551833775) (lf 131407411962059) (lf 105565599039546)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 9445818464107209818288) (lf 1053937981860438178)) (node (lf 1482805) (lf 1843401) (lf 9482761497348356702400) (lf 1482805)))) (node (node (node (lf 1417373) (lf 105015642742935) (lf 999920078253801626) (lf 3211535)) (node (lf 102814874558611) (lf 103916399665325) (lf 1053968771877191842) (lf 105563317338136)) (node (lf 99517413499043) (lf 4765294659) (lf 1957999) (lf 116561655005256)) (node (lf 3288719399) (lf 15906513101) (lf 876603) (lf 3288719399))) (node (node (lf 12013756563) (lf 66524279119913) (lf 121510733455565) (lf 3309873)) (node (lf 10805813403) (lf 9298023808193998979228) (lf 66528037642343) (lf 126455112319016)) (node (lf 127005875298467) (lf 116561924391109) (lf 132507192058063) (lf 126458870415456)) (node (lf 35737416622121) (lf 16040845519) (lf 8523604031) (lf 35737416622121))) (node (node (lf 117110136348821) (lf 136902151184537) (lf 69825498701903) (lf 3391835)) (node (lf 12819095707) (lf 106115691405471) (lf 1117024664621465800) (lf 102266795671606)) (node (lf 1400875) (lf 12101532530700077023300) (lf 62129856716849) (lf 139653681234026)) (node (lf 1080969475564880044) (lf 186923151433748) (lf 141304358969537) (lf 1080969475564880044))) (node (node (lf 819742003801809042) (lf 855787295844221082) (lf 53332690051105) (lf 3375481)) (node (lf 2617548835) (lf 1581121) (lf 1071986469458493610) (lf 1523770)) (node (lf 4094042157) (lf 129206509461699) (lf 2039929) (lf 4094042157)) (node (lf 101716973740181) (lf 1646745) (lf 3219847) (lf 101716973740181))))) (node (node (node (node (lf 1335443) (lf 846777897163571348) (lf 16711852185) (lf 3482023)) (node (lf 10268893333) (lf 35738222026805) (lf 1585320401323032608) (lf 3506553)) (node (lf 11476983971) (lf 11806208975238779568160) (lf 62129722712141) (lf 139650460008506)) (node (lf 11611234469) (lf 1053962173398221003) (lf 206716307046456) (lf 11611234469))) (node (node (lf 1433759) (lf 855784546461073558) (lf 53332555817037) (lf 3178773)) (node (lf 120409073901723) (lf 106115557138605) (lf 13208364209916567142438) (lf 128653061865496)) (node (lf 1368103) (lf 13624729795) (lf 62129856897071) (lf 131954818023496)) (node (lf 11879702695) (lf 1695823) (lf 141304224653501) (lf 11879702695))) (node (node (lf 46731190542357) (lf 66524279021593) (lf 139103322218709) (lf 3350935)) (node (lf 12684894365) (lf 69823350956091) (lf 66528037642313) (lf 100067638165556)) (node (lf 1384489) (lf 13490512067) (lf 131407411994831) (lf 1884262)) (node (lf 11216124826914795126824) (lf 62127843418185) (lf 140754603065566) (lf 11216124826914795126824))) (node (node (lf 1252017190694215698) (lf 9150449853405299277976) (lf 123710025195679) (lf 3359079)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 1925227) (lf 1490998)) (node (lf 129204227498147) (lf 13490512009) (lf 141303419363561) (lf 129204227498147)) (node (lf 12148170899) (lf 120960574849172) (lf 141304224751841) (lf 12148170899)))) (node (node (node (lf 40134926082057) (lf 1499191) (lf 12765570287955624935450) (lf 3178765)) (node (lf 12416393365) (lf 35738221977645) (lf 17248821469) (lf 3416479)) (node (lf 8338730055520019054755) (lf 141300197744825) (lf 132507057873069) (lf 1572928)) (node (lf 12685025453) (lf 7315628109) (lf 1024107) (lf 12685025453))) (node (node (lf 1204243) (lf 35737953558569) (lf 53332555767885) (lf 3490073)) (node (lf 981886983952629915) (lf 139101174472861) (lf 131407143297191) (lf 98967321215016)) (node (lf 56628540203047) (lf 46734412161093) (lf 69826438291503) (lf 126458065109076)) (node (lf 12819226795) (lf 14027448519) (lf 140754468831420) (lf 12819226795))) (node (node (lf 86321931657363) (lf 106115288719513) (lf 139103053717661) (lf 3522881)) (node (lf 14832607389) (lf 69823350956079) (lf 136905372803303) (lf 123157382692916)) (node (lf 128105521160357) (lf 15503794375) (lf 140203773452495) (lf 2064508)) (node (lf 132504104607919) (lf 132506252353743) (lf 140203706269886) (lf 132504104607919))) (node (node (lf 100615985504407) (lf 105016045559963) (lf 14967070927) (lf 3285391)) (node (lf 53330676293657) (lf 140200551866551) (lf 130307900334283) (lf 136351656640566)) (node (lf 129205167055019) (lf 1663051) (lf 141303419314353) (lf 129205167055019)) (node (lf 12550824099) (lf 1745097) (lf 141304224555201) (lf 12550824099)))) (node (node (node (lf 13423018121) (lf 11437260579666835849238) (lf 122610245001371) (lf 3293453)) (node (lf 10404368998033204142098) (lf 106115557187757) (lf 15504007331) (lf 92369177608216)) (node (lf 1315075283132653602) (lf 9445602264933595480224) (lf 139104396091565) (lf 136352327729216)) (node (lf 15906349229) (lf 15906480331) (lf 1040475) (lf 15906349229))) (node (node (lf 10403094675) (lf 35737953542185) (lf 123709890977997) (lf 3457321)) (node (lf 1946378261) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 109962437656616)) (node (lf 100617059377319) (lf 112163609419970) (lf 132507192090831) (lf 138553095848026)) (node (lf 16040583343) (lf 16040714443) (lf 2089087) (lf 16040583343))) (node (node (lf 117110136283283) (lf 101716973658265) (lf 53332690034767) (lf 3457353)) (node (lf 10805829787) (lf 69823216672799) (lf 128108608430249) (lf 131953475846196)) (node (lf 8560118005452542083208) (lf 15503843527) (lf 8855513644349823500462) (lf 138553901154406)) (node (lf 132504104607913) (lf 1080987069898653896) (lf 141304359002305) (lf 132504104607913))) (node (node (lf 10671546515) (lf 105015911211163) (lf 140202699612319) (lf 3457393)) (node (lf 1008911880453079192) (lf 140200551833759) (lf 129207851638955) (lf 109963645616186)) (node (lf 1417261) (lf 129206375243971) (lf 9445818464106941382832) (lf 1417261)) (node (lf 33538661720085) (lf 2040033) (lf 3162371) (lf 33538661720085)))) (node (node (node (lf 1679517) (lf 855785096552530086) (lf 120960977551514) (lf 3244303)) (node (lf 120407060603027) (lf 103916399665309) (lf 1892455) (lf 116558433779736)) (node (lf 99517413531813) (lf 5033730115) (lf 62129856929895) (lf 123158724870216)) (node (lf 4228243495) (lf 14832738501) (lf 745531) (lf 4228243495))) (node (node (lf 801725406134829203) (lf 66524279119897) (lf 139103053766869) (lf 3391797)) (node (lf 10537361557) (lf 1564735) (lf 62129454243913) (lf 128654135607336)) (node (lf 127005875364007) (lf 1630279) (lf 132507192058031) (lf 128657893703776)) (node (lf 62126769446959) (lf 8781650092566125297862) (lf 1720444884026638398) (lf 62126769446959))) (node (node (lf 810733705035423890) (lf 9150449853405433594024) (lf 69825498701855) (lf 3318163)) (node (lf 14966579355) (lf 140200686117051) (lf 1117024664621465768) (lf 105565330604086)) (node (lf 10994736874783114616866) (lf 12101532530700077023240) (lf 13577312605488510992464) (lf 138554572243056)) (node (lf 1080969475564863656) (lf 14832804037) (lf 141304358904033) (lf 1080969475564863656))) (node (node (lf 10330428900450345598996) (lf 855787295844155546) (lf 53332689952801) (lf 3408249)) (node (lf 11208532131) (lf 35738356260913) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 7315267629) (lf 129207314800843) (lf 25233924200) (lf 7315267629)) (node (lf 99517816152213) (lf 2039961) (lf 3227907) (lf 99517816152213))))) (node (node (node (node (lf 1597587) (lf 828761849185206420) (lf 15101141145) (lf 3514795)) (node (lf 10268893321) (lf 35738222026797) (lf 15101321425) (lf 3539321)) (node (lf 12013854883) (lf 11806208975238511067168) (lf 13429788191944845393964) (lf 109964048269376)) (node (lf 12684992683) (lf 1679437) (lf 141303956185273) (lf 12684992683))) (node (node (lf 1695903) (lf 1515577) (lf 53332555816989) (lf 3162391)) (node (lf 120409073868947) (lf 106115557138589) (lf 128108608643239) (lf 131951596797976)) (node (lf 56628540153895) (lf 15235342531) (lf 69826572574799) (lf 139651399532616)) (node (lf 12819243183) (lf 6376005711) (lf 141304224522429) (lf 12819243183))) (node (node (lf 46732801155093) (lf 106115288719541) (lf 139103322218701) (lf 3375425)) (node (lf 14832378013) (lf 35738356211759) (lf 66528037642281) (lf 102266661453876)) (node (lf 89464347826477860678582308) (lf 127007083520195) (lf 131407411994799) (lf 1917034)) (node (lf 132503030849709) (lf 62128917192781) (lf 140754603065534) (lf 132503030849709))) (node (node (lf 1252030385236402194) (lf 1531963) (lf 17114603743) (lf 3457383)) (node (lf 53330676293663) (lf 140200686117023) (lf 13355938164705535279146) (lf 126456051843126)) (node (lf 129205167038635) (lf 128107132035269) (lf 132507192074449) (lf 129205167038635)) (node (lf 12550856883) (lf 14966907031) (lf 141304224751809) (lf 12550856883)))) (node (node (node (lf 145138219417609) (lf 1396149973103861798) (lf 122610379350219) (lf 3195149)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 17248821409) (lf 3359103)) (node (lf 29139809902627) (lf 141300197728441) (lf 139104127639757) (lf 126456722931776)) (node (lf 15906250925) (lf 14027432139) (lf 1024091) (lf 15906250925))) (node (node (lf 1543675923) (lf 66524816023607) (lf 68725987057749) (lf 3277083)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1071984270166999238) (lf 100066832859176)) (node (lf 10846928735012546469922) (lf 1459208065542299714) (lf 110621361574202983892762670) (lf 128657088397396)) (node (lf 16040452267) (lf 14966989007) (lf 140754468700348) (lf 16040452267))) (node (node (lf 99516071190675) (lf 101717107875993) (lf 8265136760400524181660) (lf 3195205)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 132506789404841) (lf 1474612)) (node (lf 6789194545579406164104) (lf 13893165251) (lf 140203773452463) (lf 2080894)) (node (lf 106114751766697) (lf 123709085556937) (lf 141304359002361) (lf 106114751766697))) (node (node (lf 10671562903) (lf 103916399648923) (lf 17114587355) (lf 3342703)) (node (lf 106113677893785) (lf 140200551866543) (lf 130307900334251) (lf 138550679928886)) (node (lf 129205167022243) (lf 120410416455883) (lf 9445818464107210014896) (lf 129205167022243)) (node (lf 12550824083) (lf 2040021) (lf 141303956250817) (lf 12550824083)))) (node (node (node (lf 368669) (lf 105015777091735) (lf 122060556427466) (lf 3326221)) (node (lf 102815008792731) (lf 106115557187741) (lf 15772442819) (lf 100065759117336)) (node (lf 95119098552483) (lf 9445602263833815416992) (lf 1080994218401956012) (lf 138551351017536)) (node (lf 8707709976289488486564) (lf 14027432133) (lf 1040443) (lf 8707709976289488486564))) (node (node (lf 10403111059) (lf 35737953542169) (lf 139103322218715) (lf 3309867)) (node (lf 4093878293) (lf 9298023808194401697948) (lf 1071983720075411622) (lf 123156577386536)) (node (lf 127005875314855) (lf 116561655931074) (lf 132507192090799) (lf 139652607492186)) (node (lf 8781505959783715651750) (lf 14966972615) (lf 8523735135) (lf 8781505959783715651750))) (node (node (lf 99516339658901) (lf 136901614280873) (lf 69825498701915) (lf 3391829)) (node (lf 10805829783) (lf 106115691405495) (lf 132506789159081) (lf 138550545711156)) (node (lf 8560118009301034123400) (lf 1035941177416278210) (lf 9372026984762365821102) (lf 131957099724906)) (node (lf 864788446912544936) (lf 1744981) (lf 141304358969585) (lf 864788446912544936))) (node (node (lf 12282159251) (lf 102816351084699) (lf 17114587343) (lf 3482023)) (node (lf 1008911880453062808) (lf 7084410014100092207262) (lf 1071986469458690250) (lf 116560715481146)) (node (lf 3288703019) (lf 129207314784459) (lf 1859763) (lf 3288703019)) (node (lf 1387141674337476644) (lf 1843353) (lf 3187075) (lf 1387141674337476644)))) (node (node (node (lf 1679533) (lf 855785096552530070) (lf 122060489179290) (lf 3260687)) (node (lf 120409073885339) (lf 139100906021045) (lf 1612349146718330950) (lf 123155503644696)) (node (lf 94569275629730) (lf 13356277955) (lf 69826572574827) (lf 1638472)) (node (lf 7449468967) (lf 15906480325) (lf 2072701) (lf 7449468967))) (node (node (lf 1220629) (lf 35737953443865) (lf 121510733455517) (lf 3506485)) (node (lf 12684861595) (lf 35738356244535) (lf 62129454243881) (lf 131952670539816)) (node (lf 819750800968704162) (lf 56629748359235) (lf 140203907735759) (lf 131956428636256)) (node (lf 62126769446957) (lf 53331750412361) (lf 141304358887647) (lf 62126769446957))) (node (node (lf 954848893111279762) (lf 9150449853405433594008) (lf 15101321435) (lf 3440993)) (node (lf 12819095703) (lf 106115691372719) (lf 1080992019110232232) (lf 109963377180726)) (node (lf 102816082665643) (lf 12101532530700077006856) (lf 13577312605488510992432) (lf 138555109113976)) (node (lf 12282405043) (lf 14832803989) (lf 141304358904001) (lf 12282405043))) (node (node (lf 10330428896601853558792) (lf 846779546229620890) (lf 1585320401457348688) (lf 3424633)) (node (lf 11476967587) (lf 35738356260897) (lf 1071985919098699946) (lf 131953878499386)) (node (lf 4094009381) (lf 129207314768067) (lf 206716307046456) (lf 4094009381)) (node (lf 103916265447573) (lf 15101239497) (lf 3350935) (lf 103916265447573))))) (node (node (node (node (lf 1597603) (lf 846776247694688404) (lf 1117015867118911640) (lf 3547567)) (node (lf 12416393367) (lf 35738222026781) (lf 17248821471) (lf 3187075)) (node (lf 15235080355) (lf 11806208974138999439392) (lf 139104396091627) (lf 116561118134336)) (node (lf 15906218155) (lf 7315529805) (lf 140754200363192) (lf 15906218155))) (node (node (lf 1695919) (lf 35737953558581) (lf 51133398294605) (lf 3227927)) (node (lf 837756402579759250) (lf 139101174472885) (lf 131407277777095) (lf 138548666662936)) (node (lf 56628003266595) (lf 1017924579749298371) (lf 69826572574767) (lf 123159530176596)) (node (lf 16040468655) (lf 7449862223) (lf 139104127525053) (lf 16040468655))) (node (node (lf 46732801187861) (lf 101717107974313) (lf 139103322218653) (lf 3408193)) (node (lf 12684861589) (lf 35738356211743) (lf 62129453998121) (lf 105565196386356)) (node (lf 128104447402149) (lf 13893181639) (lf 140203773485263) (lf 1966192)) (node (lf 106114751783081) (lf 62128917192777) (lf 140754602934462) (lf 106114751783081))) (node (node (lf 100615582834835) (lf 11584834534455803985946) (lf 140202833862863) (lf 3391851)) (node (lf 35736342732825) (lf 105015911309487) (lf 131407546245323) (lf 128655075131446)) (node (lf 102816082649251) (lf 15638012101) (lf 141303419347177) (lf 102816082649251)) (node (lf 12282388643) (lf 14899789974) (lf 141304224686305) (lf 12282388643)))) (node (node (node (lf 110512261243017) (lf 1396149973103861782) (lf 122610379350171) (lf 3244301)) (node (lf 1269787) (lf 68723839311925) (lf 15772475619) (lf 3383707)) (node (lf 29140078338083) (lf 7121298999747529801888) (lf 139104127639725) (lf 128655746220096)) (node (lf 12684992677) (lf 13758980293) (lf 1024059) (lf 12684992677))) (node (node (lf 1812111379) (lf 66524279136297) (lf 53332555767837) (lf 3178789)) (node (lf 981886983952621714) (lf 139100905971869) (lf 1071984270166999206) (lf 102265856147496)) (node (lf 96218610196643) (lf 117111478853827) (lf 132507192090855) (lf 131955623329876)) (node (lf 12819226791) (lf 13893198023) (lf 1153060608667254972) (lf 12819226791))) (node (node (lf 99516339626131) (lf 106115288703145) (lf 9298167940976408625308) (lf 3211591)) (node (lf 1302559) (lf 69823216705591) (lf 136904835915977) (lf 126455917625396)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 9372026984762366017742) (lf 128658296356966)) (node (lf 132503030833321) (lf 132505178579145) (lf 141304359002353) (lf 132503030833321))) (node (node (lf 12282175639) (lf 103916399583387) (lf 14967070879) (lf 3375473)) (node (lf 1008894837821505688) (lf 140200551866527) (lf 130307900137643) (lf 139650191573046)) (node (lf 837765199746654370) (lf 129206509478091) (lf 8892402629997261095088) (lf 837765199746654370)) (node (lf 6863008549520194945170) (lf 1745049) (lf 9482770504547611443392) (lf 6863008549520194945170)))) (node (node (node (lf 147339658756124) (lf 101717107859607) (lf 122060556427418) (lf 3162383)) (node (lf 120407194837147) (lf 139101174472891) (lf 15772442787) (lf 102264782405656)) (node (lf 99517145063587) (lf 1597507) (lf 1135039063399170220) (lf 139650862661696)) (node (lf 1433647) (lf 14832771277) (lf 876635) (lf 1433647))) (node (node (lf 12013723795) (lf 66524816023605) (lf 123709890977949) (lf 3178801)) (node (lf 6241361941) (lf 9298023808194401632412) (lf 1908841) (lf 1376296)) (node (lf 127005338427555) (lf 116561924366530) (lf 140203907735783) (lf 1835104)) (node (lf 1450033) (lf 16040714439) (lf 8523735103) (lf 1450033))) (node (node (lf 117110136316053) (lf 136902151184553) (lf 53332690034719) (lf 3490133)) (node (lf 10671579287) (lf 106115691405487) (lf 136904835670185) (lf 139650057355316)) (node (lf 8560118009301034107016) (lf 1646665) (lf 1974385) (lf 138554169589866)) (node (lf 1080961229026328744) (lf 186923151433796) (lf 141304358969569) (lf 1080961229026328744))) (node (node (lf 12282224791) (lf 855787295844221098) (lf 17114587295) (lf 3252619)) (node (lf 1335331) (lf 9371810785588483047582) (lf 1071986469458690218) (lf 123157785346106)) (node (lf 3288703013) (lf 120410416439491) (lf 1851570) (lf 3288703013)) (node (lf 1387141674337476628) (lf 2040009) (lf 3195139) (lf 1387141674337476628)))) (node (node (node (lf 13691617436) (lf 828762948696850582) (lf 1810525) (lf 3293455)) (node (lf 102815008776339) (lf 139100906021037) (lf 1612349146718330918) (lf 1245208)) (node (lf 98967322140834) (lf 13624713411) (lf 69826572574823) (lf 126457259802696)) (node (lf 7449600047) (lf 15906611405) (lf 8389369917) (lf 7449600047))) (node (node (lf 46732801122323) (lf 66524816023593) (lf 139103053766861) (lf 3359031)) (node (lf 14832345243) (lf 35738356244527) (lf 66527500755017) (lf 138549740404776)) (node (lf 1035923583082487970) (lf 56630151028807) (lf 140203907735727) (lf 138553498501216)) (node (lf 62126769446953) (lf 62128917192783) (lf 141304358887615) (lf 62126769446953))) (node (node (lf 1237015) (lf 9150418326558640242840) (lf 123710025195727) (lf 3490145)) (node (lf 14966579351) (lf 106115691372703) (lf 1117020816129196200) (lf 116560447045686)) (node (lf 129204361732267) (lf 128106595147973) (lf 13577312605488242360368) (lf 139654620758136)) (node (lf 12550840499) (lf 14295802005) (lf 141304358772929) (lf 12550840499))) (node (node (lf 10330428900450345598984) (lf 855786745484361882) (lf 1585320401457348640) (lf 3449251)) (node (lf 12013838499) (lf 35738356162593) (lf 1941613) (lf 136351925076026)) (node (lf 7315234853) (lf 981897982156300482) (lf 25233924152) (lf 7315234853)) (node (lf 101716973625493) (lf 15101239449) (lf 3416479) (lf 101716973625493))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d243a184b90e8d 0x8a411686c68ec7 0x1b6c11b86c28ecb 0x12e439747678eca) (w 0x8fc35647698e56 0x1db611b86da8ed7 0x12c23b7c4b90af5 0x12e42be4771826a)) (q (w 0xc8418f84f48ee7 0x1dde30c80208eeb 0x842fb86890c31 0x4a409587798002) (w 0x1df61bb83268ef7 0x9e23b8c5750ee1 0x10523bfc1df0522 0x1e0e1bd878188e2))) (q (q (w 0x1e16287850d003d 0x19e43c3c68f0c7d 0x1a1c3054789841a 0x1e3624b80088f17) (w 0xdf427d478f892a 0x17cc0004791892a 0x5c2fc860c8be7 0xa2306c6190bf3)) (q (w 0x7a30cc5490a8e 0xe4c00f479386ea 0x1e5627b84fd0326 0x7ac3cbc1ed0011) (w 0xa8414f801e8f33 0x1e7615087848f37 0x15da3cfc43f003d 0x11c401447a1891e)))) (q (q (q (w 0x49410647a388e6 0x1e9e05284168f4b 0x1ea613c80e1082d 0x1eae17784770b95) (w 0x19ea332c6750cc9 0x173c2e147ad8d16 0xa23d8c53d0f5f 0x9ea3d9c2ef05da)) (q (w 0x9b420b47b582ba 0x1ee61c985a88f6f 0x172a3ddc3930835 0x61c00f47bd8f66) (w 0x5b400447bf8726 0x17542e147c186fa 0x1f160d980288f87 0xa23e3c16d09f9))) (q (q (w 0x1f123e4c54d076e 0xe443dc47c5876e 0x1f2e151801e8f73 0x18ea331c68f0cc5) (w 0xd2c25847ad8f5a 0x1f3e23683e68f9b 0x1f4633e867f0ce1 0x1274331c6630cf1)) (q (w 0x1f56347868c8fa7 0x18f23ebc68b0ca9 0x195a31ec6570cc2 0xaa400f46058c0a) (w 0x1f6629f80288caf 0x19ec2bf47db88ee 0x195632a85ff8bfe 0x18ea3eec431082d))))) (q (q (q (q (w 0x1f7e0fa85ff8bfe 0xf9a18ac1d30629 0x11242d447e188de 0x1f9629b85c48fc7) (w 0x161e26882570b0d 0x11ac3f3c37b0839 0x180e30186328fd3 0x18ce3408665093d)) (q (w 0xf2e29e83cb0ae1 0x9e23f5c1e50439 0xa5c13c47ed853a 0x11d401447ef83ca) (w 0x1fce07082f68fe3 0x192633e867f0c91 0x191233fc6010cf9 0x18aa31fc63f0d1e))) (q (q (w 0x144c00f462b8cc2 0x18ee345863a8c8b 0x180432e46478c8e 0x1fd60d780288c03) (w 0x1f6e2e287db0b8d 0x170a3fbc34b0959 0x1fee23a87f98a96 0x1ff60f282eb04f1)) (q (w 0x1faa3ffc135095d 0x144432247eb85aa 0x2006052827e8c8b 0x1202401c57509ed) (w 0x17f43104805878e 0xa4410045fd8042 0x144400f462183be 0xc561278314900f)))) (q (q (q (w 0x201e15782ad100d 0x12b2404c5310f85 0x3243c2480b891e 0x20362d685ab0406) (w 0x12b2407c7d70cf5 0x19d432948118a72 0x204e116857e8ca7 0x171a40ac2a70405)) (q (w 0x11043cf481785c2 0x16a42d582a90f3f 0x206e15585ac9033 0x1d1c38e84c70d6d) (w 0x20761cd8336898f 0xdfa408c3531021 0x4dc257481f8f72 0xaac32b48218a76))) (q (q (w 0xde01b80788caf 0x16b42d5844b0c89 0x195c28887e29047 0xaca3f1c5e91046) (w 0xcda159c2b50032 0x7da15ac31f071e 0x18141ec4825808a 0x17d42f946058d06)) (q (w 0x17d602283d88be7 0x5a413c23b0afd 0x5dc183460b8c16 0x1e2c318417d82fa) (w 0x18340104631802e 0x17de34485f68c1b 0x106073804100f5 0x1582073c2bd041d)))))) (q (q (q (q (q (w 0xf1c2ad478b878e 0x181e303864a9053 0x16aa325c5cf0b51 0xe0420e482b8b9e) (w 0x20be1c08414905b 0x1572418c1390969 0x180433e4833837e 0x3ac2bf847f0c03)) (q (w 0x1424c467d8482 0x123c27a48358006 0x1143028580906f 0x181632a83d88b03) (w 0x127a32ac3c708f9 0x15c1304839824a 0x146c24e483b84b6 0x1a34347866e907b))) (q (q (w 0x1e4413a841c8cdf 0x294416427586fa 0x198432f468d800a 0x19862e988168cbf) (w 0x3ac23f86010b05 0x1a3e3e9857a8c03 0x15da30dc61b0041 0x203c1eb47d383c6)) (q (w 0x19d4339480f8af6 0x173c29b85c28ce7 0x205e3cc85768ceb 0xc12416c03504f1) (w 0xe4053483f8ab2 0x210e279827e9083 0x15da279c4f30839 0x15042e1484583ca)))) (q (q (q (w 0x21262e685c2908f 0x172c2e182db0be1 0x213606386449097 0x185a427c31f0701) (w 0x11dc2e346178d0e 0xa2428c02905e6 0x165c398485385c6 0xbc401448558e8a)) (q (w 0x165e2cb874490af 0x171c42cc2e50051 0x217623b802890b7 0x1ec242fc3230701) (w 0xbb42e2486188ea 0x10fc42f48638a7e 0x37420b841d07ce 0x202429f802901b2))) (q (q (w 0x175423685c70b86 0x166c37c480990c2 0x1ecc404873110bf 0x21842ea87db10c2) (w 0x202615e820c8fb7 0xe641e848618456 0x804063805c8733 0x741584865840a)) (q (w 0xc2410d48678036 0x115433e4309861a 0x111c00f430d8842 0x112400f4869888a) (w 0x1eb40fa486b8896 0x1ad4005871a90db 0x1f603e807b01d6 0x64c05e87b9003d))))) (q (q (q (q (w 0x145238dc417082a 0x88a28ac01b0032 0x4d410d47b98272 0x9dc05e879490df) (w 0x2e4077487184fe 0x11b42e5487381a6 0x20b60f6882c90eb 0x9da43bc873061d)) (q (w 0x4a424f487982da 0x21f60c1827690f7 0x21fe082810304ed 0x1932440c2970b55) (w 0x5ac13b464d8d12 0x200e40182768d13 0x222fbc5f70001 0x196c309409f813e))) (q (q (w 0x27c13c4613802e 0x67410648838f32 0x11942e3419f833e 0x221e0c38170910b) (w 0x9da30bc6170041 0x142c00f488982ca 0x59400f488b8a12 0x14d42998028911b)) (q (w 0x224606d8278911f 0x106a333c68b0ccd 0xdec1dd489389de 0x123c2a184f4912b) (w 0xd4c25a489786f6 0x113c00e82b89133 0x8d4181489b8196 0x6040ec489d81d6)))) (q (q (q (w 0x213e1c7884e913f 0x2082440c5e51101 0x77c3f648218926 0x1ee60f387b88fdb) (w 0x1602020c2350081 0x125c3e345818476 0x62fd80008f8f 0x5a2fdc611002d)) (q (w 0x185400b460f8c1e 0x184630e8020802f 0x1902010c61f0041 0x1a2c32c46158d16) (w 0x187e34386248c3b 0x189a304c6770c11 0x19dc00046258cee 0x17ee33585fa8003))) (q (q (w 0x82308c66b0c21 0x190c00b40218cb6 0x189e0d0889e802f 0xc02320c2d50fdd) (w 0x8ac092820d0c7e 0x7a4004422b857a 0x3ac11e83068c7f 0x13d40c384fc8c87)) (q (w 0x196e1be83268cb3 0x814101818f0239 0x15f233bc0530cd7 0x6c0534687898a) (w 0x12d41b084e08d17 0x78c33b47ef895e 0x6a401446778006 0x14062808744913f))))))) (q (q (q (q (q (q (w 0x80c10481e10239 0x15dc08082009143 0x13143a448a383c2 0x229e24884ac914b) (w 0x1c0a454c4950aed 0x13d2455c58f0b12 0x15da456c5630ace 0x1d1a457c49703c2)) (q (w 0x124400445018a02 0x36c05348b18926 0xb0c16786da9167 0x163c2c586fa859f) (w 0x13f432c816e916b 0x22e601383b1116f 0x13da45dc88b09e9 0x12d245ec16d1116))) (q (q (w 0x8bc34948bf826e 0x90c34a48c18462 0x80a121c8c10d5a 0x1832460c059054a) (w 0x21c2461c3c5077e 0x11d442e48c582da 0x23260af84f8918f 0x232e35582290d59)) (q (w 0x232c11782390d85 0x232e161870a8473 0x1e12312c6250c35 0xaae2d485ad0556) (w 0x16aa115c1bf0455 0x112c22487850cae 0x15d410e42ab8556 0x1d541e38720919b)))) (q (q (q (w 0x23460df8642919f 0x872088c11103e9 0xf0423e48d380de 0x132438e43c18846) (w 0x23561f687488993 0x1e1200bc0170cd1 0x19a62d585ad0896 0x235e217842b0bf1)) (q (w 0x16aa46cc3b1109d 0x1c6c2d448db8f0a 0x16543a6471b8b5a 0xa2402381f691bb) (w 0xa0c07283028513 0x125c0b184f691bf 0x227432381f691c3 0x110440d4647808a))) (q (q (w 0x2396141870a91c7 0x1812473c32907ad 0x239c000803f807e 0x186c3bb860b11ae) (w 0x15fc33d87d70c2e 0x23a61a980288003 0x18fa475c46b0051 0xaf4377463f83ce)) (q (w 0xa0c32348ed8e2e 0x238c3c288188c8f 0xb7616e80289033 0x13da471c10302dd) (w 0xfe438e489f913e 0xe341e848ef8d3e 0x23c63c4857c871b 0x22479c4c1024a))))) (q (q (q (q (w 0xc8c00448f58142 0x23e63c285b091ef 0x16a47dc09b0011 0x2247ec0bb0066) (w 0x36c20d48ff86fa 0xcbe19780089203 0x240e2a185450051 0x79c482c4970aed)) (q (w 0xf0c281855a920f 0x140e141889c8787 0x11f244ec1e90aed 0xd440044909878a) (w 0x240648084149217 0x191a486c5a10829 0x147c3a14647846a 0xb4031490f8e8e))) (q (q (w 0xf141c4855a80c7 0x183e304860e8713 0xcca488c8fd07c5 0x245618f8913871e) (w 0xc1216ec2df05b9 0x2216fc23d01d6 0x8d4412491780ea 0x1eb63d681f6904b)) (q (w 0x15c2413c045104e 0x19142d5491983a2 0x22de2ba88b69237 0x172a48ec0d700f1) (w 0x188248fc4750a96 0x18f41ec462184a2 0xbac13b463d83ee 0x6fc262855e9243)))) (q (q (q (w 0x1f463e8857c9247 0x61413f49258ab6 0x27420d492784f2 0x24ae21085f49253) (w 0x21ac00f839d0b51 0x7a496c29f0542 0x80a497c2ad055e 0xec420d493180ae)) (q (w 0xb6c2ec85c69267 0x24d623387b08bb3 0x13da49bc2c90419 0xf1c241493982d6) (w 0x24f623085c69277 0x19cc2af82ff0905 0x24fe341865f0d02 0x209a4a0c5d10b85))) (q (q (w 0xb0446f48278476 0x250e148827691bf 0x1a1a4a2c29704ed 0x18ce092822f0c66) (w 0x1861698061041d 0x18f2169c13d0969 0xa3e1478045085a 0x9f2216c6490605)) (q (w 0xbb413f463d82e2 0x6cc17b468782d6 0x25260d484f6928f 0x9fa307c60f0019) (w 0x24ec0e1494b82d6 0xa340fb8307016e 0x5dc1804015802a 0x9da05bc28b03ea)))))) (q (q (q (q (q (w 0xa2c088493b85da 0x25361e3855e8223 0xc024a7c29d040d 0x18c409641998332) (w 0x3e607c81f4825b 0x4fa0ccc19b0331 0x1bc3f5419b835e 0x158c2e341f58496)) (q (w 0x8641f3424b8b96 0x151c23885ca8ac7 0x10541dc84f48c63 0x25462e785c68fd7) (w 0x25224a9c0eb00f5 0x88a4a4c13f0362 0x173c2e2495580ee 0x25662a085c492af))) (q (q (w 0x256e24785451271 0x12d24aec5d10b51 0x95408e495f891e 0x15f212ac203040e) (w 0x5ba4b0c22910da 0x2f405349638306 0x259e0c581d892cb 0x9ea4b4c39d0665)) (q (w 0x18324b5c0cb017e 0x8ac362496d837a 0x1b3c36186d30d8e 0x10bc23f422b8d56) (w 0x89c10646cf81d2 0x24ce499841692df 0x7844b8c1e30011 0x25d617185c492e7)))) (q (q (q (w 0x11dc4bbc2e50b8d 0xabc2d649798052 0xa84322497b8f0a 0x7a4bec5ad0b52) (w 0x105a4bfc39f0196 0xda24c0c46f0142 0x17f433640118022 0xa6414d801e86d3)) (q (w 0x19b60ef82010537 0x8724c1c16d09f5 0x244a4c2c21f0336 0x77c13b47758eea) (w 0x149c2dd4913853a 0x21fc09e42d185a2 0x261e190896890ff 0x106a4c4c3210665))) (q (q (w 0xc8419b498b814a 0x263e052827c931b 0xd524c8c5d10b59 0x5242704993864a) (w 0x10524cac4b5095a 0xe9c2ad499786fa 0x6ec4b643a5874a 0x266600180a692db)) (q (w 0xd524cdc5070b51 0x8d4147499d8646 0x70e0bc81c2851f 0xe2e1c583870905) (w 0x24961df85251249 0xbd21b4c3690a59 0x3ec432452d8ba6 0xb6c2e2499f8006))))) (q (q (q (q (w 0x13da4d0c5310bba 0xa742d849a382da 0x269e07e811c934b 0x25ba4d4c1050279) (w 0x94c102496f8592 0x26b6001805a9357 0x7740378249043d 0x794175821a935f)) (q (w 0x914170821a9363 0x26d614b85ac9367 0x258a48ec0351239 0xebc4ce496381fa) (w 0x238e0d488e2933b 0x257a490c1e51241 0x125c4c149b78a82 0x22fe24988be9307))) (q (q (w 0x44245cc3b91171 0x90430041118466 0x130626086328467 0x153e2a780270aa1) (w 0x215a2a8c1b10051 0x3743e2460185e6 0x26e62c587448c67 0x17124ddc1b30aa5)) (q (w 0x151c2e149bd8a92 0x26f24e0c475137f 0x31c15c49c385e2 0x11411a8952938b) (w 0x254e099821a846b 0x105405f839b089d 0x29a4e3c2b5083a 0x6422749c9806a)))) (q (q (q (w 0x105405f80a69397 0x37417a49cd883a 0x27461c88380939f 0xa222fc45f0051) (w 0x37401d49d3826e 0x275e32b85ae93ab 0x170a4ecc2e510a5 0x38401449db8a7a)) (q (w 0x27413e49dd8366 0x278606c841693bf 0x35c4e449e381c2 0x27962a685ca9393) (w 0x88a4f3c1eb0011 0x134c3e649e980ea 0x1c1bc81708f9b 0xebc191837e86f3))) (q (q (w 0x20662f2881893d7 0x16a2406c29d1019 0x24bc46d497b92f6 0x1cc44f6c43f0882) (w 0x27c62cd89ef92f6 0x125c4f9c1ab02dd 0x22ec27c85c513eb 0x27d427c49f78a62)) (q (w 0xa7437c49f589ea 0x5ba4fcc9f10b56 0x5be27d84f5035a 0x1a7a4f8c9f10df1) (w 0x11443a4870b0cfa 0x1a7a33ec7370b86 0x1c2c398874d061a 0x94c33e87290e92)))))))) (q (q (q (q (q (q (q (w 0x5b408e8255049e 0x9f439b820709d2 0x111c4f881df101a 0x143c05f80c90896) (w 0x27b44fc85a70f0a 0x1cca12ac97b083e 0x1cd2186c5890b26 0xc3618687610b1a)) (q (w 0x106a274c2c90b75 0x384448467d8872 0x1cd601880788e67 0x1f3c20a80bf1391) (w 0x20361d98761883a 0x87c2588633095d 0xf9c1fc80788c67 0x27c63c284f69123))) (q (q (w 0x170c3fd80e110ad 0x94445048578b8a 0x64410449f980aa 0x11cc01449fb8326) (w 0x27fe0c8820693fb 0x1dca500c24d11a5 0x10e400f4a03846e 0x141c27c4a05887a)) (q (w 0xd261a484b2940f 0x594504c09d003d 0x283613b82791417 0x9da507c27313e5) (w 0x36414f8a1182c2 0x81a509c0a9003e 0x25f241dc2011076 0xa7c4354a158b9e)))) (q (q (q (w 0xa54149801e942f 0x9f406c80a88527 0x5a60b48028852b 0x16a250cc53d0051) (w 0x80250dc5ad100e 0x6fc16f4a1d822e 0x28862f282aa943f 0x16ac2d48449125d)) (q (w 0x201e41188071447 0x8c612082310db5 0x8c434c822d0d29 0x264622189908463) (w 0x1e4a444c29f1111 0x1e4e20b8415013a 0x6523e5c2a50f95 0x87a2b5c56b0ace))) (q (q (w 0x1541014a25826a 0x28a617285c4944f 0x7ac0eb850702e1 0x2fc4b582790342) (w 0x6861cf818d003e 0x34c0f684350151 0x61c13d827710e6 0xc440628259003e)) (q (w 0xe7c2f281a10626 0x6860f0800881a7 0x96629a81c90add 0x170a188c2eb0b95) (w 0x23405c80f1091a 0x2e63248582811b 0x170a078c8c707cd 0x1534014448d8be2))))) (q (q (q (q (w 0xbc410d46498a96 0x75e0c481d690e7 0x219402e80190239 0x77412389529457) (w 0x54c0c481d892a7 0x14fc50c418982aa 0x131405c8a1e9433 0xa1e14388c28173)) (q (w 0x2892032c02d00c9 0x2262262c1dd048e 0x4e424980290a96 0x774123886e8273) (w 0x287e1be816e90df 0x11dc03b84ab07cd 0x28be45884b4945b 0x277203ac07507cd))) (q (q (w 0xb5413c49dd8772 0x28ce1a884b49463 0xa251ac5510961 0xd4c51bc2e705d2) (w 0x255617989549473 0x22c451dca330011 0x28f64aa89e90c92 0x19223f8c7f100e9)) (q (w 0x152c1a4464980ee 0xbcc03882228693 0xa41a680f080e3 0x1d423b87f0869b) (w 0x28fe23389408fe3 0x1dc21a4c4d30691 0xa23b8c4d3068a 0x4cc1114a4185e6)))) (q (q (q (w 0x2916009814c9487 0x171a523c53f12ad 0x12d2524c7fb0c02 0x24248834d0432) (w 0xbcc2df813911d2 0x242c078413985e2 0x172c4f286490f72 0x12ac4f441398272)) (q (w 0x12ae03a81e90b96 0x12ac17882f311d1 0x4e452444ab80ea 0x153442e41398956) (w 0x12ae42b813908ea 0x7a4014813b13d1 0x28f41f288be83d3 0x28ea1f2c13b0446))) (q (q (w 0x4ec1f2857503ce 0x217423b847503d2 0x11d425585c10b7a 0x1ada09cc13903cf) (w 0x173c40341e98992 0x12ae0d7813c87cb 0x183a264c7d10f15 0x822307c0e901d6)) (q (w 0x6fc26446498236 0x812264c4c3047e 0x15042e5478b8aea 0x7c3e58a268fa3) (w 0xf42ff81f6900f 0x213c20d41f787c6 0x77c4a745ff9266 0xab428985aa90af)))))) (q (q (q (q (q (w 0x24ce14d89de90bb 0x22ee00f83751175 0x7a4a7c46f0051 0x1e6c2d842a18542) (w 0x27a6235841493bf 0x16c42d482970bdd 0x28f62498576944f 0xdb4524c3670665)) (q (w 0x1d62525c9e9000e 0x15da526c5890b16 0x29343a54a4f83d6 0x8e611c857c949b) (w 0x802528c4710831 0xb842464a53848a 0x295e05d80a694ab 0x106252cc8dd0df1))) (q (q (w 0x13da20cc0e101b2 0x1d1252dc1b30356 0x297e3a68a5d8b22 0xa2530c2310af9) (w 0x59c0854a6385de 0x29c00d8a4894cb 0x8c00380030bfe 0x29a624b8a5a94cf)) (q (w 0x14043a54a6794ce 0x29ae0df870a8a03 0x292c4f18a670051 0x29b60f58a3c94cf) (w 0x278c01482ed1499 0x17fc13585b11496 0x278c0148a6914ce 0x14345426b9496)))) (q (q (q (w 0x1d5a345c3350672 0x22d645a87010b32 0x292e00483210aed 0x1d62533c03314ad) (w 0x1bea534c7030b32 0x1bee53485950b22 0x1a2a534c9650b61 0xad4011841b06ce)) (q (w 0x10644f480288d17 0x77440a49e9856a 0x1a2e34589e894df 0x1c4a3b6c7650ed9) (w 0x1bae3b686eb044e 0x1c4e05282711495 0x1a2c15a826b0836 0x1db605280088d17))) (q (q (w 0x134416949e98836 0xe3c18f8a4885a7 0x80a525c4151493 0x121c2b84a7184a6) (w 0x14c0044485890a 0x8160ee820494e7 0x245420a85c10df5 0x29d645a85a906ce)) (q (w 0x17fa53bc31f0011 0x1c4e53a826b0e26 0x247217ac02705e9 0x262a53ac3e707f6) (w 0x105253cc0290762 0x27d253dc7a714ee 0x27d253ec1b31192 0xee44c68a7f803a))))) (q (q (q (q (w 0x29f401484151172 0x1dd220cc2b50832 0x1c4c0d98a7d06ce 0x1dd453f83329173) (w 0x644c4816e8eeb 0x245420d80a70036 0x1c4c20c89e3065e 0xd9c3ba441984d6)) (q (w 0x106400280290772 0x22e438989e31496 0x10541bd80288833 0x13e4139841a8eeb) (w 0x15f24c4c9dd1173 0x1e9c004498d845a 0x1c4c135899713bb 0x292445c4a7f8832))) (q (q (w 0x292620c87130366 0x9ac19789151311 0x29fc5248a790e26 0x9ae34589e30832) (w 0x29a197c29b040d 0x29e20e80bf01b2 0xe6c20cc3670671 0xf6c135468b84d6)) (q (w 0xec004426b8d16 0x1c4e53e80288d17 0x1afa4c4c58f0df1 0x1bb43a9875d11e6) (w 0x29fe12482049493 0x2205cc2410171 0x6cc2e1410b8216 0x81612382049503)))) (q (q (q (w 0x2a0e06480cb040d 0x1fd401481b30969 0x7a542c0e108d6 0xdf40534437886e) (w 0x22bc4b840a7800a 0x8bc47949718aee 0x8240f1805c91e7 0x77c1974a878402)) (q (w 0x2a264dc874a865f 0xa423885471129 0x223c1bd84f8912b 0x125c3454a8b8052) (w 0x13541994a8d8aea 0x2a460b284fa951f 0x18f617381e50c79 0x2a4e0d581a50329))) (q (q (w 0x14a63a885290ea9 0x14a428f851d0e9d 0x2a5615e870a8a53 0x105254bc6f90dc6) (w 0x2454199839b08da 0x2a6e0ee85769533 0x1c5411782bd1491 0x1c043ae86bf0dda)) (q (w 0x1afe0e58570845f 0x20723aec3671531 0xe6c20a4a998876 0x1be254ec9150666) (w 0x1bac36148cb9196 0x1d7437d46eb8eca 0x15dc25282228df7 0x8140a38220894b))))))) (q (q (q (q (q (q (w 0x88625284df048e 0x1be2252c0db14cd 0x299c10347658b2a 0x2a864708008953f) (w 0xa2551ca95041d 0x92c239840d1192 0x238c1114aa58a62 0x137c297883691c7)) (q (w 0x129420d4837922a 0x2a8400f4aa7882a 0x237445587009543 0x1bec1b388369157) (w 0x25c0508aa0906f 0x125c0b184fa91bb 0x1d763ae88aa9543 0x2aa624b816909ed))) (q (q (w 0x1b624abc53112ad 0x99a555c6f10592 0x15ec15e867b0c2a 0x1c0c3af87170dde) (w 0x3ac164842c8ddf 0x1a5c36c857b0462 0x165437f86f70de2 0x13e40ac83ef0dde)) (q (w 0x219c4478221090e 0xd4420899b0502 0x16c43f1808f1166 0x2a7420d8aa71202) (w 0x135400d838f066a 0x2a644ab8837151e 0x9ac25b86fb0eba 0x117e231845e8443)))) (q (q (q (w 0x28f2243c3b3109d 0xd9c19a46ef83c2 0x1bfe08d8200866b 0x121e2e584870829) (w 0x13ec480816902dd 0x207419b82b5003a 0x26da19bc48f112e 0x256423985bd113e)) (q (w 0x29643e8848f112e 0x9ac27084db06be 0xa21afc6fb0442 0x13d433e854501b6) (w 0xcdc48a8333153a 0xcde2698897091e 0x13da270c9890e95 0x136233ec54902be))) (q (q (w 0xd7c19b875d86ce 0x2322110c2210df6 0xcde20680290a92 0x4242bb435f940a) (w 0x13d40d684fa8213 0x1d7e130866a8df7 0x105240ec2bd0e0d 0x1eb42be483788ba)) (q (w 0xa445f80088f5b 0x16662cc874490cf 0x1b7a44fca6b0d6d 0x68412d481d903a) (w 0x157c0bd855a8343 0x1b8415e826682f7 0x213a12dc6f70e12 0x22ce20b841b08e2))))) (q (q (q (q (w 0x42e27b85510215 0x22fe0ee82470401 0x1faa0b4c1690215 0x35c1f347eb86f6) (w 0x23b647687029193 0x6824dbc0350011 0x49443041a183c6 0x21862eb893c824b)) (q (w 0x86a49ec8af14e5 0xfb419a4a6b8276 0x260c00442218442 0x2a6629888ba951f) (w 0xa2532ca650051 0x256c01446fb8df6 0x2abe4588816955b 0x262c547846d1499))) (q (q (w 0x26941b38915153a 0x28f40044a8f8442 0x2ace0ef85769563 0x281414d887d065d) (w 0xcd4547839b07c2 0xf86110826b03be 0x299243ec16d04fd 0x274e0f5849313a6)) (q (w 0x29961da83b90969 0x8842ff80a5155d 0x2ad60f68576951f 0x8842478ab78012) (w 0x28c13f4ab9951e 0x7ac0b68abb8052 0x2a3c44b895b1572 0x2822547c22104d6)))) (q (q (q (w 0x282620a8417071e 0x29ec55cc8d913d1 0x2a3c3ae4abd8442 0x2afe13584868ebb) (w 0x1afe29f85dd0d7d 0x7140da81070aed 0x59c13b86bf0572 0x2740f587a30a7e)) (q (w 0x291c01441c59166 0xd9455f8471038a 0x2a3c1f0826b09be 0x88445980a3157a) (w 0x7240da41c58eba 0xa429f8167025e 0x71426a89150f02 0x9ac45980a30eba))) (q (q (w 0x23aa097cabd0442 0x297a0e2c27702ce 0x7542b8412f825e 0x1afe29885ca86cb) (w 0x1edc0c7878d0215 0x42e0b280a30f4e 0x594085879904ed 0x105420b879306f6)) (q (w 0x42e097822104d6 0x7b4052868714f1 0x37c01d475d88e6 0x21f60f5887c8f1b) (w 0x22ce20d826f09f5 0x29e2475c79904f1 0x7c06380090f1a 0x1e5c13f816502d6)))))) (q (q (q (q (q (w 0x31e459841310fa 0x1e36209879704f1 0x210a3cbc1eb10f1 0x27a4421c5750826) (w 0x260c209887c90f3 0x884085878d148f 0x291c4f4812f04d6 0x9ac110812f0216)) (q (w 0x22cc1c780c6951f 0x42c5238a8f10f2 0x31e097822104d6 0x8843cb878d13d1) (w 0x9ac3cb89dd04d6 0x210c55b410b8442 0x27a41358221148e 0x4be1358221148e))) (q (q (w 0xdec004849702d1 0x1e4c3db80a3031e 0x4bc3d38415082e 0x712085c2210216) (w 0x236448089e903d6 0x28240f58a10825f 0x884135812f14f6 0x42c526412f8216)) (q (w 0x7162ea886282d3 0x100c0e382571489 0xccc26e801d0572 0x1b8c41c86b6838f) (w 0xcd41b381c684af 0x15dc0808107038a 0x28f40b484710052 0x240406383e11572)))) (q (q (q (w 0x236420d826d013a 0x5a6110812f0216 0x14a42af866f09d1 0x1b9c46787550e1e) (w 0x16443a641c58eb2 0x76c26b8737038a 0x11ac01481b5036e 0x28f4083854f0436)) (q (w 0x17842f185770012 0xa7c2d485cd0b0a 0x9b413781691102 0x23644c5841b1202) (w 0x88413584b708a2 0x31e097810b018e 0x282414f84871499 0x9ac085812f018e))) (q (q (w 0x1fac37d40c78442 0xee42b8410b9202 0x9b42bb412f875a 0x6d614d827682d3) (w 0xc7c190810b1499 0x16c20e2c46d018e 0x5a42d841c7853e 0xc7c20d81c50642)) (q (w 0x6b425a4169818e 0x8860b881db8352 0x29a2135ca950df1 0x5a40e2841b1202) (w 0x5a6063831f000a 0x10520e2c965153d 0x31e063831f02d2 0x1d2a0b4c51d0e8d))))) (q (q (q (q (w 0xae63a6826f8b12 0x155218fc4630051 0x9b44b243218772 0x16c420d89010aee) (w 0x7ac0b0827e84db 0x10641ed80c6866b 0x1ed2063c0c70736 0x494382438f853e)) (q (w 0x1bcc359871f0dba 0xf6e149827a875b 0xce21cdc39b0671 0x7b453b43e1899e) (w 0x100e20e8335124e 0xcbc0ef81830369 0xb3e16788ec836b 0x106601480a30839))) (q (q (w 0x272a243c919003d 0xddc01444cf803a 0x13761bb800889af 0x14761bd853309e9) (w 0x10da294c99d07cd 0x14d449c44338866 0x9461288806886f 0x10cc0658391089d)) (q (w 0x249c13c841d140a 0x7a299c0a50f4e 0x105c20a809d06e2 0x16161a183268a9f) (w 0x263a2f1ca0507c5 0xddc20e466f83da 0x103c12546dd84e2 0x11c44ed46fb84f2)))) (q (q (q (w 0x137626e87808eb3 0x223c6ca790f4d 0x281420b47b5864e 0x1fae0f28a308f6f) (w 0x1faa403c66f13cd 0x26c20b47eb8526 0x178e02c85e290f3 0x22ce3db8a051221)) (q (w 0x10720e0c1c10abd 0xd841f348d9817e 0x19e03380089273 0x156a231c463082d) (w 0x233e3aa873b119e 0x1a4a4c7c05307c5 0x87211fc23f0482 0x60c4d3469385ba))) (q (q (w 0x27761ba83a09397 0xa24f3c79f0f25 0x147421b827d01b2 0x2424b81eb0f2e) (w 0x59414f87910cde 0x224f4c50713ce 0x125432d4a098f22 0x1ee02f807a8cb7)) (q (w 0x77c3bf8a0b04ed 0x222c2434a0b8f96 0x284649785b0890f 0xa8650688890541) (w 0x28c61ba83cf0741 0xdd41e7843f0741 0x141c2d84a3d8a0e 0x237452b4a458f36))))))))) (q (q (q (q (q (q (q (q (w 0x105c4cb898f07c6 0xcc421c83a0948f 0xcc62848375079e 0xe860ef829b1419) (w 0x161252bc3670bc5 0x1e4a2c2c49506fa 0xb640144a69940a 0x7b42994a7785ae)) (q (w 0x125c0f588c494f3 0x29ee0b58028918b 0x1fa413f8a8f88de 0x2a5605281ed0a66) (w 0xa405189270f6d 0x2a7e08d81948f6f 0x2ade14c81cf02ca 0x24ce0ef8933003d))) (q (q (w 0x7c14d80c90411 0x147421b84189573 0x13ea21bc49506fa 0xa255ec93306ea) (w 0x14ce0f6853313aa 0x81a4eac3751305 0xd7255fc1e30066 0x58c0ca400d801a)) (q (w 0x14d45544115822a 0x14d6004835d8052 0x287e0038495143d 0x324541814b0405) (w 0x125c28e835c8297 0x2b0648a83e286bb 0x12dc2bd4ac38176 0x2ade2858ab6958b)))) (q (q (q (w 0x7c52381cf0909 0x10c41f180591116 0xa0c11b8300890b 0x9bc4f48764958f) (w 0x2a442ba827c93d3 0x16ba564c29f02ca 0xf43d645af8f36 0x10342078ac88f5b)) (q (w 0x125445d4ac98f3e 0x262c4c185650012 0x6c00e837513ba 0x141c0638ac9148a) (w 0x297413789e90eca 0x22ee41a8ab48acb 0x213405e85ff07c5 0x208c4cd85a90c8a))) (q (q (w 0x57413b40bd8876 0x21360d582788bff 0x2af24c1c1eb04f9 0x40608e810101fa) (w 0xe362b8838d09f1 0x1a9a2b2c5650e99 0x80a353c6970b1e 0x83a060c0c10186)) (q (w 0x18e40e040c38452 0x16020e0c0211186 0x29a2114c8270b3e 0x27b44bd459f8cb2) (w 0xf361e689dc904f 0x10d44bd892f0b46 0x10d43c280c70b62 0x1e4c0d5845e93d3))))) (q (q (q (q (w 0x640ef82a11266 0x2a1a150c4350036 0x10ec3cf84410236 0x24ca22fc24f054e) (w 0x2a9a449c09d1126 0x143c449804f11fe 0xa9c2d8850d0f0a 0xa9c100820903c2)) (q (w 0x6a40818140809f 0x10fc3cd85aa93db 0x2a1e0b2866e948b 0x1e340044abd8012) (w 0x2b363ce85ac9597 0x1d92567c7850882 0x277a150c9e90542 0x27a621a80c7079a))) (q (q (w 0x16ec06682fb0f59 0x2743c984510912 0x143c3ce8acf0aba 0x1be44f484ff0f0a) (w 0x1d1c28f84b70b2a 0x1a7c11d84350e86 0x31c1e689d685f7 0x1d921e6c5eb086a)) (q (w 0x1c2c2f583cd159e 0x19e433987d505f6 0x1a7c11d857d0d02 0x12dc15086cd080a) (w 0xfe426c42a194ba 0x291451342fb8aca 0x17bc2ca86f9159e 0x105c08b88fa879b)))) (q (q (q (w 0x93c2288997009e 0x13e15385b10f0a 0x165415d8a0b0df1 0x16c4286804f0b76) (w 0x209c2f782a708be 0x10ec2fa8728809f 0x101634f86cd083e 0x13c2028a270ec9)) (q (w 0x19ec3eb86790faa 0x136415082fb0af6 0x1d1c3a487430a3e 0x12dc2b284db0572) (w 0x5e40bb896088bf 0x1b8c03082d10382 0x2743c987eb08a2 0x13fc2ae82f90476))) (q (q (w 0x143c49287650162 0x117c27f850d0f0a 0x1b3411d83cd080a 0x19cc3ea8787009e) (w 0x19ec34086790fae 0x12dc17d869f0af6 0x1d0c3a3851f0286 0xae43a482a10e6e)) (q (w 0x29742b284db09b2 0x18655383e2809f 0x5e60b28a871411 0x170a027c04f0e99) (w 0x70629884610bb6 0x1a449c42a1809e 0x1072168c46d0012 0xd9217cc5c1141e)))))) (q (q (q (q (q (w 0x14c422783cf10c6 0xbee0ef8a83099e 0x2a6424b849505a1 0x77c0808a83099e) (w 0x13c15084d5099e 0xd96026800885a3 0x15d424b811d040e 0x133c50f8a99056e)) (q (w 0x125c08e8a82879b 0x68410343cf8aea 0x9241e784f7134e 0xf3406480cb1142) (w 0xb442678a1f0a62 0x68626a82a1009e 0xdd427c82f910e9 0x14c454c844f092e))) (q (q (w 0x982168c4cf009e 0x2fc0658ab90ffa 0x40417d82d10036 0x40626a84cf009e) (w 0xb4417dc37513ed 0xb46267804f089e 0xf3613086010495 0x13d44d3840d0412)) (q (w 0x32c1e7851d09ee 0x68408082d10192 0x133c027853109aa 0x27f412541018542) (w 0x1d6401441a18c62 0x5ac0d082ef05f2 0x113c24b837509f2 0x68626785311532)))) (q (q (q (w 0x77c0d080cb0295 0x13c08084df09c2 0x1d6453141018542 0x68643185c50297) (w 0x1dfa168c5cf104d 0x101616d85c9081e 0x117e26782fb089d 0x17244f982e506b9)) (q (w 0xf3c27b84f5081a 0x117c06580c5062a 0x40426785dd080a 0xa8402782d10a62) (w 0xa6c4708178818b 0x137c518801f0203 0x314063804f0a62 0x22e42b485c482f3))) (q (q (w 0x14c400f837513ba 0x2adc0bc43cf818e 0x5e6062804f079e 0x22e40b6878d11fd) (w 0xe84499868705de 0x5e400d8019013a 0x314027853103be 0xe864c48a4882f3)) (q (w 0x924117c989045d 0x1254004804d0cd6 0x13602782d10aea 0x2afc0148473082d) (w 0x60c202c37d0012 0x13dc27a867d030a 0x23840bc804d0a3a 0x31426f8a31003e))))) (q (q (q (q (w 0x1360278531018e 0x94c24a83650f15 0x19f40c2840488bf 0x117c28e84f709ea) (w 0x101629888e10236 0x15d41ba8aa714e1 0x101454c801f056e 0x31402782d1009a)) (q (w 0x11cc4f0404d82f2 0x101643a804e856f 0xa417882430741 0x1e0c20282b70576) (w 0x14c41688179018a 0x135420342b7809e 0x136150804d056e 0x2404d846d082d))) (q (q (w 0x3140278497056f 0x5e40268019143e 0x15453f822e8743 0x13dc4d3817905a2) (w 0x6402785310742 0x27cc202422f809a 0xf3443244058032 0xc0f0835d08e6)) (q (w 0x644d3822f080a 0x13dc28e8179009a 0x8be02785310742 0xadc0f081171355) (w 0x101c00c8a1f00aa 0x5e4026822f09aa 0x13606282a1009e 0x177451488530b89)))) (q (q (q (w 0x31629885dd0eb2 0x1722026c04f009a 0x7a0bcc2e508e6 0x11b42e1422f85f6) (w 0xade4f985c48543 0x13417dc5670541 0x2252026c04f0a62 0x78c03882f106c2)) (q (w 0x29c004867704c2 0x100402785c10336 0x11cc19b407189be 0x1c43188aa486c3) (w 0x15a4027853111c2 0x11cc1be853480e3 0x1e0c4c78a47154e 0xe86198853107c6))) (q (q (w 0x1c42e1875906c1 0xcc429881010742 0x13c02684df018e 0x40652b801e80e3) (w 0x3bc1e488530625 0x5e43e581d11232 0x40400c80710bba 0x137c19883fd0802)) (q (w 0x1c6026804f0a62 0x240a681f91151 0x40602b80530026 0x81c0f188ff116d) (w 0x6540af81410202 0x40608d88e1117e 0x1e1c2c7820f0db1 0x83c376414d8cf2))))))) (q (q (q (q (q (q (w 0x17c15d8231029a 0xec35f89ab040a 0x15d4206841100a6 0x1e443ca84f90012) (w 0x1e1c1688101030a 0x2adc29888e10cf2 0x291a080c1cf0236 0x7c55b810108da)) (q (w 0xf3c03041018a62 0x40400e83750872 0x18626a80c7009e 0x3ba080c0190bc5) (w 0x121418a820900ae 0x7455b811b0546 0x8ba02bc24f0202 0x5e402b8a05079e))) (q (q (w 0x15ec08080610bba 0x14c425b80c700e2 0xada02bc04f009a 0x245419984fd000e) (w 0x40452b8893130e 0x222c2858509087a 0x14c402680570ace 0x210c125404d809e)) (q (w 0x13dc27c837b0f66 0x13c02bc53102ca 0x92c4f0877480c3 0x15ac0af87a300e3) (w 0xacc29888e1023e 0x13c0e084cf00c2 0x11cc54980288203 0x4043ac85c30b8a)))) (q (q (q (w 0x14c4470811f0566 0x192a080c04f00c2 0x17142398713081a 0x4042e787590b86) (w 0x406027853100c2 0x13c12587e70f65 0x28342ba88ac829b 0x2740a685c1081a)) (q (w 0x1bea0cac04f003e 0x2a6427c857505f2 0x65400d837513aa 0x17120cac04f0a62) (w 0x6540d041c18f66 0x13c29884331136 0x13dc2ba827e832b 0x14c42e08a7b039f))) (q (q (w 0x13c0a6847308e2 0x2740a684710382 0x13c2988195079e 0x16ba0a6c04d0202) (w 0x5342e78a3d0f3e 0x40426f80c7009e 0x42427b414d809a 0x5342704109892e)) (q (w 0x5343cf864a829b 0x406026804f0202 0x4020a6c9a1009d 0x19ba062c04f018a) (w 0x15dc080c0a509e6 0x2b2c44d800903da 0xbbc2e0835d086e 0x92a0cac5db05da))))) (q (q (q (q (w 0x200c0e0c16b0f46 0x73a0e8c5311136 0x7441e7809d0382 0x14c42ed8057032a) (w 0x52e176814a80af 0x13c29880570341 0x173c0a54057809a 0x2684027805712ae)) (q (w 0x83c3714057809e 0x2a2c17886eb0297 0x32401d805f01ba 0x104427b801f0aea) (w 0x244fa89f306ea 0x14c42678109014e 0xaec2bd86790f0e 0x26c4e487ce832b))) (q (q (w 0x240138355082e 0x176c0ca899700e2 0x31426a80570b9e 0x13c2e084b7009a) (w 0x3741aa87ce80e3 0x265c038835d004a 0x15c2e785c1032a 0x31426a804f0bb6)) (q (w 0x42a038c4b7009a 0x92a085c49506fa 0x1c6027807108da 0x14c403884610b85) (w 0x14c42e14195809e 0x57c00d822e8343 0x7242b8838d07a2 0x68423884730052)))) (q (q (q (w 0x15c06284d5032a 0x1c6027853100e2 0x11841e589d90b91 0x8ba0cac5310bba) (w 0xf420e0c01b003a 0x6540e7c1a108e2 0x17740e985710382 0x31426a805700e2)) (q (w 0x14d202bc04f0a62 0x1d74085878308e6 0x13c0308a050f26 0x299c1f1406180ae) (w 0x11cc238835e80e3 0x33420080f2818b 0x2622028c09b00a2 0x13c2e7874b00c2))) (q (q (w 0x74602781a1032b 0xf442b881c90051 0x2a4c2e241c989be 0x8ba0e9c2b30a62) (w 0x42c00481d300a2 0xa41ae811f0566 0x70429881c909aa 0x314239846108e2)) (q (w 0x13402b819503a2 0x65405e8061009e 0x214c2e4404d80ae 0x73c1e4833702f2) (w 0x10c421e8a05090e 0x17740e0853102f2 0x17744ba4051809e 0x15c02887830052)))))) (q (q (q (q (q (w 0x14c402685dd02f2 0xbec026814d009e 0x22026c04f0a62 0x14a2028c2ed118a) (w 0x173c27040579272 0x4943714061809e 0x3163a186b70e16 0x37406c80570839)) (q (w 0x14fc014805788da 0x11b415087590496 0x53617885c4823f 0x47a0bcc5990df1) (w 0x2a22030c04f00c2 0x13602785cf009a 0x47e03088630f45 0xbbc3ac87d90b85))) (q (q (w 0x13c02680610496 0x136027804d023e 0x1d22030c88b0a39 0x173c0d0404d809a) (w 0x6561bd859e823f 0xdec03088d90f05 0x1c6038841680c3 0x105c1f180d914cd)) (q (w 0x7061c8841c8343 0x7261778a790011 0x73e29f82e30b91 0x172a0e8ca4b00e1) (w 0xb8c2e541d381b2 0x105c06b8938840b 0x1f144068028845f 0x15e2e381b300ae)))) (q (q (q (w 0x1962125ca550b95 0xedc40642a386f6 0x107455088f48567 0xb461fa8078856f) (w 0xbe601280230aa5 0xbee1db83b30f69 0x25c1ba878511b9 0x105c0e88997082a)) (q (w 0xa0c36643138876 0x3c126808c862b 0x1c1c36385810d32 0x23c0ac8267062a) (w 0x107427c80350066 0x19ec30a837b0012 0x168408480a70c02 0xbcc15d85c3083e))) (q (q (w 0x1e0c300400f8b96 0x3e2e586f9001e 0x1694046c11b117d 0x3c3ba824d8f3e) (w 0x170c2e582f105e6 0xc4c02684d9096e 0x52a007c04f09c2 0x24e443a805f0576)) (q (w 0x13c02684d90dd6 0x2a4a0a5c6790f0e 0x13ac3cf85a50236 0xd42bb8417083a) (w 0x22bc4e7800903c6 0xd9c2c2893910ea 0x1364007814b104e 0x2b1402784e1009a))))) (q (q (q (q (w 0x1b3411b870a801f 0x52e2e985c2806b 0x3e270804f001e 0x1b7c36185f50d29) (w 0x78c135820e83c7 0x19ec33c87d70f0e 0x1dc03686eb14c2 0x12dc49c805f0052)) (q (w 0x15242a3804d09b2 0x3c027843b083e 0x161400441e389c2 0x9ac039802884d7) (w 0x31c0f188af1272 0x1364270879f0a1e 0x3c2a48547009a 0x8bc4b24073809e))) (q (q (w 0x139c2bb85b10072 0x1cc20b841509e2 0x3c02684d909c2 0xe42e9885a8073) (w 0x13c00785470a92 0x5e402684db09c2 0xe617885ca801f 0x1a92027c02505e9)) (q (w 0x1cbc38886d3046a 0x8d438540738e7a 0x1cdc0f1c6cd0d3e 0x9ae4dd85c6845f) (w 0x10d42e884150766 0x10ec03842f59282 0x1ba409286bc8627 0xe0218ac7510e22)))) (q (q (q (w 0x8d434b43318766 0x1bdc37a86c50de2 0x3e00787488667 0xcde4cb88f5082d) (w 0x20da1aec5d30b8d 0xacc4dd435f8916 0x1c6a1b0c5c30b8e 0x245c4c243678876)) (q (w 0xe861cf8516871b 0x178442e879f1435 0x1a7c16186468793 0x1b343a687290e6e) (w 0x2122161c70b0df2 0x138400785cd00ae 0x191c34f400f94b2 0xb0e1fd82c280af))) (q (q (w 0x172147c28f0d51 0x1b5a1e5c0330176 0x1072147c717051e 0xa406c80dd0a52) (w 0x1f0c29f83cd87ee 0xf3e2ea85c70eb2 0xff634c82bd0d29 0xf32200c04f0b95)) (q (w 0xd842e389c10a92 0x1f6c27043cd8b86 0x296427085cd079a 0x1ec43008950879b) (w 0xb2c29585ba880b 0x103629087768597 0x6662918199093d 0x49e2918127093d)))))))) (q (q (q (q (q (q (q (w 0x1582219c0e508fd 0x5dc0bf817d08f6 0x157c23d830482ef 0xcb61c4832c82fb) (w 0xde221bc19312fd 0x9145374379804e 0x73e2ee81ce88bf 0x22f2132c265059d)) (q (w 0x4ec47442cf892e 0x121624988308277 0x142053c0a7132d 0x11b43b040518a92) (w 0x12262488a84890f 0x1820dac01d0369 0x644fc406188e2 0x34e2d380d28917))) (q (q (w 0xada26aca130159 0x29429942b78f22 0x139e449801e89bf 0x27aa00ac0e90029) (w 0x6ac27e8a5b0726 0x13ce3fa84b50052 0x179c42e88691435 0x170c23b84f28a13)) (q (w 0xa8424789590ff6 0x125454642a18a82 0x12261a8848889e7 0x2202152c2a50915) (w 0xc26a40d381a6 0x135602383d88917 0x11e023842f07b1 0x15b228ec2e31379)))) (q (q (q (w 0x5021ccc5730732 0x54e0ab81530346 0x1f041c0800702e1 0x113c13e80c909be) (w 0x10741c8889b099e 0x55e01180a3082e 0x1ccc49389c50075 0x1e6c48d403b83da)) (q (w 0x17844be843f0882 0x14ae26783a08a53 0x133c1d0827309f1 0xdec2a38781083a) (w 0x13f2299c4710c62 0x5ac028849506fa 0xdf420c40518a92 0x8c23981c90a6b))) (q (q (w 0x1a1a0e4c0a310fa 0x14602881ed014a 0x15863d981c90052 0xa42b2c2ef0391) (w 0x15a652285a88acf 0x22722b5c1bb0ab9 0xbfc2af456d906a 0x39424042ff8b76)) (q (w 0x197417f84808ae3 0x171a17fc6910ce2 0x157a2b9c47305de 0xc122c0c3c712da) (w 0x5c22c2c2c50376 0x12ec4a6458f924e 0x1666208827a8977 0x145e28b83a10f75))))) (q (q (q (q (w 0x139a2cfc3750535 0x2af43cf89a50a1a 0x1ccc17b44e7853a 0x1c5c07586a88b4f) (w 0x4042cf841c8b5f 0x153c004459f814a 0x16662cc8a908a9f 0x42e0858ac904e9)) (q (w 0x42c3c285a11251 0x7ac0f6800906fa 0xdd44c5410b8aee 0x15a22e4c5a50f36) (w 0x42e0858569959e 0x1fa413e8a8f0201 0x15d43c780a50b92 0x4063a5810b0ad2))) (q (q (w 0xa3a085c1930a2d 0x5520c9c7370b12 0x64409041a7834e 0x4041fd8192851f) (w 0x145c27c41018e52 0x19bc14d829906ea 0x28dc014894702d6 0x2942cf87e908de)) (q (w 0x22a42738009152a 0x4040ef88af0aee 0x16c41b8879a8203 0x8d434a419384da) (w 0x9b636186db0dc2 0xf4a1fdc227041d 0xeee20a83bb087e 0x105a080c10114bd)))) (q (q (q (w 0x9ea1e9c41d13a2 0x5c28244e782e2 0x1c1c1fd86c8802f 0x4060808a5887f7) (w 0x2092089c62f0225 0x1c2434e86cb0506 0x1bf2282c6f70e4e 0x7ac4824315862a)) (q (w 0x162653a841c8a2f 0x1d34080852904dd 0x167e426827c84df 0x22aa161c26f0585) (w 0x40416183c904de 0x1b8409286b48203 0x26d2137c6f70e12 0x1072069c5e501a6))) (q (q (w 0xf6a161c09d11fe 0x28c20c81710722 0x297a1e4c0250046 0x40615c81011032) (w 0x26ec3e283b30b11 0x15a42e3857305d6 0x15a623685cd1092 0x2a222c4c02502ad)) (q (w 0x72417c45c98a66 0x72601287ab05de 0x72401480511511 0x40423683cd0ad2) (w 0x11b41e685690b92 0xb6c2e341c98202 0x11b41e781c885b7 0x9429a41018202)))))) (q (q (q (q (q (w 0x21f400441c98046 0x7260e480a314f2 0x1e9c0b3815d0a9d 0xf3626f800882bb) (w 0x167a1e7c1ed1001 0x12f4419454f900e 0x4061f98100897b 0x15a61d983af0959)) (q (w 0x172625885510959 0x166213ac78504e9 0x1e7c220878502ca 0x1d322ccc43f0f36) (w 0x2aea0b4c74502d2 0x4de25781370206 0xe3c2eac55505a5 0x1e7c2cc83270822))) (q (q (w 0x4043d388b08bc3 0x179e34688b08bc7 0x17d624785e3087e 0x1552317ca3510cd) (w 0x192e25884ad0362 0x10520e4c1c91559 0x1966013802509ae 0xbec1a784d70775)) (q (w 0x15dc0f581ed0f32 0x9c012843f0672 0x242c53a42fb8202 0xce62bb884503d6) (w 0xeee3d384171162 0x242c20185e10c95 0x1a340f587990672 0x10fc2cc88450aee)))) (q (q (q (w 0x123c2f343398f3e 0xbea19cc43f0672 0xf9c1fb882d1162 0x10fc3cd833906a6) (w 0x25aa17dc1010776 0xc9c1c8844f0442 0x293c26780091216 0xeec29581c90443)) (q (w 0xbec53c88b1138e 0x225c11043398202 0x14ac4e388b10672 0x4041dd82fb14f2) (w 0xbee2f289b48443 0x161a19cc7970011 0x402069c0d30bca 0xd3c3be43bb9162))) (q (q (w 0x2acc44d827a87ef 0x14ec2a881710146 0x40426584b1095a 0x222a201c529099e) (w 0x72653c81c90586 0x105c05188f70b91 0xe5c2b742c3882a 0x12bc22781a3073e)) (q (w 0x106420e853b013a 0x2416184030646 0x29e408084cb0392 0x14ec1cc43978a52) (w 0x172401483450396 0x2416184cf0792 0x29e408084cb0392 0x29b41cb85ed0a52))))) (q (q (q (q (w 0x14a453c88b11022 0x72608082210996 0x107413a83230c95 0x15dc16182710882) (w 0x9d400441cb8012 0x9d60d784b48443 0x2419185d50366 0x105c20e84410442)) (q (w 0x72c2bb884504e2 0x6cc2aa41cb956a 0x40452781ca8367 0x72e08085f50392) (w 0x3240f6859f09bd 0xe441be844f0012 0x2acc20b841d1136 0x1fd43e284ae8443))) (q (q (w 0x28c11042718b92 0x107419187988443 0x192c0518ab30b12 0x72408082710442) (w 0x3241e642218396 0xdf4295844f14b6 0x72420e84170722 0x14ac3c843458396)) (q (w 0x2941398009132e 0xd160e581c9068a 0x18f419182750ba9 0xe44267889b0702) (w 0x6cc0e5841d082e 0x2acc0e48221068a 0x1fd451d42218202 0x6cc11080a3014a)))) (q (q (q (w 0x29dc08083450392 0x2acc0ab41b38392 0x88613882d902af 0x6cc0f581cb0202) (w 0xa3c4ad42758392 0x2acc0ab802913a6 0x6cc0e581eb0202 0xa3e080827509a2)) (q (w 0x48400e84cf105d 0x404559815713a6 0x6cc14781eb000e 0x72c080827509a2) (w 0x1a32090c1c914ee 0x178c05281b38382 0x404090848f0776 0x15dc36e80088243))) (q (q (w 0x7060e48121156a 0x1e6c0e5c16104f9 0x9d60f5843f0f3e 0xa3e1d983af0909) (w 0x1f1a0e0ca4f0381 0xbda1a2c37b0a86 0x19bc443888100ea 0x9c01281c90f36)) (q (w 0xebc3d38391091e 0x124400480a5083a 0x4840e081010926 0x5c4065866e80eb) (w 0xe5e2678381889e 0x1e9c20e839100ea 0x124c2478009014a 0x48401381c10922))))))) (q (q (q (q (q (q (w 0xc8c3f040758202 0x55c20e81ed0012 0x9c416c80dd0146 0x14a40e481010996) (w 0xd3c3b6412180ea 0x14e42b484ad083a 0x40403a84cb0242 0x55e44d84168243)) (q (w 0x7ac29482210391 0x40403a84cb0242 0x40403a84cb1022 0x2940d987a68243) (w 0x9c1b683808367 0x1e9c0d9841d099e 0x124c24788b1014a 0x40403a85290242))) (q (q (w 0x59428584f680eb 0x1d61f980748243 0x26a20e0c8450279 0x12b42688577108a) (w 0x9c53283b50772 0x12ba0e4c0750202 0x9fa110c1a9035a 0x38401d427f8b1e)) (q (w 0x11bc03a403b81be 0x9c454a890a81bf 0x40452680df0b92 0x242c2e440df8392) (w 0xdf4085854e81c3 0x15140b584fd0826 0x293418f810b92b6 0xc7e08081c900ea)))) (q (q (q (w 0x13d406384a70cb5 0x241be89010a56 0x42c01480a30076 0x1d406f831f149a) (w 0x29b40808ab30392 0xdc420d403b8202 0xc9c1ce83e0818f 0x2ad420784130326)) (q (w 0x31c3cd40df8202 0x37c1c7827b0f3e 0xa4485848903b6 0x1d455a80e10012) (w 0x72403a846f0202 0x12b201dca4f0076 0x382063c3b50772 0x37e26580c7000a))) (q (q (w 0x240148221079d 0x132c063827101be 0x40403a803b08de 0x37c410894e81bf) (w 0x40401d84cb018e 0xf3c070403b80ea 0x31c13880290442 0xb4c06340df80ea)) (q (w 0xa41908275076a 0xbec16a82d7081e 0x1d40808a4d01a6 0x42c01440d38076) (w 0x70453240e1818e 0xa440c810b09a2 0x34c40c80e10216 0x38608080750076))))) (q (q (q (q (w 0x42c07083450051 0x34c40c80750202 0xee03a846f0076 0x40401d84cb01bd) (w 0x34c410802881a7 0x1d401d84cb018e 0xee03a846f0202 0x40401d848f14bd)) (q (w 0x175c3fc87b28077 0xec430810108c2 0x152c1a784ac80eb 0x34e17689e4818f) (w 0xdec1b68849072d 0x1e9c014841d0a96 0xec0698003014a 0x21244e340df8202))) (q (q (w 0x4042a5800907ee 0xec06980290076 0x22c403a80df0202 0x29b4080807501be) (w 0x153409b40758202 0x124c0f580290f66 0xec236807481bf 0x55c26784e680eb)) (q (w 0x8c13f81df082e 0x38605182ef08e6 0x1f4443085cd14da 0x11cc17785730bb2) (w 0x1d6080803b00ea 0x19aa085c37d1399 0x11c43fc41379456 0x64e2a387b282af)))) (q (q (q (w 0x69e0148551034d 0x65420e84950ed9 0x656238854706f6 0x10020e0c0eb0d2d) (w 0xc8c45341c98a96 0x172c06c83d3083a 0x886075869e83b7 0xcbc14c818304f9)) (q (w 0x14c458427583be 0xa66074830284ff 0xb4e24880c70831 0x65400487a30a69) (w 0x1e8428b805103da 0xbee1fe869683db 0xf8a18fc4c90d75 0xf442b743218876))) (q (q (w 0x15a424984dc868b 0x7942a587b6869f 0xdc6069831105d6 0xd3a063c491018d) (w 0xb4a1a7c4150f4e 0xb4e0698a9d122a 0xe0624883f70051 0xe3e37088090e11)) (q (w 0x74205ec5cf0179 0x6842e541d18046 0x170c17185f0872f 0x1c21ccc54d13ca) (w 0x10540138023109e 0x76e01281da873f 0x15fa1ddc4c30e39 0x21642f843cd8462)))))) (q (q (q (q (q (w 0x281421d82a30732 0x170c3e8848f07da 0xf3e3e881a10a82 0x1e9c05184d7155d) (w 0x11b420b841501a6 0xe5e236839687c3 0x152c25388c90051 0x24541f081d1072e)) (q (w 0x7462368415082e 0x19cc0ac84e5119d 0x1a041ed836b0cce 0x15ec2f8841d0cf6) (w 0xa42b982ef0146 0x212c28c854b0e92 0xe642808439096e 0xfb40e8843b08da))) (q (q (w 0x7460e8843b116a 0x212c014843b069d 0x11b406983ed0f56 0xb0c05180de869f) (w 0x1f2431740df882e 0x1b9a161c54b0702 0x1e1c10886ed0b16 0xc3c112857f0cf2)) (q (w 0x12c402f80d50246 0xf6c485818107ce 0x28c2f883350526 0x1d24161857305de) (w 0x37c50284390876 0xd3c2a581b31162 0xfb4069837105a6 0x37e1f481d108da)))) (q (q (q (w 0xa41cc843b073d 0x11b40ed83e907da 0x2a7418988b48423 0x11b40ed8211018e) (w 0x31e06f83e903a2 0x742bb81e11165 0xd4400483ef0662 0x260406b88b10fc2)) (q (w 0x105420b89150052 0x31c2a6854b08da 0x31c21d88b4818f 0x2f454440c781be) (w 0xfa41e740bd818e 0x1f440f680a7153a 0x1f42063c0bd08da 0x140c36a40df8342))) (q (q (w 0x262439f87010e2a 0x15ec34286070d4e 0x1f4c25b83ef0e92 0x23840c080090ade) (w 0x10e444583d109ee 0x2a7406f843d140a 0x29c15d854107da 0x11b408f87d103da)) (q (w 0x177424780610bb6 0x18605e82a1018e 0x9da05ec92d0b59 0x7ac01481670f66) (w 0x37e072896c818f 0x57448983ef00b5 0x1c405d803305da 0x213c01184170642))))) (q (q (q (q (w 0x59e013846d082a 0x59c2f8826b0b85 0x9c236806107da 0x21d4178891c82cf) (w 0x59c29f83e707de 0x11b420a899d082e 0x174c1b3416780c2 0x794184892083a3)) (q (w 0x15440d6807103b7 0xfbc43a85c7123a 0x213c0b382e307ce 0x267420b80270046) (w 0x59e030846d082a 0x92c18889150625 0x35c014891d0766 0x105c1f683e707de))) (q (q (w 0x1842368415133a 0x12fc38e416782ce 0xc4448a807083c3 0xfbc06b891d1432) (w 0x105c4ce816707ce 0x59e2368061082a 0x1a04339858b119d 0x7b63b185010af6)) (q (w 0x26e40b3843b0e95 0x74e17c81d282cf 0x5420b3c3e902cd 0x92410e42118236) (w 0x13e40c0856e84d7 0xb0e2e982aa8527 0x10ec18989971539 0x1524011848d05a7)))) (q (q (q (w 0xfb4236816700a2 0x59c2a4820485c7 0x71a102c2e308da 0x212a0e3c43b0a1e) (w 0x11b453481c707da 0x151c2b342e382ce 0x11b453481c705c6 0x8aa102c20502ce)) (q (w 0x16c04481f702a2 0x241c1f181050ece 0x62c0c789150aee 0x1e1424b85b10502) (w 0x25c19b80a1003e 0x74420a82d306ea 0x3c0b3843b082e 0x105a02dc06108da))) (q (q (w 0x35c3e740899222 0x25e4cb841706aa 0x16e102805b09c1 0x151c1bd87c70329) (w 0x13c4050841c820b 0xcdc169418f8012 0x11b4457874b0876 0x16c102898902ce)) (q (w 0x4140e3856680b7 0x11b40b38a6900a2 0x14c408287bc832b 0xd12082c16708da) (w 0x68421e84391116 0x68605381a5153a 0x1c64cb8a9d00e1 0x14c423681a10b95)))))))))) (q (q (q (q (w 0xa4a0d0c02902ce 0x2814243888b0756 0x14c43c1837b087a 0x68406e87ce838f) (w 0x21d405381c706aa 0x1340b3853108da 0x16c082806107da 0x6540388166809b)) (q (w 0x16e236804d0862 0xffc4cb8a9d0111 0x11b402681670862 0x16c0508009115e) (w 0x10c423689970fba 0x13646a8167009a 0x132008c4db0021 0x57449d404d87d6))) (q (q (w 0x18617685fe80b7 0x1c61d7832307a5 0x2732044c2f11485 0x27fa050c02506f6) (w 0x190c3854105886e 0x1cdc34f86b7113e 0x59e140815d8e8e 0x9c20cac0710839)) (q (w 0x8c01387d1091e 0x71e02687288343 0x4b20e8c38f0ded 0xa14461412d837a) (w 0x4290849c840b 0xaf411688df016e 0x9c62e9851c8457 0xa4e4f885a110f1)))) (q (q (w 0x99a169c48f09ee 0x5d6142830102ea 0x16e02d80610f3d 0x16a030c3c30b01) (w 0x1eba02dc1df053a 0xbb41ae42e38a7e 0xc26116876a85f3 0x185c03086370029)) (q (w 0x83c38c82c7067e 0x8c36f88910982 0x19ec31d8237032e 0x197c33c87870ce6) (w 0xcec34286070d06 0x280c3408665093a 0x158a36 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,164712784203381060304669810682378391371804),(6,812168458712587121297870618648),(7,1049465171914481850),(8,5030631862445380626379100524970136),(10,1361014694149164390337466932409301590880148215956588896278),(11,4575283480918569091100),(16,222656339492894),(26,105565196853305),(27,819753549076562071),(28,1148548761762848943),(29,1144051209248342203),(31,4464526443736432287763),(32,10330469444392132485142),(35,1531277205324603421),(38,17114554581),(39,932350688801276086),(40,1148547112294113455),(43,45942760196547914907476021),(45,77078356052853433270968495),(49,1252017190694215701),(50,1252030385236402197),(51,873798943896707223),(56,8634076146023494377626),(57,5679668967948992883933763276242966),(58,136903896236219),(61,10330856755609555116052),(62,5679629346612556948573374094950420),(68,9408663734191960432790),(70,846777347407716521),(75,5172596350271066059957984623657119),(79,873801142920011931),(80,8670969634171181809810),(83,8670969634170376544442),(91,96725429056287803458363437),(92,36574175444388093037453337),(94,9445872497405590020283),(96,828761849185181853),(97,11437526295343385714710),(98,11438017259179548672059),(99,9408767322481753350302),(105,1148544913472184495),(111,279803768207655981692475416604),(112,42374254112287959981840845611786846367),(115,11437274092115052650518),(120,140201021522070),(124,11363464596172608692259),(128,136904634491092),(130,8744752085973725454484),(132,130857723322531),(133,71032583243123724316295314),(136,1387144422915153961),(137,1747420847360221218),(138,71335294173751263377039523),(143,1148557009375551710),(144,8892402629447102455981),(146,11437445232199628939305),(147,13208377720715449065507),(150,18776887064540341645370834747547467804),(151,9445818463006825767088),(155,524942193923226597285644402834),(156,17114652855),(157,1040440927611838622),(165,1148557009174118593),(166,1153061708312797359),(169,574473698252265855907775398024),(171,1153061707843330255),(174,96722921015237595484061756),(179,96722921015237596893479064),(180,139654084771951),(183,71335294344902343740719266),(186,792376528217839109524144103450),(187,61150978456985183217012938381191389221),(188,1917114),(189,13577312605488242360365),(190,500948815519637478309935522196852308377648),(196,594281343638898662748470952072),(199,591806371546135859856751739039),(201,1148549312391143611),(202,1053964373293850778),(204,7261894953888432445936156946137135),(205,1035932928931324066),(207,1396176911138742319),(208,9408897951063156179119),(211,72241877939066984071413896),(217,8634076146023695605907),(218,855786745685713044),(224,6862873395893990015009),(225,11216124833512066236456),(226,56221729135165843711418514),(227,17114554452),(228,77077544396107593316516022),(229,6936818042713255731354),(231,1148550411030372527),(232,767590531287221683568400334886),(233,77077876491556762013655195),(235,1080961229026295973),(237,77682892619015061048213670),(240,109959283810407),(241,84631891733479849017909270),(243,140203236516023),(244,109962438058089),(246,41875712499088505114676239257926836334),(250,106115422937241),(251,66498779274552056322916405),(258,2292152470063406320357208804802588),(264,70124376051731828506411144),(272,83569393803297),(276,4612231011162609066009),(277,147288729148815590294851251667157611224488038779758551717594284060),(279,84633072379159158811435030),(280,864791194214801465),(281,36573843403010711197589529),(282,84628386424216047893815318),(284,13872771297529086025832),(287,756688308402659385),(289,819747501359702073),(293,631425591512845717163984273591),(294,77682818958157147962515625),(296,7527140876319328665753),(298,140754468823221),(299,13208688504274579947623),(300,72846488553457668425375913),(301,6369231270719526713488124816998426),(306,1144019870682701883),(309,7010587006259187359894),(310,5679629344195222336144917345517590),(311,767590531287221683573232558176),(312,1148557008972554415),(314,7527113854721228750996),(319,1040456322788008085),(323,2292152470063406320357208804917278),(324,11363577187812761837597),(327,1040445327000658083),(329,42706581403551242515292888316429811859),(330,539799590273130441112164728978),(332,96717644530288698296041501),(333,112162871140533),(336,140754603040999),(337,8781708649257691111597),(338,869294245160394905),(341,1153060608600088769),(345,9408915959963302092986),(346,14228742341),(347,584378731125942617324121309343),(348,2081020),(353,1148557008972718273),(357,14093884486097931083823),(359,8892402629444485013660),(360,1013409982320926866),(361,5213205737738114978612196333142163),(365,1153061707239137467),(366,113262651236535),(367,96717644530288697490612249),(369,1148557009375445167),(378,631425893449125689646181499099),(380,9408979010356340285615),(381,7084387493900917923864),(383,8518926504459893220884854073851969),(388,819747499278868537),(390,17047716058),(392,1148548761762881719),(394,767595368392479715489584840816),(399,4746499831681866260926254182637633),(406,7464728953445484798667905785438274),(407,918837140468826260),(409,5679629350240220396136532833419286),(412,8670843517437421772946),(420,9408879922918737649830),(422,1148525119041421462),(430,1148557008100139198),(431,141302345457866),(432,633902377990606257510365749434),(434,873797844385079445),(436,38085258972482823352860702),(444,932356736383549611),(448,8523382158137434161310),(452,111225344864159682557222981),(453,1585326998728319008),(454,69520392793304725548499106),(461,121510263587013),(464,1135039063399309484),(466,13577312604388730855503),(470,767592344971126034494074978376),(477,109959283875945),(480,12986944728738533318729),(484,38884422118876493127331454452682211487),(485,116558635663509),(486,1693459025222631545),(489,8634076146023695663258),(493,7527140881267734954138),(498,1148557009375371445),(509,767586904509735764204760522774),(514,1148557009375445175),(518,14462756321575989264414),(534,13909137799641668452384),(537,12986944728738600329247),(539,15906611389),(559,1139516820879220884),(561,1013430877135560858),(578,1071983718196240547),(579,1148538315060330682),(581,76472601789873624123146395),(594,122608030015637),(597,860287595661549730),(605,111225344864159132801376304),(606,111225344864161881983033385),(610,1040432131384615062),(611,131954818482281),(612,36574175493945281862967337),(615,1135030266232471725),(618,1531274456545533981),(622,9408830389920308936850),(624,2064570),(628,14093884489946221781047),(633,1058470717337813140),(640,138554573144173),(641,96717644530288698228908057),(642,762638771867976949219611312224),(644,139104395993269),(650,131957302050973),(651,15772115107),(654,1153061708111552687),(662,636378258548598685000694874270),(665,5172638443255195945284219491180731),(680,131405465313438),(688,9408974513905283481787),(689,999907981746692263),(690,77078319217912082282799263),(693,111225344864161882050142255),(694,128658296987795),(696,12986944728737795022879),(706,96718234826095758131191840),(715,1917019),(719,846779546229661850),(723,5152284218620532411803110768787630),(727,9371810764144247578657),(761,213859441066002),(763,216058464321554),(764,216059135492124),(765,220457182003228),(766,224855362748446),(768,140201558532279),(769,3481897),(770,544986138151419924),(771,3547457),(772,3252489),(773,213310356422684),(774,2878034374362090684444),(775,29319255323512129057988617),(776,220457316237342),(777,222656205258780),(778,3416379),(779,213860246470686),(780,140203773485214),(781,217708537167902),(782,3416411),(783,3186967),(784,869297544567750809),(786,153387106943006),(787,131954281685163),(789,3514649),(792,1148547112294277310),(793,574474002033287802400930152614),(797,3416373),(799,13020618931),(800,1139516821147672730),(802,139104396091548),(803,29319587364915352709799961),(804,6936804533563641110676),(806,3219781),(809,3481929),(810,12987016787982040137801),(811,139101912703165),(812,999920078253842627),(815,3514721),(816,1148557008100139191),(817,3088743),(818,3481959),(820,1153060608600088764),(821,6789217068525479542932),(822,918837140670292132),(823,986391685037899923),(825,3481969),(826,1148557009375518942),(831,3449209),(836,8670825501939333480623),(837,7158138430403755819156),(839,544996035031523398),(841,7600927854263769907350),(871,12986944728738130567197),(887,15503630499),(895,6936804533563976687785),(922,819742003801809045),(943,5030513005693503166717893411012756),(945,136355549855849),(946,1523839),(947,864791196093849657),(948,8855473099851233566804),(950,986394983572717723),(951,206716307120231),(952,8523301092793580413097),(953,1693419987928932408),(955,215509513912350),(956,2877989338365145890834),(957,31132717844420014532444178),(959,869299194237984922),(960,1148538865957069002),(961,1148547112361484495),(962,139104127639708),(963,3383607),(964,1697891148137685030),(968,1062978719374139562),(971,1058450378654703779),(972,13020651699),(973,139101912670395),(974,1139541013624758459),(975,139103053766828),(976,15772475570),(978,11437445230550160171049),(979,999920078253678739),(980,66499000599488435621978266),(981,140203705983135),(984,1148557009375445199),(988,1040435979809480854),(991,130305752391836),(995,1071985917487964323),(997,112163139592373),(998,1040455772226789542),(999,140202431004822),(1000,1148547113099706558),(1002,3383679),(1003,3416405),(1007,544968544019193892),(1008,120409812099222),(1009,139104395894977),(1010,1153061708514517182),(1012,129207314800794),(1014,1139515171880214682),(1015,74962256325246109491724454),(1016,1148526768912973971),(1017,9371950397727291392174),(1019,1071984270166999241),(1020,1153061707843354831),(1022,1148521271623344282),(1023,8781695141208057634985),(1026,12987016787982039982112),(1029,1071985919501590726),(1031,544992735691186244),(1033,206716306726967),(1034,9334921797192333541524),(1035,15168192699),(1037,1153060607593291933),(1038,7822284278442500808763),(1039,9445872496305608679618),(1041,1153060609002741948),(1044,111225344864161882050404425),(1045,1148557009375559868),(1049,111225344864161882050142249),(1052,13208364209916567019561),(1053,5030565002197725974164590453653668),(1054,13208377722364784074822),(1055,792315781392589500881251532832),(1056,837767947586076827),(1058,15168135351),(1059,1153061708111864030),(1060,1148557009912447198),(1064,1153061706165313710),(1066,1917146),(1067,1139513522209980564),(1070,1153060609002479789),(1071,1523803),(1076,139103322218668),(1077,139103053717676),(1078,1697890048626040868),(1079,1040435979809628329),(1080,71939757254703061325463722),(1081,9408668240540568248486),(1082,140203706245310),(1083,554655475281256294918944678040),(1085,13208364209916567019555),(1087,57430913249739798144680103),(1089,7158192487895150117023),(1090,140754602959038),(1091,1067481766225600674),(1092,9335110951675620638893),(1093,132507057873052),(1094,1058458075168858268),(1095,132507192090782),(1096,8191259701116008644754),(1100,1071983720075485350),(1102,15168102547),(1103,105564391481393),(1105,103366442524835),(1106,136347026006057),(1107,1071984270166769859),(1108,15772180658),(1109,17047716026),(1111,15772065955),(1114,16913350842),(1117,128658297020563),(1119,846777347407683748),(1120,7859182271295569412253),(1121,34155733437280435375947804),(1123,17114587310),(1125,105565599555647),(1126,1022421581367271574),(1128,96718234970215894344867865),(1129,855785096552530073),(1131,1769967986112372780),(1133,1153060608599883932),(1135,96717644530287048760139807),(1137,57430839444746905639542934),(1138,105557210390581),(1139,1531274456545730627),(1140,127006949097630),(1141,873802793932513434),(1142,9371810782839703584831),(1143,589848),(1144,4464580474287577030694),(1145,544992183921860649),(1148,1139539913106489500),(1150,98966449619093),(1153,131407411994782),(1155,15772082339),(1156,12987016787982040137805),(1158,9482765994899462119626),(1159,131956831412335),(1161,1139515171880214698),(1162,13624737989),(1163,106664910143639),(1166,100065961246871),(1167,140203236384958),(1168,1148521271623344298),(1169,111225640025578958186094633),(1172,990912328102273181),(1173,12544222869319833788441),(1175,139101912670389),(1176,7859159753297432559769),(1178,1148557009375469775),(1179,11437553318590484504614),(1182,1058463023441027221),(1183,7646748228274855644839621587116095),(1185,7121298999197572677802),(1186,9334921800491271078058),(1188,71335294362929935181734050),(1189,8670825501388973662362),(1193,855784546662473897),(1194,1148518522240155807),(1197,1062978720179380399),(1198,1148557009039925468),(1199,1071985919434211494),(1201,102266259726501),(1203,1080969476370210990),(1204,130305551278274),(1206,34155032438498081972142108),(1207,11437553318590417379366),(1208,129207784456373),(1209,13020602547),(1210,1153061708312879279),(1211,1153061707239137439),(1212,1153061706165395630),(1213,1153060608600146101),(1217,846779545692692634),(1218,69520023853916902279889046),(1219,130307363242181),(1220,1523837),(1222,1693419987324641335),(1224,1148557008301629628),(1225,1035952722691031239),(1226,614090803816416128958354473145),(1228,837759151493054619),(1229,1153060609002922204),(1230,126457461932231),(1231,64079857656643871671869592),(1233,8781713157805590405283),(1234,1139540462862295221),(1236,819753550150434983),(1238,810737553594581141),(1239,100617462005913),(1240,1148520721666203814),(1241,9408708772937415934118),(1242,1153060607593291963),(1243,106663500800151),(1247,1153061708111790287),(1248,140754603040975),(1249,1153061708111470767),(1253,11476992165),(1254,8191340768108593004690),(1261,1153061708514443471),(1263,1139540462862434491),(1265,120960977461407),(1266,1148544913472209071),(1267,9335110969269954240684),(1270,126456052408487),(1271,1153060608599826522),(1272,9335124487216131555484),(1274,71939794188730202729169068),(1277,1067454278904684692),(1280,855784546461098137),(1281,13872496541113814360117),(1283,9335137999664885350570),(1288,1139540462862434485),(1290,1148557009375428795),(1291,1139532216055341243),(1294,6936804533563976655011),(1296,1139547610694721729),(1297,1153060608667197621),(1298,8523224525002509721750),(1299,628950013665729859171968057531),(1302,9408915964908688171167),(1303,1071983718196101266),(1305,1071983720075387046),(1307,113262516986039),(1308,1040440928148873399),(1311,1148557009174143183),(1312,1148531167496429742),(1320,9408830389920309264538),(1321,7121289989799294681252),(1324,2080954),(1325,1062978719843868847),(1326,1917055),(1327,2081002),(1328,13872816334623797616744),(1329,1148531167496462510),(1331,102265185853589),(1333,8523251547150365376687),(1337,959373385405841557),(1339,113262651236539),(1340,9298158932676165722259),(1342,8707921659766834151599),(1344,1153061707239121071),(1348,2064618),(1352,8707921672961711890605),(1355,105565600006207),(1357,15168102581),(1359,71333560148283137287602345),(1361,11437846049267728703510),(1364,8781713157804248031390),(1365,7084387493899240202298),(1368,127006613586066),(1369,15168135349),(1376,990909029634605204),(1377,8117526770766685905051),(1379,96718529974004236287385648),(1382,9445872506752915439803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e41c2812d060d 0x1e6c07580410286 0x248434d82630502 0x54105806f1362) (w 0x127c19d87cf00be 0x19943158607093a 0x1a0434186850c76 0x6cc2a881ad0cf6)) (q (w 0x21d411b8a030a36 0x1b24383872f0ed2 0x9c393872b0e5a 0xbb402881970046) (w 0x16c06982e305f2 0x1d0a00ac04d08da 0x95a020c46d01a6 0x13640428087034e))) (q (q (w 0xcec3e7889100f2 0x34c0118763093a 0x9c23680510366 0x199417688750a32) (w 0xbe43b3857f0d02 0x104236805b05c6 0x18ac03781e280c3 0x17c39b857f0d06)) (q (w 0x15444d88223044a 0x54030831103ca 0x8c013805b05f2 0x1d2a00ac2ed08da) (w 0x127419d889103da 0x1dbc34086650972 0x8c28c8a7901a6 0xbb4028804110ea)))) (q (q (q (w 0x76c3a3801508da 0x171c2a881ad0be2 0x8c013846d10ea 0x21d200ac01505da) (w 0x5617680150a7e 0xaf4384404182f2 0x184a028c6f70dc2 0xe9431a847d0856)) (q (w 0x99c00088c302b6 0x1cdc366828311be 0x1be4394870b02ea 0x197c34086730c2a) (w 0x19ec34286070d06 0x23c3a387670af6 0x13fc07b88af082e 0xb4c00480b10882))) (q (q (w 0x29c4f884f7096e 0x6842e182bb0356 0x65c02689e5091e 0xe413884e3002a) (w 0x11b417180410a92 0x8c085800880b7 0x6ac1498a5a80c3 0x3e62a485cb0b86)) (q (w 0x2842085c4eb1219 0x54412e811b0f3e 0x4b61fc836302aa 0x1aaa0a1c0150df1) (w 0xd54115836302a2 0x83c02f87cf0676 0x1b8c0cb8027024a 0x19e43c386810cca))))) (q (q (q (q (w 0x19ec31d86850c0e 0x1cdc3b3870b0afa 0x15dc45780ff0e86 0x3dc24b89f10162) (w 0xaec007803904e2 0x29c0d581a5035e 0x3de236854910ea 0xfe435c80b90d41)) (q (w 0x17c3e78355025a 0x1c34372822d041e 0x4b41aa40ff8e72 0x8b4107805f0f9e) (w 0x3c370870904de 0xd5409686b682ab 0x494107805f0f9e 0x101c03487ce824b))) (q (q (w 0x1e7a0adc04d1326 0x5d64978a11153e 0x2e432386ad0d86 0x1e1c09283f90d2a) (w 0xc22092c57b0cf2 0x496092876702ea 0x83c02f812d0f9d 0x23cc35881750ece)) (q (w 0x3fc0aa81250db6 0x3c2bd86790f0e 0x29f41ba815b08da 0x3dc03080f90216) (w 0x29c0e381ab0b86 0x21d415d81af034a 0x152401c805b0ec6 0x54171804104e2)))) (q (q (q (w 0x1d1c0a1846d004e 0x54270846d05c6 0x212427040158e92 0x134080854d00ea) (w 0x1b3200ac01508da 0xeec3a440418186 0x1ada030c74700b7 0xe0207bc747114a)) (q (w 0x3e602686590736 0xcac30640ff9562 0x7ac07c8008824b 0x4b609a834881f3) (w 0x1ae0ee806b04d5 0x53a0a1c18302e1 0x45c09888bf12ce 0x4c6123824d09ba))) (q (q (w 0x19aa0aac5d305b5 0x14dc2f8415b8926 0x13e20b8c5cb0b8e 0x1e044f385a102ca) (w 0x5d62a385c306f6 0x1f420cbc0150051 0x140c34d41a19482 0x69639387070d92)) (q (w 0x1be436688e504cd 0x29420d3c67b0c2a 0x22743cf8963038a 0x151c01282a309fa) (w 0x258c10341ab86f6 0x107427c85a514ce 0x940d5810b0f06 0x13c2e180a70c7e)))))) (q (q (q (q (q (w 0x151c0a5837b0b96 0x4f6081813c8217 0x133c04d888b13e9 0x1340508783083a) (w 0x8ba04dc37b0a8e 0xf340e386830c56 0x1b402f87ed02aa 0x28c20e80710fc2)) (q (w 0x1dc23680150052 0x28c20e80710fc2 0x1c600a846d0052 0x105c00384cf0791) (w 0x5c401480a307a6 0x11b400a8a63009a 0x38400383d28143 0x154c2ee80290146))) (q (q (w 0x21d42e380710142 0x54236804d14c6 0x1e44531833880e3 0x143c0b2829f0cde) (w 0x14410740a193ce 0x1c40bc40518dc2 0x3640ca87ce80e3 0x78434740e181ba)) (q (w 0x18b41d3861082e3 0x6ec2ac809308fa 0xa0c1448ac704ce 0x65639b87470d9a) (w 0xf5c31683890bf5 0xa0c14482670126 0x1f5c0b9805b0d9a 0x18ec34086730c2a)))) (q (q (q (w 0x6543a3857f0cf6 0x1ca437c870b0e6e 0x18ec30a865f0c0e 0x15fc33d86830d0a) (w 0x240ac87670056 0x4241a589f112e2 0x107c3cf84410b42 0xb9406e89e30f9e)) (q (w 0xa840d082bb014e 0x10243e88541091e 0x47c01480cf009a 0x11b400a80710142) (w 0x24e129814e8057 0x312067c26f0e71 0x258c0c081ef0126 0x16840a082b70aee))) (q (q (w 0x1be400280070f3e 0x26741aa8097080e 0x28400780291326 0x1e1c1ae85c7002a) (w 0x15ec026846d0cf2 0x1c4236811f0ec6 0x2a5c02b40938056 0x1be428286cd0e16)) (q (w 0x25c4457818e80af 0x18ec02b8728812f 0xfe404b8a610cf6 0x28401480930686) (w 0x13443a835d002a 0x1c4236811f0ec6 0x20740d240938056 0x18ac303833300ae))))) (q (q (q (q (w 0x19ec34186850c76 0x17c036809714c2 0x24c24387e106fa 0xd7400a80a10052) (w 0x47c3b1804d10ea 0x1b6015807108da 0x1f3c19d81710e85 0x1464014806d00ee)) (q (w 0x24e00a802b10ea 0x88c09184a30e85 0x199404983430c7e 0x1f3c19d857b0d02) (w 0xa43b1806d00ee 0x1c4015811f002a 0x1b643a851908da 0xf3433d863b00ad))) (q (q (w 0x13cc01e860480af 0x364026805712e2 0xd541fc8231083e 0x28405380dd0f9e) (w 0x1c44f181c705ca 0xa403682f30056 0x101a015c46d002a 0x15942704057809a)) (q (w 0x1c401580150052 0xfe407c80fe8057 0xd4c3e7802500d2 0x1b61fd86de80d3) (w 0x9d4036804104d9 0x1e7c21f87870c56 0xf343d386790d06 0x1a403c891d0e6a)))) (q (q (q (w 0x13401280150392 0x55c2e9891f0576 0xac1a987cf00be 0x864517404188da) (w 0x152c3e780410fe2 0xac00a891f06a6 0x21c0c486b68083 0x1f3c41c8123010a)) (q (w 0x14641db8743093e 0x13640aa801510ea 0x1d8c2bd86810cca 0xac23687b10082) (w 0x1d0c41e874680d3 0x11b43d8833b0e8a 0xa740ef820280db 0x21c04180c30d9a))) (q (q (w 0xaec03687cf00be 0x19e4332878700d2 0x1d8c371857b0d02 0x11b401587b10082) (w 0x22ec448406987f2 0x11b40348057068e 0x15e020802b004a 0xacc1b0852d10e9)) (q (w 0x1ec4012801500ae 0x15e020802b08da 0x193439b832d07ad 0x1d0c34783410c9e) (w 0x18ac18b80730e52 0x1a0c24c87d70ce6 0xd5c0b0867b0d02 0x248442281b50af6))))))) (q (q (q (q (q (q (w 0x17c037840700ba 0x107c3cf84410b4a 0xedc20a87cf0fe2 0xc442e385190766) (w 0x1341d1801505d6 0x10401587b10ec6 0x17623680570cc2 0x692034c56d1399)) (q (w 0x18ac3038333045e 0x15ec09886830d0a 0x17c03784070022 0xea415a87cf0fe2) (w 0x21d415d8069075e 0x174159800f06c2 0x1043b180570cc2 0x11b43d88025002a))) (q (q (w 0x15ea007c04d0056 0x13e43b18159034e 0x168415d810b06a6 0x5d40a58487011e) (w 0x27043f487830c62 0x54007854706f6 0x3e015846d0f62 0x46159804f10e9)) (q (w 0x1e4200ac00f1511 0x29413980091116 0x18c429987c7013a 0x542a3837b0fd2) (w 0x106007802b009a 0x1e0c26783a113e9 0x3c026801506f6 0x170c00885dd10ea)))) (q (q (q (w 0x11b401580410566 0x92c04d88b48023 0xacc43a8011001e 0x1d24020846d0056) (w 0x465168954801f 0x11b42e687f9032d 0x384026800f0202 0x173442485c70a82)) (q (w 0x134007810108da 0x11b43fc8028802b 0x5403a84e08057 0x532007c04d001e) (w 0x17443a540158a7e 0xb443e74041801e 0x198c41e4057801e 0x1c543ad84b9131a))) (q (q (w 0x162c3ab86ed0ea6 0xbb453c80570676 0x174423080d30046 0x17600785db0bbe) (w 0x1a624e86631319 0x1b9c387874f0972 0x15c19d805d0eaa 0x34c53c88750a32)) (q (w 0x176c011846105da 0x22d400785d10bbe 0x12f202bc00f0ba2 0x1b444a986bb0a02) (w 0x1dcc34086730452 0x1c3c3a786a30972 0xfd42ef858b0e5a 0x6c44d882250e96))))) (q (q (q (q (w 0xbc44f280390a32 0x1744026805708c2 0x176c3a3800f0bb6 0x3c2e884e1001e) (w 0x2a04442404d8e92 0x3c230804d00af 0x10d406c8462809b 0x17600784610b8e)) (q (w 0xae02e804d0055 0xac17a89350051 0x174026800f08c2 0x1802015c0410e96) (w 0xaa026c86f025a 0x102015c7450b16 0x3c2e885611312 0x152401c40418056))) (q (q (w 0xdec1af800e8073 0x2672020c02b0082 0x3643e7841d07e2 0x221402b802901ba) (w 0x1184423800f08c2 0x26fc0158041001e 0xac00784610082 0x1d34007c00f07e6)) (q (w 0x15041aa402b94ba 0x16fc07140418a8e 0x64400f40578b7a 0x77c101866d00b2) (w 0x1b6222892e80bb 0x1c60dc82bf05bd 0x21a2039c4371445 0x1e62d585a9053e)))) (q (q (q (w 0x20e19e833f0ef1 0x21a2042c1350f99 0x7a043c5ad0a1e 0x7ac0e540938dfe) (w 0x26e16486e2812f 0x2aaa050c79b11d5 0x22aa052c8ed04ca 0x4da053c30d00ea)) (q (w 0x11fa018c66b0062 0x123c55940c38442 0x34e22a874c818b 0x1cc206ec00f0e61) (w 0xf62070c00f0b1a 0x164c3a640438086 0x1e43ce808681c7 0x21e0c681d880f3))) (q (q (w 0x17444ae806d0b55 0x3fe15685aa81f3 0x25e2080c0eb0905 0x244a084c51d1382) (w 0x42e0ef829d052a 0x236a061c0c30e6d 0x26fa08fc5ad088e 0x234a096c02908ce)) (q (w 0x27d42e541318492 0x1ffc3fb84c6826f 0x23043e580928297 0xd2c203414d849e) (w 0x1842bd414f87ce 0x55e16c827682ab 0x3320b0c1910239 0x1f44387417181aa)))))) (q (q (q (q (q (w 0x260a0b9c70d0e2e 0x304077417582da 0x3be1e381008183 0x16aa080c549118d) (w 0x36417b418d8a2a 0x47a0c7c27d04ee 0x252a036c97b00da 0x150c44c411f85ce)) (q (w 0x13dc1d984fa8323 0x65e0ef827c832b 0x80a0d0c4690051 0x119c0d041a58796) (w 0x15412482028343 0x27044e1885080ab 0x636157818c834f 0xafc1608285050d))) (q (q (w 0xcc05d810a8357 0x77c14e885704fa 0x6ce2c987308177 0x1b5a0dcc47513b5) (w 0x21520e2c6d10b22 0xd44453402b8056 0x3c01d8a58838f 0x1454508403b87da)) (q (w 0x60c08541c98036 0x324435843b00a6 0x270c179812c80a7 0x20a441987048193) (w 0x109c195880e8217 0x72e2108432825b 0x2b20ecc0030151 0x1405740038006)))) (q (q (q (w 0x2a600280a8815f 0x22002c0050159 0x12c00440338066 0x2604c80088097) (w 0x4c204cc7710c7d 0x79408f40ad83ba 0x1560ee8054823f 0x552098c0db03a5)) (q (w 0x6842e341558af2 0x3262e880c91386 0x1ce334807312f5 0x24da0d0c45b0ae1) (w 0x18cc10d41d38246 0x26dc06b80a883b7 0x78406b81d883c3 0x7860ee869281af))) (q (q (w 0x78e26681350965 0x245c10c84910969 0x204c37141ed890a 0x866124893083df) (w 0x231a114c5230819 0x8ae2e185c505da 0xa2117c0a30f51 0x167c20b841b0762)) (q (w 0x146c390422f845e 0x146c3a242318e3e 0x9da11bc7470e86 0xecc1bf424b946e) (w 0x13e2126c4f709f6 0x8f403f425d830a 0x125c126407f81d6 0x2b342d4424d800e))))) (q (q (q (q (w 0x99450b866884cb 0x72e22b81ca84cf 0x9ae1df845308f9 0x7744d7819b11a5) (w 0x9b62f582aa8337 0x26ca137c37d0f31 0xa9c529427183ba 0x2400f427383ba)) (q (w 0x94125818e84ef 0xdcc00f418f8046 0x5b40b2809f012a 0x1e5c454809e812b) (w 0x231a125c2ef04f2 0x272c42b4015802a 0x73c01442839226 0xa162108604839f))) (q (q (w 0xa1e15382a511f1 0x6e62ee81b9039d 0x26a40a481470411 0x25cc0ee84b5038e) (w 0x5261488156828f 0xa620c4c1410311 0x148c2b541c7851a 0x91c254813e839f)) (q (w 0x2a6c46685cb0446 0xa2624b84fa8413 0x3ac120842d0b05 0x1b042ca86ae851b) (w 0x18fc10b868a8527 0x123c2a184fc842f 0x94e1298648852b 0x27d210cc1dd0431)))) (q (q (q (w 0x18fc1c6425d84ba 0x1fc0328080853f 0x250a032c0eb047a 0x8a4491407f83be) (w 0x10ec0b1824c8103 0x25a0b1c44910d6 0x21ac21d879b0916 0xb0c3a640978892)) (q (w 0x8f61618a588453 0x274494826f045d 0x6cc117c43b11f2 0x6ce114823d052e) (w 0x1640a6830b0505 0xaac3c2850d1182 0x14c40a414d83be 0x59444480bb0616))) (q (q (w 0x8bc0a68a2710d6 0xaac51087e303be 0x14e15382c304da 0x2ee08588290d65) (w 0x2c038862500c9 0x19623d83068017 0x4f2038c0fb027d 0xf5405340fb8352)) (q (w 0x2cc04840a78b3a 0x384053402f805e 0xd4c0f683e68123 0x2ce110870a814f) (w 0x56a016c02d041d 0x386249849106ca 0xc1a048c0910e51 0x1dca068c30101a2)))))))) (q (q (q (q (q (q (q (w 0xb14106410b90da 0xed4300413d8256 0x19d429b87e503c6 0x13e413485aa829b) (w 0x14f428387b10762 0x56e17782ed0052 0x1ec20f1ca171429 0x7743d0412f825e)) (q (w 0x78e0f18822841b 0x15740bf83870bf1 0xb1c3bb417f8abe 0x30406a81e08443) (w 0x9140ee82dd061e 0xdbc1bc82768183 0x5ac0b280950052 0x1fb41e58856812b))) (q (q (w 0x6ac46840d58492 0x25e22580968357 0x78612281dd0435 0x6e20f6c35303d9) (w 0x25d20dcc5dd12ee 0x17740dc88c70a7e 0x80c127811c8373 0x86e14881df040e)) (q (w 0x12b409184b711e1 0x29dc2a183530322 0x17120c8c48f0576 0x56e29885cf02b6) (w 0x8720f1c5cf03c5 0xbac02a87fd01ae 0x24a06bc1df0492 0x24e0ee892f00aa)))) (q (q (q (w 0x185c031819d0425 0x2d414c419d8c3e 0x674311802d0092 0x85c04f813a8093) (w 0x234c11187b90116 0x7941f383511472 0x125c4d1408b80de 0x87c4cf8984813f)) (q (w 0x14340bc40b583ba 0x20209dc29d125e 0xc1c06880e91186 0x2060df84b90332) (w 0xc1c2c2828b0c19 0x1d2a068c96d044e 0x125414f40918122 0x13b4004827c8333))) (q (q (w 0xa6c02e4009892a 0x22a428b891680bb 0x15d4004419d83ca 0x12ac13d40098aee) (w 0x4042e340fb81f6 0x38c2e6822b0326 0x1d61f680750e62 0xac03a83ed0121)) (q (w 0x1d607e81428057 0x217a048c57501c1 0xae01d87310056 0x186201dc0e901bd) (w 0x16343a5405780ae 0x3c15c40df8e62 0x1e244c640df81be 0x443d540e1845a))))) (q (q (q (q (w 0x1d22074c1e50262 0xe444fa40fd8056 0x25ec49781018b8a 0x56c298885d0b56) (w 0x281a098c5070b9e 0x4bc4f88495103e 0x32c158818b030a 0x141c0ad8531001e)) (q (w 0x32e2e7899b0262 0x32c15481010cad 0x173c283899b1056 0x1a22065c53102b6) (w 0x37a080c8c70b82 0xfac4b440cb8196 0x158c2e5413187c6 0x2cc2414143918e))) (q (q (w 0x123c4c9415b8e6e 0x62e0158762830b 0x101a0c9c02b09b1 0xac2f841bf8056) (w 0x85e015825e8427 0x98a10fc02b0bdd 0xac13042278056 0x8be01587ee8453)) (q (w 0x289a11ec02b1329 0xac41d424d8056 0x16e015805a849f 0x53a030c02b00c1) (w 0xac3af414f8056 0xae01580f684bf 0x37a07bc41d0e61 0x4ec06f425584aa)))) (q (q (q (w 0x25e0f580968277 0x52204ac16d0129 0x1244519414983be 0x24e124809282db) (w 0x63a0f5c01d04e9 0x9240cd415782ae 0x3e00780d6831f 0x51a06bc5cf025d)) (q (w 0xdd4398412f8aea 0x66e1be8730828f 0x1cc2130c36d0e61 0xdec398426388d6) (w 0x9b621a873084d3 0x1cc2137c45d0e61 0x10fc398427588de 0x9ee21d873084ef))) (q (q (w 0x1cc2051c0a30e61 0x1044398409d813a 0xa4622087308507 0x1cc214cc3770e61) (w 0x105c398429b8eda 0xa8e20a87308543 0x2aa154c41b0e61 0x10241bf40ab8812)) (q (w 0xac620483828557 0x2a2057c409015d 0x10240ec40a98812 0xe204800283b3) (w 0x1132002c4090009 0x173c0a642b38812 0x26bc0d780ac829b 0x15741c3855e815b)))))) (q (q (q (q (q (w 0x12041e0803a835f 0x109430642b5878e 0x2014241845708a6 0xd6c1ac83890c1e) (w 0x157c0dd817b1246 0x10944b642b7878e 0x3215cc4830716 0xae401d80eb0712)) (q (w 0xad422b861b0c12 0x157c0dd82b7067e 0x361e389230ab6 0x562e780150809) (w 0x19442fb81270bf9 0x1b3201dc3410c9e 0xa2093ca89041a 0x247c2e589e50022))) (q (q (w 0x2894048401183ce 0x12440ee824900ce 0x50c25a40678926 0x246178860106a6) (w 0x50e36681dd0021 0x173c06b80ff03a9 0x19c04840d7829a 0x1adc39b80b90d3e)) (q (w 0x152c51f82bb0e16 0x50c07e82e10c02 0x1312033c6cd024e 0x18042a5806703da) (w 0x29a033c6cd0286 0x246300854b03ce 0xbc406b80670e8d 0x49c0a182e10c02)))) (q (q (q (w 0x2a22033c4ff0d9a 0x94a00ac0cb002a 0x97409b818f06ca 0xf9c1a383af037e) (w 0x241c2bb8495122e 0x172c300831103ba 0x15a053c0c9118e 0xaac00d80f50006)) (q (w 0x1c24b810309f6 0x91c038813f01aa 0x25540358077043a 0x29c2a386190b7e) (w 0x231c33081dd01ba 0x4da001c0c9034e 0x16fc1d780ab0032 0xf9c06c860105d6))) (q (q (w 0x24f448b868b0412 0x69c00188a9120e 0xe46381dd01ba 0x37c27f80dd0b2e) (w 0x252200cc0670d9a 0x84c13882450332 0x69c01c8aa908ca 0x9c27f85010a92)) (q (w 0xe617889530046 0x2ac2d881fd0d15 0x13e4155801b0722 0xa7c11181a91226) (w 0x2aa42bb8495122e 0x9c0ee80dd0a92 0x6e17889530046 0x59c2d8841f0185))))) (q (q (q (q (w 0x1a0c342865f0c0e 0x8fc0c584ff0b06 0x114405680fd0e16 0x254c2e585c50ba6) (w 0x13fc01c80f905e2 0x181c0d5892280d7 0x2e434086850ce6 0x1a7c37c86b70b06)) (q (w 0x1d1c39b870b01fa 0x7844398913044a 0x1ac28c81b1035a 0x2b44a9803901f2) (w 0x1b340ee801905e2 0x19c00a818b09fe 0xa8c25282a8802b 0xe606d80aa8033))) (q (q (w 0x195a021c42f0085 0x19e2d585a904ee 0x1ae13a82630051 0x1c60a7805f0469) (w 0x80c10382471395 0xa7448987ed0796 0x8c03a815680ef 0x29e13b801e80eb)) (q (w 0x2b605f81d90232 0x42053c291014d 0x22407840118122 0xca044c63f122e) (w 0xd4419340338152 0xa6c15040918922 0x2fe13682a28173 0xa8a061c09d0551)))) (q (q (q (w 0x9a427a40c9828e 0x12c0cd82a881ab 0xa4404e8175019a 0x51c00f404b81da) (w 0x35206bc4f50242 0x20a06ac48f0a86 0x21ec24f849d0256 0x29dc14183da8107)) (q (w 0x9f206cc1651522 0x3b62ba84950536 0x3fe076819501b1 0x40e0cd849509e9) (w 0x27408182cf0535 0xa8c06d88408243 0x287453941278552 0x26b4098412b92e6))) (q (q (w 0xa6404e805d0172 0x1ac15182a104c2 0xb5c4da830b04f6 0x1d9413d824d14ee) (w 0x7dc0e241318b66 0x1d9401a80bd04ca 0x16b42d482810276 0x2f613d85b3043e)) (q (w 0x1d9404e88f902d1 0x9ec15085b30b76 0x2b0c47c41378b26 0x244c3b2413b84f6) (w 0xf8c1f7813111fa 0x2f428a89150f7e 0x4ec13d82a10546 0x114415182a107d6))))))) (q (q (q (q (q (q (w 0x4c62c9827b0b62 0xec40cd8a770141 0x23e4286809d0186 0x1d940b4827b0b62) (w 0x16cc09885bb026e 0x1d92050c593017a 0x164c05e80a1052e 0x1c0fc81528143)) (q (w 0x8dc006871c800f 0x1c2c3a387370e86 0x1a0c33986530cbe 0x2f60c585830d02) (w 0x882098c59701b9 0x90434f4137858a 0x4ee07e83ef0e16 0x281a09fc645043d))) (q (q (w 0x9fc1f14143911e 0x8f44fd414d930e 0xe744b4831d003e 0x220a7c3e3029a) (w 0x164114832f022e 0x269447c850d00ba 0xda004c29d03be 0x54202ec91d02e2)) (q (w 0xf8a0a9c19313da 0x16c447c896900b2 0xe00d800282af 0x4fa00dc1dd0f42) (w 0x4fe1f1805907d2 0x1d340bc85930185 0x87c09f8645122a 0x4fe1f485ad0b62)))) (q (q (q (w 0x502050c8cb0141 0x21e0438151020e 0x31c054c0a90931 0x37401380230b3e) (w 0x7fc08b8188818f 0x228c0b04087810e 0x31c0438229049e 0x5344c3819307c6)) (q (w 0x77c1f785770026 0x4fc1f281c90b62 0xac4027891e820f 0x1bbc53980910726) (w 0x2cc402404f81ba 0x197c048c71d0e8e 0x1842c187370d06 0x264c39a83e6829b))) (q (q (w 0x4c04380270046 0x25cc0fd8006804f 0x1e00980270aee 0x1c18a82370175) (w 0x64c39b814d08a2 0x1a0433983e3009e 0xfbc2c186790f0e 0x2a8a003c4ff00c2)) (q (w 0x53c2de83e700be 0xc7437183df017a 0x1e1c00389690df2 0x4ec08385830cf2) (w 0x16b44c880dd01fa 0x16c41f280610392 0x7644434007827e 0x1ff449080c701d2))))) (q (q (q (q (w 0x1ea013c01101ba 0xc941f3869f0166 0x18ac10c82470256 0x13e01e85830d06) (w 0x2ec388807d0d49 0x17c10a85cb0a32 0x1bf400586bc80f7 0x1ae203ec6a50e46)) (q (w 0x2ec41e82310992 0x20f4386407d80fa 0x1d5203ec07d0e22 0x21e390870f063e) (w 0x1ec45181610401 0x21c03e833b07ce 0x114422b8453009e 0x18ac339820b01ba))) (q (q (w 0x15dc34286070d06 0x19940ee80110e6e 0x18410c85830d02 0x9c048803d09fe) (w 0x15dc39b898707c6 0x8642c186830cbe 0x724030800703ba 0x4fc1f289910b62)) (q (w 0x87a003c0fd0276 0x16c4283807307d2 0x2bc0664027800e 0x174078802301e6) (w 0xf8c24a831d0aee 0x23e402c81570012 0x2a6a004c99101ba 0xfbc0ab8009092a)))) (q (q (q (w 0x97a003c007004e 0x77c19780098236 0x260048206804f 0x13e39d85910e81) (w 0x16638b82330d51 0x9a02ec3dd000d 0x9e224886b012e 0x2610381190011)) (q (w 0x1c02e802702f1 0x13c2c9805880f7 0xb9c47483e708a2 0x6d403a8491136e) (w 0x81c08c884503d6 0x114c005404f83ba 0x1aa4381823308ae 0xa4c2c987250e2e))) (q (q (w 0x1a0c31581e90e6e 0x2a2005c6850c0e 0x21140f58075009e 0x17410381190016) (w 0x82c225827b083e 0x2340f4858303ba 0x110c07e886b00f6 0x2e1f7813b000e)) (q (w 0x1c7439b80ef0e8d 0x1a0c32f869f0e16 0x107c07e813b0b06 0x2c1f280610886) (w 0x11fa005c3ef000e 0x1cdc06985930b5e 0x4ec2bf86830cbe 0x110c13d841f01fa)))))) (q (q (q (q (q (w 0x940c2404f800e 0x9601c80ab07ce 0x56a01cc3ef009d 0x54c067404f878e) (w 0x27c40b686270306 0x144091805f00ae 0x57c097405183a2 0x15d42a0835113e2)) (q (w 0x57c4f8405992e6 0x15d401b8619069a 0x39c07786fc806f 0x1a0c32f86790f0e) (w 0x1c4425d817280eb 0x1d6340867300ea 0x1d438280e70de5 0x17c371820f05f6))) (q (q (w 0x13dc28c85bf00ae 0x16cc27181b70302 0xeb202bc6790f0e 0x15c1088315009e) (w 0xdc01184770282 0x1402880590326 0x9c004857512e6 0x58c039827b083e)) (q (w 0x4c005886b0a1e 0x19e43c3844b01ea 0x1842c186830cbe 0x110c07e803907ca) (w 0x6c02e813b000e 0x2c003886b0a1e 0x161f583ef0072 0x1aa2003c28f0529)))) (q (q (q (w 0x5e2004c717051a 0x4e002800b853a 0x1c2c2ca81c10605 0x1854303825b0012) (w 0x12dc2bf867b0d0a 0x1ac0ac825f04b2 0x23c1ca81431332 0xa8c15483e301b6)) (q (w 0x4ec0a38019024e 0x1124157828101fa 0x24bc286829d014a 0x4c039821f000a) (w 0xc0a004c0e307d2 0x1a1430387370166 0x2a5c38580610b06 0x3f409d83eb0502))) (q (q (w 0x241f28005053a 0x1f54050400987d2 0x1d3403085830cf2 0x1414e80fd0276) (w 0x29f4471401387d2 0x245c13a806b0286 0x51c24b88a90546 0x5e42bb85110892)) (q (w 0xab400481dd0026 0x4e002829d125e 0x15dc48b80250d15 0xa7448388a9127a) (w 0x120200cc1dd055e 0x2a00dc3bd08a6 0x1400480130032 0x1340c5400b87d6))))) (q (q (q (q (w 0x6409840138056 0x2400580dd07d6 0x223a002c3ef000a 0xaa4004c1210146) (w 0x23f4560400b828e 0x6615082a307de 0x50c283814713bd 0x9ec133816b043e)) (q (w 0x6413a806b14ba 0x1d341f4800504f6 0x1d343b2874d0b26 0x794008401987d6) (w 0x108c21280d08023 0x2440ad801b08ae 0x1d1c1e3870b0166 0xfbc00dc71d0e6e))) (q (q (w 0x1b3406e80110dc6 0x1a1430386830cbe 0x640f180610afa 0x4600283e9006a) (w 0x22446380410621 0x233411182270266 0x79428b819d1152 0x6c37182eb108a)) (q (w 0x1d1c006823707de 0x1c2c38e87370e86 0x194c33986cd01ba 0x181c341865f0d02) (w 0xd42be80110d0a 0x78c030800507d2 0x1607e83eb0032 0x17dc2f980810225)))) (q (q (q (w 0x6442f80dc801b 0x463948005800a 0x23e200cc26f017d 0xa840a3809d0f36) (w 0x164c137826d0032 0x6e17388708033 0x1d3452f80190ec9 0x4d404c81da8033)) (q (w 0xc0a011c48f09a6 0x202a012c3050386 0x9e25b818b0696 0x135201bc34b12bd) (w 0x10ac48440398852 0x1cda020c6cf0c16 0x12dc0a5404d8032 0xd640d08124809f))) (q (q (w 0x18438e833b078e 0x71c0918037096a 0x27bc366896f016e 0x1b8c1648593045a) (w 0x194c3c3865f0c0e 0x19e434186850c76 0x87c0f7867b0d02 0x1340088a5f091e)) (q (w 0x1d3429385250a32 0x68201bc7470032 0x185c2db80e5107e 0x1952028c5270a4a) (w 0x5ac477806b0842 0x3ac05988710116 0xa2c18083070576 0x7940288041037a))))))))) (q (q (q (q (q (q (w 0x1b342da85950df2 0x197c3038255006a 0x13c2bd86830d0a 0x87c3a68519006e) (w 0x1d1c52f848f0032 0x5f201bc04d0022 0x1f5c366804712da 0x181c34086730cf6)) (q (w 0x116c22c857b0d0a 0x10ac1c4880e8083 0x1b8c16484e90082 0x1062bf86810ce6) (w 0x13e04580710d3d 0x1ac0b585450035 0x164c02081e5009e 0x1b342ca86f9091e))) (q (q (w 0x6e2bf86830c56 0x2143e681d30dc5 0x1e1c00d805b0056 0x31401a857f0cf2) (w 0x4401b85950df2 0x123c00c874d000a 0x6e3a3804d14be 0x7bc01582250045)) (q (w 0x19fc0aa857b0afe 0x1c2c52f801b0d22 0x87c12a8a5e8037 0x6c48740238032) (w 0xa2c03240378e9a 0x106306896d02f6 0x13621583c5127d 0x10446b838907ad)))) (q (q (q (w 0x6bc00b40418eee 0x2dc02081bb039e 0x19cc22c845b0b72 0x11c34286070d02) (w 0x15f433d87d70c76 0x5fc145810a802f 0xefc3bb88c312da 0xbfc16582cd009a)) (q (w 0x1b3402380170b76 0xdc3a387290e86 0x1f5c33987d50e6e 0x19ec34086790cfe) (w 0x167401180350afa 0x138c00c874d000a 0x1c2c00d818b14be 0x9dc064401781fa))) (q (q (w 0xa4413b888c8037 0x2414e89a5032e 0x5c52f87650a0e 0x1fcc14880b88047) (w 0x35c3cc879b04f2 0x40c004895b013e 0x14bc24784f5028e 0x1d9452f80170a0e)) (q (w 0x11e40318604806f 0x18a431c802501d6 0x116422d86110042 0x9e42cf85a68043) (w 0x107c05c800b0f36 0x1e64345803d0c0a 0x16ec28c8103013e 0x83c09e805f0042))))) (q (q (q (q (w 0x1e1c3ea85570f4a 0x15fc34286070cf2 0x297c00b85070012 0xd400887430dc6) (w 0x6439b80370046 0x1d343b2870b0136 0x9a414880c28043 0xba40b28029003e)) (q (w 0x7943cd827904fa 0x9dc0054023823e 0x296428380090046 0x3f400b8a5f0042) (w 0x764019400981c6 0x414489819705de 0x77c2d68869030e 0x3e42e880dd053a))) (q (q (w 0x554009857a8017 0x63400581788027 0x1b400485090ba2 0x22005c0090ba2) (w 0x3c03b40178262 0x24002829d05d6 0x25b4182400f83ba 0x1dec07580430652)) (q (w 0xb403484a10092 0x1240414021845a 0x8418c803b01de 0x62c3a182bb005a) (w 0x8ac08080c50b96 0x181c1eb81cb04d6 0x1f5c33287870cbe 0x19e43418685050a)))) (q (q (q (w 0x7bc116867b0d02 0x1d1c39486e30842 0x92c30c870b0e6e 0x374002829d03be) (w 0x2400b80cb03e2 0x2406e885f0016 0x56c102815c8043 0x80c0588055048e)) (q (w 0x1d0c0e785a30f0a 0x1e8400a80030316 0xf640e5803d034e 0x1f5c339865f0c0e) (w 0x19ec34086830d0a 0x1ca437c80130842 0x3c38587370e8e 0x5c065802103ba))) (q (q (w 0x2406e80050016 0x1e2001c0fd03e2 0x37400b885f0ba2 0x5b440b400b8012) (w 0x150424780e10246 0x4e0cf8368801f 0x1f7a00ac02700b5 0x34409b82fd02fe)) (q (w 0x19cc1c4800f12da 0x4c34286070d02 0x15fc33c87870936 0x9ac00a85b309c6) (w 0x72c37187470df2 0x1504341865f0196 0xf5c2cd86cd0072 0x1f5c06e87370842)))))) (q (q (q (q (q (w 0x1ca4385857f0cf6 0xc6c205400f806a 0x1f7c08781770bee 0xec25040138516) (w 0x4473812d0252 0x166c01780130c1a 0xf5c30887770c5a 0x72c135813d007e)) (q (w 0x1d1c3a18421050a 0xe438587370dc6 0x181c007818b0e52 0x19cc33287870cbe) (w 0x1a0c34287d70c3a 0x15fc33d86810cf2 0x32c01a86cd01ba 0x2c0048005002e))) (q (q (w 0x4e400440018006 0x7cc00640058002 0x12840a28319021a 0x1adc44f81230222) (w 0xbac0378a010446 0x62c2cd86f903ca 0x180c339863b0e8e 0x1a1430386810cca)) (q (w 0xf5c01f82850e86 0x1cdc495869f0842 0x3742bf867b0fae 0x340658596801b) (w 0x1400880010d9a 0x3740058003006a 0x607e870b0012 0x29dc4a240038366)))) (q (q (q (w 0x66c13484ef0f32 0xa5c2d888f90186 0x45407f40058002 0x1e1400f8165039a) (w 0x414b829104ee 0x1d94004c593000a 0x360cd80f68017 0x12005c00b14b9)) (q (w 0x86a007c59304f6 0x77c3bf88890796 0x21dc07d40118002 0x220a009c87f0346) (w 0x240c03580a3001a 0x1e5c009822f0a8a 0x90c00c848f0322 0x95a006c001052e))) (q (q (w 0x34009c7430a3e 0x85c2c986810cca 0x1b8c005802b0af6 0x65c18581a48017) (w 0x9dc00f81651112 0x77c4f780050522 0x1d1a002c001052e 0x3c2c980050016)) (q (w 0x12a002ca5914ba 0x7a005c001052e 0x93406a827701b2 0x363c28001091e) (w 0x2b42c980ed0329 0x1fc0a4819714ee 0xa1c31087851396 0x3e0008297054a))))) (q (q (q (q (w 0x164c005800d0025 0x1411c86810cca 0x3c004802b0032 0x1d1c52e80050012) (w 0xc52e40058eca 0x13d41dc801a8013 0xa43c2801f092a 0x254051809d0536)) (q (w 0x1e5c444894502d6 0xa5c16a864103ca 0x165437c8a5d0002 0x1ca4022823b050a) (w 0x2439b869f0d9a 0x2004c0050032 0x1d94004800503ea 0xb5402980108013))) (q (q (w 0x1c0b0400b8002 0x1e24789cb032a 0xb740608a6b03ad 0x1e12281dd000e) (w 0xc05a88af0061 0xe000824503ba 0xd9424a81f502dd 0x23404981170722)) (q (w 0x23e43c2827308be 0x4153800500aa 0x13ec159819a801b 0xd9408e8495003a) (w 0xe44128400f9396 0x272c00781190512 0x8643c288f9001a 0x774153801900aa)))) (q (q (w 0x14000827308be 0x45c0058764801b 0x34002800104e6 0x1c001400b8012) (w 0xa9c00c800d0016 0x14000800904e6 0x422001c74d14ba 0xc09880010ba6)) (q (w 0x1914053881a8007 0x42f480670a26 0x38c0dc8000800b 0x1400140018006) (w 0x6f80fd0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h105 h107 h108 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1317 u122 122),(R u108 Z2264 108),Z3333⟩,⟨(R Z553 u44 44),Z1481,(R (R Z2460 u44 44) u64 64),Z3862⟩,⟨(R u65 Z828 65),(R Z1609 u64 64),Z2755,Z4088⟩,⟨(R u70 Z1086 70),(R Z1901 u69 69),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 Z1086 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1373 u123 123),Z2330,Z3390⟩,⟨Z619,Z1517,(R (R Z2618 u49 49) u59 59),Z4026⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1676 65),Z2812,Z4108⟩,⟨(R u71 Z1139 71),Z1952,Z3198,(R u71 Z1139 71)⟩⟩,⟨⟨Z433,Z1394,Z2365,Z3591⟩,⟨(R u70 Z670 70),Z1537,Z2656,Z4047⟩,⟨(R Z950 u67 67),(R (R Z1768 u3 3) u43 43),Z2843,Z4146⟩,⟨(R Z1184 u8 8),Z2022,Z3247,(R Z1184 u8 8)⟩⟩,⟨⟨Z480,Z1426,Z2411,Z3763⟩,⟨(R u71 Z732 71),Z1567,(R Z2699 u114 114),Z4069⟩,⟨Z1035,(R u108 Z1833 108),(R Z2885 u64 64),Z4167⟩,⟨(R u121 Z1251 121),Z2161,Z3301,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1321 u122 122),Z2276,Z3353⟩,⟨(R u108 Z568 108),Z1487,Z2471,Z3868⟩,⟨(R u65 Z835 65),Z1617,Z2782,Z4094⟩,⟨(R u70 Z1095 70),(R u6 Z1924 6),(R u61 (R u57 Z3106 57) 61),(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1379,Z2336,Z3427⟩,⟨(R Z628 u69 69),Z1522,Z2633,Z4031⟩,⟨Z913,Z1698,Z2817,(R (R Z4116 u50 50) u114 114)⟩,⟨(R u71 Z1148 71),(R u71 Z1988 71),(R (R Z3205 u122 122) u125 125),(R u71 Z1148 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1404,Z2372,Z3616⟩,⟨(R u70 Z677 70),Z1541,Z2667,Z4052⟩,⟨Z986,Z1778,Z2847,(R (R Z4150 u50 50) u114 114)⟩,⟨Z1196,Z2043,(R Z3261 u125 125),Z1196⟩⟩,⟨⟨(R u107 Z504 107),Z1456,Z2418,Z3817⟩,⟨Z755,Z1572,Z2730,Z4073⟩,⟨Z1043,Z1848,Z2902,Z1043⟩,⟨(R u121 Z1258 121),(R u108 (R u107 Z2250 107) 108),Z3305,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1346 u25 25) u59 59),Z2311,Z3376⟩,⟨(R Z601 u5 5),Z1508,(R u121 Z2528 121),Z3883⟩,⟨Z856,Z1635,Z2793,Z4098⟩,⟨(R u70 Z1102 70),(R u70 Z1940 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1385,Z2356,Z3498⟩,⟨Z633,Z1528,(R Z2644 u123 123),Z4035⟩,⟨Z926,Z1730,Z2834,(R (R Z4133 u50 50) u114 114)⟩,⟨(R u71 Z1155 71),(R u71 Z1999 71),(R (R Z3209 u122 122) u125 125),(R u71 Z1155 71)⟩⟩,⟨⟨Z454,Z1413,Z2382,Z3651⟩,⟨(R u7 Z694 7),Z1552,Z2682,Z4058⟩,⟨Z1000,(R u107 Z1786 107),Z2854,Z4154⟩,⟨Z1204,(R Z2059 u72 72),Z3293,Z1204⟩⟩,⟨⟨Z512,Z1466,Z2422,Z3828⟩,⟨(R Z789 u72 72),Z1578,Z2738,Z4077⟩,⟨(R Z1053 u69 69),Z1883,Z2909,(R Z1053 u69 69)⟩,⟨Z1269,(R u108 (R u107 Z2254 107) 108),Z3316,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1365,(R Z2326 u125 125),Z3384⟩,⟨Z612,Z1512,(R Z2537 u114 114),Z4019⟩,⟨Z876,(R u1 Z1644 1),Z2806,Z4102⟩,⟨(R u7 Z1116 7),(R u70 Z1947 70),(R u61 (R u57 Z3123 57) 61),(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z411 65),Z1390,Z2360,Z3550⟩,⟨(R u70 Z661 70),Z1533,Z2652,Z4042⟩,⟨Z939,(R (R Z1745 u66 66) u114 114),Z2838,Z4141⟩,⟨Z1168,(R u71 Z2004 71),(R u61 Z3227 61),Z1168⟩⟩,⟨⟨Z466,Z1420,Z2390,Z3735⟩,⟨(R u71 Z726 71),Z1563,(R Z2694 u114 114),Z4063⟩,⟨Z1004,(R Z1820 u44 44),Z2869,Z4161⟩,⟨(R Z1213 u72 72),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3297,(R Z1213 u72 72)⟩⟩,⟨⟨(R Z521 u67 67),(R Z1477 u125 125),Z2439,Z3858⟩,⟨(R u1 Z795 1),Z1587,(R Z2750 u125 125),(R (R Z4083 u50 50) u114 114)⟩,⟨(R u6 Z1071 6),Z1890,Z3052,(R u6 Z1071 6)⟩,⟨Z1298,(R u108 (R u107 Z2258 107) 108),Z3320,Z1298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1318 u122 122),(R u108 Z2265 108),Z3335⟩,⟨(R u108 Z557 108),Z1482,(R (R Z2461 u44 44) u64 64),Z3863⟩,⟨(R u65 Z830 65),(R Z1610 u64 64),Z2756,Z4089⟩,⟨(R u70 Z1089 70),(R Z1902 u69 69),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1374 u123 123),Z2331,Z3412⟩,⟨Z622,Z1518,(R Z2619 u59 59),Z4027⟩,⟨Z898,(R u65 Z1679 65),Z2813,Z4109⟩,⟨(R u71 Z1142 71),Z1958,Z3199,(R u71 Z1142 71)⟩⟩,⟨⟨Z434,Z1395,Z2367,Z3613⟩,⟨(R u70 Z673 70),Z1538,Z2664,Z4048⟩,⟨Z951,(R u107 Z1774 107),Z2844,(R (R Z4147 u50 50) u114 114)⟩,⟨(R Z1186 u8 8),Z2023,(R (R Z3258 u123 123) u125 125),(R Z1186 u8 8)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1427,Z2412,Z3784⟩,⟨Z735,Z1569,Z2700,(R (R Z4070 u50 50) u114 114)⟩,⟨Z1037,(R u108 Z1834 108),Z2890,Z1037⟩,⟨(R u121 Z1252 121),(R (R Z2168 u105 105) u122 122),Z3302,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨Z161,Z1322,(R Z2298 u41 41),Z3372⟩,⟨(R u108 Z569 108),Z1492,(R u108 Z2473 108),Z3875⟩,⟨Z840,Z1620,Z2783,(R (R Z4095 u50 50) u114 114)⟩,⟨(R u70 Z1097 70),(R u6 Z1925 6),(R u61 (R u57 Z3110 57) 61),(R u70 Z1097 70)⟩⟩,⟨⟨Z368,Z1380,Z2340,Z3437⟩,⟨(R Z630 u69 69),Z1523,Z2639,Z4032⟩,⟨Z916,Z1704,Z2824,Z4117⟩,⟨(R u71 Z1150 71),(R u71 Z1991 71),(R (R Z3206 u122 122) u125 125),(R u71 Z1150 71)⟩⟩,⟨⟨Z448,Z1407,Z2374,Z3619⟩,⟨(R u70 Z679 70),Z1543,Z2678,Z4055⟩,⟨Z992,(R u107 Z1780 107),Z2849,(R (R Z4151 u50 50) u114 114)⟩,⟨Z1198,Z2045,(R (R Z3263 u123 123) u125 125),Z1198⟩⟩,⟨⟨Z506,Z1457,(R u107 Z2419 107),Z3823⟩,⟨Z758,Z1573,Z2732,Z4074⟩,⟨Z1045,Z1852,Z2903,Z1045⟩,⟨(R u121 Z1260 121),(R u108 (R u107 Z2251 107) 108),Z3306,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1347 u59 59),Z2317,Z3378⟩,⟨(R Z602 u5 5),Z1509,(R u121 Z2529 121),Z4015⟩,⟨(R (R Z868 u2 2) u50 50),Z1637,Z2794,Z4099⟩,⟨(R u70 Z1103 70),(R u70 Z1941 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1386,Z2357,Z3512⟩,⟨(R u6 Z638 6),Z1529,(R Z2645 u123 123),Z4036⟩,⟨Z929,(R (R Z1742 u66 66) u114 114),Z2835,Z4138⟩,⟨(R u71 Z1156 71),(R u71 Z2000 71),Z3211,(R u71 Z1156 71)⟩⟩,⟨⟨Z457,Z1415,Z2384,Z3656⟩,⟨(R u71 Z714 71),Z1553,Z2683,Z4059⟩,⟨Z1001,(R u107 Z1789 107),Z2855,Z4156⟩,⟨Z1207,(R Z2063 u72 72),Z3294,Z1207⟩⟩,⟨⟨(R u107 Z513 107),Z1468,Z2424,Z3829⟩,⟨(R Z790 u72 72),Z1579,Z2745,Z4078⟩,⟨Z1057,Z1884,Z2910,Z1057⟩,⟨Z1286,(R u108 (R u107 Z2255 107) 108),Z3317,Z1286⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1370 u123 123),(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨Z613,Z1513,Z2594,Z4021⟩,⟨Z882,(R u1 Z1647 1),Z2807,Z4105⟩,⟨(R u7 Z1127 7),(R u70 Z1949 70),(R u61 (R u57 Z3124 57) 61),(R u7 Z1127 7)⟩⟩,⟨⟨(R Z417 u105 105),Z1391,Z2361,Z3564⟩,⟨(R u70 Z664 70),Z1534,Z2653,Z4043⟩,⟨Z942,Z1746,Z2839,Z4142⟩,⟨Z1172,Z2005,(R (R Z3236 u59 59) u64 64),Z1172⟩⟩,⟨⟨(R Z468 u66 66),Z1423,Z2392,Z3756⟩,⟨(R u71 Z727 71),Z1564,(R Z2695 u114 114),Z4064⟩,⟨(R Z1027 u5 5),(R Z1824 u44 44),(R Z2880 u64 64),Z4163⟩,⟨(R Z1215 u72 72),(R u108 Z2154 108),Z3298,(R Z1215 u72 72)⟩⟩,⟨⟨(R Z550 u44 44),(R Z1478 u125 125),Z2444,Z3859⟩,⟨(R u65 Z821 65),Z1589,(R Z2751 u125 125),Z4085⟩,⟨(R u6 Z1073 6),Z1892,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 Z1073 6)⟩,⟨Z1303,(R u108 (R u107 Z2259 107) 108),Z3321,Z1303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1319 u122 122),(R u108 Z2267 108),Z3337⟩,⟨(R u108 Z562 108),Z1483,(R u108 Z2466 108),Z3864⟩,⟨(R u65 Z832 65),(R Z1612 u64 64),(R Z2778 u50 50),Z4090⟩,⟨(R u70 Z1091 70),Z1905,Z3096,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1375,Z2333,Z3422⟩,⟨Z625,Z1519,Z2624,Z4028⟩,⟨Z907,(R u65 Z1682 65),Z2814,Z4112⟩,⟨(R u71 Z1144 71),(R u7 Z1967 7),Z3200,(R u71 Z1144 71)⟩⟩,⟨⟨Z437,Z1402,Z2369,Z3614⟩,⟨(R u70 Z674 70),Z1539,Z2665,Z4049⟩,⟨Z973,Z1775,Z2845,(R (R Z4148 u50 50) u114 114)⟩,⟨Z1193,Z2025,(R (R Z3259 u123 123) u125 125),Z1193⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1428,(R u107 Z2414 107),Z3789⟩,⟨Z749,Z1570,(R Z2723 u49 49),Z4071⟩,⟨Z1039,Z1837,Z2891,Z1039⟩,⟨(R u121 Z1255 121),(R u107 Z2214 107),Z3303,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1344 u25 25) u59 59),Z2304,Z3373⟩,⟨Z574,Z1493,(R u108 Z2480 108),Z3880⟩,⟨Z847,Z1626,Z2787,Z4096⟩,⟨(R u70 Z1099 70),(R u70 Z1935 70),(R u61 (R u57 Z3111 57) 61),(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1382,Z2341,Z3446⟩,⟨(R Z631 u69 69),Z1525,(R Z2641 u123 123),Z4033⟩,⟨(R Z919 u3 3),(R (R Z1716 u2 2) u50 50),Z2832,Z4118⟩,⟨(R u71 Z1152 71),(R u71 Z1993 71),(R (R Z3207 u122 122) u125 125),(R u71 Z1152 71)⟩⟩,⟨⟨Z450,Z1409,Z2377,Z3633⟩,⟨Z682,Z1544,Z2680,(R (R Z4056 u50 50) u114 114)⟩,⟨Z998,(R u107 Z1783 107),Z2850,(R (R Z4152 u50 50) u114 114)⟩,⟨Z1200,Z2048,Z3291,Z1200⟩⟩,⟨⟨(R u107 Z507 107),Z1460,(R u107 Z2420 107),Z3825⟩,⟨Z777,Z1575,Z2733,Z4075⟩,⟨Z1048,Z1880,Z2907,Z1048⟩,⟨(R u121 Z1261 121),(R u108 (R u107 Z2252 107) 108),Z3308,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1354,(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨Z609,Z1510,(R u121 Z2531 121),Z4017⟩,⟨Z872,Z1639,(R Z2802 u114 114),Z4100⟩,⟨Z1105,(R u70 Z1944 70),(R u61 (R u57 Z3118 57) 61),Z1105⟩⟩,⟨⟨(R u65 Z405 65),Z1387,Z2358,Z3524⟩,⟨(R u6 Z650 6),Z1530,(R Z2646 u123 123),Z4040⟩,⟨Z933,(R (R Z1743 u66 66) u114 114),Z2836,Z4139⟩,⟨Z1158,(R u71 Z2002 71),(R u61 Z3225 61),Z1158⟩⟩,⟨⟨Z459,Z1416,Z2385,Z3708⟩,⟨(R u71 Z717 71),Z1561,Z2692,Z4061⟩,⟨Z1002,(R Z1795 u67 67),Z2856,Z4158⟩,⟨(R Z1210 u72 72),Z2117,Z3295,(R Z1210 u72 72)⟩⟩,⟨⟨(R u107 Z516 107),Z1471,(R u107 Z2425 107),Z3830⟩,⟨(R Z791 u72 72),Z1581,(R Z2747 u125 125),Z4079⟩,⟨(R u6 Z1060 6),Z1886,(R u121 Z2943 121),(R u6 Z1060 6)⟩,⟨(R (R Z1291 u25 25) u58 58),(R u108 (R u107 Z2256 107) 108),Z3318,(R (R Z1291 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1371 u123 123),(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨Z616,Z1514,(R (R Z2615 u49 49) u59 59),Z4024⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1670 65),Z2808,(R (R Z4106 u50 50) u114 114)⟩,⟨(R u7 Z1129 7),(R u70 Z1950 70),Z3158,(R u7 Z1129 7)⟩⟩,⟨⟨Z421,Z1392,Z2362,Z3569⟩,⟨(R u70 Z667 70),Z1535,Z2654,Z4044⟩,⟨(R Z945 u67 67),Z1749,Z2840,Z4143⟩,⟨Z1178,Z2016,Z3245,Z1178⟩⟩,⟨⟨(R Z469 u66 66),Z1424,(R u107 Z2409 107),Z3760⟩,⟨(R u71 Z729 71),Z1565,(R Z2696 u114 114),Z4065⟩,⟨Z1032,(R Z1825 u44 44),(R Z2881 u64 64),Z4165⟩,⟨(R u121 Z1246 121),(R u108 Z2156 108),Z3299,(R u121 Z1246 121)⟩⟩,⟨⟨(R Z551 u44 44),(R Z1479 u125 125),(R (R Z2456 u44 44) u64 64),Z3860⟩,⟨(R u65 Z824 65),Z1590,(R Z2752 u125 125),Z4086⟩,⟨(R u6 Z1074 6),Z1895,(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 Z1074 6)⟩,⟨Z1307,(R u108 Z2260 108),Z3328,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1320 u122 122),(R u108 Z2275 108),Z3339⟩,⟨(R u108 Z563 108),Z1484,(R u108 Z2467 108),Z3866⟩,⟨(R u65 Z834 65),(R Z1613 u64 64),Z2781,Z4091⟩,⟨(R u70 Z1093 70),(R u6 Z1921 6),(R (R Z3100 u122 122) u123 123),(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1376,Z2334,Z3425⟩,⟨(R Z627 u69 69),Z1520,Z2626,Z4030⟩,⟨Z911,(R Z1687 u105 105),Z2815,Z4115⟩,⟨(R u71 Z1146 71),(R u7 Z1978 7),Z3204,(R u71 Z1146 71)⟩⟩,⟨⟨Z440,Z1403,Z2371,Z3615⟩,⟨(R u70 Z676 70),Z1540,Z2666,Z4050⟩,⟨Z981,(R u107 Z1777 107),Z2846,(R (R Z4149 u50 50) u114 114)⟩,⟨Z1194,Z2028,(R (R Z3260 u123 123) u125 125),Z1194⟩⟩,⟨⟨Z503,(R Z1449 u25 25),Z2416,Z3803⟩,⟨Z751,Z1571,Z2729,Z4072⟩,⟨Z1041,(R u108 Z1839 108),Z2896,Z1041⟩,⟨(R u121 Z1257 121),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3304,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1345 u25 25) u59 59),Z2306,Z3375⟩,⟨Z580,Z1494,(R u121 Z2525 121),Z3881⟩,⟨Z850,Z1634,Z2788,Z4097⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),(R u61 (R u57 Z3112 57) 61),(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1384,Z2342,Z3488⟩,⟨(R Z632 u69 69),Z1526,(R Z2642 u123 123),Z4034⟩,⟨Z925,Z1721,Z2833,Z4119⟩,⟨(R u71 Z1153 71),(R u71 Z1997 71),(R Z3208 u125 125),(R u71 Z1153 71)⟩⟩,⟨⟨Z453,Z1412,Z2381,Z3644⟩,⟨Z686,Z1547,Z2681,Z4057⟩,⟨Z999,Z1784,Z2853,Z4153⟩,⟨Z1202,Z2049,Z3292,Z1202⟩⟩,⟨⟨(R u107 Z510 107),Z1462,(R u107 Z2421 107),Z3826⟩,⟨(R Z787 u72 72),Z1576,Z2736,Z4076⟩,⟨(R Z1051 u69 69),Z1881,Z2908,(R Z1051 u69 69)⟩,⟨Z1263,(R u108 (R u107 Z2253 107) 108),Z3315,Z1263⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1356,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨Z610,Z1511,(R u121 Z2532 121),Z4018⟩,⟨Z873,Z1640,(R Z2805 u114 114),Z4101⟩,⟨Z1110,(R u70 Z1946 70),(R u61 (R u57 Z3122 57) 61),Z1110⟩⟩,⟨⟨(R u65 Z408 65),Z1388,Z2359,Z3545⟩,⟨(R u6 Z651 6),Z1531,Z2647,(R (R Z4041 u50 50) u114 114)⟩,⟨Z937,(R (R Z1744 u66 66) u114 114),Z2837,(R (R Z4140 u50 50) u114 114)⟩,⟨Z1163,(R u71 Z2003 71),(R u61 Z3226 61),Z1163⟩⟩,⟨⟨Z463,Z1419,Z2386,Z3713⟩,⟨(R u71 Z723 71),Z1562,Z2693,Z4062⟩,⟨Z1003,Z1799,Z2859,Z4160⟩,⟨(R Z1212 u72 72),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3296,(R Z1212 u72 72)⟩⟩,⟨⟨(R u107 Z519 107),(R Z1476 u125 125),(R u107 Z2427 107),Z3854⟩,⟨Z792,Z1585,(R Z2748 u125 125),Z4082⟩,⟨(R u6 Z1069 6),Z1889,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 Z1069 6)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u108 (R u107 Z2257 107) 108),Z3319,(R (R Z1292 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1372 u123 123),Z2329,Z3388⟩,⟨Z618,Z1516,(R (R Z2616 u49 49) u59 59),(R (R Z4025 u50 50) u114 114)⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1673 65),Z2811,Z4107⟩,⟨(R u7 Z1130 7),(R u70 Z1951 70),(R u61 Z3168 61),(R u7 Z1130 7)⟩⟩,⟨⟨Z431,Z1393,Z2363,Z3572⟩,⟨(R u70 Z668 70),Z1536,Z2655,Z4046⟩,⟨(R Z947 u67 67),Z1752,Z2841,Z4145⟩,⟨Z1181,Z2019,Z3246,Z1181⟩⟩,⟨⟨Z474,Z1425,Z2410,Z3762⟩,⟨(R u71 Z730 71),Z1566,(R Z2697 u114 114),Z4066⟩,⟨Z1034,Z1828,(R Z2884 u64 64),Z4166⟩,⟨(R u121 Z1249 121),(R u108 Z2158 108),Z3300,(R u121 Z1249 121)⟩⟩,⟨⟨(R Z552 u44 44),(R Z1480 u125 125),(R (R Z2458 u44 44) u64 64),Z3861⟩,⟨(R u65 Z826 65),Z1595,Z2753,Z4087⟩,⟨(R u6 Z1076 6),(R Z1900 u69 69),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 Z1076 6)⟩,⟨Z1309,(R u108 Z2262 108),Z3331,Z1309⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
