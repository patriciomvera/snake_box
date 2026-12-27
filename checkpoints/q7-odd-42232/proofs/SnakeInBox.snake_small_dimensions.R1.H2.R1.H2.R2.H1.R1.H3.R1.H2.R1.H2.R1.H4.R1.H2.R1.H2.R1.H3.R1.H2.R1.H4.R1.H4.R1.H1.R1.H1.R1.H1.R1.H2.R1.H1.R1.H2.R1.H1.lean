import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 1153027620231119008) (lf 53332622934096)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 128107668971721) (lf 1117020816129196200)) (node (node (lf 120409073901723) (lf 1490998) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 1335331) (lf 1917034) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 52233044189259) (lf 16712016057))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 111063963566275) (lf 1153045214564909216)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 10805813403) (lf 136351925076026) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 1315079681447600162) (lf 139654083887216) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 35738356244511) (lf 53332555817037) (lf 8523726942))) (node (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (lf 4094009387) (lf 4899528771) (lf 468430992672604198)) (node (node (lf 88520954929301) (lf 105564391079976) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 10805829783) (lf 123158724870216) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 51132995624981) (lf 132507191877809)) (node (lf 56628540137507) (lf 106115691405487) (lf 1826911) (lf 141304359002305))) (node (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 1646665) (lf 66528037642281)) (node (node (lf 32437539397651) (lf 116560312827956) (lf 32437539397651) (lf 32437539397651)) (lf 101167217803412) (lf 7449731147) (lf 62129856929871)) (node (node (lf 53330676293657) (lf 139652204838996) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399027) (lf 6308904982) (lf 811091)) (node (lf 1384489) (lf 9371806279240076607646) (lf 8523603999) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 1597507) (lf 123710025179345)) (node (node (lf 954848893111279762) (lf 3195235) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 981886983952621714) (lf 136351656640566) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279136309) (lf 62128917192781) (lf 132507192058063)) (node (node (lf 2886000675) (lf 2080894) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 423388948615282762) (lf 68726792364093))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 46734412161093) (lf 7181492323)) (node (node (lf 100066162573463) (lf 119856968712216) (lf 100066162573463) (lf 100066162573463)) (lf 132504104607919) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 1080978823360118984) (lf 62129856946257)) (node (lf 99517413531813) (lf 69823350956087) (lf 51133398294557) (lf 69826371108926))) (node (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (lf 4094009381) (lf 6912811079) (lf 15638257863)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 14027432139) (lf 139104127639757)) (node (node (lf 12819095707) (lf 131954818023496) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 46734747664404) (lf 141303419347153)) (node (lf 10847144912193109418018) (lf 106115691372703) (lf 53332690034719) (lf 141304224751857))) (node (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 468418346611163144) (lf 132506789404873)) (node (node (lf 50031738707987) (lf 126455917625396) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930775) (lf 14027448523) (lf 62129856897071)) (node (node (lf 106113677910173) (lf 131956025983066) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636650) (lf 136904298930389) (lf 2089209)) (node (lf 3837174991453258285064) (lf 35738221944865) (lf 123710025195679) (lf 3187075)))) (node (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 6644342851) (lf 123710025113761)) (node (node (lf 1677910035) (lf 3285391) (lf 1677910035) (lf 1677910035)) (lf 62125695672361) (lf 1663051) (lf 61030076801067)) (node (node (lf 4093878299) (lf 109963645616186) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 12396716473473078771788) (lf 140203773485287)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 423388398255423514) (lf 68726725247036))) (node (node (node (lf 385055) (lf 3293473) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 117111478853827) (lf 7181459491)) (node (node (lf 13745439023113) (lf 128653061865496) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 5704933443) (lf 508967238281003056)) (node (lf 98967590600869) (lf 34638576148511) (lf 68725987057749) (lf 141304358887647))) (node (node (node (lf 5570256915) (lf 3178809) (lf 5570256915) (lf 5570256915)) (lf 11611234469) (lf 113812943986883) (lf 1908841)) (node (node (lf 101715631349897) (lf 131952670539816) (lf 101715631349897) (lf 101715631349897)) (lf 33538661720085) (lf 15906513101) (lf 1135039063399416012)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 14497259668) (lf 132506789224625)) (node (lf 100617059377319) (lf 105015911309487) (lf 69825498701903) (lf 141304224686273))) (node (node (node (lf 10182981046451145187346) (lf 3195211) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945638) (lf 13893198023) (lf 61030076833871)) (node (node (lf 106113677893785) (lf 1835104) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 136903762026649) (lf 2089143)) (node (lf 101716168335525) (lf 292766964886405152) (lf 140202699612319) (lf 3260675)))) (node (node (node (node (lf 110512261243017) (lf 3227925) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 3615931174303144902723) (lf 141302345441441)) (node (node (lf 3691175955) (lf 3187075) (lf 3691175955) (lf 3691175955)) (lf 11216124826914795126824) (lf 12175256455500821782594) (lf 486447590205374506)) (node (node (lf 6241394717) (lf 1523770) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 123709085573321) (lf 140203773485231)) (node (node (lf 1351717) (lf 138554169589866) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 17181941996))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 116561655931074) (lf 56631493189671)) (node (node (lf 252219172996694036) (lf 139648178307096) (lf 252219172996694036) (lf 252219172996694036)) (lf 1080969475564863656) (lf 6241755211) (lf 68726792478765)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 679955) (lf 141303419363565)) (node (lf 30239724216359) (lf 69823216672815) (lf 68725718556749) (lf 17114587327))) (node (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 113263121064130) (lf 66527500755017)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 5436465223) (lf 1135039063399170220)) (node (node (lf 53328528793625) (lf 128657088397396) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594008) (lf 6376022039) (lf 8892402629997261095088)) (node (lf 819750800968704162) (lf 140200551866527) (lf 6376087583) (lf 141303956119745))) (node (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 109963377180726) (lf 120407060603027) (lf 120407060603027)) (lf 279253416822489110) (lf 16040714439) (lf 69826438291535)) (node (node (lf 864779649745649816) (lf 136354475212896) (lf 864779649745649816) (lf 864779649745649816)) (lf 104466155389082) (lf 136903761928345) (lf 17249018089)) (node (lf 128105521160359) (lf 141300197744817) (lf 1843297) (lf 3178761))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 1153027620231053472) (lf 53332622934048)) (node (node (lf 117110136316053) (lf 3162463) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 128107132035209) (lf 1117024664621220008)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 2617548835) (lf 1966192) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 52233044189211) (lf 16711884985))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (lf 102816082665643) (lf 1613893) (lf 1153045214564843680)) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 10537361557) (lf 138550948364346) (lf 10537361557) (lf 10537361557)) (lf 35737953443865) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 95119098552483) (lf 138555109113976) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 68725987057755) (lf 8523726910))) (node (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 56629748359235) (lf 495453140528185382)) (node (node (lf 119307280507029) (lf 109962437656616) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 6241755205) (lf 139104396091627)) (node (node (lf 12819112095) (lf 1638472) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 51132995510293) (lf 141303419347177)) (node (lf 56628540203047) (lf 106115691405471) (lf 6510338139) (lf 141304358904033))) (node (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 44535120453641) (lf 62129453998121)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 12148048020) (lf 6375989319) (lf 62129856929839)) (node (node (lf 10625612834976808796184) (lf 123159932829786) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638710399019) (lf 5503500310) (lf 811059)) (node (lf 26940786663433) (lf 1581121) (lf 105785658228184424664121374) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (lf 128105521160329) (lf 4765294659) (lf 141302345490649)) (node (node (lf 954862087519248530) (lf 3195245) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688745) (lf 8560262138234951729288) (lf 59930565173323)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 3422871587) (lf 128658296356966) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 423388948615282714) (lf 8389492828))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 1459208065542299714) (lf 6913024067)) (node (node (lf 100066162565266) (lf 123155503644696) (lf 100066162565266) (lf 100066162565266)) (lf 106114751766697) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 2214846491) (lf 119859653066816) (lf 2214846491) (lf 2214846491)) (lf 94298575369917379513745432) (lf 1080987069898670284) (lf 62129856946225)) (node (lf 94569275629730) (lf 69823350956079) (lf 68725718605901) (lf 17249067247))) (node (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 6912794691) (lf 16040911047)) (node (node (lf 119307817394325) (lf 1376296) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 13758980293) (lf 139104127639725)) (node (node (lf 14966579355) (lf 136352864600136) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 119311307415701) (lf 141303419347121)) (node (lf 96218610196643) (lf 140200686117047) (lf 6510338127) (lf 141304224751841))) (node (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 468418346611146760) (lf 132506789404841)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 14027448519) (lf 69826572574799)) (node (node (lf 106113677910169) (lf 136354072559706) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205636634) (lf 123709622493337) (lf 2040039)) (node (lf 3837174995301750325256) (lf 292768064666533936) (lf 140202833862863) (lf 3195139)))) (node (node (node (node (lf 40134926082057) (lf 3293455) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 5033746499) (lf 141302345490593)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 58829979623499) (lf 495455339820105802)) (node (node (lf 6241361947) (lf 116560715481146) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 114912858317001) (lf 131407411994831)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 122610245001371) (lf 17181941996))) (node (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 117111747289283) (lf 13060772241828601151522)) (node (node (lf 18143619768329) (lf 131951596797976) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544936) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 2080595991) (lf 128655746220096) (lf 2080595991) (lf 2080595991)) (lf 136901614297269) (lf 5704933395) (lf 508967238012370992)) (node (lf 1368103) (lf 69823216705591) (lf 53332555767837) (lf 141304358756543))) (node (node (node (lf 3025491222364862709779) (lf 3309881) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218155) (lf 127007083520195) (lf 66528037642343)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 118761551593620) (lf 141303419117745)) (node (lf 127005338443943) (lf 105015911309471) (lf 69825498701855) (lf 141304224555201))) (node (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 14966972619) (lf 61030076833839)) (node (node (lf 123705863938201) (lf 126458870415456) (lf 123705863938201) (lf 123705863938201)) (lf 12752216234) (lf 136904298930377) (lf 1892535)) (node (lf 128104447402149) (lf 106115691389089) (lf 1008928926708908190) (lf 3293443)))) (node (node (node (node (lf 11275534473) (lf 3277077) (lf 11275534473) (lf 11275534473)) (lf 58827831894059) (lf 13356277955) (lf 141302345375905)) (node (node (lf 3691241495) (lf 3219847) (lf 3691241495) (lf 3691241495)) (lf 11216124835161333678124) (lf 12175328513094859710530) (lf 495454789460115498)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 132505178595529) (lf 9372026984762366017742)) (node (node (lf 29139809902627) (lf 139653681234026) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 14698496154) (lf 2072812))) (node (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 116561924366530) (lf 61029808136231)) (node (node (lf 252215324504653832) (lf 98967321215016) (lf 252215324504653832) (lf 252215324504653832)) (lf 3691421747) (lf 7315497035) (lf 68727060930637)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 6107586627) (lf 141303419363561)) (node (lf 56628003282983) (lf 69823216672799) (lf 68725718556701) (lf 1153061708313116862))) (node (node (node (lf 84672462880915) (lf 3309887) (lf 84672462880915) (lf 84672462880915)) (lf 1062946280693907620) (lf 126457260597442) (lf 66527500754985)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 6376005711) (lf 1957999)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (lf 9150418326558640242840) (lf 5570617367) (lf 9445818464107209818288)) (node (lf 1035927981128999074) (lf 7084410014100092207262) (lf 69825364451407) (lf 141303419248833))) (node (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 128107668906181) (lf 1117024664621465800)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 12819308727) (lf 16040845519) (lf 69826438291503)) (node (node (lf 1008894837821505688) (lf 138553498501216) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026805) (lf 1117012018828214424) (lf 17249018073)) (node (lf 128104447402121) (lf 141300197744801) (lf 53332690051153) (lf 3211529))))) (node (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (lf 101716705222793) (lf 9445602264933327044768) (lf 53332622835744)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 837756402579759250) (lf 128655075131446) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 2885984291) (lf 2031736) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 51133398278219) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 46734143692867) (lf 9445746397715736690848)) (node (node (lf 86871620378770) (lf 105563317338136) (lf 86871620378770) (lf 86871620378770)) (lf 106114751783081) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 132506252353737) (lf 1974385)) (node (node (lf 99517145063587) (lf 139654620758136) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 53332555816989) (lf 8523595838))) (node (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (lf 4094042157) (lf 5302198343) (lf 495452590436827174)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 7315497029) (lf 132507057873101)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 50583239802948) (lf 132507057856721)) (node (lf 10846928735012546469922) (lf 140200686117051) (lf 53332690034767) (lf 141304358904001))) (node (node (node (lf 46732801122323) (lf 3260741) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 468418346611163204) (lf 66527500509225)) (node (node (lf 32437673615379) (lf 123157382692916) (lf 32437673615379) (lf 32437673615379)) (lf 101167217803412) (lf 7449731143) (lf 69826572574823)) (node (node (lf 10625756950164884652056) (lf 1785946) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064487963) (lf 6308806678) (lf 679987)) (node (lf 57727649128485) (lf 35738356260913) (lf 123710025195727) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 5033730115) (lf 123710025179297)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 8560262142083443769480) (lf 59930565173291)) (node (node (lf 2214830107) (lf 139650191573046) (lf 2214830107) (lf 2214830107)) (lf 35737953558553) (lf 12396644407632502292552) (lf 140203907735759)) (node (node (lf 6644097059) (lf 131956831289446) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 423388948615217178) (lf 8389492796))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 1459212463857246274) (lf 6913024035)) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 696403) (lf 62129856913457)) (node (lf 98967322140834) (lf 69823350956063) (lf 68725718605853) (lf 17249067231))) (node (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (lf 7315365933) (lf 6912860231) (lf 15503777959)) (node (node (lf 101715094446217) (lf 126455112319016) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 15906480331) (lf 139104396091597)) (node (node (lf 12819095703) (lf 138551887888456) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 14497259716) (lf 141303419314385)) (node (lf 100616656707747) (lf 140200686117039) (lf 8523620447) (lf 141304224751809))) (node (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 114912455614661) (lf 136904835915977)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 14966989007) (lf 69826572574767)) (node (node (lf 123705863954585) (lf 138553095848026) (lf 123705863954585) (lf 123705863954585)) (lf 270248416591036442) (lf 136903762026697) (lf 2039991)) (node (lf 3837174995301750308872) (lf 292768064666533920) (lf 140202833862815) (lf 3219847)))) (node (node (node (node (lf 145138219417609) (lf 3326223) (lf 145138219417609) (lf 145138219417609)) (lf 8560118009301034123400) (lf 6644359235) (lf 141302345441489)) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (lf 62126769446953) (lf 58829979639883) (lf 495455339820105770)) (node (node (lf 2214830101) (lf 119859250413626) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 123709085573325) (lf 131407411994799)) (node (node (lf 11476983971) (lf 131957099724906) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 14899962058) (lf 17181941996))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 117111747322053) (lf 1892455)) (node (node (lf 31337759301641) (lf 136349643374616) (lf 31337759301641) (lf 31337759301641)) (lf 1080961229026328744) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 745555) (lf 508966138500743216)) (node (lf 30239321546787) (lf 69823216705583) (lf 68725987057741) (lf 17114718431))) (node (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 127007486189767) (lf 62129454243913)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 1062963875027697860) (lf 1080994218401956012)) (node (node (lf 1318945) (lf 1736788) (lf 1318945) (lf 1318945)) (lf 7084382990303170461848) (lf 14295793812) (lf 9445818464107210014928)) (node (lf 127005875314855) (lf 140200551866551) (lf 6376087631) (lf 141303956250849))) (node (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 16040714443) (lf 69826438324303)) (node (node (lf 123708011454621) (lf 128657893703776) (lf 123708011454621) (lf 123708011454621)) (lf 12752216218) (lf 123709622395033) (lf 139654621610166)) (node (lf 101716705222823) (lf 141300197744825) (lf 1144037465621381278) (lf 3326211)))) (node (node (node (node (lf 13423018121) (lf 3326229) (lf 13423018121) (lf 13423018121)) (lf 58827831861283) (lf 13624713411) (lf 1153045214564909264)) (node (node (lf 10256632915856673923090) (lf 92369177608216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11216124835161333661736) (lf 12175328519692063703115) (lf 131407546245323)) (node (node (lf 6241361941) (lf 128655343566906) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 132506252353743) (lf 9372026984762366017710)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 122060489179290) (lf 2089087))) (node (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 116561924391109) (lf 495453140528414790)) (node (node (lf 252219172996694024) (lf 100066832859176) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959857203) (lf 5436448837) (lf 68727060930605)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 6107586579) (lf 132507192074449)) (node (lf 56628540153895) (lf 96111964126363120197550110) (lf 105180088500219139439820828) (lf 141304359002353))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 126457663258823) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 105565196386356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12349513892) (lf 7449747535) (lf 62129856929895)) (node (node (lf 35736342732825) (lf 136353669906516) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433495704) (lf 6375923735) (lf 9445818464106941382832)) (node (lf 1035927981531660455) (lf 9371810785588751483038) (lf 69825364451359) (lf 9482770506747171700960))) (node (node (node (lf 117110136283283) (lf 3195229) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 119310502109321) (lf 1117024664621465768)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 8781650092566125297862) (lf 110620845065368920025317422)) (node (node (lf 1008911880453079196) (lf 139653010145376) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026797) (lf 1117015867454455960) (lf 17249018041)) (node (lf 101716705222821) (lf 869299194036617376) (lf 53332690051105) (lf 3227913))))) (node (node (node (node (node (lf 141841429446674) (lf 3293453) (lf 141841429446674) (lf 141841429446674)) (lf 128105521225897) (lf 1153027619828400288) (lf 53332488618016)) (node (node (lf 810733705035423890) (lf 3342687) (lf 810733705035423890) (lf 810733705035423890)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 62127843418185) (lf 140203907735783)) (node (node (lf 6644080675) (lf 2064508) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 51133398278171) (lf 2072701))) (node (node (node (lf 147339658756124) (lf 3195163) (lf 147339658756124) (lf 147339658756124)) (lf 102815948431523) (lf 46734412128323) (lf 1153045214162190496)) (node (node (lf 100065759912082) (lf 116558433779736) (lf 100065759912082) (lf 100065759912082)) (lf 132503030849705) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 87971467575444) (lf 109964048269376) (lf 87971467575444) (lf 87971467575444)) (lf 66524816023577) (lf 1008921229322191048) (lf 62129856946281)) (node (node (lf 99517413499043) (lf 139654889193596) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 68725718605909) (lf 69826371108926))) (node (node (node (lf 3422724115) (lf 3260715) (lf 3422724115) (lf 3422724115)) (lf 7315267629) (lf 56630151028807) (lf 16040927463)) (node (node (lf 88520954912905) (lf 119858042454056) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 7315628109) (lf 132507057873069)) (node (node (lf 10671579287) (lf 128656283091016) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 50583239802900) (lf 132507057856689)) (node (lf 10847144907794660253730) (lf 106115691372719) (lf 69825498701915) (lf 141304358772929))) (node (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 468414498119122952) (lf 136905372803303)) (node (node (lf 50031738740763) (lf 1474612) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 7449862223) (lf 62129856897103)) (node (node (lf 10625756967207516225564) (lf 126458467762266) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 2287666513556575436826) (lf 123709622493385) (lf 6577340466)) (node (lf 3837174995301750325284) (lf 35738356260897) (lf 140202833862875) (lf 3162371)))) (node (node (node (node (lf 13020446866) (lf 3244303) (lf 13020446866) (lf 13020446866)) (lf 8560118009301034123428) (lf 5570601027) (lf 141302345490641)) (node (node (lf 30238247673875) (lf 3342701) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 8560262142083443753096) (lf 59930564976683)) (node (node (lf 1946378261) (lf 105565599039546) (lf 1946378261) (lf 1946378261)) (lf 66524816023607) (lf 12396716465226540220488) (lf 140203907735727)) (node (node (lf 6644129827) (lf 136354877866086) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 414381199000682522) (lf 8389361724))) (node (node (node (lf 13691617436) (lf 3277089) (lf 13691617436) (lf 13691617436)) (lf 129204361715875) (lf 112713432342723) (lf 7181459523)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 129207314800843) (lf 1941613)) (node (node (lf 4228128799) (lf 1572928) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 6107603027) (lf 508967238281003088)) (node (lf 98967590576290) (lf 34638576148527) (lf 53332555767885) (lf 17249067199))) (node (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (lf 11879686315) (lf 12027736546106405347394) (lf 1071984270166769830)) (node (node (lf 119309428007061) (lf 128654135607336) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 14027432133) (lf 139104396091565)) (node (node (lf 14966579351) (lf 139651399532616) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 118761551593620) (lf 141303419314353)) (node (lf 127004935774371) (lf 140200686117023) (lf 6510338079) (lf 141304224686305))) (node (node (node (lf 10182836931263069331474) (lf 3162443) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 119310502125765) (lf 136904835915945)) (node (node (lf 10404369013426501156891) (lf 136351522422836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307581975) (lf 16040730831) (lf 69826438324327)) (node (node (lf 123708011454623) (lf 139652607492186) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 119311307448473) (lf 2089191)) (node (lf 97318121824421) (lf 292768064398032928) (lf 140202699612367) (lf 3227907)))) (node (node (node (node (lf 145140366901257) (lf 3178773) (lf 145140366901257) (lf 145140366901257)) (lf 8560118009301034107016) (lf 5570650179) (lf 123709622460577)) (node (node (lf 3691192343) (lf 3252619) (lf 3691192343) (lf 3691192343)) (lf 11215908654132681343016) (lf 58829979607107) (lf 495455339819909162)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 132505178595533) (lf 140203773485263)) (node (node (lf 93469629776035) (lf 136355146301546) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 14899962010) (lf 2097405))) (node (node (node (lf 148439304618014) (lf 3309861) (lf 148439304618014) (lf 148439304618014)) (lf 1053937981860438178) (lf 112163609419970) (lf 61029808365639)) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (lf 1080969475564880040) (lf 1679437) (lf 68726792478797)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 680003) (lf 132507192107241)) (node (lf 56627600613411) (lf 69823216705567) (lf 68725987057693) (lf 17114718399))) (node (node (node (lf 10403094675) (lf 3211583) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 7969822190145161576596) (lf 139649252048936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594024) (lf 6376022087) (lf 9445818464107210014896)) (node (lf 127005338427555) (lf 140200551866543) (lf 8523604059) (lf 141303956250817))) (node (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 119311039013061) (lf 132506789159081)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913847318) (lf 14966972615) (lf 69826438324271)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (lf 12550750362) (lf 136904298930329) (lf 2039929)) (node (lf 128104984289447) (lf 106115691323553) (lf 1144036915530023070) (lf 3350935)))) (node (node (node (node (lf 13423149193) (lf 3162391) (lf 13423149193) (lf 13423149193)) (lf 10994520702001000833058) (lf 13624729795) (lf 1013431976446263456)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 113813212455107) (lf 131407546245291)) (node (node (lf 6241624093) (lf 131953878499386) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 1315075283132653602) (lf 138554572243056) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738356244527) (lf 53332555817045) (lf 69826438225983))) (node (node (node (lf 13825851550) (lf 3309863) (lf 13825851550) (lf 13825851550)) (lf 3020251173) (lf 1630279) (lf 495453140528414758)) (node (node (lf 252219172996677640) (lf 102265856147496) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187619) (lf 6241787981) (lf 13429734148749316948012)) (node (node (lf 10805829787) (lf 119860189937736) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 1744981) (lf 132507192074417)) (node (lf 56628003266595) (lf 106115691405495) (lf 105181121531399715726917660) (lf 141304359002337))) (node (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 126457663250626) (lf 66528037642313)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 12349513876) (lf 6375989323) (lf 69826572574827)) (node (node (lf 53330676293661) (lf 138552693194836) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 6308905030) (lf 9445818463007429755056)) (node (lf 1035927981531652258) (lf 9371810785588483047582) (lf 8523604047) (lf 9482770506747171700928))) (node (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 128106595131529) (lf 1080992019110232232)) (node (node (lf 120407194820755) (lf 123157516910646) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 1712209) (lf 132507192090855)) (node (node (lf 1008911880453079192) (lf 1884262) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738222026781) (lf 1794139) (lf 16712016089)) (node (lf 97318121808009) (lf 1153027620231119024) (lf 53332555735073) (lf 3178765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x260a4d4c123005d 0x26ae4c2897f0ca6 0x26b6184830f11b9 0x26b447b831b11b1) (w 0x26c618082dd135f 0x26ce4ab865312b5 0x26d647b83251179 0x154a4dbc31b11ed)) (q (w 0xcec06d49b98106 0x26f620e86a49377 0x20324dfc80d006d 0x1c01b87eb1136) (w 0x270e0e081c31383 0x1e324e2c4ab0841 0xecc3d149c7871e 0x272e2f785949393))) (q (q (w 0x1b2401749cd895e 0x22643ff49cf8d96 0x274600380270fce 0x12c435549d380da) (w 0x1f9e3f3800693ab 0x18fa4ebc7e900ca 0x1fb440049d98dba 0x20344edc0270fdb)) (q (w 0x277e254802e93bb 0xfa4f0c281032d 0x10aa4f1c5f10bde 0xdc40587e910be) (w 0x279e0de82f093cb 0x165a4f4c09705e5 0x5442cb49eb8206 0x1742a349ed86ea)))) (q (q (q (w 0x26c04c89c293df 0xf641eb803e93e3 0x27d6080803e93e7 0x25ca4fbc4cd0b35) (w 0x94c01749f98dba 0x88c01f49fb899a 0x27fe142803e93fb 0xfa500c6ff0d59)) (q (w 0x8cc3564a038e12 0x27fe27c89fe940b 0x281e15e838705a5 0x211e4158891108d) (w 0x14d42ea844d0abd 0x21ae44b886a9413 0x139c31e4a0b901e 0x20f2506c44d0abe))) (q (q (w 0x168c3c7483d912e 0x28461588406941f 0xdd2509c5c70f49 0x10cc2a64a15878a) (w 0x28661c0878e942f 0x1d6a50dc52d0a91 0x101250ec70d0a3a 0x1bac3d04a1f8562)) (q (w 0x157c27287a09443 0x289624f84209447 0x2034413c89b104d 0x1e8a513c03701da) (w 0xf7a514c7a509ce 0x22644124a2b82a2 0x28b621a854c904b 0x1e8a517c6ef0c89))))) (q (q (q (q (w 0x1b3c0174a318dca 0x28d626e87a09467 0xfa51bc5d10c0a 0x17343d24a398502) (w 0x28f61ea83749477 0x1e82366c6cd1465 0x40c1bc4a338df2 0x14d42e1858a947f)) (q (w 0x290e28586049483 0x2052522c38706d5 0xff23fbc0370fee 0xff240ac3410562) (w 0x22644414a47854a 0x28461a08a109107 0x28d2524c341143d 0x112431e4a3589b6))) (q (q (w 0x293631486531497 0xef4408889110b1 0xea43d24859806e 0x1e8a528c5cd149f) (w 0xecc51d4a538752 0x295e2e1860294ab 0x280a52cc2830429 0x15d43124a038e16)) (q (w 0xd340bb80da94b7 0x1c3428d875c94bb 0x298600980be94bf 0x5d43104a63863a) (w 0x299e3e8879694cb 0x29a620e84cb0875 0x2742437c89910dd 0x224a249c4970926)))) (q (q (q (w 0xdc37e8813110a 0x224e03582d4892f 0x157a535c38f0f1d 0xe6c2014a6d8892) (w 0x1f9e3f487e694df 0x14b43f4c06b0a8d 0x29ce3ff802694e3 0xc6c15e837b05a5)) (q (w 0x29de0358a1a94eb 0x126253cc06705a9 0x29ee34d86950976 0x158a53ec09705e9) (w 0x277401b4a7f812e 0x1fae44d87ea93bb 0xbca540c0071076 0x1f9a541c097073a))) (q (q (w 0x1bbc31f4a858a6e 0x2a262858734950f 0x151a545c50b0e5d 0x1e82546c52d0b62) (w 0x1bbc31e4a8f8b9a 0x2a4e3de87929523 0x1ffa54ac6db0f41 0x1ffe013849910de)) (q (w 0x151a0acc1590c09 0x1b7c3d0486f8a5a 0x2a662968544952f 0x158254dc2950e61) (w 0x5843014a9d812e 0x6f414a81ea953f 0x2a8e28586009543 0xda552c1bd0c7d)))))) (q (q (q (q (q (w 0x108c2434a0b9416 0xd5c041835c954f 0xf9e1f386029553 0xb4a555c07d05c5) (w 0x18a431e4aad8576 0x1a92558c6dd155f 0x1b943d04ab38e42 0x2ade3da86a4956b)) (q (w 0x2a7255cc3870f1d 0x1ac43c54abb8a6a 0x2afe2248562957b 0xbc2407c80f006d) (w 0x190a560c2f313e2 0xe8c3d14ac385de 0x2b1e29a8a6c958b 0xff2564c6db0f45))) (q (q (w 0x15742344acb869a 0x2b3e14a8734959b 0x36c06e80550155 0x2b4e15e82d295a3) (w 0x27440888911045 0x107425a4ad5806e 0x202e44c880a95af 0x23d256cc3cd007d)) (q (w 0x1d7256dc2bd0576 0x1d9a56ec2a70e1e 0xe741784adf8a5e 0x149a571c2c315c3) (w 0xe044994ae589a2 0x13642af4ae7923a 0x167c2e38a9e95d3 0x27fe1e989fe95d7)))) (q (q (q (w 0xeec576c5e10f49 0x1e3c08b860295df 0x11242b24af18b6e 0xac01486d495e7) (w 0x2bde1d188f695eb 0x21a257cc9c90f46 0x202c42548699132 0xb4369484b806e)) (q (w 0x1abc35346d18da2 0x2bee04682fe8da7 0x2bf63ed85250eb9 0x254257fc7610ac5) (w 0x2bfc31e4b018a6a 0x5bc080815295ff 0x4fc090817a9607 0x2c1e0c881ae960b))) (q (q (w 0x1e82584c23306e5 0x1bbc3d04b0b8b8e 0x2c3e28f861e961b 0x2c460e0862d0c7d) (w 0x5ea589c61307f9 0x168c3c54b15828a 0x2c660ca8372962f 0x6ba58dc01901a5)) (q (w 0x10fc3274b1d8326 0x48c0454b1f8aca 0x1e7c58f408b80ae 0x15e43c24b1f8db6) (w 0x226c4304b218cf2 0x2c8e3b28a9c90c3 0x218a592c23106e5 0x1fb44264863912e))))) (q (q (q (q (w 0x1a3f6c297004e 0x73c0d747eb8fd6 0x1d5c268875c964f 0x2cae30b875e9653) (w 0x1e32596c5a312a1 0x3f40074b2f8d62 0x175c29a855e81fb 0x9c44288069663)) (q (w 0x2cce07e8374900f 0xb5259ac11d05a9 0x1e9259bc067072e 0x2cee1dd8b398ba6) (w 0x2cf6138826f05e1 0xe5c1ca85b5004d 0x1e3a59fc78d0f16 0x2d0e2db8b41872e))) (q (q (w 0x11a4235840b0859 0x2d1e12582d2968b 0x2bfa557c449155d 0x94c11b4aff8892) (w 0x202e40580369693 0xba5a5c22b06e5 0xfa5a6c6c50d8e 0x2d463828b4f8e06)) (q (w 0x9a5a9c14b06e9 0x200459f86b90d6e 0x1bd401b880d1136 0x48420048019686) (w 0x2cfe0b7803e901b 0x10025aac6a10b35 0x6406e4b57967e 0x2d6e18389e896b3)))) (q (q (q (w 0x12325aec4af09f9 0x1c4c3524b5f8032 0x13bc3af4b61895e 0x13b43ae44ef8eae) (w 0x12bc3524b6389f6 0x85412c8b0696cb 0x5dc2bd4b07842e 0x77a5b3c6230c3a)) (q (w 0x2dae10b8b698322 0x36a5b6c01d042a 0x6a411b4b6f8032 0x132c56b4b71834a) (w 0x2dce1a282dc95af 0x2c8258ec2511639 0x18a45174b2186a6 0x293636e8a4c945f))) (q (q (w 0x1a3f7c7ef000d 0x1fcc00347f18fe2 0x1e3fa80068fe7 0x9a3fac805004d) (w 0x202401348039006 0x20164088036804f 0x18ca01bc813006d 0x226440f46339112)) (q (w 0x204644c88389013 0x20ca409c8991081 0x226c421481f9136 0x20e644d88709067) (w 0x222a420c89b10f9 0x226c31948439136 0x1ff644b87fc8c67 0x208240cc8971031))))))) (q (q (q (q (q (q (w 0x225c41a4821912e 0x1fbe44b87ee906b 0x1fc2432c89110c9 0x22443fa47f19122) (w 0x201644888048feb 0x1fca418c8851061 0x221401b47f3910a 0x207642e881c806f)) (q (w 0x9a003c85d000d 0xc2c4f3402790ba 0x1ab242ec2c3073a 0x1082438c6a504a6) (w 0xc2c1f5487d8962 0x10dc2a64885873a 0xb7a444c4b10952 0xcfc456488b80fa))) (q (q (w 0x21c436c433f9202 0x156c17a48918d4a 0x225e3b386410ab7 0x2ae44734899837a) (w 0x107421988909137 0x2dde12786a696eb 0x23f25bcc2b504ae 0x25925bdc8a9012e)) (q (w 0x26025bec9710b46 0x19844c24b7f8d62 0x27e64fc89749703 0x121a5c1c431090d) (w 0xe42fa4b85886a 0x2e2627d8721170f 0x260a5c5c3b30f49 0x293c47a4b7f96fe)))) (q (q (q (w 0x52c0824b8d921e 0x2e4636e8692971f 0x2e2c4838a971209 0x1e945c58af69727) (w 0xe8c1d988f695ef 0x2bde57b8b8c972b 0x117a543c629150d 0x53c0544b8d89ee)) (q (w 0x13dc2798420972f 0x1ab443882349733 0x1a925cdc03d09e6 0x2d343534b9d969a) (w 0xa0c0cb4b9f8466 0x4c0f64ba184fe 0xc4c44e4ba38652 0xca44504ba5862a))) (q (q (w 0x15925d2cba5117a 0x21416f4ba7812e 0x11dc23d87589753 0x2eb61ce836a9757) (w 0xfaa5d7c91d1266 0x12325d8c39d0702 0x1aa25d9c4ed09ee 0xb0c1784bb5844a)) (q (w 0x25f42e1896e976f 0x17342eb89629773 0x2e2c4804bb99772 0x22ec18488bc9777) (w 0xc4c18f88d8977b 0xe8c4974bbd977a 0x23725e0c7a5177f 0x22ea5e1c8c1063e))))) (q (q (q (q (w 0x2f0e5e183250636 0x2f164df88390935 0x58a5e3c827137d 0x170c4b84bc9905a) (w 0x170c4714bcb92ca 0x2f363fa882e91c7 0x1db44804bcf82c6 0x2086410880e97a3)) (q (w 0x3aa5e9c3b515a9 0x436096804b021a 0x3aa414c7ef1051 0xaf43b34bc7978e) (w 0x2f5e3b7897e97ab 0x1e215800710cd 0x27425ecc8191005 0xed44ee4bdb81d2))) (q (q (w 0xa2c3994bdd876e 0x2f863b5897e97bf 0xbca5f1c6290ecd 0xd443c24be58766) (w 0xa5418b83ea97cf 0x1bc40e886697d3 0x60c0e4481d8856 0xb4a0e4c1ed03d6)) (q (w 0xfaa1c1c383033a 0x2fa44ce4beb852a 0x7941f54bed91a6 0x55420141e594ea) (w 0x1416282860097df 0x6dc4e045a18b42 0x14ec3b34bf18376 0x24ba5fac62f17e7)))) (q (q (q (w 0x19944a14bf794ce 0x2fee013888e97f3 0x261a5fec3a30f49 0x14f43f74bff8f2e) (w 0x14c429987e68a7b 0x300e37289c89803 0xc7c1c1c2bd0705 0x16cc2d789da980b)) (q (w 0x25cc3728976980f 0x302e31689c09813 0x289a606c4f315ad 0x2a5c4c14a2784d6) (w 0x304618f8984981f 0x1a6a609c01308d5 0x7aa60ac6950976 0x20d40cf4c178026))) (q (q (w 0x306e03682d49833 0xfb260ec2bd070a 0x30861bd8c1f82b6 0x1a9a611c52d0ac1) (w 0xecc5e84c258452 0x260c36f8980984f 0x3b442382209853 0x30ae3728930908f)) (q (w 0x1512616ca350c01 0x151a213c531084e 0x1d9a617c53300ca 0x9ac4ee4c318822) (w 0x99413781e69867 0x30de06f8596986b 0x243261cc7fd002d 0xfa61dc93b073a)))))) (q (q (q (q (q (w 0xedc5e94c3d878e 0x30fe0ca823497a7 0x1fbc5398c07084d 0x310640589bf101e) (w 0x14c629885330fd5 0x310e43784c30a91 0x1faa622c6ef12e9 0x23b2623ca73084e)) (q (w 0x23a2624c8eb0dbe 0x26fa625c8ed0dca 0x30b2623c80b188e 0x16c455c4c2d8ba2) (w 0x313e110836c989b 0x2094409862f01da 0x29cc40187ef0ece 0x131c0cd80650a82))) (q (q (w 0x30145698c1d05aa 0xaf41c38ab90f1a 0x177c5194c51863e 0x3156272855e98a7) (w 0x25c2511c5df1445 0x315e5ff8c4d989a 0x29ca348c6910441 0x20ac0764c59904a)) (q (w 0xe0c16a87f5008a 0x1bac35f4c5b857a 0x14e4025856098bb 0x27460cd89d098bf) (w 0x1e82630cad30706 0x21242e882211002 0x276c403836d137e 0x2b4c1c18c5b0336)))) (q (q (q (w 0xed41db82bd070e 0x15fc55c85b51686 0x201c44686be98c7 0x319e254852698cb) (w 0x31a63b6876b1205 0x1812635c68d0441 0x30b451a85b5179e 0x200462e4c6d8ba2)) (q (w 0x2ffc6088c6298bb 0x276c63689be98df 0x10c29c856098db 0x19cc254843698e3) (w 0x241448386a5137a 0x1e8436d88010dca 0xe1c3c686af0a9a 0x22842b883b5076e))) (q (q (w 0x240c2e683b3063a 0x22842b887850ed6 0xecc18e83010eda 0x2ffc6318c6f12aa) (w 0x223462e4c5798ae 0x276c40387a1137e 0x2b4c2da824b0b9a 0xe1c55c8b430f1a)) (q (w 0x27262ec3b5076e 0x318e2b2855f009e 0x232a282c5b50a09 0x92c6194c5798ae) (w 0xaf456983690f46 0xe1c55c878d0b6a 0x30ce2e885d31686 0x1e92637cc191005))))) (q (q (q (q (w 0x315c51d4c339866 0x22041c1802698af 0x21fa639c4c70b7a 0x2cdc63ac5bd0fea) (w 0x2ae43c684c70706 0x25c263bc2bd070e 0x4d462d4c5798ae 0x4f42e589be98f3)) (q (w 0x4e409780bc98f7 0x315e62b898898fb 0x3b263fc0130179 0x20b2099c1330096) (w 0x2ae2640c1631016 0x1dcc4bf4c838b46 0x2592643c901190b 0x4545e44c899906))) (q (q (w 0x32245ff4bc99016 0x160c3d24c5798ae 0x315c4b84c8b86d6 0x2cb62d88b2c98af) (w 0x32361c0816107d9 0x2772647c4c90a4d 0x180461683890982 0xed41db878f0f16)) (q (w 0x3fc0074c918f4a 0x315e62b88e69927 0x2f9264ac3a31919 0x13942344be58586) (w 0xed44df4c97946a 0x1bb45ef4c99876e 0x1e34121836897bf 0x13dc01f4c9b8712)))) (q (q (q (w 0x327e10c86a6993b 0x29e615e838514f1 0xdba650c19b05ad 0x131c4ed4ca38442) (w 0x1e7c64c872f194b 0xe161c28b34994f 0x15143168429089d 0x21ac29685630ece)) (q (w 0x311c40789db000a 0xecc1db8c9917a6 0x12fc4ed4005876a 0x289a5e9cc99194e) (w 0xdac1b48065026e 0x24ba513c2bd05aa 0xaf41c24ca78fa2 0x32a64e7879a870b))) (q (q (w 0x1074265803b096a 0x16540918057020a 0x32ae2a685510b2e 0x3a656c1bd176d) (w 0x15c0434caf81f2 0x329c4c14cb18246 0x321a653c7a50746 0x2e2c6538c878dca)) (q (w 0x329e2e68c570f42 0x321a659c4150abd 0x3a65ac7a11716 0x4c64b4cb78962) (w 0x12fc3014c978cca 0x30b46404cb98c0a 0x52c2cd4cbb8c06 0x329e6538986997b)))))))) (q (q (q (q (q (q (q (w 0x3a65fc49b0b21 0x38c2c54cc18862 0x1c4c38a803e9987 0x329e6538970998b) (w 0x1812663c3b313d1 0x33262858aa30232 0x2f320f2c37b03c9 0x180409681630a12)) (q (w 0x16946614bcd8c06 0x332e40982209987 0x30ce6538c5d1865 0x30cc62ec31f1195) (w 0x1652619c98512e2 0x13c425a4ca7997a 0x2fa61bd8be8997b 0xc7453c838313b5))) (q (q (w 0x105620a844e999b 0x157a667c3a317d1 0x66c1104cd18a5a 0x1b946344cd386da) (w 0x2e2c3d087d71306 0x1cc2619cc3318ae 0x30ca62bc2910d7a 0x14dc2af4c338b9a)) (q (w 0x30cc2e68bc099ab 0x281c63c8cd29783 0x31e618e88929867 0x30ca5e0cbc112e1) (w 0x201c4248387057a 0x31ae0c78c6a9867 0x2622669c26303d5 0x110466a4cd79782)))) (q (q (q (w 0x336e297854499b3 0x337628484c50e5d 0x337e30081310c0d 0x1552670c44908c9) (w 0x335c4734ce39962 0x3396265843699af 0x33a62a68ce7883a 0x6de31681b70c7d)) (q (w 0x1e3261ec3c91879 0x22541c486fd0d72 0xed41db87f717ba 0x2256125878c8dfb) (w 0x33ae132826f03d5 0xe24676c6bd0f19 0x2bc42828a7299df 0x1af4148873499e3))) (q (q (w 0x10b4431880299e7 0x33d61c5878e885b 0x1aec3c54cf78b6e 0x33dc5398cf98b6a) (w 0x1b4c39a4cfb99de 0x18f43b0855e8da7 0x261a67fc44919fb 0xe8c4978d018fa6)) (q (w 0x26740f289349a07 0x24dc1bd8bec83cb 0xc7c33081e497db 0x340e68187a483cb) (w 0x30745e98c2f0009 0xff2002c5df057a 0x328a5e9c7330512 0x1940f480ed031a))))) (q (q (q (q (w 0x276c62182bd05a2 0x14b460e8a270ece 0x209c602831f057a 0x32aa168c9bf1066) (w 0x310e4948a278ace 0x24bc5f5c37b17d5 0x260c5df831d1947 0x14621892a9a0b)) (q (w 0xe8c2e0835f0bae 0x24dc18f8661180a 0x30e41684c438746 0x2fac49482d1901e) (w 0x25945138bed03ca 0x11841af86df0dda 0x260c6828c430b82 0x1e8c2eb85df0bc2))) (q (q (w 0x7964c18d051886 0x30e618f8317126d 0x340c68087df03ca 0x1dcc4c841e599ae) (w 0x2e2c3d086e51216 0x13146094c43933e 0x1e7c5ee85070e5e 0x141c56680bc9a03)) (q (w 0x26fc4178ccd02ce 0x34043d186ed100a 0x4c1c185e10bbe 0x138c23440bd94f2) (w 0x17e405e4acd946a 0x2f4a666c31f0cc2 0xcdc2b5861f09fe 0x1e7c002890b12be)))) (q (q (q (w 0x5dc2e0839b0766 0x12a42944d03916e 0x15ac2ca861f095e 0x3b40c7836e9a0b) (w 0x152422080650c66 0x276c283842908ca 0x257c2968c1d0ece 0x20144df882b1a0a)) (q (w 0x28c436f86ed1332 0x175c4b68d030f46 0x253415e85e10bbe 0xc7c1c1899f0cc2) (w 0x333445b81770b82 0x267c0c7c94d1886 0x18ce1f187d31346 0x2faa621cbfd1269))) (q (q (w 0x1dcc4984ccd8746 0x33343d08af70dca 0x310e61c835f1886 0x20ac1108bf501d9) (w 0x20144df87eb1092 0x114087826b006e 0x28a43d1819b026e 0x29d416a836b06d2)) (q (w 0x24d41d1837b0706 0x9ae61c82bd133a 0x249c0098acd1a01 0x249a566c6610746) (w 0x29e45668beb017a 0x2f62fc86610706 0x2b3649b83a317d9 0x2f61358c39017a)))))) (q (q (q (q (q (w 0x24ac494856b1955 0x17041af85d7000a 0xe0c65183a3114a 0x9ac05e8acd0cc2) (w 0x1f7c05ecc391886 0x79666b81e50c66 0x1434135c02710f5 0x2b3665a89828c67)) (q (w 0x7b40f482610535 0x2554513896483d3 0x219443f41ed86be 0x1044261842b0b7e) (w 0x14b40358a710a92 0x21963fc80168b7f 0x143d186ed05a1 0x178418f8c050cc2))) (q (q (w 0x1e8a168c5d70bbe 0x141688a278dbe 0x16fc18f8c050cc2 0x14b43b38c1d0bae) (w 0x175c0f6831f057a 0x335c2e084610bf2 0x2b344c18985130e 0x267c6668938800b)) (q (w 0xb46214846483db 0x16fe0bb83370801 0xed4566c6ed0f45 0x1e5c0c789a297d7) (w 0x79466b83e31306 0x2f40f6418f800a 0x335c002818f1872 0x2f643b850c800b)))) (q (q (q (w 0x262a002c0051195 0x63e3d08a970dca 0x11620f2c4491279 0x1e5a0f6c41f09e2) (w 0x1e5a5f6c9870fb2 0x333c49c47cb8f96 0x335c5f687cb133e 0x5dc3104005800a)) (q (w 0x307614683ea97db 0x1bf2002c0051195 0x4742d58449088a 0x14d455c855f0f42) (w 0x3a407180708dfb 0x16ac2d68bdc9873 0xe1435d8bdc9887 0xe0c1c38ab90f1a))) (q (q (w 0x1e9460887a10dd6 0x31ca608c0051306 0xed45ee85db18a2 0x131c18f8385076e) (w 0x314655c83870f1a 0x1a261b486890f45 0x30cc4098583189d 0xe1415e838714e6)) (q (w 0x322c09b8c5a9867 0x1ac40cd8c3306d6 0xb4c5f583850d76 0xc7c55c878d19de) (w 0x260c4c28387057a 0x2ae42c1836a9867 0x3042627c387057a 0x2122608c0051866))))) (q (q (q (q (w 0x2ad46344c33806e 0x316e3d289830766 0xdac35d811318e9 0x2ae43c68cef189e) (w 0x313e2fc8387057a 0x17842ef8beb137d 0x33bc2dc85bb13b6 0x260c6138c4f1572)) (q (w 0x1466b8c1118b6 0x30460c3819e800b 0x882627c44f0ac5 0x232a11fc185047e) (w 0x1f3c3cb4c5b800a 0x31ce0bb840098d3 0xba645c2af0eb5 0x2fdc4c34ca38a46))) (q (q (w 0x162a5fbc3a318b6 0xabc2014cab8a5e 0x24042df88ac996b 0xa6c0e445bf925e) (w 0x333e2ed87a0999b 0x1542680c6cd0f25 0xaf4681c2d500ba 0x2fdc1c3831d12aa)) (q (w 0xe8c1d9839b0b7e 0x341662d8cd70fb6 0x32760178c9d1709 0x34161d18d05125d) (w 0x250c62886fd18ed 0x159c1c182d5130a 0xaf42fc831d12aa 0x15ac4aa4383870e)))) (q (q (q (w 0x335c6828383115a 0xe0e5fb8c5b0e4a 0x1bf61c382bd18f1 0x1bf449787db0b7d) (w 0xecc1cd8c5b19ae 0xe0e1c18bf70746 0x276237ec5db1465 0xb0416a49d98c52)) (q (w 0xcf41094bf780be 0x11042b141d583aa 0x9b417a44418a6e 0x4f44df4c5185e6) (w 0xb72682c4e318ef 0xe1c16a4d078686 0x342e4ed8d049a13 0x166a686c14502f1))) (q (q (w 0x22262a88cb11112 0x18ca687c76305a5 0x1e2c1c98391097e 0xe9c4054d118f1a) (w 0xfc2689c2f318a2 0x1cca68ac39302ba 0x2d2268bc2950cc2 0x34661ba837704fa)) (q (w 0x99e1338189043d 0xdda68dc13f0c3d 0x172c5d34d1d84a6 0x348629286269a3f) (w 0x1232691c41b08bd 0x1ac2a44d258a4a 0x34a607d859a9a4f 0x34ae225844d1381))))))) (q (q (q (q (q (q (w 0x29fa696c673091d 0xa436b4d2f8892 0x20c16f4d318056 0xbd404c87ee9a67) (w 0x166a69ac1bd0c56 0x14b454e4d3789e6 0x34ee2248ab09a73 0x1cc2442c2951109)) (q (w 0xa540f34d3d8dca 0x35060a680d29a7f 0x1e8a6a1c2310d4d 0xb526a2c3b9167a) (w 0xbfa6a3c38f00ca 0x1e326a4c1d1078e 0x1f4c3cb4d4b870e 0x353e2e18aa29a9b))) (q (q (w 0x1e82510c5df1441 0x21ba6a8c6eb0ba2 0x21ba6a9c11f0236 0x354c1f68119022a) (w 0x12f425f8a98822b 0x1bac2ef87a69aab 0x35661db8b389aaf 0x3422610c3a11841)) (q (w 0x17c42ca4d0980d6 0x1fd442a83989ab7 0x215604d85608733 0x1e2a6aec3f30c41) (w 0x37c1ba4d5f8b72 0x1e946b0c58b0736 0x6cc58f4d638b8e 0xe546764d6585ea)))) (q (q (q (w 0x35a602280ea9acf 0xeec179813b0f49 0x35b651a850c9ad7 0x1e126b7c6f51015) (w 0x2aa6b8c7d70ce6 0x11142af41418282 0xe3460d44458bbe 0x27460ce89d0871b)) (q (w 0xc0c1d3809b05e5 0x8dc1bb4c1b8576 0x35d61c783ea9ae7 0x35de11883d706f1) (w 0x18f26bcc28507bd 0x8c41bc4d7b89c6 0x35fe03280529afb 0xdca540ca81038d))) (q (q (w 0x169c2a34d8187ae 0x169c3c74d838a5e 0x181c26d850e9b0b 0xb1c29987669b0f) (w 0x362613083ea8a67 0x362e0c5818305a5 0x1d9a6c4c26d1b11 0x4c43d24d8d8582)) (q (w 0x13ec3524131825e 0x1fba6c8c5951b1f 0x1d9a6c9c62b0c5a 0x19bc0ea4d958a5a) (w 0x365e2d88a9883ab 0x366629a85c30ac1 0x27726cdc5d70f49 0x1fe400a4d9d875a))))) (q (q (q (q (w 0x368636d86a69b3f 0x15826d1c51d0ea9 0xa243ac4da58bae 0x36a637787a29b4f) (w 0x1f726d2c5351b49 0x36ae20083fd0e9e 0x36b61c985ad0f1d 0x36be29a85c30abd)) (q (w 0x175c54b4db18892 0x36d60a380a49b67 0x1e126dbc7151a85 0x15cc6b84db98cea) (w 0x36f604b80b89b77 0x18fa6dfc33505fd 0x158261ac1bb186a 0x10626e0c56309c6))) (q (q (w 0x1066506844b093a 0x180224ec6ff0c9d 0xeb43d34dc38b9a 0x136c63b4dc58bc2) (w 0x2ab61848aac98ef 0x8d26e3c1250805 0x132c2594dc984a2 0x37362b780d49b97)) (q (w 0x1e826e7c56f010d 0x134c21b4dd18bae 0x33562058cd49ba7 0x23aa6eac29313b9) (w 0x16cc3014dd78dba 0x16bc6e14dd982be 0x34dc2cb45098a12 0x376e2628c649a6f)))) (q (q (q (w 0x377629982c50fdd 0x189a6efc453001d 0x242a6f0c5250fb6 0x378e49c892315c2) (w 0x28a40988265137d 0x17f41f64de58f46 0x159c30e4de78f1e 0x44c5e34de98a4a)) (q (w 0x16462c88589026a 0x122229dc53b0a79 0xd2c00d453d8036 0xe2c5394bc78692) (w 0x37ae3c5878f0d76 0xdca6f6c2631599 0x37be12c89e193c2 0x1e842af84e5089d))) (q (q (w 0x8cc3554df18b9a 0x26f64de8ce49be7 0x1d5a2adc7650ab5 0xe0447a4ce58562) (w 0x37de19682de9beb 0xefc6fb812306e9 0xdc41f81c49bf3 0x1234691848e9bf7)) (q (w 0x37fe04185509bfb 0x762650c2bf1941 0x77c1084e019632 0x3816081859a9c07) (w 0x29b2703c5b11579 0x9ac2874e098a5a 0x382e03b857c84d7 0x38362c486870f41)))))) (q (q (q (q (q (w 0xdda707c5b10f15 0x1efc3cb4e118206 0x385612383ea9c27 0x27a270bc4b10b29) (w 0x139c3974e198752 0xe441f544db89b6 0x387604482e29c37 0x1e8a70fc3810f19)) (q (w 0x139c62a4e218df6 0x388e03582da98ab 0x178a676c39119d9 0x1e8a443c7f7110e) (w 0x2b22712c6ed0772 0x1abc3524ac98736 0xa4c3984e278922 0xa346ea4e298d7a))) (q (q (w 0x16e421485449bab 0x1e3412383f09c57 0x16ec3c74e2d8722 0x1582718c3931c5f) (w 0x38d63d28e338272 0x276a71bc0090209 0x31d271cc5ad0b56 0x175c5364e3b823a)) (q (w 0xfb271fc5351c7b 0x1bb43994e418232 0x391636187929c87 0x181a723c1910355) (w 0xfc2724c4c70982 0x10ea725c247049a 0xaec5ad4e4d8836 0x393e15d82f496b7)))) (q (q (q (w 0xa62728c7c10f2d 0xa661f683f104c6 0x394e405844d1a3d 0xd1c2b7808316b1) (w 0x395e04182e29cab 0x154272cc2330d4d 0x64c0d54e5b8ade 0x397e3eb8be69cbb)) (q (w 0x3986124824503cd 0x28ca731c34705c1 0xc1c16a4e658ba2 0x276c63b4e6780d6) (w 0x39ae00581049cd3 0x21a736c7610a8d 0x173454b4e6f8012 0x390e6f68e429ce3))) (q (q (w 0x39ce2e385a30c01 0x2eda73ac05d05bd 0x1646da4e778766 0x1c4638886a69b6b) (w 0x13ae24584eb091d 0x30fa6e4c1931b91 0x90c6354c3f84f6 0x39e63b4898898d7)) (q (w 0x34ea6a4c3351a91 0x18a45484d3b8caa 0x2e8e3328ba29523 0x2f025cdc4fb1735) (w 0xb3462d4bc18f3a 0x163ce800498b7 0x37721c1c1e10705 0xf438e4ddd8ec6))))) (q (q (q (q (w 0xc3470c471b8e36 0x2f061668bc08e3b 0x1262dc79d18b5 0xb341c1400583c2) (w 0x386600c82148707 0x10ea73dc019042d 0x117c245848d099e 0x39fe53485949cfb)) (q (w 0x3a0627484c90a55 0x258a741c22d06e5 0x2cb659689530b4e 0x375e4768dd711d1) (w 0x3232742c719007d 0x236c646c30d073a 0x3a1e46e88d9113e 0x117a744c0590209))) (q (q (w 0xb0c46c4e8b883e 0x15cc30e4e8d91b6 0x138424b4e8f8a4a 0x1e943d0858904e2) (w 0x3a4e2f2803e9d23 0x40c0178def001d 0x3a5625884a901f6 0x84a74bc4f71471)) (q (w 0x2d343ad4e99839e 0xaca74dc61102ea 0x27c0074e9d849e 0x3a862748c8e9d3f) (w 0x1802751c2050035 0x75c01f4ea589fe 0x3aa616187669d4f 0xf3c56c4eab8a5a)))) (q (q (q (w 0x3abe33b875e9d5b 0x163c2c481371ad1 0x36240c48cca9ad3 0x131c08986b114e6) (w 0x33bc5db836b06d2 0xe041618a191c3e 0x36260bb86249997 0x2b7a09bc13706dd)) (q (w 0x1f6c6724adf8586 0x386633b8e189d63 0xfa759c6ef11d5 0xdda75ac28502a2) (w 0x5242cb4eb781f6 0x3aee08d89da9d73 0x3ae275ec5a70f15 0x1ac44754eb982a2))) (q (q (w 0x3b0609281789d7f 0x1d2631087490c3d 0x14a744c1471d11 0x276c3f5806301c2) (w 0xbc07a859680c7 0x8da761c4a901c3 0x36e2762c00d095a 0x19026dcc34f0fae)) (q (w 0x1e5a763c1bd0cba 0x9f411a4ec98f9a 0x3b361878ac09d97 0x1edc3524ecf873a) (w 0x1a9413f82349da3 0xea43d34ed38d56 0x15542b384369dab 0x5445a94ed78aa2))))))))) (q (q (q (q (q (q (q (q (w 0xbc252859496a7 0x3b6e4e786a69db3 0x3b7603f834305bd 0x332a76fc25905c9) (w 0x6f44b94ccb861e 0x1d8c17a4ee191fe 0xea449a4ee39d8e 0x9641714ee59342)) (q (w 0x3ba618c8bf69dcf 0x193a775c1a5001d 0x3bb6334870908aa 0xba777c4c51005) (w 0xdd41158ef181f6 0x9341cc4ef386e6 0x232c32d897e9deb 0x3be603b8e5a9def))) (q (q (w 0x1a94355827f169d 0x3bee382803e969f 0x385277ec22706e5 0x39544a24e15849a) (w 0x23a44ab88cd115e 0x1e8c51484969dff 0xb7455482e29e03 0x3c163de87969e07)) (q (w 0x3c1e1bb8149020d 0x2f52784c74d0c41 0x8bc01f4bd58c52 0x332e1ce8cca845f) (w 0x37aa785c70d007d 0x177440589bf1c72 0x2fac67787a51452 0x310c4058dea9c73)))) (q (q (q (w 0x333a621c3b719de 0x38e46218f0d8dd6 0x276c6f24c4397d6 0xfac2d585ad1c2a) (w 0xe8c50c8e1f07da 0x69416e4e398702 0x189c686861c9e1f 0x22c419389329a1b)) (q (w 0xc9c18a88f69e23 0x229418788a09e27 0x4646524f139e26 0x271c53582471bca) (w 0x32961c78d7507da 0x165c2ca80fb13bd 0x1d3c3a1825a93bf 0x163e2d3858e9aeb))) (q (q (w 0x16c43c783e71475 0x1fc16f43e78b9a 0x3c5629685629bcb 0x35ba168cd5505a1) (w 0x94c1b94d6f8dee 0x2554297855e9e2f 0xa9c3ac4f1992ca 0x3b0a78ec7051e37)) (q (w 0x6ac1724ec38bd2 0x3c862b585509e3f 0x2ea791c2550569 0x3c2a05dc3290026) (w 0x30dc1b54f0b8e1e 0x3c962588ed2986f 0x3c9e38387c50f75 0xaca794c8351005))))) (q (q (q (q (w 0x3cae3ae875504ae 0x1d6a75ac4fb1d69 0xefc1ba4f2d84ee 0xf441e9803e9e5f) (w 0x3cce25886a49e63 0x153279ac2a50419 0x213c14c4f378c16 0x3ce641280ea8533)) (q (w 0x3cee464866112ed 0x12225fccbf91195 0x38c5ed4f3d94d2 0x2f6e0d482e481c7) (w 0x3a6252dc52514b5 0x37940174e99834a 0x122426484209bcb 0x2d344de4f3f885e))) (q (q (w 0x17416a4f41973a 0x2b5c2cd4f438aaa 0x19ac10a4f459a6e 0xf1c2024f478562) (w 0x18fa7a5c2a51e93 0x26fa7a6c1bb0de6 0x36227a7c3af0762 0x169c4b34d898fb6)) (q (w 0x1640554f519322 0x3adc5a64059828e 0x12a45ce4f538d4e 0x9344ee4f55805e) (w 0x3d662608ef49eaf 0x1f6c2a88ec10c3d 0x3d6e6f485670a4a 0x1f7a7aec4bf18e9)))) (q (q (q (w 0x65a7afc79b0ef2 0xbc0d1825b03ee 0x34dc21a837101f6 0x1dbc33e867b1cfe) (w 0x16c44b84f618bde 0x3d863b48f609ec7 0x2227b2c7a51311 0x3d9e16e82e3068e)) (q (w 0x26247b4c5cd12e1 0x3db61cd8f649ed7 0x63c4c44f6f8b82 0x3dc67b78594831f) (w 0x3dac7b24f739ec2 0x3d7a7bacf610736 0x3dd430e861f07f6 0x164c274843708f6))) (q (q (w 0x3469b8f730942 0x381c4bc4f5f9ec2 0x3d864ce899712ba 0x3dce4c0862912fd) (w 0x3dd64d085cd12ed 0x25ea7bbc5cd12e5 0x260a7bcc9a70b9a 0x3dae7b58f7b831e)) (q (w 0x1d6a7bec3491e1d 0x3db27bfc2b30fc2 0x3db62ca85c10bde 0x69c16e4f8194d2) (w 0x15445548ad11962 0xf5401783c502fa 0x3e0e3e1861c87ab 0x11ec23f867707aa)))))) (q (q (q (q (q (w 0x272c25084e9086e 0x3ec01d800d0bde 0x1bbc4bf43d59a6e 0x3e163d1847f9302) (w 0x10dc334839b1312 0x342ca84a1095e 0x3e1e7af8f8107aa 0x3d927c4c3431a65)) (q (w 0xf547c38f8b8b82 0xf567c08f5f0736 0x25fc4a184491521 0x132c7b64f819302) (w 0x341ea8673086e 0x4142cd43d59ebe 0x3421d802b1ebf 0xf5401d8a690012))) (q (q (w 0x3d8e7b189549edb 0x14b44894f878f16 0x3e3e19682dc9f1b 0x256a770cee11191) (w 0x18a431f4f918a5a 0x18741fd861e9f27 0x65c3b881dc87f7 0x23ac69d88de9f2b)) (q (w 0xaf45224f9791d2 0x15427ccc919148b 0x6940cb4f9b88f6 0xac0828d369f3b) (w 0xf540068009086e 0x48c0824f9f8076 0x2140d3802e9f43 0x335c48c4fa39f1e)))) (q (q (q (w 0x34dc7d085509f4b 0x3e7c23d803b0012 0x3d7a1eac3d51eda 0x5242cc4f5f8012) (w 0x3d7e7af8f6d82a2 0x3d7a7cfc7db0eb5 0x3421d8a690056 0xa1413e86a69ebf)) (q (w 0x3dd43728f769f4f 0x26027d4c7a50f46 0xf5c7b74fab9b52 0x3eb62ca8151007e) (w 0x3d7e7af83d514d2 0xa047d7c22d032d 0x3ece7cd84369f63 0x3d140828fa10056))) (q (q (w 0xe47af800d0012 0xe1c4734f5f9f4e 0x261a7dac78d1232 0xa544974fb796fe) (w 0x2644526899e9f73 0xfa7ddc94d1332 0x3d7e1ea8eb91ebe 0x3d7c1ea8ad71f59)) (q (w 0x3eb60d3825a9ebf 0x3ef6497838f11cd 0x3ae401f8fa71ebd 0x106c21c43d587aa) (w 0x133c3ad4f5f88e2 0x11e4267843c9f7f 0x3f0e5bf878c9f83 0x2f8a7b0cf611345))))) (q (q (q (q (w 0x3dc27e2c2c30a5a 0x29a42ca87b914d2 0x3e8602b8fa09ee3 0x26da7e3c9cb007d) (w 0xc0c49b49ad935a 0x3a4d6c9ad1212 0x3f262cd89b78206 0x1654265841d1f65)) (q (w 0x3dc47a281491f42 0x11e426785269f67 0x3f361a382de9f97 0x250c4c08d3b12fd) (w 0x1ee47d94fcf9306 0x3f467c089889f67 0xb7a22cc41b08b1 0x2b5c2ca4fd38682))) (q (q (w 0x3e842a84fd5807a 0x1f40074fd79e8a 0x3f527edc5511fb3 0xe6c1ee8fd59f16) (w 0x16521eecfb31d72 0x3e143348fdd99ce 0xe6c7c5839b1312 0xc244804fdf9f66)) (q (w 0x1540074fe191ce 0x243418488f280ab 0x3ace75988e89fc7 0x335a7f2c32d1f49) (w 0x3c3388fe51116 0x24642ca841d19ce 0x3f9c7d489889fcf 0x13a41fd4fe78736)))) (q (q (q (w 0x3f721fdc59515ae 0x3dbc7f383fb08f6 0xfec7ea83e087f7 0xe6c7d983dd1fbe) (w 0xf767b88eb907aa 0x3f1a1fdc41d001d 0x3ae41cd8f8b07ae 0x3d1408183fb0b2a)) (q (w 0x24c21eec3dd07aa 0xdaa7b8c9331b52 0x24d27d9c2bd06f6 0x3f1e49389311a76) (w 0x3f564cd86b11341 0x247a7efc07900b5 0x35727f3c91b0dca 0x312447943f587ea))) (q (q (w 0x23cc7ea8d4a9893 0x35763d28925134e 0x3f5601f84f31c09 0x3fa64f583fb0b29) (w 0x16527f5c2850d49 0x3db47f5803f1736 0xc544564f6d94d2 0x3e9c1ee4feb9202)) (q (w 0x339c7d08f9a9fdb 0x1a927f7c5950b2e 0x273401f49bd937a 0x3e847cd89bc9fe3) (w 0x3fbc01f8d3709f6 0xf541ee8f6d1d72 0x12bc01f4d379fda 0x3ad43524f6d8b2a))))))) (q (q (q (q (q (q (w 0xf7453485951d6b 0x3fd64f5800e9fe7 0xf741ea8ff79c2e 0x339c75a4ff99a6e) (w 0x3f541ee83d51982 0x3ae469b8ff91fda 0x1e2c4c343d59fe6 0x330654c895487bb)) (q (w 0xf821eecfb707b9 0x1f5c6454d37807a 0x3fb602d800e9d6b 0x24ba796c2851e59) (w 0x3fe648c8ff39432 0x242c4c88cad11a9 0xe0446e4cad9246 0xcc417048dd870e))) (q (q (w 0x250467089729ff7 0x264469d899e9ffb 0x23b27ffc999129a 0x25c4514f979f2e) (w 0x400e55e891ca003 0x34da802c32f05c1 0xcc40444d378076 0x23aa803c2e305ba)) (q (w 0x402655c88ed157a 0x241a805c31313cd 0x1c82806c9050d62 0x8ac35386ab095e) (w 0x1c5c5ae500f9f4e 0x19dc21b4b5d8bde 0x404e27e803ea023 0x40564978a6b11cd)))) (q (q (q (w 0x96a6b9c3d11ae5 0x13f280bc27d04ee 0x1bbc4ca50198bca 0x1b7c4c5501b931a) (w 0x239280dd01b0dca 0x24ba743cf991d0e 0x24644808f99873a 0x34c4c38e87203b)) (q (w 0x407e3d6875a9d0f 0x165401f870f054e 0x1a0426789cb1ab6 0x356e3b78ce7086e) (w 0x40864aa8f631531 0x16542f39023930e 0xec56b502594d2 0x40a62ca8fef204f))) (q (q (w 0x24e4189839d1959 0x248c4d188d51216 0x40ae8148e7e995b 0x3f5c65684232041) (w 0x3f5e3b7902b0be2 0x1d6a7c1c5e71f05 0x278c38790218552 0x19dc7eb87c52056)) (q (w 0x11ec23c8f830ee2 0x24ca6adca931ab6 0x3d6a7ebc91d0746 0x3d6e6ff8595204e) (w 0x18725dfcbbf1231 0x362813c47b08f2 0x50606e888b0282 0x2404445c3b31231))))) (q (q (q (q (w 0x2624817cf65205b 0x40ce23f87a0a063 0x1a0281acbbf0f49 0x40ca81bd0310ee6) (w 0x17044c490370cd6 0x40e68198988a06f 0x40dc334903b8b82 0x26226add02b1ab6)) (q (w 0x40f636d90378f42 0x1c2e38582a91f3d 0xbfa81fc2a9007d 0x1a04197900503e6) (w 0x2bdc4c450418ee6 0x41160a58fa0a087 0x3a32823cf450aa2 0x1c044de4adb95b6))) (q (q (w 0x89401f49bd9ab6 0x412603d800e9d1b 0x3a825cfa105c5 0x26a402b904d984a) (w 0x9cc74e504f8b2e 0x154482787ad0eb6 0x1a9435384a914d2 0x11e423d8d5b0e02)) (q (w 0x40fa828c9bd0cee 0x1f143dd875b0be2 0x27344de847920a2 0x26f66ad870107aa) (w 0x166c5c780091da5 0xac016859520a3 0x1a92829c43b14d2 0x415667386810dfe)))) (q (q (q (w 0x415e2ca90450b35 0x1f482cd04d005d 0x4124017505b810a 0x1a9c1178e8d2093) (w 0x415c25784351df6 0x415423d90530aa2 0x416c7d24e8d9ab6 0x262277dd04f0bd2)) (q (w 0x2a3c496505b958a 0x416c48c505d9276 0x4176813905ba0ba 0x1cec82e85e920b5) (w 0x15447468efb0db6 0x415423d9053086a 0x1542829c9bd1ab6 0x3fc82c4efb9df6))) (q (q (w 0x41447ee505581ea 0x19dc015802d0996 0x356c829905ba022 0x417611786a6a0a7) (w 0x236282fc38706d9 0x416c7465061870e 0x26f477d4e8d9ab6 0x11ec254901114d2)) (q (w 0x356c7468ca719ce 0xbc7d6800e9df7 0x37827d6c08500fa 0x3eb42a8505b82de) (w 0x1cfc351905b1f4a 0x339c808847b1df6 0x3a3465384a914d2 0x1cfe82989bd1ab6)))))) (q (q (q (q (q (w 0x26f648783a911e9 0x3e826adc76f0cf9 0x40a47a285510be2 0x356e39f8d5a9d1b) (w 0x40c2749c5e91d25 0x165477dc5c10ee6 0x2b5a7d6c67d14d2 0x411c814501189ea)) (q (w 0x11ec6ad8fad208f 0x261a6adc73f0d06 0x179c7d6c3dd1ec6 0x19ea829ca690b2a) (w 0x3a3423d90638ede 0x63c4bb4e8da0a6 0x25544c383dd0b62 0xcec17f418f8b82))) (q (q (w 0x35240e887df1a1a 0x63c2f2803f0eea 0x16542cd8ca71d12 0x29a4015847b0ce2) (w 0x3a3421d84391f82 0xb7c10182e2831f 0x414e46e89189d13 0x3572832cd4b11c9)) (q (w 0xb726aece89205a 0x35744c4502d8352 0x11ec2a5867b0ee6 0x63c81490470b82) (w 0x1cfc1ea8d5b1d1a 0x356e2119024831f 0x3edc6aecfb5130d 0x187c09f81049d1b)))) (q (q (q (w 0x8bc7694fb58b32 0x29a401686ab194e 0x4162812cb610876 0x154403e80850c8e) (w 0x409421a876f1f4a 0x1cfc341867d08f6 0x52c01f5029831e 0x3f74352859b0e2a)) (q (w 0x411e3388b6119ce 0x24044c18ccb125d 0x41a64c390679232 0x7dc202906b930a) (w 0x1dc43d5819703f2 0x4fc351800f0346 0x3fbc82789a900ae 0x39fc21a83d50aa2))) (q (q (w 0x411c39f867b08f6 0x63c2cb85952052 0x41be11286a6a0db 0x2ae447650718e32) (w 0xe43905073923e 0x12bc2a88fef209e 0xd340be504f8b2a 0x65a6e6cdcd01b2)) (q (w 0x11ec82750758346 0x41b433d8e7f086a 0x1cfc0c79029208e 0xac01690509cff) (w 0x3a828c43b14d2 0xfc38c906da0ba 0xc2416a507780f6 0x41ee48388ed20f3))))) (q (q (q (q (w 0x41e6480907911cd 0x89414381f304b5 0xf5401f8719053e 0x41fe0e58196a0fb) (w 0x154483b907d005d 0x39fc2f89051086a 0x11ec238847916ba 0x63c81490470cf6)) (q (w 0x41c401f44718e7e 0x3a83bc02f20a3 0x240a83ec22520fe 0x247a83fc91b1716) (w 0x41fc37289071716 0x2e245b285f4a103 0x40a48238e7f08e2 0x2462841c73f031e))) (q (q (w 0x40d44c4508597fa 0x30fc3ba8dbf210f 0x42262e08c250d4e 0x422e01c82350d4d) (w 0x1a9c1278403210d 0x422484587dd0b82 0xe40a781450e42 0x39fc23890830076)) (q (w 0x1cfc1ea9029208e 0x4fc7f74471831e 0x11ec23c8a690c3e 0x179c7ee85950b2e) (w 0x40a64e489009cff 0x42264c490839232 0x422e18483211141 0x42362ca8fef14d1)))) (q (q (q (w 0x1a9c11290490aa1 0x10d401f871520ba 0x4094823868308f6 0x11c484685e50e7e) (w 0x9fc3555025831e 0x89482450478d4a 0x411c254905d0d4e 0x29a401f8551207a)) (q (w 0x19ec23d803f208e 0x42342e085e5204a 0x1cfc0c784711cfe 0x11ec23c8d1a831f) (w 0x63c2f48fdd0b2e 0x16c44b9418f88e2 0x1cfe2f48fb488e3 0x26245c9cb931231))) (q (q (w 0x39fe3d687929a37 0x3dea812d01b0f41 0xd7416f503d8b82 0x423e1618900a11b) (w 0x63a848c39d1251 0x264695418f8f36 0x3ee67dc88caa127 0x241a848d09111f5)) (q (w 0x1eea84ac935073a 0x425e56b90110bde 0x4266201834d1609 0x2adc2ca509b87fe) (w 0x24dc42e8908956f 0x427649088d3131e 0xb8a83bccaf20ed 0x3384481509f80f2)))))))) (q (q (q (q (q (q (q (w 0x8744e050a191f2 0xdac1b683af0762 0x428e2248ec6843b 0x23e447f850b2141) (w 0x429638087baa143 0x241c4818a4d1209 0x41c401750a791f2 0x882854c03f01f2)) (q (w 0x42ae1b6836b04d2 0x91e39982470e5d 0x3b2856ca9d115d 0x2b5a857c369026a) (w 0x42c62cb859b0bde 0x1d9c5d7862f0439 0x12bc2f28594843b 0x42ce5c48594975f))) (q (q (w 0xb7285ac38518e9 0x30ac49a50b7865e 0x42e62e689169857 0x96a6c7c4af1b1d) (w 0x42f611290bb8542 0x15426c8c4af1b21 0x81c20150bf8102 0x1cf431150c19b56)) (q (w 0x415409f873b2187 0x1e82862c5e90b2e 0x14b44b05081a102 0x43260a38598a18f) (w 0x4322865c3a9121d 0xe8c49850c9829e 0x16c448950cd9236 0x2492867c923122e)))) (q (q (q (w 0x3afc4764c3b9876 0x247462d88ea9d7f 0x247c62d88eca1a3 0x435602e82e2a1a7) (w 0x433286bc34105b9 0x43663d28fd70dde 0x249a86dc56b1bfd 0x101286ec9110746)) (q (w 0x30ac3d050df8ea2 0x286449a50e197fa 0x1e2c57386b1123e 0x243a871cfff0f1e) (w 0x1e3c46e88db14d6 0xb741a58088a1cb 0x11c44c850e785c6 0x267c2d8897688e3))) (q (q (w 0x24c41ce8902a1d3 0x24bc42e8900a1d7 0x1da40c750ed9196 0x43c682b82e2a1df) (w 0x2ace8238d911565 0x3e82879c31113d1 0x3d1456b90f58076 0x300c46c50f7a0ae)) (q (w 0x300e62d88ed11d2 0x179487cc287007d 0x1aac39f8fb50e36 0x6ac0c981910012) (w 0xb401582b921e2 0xb7a39fca690876 0xf5439f834520ae 0x11ec5348fc121de))))) (q (q (q (q (w 0x10e433686790ce6 0x2e54867473f831e 0x1aac4c48f8507ba 0x1db487881ab0326) (w 0xecc7c24fb5805a 0x64c35589191202 0xd144c482dd0356 0xb45348fb50eda)) (q (w 0x19cc21d90ef0e7e 0x63c21c866d0cf2 0x262460189188e7f 0x19cc8778c038eda) (w 0x63c21c866d0cf2 0x1de4686473f8e7e 0x15440428dff08f2 0x3ed60c7873f0ad2))) (q (q (w 0x1f641ff825505b9 0x2140178fb5068a 0x63c2b4855107aa 0x19e4601873f086a) (w 0x415a601c18f21de 0x15446018fb599ce 0x300e0c7873f0ad2 0x154460186731f69)) (q (w 0x300e0c7873f0ad2 0x3ed2878cc5b11cd 0x15a42a88c030cda 0x3092601c18f0e7e) (w 0x43bc827800f1712 0x214017807d1806 0x1cfc21a847b0aa2 0x11ec39f855121ee)))) (q (q (q (w 0x19e48778c031f4a 0x415c2a84c03831e 0x3ed6673877f1f4b 0x300e0c7873f1806) (w 0x2e1a827c2c321e5 0x19cc7da4b87807a 0x1cfe0c7873f1806 0x1cfa052d0c90149)) (q (w 0x1e4a39fc18f0ed6 0x63e39f818f0ef2 0x3d5239fd0a71211 0x341c70e4c038e02) (w 0x3ebe7d7803e9c3b 0xfa7dac6dd1535 0x286c4aa50a7a08e 0x43be2f385949437))) (q (q (w 0x43ce7d781cb007d 0x43ee08085e90b31 0x69438d901921e5 0x19f4877800f1be6) (w 0x43ec7af8fc11c0a 0x2a42879c18f14d2 0x17840238f4d1a56 0x11fc0c087a11b2a)) (q (w 0x262400789811436 0x3dcc4bf89551196 0x2d3c7c18e050ca2 0x43cc21c86771f82) (w 0x108c0c78a6921f6 0x3c6f98fac8303 0x1e6c0c09022969f 0x36dc01f41818846)))))) (q (q (q (q (q (w 0x43f63238286a1e7 0x3c01f81d7045a 0xae43ef90270bca 0x38720ebc6710cd2) (w 0x3c1b98e050326 0x381487d8d5b03ae 0x63c3cd83d514d2 0x60421d802d0056)) (q (w 0x383c4b841d78872 0x19a40eb8b4e8573 0x29a4702879b0302 0xfa0c0c439031e) (w 0x1c6c80c81d79d06 0x1da487d800f1be6 0x3d8c1ee4e839c0a 0x43fe2d8895887bb))) (q (q (w 0x19cc3368e83169d 0x10e47e08f5f0302 0xf545348e050f36 0x33c16e4181831e) (w 0x11ec21c466d85c6 0x89c00741818302 0x10d45a7c02f06e6 0x154403e80851d07)) (q (w 0x3f060eb800e9ebf 0x339c7ee8ca70bca 0x3d7e2a8807d1ebe 0x3c0d281cf1f5d) (w 0x63c7af8180a203 0x25c05d510387aa 0x37cc4e590388177 0x16542e08ca703ae)))) (q (q (q (w 0x21403e8b4f0996 0x63c0c083d50aa2 0x6042a8807d001e 0x44161d4892e969f) (w 0x1f7448090c11eca 0x1a0c3b9876f1312 0x3a0c7ee8b150b82 0x63c3cd8b4f00fa)) (q (w 0x2148818dff07aa 0x232a881c1810aa2 0x240445689430176 0x1dcc883c9850177) (w 0x2d3c74191030cd6 0x37fc02e808500fa 0x63c0c083d50aa2 0x410487787749d07))) (q (q (w 0x436c6738e05014a 0x63c741847b0a96 0x1a0a877c3d50302 0x44144805101a202) (w 0x1c2c884cf652207 0x179c2f285c1007e 0x43bc2f391011312 0x436c05285e52082)) (q (w 0x339c6538e0507aa 0x152c7ee8437099e 0x604741847b031e 0x1a04731857c814b) (w 0x1a0a775c6811dd6 0x6947314f7f9efe 0x17d401e8f891efe 0x1e6c3b7857d0c8e))))) (q (q (q (q (w 0x294775800f194e 0x3f74702802d099e 0x11ec2a58ce7086e 0x2960c781811d06) (w 0x240449783a91f09 0x2943b58b4e8303 0xde2052c0a50efe 0x3bf401746478466)) (q (w 0x398e1c78b2e969f 0x240a741d0e912b5 0x2d9a775c9310752 0x3b944834b678fb6) (w 0x3dfe15d89009dcb 0x26227c2c1f3050d 0x89c0cb50418302 0x3a9e7538faea1d3))) (q (q (w 0x3a9c2f2879b2045 0x329c2ca81b1001e 0x29a401686711c0a 0x294211843b0872) (w 0x10d45a750ef831e 0x44067a280fb0d06 0x3a9c116820121f9 0x43f60e785e5007e)) (q (w 0x81e1039099125d 0x251c4ca8a8912e9 0x1b7c3974c0f981e 0x3b9449689330a16) (w 0x81c1ff5099924e 0xea460782892132 0x26243ee8f651202 0x43f43b9879b1f6e)))) (q (q (q (w 0x44043388fdd0b82 0x404081876f001e 0xf5432890ef1e8a 0x20044c34207831e) (w 0x303e37b88e712e2 0x42663d089010776 0x2602877c39513b9 0x3d943b99099a132)) (q (w 0x3a9c2f285c11312 0x3c21b802d0362 0x2943358e050ede 0x19a47ee8ce7194e) (w 0x2963cd818f040e 0x3f24103c59306e9 0x63c1ea8ff5086f 0xfc0808378a1fb))) (q (q (w 0x2d846db90fd0466 0x2960c783d5014a 0x2d8648283a91265 0x16542cb84cb1de1) (w 0x44066068fc8a1fb 0x43f2885c18f1fd2 0x17bc0eb510d9dfa 0x40488583d5221a)) (q (w 0x44320ebc18f2162 0x1f1481050b187aa 0x179481150218e1e 0x63c858910aa21f) (w 0x42c4052903aa163 0x2d2c4ef40a583ae 0x75e052818f07aa 0x17c40818d771fa9))))))) (q (q (q (q (q (q (w 0x37cc2c98646a163 0x63c10381d69be7 0x75c6f98fc907aa 0x2961ea818f014a) (w 0xf540c78b09086d 0x63c1ea8b091fea 0x1704333903883af 0x10de3b58f6a840f)) (q (w 0xdcc116803f0bca 0x303465382072202 0x81c2f78fc0840f 0x81e6068e05194e) (w 0x81c6f9d10d1fd1 0x75c052818f07aa 0x240455288ca814b 0x329c6c890a6831f))) (q (q (w 0x9fc7df802e83af 0x293c48242078446 0x38163778d919266 0x3efe27684fb0eb5) (w 0x1e3a7e0c22306e5 0x93c1b94fc99ec6 0x429e01f8fbf2073 0x8da880c27306e5)) (q (w 0x81a853c00d214e 0x81e1b990a704e6 0x429e18783131181 0x44244c449b5936a) (w 0x329c1ea8206a213 0x10740eb859b01f6 0x118c6664207814a 0x20443028565109a)))) (q (q (q (w 0x4bc09c8aef13b6 0xc7c2828af119e2 0x250c4b888e7181e 0x9c44658981130e) (w 0x1f841f189850f42 0xfc2f28f8b1312 0xbc11d825b0446 0x118e00681ad0b82)) (q (w 0x20462e090991ec9 0x24a4426cd391149 0xd5c5688901149e 0x20443ed860b0c26) (w 0x1dcc4c4801f0b82 0x18d439284630866 0x174041910688c7 0x10f4128877305c6))) (q (q (w 0x293c4804811805e 0x4422666c92f181f 0x10cc0d587731c3a 0x118c1b98811005a) (w 0x3400583d50ca2 0x19a43a780fb0b82 0x166c103903b0cd6 0x29420e81d7194e)) (q (w 0x10740eb903c840f 0x42ea231c207014a 0x2a5c77248118446 0x426a6c8c7a51b22) (w 0x2c4c1ff4f658fba 0xfc40882031627 0x40f61558f650bca 0x26242e087731b21))))) (q (q (q (q (w 0x10c434183d5207a 0x40f607d8433005e 0x288c57790ef1891 0x1e343d0852d1aa6) (w 0x2c4a624c9871f6e 0x24047b28c490682 0x1a0c3b982a51312 0x3f0401784b7085e)) (q (w 0x9742e0895507aa 0x3ec81e910f007e 0x36444c44b138846 0x81c2318b130ee6) (w 0x75c2cd8ca70b82 0x407a103c0a5083a 0x10cc340802f053e 0x108c811870f0862))) (q (q (w 0x118e04b8e4e853f 0xfc7e5876f053d 0x81c2f38ca70bde 0x29420e859b01f6) (w 0x356c2189062853f 0x294103829f1627 0x1dcc66642078f36 0x312686c87a0853f)) (q (w 0x356e8698a9721a1 0x3d961fe83352061 0x100a7e0c6810562 0x407e3ed85e5207e) (w 0x3f964c48fe5205d 0x3f066d58fc10cd6 0x36ac7e086771fc9 0x26226d5c5c1203e)))) (q (q (q (w 0x36ac77d85c11892 0x166c0058b8f0242 0x81c20e8ca703ae 0x3d92624c3d5014a) (w 0x17042f2803f054a 0x36ac3ee90c09b57 0x2e4c19682e49b57 0x36ac0d589891ab6)) (q (w 0x48401485c1001a 0x421a5c9c00b171e 0xf546248b930b82 0x81c0eb9057194e) (w 0x2e4e052841d0b36 0x1a02624cf991231 0x1647434d5b8ede 0x7e40fd81d105ca))) (q (q (w 0x356c153828703e6 0x408a0f9c70f01be 0x108c81081f30862 0x8e4090905707aa) (w 0x2c2cd8b8f0052 0xfc00681d7040e 0x3f2c052841d194e 0x2c4c5c985e70bde)) (q (w 0x7ce3cd80a51726 0x96c6ba87510c45 0x81e784861e83f7 0x29420e81f30b29) (w 0x8e670287a083e7 0x40ea1eac76d2081 0x29420e81d70ed2 0x100a3a8c1f30cce)))))) (q (q (q (q (q (w 0x1dac7bd4b138552 0x9cc1ff4b938b82 0x1dac8204d5b86e6 0x38163b48dab8eda) (w 0x7cc3b487511725 0x7ce052841d03ae 0x260a3a8c3451ab5 0x43fc4ba4b938dbe)) (q (w 0x23fc2d888fa9d0f 0x3c267e389329df7 0x37fa103c569040d 0x3aac4af4f658ae2) (w 0x16527bdc9231216 0x296052841d03e6 0x251447c885d124d 0x96a0f9c9111186))) (q (q (w 0x8ac58481ad055e 0x3f061c089249f33 0x40627e3c0971161 0x11244a34fcb8a3a) (w 0x23ea7f2cf930c86 0xba462c8c5037a 0x2e5461d4cb5996a 0x407e38787ba972b)) (q (w 0x1672811cf691999 0x2662817c03f0202 0x32944c85031994a 0x1e8c75990311b52) (w 0x322c0174eb39ee2 0xddc13e82369ee3 0x2f0c759503186ea 0x40f6255803e9d67)))) (q (q (q (w 0x15f2831c4ab001d 0x421e2a685550106 0x1a9284cc3c11625 0x2c9285dc4af0e06) (w 0x1c146a150c19f4e 0x434636d8c249a87 0x379286cc52d157d 0x12043104de58686)) (q (w 0x2c6487450ef8c46 0x15546e7854c9633 0x43fe24885949b9f 0x165407d84a5005d) (w 0x43fc34951078b2e 0x4436386875aa217 0xa1a4e5d0631395 0x27aa831c70f0552))) (q (q (w 0x16c44a04fd59faa 0xd6a887c94d127a 0x44461ff840302e2 0x3baa889d01b0f45) (w 0x1e943d08ee50dca 0x166c3508376a22b 0x22fc18988f4a22f 0x11a425e8510a233)) (q (w 0x6ec669451188ce 0xe1c15e836899a7 0x44763168dfaa237 0xda43d182191b41) (w 0x1fdc43d85109b43 0x447e04285548a23 0x4486470830911f5 0x2bfa891cce30b2d))))) (q (q (q (q (w 0x3682561c4491586 0x44961c38d4b0d5e 0x3a893c62b0c79 0x15bc4dc40a18142) (w 0x16ec2dc8a729373 0x44ae2f48596a253 0x2272896c07d0aa9 0x3a897c325064e)) (q (w 0xb046955131894a 0x155c3b3818b11ce 0x2a443d0826d027a 0x155e4bf86ef150e) (w 0x155a2a1c54305b5 0x19444c08eb31ee6 0x3ace7b487a08aaf 0x25fc7b986ef031d))) (q (q (w 0x2a442258bf0a267 0xb0451185e1150e 0x25546ca852d0f42 0x44d637788cb11ce) (w 0x138c09e838310b1 0x1e845488f4d1b52 0x3dcc37788cb11ce 0x26044bf913305ce)) (q (w 0x155e2ab83e30ca2 0x1a6a899cf732269 0x15bc658513584ce 0x29489bc54d0aaa) (w 0x44cc3cb85970e86 0x1a0432887a10b82 0x5e22abc6ef0aae 0x1e62899c13f0242)))) (q (q (q (w 0x155c4bf51398f9e 0x2fc42988d8c8aaf 0x1e8c271813d1a0a 0x6dc31e863f0f42) (w 0x155e2ab898097e3 0x286c6c6c5b90855 0x261c001804710de 0x14c43b38d2b12aa)) (q (w 0x36a4682813d10c2 0x1e845488f4d036e 0x44ee4aa86ef1ee6 0x1f6c52dc17714b5) (w 0x44ee230913aa27b 0x3da42b38f5b0a99 0x194489d87a10b82 0x232c37785570d02))) (q (q (w 0x305420984988aaf 0x20e41b982190d36 0x138c1cd8d05177e 0x40cc5488f4d1b52) (w 0x15fc465855714ce 0x25fc3778f730ca2 0x16ec6a9878e8933 0x17844df89db0aaf)) (q (w 0x30567188d9c8d37 0x34ac42d82c90779 0x1342af82eb006e 0x308c6ca852d0272) (w 0x3d6e1288e5c9b3b 0x159c2a684311ebd 0x44ee2b3854c9ebf 0x143c89fc1310c09)))))))))) (q (q (q (q (q (q (w 0x9c4ed887b137e 0x126624c8980a283 0x18f40dd844b17e1 0x311a5f8c79f0c7e) (w 0x178434d80230b72 0x10642a1878ea287 0x1fbc0128395033a 0xafc16088752286)) (q (w 0x14b46ca880f0fee 0x1e8c51486fb0bc2 0xc7c342857f17e2 0x351c1de441992aa) (w 0x203c42d8d350fde 0x1d8c1c1813d006e 0x3d522a1c62d0c56 0xdcc11590ef02ea))) (q (q (w 0x246448087db077e 0x44944f3892f0db6 0x2fc618f8ca50f46 0x35fa6a3c3971c5d) (w 0x3be41287e701de 0x29cc00b85b914e1 0x6742ae80ef0ff2 0x98c669864303ce)) (q (w 0x4f462985430376 0x15fc5f8879f0706 0x1d8418f85c108c2 0x351c316862b0ec6) (w 0xe5477740ef8ca2 0x30bc3c785450fde 0x3bc4b88f631c1e 0x1d84315862d1a8e)))) (q (q (q (w 0x255432888e70832 0x36342a440ef930e 0x112c3b3804710de 0x341443085311a56) (w 0x6dc31f863d0376 0x1e2a0cec79f027a 0x16e46608263898a 0x386a20cc9550d36)) (q (w 0x12a426a428f851e 0x5d45a6802f0a87 0x24bc3ed90ef204e 0x170420c823b051e) (w 0x1e8c37d8a290a4a 0x19442308955033a 0x22b42ba8d88833b 0x6741928329125e))) (q (q (w 0x6767b485c10a4a 0x362449783251c59 0x18445681650aea 0x84012842b0a92) (w 0x106443187ef105e 0x1704230880f100a 0xa3e29285f912aa 0x4045a690bb007d)) (q (w 0x24bc48083751bf2 0xed41d583b91232 0x97437d87a30736 0x1784629828e8d37) (w 0x1a6c316862b0ec2 0x9342628eba851f 0x1e3c2a28547137e 0x3d8c2e885d31c1e))))) (q (q (q (q (w 0x1d8434d828f12e2 0x261c0778955033a 0x3da43e78e4481df 0x1a044bf88cb01de) (w 0x39043c740ef8932 0x1b142a1419d8726 0x1a6e4ea800e851f 0x43ba3fcc22b184a)) (q (w 0x322a430c02f02ea 0x14943ed88610d8e 0x16dc1c9878e90c3 0x174c4df89db17e3) (w 0x143c30345d18ba2 0x1b14052828e9983 0x35fe13986a8851f 0x362630288770a1d))) (q (q (w 0x33dc5ee4d8d9016 0x1e941cd8ef29c37 0x157a717cbfd1232 0x1bec2968d9d0c6e) (w 0x38bc3d08a330f4a 0x450231bc525051e 0x180412686fb0982 0x383c3c787a11466)) (q (w 0x18dc4b88f6315e2 0x11843928955130e 0x18de07784990d02 0x12a46cec52109a9) (w 0x18f2720c6c31c5f 0x3bcc5df4ebb89b2 0x3bbe3d28a670736 0x3bba892c6c30f35)))) (q (q (q (w 0x18dc36180a51c82 0x25fc07784990d02 0x18de03b800e81df 0x1fe64f587f913bd) (w 0x8ac3534e418b82 0x1e8c36d87f89ddf 0x13523fcc4990b82 0x1b142548521086a)) (q (w 0x29489d8680a283 0xe6c8a08ef2a287 0x2147cd51458f4a 0x3ec88b4f9ba23e) (w 0xe6c3fc87a4a22f 0x24bc64a89191de6 0xca44b889872282 0x1a044dc88cb115a))) (q (q (w 0x12640779143014a 0x3e8c11d81aa992b 0x24042aa8e1b1f1e 0x24646488b8b0b6a) (w 0x28cc3d2839b1de6 0x450464a8f6915e2 0x261c052897f0d02 0x1264077914312e2)) (q (w 0x16d472585d0992b 0x271c53583ab0bfa 0x25c44c3892f0ff2 0x3bc8a18cd71232) (w 0x232c64a88e7063e 0xe6c7cc89de8bfb 0x17f472086db0f46 0x450c66b89190b82)))))) (q (q (q (w 0x451464a849901de 0x450c64a8cd71232 0x449407784990d02 0x445c48c45fd8932) (w 0x261c7cd88e71a96 0x17f435786c3169a 0x3be340849901de 0xf0424cc3c3007d)) (q (w 0x26fc28781588bfb 0x56601389db10f6 0x32943fcc3ab1829 0x2c24799800e982b) (w 0x386e0808596992b 0x3bc4c24e41807e 0x8ac0d4825a81df 0x350c01f4f33855a))) (q (w 0x445e75b802e9f33 0x450e88b84a90d55 0x165408084af1f31 0x277a7ccc5c10b2e) (w 0x17047cc91458d8e 0x451e02b82e29f33 0x45264888a19124d 0x452e3ed816f1421)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8855247873136459685929),(3,2804229396314603143186),(19,224855228514332),(27,222656339492894),(42,106663500767381),(44,12215083159),(49,65300049500795441116996557988826464278),(69,116560313409685),(80,873798943896707223),(82,129758010237125),(93,7379517376985180348436),(94,14315105791298295660616),(112,999919527491109023),(113,27505866598602031528951835),(119,628948502250169395357303505023),(126,873801142920011931),(134,1270046982970499095),(138,382841706615603229),(152,8523096095),(153,1270064574820999191),(155,3505160629620660584479),(160,534854479060400331533342376072),(172,18611159567476680676047782345984671769),(192,1053968769528283263),(199,6715371508047794724962),(206,562985691710423069),(219,495453140527947811),(228,5963285945831437142467741565132808),(234,9187518980837935972488),(235,129758144454858),(242,954873079078223943),(244,6166129849513340479509106300059656),(246,13624737991),(249,69520614190264056617959496),(253,4888645092606826298940595113328800),(259,75264524651116617264701600),(270,318536200682628471804589182661585963008018),(279,1058459173606678686),(284,8633941017688607088734),(287,1342130966160039973),(291,508967238012370989),(305,68725651382341),(307,1342104577746755623),(309,33852911673072115048087580),(327,8892389117548239126733),(332,1000289404063883448084546781216),(335,127006478950494),(348,123153691803733),(360,468421095658692678),(415,136901613240344),(449,76775939702581303783628841),(450,418867204697006109),(454,3136239257296285614109),(460,22971952030670855738851356),(490,1144051210255122624),(494,9298240005718077505661),(499,572025878663045185),(506,8302034751046783852729),(509,111613651992722),(522,12027736557651680100423),(524,64077754475572253944037420),(531,50583239761987),(534,3099395315892465532956),(539,1144051210657808608),(544,4899495958),(546,69824491937865),(556,113263121064133),(561,252231819259592729),(568,9298194964216057405525),(575,128658296529007),(585,32342123319906909152313362),(587,33854018603831621241389086),(588,927847638929727662),(590,8892389116999288537254),(621,508966138500866127),(629,8560262141533687939208),(631,9445818463007429746864),(642,563003286044123209),(644,572019281593278541),(648,2271887396154256138207128837144584),(664,216059739791394),(665,53881774465043),(669,218259165700130),(670,70125372288515545213763736),(673,8707921669113823994052),(683,8389304349),(685,373837805493084198),(711,4612095892728226332698),(712,1906771832616264286537480967405586),(720,436900847008981065),(735,9445746380113348837400),(744,314474552489445781036144640044),(766,113262651236539),(793,29017208394613598349262876),(795,959373384130699413),(803,1058450378587398298),(822,119309159661721),(836,38387416644891793995292722),(840,90069069184355891866329122),(845,8707921669111273504914),(870,139104396091548),(872,138554573168874),(873,71939757002459145424207920),(894,69825901322319),(901,72846488535439421625344175),(904,1148547663124029610),(909,1144046262788374758),(910,571992890495352857),(927,74962256307231159481712694),(932,8892398120349648748704),(936,77380439803184168775884975),(997,16980582625),(1011,213859441066002),(1012,414377900465627161),(1013,216058464321554),(1014,22971951976621062603735068),(1015,218257487577106),(1016,220456510832658),(1017,222655534088210),(1018,220457182003228),(1019,224855362748446),(1020,314474552046647362073450242092),(1022,3252489),(1023,27203708975719462916685852),(1024,314474553006008669839607316510),(1025,217708402933788),(1026,220457316237342),(1027,222656205258780),(1028,3186967),(1029,213860246470686),(1030,9445602264933326889115),(1031,217708537167902),(1032,8707732500335073534116),(1033,3186987),(1034,8892199942721839112352),(1036,3252501),(1038,1541641414099589639752234892959762),(1039,3219749),(1040,153387106943006),(1042,3186971),(1043,3219739),(1044,155585324793874),(1048,3318049),(1049,3219755),(1050,3252517),(1052,3219787),(1054,3252519),(1056,3219805),(1057,3219821),(1059,17614096474918247351157474233877225490),(1061,167680758104094),(1062,7084234323130579419191),(1066,51682549882911),(1068,23576414949485369715179550),(1070,463906499706937385),(1072,4888650044971741511711927849001153),(1073,3252549),(1074,213310087823369),(1076,3187015),(1077,3252551),(1079,6174711828),(1080,130857655943341),(1086,1058466322244468931),(1089,3187039),(1090,4169256927623446454313),(1091,38084705520614419095470110),(1092,71032472549158379721228440),(1093,102263104725047),(1096,9298240007917838893258),(1097,3136216739298148761625),(1098,68723503636517),(1099,31435871780643096209276966),(1100,31435871780643096209276969),(1101,98964435861563),(1122,7822239234750920949799),(1134,864790092890742843),(1137,981883681323606068),(1236,112161730027669),(1237,136355549855849),(1238,9150449851756030926901),(1239,864791196093849657),(1240,864791195020107833),(1241,8855473099851233566804),(1242,864791195288543289),(1243,986394983572717723),(1244,959377234703327385),(1245,65288746528717261354745992),(1246,7084387493899240202298),(1247,215509513912350),(1248,2877989338365145890834),(1249,31132717844420014532444178),(1250,986402131136774339),(1251,68726725025845),(1252,69826370822199),(1253,1148538315395580050),(1254,140203504918735),(1255,139104127639708),(1256,22972025781609006702493714),(1257,210472778704296257388619669522),(1258,1062978719374139562),(1259,14351949731601798414357),(1260,508965588745117734),(1261,216059135492124),(1262,2878034374362090684444),(1263,1058467972921122988),(1264,842269348995563683),(1265,140202699612334),(1266,23576857711881583510011934),(1267,3800308533151081578537),(1268,279253966913945625),(1269,122060489056403),(1270,120409073901722),(1271,81919790981202),(1272,3800380596242677555223),(1273,140201558532283),(1274,986401580642582683),(1275,130306826412186),(1276,8634112177563251892320),(1277,130305752391836),(1278,927844339186753694),(1279,1076469725167837367),(1280,1085496718316355754),(1281,132507192058014),(1282,1071985917487964323),(1283,562982392772861988),(1284,6912958543),(1285,179775386009630),(1286,468430992672702543),(1287,68725987041340),(1288,9445818439364506886304),(1289,69825498669118),(1290,140200686084250),(1291,118761551667395),(1292,68725651284027),(1293,14227636244),(1294,77380661380311126722076848),(1295,77380144655278989221634208),(1296,8523751503),(1297,8523497551),(1298,932357836096700611),(1299,69826572542014),(1300,8523472958),(1301,9371950397727291392174),(1302,118761551667401),(1303,572015983460925478),(1304,69826572509246),(1305,69825901346895),(1306,8523489359),(1307,69825498570784),(1308,113262516822174),(1309,8523620414),(1310,140200283398298),(1311,986392784549527699),(1312,53332488708122),(1313,508960090515644448),(1314,562984042241630234),(1315,7121298997547902509216),(1316,77380144655278989020307616),(1317,495453140528414793),(1318,544997684500291657),(1319,69825297129527),(1320,69825498456119),(1321,69826370871351),(1322,69825498406967),(1323,53332488708128),(1324,72241877839983394625495176),(1325,77380144799411770624581785),(1326,68010047216050380687458440),(1327,77380661380308926490812592),(1328,2693476858882863341588),(1329,2693463348083981230100),(1330,9445746397715736567965),(1331,16980517057),(1332,14228742341),(1333,68725651284021),(1334,56631157735497),(1335,1153027619291398207),(1336,50583239565337),(1337,213310356422684),(1338,544971292999589924),(1339,46733808017433),(1340,265743167897444377),(1341,817073675336435017756311044138),(1342,252231819058266137),(1343,45084674809881),(1344,30830043577578349324943378),(1345,2398342472750273544217),(1346,213860581916690),(1347,572015983528304678),(1348,4169450606599229481008),(1349,4169459615997977436233),(1350,68725986992148),(1351,8523726945),(1352,572015983528304710),(1353,140204713058540),(1354,16040058974),(1355,69826572542046),(1356,6174711876),(1357,4169459615997977174057),(1358,51682549882905),(1359,436900847075991577),(1360,279805884750127966435708051464),(1361,508960090515800137),(1362,4058752127208773836841),(1363,7969930299079226622021),(1364,74961259993875254596665493),(1365,117110136406163),(1366,544968543952085028),(1367,495454789863006281),(1368,508965588745117766),(1369,76775645045663053291151562),(1370,69826572509278),(1371,1148547663123931338),(1372,68725651234869),(1373,51683153862681),(1374,68727060914268),(1375,56630352355350),(1376,31132717844423863964196914),(1377,4058752127207096180791),(1378,69826370871355),(1379,56631157809225),(1380,16040583295),(1381,7121298993149453271193),(1382,69826572173359),(1383,4169450606598088564777),(1384,65288783480752204265234568),(1385,270248416993779748),(1386,23576045938027306682605586),(1387,128656686538949),(1388,1148531167630712990),(1389,102266796671027),(1390,77380661380308926557708457),(1391,441402796966109239),(1392,2398342472750273544230),(1393,292766415130648614),(1394,1067476271016558792),(1395,8633941019887496151101),(1396,51682550095951),(1397,4685909893919564898329),(1398,8523333663),(1399,8523276319),(1400,68725987065885),(1401,56631157661718),(1402,131957302050973),(1403,864793395251372126),(1404,864791192536989755),(1405,855785096552431639),(1406,72846562326919315621159088),(1407,495453140528209942),(1408,119860995194963),(1409,557140121141952939102823506070),(1410,123156108107928),(1411,71637414930178279128506504),(1412,129205368479907),(1413,69826371133531),(1414,69826169856094),(1415,8302034751047589240992),(1416,495453140528062499),(1417,9445818439365110915232),(1418,1008928922883293336),(1419,68726725288027),(1420,855786745148768419),(1421,60755311598650549368701076),(1422,12080996517),(1423,70126220681077910527270934),(1424,1153058407294771353),(1425,51680737910809),(1426,129205368479919),(1427,8523206504556082290853),(1428,9445818464106941358256),(1429,633898146602654643770208157857),(1430,1008926177526521949),(1431,68727060914236),(1432,8523571270),(1433,873802793865199775),(1434,3431364644477501587485),(1435,4611938249146934468633),(1436,69825498431519),(1437,69825498374175),(1438,499930348655099951),(1439,1013423178809458849),(1440,68725651185693),(1441,68725986730013),(1442,97926828689898649003040776),(1443,4021660454836207239213),(1444,1067481766225600674),(1445,129205368479917),(1446,132507057873052),(1447,918838790138912924),(1448,132507192090782),(1449,14966808735),(1450,1067482319001313434),(1451,77379554418017075342016686),(1452,65289410679062857581273236),(1453,34088551882777),(1454,9408897943914786971846),(1455,70125667467947571359850649),(1456,8633941017688607113279),(1457,9445818460807802511536),(1458,1071986469458632911),(1459,614091105568215146606508966081),(1460,1035927981531652261),(1461,4706088536082561923127191480361096),(1462,4706088540918339015584700628803736),(1463,65289410679062857581273238),(1464,8633891473697612832933),(1465,136902151151780),(1466,76171182144862936817508547),(1467,1071986469458288813),(1468,8855509141296394911912),(1469,981884784526180375),(1470,123159933067357),(1471,131957099831405),(1472,136347026006057),(1473,65289853509024612403929224),(1474,65289853509026811628535944),(1475,139653010940079),(1476,9372026984762097533151),(1477,69825297080375),(1478,126458804101314),(1479,1004404981955256466),(1480,4169450608248899780682),(1481,131949919068267),(1482,9371810782839703068731),(1483,122607761555607),(1484,122609439637699),(1485,1058468521871622306),(1486,1085498367852232860),(1487,8892402629444485013660),(1488,131403384914083),(1489,4464440855001540362265),(1490,819747501359702073),(1491,51681744576537),(1492,117110337872029),(1493,72846562344929316084162736),(1494,2398346977999168356378),(1495,129207717552335),(1496,4611978784842518552624),(1497,8560293671679284551816),(1498,8781713157803979694253),(1499,279255616248537126),(1500,139653010899039),(1501,100064081723451),(1502,819754099503210553),(1503,105565599555647),(1504,1008898684031033397),(1505,864790095776915513),(1506,32039412254177979615526942),(1507,136901614280841),(1508,23576414872910430543740949),(1509,15034171487),(1510,2292152473993411371787285275279383),(1511,22971951954095916701679640),(1512,2039862),(1513,477902285929710938192144564304),(1514,481941790480883765),(1515,2089062),(1516,152287461081116),(1517,828761848849703060),(1518,38386272807148185243189276),(1519,4685981958660092715049),(1520,2039910),(1521,58830784970802),(1522,571989592027619350),(1523,9445854489604351598745),(1524,4169256928722958065705),(1525,69826572148783),(1526,9445746397715736567961),(1527,1153027620231053345),(1528,68725986828317),(1529,53882177216562),(1530,58829979541554),(1531,270246767524782099),(1532,109962438058089),(1533,200665972703260),(1534,69825297129531),(1535,2097276),(1536,213860716535842),(1537,9408924974309382127772),(1538,544967994061987881),(1539,1769967986112372780),(1540,8855473106448706035808),(1541,31133492661720353645772818),(1542,128657827389637),(1543,100064081723457),(1544,1315105519970877477),(1545,3837283095438514528281),(1546,2576175530366135190105703913529388),(1547,31434764786843090300485657),(1548,1787953244006555682),(1549,35737819324447),(1550,4169256928723025199151),(1551,3578961118364319547423),(1552,3578961116714783645727),(1553,6308929558),(1554,1071986469458256035),(1555,136897720999995),(1556,131957099847791),(1557,8855473088856519991360),(1558,69825498677327),(1559,50583239565331),(1560,45084607799346),(1561,164382223220766),(1562,31435871780643095672332324),(1563,8191340691134322532402),(1564,83419239239165634297397269),(1565,9371810782839703584831),(1566,113262651236535),(1567,102266125508775),(1568,1967604204936641326886743726850066),(1569,572025879736836155),(1570,8634085102639039438944),(1571,1866192156918382974767007470419986),(1572,105565599031351),(1573,8855473082259450224692),(1574,1008875041712463925),(1575,98531217803721369717325846),(1576,252231819058339862),(1577,8523669583),(1578,7449755727),(1579,4612194985665399988265),(1580,155585995964444),(1581,1080956278068961333),(1582,92367097372725),(1583,6308454419),(1584,1541626556098776884667132072394770),(1585,10256813081834014621720),(1586,4132561623149539852316),(1587,71032657030107717078442184),(1588,16980517089),(1589,1342132618984276011),(1590,21104029974469335514477812982061695000),(1591,2804103279580172009500),(1592,6308405267),(1593,9445746381771073061017),(1594,29017651170518961221894172),(1595,1765463286167887918),(1596,3136216737648679919641),(1597,1765464386619039790),(1598,283757564930498568),(1599,2693476858882863341590),(1600,23576414872910430543773720),(1601,563003285842649141),(1602,1499238),(1603,69826572574774),(1604,981853444753547317),(1605,77380144857966262831554733),(1606,4612122903329330618393),(1607,1008921229322182856),(1608,38388006895683750760767516),(1609,986394981894971547),(1610,71939794188739548510904466),(1611,38387859384773308255117337),(1612,1765480878152605755),(1613,562984042241605677),(1614,37056611910404247012571990770710708360),(1615,130857723322411),(1616,252230718942634004),(1617,1085491219281576092),(1618,4686035980413936533557),(1619,14698496159),(1620,16980467868),(1621,423388948615307290),(1622,623996741687014832859635843196),(1623,986394981894955163),(1624,98966449619093),(1625,54432134479939),(1626,77380144704820234792730780),(1627,1058466322579734674),(1628,53332622811168),(1629,2576106208444534757723646439161880),(1630,1053954476615459010),(1631,6693457640906494178224127781388314),(1632,831929559901807478700528697376),(1633,3579091738697908314141),(1634,131407411994782),(1635,4685738737890257944601),(1636,508960090515644445),(1637,4612231016109069262903),(1638,105565331120222),(1639,69826371084367),(1640,6308929606),(1641,31435871623017108714364936),(1642,6308798531),(1643,1144037462735388731),(1644,6308831299),(1645,50583642480708),(1646,4169459613798484254789),(1647,53332488618015),(1648,468430991464669252),(1649,959374484850303128),(1650,77380144857966264442167465),(1651,13624737989),(1652,118761551651016),(1653,4095645589514247020552),(1654,68727060570157),(1655,68727060521005),(1656,14315236404484656144428),(1657,4612194982365254492201),(1658,68725651234845),(1659,68725986779165),(1660,68727060832333),(1661,1747465382480584763),(1662,495453140528382022),(1663,495453140528382025),(1664,140754468872348),(1665,7969952739552263577650),(1666,1765463285496799278),(1667,106115020128409),(1668,37782068075192860230959129),(1669,28714792440736857998065692),(1670,77379554463061318086918296),(1671,445889352217042980),(1672,37782916792067182656290881),(1673,117570913942362951726284822),(1674,4611978783192714027033),(1675,4464621033074113126441),(1676,1067481767097942170),(1677,9372026982010365329502),(1678,130304678666394),(1679,436892599262306329),(1680,9445818456959042003104),(1681,126457663250629),(1682,72846340934460285912662152),(1683,382851052867067929),(1684,120410080764061),(1685,3800349060048760324114),(1686,75264524574546076341141640),(1687,463915846495297561),(1688,138554371817629),(1689,117110337872025),(1690,982955524685154573384702828578),(1691,1144028117624897718),(1692,51682751209497),(1693,62129588461641),(1694,4685981960860727042096),(1695,34155991619645370628620324),(1696,57732997009081030029770888),(1697,1085497268340482223),(1698,571987942693027887),(1699,68725181423645),(1700,869295345141883030),(1701,68726724976693),(1702,16980385985),(1703,508960090381574217),(1704,69826572460111),(1705,5704753181),(1706,5704917069),(1707,69826572312638),(1708,69825498406943),(1709,9445602264933528436911),(1710,138550948823148),(1711,68726725189709),(1712,6899505672515987587135),(1713,6899654294052537065554),(1714,4706090994732827617749172052443158),(1715,68727060471853),(1716,698225990808482368784529850389),(1717,571987942693027871),(1718,12396784027467489312840),(1719,1751970081485447198),(1720,9187564034978299257016),(1721,70729207945965710945304730),(1722,9482711949501621682340),(1723,1148547110146531482),(1724,9372022455321329320094),(1725,4058752127208774164559),(1726,1058450378587496602),(1727,8781713157803979710639),(1728,140200283332778),(1729,68725584338964),(1730,68725584339004),(1731,831929559901820997195992203296),(1732,960675323987496034489292357664),(1733,270246767524896803),(1734,2271870064389243246587864055808030),(1735,1062978719642771663),(1736,76775645036632211314434142),(1737,218259971137554),(1738,6577365042),(1739,68725986992196),(1740,6510305302),(1741,8523571262),(1742,8892393605753562800324),(1743,213307940339721),(1744,71335293898969006360453170),(1745,77380144857966264442429647),(1746,8523571222),(1747,8892402629997261094961),(1748,69826169856062),(1749,139654688751808),(1750,68725584175133),(1751,6510305350),(1752,56631359135817),(1753,69826572542043),(1754,10403119255),(1755,1062978720179380399),(1756,1121528812863496361),(1757,9187564039926101582008),(1758,252231817850200084),(1759,7121298996997744017558),(1760,5503574038),(1761,69825498677328),(1762,69826370871327),(1763,9445602264932790018197),(1764,102266259726501),(1765,981897982089142466),(1766,304928894237698004548296326711805285138568),(1767,7859218306689590853778),(1768,8523726939),(1769,130305551278274),(1770,34155032438498081972142108),(1771,8855491124149307170868),(1772,436900846606229533),(1773,4132561623149070090268),(1774,1787975785739903027),(1775,1040442028197167250),(1776,8892344072204908503200),(1777,623979815102181679475158564902),(1778,918840439003775129),(1779,37782510959185164251922488),(1780,9445818456959444754633),(1781,14315236413280614834220),(1782,69826572066863),(1783,8744598960287524405411),(1784,98532140231007493773918274),(1785,999919527021494459),(1786,6863008519275973943350),(1787,106115154485396),(1788,869297544702107805),(1789,23576045938032805247467550),(1790,70126184012814281074090120),(1791,118761551470745),(1792,7010605021207184343207),(1793,4706088535477877643381044008992904),(1794,16712024256),(1795,563012083009724501),(1796,56631157760073),(1797,74961665934850261261656211),(1798,38387416644909388329082962),(1799,68726725288021),(1800,120409073991827),(1801,17114833121),(1802,490928097672495149),(1803,129207516225731),(1804,72845197051658138817970329),(1805,122060489056415),(1806,7822288781497741836434),(1807,68726725025851),(1808,69825901084719),(1809,3136216739298148646937),(1810,69826572116015),(1811,130857655181387),(1812,4612194985665400152109),(1813,562996688169050185),(1814,562985691307679776),(1815,72846488553450521398681796),(1816,68725181521949),(1817,51682549948447),(1818,69825297268767),(1819,837759151493054619),(1820,4686035994707789045816),(1821,29017651170518961221894165),(1822,572013783632461897),(1823,69825901322313),(1824,999919527625449646),(1825,572019282062999599),(1826,140754468872427),(1827,94569275646117),(1828,59929893904416),(1829,490928097269751840),(1830,116561924382917),(1831,252231819259592726),(1832,17114833089),(1833,117571836423681274919763993),(1834,7859218298442515480729),(1835,117110136406169),(1836,1071986469458370723),(1837,117111478493332),(1838,94569476980901),(1839,9187564043775398912153),(1840,3837197517698202148902),(1841,563012083009462325),(1842,69825901371471),(1843,3136216738748392947737),(1844,28714976930695593230434332),(1845,878304192523108507),(1846,54432000286740),(1847,810737553594581141),(1848,69826572542049),(1849,572025878663094352),(1850,12349513749),(1851,571989592027619366),(1852,2039934),(1853,70125113957525223174865049),(1854,574473699432992604957456220296),(1855,140204713017567),(1856,131956429430987),(1857,9298240000219713241181),(1858,1148549312391266462),(1859,8634085149369223168093),(1860,128105252724884),(1861,126457663283399),(1862,1135039063197696180),(1863,9445854494552758141129),(1864,2576143350272859847990536810676254),(1865,123710025195694),(1866,586854611093760847591421329563),(1867,1004412131129745566),(1868,70126220762172394527023240),(1869,5192893617573520432040601749684385),(1870,864788446912536744),(1871,873787398823288983),(1872,123159329726664),(1873,101716705083529),(1874,114905475432540),(1875,8523323606392395554974),(1876,53881573171255),(1877,53881774497847),(1878,140201558548671),(1879,77380144848943669944123561),(1880,72846562344937564031951017),(1881,15033426030),(1882,75264524673640661775818925),(1883,120409073991837),(1884,14698406047),(1885,4058752127208774049871),(1886,68726725238869),(1887,8855491096657825472564),(1888,864779649745617045),(1889,8670983144969795371167),(1890,7637866384454172639403),(1891,3800470672084522426409),(1892,16980582593),(1893,860289794953273506),(1894,299612622224906452039222353970),(1895,299612622224906452039021027378),(1896,1148547663123792063),(1897,8707921659766498492578),(1898,572017632124346423),(1899,1013427027838517396),(1900,999919526887129244),(1901,1139541563380416668),(1902,106115020071065),(1903,1067454278904684692),(1904,8486511180289757937703),(1905,255037713571792705749449490454),(1906,9372026958920352137279),(1907,130304276013204),(1908,292766964684890131),(1909,8486367065098930667583),(1910,1085494517682479270),(1911,1071986469458370733),(1912,986400481130938523),(1913,1058466322647072955),(1914,32946032777861764011687964),(1915,126455112474729),(1916,117111478493331),(1917,8265096208206829166646),(1918,104466155413667),(1919,569500778867573644611941629976),(1920,38387527320874626991898654),(1921,74961259993873605262114980),(1922,17114833137),(1923,8043640706481939251346),(1924,8855491124150650011712),(1925,140203907735710),(1926,69826572410959),(1927,101167217844387),(1928,8633941001195530043449),(1929,864791194214801465),(1930,5704826902),(1931,130304880107693),(1932,119860995276870),(1933,72846562344937562890952873),(1934,72846488553457668425375913),(1935,6789217065226944659604),(1936,123709353566356),(1937,1080961229026295973),(1938,71335294313373298058428578),(1939,9408924972110560370878),(1940,161083554103324),(1941,633898146676441610717519790248),(1942,9445818463005819003055),(1943,106115422937242),(1944,113262516986039),(1945,72846488553432927601795241),(1946,58337459986447837458366600),(1947,1157548814259364036),(1948,14351828114618972332050),(1949,8855446054064213532768),(1950,70125519893996081396629640),(1951,8560212598639050645640),(1952,8892402629445357707420),(1953,7859195713916340969522),(1954,128657558904986),(1955,72846303896839356083912840),(1956,77378373727311667630825632),(1957,77378373727311667563667616),(1958,3948071662766516461609),(1959,1765453939111059511),(1960,9298194960917522522197),(1961,8892402629446632693930),(1962,8892402629446632571036),(1963,32946106618881253572853788),(1964,32946217245302501107204124),(1965,11476992165),(1966,29017651170518961557438492),(1967,68010157986604410161553589),(1968,76171477301774766407581816),(1969,123159530414173),(1970,136903493329049),(1971,7822234731705143623826),(1972,15033426015),(1973,1144046262452797664),(1974,1058467972921016478),(1975,17047478463),(1976,633898146676459625116834734236),(1977,15705358435),(1978,1144046261780742239),(1979,1035951068121186399),(1980,1144052858850607199),(1981,9298113878537412771938),(1982,136901345747107),(1983,12214247475),(1984,1053968770064703592),(1985,9408924968811824349392),(1986,589329885639389040764133908645),(1987,123159530414188),(1988,117110941851801),(1989,17047478334),(1990,116560715472954),(1991,106115154485412),(1992,131955623329875),(1993,495454789863006246),(1994,77077507286426321207722147),(1995,8855491124150649913396),(1996,1085496717510926431),(1997,1049455824656048285),(1998,815245002385178787),(1999,72846562344933714600403120),(2000,102265185853589),(2001,64382827035356422594650261),(2002,986407079945781434),(2003,129758144225455),(2004,9372026979813891760190),(2005,128651384119358),(2006,1135039063198007508),(2007,7600900822769125843102),(2008,860290344910356643),(2009,292768064599400474),(2010,34156139382775537094631465),(2011,138554573144173),(2012,105564391481393),(2013,76171182126845788655943801),(2014,105565196886077),(2015,9445818463006825767088),(2016,9371783728252764823613),(2017,131957099831356),(2018,481941790682210359),(2019,1053925882802397207),(2020,123159530414140),(2021,72846562295390820097409222),(2022,99517144965268),(2023,131957100691656),(2024,1144042963649233000),(2025,106115020169364),(2026,986391134409572499),(2027,8633941019887630368831),(2028,959373385405841557),(2029,972894630520987810),(2030,122060489162949),(2031,815237854552834195),(2032,100067638714425),(2033,9371765743541136859193),(2034,8633977006901663948838),(2035,8855473085557985108026),(2036,999919527021469858),(2037,100065759666233),(2038,873787398487720084),(2039,70428120333326306072019102),(2040,1148547112294006942),(2041,105561505628219),(2042,999919526820143266),(2043,1058467972921122978),(2044,105565599539292),(2045,824258248618221716),(2046,69521499669963305946579012),(2047,9298240005718480060540),(2048,837753097467387927),(2049,8633913964753821859898),(2050,824258248953856148),(2051,7822243745501468131474),(2052,8855491096657825333307),(2053,4464575970687882510377),(2054,8855491097757337100342),(2055,5152326321881675633140641840980141),(2056,131407344656581),(2057,71939277558298949392384158),(2058,105565196886108),(2059,1062954527165358244),(2060,71939388288306286689861830),(2061,1080992568865448047),(2062,105565600006207),(2063,9445881516150320775343),(2064,9408924974858399916207),(2065,123158188703871),(2066,1080992568865448030),(2067,9445782428162425692357),(2068,100064081854523),(2069,8634125687269736620218),(2070,101167217877161),(2071,8191340770308690239662),(2072,1053945128685944986),(2073,128658296528990),(2074,105565599555678),(2075,17046552670),(2076,104466155446445),(2077,139653682086111),(2078,986399931912011934),(2079,1085480772847411358),(2080,1144042963649167542),(2081,1144019870952112222),(2082,122608030015637),(2083,129758144315567),(2084,7859231816388424515733),(2085,837769047500374171),(2086,8781713157803442806930),(2087,279255616181313561),(2088,9408902456310372868254),(2089,864793395117137981),(2090,589330793994154389098380648603),(2091,120410080755861),(2092,71939794188731302441877650),(2093,8892344072204908503199),(2094,8781713157804248031390),(2095,4611951759945816686618),(2096,6715425559486774337590),(2097,77077913200375331323986086),(2098,8264952061681531093051),(2099,8855301948775836131449),(2100,9298239982625782939769),(2101,9298276037811483656374),(2102,71939794188732401953521810),(2103,1071986469458272429),(2104,1148547663123570861),(2105,8855274923875711713372),(2106,779216205366214819),(2107,42373929596208669996758931103462703259),(2108,6715425557287683899412),(2109,594266231623147861246057267220),(2110,71031550027285117208395922),(2111,8486340043501166444638),(2112,8855473085561676226654),(2113,102266796236910),(2114,102263104979009),(2115,9150593983987880329397),(2116,139650460467310),(2117,819738703185780789),(2118,74960485185585962558881940),(2119,12214296627),(2120,7822284278442500808763),(2121,31132459540458438559776791),(2122,8855301946572114747451),(2123,77380661348776582005170366),(2124,9445818439364909588640),(2125,77379517465980482560008347),(2126,74961887183174310477234296),(2127,99516809453715),(2128,569520125296690692432769613878),(2129,463924642588319785),(2130,9445881516151193452734),(2131,864783495552507959),(2132,5172598827662191161713734290989203),(2133,737844302162181460226912567322),(2134,8486186877131155980343),(2135,5719862355572906663225815044677650),(2136,9408897946114548261011),(2137,76775645059171102991540426),(2138,1947341606001797778069618027831340),(2139,100617462030500),(2140,1008908579635978298),(2141,1085497268340744399),(2142,8707921654817957978276),(2143,118761551274137),(2144,129758144192687),(2145,77380144862468214332571808),(2146,4888645093211584370189178985005215),(2147,139652204838995),(2148,120410080534679),(2149,7084387463658375430199),(2150,8486367067297953923135),(2151,9298167936026860560442),(2152,1062978716286869615),(2153,8855274923878597517424),(2154,12148047893),(2155,106115020169380),(2156,56630553681942),(2157,123709353795737),(2158,7379562422875380580415),(2159,633898146491870578942523408544),(2160,8855473088856519852091),(2161,623994323983120700674055553116),(2162,864793395117138012),(2163,9187433411345168695442),(2164,842268249215500451),(2165,8486367065097252626491),(2166,864791195288395835),(2167,9445782428162425692320),(2168,1080962877890748475),(2169,8707921675710759395486),(2170,113811936993429),(2171,1053962722549907605),(2172,71938687181409501863788702),(2173,1013430326239125663),(2174,999919527021469868),(2175,14899961931),(2176,104466155446447),(2177,105565331120191),(2178,105561639608375),(2179,999919526887252140),(2180,139650863120478),(2181,8191340717525823217762),(2182,77380661380311125581226160),(2183,9298167936027800084552),(2184,5192910935131994556054813644488861),(2185,1080992568865447998),(2186,76775645018617812804952158),(2187,986400481130938538),(2188,6863008542919232012345),(2189,562984042241630250),(2190,255045571884759093871313739806),(2191,117111143178397),(2192,7822239241349198676025),(2193,8191340774156578226328),(2194,16980517099),(2195,495453140528185411),(2196,1747465381138309164),(2197,123709756268698),(2198,117111143178387),(2199,756688308402659385),(2200,986401031960412306),(2201,105563922063512),(2202,737845512822170671365331714087),(2203,959377234703319195),(2204,139104396083425),(2205,123709353959620),(2206,8892344075503443386521),(2207,572010485298888735),(2208,8892389109851255054537),(2209,8707921669112414437546),(2210,8892398125847206912187),(2211,99516809437331),(2212,7379562422875246526536),(2213,8892344059559182409887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x453648d8a191261 0x453e1a68177080d 0x3fc01f8b5120dd 0x3db2837c597175e) (w 0x42f60d4914b217a 0x385c8628fa11dad 0x2392862c02d0b2e 0x3a8a8c9171572)) (q (w 0x24bc8378ac521a2 0x41be48c8e17217a 0x352c6a385b918c9 0x255483788e71572) (w 0x8ec3428725218a 0x3bc4c38f691232 0x2842837cf990b82 0x1c1482e50bd8fb6))) (q (q (w 0x6947b350c5807e 0x3c960068f24a1a3 0x3c862d0bb2189 0xbc07a80f922a7) (w 0x17042cb85950952 0x3e667cc906f1e4a 0x41be31181210b2d 0xae64c389550572)) (q (w 0x48c8aacce70aa9 0xae42cb859522af 0x1abc3a18745169a 0x170407786771f32) (w 0x3d9e0d48f668573 0x3e6647583871239 0x99c35c82410f19 0x29ec0c481c50766)))) (q (q (q (w 0x203c4198839107a 0x138c6828443027a 0x2a1c5488da904da 0x11fc4a18981130e) (w 0x15fc15c8f7312fe 0x3bc33b81e10ca2 0xae604482e484cf 0xffa419c6c71e65)) (q (w 0xa3a41ec3410fb6 0xac441e428f8a46 0x20f6156883c9523 0x31d401b81190531) (w 0x255214cca6b075a 0x25fc4a18f339c12 0x99c077867722b3 0xa661c78298a2b7))) (q (q (w 0x2946738d291699 0x3bc33b908722bb 0xc6c14c515fa2b6 0x4e45794299925a) (w 0xa64678880b22c3 0xff406585548533 0xac42a6857d069a 0xcbc47351638cee)) (q (w 0x2c405a82ff05ae 0x27c40c18c631202 0x19043f788230366 0x1d9429c8805101e) (w 0xe6c09c85110ec2 0x28cc5368cd90df6 0x2bcc0468cfd0f4a 0x250c4bf85f90892))))) (q (q (q (q (w 0xc6c5a389c6816b 0x24bc14c8765071e 0x457c473916314da 0x14fc0f0857f22ba) (w 0x1e8437d85051466 0x25c43d2839b12fe 0x250c392915b016a 0x99c32880ef0cee)) (q (w 0x4cc82f4299930e 0x29b457988e70eca 0x1abc12180a5210e 0x2f7441383890f1a) (w 0x141414c89191932 0x25c457887a51466 0x25fc4a18987016a 0x19dc39286510afe))) (q (q (w 0x2d68ad826701de 0x3c5a684b11a51 0x261214ccb09192a 0x99c81940b5816a) (w 0x17344a040b5816a 0x208e06f8fb284cf 0x3e0205ad1250169 0x2d407786770ca2)) (q (w 0xd040d4820c816b 0x2d1e004808881df 0x5e264ac3c10805 0x43bc30e813f0aea) (w 0x3bc0174c998a4a 0x42f48a58a3902ea 0x34a6158828f1522 0x3a6a39bc73709f9)))) (q (q (q (w 0x135274dc2a90e0a 0xdd239bc4a10e6e 0x17f41ba515b84fa 0x457e139875aa2bb) (w 0x3b28b1cb4d2189 0x6141b4836d0742 0x33028b2c0010592 0x276c405887902b6)) (q (w 0x1d0c3cd4cc194e6 0x64c8a151678f2e 0x15bc6ff51438356 0x101c0b886cca2d3) (w 0x3aea3ccc7d10f32 0x276c43c850f09ba 0x5842da85b70c0a 0x323c354450f953e))) (q (q (w 0xefc17f46a98eb6 0x2d44c44c8f866a 0x3aee28f861c816b 0x6948b5d1071fe9) (w 0xeac20c516d8352 0x288c71487a10f46 0x24bc37289550a5a 0x2d43288983130e)) (q (w 0x45c609282dea2df 0x44ea8b7d16f12fd 0x2ad44c15173a04e 0x45bc8b985c112fe) (w 0x45be05a87df0cf6 0x17428b9c5b50f15 0x38a43d183ab19f2 0x1e843728971130e)))))) (q (q (q (q (q (w 0x260c4bf892f0dca 0x33e605a865122de 0x44ea714c233032d 0xa24077516f886a) (w 0x13fc28f8733005e 0x6406e848700fe 0x45d62ba834102ee 0x39a279ac1cb1e69)) (q (w 0x1e8c1228ded097e 0x39a608f87310e5e 0x45d41cd81f707f9 0x3c54211843f0f46) (w 0x14b402e808d0a92 0x644aa80dd01b6 0x194486d81770aea 0x18402941f78682))) (q (q (w 0x3c5469580df058e 0x25c5888e2506ea 0x1e8c1cd89012106 0xae2029c52d0dca) (w 0xd046fc916d13d6 0x2fac677841880c3 0x255402980611232 0x22b42f085df0b82)) (q (w 0x14e4bf8983130e 0x420c7d184311fb1 0x3d7c8b7913b0aa2 0x1e8c1cd80530ace) (w 0x260c372865103ee 0x19f433d8cf912fe 0x13fc3994053816a 0x170420c8ded0c3e)))) (q (q (q (w 0x1864738d670bbe 0x7de01782ab07f9 0x374030916f0102 0xd342ba801902ee) (w 0x44ea030c7a30736 0x18206ec61f08f2 0x1864c386e50ca2 0x1ccc4ed88791ad9)) (q (w 0x351c5388ded0b72 0x359c2ef89550832 0x1e2c734878c8573 0x32c42a780a50d5e) (w 0x22b415c85670b2e 0x170402988e700c2 0x1b942fc84610ca2 0x33e44c3897f1306))) (q (q (w 0x1e8405a867d0cf6 0x2d44c1897f0dca 0x1863728eb280a7 0x14c15cc98312fe) (w 0x21c44ef4053816a 0x14e02989888833 0x273a23cc39b06e5 0x1e6c43ccfcd00fe)) (q (w 0x1fc0b98b5894e3 0x117a67cc575068e 0x445a6b6c4a1094a 0x415a5aac0fb16aa) (w 0x36826fcc079196e 0x36861d1837b057a 0x1532734c1cd0419 0x8ac7084eb38ade))))) (q (q (q (q (w 0x3d7e6588f449c23 0x45b618783a71581 0x1b2c4ef85c10f41 0x1b9456289190f36) (w 0x24ba8bac97f1306 0x16528bad1751a9a 0xe6c5df837313f6 0x3ec5868da90b82)) (q (w 0xe6c5df83750f36 0x45d44c08d4d1b52 0x2d402982b912fe 0x2d682b855480a7) (w 0x1a6a15cc12d02c9 0x26fa34dc22b1c22 0x1ca6374872919be 0x262266fc0811cb5))) (q (q (w 0xdc41ed405380a6 0x12c48bac59720aa 0x1eec7688fa70d4e 0x1c042f391778ee2) (w 0x41bc5a651798f86 0x82c694517b8e8a 0x21846e4868105ba 0x3e9c3539179078a)) (q (w 0xa3c3dd917b2176 0x14c38085e70f86 0x218603a800e8417 0x1a6a694d1491299) (w 0x1a04717802f184a 0x20cc05280530e02 0x32da34dc0531806 0xf6435282331faa)))) (q (q (q (w 0x3ec77991171aee 0x1c0434d802b0052 0x3d8c7fc469b80a6 0x1ee43b89174996f) (w 0xfc2f88596a2eb 0x12c4007914722f3 0x1a948388251228f 0xbc61290bb0d4e)) (q (w 0x1c0405286811c5e 0x41c48a3517b80a6 0x30940d490bb0d4a 0x45ec8a3cc030e02) (w 0x3fe4656517d80a6 0x3fec656ccad1ec6 0x1a6c1058f0500fe 0x14c38086a71cba))) (q (q (w 0x42327fdd17d0052 0x14c00780790ee2 0x17c482a8596a2ff 0x3fec8bf9181a18a) (w 0x45f40148f250056 0x3fee02987010d36 0x308c2b281e512ad 0x165c02d85c1011a)) (q (w 0x3c03c8caf001e 0x3c947fd86772302 0x1a6c8be802b0052 0x2ada0f2c0530e02) (w 0x1a6e1e28ef30952 0x3c940d5909f001d 0x7948bd869b0052 0x17c43dd469b80a6))))))) (q (q (q (q (q (q (w 0x149a84fc3cf1ff7 0x1d6c8a3802b139a 0x431434d86770562 0x1c040f287c5213e) (w 0xd720f2c20b00a6 0x397416e82e300fe 0x2d3407d9117147a 0x32b234dc6c50d8e)) (q (w 0x1ee487c4a3d8ee2 0x28f2656c5970be2 0x3c1410581e50d36 0x1ee44ef420b80a6) (w 0x1fc7e6469b9de6 0x25348879148a1f3 0x37e66fc8e88a21f 0x48c0fc86a11959))) (q (q (w 0x69417182dd20ae 0x37e4006845b16ba 0x1d1c10586770d36 0x1b143638b4d0e8a) (w 0x82e029870103ca 0x48c6e387b90b2d 0xf34831469b85c6 0x397435684af007e)) (q (w 0x1c0484f869b1c8e 0xd048b88a108d37 0x2d34363820b0d36 0x14c0f287430e8e) (w 0x1a9c1288f0283cb 0x14c0f287010ee2 0x1a6e7cd802e8417 0x5ec28d8ad90805)))) (q (q (q (w 0x1f1484f82af1916 0x26e434d80290416 0x1c0434091412276 0x82e05281e500a6) (w 0x1a9417184b11fb1 0xbc38081a9184a 0x2d760168c028d37 0x82c88f80530d36)) (q (w 0x15f2105c1e5014a 0x1a042ca85e721f2 0x447c7cd855119ce 0x7941058b4d010a) (w 0x1c0477741e580a6 0x165c82a803e8417 0x1c043d690bb1c2e 0x6b40168d75044a))) (q (q (w 0x1a6e0298701184a 0x12c48ba8ffb007d 0x2adc85d86a720e2 0x1a6c55bc701005a) (w 0x350c8bc469b80a6 0x14c60180fb2176 0x41ba656c1e50d36 0x28f42f387c30a4a)) (q (w 0x2940298e2f005e 0x79434d8cad0d02 0x3bca34dc0531526 0x1c041e286a50952) (w 0x146c8284a3d80a6 0x1c043e2909f1916 0x350e3009150995b 0x308c17a88c512ad))))) (q (q (q (q (w 0x2b6c5de8d431df6 0x2314611895e918b 0x13fc6e3805b011a 0xaa400785c10bce) (w 0x8d465787bb2042 0x43143b886a71d96 0x300c7928701213e 0x28f45338cad0f8a)) (q (w 0x79402986810d36 0x8c44f189de8d37 0x14c380820b0d4e 0x415485491528417) (w 0x1a9425484b10b2e 0x75a462c7012176 0x38244af41d78962 0x3d8c8724bbd9322))) (q (q (w 0x443c46285c1177a 0x79402987bd0f86 0x2316105869b0cee 0x45da5dec4b122e9) (w 0x1c0446285e7051e 0x12a45de4cad80a6 0x1eec76886a71f4e 0xac6014bbd8e02)) (q (w 0x1d6c3548527044a 0x17bc2f8803f054e 0x1a6c33b8cad177a 0x1aa60298701118a) (w 0x179c50e8ead0f75 0x319a462c7010f8a 0x1c043dd8ed12176 0x2d760158b5c943b)))) (q (q (q (w 0x287650e85ef0a4d 0xac43ad8b5d118a 0x1a6c33b86a90f8a 0x155234dc0530e02) (w 0x231682a86a99f42 0x14c3808e170b2e 0x1a6c8a0820b014a 0x32b61128d7498cf)) (q (w 0x153c093856f02fd 0xbc6a1c0f900f6 0xfc8a0800f195a 0x17c486281ad03ae) (w 0x29433b8c670bde 0x14c0f287c30d36 0x165c2a188c4835b 0x29402987011c2e))) (q (q (w 0x82e105874d0d36 0x1d3c65682251f09 0xbc03d85548e9f 0x150c01f800f0e9e) (w 0x17c43d990c503ae 0x6b4340820b0bde 0x29402987010e9a 0x14c5de81ad8d36)) (q (w 0x150e153803e8417 0x1d3634085270eb6 0x3c55b8d431805 0x2943a690c503ae) (w 0x179c2f78b5d0e02 0x1a6c0d6820b0be2 0x1aa42cb41ad80a6 0x2874158875a8417)))))) (q (q (q (q (q (w 0x14c3e287010d02 0x4084240854c8d53 0x82c2f386a9007e 0x1a6c0528b5d139a) (w 0x1c040d687c5213e 0x6b60d68a3d00a6 0x243a240cfef0415 0x1e3234dc8db138e)) (q (w 0x261c34dc69b11ba 0x1b0c35781e50d53 0x2c24007474d835a 0x12c401f874f87ae) (w 0x27342cd85f12162 0x3ec02986c713be 0x1d360d68b4d0e9a 0x427c3dd83cd1fe1))) (q (q (w 0x23161a684048f67 0x7e42cd86a1050d 0xffc20191110242 0x17bc01f83cd0ee2) (w 0x1ece029909f0f66 0x1d3246ec1750c45 0x1d0c3a38b4d0f66 0x14c38081e5035a)) (q (w 0x2b6c3c49078835b 0x155402e87710d36 0xaf47a141e59ff2 0x23c43a3c37b0636) (w 0x7943a6c9391246 0x1ece65b898683cb 0x1d0c05287c303ca 0x36f250ec0530f7a)))) (q (q (q (w 0x22c44828a3d82c2 0x25fa55bc93312ea 0x1dc45aec91921da 0x20c2be8bbd8cee) (w 0x2943e185550a9a 0x1ecc50e80530e86 0x287602987bd0f86 0x276c37886f3137d)) (q (w 0x30845a18cff0d72 0x25c447389810636 0x250c4bf892f1232 0x300e7fc869b098e) (w 0x29cc3b38c711509 0x16d415e82d50336 0x30141bd8a751686 0x24bc48c897111ce))) (q (q (w 0x300c33b8bc31196 0x300e7fc8f730ca2 0x22b470f86b90a1d 0x24bc48c89711302) (w 0x421c0f2450f92fe 0x24020f2c59519ce 0x2ef40f24c058ee2 0x387c48c41e580a6)) (q (w 0x1abc610c92f177b 0x300c84380a518cf 0x32b60f285c1035a 0x194460191690a1d) (w 0x17040d68f730e4a 0x261c656846103ca 0x430c3dd41e58f66 0x15547d08149027e))))) (q (q (q (q (w 0x165c6f4859519ce 0x14c0f285e7143a 0x2404624836a8a1f 0xb0c299821c943b) (w 0x24041c0852d141a 0x24644bf8955125e 0x19443b880df1ee6 0x165c02981ad0a1e)) (q (w 0x261c02981e50bce 0x165c0908c9883cb 0x1eea10ec5e721de 0xec01e870d07b6) (w 0x300e799897e8a1f 0x22b20f2d16703c9 0x24bc4b88901147a 0x261a656c05d1933))) (q (q (w 0x1ae45394d43a02a 0x1bcc378880b0b6a 0x306c53589c71686 0x25c447389011496) (w 0x25fc4a18987125e 0x1f0c0d68f731302 0x14c3de86510ee2 0x37e674389989aeb)) (q (w 0x38be32082ed0ecd 0x2404224852d21b2 0x391e4bf894312aa 0x3dcc3288d75210e) (w 0x1d0c05287c3035a 0x22626bac0530ee2 0x232c47389010576 0x1dc45e18f7312fe)))) (q (q (q (w 0x19dc02981ad0ca2 0x32b42aa48999aea 0x2943e189b9174a 0x397633b87710e86) (w 0x38c4744c6b71981 0x1e3c3c58c551cc2 0xc947a681bd0a5a 0x25c47b1818f1202)) (q (w 0x232c4c38955125e 0x226472e898112fe 0x1dc46ba84610cee 0x6b47b987250ca2) (w 0x1ef602987bd0f86 0x350a44cc9c30c81 0x3d0a6a1c9871ec6 0x1dc405289010576))) (q (q (w 0xe3c4e3831b0d5e 0x261c029892f11ce 0x391a6bac7bd0f2e 0x6b47b986510ee2) (w 0x3b466ba8e5d80a6 0x350a777cf0500a5 0x3b4410e8eef1aea 0x26026bac0530f7a)) (q (w 0x3f748434ed1835a 0x3c9604d8d2a9ddf 0xe6c16282c705ee 0x1b6c2ad87bb17c6) (w 0x3d340de8aa50c82 0x232c4978901064a 0x3bbc33b877112fe 0x35d40d68f730ca2)))))))) (q (q (q (q (q (q (q (w 0x3cce76880530f7a 0x19047c2c9f11809 0x11245798cd90de2 0x19444bf8943155e) (w 0xb1c7924f9b80a6 0x2f8c2b08f25858a 0x3d347f7c6410ab6 0x25fc46590a7037a)) (q (w 0x3e6c33b87711202 0x19447688f330b82 0x3cce02981ad1ee6 0xbc1b881a903f5) (w 0x1d1439e84c90f76 0x3ec34081790c46 0x37a486d85950202 0x14c79985e70b2e))) (q (q (w 0x7966ba87bd03ca 0x93474441fb9cba 0x1bc43c7878b1c62 0x63c4c38f4d0b62) (w 0x232c4aa892f12e2 0x1c943b88f0512fe 0x194402981ad1ee6 0x7ec33b846103ca)) (q (w 0x87472341fb9da2 0x1ef40f281fb0ee2 0x6b47b980530ca2 0x2bcc66c89f083cb) (w 0x270c2e78af283f7 0x1d9c29b853913e2 0x1bc43208c050586 0x1eea10ecaaf0892)))) (q (q (q (w 0xb0c44b47458736 0x30143dec313037a 0x8744a186771196 0x7ec480421d8ca2) (w 0x19043dd87710b82 0x2abc22486db0de2 0x1b6c0c741fb8f8a 0x3fba44bc7710f76)) (q (w 0x30147a68313037a 0x19dc46588970b82 0x24641e281fb1286 0x1f143288971043a) (w 0xf141e7820a843b 0x16544a18ce703f6 0x25fc10e85e71bd2 0x6b47b986511da2))) (q (q (w 0x7ee02981e50f8a 0x256448e8eab1209 0x24641e28896955f 0x240472382c30cee) (w 0x8745f185e70ee2 0x25fc4aa89810a5a 0x3dcc0f287c503f6 0x6b60298651035a)) (q (w 0x26120f2cb4d2175 0x1b0c54941ad835a 0x876257841883f7 0x1c3c1eb90b10531) (w 0x5247d0429993c6 0xba44bc5970aaa 0x4fc7d04a938942 0xd0c58285969aeb))))) (q (q (q (q (w 0xfa723c40307fe 0x165c3118e5d827e 0x255c238914c9d13 0x1c3c1e687ba88e3) (w 0x3cce25785949da3 0x165c2b38fa10a9d 0x29401d820a9f37 0x3fbe0d68f330da2)) (q (w 0x3fbc0d68f331f59 0x247c70f89349f5b 0x1e3457386930dba 0x24c41c0891a9fdf) (w 0x16542488fef0f1a 0x3ccc7db8f73130e 0x14c0d68fad0f8e 0x3fc675687e49f5b))) (q (q (w 0x41d415581f907f9 0x12a4007802f0452 0x329c09f80ff01ea 0x3fc42408e170b2e) (w 0x6b433e8fad0fca 0x4fc06e4fad80a6 0x3eb42b385970902 0xb7206ec1ad0cf6)) (q (w 0x32c41a083fd0402 0x15542a6813f0ade 0x14c24083cf0b2e 0x1b44052867b0cfa) (w 0x44ec0d687e501ba 0x19ec06e86d1014a 0x3aa448340dd835a 0x3aac4aa4fad9f22)))) (q (q (q (w 0x3f4c44d4ff19202 0x40b244dc9191ec6 0x40564d48ffb8682 0x1654254889b0116) (w 0x1f9406e867d0b2e 0xf72828c987035a 0x261c0d6905101ba 0x50c0a680da81bb)) (q (w 0x6b43b8906687bb 0x37602980dd0f8e 0x3b3a2f1cdc10bc5 0x3744c34ecf8586) (w 0x414622589f081bb 0x1202831c4af1121 0x3ab4833506f8076 0x1dc483780dd0f76))) (q (q (w 0x419a853c053035a 0x7e420250b1835a 0x3c01782ab20ea 0x3d409f84a90d46) (w 0x385c2cb859501fe 0x1edc06e867d2162 0x41bc8538719007e 0x7e602981ad0ee2)) (q (w 0x7e438f80390901 0x7e60d6906f214e 0x5247d0889b20cd 0x1dc433e87bb0b2e) (w 0x6b40fc805301ba 0x17410082e29137 0x2554473886f1c8e 0x419c48c8f631572)))))) (q (q (q (q (q (w 0x1dc40fc889b0f6e 0x3740d6867d00a6 0x4fc7cd41f9930e 0x226e2cb902721de) (w 0x375c3b38d4b1f19 0x124416f869315b6 0x165c2ca83f31f42 0x2abc7b9889b21de)) (q (w 0xf6c4e68f731f6e 0x7e444d803b007a 0x1dc43dd81ad0cf6 0x2b62723c05301ba) (w 0x1dc47239067213e 0x14c0d680dd0f76 0x391e27a859495b3 0x3dcc7db910b155d))) (q (q (w 0xfc0b790ee955f 0x1dc48338aaf0e32 0x2b6472386db1136 0x6b433d80dd03f2) (w 0x41ca06ec98700a6 0x2e420fcd0092006 0x417483b489b8c52 0x34ac63d855e955f)) (q (w 0x2b66315862d0fd6 0x2d925c8cec30b29 0x293448e4b658e2e 0x31ee48d891f1222) (w 0x3b0e01d80390e3d 0x14a7cdc1a9216d 0x306442250038ee2 0x30660e58f9c908b)))) (q (q (q (w 0x3d407c800f007e 0x16543cd89cf0d42 0x3e762cb8e17139a 0x37c4738fb3125d) (w 0x400c48c901d0b2e 0x3e7602980dd1f3a 0x239c7d9c31b125d 0x14c7288f9ca007)) (q (w 0x4ac4234f9d81ba 0x4ae1f583ed04be 0x19f212fcc590265 0x2ac2423c1ad1f3a) (w 0x20a40764c59889a 0x23866ca88e09053 0x287648c8adb1439 0x23841bd8d951251))) (q (q (w 0x1dc456d8a1d1232 0x165c3e080df226e 0x374029902b0f2e 0x6b44238f730cf6) (w 0x23d451e88a291c3 0x3b3a50ec917121e 0x263449a89070de2 0x24c451e8efe9f3b)) (q (w 0x3e7444d89f91206 0x133434984b50812 0x28743cd84910d5e 0x4fc02e8f13156e) (w 0x12042aa91690076 0x11840f08f730a7e 0x16542cb902b059a 0x27e68478d948903))))) (q (q (q (q (w 0x1dc42408ff11231 0x37402988e11ca2 0x19f44238f730cf6 0x27a44584481835a) (w 0x3747098480908f 0x165a06ec98500a6 0x1fba240ce171926 0x3b0c84f48e18c56)) (q (w 0x28f644b87ba943b 0x165277fd08f1231 0x1bbc4b04f9d8942 0x11fc4c44ff192b2) (w 0x251c377894ea013 0x81c6ba8550a04f 0x300a103c5970ad2 0x37433989431ed2))) (q (q (w 0x35d60c8800e9807 0x36c568814d0801 0x437a815c1770aee 0x36c3128ad1029a) (w 0x7c1a881770aee 0x41be3ea86730cea 0x22b4837885d125d 0x232c3b6890114fe)) (q (w 0x19cc4a184490cea 0x300c48c89550a5a 0xecc8274c0381ba 0x1db47b28901115a) (w 0x19d448c88cb19ae 0x37460182070ed2 0xd2c2b88140840f 0x81c4c441418106)))) (q (q (q (w 0x81e4bf80dd0ed2 0x1db4601cf691775 0x260473889709ecb 0x420a839c983209f) (w 0x3744c486e50eda 0x3743b482071306 0x81e2b4854c81bb 0x41f283bc6e51311)) (q (w 0x260a847c00f0346 0x1b944d35077a0ee 0xa040ef50a7933e 0x262483b9082a163) (w 0xc1418e88a0a107 0x37606e897ea177 0x303a3e4c7c90f2d 0x303e49789891ed2))) (q (q (w 0x1222861c65d1195 0x3fcc4c3445f88be 0x1d944f782de9fe7 0x15c091808893df) (w 0x437e18c8ca48113 0x1da448c8f651311 0x250c2968d2e9ecb 0x25fc48090ed915a)) (q (w 0x1e142bb857312aa 0x1db47b280dd0faa 0x1d7430b8404a1df 0x6440ef82830502) (w 0xa0e1588215042e 0x6bc20382591655 0xac410a82170322 0x1f54292861c835f))))))) (q (q (q (q (q (q (w 0xc044f488ac8c2f 0xd4c42e88ca9657 0x24041ce82c31656 0x24644bf90ef125e) (w 0x26245df90de9657 0x24bc19f88e70ed2 0x43bc595833305ce 0x239c68488ac8667)) (q (w 0xd141a88adb1232 0xc044aa83330672 0xc345414333a1de 0x2efc3d143398586) (w 0x1f642bb8be6867f 0x1db43b490829507 0x185a199c33312fe 0xccc4c34b2b8ae6))) (q (q (w 0x49c0a1817e8667 0x411c6e486aa97cf 0x411e1a987849a13 0x411a86fc3031949) (w 0x14e454250478aee 0x252432b88c2950b 0x197432a88d09187 0x1f24199465d9186)) (q (w 0x43be278848c9187 0x2432885c4cd0da9 0x249445c893b0672 0x229c19c88faa21f) (w 0x42b448151119252 0x44de7b98766a15b 0x3b528a3cb951f51 0x243c47a86e50b9a)))) (q (q (q (w 0x1db48a3891b122e 0x1da476488c31306 0xccc3e583331cf2 0x230e02290aa8667) (w 0x3e4e37981c31f25 0x18fa8a3c6e7137d 0x180a0dfc6e9037e 0x45262e7815b82b6)) (q (w 0x10aa60fc3a1183d 0xd3473d4cdd99ba 0x26fc0df87e69cf7 0x372a8a6c9db14e6) (w 0xf4762441d883a 0x26b616689ac9b97 0x2e52762c7c51da1 0xc7c6504b9586be))) (q (q (w 0x3b4619a8f4a9943 0x3ba7a5c2bd20bd 0x18a47a640ef8556 0x1d461e087509e9b) (w 0x6fa309c6131d35 0xb3400241bf8c5a 0x37be1198dee800b 0x3a3a74dc1bd1dc5)) (q (w 0x1a8474a4e8f8fae 0x356e1e08d5a9d2b 0xe0a771d06f1505 0x2d9485443838f3a) (w 0x37362b78dcc96cb 0xba6c8c79d1b21 0x196c3de4b5596aa 0x6be3ed81ae8f7b))))) (q (q (q (q (w 0x163a031c53100c5 0x17e45e0458f8a5e 0x2d9607f8b64a0bf 0x37327d4c79d1f51) (w 0x19645614dcd8032 0x37ae6778dea9587 0x200269ac62d1a69 0x1d8456c48018dee)) (q (w 0x15d42928b5e95b3 0x15d40b6862096bf 0x42a629b8766a0df 0x14aa626cc4d12a9) (w 0x15e46b8515389a2 0x2b943ab517586a2 0x6bc6dc51778eba 0x6c6fe41af869e))) (q (q (w 0x15cc2928db922f3 0x34862b98d20a2f7 0xd563c2876d06a9 0x1e128bec0f9024d) (w 0x28628bfc34f0cf2 0x27bc3b351819df6 0x22b454e8900a307 0x1db43b48c0ea30b)) (q (w 0x462654e88aaa30f 0x26248c5ca5512e1 0x3d944c2518d9202 0x84c13a81de9ecb) (w 0x1f9c67d4275842e 0x2eec4c4518f8132 0xccc2f385c10eda 0x1e145e38dfc8667)))) (q (q (q (w 0x2eee3ea85730a4a 0x2b42199c3331231 0x41fc4c94bc78aee 0x424e04d9092a0ff) (w 0x2c2286fc3a921bd 0x350a8c8c7a50736 0x12c43564d438f92 0x1d3e38c82310e9e)) (q (w 0x3fd4817c4b1205d 0x191c7fac0390be2 0x40c6bb51938202 0x35de01f874f8e9e) (w 0x464a8cac9f32326 0x465e01f919387b2 0x2f428ccc28d0e61 0x24bc7b490771daa))) (q (q (w 0x350c3b4898912fe 0x3b5607d83789a87 0x40c2893c44b224d 0x2d528cdc02f01f6) (w 0x2d560d4879b0d92 0x6ac12c900f1695 0xb725aacb55233b 0x1df63cb8b550efa)) (q (w 0x17d25aac4b11565 0x134c70b8ca71732 0x2d562588b550db2 0x17d24fbc9f70db1) (w 0x27dc4ef8d8f16a6 0x6a45aa800f0206 0x3d948ce87771eca 0x3ae41ef4b558eee)))))) (q (q (q (q (q (w 0x2241bb83750462 0x2d5416e82e30696 0x3d946a1876d0efa 0x403c8a1434b8eee) (w 0xddc07d89cf21ce 0x8cc00483731efa 0x4046bc8b088efb 0x13345028b890b32)) (q (w 0x69c3b69143222e 0x350c1a58233034a 0x261a2ccc7771eca 0x174546c971151a) (w 0xb864aa834905c2 0x1db40ee828106e5 0x1df42cc819705c2 0x3d946a1834b0466))) (q (q (w 0x3bca170c7690eee 0xfc1ef81e50056 0xb843bb8f65194e 0x8c47a941e58962) (w 0x794007434b8e0a 0x3d94170834b0eda 0x27b47ea41e58eee 0x3d941a581e50206)) (q (w 0xdda0f2c2e10eee 0x1c0c01f85998202 0x1df6119834b1ea6 0xb843be876903c9) (w 0x1e9a0f2c7771eca 0x7941ea42e1a036 0xf5680d8a8e83cb 0x3a3bec2c70fdd)))) (q (q (q (w 0x195c7da47a7a20e 0x25fc49788cb1302 0x26248048a8e96ab 0x34e44564d4392e2) (w 0x7963b481e49b1f 0x25fc4c186e5151d 0x3d4e3b489711312 0x3ed64c49077151d)) (q (w 0x34e4456917522b1 0x25c448089890b9a 0x7947a9876d12aa 0x2dc47ad41e58ed2) (w 0x10f6269843c9ea7 0x3bac1708b0d16c1 0xc2c45d42e185c2 0x198c4a243038606))) (q (q (w 0x197632e898d119a 0x432a331cbfb0d81 0x14aa360c2f317ca 0x22ee246848b099e) (w 0x2d8601388670855 0x8e611c8eeb0f49 0x1d7c3aa82790565 0x432e8ad837697f7)) (q (w 0x2174485514381f6 0x2176491893911aa 0x852238c4711321 0xa9e153915b83a2) (w 0x1b627f8cff112ad 0xb628cec02b0052 0x2d544c1519f80d6 0x40ba8d0cfb716ab))))) (q (q (q (q (w 0x3a817c0390076 0x40bc08089eb0c8e 0x40be080912a8c8f 0x4302895ce17001d) (w 0x277c895803f1bde 0x444a6f7c9eb175e 0x37bc4c491a3a20a 0x79470d876d1202)) (q (w 0x399e15d8e669bdf 0xd440bb857701ad 0x43b6876897ea34b 0x1f640bb85770c41) (w 0x1db448090ed234f 0x37be0f289551bde 0x37bc2e091151311 0xd4481550ed8eda))) (q (q (w 0x5dc5e3502b8fb2 0x8242024bc786a2 0x5dc2bb8ad10cfe 0x8263ec8a8306a2) (w 0x14b41048a9d1159 0xfc4aa89010782 0x17a4876876d0b82 0x8260f28def0bca)) (q (w 0xcca33fc2a11929 0x1e9a104c1e50412 0x88e4f5822d0446 0x37be31191330b2d) (w 0x25844868d391171 0x43b613b875c9a73 0x46a601d86470e45 0xf7a8d5d0390565)))) (q (q (q (w 0x116c7e551ad9c36 0x27ec006803f1f97 0x15dc30e4b499692 0x437c4734def9bde) (w 0x439a8d7c92f21bf 0x1f546f750e784b2 0x1474817803e9bdf 0x7941048e931bde)) (q (w 0x46be8d789009bdf 0x8c43538ed51699 0x46c62e087a49dab 0x4102861d0c312fd) (w 0x8246f7876d0696 0xd3c1418db88697 0x411c00e42838faa 0x6be3ea8675035e))) (q (q (w 0xfc28e91450ea9 0x3f2a6f7ce930c8e 0xabc36b91070942 0xfc28e875d0eaa) (w 0x27ac6f780a71606 0x1f54541876d1d26 0x3bca6f7c1e518d2 0x17a45e3428f851e)) (q (w 0x1cdc0174ee39dc6 0x441c311845b02ea 0x14743ea8eb5014a 0x34c45a4837288b7) (w 0x29c581803f08b6 0xa3c7718e9313d6 0x6bc00f8def0eda 0x8240f28c690696))))))))) (q (q (q (q (q (q (q (q (w 0x240485188ca814f 0xfa147c94312fe 0x29c74991a91c8e 0x292c4bf40a783ca) (w 0xdca39bc9431ee6 0x32543088b038446 0x2d2615487d50eba 0x3f426f7c219050d)) (q (w 0x7945a486511daa 0x2d26104834b014e 0x1cdc75ad0c31285 0x6bc5a486db0e0a) (w 0x8240f2834b014e 0x1d741fb8622814f 0x3f421fbc51d0bca 0x116c1fb47379d6a))) (q (q (w 0x3a4c39b8703228a 0xf0c1e081af007e 0x8240f287d5014e 0x5dc04440a78696) (w 0x7a0d7c3750802 0x116e541902b0cea 0xddc7ad86750505 0xefc22d801d0112)) (q (w 0x2dcc1a282df035e 0x8243ea834b014e 0x29e0f2833303ca 0x23da0d7c5e90c8d) (w 0x17948954209909a 0xfc2f289eb1612 0x26248829113035e 0xa0e3b681e51202)))) (q (q (q (w 0x40621a5c10106e9 0x116e28c8451207a 0xd4c6fe861b15a1 0x15cc33c8019208e) (w 0x441459291128c37 0xa0c3b689011312 0x44145ad88e68507 0x2622323c901115a)) (q (w 0xf430d4737a226 0x641a983dd07be 0x2d6c45c461b8ae6 0x279a426c90d11e6) (w 0x23c446a83030576 0xc0e4c889391216 0xa0c1cd86471099 0x17048d646478eda))) (q (q (w 0x2d263578fa6909b 0x1e8c62589c71855 0x262488a884d1692 0x186c1cd87cb0606) (w 0x29c141876d0c8e 0xa0c1cd873703ca 0x262488287a48507 0xb44ef83038b82)) (q (w 0x240230dc9011de6 0x1db430d89892346 0xf7c2f489de8c37 0x1a52323cfa7201e) (w 0x1abc3c647378c52 0xf7c13e86ac909b 0x2d2625490fb1af2 0x1b640148e1121cd))))) (q (q (q (q (w 0x7943e586471692 0xa0c3b6861b2082 0xd540688d208507 0x35e487683de86ab) (w 0x9fe13f83728c37 0x19cc102803f0eba 0x17942f48dfd06aa 0x1f543c285251656)) (q (w 0x29c2b982830ce6 0x50c312420583ca 0x185a1aac61b0bd2 0xd541028bbb0bca) (w 0x1f5433985250eda 0x79405385730506 0x1f6475d8ef2840b 0x79405382050ae6))) (q (q (w 0x22c8d28d8e8507 0x8c451f80ab06f2 0xa0c2e085e5007e 0x25543b68901035e) (w 0xfa045c20503ca 0x2c64408800f08b6 0x40407d8b1d005e 0x27ac75d859706e6)) (q (w 0x3b2404586d10e36 0x7943ec80a70ae6 0x450c017408b840a 0x6be28f86110cfe) (w 0x15cc8bf8a8322f1 0x1e046ad42838fb2 0x17a401f81af0506 0x1f64053808b0bca)))) (q (q (q (w 0x1872045c1e5040a 0xfc0d7c5e50a32 0x15cc04583c30782 0x79410287d9014e) (w 0x5dc04483768117 0x3c8c20382df1eb6 0x22c5b983450ea2 0x1f64053857322fe)) (q (w 0x3a3a045c1e5040a 0x45d4339917b0bca 0x79405382050116 0x411a045c1e50666) (w 0x2512053c7d50cea 0x1ac4564205a04e 0x22e3b4808a8667 0x25544c48f6919a1))) (q (q (w 0x26045c9898886ab 0x116e839898886f3 0x271230bcf7f11cd 0x1dac045461b88ae) (w 0x191e11383768c4b 0x1c6e11586c70d4d 0x1d464808b5b1159 0x2a5c4c0478191ce)) (q (w 0x2c7638a86ac947f 0x228a104c2091251 0x2cae7c688f5153a 0x428c224876114fd) (w 0x2d6e6e380869693 0x22b448083391231 0x2eee67386ac9727 0x241c4bb8c8d123d)))))) (q (q (q (q (q (w 0x17bc8ca4c2b9166 0x323601d8ff49897 0x356e0be81250aa1 0x38462f787170439) (w 0x3236646874f007e 0x2332727c9c31c9d 0x19764c6865d159e 0x24d26adcd5b15a1)) (q (w 0x24ba615c99f1856 0x9441bb4b939726 0x74c3274e8f85c6 0x3b561c782d49d77) (w 0x3b8e4c38fbd20f1 0x1532565c16b1595 0xa841fe4e0b9c16 0x186e30d803e8543))) (q (q (w 0x24027bfd065122d 0x3fd64658fcb8626 0x260c4a18a8b12e1 0xce44854a8b9f6e) (w 0xff40f8825aa01f 0x197c4a150278556 0x248470f8936a08f 0x27644c050659346)) (q (w 0x3f3a839c97f1306 0x1d1c7844fcf8ede 0x421c4c28c7b1f2e 0xaec1c78f428e8f) (w 0x26bc7ff8f971e12 0x23a41c38990a187 0x24c46658990a1cf 0x8b44f98372a1db)))) (q (q (q (w 0x9643ac422d807e 0x3a87dc2ad042e 0x3dcc147512b845a 0x1dc42f88543051f) (w 0x6b43d687b522ee 0x17bc2f3876f0ed2 0xaa48bb45439f9e 0x3b527e7c70f0f8a)) (q (w 0x239c48c82bd0636 0x3f3c01f4ed5925e 0x36061118d80a287 0x165456b80390416) (w 0x1cfa8a2c03d0a86 0x27ec3cd50c3a186 0x45ee36e897ea2f3 0x3ec8bc87af06e5))) (q (q (w 0x150c3cb85970b2a 0x468c6738746a347 0x1da42a185950ede 0x339c84390c28e8f) (w 0x1da42a185950ee2 0x2d3a3a3c76f0e8e 0x40f4007803f0942 0xf144f580fb0202)) (q (w 0x375c6a58ffea187 0x31ec4d58fb71516 0x39448618769210e 0x16542cb91450e8e) (w 0x1654673876f0a86 0x2d3c4e547478a86 0x3ec4f5803f0942 0x150c2ca85970202))))) (q (q (q (q (w 0x2d3e32c89429517 0xa3c15687af0eb9 0xfc25084e9005e 0x6b478587711516) (w 0x165c08080fb0ede 0x1d1c2a18595228a 0x3c2c3dd47af8ed2 0x17476a874c9517)) (q (w 0x3c1484387af0aaa 0x165467387690e8e 0x33c2004dd78a86 0x39742aa854d1962) (w 0x1f142cb87bb0e1a 0x33c0a4820a819f 0x150c2cb8769210e 0x16543d78dd719ce))) (q (q (w 0x1d1e3a391450a86 0x1ebe15681a9042d 0x26126ebcfb70f15 0x1d1e3a38ed58ed2) (w 0xf143dd870d1c81 0x261a785c7c51d8a 0x45aa861c7471c26 0x451601784a1045a)) (q (w 0x24c44c68e6311d1 0x1adc71d907aa2d7 0x29ac1c78e630576 0x1cfc7848f97138e) (w 0x14fc2bf91450476 0x430c07d85f90ede 0x165c2ca81010ee2 0x38ee3b485430e8e)))) (q (q (q (w 0x393a83dcce70a9d 0x25c77486e70882 0x15ac42388b11586 0xb5402e8c1b20f6) (w 0x23ac499838f0576 0x38ec4c58947132a 0x26bc861876f0e7e 0x150c3a385950ee2)) (q (w 0x15ac8994e3b8ed2 0x1f0c2cb8f830c46 0x40f41eb901e9c9f 0x393c291851d096a) (w 0x165c08085950f86 0x36f608c8dbc9f07 0x441c01784a12255 0x3ec08081030b2a))) (q (q (w 0x2e280fc5430b2e 0x19741f481a921aa 0x47c63a85070e6a 0x1ac455e8b2f012e) (w 0x8ec4c688af0cbe 0x19040e08a8487d3 0x22cc539844914fe 0x18a43c58abd0d6e)) (q (w 0x130c25f8ce08cbb 0x19761c9865d18ea 0x1adc63a811d1b79 0x2cbc3c6878f1166) (w 0x3c241f486590cba 0x1dc411d873f1e26 0x1da429f857f203e 0x38ec86d8fff0bf2))))))) (q (q (q (q (q (q (w 0x150c3a38e131f06 0x1dc439f43e98ede 0xe9e1d389c28cbb 0x14e4373864113d2) (w 0x110457f87610eca 0x1974224809714fe 0x24cc78888b10cb2 0x1da41f4898b132a)) (q (w 0x1d1c7c18e3b21b6 0x1a4a1f4c76f0a86 0x251c31486dd0d62 0x3ffc1f489451292) (w 0x1244709876f1f06 0xfa62a187470b2a 0x165483d90f70a99 0xc6c85a44418a86))) (q (q (w 0x3afc35b86b91e12 0x45ac31490e31fde 0x42d24a3cc7b1f76 0x33b46a590e30d76) (w 0x265447589331e22 0x15ac4a38c7b1f76 0x1dbc29f857f0882 0xfa42ca84910bf2)) (q (w 0x11062a187471c26 0x3974310856b19c5 0x147456b8a3d0e1e 0x165c22087c31c9e) (w 0xfa42a187470b2a 0x26341c08b2e8883 0xce432e49479262 0x3fbc3588f091166)))) (q (q (q (w 0x3ffc63d89470c52 0x2b9c7db878c8cbb 0x292a32ecfff0cba 0x3dcc4bf89430cb2) (w 0x147456b8a3d0db6 0x436c32e87c31c9e 0x1dbc3b483e90882 0x1d1c2ca84911c26)) (q (w 0xb0c5d643e98a86 0x1dc449089090702 0x24dc69d899d1f06 0x252c4cb898f1346) (w 0x384c3b7876907d2 0x150c3a3859701be 0x13d4581871e87d3 0x1f1c2ca83c50f76))) (q (q (w 0x92c35b8c748883 0xe1c5568d4b070a 0x31ec0fc8f970612 0x194c32c89488cbb) (w 0x197632e8fba928f 0x92c35d90b503f1 0xc241c38aad1a96 0x1cfc32e899511d6)) (q (w 0x188a0fccfbb18f6 0x2b5c27482df07e6 0x3e840fc820b212e 0x14fc2bf8a1d0882) (w 0x165c2fc876f0ed2 0x1dc43e385951c26 0x7e63a3854307d2 0x1f1c1e281011515))))) (q (q (q (q (w 0x11062b58bec87e7 0x28f43dd83f715ad 0x100a32ec7c70b2a 0xfc3a0873f879e) (w 0x19743868e5d1d12 0x7e40d68ec507e6 0x150c2cb876f0ed2 0x7e63a383e90f8e)) (q (w 0x234c291883d1351 0x428c7448555019e 0x197438690110f6e 0x26740d68ec51e16) (w 0x263c48486291a76 0x1dc40fc894b132e 0x1dbc3b483e90f8e 0x150c3a385950b2e))) (q (q (w 0x7e60d48210819f 0x22621f4d0a1120d 0x13c04d876109ba 0x3364536846519fa) (w 0x13e32c844915e6 0xfce32c83e987d2 0x1dc04089cf20b1 0x150e3d6879689bb)) (q (w 0x246c87687711205 0x1abc826465d931a 0x1dc040869b005e 0x12a474285550e9a) (w 0x17c42a18c4b016a 0x1dbc2f7845d10fa 0x1dc447c4747819e 0x253449389111996)))) (q (q (q (w 0x15f42a6483d9292 0x1d1e3b485e70e8e 0xfce211877107e5 0x312c32e883d0b82) (w 0x150c2f3876f019e 0x35dc06747478e8e 0x3f3244cc5f10bde 0x1dc41f448d38106)) (q (w 0x20f432c85c107d3 0x1dbc2a188990cba 0x1da43a390870846 0x12a426e465d8bce) (w 0x153443e90570afa 0x25c00a44dd8aaa 0x33bc4ed87fb05e6 0x2ae44d685b50b6e))) (q (q (w 0x24dc1ce89a311de 0x78484389090586 0x108c26e8771213a 0x142c490846908ca) (w 0x1d3c38c84490caa 0x278c4bc898f133a 0x1174067865d1296 0x1da42f3876f0bde)) (q (w 0x3c705855489bb 0x1a6c35790c50cbb 0x35dc22e887d0e9a 0x1da478285f1210e) (w 0x17bc2f384dd0ede 0x1a6c4c84747819e 0x75c35786a8907b 0x20948b287e68d53)))))) (q (q (q (q (q (w 0x1414020824b14e6 0x43140078a7519b2 0x439c41e86af15e2 0x25cc47489911236) (w 0x1062bf8931128a 0x119c28080b115a9 0xb5460f804308ca 0x97418d837b057a)) (q (w 0x13c32c844915e6 0x24e401f892311e2 0x31d2058c97b129a 0xc6c25f83850496) (w 0x23948a88ffd14ea 0x2f0c1f84467922e 0x3c743c485ff0512 0x119427f90e50eb2))) (q (q (w 0x119c35786590892 0x23da233c6590d36 0x119c027c04f0ee2 0x3d2a233c7010afe) (w 0x2124415823f01da 0x92c63888070fea 0x34a453a82d50b6a 0xaf434d8c1f15e2)) (q (w 0x237c488831b06f6 0x97423389271282 0x2c401f86850afe 0x14fc62586a90082) (w 0x6b478285f10b82 0x179c26e876f0ed2 0x1d1c21180cf0bde 0x2c63d6875c8083)))) (q (q (q (w 0x278c3568ae504e6 0x1c040d684b103ae 0x1da42f384dd0bde 0x35fa1bdc76f019e) (w 0x13fc02d87590b26 0x11245798465011a 0x4314007807d0b82 0x6b46258bbd0d5e)) (q (w 0x2f5c4c3837b0e02 0x3c143a384230082 0x33c2f8876f09ba 0x1d1c211804f0ed2) (w 0x7ca027c5c117ae 0x15442be88d30ee2 0x1abc862800f00fa 0x312c49389111c3e))) (q (q (w 0x3c14020898706f6 0x1da43b785e709ba 0x13a020c0cf0be2 0xfc5eb80410cb2) (w 0x1da44c285ef0be2 0x4b40598c808083 0x142c37384690c0a 0x33fc2248af31992)) (q (w 0x13e4bd894d133e 0x18146b3812d2299 0x142c37387610a72 0x33f45368cd91992) (w 0x236c282844915e6 0x1fb2059c917123e 0x142c544846903c6 0x141467b88ed0712))))) (q (q (q (q (w 0x78e7bf8d4b0f1a 0x78c357905d0cb9 0x112453687610c82 0x13c05987190be2) (w 0x312c1f18e5104ba 0x179c3b48bd70082 0x17bc22e887d0b82 0xfa2027c0cf0ede)) (q (w 0x2f5c3b7804f0846 0xfc4a185c10bce 0x2f5c4a385f10bde 0x1dbc1f99086809f) (w 0x179c3b48bd7009e 0x450a027c9430b82 0x17c42f7804f035a 0x1043b485e70ede))) (q (q (w 0x2ce31590a8809f 0x78e2328cef0859 0x16dc2da86550892 0xaf4059850b1572) (w 0x108c84388ee8167 0x268c29f84650166 0x248422480411ca2 0x195406789e30e9e)) (q (w 0x25e4285876f131e 0x1da4027894b0bce 0x26740d68fce8167 0x1da402789e30166) (w 0x1042f385ef0ede 0x13e7ee820a8083 0x82c2548dd3155d 0xf470b85950b2e)))) (q (q (q (w 0x33c38c874f0072 0x1b2c3cd40b38082 0xf6410e803e83e7 0x87606780410f76) (w 0x33c10e8717232d 0x7cc05987690fca 0x876067804113be 0x8741e28b091919)) (q (w 0x1eac82a421d819e 0x13c25480f5139e 0x1e5c2cb8e170b2a 0x240a1bdc041019e) (w 0xfa64c6891b21da 0x41521f9c9cd019d 0x1a9470b85970952 0x24644738d4b0d5e))) (q (q (w 0x2cc067803f130e 0x8741f9837b0082 0x112489381e28167 0x33dc285872f0d76) (w 0x24644a389711306 0x261c4a186db0a7e 0x8741bd80b317ae 0x2ce3b480411dde)) (q (w 0x25c18a8c511ca5 0x1d3c708919683c7 0x277a18ac0cf043b 0x104380837b8e36) (w 0x10402743f3819e 0x41521f9c0b307e6 0x165c25480f5169a 0xfcc216ce170b2a)))))))) (q (q (q (q (q (q (w 0x33c05987010082 0xfce6e482e28167 0xc560208315009d 0x3a243e3877120d1) (w 0x384c18a80392326 0x1042ca84a90a52 0x2ce06780b3139a 0x1c04216837b009d)) (q (w 0x3b5402080cf0166 0xf3438c87ba8083 0x2ce2a186d0809f 0x39fa067cf131931) (w 0x6cc83940b38166 0xdee2b7854e862b 0x1a644c0407780ee 0x1a548bd898288cb))) (q (q (w 0x3dcc1b982191302 0x2cc7db83d70ede 0x2ce2f885ef007e 0x119e01584351b9d) (w 0x1d3226ec67d0a79 0x2d6a280c3e91fde 0x1dc43dc8501054a 0x1dbc7b984dd0f5a)) (q (w 0x12d420f879b1f6e 0x15bc82b8af50922 0x1da42a685551b9e 0x104233852b0166) (w 0x1e6c74644678bde 0x119c7a28b8f15ea 0x31243a844678166 0x1dc4280c8e71202)))) (q (q (q (w 0x3dca29ece510a53 0x14f4746454f8ede 0x2cc02084671df2 0x14f6229842088cf) (w 0x17fe26184bd0c01 0x2ada32ec41f1719 0x30ac78983e91136 0xa943d684048d33)) (q (w 0xf3432e84dd0682 0x1244740876f0d32 0x447c02e905702f6 0x45a405985f10aaa) (w 0x3edc3b4804108ce 0x1ef446546998a86 0x69448c897f1202 0x3c171854f0ede))) (q (q (w 0x119c34c843121ee 0x1a663b880b30082 0x29f234dcee70f35 0x246448088ad0586) (w 0x193c0d981d3174a 0x3f4c36e818e8d53 0x26044c1906712fe 0x1dc435489ab130e)) (q (w 0x11bc23d802f0d36 0x10d47a2855101f2 0x1a64896807d0a9e 0x1043b4846722d2) (w 0x17c42f7803f0166 0x1a6c36a40b38f6a 0x2cc4c244678f36 0x1b7489340b38ed2))))) (q (q (q (q (w 0x24044bf892f1d9a 0xe6c4c089830c2e 0x43f41138e5106e6 0x1dbc4d5877109ae) (w 0x3ec6e78fe915ae 0x165402089eb0b2e 0xf148d0454f8ed2 0xc5483a469986e6)) (q (w 0x1dbc4d5854f0d32 0x373c7f490fd044e 0x3ec4f580410ed2 0x1da44c280b30b2e) (w 0x1dc47898cac862b 0x153e4dc8e510aaa 0x65a34cc3150082 0xfc0e581a50446))) (q (q (w 0x12846b684dd0f4e 0x44b44dc87691352 0x165474085550082 0x41d2354c5970202) (w 0x96c26e871783ea 0x89c0d384f105ba 0x360481e800f096a 0x3a0408086a9005a)) (q (w 0x26e42ca8597225a 0x2cc18a876f0082 0x1a6634c86d10ed2 0x1dc434d89b11959) (w 0x1e6c8b490fd04b2 0x10434c80b31ca2 0x1c5c15b469b862a 0xdcc12d82dd078a)))) (q (q (q (w 0x43f46c08227034e 0x1a6434d86d11fd2 0x1da44c283150166 0xc567599122856f) (w 0xc5234cc34d16dd 0x14a234dc0410166 0xadc87b8e511cb6 0xadc74680410d36)) (q (w 0x153e020854f0d37 0x405416e81a52261 0x3a2c26e46a98682 0x3b0c3dd87e50d52) (w 0x225c2aa8e810076 0x16542cb912d0416 0x10434d89b90166 0x1dbc3b4854f056e))) (q (q (w 0x1aa687b84668a9f 0x26044c1889b12fd 0x1aa47db85950922 0xadc34d876f086a) (w 0x2614020854f0166 0x44ec02040b38ed2 0x31c2a842b78166 0x12343e3812102f2)) (q (w 0x1464278861d0c3e 0xadc56b80a50076 0x165c70985950da2 0x10405985e70ace) (w 0xade4d78c988167 0x24dc48483391169 0x1dc415bc2b71242 0x32a22a7c05d1ca2)))))) (q (q (q (q (q (w 0x15bc625854f223e 0x1043b4854d0aaa 0x35dc059454f8166 0x417234dc5f10bde) (w 0x373c007802913ee 0x15342b785551962 0xa9458a84028d53 0x137435482b700f6)) (q (w 0x153c2f885ef0ed2 0x174020854d0ade 0x415c32e8e810962 0x1c643b7869b0aaa) (w 0x1ee43b887ad0166 0x12c4836407b93c6 0xac01488910db2 0x153e1d881e2856f))) (q (q (w 0x1da426e908f13c5 0x197401780b30082 0x415c25884a91d02 0x45a488f912d0aaa) (w 0x2cc020876f00f6 0x78c67d407b8d36 0x2464456890103c7 0x10226ec98312e2)) (q (w 0x197603d8315862a 0x1a6e01c874f0209 0x1dc47ca90d71725 0x3c3b781a70452) (w 0x44b4017869b13ea 0x12a432e9169223e 0x273470b85950b2e 0x1ee03d80b30082)))) (q (q (q (w 0x24644c3838720f1 0xc84231465d91ce 0x118e45b88f11216 0x273c3c987b120d9) (w 0x10c42f885ef19be 0x2e4a354c0410166 0x312c35487178ee2 0x1aa6059807b1ca2)) (q (w 0x41743a3c6af1ab9 0x17bc4f18719001e 0x10c43548c4b0be2 0x1aa6059807b0082) (w 0x14a20f9c1f3005d 0x2cc0f980fb19be 0x165c03d8041086a 0x1d3635481f39ca2))) (q (q (w 0x465401f874720e1 0x337c017874d0166 0x1d1e020807b086a 0x41f451c835b07f9) (w 0x95c12c81970a02 0xadc353802f02f6 0xfc3b8822f0e32 0x10c40599195001e)) (q (w 0x1da4020807b086a 0x19721adc7470e9a 0x17472d465d95b6 0xd6232ec9850cba) (w 0xd6610882130556 0x118e56d84dd08c5 0x23421acc1a306b1 0x24040de889d03c6))))) (q (q (w 0x78e56d8ee11232 0x78c1ac847d0aa1 0x25fc23181b3130e 0x10d407080dd0252) (w 0x464c3b4865c83c7 0x1041ad87710e9a 0x21c0f143598166 0x384014898506b2)) (q (w 0xd6c8c9800f0ee2 0x10d421880b30e9a 0x10403d86a90ede 0x2cc3548f330ed2) (w 0x10f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1080933733517140009),(3,2804229396314603143186),(19,224855228514332),(27,222656339492894),(32,140202431127752),(39,9445881512851785916591),(41,1144050660432199899),(42,106663500767381),(44,12215083159),(48,123153826062439),(49,7971197447013810799893555345375254),(59,959377234703098003),(61,9408920464662441140420),(67,77077876446514717822189714),(68,116558635663509),(69,136904634491092),(80,873798943896707223),(82,129758010237125),(83,1121528813467279513),(88,77077913403060407521378480),(89,1148549862080078037),(90,986405429940093114),(93,7379517376985180348436),(94,14315105791298295660616),(103,8265006136216093925396),(110,1049465171914481850),(112,999919527491109023),(113,27505866598602031528951835),(119,7121258459103539544200),(126,873801142920011931),(134,1270046982970499095),(138,382841706615603229),(149,1182062007975449688065839053446145451065827346),(152,8523096095),(153,1270064574820999191),(155,3505160629620660584479),(160,9187437915495692705928),(172,18611159567476680676047782345984671769),(173,436900847075991583),(192,1053968769528283263),(199,6715371508047794724962),(206,562985691710423069),(214,1117025214377279707),(215,9445746396066469241033),(219,495453140527947811),(223,508963939410108451),(228,5963285945831437142467741565132808),(234,9187518980837935972488),(235,129758144454851),(242,1121522766086627540),(244,6166129849513340479509106300059656),(246,13624737991),(249,631425893449080649251458556084),(251,61662338099343635409797276),(252,70124376051731828506411144),(253,140204713058539),(258,9371999958214516793416),(259,136904298897604),(260,7822284278447064465472),(261,8191340774156578275486),(270,140203504918715),(273,999919526350282923),(278,1148531167227830430),(279,1058459173606678686),(284,8634112159975696490590),(287,1342130966160039973),(291,508967238012370989),(303,3320756231030534529047),(305,68725651382341),(307,1008916276217372744),(309,33852911673072115048087580),(314,574473698252265855907775398024),(319,131404391735471),(321,616564265748172723577484288193),(327,1053968770065154216),(332,9408924974309650948283),(335,127006478950494),(336,7121298997547902541984),(339,72846340749794557503545480),(347,5111761503278835152553316984266898),(348,10625756950164750401559),(360,468421095658692678),(368,72544183289037726178861150),(385,139652943577143),(394,9408839397119966609588),(409,83568588398613),(412,35738087776281),(415,105565599555694),(421,120409275457695),(426,139653010849862),(444,139654084771951),(445,959377234703098004),(449,9150157052351189786665),(450,418867204697006109),(454,3136239257296285614109),(460,22971952030670855738851356),(467,255039224581533808241873838098),(490,1080992568865448033),(494,7969853728537095381128),(499,572025878663045185),(500,623994323835375603601286045798),(505,837769048171569300),(506,8302034751046783852729),(507,5192893617573409751573961408782527),(509,111613651992722),(522,12027736557651680100423),(524,8781708647058667815099),(526,119860593516741),(531,50583239761987),(534,8892402629446834282655),(539,1144051210657808608),(542,130306356609221),(544,9445746397715535241369),(546,69824491937865),(556,113263121064133),(557,139654084772064),(559,574473699137817675431224557704),(562,1053901693009870890),(563,9335133493864154177684),(568,76170813146918422050193510),(572,12550750271),(575,128658296529007),(576,1058467972920918175),(585,32342123319906909152313362),(587,33854018603831621241389086),(588,927847638929727662),(590,8892389116999288537254),(621,508966138500866127),(629,8560262141533687939208),(631,9445818463007429746864),(640,864793395251806360),(642,563003286044123209),(644,572019281593278541),(647,633902378027445689815859151030),(648,2271887396154256138207128837144584),(660,1148523470579466392),(664,216059739791394),(665,53881774465043),(669,218259165700130),(670,1040442578087477443),(673,17114833119),(679,7890156948443425664128223048777753),(683,8389304349),(685,373837805493084198),(711,562999986905235482),(712,1906771832616264286537480967405586),(716,120409073991839),(720,436900847008981065),(735,9445746380113348837400),(744,314474552489445781036144640044),(753,866596112205286806848750731286),(766,113262651236539),(767,53332622811205),(777,72846451614928575923609761),(779,12215287859),(781,8523382158137434161310),(786,16711901396),(793,29017208394613598349262876),(795,959373384130699413),(803,102815948365978),(817,4575283480918569091100),(822,119309159661721),(831,9445602263283455598752),(836,38387416644891793995292722),(840,90069069184355891866329122),(844,65289410719595254227607702),(845,77077691956531789508599954),(864,58035302102285563032125462),(870,139104396091548),(872,138554573168874),(873,71939757002459145424207920),(894,69825901322319),(901,72846488535439421625344175),(904,1148547663124029610),(907,140200618967192),(909,1085498367852109997),(910,571992890495352857),(916,970579147049810382149361827918),(923,495455339820146730),(927,9445881489758954455199),(930,1153061708313116735),(932,8892398120349648748704),(935,1148547112294113455),(936,100065759182901),(958,1787965339641208866),(960,100067638968382),(972,9335137974922450960537),(983,72846340749793457857699976),(985,1135030265628328122),(990,4464575990479360286761),(996,16980582641),(997,16980582625),(1011,213859441066002),(1012,414377900465627161),(1013,216058464321554),(1014,22971951976621062603735068),(1015,218257487577106),(1016,220456510832658),(1017,222655534088210),(1018,220457182003228),(1019,224855362748446),(1020,314474552046647362073450242092),(1022,3252489),(1023,27203708975719462916685852),(1024,38388006958741292705030174),(1025,217708402933788),(1026,220457316237342),(1027,222656205258780),(1028,3186967),(1029,213860246470686),(1030,9445602264933326889115),(1031,217708537167902),(1032,8707732500335073534116),(1033,3186987),(1034,8892199942721839112352),(1036,3252501),(1038,1541641414099589639752234892959762),(1039,3219749),(1040,153387106943006),(1041,698093680531562549),(1042,3186971),(1043,3219739),(1044,27203266064685767975985170),(1048,3318049),(1049,8892389092256921264297),(1050,3252517),(1052,3219787),(1056,3219805),(1057,3219821),(1058,1346600480524247074),(1059,70727768735069863544283186),(1061,167680758104094),(1062,15905824828),(1066,51682549882911),(1068,23576414949485369715179550),(1070,76169411023215539998654567),(1072,873797844385079445),(1073,3252549),(1074,213310087823369),(1076,3187015),(1077,3252551),(1079,6174711828),(1080,130857655943341),(1084,9335119983613484277913),(1086,1058466322244468931),(1089,3187039),(1090,4169256927623446454313),(1091,38084705520614419095470110),(1092,71032472549158379721228440),(1093,102263104725047),(1096,9298240007917838893258),(1097,3136216739298148761625),(1098,68723503636517),(1099,8191340774156578316474),(1101,508966138702258250),(1117,594281344819634416248291901576),(1121,6044420523312590522178867751460883),(1122,77378373754329416634466457),(1129,117110136447129),(1134,9445746397715199697053),(1136,1787985683558973458),(1137,981883681323606068),(1187,1080973869852729447),(1236,112161730027669),(1237,136355549855849),(1238,1116998272918429749),(1241,8855473099851233566804),(1242,864791195288543289),(1243,986394983572717723),(1244,959377234703327385),(1245,65288746528717261354745992),(1246,7084387493899240202298),(1247,215509513912350),(1248,2877989338365145890834),(1249,31132717844420014532444178),(1250,986402131136774339),(1251,68726725025845),(1252,69826370822199),(1253,1148538315395580050),(1254,140203504918735),(1255,139104127639708),(1256,22972025781609006702493714),(1257,210472778704296257388619669522),(1258,1062978719374139562),(1259,14351949731601798414357),(1260,508965588745117734),(1261,216059135492124),(1262,2878034374362090684444),(1263,1058467972921122988),(1264,842269348995563683),(1265,140202699612334),(1266,23576857711881583510011934),(1267,3800308533151081578537),(1268,279253966913945625),(1269,122060489056403),(1270,120409073901722),(1271,828761843413196851),(1272,3800380596242677555223),(1273,140201558532283),(1275,9298240007367009075354),(1276,100062135492667),(1277,130305752391836),(1278,927844339186753694),(1279,1076469725167837367),(1280,1085496718316355754),(1281,132507192058014),(1282,1071985917487964323),(1283,562982392772861988),(1284,6912958543),(1285,179775386009630),(1286,468430992672702543),(1287,68725987041340),(1288,9445818439364506886304),(1289,69825498669118),(1290,140200686084250),(1291,118761551667395),(1292,68725651284027),(1293,14227636244),(1295,77380144655278989221634208),(1296,8523751503),(1297,8523497551),(1298,932357836096700611),(1299,69826572542014),(1300,8523472958),(1301,9371950397727291392174),(1302,118761551667401),(1303,572015983460925478),(1304,69826572509246),(1305,69825901346895),(1306,8523489359),(1307,69825498570784),(1308,113262516822174),(1309,8523620414),(1311,128651384201310),(1312,53332488708122),(1313,508960090515644448),(1314,562984042241630234),(1315,7121298997547902509216),(1316,77380144655278989020307616),(1317,495453140528414793),(1318,544997684500291657),(1319,69825297129527),(1320,69825498456119),(1321,69826370871351),(1322,69825498406967),(1323,53332488708128),(1324,72241877839983394625495176),(1325,77380144799411770624581785),(1326,68010047216050380687458440),(1327,77380661380308926490812592),(1328,2693476858882863341588),(1329,2693463348083981230100),(1330,9445746397715736567965),(1331,16980517057),(1332,14228742341),(1333,68725651284021),(1334,56631157735497),(1335,1153027619291398207),(1336,1139539910489088153),(1337,213310356422684),(1338,544971292999589924),(1339,46733808017433),(1340,265743167897444377),(1341,817073675336435017756311044138),(1343,45084674809881),(1344,30830043577578349324943378),(1345,1121523865665151129),(1346,26106028066),(1347,572015983528304678),(1348,4169450606599229481008),(1350,138553498181652),(1351,8523726945),(1352,8892344059559786487977),(1353,986402131472122012),(1354,16040058974),(1355,69826572542046),(1356,6174711876),(1357,4169459615997977174057),(1358,51682549882905),(1359,436900847075991577),(1360,279805884750127966435708051464),(1361,508960090515800137),(1362,4058752127208773836841),(1363,7969930299079226622021),(1364,74961259993875254596665493),(1365,117110136406163),(1368,508965588745117766),(1369,76775645045663053291151562),(1370,69826572509278),(1373,51683153862681),(1374,68727060914268),(1375,56630352355350),(1376,31132717844423863964196914),(1377,4464607518426470539319),(1378,69826370871355),(1379,56631157809225),(1380,16040583295),(1381,7121298993149453263001),(1382,69826572173359),(1383,4169450606598088564777),(1384,65288783480752204265234568),(1385,270248416993779748),(1386,23576045938027306682605586),(1387,128656686538949),(1388,31133492747287097298370578),(1389,102266796671027),(1390,77380661380308926557708457),(1391,441402796966109239),(1392,2398342472750273544230),(1393,292766415130648614),(1395,8633941019887496151101),(1396,51682550095951),(1397,4685909893919564898329),(1398,8523333663),(1399,8523276319),(1400,68725987065885),(1401,56631157661718),(1402,131957302050973),(1403,864793395251372126),(1404,864791192536989755),(1405,855785096552431639),(1406,72846562326919315621159088),(1408,119860995194963),(1410,123156108107928),(1411,71637414930178279128506504),(1412,129205368479907),(1413,69826371133531),(1414,69826169856094),(1415,8302034751047589240992),(1416,495453140528062499),(1417,9445818439365110915232),(1418,1008928922883293336),(1419,68726725288027),(1420,855786745148768419),(1421,60755311598650549368701076),(1422,1058472919582498986),(1423,70126220681077910527270934),(1424,1153058407294771353),(1425,51680737910809),(1426,129205368479919),(1427,8523206504556082290853),(1428,9445818464106941358256),(1429,7822257256849300242490),(1430,1008926177526521949),(1431,68727060914236),(1432,8523571270),(1433,873802793865199775),(1434,3431364644477501587485),(1435,4611938249146934468633),(1436,69825498431519),(1437,69825498374175),(1438,499930348655099951),(1439,1013423178809458849),(1440,68725651185693),(1441,68725986730013),(1442,97926828689898649003040776),(1443,954852741670437013),(1444,463910897484898329),(1445,129205368479917),(1446,132507057873052),(1447,109959283810407),(1448,132507192090782),(1449,14966808735),(1450,8855491124150112944236),(1451,77379554418017075342016686),(1452,65289410679062857581273236),(1454,1035933479895220392),(1455,72846340934452039373889689),(1456,2804229396314603225116),(1457,9445818460807802511536),(1458,77077728922101723442667667),(1459,614091105568215146606508966081),(1460,1035927981531652261),(1461,4706088536082561923127191480361096),(1462,4706088540918339015584700628803736),(1464,8633891473697612832933),(1465,136902151151780),(1466,76171182144862936817508547),(1467,1071986469458288813),(1468,8855509141296394911912),(1469,981884784526180375),(1470,123159933067357),(1471,131957099831405),(1472,136347026006057),(1473,65289853509024612403929224),(1474,65289853509026811628535944),(1475,139653010940079),(1476,9372026984762097533151),(1477,69825297080375),(1478,126458804101314),(1479,1004404981955256466),(1480,8670983146620136554655),(1481,105565600006296),(1482,1144019870682701883),(1483,122607761555607),(1484,122609439637699),(1485,1058468521871622306),(1486,1085498367852232860),(1487,8892402629444485013660),(1488,131403384914083),(1489,4464440855001540362265),(1490,819747501359702073),(1491,51681744576537),(1492,117110337872029),(1493,72846562344929316084162736),(1495,129207717552335),(1496,4611978784842518552624),(1497,8560293671679284551816),(1498,8781713157803979694253),(1499,279255616248537126),(1500,139653010899039),(1501,1071985917353828522),(1503,105565599555647),(1504,1008898684031033397),(1505,864790095776915513),(1506,32039412254177979615526942),(1507,75263934175138629668774024),(1508,23576414872910430543740949),(1509,15034171487),(1510,2292152473993411371787285275279383),(1511,22971951954095916701679640),(1512,2039862),(1513,477902285929710938192144564304),(1514,481941790480883765),(1515,2089062),(1516,152287461081116),(1517,828761848849703060),(1518,38386272807148185243189276),(1519,4685981958660092715049),(1520,2039910),(1521,58830784970802),(1522,571989592027619350),(1523,67706930308417389077921940),(1524,4169256928722958065705),(1525,69826572148783),(1527,1153027620231053345),(1528,68725986828317),(1529,53882177216562),(1530,58829979541554),(1531,270246767524782099),(1532,109962438058089),(1533,633898146602654634422681567400),(1534,69825297129531),(1535,2097276),(1536,213860716535842),(1537,123157517164603),(1538,2089014),(1539,1769967986112372780),(1540,8855473106448706035808),(1541,31133492661720353645772818),(1542,128657827389637),(1543,139653010686134),(1544,1315105519970877477),(1545,3837283095438514528281),(1546,2576175530366135190105703913529388),(1547,31434764786843090300485657),(1548,815247751231381667),(1549,35737819324447),(1550,4169256928723025199151),(1552,105565599539308),(1553,6308929558),(1554,1071986469458256035),(1555,136897720999995),(1556,131957099847791),(1558,69825498677327),(1559,50583239565331),(1560,45084607799346),(1561,164382223220766),(1562,31435871780643095672332324),(1563,8191340691134322532402),(1564,83419239239165634297397269),(1565,9371810782839703584831),(1566,113262651236535),(1567,102266125508775),(1568,1967604204936641326886743726850066),(1569,572025879736836155),(1570,8634085102639039438944),(1571,1866192156918382974767007470419986),(1574,1008922873152626741),(1575,98531217803721369717325846),(1576,252231819058339862),(1577,8523669583),(1578,7449755727),(1579,4612194985665399988265),(1580,508965588745117775),(1581,1080956278068961333),(1582,92367097372725),(1583,6308454419),(1584,1541626556098776884667132072394770),(1585,10256813081834014621720),(1586,4132561623149539852316),(1587,130305014317181),(1588,16980517089),(1589,1342132618984276011),(1590,21104029974469335514477812982061695000),(1591,2804103279580172009500),(1592,6308405267),(1593,9445746381771073061017),(1594,29017651170518961221894172),(1595,1765463286167887918),(1596,3136216737648679919641),(1598,283757564930498568),(1599,2693476858882863341590),(1600,23576414872910430543773720),(1601,563003285842649141),(1602,1499238),(1603,69826572574774),(1604,981853444753547317),(1605,77380144857966262831554733),(1607,7121285486198861906070),(1608,38388006895683750760767516),(1609,986394981894971547),(1610,9445602263283522724000),(1611,38387859384773308255117337),(1612,8265006136216093392916),(1613,562984042241605677),(1614,37056611910404247012571990770710708360),(1615,130857723322411),(1616,544964694721716244),(1617,1085491219281576092),(1618,4686035980413936533557),(1619,14698496159),(1620,16980467868),(1621,423388948615307290),(1622,8265006136216094154808),(1623,986394981894955163),(1624,98966449619093),(1625,54432134479939),(1626,77380144704820234792730780),(1627,1008922877649961085),(1628,53332622811168),(1629,2576106208444534757723646439161880),(1630,1053954476615459010),(1631,6693457640906494178224127781388314),(1632,18611159562524920518906271691882987548),(1633,3579091738697908314141),(1634,131407411994782),(1635,4685738737890257944601),(1637,4612231016109069262903),(1638,105565331120222),(1639,69826371084367),(1640,6308929606),(1641,31435871623017108714364936),(1642,6308798531),(1643,1144037462735388731),(1645,50583642480708),(1646,802219301670082655317312184386),(1647,117111478526105),(1650,77380144857966264442167465),(1651,13624737989),(1652,118761551651016),(1653,4095645589514247020552),(1654,68727060570157),(1655,68727060521005),(1656,14315236404484656144428),(1657,4612194982365254492201),(1658,68725651234845),(1659,68725986779165),(1660,8301940156211544694937),(1661,1747465382480584763),(1662,495453140528382022),(1663,495453140528382025),(1664,140754468872348),(1665,7969952739552263577650),(1666,1765463285496799278),(1667,106115020128409),(1668,1062978718233215141),(1669,28714792440736857998065692),(1670,77379554463061318086918296),(1671,445889352217042980),(1672,37782916792067182656290881),(1673,117570913942362951726284822),(1674,4611978783192714027033),(1675,4464621033074113126441),(1676,1067481767097942170),(1677,9372026982010365329502),(1678,130304678666394),(1679,436892599262306329),(1680,9445854494552757969056),(1681,126457663250629),(1682,72846340934460285912662152),(1683,382851052867067929),(1685,3800349060048760324114),(1686,75264524574546076341141640),(1687,463915846495297561),(1688,138554371817629),(1689,117110337872025),(1690,119989688071918282883874857),(1691,1144028117624897718),(1692,9371900852631214473310),(1693,62129588461641),(1694,4685981960860727042096),(1695,34155991619645370628620324),(1696,57732997009081030029770888),(1697,139653682086112),(1698,571987942693027887),(1699,68725181423645),(1700,869295345141883030),(1701,68726724976693),(1702,16980385985),(1703,508960090381574217),(1704,69826572460111),(1705,5704753181),(1706,5704917069),(1707,69826572312638),(1708,69825498406943),(1709,4543794605697329732208646329409672),(1711,68726725189709),(1712,6899505672515987587135),(1713,6899654294052537065554),(1714,4706090994732827617749172052443158),(1715,68727060471853),(1716,698225990808482368784529850389),(1717,571987942693027871),(1718,1035948324577435847),(1719,1751970081485447198),(1720,9187564034978299257016),(1721,70729207945965710945304730),(1722,106663836426386),(1724,9372022455321329320094),(1725,4058752127208774164559),(1726,1058450378587496602),(1728,1148539965468532911),(1729,68725584338964),(1730,68725584339004),(1731,831929559901820997195992203296),(1732,960675323987496034489292357664),(1733,270246767524896803),(1734,2271870064389243246587864055808030),(1735,83569192640567),(1736,8855491103258720591966),(1737,218259971137554),(1738,6577365042),(1739,68725986992196),(1740,6510305302),(1741,8523571262),(1742,8892393605753562800324),(1743,213307940339721),(1744,8707921618526691352629),(1745,77380144857966264442429647),(1746,8523571222),(1747,8892402629997261094961),(1748,69826169856062),(1749,139654688751808),(1750,68725584175133),(1751,6510305350),(1752,56631359135817),(1753,69826572542043),(1754,10403119255),(1755,1062978720179380399),(1756,1121528812863496361),(1757,9187564039926101582008),(1759,7121298996997744017558),(1760,5503574038),(1761,69825498677328),(1762,69826370871327),(1763,9445602264932790018197),(1765,932356736383549611),(1766,4543787174429467893747834472808596),(1767,7859218306689590853778),(1768,8523726939),(1769,130305551278274),(1770,34155032438498081972142108),(1771,1135039063197196380),(1772,436900846606229533),(1773,4132561623149070090268),(1774,1787975785739903027),(1775,1040442028197167250),(1776,8892344072204908503200),(1777,623979815102181679475158564902),(1778,918840439003775129),(1779,37782510959185164251922488),(1780,9445818456959444754633),(1781,1747465382480543803),(1782,69826572066863),(1783,8781505959783715618859),(1784,98532140231007493773918274),(1785,999919527021494459),(1786,6863008519275973943350),(1787,106115154485396),(1788,9298212978621948969053),(1789,23576045938032805247467550),(1790,70126184012814281074090120),(1791,118761551470745),(1792,7010605021207184343207),(1793,4706088535477877643381044008992904),(1794,16712024256),(1795,563012083009724501),(1796,56631157760073),(1798,38387416644909388329082962),(1799,68726725288021),(1801,17114833121),(1802,490928097672495149),(1803,129207516225731),(1804,72845197051658138817970329),(1805,122060489056415),(1806,7822288781497741836434),(1807,68726725025851),(1808,69825901084719),(1809,3136216739298148646937),(1810,69826572116015),(1811,130857655181387),(1812,1058448727910678691),(1813,562996688169050185),(1814,562985691307679776),(1815,31435871780657390867111959),(1816,68725181521949),(1817,51682549948447),(1818,69825297268767),(1819,837759151493054619),(1820,4686035994707789045816),(1822,572013783632461897),(1823,69825901322313),(1824,999919527625449646),(1825,572019282062999599),(1826,140754468872427),(1827,131406539481295),(1828,59929893904416),(1829,490928097269751840),(1830,116561924382917),(1832,17114833089),(1834,7859218298442515480729),(1835,117110136406169),(1836,1071986469458370723),(1837,117111478493332),(1839,9187564043775398912153),(1840,3837197517698202148902),(1841,563012083009462325),(1842,69825901371471),(1843,382838957366747161),(1844,55617340003330373889319048),(1845,878304192523108507),(1846,54432000286740),(1847,810737553594581141),(1848,69826572542049),(1849,572025878663094352),(1850,12349513749),(1851,571989592027619366),(1852,2039934),(1853,70125113998057619821199513),(1854,574473699432992604957456220296),(1856,131956429430987),(1857,9298240000219713241181),(1859,8634085149369223168093),(1863,842272647731691668),(1864,2576143350272859847990536810676254),(1865,123710025195694),(1866,71637525768281353465749659),(1867,1004412131129745566),(1868,70126220762172394527023240),(1869,31132533394994226776055830),(1870,864788446912536744),(1871,873787398823288983),(1872,123159329726664),(1873,101716705083529),(1874,114905475432540),(1875,8523323606392395554974),(1876,53881573171255),(1877,53881774497847),(1878,140201558548671),(1879,77380144848943669944123561),(1880,72846562344937564031951017),(1882,126457260343401),(1883,120409073991837),(1884,14698406047),(1885,8781695141206178521257),(1886,68726725238869),(1888,864779649745617045),(1890,1148550411030372527),(1891,3800470672084522426409),(1892,16980582593),(1893,860289794953273506),(1895,36573806423938775883669559),(1896,9445602261084432310432),(1897,8707921659766498492578),(1898,2089080),(1899,1013427027838517396),(1900,999919526887129244),(1901,1139541563380416668),(1902,106115020071065),(1903,1067454278904684692),(1904,8486511180289757937703),(1905,76169411005200038822821908),(1906,9372026958920352137279),(1908,292766964684890131),(1909,8486367065098930667583),(1910,1085494517682479270),(1912,986400481130938523),(1913,1058466322647072955),(1914,32946032777861764011687964),(1915,126455112474729),(1916,117111478493331),(1917,8265096208206829166646),(1918,104466155413667),(1919,12483739699),(1920,38387527320874626991898654),(1921,74961259993873605262114980),(1922,17114833137),(1923,8043640706481939251346),(1926,69826572410959),(1927,101167217844387),(1929,864791194214801465),(1930,5704826902),(1931,130304880107693),(1932,119860995276870),(1933,72846562344937562890952873),(1935,6789217065226944659604),(1936,123709353566356),(1937,1080961229026295973),(1938,3800349064997703630871),(1939,9408924972110560370878),(1940,161083554103324),(1941,633898146676441610717519790248),(1942,9445818463005819003055),(1943,106115422937242),(1944,113262516986039),(1945,129207516225743),(1946,58337459986447837324140680),(1947,1157548814259364036),(1948,14351828114618972332050),(1949,8855446054064213532768),(1950,70125519893996081396629640),(1951,8560212598639050645640),(1952,8892402629445357707420),(1953,7859195713916340969522),(1954,128657558904986),(1955,72846303896839356083912840),(1956,77378373727311667630825632),(1957,562982392571445274),(1958,481942341645885481),(1959,1765453939111059511),(1960,9298194960917522522197),(1961,1053941830285353125),(1962,8892402629446632571036),(1963,32946106618881253572853788),(1964,32946217245302501107204124),(1965,11476992165),(1966,29017651170518961557438492),(1967,8634062623128440471701),(1968,76171477301774766407581816),(1969,123159530414173),(1970,15033909368),(1971,7822234733904502423698),(1972,15033426015),(1973,1144046262452797664),(1974,1058467972921016478),(1975,17047478463),(1976,633898146676459625116834734236),(1977,15705358435),(1978,1144046261780742239),(1979,1035951068121186399),(1980,1144052858850607199),(1981,9298113878537412771938),(1982,136901345747107),(1984,1053968770064703592),(1986,9408303391238873473047),(1987,123159530414188),(1988,117110941851801),(1989,17047478334),(1990,116560715472954),(1991,106115154485412),(1992,131955623329875),(1993,481942341645951023),(1994,77077507286426321207722147),(1996,8633913994991197044797),(1997,100617462063273),(1998,122060489220301),(1999,72846562344933714600403120),(2000,102265185853589),(2001,64382827035356422594650261),(2002,986407079945781434),(2003,129758144225455),(2004,1080990369439539262),(2005,128651384119358),(2006,8855392018564662444091),(2007,7600900822769125843102),(2008,860290344910356643),(2009,105561236906037),(2010,139654083698785),(2011,138554573144173),(2012,105564391481393),(2014,105565196886077),(2015,9445818463006825767088),(2016,9371783728252764823613),(2017,131957099831356),(2018,481941790682210359),(2019,1053925882802397207),(2020,123159530414140),(2021,100063678767145),(2022,99517144965268),(2024,1144042963649233000),(2025,106115020169364),(2026,986391134409572499),(2027,8633941019887630368831),(2028,959373385405841557),(2029,972894630520987810),(2030,122060489162949),(2031,815237854552834195),(2032,100067638714425),(2033,9371765743541136859193),(2034,8633977006901663948838),(2035,8855473085557985108026),(2036,999919527021469858),(2037,100065759666233),(2038,873787398487720084),(2040,9371999958215322099796),(2041,138551350755387),(2042,100066833408057),(2043,1058467972921122978),(2044,105565599539292),(2045,106115020202153),(2048,837753097467387927),(2049,105565196853305),(2050,824258248953856148),(2051,7822243745501468131474),(2052,139653682085999),(2053,4464575970687882510377),(2054,8855491097757337100342),(2055,9297978736455878926361),(2056,131407344656581),(2057,71939277558298949392384158),(2059,1062954527165358244),(2060,71939388288306286689861830),(2061,1080992568865448047),(2062,105565600006207),(2064,9408924974858399916207),(2065,123158188703871),(2066,1080992568865448030),(2067,584366036224037859825062043808),(2068,100064081854523),(2069,9187491964738602213512),(2070,101167217877161),(2071,123709756498079),(2072,1053945128685944986),(2073,128658296528990),(2074,105565599555678),(2075,17046552670),(2076,104466155446445),(2077,139653682086111),(2078,986399931912011934),(2079,1085480772847411358),(2080,1144042963649167542),(2081,1144019870952112222),(2082,122608030015637),(2083,109959283875945),(2084,7859231816388424515733),(2085,837769047500374171),(2087,128657893875825),(2088,3800380598991456624663),(2089,864793395117137981),(2090,589330793994154389098380648603),(2091,120410080755861),(2093,8892344072204908503199),(2094,8781713157804248031390),(2095,756674562896650293),(2096,6715425559486774337590),(2097,76171182144862937220243660),(2098,9298276011422801395820),(2099,8855301948775836131449),(2100,9298239982625782939769),(2101,9298276037811483656374),(2103,9445746397714729656473),(2104,1148547663123570861),(2106,779216205366214819),(2107,139654083764327),(2111,9371981919625543467102),(2112,8855473085561676226654),(2113,1144046259231178855),(2114,102263104979009),(2115,9150593983987880329397),(2116,139650460467310),(2117,819738703185780789),(2118,74960485185585962558881940),(2119,8670843509190077784210),(2120,7822284278442500808763),(2121,3800349064997367988247),(2122,8855301946572114747451),(2124,9445818439364909588640),(2125,77379517465980482560008347),(2127,9445881514500852031647),(2129,463924642588319785),(2130,9445881516151193452734),(2131,9372081028500267327591),(2133,737844302162181460226912567322),(2134,8486322012608304758866),(2135,5719862355572906663225815044677650),(2136,1035932929870848162),(2137,76775645059171102991540426),(2139,100617462030500),(2140,1008908579635978298),(2141,819738698890780713),(2142,8892344059559182409888),(2143,118761551274137),(2144,129758144192687),(2147,139652204838995),(2148,120410080534679),(2149,12550791322),(2150,8486367067297953923135),(2151,9298167936026860560442),(2152,7822234731705076514962),(2153,8855274923878597517424),(2155,106115020169380),(2156,56630553681942),(2157,123709353795737),(2158,7379562422875380580415),(2159,810717760304193591),(2160,8855473088856519852091),(2164,842268249215500451),(2165,8486367065097252626491),(2167,70125667467950870230540424),(2168,1080962877890748475),(2169,8707921675710759395486),(2170,113811936993429),(2171,1053962722549907605),(2172,99517144998041),(2173,596759038582046463027678879880),(2174,999919527021469868),(2175,14899961931),(2176,104466155446447),(2177,105565331120191),(2178,105561639608375),(2180,139650863120478),(2181,1080994218401947820),(2182,77380661380311125581226160),(2183,9371810782839703797886),(2184,7822284278447064383547),(2185,1080992568865447998),(2186,76775645018617812804952158),(2187,986400481130938538),(2188,6863008542919232012345),(2189,562984042241630250),(2190,255045571884759093871313739806),(2191,117111143178397),(2192,7822239241349198676025),(2193,8191340774156578226328),(2194,16980517099),(2195,60480119693379),(2196,1747465381138309164),(2199,756688308402659385),(2201,105563922063512),(2202,737845512822170671365331714087),(2203,128658296160306),(2204,139104396083425),(2206,8892344075503443386521),(2207,572010485298888735),(2208,8892389109851255054537),(2211,14462756321575989264414),(2212,53332488495135),(2213,8892344059559182409887),(2214,153824911901540238392472745097629421240338),(2215,9445746381770133414041),(2217,1080994217730908366),(2218,117111613096084),(2219,959378334483194011),(2220,126458065911902),(2221,70124486763723117825433736),(2222,113262651203738),(2223,77380144857966262831407275),(2224,463922443565129759),(2225,8892389109847899226268),(2227,16980517097),(2228,117111478722713),(2230,299612622224906452038752550943),(2231,123709353992393),(2232,101167217778845),(2233,68726725288013),(2234,1121528811856863385),(2235,633898146676441619514552549552),(2236,139101845414044),(2238,986376289861664915),(2239,9445854480807251943593),(2240,67707668137630342654156854),(2241,6789217024539913527378),(2242,100065759445074),(2243,16711942336),(2244,8264825944948106477623),(2245,123153825620023),(2246,139653010604091),(2247,309519165554714802313310257175),(2248,1058448727709048926),(2249,9408897943914652590239),(2250,1148547112294269115),(2252,4169459615997977174063),(2253,8634062626977201094818),(2254,138554573168797),(2255,3136216737648679878681),(2259,1121520017173127321),(2261,7084405511049885106344),(2263,864791196093898877),(2264,14966317118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1047288ef90a51 0x21c2f8803f0e9e 0x21a0f1c0b30bde 0x33ea1acc0411df2) (w 0x261c48087510a9e 0x260c4b888e7115a 0x25fc48c8adb06b7 0x1da41ac876f130a)) (q (w 0x17c401f874f03c6 0x78e3b880b30bde 0x7ca1acc0191bf9 0xf345ae41f383c6) (w 0x41c40ed8257050e 0x37f40178019044a 0x374004856f19be 0x14ac3b78087043a))) (q (q (w 0x10d40f18771007a 0x10403d80b30e32 0x8965b2859683b7 0x76c4bf835b1231) (w 0x8744c2877115b6 0x1da40f9876f0166 0x21c07f859683b7 0x78c0598f6d03c6)) (q (w 0x100c554408783b6 0x45a484782e302f6 0xadc3d687b905ba 0x1dc436c825704b2) (w 0x1da438c800f20ba 0x21c2a185f10bde 0x10403d8431086a 0x273a07fc9e30166)))) (q (q (q (w 0x1e6c77c817f22fa 0x76e03e80411ca2 0x2ed40f1c2591555 0x16c2c980f9005e) (w 0x1c643b88ef9172e 0x17c407f807d007e 0x1ec21a80b30bde 0xd7202dc0870082)) (q (w 0x3fe17182df034a 0x273c00780850ee2 0x1da4728879b22d2 0x412c2cb41f38082) (w 0x3c82e86d904b2 0x3ccc01c874f0e32 0x104218843503e6 0x3db4059421d8166))) (q (q (w 0x1ec043805b043a 0x3e5486b906a850f 0x3843b88229034e 0x8741439193001e) (w 0x10c40598f3303e6 0x16c3b78087086a 0x7ce3b4804100f6 0x76e004848103b5)) (q (w 0x76c11281e30db1 0x21c0f980b300b6 0x16e020807b086a 0xe438c82b70d35) (w 0x41a4832407b807e 0x1eac3e390550d5e 0x464c09f87710c42 0x385c4e6856700f6))))) (q (q (q (q (w 0x1da40208e130b2e 0x16c2f385950952 0x15c2a8407b8166 0x1042cb856700f6) (w 0x371a02dc05b0bce 0x1c5c3e282a9079a 0x15542b781232196 0x16c020854d1b9e)) (q (w 0x21e30b8ee280f7 0x2ce6e6835701ad 0x48e19d8019054d 0x8b203dc07b13c5) (w 0x3e9409fc5f10bde 0x10c40078c0d0ade 0x14a20edc07b0082 0x10c400781db027e))) (q (q (w 0x3e9209fc07b0082 0x1d5c23b86d71e2e 0xaa41e681ad0eba 0x1da409f876f0f8a) (w 0x303402084351e0a 0x278c02d870f00f6 0x1dc4067898480f7 0x1044dc876900ba)) (q (w 0x100a067c07b0aaa 0x33c3e282a9079a 0x1044dc817b00b6 0xfc03d911f0be2) (w 0xd72067c5f10bde 0xb7c23b81a52042 0x2e3c7d2904b1a62 0x1da47a291690ee2)))) (q (q (q (w 0x43dc606805b1e0a 0x104218800f045a 0x33c03d85ef0be2 0xf5c1ba407b93c6) (w 0x1dc38b40cf8206 0xfc067804100f6 0x1de2f7807b0be2 0x6b459484b50169)) (q (w 0x1dc3b787c50552 0x1c3c0058769019e 0x17bc2f8807b007e 0x11ec058407780b6) (w 0x30343878fa508ee 0x3e401782a3019e 0x10403b84351e8a 0x17bc2f8807b007e))) (q (q (w 0x19a40d6407780b6 0x74c00c821080f7 0x33e03b83148163 0x2ce0be856f0165) (w 0x82a081c39b0f01 0x4fe02d87c5213e 0x2cc02e80871309 0x21c0818df2810f)) (q (w 0x165c08080fb00b2 0x33c3b4805b1e0a 0x16603b87710082 0x33c02c90f71cb5) (w 0x16428040878082 0x1b5a02cc0870ee2 0x146c52f8755055e 0x16543e2901115ae)))))) (q (q (q (q (q (w 0x33c21a8059010f 0x10402d807b1e0a 0xfa02cc0770ed2 0x2ce2cb81011b02) (w 0x40b4067c3011931 0x13c4244802f0036 0x1ec059851b0942 0x45a42ca876900b6)) (q (w 0x155402e8041223e 0x1c5c03b877100b2 0x2ce02c804122d2 0xb8c16e805d019d) (w 0x3fa487e8771034e 0x1048b480770166 0x2470140cf80b2 0xbc08281a9055a))) (q (q (w 0xfec0d2904a8207 0xf401d810301f2 0x1da43b8908d15ae 0x43dc020843500b6) (w 0x43dc2a8847d0ede 0x165c8b480b3019e 0x10402d807b0b2a 0x2ce02c80770ed2)) (q (w 0x117a067c51b007d 0x40f400d870d0e82 0x205479387bb0806 0x1f1476283c50202) (w 0x40e02089b900b6 0x1d7c24482b10035 0x32d429084cd1ada 0x40c09f88970e0e)))) (q (q (q (w 0x1ec2ca8597160a 0x1644dc911f0ed2 0x16c05987c50082 0x10d4043405980ee) (w 0x1ec03b80b300b2 0x16c78280410ed2 0x100c06483fe80b3 0x16c14c805880ef)) (q (w 0x1d2c13986a6810f 0x337c8b1800e8167 0xa8c3ab41039df2 0x2e4a082cb4d005e) (w 0x41466f8771010e 0x1648a087010f5a 0x16c020876900f6 0xa8c5d5408793c6))) (q (q (w 0x154209fcb4d005e 0x1d746e3855508ee 0x1c0415483cd020a 0x16c3e280412282) (w 0x1ec02c808713c6 0x1ee3b4804100b6 0x1d3c01c81030a01 0x16470b87711d8a)) (q (w 0x21e020805b00f6 0x4fc07c80ff001d 0x21c8b4820b0aa2 0x1da470b85971f42) (w 0x1d3c01c80412282 0x16438087711d8a 0xfa043c07b00b6 0x1ec02d8701085a))))) (q (q (q (q (w 0x16602c89cd010e 0x1642f387c31bd1 0x254a020c04100b6 0x38244a0405990de) (w 0x263202dc97312a6 0x1ee4a389450cbe 0x345a043c6711d75 0x112c7c240f98dc2)) (q (w 0x334461189d9089a 0x260c4c0895512fe 0xa246f740ff9356 0x1042e080fe8207) (w 0x1044aa40ff8ede 0xc3c1d38ac0820b 0x276209fc5390eca 0x15220beca0d20a2))) (q (q (w 0x217c04a806f19ba 0xb243f38d2b102e 0x1b7429687670596 0x1da407f41db8896) (w 0x78e5a7897e81ff 0x17fc0f9c39113b9 0x38c46cb878f2292 0x82e49789711ec6)) (q (w 0x33444c3897f089a 0x1dbc2e0895504ba 0x3fe02080ff1e0a 0x87609680af1901) (w 0x247a112ce5101fd 0x5f4485422d9f5a 0x264431487711322 0x334429689711c0e)))) (q (q (q (w 0x381c4c8417d9846 0x5f60be865312e6 0x2bc226812d1791 0x21bc6118cd10c06) (w 0x5f44ba898b1bf2 0x874301417d87c6 0x2bc44378a0d1846 0x263431489ab0a5a)) (q (w 0x25dc4ca8e83133e 0x1704082822502fa 0x10407f83e304ba 0x2fbc302417d8ede) (w 0x23fc7928be2844b 0x308c668822512e6 0x37e430042258a5a 0x13fc4aa822512ea))) (q (q (w 0xaa40d687710eba 0x5f4533870f0f8a 0x3fc1e6825d0b82 0x45720bec76f0082) (w 0x2ca43ab8f171de2 0x1c3c3e282a9035a 0x5f47b28e511ec2 0xf342f780410ede)) (q (w 0x1dbc04540ff81fe 0x244a07fc04101fe 0x14dc767417d9c3e 0x34ac67e855f0dce) (w 0xbcc0e080990136 0x424418782c3176e 0x3652112c92911f6 0x26c695862d058a))))))) (q (q (q (q (q (q (w 0x23d42af85610132 0x3342143cf8d1236 0x3b3c48042998b82 0x25fc151c44d0896) (w 0x3fc3a78f65050e 0xa6402085c104ba 0x4143b78771125e 0xa9e8c0890a8533)) (q (w 0x2edc0c48c5f0255 0x67464d836906d6 0xe04848830f0586 0x24a44af891311f6) (w 0x33448498c228257 0x62629687670c5a 0x2644491890b0586 0x180c26c821c856f))) (q (q (w 0x21bc6688c230c02 0xadc10ec5b115e2 0x25c415bc3e304ba 0x1dbc14c8e510b82) (w 0x1dc408280ff0e9e 0x12f41c88bd881ff 0x1e3c638860100de 0x29ac2a38af11b2e)) (q (w 0x278a14cc52d153e 0xdf41f540ff81fe 0x29d218acdd513b6 0x151c623806f0306) (w 0x201440d80250b5e 0xfac11e8366804b 0x94539418386fa 0xb0c5db81830672)))) (q (q (q (w 0x202c41580ed1232 0x14b41878115100a 0xc52012c5cb0b9e 0x27c42b0423d822a) (w 0x4fe225844d027e 0x3b3a1abce811e79 0x3fc6c0435ba24e 0x17ec1238c0686cf)) (q (w 0x26fc4338cdd1532 0xa1a123c5cf0fee 0x1dc4296855f0546 0x1043b781051eca) (w 0xc012428784ba 0x962e5839d1d9e 0x25fc14389191202 0xd9c7b2877112e2))) (q (q (w 0x15fc12e876f020a 0x71c28180f8850f 0x18c43f5883b137e 0x1d9c04c809b0c5e) (w 0xe741618ae105e6 0x37640ed40f9861e 0x283489382470ac2 0x1b745268bd51562)) (q (w 0x76e29686530c52 0xa8e48182c3226d 0xa1e1438e51125d 0x19021b3c5cf10a9) (w 0xe9e2b182ed85da 0x26044c18e07130d 0x194c4bb43fb92e2 0x1d3c1fd442d92e6))))) (q (q (q (q (w 0x27721fdc105050e 0x1e3c3c583910d6e 0x38c44b885b10b9e 0x97402089870416) (w 0x25fc50680ff1d8a 0x24bc296874f1ee6 0x1d3c4c080ff1d8a 0x109c1c88cc08417)) (q (w 0x26fc3f5878f1c62 0x172c2e782c7058a 0x240414cc2991b2a 0x24bc4c389711ec6) (w 0x3dcc105897f0cb2 0x1c943a7825d0082 0xfec07f87711d8a 0x82e3b78287020a))) (q (q (w 0x202a1fdc30f1bcd 0x37ac15b83670b96 0x260c48c90671202 0x1dc44c389710b62) (w 0x1dbc105828704ba 0x24ba15bc1050a5a 0x117e4808427861e 0xa1c15b8ec50f65)) (q (w 0x82e07f820b0082 0xa1e4cc86291ef5 0x261215bc1330305 0x97c179420b8416) (w 0x1e3435b86b906d6 0xe04161830f033a 0x244c4ac892911f6 0xe0461b425f92be)))) (q (q (q (w 0x82e3b4820a88c7 0x260c23ed0471309 0x12f65c088ca8903 0xe7448c44dd9306) (w 0x245c75588fe8a53 0x150e18789008a57 0x37022a7c5cb19a1 0x173e40587e70132)) (q (w 0x37522f7c2bb1b29 0x17c6398872f1aaa 0x17ee10580ff1c81 0x2ac40e18247027d) (w 0x240436e89d9224e 0x135c4b8897f149a 0x24bc02089550bf6 0x1c943b789ab0ede))) (q (q (w 0xd42e58224827f 0x23ec4d986dd06b6 0x254c4ab89131252 0x18a429542258e4a) (w 0xa8c48d452b92e6 0x91c61142a38a5a 0x276452681c313e2 0x14b43148a0d224e)) (q (w 0x86c0ed42478dba 0xb243f7887314f6 0x23dc47a87670596 0x18a48938a0d048e) (w 0x14b429582a30dba 0xdbc04c882883b7 0xc410d8c51022a 0x3654317863101f2)))))) (q (q (q (q (q (w 0x240c87582c3061e 0x194c216891b1262 0x1c94112852d03b6 0x1dbc020857f027e) (w 0x4fe226854e81f3 0x260a07cc0f91301 0x112c6ee41db9e0a 0x76a112c64505e2)) (q (w 0x8da0edc98501f2 0x1dc40ed424784a2 0x344439741db9ca2 0xe9437982248593) (w 0x89635b88030386 0x38c41628391188d 0x2f8c7c9878f0a66 0x25c41b389810b62))) (q (q (w 0x892165c52d141a 0xa64718878b0722 0x26044b88f630f1e 0xc3c4c382cb0cb2) (w 0x24044bf8f730082 0x76c07c8105125e 0x424412f40f98ede 0x1dc407c41db9226)) (q (w 0x24bc19288ca81f3 0x3e607c8984844b 0x314212fc0ed06d9 0x29cc3f785cf0132) (w 0x185c3b342999006 0x14b4216cf730597 0x3ec7a98e1c889b 0x104226837506e6)))) (q (q (q (w 0x25544f5820b078a 0x10407f80f90ede 0xa1e143899081f3 0x11367b98eff0ecd) (w 0x1132295cb691cf5 0x1dbc07c81050a5a 0x386c7b640f98ee2 0x113607c820b01fe)) (q (w 0xa6441580ed0305 0xb0c17980990fe2 0x18ec0128cd08307 0x14a45db835b0386) (w 0x25c448c830f027e 0x7ec4aa89ab12fe 0x10422680f90ede 0x2404728892f0afe))) (q (q (w 0x6540ec40258ee2 0x42441c083fa832b 0x4ac48988fb1252 0x3102095c95312be) (w 0x26fc04c8827056e 0x45417981c30382 0xd9c161839d15c2 0x150c29682a7027e)) (q (w 0x25c4497812b1232 0x1f14852412b88e2 0xade0128986854f 0x70c893918f05f1) (w 0x1ca40df82c31e9e 0x276c4df89831202 0x4a43c58389098a 0x16c46cb878f19ee))))) (q (q (q (q (w 0x4fc48c82b7007e 0x26ac4bf810512e2 0x1a14226812b054e 0x3fc07c857f0416) (w 0x3ab43b78041004a 0x1a142bf876f0256 0x104012844d01f2 0x26417c40258ee2)) (q (w 0x173c3f381c3075e 0xb0c5889127150a 0x33bc8948dea8257 0x3fc7998024827f) (w 0x22da012c98501f2 0x1da401240f9a01e 0x3fe0b588c4804b 0x1b743978c591a21))) (q (q (w 0x26cc4ad86b1149a 0x257c4ac89571252 0x943df89868417 0xb2650682c8856f) (w 0x26044bf8a4d0dba 0x3dcc4d58983125e 0x1dbc105852d1f6e 0x17e43e187c70f7e)) (q (w 0xd6e15b8041004a 0x18b414c803322d9 0xfee2968d950c56 0x194c36e82c9121d) (w 0x8b469d82c30d62 0x24ca116c62917c6 0x8b44ca891d1996 0x403470f422d8a5a)))) (q (q (q (w 0xfa411688f711ea 0x2612116c20b050e 0xb265ff828786b6 0x179c1eb827f0f75) (w 0x226a13fc287004a 0x1ac401285e721fe 0x1dbc164897f07af 0x8841d8813687d3)) (q (w 0x4fc31688130256 0x194c0c4876719de 0x24144c582c30a5a 0x1b6c1f48959123a) (w 0x1c9411683cd0f76 0xa1c3b7825d0bf2 0x1043c380250bce 0x1d5a09bc2c904fe))) (q (q (w 0x9dc1c08189909a 0x1c3c76287bb1262 0x76a110c91b131a 0x43620edc95b1d8a) (w 0x244432c844905da 0x14b43148be30586 0x23dc70f88f485db 0x1d74357852505da)) (q (w 0x1c3c3dd82770eae 0xbb63c385f9045a 0x8841768ec51305 0x1dbc06e813703b6) (w 0xa1c164878704fe 0x15fc02080250bce 0x2b9c13b818883b7 0x26543878ec50f76)))))))) (q (q (q (q (q (q (q (w 0x1dbc06e813703b6 0x9fc01285e7050e 0x3f1449041378592 0x25744cb898f1212) (w 0x1dbc020827f026e 0x179c70d41378ee2 0xadc5ff4189804a 0x8860b283ee83b7)) (q (w 0x37743b1844b074d 0x38c4296880307f6 0xa1e35d8d5e84ff 0xade26d8ae90e5d) (w 0x2292145c28b1015 0x391a164c8c10652 0x5e2176c0250bce 0x188c30e81a70cda))) (q (q (w 0x23a427484a1222e 0xf5c2ca80fb06e2 0x272c17687bb0b2e 0x942f38e631faa) (w 0x1dbc01f83e30312 0x9041cc42ed8312 0xa1c39b82bb023e 0x1b745f18abd165e)) (q (w 0x82c49888f70a5a 0x82e35887250f0e 0x82c1e28e470f75 0x17e4020803f05da) (w 0x179c3b8818906be 0x200a105c76f004a 0x2a4a176c6b70d72 0x188c2ca85970242)))) (q (q (q (w 0x1c343aa875d04ae 0x942f381ad0a3a 0x4dc0c4803e835b 0x6240d689828313) (w 0x76c1ad820b0ede 0xa1c13f4189826e 0x26020d6c653061e 0x179c23141898312)) (q (w 0x27e2105c39d004a 0x41448c82a30c52 0x9fe0c4876f0ee2 0x2414161820b1265) (w 0x23ac44988b08417 0xac452480ff1f32 0x2414161804112b2 0x5bc1e7891d0ee2))) (q (q (w 0x943b7909f0e3e 0x296c7e340ff807e 0x6f432d8fe505ea 0xb0c2f380ff119e) (w 0x427c38f86db120a 0x1dc4105876f1316 0x3fe01f8025123a 0xc4c20282b1119d)) (q (w 0x1dbc38f80ff0602 0x82c1e7816f213e 0xfc48e8771120a 0xd6c09b802504fe) (w 0x8b207fc1db0312 0x17e43b887870a1e 0x3fc3b781db0082 0x62401285e706b6))))) (q (q (q (q (w 0x1c341fb87ba826f 0x18e47a782f88417 0x1f9c04c8f1500c6 0x33bc143862b0c5a) (w 0x14b44ca8767027e 0x1dc4482820b0586 0x256448e898b026e 0x135c0ed804104fe)) (q (w 0xd6c07f876f01ba 0x26140c480250bce 0x3fe67681ac80c7 0x4de26284c71531) (w 0x315426d91270306 0x2646958cd1110e 0xbcc0e181c10136 0xc3c16181151bc6))) (q (q (w 0x248c329852d073a 0x242c4c8893912be 0x317c07285e28307 0x18b43f390ab0266) (w 0x204c41287670c56 0x419c0c140e59106 0x15fc0c1c5f90f3a 0x1f0c3e387bf232a)) (q (w 0xfea0c4c041004a 0x67450c8c9b0b72 0x6b684a82c3061e 0x256c4c68907126a) (w 0x1dbc0c4891f133e 0x1f1c3e18063232a 0x62602080250f7e 0x7066aa81370e5d)))) (q (q (q (w 0x33bc29680e5027d 0x3ccc3b8818881cb 0x62603180250bce 0x29cc14c82c70fcd) (w 0xaac20241c18382 0x155c0e083012232 0x1b6c11d91271622 0xf3c0b7909f1722)) (q (w 0x23d4329803f0252 0x2ffc4898f8d1236 0x1e5c3b88183009e 0x104392876f232a) (w 0x70601285e70afe 0x13c0edd09f007d 0x46543cb87710306 0x15fc02087250ede))) (q (q (w 0x54a105c0250bce 0x3e544ea80550112 0x93c12b82e30686 0x100c20082ab04aa) (w 0x5bc027876f0082 0x54e01285e71722 0x4fc072812b20c1 0x17e43ce857f0aae)) (q (w 0x2b6c0948685004a 0x54c4bf86530db6 0x82c3db8105007e 0x2ffc0c1804f0382) (w 0x1dc48ca87250afe 0x1e5c01285e70ede 0x39603181890082 0x241a082c18917fd)))))) (q (q (q (q (q (w 0x24d44c6891f035a 0x2ddc3ab412b92b6 0x319c7d341538d8e 0x1eec0a98b9107b6) (w 0x374020812b0e02 0x942f3876f232a 0x6240728771020a 0x1c040ed404180c6)) (q (w 0x179c020804f1306 0x18c0c480e5004a 0x18c01285e71e66 0xc3445a4025930a) (w 0x963b480248083 0x17040128a3f1311 0x18e008846a809f 0x193a027c04f1305))) (q (q (w 0x1ce43cd40dd8366 0x96401740e58f2e 0xb7c16e8085020b 0xb0402f82d68257) (w 0x2cb44c341838642 0x6b65968dd68313 0x25520e0c88b0f49 0x82e21f81db9e2a)) (q (w 0x84a116c34d05bd 0x2ac13fc1a5039a 0xa8e5ed802e8533 0x12342458171099e) (w 0xbe61a6801916b2 0xa9410a8a3907f9 0x77a1adc03d0072 0xd6c10a83fd05fa)))) (q (q (q (w 0x2cb42cf896c85fb 0x30e061822c86e3 0xe9e4b28d9912e1 0x11541ebc5130911) (w 0x74c152821487b7 0x122c26781f687d3 0x2d64229807f091a 0x27c0a6816b001e)) (q (w 0xd3400c8e990186 0x1dcc05543f78ce2 0xfc22a82f900ea 0x6433883e907ee) (w 0xbf217cc0c3069a 0x154217802f0556 0x2ac152915a85fb 0xbf42458451007e))) (q (q (w 0x1fc060829900aa 0x30c1a6801900ea 0x261a14cc22d05f2 0xdd4684879b035a) (w 0x205428f84d12192 0x122c0d4841f005e 0x53402a82fd04ea 0x6401d8dfd028e)) (q (w 0x1fc72a82f90146 0xd3414c816b16b2 0x3473e41478186 0xec0b58e55028e) (w 0xbe406180190532 0x14b41b88546828f 0x6b46cc8950835b 0x1324864879b12e2))))) (q (q (q (q (w 0x10bc243851f09a2 0x17404690d100aa 0x1fc105814d03ee 0x6404f816b16b2) (w 0x156061808d069a 0x308a04fc02500a5 0xe9a14cc9551772 0x15456882fd82ee)) (q (w 0x30c046834d0032 0xbe40a38679013e 0xbf45ac4055a2d2 0x27c061808d069a) (w 0xbf617c81470cf2 0x27c04687710531 0x45a417c81470cf2 0x82c243414780aa))) (q (q (w 0x640619169011a 0xfc1e381f68187 0x286a105c5190a3e 0x51c10580c30846) (w 0xbf402e807f0182 0xd3402a80a322d2 0x306077802e80ab 0x1fc061c17116b1)) (q (w 0x3c3c0074147869a 0x144c8a9879a8417 0x10bc24584870cee 0x2a9c02e8a1a8533) (w 0x640ef803d22a6 0x77c13d867704b6 0xaac7c78e7b0ce2 0xa6401781a901de)))) (q (q (q (w 0x51c868800f14ba 0x15406c80750106 0x1dd212dc019069a 0x114c03b87c10f9a) (w 0x114401f8d49054a 0x51c868800f02d6 0xd3406c80750106 0x1de02a86990032)) (q (w 0x1dc1e68bb91e31 0x114401f843f14ba 0x4344007869902d6 0x36403a8083028e) (w 0x1de02a8019069a 0x3b6402981a904e9 0x352403b802503ca 0x96c2298451007e))) (q (q (w 0x3c34c816b14ba 0x1d4041814721a2 0x641a6805501b2 0x17cc01285f480a7) (w 0xba12dc45100ef 0x14c12d82991ece 0x51c52e90d1001e 0xd3406c80750106)) (q (w 0x15434c816b0032 0x69479a803e80a7 0x6452e807684eb 0xa6602a869902d6) (w 0x25542a4852f12c9 0x180c596895e85f3 0x108c17c42fd835a 0x19c433c809f090e))))))) (q (q (q (q (q (q (w 0xa645d984f709da 0xd3406c808300ba 0x36ba14cc0550032 0xbf40d689510aba) (w 0x297417cc3a712e2 0xd3406c808300ba 0x15434c81550032 0xaac73d42fd80a6)) (q (w 0x144c01783718352 0x643388455091a 0x3cfc01743a7828e 0x64400781a908a2) (w 0x1d40a382151cf6 0x36404181e5013e 0x15400c8a5d069a 0x3e7401743a7874e))) (q (q (w 0x51c17e83a70556 0x17417c42fd8532 0x3c20f859502aa 0xa6417e816b04ea) (w 0x1d452e808300a6 0x1a6400c834d01b2 0x1ebc017427580aa 0x37f424588bb099e)) (q (w 0xe9e1f4803e8533 0x5ac00c834d0ce2 0xf1e17e80550d32 0xbe40f2809f0531) (w 0x14c17e8275078e 0x1a6402e808302aa 0x6406c8a5d028e 0x3a029c055069a)))) (q (q (q (w 0x14842448147885e 0x643d7802f0032 0x14ac10a41e5869a 0x2b2a13ac34d0032) (w 0x5c458d42998792 0xbe602a834d00fe 0x77e0f7829903bd 0x15bc2ba8a8d12a9)) (q (w 0x180c4b8429980a6 0xa6402e822c85fb 0xfc22883d68533 0x167c52b43c7885e) (w 0x1e621ebc95f12da 0xf1a1fbc34d0562 0x32c6ba835b03be 0x6410a805300ea))) (q (q (w 0x6a401781a5069a 0xd3416f82f91cf6 0x1f041e7840083bf 0xbfe1e482fe86b7) (w 0x19b40f7835b0eea 0x32c868800f078e 0xa94017822d00ea 0xd3400c81df0556)) (q (w 0x14c2b7857900aa 0xfa0efc29905f2 0x8041fe83c9144a 0x29c481842aba00e) (w 0x80420387c107c2 0x19b410083fd069a 0x32c016834d020e 0x25fa1e3c07521a2))))) (q (q (q (q (w 0xff41e183fba106 0xf1c16e835b0402 0x32c04f834d0556 0x80603a90d1001e) (w 0xff41e083cd07f5 0x32c10082a51a92 0x8061a682df069a 0x43440fb90b72161)) (q (w 0x1d406581a901de 0x11d410082a3005e 0xa641fb81df08f6 0x15e402a834d0032) (w 0x3be17c80530ade 0x77e077867106e1 0x15bc2ba83570a79 0x14c00c80ef0ce2))) (q (q (w 0x643388e99001e 0x51c6ef80ef069a 0xd3400c86711d32 0xbe40ef802f01de) (w 0x14c03a822c80a7 0x1c24269875880a7 0x35d20a3c52107b6 0x34c03a81e508a6)) (q (w 0x39ec0a3803f02d6 0xbc02982b11e8e 0x19c41f48e9903be 0x6402a82f901de) (w 0x2c9c73d4053869a 0x14c158834d1e8e 0x2ee43d240558032 0x1f6c1cd8eb91312)))) (q (q (q (w 0x9448138407079e 0xfc0b5805504b2 0xfa41588f471cf6 0x422202ac019069a) (w 0x387c49d40ef86f2 0x18c43b34147924a 0x79615f86bf03bf 0x27020fbc62f0d7d)) (q (w 0x3662100c443088e 0x40b4017422d812e 0x2be44de87a284a3 0x12ec0888ef48533) (w 0x190a155c78b0f1e 0xbe60de84470dce 0x24a2078c0f11fbd 0x2dea1abc9390b4e))) (q (q (w 0x14b4580435b8a6a 0xf1e2d3895486e3 0xbda221cd83130d 0x26f2223cbb72002) (w 0xdcc226cc3b172a 0x5246bc44638736 0x242a235c37706e6 0xdc2238c8f71bea)) (q (w 0x254a23ad0c7004a 0x3f0449d447b8a5a 0x122e591871c890f 0x13464d38f79149d) (w 0x242a290cefb1215 0x245a268c93909a2 0x24b447f88ab0672 0x14ae01289648a53)))))) (q (q (q (q (q (w 0x15a42a845339312 0x36e0a780da8a87 0x32ac2a7c4df0935 0x15e600180450b1e) (w 0x131461781e50fcd 0x1a2c2c745cb8a8a 0x1bc02380450ece 0x131421286bf0b96)) (q (w 0x10aa2c7c52f0a8a 0x7dc3b345cf8006 0x173c03782cf0b96 0x206c433888f0b1e) (w 0x131453987f5004e 0x1e2c2a2824d0236 0x45fa0fbc52f1b0a 0x1a4a2c7c7d90ae6))) (q (q (w 0x258224ac4950de2 0x172e02e80830a8e 0x18722e7c4f90919 0x269a2f1cdfd1766) (w 0x302a2f3c9610b62 0x17ce32186410dd2 0x17d63f7862d0ecd 0x17ce04c89f10be5)) (q (w 0x37f43a98b6b1c31 0xd4c6ad803b0072 0x17ee2b880191642 0x14de29b862f0ecd) (w 0x18ee014822b1db5 0x191658b8e270b11 0x1f6465883450f09 0x147c5c2465d9506)))) (q (q (q (w 0x2040b980d48cbf 0x15cc3398d248d37 0x1b762e08b8a8d53 0x2bf224ec66b0939) (w 0x17ca370c2b10cee 0x29b42248abf0bb2 0x17ce50486530a6a 0x1bc629286770919)) (q (w 0x3292379c24f0421 0x104c24d47178636 0x14d42eb85910abe 0x1f9c4328cd28e33) (w 0x2b0c04b80991a56 0x4e43158643036e 0x18fc3b182f505e2 0x6de0de83130cb6))) (q (q (w 0x28243de8d35101d 0x2edc1d783b10586 0x34921d7c313037a 0x138c32143b18ace) (w 0x1442271ca330df2 0x17fc2a2465b8026 0x16e435b878a8bff 0x1ca678383728e3f)) (q (w 0x15342a884d31351 0x1d3604285508e8f 0xf7a3a7c4d30a99 0x10c42a64751807a) (w 0xd143ec87848ea7 0x1e662978e3c8f27 0x1e923d3c34d143d 0x16223d6c7a104e2))))) (q (q (q (q (w 0x102c2a4468b8d16 0x24aa298c7eb0a62 0x7623d8c93b004a 0x6437841d98322) (w 0x15645f246f18aea 0x21401745599716 0xb42698ed28f67 0x93c15a47b5801a)) (q (w 0x1884292857a8f6f 0x169c4b547bd8c46 0x1db45b647bf92ba 0x1a623e6c6750ae2) (w 0x100a34cc1770aea 0x148c3aa47e58786 0x132435248298d8a 0x132637f86c50eb2))) (q (q (w 0x20f61a08ba904a1 0x21363b5914b0af9 0x157a42acd9b12c9 0xd6e3cf8b1f06b6) (w 0xd6c3988dd112d1 0x36921adc48110aa 0x14d42b1455f812e 0x22e44b7890d012e)) (q (w 0x329c10a828906b6 0x10fc35787730c9a 0x115c01f884d0ede 0x1534210801d07d2) (w 0xd0469984cd0a7a 0x19243b5883d09a6 0x1f40d2800f0842 0x13341a082df05ba)))) (q (q (q (w 0x83a03ec83d09a6 0x46121adc66b0562 0x3a1f4c3711772 0xbc258803f01e2) (w 0x442c5c384f3172e 0xfa42cd8597099a 0xb740448259034a 0x1f41a0877305be)) (q (w 0x1e5c3e987d10f82 0x415c5dc8d1a81e3 0x41c01c8f5287d3 0x13c2ca44578e52) (w 0x442c1f48d1908ae 0x43443b982dd04b2 0x3c403e807f00ea 0x1e5c3e987c10682))) (q (q (w 0xfdc43c834105be 0x9f424c404f81e2 0xf0c1b940f19d96 0x3c266842084fb) (w 0xb7412c81a50db2 0x14c027843d0682 0xfa67e9807500fa 0x261c4aa8d8312c9)) (q (w 0x415c118861a87ef 0x192c35683f7194e 0x14c027843d083e 0xfa47e9805d00fa) (w 0xd047e980750416 0x1d612c81aa809f 0x82e22984310909 0xfa60d186f320e9))))))))) (q (q (q (q (q (q (q (q (w 0x23721fbc62b17e5 0x2e2c48b44578fb6 0xed43d1449991fe 0x8cc1bb46498df6) (w 0x1ca62e389708de7 0xf7a3e0c6e51ba1 0x5261bb83730292 0x25ba3e8cd7306e9)) (q (w 0xf446be484d8b3e 0x21be1c78e2290cb 0x18723a8c03b0ea1 0x1cf439d8627028a) (w 0x17b62f6803e828b 0x100420382770569 0x1cf627d80768e77 0x3a2f6c5eb0bd9))) (q (q (w 0xcc416f407980f2 0x94479487380fe 0x107243cc8e30b9a 0x175c5fe488389ea) (w 0x1d9c0c58640910f 0x15d4313418b8c5a 0xaa47a4488b82ee 0x40e488082b49127)) (q (w 0xf34202489787fa 0x1f6c20348998552 0x175c4b248b182ee 0x461429a8964916b) (w 0x23f485189669177 0x1d8429a893f118e 0x21364268960918b 0x2602467c6bd1a79)))) (q (q (q (w 0xa040ee48d1944e 0x3b240128daa8503 0x253c69d899291b7 0x237e57a879a91bb) (w 0x238e2a18f5f040d 0x1e82475ca030c9d 0x16d43f648ef9002 0x23ce46d898691e3)) (q (w 0x2b5c274801921dd 0xc0c2ca44e999ce 0x150c2b48cb109d2 0x3d1401289010fb2) (w 0x3a181c625040e 0x40b47be919b0866 0x43dc7a280570606 0x150c10387850eda))) (q (q (w 0x2682181c6250ad2 0x3daa274c99b11ba 0x68c10b48dd804a 0x1dac18188dc8347) (w 0x13444e3892e842f 0xd24473834f1f6e 0x236c0128217067a 0x85c1a9834911c6)) (q (w 0xf5427442178c4a 0x9410389710607 0x1b4410b8679014a 0x85e3b5862511b6) (w 0x15b43e6803d22ed 0xd3c6dc87d70562 0x31144be433d8cea 0xd4c1a488e287ab))))) (q (q (q (q (w 0x15a43ea87850c4a 0x85e10b86750c4a 0x26a21eac3d512e5 0x15342a88f45086a) (w 0x168c0fb81ac89a3 0x256c4b4899f12ee 0x13a61e28400835b 0x339c5ba8dd30d49)) (q (w 0x50600f814091bb 0x469a471c02512d1 0xd440bb8bc701b6 0x180c1c48bce81b7) (w 0x2bc43c783670b42 0x168c2e185a18a6a 0x45c08f86029207 0x10fc2198420921f))) (q (q (w 0x249e59e880e9243 0x1d843b18d3518aa 0x6dc74d8ec70136 0x1eb410e47618626) (w 0x24e613b8f22843b 0x13644168869089d 0x180c3008cd502c6 0x363226cccd11532)) (q (w 0x10ac2a448699902 0x170c4718f74927f 0x1d942a348e38bf2 0x25262968a22928f) (w 0x100242ec85d1321 0x255a49cc4071272 0x1746c1494b9ea2 0x25e609086f292eb)))) (q (q (q (w 0x262e3d090e11fcd 0x263e4b685c312f5 0x56a4cac0191375 0xd5c495415b8b3e) (w 0xc8e1918d3e932f 0x41a055c0090155 0x2c08440098012 0x2e00581068213)) (q (w 0x3a02bc057001d 0x3dc007407380e6 0x2ce13c80b2801f 0x21ba07bc6290929) (w 0xb0c66341078632 0x12562d8879084f3 0x2aca3c8c7770705 0x17342b2486f804a))) (q (q (w 0x266e3b18d349333 0x17ea4cec79d2229 0x5bc31145fba2ea 0xb0403282d69347) (w 0x7de0fb8d8285af 0x269e2e981310c05 0x1bb44d7c3ab0f45 0x26ce1d68aec9363)) (q (w 0x1e8a4dcc6fb135d 0x29cc3fc89bb9ade 0x2a6238fce310e3e 0x151a131c5b904c6) (w 0x26f62dd806980d2 0x15e407580330935 0xce297858b0b12 0x99627382651015)))))) (q (q (q (q (q (w 0x126e0bb83370809 0x139e3b1863905e9 0x36e48ba801f01b5 0x15c472f45798ad2) (w 0x279c3b18aa48c73 0x1f6c3d349cb8cae 0xeb43d249cd82ee 0xea438b49d58bba)) (q (w 0x1d643ed8ea093b3 0x278e33582b119ca 0xc241cb8b350f1d 0x4c40b349eb8576) (w 0x28cc37c8d7a82cf 0x317c0018cbe93e3 0x17b24fac5350e32 0x5bc39f49f9a042))) (q (q (w 0x153423684588e7f 0x19a428d875488b3 0x286e2f687ba88db 0xffc0ba82af005d) (w 0x22b250ec7db0802 0x26145e888cb0622 0x287e46588ad0652 0xc2c512cbd11309)) (q (w 0xc2e465892f064a 0x2892192cbcb22b1 0x232c4738305063e 0x1dac0458324860b) (w 0x7c3b681412056 0xc2c50f8fb722ea 0x178471a4325860a 0x28ce2ba8de0944b)))) (q (q (q (w 0x1e247e481771f02 0x3edc4aa852d2306 0x45a47c04a3d9ee6 0x3bdc3b88989147a) (w 0x24041858a1f0602 0x232c19289850626 0x24043b98305130e 0x232c19289850626)) (q (w 0xc2e22b802e860b 0xc963ed84d51916 0x179464584a10615 0xc2e3ed851d2032) (w 0x277250fc5a312e1 0x28fe4c08a3d8d72 0x4e44808af31909 0x1eb43d28a3f0776))) (q (q (w 0x292637a89808273 0x131c3d085b70272 0x30b409c4a4d9ed2 0x25c45788505149a) (w 0xac43ac41399ed2 0x29363b989008a0b 0x7da52eca030eb1 0x6941ad4a5f8b4e)) (q (w 0x77e16281de94e3 0x280c01f82a90ead 0x29f61e78f2694f7 0x35bc3d183b91499) (w 0x29cc4a48a25147e 0x260435b86b9137a 0x2a2e3b789890a5a 0x1f6c5018da314f5))))) (q (q (q (q (w 0x1fc6a0840094f7 0x275c16a4a8d8686 0x275e1c382bd0a6e 0x111415d8d45147d) (w 0x1dbc1e189890b7e 0x239c0f289d71232 0x14b454588ad151a 0x4a43ed83e30e4a)) (q (w 0xc14539801f02de 0x2dfc29289430f0e 0x1adc0858807111a 0x11020f2c9810d72) (w 0x15ac34d85bf829e 0x25545a28013115a 0x42c176886303ca 0x7c1578665005e))) (q (q (w 0x1adc67287571196 0x148c27f87db1302 0x1dac4c285251286 0x7963578b7f14f6) (w 0x43404e83811205 0x162c412880918be 0x180c0968cf10f1e 0x1ae42d18d990a6a)) (q (w 0x1da46a1409d9302 0x15e40c048098ed6 0x1db43b489891012 0x250a404cb7f0ed6) (w 0x2dfc0c091750f32 0x2024045896512aa 0x261473c897f130a 0x1dac0c0c7770eda)))) (q (q (q (w 0xa0c27c87548f33 0x250c33985250d52 0x25fc3eb86af1692 0x232c3b68901115a) (w 0x2dfc2b48db90036 0x29fc5e848098302 0xd146dd89430892 0x604456897f16fe)) (q (w 0x606404808b06e2 0xdc40c0876d0595 0x1dac7b988090116 0xb2e3cc88ac8303) (w 0x13be3ab84ef0e45 0x189631282170679 0x28fa3ccc7c52219 0x2bc43d686030262))) (q (q (w 0x3e7c4b885a30b8e 0x20265bf82b10d5e 0x28fa431c3f90eb1 0x292451f49038f5a) (w 0x292635b898093af 0x19c3c7811914c5 0x25c63f4067872e 0x100c1a18155115a)) (q (w 0x1f6c4f588e7143a 0x3252531cb7f0272 0x1bd4456891d02ee 0xaa45c587a1192e) (w 0x28fc2ef8b7f0fb6 0x2bbc385852314c6 0x240452486af0272 0x19a44a188cb0ee6))))))) (q (q (q (q (q (q (w 0x19ac18282a904ba 0x1dbc4c4878716fe 0xe2c3448f008e17 0x24641618d6b147e) (w 0xf041e689891452 0x1c9412e870b0736 0x1dcc48086351492 0x1e1c5bf866b060a)) (q (w 0x35141c58a3c8e17 0xf8409486891452 0xf86161839b0f3a 0x28f4071838b06d5) (w 0x2fd45db81b9036a 0x16320dac6b90586 0xdbc09d87890d1e 0x6d407382f306d6))) (q (q (w 0xf3c4b2803f09ae 0x29241f08989004a 0x240448c82c30736 0xc1438587731302) (w 0x2dfc33588cb0f0e 0xc2c278832481cf 0x29409dcf690a3a 0xe6c3d285c10d5e)) (q (w 0x26241e1803f1406 0x2dfc38580e70ede 0x1dbc4c487a5116a 0x14d42c540e78736) (w 0x28fc2d6878f0222 0x22d43d687a50776 0x29243ed8a1b1312 0x39c38587731202)))) (q (q (q (w 0x2dfc38484d712ca 0x292459d8902836b 0x27655d809c8617 0x250c4b287731202) (w 0x6d44b88b7f0cd2 0x171c7938988864b 0x6d44b883250b82 0x6d64b280e716fe)) (q (w 0x1e8c192c6f71301 0x298445643e18772 0x45c08d84010686 0x27ac2d688e70f1e) (w 0x1f6c0b783e1147e 0x26242e385db12e2 0x240452485c11e4e 0xc1433489430ee6))) (q (q (w 0x39c5bf866b1196 0xfc094878712ca 0x2f122edc70b036a 0x162c20b84e10d0e) (w 0x16b43c781110b1a 0x1eb43d089d7082f 0xfc09489651492 0x6d62ed870b036a)) (q (w 0x1f1450d809d12e1 0x176c0da89890e0e 0x1c2c3b9890112ca 0x39c5bf86691286) (w 0x145c25084d4813b 0x186c4db8b19005e 0xdcc0808f5b007e 0x1bd44ee810b06ea))))) (q (q (q (q (w 0xeec48c89810d72 0x29243d087a51716 0xf8435780a501ce 0x1c2c04e80251312) (w 0x1dcc4808b7f0cd6 0x280c09d803e836b 0x944c486af014a 0x17045bf870b013a)) (q (w 0xe2c344413b836a 0xd2c48c83b30586 0x28fa2c6c0251312 0x4ec094858d0bbe) (w 0x26241f080e71492 0x1dcc480809d004a 0x88a04ec981036a 0x2622073c03f00ee))) (q (q (w 0x1414700413b8272 0x4ec4a18eed0a36 0x1dcc1b980e7007a 0x2dfc04e8a7b1406) (w 0x11b2073c0250d5e 0x4ec4a1851b10c6 0x280c07383c1007e 0x1abc5bf809d14f6)) (q (w 0x463448c40e7804a 0x1dcc01280e70277 0x1abc5bf809d14f6 0x27453d8c0281cf) (w 0x6d63b986af16fe 0xaa43ac84ff1ce5 0x1dbc4c480e712ca 0x1abc04e8a7b12e2)))) (q (q (q (w 0x3802111cb7f1406 0x3bb43ac880907f2 0x4e44a1851b08da 0x2464111803f09ae) (w 0x25943b78989036a 0x1abc5018a7b01ce 0x2743b98a4916fe 0x2bc4616830a81cf)) (q (w 0x240409cc5c70b46 0xf0c1a541b58ee6 0x6d44b2813b0447 0x17e407387730f3a) (w 0x17042d18ea4836b 0x1f1453e89650eaa 0x1abc0da8989004a 0x6d6073809d16fe))) (q (q (w 0x25c43ed81e50ea9 0x2745bf86af036a 0x1f6c3a087e4813b 0x24642e0862302de) (w 0x1f6c36d89c90f42 0x1dcc480816f16fe 0x274383898901ce 0xe6c1a541b596fe)) (q (w 0x25944e487a31232 0x39c3b989010272 0x27438389890db6 0x2760da897116fe) (w 0x28a452489b3147d 0x1dcc04e892f2206 0x1dcc88187a3064a 0xc3c881819d013a)))))) (q (q (q (q (q (w 0x27449787731202 0x2743b78988813b 0x2743b58984813b 0x39e28e8798813b) (w 0x1c3c29286810ead 0x14d43b34139a042 0x260440c82ec836b 0x46c02382cf00de)) (q (w 0x36142978d830ece 0x79604e8f7312ca 0x274185c1e31f01 0x2b40f280251312) (w 0xc965bf87db14b6 0xfc1548a950ead 0x27c2f485e51312 0x1ddc04e86af004a))) (q (q (w 0xd2e2e08b7f0fb6 0x4d42708417147d 0x1e943d68cab0b12 0x14bc2d38a490f42) (w 0x2b41a581e487c3 0xe6c3d241e5864a 0x5dc2e087a7064b 0xd2e4c48b7f0fb6)) (q (w 0xbc01f814f0d35 0x7c3ab82af0552 0x148c292851d0d02 0x1b6c313856b0fb6) (w 0x1ddc4c4834b0f42 0x17040f289550ad6 0x2dfc04e87db02ee 0x1e9c09c414f8d5e)))) (q (q (q (w 0x53c2f682a9079a 0x1f6c3bb809d0d5e 0x2554220817716fe 0x53e5bf87db03ca) (w 0x27c0f2cdd112c9 0x1abc7cf875f0db6 0x26243ed8777013a 0x25fa1a5cb7f0562)) (q (w 0x16b45a043f9813a 0x26043778a4a882f 0xd2c292894303c6 0x26241fc809d1ee6) (w 0x1494757434b96fe 0x239c1968a1c88db 0x4f44808a3f00ce 0xa143d087a3154a))) (q (q (w 0x13bc29186db04ba 0x2924357875f0eae 0xfe44f88b7f0fb6 0x22b404e8f731312) (w 0x4a44ee4067829e 0x1474017803f0216 0x292a270c24b0a46 0x13843aa84ef8db6)) (q (w 0xaa45d181eb0376 0x1a040338289055e 0x292435784610026 0x22b45bf87db0eee) (w 0xfe44f888cb029e 0x1e1c1828f731312 0x26f2033c09d1dee 0x2dfc6f489550a5a))))) (q (q (q (q (w 0x28fc7a6898089c3 0x1d5227fc3f91492 0x14164b286db013e 0x1abc09e85dd0f46) (w 0xf84282458d8eee 0x138427f858d0f42 0x1ddc3578de912aa 0x232c0a788ad0fb6)) (q (w 0x3dcc4c483f913e2 0x250c292809d1dee 0xd2e5bf834b00ce 0x11b63ed82b108d9) (w 0x3bd2282c9a3007d 0x1d9c3b889010586 0x169c29784e10fd2 0x29246f489551b0a))) (q (q (w 0x1f6c1f1809d1ee6 0x25940a788ad16fe 0x3012270c34b004a 0xc1400981eb037a) (w 0xd2c14482b11196 0x53c456894316fe 0xfe42708b4f0f0e 0x3ab427787ba8b1b)) (q (w 0x250c5a7858d01ce 0x3dcc357834b09c2 0x2dfc3ed83f9013a 0x9456389648697) (w 0x100a270c5c107f2 0x1f6c3578f9f0c22 0xe6c3d086db16fe 0x250c27089890f4a)))) (q (q (q (w 0x19c158834b0b82 0xd2c5bf894309c2 0x416c0ba8c9c80cf 0xf844aa85670c4e) (w 0x322c154809f12ca 0x1e8436d8f9f0eaa 0xd2c2e087771312 0x1494236814f0036)) (q (w 0x2dfc04e87db00ce 0x19c29289f90d5e 0x19e5bf86af0696 0x13453983651e71) (w 0x180c3b3858b025a 0x93429a8561121e 0x4b62e185a30f1e 0x3dcc524802512ca))) (q (q (w 0x25c41a5c09d029f 0x2c344c043e180ce 0x26247b484ef87f2 0x362033c06707c2) (w 0x19c76a43e18c6e 0x6060c089708b1b 0x6042c685cd1311 0x13bc0c0c067130a)) (q (w 0x19e03389851cf2 0xfe2277c7711311 0x440c6cd458d9b62 0x29c53f88ac8bb7) (w 0x24041fc844916fe 0x16344b885350eda 0x163476388ca8b1b 0xfe4224809d1ee6)))))))) (q (q (q (q (q (q (w 0x81a2c6c76d1202 0x1e944b885c11fba 0x262404e808b14a2 0x440c033892f004a) (w 0x16344b280251312 0x1184033876d1202 0x29605282068b1b 0x292a308c3311a65)) (q (w 0x14d44b280252012 0x26140f183f91ee6 0x186e230809d0b1a 0x1a1e320826f0c79) (w 0xe4c0ae832707d9 0x1eec51f8ad50736 0x1b6c717804d0bb2 0x1a1c55f8a6d09c2))) (q (q (w 0x11243b38a4b141a 0x25941a589710f86 0x3dcc5248b7f004a 0x78c033892f07f2) (w 0x118404e858d130a 0xc2c4c2404d8c36 0x2624230809d0b1a 0x13e4391404d809a)) (q (w 0xbc88190fb0246 0x2745ac81731b52 0x14943ce806707f2 0x1344a18b5f0032) (w 0x19c8d7412396fe 0x7341568e188697 0x48c0408637005e 0x10d486d834b0676)))) (q (q (q (w 0x260400c848f0862 0x1344a18b7f0a4a 0x218405080d88247 0x15d45af848f0836) (w 0x36600c827f0a4a 0x25942cb81232265 0x25542d685670c3e 0x17041c98e310f1e)) (q (w 0x2c342e889710a4a 0xfe44c086b91372 0x2dfc033892f1492 0x28ba091c04d1286) (w 0x342c40984df226a 0xeb40918a73147e 0x1ae46d48b0d158a 0x3dcc524898108fe))) (q (q (w 0x19c49789b9013a 0xeb459c412387f2 0xd2c5f88a3e8697 0x24bc4dc8a491cca) (w 0x1212270c3f900ce 0x170421f85952022 0x1d6436d87a10c7a 0x159c4b283f10512)) (q (w 0x1e3c4aa85ad0232 0x3dcc35783931c62 0x1494033892f07f2 0x250c5bf84e112e2) (w 0x3bdc3c38305009a 0x369a2c6c09d0246 0x4c43d183ef0db6 0x16344f884ff075a))))) (q (q (q (q (w 0x48c46583051dee 0x2747b986af0f0e 0x1494033892f07f2 0x250c5bf84e112e2) (w 0x36b427f4123809a 0x27c44b288cb13aa 0x48c328809f0cee 0xfe404e8f7316fe)) (q (w 0x24bc3bb804d1286 0x36b4497409f80ce 0x2624012896500ce 0x2dc41714123813e) (w 0x1747fc83d906e6 0x14bc53588e70a8e 0x37a401f89550b4e 0x2b743aa85ed0e1a))) (q (q (w 0x24bc35785250f86 0x2624012896500ce 0x1344a18677013e 0x392c135413196fe) (w 0x58454f85c50c0e 0x29245bf8725064e 0x48c033892f009a 0x262401289650b46)) (q (w 0x2924096426b813e 0x4c44b8809d1ee6 0x27c4c4802512ca 0x27c0a789888263) (w 0xa243ad414f813a 0x17b40aa870f07e2 0x239c1c7861d0c4e 0x25c429287c31bfe)))) (q (q (q (w 0x250c5bf86af029e 0xc1404f8989009a 0x1e1c033892f0262 0x22b452f89550ade) (w 0x1344a18b7f0e4a 0x27c4c4802512ca 0x176404a85608263 0x282451f814f8a6a)) (q (w 0x159c30e85ed04ba 0x9ac4b885250f86 0x250c1fc8a4916fe 0x26240128965009a) (w 0x4c60988123013e 0x219c6b4840d0855 0x9345398027104a 0x361450c85450a8e))) (q (q (w 0x4c44aa85a70a5e 0x262401289650246 0x19c4978a49013e 0x3a8c2f1409f809a) (w 0x14942b9875f0f0a 0x294448041238ce6 0x48c4b881318eda 0x19c497809d0d5e)) (q (w 0x250c3b48989015a 0x27c4c28b7f009a 0x24bc0988988809b 0x1343ea897100ce) (w 0x27c4c28b7f0ed2 0x13604f89850596 0x27e3ea85690f09 0x2542091cb3b1001)))))) (q (q (w 0x2362098c8a900d6 0x9ae85d889f0622 0x2862165cea911f1 0x1ba48a343058b4e) (w 0xfe62d68802871f 0x33fa270c449174d 0x446144ff8caa 0x17343d8458d80e2)) (q (w 0x35bc667461b8b86 0x343a32ac9d51016 0x3eba344c395112a 0x27b20e5c03d0396) (w 0x13cc01f468f8202 0x1a3c86585970b36 0xd1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1080933733517140009),(3,2804229396314603143186),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(18,2089179),(19,224855228514332),(25,30146615845181663144001649294737274715635636731925),(27,222656339492894),(32,9150269673678358126647),(38,15704498285),(39,594282856382804851002612981913),(41,905329640121639065),(42,596757225156414555084433989785),(43,106663500800149),(44,1008922871206739988),(45,8486511196784579838046),(48,123153826062439),(49,617050328923709508),(51,128655813484653),(52,414377900465430553),(57,873787398689071253),(58,130303403532450),(59,123160269275294),(60,873797844385112213),(61,1080990367828877417),(62,8744797139563191902377),(67,8781690621113876734121),(68,116558635663509),(69,136904634491092),(78,128658363621485),(79,9187564043776003055800),(80,873798943896707223),(82,9187541526327622066389),(83,1121528813467279513),(85,100066498166935),(88,574474001110883039772300050585),(89,1157557611157397679),(90,986405429940093114),(93,7379517376985180348436),(94,14315105791298295660616),(96,61662338058802992224895112),(97,534850852614991881575043637396),(103,1085482422651699358),(108,4888635186667774761822311968743577),(109,75263934278727470022860936),(110,1071984270166769703),(112,999919527491109023),(113,27505866598602031528951835),(114,16980517103),(115,77077913394049358902075568),(119,1144046262452437174),(120,7600927858111322349730),(123,486447590541058127),(124,9297978751853001187387),(126,873801142920011931),(127,37783396483986387867541559),(129,8781505959233354866731),(130,130305819451548),(131,4612068860133399363609),(132,981891933634019483),(134,1270046982970499095),(138,382841706615603229),(145,38388006958741292705046581),(149,1067470223366881461),(150,4612176964669351354444),(152,8043735262827290992661),(153,1270064574820999191),(155,7315562573),(156,348491517900040970919604098244655325765800),(157,139653010636982),(159,1747465382480486459),(160,75263491484806059574755481),(162,8892407131947151327391),(163,9371810782835945480300),(164,9371810783389459792042),(167,6107160601),(169,9445818464107142906029),(172,18611159567476680676047782345984671769),(173,3579091738698109689887),(179,10625896596390231154716),(190,7822257225510265978945),(192,1053948424066277471),(193,544964694386090003),(196,1135030266031145053),(197,468430991598862371),(199,6715371508047794724962),(202,819750801170038951),(206,562985691710423069),(209,70124486732196270763696264),(214,76171182081803196117680152),(215,9445746396066469241033),(218,6577414194),(219,544996034964021289),(223,508963939410108451),(224,102263104978999),(228,5963285945831437142467741565132808),(229,6899870506421901877406),(234,9187518980837935972488),(235,129758144454851),(236,819750800968704165),(237,14227652630),(239,58829375463459),(241,126457259958377),(242,14630772846),(244,6166129849513340479509106300059656),(246,13624737991),(249,309508586679025420711510655004),(251,4612190472169295880216),(252,70124376051731828506411144),(253,140204713058539),(256,31132533399492327435911186),(258,9371999958214516793416),(259,136904298897604),(260,7822284278447064465472),(261,70126220906305177406480579),(267,1121524965176991913),(270,4686035998008270299200),(272,5841571669986556092340422500909080),(273,120409476784287),(274,105564391546937),(278,53332421304345),(279,1058459173606678686),(284,8634112159975696490590),(286,65300617415692588431352427145876406302),(287,1342130966160039973),(291,1053937981793280162),(296,918835491201425564),(301,8265145758253057597598),(303,5719862355572906663225815178903570),(305,8389304397),(306,1751961284318208030),(307,1008916276217372744),(309,819754098428944425),(314,4706088541220902511881684694409369),(316,571989592027619353),(318,106115422830751),(319,70124486763725866201800840),(320,1035932929870856359),(321,616564265748172723577484288193),(323,68727060734029),(325,14352075838988166176798),(327,1053968770065154216),(332,864793395251372142),(335,127006478950494),(336,7121298997547902541984),(337,7527100343922078220436),(339,9408924974309583626430),(341,37782326401671884584681499),(347,4169459615997977313359),(348,10625756950164750401559),(356,7084306412612870471737),(357,7379517338497575354427),(360,468421095658692678),(363,382836758209134611),(368,72544183289037726178861150),(374,1783494179231195164),(380,34155991790794803000041513),(382,123151611297824),(383,7121271975399778410646),(385,9372026982013318266977),(386,562999986905161787),(389,1053968770064703609),(394,65300617398360823012605413912740085788),(401,34155991619637124090069017),(402,12818833502),(409,83568588398613),(412,35738087776281),(414,616566986126437288467179774121),(415,105565599555694),(421,69825498456095),(426,139653010849862),(427,9298113881829974696000),(428,574473699432974590558946533529),(429,72846303896839356083912868),(435,53331817324575),(440,14631469139),(444,139654084771951),(445,959377234703098004),(449,9150157052351189786665),(450,418867204697006109),(454,3136239257296285614109),(455,1765473183786131486),(460,22971952030670855738851356),(467,574474001295427046650863141000),(471,4464575986631069589545),(472,72846340934458636645220488),(483,116556621914203),(490,9371999958216127406176),(491,9298140914424935620640),(493,70126220865768382243831944),(494,7969853728537095381128),(496,534854479429344209761427701896),(499,572025878663045185),(500,8560068465856640999560),(505,837769048171569300),(506,8302034751046783852729),(507,56630956286002),(508,14610384307464784412716),(509,1144046262184001718),(522,12027736557651680100423),(523,68725584076829),(524,8781708647058667815099),(526,119860593516741),(531,105561236906039),(534,1053968768857178194),(539,1144051210657808608),(542,130306356609221),(544,9445746397715535241369),(545,138544572702740),(546,69824491937865),(547,6862873376651932524582),(550,1144019870952112191),(555,8892344075503913148573),(556,972894631527825607),(557,139654084772064),(559,105565331071033),(561,1144019870683578431),(562,1053901693009870890),(563,9335133493864154177684),(565,9372022455321060884650),(566,8892393616748611903657),(568,9298023806544864845878),(570,14228111443),(572,12550750271),(573,123159530176595),(574,136352864542825),(575,128658296529007),(576,136355549610089),(579,9371810782835945480253),(581,572008834085085209),(585,32342123319906909152313362),(586,563009333559468092),(587,33854018603831621241389086),(588,8264979114616651776094),(589,77379554359468630448930969),(590,8892389116447317893286),(606,136350717059177),(612,8892389116999288594608),(616,8634062633576015929516),(620,16949624572749767407328077944182767640),(621,508966138500866127),(622,136355549347945),(624,463922443565064217),(625,572014334193557542),(627,3800475174583698645014),(628,9445881489759692849312),(629,8560262141533687939208),(631,1499262),(639,508967237945376841),(640,864793395251806360),(642,77379554490082916790968494),(644,572019281593278541),(647,633902378027445689815859151030),(648,2271887396154256138207128837144584),(656,9298167936026592124982),(660,8265006138417130700896),(661,2089050),(664,14499523686938978713618),(665,1032282),(667,7181197362),(669,218259165700130),(670,1040442578087477443),(673,136904298897556),(679,12175328522440708546626),(683,8389304349),(684,572002786368487479),(685,373837805493084198),(687,69825095720985),(700,75264524615081221229559961),(710,405662441885756638095698957451146920394773),(711,1121520015763841193),(712,1906771832616264286537480967405586),(716,120409073991839),(720,20771155060631400763291955728577126424),(735,77379554449542270652981399),(741,76773467956016300511952978),(743,72241877984116177035141256),(744,314474552489445781036144640044),(749,105565331120219),(753,633895426298168051824252756104),(755,9372081013107238641757),(758,140202833862830),(759,53881774465077),(760,2292184664666115976777690148749340),(761,36574175471423985191239735),(762,14647178710371409477650),(765,41377110003993686324848177025167728793),(766,113262651236539),(767,3579091739247865643085),(776,117110270763161),(777,72846451614928575923609761),(779,12215287859),(781,105559626604608),(786,616566986126455306164626792617),(793,29017208394613598349262876),(795,959373384130699413),(796,9187564043775197585561),(797,1139541563380555949),(802,589330487703866289590461227090),(803,102815948365978),(804,69825901060143),(810,14352138905328686735406),(813,18611301549295666284192799434626809881),(814,75264192573689543724851349),(815,68010047306142167665787016),(817,4575283480918569091100),(822,119309159661721),(831,9445602263283455598752),(835,468430992672604207),(836,563004383005417517),(837,32947176633638465185734738),(839,14698373274),(840,90069069184355891866329122),(844,8301940162808614428822),(852,9187564039926101622920),(864,58035302102285563032125462),(870,139104396091548),(872,138554573168874),(873,71939757002459145424207920),(878,122604069806135),(880,8892402623947866644649),(888,8892344063958369771673),(889,129205166956698),(894,69825901322319),(904,1148547663124029610),(907,4686036011200463487029),(908,54833230954618237788357117338695614482),(909,1085498367852109997),(910,571992890495352857),(911,314474552858335627613573578782),(916,123153825914971),(923,495455339820146730),(925,77380107761787542462333088),(926,131406673731742),(927,9445881507352281481375),(930,1153061708313116735),(931,1067471873238204571),(932,8892398120349648748704),(934,118761551470749),(935,130306625151181),(936,1144028117692047542),(937,118761551634627),(944,4464575976736203137065),(958,1787965339641208866),(960,100067638968382),(968,4686017964915714072617),(969,9187523507530461880501),(979,77380144655278988214927513),(982,8523595823),(983,72846340749793457857699976),(985,959378882964062357),(986,8670893063630996660410),(987,1080961229026320552),(990,633900262407274883261364699288),(991,9150566961835326505053),(992,69826572509275),(996,16980582641),(997,16980582625),(998,41377109999037996752905982617736036521),(1000,8633918500243246432410),(1010,9445602263283522601119),(1011,213859441066002),(1013,216058464321554),(1014,22971951976621062603735068),(1015,218257487577106),(1016,220456510832658),(1017,222655534088210),(1018,220457182003228),(1019,224855362748446),(1020,314474552046647362073450242092),(1022,3252489),(1023,27203708975719462916685852),(1025,217708402933788),(1026,220457316237342),(1027,222656205258780),(1029,213860246470686),(1030,9445602264933326889115),(1031,217708537167902),(1032,8707732500335073534116),(1033,3186987),(1034,8892199942721839112352),(1036,3252501),(1038,1541641414099589639752234892959762),(1039,3219749),(1040,153387106943006),(1041,698093680531562549),(1042,3186971),(1043,3219739),(1044,77380144857965714686615757),(1048,3318049),(1049,8892389092256921264297),(1050,3252517),(1052,3219787),(1054,959378883769442473),(1056,3219805),(1057,3219821),(1058,1346600480524247074),(1059,70727768735069863544283186),(1061,167680758104094),(1062,9371927890719908044893),(1066,14630772798),(1068,23576414949485369715179550),(1070,76170813002788939651940476),(1072,873797844385079445),(1074,1058448729051619482),(1076,152462619176768968098183514044199369670680),(1077,3252551),(1079,8855500134100697309386),(1080,130857655943341),(1081,100617461932185),(1084,98962556837940),(1086,1058466322244468931),(1089,131406270914757),(1090,4169256927623446454313),(1091,69825095802939),(1092,71032472549158379721228440),(1093,9445746390018148540569),(1096,9298240007917838893258),(1097,77380144655275690619691168),(1099,72542670475876948256293024),(1100,77380661380287484470354080),(1101,508966138702258250),(1112,8892344059559383793817),(1114,14630772831),(1117,119858982486110),(1122,8486484168588538478675),(1127,38388006967746843094941741),(1128,128651384201278),(1129,117110136447129),(1133,139104932937947),(1134,76171182144862936817533125),(1135,139104328958109),(1136,1787985683558973458),(1137,131948912320607),(1141,8892375605648435757214),(1143,38388006940721396436082718),(1144,2535541388933966876749973437087772),(1145,136904902926460),(1168,959379434129350727),(1171,119687751670344212768243742),(1180,77380107761787542193873056),(1183,97926127704614449493590036),(1187,50583239548948),(1188,8523522127),(1189,9298194960924904570973),(1210,81922005622869),(1212,1058448727709327517),(1221,8855473088860479545438),(1223,1135030266030424159),(1226,65289410674559257953902742),(1227,9298140914429498990656),(1228,69825498497046),(1229,14647178719716587266089),(1230,8855473088860211109982),(1235,69825498677279),(1236,112161730027669),(1237,136355549855849),(1238,1116998272918429749),(1239,69826370871343),(1240,69826572197935),(1241,8523358239),(1242,864791195288543289),(1243,986394983572717723),(1244,69825901109295),(1245,1751970081216643102),(1246,562996688168656921),(1247,215509513912350),(1248,2877989338365145890834),(1249,31132717844420014532444178),(1250,986402131136774339),(1251,68726725025845),(1252,69826370822199),(1253,34156213151714340524974121),(1254,8892344059559786389657),(1255,139104127639708),(1256,22972025781609006702493714),(1257,210472778704296257388619669522),(1258,69825095802911),(1260,4686036011200463429685),(1261,216059135492124),(1262,2878034374362090684444),(1263,1058467972921122988),(1264,842269348995563683),(1265,596759038729724008855957414057),(1266,23576857711881583510011934),(1267,3800308533151081578537),(1268,279253966913945625),(1271,828761843413196851),(1272,572014334193713231),(1273,140201558532283),(1274,54833230954619144962346188573440950318),(1275,9298240007367009075354),(1277,130305752391836),(1278,927844339186753694),(1279,1076469725167837367),(1280,1085496718316355754),(1281,132507192058014),(1282,1071985917487964323),(1283,562982392772861988),(1284,6912958543),(1285,179775386009630),(1287,68725987041340),(1288,9445818439364506886304),(1289,69825498669118),(1290,140200686084250),(1291,118761551667395),(1293,9445881514501254660270),(1294,8892344065607301841080),(1295,123153691680859),(1296,8523751503),(1297,8523497551),(1298,8523497503),(1299,69826572542014),(1300,8523472958),(1301,9371950397727291392174),(1302,118761551667401),(1304,69826572509246),(1305,8892344063958034153625),(1306,8523489359),(1307,69825498570784),(1308,113262516822174),(1309,8523620414),(1312,53332488708122),(1313,508960090515644448),(1314,562984042241630234),(1315,7121298997547902509216),(1317,495453140528414793),(1318,1892406),(1319,69825297129527),(1320,69825498456119),(1321,69826370871351),(1322,69825498406967),(1323,53332488708128),(1324,72241877839983394625495176),(1325,77380144799411770624581785),(1326,72846488539946319787458718),(1327,563011532180070424),(1328,2693476858882863341588),(1330,9445746397715736567965),(1331,16980517057),(1332,14228742341),(1333,68725651284021),(1334,56631157735497),(1335,1153027619291398207),(1336,596756921522908011636685324451),(1337,213310356422684),(1338,544971292999589924),(1339,46733808017433),(1340,265743167897444377),(1341,72846488539946320928448670),(1343,45084674809881),(1344,30830043577578349324943378),(1345,1121523865665151129),(1346,26106028066),(1347,572015983528304678),(1348,4169450606599229481008),(1351,8523726945),(1352,8892344059559786487977),(1355,69826572542046),(1356,6174711876),(1357,4169459615997977174057),(1358,51682549882905),(1359,436900847075991577),(1360,279805884750127966435708051464),(1361,508960090515800137),(1370,69826572509278),(1373,51683153862681),(1376,31132717844423863964196914),(1378,69826370871355),(1380,16040583295),(1382,69826572173359),(1383,4169450606598088564777),(1384,65288783480752204265234568),(1385,270248416993779748),(1386,23576045938027306682605586),(1387,128656686538949),(1388,31133492747287097298370578),(1389,102266796671027),(1390,77380661380308926557708457),(1391,441402796966109239),(1393,292766415130648614),(1395,8633941019887496151101),(1397,4685909893919564898329),(1399,8523276319),(1400,68725987065885),(1401,56631157661718),(1402,131957302050973),(1403,864793395251372126),(1405,855785096552431639),(1406,72846562326919315621159088),(1410,123156108107928),(1411,71637414930178279128506504),(1412,129205368479907),(1413,69826371133531),(1414,69826169856094),(1415,8302034751047589240992),(1416,495453140528062499),(1417,9445818439365110915232),(1418,1008928922883293336),(1419,68726725288027),(1420,855786745148768419),(1422,1058472919582498986),(1426,129205368479919),(1429,7822257256849300242490),(1431,68727060914236),(1432,8523571270),(1433,873802793865199775),(1435,4611938249146934468633),(1437,69825498374175),(1439,1013423178809458849),(1441,68725986730013),(1443,954852741670437013),(1444,463910897484898329),(1445,129205368479917),(1446,132507057873052),(1447,109959283810407),(1448,132507192090782),(1449,14966808735),(1450,8855491124150112944236),(1451,77379554418017075342016686),(1456,2804229396314603225116),(1457,9445818460807802511536),(1459,614091105568215146606508966081),(1465,136902151151780),(1466,76171182144862936817508547),(1468,8855509141296394911912),(1470,123159933067357),(1473,65289853509024612403929224),(1476,9372026984762097533151),(1477,69825297080375),(1478,126458804101314),(1483,122607761555607),(1484,122609439637699),(1485,1058468521871622306),(1486,1085498367852232860),(1487,8892402629444485013660),(1488,131403384914083),(1489,4464440855001540362265),(1490,819747501359702073),(1491,51681744576537),(1492,117110337872029),(1495,129207717552335),(1496,4611978784842518552624),(1497,8560293671679284551816),(1499,279255616248537126),(1500,139653010899039),(1501,1071985917353828522),(1503,105565599555647),(1504,1008898684031033397),(1505,864790095776915513),(1506,32039412254177979615526942),(1507,75263934175138629668774024),(1509,15034171487),(1510,2292152473993411371787285275279383),(1512,2039862),(1513,477902285929710938192144564304),(1515,2089062),(1518,38386272807148185243189276),(1519,4685981958660092715049),(1520,2039910),(1521,58830784970802),(1522,571989592027619350),(1523,67706930308417389077921940),(1524,4169256928722958065705),(1525,69826572148783),(1530,58829979541554),(1531,270246767524782099),(1532,109962438058089),(1533,633898146602654634422681567400),(1534,69825297129531),(1536,213860716535842),(1537,123157517164603),(1540,8855473106448706035808),(1542,128657827389637),(1543,139653010686134),(1544,1315105519970877477),(1545,3837283095438514528281),(1546,2576175530366135190105703913529388),(1547,31434764786843090300485657),(1548,815247751231381667),(1549,35737819324447),(1550,4169256928723025199151),(1552,105565599539308),(1553,6308929558),(1554,1071986469458256035),(1555,136897720999995),(1556,131957099847791),(1558,69825498677327),(1559,50583239565331),(1560,45084607799346),(1561,164382223220766),(1562,31435871780643095672332324),(1564,83419239239165634297397269),(1566,113262651236535),(1567,102266125508775),(1569,572025879736836155),(1574,1008922873152626741),(1575,98531217803721369717325846),(1577,8523669583),(1578,7449755727),(1579,4612194985665399988265),(1581,1080956278068961333),(1582,92367097372725),(1584,1541626556098776884667132072394770),(1585,10256813081834014621720),(1586,4132561623149539852316),(1587,130305014317181),(1588,16980517089),(1589,1342132618984276011),(1590,21104029974469335514477812982061695000),(1591,2804103279580172009500),(1592,6308405267),(1593,9445746381771073061017),(1594,29017651170518961221894172),(1595,1765463286167887918),(1596,3136216737648679919641),(1598,283757564930498568),(1600,23576414872910430543773720),(1601,563003285842649141),(1602,1499238),(1603,69826572574774),(1604,981853444753547317),(1607,7121285486198861906070),(1608,38388006895683750760767516),(1609,986394981894971547),(1611,38387859384773308255117337),(1612,8265006136216093392916),(1613,562984042241605677),(1615,130857723322411),(1616,544964694721716244),(1617,1085491219281576092),(1618,4686035980413936533557),(1619,14698496159),(1620,16980467868),(1621,423388948615307290),(1622,8265006136216094154808),(1623,986394981894955163),(1624,98966449619093),(1625,54432134479939),(1627,1008922877649961085),(1628,53332622811168),(1629,2576106208444534757723646439161880),(1630,1053954476615459010),(1633,3579091738697908314141),(1634,131407411994782),(1637,4612231016109069262903),(1638,105565331120222),(1640,6308929606),(1642,6308798531),(1643,1144037462735388731),(1645,50583642480708),(1650,77380144857966264442167465),(1651,13624737989),(1652,118761551651016),(1653,4095645589514247020552),(1654,68727060570157),(1655,68727060521005),(1657,4612194982365254492201),(1658,68725651234845),(1659,68725986779165),(1660,8301940156211544694937),(1662,495453140528382022),(1664,140754468872348),(1665,7969952739552263577650),(1666,1765463285496799278),(1667,106115020128409),(1670,77379554463061318086918296),(1673,117570913942362951726284822),(1674,4611978783192714027033),(1675,4464621033074113126441),(1676,1067481767097942170),(1678,130304678666394),(1679,436892599262306329),(1680,9445854494552757969056),(1681,126457663250629),(1683,382851052867067929),(1685,3800349060048760324114),(1686,75264524574546076341141640),(1687,463915846495297561),(1688,138554371817629),(1691,1144028117624897718),(1692,9371900852631214473310),(1697,139653682086112),(1698,571987942693027887),(1699,68725181423645),(1701,68726724976693),(1702,16980385985),(1703,508960090381574217),(1704,69826572460111),(1705,5704753181),(1706,5704917069),(1707,69826572312638),(1708,69825498406943),(1712,6899505672515987587135),(1713,6899654294052537065554),(1714,4706090994732827617749172052443158),(1715,68727060471853),(1716,698225990808482368784529850389),(1717,571987942693027871),(1719,1751970081485447198),(1720,9187564034978299257016),(1729,68725584338964),(1730,68725584339004),(1731,831929559901820997195992203296),(1732,960675323987496034489292357664),(1733,270246767524896803),(1735,83569192640567),(1736,8855491103258720591966),(1737,218259971137554),(1738,6577365042),(1740,6510305302),(1741,8523571262),(1742,8892393605753562800324),(1743,213307940339721),(1744,8707921618526691352629),(1746,8523571222),(1748,69826169856062),(1752,56631359135817),(1753,69826572542043),(1754,10403119255),(1755,1062978720179380399),(1756,1121528812863496361),(1759,7121298996997744017558),(1760,5503574038),(1761,69825498677328),(1762,69826370871327),(1765,932356736383549611),(1768,8523726939),(1769,130305551278274),(1770,34155032438498081972142108),(1773,4132561623149070090268),(1776,8892344072204908503200),(1778,918840439003775129),(1780,9445818456959444754633),(1782,69826572066863),(1784,98532140231007493773918274),(1787,106115154485396),(1788,9298212978621948969053),(1789,23576045938032805247467550),(1790,70126184012814281074090120),(1791,118761551470745),(1794,16712024256),(1796,56631157760073),(1798,38387416644909388329082962),(1799,68726725288021),(1801,17114833121),(1802,490928097672495149),(1804,72845197051658138817970329),(1807,68726725025851),(1808,69825901084719),(1810,69826572116015),(1812,1058448727910678691),(1813,562996688169050185),(1814,562985691307679776),(1815,31435871780657390867111959),(1816,68725181521949),(1817,51682549948447),(1819,837759151493054619),(1820,4686035994707789045816),(1823,69825901322313),(1825,572019282062999599),(1826,140754468872427),(1828,59929893904416),(1829,490928097269751840),(1830,116561924382917),(1832,17114833089),(1835,117110136406169),(1836,1071986469458370723),(1840,3837197517698202148902),(1842,69825901371471),(1843,382838957366747161),(1844,55617340003330373889319048),(1845,878304192523108507),(1846,54432000286740),(1847,810737553594581141),(1848,69826572542049),(1850,12349513749),(1851,571989592027619366),(1859,8634085149369223168093),(1863,842272647731691668),(1864,2576143350272859847990536810676254),(1865,123710025195694),(1866,71637525768281353465749659),(1867,1004412131129745566),(1868,70126220762172394527023240),(1870,864788446912536744),(1871,873787398823288983),(1872,123159329726664),(1875,8523323606392395554974),(1878,140201558548671),(1880,72846562344937564031951017),(1882,126457260343401),(1883,120409073991837),(1886,68726725238869),(1888,864779649745617045),(1892,16980582593),(1896,9445602261084432310432),(1897,8707921659766498492578),(1899,1013427027838517396),(1902,106115020071065),(1903,1067454278904684692),(1904,8486511180289757937703),(1906,9372026958920352137279),(1908,292766964684890131),(1909,8486367065098930667583),(1910,1085494517682479270),(1913,1058466322647072955),(1914,32946032777861764011687964),(1915,126455112474729),(1918,104466155413667),(1920,38387527320874626991898654),(1921,74961259993873605262114980),(1922,17114833137),(1926,69826572410959),(1927,101167217844387),(1929,864791194214801465),(1930,5704826902),(1931,130304880107693),(1933,72846562344937562890952873),(1935,6789217065226944659604),(1936,123709353566356),(1940,161083554103324),(1941,633898146676441610717519790248),(1942,9445818463005819003055),(1943,106115422937242),(1944,113262516986039),(1947,1157548814259364036),(1949,8855446054064213532768),(1951,8560212598639050645640),(1952,8892402629445357707420),(1953,7859195713916340969522),(1954,128657558904986),(1955,72846303896839356083912840),(1957,562982392571445274),(1962,8892402629446632571036),(1963,32946106618881253572853788),(1964,32946217245302501107204124),(1965,11476992165),(1966,29017651170518961557438492),(1969,123159530414173),(1972,15033426015),(1975,17047478463),(1976,633898146676459625116834734236),(1977,15705358435),(1978,1144046261780742239),(1979,1035951068121186399),(1980,1144052858850607199),(1982,136901345747107),(1984,1053968770064703592),(1987,123159530414188),(1988,117110941851801),(1989,17047478334),(1991,106115154485412),(1992,131955623329875),(1993,481942341645951023),(1997,100617462063273),(1999,72846562344933714600403120),(2000,102265185853589),(2001,64382827035356422594650261),(2002,986407079945781434),(2003,129758144225455),(2004,1080990369439539262),(2005,128651384119358),(2008,860290344910356643),(2009,105561236906037),(2010,139654083698785),(2011,138554573144173),(2012,105564391481393),(2014,105565196886077),(2015,9445818463006825767088),(2017,131957099831356),(2021,100063678767145),(2022,99517144965268),(2024,1144042963649233000),(2027,8633941019887630368831),(2028,959373385405841557),(2029,972894630520987810),(2032,100067638714425),(2033,9371765743541136859193),(2036,999919527021469858),(2037,100065759666233),(2038,873787398487720084),(2040,9371999958215322099796),(2041,138551350755387),(2042,100066833408057),(2043,1058467972921122978),(2044,105565599539292),(2045,106115020202153),(2048,837753097467387927),(2049,105565196853305),(2050,824258248953856148),(2052,139653682085999),(2053,4464575970687882510377),(2057,71939277558298949392384158),(2059,1062954527165358244),(2061,1080992568865448047),(2062,105565600006207),(2064,9408924974858399916207),(2065,123158188703871),(2066,1080992568865448030),(2068,100064081854523),(2069,9187491964738602213512),(2071,123709756498079),(2072,1053945128685944986),(2073,128658296528990),(2074,105565599555678),(2075,17046552670),(2077,139653682086111),(2079,1085480772847411358),(2080,1144042963649167542),(2081,1144019870952112222),(2082,122608030015637),(2084,7859231816388424515733),(2087,128657893875825),(2089,864793395117137981),(2093,8892344072204908503199),(2094,8781713157804248031390),(2095,756674562896650293),(2097,76171182144862937220243660),(2099,8855301948775836131449),(2103,9445746397714729656473),(2107,139654083764327),(2111,9371981919625543467102),(2112,8855473085561676226654),(2114,102263104979009),(2115,9150593983987880329397),(2116,139650460467310),(2117,819738703185780789),(2118,74960485185585962558881940),(2124,9445818439364909588640),(2125,77379517465980482560008347),(2131,9372081028500267327591),(2133,737844302162181460226912567322),(2134,8486322012608304758866),(2135,5719862355572906663225815044677650),(2137,76775645059171102991540426),(2139,100617462030500),(2140,1008908579635978298),(2142,8892344059559182409888),(2143,118761551274137),(2144,129758144192687),(2149,12550791322),(2150,8486367067297953923135),(2151,9298167936026860560442),(2153,8855274923878597517424),(2155,106115020169380),(2156,56630553681942),(2157,123709353795737),(2158,7379562422875380580415),(2159,810717760304193591),(2164,842268249215500451),(2168,1080962877890748475),(2169,8707921675710759395486),(2170,113811936993429),(2171,1053962722549907605),(2172,99517144998041),(2178,105561639608375),(2180,139650863120478),(2181,1080994218401947820),(2183,9371810782839703797886),(2184,7822284278447064383547),(2185,1080992568865447998),(2189,562984042241630250),(2190,255045571884759093871313739806),(2191,117111143178397),(2192,7822239241349198676025),(2193,8191340774156578226328),(2194,16980517099),(2195,60480119693379),(2199,756688308402659385),(2201,105563922063512),(2204,139104396083425),(2206,8892344075503443386521),(2207,572010485298888735),(2214,153824911901540238392472745097629421240338),(2215,9445746381770133414041),(2218,117111613096084),(2219,959378334483194011),(2222,113262651203738),(2223,77380144857966262831407275),(2224,463922443565129759),(2227,16980517097),(2228,117111478722713),(2231,123709353992393),(2232,101167217778845),(2233,68726725288013),(2234,1121528811856863385),(2235,633898146676441619514552549552),(2236,139101845414044),(2242,100065759445074),(2243,16711942336),(2244,8264825944948106477623),(2245,123153825620023),(2248,1058448727709048926),(2252,4169459615997977174063),(2254,138554573168797),(2255,3136216737648679878681),(2261,7084405511049885106344),(2264,14966317118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399a34dc0791fd9 0x429c4c8470b870e 0x1c8e7d18fd88e1f 0x25604a80911381) (w 0x15cc00d876b0bc5 0x178e29287d50ce6 0x348c01e84f91e55 0x1aa40668f208e83)) (q (w 0x15cc3c285250e82 0x1f54339876b0bc6 0x154c0668d2c8e83 0x1f543c285250e82) (w 0x3362f185730ce6 0x189a2a9c44d0f51 0x1e142f18d2d01a2 0x1f5429285730ce6))) (q (q (w 0x34472686a88e83 0x19cc3ea87851a42 0x1d0406685e30ae6 0xb42698bfa819b) (w 0x1f542928741019a 0x3cc41b940cd8ce6 0x217470f892e81a3 0x3a5400545e39232)) (q (w 0x3ec4438803900ae 0xdcc235814906ee 0x96412982e30bc6 0x1abc36886d90052) (w 0x1d065d087208bc7 0x1f923bbc35118e5 0x204654479982de 0xce448347a98aa2)))) (q (q (q (w 0x25fa19cc8b3126a 0x46c05f47b1956a 0x17240ad40bf822e 0x329c03b859482b7) (w 0x140c2e286008b93 0xb3e16789468a07 0x1716486831311ad 0x3182207c40f1861)) (q (w 0xc741c38bf714f2 0x1f963358ce4863b 0xb6418b818518dd 0x2fa4869431785aa) (w 0xe8c166835f03c2 0x1d9a3f4c185033e 0x1504076803118d6 0x2b4c18c8071060a))) (q (q (w 0x212440c88250fd2 0x201c4018a73106e 0x326c1c38317008a 0x271c263911b057a) (w 0x29ac1d18a450226 0x17e42c385bc860b 0x131c15e8bc10ece 0xe8c5228113138e)) (q (w 0x1a14026431794d6 0x201c44686bf0633 0x131c15e8c9b0fd3 0xe8c5228113138e) (w 0xc16182872514d6 0x25944aa83871b09 0x2026182892e9003 0xc041a8833305a9))))) (q (q (q (q (w 0x232a199c387057a 0x74480819903aa 0x15cc385919f18f2 0xaf45418785115a) (w 0x43c20eac7d9070e 0xb340ea86670cde 0x2024400808b0666 0x40a20eacc4d12aa)) (q (w 0x1e744bf90770eda 0xc407643338ed6 0x31946138c9a8ccf 0x1c9415e804d0d0a) (w 0x352c2638b430666 0xcce4b883870f1e 0x9ac45e83071139 0x1742a1426b859a))) (q (q (w 0x36e42bc826b05aa 0xe1c15e876d0ad2 0xc14497833303aa 0x81c0528882860b) (w 0x3f0c35786ab0d4e 0xecc88d82191a96 0xe1c18087851202 0x7543b683050ad2)) (q (w 0x340c19988090fb2 0x7542b48387057a 0x30420eac9890666 0x25c2182c24b1e52) (w 0x1da40ea43079912 0x38e071836c83ab 0x161c29d81851e95 0x2fd434680e28667)))) (q (q (q (w 0xc1e012830681c7 0x226229dc41b09f9 0x1f0c1538a1b0c26 0x327c88d466f8e02) (w 0x16223c2c39b0e17 0xd3423a8131078e 0x182409c82d50a9a 0x40841548301083a)) (q (w 0x286c33785c10bd6 0x12443c2876f054e 0xe1c15e87010d4a 0x1f0c012879d03aa) (w 0x1c2a098c981060e 0x4e60ea8909073a 0x25aa22cc60908b1 0xccc40146098a6a))) (q (q (w 0xe14125866f98ea 0x352c263831b14ea 0x75430483870f1e 0x14fc18385f9004a) (w 0x92c2a0866e8c13 0xc6c53a82d5070a 0x75415e86090f7e 0x131c18385f9004a)) (q (w 0x18261c3878f1a96 0x9430485351255 0x24cc5f189308c13 0x38a337c7010e0e) (w 0x3d0a071c6310d72 0x17ac3b8841d135a 0x24cc3528787132e 0x94495876701c6)))))) (q (q (q (q (q (w 0x754337878f098e 0xc1c6a586af0c12 0xda220ec2bd070e 0x1a9c10c841d0e8a) (w 0x1d9c33780e31266 0x1f0c01282bd1256 0x352c26386af060e 0x86630483870f1e)) (q (w 0x1d9c1c286890fd1 0x131c39282bd0636 0x18241c3878f1a96 0x1dc409c431b8432) (w 0x8646a586af0e02 0x4e66a5804d0636 0x1d9a10cc8990bd9 0xe1c15e80e30666))) (q (q (w 0xc6409840e3898e 0x4c66a586af0272 0x1e3c2d680e305d9 0x281c071c3871a96) (w 0x4c41c38b2f12d2 0xf2c6394139804a 0xc2419089071166 0xe1c59781390602)) (q (w 0x4e618387c70262 0x23f42208d852241 0x9416687712116 0x422a176c3090f8e) (w 0xa9420281770ee2 0x232c17685ed079a 0xa963e38301063e 0x42ac31585832159)))) (q (q (q (w 0xccc3b381870fde 0x2fdc0568803140e 0x201c4248d850b1a 0x131c3fa881b05aa) (w 0x1e3c1c282bd1a96 0xc12176c3871ace 0x1942f7862b13a2 0xbb42de88fd12ce)) (q (w 0x281c18385f9004a 0xe14013888105aa 0xe1c3c78d4b098e 0x1dbc4c182bd1ace) (w 0xe1c09c82a50ee2 0x261209cc3070262 0x4e609c82a583aa 0x3182176c3050ecd))) (q (q (w 0x61c85585831966 0x20dc29a87671822 0x281c12588071092 0xe146a584c7057a) (w 0xa947d98bf70f1e 0x7220c3c3870272 0x2fa41f8839f016e 0x18ac4978ccb052a)) (q (w 0x304433089db1076 0x14fc597858d106e 0x206c403884905aa 0xe1415e84c70fea) (w 0x352c503824b0f1e 0xe1c09c82a51f66 0x161c3b38c11063a 0x16342fc8c75106e))))) (q (q (q (q (w 0x212416a853f165e 0x131c3fa881b100e 0xe1c3c78385057a 0xa947d98a070496) (w 0x72609c8d4b060e 0xdac7a58269047d 0x72418cc387057a 0x92c4038849165e)) (q (w 0xe146a584c7140e 0x4e43c782a51f66 0x38c35f41c9870e 0x17e429f8c750392) (w 0x281c1258027111e 0x1e3c1c28d4b098e 0x4e41528fb3070e 0x36144ad40e3860e))) (q (q (w 0x8fc88d41c992d2 0x30e2018c0310742 0xc40768d85030e 0x7245978319008a) (w 0x206c42480e3132e 0x92c3fa88071056 0x3ecc50382d5070a 0x352c3c784c7054a)) (q (w 0xaf401281310272 0xbb2018c3870f0e 0x352c26382bd0666 0x38e1c3878f0b5a) (w 0x2b4c16c83210b19 0x206c424800501c6 0x25843fa88071006 0x15fc6c285ad0f7e)))) (q (q (q (w 0x131c6b38b2f057a 0xc4392878f1a96 0x31aa098c38703aa 0x4e688d8a450cce) (w 0xed41db8c6b04bd 0x1dcc6c98992830f 0x1d9c09c81871fc6 0x21242c6854100ca)) (q (w 0x201c401882b1036 0xb64190811d0fea 0x2cbc15e82cd15a6 0x1e3c6a584c71ace) (w 0x4e20e4c3870062 0x1943b380ed026a 0x1e3c6a582bd0a82 0x42ba09acd47070e))) (q (q (w 0x67c0008139830a 0xc6409a82d5063e 0x201c4128813106e 0x2cbc15e8d47027e) (w 0xe1c3c784c71ace 0x4e211fc1c91a96 0x1d9c0cf831900a2 0xc1441588371092)) (q (w 0x2cbc15e87f5100e 0xe1c3c784c71ace 0x61442240519a96 0x1440898f4b0632) (w 0x8fc4b080050273 0xe1c597878f0392 0x4c401887251ace 0x1d9c0c3836a847f))))))) (q (q (q (q (q (q (w 0xb642a08065026a 0x352c15e800500a2 0x269409883870f1e 0x4fc40988251a8e) (w 0x8fc018872512ba 0x2cbc09c405183aa 0x7241c3878f1ace 0x17e463a4131854a)) (q (w 0x78418f8cd7070a 0x359c16682a50262 0xc43c78d4b098e 0x4c6028853f070e) (w 0x1d9c60880051311 0xc642c38837057a 0x131c2d688071092 0x2cbc6b3878f1a96))) (q (q (w 0x4c41c380310e4a 0x4d61908984800b 0x201c40d88490b1a 0x1456982d90fea) (w 0x14429f81310b5a 0x1e3c5978d67098e 0x7541c382bd1a96 0x1c2028c983000b)) (q (w 0x206c42481871b0a 0x18ac3f887f31056 0xdb44bf80450c5a 0x3f841218c9b0ee6) (w 0xb344c2898918ca 0x2b4c002803103aa 0xb643c7811d098e 0x352c0268685070e)))) (q (q (q (w 0x75409a82bd0ece 0x3b2098c38715a6 0x26241b683b70b0e 0x20943fa82431936) (w 0xc415e88171036 0xe1c3c78d4b098e 0x4e409a80708273 0x75409885410092)) (q (w 0xb643c7811d15a6 0x126a024c2bd070e 0x273484541318fb6 0x232c18488ff11ee) (w 0x1a3488d4135863e 0x75415e87670706 0x161c63a41399a96 0x131c07183f8830f))) (q (q (w 0x352c12583870f1e 0x15040c340e38092 0xb541c28c650272 0xaf43c8831f148a) (w 0xe1c3c784c7000a 0x4e60248d4b0496 0xb542a080e318e9 0xc143b3824b0bf2)) (q (w 0xe1c3c78d4b098e 0x61e1c282bd0092 0xaf41908b3718c9 0x131c024824b000a) (w 0x22b46a583870f1e 0x352c0268685054a 0x161c6008c748393 0xe6c88d8a45030a))))) (q (q (q (q (w 0xc143b388cb0f4e 0x17e43ed81770272 0x29cc02881c9057a 0xe1c3c784c70496) (w 0x31ba11fc0491a96 0x92c1c3878f098e 0x3b2121c0491a96 0x6141b4836d076e)) (q (w 0x607182430002 0x20ac11f8bc103c2 0x12412582bd0fea 0x352c1c3878f098e) (w 0x4d4098897081c7 0xdac465839b0562 0x16dc08983850272 0xaf43c7805101c6))) (q (q (w 0xa940e483e3070e 0x92c34686be80a3 0x90c0f0831681c7 0x21fc07187671802) (w 0x201c3fa8a73111a 0x446c52281850226 0x1415e89370746 0x1e3c26380490496)) (q (w 0x7540288d4b070e 0x1fd44158000800b 0x131c024824b057a 0x66a583870f1e) (w 0x40898bbf06d5 0x1e3c15e835f03c2 0x61a000c38700a2 0x417c5e18bc10272)))) (q (q (q (w 0xe1c028878f059a 0x3782000c001000a 0x44c440058ace 0x68c01740018062) (w 0xd4c85f80190c6e 0x28b401740318cf2 0x27dc11583768093 0x38e1a188b080a3)) (q (w 0xa2a076cd870c05 0xa5a089c731056e 0x94c3a341319bda 0x4e61a68c72826b) (w 0x38620c2c00f005d 0x16fc5684187869a 0x641a681770d32 0x61e15881868347))) (q (q (w 0x17b4370870d0a09 0x72633b852515ba 0x33920eaca6f0f45 0x3440a4423f8cee) (w 0xba121c0390076 0x8ac07e80f3094e 0x21e447240fd8466 0x1a943d5879484bf)) (q (w 0xdd407980fd139e 0x2402145c3d906e6 0x245214bc8ad14fe 0xa9648989231b0a) (w 0x343215ec2c50ef9 0x34840d781250506 0x22c2a185690a4a 0x44463241258faa)))))) (q (q (q (q (q (w 0x16242c5824d0976 0x6be2d18b170f1e 0x28ca141c0531195 0x95c39d42d582ee) (w 0xbb63ca82d9880e 0xbb2141cfcb0505 0x86452d42ed98d2 0x151a10cc7c702ee)) (q (w 0xbb2183c52f0b3e 0xbb6029834302ee 0x3bd218bccf313b5 0x9cc1fe43199aa6) (w 0x7aa18dc3c106e6 0xa24611866105de 0xff445f8913123e 0x2e2c3d2839b0636))) (q (q (w 0xa0c029898903d7 0x442e090db1202 0xb542ba817715a2 0xd0c2f285e9007e) (w 0xe6c3cf8bd285df 0xa2413986d2863b 0x47c14883988513 0x1abc3c5878d0e6a)) (q (w 0x247414483fd1f4e 0xc743d18a270db6 0x19843fb887b0a1a 0x247c577894904c6) (w 0xf8c49188bf1226 0x444099428984ba 0x8ec348836906de 0x21243b3802f031a)))) (q (q (q (w 0xdc2ac807f1056 0x23451480d7100a 0xecc4e48d6b0267 0xa241618be51cee) (w 0x9742bf82cd03d6 0x11844c483430636 0x44f486d85f900a6 0x440bb8575161e)) (q (w 0xa0c1a1803915a2 0x5dc1778d4d1202 0x4cc4e440118aea 0x2f946a283b31cee) (w 0x15fc1a182c31312 0x14342ab83168267 0x19843fb89bf10f6 0x247c712894904c6))) (q (q (w 0x248c49288bf1226 0x4ce09482230266 0x4cc01f85190c3d 0x436c587913d1a9a) (w 0x14c14189010bf2 0xbbc2ba801108c2 0x25d406b401182ee 0x25946d2808d130e)) (q (w 0x5dc1a1898912aa 0x462ba8f890022 0x4600887d305d9 0x1fdc284887513e9) (w 0x244c1dd86eb0dbe 0x1eb424c891f122a 0x35e5c587a50f42 0x330c1b383af09b1))))) (q (q (q (q (w 0x21344b089250267 0x35c46b897d12de 0x172a06bc3711772 0x11e20f5c97d109a) (w 0xb7c0f587a51eb6 0xf8c1b880d71a0e 0x3e245dc8343015a 0x44480805308c2)) (q (w 0x1eb45788cba81af 0x254c52f896283d7 0x43c640428983d6 0x32ac511830707ae) (w 0xa244b6895f12f6 0x6243d287ad0776 0xf8c53383711772 0x3e244c48725015a))) (q (q (w 0x35e008890101ae 0x151c02c8e7112b5 0x262453383431cea 0x39c47c840598022) (w 0x3dd43d2428988f6 0x16cc43442ed944e 0x3dd44ad89490b5e 0x12fc28642ef92ee)) (q (w 0x2524089872f10ee 0x39c44a988c91e76 0xee41dd82ef0dbe 0x1643cd86af05da) (w 0x2b41f184610512 0x299c00889011312 0x32a202cc98100a6 0x21b422741139dba)))) (q (q (q (w 0x16608980588513 0x257c57785cd03d5 0x3554215411392a6 0x36546e18a990822) (w 0x35ac616880b10be 0x131421541eb9a8a 0x3d5a176c545081e 0x98c3c7878b0aae)) (q (w 0x35140f5897b1292 0xbbe4f781eb9ad6 0x279218bc099189d 0x25245778d45081e) (w 0x26fc29883548637 0x106218ec2c7058a 0x1e8c2e084af0db6 0x9741dc87ad007e))) (q (q (w 0xb0c8678223063a 0x11842a484c30636 0x39d44a48aef0a5a 0x21f2177c46105de) (w 0x3fdc4db825b085e 0x88c8c88ef306ea 0x29543d290cf0736 0xbbc4a981130b9a)) (q (w 0x6043c5425b87c6 0xdcc1cd87a51ef2 0x17417289191eb6 0x7ac3b282c30a8e) (w 0xc72089c3e30226 0x1bdc6b7881700de 0xb1c05682cd0f46 0x205c03785308303)))))))) (q (q (q (q (q (q (q (w 0xbac40589bf0ac6 0xb342dd81810772 0xb143b28aef015a 0xbac2b04181858e) (w 0x7ae3b285cd1476 0x7ac4a9818112f5 0x6066fc87651446 0x203c43683170fdd)) (q (w 0x14b431886290fee 0x35145778d951292 0x35bc6408d8883d7 0x2a3c2db85b50dea) (w 0x254c4af8e710b9a 0x6046a2853703d6 0x96c0898df915de 0xf8c230898900b2))) (q (q (w 0xa0c0298343015a 0x45a406b80111202 0x405c2f686208023 0x1cec49c82d90802) (w 0x5dc2ba87c70432 0x25ea02cc0530686 0x25b446a895f0266 0x263c06bc18906e2)) (q (w 0x44e0c482a50f1e 0x2f3443382ed12a5 0x4ce2b086bb004e 0x606013886705d9) (w 0x1e2c677838b0265 0xb0c0c4837101ae 0x254a099c35f0226 0x6040f5c9510b86)))) (q (q (q (w 0x1e2c677838b0d76 0xb0c0898133131e 0x4ce0c4837106be 0x1e3c3c582870631) (w 0x62416683e303d6 0x606012898f004a 0xbf210cc2730f6d 0xdcc10c83fd02aa)) (q (w 0x4cc0c08919078a 0x940c483e3035a 0x244308f1e8267 0xffc0b582af0016) (w 0x28541e284e9101a 0x6063e280250686 0x180c4a981f712c5 0x1eec2e0891901ae))) (q (q (w 0x5ac154803f0e1a 0x62420083ff02aa 0x2b401287c50e4a 0x70c46640d787c6) (w 0x151c0f541ad8372 0x205c640806f0c06 0x45c076406f9016 0x202c43b806f0046)) (q (w 0x3b841b38099035a 0x2edc17981b31dda 0x1c941b884610586 0xf3c01f891909ae) (w 0x44c06b839b079a 0x1640c481330302 0x2b416683e308c2 0x3e2401280530686))))) (q (q (q (q (w 0x394414189010022 0x11243b040118022 0x1663d98ed68047 0x154a037c09d0f15) (w 0x17040a8814b06ea 0x15dc00f80db1312 0x1f54310409d8eea 0x1da436d816d013a)) (q (w 0x45d4066409d8aee 0x27840a440d7814e 0x2d4206dc7690eda 0x2763b6876b013a) (w 0x339a076c00d1ba5 0x44e2aa85510ada 0xac4382856d0f99 0x4ce19e8db9069e))) (q (q (w 0x21bc2cd86cb0e8d 0x1e5c3bd854d19ce 0x1dac04587c911b6 0x237467390b28313) (w 0x1dac04587690a9a 0x12bc85941898312 0xf041e1803f20c6 0x6b63b4876b1de6)) (q (w 0x28142aa89c500ad 0x17245c484f709a6 0x12a42cd89df10de 0x22c3b481ad005a) (w 0x11244bf41ad8ed6 0x15c445680971332 0x250c0458bd10312 0x1dac3b489711312)))) (q (q (q (w 0x1da43b589710606 0x6e6658868e8313 0x18e43e6801d14b1 0x36e4312834f0562) (w 0x1dac7e841eb8cea 0x7ac11c41f78ed2 0x22c3b681f71d6a 0x26242e6876b0312)) (q (w 0x1a3a0f5c9710ed2 0x7de38d8f5501f6 0x93c3ad87790eb1 0x1b1c43886a71d42) (w 0x2048d89122849f 0xecc6738113223e 0x1da44c481f71232 0x3d543b5808b17a2))) (q (q (w 0x44e0f58189049e 0x1a9405a80ed1735 0x7dc08985c90b2a 0x7ac0c4876b0116) (w 0x3adc2e081c0816b 0x12a4351802f01c2 0x2f443b48989194e 0x6240f580b516a2)) (q (w 0x95416e8cd681c3 0x1dfc3c1875f055a 0x24642a687690ef6 0x149c363876b0116) (w 0x62438180e1005a 0x16640f580b519ce 0x7ac05a8b510d46 0x2d438185c90312)))))) (q (q (q (q (q (w 0x172205ac18903d6 0x1da421b40e195ae 0x44e1a28d7081db 0x1e3482981b90aa1) (w 0x6e630d892c8313 0x23cc026856d0311 0x6263b5808b016a 0xfc28d85cf0eb9)) (q (w 0x2464111817b0cfe 0x1f5c6dc801b19ae 0xa43b48189055e 0x1dac045856d09a2) (w 0x5ee05a80ed0ce6 0x26dc3ac825921d1 0x62628d845109f2 0x12142188efd136d))) (q (q (w 0x7748d583750312 0x1db401e851b0ea2 0x1dac045856d0ed2 0x3842a641898ce6) (w 0x45d466b89190312 0x1da43b6817b0bf6 0x3b4339856d09a2 0x3863b5808b016a)) (q (w 0x15c11381a701b5 0x15447a2843121ee 0x22c2b684d10a9a 0x44c05a80e10ed6) (w 0x2d42b680ed01c2 0xdca06dc76b0116 0xe6c5b980e19eb6 0x1db43b58fa92102)))) (q (q (q (w 0x25c43b489890b9a 0x2d42b683451ae2 0x28b441e876b0116 0x1dac04580b50ada) (w 0x1db40d6908081db 0x36c09989710b9a 0x2624764876b0116 0x19cc31c41138ed2)) (q (w 0x15440d6868f1962 0x3b40898cd71232 0x15b406d87691d92 0x461c3b5808b016a) (w 0x36e5288970816b 0x1d346538b511739 0x6c354888919ce 0x81c5d78d230ad2))) (q (q (w 0x3d02076c76b0116 0x3b485f80d7013a 0x1dac0458569040e 0x4941a48888813b) (w 0x2740538675013e 0x2763b5808b0ad2 0x2ebc81790c1007d 0x3a541428890814f)) (q (w 0x29c26980511de6 0x316c48c902f007e 0x1f2c3b4898911ce 0x1dac5d7808b040e) (w 0x178a028c0b5013a 0xbc12c82dd068a 0x1da43b6876b09a6 0x69c3a08c2481af))))) (q (q (q (q (w 0x21bc7ec84a9005e 0x1443a680d703ae 0x81c2a187cb0ed2 0x1dac5d7808b0ad2) (w 0x3f62028c0b5013a 0x22c2a181d71efa 0x134c12840d78ed6 0x81c3a6834901ae)) (q (w 0x35e3b5808b0ad2 0x165c34785c12101 0x23745ba80311962 0x150c2b489890eda) (w 0x95c3b4805101ae 0x22c10384d30db2 0x2d404e876b0f96 0xa147798fa48063))) (q (q (w 0x134c01887210d3a 0x22c2b482070ed2 0x2d404e876b175e 0x163c6d0892e8063) (w 0x21bc0538ce71232 0x14406b88e70062 0x81c3b48989013a 0xc63b5808b016a)) (q (w 0x150c052865d1c0a 0x81c0188f450ad2 0x1463b5808b016a 0x3a4c2e083c10471) (w 0x85c14090e91fd2 0x94c1b982071312 0x43dc028874704b2 0x81c2b480311e8a)))) (q (q (q (w 0x1da43b680b50a86 0xb72018c76b0116 0xc4417b405184b2 0x1da481b408b812e) (w 0x22d44bf876920ee 0x1da401889890ed6 0x262401881e4813b 0x1d3c01740a58ed2)) (q (w 0x1f2486f8986814f 0x35e0188964816b 0x2f941cd83751231 0xaec3b4898905e6) (w 0x25c45640ed97a2 0x1db41358bd101da 0x32c404e8db911ce 0x2d449785690aa2))) (q (q (w 0x1da44c48bd1013a 0x3b42bc892e81db 0x26245e8809d016a 0x250a05ac76d0ed2) (w 0x22b446580ed9692 0x2f4407688ac8227 0x27406680b521b6 0x3b61d48d9a819b)) (q (w 0x262406688c1118e 0x3360188bd10ed2 0x27e33a8349013d 0x1dac4628d2f1159) (w 0x436c5e880310eda 0x3342b487930ce6 0x250c04e80b5013e 0x15a406687930ce6))))))) (q (q (q (q (q (q (w 0x27604e80b5013e 0x259c3b48da51311 0x436c45780970062 0x1dac05a809d17a2) (w 0x26240188854813b 0x1da44c491050ed2 0x2744aa409f97a2 0x16245c582aa816b)) (q (w 0x1db481540cd8b16 0x252c0664125813e 0x2f82066c9671322 0x1da44c485d71c12) (w 0x163c465417b9286 0xc44b2809f02f6 0x363a04ec09d12aa 0xc43b48989116a))) (q (q (w 0x1dda05ac0b517a2 0x1f643b68bc707ba 0x27c05a83510ae6 0x5ec241888a82f7) (w 0x27c3ec80b51506 0x7c0928112813f 0x2f8404e809f03c2 0x3b244ce409d97a2)) (q (w 0x2ee44c4876d0ed6 0x1f243b48031013a 0x2745dc8a6c813f 0x2d629a87690062) (w 0xc404e8bb90c89 0x814089c5a30ed2 0x1dac36d80b5129a 0x1e8429a8769013e)))) (q (q (q (w 0xc404e8bb91312 0x50205acbe10ed2 0x138402d88ab0266 0x1dac1ea894112e6) (w 0x2745dc8bd10eda 0x2d43d087690062 0xc404e8bb91312 0x3af47f8405b8ed2)) (q (w 0x44c4a9406780ce 0x35c42b68535013a 0x1a9a05ac05b068a 0x3af4357823f1eb6) (w 0x1dac16e8067016a 0x35c42b687d70ed2 0x19e36d805b068a 0x2f444bd822d116d))) (q (q (w 0x27404f805b22ea 0x16c03387a080b7 0xc404e8bb91312 0x37fc456405b8ed2) (w 0x260c37280cc80cf 0xf8c5dc8bd11312 0x16c01880a50a6a 0x1da404e809f11ce)) (q (w 0x15c445740318ed6 0x8b44c180670dca 0x16c05280311812 0x1da44c4876b11ce) (w 0xc606b809d17a2 0x287a02dc229005d 0x2622033c0d7013a 0x246429a87691ac6))))) (q (q (q (q (w 0x35c03389711906 0x27c4c38031013a 0x262406d892e8063 0x1da45e8809d0062) (w 0x19e71785628063 0xc4c0db899b124d 0x218416f409d8ec6 0x466204fc1a70662)) (q (w 0x1343c540a58dd2 0x33608f8c74816b 0x35e32881f917f1 0x291a06dc1a521ad) (w 0x44e01e8335187a 0x1b943988261150d 0x90425c89da824b 0x1cdc3c6878b023e))) (q (q (w 0x4f44df86e51136 0x2a5c32981251462 0x1b9426d87a0824b 0x22b2092c653024a) (w 0x49a099c971153e 0x202c05e41418102 0x5ee29184d4817b 0x3a5a0c4c1a52009)) (q (w 0xc444f3415182a2 0x5b474f80d4835b 0x5b63b2806681ab 0x70601e803900ed) (w 0x26fa0ebc27722ed 0x1e6401f41dd8dd6 0x286a0f2cf9f0a3a 0x19dc06c41eb964a)))) (q (q (q (w 0x7de37289ca81b3 0x7e621a8513091d 0x81610982550429 0x8140e680a107c1) (w 0x7e401784eb0862 0x2652050c0190676 0x81402441f98146 0xcec050803f03a2)) (q (w 0x146c24640a18032 0xd34061420588aa 0x1b9427f40c38102 0x84e71f8942840f) (w 0x274a10ac3f71581 0x238c4bb406580ca 0x65613d8194842f 0x2f72111c1cd1c51))) (q (q (w 0x43c07542398716 0x3a743ad4045808a 0x10c17940eb8d4e 0x43e14988ce8087) (w 0x8fe45682791201 0x93e1fe874b0801 0x2872128c2b1229d 0xcb4291851d187a)) (q (w 0x10043ed889684b7 0x9860bb8331077e 0xfc2135c329182d 0x28e4060427782ca) (w 0x2a44508814302ea 0x30628e85230fb6 0x4be1f5812f07e1 0xbc213dc72b071e)))))) (q (q (q (q (q (w 0x376a140c1c3074a 0xc5b04283849a 0xa9689782c88527 0x1e2c3c78c911eb1) (w 0x2a8a155caf10c02 0x1a2c09642c98b46 0x280a096c5a3162e 0xffc5088ce50286)) (q (w 0x30b442c41438562 0x18dc06a42d9934e 0x84405881cf007e 0x10d482440b18032) (w 0x1d62175c54d0aa2 0x98c4ee42ed8dfe 0x315415b42ef9446 0xbc602689c6856f))) (q (q (w 0x22c2179c11b0731 0x5ac0fc42fd8562 0x2862b780c30142 0x30e5f5880b027d) (w 0xffc61e874f1f7d 0x3f6a09fc83d0562 0x4fc30e41f9942e 0x3cba09fc25b0fb6)) (q (w 0xd041ff43038112 0x137c3ff43118562 0x1a5434b862f0972 0x128c6e58184862f) (w 0x8c411580fd007e 0x61615d8d4481fb 0x40a18dc5390ecd 0x2b8c5d883690366)))) (q (q (q (w 0x1d62081c2c30702 0xb8a18ec7570c1e 0xc7e19883750112 0x3f6a081c39d0205) (w 0x1d4c17543338ea6 0xcd62b587a885d7 0xcee4058d9f0a21 0x4474321433d8892)) (q (w 0x1b9451084491496 0x55c04980b8868b 0x1ae41c4878c8127 0xb7c1a081aa8693) (w 0xee4710434f85c6 0x70c1b38d2a86a3 0x1d9416282c702da 0x5b64f482f70ec6))) (q (q (w 0xd4e1ca86bd0929 0x1fba1aac26d10b1 0x139c2b143678582 0x92c1c6866286d3) (w 0x10e023804286db 0x29ca023ce4922e5 0xc6a1b7caf11972 0x466218dcd2b0582)) (q (w 0x13d406843718dc6 0x430435586a70292 0xe0e8c890248703 0x250a0d8c1b11c51) (w 0x1a7c23543859a9e 0x87e619821e870f 0x2a3a0c9c193048d 0x1f0c0f541238246))))) (q (q (q (q (w 0x1a9c07e86a483d7 0xe3e28f8488848f 0x261a1cec0311309 0x25ea1d0c971162e) (w 0x447343af9b32 0x286c3098b12876b 0xa9e3e18701054e 0x39c1e1c4571699)) (q (w 0x3ab428e87b90562 0xf0c3aa40e7854e 0x1c043e187b90d02 0xa9c3b78ead0a3a) (w 0x6b21e1c03101ce 0x22b448088cb0586 0x1dc41cd81ad9232 0xf0c89e80e7078a))) (q (q (w 0xa9c3dc876f12fe 0xa9e15d821481cf 0x3fb4256845109f9 0x5e48998ec112f2) (w 0xf0e01d85750152 0x2e7412384ad1fd9 0x3140658b9f169a 0x39c3b8850f02e6)) (q (w 0x31638087c30bd6 0x155476b8ce70a75 0x5e42bd8ec10056 0x187431183c3018a) (w 0xec2f5851d0a1e 0x39c38087c30ee2 0xb0c10a40c58062 0x242402089368197)))) (q (q (q (w 0xe72020c0311e26 0x19a0bcc901084e 0xb2c48840678892 0x282410a406780ce) (w 0x14d403342158ec6 0x26144808b4f042a 0xc4012896502f2 0x85633b835880cf)) (q (w 0x3cb2123c0e7125d 0x18740b985ed169a 0x14943e185750c4e 0x18742e088ba8597) (w 0xd6601285250f86 0x159c88885a701f1 0x3fcc12382cb06b2 0x3914033802512ca))) (q (q (w 0x39c1cd80c513e6 0x27cc48c87710f86 0x3912033cbd7018a 0x40c48c40c58f86) (w 0x24043e18a1b061e 0x1c043b8806703d6 0x24bc0628987073a 0x2df43c5406781ce)) (q (w 0x1abc0fd8025130e 0x2df44c340c580ce 0x270c1d282f681cf 0x162207cc44b1a56) (w 0x944b28bcb0a6a 0x94352849101ce 0x3140fd80670e02 0x8441a6801c804b))))))))) (q (q (q (q (q (q (q (q (w 0x31601889aa80cf 0x19f2073c0310d01 0xc434141038062 0x7ee018867a83d7) (w 0x15ea108c0310ee9 0xc42be42478062 0xbde01887e08597 0x1f8a1acc0310fb9)) (q (w 0xc43ef43a58062 0xd76018835c8787 0x2d9a1e5c0311e05 0xc484343cd8062) (w 0xf5e01884bc879f 0x12021ecc03108f9 0xc43de43dd8062 0xfc6018908c87c3))) (q (q (w 0xd3a018c03109b9 0x264203cc02f00f2 0x20821fcc99f156a 0x33f463186f90df6) (w 0x2592203c6590892 0x3f841ce440f8b3a 0x106601289888823 0xa8207ec23301f9)) (q (w 0x159c32f42a18782 0xa8e1a082a2883b 0x9fa213c4cb0f69 0x1f1c39f427f865e) (w 0x72e01c81ca8857 0x8120e4c7c50391 0x195c17c42058cd2 0x156338805485f3)))) (q (q (q (w 0x90a06cc33101b1 0x1994609424384fa 0x24e186809284fb 0x9aa186c32914c1) (w 0x159c024426b8cca 0x10de833839c8093 0x4fa227c4ed08b1 0xe2411c413f8682)) (q (w 0x68e2b781a28473 0x6120a1c3410285 0x169c01941858612 0x116639280c48067) (w 0x259223cc4a912c9 0x12844b2447d8962 0x120e25789648903 0x2592242c5e512c9))) (q (q (w 0x12944b244958bd2 0x40608089648933 0x259207dc0fb12c9 0x164c4b240f581ea) (w 0x128625589648937 0x2592251ccaf12c9 0x324c4b244a5936e 0x12ae2cb89648953)) (q (w 0x2592256c59512c9 0x15fc25944af8b36 0x4262bf81088963 0x22005c57f0015) (w 0x15fc2fb40098afe 0x49635881248967 0x50a10ec5cd0439 0x10464c41438cd6))))) (q (q (q (q (w 0x4c6098829c8083 0x1cca14ec1730c3d 0x2c5a25cc7310982 0x4b629a812d0d6e) (w 0x207225ec09b0139 0x2d1c0c444bf98e2 0x13462b78a2c8313 0x303456b90f50955)) (q (w 0x12b482284ae89b3 0xb8c1978f5a89b7 0xdcc1ba808905be 0xe40c9824289bb) (w 0xddc865819289bf 0x2c004886089c3 0x13ae24884ac89d3 0x29ca276c5c70555))) (q (q (w 0x138227ec6b50d66 0x12947f644ff8112 0x14263fc8da88a0b 0xd6a10fc269043d) (w 0x34ba033c2b100ce 0x170425542698a6a 0x107e20f8cbc86b7 0xdd2287c4850c3d)) (q (w 0x121431145118202 0x125425545138a3a 0x5bc501451f8202 0x123427c8dfc8a47) (w 0x14c625284aa89f3 0x28946f88c551415 0x14de29a8dd10f5a 0x9d229dc0fb095d)))) (q (q (q (w 0xac401e851b14ba 0x121425642758cee 0x12aa2a1c4830a83 0x120c352454981f6) (w 0x156607a84aa8aa7 0x12ba2b0c5fd07fd 0x1bcc093807308fa 0x8bc58e407381f6)) (q (w 0x19dc583422f807e 0x169c28945698032 0xee41dd8c6c8adb 0x252457789be8773) (w 0x15c623c802e8adf 0x9d22b9c6a50e36 0x1a9202ac0550076 0x170425642758ae2))) (q (q (w 0x154e38985528ae3 0x389459d81dd0f41 0x77637681dc8aef 0x11f42fe8b33007d) (w 0x36dc72c86a50906 0x1e8463b87a28af3 0x70c100457b9c4a 0x2384588863f0c7a)) (q (w 0x120c2fe41c39622 0x12b40a5822e8403 0x154c23c8ed3095e 0x15f623e86a4845f) (w 0x12922bfc9e30d49 0x160e07d857d173e 0x36dc2fe8511007d 0x11e435545878aa6)))))) (q (q (q (q (q (w 0x16367878fd88b17 0x83410786770039 0x281401584b0841b 0x12b2107c00d173e) (w 0x455c65444b18906 0x14ec279915c8b1f 0x14f2279cca901f6 0x1b543cd45938862)) (q (w 0x182c26584ac8b2b 0x3cda2cbc5510aaa 0x32c425784ab0996 0x5746ea44cb8b2e) (w 0x165e09e8e3282bb 0x1554069842300c5 0x18e285860502aa 0x22b20aac0850d99))) (q (q (w 0xdea193c92f064e 0x18440bc437b886a 0x19b20bcc39d064e 0x374c00690f90356) (w 0x108e0418dff0aaa 0x1d1c2aa84310595 0x49c17181a5001e 0x4ac0bf808506ba)) (q (w 0xa2c65486cb0d92 0x6941ae417f8f36 0x32a404282e305be 0x16660fc802e8517) (w 0x15421bdc08306f5 0x1b3c211459b8596 0xe9436680850b36 0x2622211c79b0f2e)))) (q (q (q (w 0xea4513459d9b36 0x16fe2eb8d908b67 0x22cc48382bd0e39 0x241415e88468b93) (w 0x10242e48a270b97 0xf412e84b5101e 0x177c2f0814908c6 0xce448f45c99b22)) (q (w 0x26c42e5880e8673 0x12d42048339144e 0x17242268fa10076 0x339c4fd84cd0aaa) (w 0x17042df84ad0956 0x26246c885df0bc2 0x1e6c63488df21b6 0xce6211892f02f2))) (q (q (w 0x1d1a211c4a10a81 0x45e412984ad0c16 0x3468c842301a2 0x1e6c63488df0f2e) (w 0x1dcc1cd91128a83 0x3cdc25689fb06e6 0x237c3cb85411ba6 0x3f5a2a0c79b18d2)) (q (w 0x3dcc80d91130d26 0x39aa2e4c4910ee6 0x172425684af0296 0x38dc01d84b48297) (w 0x136c7ec84ab099a 0x52c6e985551e6e 0x237c35787970a82 0x37420a5c79b18d2))))) (q (q (q (q (w 0x31a43b984cda036 0x3f5c6d9891e8a83 0x17262eb8d9b17fa 0x52e19c85410295) (w 0x15064998db31269 0xe920a5c14b1311 0x18440a5859b02aa 0x52e3cd87970672)) (q (w 0x26240aac5c90a81 0x15065df8d9a8673 0x166c020c05d0081 0x234c3b7828e8b93) (w 0x1dc40a58e130b92 0xe1c327414b8296 0xb8c1f881f10406 0x1b6c84442038256))) (q (q (w 0xe411a8bbb051f 0x80c10841098212 0x106c09384ad0212 0x3b5c30c860b19ce) (w 0xac14585510aaa 0x436c65480850052 0x1e6c3cb86c3074a 0x3476b41098296)) (q (w 0xb8c16f832f00ea 0xac3cb83a50212 0x1e6c3618ca9010a 0x36c44bf40758296) (w 0x1dbc084c9711286 0x1d603a8e130a56 0x49e17181a907e1 0x24b41ea8a5311fd)))) (q (q (q (w 0xb844c4414b92fa 0x12d475384ad0b82 0x90c0a48009007a 0xb40d382270c8e) (w 0xccc0428049001a 0x80e63480750ace 0x44cc00485190a1d 0x89c323824301a2)) (q (w 0xccc04282030092 0x1532101c0750ace 0x4612145c4db09b2 0xe1e4c485350bae) (w 0x80c1458c690671 0x1e6a101c0750ace 0x16fc4c443d58d9a 0x12d61d2879687e3))) (q (q (w 0x21410184d987aa 0x366c2eb8d608407 0x90c004450f8a6a 0x1542004c2270c8e) (w 0x303425542278ace 0x36a44bf45c9895e 0x193c4c48981177e 0x172407d84a30322)) (q (w 0x1ce4218846f05c6 0x15442aa83a50e86 0x89c3cb879b09b2 0x12d20c8c0750406) (w 0x193c10845cb844e 0xb8c16f835d03e2 0x7c62a8855508de 0x25c44c485c32065))))))) (q (q (q (q (q (q (w 0x3948b381f10ee6 0x80c11381910b96 0x45a403a40e580ea 0x5e465640e581ca) (w 0x3943b880e51c26 0x10d409386d48323 0x3c1403a879b0aaa 0x3943b8819101ca)) (q (w 0x20c1bd84668323 0x1d40728f050322 0x14645d9861e81cb 0xe920c8c97901a2) (w 0x1b0c3cb8075044e 0x39465480850f36 0x25fc04b816c83e3 0x3144b888ad203a))) (q (q (w 0x5e40bf89010ede 0x384c072879b0d86 0x45a40f8877103e2 0xa2c2a8407580ea) (w 0xfb40ab815c81cb 0x118c3c0415787d6 0x1e6c26586d504a6 0x3cda0aec0750f2e)) (q (w 0x12aa0b6c4ab0b92 0x3ec67381799e6e 0x163c256417f8a76 0x443c57b85c10956) (w 0x5743cb8ca902fe 0x12b4658915482bb 0x80e2ed898883e3 0x17220aecc6902ba)))) (q (q (q (w 0x89e2a685511962 0x5742b3807507e2 0x1bcc01482ea8517 0x1544014ccb11952) (w 0xa2c0ae85670a02 0x34743cd415d80ea 0x31a40ae428b8b2a 0x12b42e08d9082bb)) (q (w 0x15ac2df854d19ce 0x12b2175c98902ba 0xcd40ae43eb99d2 0x1b3489c42eb85d6) (w 0x5742b585510102 0x15c417042eb85d6 0x2401e8ea715ae 0x94c31b82430292))) (q (q (w 0x1654218879b04b2 0x3c84268854d0102 0xb86175815d0ad6 0xb840aac15501c9) (w 0x57419a815d0ad6 0x5cc68042e19312 0xb843e785250c4e 0x384c0ae856b05d6)) (q (w 0x3b5c005842282bb 0xddc06882431962 0x1f42121c02f04a6 0x134c2aa8cb11cde) (w 0x57403a8243005a 0xde46e8424395ea 0x90c3cd42e19312 0x182c0f8816c8487))))) (q (q (q (q (w 0x90c19c80750f2e 0x5b4170822682db 0x5fc654416d80ea 0xe6c2ce417f8f2e) (w 0x2b241b941f186ea 0x182c80942279776 0x1d1c34f82310c2a 0x339c20d8989044e)) (q (w 0x32c407985551dae 0x1b2c4e786c903e2 0x5b403a817f0f2e 0x182c2a840f38f36) (w 0x5e20bfc4db095a 0x1e5c0bf8ce70b1e 0x7c63b9815c82f3 0x7c486e84492199))) (q (q (w 0x5b40bc8d9b1662 0x262a079c98901e6 0x3420b6c7730bae 0x1214068c79b026a) (w 0x57467383eb095e 0x4d6079856b0a9a 0x1dcc3d484cd1311 0x3cc2b5815d026a)) (q (w 0x136c6548338826b 0x15340408ce7026a 0x3ce079856b1e42 0x10d40148cb10515) (w 0x39a408140298a9a 0x107c06480c7091a 0x146424284ad0c3e 0x344004825904ae)))) (q (q (q (w 0x18dc3b9828b0b2a 0x1e6c01487a90102 0x153421884350aa2 0x17044c540098ace) (w 0x32c40ae84ab0ee6 0x5740b6855100ea 0x240aa89888053 0x3cc2b3815d00ea)) (q (w 0x262401480811952 0x3cc00485670aa2 0x1dc4634807502ba 0x32c41bb400982ba) (w 0x31e00484b48053 0x15542a680810595 0x193a064c0fb0b92 0x1dcc18540d1839e))) (q (q (w 0x40e33580d081e7 0x32600480c909b1 0x37443cf80f31999 0xe744c480c91b36) (w 0x160c0808b508193 0x4d623c84af01e7 0x3220aac4a70d49 0xf52064c0c7224a)) (q (w 0x170481a40818102 0x2042aa8ce7095a 0x32407282cb018e 0x449406340818012) (w 0x31c0408988818f 0x20406485408103 0x339c26d40819312 0x12ac07d84d8818f)))))) (q (q (q (q (q (w 0x44941d240c98b82 0x3ec1ba40e58f2e 0x24064832509b2 0xc20985908193) (w 0x37c431a847e8007 0x288c407886b0006 0x1e7c29a8b310b2e 0x25c4072835f04e2)) (q (w 0x2042308d9b1ba2 0x2064c480c90012 0x42e425583a31045 0x3262e0825f0372) (w 0x40d2072c47d0b25 0x1d400480810192 0x2064c480810a82 0x3260af85a514ad))) (q (q (w 0x185a0aec76f0101 0x2b643b3416d8ee2 0xa0460d8099054e 0x282429a89010c2e) (w 0x574497897f0ee2 0x400c4b8852b1b32 0x2403a808111ce 0xe7c60e4009873a)) (q (w 0x20615f836680eb 0x17e02f808f0171 0x26244c185b31201 0x3462047c92f1302) (w 0x23a05ccb470112 0xf747e8815d8ee6 0x7c6004895482f3 0xc52034c5a900d1)))) (q (q (q (w 0x89e08a855d05a2 0xbc29880fb0de5 0x90e256847908fa 0xdca0b9c17300e5) (w 0x121401f823107a2 0xa2e31d8243092a 0x308a153c9cf04e9 0x22b204dc5e10136)) (q (w 0xa9c2e0848b02e6 0x24046cd863b0486 0x89c36041738db6 0x24041618bfd061e) (w 0x26cc0ee89191286 0x42120b9c6eb02e6 0x32140b942278bc2 0x260c4aa86e507ba))) (q (q (w 0x12aa0b9c00902f2 0x1c4c168c03f0202 0x18ec12142e18e2a 0x18cc39942eb85c2) (w 0x5ce0b987a28617 0xa2a18ac495007d 0xfa145c9011ba2 0xc54170432590ca)) (q (w 0xcd638a82e18e26 0xd1454d86af0f35 0xa2c6e8833512fe 0x13744398ca88517) (w 0x246414589428673 0xeac1d183ad190e 0x260c0b983dd0752 0x3ec017417382f2))))) (q (q (q (q (w 0x5ce0b9892e82f3 0x2622145c30f15c5 0x3ec865417382e6 0x121431d82a7007e) (w 0xa9e1758335092a 0xe3a0b9c1730739 0x21844d48453085e 0xb7474c84e104b2)) (q (w 0x19c41a38fcd0032 0x1294269853c85d7 0x694017910b0b7e 0x2e4171812709c2) (w 0x2bd4004877305d6 0x49e46889828173 0x3d6c16e831f1201 0x49c1cd83a906e6))) (q (q (w 0x24bc00481730172 0x2f205cc79b1312 0x37146ab8d55051a 0x17e44aa872f0e62) (w 0x2f2093d01b018a 0x2554296872f056e 0xdcc129802f096e 0x49c1cd83ad0756)) (q (w 0x2bd435780c50bf2 0x24bc23089832036 0x262405c81730012 0xf946c540b98f36) (w 0x18f431f90030636 0x239c1b88dc5144e 0x1cc4497898112fe 0x406c0628f731306)))) (q (q (q (w 0x2f60ae839d1312 0xafc2868d17033d 0x1b440f887705b6 0x26fc4058d53071a) (w 0x37144a489b113ba 0x26041bc86b50d66 0x24bc2308983073a 0xe74473900312aa)) (q (w 0x242fc8173017a 0x2462036c9890172 0x1b44978379158a 0x121401f406d9312) (w 0x3ec12190cb16a6 0x2e63cd8ca90d96 0xe6c1d483391201 0x2405c85d70f4a))) (q (q (w 0xc14440b980da 0x33444ea8d9b0fee 0x25fc29682a70bae 0x1b9437586ed03e2) (w 0xd7c036817308c2 0x131c1b640039306 0x17c43f582d7185e 0x2043b3838d0c5a)) (q (w 0x25244d889bf101e 0x25fc8938dc50a5a 0x400c6e882a7018a 0xc0f880b911ce) (w 0x1b434287871306 0x28942f783548007 0x24ba036c52d0f46 0x12e418540038006)))))))) (q (q (q (q (q (q (w 0xe001839c8173 0xa2c3b3818d038d 0x2b3c3b989010586 0x14b449781371aaa) (w 0xc3c11e40bd92fe 0x24bc05e87731202 0x2f601b883f12fe 0x45438e82b907dd)) (q (w 0xb0c6ca84150ac6 0x1cb43b98901061e 0x1fdc416886d017a 0x17e411381dd1016) (w 0x24645df892f08c2 0x14b44c186ed0dd6 0x244aa907712fe 0xc19f800302e6))) (q (q (w 0xda2001c989073a 0xfdc31687ef0132 0xa05ec2bb0bde 0x44cc255400398d2) (w 0x49e33580ea822b 0x25c20b9d0091ba1 0xc25a418d8006 0x6362e6818c8007)) (q (w 0x634819419f853e 0x114655418d833e 0x6344c440458a8e 0x209c2978044831b) (w 0x67e2d785fe808b 0xe00191250319 0x57e0af837f07d9 0x2f120c6c7291999)))) (q (q (q (w 0x16243d686fd081a 0x269c748819f0a8a 0x2a020e3c5c70a5e 0x1d4442836b01d2) (w 0x384c00140758586 0x138406f8a4081d3 0x14bc2a3805d05c6 0x1a5a06fc52b0b3e)) (q (w 0x13f424986e30436 0x1fac3f3837d137e 0xb0c5f18bf500ea 0x24640af8bb70086) (w 0x56c28180df203a 0x167c187854703be 0x25544c089010a5e 0x2449789711306))) (q (q (w 0x3c1407480030a56 0x10e00187710006 0x32466a819f097d 0xe1423085c3045a) (w 0x14bc2a2892f060e 0x260c4aa89010b3e 0xb34295800912e2 0x3a40018043004a)) (q (w 0x10e1ce80030ee2 0x10b203ac76f0005 0xc3ce800908ea 0x17d203ac0750086) (w 0x30bc40780c987ee 0x167c0ad85030502 0x185c480898312fe 0x2554297892f12e2))))) (q (q (q (q (w 0x400c473852b0ede 0xc0048075004a 0xc3b8804301d2 0x266a68003873a) (w 0xe6c2568f172215 0x10e54b8a270b82 0x25c203ac26d04d5 0x31c2a840df9616)) (q (w 0x13cc2a48ca8818f 0x2e2c8008d6481d3 0x3a6074800282b7 0x2caa0afcb8b1655) (w 0x12c4168419fa172 0x23fc55d88aa83bf 0x8f611688ac83e3 0x8f4450814f10b1))) (q (q (w 0x3c343d287ad03e2 0x24001835f07c6 0x22cc1168976847b 0x24074823d120e) (w 0x25fc372818e847b 0x2439480e8831f 0x24827423d847a 0x15da11ec983047a)) (q (w 0x1162cf8b3b008a 0x24480918b1231 0x171c022423d847a 0x10245218536808b) (w 0x5c40a0800f1902 0xf8c3cd89cf0216 0x171c8c88003015a 0x2ad437686eb15de)))) (q (q (q (w 0x244b885c71ba2 0x3c0228954801f 0x24074897106be 0x1e6a007c901047a) (w 0xde406f89810086 0x3e4c1800f0012 0x3c48c80092315 0x2ad4642400f9202)) (q (w 0x260c00780091ed2 0xa4c00340099312 0x10e0da852a801f 0x260048e510005) (w 0x100a022c567091d 0x21c06740df8bfa 0xf2420240878eba 0x299c00440cf82de))) (q (q (w 0x39dc48040038006 0x3a62fe8b568013 0x261a085c003130d 0x506001892f05e2) (w 0x5d422b85130629 0x20a40a982a9005e 0x1bfc334852515fa 0x11f429841b58fb6)) (q (w 0x1dcc208423d895a 0x9ae51282ee8487 0x155c344818513b9 0x98c2f7809b1292) (w 0x42c3b989891202 0x1dbc4aa88e70486 0x752144c39d0503 0x2d3436d8b5102d2)))))) (q (q (q (q (q (w 0x1f6c23682b10dc2 0x61c0a889cc82d3 0x400c62e913d0de2 0x8ec0f081b0830f) (w 0x27740d98dfb0a62 0x1a1c32085c108fe 0x10242058cd5224e 0x349c1318d83000e)) (q (w 0x351c4bf8c5300d6 0x17bc51280011232 0x261c3b382c1057e 0x3c520d8c0030a5a) (w 0xafc2f7831b15aa 0x75629687670582 0x26e437d806d0c7d 0x25fc62981b103aa))) (q (q (w 0x14b44c38a250002 0x1a24007406d8006 0xc846938263001f 0x24fa0d8cd470a5a) (w 0x1a24013806510ce 0x6c4456818704c6 0x351c036862b0c5a 0x11844c3897f0a5a)) (q (w 0x66408340658006 0x323c0a0892f0446 0x17040468531039a 0x10242058cd50ac6) (w 0x240415f82c1000e 0x169c13185ef0ece 0x29dc296806b0a8e 0x261c0008919115a)))) (q (q (q (w 0x18b400740078006 0x98c53b80070c56 0x261c4568321137a 0x2462003c0030a5a) (w 0x50420784d301e6 0x1b8421d800114be 0x123c2788bb308a2 0x64378821509f2)) (q (w 0x1c9400380ad0aea 0x1494230898712fe 0x26240328ef70ca2 0x1e001828911ce) (w 0x25453986890d0d 0x349c04884250fce 0x43642248d470642 0x752007c52d1c56))) (q (q (w 0x15b407440658d0e 0x24043c5825d066e 0x1a240118c6504d6 0x351c3928c5d1196) (w 0x19471580011232 0x22b40bb87db144a 0x314c224818b001e 0x94400189870a5a)) (q (w 0x62c00788ad0fb6 0x261c2968c530892 0x1a2460a406b8006 0x194035892f2006) (w 0x1a14715818b001e 0x14b42248c53144a 0x261c4a1897f1f02 0x3ca007c00303c6))))) (q (q (w 0x3a032c0fb169a 0xa244738989000e 0x3e0268ebc800f 0x1c2958025130e) (w 0x45843d240078006 0x1c4aa406b8bc2 0xac41a68568800f 0x1e003839c80db)) (q (w 0x3192048c6ff0af1 0x1e2c1ca868504c6 0x3d8c6a3878f016a 0x1c39288e7130e) (w 0x3c9550006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389091381),(1,253),(2,8892344070555641061536),(3,16174973108),(4,819724955129675814),(5,878288799226093659),(7,128651249803349),(8,7416460412427028340857),(17,544992184660058153),(18,17114734827),(19,224855228514332),(20,842272097774534805),(24,16107503721),(25,3680006817038777239257711377067613293386104853),(27,222656339492894),(32,1008911881862316181),(33,17113563186),(34,70125999531862744760877192),(35,68725986926624),(36,1013427027637010588),(38,15704498285),(39,594282856382804851002612981913),(40,130304477405357),(41,905329640121639065),(42,596758434082211647316687134873),(43,106663500800149),(44,8301994212053134778540),(45,1058458074095050908),(47,2066283063374180982803),(48,123153826062439),(49,35394427729995449223728991744419414089),(50,1085496715363180634),(51,596757225156387529087012618404),(52,409874300838060057),(53,69825901174815),(54,72846525293801986158043289),(55,128658363621468),(57,8670811975745275109466),(58,36572699551730462087258137),(59,123160269275294),(60,7527145386516227129506),(61,1080990367828877417),(62,8744797139563191902377),(64,218257487732787),(67,42540184515161372906173751003025055902),(68,116558635663509),(69,279253416218509337),(71,1144046262452486326),(72,72846488553457117663027290),(73,292764214429425684),(77,69824693067807),(78,36573806518520964456980510),(79,7158160958848528326809),(80,70125556755953532657803417),(82,4169450606599632068655),(83,1067471873238204572),(85,100066498166935),(88,2587200901325506140908254995742686302023483545),(89,1157557611157397679),(90,15704498268),(92,2292184663456894977729384554004508),(93,7379517376985180348436),(94,982955524390137287438353489973),(95,274750365541539848),(96,72846082607973014214877320),(97,38388006967736396056846366),(98,16108011625),(99,7969952816527540961370),(100,14647178715320285544466),(101,31133197513812976142319671),(102,29017651170518961222033452),(103,77379554359465331914047647),(104,8781695141206178472099),(106,557138306830746684840423358600),(107,495230726101522799879695310953),(108,72846082571938719637774489),(109,106115020169379),(110,1071984270166769703),(111,9445660813377951629472),(112,104466155372709),(113,8892344059559182467225),(114,8671010163268890681434),(115,128108541313192),(116,77379554418017075140690094),(117,5192893617573557370556499038159016),(118,69825095802935),(119,1144046262452437174),(120,7600927858111322349730),(122,87421711769690),(123,486447590541058127),(124,17115392649487009383305373475160637458),(125,102814874558554),(126,1058457525413044379),(127,37783396483986387867541559),(128,102815008776282),(129,8892402627246200004771),(130,130305819451548),(132,126458871218267),(133,124),(134,1270046982970499095),(135,38388006967746843095081005),(137,869295345141883040),(138,999904681198288986),(145,4686036003506029518901),(146,4686036011203685081191),(147,42540184515162581979711451554041561262),(149,1067470223366881461),(150,563008783803727963),(151,292766964886405151),(152,11216192389155744219176),(153,1008889885723689025),(154,8892393622246438428762),(155,7315562573),(156,9445746381771072938137),(157,139653010636982),(159,596755108982859428070765797545),(160,15705047093),(161,77380144848956313791013033),(162,8892407131947151327391),(163,9371810782835945480300),(164,9371810783389459792042),(165,76775423657706521147916384),(167,6107160601),(168,122608902725799),(169,9445818464107142906029),(170,1071986469458518211),(171,279798025736176294664627224601),(172,18611159567476680676047782345984671769),(173,315820421733913741978485560905147733172274),(174,1144046262452805824),(175,64079931448109469801365559),(179,10625896596390231154716),(180,72846451614916481295655039),(182,17114234931),(185,1144042963648634971),(188,918837139864772698),(189,8892393616748880412868),(190,7822257225510265978945),(191,9482639880914413764698),(192,77077913200373682459181209),(193,544964694386090003),(194,572023676820955183),(196,64079820763150776181948568),(198,1008911881862111323),(199,69519949999358571793154146),(200,319903977081636929889905813228382848262280),(201,128654538793125),(202,100067035119783),(206,562985691710423069),(207,67707668155676083084058682),(209,633893310050686328679886561433),(214,6863008542921312755774),(215,37783064411064565773328466),(218,72846451641951273736478810),(219,544996034964021289),(220,123158187991104),(223,508963939410108451),(224,15034212527),(225,982957640490018018801280598034),(227,38387527320871880226463829),(228,9408924968810616201385),(229,842269348928454819),(235,5192893617573409747063214486053039),(236,819750800968704165),(237,14227652630),(238,1765480880501809182),(239,1058467970773532762),(241,126457259958377),(242,5192893617573557325512256091717806),(244,6166129849513340479509106300059656),(245,131957033337000),(246,13624737991),(248,8264961083723387486299),(249,309508586679025420711510655004),(251,38387564200829984893755433),(252,972894631259185314),(253,131957033582792),(256,8670884051483536875610),(257,139650863120475),(258,8892371093803075444872),(259,572019281996005449),(260,7822284278447064465472),(261,70126220906305177406480579),(262,72844569826326987182211224),(263,72846562340419668203036763),(264,17047535798),(265,109959686447195),(267,131956428636255),(268,131953275003048),(270,572025878663045184),(271,23576378033471526839533598),(272,5841571669986556092340422500909080),(273,8670811988390464225443),(274,105564391546937),(275,102263104741407),(278,53332421304345),(279,71335294367421991145013338),(284,38388006810105460289937467),(286,1058467970773434458),(287,819738703588450360),(289,15503622201),(291,119311240331416),(295,8892398102755314958496),(296,9445818456957498237081),(301,8892344068356080853173),(303,123157382684724),(304,68009198638809090744451225),(305,8389304397),(306,1751961284318208030),(307,1008916276217372744),(308,463920794297622553),(309,38388006841633955075424284),(314,8781713157801966272602),(315,5841571669986482305364127662702616),(316,571989592027619353),(317,970579147049810382147214082104),(318,4464472393944639283225),(319,8560113508450185797768),(320,127007821561977),(321,4132561623149070229532),(323,68727060734029),(327,139654017269942),(331,100065759346758),(332,864793395251372142),(334,8302034751047790207129),(335,127006478950494),(336,7121285486749020430496),(337,7527140876318724554900),(338,864783497633407033),(341,38388006895683750760808500),(350,218257487749171),(356,4612194978517903695945),(357,123159866572952),(359,414377899056341043),(362,1085491218744877209),(364,314466089824101419159082418222),(368,72241988732143958209445978),(374,72846488553457669969150128),(375,314474552046665359977875750940),(377,22971952030670855738851349),(379,1157564759124213952),(380,4169428074855586521129),(382,8892344059559383736473),(383,7121271975399778410646),(385,7822288784797551755413),(386,4021836106215918444572),(390,4464440851152645595156),(392,9445818439365110964393),(394,1013432525530710106),(395,2231332483792440363723157412331548),(396,32946364873299935780880436),(398,72846562344937564032196784),(401,34155991619637124090069017),(402,8670897558983346995354),(403,105563317805113),(409,972894630990749858),(413,18611301549295666284192799434559701016),(414,18611301566632267184857340650411245592),(418,2576145825548512307835433524723742),(420,68726657867821),(421,69825498456095),(423,869294245428871316),(424,69825901027375),(425,4612194978517299404845),(427,9298113881829974696000),(428,1157564759124345056),(429,10335543386),(430,864792845495894168),(436,3800475180631012597782),(439,14315236404484655906848),(444,139654084771951),(445,959379434062127257),(448,9372008968162014355626),(449,8855473086110156972126),(451,139650191786075),(460,22971952030670855738851356),(462,120),(464,138553498370139),(467,574474001295427046650863141000),(471,1135030259721920534),(472,72846340934458636645220488),(474,12080619579),(476,21104029974469335514554380223980470296),(481,1157564759124345024),(483,116556621914203),(485,7859177766596430332068),(486,72846082666530256543350977),(487,1008923427942727861),(491,11275214953),(492,13422698601),(493,70126220865768382243831944),(494,16107765865),(496,77380144799411771362508952),(499,572025878663045185),(500,8560068465856640999560),(501,999917878827876442),(505,837769048171569300),(506,8302034751046783852729),(507,56630956286002),(508,9298240003512543969374),(509,1144046262184001718),(515,314473343784982590041851412504),(519,122059347935322),(520,12215287865),(523,68725584076829),(524,16175161470),(526,8301994212603360493704),(529,123708951257178),(531,1058458625595957434),(533,1148541612991053983),(539,1080969476168925309),(542,130306356609221),(544,9445746397715535241369),(545,138544572702740),(546,69824491937865),(547,6862873376651932524582),(550,1144019870952112191),(551,1013432526000758983),(555,8892344075503913148573),(556,15435964521),(557,139654084772064),(559,105565331071033),(562,1053901693009870890),(565,9372022455321060884650),(566,8892393616748611903657),(568,9298023806544864845878),(570,14228111443),(572,129206375243866),(573,123159530176595),(574,129206240960602),(575,128658296529007),(576,113813212455002),(577,129206509461594),(578,123710025097306),(579,9371810782835945480253),(581,572008834085085209),(586,123710024704090),(587,33854018603831621241389086),(588,112713566543962),(589,122609170866266),(590,8892389116447317893286),(592,113813078171738),(593,873787398689087578),(594,873801142919979098),(596,873787398823305306),(597,14899429466),(598,14899822682),(599,13557252186),(600,129207516127322),(601,1144036914724323419),(606,36573806518520964456980503),(612,8892389116999288594608),(621,111063157874778),(623,1144042960763265183),(624,128655411159194),(625,572014334193557542),(627,3800475174583698645014),(628,54709723211336026663592027),(629,14898905163),(630,38388006895682651182071860),(631,1499262),(636,72241878047170969931948168),(639,8634031092432484106389),(642,7158178962800133701722),(644,2576175537016149575729394666184748),(647,102812860776539),(648,104466155298906),(649,9445818456958437687386),(655,123707608784986),(656,9298167936026592124982),(657,8892407130847639511201),(660,8265006138417130700896),(661,2089050),(664,999905782454829146),(665,1032282),(670,1040442578087477443),(673,129207717453914),(679,12175328522440708546626),(681,1062978720179544154),(683,8389304349),(684,122056462278746),(685,373837805493084198),(687,69825095720985),(688,9445660813377951695024),(695,1765480878622302254),(697,72846562344939210748952666),(699,14462819373069881819191),(700,71939794188746145781997658),(701,14462819373070754127927),(702,1071986469458436186),(703,596759038729742038647629684905),(707,8707921675709886980186),(709,1062978718434410586),(710,7859186774895196709013),(713,1040448625468580035),(715,5503442975),(716,7969952806080502579356),(717,1008923427942367380),(718,17046396990),(720,20771155060631400763291955728577126424),(738,9371765736944067092537),(744,314474552489445781036144640044),(749,105565331120219),(755,9372081013107238641757),(758,140202833862830),(761,36574175471423985191239735),(766,113262651236539),(776,117110270763161),(779,12215287859),(804,69825901060143),(810,14352138905328686735406),(813,18611301549295666284192799434626809881),(845,7158151941202839290006),(872,138554573168874),(878,122604069806135),(880,8892402623947866644649),(888,8892344063958369771673),(889,129205166956698),(903,9372081028507380973679),(904,1148547663124029610),(907,4686036011200463487029),(908,54833230954618237788357117338695614482),(911,314474552858335627613573578782),(913,64382827039865519914524821),(923,495455339820146730),(926,131406673731742),(932,8892398120349648748704),(934,118761551470749),(936,1144028117692047542),(960,100067638968382),(982,8523595823),(983,72846340749793457857699976),(984,126452360945758),(992,69826572509275),(1010,77380144857966264375058601),(1014,22971951976621062603735068),(1018,220457182003228),(1019,224855362748446),(1020,314474552046647362073450242092),(1022,3252489),(1025,217708402933788),(1027,222656205258780),(1029,213860246470686),(1032,8707732500335073534116),(1034,8892199942721839112352),(1039,3219749),(1048,3318049),(1049,8892389092256921264297),(1050,3252517),(1052,3219787),(1054,959378883769442473),(1056,3219805),(1057,3219821),(1061,167680758104094),(1068,23576414949485369715179550),(1072,873797844385079445),(1074,1058448729051619482),(1091,69825095802939),(1096,9298240007917838893258),(1097,77380144655275690619691168),(1129,117110136447129),(1141,8892375605648435757214),(1143,38388006940721396436082718),(1144,2535541388933966876749973437087772),(1168,959379434129350727),(1188,8523522127),(1212,1058448727709327517),(1229,14647178719716587266089),(1230,8855473088860211109982),(1235,69825498677279),(1239,69826370871343),(1240,69826572197935),(1241,8523358239),(1242,864791195288543289),(1244,69825901109295),(1245,1751970081216643102),(1247,215509513912350),(1251,68726725025845),(1254,8892344059559786389657),(1258,69825095802911),(1260,4686036011200463429685),(1261,216059135492124),(1262,2878034374362090684444),(1272,572014334193713231),(1278,927844339186753694),(1279,1076469725167837367),(1280,1085496718316355754),(1281,132507192058014),(1282,1071985917487964323),(1284,6912958543),(1287,68725987041340),(1288,9445818439364506886304),(1289,69825498669118),(1290,140200686084250),(1294,8892344065607301841080),(1295,123153691680859),(1296,8523751503),(1297,8523497551),(1298,8523497503),(1299,69826572542014),(1301,9371950397727291392174),(1304,69826572509246),(1306,8523489359),(1307,69825498570784),(1309,8523620414),(1312,53332488708122),(1318,1892406),(1319,69825297129527),(1322,69825498406967),(1323,53332488708128),(1327,563011532180070424),(1330,9445746397715736567965),(1332,14228742341),(1333,68725651284021),(1335,1153027619291398207),(1336,596756921522908011636685324451),(1337,213310356422684),(1341,72846488539946320928448670),(1346,26106028066),(1348,4169450606599229481008),(1351,8523726945),(1352,8892344059559786487977),(1355,69826572542046),(1356,6174711876),(1358,51682549882905),(1360,279805884750127966435708051464),(1370,69826572509278),(1373,51683153862681),(1382,69826572173359),(1389,102266796671027),(1390,77380661380308926557708457),(1391,441402796966109239),(1395,8633941019887496151101),(1397,4685909893919564898329),(1399,8523276319),(1400,68725987065885),(1401,56631157661718),(1403,864793395251372126),(1405,855785096552431639),(1406,72846562326919315621159088),(1410,123156108107928),(1412,129205368479907),(1414,69826169856094),(1417,9445818439365110915232),(1418,1008928922883293336),(1419,68726725288027),(1420,855786745148768419),(1426,129205368479919),(1429,7822257256849300242490),(1439,1013423178809458849),(1441,68725986730013),(1443,954852741670437013),(1445,129205368479917),(1446,132507057873052),(1447,109959283810407),(1448,132507192090782),(1449,14966808735),(1450,8855491124150112944236),(1457,9445818460807802511536),(1466,76171182144862936817508547),(1468,8855509141296394911912),(1473,65289853509024612403929224),(1478,126458804101314),(1483,122607761555607),(1484,122609439637699),(1486,1085498367852232860),(1489,4464440855001540362265),(1490,819747501359702073),(1491,51681744576537),(1492,117110337872029),(1501,1071985917353828522),(1503,105565599555647),(1518,38386272807148185243189276),(1519,4685981958660092715049),(1523,67706930308417389077921940),(1525,69826572148783),(1532,109962438058089),(1537,123157517164603),(1543,139653010686134),(1548,815247751231381667),(1552,105565599539308),(1553,6308929558),(1556,131957099847791),(1558,69825498677327),(1559,50583239565331),(1562,31435871780643095672332324),(1566,113262651236535),(1567,102266125508775),(1569,572025879736836155),(1577,8523669583),(1579,4612194985665399988265),(1581,1080956278068961333),(1582,92367097372725),(1586,4132561623149539852316),(1587,130305014317181),(1590,21104029974469335514477812982061695000),(1594,29017651170518961221894172),(1595,1765463286167887918),(1598,283757564930498568),(1600,23576414872910430543773720),(1611,38387859384773308255117337),(1613,562984042241605677),(1616,544964694721716244),(1617,1085491219281576092),(1618,4686035980413936533557),(1627,1008922877649961085),(1634,131407411994782),(1638,105565331120222),(1643,1144037462735388731),(1645,50583642480708),(1651,13624737989),(1653,4095645589514247020552),(1654,68727060570157),(1655,68727060521005),(1658,68725651234845),(1659,68725986779165),(1660,8301940156211544694937),(1666,1765463285496799278),(1673,117570913942362951726284822),(1674,4611978783192714027033),(1675,4464621033074113126441),(1679,436892599262306329),(1685,3800349060048760324114),(1688,138554371817629),(1691,1144028117624897718),(1692,9371900852631214473310),(1697,139653682086112),(1698,571987942693027887),(1699,68725181423645),(1701,68726724976693),(1704,69826572460111),(1705,5704753181),(1708,69825498406943),(1713,6899654294052537065554),(1715,68727060471853),(1716,698225990808482368784529850389),(1717,571987942693027871),(1719,1751970081485447198),(1729,68725584338964),(1730,68725584339004),(1740,6510305302),(1741,8523571262),(1742,8892393605753562800324),(1748,69826169856062),(1754,10403119255),(1755,1062978720179380399),(1759,7121298996997744017558),(1760,5503574038),(1768,8523726939),(1769,130305551278274),(1773,4132561623149070090268),(1778,918840439003775129),(1780,9445818456959444754633),(1782,69826572066863),(1787,106115154485396),(1791,118761551470745),(1798,38387416644909388329082962),(1799,68726725288021),(1802,490928097672495149),(1807,68726725025851),(1810,69826572116015),(1812,1058448727910678691),(1813,562996688169050185),(1814,562985691307679776),(1816,68725181521949),(1820,4686035994707789045816),(1823,69825901322313),(1825,572019282062999599),(1829,490928097269751840),(1835,117110136406169),(1836,1071986469458370723),(1840,3837197517698202148902),(1842,69825901371471),(1846,54432000286740),(1850,12349513749),(1859,8634085149369223168093),(1863,842272647731691668),(1864,2576143350272859847990536810676254),(1868,70126220762172394527023240),(1870,864788446912536744),(1872,123159329726664),(1875,8523323606392395554974),(1878,140201558548671),(1880,72846562344937564031951017),(1886,68726725238869),(1888,864779649745617045),(1896,9445602261084432310432),(1897,8707921659766498492578),(1899,1013427027838517396),(1902,106115020071065),(1903,1067454278904684692),(1906,9372026958920352137279),(1908,292766964684890131),(1909,8486367065098930667583),(1910,1085494517682479270),(1914,32946032777861764011687964),(1915,126455112474729),(1920,38387527320874626991898654),(1931,130304880107693),(1933,72846562344937562890952873),(1935,6789217065226944659604),(1943,106115422937242),(1951,8560212598639050645640),(1955,72846303896839356083912840),(1965,11476992165),(1966,29017651170518961557438492),(1969,123159530414173),(1972,15033426015),(1975,17047478463),(1976,633898146676459625116834734236),(1977,15705358435),(1979,1035951068121186399),(1980,1144052858850607199),(1984,1053968770064703592),(1987,123159530414188),(1988,117110941851801),(1989,17047478334),(1991,106115154485412),(1993,481942341645951023),(1997,100617462063273),(2004,1080990369439539262),(2005,128651384119358),(2010,139654083698785),(2011,138554573144173),(2012,105564391481393),(2014,105565196886077),(2017,131957099831356),(2021,100063678767145),(2024,1144042963649233000),(2028,959373385405841557),(2037,100065759666233),(2038,873787398487720084),(2042,100066833408057),(2044,105565599539292),(2045,106115020202153),(2049,105565196853305),(2052,139653682085999),(2053,4464575970687882510377),(2065,123158188703871),(2066,1080992568865448030),(2072,1053945128685944986),(2077,139653682086111),(2079,1085480772847411358),(2080,1144042963649167542),(2081,1144019870952112222),(2087,128657893875825),(2093,8892344072204908503199),(2094,8781713157804248031390),(2103,9445746397714729656473),(2107,139654083764327),(2111,9371981919625543467102),(2116,139650460467310),(2124,9445818439364909588640),(2125,77379517465980482560008347),(2134,8486322012608304758866),(2139,100617462030500),(2140,1008908579635978298),(2142,8892344059559182409888),(2149,12550791322),(2155,106115020169380),(2157,123709353795737),(2169,8707921675710759395486),(2172,99517144998041),(2180,139650863120478),(2183,9371810782839703797886),(2195,60480119693379),(2207,572010485298888735),(2214,153824911901540238392472745097629421240338),(2215,9445746381770133414041),(2222,113262651203738),(2223,77380144857966262831407275),(2228,117111478722713),(2231,123709353992393),(2232,101167217778845),(2244,8264825944948106477623),(2245,123153825620023),(2248,1058448727709048926),(2254,138554573168797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1563b9806d00a9 0xa1c71289db0add 0x351c00189871ace 0x260c4c487731202) (w 0xc4738007130e 0xd46f680b880db 0xd42b783bc806b 0x276c3d0813d10ae)) (q (w 0x359c14390771462 0x26244bf80011a8e 0x17e423089871306 0x1b406288e707c6) (w 0x190a01ac003000e 0x1e8c04ac26d0892 0x54184805e81e7 0x27740e1846905f2))) (q (q (w 0x3cc1de8d0518ee 0x1ff442d882f02ce 0x201c3fa89db027a 0x359c14387a31006) (w 0x41dc55a8d470002 0x250c4c1898912fe 0x1b40628035130e 0xf8c2fc800711ce)) (q (w 0x2f448040158006 0x1af41cb87711006 0x14bc3c5878f0d76 0xc4c3852b0b4e) (w 0x17e3b88410806b 0x260c3b7897f006a 0x56003801511ce 0x261c01ac9d91499)))) (q (q (q (w 0x29aa036c003125e 0x261c03685330b4e 0x712036c003125e 0x138c41d862d1a2e) (w 0x1fe44ed89f1146a 0x276483b89b9021e 0x16ec2958533194a 0x25fc3c785b90b4e)) (q (w 0x3ef4801806d018a 0x261c4738983125e 0x25540018007002a 0x1b629780c8802b) (w 0x200c036852b1f69 0x30bc3c78287059e 0x260c4bf83531a8e 0x261c7b1897111ce))) (q (q (w 0xc0038281002a 0x1d52003c39d12aa 0x125a00ac5250cd2 0x3744512844504e2) (w 0x2bf2036c5351b36 0x6c5018205207e 0x19a42b382d520b6 0x3ce6b78dd0817b)) (q (w 0x45c77a410780da 0x14740ba80de822f 0x1429186e081bf 0x19a4292804482cf) (w 0x19546b789ae808b 0x1b44a1418793aa 0x1a144c18635017a 0x62e0018987009a))))) (q (q (q (q (w 0x171c0d8c535035d 0x134342818b12e2 0x24ba0c5c003130e 0x261c003818b006a) (w 0x269c74840358006 0x14d44c389710b46 0x366a0c5c0030bae 0x29cc29a81070b2e)) (q (w 0x1e3405e83951286 0x168c2d585ad12e2 0x260c4c386350f16 0x3ef43c641c38006) (w 0x261c4c480350386 0xd600188e7000e 0x1abc02686ff1d61 0x1eb424b41c38cd6))) (q (q (w 0x175c6e88a23144a 0x2aec45641c58a6a 0x1dcc48085d704a2 0x4b40c541d58fb6) (w 0xc4b885c7130e 0x260c4c4863503aa 0x175c14f4035806a 0xb8201ac989006a)) (q (w 0x1abc02685791b6e 0x144c84c8314825b 0x9f445681770882 0xe5c0668f5d0986) (w 0x4b43c5878d072a 0x2f44a180011232 0x261c29f85f90fb6 0x132096c0031196)))) (q (q (q (w 0x2772048c6af0122 0x5620c5ca251446 0x7a405b8a371746 0x14e40cd8ca100e2) (w 0x1eb414d818b150a 0x213c53989711ed2 0xe543fa881b100e 0x1e2c2da85b70f1a)) (q (w 0x2444b883e30a7e 0x2de00189871306 0x28dc27280af0ac9 0x206c650807102b2) (w 0x29cc3fa8a850a72 0x1e2c3d685b50316 0x2a3c3c68395072e 0xc4b889871ed2))) (q (q (w 0x246404880b70cca 0x260c465812d19ae 0xd4473853f130e 0x1ab2038c003000e) (w 0x1540ad40af88fa 0x23d42938a8f1476 0xbb448b90b915b6 0x13404884c90aa6)) (q (w 0x1dcc158866b0d5e 0x5d4082806680ab 0x144420181b314f6 0x25c1cd84b705ea) (w 0x1e2c4568781019a 0x352c1ca8919229e 0xac4335853f0f1a 0x17e43b986171202)))))) (q (q (q (q (q (w 0x59c4c381c30fb6 0x347a033c003000e 0x125c2da83b909ca 0xe543c58a3b030a) (w 0x1e34577812315e2 0x3da46018a8f00aa 0x24044c383e30c6a 0x260c03389710ee6)) (q (w 0xd447380710006 0x396418a853080ab 0x1bfc2a9857d1b6e 0x1d640598e9c80cf) (w 0x1a9c3348525002a 0x9cc15940718dfe 0x2ce35381530eae 0x19a4750915f01d5))) (q (q (w 0x1bfc35386a50166 0x187a05bc6af009a 0x3a8435240eb822a 0x154c87941058eaa) (w 0x2462091c51f022b 0x1abc026800100ce 0x261c7de88e70f1a 0x3da414f40678006)) (q (w 0xd402a898300ce 0x16ac3c540359312 0x1eb40c540558d76 0x359c20b85350bae) (w 0xd4085805511ce 0x3d741bc872e80cf 0x3edc7e180b5072e 0x359c39280070a7e)))) (q (q (q (w 0x3c5a096c00307ae 0x224436c84830bfa 0x1e3449780cd096e 0x45435789c70f16) (w 0x316c48c851f198a 0xc2fc8d670e4a 0x239c29f85f9025a 0x42c0038067006a)) (q (w 0x142c2e9913e825b 0x4b4827803482a7 0x2774094811482b3 0xe6c252837482b7) (w 0x3947b487a52322 0x1abc35d815a82cf 0x16d40a989dc82b7 0x142c5ef815b0f16))) (q (q (w 0x2d0c6a881671286 0x56446589711232 0xf5c62d8d67025a 0xd439288e7000e) (w 0x212a096c10b00ce 0x1bb437581311ad6 0x54e3b980ee8263 0x1a5c3188d67043d)) (q (w 0xd7c25684910d26 0x28842e085e102a6 0x26047db8a97144e 0x19c085872506f2) (w 0x56600188e7006a 0x185c39781310e69 0xe5c3b98f5d1202 0x1abc3c589c70f1a))))) (q (q (q (q (w 0x359c48c851f022a 0xd4473853f0002 0x17e409681e10216 0x4c60ac800700ce) (w 0x2c20c2c3b50215 0x95c12c80290906 0x29c76b88910456 0x48c662919d22de)) (q (w 0x1c07285670a3e 0x61448c40298006 0x4c432883d90052 0x19c01a872502b2) (w 0xde45474029825a 0x2a22053c72512e2 0x56c3c589c711e2 0x59c4a1850b1c86))) (q (q (w 0x359c5a189191aa2 0x15da058c9710002 0x359c48085b513b6 0x1c9c57887730f16) (w 0x25c40588f69151e 0x4b40f08029014e 0x239c00380670216 0x1f92014c989006a)) (q (w 0xa201ac7070f8a 0x17046f440298ede 0x1b8482d8b5080cf 0x120c20740a78ace) (w 0x48e36281348163 0xdd2096c0651e5d 0xe6c0d8813180ca 0x1bbc00089190f4a)))) (q (q (q (w 0x239c7b48a8f08fe 0x2624392802912fe 0x4d60018971130e 0x1940988201095d) (w 0x3e0403387a08263 0x448c81312012 0xc3ed89871312 0x26042e08b0c80cf)) (q (w 0x3bdc5a780a71bd2 0x25fc473800700ce 0x4d43ed89890052 0x1e2c2c0869280cf) (w 0x289442c40a78f42 0x1d9a0acc3e305ce 0x240430b8aef013a 0x250c0b488cb02b2))) (q (q (w 0x1be437d8d9b1c7e 0x4d4014897f0f42 0x19c29a89890bae 0xc4c388e70002) (w 0x2624014806702e6 0x5940c1871880cf 0x84725824b0b7a 0x2104421882d0d7e)) (q (w 0x26e44df880b1072 0x438b8c531366 0x14fc53589c7098e 0xa44bf88e7000e) (w 0x17e44c389890e4a 0x1a14033892f026a 0x239c03381410006 0x19e00183a08043))))))) (q (q (q (q (q (q (w 0xa47b9816d0085 0x77a010c021004a 0x24643e08043964a 0x2604518839b0002) (w 0x261c3d085c1024a 0x25fc4c1898920ee 0x239c01480210006 0x295c0868a40813b)) (q (w 0x25c42d1810d9b32 0x105c3fa882b0002 0x14ac02a88e71ace 0x261c0108983013a) (w 0x68c14b41358006 0x264465894309ce 0xfdc064899b0be6 0x1c48086170ece))) (q (q (w 0x359c02a84171006 0x260c09a85350f8e 0x239c014897f0042 0xc04e852b130e) (w 0x9da04cc09d0ee2 0xc147748295025e 0x2043b382d30192 0x271c13d8535224e)) (q (w 0x17e404c892f1f7a 0x1fd44ed882f026a 0x14ac02a84171006 0x260c0628d67013a) (w 0x261c473897f0042 0x248a010c0030052 0xc46a40298006 0x27600186d08103)))) (q (q (q (w 0x1b5a097c0030db1 0xc4a641358006 0x566001897a8283 0x267a0adc0031321) (w 0xc48541658006 0x5a600182f682cf 0xf0a0b6c00306b1 0xc44841738006)) (q (w 0x6160018b748307 0x3eda0c5c0031a61 0xc7bc419b8006 0x6c600185208347) (w 0x11c20e1c0030bcd 0xc22141d58006 0x806001835683d3 0x467210ac0030e1d))) (q (q (w 0xc1d7421f8006 0xe00183f88457 0x1a940828ea1024d 0xe72082c6ff1b6e) (w 0x17743d241278042 0x6c20e8f708497 0xb545c6817516a2 0x37a4292800520b6)) (q (w 0x2d32128c7db0ace 0x19ac3f2875d01be 0x37e37f87db0562 0x150c01f85fd1649) (w 0xefc1b942578a3e 0xf438181e484bb 0x2d345c1825083cb 0x5d400d84b309ee))))) (q (q (q (q (w 0x1482d82d51bd2 0xc92002c5670a4a 0x94628f80650a86 0x168c50987ad05b1) (w 0x874014426d8b8e 0x120c8ae40299226 0xaaa138c065081e 0x269c616849711de)) (q (w 0x168c2e387a10f5a 0x2ce37f80b284e7 0x1f6c2898c3d0809 0x9ee275869284ef) (w 0x366c62982390f1d 0x190a11cc5a704c6 0x196c00981bb19d6 0x28633b80a08503))) (q (q (w 0x2444035c06b080d 0x38fc4a04289a172 0xb9c144812d04da 0x1b4096428b87c6) (w 0x4145891b128a 0x502036c6850e4a 0x4b60d1815b00d6 0xb9c096806d1f01)) (q (w 0x1b64c481e30642 0x1c03680a11159 0x317419090030822 0x1b61ce88e7024e) (w 0x1474003856b0c4d 0x10444e68177187a 0x400c45687db024e 0x1b4093832118ba)))) (q (q (q (w 0x49a036c39d11ce 0x49c121806d00be 0x1b60bc8f2e80bf 0x85c13380950689) (w 0x3ea43d08f77027a 0x12b427b8076812b 0x129423e81850842 0xe0c36d8f2f0202)) (q (w 0x24642e68a8f204a 0x25c4085800104da 0x262417383e3000e 0x97c55a40a180be) (w 0x262405088e911da 0x1cca050c77100be 0x49e4ed87ed0af6 0x28605084110041))) (q (q (w 0x4f62f083b70f49 0xfa02fc05f1305 0x49a0adc51f0a86 0x49e32986e51c4a) (w 0x1af439882450f19 0x6000891882f3 0x81c036916f1285 0x5dc0ad85c10542)) (q (w 0x1c45689810086 0xc0409280a1077e 0x1044000832100be 0x17c3e085330042) (w 0x239c010841109de 0xbd2000c10b12fe 0x6dc3b386e7097a 0x87447d4007837a)))))) (q (q (q (q (q (w 0x412180988087 0x1e2c2d389528003 0x31f43d2405f962e 0xce2a7803280db) (w 0x141c3c584c304f9 0x9245d140998d76 0x28635e82910f1a 0x1d2036c5e100d9)) (q (w 0x7744df87a31bda 0x4c04c806d13b6 0x474186406d9442 0x1b405f878f0232) (w 0x92a009c0a10026 0x136c2aa406d876e 0x2862e0827a80eb 0x2e2000c0010739))) (q (q (w 0x82009c0131a2a 0x61ce80012006 0x168c2764021859a 0x262405fc9710173) (w 0x202c1b741198042 0x4fc4c1411d8ba2 0x310c71c8001125e 0x6a40d28598827f)) (q (w 0x2d443ad41858002 0xcb406786af009a 0x33e000825b0fb6 0x846c282f31b05) (w 0x1e942e084b08347 0x12b20dbc39b187a 0xaa423c803f092a 0x150c19680cf143a)))) (q (q (q (w 0x33d20eec001009a 0x8ec13a42078b76 0xaac09e85b513ba 0x11fc83b8b4d15e2) (w 0x2a3c36d86f90df6 0x26244bf89711ed2 0x16f2121c0211232 0x1e2c3c684b70716)) (q (w 0x14fc19681dd143a 0x3eaa0eec0010bf2 0x3b5a0dbc39b036e 0x12b423e84790e46) (w 0x49455a89810b82 0x7744c1424b8002 0x1fdc44081b70496 0x90c3248c53027a))) (q (q (w 0x24644c4897f07c6 0x6de000832d1752 0x120eec021017d 0x4fc23f90770fb6) (w 0x7742b385d70f42 0x25fc71f894307c6 0x1648c81b71312 0x12540b7906f07c1)) (q (w 0x13545a884270872 0x4fe3ed84790d4a 0xbc61e848508ad 0x96c357813f143a) (w 0xd244c1878d1302 0x9ac061823b0712 0x314c1038649027a 0x87411c852d12e2))))) (q (q (q (q (w 0x262448c800512aa 0x41f1832d12fe 0x4fe7bb907e800b 0x6de00085670665) (w 0x1f6c13c914f1159 0x28c446589830562 0x300c16183b32016 0x25fc4c489191202)) (q (w 0x672002c10b000a 0x131c63241dd8746 0x3fe470f8da91c2a 0x2efc48c892f03ba) (w 0x144bf8bbf1462 0x5e2002c10b1312 0x8405c41dd8dca 0x8e604484aa8173))) (q (q (w 0x5d450e85131879 0x43ed832d0056 0x92e29a80068487 0x135c48c80cb1201) (w 0x14ac1ff839b1d5a 0xd0400287710f8a 0x1192065c0010562 0xd841b187670b0a)) (q (w 0x97c7c481ac84bf 0x32c3c5878d1232 0x3dcc026852b0ee2 0x25fc0008005004a) (w 0x6b63b880108197 0x24644808adf12a9 0x1dc47b9852b04bf 0x32e00280250196)))) (q (q (q (w 0x32c133c04d1841 0xa02065c005004a 0x9b62248a09029e 0x1872065c0cb0215) (w 0x287c7fc42758bda 0x6b60d6800084f7 0x14295827b0212 0x9f652f895a84f7)) (q (w 0x200a13dc27b0215 0x18041b284c10192 0x170c520804b215a 0x283c12685351b32) (w 0x24642d18cf7162e 0x9ec4b887710a56 0x32c4c1404b800a 0x12e025810a8193))) (q (q (w 0x240446582c30495 0x14ac000916f107a 0x12c3b880c91232 0x2064c97f000a) (w 0x9a44a1424ba1b6 0x1dc429588ad1202 0x1402580c90496 0x1dc4002404b92fe)) (q (w 0x12e065804b086e 0x97c14b809709cd 0x11d44bf88ad1202 0x14ac3ce81ad0ee2) (w 0x25fa064c04b000a 0x24044a184250be6 0x11d44aa85a70a8a 0x14ac3ce87711306)))))))) (q (q (q (q (q (q (q (w 0x324065804b000a 0x32e1e38ff88193 0x12c002852b0192 0xda43b340058216) (w 0x10fc06e855a8097 0x1e8454e8ba70db6 0x249445190b911ea 0x22ac52a88a08193)) (q (w 0x293400240dd9172 0x6b413c8988835b 0x1dcc00880c901ba 0x32600080050cd2) (w 0x3764558e0f114d 0x10e486804311fd 0x2bda0d6c7730009 0x14a212fc9252172))) (q (q (w 0x11348b484191476 0x9a600080c9035a 0x387c49d81b90f49 0x113412f8269009a) (w 0x32da0dcc0c9035a 0x14aa064c1b90192 0x6e6012804d00ce 0x1f423640c98192)) (q (w 0x23ea05ec001017a 0xf844b089130dba 0x2d343c581750b4e 0x1bfc0da80150d5e) (w 0x42f200ac7db017a 0x6d600086e10a46 0x1f6c0b7849507c1 0xfc26983da84bf)))) (q (q (q (w 0x62c15482af005e 0x19a45018a7b15fa 0x29cc079896084d3 0x97c2d385ab12b2) (w 0x24641c482690252 0x1e3408f81b50036 0x2f400a804d016a 0x1406481ad0022)) (q (w 0x56002876f0002 0xc5a079c9490e3d 0xbbc3d686f70436 0xe24494813d0a5a) (w 0x1e3408f89191c3e 0x258444389128253 0xc7210dc2010b4e 0x280c0cb82ad04a6))) (q (q (w 0x12540c28049039e 0x436c075874d036e 0x429286690ace 0x280c78d803e81d7) (w 0x16423983e8832f 0x73c081916f0a9a 0x19a42b3820b036e 0x422436d80010a4a)) (q (w 0x94e00280c9035a 0x159c3a68b4d00e1 0x9541e542798002 0x1240d383ca84ab) (w 0x42b3874d036e 0x159c105805884f7 0x95400085250cd2 0x192c3ac40598002))))) (q (q (q (q (w 0x1141d8843500b2 0x1494334824b0036 0x32400a81ad04a6 0xdec0174059800a) (w 0x96472b420b8002 0x4d2105c0010416 0xd74022843500a2 0x1640c5820b0036)) (q (w 0x324002825304f2 0x11600081ad002a 0x65c23c8559005d 0xab437f85530d4a) (w 0x2bdc2e081c505da 0x1c9431a86850832 0x32429280050cd2 0x352028c1ad002a))) (q (q (w 0x814229819710c2 0xd1c00c86f11d32 0x429286690aea 0x6b4094910e80b3) (w 0x5f206ac015008a 0x3fe406a82010b4e 0x16406ac78d15ce 0x3240028051009a)) (q (w 0x3c02028c045002a 0x754223826f15de 0x2d3467c878d0532 0x1431a86850832) (w 0x6b422680c90e4a 0x402886af002a 0x123c269813482fb 0x15d41a380190f5e)))) (q (q (q (w 0x35409ac0010a4a 0x19a402886af02fa 0x11400a80c9000a 0x1e2c094848680a3) (w 0x356026878d15ce 0x14403880450196 0x1c600280c9002a 0xa742e08af7028d)) (q (w 0x15d406a8b4d0d5e 0x540d6804500e2 0x1e2a064c0c90a4a 0x11400a80c90436) (w 0xb7a064c0710d5e 0x443c0af85c10472 0x754028835d078e 0x3243c581ad0f1a))) (q (q (w 0x5403886af008a 0x56002876f0002 0x25da022c02d045d 0x262405c89171886) (w 0x1c67b180b480a3 0x2622004c0091231 0x4448c80c9847e 0x12065c001035a)) (q (w 0x32e06580d58ede 0x25c4456822d1201 0x51e1e380b48253 0x6b400a80cb086d) (w 0x32e0d68436802b 0xb94430807f00b5 0x3c020bec0010686 0xb0c1d98d451ad6)))))) (q (q (q (q (q (w 0x1bfc03e857e8317 0x16c7ec41978002 0x15f47ad82e3010a 0x16e00080450d4e) (w 0x3411a80f11625 0x1f6c76b81751776 0x3b742cd85430aaa 0x1b145a686c7010a)) (q (w 0x437f819700b6 0x3c637f857e801b 0x1e20cbd0f90001 0x3a6461f8a0108fa) (w 0x1b1c0cb801d1e8e 0xac426480f1169a 0x5400283410cd6 0x325c24b41978002))) (q (q (w 0x23e445e88a1076e 0x57c3d287a10f5a 0x5459580050c6a 0x2244c4835b02bf) (w 0x11e47ad817d05c6 0x1a94353857d0ee6 0x1bfc392852b0d0a 0x54002800d032e)) (q (w 0x534055417d8002 0x1fc069824f1e3e 0x2ae000834302e2 0x18d4021818b033d) (w 0x1f6c5324171800a 0x1c940af85c102e2 0x262400a824707c6 0x2d3436387730156)))) (q (q (q (w 0x340cb801f02fa 0x14ac3428015000a 0x3f640e983f2801b 0x15f40f68103093a) (w 0x437f86a50d4e 0x106c61f849c8157 0x2142aa8dd31776 0x1bfc0558b4d0d8e)) (q (w 0x12a425540ab8002 0x40c24e81d3007e 0x154c352857d03da 0x91c3a4415f8dfe) (w 0x2d3425590f90242 0x32dc57b85c102be 0x543b984190156 0x2ae000800d000a))) (q (q (w 0x15f407a905d0945 0x8a402b82e281eb 0x11e435380f5005e 0x15e000857d0d4a) (w 0x340d685c12085 0x3d6c02b84ab0a56 0x2ac37f85530d4e 0x360068c67000a)) (q (w 0x14022c0451079 0xa3c02d40578002 0x143b9852b00ae 0x16e0c5890680af) (w 0x16c51080c312a9 0x2ae48c8989027a 0x1431a877300ae 0x15e295800d0d0a))))) (q (q (q (q (w 0x1f4055c7730155 0x15c34280050c6a 0x3d6000852b001a 0x7b432781b30011) (w 0x16c39786db0306 0x3d740f586850c6a 0xe2406684b7023e 0x4ec2fc853f1232)) (q (w 0x3d43c680050ee6 0xf7402b86af0f16 0x26295800d002a 0x253c46b80991171) (w 0xe2406680091342 0x1dcc09d85f91232 0x1e2c002853f1f12 0x5402b86af0f1a))) (q (q (w 0x407a852b001a 0x1a1400286350156 0x34065852b001a 0x18d40e289888013) (w 0x1dbc39280090d0a 0x310c02d400d800a 0x1431a89891232 0x1dcc00680090d0a)) (q (w 0x26002876f000a 0x324006cf890001 0x15e00289190ee6 0x5bc02dcd37074d) (w 0xbf485e8311003a 0xc4400e805a8133 0x3d8c3ed82fd04be 0x2400a8773016a)))) (q (q (q (w 0x14335834100ae 0x5404c405b8002 0x1f6c002866b0682 0x16c02f87730002) (w 0x15c004804d000a 0xf3403f8ca280b7 0xfc0a6849501a6 0xaa415785130802)) (q (w 0x1f6c1a180e302ee 0x1dcc11f80998002 0x14037801f1ec6 0x2402d89891232) (w 0x29ca02dc057002a 0x16ac036893d020e 0xe244c4805b0b4e 0x1bc48c878d0716))) (q (q (w 0x13400a80050c6a 0x5602b87250012 0x5600a800904cd 0x5400481530009) (w 0x2641e8000800b 0x56000807d0069 0x34e2002c0d50009 0x9aa01ac39b0f4a)) (q (w 0x2f744dd40578a5a 0x38340e3405b94e6 0x1b629785c70b3e 0x16a002c0050215) (w 0x3a1c2da83891ab2 0x33dc05a878d0386 0xc4c47f405b809a 0x1844000406f9192))))))) (q (q (q (q (q (q (w 0x202c324897e8157 0x356467b8163146e 0x214c41880ab0052 0x14056832b10a2) (w 0x840f082e707c6 0x163424c84da8193 0x441e84350aaa 0xb2c06383ce8197)) (q (w 0xb7a063c0010196 0x255a065c00109b6 0x13402d8e0f1cca 0x45c45a3807880b7) (w 0x30f416f83fd1f36 0x4065847d0906 0x11e40c48ed280f3 0x1e4015802d0d8a))) (q (q (w 0x324063891900b6 0x415880050602 0x379203cc9711312 0x32c23e82dd013e) (w 0x28c17f409f8002 0x2e742c58b51187e 0xac01686c508f2 0xc04014805b013e)) (q (w 0x25c405583e3000a 0x22b419488ca8053 0x1403c80290057 0xf8c05f40299312) (w 0xa64c480210052 0x24443d282e915e5 0x16e00290b90512 0x31b416183b31935)))) (q (q (q (w 0x320442880470656 0x33dc3248d591016 0x14056801100b6 0x8409f8e6507c6) (w 0x3fac002405b8002 0x16e02d897080f3 0xa40f080791312 0x2e947e5805a80f3)) (q (w 0xa403c80050b8a 0x16e75e89548053 0x1e600082390545 0x90c03c84810959) (w 0xac40bb827680f3 0x3341c48918813f 0x20f425b878b0f1a 0xac406785f90a7e))) (q (q (w 0x121403c40a38002 0x27c3ed8311187a 0x1418080a30002 0xe6c6cd40798052) (w 0x262400087db0622 0xbf203cc02900f2 0x27e01480050602 0x42f469b8285167d)) (q (w 0x3faa051c0011522 0x1e603c8005013e 0x188c04fc4850629 0x96c3ed81771126) (w 0xc04014802b0002 0x26205fc00500f2 0x7c04cc0011f12 0x1405f8ba50022))))) (q (q (q (q (w 0x2fe00080790052 0x1aa014c2d50051 0x297c4ab893d0bae 0x24f2035c7251312) (w 0x31e52f89571c7e 0x2b47c4802900d5 0xa600082e7017e 0xa403c802b0009)) (q (w 0x447c480c68053 0xa45d285c5015a 0x1c940028079017e 0xc9a014c10b0002) (w 0x1ae01480050156 0x32da03cc3270009 0x2fe085806b0052 0x31e496821d1251))) (q (q (w 0x69402482ad0419 0x159c199874d039a 0xcf2065c00121b6 0x250c4a485f9044e) (w 0x262449789b912aa 0x2b406c81e312fe 0x78405f80290e4a 0xa403c800100d6)) (q (w 0x1ac112800480d7 0x117c002406b8052 0x1dcc014c02900d6 0x1e652f895480d7) (w 0x73c53840bf8e4a 0x145c3ac40cd8002 0xc4c0b340d38e12 0x1a6c00040818102)))) (q (q (q (w 0x140358fea81ab 0x366000806b0022 0x38e00084cf079d 0x407890f91699) (w 0x3d4038810a81eb 0x3fac01480d9001a 0x1d7206cc00500d6 0x6d400e80c10146)) (q (w 0xac406c87db05fa 0xa400283010cd6 0x10a014c00100d6 0x1bc2e2808114aa) (w 0x2e9448c83e3001a 0x1be014806b000a 0x20405680bf0131 0x440378f89003e))) (q (q (w 0x1ac0028029174a 0x14035845f0002 0x1645a681348053 0x166000866b19f2) (w 0x26244b880c90259 0x41738053015a 0x1be01483fa80d7 0x2e4001406b80d6)) (q (w 0x30c4c140818b8e 0x10d423c80748147 0xc10e8955107a 0x25c404085cd204a) (w 0x4014898907c6 0x25540fc883c80eb 0x2541658215043a 0xf8c4b881fb04fe)))))) (q (q (q (q (q (w 0x74173898903c2 0x1ac03a802900f6 0x140358feb0002 0x11203ac77300d7) (w 0x3ba022c00100fa 0x462c021407b8052 0x20608589891232 0x1ec03580510089)) (q (w 0x1d4040810b0052 0x19244c6404587c6 0x252409e80370186 0x255442989890216) (w 0xf8c05690db0656 0x401082e703c2 0x27c3068ed0806f 0x20f423c84ad02fe))) (q (q (w 0x310c0e240518002 0x3e0434280511c7e 0x7413f81f91286 0x1240fd8919006e) (w 0x141808ba9005a 0xa4062883d008a 0xb608589890002 0x26244a4813d0145)) (q (w 0xb401bc9550216 0x3faa016c0291232 0x11602280050496 0xb63b9802d00dd) (w 0x15bc1954045808a 0x81c40389db10a6 0x33bc5f58955050e 0x24644c480211306)))) (q (q (q (w 0x2b40858029000a 0x3fac02281e107c6 0xaa016c005005a 0x360168005001a) (w 0x25542e6821d0005 0x2462001c98912e2 0x34014c029006e 0x117c0558028801b)) (q (w 0x341938005001a 0xa63b8800d800a 0x14ac029824b0211 0x147f58001001a) (w 0x168c2d0402b8052 0x14ac4838977042e 0x170c164402d801a 0x24644a1802d12e2))) (q (q (w 0x18a016c00d0a56 0x56411585c3011a 0xf7401681650282 0x2b402980830496) (w 0xf8c29580050602 0x3401580150052 0xa40028feb0002 0x255473a81e8802b)) (q (w 0x3429580050602 0x3fd200ac001002a 0x5400680050ee2 0x34014845e801b) (w 0x17041384005800a 0xdd44c4839b0f4a 0x1c452f800500ca 0x426a006c9550e4a))))) (q (q (q (q (w 0xac450a83c50f8a 0x54006810a802b 0x3e241a180ad05fa 0xb72014c001000a) (w 0x2d2c584802b8356 0x441df826100e2 0x1401483431f12 0x167404c402d8002)) (q (w 0x5dc3ed84010736 0x2b4016801f001a 0xa40c08f890686 0x360858001000a) (w 0x7e7b180910f15 0x14bc0028d630831 0x402785868053 0x3e240068002805b))) (q (q (w 0xb201bc00107c6 0xf8c03880370232 0x400680051f12 0x116089815a806f) (w 0xd4419d81dd024d 0x25fc22480451202 0x288c2ab8a251c56 0xb44a1852d1312)) (q (w 0x25540f083e3015a 0xdc0bb85f907ba 0x14c00680051f12 0x5e44c1402d8002) (w 0x16ec2dc83991852 0xb44c480b51f86 0x3e244aa83e306be 0x3402983dd000a)))) (q (q (q (w 0x3af2016c0010042 0x250c21481a30d7a 0x14bc002835f0a8a 0xb413e80378b4e) (w 0x3e244aa83e3015a 0xb6000800d00a6 0x9f435d86bd0345 0x116002835f00be)) (q (w 0xf1402287c70271 0xf8c056802d0a56 0x147c48955001a 0x972016c10b0002) (w 0xd0c1df83ff0432 0x45c30340458002 0x383c285878f050e 0xd7c4b88f631306))) (q (q (w 0x25544a18021000a 0xf8c0b680450022 0x3401680051f12 0xeec4ee40458002) (w 0x161c4bf81f705f2 0xaa027c6af0d7a 0xbc36d8479140a 0x1e341cc823b18ae)) (q (w 0xd0c1af8073009e 0xc4c4a1803102ee 0x260c71282871196 0x16ec48080111312) (w 0xb4022826112aa 0xf8c0028f89001a 0xe62015c0210002 0xac7e18c2902f2))))))))) (q (q (q (q (q (q (q (q (w 0x2624018835f0b76 0xf8c4aa8983050e 0xb4002800d1f12 0x63a015c0010042) (w 0x3bd42c3811b1cda 0x1e3c3c580b50d5e 0x26244c182870056 0x3e241f1835f12aa)) (q (w 0x114130800d0062 0x84000802d000a 0x9f401b89548057 0x11413080110056) (w 0x147c483e3015a 0x46000800d005a 0xff403f816b09d1 0xdcc7ad821905ca))) (q (q (w 0xd0c2958a15078a 0x44085402b8002 0x14006802d0056 0xfc2e080b0801b) (w 0xdd41cd83d30f4a 0x15ca008c00500ca 0xae23e86a101aa 0xf7c207814d0d46)) (q (w 0xddc86583751456 0x1bcc016c00500ca 0xde038800500ca 0x4603288650021) (w 0x6941114045800a 0x114038404f8002 0x14e055898900a3 0xaa02fc8d30001)))) (q (q (q (w 0x1e8c207814d0db6 0xdd41cd8a2b07be 0x1403283772196 0x18e03286f28057) (w 0x1c4015c0050056 0x14c02f803680d7 0x2e342564037801a 0x1bc4247841b14d2)) (q (w 0x19dc02c85750a4a 0x401b90db0032 0x194865815a8033 0x14b4222871e80b3) (w 0x26044a189b30722 0x1be3c68955125e 0x16402690db001a 0x644c48001000a))) (q (q (w 0x1e200cc10b006e 0x1ce3928037815a 0x383a03ac00d0319 0x17c4b8895500da) (w 0x1b64c480190e4a 0x1b400090db00e5 0x200cc10b0032 0x874496406da2d2)) (q (w 0x146036805080f7 0xac0268e0f0295 0x2dc7c3407f92aa 0x64036805100fe) (w 0xda028c00d02d2 0x14403a87250156 0x170488440519312 0x2ac1e78ce7095a))))) (q (q (q (q (w 0x1d60008051001a 0x1d44c4805300d5 0x1d440eb4053801a 0x3d6c1b9814908d6) (w 0x2ac0b480051cae 0x6402880e7001a 0x3b447f406b8002 0x1d600685a3125a)) (q (w 0x1e2c05a86af0209 0x168c03a897c8103 0x14055806b0102 0x14c028800d02d2) (w 0x1c94056805300f2 0xe444f8850880a3 0x3dcc497897f1302 0x1e344aa85b900a7))) (q (q (w 0x3bdc0028251009a 0x1ac00880b480d7 0x343b98989000a 0x4603680510032) (w 0x664a489b30e3d 0x26c079406b920a 0x24bc48089810722 0x1343c6800d12aa)) (q (w 0x1b403ac00500b2 0x4602880111312 0x37fa03cc24b00a1 0x1cc00080510aea) (w 0x13403740118022 0x2ac4c4800504a2 0x460088051001a 0x1c94008824b006d)))) (q (q (q (w 0xdc03a401180a2 0x1e400880510e4a 0x6e4008c10b1312 0x1cc29540378216) (w 0x4600880370496 0x42a01bc1470a55 0xcc400040118022 0x1be197800080a3)) (q (w 0x2039c3410001 0x6a40004075834a 0x2060d3800080f3 0x2046c2df0001) (w 0x840d0409185c6 0x20e0418000812b 0x2042c0850001 0x205400040999422))) (q (q (w 0x2c616e80008147 0x3bd205bcba90001 0x3b7c00040b98042 0x3061e58000817f) (w 0x2061d0b70001 0x841cc40c99066 0x39e747800081b3 0x2076c12b0001)) (q (w 0x1f400040ef9ff6 0x3ce3a6800080fb 0x207acfd90001 0x435c00041059f1e) (w 0x860108318820f 0x2084cdf70001 0x35c00041139f36 0x36e06d800081af)))))) (q (q (q (q (q (w 0x208bc1430001 0xccc0004121869e 0x4ae1888000824f 0x2096c1f90001) (w 0x306400041359cae 0x62c680008273 0x3ea477280611dd5 0x1fd2030c52b1312)) (q (w 0x20ac12685890976 0x1e3c2e185350222 0x168c58b8a41021a 0x4364b8800506be) (w 0x3400880ab00c2 0x25c41f3892e80c3 0x344c4806112aa 0x1dcc030c10d0a56))) (q (q (w 0x1abc08a819a8157 0x5240e084ac8223 0x4d42aa8f5b19ce 0x14036852b0106) (w 0x1b600680ab00be 0x4d47ad87110291 0x17c357819b1b6e 0x3400880610156)) (q (w 0x17e0368067000a 0x255400683e700f5 0x14ac4c4897100be 0x126c355405f821a) (w 0x56c11e88650462 0x18602f8005009e 0x26242eb87b114bd 0x1dc4036c955015a)))) (q (q (q (w 0x92c0cd86af00c2 0x882030c01100be 0x29cc3fa8265105e 0x98c04d87a31c2a) (w 0xea4187819d0f4a 0x2b44808989125e 0x92c4aa85f9001a 0x297a03dc06100be)) (q (w 0x3fc4bf409b815a 0x14ac04d892f1202 0x92c4aa806100f6 0xbba030c05f001a) (w 0x26cc4c186bd1362 0x2624296892f1c62 0x44295824b12aa 0x23203dc05f001a))) (q (q (w 0x175c041899d00a2 0x44006898900da 0x207c04a405180f6 0x5c0f382c50ff6) (w 0x8c55081bd000e 0x24044bf88cb0a6a 0x260c35e8fb9125e 0x3400880ad136a)) (q (w 0x1443b8807b00c2 0x5e00880c4800f 0x7ca008c0111305 0x252451280239362) (w 0x1e346a9852d125e 0x3400b8287000e 0x17c12589550a66 0x1c02d40518022))))) (q (q (q (q (w 0x14402f824b002e 0x255200bc773000f 0x24ba028c05f0496 0xa1c5128023001a) (w 0x14b43c689491aa6 0x1ec00880510a66 0x8e2e0823c8023 0x1c006876f0405)) (q (w 0x1e08580170022 0xbc1ba808517cd 0x32409180650012 0x36002800700b2) (w 0x28a008c04d1306 0x3cbc0678017960a 0x554210821113fe 0x4840008433094e))) (q (q (w 0x1cc15880db0012 0x1406486af000e 0x32c4b84051809a 0x175c71f81af1286) (w 0x1a144c4806f0a6a 0x264a02dc011009a 0xb1c07c405f838a 0x17640258563058a)) (q (w 0x2aec04b85350baa 0x24bc2ed890d1172 0x1c028805f00b6 0x46008804d0d0a) (w 0x1c0088051064d 0x3bc09040119306 0x44012898280a3 0x1d40e54011809a)))) (q (q (q (w 0x25c42e0815b047a 0x26247da87c1156a 0x25fc392804d000a 0xa5c07e892080b7) (w 0x1443b883730002 0x36c0048a15078a 0x14d4002800700e6 0xa3468a40618a56)) (q (w 0xb14163914d1a56 0x25c273844b0096 0x24bc3b88901052e 0x53c5048061064e) (w 0x25fc02d852b0a6a 0x4435d86bd115a 0x29a008c04d000e 0x3dcc4c4898108fe))) (q (q (w 0x262409289808097 0x61202dc98312fe 0xffc1fe8b050c32 0x3cbc6da8dbf03de) (w 0x2dc0838007077e 0x19a030c00500e6 0x2c01d845d22de 0x184108852b142a)) (q (w 0x2dc00884a70842 0x36c02880010866 0x1b6002800900e6 0x1ee24c903b0959) (w 0x1ec03380491fa1 0x2dc07780090022 0x1cc06d80510002 0xe40c9407b80da))))))) (q (q (q (q (q (q (w 0x28541e2800b06e6 0x4036807b0a56 0x36c08380b700a2 0x5ea01cc00500e6) (w 0x2d340178433094e 0x19c04680850002 0x14064801100de 0xe40068203001a)) (q (w 0x1dc0db845c80db 0x10cc2538b990842 0x2140008b53005e 0x13c089808d047a) (w 0x1ee002821100de 0x2e6428a8ec10c45 0x129c210845d0076 0x214000802f0866))) (q (q (w 0x13c089808d036e 0xee003800500de 0xec480855f1311 0x1e2c03d85a312e2) (w 0x1c03688ad02e6 0x3f4201dc0390022 0xec0378d430196 0xe401d904100b6)) (q (w 0x29450489dc8077 0x25fc497814f19da 0x16ac2d688ad1306 0x4400380250f16) (w 0x16e01d852b0072 0xe444ee8f931201 0x24bc4c0814f1412 0x16b43c688ad12fe)))) (q (q (q (w 0x16c3b8878b0b56 0x14ac01c8011000e 0x13140d140118076 0xd7c3c78545049a) (w 0xe629785a7000a 0x79201dc3c11649 0xac40748175169a 0x11fc39b405b8132)) (q (w 0x9044bf89891302 0x16ec2dc878d01b2 0x134002835f0f16 0xdd42e0803480db) (w 0x1c03282711e5e 0xe43c54035800a 0x56c00140398b4e 0x25541f18039006a))) (q (q (w 0x1b4002803b0022 0xe00883e312aa 0x1e2a036c0451311 0x38c41c885451bb6) (w 0x24bc29a85a71b0a 0x18c036802c80f7 0x14392895500f6 0xb600180110d0a)) (q (w 0x308c1e881d115f5 0x8f44b885c102b6 0x14027806f0b62 0x15c566898280c7) (w 0x2e41268a230ff2 0x1e2c3c78989026e 0x155c296800506be 0x55c4c1405792aa))))) (q (q (q (q (w 0x22b44c487890752 0x112c4bf406d800e 0x200c5398d13057a 0x24bc036878d0722) (w 0x240404b81db1b82 0x15c2d385b900c6 0xc9c4aa852d0aae 0x44003802d115a)) (q (w 0x14c4c4402d8006 0x1e3405a89550b72 0xb402680030022 0xb6044808c8007) (w 0xca029c01112a9 0x21d44158d69081a 0x1e2c26280270fea 0x15141c983911b06))) (q (q (w 0x141af80390f1e 0x14c013c52f0b4e 0xdc001852b0d0a 0x412001c0110006) (w 0x25f2008c25d1eb6 0xce00381f10bae 0x1401bc0110421 0xbec05840538006)) (q (w 0xddc1ba8f5b0182 0x143c4c4405780ca 0x13e2031c005143e 0x49c72c8b51028a) (w 0x253a036c5670a4a 0x1c46b88b904da 0x1d0c313407b8426 0x8cc5a689790322)))) (q (q (q (w 0x159c292812700da 0x18c2fc801b00f6 0x1c9400382a500be 0x14c00180570d0a) (w 0x1b140764083800a 0xd7403d806d012f 0x17c03185f90106 0x6c02982a500ae)) (q (w 0x1434280070006 0x9c4aa40538e4a 0x14c022807e80bf 0x6f404540459312) (w 0x10c46b89931172 0x170404f839b0f4a 0xec1388f2f06ea 0x1c029800307c6))) (q (q (w 0x164022800500ca 0x1a14029805f000a 0x116023811c8087 0x1144dc89b11319) (w 0x5841a58e2d146e 0x1c45689711312 0x43c0094045925e 0x232c4c19077052a)) (q (w 0xa9402285f918a6 0x22b40028037125e 0x25fc0218003000e 0x28458640139312) (w 0x25fc4c4898108fe 0x4c01bcf73009a 0x4c026804a8087 0x6f473040138086)))))) (q (q (q (q (q (w 0x364465897f1202 0x1e2c2d685ab06be 0x1dc45d2878d0a56 0xc00380050026) (w 0x24c4df4043809a 0x240402e8c3501ee 0x22b4465897f1302 0x3044ed808d0332)) (q (w 0x10c1f1839106ba 0x1e2c2d685ab1ee6 0x1dc45d2878d0a56 0x940268003000e) (w 0x14ac01281470026 0x10ac09440458026 0xad404280f50016 0x445848b4b0242))) (q (q (w 0x14ac50a83c50076 0x1c02280050026 0x25419140478006 0x200c0df81bb106a) (w 0x53c5048d1513ba 0x260c7dc8ced00aa 0x22b4465897f125e 0xa9402280130a56)) (q (w 0x17c0018007008e 0x4e009852b0d0a 0x2d5400983e30085 0xc0228013009a) (w 0x1f6c00b83748007 0x1f406981170bfa 0x1c33580090562 0x114c2524013800a)))) (q (q (q (w 0x19a477688eb1d4e 0x17405d80178202 0xdcc7ad81950122 0x4c008800706ea) (w 0x242021c0050006 0x11540ec84890a96 0x19a477682050a36 0xb2c7c583ea808b)) (q (w 0xe6c2fe83c1008a 0x6c00280110086 0x4640018013000e 0x1c05d401187c6) (w 0x12b41e0809e8087 0x15547ad8ce706e6 0x14021805d0122 0x11c0038386808f))) (q (q (w 0x4c00880bd0ee6 0x9c01a40118006 0x9e342801112aa 0x36411d802d2061) (w 0x1cc4aa80cd0b72 0x47c00283e306be 0xc026878d016a 0x9c038402d800e)) (q (w 0x2e8c4a140358022 0x92413488ad1196 0x25542dc80d9048a 0x141af80350a3e) (w 0x1e3405a811f07c6 0xb400d8003009a 0x9e0038011004e 0x44013803912a9))))) (q (q (q (q (w 0x3402b401187c6 0x176c20c400d800a 0x3400180278ee6 0xd7404b402d8022) (w 0x1c33487730166 0x6dc102820e806b 0xaa025c6ff0ace 0xc015c4190ee6)) (q (w 0xb4342801100be 0xc3b98c0e805b 0x108c01f40538022 0x193c01fc4a503a6) (w 0x12b425581ed0206 0x280c4c48ccd0b82 0x14c07587730a3e 0xc3358011000a))) (q (q (w 0x22942af88f680a7 0x71202ac0071276 0xe445398989030e 0x16b42d5805500af) (w 0x14c3c680b50ee6 0x4439280030c6a 0x232029c02d009a 0x14c3b9835d0082)) (q (w 0x9ec0018011000e 0xd74046805d0086 0x1c02980030ee6 0x644c040418022) (w 0x2624026878d0722 0x1044aa8011125e 0x1f42c34011805a 0xc3b98005181e)))) (q (q (q (w 0x2bc07a85048033 0x331405482310272 0x1c00c851f02b6 0x660018773000a) (w 0x2c543d28b7914dd 0x87c2e08b530e7a 0x1c01d858703be 0x11e4076402d800a)) (q (w 0x3d6c23583810d5a 0x14003835d0182 0x5b401689888083 0x1dcc00c804104ae) (w 0x6600280030022 0x2624456855f1499 0x64020c003000e 0x12b422780e28033))) (q (q (w 0x126426a84210b26 0x14409680010a96 0x23c03980db0012 0x64008809d0ee6) (w 0x1dcc00140018006 0x2c404f83f48087 0x12404088111632 0x11c2b381b701e6)) (q (w 0x10c04e845b000a 0x23c00c80110002 0x10400c80110086 0x260c61487308003) (w 0x16e406c82451312 0x1347e180b5023e 0x17048c481b08033 0x16c40ef815b08f6)))))))) (q (q (q (q (q (w 0xec2c386af0f16 0x64020c005000e 0xf8c4aa87730072 0xc000800506be) (w 0x73c71440198022 0x2d4c11e403980ea 0xc01c80110222 0x122c06e4047800a)) (q (w 0x1ab2029c9890362 0x56c11890cb0936 0x2d4c1048cc500a6 0x1e2c11e80538b82) (w 0x1c00c8773008e 0x1400180390002 0x11e000868500be 0x11c00cc01902b9))) (q (q (w 0xb2023c0030022 0x1040ad896102da 0x4008803b0ee6 0xb600280470006) (w 0x4045a986f30479 0x4400180050222 0x11e405f812e80ab 0x77c25680891b6e)) (q (w 0x14c00280070956 0x1543c58005000e 0x44016804306ba 0x11c00380030002) (w 0x6000868500be 0xc00080110031 0x4628f82688003 0x6000876f0005)))) (q (q (q (w 0xe00281310019 0x6601280610421 0x16a000c0010215 0xb63ed803b00e6) (w 0x2e201dc52f00d1 0xc0c0844043898a 0x12b2023c005000e 0x2c0518f6f0932)) (q (w 0x41c81884df160a 0x1c004812101ea 0x3bc06d8049002a 0x140f18073016e) (w 0x40628ef70032 0x10c42538d9c8033 0x21407a8b4d005e 0x324037804f011a))) (q (q (w 0x31477b81e3000a 0xda027c2110002 0x3d427084df0016 0x23404280c300ea) (w 0x1477b806f009e 0x6402790410002 0x159c56e82748017 0x13403387c30a4a)) (q (w 0x1944005852b004a 0x40f18ef7018a 0x1e2c26280208017 0xb47b18a990f1e) (w 0x3bdc062800506be 0x4085800b12aa 0x2c038401987c6 0x366c25640218216))))) (q (q (q (q (w 0x17f427d84f51312 0x1f6c57e812b0736 0x78c32880190042 0x3bdc06282b1000a) (w 0x72400a40198002 0x3bdc06280050032 0x319200ac00103c6 0x1a1412682630aae)) (q (w 0x3d8c05a878f0f16 0x4005895508b2 0xec14140198216 0x297c66d8d851d7a) (w 0x1434280590b4e 0x24bc1c8871e8043 0x14b44a48a251302 0x84026802d8f1a))) (q (q (w 0x116406289890032 0x4085800b12aa 0x940074015802a 0x2c4aa80150a56) (w 0x2e00080c50216 0x28ac255400f8026 0x21a009d0cb06ea 0x2c400b864d03ea)) (q (w 0x40450180010ca2 0x164a00ac00b000a 0x1d401784a50932 0x14042801500f2) (w 0x7f43ae40158016 0x234048855508ee 0x40450180150aa2 0x1407581690026)))) (w 0x3c00580010ca2 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,991336),(1,1085496717107732570),(2,1523833),(3,1253497),(4,117111680147625),(5,1884281),(6,8892389106551310196826),(7,1085484621138043001),(8,4888640140242206153047585011597402),(9,9371810783389459628122),(10,628946385596823260048802127962),(15,596756922666732251594521288794),(16,72846451614874695021494357),(17,1058448727641677914),(19,1085496718316273755),(20,72846451146484938665844821),(21,76775681934645399508688986),(22,8633940987451903148117),(24,16107503721),(25,9371954895824662298715),(26,5192893616666678439321749968715897),(28,1058472918575816867),(31,4685793747984732107726556216123482),(32,4766938249236482097826265373032533),(33,4021700991631437021212),(34,4888632707161140169707402600710280),(35,116561186054265),(36,1013427027637010588),(37,4888642616122284777855728384802907),(38,15704498285),(40,106114214805652),(43,5152041558191032127621332143153180),(50,1085496715363180634),(53,579410949196386425689493389356),(57,12953526441),(59,123160269275294),(66,14295474325),(70,1507476),(88,1507492),(90,15704498268),(91,14295695517),(94,8892371098751280423105),(99,8265096213704521785408),(102,8892371081157147959459),(104,8781695141206178472099),(106,873787398689079446),(107,60452785013859408625475689),(109,12953395363),(111,72846451641951273199558825),(112,104466155372709),(114,8671010163268890681434),(115,102815948292244),(119,12953428137),(120,72846488553457118132838569),(122,117111008805013),(125,102814874558554),(128,102815008776282),(131,12953395364),(133,124),(144,106114416132244),(147,118761551634594),(153,1008889885723689025),(163,128657088553051),(164,9371810783389459792042),(168,122608902725799),(174,1144046262452805824),(180,141304291655872),(182,141304291786976),(218,8892371098750475051177),(224,15034212527),(257,139650863120475),(260,7822284278447064465472),(286,1058467970773434458),(312,8892389111499180171354),(313,38388006963242143553642560),(317,8301994210403733127336),(357,123159866572952),(462,120),(491,11275214953),(494,16107765865),(501,999917878827876442),(524,16175161470),(542,130306356609221),(592,113813078171738),(594,873801142919979098),(639,8634031092432484106389),(670,1040442578087477443),(688,9445660813377951695024),(713,1040448625468580035),(749,105565331120219),(766,113262651236539),(1241,8523358239),(1278,927844339186753694),(1281,132507192058014),(1319,69825297129527),(1337,213310356422684),(1397,4685909893919564898329),(1446,132507057873052),(1457,9445818460807802511536),(1483,122607761555607),(1532,109962438058089),(1594,29017651170518961221894172),(1645,50583642480708),(1719,1751970081485447198),(1729,68725584338964),(1730,68725584339004),(1799,68726725288021),(1875,8523323606392395554974),(1951,8560212598639050645640),(1955,72846303896839356083912840),(1969,123159530414173),(1972,15033426015),(2038,873787398487720084),(2065,123158188703871),(2149,12550791322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2444153 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x52406882ad046d 0x70403b84f716c6 0x1c0b482cb07d6 0x40450180010ca2) (w 0x3c00687730026 0xfa00bc00b000a 0xbc15680d7039e 0x5c2fc8c75096e)) (q (w 0xe44009810101f6 0x74497878d023e 0x13429f8001002a 0x14005800d0ee6) (w 0x3405a800f000e 0x9c005400d801e 0x1dcc0054013801e 0x13402b878c802b))) (q (q (w 0x16b42d5892f0026 0x3c392800b0c6a 0x1c456400f801a 0x3c00980b4802f) (w 0x104005400d801a 0x2c427f808c801f 0x7a009c005000e 0x1400581b5001a)) (q (w 0x18d413980328033 0x1c9420c801f8016 0x6d400c85a7016a 0x1dcc006895507c6) (w 0x108406a40198016 0x10f43508b9702a2 0x9c41ba8377169a 0x3343b9806501e2)))) (q (q (q (w 0x14005801d1e8e 0x1cc009800700e6 0x37c0148970803b 0x2d42d3800b000a) (w 0x255400c801d0b4e 0xac0054019801a 0x26cc6b7401d8032 0x1ac1d487a31302)) (q (w 0xe4453980151312 0x2d43c685b90b76 0x74026892f12aa 0x25c200ac019001a) (w 0x255400b8aeb0042 0x343928419125e 0x540a380150032 0x36005876f001a))) (q (q (w 0x3d47f68b970479 0x1dcc00380e5094a 0xe4006800107ba 0x14f200ac0050016) (w 0x14421a80f5094e 0x1400580390012 0xf743b980150406 0x56005800d0002)) (q (w 0x1e2c66d811b0085 0x3c6c185a71b0a 0x5e002835f07c6 0xe40118a4f0411) (w 0x1c0058773000a 0x255400b89890bb6 0x2c3b98901002a 0x127c0ff8560802b))))) (q (q (q (q (w 0x5b422985931e7e 0x2dc028804901ea 0x36c03981070012 0x2c328800501de) (w 0x2a004c00107ba 0x54006800902ba 0x5403980128013 0x2c00a815d0012)) (q (w 0x1dbc0054009801a 0x5a401a40098012 0xc025801f07c6 0x1c00d80050ee6) (w 0x2fe4005898907ae 0xe00480010062 0x11c010801f001d 0xc44c483d707c6))) (q (q (w 0x24000800312aa 0x3d8c7b48132801b 0x25540068021018e 0xf5c01880070006) (w 0xe00480011312 0xdd41b9810113f9 0x3cfc250802f0bfa 0x152c07a853d08a6)) (q (w 0x2c0008651010a 0x10c4252400d800a 0x34090855501ce 0x17f2006c005024e) (w 0x6c1ba90cb008a 0x2fe40058773000e 0x3e0008031000a 0x142fe80e11d4d)))) (q (q (w 0xf402240138016 0x3400781010026 0xf8c05e8773003e 0x1c00d800b000a) (w 0x26241eb8bf90062 0x408a006c0090002 0x2fe4005877304f6 0x2400680011312)) (q (w 0x169c0088970801b 0x6c0028e0f016a 0xc0268bf90062 0x344aa80070016) (w 0x255401680090002 0x2624001804d001a 0xe74085800b0ede 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h94 h107 h110 h114 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R Z1636 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,(R u71 Z1153 71),Z1842,(R Z2697 u114 114)⟩,⟨⟨Z622,(R (R Z4070 u50 50) u114 114),Z622,Z622⟩,Z1375,Z2016,Z2834⟩,⟨⟨Z792,(R (R Z4148 u50 50) u114 114),Z792,Z792⟩,Z1485,Z2278,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),(R (R Z1687 u105 105) u113 113),(R Z2484 u110 110)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,Z1191,Z1880,Z2736⟩,⟨⟨(R u70 Z661 70),Z4087,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,Z2049,Z2857⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4164,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1537,Z2331,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z368,Z3517,Z368,Z368⟩,(R u6 Z1065 6),(R u43 Z1748 43),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z554,Z4035,Z554,Z554⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R Z2778 u50 50)⟩,⟨⟨(R u71 Z717 71),Z4105,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,Z2124,Z2895⟩,⟨Z913,Z1562,Z2382,Z3294⟩⟩,⟨⟨⟨Z425,Z3633,Z425,Z425⟩,(R u7 Z1116 7),Z1799,Z2665⟩,⟨⟨Z586,Z4052,Z586,Z586⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1974 7),Z2809⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,Z1429,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z951,Z1586,(R u43 Z2401 43),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,Z1640,Z2466⟩,⟨⟨(R Z469 u66 66),Z3767,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,Z1848,Z2704⟩,⟨⟨(R Z632 u69 69),Z4074,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1379,Z2025,Z2838⟩,⟨⟨(R u1 Z804 1),(R (R Z4152 u50 50) u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R Z2297 u61 61) u173 173),Z3178⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,Z1704,(R u57 Z2499 57)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4023,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1198,Z1886,(R Z2750 u125 125)⟩,⟨⟨Z686,Z4091,Z686,Z686⟩,Z1395,(R Z2060 u72 72),Z2862⟩,⟨Z882,Z1541,Z2336,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1074 6),(R u43 Z1754 43),(R u123 Z2628 123)⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2787⟩,⟨⟨(R u71 Z726 71),Z4109,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2899⟩,⟨(R Z924 u3 3),Z1566,Z2386,Z3301⟩⟩,⟨⟨⟨Z434,Z3642,Z434,Z434⟩,(R u7 Z1124 7),(R (R Z1824 u44 44) u164 164),Z2679⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,Z1328,(R u71 Z1988 71),Z2813⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,(R (R Z1450 u61 61) u157 157),Z2261,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R Z975 u148 148),Z1601,Z2412,Z3318⟩⟩⟩,⟨⟨⟨⟨Z141,Z3386,Z141,Z141⟩,Z1000,(R u1 Z1650 1),Z2470⟩,⟨⟨(R u43 Z478 43),Z3823,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1176,Z1852,Z2713⟩,⟨⟨(R u6 Z641 6),Z4078,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R Z2035 u8 8),Z2843⟩,⟨⟨(R u65 Z821 65),Z4156,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R Z2302 u61 61) u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3473,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,Z1721,(R u57 Z2506 57)⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,Z1207,Z1895,Z2755⟩,⟨⟨(R u7 Z695 7),Z4096,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u57 Z2072 57),(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z897 u66 66) u114 114),Z1546,Z2341,Z3245⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3581,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1089 70),Z1773,Z2647⟩,⟨⟨Z570,Z4044,Z570,Z570⟩,Z1286,(R u70 Z1947 70),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z732 71),Z4114,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2904⟩,⟨Z929,Z1571,Z2390,Z3305⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3663,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),Z1828,Z2683⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1997 71),Z2818⟩,⟨⟨Z777,(R (R Z4140 u50 50) u114 114),Z777,Z777⟩,Z1468,Z2265,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z979,(R (R Z1613 u64 64) u160 160),Z2424,Z3323⟩⟩⟩,⟨⟨⟨⟨Z187,Z3415,Z187,Z187⟩,Z1004,(R Z1661 u161 161),Z2480⟩,⟨⟨(R u43 Z490 43),Z3866,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1186 u8 8),(R Z1874 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z648 6),(R (R Z4083 u50 50) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,Z2042,Z2847⟩,⟨⟨Z845,Z4160,Z845,Z845⟩,Z1502,(R (R Z2326 u110 110) u125 125),(R (R (R Z3208 u94 94) u110 110) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1055 u69 69),(R (R Z1743 u66 66) u114 114),Z2610⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4031,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1215 u72 72),(R u6 Z1914 6),Z2762⟩,⟨⟨(R u7 Z703 7),Z4100,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u57 (R u43 Z2080 43) 57),Z2887⟩,⟨Z903,Z1552,Z2346,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),(R (R Z1794 u67 67) u107 107),Z2655⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1965 7),(R Z2805 u114 114)⟩,⟨⟨Z746,Z4118,Z746,Z746⟩,Z1424,(R u43 Z2183 43),Z2908⟩,⟨(R Z945 u67 67),Z1576,(R u43 Z2395 43),Z3309⟩⟩,⟨⟨⟨Z453,Z3690,Z453,Z453⟩,(R u71 Z1146 71),Z1837,Z2693⟩,⟨⟨Z613,Z4065,Z613,Z613⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2003 71),Z2823⟩,⟨⟨(R Z786 u72 72),Z4144,(R Z786 u72 72),(R Z786 u72 72)⟩,(R (R Z1480 u89 89) u125 125),Z2269,(R u123 Z3083 123)⟩,⟨Z986,Z1622,Z2435,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,(R Z1637 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z463,Z3750,Z463,Z463⟩,(R u71 Z1155 71),Z1844,(R Z2699 u114 114)⟩,⟨⟨Z625,Z4071,Z625,Z625⟩,Z1376,Z2019,Z2835⟩,⟨⟨(R u1 Z795 1),(R (R Z4149 u50 50) u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2280,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1032,Z1693,(R Z2485 u110 110)⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,Z1193,Z1881,Z2742⟩,⟨⟨(R u70 Z664 70),Z4088,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1392,Z2051,Z2858⟩,⟨⟨Z872,Z4165,Z872,Z872⟩,Z1538,Z2332,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1067 6),Z1749,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2781⟩,⟨⟨(R u71 Z720 71),(R (R Z4106 u50 50) u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,Z2135,Z2896⟩,⟨Z916,Z1563,(R u43 Z2383 43),Z3298⟩⟩,⟨⟨⟨Z428,Z3635,Z428,Z428⟩,(R u7 Z1118 7),Z1806,Z2666⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u7 Z1976 7),Z2810⟩,⟨⟨(R Z760 u8 8),Z4132,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1430,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨Z957,Z1587,Z2406,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R u1 Z1644 1),Z2467⟩,⟨⟨(R Z472 u66 66),Z3811,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1170,Z1849,Z2706⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1380,Z2028,Z2839⟩,⟨⟨(R u1 Z806 1),Z4153,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,(R (R Z1716 u2 2) u50 50),(R u57 Z2502 57)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4024,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1200,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4093,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1396,(R Z2061 u72 72),Z2863⟩,⟨(R (R Z894 u66 66) u114 114),Z1543,Z2337,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1076 6),(R u43 Z1760 43),(R u123 Z2637 123)⟩,⟨⟨Z566,(R (R Z4041 u50 50) u114 114),Z566,Z566⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2788⟩,⟨⟨(R u71 Z727 71),Z4110,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,Z2158,Z2900⟩,⟨Z925,Z1567,(R u43 Z2387 43),Z3302⟩⟩,⟨⟨⟨Z437,Z3645,Z437,Z437⟩,(R u7 Z1126 7),(R (R Z1825 u44 44) u164 164),Z2680⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R u71 Z1991 71),Z2814⟩,⟨⟨Z771,Z4137,Z771,Z771⟩,(R (R Z1451 u61 61) u157 157),Z2262,(R u123 (R u121 Z3027 121) 123)⟩,⟨(R Z976 u148 148),(R (R Z1609 u64 64) u160 160),Z2416,Z3319⟩⟩⟩,⟨⟨⟨⟨Z161,Z3388,Z161,Z161⟩,Z1001,(R u1 Z1653 1),Z2471⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,Z1178,Z1860,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z642 6),Z4079,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,Z2038,Z2844⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,Z2317,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1048,Z1724,(R Z2511 u50 50)⟩,⟨⟨Z532,Z4028,Z532,Z532⟩,(R Z1210 u72 72),(R Z1900 u69 69),Z2756⟩,⟨⟨(R u7 Z697 7),Z4097,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1405,(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184)⟩,⟨Z898,Z1547,Z2342,Z3247⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3586,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1093 70),Z1775,Z2652⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨Z735,Z4115,Z735,Z735⟩,Z1421,(R (R Z2167 u105 105) u122 122),Z2905⟩,⟨Z931,Z1572,Z2392,Z3306⟩⟩,⟨⟨⟨Z448,Z3665,Z448,Z448⟩,(R u71 Z1139 71),Z1829,Z2690⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1999 71),Z2819⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2266,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z981,Z1619,(R Z2430 u107 107),Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3417,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1019,(R u65 Z1670 65),Z2481⟩,⟨⟨(R u43 Z493 43),Z3868,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1187 u8 8),(R Z1875 u5 5),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,Z2043,Z2853⟩,⟨⟨Z847,Z4161,Z847,Z847⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,(R (R Z1744 u66 66) u114 114),Z2613⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4032,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1220 57),(R u6 Z1915 6),Z2767⟩,⟨⟨(R u7 Z704 7),Z4101,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u57 Z2081 57),Z2890⟩,⟨Z905,Z1553,Z2348,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3611,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1105 u94 94),(R (R Z1796 u67 67) u107 107),Z2656⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1967 7),Z2806⟩,⟨⟨Z749,Z4119,Z749,Z749⟩,Z1425,(R u43 Z2185 43),Z2909⟩,⟨(R Z948 u67 67),Z1581,Z2396,Z3310⟩⟩,⟨⟨⟨Z454,Z3696,Z454,Z454⟩,(R u71 Z1148 71),Z1839,(R Z2694 u114 114)⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,(R u123 Z1355 123),(R u71 Z2004 71),Z2824⟩,⟨⟨(R Z787 u72 72),Z4145,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1482,(R Z2273 u107 107),(R u123 Z3084 123)⟩,⟨Z987,Z1623,Z2437,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,Z994,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,(R u71 Z1156 71),Z1846,Z2700⟩,⟨⟨(R Z627 u69 69),Z4072,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,Z2022,Z2836⟩,⟨⟨(R u1 Z798 1),(R (R Z4150 u50 50) u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2281,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,Z1695,Z2486⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4019,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1194,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,Z2054,Z2859⟩,⟨⟨Z873,Z4166,Z873,Z873⟩,Z1539,Z2333,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1071 6),(R u43 Z1751 43),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z560,Z4037,Z560,Z560⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2782⟩,⟨⟨(R u71 Z721 71),Z4107,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2897⟩,⟨(R Z919 u3 3),Z1564,Z2384,Z3299⟩⟩,⟨⟨⟨Z431,Z3637,Z431,Z431⟩,(R u7 Z1120 7),(R (R Z1820 u44 44) u164 164),Z2667⟩,⟨⟨Z592,Z4055,Z592,Z592⟩,(R (R Z1321 u94 94) u122 122),(R u7 Z1977 7),Z2811⟩,⟨⟨(R Z761 u8 8),(R (R Z4133 u50 50) u114 114),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1434,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨Z964,Z1589,Z2410,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,(R u1 Z1647 1),Z2468⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,Z1172,Z1850,Z2707⟩,⟨⟨(R u6 Z635 6),Z4076,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1381,(R Z2033 u8 8),Z2840⟩,⟨⟨(R u1 Z808 1),Z4154,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,(R (R Z1718 u2 2) u50 50),(R u57 Z2503 57)⟩,⟨⟨Z527,(R (R Z4025 u50 50) u114 114),Z527,Z527⟩,Z1202,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4094,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u57 (R u43 Z2067 43) 57),Z2866⟩,⟨(R (R Z895 u66 66) u114 114),Z1544,Z2339,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1077 6),(R u43 Z1763 43),(R u123 Z2640 123)⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,Z1269,(R u70 Z1941 70),Z2793⟩,⟨⟨(R u71 Z729 71),Z4111,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2902⟩,⟨Z926,Z1569,(R u43 Z2388 43),Z3303⟩⟩,⟨⟨⟨Z440,Z3651,Z440,Z440⟩,(R u7 Z1127 7),Z1826,Z2681⟩,⟨⟨(R Z602 u5 5),Z4059,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u71 Z1993 71),Z2815⟩,⟨⟨Z772,Z4138,Z772,Z772⟩,(R (R Z1453 u61 61) u157 157),Z2263,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z977 u148 148),(R (R Z1610 u64 64) u160 160),Z2418,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3390,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1002,(R u1 Z1656 1),Z2478⟩,⟨⟨(R u43 Z481 43),Z3825,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1181,Z1866,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z644 6),Z4081,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,Z2039,Z2845⟩,⟨⟨(R u65 Z830 65),Z4158,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1051 u69 69),Z1730,Z2594⟩,⟨⟨Z535,Z4029,Z535,Z535⟩,(R Z1212 u72 72),(R Z1901 u69 69),Z2757⟩,⟨⟨(R u7 Z700 7),Z4098,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,(R u57 (R u43 Z2076 43) 57),(R (R Z2885 u64 64) u184 184)⟩,⟨Z900,Z1549,Z2343,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1778,Z2653⟩,⟨⟨Z575,Z4046,Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),(R Z1952 u110 110),(R Z2802 u114 114)⟩,⟨⟨Z739,(R (R Z4116 u50 50) u114 114),Z739,Z739⟩,Z1422,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2906⟩,⟨Z933,Z1573,(R u43 Z2393 43),Z3307⟩⟩,⟨⟨⟨Z450,Z3670,Z450,Z450⟩,(R u71 Z1142 71),Z1833,Z2691⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),Z2820⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2267,(R u123 (R Z3050 u107 107) 123)⟩,⟨Z982,Z1620,(R Z2433 u107 107),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3420,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1022,(R u65 Z1673 65),(R Z2482 u110 110)⟩,⟨⟨(R Z495 u3 3),Z4015,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1189 u8 8),(R Z1876 u5 5),Z2729⟩,⟨⟨(R u6 Z651 6),Z4085,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2045,Z2854⟩,⟨⟨Z856,Z4162,Z856,Z856⟩,Z1535,(R (R Z2328 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),(R (R Z1745 u66 66) u114 114),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4033,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2768⟩,⟨⟨(R u7 Z706 7),Z4102,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u57 Z2083 57),Z2891⟩,⟨Z907,Z1555,Z2351,Z3292⟩⟩,⟨⟨⟨Z421,Z3613,Z421,Z421⟩,Z1110,(R (R Z1797 u67 67) u107 107),Z2657⟩,⟨⟨Z579,Z4050,Z579,Z579⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u7 Z1968 7),Z2807⟩,⟨⟨Z751,Z4120,Z751,Z751⟩,Z1426,(R u43 Z2188 43),Z2910⟩,⟨(R Z949 u67 67),Z1584,Z2398,Z3311⟩⟩,⟨⟨⟨Z457,Z3743,Z457,Z457⟩,(R u71 Z1150 71),Z1840,(R Z2695 u114 114)⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1365,Z2005,Z2829⟩,⟨⟨(R Z789 u72 72),Z4146,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1483,(R Z2274 u107 107),(R u123 Z3085 123)⟩,⟨Z988,(R Z1634 u94 94),Z2439,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3378,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z995,(R Z1639 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z468 u66 66),Z3757,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1158,Z1847,Z2703⟩,⟨⟨(R Z628 u69 69),Z4073,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2023,Z2837⟩,⟨⟨(R u1 Z802 1),(R (R Z4151 u50 50) u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2283,Z3158⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3443,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1035,Z1698,(R Z2487 u110 110)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4021,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1196,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z4090,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1394,(R Z2059 u72 72),Z2860⟩,⟨⟨Z876,Z4167,Z876,Z876⟩,Z1540,Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3522,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1073 6),Z1752,(R u123 Z2625 123)⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2783⟩,⟨⟨(R u71 Z723 71),Z4108,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2898⟩,⟨(R Z921 u3 3),Z1565,Z2385,Z3300⟩⟩,⟨⟨⟨Z433,Z3641,Z433,Z433⟩,(R u7 Z1122 7),(R (R Z1823 u44 44) u164 164),Z2678⟩,⟨⟨Z596,(R (R Z4056 u50 50) u114 114),Z596,Z596⟩,Z1322,(R u7 Z1978 7),Z2812⟩,⟨⟨(R Z763 u8 8),Z4134,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1449 u157 157),Z2260,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z973 u148 148),Z1590,Z2411,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3385,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z999,(R u1 Z1649 1),Z2469⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,Z1174,Z1851,Z2710⟩,⟨⟨(R u6 Z638 6),Z4077,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1382,(R Z2034 u8 8),Z2841⟩,⟨⟨(R u1 Z811 1),Z4155,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3472,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1043,Z1720,(R u57 Z2505 57)⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,Z1204,Z1892,Z2753⟩,⟨⟨(R u7 Z694 7),(R (R Z4095 u50 50) u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184)⟩,⟨(R (R Z896 u66 66) u114 114),Z1545,Z2340,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1086 70),(R Z1769 u3 3),(R Z2643 u113 113)⟩,⟨⟨Z569,Z4043,Z569,Z569⟩,Z1275,(R u70 Z1944 70),Z2794⟩,⟨⟨(R u71 Z730 71),Z4112,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,(R (R Z2165 u105 105) u110 110),Z2903⟩,⟨Z928,Z1570,(R u43 Z2389 43),Z3304⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3661,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),Z1827,Z2682⟩,⟨⟨(R Z604 u5 5),Z4060,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1339,(R u71 Z1994 71),Z2817⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),Z2264,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z978,(R (R Z1612 u64 64) u160 160),Z2422,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3412,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1003,(R u1 Z1658 1),Z2479⟩,⟨⟨(R u43 Z484 43),Z3854,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1184 u8 8),Z1869,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,Z2040,Z2846⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4159,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3495,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1053 u69 69),(R (R Z1742 u66 66) u114 114),Z2606⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,(R Z1214 u72 72),Z1905,Z2761⟩,⟨⟨(R u7 Z701 7),Z4099,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,(R u57 (R u43 Z2078 43) 57),Z2886⟩,⟨Z902,Z1550,Z2345,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3608,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),Z1784,Z2654⟩,⟨⟨Z576,Z4047,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),Z1958,(R Z2804 u114 114)⟩,⟨⟨Z745,Z4117,Z745,Z745⟩,Z1423,(R u43 Z2181 43),Z2907⟩,⟨Z937,Z1575,(R u43 Z2394 43),Z3308⟩⟩,⟨⟨⟨Z451,Z3689,Z451,Z451⟩,(R u71 Z1144 71),Z1836,Z2692⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2002 71),Z2821⟩,⟨⟨Z784,Z4143,Z784,Z784⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2268,Z3052⟩,⟨Z984,Z1621,(R Z2434 u107 107),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3422,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R u65 Z1679 65),(R Z2483 u110 110)⟩,⟨⟨Z501,Z4016,Z501,Z501⟩,Z1190,Z1879,Z2730⟩,⟨⟨(R u6 Z653 6),Z4086,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2048,Z2855⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4163,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1536,Z2330,Z3231⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3505,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1063 6),Z1746,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4034,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u6 Z1920 6),(R Z2776 u50 50)⟩,⟨⟨(R u71 Z714 71),Z4104,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,Z2117,Z2892⟩,⟨Z911,Z1561,Z2353,Z3293⟩⟩,⟨⟨⟨Z424,Z3632,Z424,Z424⟩,(R u7 Z1113 7),(R (R Z1798 u67 67) u107 107),Z2664⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u7 Z1973 7),Z2808⟩,⟨⟨Z755,Z4121,Z755,Z755⟩,Z1428,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2911⟩,⟨(R Z950 u67 67),Z1585,(R u43 Z2399 43),Z3312⟩⟩,⟨⟨⟨Z459,Z3746,Z459,Z459⟩,(R u71 Z1152 71),Z1841,(R Z2696 u114 114)⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,(R Z1369 u89 89),Z2011,Z2833⟩,⟨⟨(R Z790 u72 72),(R (R Z4147 u50 50) u114 114),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1484,Z2276,(R u123 Z3086 123)⟩,⟨Z989,(R Z1635 u94 94),Z2450,Z3372⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
