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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 6912860231) (lf 66527500509225)) (node (node (lf 117110136348821) (lf 136351925076026) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328744) (lf 5436465223) (lf 61030076833871)) (node (node (lf 2214830107) (lf 138554572243056) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 6308905030) (lf 2072701)) (node (lf 11476983971) (lf 106115691405495) (lf 123710025195727) (lf 3326223))) (node (node (node (lf 368669) (lf 100066832859176) (lf 368669) (lf 368669)) (lf 7315234853) (lf 128107132035269) (lf 1925227)) (node (node (lf 86871620378770) (lf 123158724870216) (lf 86871620378770) (lf 86871620378770)) (lf 29140413874196) (lf 16040714439) (lf 140203907735727)) (node (lf 2080595991) (lf 34088820293674) (lf 1117015867454455960) (lf 17114718431)) (node (lf 30239321546787) (lf 9371810785588483047582) (lf 53332622934096) (lf 3227941))) (node (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 119307817394325) (lf 139652204838996) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552431766) (lf 123709085556937) (lf 508966138500743216)) (node (lf 8191210140627843104918) (lf 16980074653) (lf 68725987057755) (lf 141303956250849)) (node (lf 100617059360931) (lf 1597507) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 46731190509587) (lf 1490998) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 5167996997) (lf 1135039063399416012)) (node (node (lf 50031738707987) (lf 1884262) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 1744981) (lf 811059)) (node (lf 123708011454621) (lf 35738356244527) (lf 53332690034767) (lf 3326211)) (node (lf 101716705222793) (lf 1459212463857246274) (lf 495452590436827174) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 7449731147) (lf 69826438291535)) (node (node (lf 6241394717) (lf 139654889193596) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 123709622493385) (lf 17249050861)) (node (lf 29140078370853) (lf 106115691372719) (lf 140202833862815) (lf 3277077))) (node (node (node (lf 1417373) (lf 119858042454056) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 128106595131529) (lf 495455339820105770)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 62128917192783) (lf 140203773485231)) (node (lf 6375596055) (lf 12819325083) (lf 51133398278171) (lf 141304359002353)) (node (lf 56628003266595) (lf 35738289111088) (lf 123710025179345) (lf 3309863))) (node (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 101715631349897) (lf 128657491050586) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813337) (lf 1008921229322191048) (lf 141303419347177)) (node (lf 35736342732825) (lf 16980123821) (lf 68725718605853) (lf 9482770506747171700960)) (node (lf 1035927981531660455) (lf 5033746499) (lf 6913024035) (lf 3260741))) (node (node (node (lf 46732801155093) (lf 136351656640566) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 102815008792731) (lf 2064508) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 50583239802900) (lf 2040039)) (node (lf 1008911880453079196) (lf 35738356211743) (lf 8523620447) (lf 3227913)) (node (lf 8560081976655523119240) (lf 117111747322053) (lf 15503777959) (lf 3342687)))) (node (node (node (node (lf 1122313) (lf 1245208) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 126457663250626) (lf 136905372803241)) (node (node (lf 3691192343) (lf 126456722931776) (lf 3691192343) (lf 3691192343)) (lf 3691405347) (lf 14027448523) (lf 132507192090855)) (node (lf 1286299) (lf 136902151184537) (lf 119311307448473) (lf 8523726942)) (node (lf 99517145063587) (lf 140200686117023) (lf 1008928926708908190) (lf 3162395))) (node (node (node (lf 385055) (lf 131952670539816) (lf 385055) (lf 385055)) (lf 1417381) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 31337759301641) (lf 119860995244116) (lf 31337759301641) (lf 31337759301641)) (lf 30239992635415) (lf 62128917192777) (lf 9372026984762097385646)) (node (lf 12819112095) (lf 12953542837) (lf 122610245001371) (lf 141304358904001)) (node (lf 10847144907794660253730) (lf 12953575601) (lf 141302345490593) (lf 3309867))) (node (node (node (lf 3025491222364862709779) (lf 138550545711156) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040468655) (lf 129207314784459) (lf 13429788191944845393964)) (node (node (lf 7969822186296669536392) (lf 139652607492186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 6107603027) (lf 132506789224625)) (node (lf 10625756950164884652056) (lf 864793395117523100) (lf 68725987057741) (lf 9482761497348356702400)) (node (lf 3837174995301750325256) (lf 13624713411) (lf 1892455) (lf 3342663))) (node (node (node (lf 99516071190675) (lf 109963645616186) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 14027432139) (lf 62129856929871)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 118761551593620) (lf 1892535)) (node (lf 2885984291) (lf 34638576148527) (lf 6376087631) (lf 3260685)) (node (lf 1400875) (lf 116561924391109) (lf 62129454243913) (lf 3342701)))) (node (node (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 468418346611163144) (lf 1117024664621465768)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 13893198023) (lf 140203907735783)) (node (lf 1302559) (lf 9150449853405433594008) (lf 136904298930329) (lf 69826371108926)) (node (lf 94569275629730) (lf 140200551866527) (lf 1843297) (lf 3178785))) (node (node (node (lf 1433759) (lf 100067638165556) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 252219172996694024) (lf 128657088397396) (lf 252219172996694024) (lf 252219172996694024)) (lf 252231819058266134) (lf 114912858317001) (lf 62129856913457)) (node (lf 14966579355) (lf 12550840493) (lf 14698496154) (lf 141304224751809)) (node (lf 127004935774371) (lf 12953460897) (lf 1153045214564909264) (lf 3309881))) (node (node (node (lf 84672462880915) (lf 109963377180726) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 32437539397651) (lf 131956428636256) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542185) (lf 680003) (lf 9445818464107209818288)) (node (lf 123705863954585) (lf 1135009372759752860) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 128104447402149) (lf 46734143692867) (lf 495453140528414790) (lf 3178833))) (node (node (node (lf 117110136283283) (lf 1523770) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 15906513101) (lf 62129856897071)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 118761551593620) (lf 17249018073)) (node (lf 6644097059) (lf 69823216705567) (lf 69825364451359) (lf 3211535)) (node (lf 10994520702001000833058) (lf 5302198343) (lf 57731273269289) (lf 3252619))))) (node (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 12027736546106405347394) (lf 136905372803303)) (node (node (lf 810733705035423890) (lf 138550948364346) (lf 810733705035423890) (lf 810733705035423890)) (lf 1080969475564880044) (lf 6376005711) (lf 61030076833839)) (node (node (lf 1946378261) (lf 139654083887216) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 6308904982) (lf 8389492828)) (node (lf 93469629776035) (lf 106115691405487) (lf 140202833862875) (lf 3178773))) (node (node (node (lf 630813) (lf 102265856147496) (lf 630813) (lf 630813)) (lf 11879686315) (lf 114912455598217) (lf 61030211084331)) (node (node (lf 100065759912082) (lf 1638472) (lf 100065759912082) (lf 100065759912082)) (lf 30789882642452) (lf 16040845519) (lf 131407411994831)) (node (lf 4228112411) (lf 34088820293658) (lf 1794139) (lf 17114718399)) (node (lf 56627600613411) (lf 9371806279240076607646) (lf 53332622934048) (lf 3309861))) (node (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 101715094446217) (lf 123159932829786) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 132505178579145) (lf 132507192107241)) (node (lf 1318945) (lf 12953493677) (lf 53332555816989) (lf 141303956250817)) (node (lf 127005338427555) (lf 4765294659) (lf 1153045214162190496) (lf 3178821))) (node (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446959) (lf 7315497035) (lf 1135039063399415980)) (node (node (lf 10404224882845128286226) (lf 1917034) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 51132995624981) (lf 679987)) (node (lf 123708011454617) (lf 35738356244511) (lf 69825498701915) (lf 3350935)) (node (lf 128104984289417) (lf 112713432342723) (lf 16040927463) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 113263121064130) (lf 136904835915945)) (node (node (lf 30238247673875) (lf 119859653066816) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 6375989319) (lf 69826438291503)) (node (lf 6241361941) (lf 136901614280857) (lf 136904298930389) (lf 17181941996)) (node (lf 1315075283132653602) (lf 106115691372703) (lf 140202699612367) (lf 3326229))) (node (node (node (lf 1679517) (lf 123156577386536) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 128107668971721) (lf 495455339819909162)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 53331750395977) (lf 9372026984762366017742)) (node (lf 6375858207) (lf 12550758555) (lf 423388948615282762) (lf 141304359002337)) (node (lf 56628540137507) (lf 35738289111072) (lf 141302345490649) (lf 3162411))) (node (node (node (lf 3422740499) (lf 128654940913716) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 1080978823360118984) (lf 132507057856721)) (node (lf 53330676293661) (lf 16980123805) (lf 53332555767885) (lf 9482770506747171700928)) (node (lf 1035927981531652258) (lf 6644359235) (lf 7181459523) (lf 3342661))) (node (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126824) (lf 6241755205) (lf 1957999)) (node (node (lf 120407194837147) (lf 2080894) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 46734747664404) (lf 2039991)) (node (lf 1008911880453062808) (lf 69823350956087) (lf 6510338079) (lf 3178765)) (node (lf 8560118005452542083208) (lf 112163609419970) (lf 1071984270166769830) (lf 3195235)))) (node (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 1646665) (lf 132506789159081)) (node (node (lf 3691175955) (lf 128655746220096) (lf 3691175955) (lf 3691175955)) (lf 3691405331) (lf 14027448519) (lf 140203907735787)) (node (lf 10805813397) (lf 136901614182553) (lf 136903762026649) (lf 8523726910)) (node (lf 99517413499043) (lf 105015911309487) (lf 1144037465621479582) (lf 3195163))) (node (node (node (lf 647199) (lf 136350717116456) (lf 647199) (lf 647199)) (lf 15906218149) (lf 7969930299079227113608) (lf 131407411765419)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 12396644407632502292552) (lf 9372022478413690945710)) (node (lf 14966595743) (lf 12953542829) (lf 14899962058) (lf 141304358772929)) (node (lf 10847144912193109418018) (lf 12953575585) (lf 141302345441489) (lf 3178801))) (node (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 120410416439491) (lf 139104396091627)) (node (node (lf 7969822190145161576584) (lf 1835104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 5704933443) (lf 9445818464107210014928)) (node (lf 10625756967207516225564) (lf 1135012671697354924) (lf 68725987057693) (lf 3162371)) (node (lf 3837174995301750308872) (lf 13624729795) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 13758980293) (lf 62129856929839)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 14497259668) (lf 139654621610166)) (node (lf 6644080675) (lf 34638576148511) (lf 8523604059) (lf 3293453)) (node (lf 58827831877675) (lf 1630279) (lf 62129454243881) (lf 3285391)))) (node (node (node (node (lf 11275534473) (lf 138548666662936) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 468418346611146760) (lf 1080992019110232232)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 30789882757156) (lf 14966972619) (lf 132507192058063)) (node (lf 2214846487) (lf 9150449853405433495704) (lf 136903761928345) (lf 17249067247)) (node (lf 98967590576290) (lf 140200551833759) (lf 53332690051153) (lf 3277089))) (node (node (node (lf 1695903) (lf 102266661453876) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 8560262142083443753096) (lf 129758144315562)) (node (node (lf 252219172996677640) (lf 131955623329876) (lf 252219172996677640) (lf 252219172996677640)) (lf 279253966913847318) (lf 123709085573321) (lf 508967238281003088)) (node (lf 12819095703) (lf 12550840477) (lf 122060489179290) (lf 141304224686305)) (node (lf 100617059377319) (lf 17248559281) (lf 1013431976446263456) (lf 3211583))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 679955) (lf 9445818464106941382832)) (node (lf 123708011454623) (lf 1135012671294636188) (lf 105181121531399715726917660) (lf 3227907)) (node (lf 128104984289447) (lf 46734412128323) (lf 495453140528414758) (lf 3211601))) (node (node (node (lf 99516339658901) (lf 126456320278586) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 15906480325) (lf 69826572574799)) (node (node (lf 837756402579759250) (lf 138554169589866) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184567) (lf 6376022087) (lf 16712016089)) (node (lf 6644129827) (lf 69823216672815) (lf 8523604047) (lf 3244303)) (node (lf 10994736874783114616866) (lf 56630151028807) (lf 66528037642313) (lf 3187075))))) (node (node (node (node (node (lf 548899) (lf 102264782405656) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 113812943986883) (lf 132506789404873)) (node (node (lf 954848893111279762) (lf 139650460008506) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080969475564863656) (lf 7449747535) (lf 69826438324303)) (node (node (lf 6241361947) (lf 138555109113976) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 5503500310) (lf 1024108)) (node (lf 1351717) (lf 106115691405471) (lf 123710025195679) (lf 3195157))) (node (node (node (lf 630829) (lf 105564391079976) (lf 630829) (lf 630829)) (lf 11611234469) (lf 128107668906181) (lf 59930565173291)) (node (node (lf 100066162573463) (lf 126457259802696) (lf 100066162573463) (lf 100066162573463)) (lf 12416622741) (lf 8781650092566125297862) (lf 131407411994799)) (node (lf 6375596059) (lf 32438948806682) (lf 52233044189259) (lf 17114587327)) (node (lf 56628003282983) (lf 1581121) (lf 53332622835744) (lf 3211559))) (node (node (node (lf 3422724115) (lf 123157382692916) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 12175328513094859710530) (lf 62129722712109)) (node (node (lf 119307280490633) (lf 1785946) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558581) (lf 132506252353741) (lf 141303419363561)) (node (lf 35736342749209) (lf 12953493661) (lf 68725718605909) (lf 141303956119745)) (node (lf 127005875364007) (lf 5033730115) (lf 7181492323) (lf 3195205))) (node (node (node (lf 29139004497941) (lf 128655075131446) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 10404368998033204142098) (lf 1966192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 51132995510293) (lf 6577340466)) (node (lf 864779649745649816) (lf 69823350956091) (lf 53332690034719) (lf 3178761)) (node (lf 6789194545579406164104) (lf 117111478853827) (lf 15638257831) (lf 3162463)))) (node (node (node (node (lf 1597603) (lf 119856968712216) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 126457260597442) (lf 128108608430249)) (node (node (lf 1677910035) (lf 123158187999296) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 7449731143) (lf 110620845065368920025317422)) (node (lf 10805813403) (lf 106115288604825) (lf 123709622493337) (lf 2089087)) (node (lf 1315079681447600162) (lf 140200686117047) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 1679533) (lf 1376296) (lf 1679533) (lf 1679533)) (lf 1450157) (lf 128107132035209) (lf 495454789460115498)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 34638441930775) (lf 62127843418185) (lf 9372026984762366017710)) (node (lf 10805829787) (lf 105015911211163) (lf 423388948615282714) (lf 141304359002305)) (node (lf 56628540203047) (lf 292768064398032928) (lf 123710025179297) (lf 3195179))) (node (node (node (lf 5570224147) (lf 131953475846196) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 1080987069898670284) (lf 141303419314385)) (node (lf 53330676293657) (lf 16980025517) (lf 68725987057749) (lf 9482770506747171569856)) (node (lf 1384489) (lf 3615931174303144902723) (lf 7181459491) (lf 3162439))) (node (node (node (lf 10182836931263069331474) (lf 139650191573046) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 97318524526761) (lf 7315497029) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 128658296356966) (lf 102814874558611) (lf 102814874558611)) (lf 94298575369917379513745432) (lf 119311307415701) (lf 2089191)) (node (lf 1335331) (lf 69823350956079) (lf 69825498701903) (lf 3195149)) (node (lf 8560118009301034123400) (lf 116561655931074) (lf 1908841) (lf 3195245)))) (node (node (node (node (lf 145138219417609) (lf 128653061865496) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 468418346611163204) (lf 136904835670185)) (node (node (lf 3691241495) (lf 131954281152576) (lf 3691241495) (lf 3691241495)) (lf 3959840803) (lf 14966989007) (lf 132507192090831)) (node (lf 1319069) (lf 7084382990303170461848) (lf 136904298930377) (lf 8523595838)) (node (lf 99517413531813) (lf 105015911309471) (lf 1144037465621381278) (lf 3244315))) (node (node (node (lf 647215) (lf 138549740404776) (lf 647215) (lf 647215)) (lf 1941677) (lf 8560226109437932765320) (lf 130857723322570)) (node (node (lf 252219172996694036) (lf 1736788) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913945638) (lf 12396716465226540220488) (lf 1974385)) (node (lf 10671579287) (lf 12953542813) (lf 14899962010) (lf 141304224751857)) (node (lf 96218610196643) (lf 106115691323553) (lf 141302345441441) (lf 3309873))) (node (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 7969822190145161560200) (lf 126458870415456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 5704933395) (lf 9445818464107210014896)) (node (lf 123705863954589) (lf 1135012671697354908) (lf 68725718556749) (lf 3187075)) (node (lf 97318121824421) (lf 111063963566275) (lf 56631493189671) (lf 3244363))) (node (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 15906480331) (lf 69826572574823)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 118761551593620) (lf 2039929)) (node (lf 2886000675) (lf 69823216705591) (lf 6376087583) (lf 3326221)) (node (lf 58827831894059) (lf 4899528771) (lf 66527500755017) (lf 3309935)))) (node (node (node (node (lf 13423018121) (lf 139648178307096) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 128106595147973) (lf 1117020816129196200)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 30789882757140) (lf 16040714443) (lf 132507192058031)) (node (lf 4228128799) (lf 1531963) (lf 1117015867454554264) (lf 17249067231)) (node (lf 98967590600869) (lf 7084410014100092207262) (lf 53332690051105) (lf 3293473))) (node (node (node (lf 1695919) (lf 105565196386356) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 1663051) (lf 130857655943338)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 279253416822489110) (lf 132505178595529) (lf 508967238281003056)) (node (lf 14966579351) (lf 16980074677) (lf 53332555817045) (lf 141304224686273)) (node (lf 127005338443943) (lf 17248559265) (lf 1153045214564909216) (lf 3277119))) (node (node (node (lf 29138736029715) (lf 119858981978166) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023605) (lf 6107586627) (lf 9445818463007429755056)) (node (lf 106113677893785) (lf 1564735) (lf 1826911) (lf 3260675)) (node (lf 128105521160359) (lf 46734412161093) (lf 468430992672604198) (lf 3342673))) (node (node (node (lf 117108525703317) (lf 128655343566906) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 1062963875027697860) (lf 69826572574767)) (node (node (lf 981886983952629915) (lf 139653681234026) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 5570617367) (lf 16711884985)) (node (lf 11208532131) (lf 69823216672799) (lf 8523603999) (lf 3260687)) (node (lf 102816082665643) (lf 6912811079) (lf 66528037642281) (lf 3219847))))) (node (node (node (node (node (lf 141841429446674) (lf 105563317338136) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 127007083520195) (lf 132506789404841)) (node (node (lf 954862087519248530) (lf 109964048269376) (lf 954862087519248530) (lf 954862087519248530)) (lf 3691421747) (lf 6375989323) (lf 69826438324271)) (node (node (lf 2214830101) (lf 139654620758136) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 6308806678) (lf 1024092)) (node (lf 29139809902627) (lf 140200686117051) (lf 140202833862863) (lf 3227925))) (node (node (node (lf 147339658756124) (lf 116559507521576) (lf 147339658756124) (lf 147339658756124)) (lf 1417387) (lf 119310502109321) (lf 495455339820105802)) (node (node (lf 100066162565266) (lf 128656283091016) (lf 100066162565266) (lf 100066162565266)) (lf 12148056213) (lf 1712209) (lf 140203773485263)) (node (lf 4228112407) (lf 279255615845777434) (lf 52233044189211) (lf 1153061708313116862)) (node (lf 56628540153895) (lf 35738356162593) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 5570207763) (lf 1474612) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 12175328519692063703115) (lf 68726792478797)) (node (node (lf 119309428007061) (lf 126458467762266) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813353) (lf 132506252353737) (lf 132507192074449)) (node (lf 53330676293663) (lf 16980123829) (lf 68725718605901) (lf 141303419248833)) (node (lf 1035927981128999074) (lf 6644342851) (lf 6913024067) (lf 3227973))) (node (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 10404369013426501156891) (lf 2031736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524816023593) (lf 50583239802948) (lf 2089209)) (node (lf 1008894837821505688) (lf 35738356211759) (lf 6510338127) (lf 3211529)) (node (lf 8560118009301034123428) (lf 117111747289283) (lf 16040911015) (lf 3318163)))) (node (node (node (node (lf 13020446866) (lf 123155503644696) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 126457663258823) (lf 136905372803273)) (node (node (lf 2080579607) (lf 1572928) (lf 2080579607) (lf 2080579607)) (lf 3959873587) (lf 7449862223) (lf 110621361574202983892762670)) (node (lf 10537361557) (lf 136902151184553) (lf 136903762026697) (lf 69826438225983)) (node (lf 95119098552483) (lf 140200686117039) (lf 1144037465621479630) (lf 3277079))) (node (node (node (lf 13691617436) (lf 128654135607336) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 128107668906121) (lf 131407546245323)) (node (node (lf 18143619768329) (lf 139651399532616) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 62128917192781) (lf 8855513644349823500462)) (node (lf 10805829783) (lf 104466155389082) (lf 423388398255423514) (lf 141304358904033)) (node (lf 10846928735012546469922) (lf 35737886392352) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 5570256915) (lf 136351522422836) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 129206375243971) (lf 13429734148749316948012)) (node (node (lf 7969822190145161576596) (lf 138553095848026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 696403) (lf 141303419314353)) (node (lf 10625612834976808796184) (lf 16980025501) (lf 53332555767837) (lf 9482770504547611443392)) (node (lf 3837174995301750325284) (lf 13356277955) (lf 13060772241828601151522) (lf 3227975))) (node (node (node (lf 10182981046451145187346) (lf 105565599039546) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849709) (lf 7315628109) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 14497259716) (lf 2089143)) (node (lf 2617548835) (lf 69823350956063) (lf 69825498701855) (lf 3244301)) (node (lf 8560118009301034107016) (lf 116561924366530) (lf 66528037642343) (lf 3309933)))) (node (node (node (node (lf 145140366901257) (lf 131951596797976) (lf 145140366901257) (lf 145140366901257)) (lf 3288703019) (lf 468414498119122952) (lf 1117024664621465800)) (node (node (lf 10256632915856673923090) (lf 136352327729216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840787) (lf 16040730831) (lf 132507192090799)) (node (lf 1286293) (lf 9150449853405433594024) (lf 123709622395033) (lf 69826371108926)) (node (lf 810742502202319010) (lf 140200551866543) (lf 1144036915530023070) (lf 3277083))) (node (node (node (lf 148439304618014) (lf 139649252048936) (lf 148439304618014) (lf 148439304618014)) (lf 1433647) (lf 8560262138234951729288) (lf 130857723322538)) (node (node (lf 252215324504653832) (lf 126458065109076) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945622) (lf 12396716473473078771788) (lf 62129856946225)) (node (lf 12819095707) (lf 16980123835) (lf 122060489179290) (lf 141304224751841)) (node (lf 100616656707747) (lf 141300197744801) (lf 141302345375905) (lf 3178809))) (node (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 745555) (lf 8892402629997261095088)) (node (lf 106113677910169) (lf 1135012671697289372) (lf 68725718556701) (lf 3195139)) (node (lf 92919941079177) (lf 1613893) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 14027432133) (lf 62129856897103)) (node (node (lf 120409073901723) (lf 131957099724906) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 14295793812) (lf 17249018089)) (node (lf 3422871587) (lf 69823216705583) (lf 69825364451407) (lf 3162383)) (node (lf 58827831861283) (lf 56629748359235) (lf 66527500754985) (lf 3342703)))) (node (node (node (node (lf 13423149193) (lf 98967321215016) (lf 13423149193) (lf 13423149193)) (lf 7315267629) (lf 119311039013061) (lf 1117024664621220008)) (node (node (lf 100615985488019) (lf 119860189937736) (lf 100615985488019) (lf 100615985488019)) (lf 252230719546621972) (lf 14966972615) (lf 140203907735759)) (node (lf 6375612447) (lf 279255615845777434) (lf 1117012018828214424) (lf 141304358887647)) (node (lf 1368103) (lf 9371810785588751483038) (lf 53332689952801) (lf 3195173))) (node (node (node (lf 13825851550) (lf 109963242962996) (lf 13825851550) (lf 13825851550)) (lf 3154468903) (lf 58829979623499) (lf 1941613)) (node (node (lf 88520954912905) (lf 138552693194836) (lf 88520954912905) (lf 88520954912905)) (lf 12282290327) (lf 132506252353743) (lf 508967238012370992)) (node (lf 14966841503) (lf 16980074669) (lf 53332555817037) (lf 141304224555201)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 1153045214564843680) (lf 3309887))) (node (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 1679437) (lf 139104396091565)) (node (node (lf 50031738740763) (lf 139653010145376) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 6107586579) (lf 811091)) (node (lf 123705863938201) (lf 35738356244535) (lf 6510338139) (lf 3293443)) (node (lf 128104984289445) (lf 1459208065542299714) (lf 495453140528185382) (lf 3195229))) (node (node (node (lf 117110136316053) (lf 131953878499386) (lf 117110136316053) (lf 117110136316053)) (lf 864788446912544936) (lf 1695823) (lf 69826438324327)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 6375923735) (lf 1153058409375531192)) (node (lf 11476967587) (lf 96111964126363120197550110) (lf 105785658228184424664121374) (lf 3293455)) (node (lf 129204361732267) (lf 6912794691) (lf 62129453998121) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2392485c10f005d 0x243647388e10bde 0x243e16582d11079 0x243c42b82dd1071) (w 0x22dc2f788ba9223 0x215c17388209227 0x245e16e8856922b 0x34a48cc07f09e9)) (q (w 0xf4431a491b85fa 0x247e3bc8036923b 0xdc3ab87fd0ef1 0x6ac0d68921800e) (w 0x249622983d49247 0x14ca493c3750e25 0x24ae22b89298b16 0x24b632d8659005d))) (q (q (w 0x9c3a987fb0ed5 0x24c6035892f800e 0x1a499c4590c75 0x1d5403187538ea6) (w 0x24de33685da926b 0x1d6601387590ed9 0x114401749398ef2 0x24f612c81829277)) (q (w 0x18f411a8475005d 0xcfc017493f8c6e 0x24b24a1c3411283 0x162c01f49458682) (w 0x69c15a49478b1a 0x252e04882b69293 0x248a4a6c0f90a69 0xfa4a7c0950126)))) (q (q (q (w 0x254e1cc8951872e 0x1c2a4aac0f7007d 0x11d429c495788ea 0x256e34d803e92b3) (w 0xba4aec20d0c79 0xa2414d495f8686 0x15c4200850092c3 0x1fe43e7496389ae)) (q (w 0x140424785d88f9f 0x1fe43d349658802 0x259e2a087068f4f 0x1c521a4c349005d) (w 0xf9c27749698ac6 0x25b626784ea92d7 0x25be34f84bf0db1 0x1c424b8c27d077d))) (q (q (w 0x123438849738cf6 0x1ff43c949758a02 0xdc07287790f27 0x1c54247871292ef) (w 0x1e463fd879092f3 0x17824bdc3e909dd 0x19d438945e18cfe 0x25fe32f802e92fb)) (q (w 0x16944c0c4850e21 0x96401f49838ada 0x26162b4871484b3 0x1c424bfc65d12fd) (w 0x3e419749878d12 0x262e37184ea9313 0x263626b855f0a59 0x1e024c7c4b10b49))))) (q (q (q (q (w 0x1f923b1c0370ec6 0x197401747818ff6 0x264618189708fcb 0x17624c0c4831301) (w 0x17142f7899387fa 0xd3c1a687e4932b 0x1df43f987bc8fcb 0x1c523dec03706fe)) (q (w 0x26662b4899786d6 0x26124cdc36b0e25 0x157c2d1499d86ea 0x268612d81ec933f) (w 0x17024adc69d12b5 0x58c06949a38a2e 0x12f436d49a5861a 0x4c05d49a78d3e))) (q (q (w 0xba4d4c2df0177 0x1c2c32f865d0696 0x228c2ff882c9357 0xd2c1a445ff91ca) (w 0x26ae39e89aa8693 0xd4e1aa802906a5 0xd561e8847307dd 0x1a343bf87e70fe9)) (q (w 0x1a414e47f5806e 0x26be1fe8500935b 0x13a23a9c7550ea5 0x16fa3aac4cf00d2) (w 0x1dac01349b18aba 0x26ce16e89608ed7 0xa724dac06912d9 0x118c22149b780ca)))) (q (q (q (w 0x1412221c62d0c52 0x24e401b44638122 0x1d5e3fe87568c53 0xada49cc0070f4a) (w 0x1d4a4dcc09106be 0x19fc2ed49bb89b2 0x26fe25886c0937b 0xada4e0c4b10d75)) (q (w 0x153427449c3851e 0x15a438849c5899e 0x272633f85d8938f 0x1c424e5c7290e15) (w 0x133c27449cd8cd6 0x27463378710939f 0x1af24e9c4cf09cd 0x24428149d584d2))) (q (q (w 0x27660a685a293af 0x276e0d3826903a1 0x176a4eec4b10b41 0xa1c14d49df834e) (w 0x278e2e285d893c3 0x1fc06a49e58cda 0x27a6358863493cf 0x275a4f5c6750e21)) (q (w 0x190438149ed89ae 0x27c61fe850493df 0xad23bdc77b006d 0x177a4f9c2b7129e) (w 0xd9438949f58566 0x27e626b89ae93ef 0x1b024fdc4ff0831 0x14c05346c184d2)))))) (q (q (q (q (q (w 0x1e3a4fec0d301aa 0xdc04b877d0fe6 0x280608b897e93ff 0x1dda501c3d108b9) (w 0x44429c47778ff6 0x281e1c7803e940b 0x2826144828710a9 0x1b6a505c22d06a1)) (q (w 0xad2506c2730d42 0x28461478a0f86be 0xe7a509c4790991 0xb41a84a15827e) (w 0x12042804a178056 0x1c5250cc5670b4a 0x28761be8a1b8afa 0x141a50fc5530e0d))) (q (q (w 0x255c0174a2187fa 0x14cc11a8a238222 0xa43324a258a6a 0xd9442b4a278056) (w 0x28ae49387131453 0x28b614783750645 0x198a3e6c7fb0f99 0x24fa330c661005a)) (q (w 0xb02331c32f0222 0x131c36d4a2f8112 0x1b7c2824a318e8e 0x28d626b88b09467) (w 0x502519ca330bb1 0x1c4251bc15b01ee 0x13042dd4a398cfe 0x6ac2e485da9477)))) (q (q (q (w 0x28fe2a08702947b 0x290600c851b01a5 0x17aa521c0190195 0x21a522c50707e6) (w 0x2912523c055021e 0x1bfa522c66b0e1e 0x1f12524c6150a36 0x1fe43e347c58ffa)) (q (w 0x1d5e3ab80068f8f 0x1b6a525c1b90335 0x22c2526c6d508f2 0x19043824a4f8a82) (w 0x3ce079800e94a3 0x15cc529c4d70a01 0x9c3f3877294ab 0x295e085829c8ee7))) (q (q (w 0xad252cc56f0e29 0xf8252dc249048e 0x297620c841b0786 0x278a52fc2210535) (w 0xff451949e387fa 0x1dde3bb80369467 0x298632a8657005d 0x1a5c531c695007d)) (q (w 0x1924323802694cb 0x1de43fe876d0e0a 0x1db650f8685006e 0x252a3bcc01901a9) (w 0x115c2524a678592 0x29ae00c843894d3 0x29b622b86a30c69 0x29be36a84970db9))))) (q (q (q (q (w 0xba538c4570c69 0x58c28f4a73832a 0x72a53ac5bf0b72 0x740f681ef02fa) (w 0x29e600c80d294ef 0x280a53dc02d06b5 0xc4c5204a0388e6 0x29261898a489483)) (q (w 0x26522f0c5c50bc1 0x1d6c00349958cda 0x1d763ae80068eb7 0x1a3afc75f000d) (w 0x1dc401340078ec2 0x1dbe3b780268ec3 0xda013c775004d 0x1dfc01b47718efa))) (q (q (w 0x173e3f585ce806f 0x1e123bac7fb0f55 0x1ff43cf477d8ffa 0x1e163fe87ac8eff) (w 0x1f7a3cfc7fd0fa5 0x1ff43f647ab8ffa 0x173e3fe85ce8f5b 0x1e1a3b4c7f90ed1)) (q (w 0x1fe43c647878ff2 0x1e863fc87a08f1b 0x1f223adc7f90eb5 0x1fcc3ae47c98fe6) (w 0x1d863f987608ebb 0x1e723b8c7f30ee1 0x1f9c3af479d8fce 0xde3f380368ebf)))) (q (q (q (w 0x1a3c5c7c10f15 0x1f0401340078f82 0xd7c1668948804f 0x8940cb47c1851e) (w 0x53417283ae832f 0x18d4114863c8fa7 0x1f7e22c83d48453 0x1f9e1af82cd0751)) (q (w 0x116422883eb09dd 0xaa411881988fd7 0x20423f9c0790fdb 0x65a180c8610602) (w 0x8a4334419782fe 0x13f415c47f98c6a 0x1fee37285dd09fb 0x243f947fd834e))) (q (q (w 0xf441f387f88fe7 0x29fe111863694fb 0x2a0646985411189 0x239a541c64111c5) (w 0xf942194a858bfa 0x2a261f48432950f 0x163e2c9803b0b1d 0x128c35880390b29)) (q (w 0x2a2e1ba87148b27 0x2152541ca8311c9 0x3ea546c86f132e 0x19b43134a8f8272) (w 0x219c4e888649523 0x2a2c5144a939516 0xdd442b4a298e2a 0x28a45464a9586ca))))))) (q (q (q (q (q (q (w 0x26f62e289bc951b 0x29254bc49f0821 0x8a410740a5827a 0x2a6601e849b0c7a) (w 0x18da54dca610c69 0x60a54ec20d14c2 0x74a54fc25704b6 0x1ffa550c2eb0026)) (q (w 0x200a551c2d705aa 0x2a8e551882105d6 0x1b5a552c0910a0d 0xc8a553c41f084a) (w 0x21f44498aa986be 0x2ab610686629557 0x10e2557c35f0751 0x18e2558c495093e))) (q (q (w 0xa3c15a4ab383fe 0x237c2af88d0956b 0x15a42b988c291a3 0x2a2c43048d191a2) (w 0x207c1658820956f 0xb5417088389573 0xd944474ab99572 0x20f255ec7151577)) (q (w 0x207a55fc82505c2 0x2afe55f82e705ba 0x2b0648f879f0889 0x53a561c793123d) (w 0x157c4694ac58f32 0x157c4214ac7918a 0x53c3b0879a9087 0x2b2e23d870a9593)))) (q (q (q (w 0x2a2c566c6eb10c1 0x1e363c6877a959f 0x24b2568c37713fd 0x2b563858ad38696) (w 0x46c024810101c5 0x1e563ad87948203 0x1b92561cac301c5 0x1bb44704ad78512)) (q (w 0xf7c00387ca95b3 0x2b6e2af88c4800f 0x18a256ec0e1125d 0x2b861bc8adf86ee) (w 0x1b92571c6e911c1 0xdd415b4ae58b8a 0x2ba618886fe95cf 0x2bae13482d90751))) (q (q (w 0xf7c036878b0f95 0x2bb60d389bc8f17 0x74c0e8816f0365 0x74e0c4829a8367) (w 0x23fa577c2690751 0x1682578c83315d6 0x14fe29f84ab8956 0x2bce0d281a31241)) (q (w 0x172c57ac4dd0dc9 0x2be64d5888e95ef 0x1c544e8836511ca 0x2bf630088a295f7) (w 0x23a457d85631189 0x9c3f84afb91d6 0x2c061b2871495ff 0x238c2b18ad51579))))) (q (q (q (q (w 0x23ac57d88e9118a 0x137e26f875a95f7 0x1d4a57dcafb11a5 0x249a581c4d309aa) (w 0xa240e94b058cea 0x1d62584c2e1160f 0x2b7a585c54f0a96 0x1c4406f84610912)) (q (w 0x139c296852b0e2a 0x1724490446189a2 0xbc1e88a0495bf 0x13dc287847b07d6) (w 0x2a3a586c23509e6 0x255c29c8b0f80aa 0x28945868117005e 0x280a586c70b046a))) (q (q (w 0x28943854b118936 0x25de12189769627 0x11ec29c8b0f09ed 0x2c3e1a5834912ae) (w 0x26ac47189d111c9 0x1c541b2888f15aa 0x2c542ae8a24962b 0xb844734a258e16)) (q (w 0x289651288ea962b 0x74258bc0130835 0x28944744b198026 0x1e840c54a2595f6) (w 0x2c6e035829c95f7 0x51c1d54b1d8512 0x2c862678502963f 0x2b32591c2030c6d)))) (q (q (q (w 0x19d44484b2586ea 0x2ca64c085a0964f 0xf6e26983db09cd 0x2cae26a806309d1) (w 0x14d2596c2430c51 0xd7c4364b2f81ae 0xe2401f4b319136 0x2b461bc8ad09667)) (q (w 0x1d5a0c0c181041d 0x13aa269c4d309aa 0x15a45904b3588d6 0x1dac1ed8756966f) (w 0x1c2c5878b1287b7 0x1ddc1ed891e961f 0x2ca62b68b2887b7 0xc9259cc54d0e0d))) (q (q (w 0x172c0728b3b83f6 0x1d6c37287910eea 0x18c271876b0ede 0x2c7414e846f030e) (w 0x1c1c3828b0912c2 0x261a59ec2e10512 0x12342804b3f8af6 0x25d62bd89749683)) (q (w 0x2d0e5128b3911a5 0x1d84021879701c9 0x2d161448b07053a 0x140a5a3c67b0c9d) (w 0x24ba5a4c4db0092 0x25845838b4b830e 0x7ec3b68710969b 0xc9448f87b10ada)))))) (q (q (q (q (q (w 0x2d140c387590ee6 0xde41448961160e 0x1c1c2a88a1f06ee 0x1fbc3274b4f8a46) (w 0x11442644b518ee6 0x1bac374886296a7 0x2d5e31281fa96ab 0x26042a88ac90b49)) (q (w 0x2d1a5acc56d1652 0x2c545a74b478eda 0x2d6448f4b5b944a 0x136c2814b598eb2) (w 0x11441f540418082 0x219c31a891d0c1e 0x19ac3b6867510ca 0x1c1431f84ef0e22))) (q (q (w 0x200c289837706f2 0x218c2b4837505be 0x200c28986ff0dd2 0xdd416f82c30dd6) (w 0x28945a78b5b116a 0x1fbc5a34b439686 0x1d643b98711123e 0x25842a882210ad2)) (q (w 0xde43838a1f0e0a 0x13404b4b4786ee 0x12aa04bc5070a02 0x2d0c41644ab8aa2) (w 0x1c4c1108b2c9687 0x154414489610642 0x15bc50f87070e0a 0x2bec3b74b2d8ada)))) (q (q (q (w 0x2cb65968714969f 0x9a5a1cb431309 0x11bc2ac87e3160e 0x15643b087e096b7) (w 0x11bc58389b716bb 0x2d7e14487070e0a 0x2d125a1cb4311a5 0x159c48f4b618246)) (q (w 0x47405c4b638256 0x2d0c4754b65824e 0x48402480e49687 0x53c3bb87988243) (w 0x2da637888e096cf 0x259c4624b6b90c2 0x1ddc0838ac496db 0x2d0c5b68a24958b))) (q (q (w 0xc8c2938714944b 0x289651288d29687 0xeaa527c54d149d 0x11c42644b6f829a) (w 0x2896512884696e3 0x2b9a5b9c36516dd 0xddc48f4ae7851e 0x86c1904b7586f2)) (q (w 0x127c01f4b778e0a 0x2dee1708b1c96f3 0x26da5bec1f10c6d 0x11bc3ac4b7f8512) (w 0x1c3c5ba86bb1703 0x17241ee84029707 0x133c28286e509ce 0x1dec3ac80050f9e))))) (q (q (q (q (w 0xde45ba8ad107b6 0x1d62002c37706ea 0x2b465ba8b8308ce 0xc84031812512ed) (w 0x25de144829d0646 0x295a39ec73d111d 0x16c14e4b838512 0x2ad25c3c4f3170b)) (q (w 0x3bc0074b89834e 0x43c02a80829717 0xd9439e88e4971b 0x19d45b5473d8e2a) (w 0x1c44545873d16d7 0x140239ec569144a 0x2a2c5b54b8f8796 0x119c2d14b918e22))) (q (q (w 0x2ca45b34b938b4a 0x4e429c4b958b46 0x1cf639e88e8972f 0x14b25ccc3e5001d) (w 0x190c35d4b9b81b6 0x1cf44694b9d895a 0x2e7e1ba894a8e7b 0x12c44ee81090b49)) (q (w 0x2e6e2a18b9a9743 0x2cb25d1c77503f5 0x20b239ec73d168e 0x234c39e8b2d85c2) (w 0x89c31b473d91ce 0x2e5e5cb8532968f 0xb7c5bf8b070eb1 0xf2e1e58402974b)))) (q (q (q (w 0x14025d3c36515d5 0x19d44704ba9899e 0x61c0fd4bab91ca 0x19d45aa4bad864a) (w 0x2a2c388874311ca 0x1cf62b4873d144a 0x2af2512c4d90a01 0x2eb239ec73d0ad2)) (q (w 0x26b255ec96116c2 0x1cf44694b6185be 0x1ec41448abc8e7b 0x5ec5ab4abd8ee6) (w 0x2eb611d81d096af 0x28925d7c73d11d5 0x11b435d4bb187ea 0xff420a4bb3895e))) (q (q (w 0x2ede5c684f6976b 0xfaa5d7cbaf108d 0x2eee1e88bb988e6 0x68c2ed4bbd89de) (w 0xe2c59941a38b92 0x2efe32487049667 0x1d8c57087f70d1a 0x1c12346c37706f2)) (q (w 0x91c0e84bc18442 0x19343824bc3847a 0x287c255876a978b 0xf843e3876e978f) (w 0x1544325870287c3 0x2f1450f876b1793 0x176436f85009797 0x23a25e7c3fd179b)))))))) (q (q (q (q (q (q (q (w 0xd944478bd18e7e 0x2bc6578889697a7 0x125e9cbd30e29 0xa2458e8ad11656) (w 0x2c744bb40058af6 0x14245c3497785c2 0x223a5eac88915a3 0x2aec16f8bd795de)) (q (w 0x145ea4bd991ca 0x17f458483650512 0x2f561b2889705c2 0x2bc457789771111) (w 0x2f645ea828915a2 0x1c4c2b9857b11ca 0x2f564728bd917aa 0x2f6617082d9112d))) (q (q (w 0x2ebc5e98bd117aa 0x21ac37888f297a3 0x240454587110cea 0x1aec2368b1697a7) (w 0x2f563878ae1095a 0x54c25689fb0171 0x1dc448f879b174a 0x15ec5ea87130cfa)) (q (w 0x2dfc0098b070afa 0x260424584188173 0x17f42cc80b893f7 0x2e1406a4bdb85c2) (w 0x21ac45f82f90a1a 0x58c1448375000a 0x11442654bdd9036 0x143429985bb08ae)))) (q (q (q (w 0x3940bd832697bf 0x13ac1fa80630b9e 0x1d6425683dd082a 0x22fc2678b1d0dca) (w 0x1dc448f879717be 0x25f4337867d11f6 0x15cc4678bdd0e26 0x22b4144857d0af6)) (q (w 0xb8458389010bfa 0x2f6c40d81630aba 0x24040bdc8ad17a6 0x7c1d2873f120a) (w 0x2f4e58088948b9f 0x22425edc36515dd 0x1c4454686750de2 0x2f6418e8bd317b6))) (q (q (w 0x7ec57b80e497a7 0x247c3ab87b10f2e 0x40c12180370ee2 0x1c4c0c381250086) (w 0xa74191832112f2 0x22541b28b071366 0x90e5ec828911fe 0x221c00989fb17a9)) (q (w 0x221a4fdc5fd06ca 0x2dfc4fd8aef0172 0x2e62cc85fd160e 0x27ee44b836515e1) (w 0x2e61218bd90172 0x2224578c50d170d 0xd944038289000a 0x27ec2fe8b0717ae))))) (q (q (q (q (w 0x2f645e982430172 0x2ebc5e885cf0173 0x173e56a88e28487 0x1d542678b3515c1) (w 0x1f724fdc8b500d2 0x2f462598b35804e 0x22d25e9cb9111c9 0x2b46170828915a2)) (q (w 0xf7c2ad87c90fc1 0x1d5427583c708d6 0x5a2adc4cf00d2 0x25dc38947c98eca) (w 0xb8458485fd000a 0x1c4a4bbc5730af6 0x156c4bb4bd58cde 0x133c3728b1d0ae6))) (q (q (w 0x166456882e10512 0x23944738baf0826 0xf7420a455b97a6 0x15ec4fd800492ef) (w 0x231458788b5163a 0x15cc2e7866f0e26 0xb8458485fd063a 0x27ee33e8712800b)) (q (w 0x144734ad186ee 0x5ec48240059722 0x2ebc1d288e5000a 0x2e42ad801f0486) (w 0x164168baf0ab6 0x1c444e8867511d9 0x5ee1fe889c8173 0xd22121cacf0009)))) (q (q (q (w 0x157438585b908f2 0x2e745d2455b8e8a 0x2b4440888a3123e 0x15f42bd85cf0cde) (w 0x156c28a85190e8a 0x23942ad85150bfe 0x8d41a8455b91d2 0x16f438581150b9f)) (q (w 0x15cc5d3888a8bff 0x157418e85fe959f 0x124426545ff8e6e 0x44408a85370b7e) (w 0x1c2c50b823506a2 0x23942ff8515159e 0x17fe2ae831d0e6e 0x17fc4808ba71131))) (q (q (w 0x145d782430ab6 0x90e16d89ac800b 0xea22adc1630b79 0x1441645ff84c6) (w 0xff41fc868c800b 0x1404388810b0a8e 0x1ba346c4d70e0e 0x2b8250bc0e101b6)) (q (w 0x2b82567c5470a92 0x1c1c3828b830c96 0x118258ec67b160e 0x2c245bd8b3d0a8a) (w 0x1c42230c37706f2 0x239438a8b15163a 0x2cf45ad4b15800a 0xde41bb8ae10aee)))))) (q (q (q (q (q (w 0x1c1423782e11706 0x188c3894b1d8e0e 0x149c59d46238642 0xa243b58abd0eea) (w 0x4945a24abd9706 0x61c55e83231686 0x2b445c1864b0c82 0x1c1c3828bc50536)) (q (w 0x2394473828905c2 0x1c1c2938322957b 0x2af458a4b3b8512 0xdc3d84abd800a) (w 0xdd44f58b54962b 0x2b8259ec71511ca 0x1d6a5a2cb5d0aee 0x4145ae4b7b80c6))) (q (q (w 0x2f1459d83230c96 0x166414487070e0a 0x15ec568891e9677 0x15542ab87590afa) (w 0x2c9459d8707178a 0x2ebc55e8b3d11ca 0x5cc0c54005800a 0x2cee2018504957b)) (q (w 0x8660b8821903f5 0x1b6259ec0051059 0x2be44744b9184f6 0x20a57cc365167a) (w 0x13442964ba580a6 0x2e9e26285c28a5b 0x170c06a84c7003d 0xefc1168359022e)))) (q (q (q (w 0x1c425e9c16305f2 0xa245c34bd78aee 0x2a225ecc2df116a 0x2d7a5bcc02f16f2) (w 0x239c4518b1d0d1a 0x22d42848b07053a 0x2c1e144859905be 0x261a5afc28916c1)) (q (w 0x58c06a4bdb8aee 0x2d7e5af8bd897bb 0x21845af8bd31021 0xd4c3a3837506ba) (w 0x2ebc18e8af90e02 0x14244054b5f967a 0x1a345ad4bd38a2e 0x2c242cc8809168a))) (q (q (w 0xb845c18289053a 0x2f4c383870508de 0x2d6c58e868c968b 0x2f4c5a2850d113a) (w 0xa743828b090b32 0xb843838b830512 0x2c2458e8461160e 0x2ebc5af88e70b32)) (q (w 0x118657c8b3d0d6a 0x257a346c5c5126d 0xa3414e4937868a 0xbfc0f5495f80ba) (w 0xfd428241bf837e 0x91415c42ff89b2 0x4ac48f43f5856e 0x1d64583c48b15f3))))) (q (q (q (q (w 0x2d160998164963b 0x13cc5c687eb0a71 0x2d6e370829a8fd7 0x1afa5afc149075d) (w 0x7e25e9c2690bfa 0x16ea11fc23f02ea 0x89c1974bd9825a 0xcbc113835a97bf)) (q (w 0x2a962b38aa497c3 0x10425f1c4c70b85 0x131c21c4be5879e 0x2fa603484ea97cf) (w 0xba5f5c0f10a71 0x1c2c19f834108f6 0xba5f7cb0d17db 0x24825f8c34d069e))) (q (q (w 0x10ea5f9c3ff0802 0xff42314bf58c1e 0xac014866697ef 0xae4049875a97f3) (w 0x5a25fdc1a70b8e 0x126c29c4bfd8266 0x300626789d697ff 0x1f9a601c3fd13c9)) (q (w 0x19d435e47e784d2 0x301e13481ce980b 0x1c4a604c20b0c6d 0xa72605c37b14b6) (w 0xe241604c0d80c6 0x157c4ee4c0f8376 0x25ce2bd89729823 0x304e33d856d0e21)))) (q (q (q (w 0xe9e35f83a70b4d 0xeac0848107139d 0x119423389d2820f 0x305617189ac88cf) (w 0x2c7a60bc37914b1 0x16342994b1f86c6 0x306e04a85029833 0x1c0a5eec51917b9)) (q (w 0x67c5224c1d8aaa 0x4a438a4a458572 0x12ca094c37d056e 0x1a143bb4c1f9302) (w 0x1d0c30786fe9843 0x4be09780a69847 0x30962bd83f90a01 0xada5a5c1891695))) (q (q (w 0xa1c1628369012a 0x82c1cb832e984f 0x30ae12e83a09853 0xcba616c48b0bb1) (w 0x52c1d54c2f8416 0x30ce03180509863 0x87614d821d0751 0x13a249cc9390361)) (q (w 0x1c1a61ac4d10a8a 0x13543724c378a8a 0x8e41d44c398526 0x5dc0b7829a8473) (w 0x8e612282389877 0x1c5261ec28d0dc9 0x18d208fc11d023e 0x1d6a61fc5330946))))))) (q (q (q (q (q (q (w 0x1b92620c5c70b92 0x182c0df4c43899e 0x31162a689d2837f 0x140a623c4a10e4d) (w 0x1c52624c4d70abe 0xdbc3144c4b8ae6 0x313e3b28014989b 0x1b4a628c66b0c6d)) (q (w 0x15cc2814c53897e 0x315e13086d698ab 0x19fc3894c59894e 0x315626b8c5498b7) (w 0x140262ec5490e0d 0xff462fc4d70abe 0x318e2b989d098c3 0x1bfa632c6a51811))) (q (q (w 0x14546114c678c22 0x31ae04880b498d3 0x2b52636c2f70581 0x122c2814c6f8e7e) (w 0x111c1e64c718a0a 0x1c2a1e6c96507fe 0x15a42d044478e56 0x15f41b7871698e7)) (q (w 0x2be62418af898eb 0x83a4f0c2cb13c1 0x1cec3854c77844a 0x31ee08880fa98f3) (w 0xa0a63ec2e916dd 0x11cc22d4283845a 0x320628880cc98ff 0x1c42641c5110105)))) (q (q (q (w 0x11ec1f54c858ae6 0x28961e18a24990f 0x20a644c2670c51 0x153c2d14c8b822e) (w 0xb1415a4c8d8296 0x2ffc29a4c8f850e 0x3246203800e97ff 0x324e26387470b85)) (q (w 0x22644418a0f10d5 0x47c11e891e992b 0xeaa64bc71312f2 0x14242dc4c998b3a) (w 0xd3c4964c9b898e 0x1c2c1a0897e993b 0x48c0828ac2993f 0x137a297c52f0a56))) (q (q (w 0x6c21a44dd89ba 0xc24185801a89bf 0x27ee11d89fa9587 0x18bc119893d0cc5) (w 0x140424684028c5f 0x1fda49ec5690e22 0x8d401747f78ec6 0xce419d802e9943)) (q (w 0xaa408b8ca08677 0x3296106863a9947 0x13f248ec91d1771 0x9f436a44fd8dc6) (w 0xdc3d481ae9773 0x10e45f2843a994f 0x32ae03f84f29953 0x14e2656c1cb03d1))))) (q (q (q (q (w 0x15344f74caf81f2 0x32ce26789ae9963 0x148259acb350969 0x15343814cb580e6) (w 0x32e635b83a8996f 0x262a65dc21f0751 0x262e17189ad00d2 0x252a65ec4590a65)) (q (w 0x123c35d4cbf86d6 0x123c5a044838906 0x330603482a29683 0x1fa63b187e90afd) (w 0x330e33e837b0e25 0x331632682670d79 0x139a644c2631911 0xeba1eec55507ba))) (q (q (w 0x33263828cc7843e 0x140a665c5570e0d 0x333e38a8ccd824e 0x33462a485470eb1) (w 0x26ba669c10b16b9 0x335e26b8cd58ae6 0x279a66cc2870539 0x4241d549e78a1a)) (q (w 0x3376329870a99b7 0x169a66fc563132d 0xfba670c46f08d2 0x2c0414ce3879e) (w 0x299e1438a6699cb 0xae2347c7f70d1d 0x8ec13547f7850e 0x2a92673c3ab075e)))) (q (q (q (w 0x1de2552c7770802 0x33a6183851100fe 0x18da4e1c35f1385 0x14442794ceb841a) (w 0x6660bf819899db 0xaa2677c74315d1 0x166c4d74307860e 0x15b44c34cf1882a)) (q (w 0x1a4164829c99e7 0x33de004808299eb 0x1ba67cc56913a1 0x124c21d4cfb851a) (w 0x5fc63b4493886e 0x606129818082ff 0x23aa129c21b16ad 0xbdc6074b578dce))) (q (q (w 0x300e2f88c02981f 0x2a824e4c5c51391 0x128c54c4aa18c02 0x74e16c81d29533) (w 0x2cf239ec70d0e79 0x1c340024b3d8532 0x11860e68460800b 0x1aae355803d0d59)) (q (w 0x1cf2356c2cf197d 0x1c3459e473d8532 0x160e68004967b 0xfa230c29908c1) (w 0x640f64c7784b6 0x33f600c81ee997f 0x10dc21c847707dd 0x82c3314cff8822)))))) (q (q (q (q (q (w 0x340e1aa85329a03 0x341624884710999 0x293c45985451185 0x341e354803e949f) (w 0x2dbe167835f16dd 0x20e2684c05701f5 0x16e2685c83b051e 0x1fd2686c4c70a2a)) (q (w 0x1c4429582490912 0x160401f4d0f8e2a 0x96624f82589a23 0x1b62689c1b903d5) (w 0x34562d7816114c2 0x3a68bc22304fd 0x12445b84d198132 0x347618987789a37))) (q (q (w 0x168268fc1e10035 0x70c01f4d21894e 0x349614786e49a47 0xe445034d27899e) (w 0x34ae30986dc9a53 0x2e8a28ec0190a39 0x19043b5823902ea 0xc8c190846f020a)) (q (w 0x1c1c3828bc5156a 0x58c2e04ba3851e 0x49609283269a5b 0x32fa697c7471771) (w 0x19fc4254cbf8c26 0x97409f803e9a63 0x34d609b85349a67 0x34d269bc5450e05)))) (q (q (q (w 0x44c0b24d35827e 0x342609a8d089a73 0x1d5c03080d900a1 0x3ac29a40518eb2) (w 0x3662288061805e 0x34ee00684550421 0x319e187874318cd 0x34f60d385f90bb9)) (q (w 0x1c2a69fc73915a9 0x9541074c9d993a 0xd7c16889f29a83 0x351639186349a87) (w 0x18ec31a8257041d 0x1c5e1b587169a8f 0x13cc27b850907d5 0xbc22685329a93))) (q (q (w 0x353649686369a97 0x23525d1c2d11745 0xae26a7c85f034e 0x22526a8cd3d0dc2) (w 0x257a6a9c90306d6 0x8c40cd4d5585b6 0x35660c8800e9aaf 0xba6adc6530c71)) (q (w 0x17dc4704d5d81e2 0x1cc6764d5f905a 0x18ec12b8a629ac3 0x1a5c01f4a638c6a) (w 0x1c4c4bc87f49ac7 0x359e39d8c9e9acb 0x18a26b4c729193d 0xccc017443f887e))))) (q (q (q (q (w 0x1b342de4d6b866a 0x35b62e28ad68d9b 0x2e8a104c209007d 0x6c2194ba386be) (w 0x35c634f803e9adf 0x15e448f8cd10e0d 0x2b445e2871512f2 0x2f14567870699a3)) (q (w 0x2f5e33d8bd6959f 0x1c1a567ccd1159e 0x325a5a1c2891686 0x151c2a48cbb0eb2) (w 0x1c1c38283ab0752 0x1f943854cd186ca 0xe6c04e81408fcb 0x89c109439b82b2))) (q (q (w 0x170c5a285b88427 0x20541748892968b 0xba416b88569ae7 0x201c16888029aeb) (w 0x4245c04d759aea 0x1c14383821f192e 0x24ea5c0c3a90756 0x24ee29a853301e2)) (q (w 0x25da64bc4cf0a09 0x1a1c610497788ce 0x3662c280d89843 0x2da6bbc50d09e5) (w 0x35c205bc2eb0026 0x2cbc1914d718d42 0x35e608a8164965f 0x1c9a6bdc4591a8d)))) (q (q (q (w 0x1dba6bec6990e62 0x8bc13f4d7f8f42 0x34ca6c0c6db0da6 0x93c36c4d338946) (w 0x36160a688de9b07 0x7926c3c4590c69 0x16ac2774d8984e2 0x1ed63da8ce69b17)) (q (w 0x1f9257ecafd1059 0xd5421a4ce78e52 0x2bbe1738aee9b1b 0x268a56ec0db15b9) (w 0x64468949a3898e 0x10d423883d49a27 0x298448e4d8f87c6 0x2e1427b4d919536))) (q (q (w 0x2ffc50185389b27 0x9f430381ec9b2b 0xe261c483be9b2f 0x1d1c5d34d9984e2) (w 0x69434185da974f 0xdc41b9891e9b37 0x34b63a38d2c9b3b 0x367e015802d06b1)) (q (w 0x15e09a8057014d 0x368631b86550675 0x368e01784511535 0x1d1c2798d390b75) (w 0x369664d8509098e 0x234a194c32917fd 0x1c544754da78a9a 0x36ae2b488d29b53))))))))) (q (q (q (q (q (q (q (q (w 0x36b638583370e9d 0x36a26d7c5e50305 0x23aa6d8c55d06ba 0x36c429940b98172) (w 0x22f465888da9b67 0x23826dac8ff11f2 0x60a6dbc8e30b8a 0xff44544db98392)) (q (w 0x15a446c4dbb91de 0x15a446a4dbd9206 0x24242b488dc9b7f 0x370e05c88e49b83) (w 0x371613f874d0db1 0x23826e3c72f0b71 0x1c4c6e4c8e30cfe 0x37362ae8da89b97))) (q (q (w 0x238445183fd1391 0x3ec29c4dcf91c6 0x341f7802b1ba3 0xca401d83550012) (w 0x369e6d388b49ba7 0x20aa6eac4cf10e5 0x171445b4d4f9a9e 0x133c45d4dd79172)) (q (w 0x376e2e285da9bb3 0xede2dc83b70b75 0x37760c186ef0391 0x21244258c03107d) (w 0x377e1448322907f 0x2ffa6f0c42509e5 0x241f5802b01f6 0x378e01d8329001a)))) (q (q (q (w 0x21e26f2c10f01f5 0x37942794de7975e 0x109401d800917fe 0xca61948dd31bc6) (w 0x14da6e8c0091ba1 0x37446e9c13f026e 0x378e3a386d89ba3 0xfbc1aa802b1ba1)) (q (w 0x95431b4dd1801a 0x19d46df425584ba 0x37a638a87131b7a 0x4fc01f83971b61) (w 0xca41aa8deb8a66 0x81c0c14dd19ba2 0x37be6f083ea9bdb 0x365407d8de50056))) (q (q (w 0xe46e8800d0012 0x2a0c4744dd184aa 0x37ce134888e9be3 0x23ec47989951201) (w 0x374401f4df5915a 0x37aa6e8c3291a6a 0x37466e883291406 0x183c36c847707d5)) (q (w 0xfc12a8dd09bd7 0xfb2194c3291a6a 0xd5a6e8c41d079e 0xfc26fbc02b005a) (w 0x1c121f8c42108ee 0x36d44824df99506 0x37ee2678ae49b6b 0xd546d94dfd851e))))) (q (q (q (q (w 0x36ce1aa85330e4a 0xfa6f2c0551bc9 0x243c48b4dff9252 0x21a41628896921f) (w 0x3e4007490f921e 0x37ba700c539122f 0x3794299847307a2 0x37be6d98d95026e)) (q (w 0x380e21084770991 0x2382702cdf707d5 0x239445188e31806 0x37be3928dee9c0f) (w 0x14ca704cdcf11d5 0x1b62705c03d1406 0x13ca706c5a90b56 0x3a707cd951bca))) (q (q (w 0x384e2798e1180f2 0xe7c705cdcd1c15 0x38566f78d3506ba 0x181470bcbbb0a65) (w 0x37341ae88eb1b96 0x218270ccdef06ba 0x3a70dc8470596 0xb2c429405380a6)) (q (w 0x34c44244e1d90da 0x387e1778de69a63 0x183470f87f3175d 0x14cc1e88bbb001e) (w 0x37a44754e1f90f2 0xeda70fc35d1c3e 0xede2998a030922 0x387c1db84251c2d)))) (q (q (q (w 0x382c1d143b79b62 0x37bc70a8e19076e 0x36cc69a832906ba 0x36c61e8800e876f) (w 0xd746e683971bfd 0x3e46d885331a6a 0xede1db83291b2a 0x36ce4498c5b1121)) (q (w 0x221c4488c031129 0x23f432089029b9b 0x21ec33a887e9bdf 0x24246f787049bff) (w 0x37f44244e0b8e2a 0x20ec41c884b1082 0x23cc57688349c2b 0x32ba576c8fb10d6))) (q (q (w 0x14ca24dc03f0936 0x18d26d8c94d1b62 0x2a642994e1984ba 0xd546e98e19007e) (w 0x218416b88109ba7 0x214c144829c9c33 0x9541db4e1f910a 0x2eec6f28de09c43)) (q (w 0x18d2711c5330a6a 0x37946f0891d923a 0x388c01f8bff0946 0xca41db8dd31a6a) (w 0x115c01f4bff9c42 0x34cc31a4dd38a66 0xedc1aa85331a67 0x389e4a6800e9c4b)))))) (q (q (q (q (q (w 0x2ffc1db8329197a 0x2e645dd8d329c53 0x388424d83b70652 0x389469a8bff1c52) (w 0xede38188e88653 0x23a25ccc9d31169 0x37c41db4bff8e0a 0x34ce3a18b90876f)) (q (w 0x360a69ac059001d 0x2e2441a425d84ba 0x2e26441886b11e6 0x360e09d81371a69) (w 0x3a710c2f30551 0x300c4804e258306 0x38a647d88ad11e6 0x201241fc83f1099))) (q (q (w 0xbc41544e2b8122 0x219432088669c5b 0x162c3538a689c5f 0x38c662d8dbe94d3) (w 0xfa719c61307d5 0x16042524e35894a 0x23bc33f88f69c6f 0x19d433788ec9c73)) (q (w 0xd7c4474e399c72 0x38f643c88611c77 0x9cc71fc71d0db1 0x3064299803f0d42) (w 0xfac30e84771252 0x274a720c6ed1776 0x23a4721c8b51b4e 0xd5429985831c8b)))) (q (q (q (w 0x392601d8a029c8f 0x2e22725c5331c46 0x21ac44c82d506be 0x2e264418905106a) (w 0x390a726ce4b1a05 0x16347078b8907ae 0x371a707c6ed1c9a 0x9d436c4dc78b06)) (q (w 0x39344a386a11c87 0x1bbc3098e0f0e62 0x390421284211b8e 0xf5c7224e0f9396) (w 0x21f41b288929c83 0x14cc7248da49c9f 0x2aec43c4da59956 0x109421085b89577))) (q (q (w 0x1fcc09780d09c93 0xdd443c412f81aa 0x23ac6d48e5190c2 0x39566e487109ca7) (w 0x187272bcabb0e29 0x395272cce530de2 0x15744758e590c0e 0x396e72a88ea9cb3)) (q (w 0x39643028e5d8aba 0x23aa707ce4d1c1e 0x397e3358e598e22 0x398634e82751bc5) (w 0xb02731c275007d 0x18741788e2d03b2 0x2a3447541d98de2 0x1c544d58aba9ccb))))) (q (q (q (q (w 0x39a609c8de49ccf 0x342a735cd9509e6 0x1a4c48e4a099412 0x7fc01f491d9c1e) (w 0x39b603b800e9a17 0x154737cb23001d 0x345a738c5351216 0x39c438e86d90496)) (q (w 0x18dc228835509e6 0x109470786930c6a 0x345e48e86130842 0x1c9c36c858d1cc5) (w 0x24742108d170e62 0x383c34983291256 0x345e0048d46923b 0x14cc547c539151e))) (q (q (w 0xfbc1aa802b005a 0x187434886349ce7 0x39a429c4e759776 0x39bc0174e778a66) (w 0x39ee04080791cf3 0x342c736ce6d005d 0xfa46b186370412 0x39cc2798e7708ae)) (q (w 0x342e7078e75084a 0x39c42c28e7b1bcd 0x39ee4fb88ea9ac7 0x39f644d89c71119) (w 0x39ee73e8e7b10f1 0x161473d4e7d9c92 0x358c33586c51cfa 0x39cc1f484f31a16)))) (q (q (q (w 0x24747078e75084a 0x3ac07a8e789ac7 0x11cc5478e169cf7 0x38cc309802b005a) (w 0x358e7078d631cfb 0x18da73fc13d00b1 0x39f46854e818412 0x56c6494d0b9c1e)) (q (w 0x39f449b8de69cfb 0x11445dd8e33084a 0x24747078d0b172e 0xdac42a491d9ac6) (w 0x1bb430c4d0b90de 0x13cc2c68de49ac7 0x358a707ce4b1b2a 0x16146884d63923a))) (q (q (w 0x15743788e529a23 0x38ce30c83550a66 0x392a729c49d1405 0x358c7198e6b9cd6) (w 0x358e48e861f084a 0x38ce1db8da711d1 0x3a0e1aa85330b06 0x1094742c6ed0c2d)) (q (w 0x2362707ce831c1e 0x23a41db854d0172 0xb0205cc55d116a 0x6ec3a58b4505fa) (w 0x160401f86f3181e 0x14e45cb8d090172 0xac212860d0a66 0xfbc1f683f106aa))))))) (q (q (q (q (q (q (w 0x394470540b99c1e 0x109430b86f111d6 0x2e47258e6b0aba 0x24741948d631c1e) (w 0xede1eb8e468173 0x351a607cdf117fd 0xb431d8b970412 0x358e53683ef06aa)) (q (w 0x1e404085e31cf1 0xfa43768de709e6 0x187c30c84251ac6 0xfa705c0b9123a) (w 0x18d429c86a50272 0x18345368bbb1c2e 0x23945d1888e9c1f 0x23a4723c87910c2))) (q (q (w 0xefc728c8e71c97 0x1c6c0c181dd03b6 0x18cc007818f0dde 0x39c44858055025a) (w 0xfa419484f31c46 0x247430b84251a06 0x14d42998e0b1c1e 0x7fc31b41db8172)) (q (w 0xe43584e6b8d52 0x13cc7118e711d07 0x5a2743c53308ae 0x320664080d1061a) (w 0x3a1a744c18f0305 0x185c68183e9084a 0x2e47058e0f03b6 0xb454741db923a)))) (q (q (q (w 0x2a3e1f783550056 0xbc01f86a91cdd 0x340e27980790102 0x1aa4745ce81001d) (w 0xa72746c077007e 0x219c4268e8f8596 0x218474788469d23 0x6ec749ca091d1f)) (q (w 0x1aa413681ff04be 0x60a74ac329007e 0x3a540174e97836a 0x340c279805b1d1a) (w 0x76c2c68a8f07d2 0x109420e842114d2 0x2e47058e0f0c2e 0x39ac01f441d923a))) (q (q (w 0x239a547c02f14d3 0x3a5c007441d883a 0x2a2c4314d0383fe 0x2a2c43f4e8d90f6) (w 0x3a56746867510ce 0x10742c98a710b29 0x2e47058e0f03b6 0x2c0443c4e97923a)) (q (w 0x31b472b88ea9d33 0x2c8c31b81810de6 0x83c31b4c6d8aba 0x1ac46368b470072) (w 0x3a5c01d8039027a 0x382c70781db083a 0x76e05c891d0652 0xd542dd812d1c45))))) (q (q (q (q (w 0x14cc29a84250842 0x2182107c5831c2e 0x31b643c841d924e 0xb8c4014e0b91d6) (w 0x388c1aa4e978596 0x39b42794e9b8a66 0x1a94740863703fe 0x10941f48e9d807e)) (q (w 0x24746b18e0f0c3e 0x2e40ed8e9b0b02 0x18d412b863a9c1f 0x18dc0ff8e6c84af) (w 0x397c12b84511d02 0x95c1aa803f09e6 0x383c30b8425007e 0x83c74d855d0b02))) (q (q (w 0x2e648e80b903b6 0x14d4212842117b1 0x76c05c85851c2e 0x76e2a688d48173) (w 0x1bc44758a9310f1 0x39342ae891d0dda 0x383e38e870a9527 0x1c4272fcc011031)) (q (w 0x383c6e14e9b9c72 0x39342ae891d1526 0xc6c3f64a938172 0x388c37685949d3f) (w 0x358e5498a6d1ac6 0x2222750c28f10c1 0x1c743a74ea386be 0xfa43858e230692)))) (q (q (q (w 0x24746b186171ce6 0x3ea6b1ca930172 0xac01685391a2e 0x345e54983ef06aa) (w 0x39dc22885811d39 0x388c38585ab09e6 0x2e468b8a931ac6 0xb0c3888e1e9ce7)) (q (w 0x35343358c7703ca 0x8c41138e730c32 0xbc5f88429045a 0x39dc08b84511776) (w 0x15742c084f300b6 0x345c3858e230b56 0x24745498d63041e 0x24c5f9420f8172))) (q (q (w 0x163438d8e709527 0x1c2c01d8a0308a2 0xd545dd842509e6 0x345e05c820f172e) (w 0x1d3c2c28bd90a69 0x1094210870b1a2e 0x280c2288bbb0692 0x2474107803b172e)) (q (w 0x37cc41640b98172 0x2476751885a841f 0x2f6644a835f10cd 0x280c729858b0e4d) (w 0x225c3e088689a2f 0x20ce440883311e2 0x218a547cb8b151d 0x218a5dac859176a)))))) (q (q (q (q (q (w 0x24826b1c859135e 0xc941b8837303ee 0xff469e4df38646 0x39c618b80ca9c3f) (w 0x216442f84b11769 0x39ce3498726976b 0x219c431899510c9 0x39ac0174e9d90b2)) (q (w 0x39ea751c03f01de 0x14d42398a030d26 0x30662c6803b1832 0xc94191824103f5) (w 0x1afc10f86ba9d4b 0xd7c147831e843f 0x3a9e43b888d10be 0x392754c9d71025))) (q (q (w 0x280a755c3210246 0x3ab629a85390b16 0x1b9455585cb1be5 0x18dc63b8e249557) (w 0x115c2c085329be7 0x3abe2c985329c4b 0xd62758cb8316b9 0x2c9c44a4359845a)) (q (w 0x3ace2b48876964f 0x115c61f4eb586ca 0x3ade03e84f2987f 0x1b1475cc6c70b7d) (w 0x161429a8e7b025a 0x3a5674a87109d77 0x14da75ec4cf1181 0xdac4374ebf826a)))) (q (q (q (w 0x3afe09e8ebe9d83 0x3b0e43d83651121 0x220c43b854d10e5 0x2cc659888849d8b) (w 0x3b1e43f8b3d1099 0x1c54727867f1d85 0x235c62288b89d93 0x4241d74c4591f6)) (q (w 0x3b362868caa9d97 0x3b3e4388365110d 0x1c42368c6d1077d 0x33c2593cb01164e) (w 0x230475e89d307fa 0x3b464e988be99e3 0x23620edc1db11e5 0x218a769c9010a9a))) (q (q (w 0x218276ac89106be 0x3b5e416888f0f82 0x27a276cc6e70171 0x252a4f4c257187e) (w 0xec6f24edb85a6 0x39dc6ca8a031dbb 0x212458288389dbf 0x2bb2582cb3d109a)) (q (w 0x23ac4f48df10e0a 0x3b642f683550dd6 0xfb430486150c1e 0x2c1443c4aed8172) (w 0x2d12582c6eb11d6 0x32ac2108ee18dee 0x2bb428584f30102 0x2bb41f489370172))))) (q (q (q (q (w 0x2e476c8615160a 0x3b8e5dd8e76960b 0x2bb428584f3160a 0x183c7714b058172) (w 0x2bb428584f3160a 0x2cf44234b058172 0x2c143048ee29dcb 0x2e4576850b09e6)) (q (w 0x3c2c98b22960b 0x1e45828ed91d0e 0x10942798081005e 0x13cc76f8aed07d2) (w 0x2c146f3842515da 0x2c1605c86151db2 0x1bec743ce7709e5 0x2bb45828ed99776))) (q (q (w 0xa3c76d4b058172 0x2c143078ed89db7 0x282576c0b915da 0x1ba45764b059d7e) (w 0x1bdc3854aed8172 0x21a205ccaed0172 0x95c3584aed9d3a 0x1a4c6d14ed98c6a)) (q (w 0x37b66f6803e9dc7 0x23f46f7866d13a9 0x23d448188371136 0x95c01f4def9212) (w 0x25b64b688b49dcf 0xfa774c5830a65 0x14da775cded036a 0x3baa776c0f70b0a)))) (q (q (q (w 0x32940c886ab1c6e 0x32bc30c8ee9001e 0xd547768dd107e2 0x2fcc4e44eeb8172) (w 0x310c2be80451b36 0x25b46e4816d0e22 0x20b4475800f11c6 0x17b46db88e1116a)) (q (w 0xfc45318dc7195e 0x3bb477583ed0c26 0x3bae1eb80b906aa 0x3bbe0078ca51c65) (w 0xf5c19e8eeb1c89 0x93436c4eeb8172 0x3bc601f8ded153e 0x97a779cc65007d))) (q (q (w 0x70c1038ef58bc6 0x39242c0800f007e 0x183430282850e96 0x32bc77683b70662) (w 0x2e419e832906aa 0xfb477583ef005a 0x32de65b88d28387 0x3bac30281c31ddd)) (q (w 0x2e41aa8caf067a 0x67c2ed41c387da 0xa1471c88e104be 0xfc10383311bde) (w 0x32946db86ab1c6e 0xcf43738eed001e 0x153445c4285995e 0x18241428eee8d57)))))))) (q (q (q (q (q (q (q (w 0xb40e1860f0c2a 0xfbc1f683f11ba2 0xd54657833d0bda 0xfb20e1c0b90652) (w 0xcea0e1c1c3084a 0xfc630b828587d2 0x6d413982a503c9 0x37b2304c191007e)) (q (w 0x374600781910372 0x396a05bc091016d 0xfc43048ca51252 0xfa400e861d172e) (w 0xcec23985330aba 0x2e40e18cab09e6 0x70c2798079001e 0x18261b5888e87e3))) (q (q (w 0x6440dc832b0305 0x2eec29c800f0c3e 0x2e41f88079050a 0x20b26f7c1c309e6) (w 0x218440888a3016e 0x37bc30386f111ce 0x32ac02d83f1050a 0x2de05c81c309e6)) (q (w 0x2c140ec8ee90de5 0x13b47668bbb195e 0x70c05c80b7084a 0x374430f43f18652) (w 0x37be30488609ba3 0xfc7308da99b52 0x23ac2c185810aba 0x7641f885831ba2)))) (q (q (q (w 0xca47668b050b02 0x11dc5dd8b97195e 0x2e42768e1707d6 0x7660e180b7084a) (w 0x356430e83070a41 0x371430f43f18c3a 0x2c140c88306960b 0x178c2ca803d0662)) (q (w 0x2e5c19e86ed0a42 0x11dc0ec83f1001e 0xfac70b8caf005a 0x2dc21284ed1776) (w 0x3b8205bc0b90386 0xa141f584770662 0x13cc0408ecd0172 0x7660e180b70a16))) (q (q (w 0x1bdc6f5833104fd 0xdac6e543078c22 0xc1a1f8c861111e 0x2e5c2ca803d0946) (w 0x329470383eb005a 0xa1470b8bbb0dce 0x2dc05c81c303b2 0x70c2798079001e)) (q (w 0x2dc37d80b70dd2 0x70e106832e816f 0x218a0ecced31175 0x29d2183c89106d6) (w 0x354c4334a758e8e 0x354e1438860960b 0x20726acc5db11c1 0x23d4457886d17ee))))) (q (q (q (q (w 0x37461f888ea9b8b 0x37b26f5c2010305 0x36b47224d239a46 0x1bb40078d230b02) (w 0x32bc5cb8533033a 0xfb41aa802d0c1a 0x2e405b83d707de 0x8c42f28dea9da7)) (q (w 0x3c430f83e9005e 0x77c77a4ee19b2a 0x160401f8d23040e 0x36b460741df8372) (w 0x3b843068e1703be 0x3dc07c86ed001e 0x2e41948ed31b2a 0x3c1958dae83bf))) (q (q (w 0x3654657802d033a 0x18143038bbb07d6 0x77e05c80b703be 0x814017811709e5) (w 0x380431b847306aa 0x2e430f84250bc6 0x2eec7004daf83be 0x36be05c8daf0c1a)) (q (w 0x39d630286071ce9 0x83401f80f7065d 0x29b46328e751b5e 0x77e05c832903be) (w 0x14cc29a84731ab9 0x80401e8ddc94db 0x35762998a6d1406 0x160c38e8e031de1)))) (q (q (q (w 0x2e460c8d5d0b16 0x36c45888e009833 0xcfc6074d5d8172 0x262c4084daf94da) (w 0x397c434498b916a 0x211c066898b117a 0x21c377898b80ae 0xcdc017816907d2)) (q (w 0x15742c18c0f067e 0x185c21284291b5e 0x240ef80b707ae 0x3ab407880f71aba) (w 0x8c460c44298172 0x390a60cc0b914da 0x38fa6d7c6a10e62 0x1a846d7835b04de))) (q (q (w 0x272c75680f1128e 0x2dc30e84211832 0x10a405c8d5d03be 0x6d4139825e8843) (w 0x24a401f86a1040e 0x10a421086131776 0x2e41948ead01ee 0x1c3c6ac44219aba)) (q (w 0x10a66db88eb1b96 0x3954214819f1bd5 0x17b4536823111d6 0x77c21080b91aba) (w 0x10a40ef8e5c8853 0x6d412f41df8842 0x25341188df28843 0x24ec22b820501ee)))))) (q (q (q (q (q (w 0x2e4214c5330a6a 0x30a424d4c1983be 0x18ea6acc58d01f2 0x372e29c8d5d8656) (w 0x45c0078e7f0935 0xcbc102820b005e 0x126e6e585310386 0x70a6f5c4731c01)) (q (w 0x126a6f9cca50a62 0xca460c8dcb08e6 0x2f820efc1df0172 0x1094279849b822e) (w 0x14c41aa8bbb1ad6 0xca405c80b708e6 0xca405c8df31c02 0xcfc6f5802e816f))) (q (q (w 0xca46f980b70682 0x2de05c84290172 0x10962ae86031cb5 0x77a214c6eb1b71) (w 0x15746e180b7084a 0x10960ef80b70dd2 0x306643089df1059 0x10960ef86e70849)) (q (w 0xf470b86150851 0x280c19586e90462 0x14cc29a8db114da 0x77c05c80b7084a) (w 0x2e5c61f8ee6816f 0x224c4cb88648173 0x3972212c67f03bf 0x10a605b83d10172)))) (q (q (q (w 0x30fe24a84a30db1 0x39126dccda70e0d 0x30fc116802f07ce 0x97a61fc3d70b02) (w 0xcac017822d0bca 0xca461f803f0d3a 0xf445cb853901e2 0xd6a2f2c429016e)) (q (w 0x179401684771c86 0x3c461f803f0d3a 0x2dc1e88539172e 0xb5441245e58852) (w 0x245648a869d85a2 0x1bc461fcda911d5 0x157421485e50662 0x179660088068853))) (q (q (w 0x223c6d4c99710c1 0x97c0e28c3e9b97 0x7163a68581007e 0xcac5cb855d1ad6) (w 0x391261fc3d10a72 0xb41f3835b0e8e 0x1b1407883d7187e 0x30fe1e885390d9e)) (q (w 0xcac61f83310389 0x10a436286cf1cba 0x2e5c29c855d0652 0x71605b83d10172) (w 0x10a645d81d913a5 0x1c540ef89d11609 0x30fe6f887048d9f 0xf4405c81c5181d))))) (q (q (q (q (w 0x9b471f41c5816e 0xf941f3861d005e 0x9b61eb8e450d42 0x9b26f5c0910fed) (w 0x162c01f8e030dda 0x3c40e28583172e 0x9b605b83d10a72 0x9b41db83e51d09)) (q (w 0x25040e2c0b7038a 0x2dc1e8853901e2 0x23d467888de84db 0xede2c08dcf115e) (w 0xf9c1db8d670b29 0xf5c2f6826d07c6 0xf440e280b9172e 0xf9c4a043b7816e))) (q (q (w 0x37ce3788dca99e3 0xedc19b88eb0aba 0x78c4c543b7838a 0x16ac2d885e304be) (w 0x6f419e870b0de2 0xfc2ae86170c3e 0x2c0438b970b02 0xcac1eb8cf1067a)) (q (w 0x14e407883e3076e 0xca405b83d104da 0x7141db8dad038a 0x185c1f18940810f) (w 0x71404386ed1ad2 0x2dc1e8853901e2 0x7167648710810f 0x2e5c29c800b18f5)))) (q (q (q (w 0x21e05b808707a2 0x16ea136ce3b10f1 0x21c29943298d9a 0x1c42043c0b707a2) (w 0x1b9c72e43b7884a 0x180c05b83d10172 0x1ba46e14425810e 0x1ba46e845e38aba)) (q (w 0x1b36373861f8dd6 0x21c37384250bc5 0x21e05b83d10172 0x235a212c66f11c9) (w 0x153442d45e38d56 0x3734449466f90be 0xca628583288d57 0x22fa4a0c5131955))) (q (q (w 0x262e441886b1a4e 0x2dc1e880870a65 0x10a44f78c44810f 0x24440a40b79da2) (w 0x27be25f8e368853 0x376c2ef83fd114d 0x209c0d3885a988b 0x36b600f8e70904f)) (q (w 0x1c9a54aca951661 0x3dc29d4dcd8d42 0x8c41ad4ddb807e 0x380e5c088fa9c03) (w 0x380c62d8b8111e5 0x2e440174db39b66 0x36ce55f8db29c07 0x3a71dc453007d))))))) (q (q (q (q (q (q (w 0x1fc290445388a6 0x24ba71fc4ef09ee 0x1a5431a492f8c92 0x1a5c6044e4388ae) (w 0x391626789f09813 0x396e2df842b0b79 0x320e27b8c8309dd 0xba72ec43d0a65)) (q (w 0x14d429980f1089a 0x39c672e86269cbf 0x115c31b825b0d61 0x39d6652820d0306) (w 0x39fe197825f12a9 0x24a2742c69f0db1 0x9d412f445388a6 0x153445049298d42))) (q (q (w 0x3c41ad4ec9913a 0x3b2676488ac9da3 0xc1a769ce390e25 0x1c543888b050cea) (w 0x208c16a88549dc3 0x106423284b69dcf 0x6945d64417882e 0x2eb61448320896f)) (q (w 0x3142774c5c9194d 0x3146190871303e2 0x105e3b187dd082d 0x216a3eec08109ed) (w 0x14d2775c8410596 0x27d45194eef976e 0x18fc62849f587fa 0x171c2ec4ef18e0a)))) (q (q (q (w 0x3bde04d800e9deb 0x1daa48cc5111231 0x14d277cc5570aaa 0x249c4334efb8b0a) (w 0x2bbc42b4efd90fe 0x13da577c8671042 0xba43ff4eff80f2 0x11340074f0185ce)) (q (w 0x211c1468bf29e07 0x4ac27d86e502ee 0x26f44e48711048a 0xa8a782c8e10cfe) (w 0x36dc78244e589ca 0x36ce2f688e31b66 0x3062782cdab0e21 0x3c1e4708db70cfe))) (q (q (w 0x26f44e483ff15e5 0x1c4414689750afa 0x211c45a8c43099e 0x1ef2784c67f105a) (w 0x316c245812b08c2 0x211c38889c91b36 0xaac6db867f105a 0x17b447188e11e0e)) (q (w 0x3c226d9cdb3074a 0x8fc3164f079b6e 0x13dc2888b8c8c5b 0x1b240438f0989de) (w 0x15747838b130a6a 0x36cc30e85ed0e22 0x4340b24db38cfe 0x36cc4704f07825a))))) (q (q (q (q (w 0x2bcc2698c3c9b67 0x1c4c245812b160e 0x68c2ec85db0e22 0x30f66d988e295e7) (w 0x25b46d9c55507bd 0x23a40018045139e 0x134c3728bf3116a 0x316c583812b0f8a)) (q (w 0x1c444e48d9b0346 0x3c2e45a867f1b6e 0x1d1c4d1c1631345 0x3c2e2098f0a9e1b) (w 0x36ac2848da509dd 0x17b478587110aba 0x20b433f8c3d0c3a 0x316c19e8aba9b4b))) (q (q (w 0x30f46d289ab1e17 0x369639d87e4987b 0x1d6261ecc3d11c1 0x3c3e2be891f1996) (w 0xdfa626cccb1899 0xdc5f987bf052a 0x49c0258501055e 0x3c465908c43099e)) (q (w 0x13ba112c2250331 0x30f44714f138a12 0x6941ff8af2987b 0x2bce38785db0bb2) (w 0x3c3c011855507b5 0x139438340238afa 0x1d6c0128189079a 0xa2c14687d70046)))) (q (q (q (w 0x133c621877b0ec6 0x1c4c4bc868b0afa 0xb84310852315e6 0x30343ad4023916a) (w 0x171c370812b0ef6 0x5846d143cd8b92 0xe0433182051cb6 0x19ac43c88610e8e)) (q (w 0x1c4c7788949111e 0x30ca272c2e11702 0x39e3c8875301ce 0x1dac00b85550ea9) (w 0x62427f80e70eca 0x8ec25b85df039e 0x4ac59f83cd034a 0x148c272870f08c2))) (q (q (w 0x1b7c170855d0826 0x332c2e485c70dc2 0x211c0118db90bda 0x8e47488b50bda) (w 0x1144e78db309d5 0x134c5f983ff0dca 0x17640d28b070f8a 0x1c3c09581a30bb6)) (q (w 0x39e2368702808b 0x22d478785551732 0xf3613283a88477 0xbc272c45108f9) (w 0x396c724816114c2 0x8541e6888f0e8e 0x25e4263855d0476 0x22d402287130d16)))))) (q (q (q (q (q (w 0x34b2022c5ed0826 0xbac44788110a2e 0x1574263804505ce 0xb9c66440459b56) (w 0x54428b8d2d111e 0xf7c275805f1022 0x1d6c3cd8021004a 0x1dec3b8823b0f8e)) (q (w 0x166445a855d0826 0xcc4447405f898e 0x1c4c1bb836d10f2 0x2cfc02f43cd8d16) (w 0x17242e386df0afa 0x8c0228db9079a 0x1cec66e402391d2 0x8c02fcdab008b))) (q (q (w 0x30f430e88e1105a 0xf3666d87068047 0x3a3b2c65509c9 0x1f161028b231266) (w 0x15bc48f8a1f0eb1 0x21c3b247d78ada 0x1f6425a47658caa 0x2bce3bb89338b4a)) (q (w 0x331c151806902a1 0x211c2aa864f0312 0x1e6419d87050e0e 0xdbc48f87770f5a) (w 0x1a243458ccb0e2a 0xb9c580871110f2 0x174c2804b998c42 0x1c5434584cf1e22)))) (q (q (q (w 0x1d945cc8711130e 0x20b435a8599098e 0x187445a88e91b72 0x11f22e9c023187a) (w 0x194c5ccc4510986 0x336e24085d8981b 0x1c544d589431575 0x174c3298087181a)) (q (w 0x23840118c3d0c3a 0x174e039800e8047 0x1f164a687c51275 0x1f12606c2050c6d) (w 0x30f42ae87130cd6 0x130c1f4847c8f8b 0x1872696c65508a2 0x35aa6d9c0871e26))) (q (q (w 0x2046f04ef19a5a 0xcec43c4de18fba 0x234c696888f16e6 0x2464416881105d6) (w 0x8c6d980870c3a 0x18746968937187a 0x1f5a5b9cc3d0046 0xdb42ce8551198e)) (q (w 0x223c3e287050e0e 0x2ebc43c88d311d2 0x211c17080231b66 0x34b46b5882d16e6) (w 0x36cc5d788790c3a 0x16765b98c3d0046 0x74c15187d319f5 0x1544327818904ca))))) (q (q (q (q (w 0x1c14383877d0f5a 0x1a2c447836f123e 0x1c4477889870e2a 0xb8443c8a1f0b3a) (w 0x234c5b98847175e 0x187435a88e91b66 0x8c2708c3d0c42 0x379a0c4c82d11c2)) (q (w 0x6240228bf11286 0x187461e80231a5a 0x6266b588788047 0x99631f865317fd) (w 0xfa011cc3d0046 0x31322cec383070a 0x1f165c0877d86da 0x1f4e5568d87001d))) (q (q (w 0xfc5b9c0f70a69 0x8e01188e6987b 0x3dc22b8c09007d 0x31362ae85350a66) (w 0x313467dc6571275 0x37946a44c4d8aba 0xb429a8cbd1d76 0x332c2aa8b509b0f)) (q (w 0x361c45a87070e0a 0x36ac10a86210d6a 0x361e626855d11d2 0x36ce01f86971d01) (w 0x36ca6bdc00d1af5 0x3aee0078db39c86 0x114401780eb01de 0x35ec2ae85350a66)))) (q (q (q (w 0x14d2626cc4d1b0e 0x32dc6c3c5bf021a 0x13da65bc8e9116a 0x14cc0878ef19776) (w 0x1b2c5308cb70a6a 0x184c626863f0d92 0x8fa087c55d0046 0x5d40d78375177e)) (q (w 0x1e143cf87a70886 0x2c1c1fb812b0ef6 0x272462d82450916 0x228c47188e9137a) (w 0x43c6db88e11b92 0x184c0e685ed0a46 0x13143b2410f8046 0xdc08487b482eb))) (q (q (w 0x8fe383836f16ba 0x228c3b2ccb31169 0x8c309878591c2 0x2fac53047a7821e) (w 0x184c71f80871776 0x18e23dac7a70046 0x195422885390656 0x223416e823e937b)) (q (w 0x31360938a20847f 0x8fe11f8bc70eee 0x211a4dec9bd1ad5 0x2c4160829f05e2) (w 0x5bc04b8861015a 0x1d6c3c7819f129e 0x136c3b8877b0bba 0x49c20b86df0dc6)))))))))) (q (q (q (q (q (w 0x26bc5d8868b06ba 0x2245e68715130e 0x23842cc83fd1442 0x297c38240ad9146) (w 0x223c11f86e305ba 0x1ed442389bd135e 0x261c27081cd0a46 0x1c44345866b0956)) (q (w 0x2b4469871511c2 0x184c45186b50f4e 0x23a408785ed0046 0x1b8c09083248163) (w 0x1c1410d89af1442 0x21e45ba8ae10f26 0x1c544c384ab0162 0x23a405688d3143e))) (q (q (w 0x17b429188e11146 0x43c01186130d6a 0x298422c8bea815b 0x2c655687d3001e) (w 0x3952056c0ad11cd 0x2282056c0ad021e 0xb741d4410f8ad2 0x1e3e06b8dde847f)) (q (w 0x368a02fc05f0159 0xac01684e50d8e 0x399c32980871286 0x373a02fc05f015a) (w 0x17c01186130bda 0x17e00480848047 0x16e4096851702c9 0x35ba042c4c71cb6)))) (q (q (q (w 0x13da056c5ad02c6 0x25fc50081111b2a 0x12923d3ccdd0e16 0x1a5c68a46c38d86) (w 0x1b0c23e47b584ea 0x89c49f46c38892 0xc941b180e48fa7 0x144465549bd8642)) (q (w 0x12d42428cda94bf 0x154c2d287590fb6 0x12d64ec814d0aa2 0x18e636c8b710c71) (w 0xe0617b83810581 0x23aa570ca010e15 0x13042dc40238046 0x1c4c1b6823a96e3))) (q (q (w 0x133c4ba8cc50e22 0x23a44478675116a 0x238401185ed11ca 0x2f1e7248f1296eb) (w 0x157447089eb11c9 0x1d2c30b8b75178e 0x1544381474b8046 0xdb45e487d696eb)) (q (w 0x234c4748cc50e26 0x223c33a87110cea 0x17b43a588e511c2 0x8340c1474b8046) (w 0x2f261f48f12978f 0x1b941228177194d 0x6d46c44beb8e26 0x32de26089369957))))) (q (q (q (w 0x21e45688bc50475 0x2394474857b0662 0x336e5e48936998b 0x8c30b874b198a) (w 0x16ec25386be998b 0x15ec2ae823b13f6 0x4d46f24d15978a 0x34545e485351ad6)) (q (w 0x58c06a80d30aba 0x17b418685170032 0x307a06ac8e90cea 0x155435f87590fb6) (w 0x8ec665875513f6 0x4d65e2857b116a 0x21c11dc63f0e09 0x14d45c684f10eab))) (q (w 0x35440881350a12 0x17b42ae8cc5108e 0x239433a85990826 0x185c3a588e911c2) (w 0x19d438880230c32 0x35601188e511c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8855247873136459685929),(3,2804229396314603143186),(17,9372063014658829500635),(19,224855228514332),(27,222656339492894),(32,6308405267),(34,139104396075233),(40,65300049500795441116996557988826464278),(41,106663500767381),(43,12215083159),(47,954852741670437013),(48,999919527491109023),(66,5192893616061994209117947512979611),(67,129758010237125),(75,10256813081834014621720),(82,122607761555607),(86,4564094344950706227889576185495713),(88,72846562340426815230140562),(91,76171182126842490926104644),(92,129758144454858),(93,2693476858882863341588),(106,628949711434243427018815004799),(108,8670983144969795371167),(115,68725651382341),(121,873801142920011931),(128,1270046982970499095),(131,382841706615603229),(135,1008916276217372744),(143,8523096095),(144,1270064574820999191),(146,3505160629620660584479),(148,571987942693027871),(151,4381527892462799515929387417632904),(186,8892389117548641870029),(189,954873079078223943),(191,102266259726501),(192,102266125508775),(196,13691789370),(203,98967523492005),(204,94569476980901),(209,495453140527947811),(217,5963285945831437142467741565132808),(223,9187518980837935972488),(225,1058450378587398298),(226,8634112159975964926046),(233,292763116193030185),(236,9298240000219713241181),(237,9298194964216057405525),(239,8633941017688607113310),(260,1058459173606678686),(263,105564391481393),(265,128655344124075),(268,1342130966160039973),(270,2398355983549021437997),(271,508967238012370989),(274,11476992165),(276,130857655943341),(284,35737886384167),(285,1941629),(287,544971293200916528),(289,382841706011574297),(297,1342132618984276011),(298,129758144225455),(299,129758144315567),(300,1004412131129745566),(302,9445818463005819003055),(306,16175177963),(310,105565599031351),(321,131954281685166),(322,959377234770485429),(383,4899495958),(384,136901613240344),(387,8486367065098930667583),(404,75264524651116617264701600),(413,13691740341),(420,16980213953),(425,138551351525556),(426,14228742341),(428,1135009372759793820),(448,7121285486198861906070),(452,77378373727311667630825632),(461,77077323035165512447508633),(467,279807698175895011507852288063),(475,8633941017688607088734),(485,12027736557651680100423),(486,562985691710423069),(493,1866192156918382974767007470419986),(494,562996688169050185),(496,3099395315892465532956),(504,1053968769528283263),(506,252231819058339862),(523,2271887396154256138207128837144584),(526,100064081854523),(528,71938096822548198619160739),(530,131949919068267),(532,1053925882802397207),(543,264946674347497482404600463388),(545,817073675336435017756311044138),(547,140204713017569),(553,1148538315395580050),(560,76775939702581303783628841),(561,45084674809881),(563,5704917069),(577,508966138500866127),(585,8560262141533687939208),(589,76169411041232688092758165),(597,563003286044123209),(602,170159794762035864604036141728537571065881),(603,31435871623017108714364936),(617,216059739791394),(622,218259165700130),(623,70125372288515545213763736),(626,8707921669113823994052),(638,373837805493084198),(654,74961665934849711573115017),(662,423388948615307290),(663,1906771832616264286537480967405586),(671,436900847008981065),(685,9445746397715736567961),(711,139653010940122),(713,9372026984762097533151),(718,113262651236539),(743,1067458677286797468),(745,959373384130699413),(752,572015983460925478),(753,8634085149369223168093),(754,7084234323130579419191),(767,508942496181977135),(772,105561639608375),(783,139654688751808),(785,4685963945909642813490),(788,2878034374362090684444),(790,737845512822170671365331714087),(791,586854610503392973041473765539),(796,42540184515162581979670905412962877610),(816,138554573168874),(817,1071985916682657962),(823,8265096208206829166646),(838,508965588745117734),(839,38085258972482823352860702),(846,864783495552507959),(853,8855491124150650011712),(854,571992890495352857),(864,4169450606598088564777),(865,4888637661641823158758130237096132),(870,16712024256),(871,76775645036632211314434142),(872,633898146491870578942523408544),(907,572017632124346423),(926,1008898684031033397),(937,213859441066002),(938,128107803091069),(939,216058464321554),(940,216059135492124),(941,218257487577106),(942,220456510832658),(943,222655534088210),(944,220457182003228),(945,224855362748446),(946,116555145527369),(948,3252489),(949,213310356422684),(950,38388006958741292704972830),(951,217708402933788),(952,220457316237342),(953,222656205258780),(954,3186987),(955,213860246470686),(956,65289410679062857581273236),(957,217708537167902),(958,314474552046647362073450242092),(959,3219749),(960,3187039),(962,126458065911902),(963,3252501),(965,1541641414099589639752234892959762),(966,153387106943006),(967,85216312385589),(968,3186971),(969,3219739),(970,155585324793874),(974,3318049),(975,3219787),(976,3252517),(979,1153060609002791125),(981,3219805),(982,3219821),(986,633898146565729629324275212449),(990,23576414949485369715179550),(992,463906499706937385),(994,314474552046647362073450184748),(995,3252549),(996,213310087823369),(998,3187015),(999,3252551),(1001,130857655705756),(1003,38388006895684299442733100),(1006,117111143178397),(1007,1058466322244468931),(1010,140754468872373),(1011,508942495980642345),(1012,38084705520614419095470110),(1013,71032472549158379721228440),(1014,828761848514101396),(1017,959367887847751827),(1018,33854018603831621241389086),(1019,252231819259592726),(1020,9298240007917838893258),(1021,31435871780643096209276966),(1022,31435871780643096209276969),(1043,7822239234750920949799),(1049,74961887183174310477234296),(1055,8855491124150649913396),(1057,981883681323606068),(1128,139653010899039),(1157,112161730027669),(1158,136355549855849),(1159,9150449851756030926901),(1160,864791196093849657),(1161,8855473099851233566804),(1162,864791195288543289),(1163,986394983572717723),(1164,959377234703327385),(1165,65288746528717261354745992),(1166,7822284278442500808763),(1167,215509513912350),(1168,2877989338365145890834),(1169,31132717844420014532444178),(1170,986402131136774339),(1171,69826370822199),(1172,77077913200375331323986086),(1173,140203504918735),(1174,139104127639708),(1175,309517956997875109001481650194),(1176,210472778704296257388619669522),(1177,960675323987496034489292357664),(1178,14351949731601798414357),(1179,13691789493),(1180,30830043577578349324943378),(1181,1058467972921122988),(1182,98532140231007493773918274),(1183,130857655681180),(1184,136903493329049),(1185,16980213947),(1186,139104127639739),(1187,140202699612334),(1188,3800308533151081578537),(1189,279253966913945625),(1190,122060489056403),(1191,3800380596242677555223),(1192,1148531167496462494),(1193,140201558532283),(1194,986401580642582683),(1195,140754468577483),(1196,130306826412186),(1197,132507192058014),(1198,1071985917487964323),(1199,30789882552339),(1200,32439351549988),(1201,6912958543),(1202,468430992672702543),(1203,8389402715),(1204,69825498669118),(1205,118761551667395),(1206,14227636244),(1207,77380661380311126722076848),(1208,77380144655278989221634208),(1209,8523751503),(1210,8523497551),(1211,468421095658692678),(1212,8523472958),(1213,118761551667401),(1214,69826572509246),(1215,139104396091548),(1216,8523489359),(1217,69825498570784),(1218,8523620414),(1219,69825901346895),(1220,986392784549527699),(1221,9298113878537412771938),(1222,53332488708122),(1223,508960090515644448),(1224,77380144655278989020307616),(1225,495453140528414793),(1226,544997684500291657),(1227,69825297129527),(1228,69825498456119),(1229,69826370871351),(1230,69825498406967),(1231,53332488708128),(1232,72241877839983394625495176),(1233,77380144799411770624581785),(1234,68010047216050380687458440),(1235,77380661380308926490812592),(1236,2693463348083981230100),(1237,16980517057),(1238,382836758209249305),(1239,56631157735497),(1240,1153045213624926303),(1241,544971292999589924),(1242,46733808017433),(1243,252230719546564633),(1244,2398342472750273544217),(1245,213860581916690),(1246,698225385386238273650403016722),(1247,4169450606599229481008),(1248,4169459615997977436233),(1249,292766415130648598),(1250,68725986992148),(1251,8523726945),(1252,572015983528304710),(1253,140204713058540),(1254,16040058974),(1255,6174711828),(1256,69826572542046),(1257,6174711876),(1258,4169459615997977174057),(1259,51682549882905),(1260,436900847075991577),(1261,279805884750127966435708051464),(1262,508960090515800137),(1263,4058752127208773836841),(1264,66524144902180),(1265,495454789863006281),(1266,508965588745117766),(1267,68009936495060139323367560),(1268,76775645045663053291151562),(1269,69826572509278),(1270,51683153862681),(1271,72846562295390820097409222),(1272,56630352355350),(1273,31132717844423863964196914),(1274,4058752127207096180791),(1275,69826370871355),(1276,56631157809225),(1277,69826572066863),(1278,65288783480752204265234568),(1279,23576045938027306682605586),(1280,139104396091541),(1281,128656686538949),(1282,14698496157),(1283,1148531167630712990),(1284,102266796671027),(1285,864793395117564060),(1286,77380661380308926557708457),(1287,2398342472750273544230),(1288,292766415130648614),(1289,1067476271016558792),(1290,9371950397727291424942),(1291,83419239239165634297397269),(1292,53331817521184),(1293,8523333663),(1294,8523276319),(1295,8389402653),(1296,56631157661718),(1297,1153060606452269211),(1298,6308798531),(1299,131957302050973),(1300,864791192536858683),(1301,864791192536989755),(1302,69822948237338),(1303,855785096552431639),(1304,72846562326919315621159088),(1305,495453140528209942),(1306,119860995194963),(1307,557140121141952939102823506070),(1308,69826169856094),(1309,8302034751047589240992),(1310,495453140528062499),(1311,68726725288027),(1312,9187383865151929393302),(1313,60755311598650549368701076),(1314,4706090994732827617749172052443158),(1315,116560313409685),(1316,1153058407294771353),(1317,8523206504556082290853),(1318,9445818464106941358256),(1319,1008926177526521949),(1320,8389533803),(1321,6308978758),(1322,8523571270),(1323,418865555228213277),(1324,69825498431519),(1325,499930348655099951),(1326,97926828689898649003040776),(1327,117111478722713),(1328,132507057873052),(1329,1085497268340605086),(1330,132507192090782),(1331,34088551882777),(1332,9408902456310372868254),(1333,70125667467947571359850649),(1334,999919527021469868),(1335,9445818463007429746864),(1336,1071986469458632911),(1337,918833841128644764),(1338,614091105568215146606508966081),(1339,4706088540918339015584700628803736),(1340,65289410679062857581273238),(1341,1135019818925588636),(1342,76171182144862936817508547),(1343,1071986469458288813),(1344,123159933067357),(1345,131957099831405),(1346,136347026006057),(1347,65289853509024612403929224),(1348,65289853509026811628535944),(1349,69825297080375),(1350,864793395251372126),(1351,42373929596208669996758931103462703259),(1352,4169450608248899780682),(1353,31132459540458438559776791),(1354,9371810782839703068731),(1355,126458804101314),(1356,1058468521871622306),(1357,1085498367852232860),(1358,8892402629444485013660),(1359,131403384914083),(1360,4464440855001540362265),(1361,819747501359702073),(1362,117571836423681274919763993),(1363,72846562344929316084162736),(1364,292766415063498778),(1365,38883813559891170874579134662633013266),(1366,1071985916682657955),(1367,292766415130648624),(1368,8560293671679284551816),(1369,8781713157803979694253),(1370,279255616248537126),(1371,100064081723451),(1372,819754099503210553),(1373,105565599555647),(1374,1315105519970877477),(1375,864790095776915513),(1376,32039412254177979615526942),(1377,136901614280841),(1378,23576414872910430543740949),(1379,15034171487),(1380,22971951954095916701679640),(1381,140754468577477),(1382,2039862),(1383,572025879736836155),(1384,69826572148783),(1385,139104127639745),(1386,140754468823233),(1387,53881573171253),(1388,2089062),(1389,14630527071),(1390,27505866598602031528951835),(1391,31133492661720353645772818),(1392,140754468872341),(1393,2039910),(1394,58830784970802),(1395,571989592027619350),(1396,9445854489604351598745),(1397,508942496181952553),(1398,74962256307231159481712694),(1399,72542633546349554229035062),(1400,8301994184006326198322),(1401,2271870064389243246587864055808030),(1402,53882177216562),(1403,58829979541554),(1404,1765463286167887918),(1405,1787953244006555682),(1406,109962438058089),(1407,200665972703260),(1408,69825297129531),(1409,213860716535842),(1410,9372026958920352137279),(1411,1765463285496799278),(1412,544967994061987881),(1413,1769967986112372780),(1414,9445872513348911407290),(1415,9445872496855834173626),(1416,128657827389637),(1417,140754468716763),(1418,164382223220766),(1419,3837283095438514528281),(1420,31434764786843090300485657),(1421,382836758209249309),(1422,28714792440736857998065692),(1423,436884901942722591),(1424,6308929558),(1425,1071986469458256035),(1426,136897720999995),(1427,8855473088856519852091),(1428,69825498677327),(1429,50583239565331),(1430,92367097372725),(1431,999919517960724530),(1432,9371810782839703584831),(1433,113262651236535),(1434,33852911673072115048087580),(1435,69825498619926),(1436,8389402709),(1437,98531217803721369717325846),(1438,1080956278068961333),(1439,8523669583),(1440,7449755727),(1441,4686035994707587719221),(1442,77379554463061318086918296),(1443,130857723322541),(1444,6308454419),(1445,22972025781609006702493714),(1446,188186835424369474582719201298),(1447,2804103279580172009500),(1448,4132561623149539852316),(1449,71032657030107717078442184),(1450,16710942774),(1451,2039934),(1452,21104029974469335514477812982061695000),(1453,54429584105508),(1454,29017651170518961221894172),(1455,292764765326123033),(1456,382835108740407321),(1457,1765464386619039790),(1458,283757564930498568),(1459,23576414872910430543773720),(1460,1499238),(1461,69826572574774),(1462,14630756449),(1463,436884901942714393),(1464,9445746397715736666313),(1465,122060489056415),(1466,68726725288013),(1467,562984042241605677),(1468,37056611910404247012571990770710708360),(1469,14647097636781151240213),(1470,130857723322411),(1471,265743167897444377),(1472,572025876515373112),(1473,418867204697006109),(1474,81917374799922),(1475,972894621258915890),(1476,623996741687014832859635843196),(1477,986394981894955163),(1478,98966449619093),(1479,54432134479939),(1480,77380144857966262831554733),(1481,53332622811168),(1482,2576106208444534757723646439161880),(1483,14698496159),(1484,72846488553450521398681796),(1485,3579091738697908314141),(1486,4169459615448221458505),(1487,4685738737890257944601),(1488,508960090515644445),(1489,4612231016109069262903),(1490,810733705035440277),(1491,8892344072205176938656),(1492,6308929606),(1493,131956831412335),(1494,34088820318250),(1495,1144037462735388731),(1496,6308831299),(1497,4169459613798484254789),(1498,569520125296690692432769613878),(1499,959374484850303128),(1500,77380144857966264442167465),(1501,13624737989),(1502,118761551651016),(1503,8389484589),(1504,8388976677),(1505,4095645589514247020552),(1506,8389533741),(1507,1058448727910678691),(1508,123709353992393),(1509,213313645322337),(1510,495453140528382022),(1511,495453140528382025),(1512,29017208394613598349262876),(1513,4464621033074113126441),(1514,69826572542014),(1515,69826572410959),(1516,8855301946572114747451),(1517,69825901322319),(1518,75263934175139728844816520),(1519,104466155413658),(1520,76169411041232688092774554),(1521,9445818456959042003104),(1522,126457663250629),(1523,72846340934460285912662152),(1524,382851052867067929),(1525,2576138396094113125398742300942366),(1526,140754468511931),(1527,9445872513348911407301),(1528,16980213941),(1529,3800349060048760324114),(1530,75264524574546076341141640),(1531,463915846495297561),(1532,138554371817629),(1533,982955524685154573384702828578),(1534,1008928924963709084),(1535,2064492),(1536,51682751209497),(1537,62129588461641),(1538,4685981960860727042096),(1539,34155991619645370628620324),(1540,1085497268340482223),(1541,571987942693027887),(1542,1071986469458370733),(1543,16913400042),(1544,508960090381574217),(1545,69826572460111),(1546,544982287713189913),(1547,69825498406943),(1548,6715371508047794724962),(1549,51682549882911),(1550,68726725189709),(1552,1751970081485447198),(1553,9187564034978299257016),(1554,69824491937865),(1555,35737819324447),(1556,1148547110146531482),(1557,9372022455321329320094),(1558,4058752127208774164559),(1559,1058450378587496602),(1560,436884902144049181),(1561,25692699171557228115312659),(1562,68725584338964),(1563,8389353557),(1564,53881774465043),(1565,30789882667043),(1566,999919527625449646),(1567,138554573144189),(1568,218259971137554),(1569,6577365042),(1570,8633977006901663948838),(1571,9445881505703953752254),(1572,6510305302),(1573,8523571262),(1574,463922443565129759),(1575,213307940339721),(1576,8707921618526490026034),(1577,77380144857966264442429647),(1578,8523571222),(1579,8892402629997261094961),(1580,8892402629997260054577),(1581,69826169856062),(1582,8389353501),(1583,6510305350),(1584,56631359135817),(1585,69826572542043),(1586,1062978720179380399),(1587,1121528812863496361),(1588,9187564039926101582008),(1589,252231817850200084),(1590,102266796236910),(1591,139103993340097),(1592,5503574038),(1593,69825498677328),(1594,69826370871327),(1595,131405465313438),(1596,139104396083425),(1597,102265185853586),(1598,544988885588361241),(1599,981897982089142466),(1600,304928894237698004548296326711805285138568),(1601,7859218306689590853778),(1602,8523726939),(1603,130305551278274),(1604,34155032438498081972142108),(1605,98966248267922),(1606,436900846606229533),(1607,292768064330965030),(1608,1040442028197167250),(1609,8892344072204908503200),(1610,623979815102181679475158564902),(1611,5704826902),(1612,3579096243395906486328),(1613,9445818456959444754633),(1614,140754468823221),(1615,140754468872379),(1616,15906472092),(1617,1067465274222354596),(1618,1062978718233223331),(1619,23576045938032805247467550),(1620,70126184012814281074090120),(1621,58337459986447837324140680),(1622,4706088535477877643381044008992904),(1623,120410080764051),(1624,563012083009724501),(1625,56631157760073),(1626,74961665934850261261656211),(1627,1013424828613927093),(1628,4169464120144743088184),(1629,490928097672495149),(1630,129207516225731),(1631,72845197051658138817970329),(1632,382836758209134617),(1633,69826572116015),(1635,490928097269751840),(1636,562985691307679776),(1637,8389304349),(1638,51682549948447),(1639,69825297268767),(1640,4686035994707789045816),(1641,29017651170518961221894165),(1642,572013783632461897),(1643,69825901322313),(1644,30790016999444),(1645,1013427027637182645),(1646,140754468872427),(1647,572010485097439287),(1648,59929893904416),(1649,116561924382917),(1650,878300893853974677),(1651,140204713058485),(1652,7859218298442515480729),(1653,1071986469458370723),(1654,117111478493332),(1655,9187564043775398912153),(1656,9335011876332646129820),(1657,69825901371471),(1658,382836208453435417),(1659,810737553594581141),(1660,69826572542049),(1661,8892398125847206912187),(1662,70125113957525223174865049),(1663,574473699432992604957456220296),(1664,1071985916682657967),(1665,71031550027285117208395922),(1666,131956429430987),(1667,1148549312391266462),(1668,102265051635863),(1669,7084387493899240202298),(1670,9445854494552758141129),(1671,2576143350272859847990536810676254),(1672,123710025195694),(1673,70126220762172394527023240),(1675,77380661348776582005170366),(1676,873787398823288983),(1677,123159329726664),(1678,75263602169766953224446100),(1679,101716705083529),(1680,114905475432540),(1681,8523323606392395554974),(1682,53881573171255),(1683,53881774497847),(1684,140201558548671),(1685,77380144848943669944123561),(1686,8892389109851255054537),(1687,72846562344937564031951017),(1688,8634112153374935605300),(1689,75264524673640661775818925),(1690,873787398487720084),(1691,68726725238869),(1692,864779649745617045),(1693,7637866384454172639403),(1694,3800470672084522426409),(1695,139104932946113),(1696,860289794953273506),(1697,299612622224906452039021027378),(1698,1148547663123792063),(1699,8707921659766498492578),(1700,1013427027838517396),(1701,999919526887129244),(1702,1139541563380416668),(1703,8486511180289757937703),(1704,255037713571792705749449490454),(1705,12214247475),(1706,35737684877331),(1707,12080947362),(1708,9408897946114548261011),(1709,9335137999664885350570),(1710,1062978718233223323),(1711,126455112474729),(1712,117111478493331),(1713,8486403093893734875190),(1714,38387527320874626991898654),(1715,139104395993275),(1716,140204713058491),(1717,13691789499),(1718,481941790480883765),(1720,140203907735710),(1721,8633941001195530043449),(1722,864791194214801465),(1723,123709353566356),(1724,105563922088088),(1725,8707921669112951423148),(1726,9408924972110560370878),(1727,161083554103324),(1728,633898146676441610717519790248),(1729,873803341943267476),(1730,9371954865034578108441),(1731,9445746397715938017437),(1733,1157548814259364036),(1734,70125519893996081396629640),(1735,8560212598639050645640),(1736,8892402629445357707420),(1737,959374476527968306),(1738,128657558904986),(1739,72846303896839356083912840),(1740,77378373727311667563667616),(1741,3948071662766516461609),(1742,1765453939111059511),(1743,138552223940788),(1744,8892402629444485161130),(1745,8892402629446632571036),(1746,139104395993269),(1747,123159530414173),(1748,100064081723457),(1749,15033426015),(1750,41210124826677110246065858751696650388),(1751,9408924974858399916207),(1752,999919527021469858),(1753,8892393622247377756318),(1754,76171477301774766407581816),(1755,15705358435),(1756,15034122365),(1757,1080990367828803655),(1758,1144046261780742239),(1759,1035951068121186399),(1760,1144052858850607199),(1761,1144046262452797534),(1762,76775275948622850221391954),(1763,9408924968811824349392),(1764,128658296529007),(1765,105565331120222),(1766,9445881516150320775343),(1767,1053968770064703592),(1768,1144042963649167542),(1769,1058467972921016478),(1770,116560715472954),(1771,1053968770869780564),(1772,131955623329875),(1773,8191340770308690239662),(1774,77077507286426321207722147),(1775,34088820318234),(1776,1049455824656048285),(1777,72846562344933714600403120),(1778,102265185853589),(1779,1144037463138140328),(1780,9372026979813891760190),(1781,252231819259592729),(1782,7600900822769125843102),(1783,105565331120191),(1784,138554573144173),(1785,127006478950494),(1786,76171182126845788655943801),(1787,138552223989946),(1788,16108044413),(1789,58830784995378),(1790,481941790682210359),(1791,8855473085557985108026),(1792,1135012671294578844),(1793,633898146676459625116834734236),(1794,9298059841390004142266),(1795,131957100691656),(1796,1144042963649233000),(1797,139650460467310),(1798,72846562344933715607232688),(1799,140204713017567),(1800,959373385405841557),(1801,972894630520987810),(1802,70730646904595100913270836),(1803,122060489162949),(1804,100065759666233),(1805,100067638714425),(1806,9371765743541136859193),(1807,463924642588319785),(1808,824258248618221716),(1809,70428120333326306072019102),(1810,129207717552335),(1811,999919526820143266),(1812,9298240005718480060540),(1813,837753097467387927),(1814,824258248953856148),(1815,8855491097757337100342),(1816,8486511150049094524990),(1817,1135039063198007508),(1818,71939277558298949392384158),(1819,71939388288306286689861830),(1820,1080992568865448047),(1821,986399931912011934),(1822,105565600006207),(1823,9150593983987880329397),(1824,138553499222213),(1825,1085497268340744399),(1826,56630553681942),(1827,8855301948775836131449),(1828,9445782428162425692357),(1829,9298239982625782939769),(1830,8634125687269736620218),(1831,8633941019887630368831),(1832,9298276037811483656374),(1833,131407344656581),(1834,128658296528990),(1835,105565599555678),(1836,17046552670),(1837,9445782428162425692320),(1838,14899961931),(1839,999919526887252140),(1840,72846488535439421625344175),(1841,1085480772847411358),(1842,1144019870952112222),(1844,122608030015637),(1845,1148547663123570861),(1846,7859231816388424515733),(1847,8781713157803442806930),(1848,8191340717525823217762),(1849,9445881516151193452734),(1850,5152326321881675633140641572356259),(1851,120410080755861),(1852,71939794188731302441877650),(1853,589330793994154389098380648603),(1854,8892344072204908503199),(1855,589325654989379256912983703718),(1856,8781713157804248031390),(1857,9372026984762097385631),(1858,77380661380311125581226160),(1859,986407079945781434),(1860,779216205366214819),(1861,71939794188732401953521810),(1862,8486340043501166444638),(1863,819754096348512276),(1864,72542264602435041655930900),(1865,837769598329626644),(1866,8855473085561676226654),(1867,819738703185780789),(1868,102263104979009),(1869,1080992568865448030),(1870,72544183289042124225323062),(1871,614076294640320205283031974036),(1872,12214296627),(1873,5172598827662191161713734290989203),(1874,90068884536773368699174938),(1875,67706930285913130943201306),(1876,8486186877131155980343),(1877,698225385164836807970256019474),(1878,1148546562538381466),(1879,76775645059171102991540426),(1880,1947341606001797778069618027831340),(1881,1008908579635978298),(1882,8264979084377934274623),(1883,118761551274137),(1884,77380144862468214332571808),(1885,72846488553450520660131986),(1886,139652204838995),(1887,120410080534679),(1888,7084387463658375430199),(1889,8486367067297953923135),(1890,9298167936026860560442),(1891,8855274923878597517424),(1892,9298167936027800084552),(1893,418870503231848477),(1894,123709353795737),(1895,7379562422875380580415),(1896,76170407174419867663433883),(1897,1080992568865447998),(1898,8486367065097252626491),(1899,864791195288395835),(1900,76775645045663053291045066),(1901,279255616181313561),(1902,113811936993429),(1903,1053962722549907605),(1904,76775645018617812804952158),(1905,9408924974309382127772),(1906,1080962877890748475),(1907,6863008542919232012345),(1908,255045571884759093871313739806),(1909,7822239241349198676025),(1910,1013430326239125663),(1911,8191340774156578226328),(1912,117111613096084),(1913,8707921675710759395486),(1914,495453140528185411),(1915,873798943896707223),(1916,1747465381138309164),(1917,123709756268698),(1918,8855274924975357558894),(1919,117111143178387),(1920,756688308402659385),(1921,986401031960412306),(1922,15033426030),(1923,105563922063512),(1924,959377234703319195),(1925,9334917291939814269031),(1926,8892344075503443386521),(1929,123709353959620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238409ac6751e09 0x8c06a874b91ca 0x1f6e114893a81ab 0x139206ac0d511d5) (w 0x113420844e58982 0xa246284c1f8892 0x14442774c5186ca 0x2fae1438bea998b)) (q (w 0x27ca68acb8d1b29 0x2c6a6b7c2d106d2 0x13944a14d898dc6 0x15743884e67810e) (w 0x21e4733865b1276 0x2384472867513ee 0x21c27283489ccf 0x1396733888f15a6))) (q (q (w 0x2b92569c3471e15 0x122c09584fb17d6 0x1c444e4868d18b6 0x36dc4718ad3108e) (w 0x19d40e685ed09ca 0x3543a588e111ca 0x8e01186190c2e 0x11d406ace7709ed)) (q (w 0x1c2c19e8bf108f6 0x13ee08d815089cb 0x23aa3a5c07d19d9 0xcb41ce40238046) (w 0x1164196c5351cf6 0x1c9c6a282550c6e 0x1a4c2c189c98dde 0x361c5304ad38e5e)))) (q (q (q (w 0x24dc56946cb8d96 0x160c39781750d96 0x1c400746cb8046 0x2fae3948c9c95a7) (w 0x399e01183391dc5 0x399e733802b0675 0xcb639286ef0659 0x3c1601f858d0a69)) (q (w 0x2d1e7718693168d 0x1c1c5c44f0b8046 0x38845c4cb891b4e 0x399c3658beb00f6) (w 0x8c34986370332 0x3a7a0cccf0b0052 0x8c00780750dde 0x163473d85349b4f))) (q (q (w 0x6646d38e9f9b66 0x3c2c0148d7b0056 0x66601186931cce 0x2c84283817b116d) (w 0x14d402c855d0112 0x3c03a8b8b001e 0x35ec0cc86131d3e 0x399c785802b0052)) (q (w 0x24da03ac0230d26 0x1d4043861d1732 0xe442c6872682f7 0xac49584c88333) (w 0x184c13e86d9168e 0x1a4c03a873102f6 0x2e2203ac6cb0046 0x3b24383417b8dde))))) (q (q (q (q (w 0x18fc5ff46cb915a 0x8c5f58075168f 0x24a61c7892880eb 0x1f4e01786930fa5) (w 0x1f4c5c4c02d1dc5 0x1d404387dd0046 0x37845dd8a048fa7 0x1d43e98a610fba)) (q (w 0x1f4e3498c0c80eb 0x2fae1a98a058046 0xa434982271a99 0x3c125f5c02317d6) (w 0x3b8c0788e431812 0x302603a8beb0046 0x160c39784c71b0d 0x8c5cc802f02f6))) (q (q (w 0x2fac604861d010e 0x5ee01189cb00ea 0x8c50283351dc5 0x2e4425e8a68866b) (w 0x281634987310332 0x2c8415c8827116d 0x282455c87070cde 0x19bc59088be8cdf)) (q (w 0x160c08b80590112 0x2e2c393800f0aba 0x36cc37786371a82 0x3b8c6bd86930332) (w 0xcd44d58a050e62 0x1d4011861d02f6 0x82c4a3893a82f7 0x8c34987d30c6e)))) (q (q (q (w 0x39ec7518eba8cdf 0x18d422884590a6a 0x2e23e9c6931c86 0x32cc45f40b988b2) (w 0x1f4c2ae8db911e6 0x8c394872f0d96 0xcb2365c17b0c26 0x5d44e4432d88b2)) (q (w 0x8c34986cb0b06 0x954228832c82eb 0x1a4c3938d450c6e 0x7fc0158ee2865b) (w 0x9cc36c86390992 0xcb42c5858d007e 0x1b2c0bd861302ea 0x1c9a0bac0230d26))) (q (q (w 0x1cc42c1896f1a52 0x390c5a9432d8d26 0x18e634987271a8a 0x1322365c02b1711) (w 0xcb431cc6390b16 0x1cc413e86d90d96 0x1a4c0bd861302ea 0x379427b41758046)) (q (w 0x1ca4337835282f7 0xfa196c0750046 0x1d41a947d384e6 0x5d419687a70cde) (w 0x5ee0bd853480eb 0x187431c827d0db1 0xcb601187310d26 0xfc6d7842b09dd)))))) (q (q (q (q (q (w 0x24ac0bd8583065a 0x6640ba80870d96 0x8c34980750e62 0x5ea03ac075066a) (w 0x99403a41759c46 0xe5c556800e80eb 0xcb618683be84cb 0x3a4a19ac1610b7d)) (q (w 0xd4e27b805b0dde 0xb74215c2891b25 0x18e644c888310a2 0xd4c337cdb911d1) (w 0x1ca436480870e5e 0x53463546cb8046 0x235c40a8865104f 0x3b5c470496f9126))) (q (q (w 0x184c37789c990f2 0x13bc03f8521140b 0x1b24043872f09ee 0x1cbc33786cb0046) (w 0x247a365c0230e52 0x19243ac86810d06 0xb7458f8a1f179e 0x21e4469884711c6)) (q (w 0x11bc45188e1111e 0x26ea534c7070e0a 0x61c3b586e50082 0x287c2a88289053a) (w 0x234c4238b091366 0x2afc416888f10f2 0x36dc2f68a690c26 0x192425a41878e0e)))) (q (q (q (w 0x234c47188110e0a 0xd4a25ac8e1111e 0xd4e2998bbb1c7e 0xd4a534c6ef10c1) (w 0x38fa1a9c023140a 0x157403a81870eaa 0x297c25a475586a6 0x36dc35a85ed030e)) (q (w 0x104c1a9855d00ea 0x61e33788e90eaa 0x4dc0968eb90e4d 0x14cc5dd84f71bca) (w 0x160c36585351936 0xc8a1a9c023030e 0x2aaa25ac86104da 0x133c4b2828f1872))) (q (q (w 0x21e447088b510c2 0x17b437780d71b6e 0x14d4011807506a6 0x61e01181870b06) (w 0x396c29a810d0109 0xe7439340858b06 0xd4e01d803d0d3e 0x22d23aac76511c1)) (q (w 0x1bbc6738a091886 0x61c3d380751b6e 0x2c4a0c3c0230d96 0x209c40846cb8b06) (w 0x1d9644788d310c2 0x1c1c4744a0580b6 0x1544324876a9557 0x287c34186810eee))))) (q (q (q (q (w 0x264c61387070e0a 0x223c469884710c2 0x238c47088a311d2 0x1bbc39780751b6e) (w 0x1a0e01187290bda 0x1b922f1c5e311f5 0x3914158c5dd0562 0x22d443083fd099e)) (q (w 0x38fc55cc8e11146 0x1d46db85ed0d06 0x1bbc36480870e5e 0xa1c3fe46838046) (w 0x2384416884710c2 0x17b43778abf1b6e 0x1a0c309802300ea 0x2a8c50284f68ffb))) (q (q (w 0x1b24043872f1232 0x1ff433786130dde 0x8c394872f0d06 0x1b2649185dc8d07) (w 0x21843fec2871b25 0x18fc37780871613 0x223c423870505ba 0x1a0c3d388e90046)) (q (w 0x17b43778ab896a7 0x2d4c01180751b6e 0x2e666b480229713 0x61c5cc8b530cdd) (w 0x8c3418b89010a 0x2e2603a88e296a7 0x2fca5ccce171c7d 0xa4c15d8beb812a)))) (q (q (q (w 0x1c9c572835d0522 0x277c2ee866b09fa 0x21841738d9b034e 0x1bbc470882d111e) (w 0x36dc2f68b990c26 0x8c3418b5300ea 0x253c53449df9712 0x2ec434085dd1733)) (q (w 0x228c4f183fd1442 0x302601185ed11c2 0x140c148829317d5 0x13f62ee84fd15ca) (w 0x20b434e81a71b36 0x184c377886111c2 0x2e244ef855d1812 0x8c03a8db70bda))) (q (q (w 0x16fc238833a8d3b 0x14cc07b80f102ca 0x1a742c185351d9a 0x2d4c34181870046) (w 0x277e6b4866e8d3b 0x61e34e8023030e 0x61c37780851571 0x8c2f686830d3a)) (q (w 0x253a042c0751b6e 0x28820c3ca211762 0x136c4a789230ad6 0x29a414786e509b2) (w 0x278c1fe86810bba 0x1a761ae87268d07 0xb540d3828f0ff5 0x184c4168a690ff7))))))) (q (q (q (q (q (q (w 0x1a0e2f686831146 0x1bbc2ae818710c1 0x19ac34085dd0e4e 0x61e39889e307fa) (w 0x1bbc393866b1831 0xb540d384fc8d03 0x1a042ae8a691b36 0x61c4518613105a)) (q (w 0x234c3418879070e 0x5ea27ec7310bda 0x2eec0c383870722 0x160c64d85331146) (w 0x17b45c488e109fa 0x21439880751b6e 0x349c43241878046 0x1a02341c8b910fa))) (q (q (w 0xa3c3098879070e 0x160c37788611572 0x238c26784fd15ca 0x1cc40c388e1116a) (w 0x17b403a8db7010a 0x272a03ac8e70046 0x115c3ed40858ca6 0xe5c6ac80b0830f)) (q (w 0x3792058c9470d42 0x13f629a84f7026e 0x3792340c449005d 0x4b401f47db825a) (w 0x278e29a85bf1397 0x76e45b81db0e0d 0x2ae6350838f0e4d 0x13c25a9c4570a65)))) (q (q (q (w 0x2e2629a85091bca 0x114401782351cf5 0x32f429a8b9701d6 0x37e4011871b02ea) (w 0x219a5f5c8e900ea 0x22d2604cdd91a4a 0x36e2606c8611a4e 0x34a5f5c8e917d6)) (q (w 0xd5a098c1310276 0x391a1abc93f044e 0x2fac39980750dde 0x31c42bf4beb8046) (w 0x30661478d428aff 0x253a5f5cbeb11d1 0xec0ba4c3987fe 0x1c9c6948e469a83))) (q (q (w 0x1d43778d4117d6 0x1d47234d438046 0x3a240ee83be9a8b 0x18cc007802f04ee) (w 0x3d4075812d08a2 0x351465e85350a66 0xfc3918beb0c32 0x1bbc6a08d430d52)) (q (w 0x5d20eec02300ea 0x350c0ee86af0072 0x23a46dc80751a82 0x396c0968b8883bb) (w 0x37e2319c5351c92 0x1c8e01180751256 0x1c8c7238199140d 0x1d45f587270dde))))) (q (q (q (q (w 0x127429947238046 0x37c47388682940f 0x56c72d46839b6e 0x391c34186a9007e) (w 0x281c33586330dde 0x185c5f581dd0e46 0x776474802300ea 0x2a3a319c5c51521)) (q (w 0x2d8c28046839d02 0x171c2e4875717e6 0x36606c85328e47 0x21f2538c6a714e1) (w 0x21ec43f8871132a 0xec01c86ae951f 0x2d8e37780229523 0x2fc23d7cafb0f5d))) (q (q (w 0x211a57dc53308a2 0x38f429a80d71bbe 0x77457d8b6310f2 0x2d8e16e888e95f7) (w 0x1cb456a4b89908e 0x7740118afb15ab 0x2fae3958b1295f7 0x12d23cac79501c9)) (q (w 0x35c37788791412 0x8c58985350e5a 0x209c40244b583ba 0x209e43b886f10aa) (w 0x22545ec8c7d102d 0x28444484d4191b2 0x67c6a0868d10c6 0xa9c152828303ca)))) (q (q (q (w 0x16c6ba896f104e 0x13dc52f8039085e 0x39342f6817509de 0xa0e7508c4282eb) (w 0x1bbc0ba8c0d10f1 0x77401184b5068e 0x186457d8db70c2e 0x1cb4589417580ea)) (q (w 0x235c0a68814885f 0x209e4a58814896b 0x8c0ee8beb02e9 0x171c3ad417591ce) (w 0x2a46548819883bb 0x1c9a57dc4c5126d 0x112429944fd89fa 0x35066e488ea981b))) (q (q (w 0x13ca698cd3110a5 0x14d428583290fb6 0x228c6d587548653 0x3a3aac1750c1e) (w 0x4ec36847db82fa 0x146406985c113fa 0x184400f831102c6 0x223a09dc7410c1e)) (q (w 0x118c408813b0f82 0x184441686eb10c2 0x133c30788a307fa 0x5d43aa8879116a) (w 0x20441ba8eda8da3 0x2ebc375894110c2 0x1b9c3088879105a 0xca60ba86d10652)))))) (q (q (q (q (q (w 0x1fc1858513025d 0x1b9c19488ea825f 0x2ada194c8e102ea 0x1d5637586d19b56) (w 0x23944718cf911a5 0x350e22885329283 0x23ac33a86eb18d9 0x1b9c19488e502ea)) (q (w 0x142c277417582ea 0x351633a88ea8653 0x340e007818f1a05 0x23926acc03b1d05) (w 0x19d44844d459a8a 0x35146364d7b9202 0xb7c4014c6d91d6 0x5d44704803858e))) (q (q (w 0x361e39a87e482eb 0x223c4758dab1b51 0x36a66c388e49b4f 0x23aa6ecc7371625) (w 0x36a464e8737026a 0x17e44164da99c12 0x378616d8b808bf3 0x1b9c43c875511d5)) (q (w 0x388e2f888a28eab 0x204445184cf17ed 0x22d447088611c87 0x1d0437f85190a2a) (w 0x3926375875502ea 0x7b40f7817d1aad 0x131c2dc4d5784fa 0x252c4084e4d8e82)))) (q (q (q (w 0x1f044164e5b8586 0xd7c1478e5b0626 0x2384724888f10c2 0x2aec6f04e5b90f2) (w 0xc0442386e711d6 0x396c17a82ab111e 0x26b440842f59c92 0xc4450488470603)) (q (w 0x22d417a82fb060a 0x104217ace490586 0xd5421883d30932 0xa3c16789b885f7) (w 0x29042db843a859f 0xd5402b85150032 0x1c4a4dcc5330a6a 0x14645744a419576))) (q (q (w 0x1b9c6364ae98e8a 0xbd617a88e10dd6 0x23a26f0c5151c99 0x5fc31d42f585ea) (w 0xc4c37f417f84ae 0x396e1628b809c93 0x399e28c830b0dfd 0x21f2724c5191c91)) (q (w 0x146c68e4e7195ca 0x26ee26d89ba9a3b 0x2c4a741c79101c9 0xbd274fc2f50e6a) (w 0x38e45154ea19626 0x36a67118da89d73 0x39c2711c4750cc9 0x21b2738c87b1baa))))) (q (q (q (q (w 0x221440e889b059e 0x202c167885a9d77 0x3aa4431480b9112 0x21fc67c887c9d53) (w 0x3aec71c8a2b10ee 0x1cdc37387391d3e 0x3b2637582f51d42 0x230447a8dfb11f9)) (q (w 0xbd439c8eb91412 0x39c474f86e71d42 0x341417d4dfb9412 0x3bf46d4851b0a66) (w 0x3b246fd88eb1c72 0x3a7c3738ea10e6e 0x1b9217dc17505ea 0x28ac43d4da99b6e))) (q (q (w 0x3a7c4758e3905f6 0x1b9c17a8ea10e72 0x2a546f442fb8dd6 0x19d42b487168e73) (w 0x21ec43b886f10aa 0x3a7c47286eb0e72 0xbec5ab86e71a7e 0xbd617a8dd905ea)) (q (w 0x28e217dc0431d49 0x19dc48f47398ad2 0x19e40d485da9457 0x37660a385a28353) (w 0x33f25d9cbb307bd 0x6a43a94cfd861a 0x37ee3ac876b123e 0x34ea1e8c3d118fd)))) (q (q (q (w 0x127c2054c7f807a 0x243e14c890e8817 0x2a5255cc7311571 0xbdc6cc4a95863a) (w 0xe6e2c4839a9a77 0x9926ccc2890649 0x135461942658d52 0x30c616e8c3089ab)) (q (w 0x1ed2619c5c51b35 0x17240d445b18b62 0x1614c80048353 0x3542317c20d0c5d) (w 0x1d0c68647b5834e 0x4ee09d8ae89a1b 0x1182056c5af0159 0x29c475144618e1a))) (q (q (w 0x32062888c8094e3 0x1fea367c70d0d9d 0x134c02847fb8bee 0x135614684d480a3) (w 0x29c26a8c5990e79 0x1c346f44a7181ea 0x320600c8c809b37 0x2fea4fac5f513e9)) (q (w 0x1a1c3b64bfb8b92 0x1c8e36f87228edb 0x37a6035854f09d1 0x29ae28b84c714d5) (w 0x39c628b81590b79 0x21b274fc4d90dc9 0x308a750c81d13ae 0x1b52751c3110a36)))))))) (q (q (q (q (q (q (q (w 0x240275cc6db1426 0x2042484c90913d6 0x355a121c88f0486 0x6c6544d57861e) (w 0x14542638c671d93 0x2f8e28a8be29daf 0xc5637f86eb0629 0x3b6e18786150dfd)) (q (w 0x323c28081ab17e5 0x253c3464c8f984e 0x20444eb88609dc7 0x1bac3738da69dfb) (w 0x3c164ce88d29b4f 0x72a3aac75511cd 0x9360f781eb049a 0x1bac55bcab711d5))) (q (q (w 0xbd617a85830aba 0x131c37f8ac31951 0x21e2561c7410a2a 0x14644fe42f585ea) (w 0x3a3674688f49e17 0x396a549c0951525 0x19ac5564e5b86d6 0x3c3e38a871106ba)) (q (w 0x19bc788c735193d 0x18f278ac6f50eaa 0x1aa4105826508b2 0x3c5e22c8dda84cb) (w 0x70c01c858d1c4e 0x3e46144e2781ee 0x30a601f826584ca 0x389a78cc9531c4e)))) (q (q (q (w 0x3c6e01f8e278732 0x2b3278ec2630d79 0x223c6d58d450e2e 0x3c5437388eb11c2) (w 0x3c56078832e8e2f 0x1afa77ac3ff1de9 0x84278fc4b11912 0x17245bd421197be)) (q (w 0x1b9414e877b0b8e 0x133c14382c5184e 0x25664ac866896f7 0x271646989c511d1) (w 0x2f7e34b820b1b41 0x3a6d0ce39138d 0x35044e34f219cbe 0x2042791c8d311d6))) (q (q (w 0x19d44e34f259802 0x234c47588e111ca 0x35144e34f278dce 0x3a8c3c24f2991d6) (w 0x23ac2b48c011022 0x1bac45a88d310c2 0x1c5e37387171e4e 0xd6a600c9450e15)) (q (w 0x8c40ce4f27846a 0x3cb623e89429e57 0xb1616282cd103d 0x3b0240fcaff0ca1) (w 0x133257fc2b715ce 0x3b0621c843708ee 0x3cbe01387cb07bd 0xede1db83070e29))))) (q (q (q (q (w 0x9fa0cdc19b0499 0x94636e86d304a2 0x7b20edc1db11e5 0x3cc6139827f8376) (w 0x592799c0690541 0x16fc2dc8eed0a32 0xd044a1847912ae 0x11e639b870b066e)) (q (w 0x3bb601c803b1e2d 0x3dc4a681c3001d 0x3dc77d41c39dda 0x3bee65e800e9ddb) (w 0xfc31782311ce9 0x14cc712893b1df6 0x1824769462f929a 0x218431788eb1ceb))) (q (q (w 0x18be38b8b730dd6 0x33a67ac28719e9 0x3c5e18881630a32 0x16f2721ce4311c1) (w 0x3cd63a281630a32 0x18bc37588611c86 0x3002317c717116a 0x3b844754e438e6e)) (q (w 0x3cde375862f0aba 0x3c2e18881631e15 0x27f430d81e3077d 0x2ba418881630a32) (w 0x275c40841e38e8a 0x21841c184cf03c6 0x1bac2ae803f116a 0x18bc2c085851e6e)))) (q (q (q (w 0x78e38b82f50e2e 0x253410381fd1e41 0x16fc78385348c37 0x3cde12786da8c5f) (w 0x28c0a0815517c1 0x70c3594155929a 0x2dcc1d04f398076 0x27be20689ee9e77)) (q (w 0x18be31785190b71 0x223c72dce5b108d 0x18be3a0862e9e7b 0x18bc25f8eed007d) (w 0x18be38b81e31a22 0x23ac79ecf3d10c1 0x1c5c6b386eb11d2 0x3c545304f3f83c6))) (q (q (w 0x2fe65fc8f269e83 0x3d061058f410c6d 0x23827a1c55d0e29 0x2f7c6e845f98bf2) (w 0x78c3178f3f0dd6 0x355c724801c8c5f 0x27ba5efc7410c22 0x3c2a4f7ce5f0892)) (q (w 0xba09dc13b0b0a 0x16fc20681610d86 0x1d0469980871cbe 0xb44f746c3897e) (w 0x28c51b803f1ad6 0x1bac09d8d11129a 0x1c5c3178bdf003e 0x387c41640a383c6)))))) (q (q (q (q (q (w 0x4ee45188e110c2 0x344479c8a07007d 0x2382051c7170146 0x27be4518db71326) (w 0x1d04503ca4d1ad5 0x7c412f4a3784ea 0x17b47a08e089a67 0x18bc0518717146e)) (q (w 0x17e44514a3783c6 0x19ac34b89ef0bf3 0x18bc0518bdf146e 0x16fa051c1e30e2e) (w 0x12fc2c086db076a 0x27be2fc8e08876b 0x1a5467d86c30769 0x2f7c01f8d1113de))) (q (q (w 0x1d0405183850706 0xcc431781e30e2e 0x28e38b82f50c5e 0x65e0cb8f151c01) (w 0x215a0e1c5850385 0x344423c41e38bca 0x250c2608b4488f3 0x179628a87370682)) (q (w 0x18547248d111371 0x160477d462f8e2e 0x8340cb81828d87 0xfc2c0894d0d86) (w 0x23ac3048ed30386 0x11e4430862f0392 0x72637580a30e2e 0x17942c280f702a9)))) (q (q (q (w 0x12ec6bc85ba82ab 0x14540aa803f0b02 0x1c5c05181c90dd6 0x1cdc6008dd082ab) (w 0x27f20e4c6eb0e2e 0x39241898ca90b6e 0x11e628a86150032 0x3c0cb8a9f1559)) (q (w 0x1574769894d197a 0x11e447586091dc2 0x28c38b81c910c2 0x55401c803d0dd6) (w 0x1824533884682ab 0x1bac0cbc8611022 0x23aa0aac8eb02aa 0xf423c41c99da6))) (q (q (w 0x6418981310742 0x299c40e44798a2a 0x25222dbc86d10a6 0x214441a82c5050e) (w 0xb16479889910d6 0x5541ae81970b6d 0x157479d41978dd6 0x1c1431f82548b6f)) (q (w 0x23ac77085b70bcb 0x11e41ae8e43058a 0x28c0aa86eb032e 0x5541ae81c90e2e) (w 0x23ac304871482ab 0xcec016893b0aba 0x39d4430419790c2 0x554375819711d6))))) (q (q (q (q (w 0xfc34b86da82ab 0x2f8a0cbc60f03c2 0x65c162c3150192 0x70c6f085811952) (w 0x183c3a086ff098e 0x1c5c051851502aa 0x30ac79b83a0832f 0x131c0cb8de10b0a)) (q (w 0x55430787410dd6 0x1b720cbc7170146 0xb1430781e117f2 0x131c6f085811952) (w 0x183c3a086ff1ace 0x1c5c051851502aa 0x16047264197832e 0x55430781971586))) (q (q (w 0x55638b80a30a2a 0x14543a28b711ad5 0x65e38b80a302aa 0xcbc5238f171e49) (w 0xfc1058989014e 0x70c0cb855d0b02 0x1c5c45a86eb10c2 0x13046b541c382aa)) (q (w 0x3b6c5748ec883c3 0x2b2162c7450a2a 0x35ac23e85c3183e 0x16040f082c5010e) (w 0xcdc0e18661032e 0x1d1405185151db6 0x16e2056c71702aa 0xfc0cbc5810976)))) (q (q (q (w 0x145405683850706 0x1c5c0aa87450146 0x3432056c1550662 0x3a8c3078ed70b02) (w 0x1c5c0518155015a 0x3b42051c71705ea 0x2b673f832f045a 0x5563a086111c91)) (q (w 0x2ea20e1c6e70145 0x78645a88eb1b56 0xbd6471842511d5 0x211a18ac94111d5) (w 0x1ba40e143839aa6 0x10960158a7a8743 0x11e610286570c6d 0x90e45a83830485))) (q (q (w 0x16de4308a671021 0x238a108c211065d 0x90c423462f93a2 0x1b0e352863c8487) (w 0x118a0f1c1e31111 0x250670f83fd0dbe 0x13ba4c4cead09ed 0xb3c43c49b997de)) (q (w 0x18f24f7c81110c2 0x2dbc43f4a379776 0x299e40b886711b2 0x61a53dc58b1e31) (w 0x1fda561c58b0d4e 0x26ec3b547f79246 0x20125b7cae5143e 0x299c44a4b71829a))))))) (q (q (q (q (q (q (w 0x27be4f7888e94cf 0x1b5a5efc14d1021 0x32d42774bef8992 0x217c508888c97f3) (w 0x32d639487a69857 0x20b467dc2d510c1 0x3446167886a9a1b 0x24126a9c5fb1145)) (q (w 0x1a344714d578e0a 0x20fa6e8c8e111ca 0x239c74e891119b2 0x381e3768e069bc3) (w 0x173a396c72d161d 0x1ff441f45cf944e 0xd641df4a279222 0x22445d188f2961f))) (q (q (w 0x7bc11986d69c87 0x36dc09d423384f2 0x3ae4377858d0fa6 0x1b9c03a871d0e42) (w 0x381c2c585830dda 0x1f4e08b89888277 0x1a8439882751d71 0xa2416e829c9313)) (q (w 0x381e447884710f2 0x3222726c989007d 0x1bbc6f04e5f828e 0x13dc0bd805b067a) (w 0x280c01c86ed0dce 0x378601e813b0a66 0x39d66f887051c51 0x39d2513ca2715d9)))) (q (q (q (w 0x2fba6f0cde10dda 0x3c9c1ad842504de 0x5ec350803d01e2 0x280c01c85351c7e) (w 0x32d409d8533007a 0x378437686e700ea 0x37862178e7497df 0x4ec5f78ab90dda)) (q (w 0x2eec71f8a2697df 0x1b9c09d85330dde 0x1bb409d8de10dda 0x37767958ddc944f) (w 0x114c01782010466 0x31401f84490922 0x13dc2778b8d018e 0x3c44a686ed00ea))) (q (q (w 0x4ec299853501ee 0x17d445144538dce 0x3dc6b884528923 0x38fc09d8bef0a6a) (w 0x1c9a229c6e7144e 0x2eec2294d719ae2 0x381a229c13b0a66 0x38fc22984f700b6)) (q (w 0x4ec2998bbb0dce 0x2e340638b0e9bc3 0xfc27b84ef01d6 0x14d4393869f1396) (w 0x5ea4e5c731196a 0x1b9c71f89cb026e 0x37845dd813b0a6a 0x2fbc09d853308a6))))) (q (q (q (q (w 0x6540f74137944e 0x37c4381445384f2 0x2c3e37388e6944f 0x2fac4744137826e) (w 0x3a425f7c13b026e 0x2944143864719a6 0x2bb441f87050e0e 0x1384291835b042a)) (q (w 0x2fac07885990dda 0x4dc29a86ef17de 0x13c25f7c6e70276 0xbfc3fb4de19776) (w 0x27d40488d550cee 0x37842868827102a 0xa1c14e805b184e 0x229c47b884b1126))) (q (q (w 0x1bb45768bef11da 0x4dc29986ef1222 0x3c1a3fbc6e70276 0x14d46e385bf0a1a) (w 0xe5c6e64bef8e5e 0x131425f845d1c76 0x3dc299872f17de 0x4246354dc78a6a)) (q (w 0x1c1c40b864916ba 0x2bb46ba8a510e0a 0x13dc22f805b0dde 0x13842918a6d005e) (w 0x14d407885990dce 0x371c3fb8ecd1c52 0x1bb409d813717d6 0x4dc6e387f70672)))) (q (q (q (w 0x1bbc5764c6b8276 0xda61b489229b9b 0x136c33b85dd1296 0xbfc51986df0dc6) (w 0x37341fe809108c6 0x224c6b988150bea 0x1b9c63588ed11ee 0x4dc6e387f71d9a)) (q (w 0x189a17fc6ed0276 0x229c2e2866d0c82 0x38a417f88a51152 0x10f45f586ed1b8e) (w 0xbfe09d81370a66 0x238445185f51325 0x13f43358db70fef 0x1cbc5f784bf1406))) (q (q (w 0x2fac37682ff1cea 0xbfe09d81370a66 0x2204434828f1551 0x300c47f8dc70dde) (w 0x22ac47c88f1112e 0x35c37686e705fe 0xbfe09d81370a6a 0x13dc28683311915)) (q (w 0xe1c07c8d1709de 0x229e39985330a6a 0x2e0c110864716b9 0x20fc16589e10e0a) (w 0x22a241fca8f0e0e 0x37d24a5c5ef0bea 0x3ac4383483f907e 0x278438282210c96)))))) (q (q (q (q (q (w 0x20fc47b884b0596 0x20fe6fa8a8f15da 0x20fc0bd8473126d 0x13842918a91114e) (w 0x2fac2cc86ed0dce 0xbfc37787330a66 0x35c241fc1370276 0x229e399838701ee)) (q (w 0x280a2adc50d0ab5 0x14cc27e8727076a 0xd0c4e544fd8e66 0x13140758391005e) (w 0x1a7c72989e3007e 0x1d455c88a709fa 0x1bb4373883f09fb 0x1ccc09d85330a6a))) (q (q (w 0x23fa41fc13705fe 0x23e44788c0309fa 0xbfc399883f1156 0x14cc29a86ed0dce) (w 0x219a09bc13b026e 0x1214364413b976a 0x2f3402680950dbe 0x28845d889af082a)) (q (w 0x13609d85f507fa 0x24b473c413b8bea 0x14e217fc07300fa 0x24b408881171de2) (w 0x121609b871d0e16 0x21ec72186ef10c5 0x18fc73744fd91de 0x1cc03e8705005e)))) (q (q (q (w 0x114468384f70c72 0x16342428a7b01aa 0x1bb42c5840f0fbe 0x1bbc42c46c9826e) (w 0x22b444388711746 0x1484277483f9152 0x1b2637385830d92 0x15741eb86ef0275)) (q (w 0x4dc53d84fd107e 0x1b2424285830dda 0x162c61481368277 0x1bbc02646c98b1a) (w 0x20fc2fa855d009b 0x1bb424286c909fa 0x1b9c09d8e3f07ae 0x114417f413b8b06))) (q (q (w 0x13bc3ef8e770a42 0x24400a42ff89ee 0x2f143ac8767056e 0x1c1c48785510aa6) (w 0x225c1af8905109e 0x73471f8869051e 0xf5c17f86ef1066 0x12c44408419082a)) (q (w 0x99435483fd0be2 0x251c46d88f111fe 0x103c09b813b1156 0x1b9c2c186ed0b16) (w 0x3c5fc84f68277 0x1c1431f8db305ff 0x30a420787df0c72 0x1b9c65a858d1c7e))))) (q (q (q (q (w 0x162c2c1813b0dda 0x1c7436d4485826e 0x251c31e8a130496 0x1a4c03a84590172) (w 0x1b9c2c1813b0b16 0x381227ec6ed026e 0x32d424284fd14f6 0x1b9c47381370276)) (q (w 0x46c0578b668277 0x12c433b84190b4a 0x2f3c1fe8a211742 0x2be46e88ad1202) (w 0x1c1431f8e8105fd 0x8dc05786a90b1a 0x4ec53d83a50e5a 0x15742c186e715b2))) (q (q (w 0x1bb42c5840f0fbe 0xf5c02640af826e 0x160c56c86ed015e 0x162c01f88a30aba) (w 0x13656c894b0b1a 0x162c02680751c99 0x1b9c2c186ed0b1a 0x171c74f404d8276)) (q (w 0x10545e283e0815f 0x15442f883fd05ff 0x2bc25887070aa6 0x38fc42740af8512) (w 0x138420a80af07ae 0xff409d8ad5120a 0x4dc4a382651102 0x12c437688f10be2)))) (q (q (q (w 0x134455858311b6 0x1d44c440af8dce 0x1344a380af11fe 0x160c2c586ed0dce) (w 0x385c0bd404d8276 0x11446438682815f 0x32f4299853502f6 0x1aa41328039007a)) (q (w 0xfa09dc04d026e 0x1343938399030e 0x1a9c78d4187826e 0x1b9c3a88137030e) (w 0x13449d833f0276 0x4dc49d8333026e 0x1c6c73d4187809a 0x11441ccc0eb125a))) (q (q (w 0x14d465e8533015e 0xf8602681371626 0x23bc43d8e4310c5 0x10564958136881f) (w 0x32f429a84511cf5 0x23a4382863f0c6a 0x13409d8137007e 0x4ee0c3841507c2)) (q (w 0x192c1fe8ef505fd 0x239450f84b10d76 0x19ac270894b11a6 0x4ec56c88e91146) (w 0x2a9209dc18707c2 0x61e04882d707ea 0xb5e1328ac31e35 0x11e449d42ff826e))))))))) (q (q (q (q (q (q (q (q (w 0x4dc026869307c3 0x105402680ae882b 0x298473d44158276 0x14cc29a845101d6) (w 0x13420a8485997a 0x4ee09b813b0d26 0xbfe02682ff015d 0x278c39986ef1c95)) (q (w 0x2fac17f80391c4e 0x13429984510996 0x4ee09b813b1256 0x1a4c24283e1015d) (w 0x2c3c02681370276 0xe3c3548726809b 0x11d47848538815f 0x4de026894307d2))) (q (q (w 0x4dc09dc71d09c9 0x35d43b241378cc2 0x4de09b8e0e85ff 0xfa45f080f91905) (w 0x67c6e840f98056 0x7f4116825f07c3 0x7f648680f1005e 0x3e40fe87d317c1)) (q (w 0x1bb409b8397009a 0x144427840f98dce 0x21aa039c07303fb 0x3a5c14e82871bf2) (w 0x21345288850882b 0x358402d84151096 0xac1f48c8309ee 0x3e43778d6b009a)))) (q (q (q (w 0x1bbc17f40f9826e 0xfa427b805b0662 0x3e419d804d14be 0x3e62c6858b007e) (w 0x320a09bc61909bd 0x105602684f7022e 0x105426fcc7b1b29 0x16da272c0f90b1a)) (q (w 0x211c27ec86104da 0x1cb431cc6ef0c33 0x1342728d61181e 0x101c1ea44e581f2) (w 0x11ac23285a08c7b 0x1a0e1e98a9688cb 0x25ba09dc13b09c9 0x299c6ba840f0c66))) (q (q (w 0x9c438e83be8d4f 0xe3c34181370606 0x10f468286ed0d4e 0x1f7402d8e7702ce) (w 0x297c07c858d09ee 0x37c4373804d09ca 0x3e42c684df0276 0x24dc723413b8dde)) (q (w 0xfa45f886ef11d2 0x134272813b1dfe 0x16342c5803f01f2 0x3e637388e70e42) (w 0x24346ee83e11d11 0x280c100803d0dda 0x1b9c6418db114da 0x3c4299894d009a))))) (q (q (q (q (w 0x281209dc0f90a6a 0x10bc27b86ef1aea 0x64430d81828403 0x4dc790803f036a) (w 0x1b9c4858449183e 0x13dc0268eff1232 0x14d407b85331a0a 0x3e409d86ed0672)) (q (w 0x4ee09d804d050a 0x29e219cccc51ddd 0x3e419c43e1861a 0x33b431c44e5809a) (w 0x4ec76f80f9085e 0x4ee607804d09ca 0x4ec48c80f90401 0x18cc4794201809a))) (q (q (w 0x10f46fc88fb1202 0x8046f880f90a66 0x18cc47042018dda 0x14cc21e88e311ca) (w 0x1bb41f48bf11be2 0x13410080f90276 0x13207cc6e711ce 0x13ca09dc0f91e26)) (q (w 0x1ccc0868165017e 0x12642dc85bb0872 0x280c043803b0976 0x2fac29986610276) (w 0x3e42c185090a6a 0x24443b240bf809a 0x21a4167881881f3 0x1bbc07c8881112e)))) (q (q (q (w 0x11445f8805b15aa 0x13dc2888a7b1cee 0x2fc02686e709de 0x162c61480be81f3) (w 0x2564740413b8b1a 0x2e34641800f0052 0x806277851109ee 0x1dc01782351cd5)) (q (w 0x3e42c6858b0402 0x39dc2288459009a 0x2fc354813b09ee 0x11647454077928e) (w 0xac01487f90cd2 0x8061b9818681f3 0x1b9c09b8d03128d 0x1a0c01780bf009a))) (q (q (w 0x39dc22c84511a0a 0x297c3ee8eff09ee 0x2fc02686ed00ee 0x61c5e540778276) (w 0x234c4088861026f 0xce4026413b91ca 0x3ea25dc077030f 0x27ba272c03904ca)) (q (w 0x13944aa86ef126e 0x12ec52f87dd1dfe 0x24ac299853508a2 0x1de03b80bf009a) (w 0x214443582e31bd5 0x1c7c74544bb9036 0x162c3a5892d0e16 0x13405f83e50b1a)))))) (q (q (q (q (q (w 0x1a0e37789ee8cc3 0x1dc56a8a7b0cc2 0x2d1c7404661817e 0x162c4a386a9001e) (w 0x1341f286610b1a 0x3ea330c0bf00ee 0x18e2353c02f067e 0xfa435380f10e96)) (q (w 0x10bc29a8077009a 0x2c4c29a83990cc2 0x19841f483e5017e 0x24fa1ccc04d00ee) (w 0xfc10486a901f2 0x1dc1f280bf001e 0x33b2217c399009a 0x1a9e4738e9300b6))) (q (q (w 0x7a40f582770631 0x282409d84ba83d3 0x63e0c781e88277 0x69c3ff81371061) (w 0x4de5048d4f10c2 0x4dc0c7842709e5 0x238409d819f11d2 0xfa403081750232)) (q (w 0x389c37386a6826f 0x2fc026842f0dde 0x4ec04181368277 0x1bbc030802911ce) (w 0xe642178e27001e 0x1bb41f483e5017e 0x1b9c02680770cc2 0x18605f866116a6)))) (q (q (q (w 0x13456a8d610c71 0x1842c6803f04ca 0x182041c0bf0b16 0x2f2a09bc04d1ac2) (w 0x23a443085b70402 0x239446988471022 0x238443c8a090277 0x1b9c09b86ed11ce)) (q (w 0x163401f82650106 0x20e37780bf0b16 0x29c209bc0191951 0x2fc29a80ef125a) (w 0x184026807707d2 0xe3c4e4418f8106 0x39ac0e3822f04be 0x32a4017801903fe))) (q (q (w 0x5d400485110e96 0x1334376806105ae 0xfa404186ef007a 0x13403b80bf0d52) (w 0x7fe538853483d3 0x7a4470813b10f1 0xb5c47386ef1412 0x1b9c0c786ed017e)) (q (w 0x18407a85348277 0x20c05f8dd30106 0x8d433440618276 0xbc11a8ab28107) (w 0x29402c853101de 0xfc35486ef1ac2 0x162c2c6866100f2 0x13403b83e9017e))))) (q (q (q (q (w 0x31ec29a405980c2 0x1e605f803904ca 0x16403c8dd3017d 0x1bbc49b8e5080f3) (w 0x2d4c5f880791c4e 0x16403083e9017e 0x1e6373804d00ee 0x1645f8808303fd)) (q (w 0xfa40308079017e 0x139202cc04d00ee 0xfc01c86a901f2 0x18fc7258d5680c3) (w 0x16f438d87331cf6 0x184713812d0dde 0x14d465e892b0a12 0x1144373804d17d6))) (q (q (w 0x2fc02c85830a66 0x18402a84f280c3 0x160c02685350a12 0xe0c747405980b2) (w 0x320418b80ce80c3 0xbf400c8f3080ef 0xc5c21189fc80f3 0x9bc0e081b50dae)) (q (w 0xd6c5fe80ad010e 0xe5c07882071e4e 0x16342c58cb50dce 0x13428880590d42) (w 0x3c58885111d0e 0x10546ca804d07ca 0xe0c2378b6e817f 0x2ffc470870711a6)))) (q (q (q (w 0x8540e088e911c6 0x38041ad80ad1a46 0x32d41cb80f1040e 0x164350858d0b16) (w 0x2fc31c8d9502da 0x105402683e5001e 0x199c1998e86815b 0x1d436d86d5083e)) (q (w 0x2b4376873104ea 0x1341f48cb50dce 0x16435084151622 0xbfc47340ad928e) (w 0x2464373805b0dde 0x2fe05684f7009a 0x9d41c782a5077d 0x16427b80bf0e62))) (q (q (w 0x1634026891902ce 0x162c01f80ad0fba 0xcec26f40bf8b1a 0x2b42c6804d07d2) (w 0x36bc21240ad817e 0x32bc22e84c308ea 0x2c02c8cb5009a 0x2b40398682817f)) (q (w 0x163401f80bf009a 0x352039c58b015a 0x9d403a8a4d08ba 0x2fc03986ed0e62) (w 0xfc350800b0dce 0x1642c5858d015a 0x1d2039c0ad1dfe 0x8d455340bf8c0a))))))) (q (q (q (q (q (q (w 0x3a1c077802f04de 0x2c441f48d95195e 0x2b401f86a100e6 0x13402c858b0b1a) (w 0x1da056c18700e7 0x5ea03bc1690a22 0x33e02c87310332 0x1dc02d806111cd)) (q (w 0x8b455384f280c3 0x29b402c804d046a 0x3c402b8061171a 0x2b4373853501ee) (w 0x18603986ef009a 0x394c350869f1bb5 0x2b4039805900c2 0x18476f8cec80c3))) (q (q (w 0x186203bc04d015a 0x18603b86ef00c2 0x269c369827b0ccd 0x1cc47298a03097a) (w 0xfa403080778a66 0x16405f8cb5015a 0x18603986e7009a 0x9cc2108f030675)) (q (w 0x307c21a40ad8c36 0x2b419d801b0986 0x14cc02c86ed007e 0x3dc0268eff14be) (w 0x14d407b89510a6a 0x2b4224833a815b 0x14cc3738059017e 0x1a0c0398061009a)))) (q (q (q (w 0x2b6030804d14be 0x1a8434f89550d05 0x1cc29a8059015a 0x2b6030804d14be) (w 0x3d6030804d050a 0x65413c80091959 0x31ea07cc02f01f6 0xf401d80f901de)) (q (w 0x1fcc63d40ef9406 0x1b9c37780ef0636 0xec02683e900b2 0x13cc21386ed1406) (w 0x297c05680f51dbe 0x16405f85330a6a 0x18403986e7009a 0x10d413e801a815b))) (q (q (w 0x130c23a8c1f0dba 0xcc40678699126e 0x246437380bf0a66 0x2b4398804d00c2) (w 0x1da030c07300b2 0x1cc056806107d2 0x32d402686e7017e 0x164058806180b2)) (q (w 0xbc13786d480e7 0x1cc4f7407794c2 0x1c7403b874b0dde 0x2fc0308d2d0d26) (w 0x251c02c804d0dce 0xbc1378aa680e7 0x107c27940ad94c2 0x1dc36d811709ee))))) (q (q (q (q (w 0x134696869304ea 0x1cc4a380590e62 0x13402c80bf00c2 0x44405640738dce) (w 0x14d46f2817b09e6 0x99401c804d1a5a 0x1cc02c80610d26 0x1a4c242803e80ef)) (q (w 0x24ac03b807300b2 0x1cbc64d406180c2 0x13402c80610b06 0x22942fd88ee809b) (w 0x173c38540599296 0x1ce3388bd280c3 0x1a3420083ff1731 0x22d44708ba91642))) (q (q (w 0x243403bc8e511c6 0x2c61308d32815b 0x1bb4026855d0159 0x2fe02688b4815b) (w 0x1692067cc2b10ed 0x12c41fc89bf1cbe 0x21544b28ee281df 0xda44f940f590f6)) (q (w 0x3e626d86e305a2 0x3ee4b28c390d19 0x23c0368bb309d5 0x1d4c5f987830f86) (w 0x133c3728297052a 0x2b209dc3ff0cda 0x124447040ad8dce 0x5ee1ff875282cf)))) (q (q (q (w 0x61e02689df0159 0x212443d82891b51 0x70656b8878831f 0x1bbc41c41e98b8a) (w 0x133c0f4883b1832 0x7a65d483ff0802 0x7a44378ad71079 0x22d4267818f0b8a)) (q (w 0x1bb40c3875519ce 0x7a6026855d015a 0x2c841af8093191d 0x23b443e884b10ca) (w 0x133c37781e91126 0x8dc2ae8ce7116a 0x1bb40268187015a 0x26ec0fb89bc815b))) (q (q (w 0x7a63c886e309b6 0x140414b829502f5 0x191c3b581e90dca 0x22fc50f87050c92) (w 0x375c44488b710e6 0x24ba0bdc8b31172 0x1c1414a8ccb0aaa 0x7fe43b88dd0e0e)) (q (w 0x2d9a100c6ef1315 0x802103c11b0156 0x1b9402581ff1672 0x7fe1ff84cf0b8a) (w 0x7fc46b8b3911f5 0x5ec5d481db1642 0x61c2ae8523015a 0x3d2056c6ed009a)))))) (q (q (q (q (q (w 0x385207ac87b07fe 0x3d607a8ad7068e 0xcdc6db890d009a 0x238c05686ed0dde) (w 0x2fc5908ba9099e 0x302443f417b8aba 0xcdc377817b030f 0x2b402686ed1b6e)) (q (w 0x23cc07d886a82f7 0x32c447985c50dde 0x2c845d484cf11a6 0x235465888f281f7) (w 0x2b1207dc0fb0bde 0x168c05584010236 0x178c4e78b211752 0xe9407d88d711da))) (q (q (w 0x2c8410385a28157 0x133c50f89cf12ca 0x240447785c5121a 0x2ac46c88f703b2) (w 0x8dc2ae80bf02f6 0x1bb402680ad074a 0x2542a78b668157 0x10042d085a513ae)) (q (w 0x133c47988dd10d6 0xe945908ba90e0a 0x1b6c31f84a7116a 0x9d403a86ef0daa) (w 0x2ac4d586a10e62 0x13405682370aba 0x1d450340ab8dda 0x36d4350873104ea)))) (q (q (q (w 0x1bb40558755066e 0x70a055c0ad009a 0x2ae02680ab0dda 0x140433b84d91831) (w 0x24c04a8bf3179a 0xa3c55a82b70356 0x222442d891d05a2 0x17241488c42815b)) (q (w 0x140c049809517e6 0x375443d88550a02 0x5ee2ae8ba881f7 0x10041ff8c1910c1) (w 0x1d5407d88e103b3 0x157411b80ab04ca 0x1bbc447817b009a 0x2c820bdc0bf0dda))) (q (q (w 0x1b942e48ba91526 0x21ac14781db899e 0x81a0ffc8f31106 0x2c842d085a30902) (w 0x153450f89cf1752 0xe9411b81ff0403 0x5ec56a855d11a6 0x2fc05582650dda)) (q (w 0xea2055c9470dde 0x5bc4d9417b9912 0x152c27483db00da 0x963b88789004a) (w 0x5be1d48217063d 0x5bc16780250ed5 0x39443c828f156a 0x41c3b887770f2e))))) (q (q (q (q (w 0x159c2b584cf05a2 0x7fe083817a804b 0x100407c894f0a05 0x34146c640f987fe) (w 0x97e77a8c18840f 0x13fc5f984d5108d 0x212a137c23713ca 0x2392139c86516f6)) (q (w 0x234c2b5827304de 0x5b403b88e112ca 0x14d46a580d7001e 0x253419e8341067e) (w 0x8dc055804d0dde 0x243426782651b6e 0x3c7a03bc0bf0dda 0x87c585426f973a))) (q (q (w 0x1f2c5d989d30b36 0x9ce2b58763123e 0x3ea142c6ef1811 0x1bbc267850103b2) (w 0x13437680bf0eaa 0xc01240fb846e 0x962b3835f1832 0x238407d887910c2)) (q (w 0x1dc3aa86ef11a6 0x148c11b86ed017e 0x6c4254807280ef 0x17343ab87a5123e) (w 0x1b9404980950b96 0xd7c1478a0f056e 0x323409d407385a2 0x259477a82730a06)))) (q (q (q (w 0x19b44ca8d6d13ca 0x3ee26785ef0b8a 0x23bc2e2804d0509 0x1ca4589413b91ee) (w 0x218415989f283b3 0x140c37783831c36 0x26543468ef504e6 0x234c47184cf0cda)) (q (w 0x36dc26788e112ca 0xcdc44b8895121a 0x2fc11b8265067a 0x2ac37681d900ee) (w 0xa1650486e484cb 0xa966db84cf0dde 0x21dc3778d2510bd 0x218c1478da88567))) (q (q (w 0xbfe43d86ef05af 0x223c28186ef01e9 0x26544f28ef504e6 0xacc17f89650cda) (w 0x133c0268755046e 0xd1c44940f59b6e 0x223a07ac2a501ea 0x243403b80f515aa)) (q (w 0x2fc13280ab03b2 0x2b5409d40f58dda 0x1dc07a889510fe 0x1bb413280ab03b2) (w 0x3d62b58c1a80ef 0x4ee46a85ef11b1 0x1dc0ecc04d0cdd 0x996168888e80ef)))))))) (q (q (q (q (q (q (w 0x17144c542a590c2 0xd7c44642b391f6 0x10c217fc87710be 0xd5468282070a3a) (w 0x1de3738076862f 0xc664728d5311cd 0xc6e4728a851059 0x217a18fc35f10f1)) (q (w 0x2ea2199c8771a4e 0x24c638435b8ace 0x18a21b4c7770ea6 0xa1c62143998ce6) (w 0x1aec2338c8887b7 0x2ac61e44158d7a 0x9cc07c441f80ee 0x1a3477a89e5035a))) (q (q (w 0x23844ca88610cda 0x22d420f847f11a6 0x2434376888f009a 0x2b207cc6b50dda) (w 0x19b412f80350ace 0x21cc444885b1226 0x2b635a88b3116e 0xcce46a85c50665)) (q (w 0xb5e26782d710f5 0x6b44a782731641 0x259477a868d132a 0x9ce33684cf0b8a) (w 0x1f5422181f501f5 0x1b9414b82950eb6 0x2594139885710aa 0xb5c33685c51dea)))) (q (q (q (w 0x1e5207dc4cf0666 0xfd408383270126 0x1734039803103ea 0xa3c1688c430b96) (w 0x21ec44888631daa 0x133c07d85ef0276 0x148c07c86b5015a 0xd6a039c6ed009a)) (q (w 0x1cc47140ad8802 0x9ac0f487b280e7 0x30c410e823f035a 0xd7c55a87c115ae) (w 0x21041438d6910e6 0x22ec42d82d119ce 0x22cc45b8dd71112 0x239207cc04d0a46))) (q (q (w 0x63a07dc0731ad2 0x4ee26788ef19ce 0x61c6738a091885 0x3e409d85c5009a) (w 0x238c03986ed01f6 0x22ca039c6ef11ce 0x9cc43040f98666 0x238447180f9116a)) (q (w 0x1ad448683370eaa 0x13437680730dde 0x26ac6db818681f3 0x1cc377833701f2) (w 0x1ce0ec804d0dda 0x3e644782e71059 0xfd207dc0e50649 0x1dac3ad83690126))))) (q (q (q (q (w 0xe0c372413b8ede 0x23ca0eccdb7031f 0x2dcc6e941e98566 0x1de03980770156) (w 0x4ec3cb80e502dd 0xa3c15b80930eba 0x175c0128ba88157 0xc7c55a825f035a)) (q (w 0x234c43c82d1015a 0x21445a890d11c2 0x13403b80730dda 0x1cc56a888f0a46) (w 0x39ca012c6ef10c2 0x9447440738e62 0x9605f88d31672 0x6b41b880930579))) (q (q (w 0x3bd44dd83690ea6 0x1c1a03bc28f147a 0x239a056cbc51df2 0x344440d4025804a) (w 0x96373802482df 0x23a210ec1570659 0x30fa11fc0250e56 0x8fc012872f0e56)) (q (w 0x4ec0198d6e84bf 0x133c62185c70b92 0x171452881868067 0x21f45d18892830f) (w 0x1c120c3c18711ee 0x7a420781871c5e 0x9ae3658024830f 0xa5612f827391d2)))) (q (q (q (w 0xe5c39386a11bf1 0x97c14a80250b06 0x160c72e8632852f 0xa544708641004a) (w 0xdcc09242b38dda 0x17243ba807703f6 0x76c3728bc5015a 0x23b414784cf0bde)) (q (w 0xacc45c887d10ca 0x61c1c787270cd6 0x97c37682370d6a 0x13438080250b06) (w 0x1b5203bc295052e 0x1a84393824f0476 0x2392092c701030e 0x5d403b81251572))) (q (q (w 0x97c14a82970dda 0x1de02680250b06 0x2202092c5c51a49 0x23e447888691bfa) (w 0x13414b8077117a 0x2dca03bc6ef0dda 0x9ca0edc0250b06 0x5441d641fb847e)) (q (w 0x93e3258c1c847f 0xa5641282eb100d 0xa5e32386490edd 0x14cc29a810d0d01) (w 0x1b4c36d822f0b7e 0x160c03a84bf0d3e 0x76c01f4075804a 0x1d4472410d80ee)))))) (q (q (q (q (q (w 0x97c52886ed021a 0x2cba03ac8e303f6 0x4361af80250b06 0x21e416b85c50505) (w 0x1d437686ef017e 0xa3c086889283b7 0x26b440a410d90ca 0x9f44c8821d1096)) (q (w 0x2194147804d1172 0x56c1c8887d0dde 0x9437681990d5e 0x268c214421d807e) (w 0x69c2fb8c450572 0xa3c2c1821d105e 0x664357866b10ca 0x1bbc08686ed11da))) (q (q (w 0x87601f802510fa 0xb541df827d105d 0x1bb4357821d0586 0x4341c8815b0332) (w 0xfc43e86ef10ca 0x97c03b802503b6 0xd4c0c3407780ea 0x7ec02686ef0e02)) (q (w 0x160c12f80770dda 0x1c9a086c075004a 0xaf20c3c69f076a 0x325c02885d51b3a) (w 0x171c2e487530126 0x1b940568bc5049e 0x61c14784cf11ee 0x23b408686ef10ca)))) (q (q (q (w 0x1340ed88b910fa 0x1bb40ba847f03f6 0x942c1825f00ee 0x274a028c8e700ea) (w 0x2ac03ac46d08de 0x1fa45a084831dea 0x2540498bf31752 0x325415b81ad0356)) (q (w 0xd7c168828f020e 0x22fc44185ef099e 0x1de43588f31132 0x4845a480dd0afd) (w 0x171c2e487531d4a 0x1e043ba87910dca 0x1c3472380768157 0x3c6429180778b32))) (q (q (w 0x9439787330e56 0x155401940dd809a 0xb441e6870716ee 0x2254019cbd9051e) (w 0x240445d88ef10ce 0x3c6437680dd10fe 0x1cac399872f00a2 0x1aea06ec04d004a)) (q (w 0x2b2086c46700ea 0x2ae5e284cf0156 0x160c5a986ef01b9 0x1d4a06ec051004a) (w 0x4343b5813b0526 0x3b9c13b83be821b 0x28f4665810d0586 0x36433582151dea))))) (q (q (w 0x4641c8815b0332 0x21ec42a85ef007e 0x2bc13988731baa 0x3c6413586ef00ee) (w 0x148c02686b50dda 0xfa086c0250b06 0x332c05541218332 0x942cc870d0a46)) (q (w 0x24dc4708a090c42 0x1dc6a1810d017e 0x3c6435a852304e6 0x942c186ed0dde) (w 0x14406e804d04d6 0xef 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1080933733517140009),(3,2804229396314603143186),(17,1144050660432199899),(18,17114595547),(19,224855228514332),(25,326702977407707832354353254663607426703415),(27,222656339492894),(32,6308405267),(34,139104396075233),(38,17114554581),(40,140204377456859),(41,106663500767381),(43,12215083159),(44,1080990367828877417),(47,954852741670437013),(48,77380587588830130530107572),(57,9408924974309583626430),(58,7315562573),(59,9408956490709807865969),(60,72846340826355751168843929),(65,138554573168844),(66,140204713058539),(67,129758010237125),(75,10256813081834014621720),(81,1144051209986597076),(82,122607761555607),(86,213313645322325),(87,9445881512851785916591),(88,8781505959233354866731),(91,76171182126842490926104644),(92,129758144454851),(93,2693476858882863341588),(103,67706930285913130943316006),(106,986405429940093114),(108,8670983146620136554655),(110,1157565308611551353),(115,68725651382341),(119,18777536198219979175987012532118757404),(121,873801142920011931),(122,53331817324575),(124,105564391546937),(125,698225385164836807970390245394),(128,1270046982970499095),(131,382841706615603229),(135,1008916276217372744),(143,8523096095),(144,77380661366790980715946158),(146,481941790480883767),(148,571987942693027871),(151,75263491403740715653734536),(152,7969853728537095381128),(154,123153826062439),(155,574473699432974590558946533529),(170,1121528813467279513),(179,126457259958377),(183,9297978751853001187387),(186,1049465171914481850),(189,279798025736176294664358576156),(191,1062978718233215141),(192,102266125508775),(196,13691789370),(199,100067638526034),(203,9445746396066469241033),(205,4706088536082561941140490478174344),(209,495453140527947811),(212,508963939410108451),(217,5963285945831437142467741565132808),(223,9187518980837935972488),(224,102261158723637),(225,136904634491092),(226,8634112159975964926046),(228,1144046262452797502),(233,292763116193030185),(236,1053968768857178194),(238,1787985683558973458),(239,8633941017688607113310),(240,139653010849862),(241,7822284278447064465472),(244,76170960747892609088143484),(254,959377234703098004),(255,279800141430197137805823901726),(256,4612122919273994125358),(259,594281344819616400200514977928),(260,1058459173606678686),(263,105564391481393),(264,8633932013241286017178),(265,128655344124075),(268,1342130966160039973),(271,508967238012370989),(274,11476992165),(276,130857655943341),(281,596759038582046463027678879880),(284,35737886384167),(285,1941629),(287,5841571669986556092340422500909080),(289,954868686334099608),(294,574473698252265855907775398024),(295,68727060734029),(296,633898146602654634422681567400),(297,1342132618984276011),(298,129758144225455),(299,129758144315567),(300,1004412131129745566),(302,9445818463005819003055),(306,105561236906039),(310,105565599031351),(311,18777576770468942445913939318180921372),(313,140754602909820),(319,70124486763723117825433736),(322,837769598329438290),(330,7084306412612870471737),(331,1783494179231195164),(338,105565331071033),(344,31435871780657390867111959),(354,616564265748172723577484288193),(359,35738087776281),(378,139654084771951),(381,737844302125247436383641051155),(383,8265006138417130242111),(384,684593876363026482),(387,8486367065098930667583),(394,139654084772064),(395,5030631863050433881539118833909929),(396,136355549610089),(397,136355549347945),(404,136904298897604),(410,9445746397715199697053),(412,8191340774156913901748),(413,13691740341),(420,16980213953),(425,633902378027445689815859151030),(426,14228742341),(427,9298230999066430881948),(428,1135009372759793820),(448,7121285486198861906070),(449,12215287859),(452,77378373727311667630825632),(460,279808000517944802415974006812),(461,9408852888124015198361),(464,16711901396),(467,279807698175895011507852288063),(475,8634112159975696490590),(485,12027736557651680100423),(486,562985691710423069),(488,119860593516741),(493,53881774465077),(494,562996688169050185),(496,65289410719595254227607702),(504,1053968769528283263),(517,122608969900226),(522,2292184664666115976777690148749340),(523,2271887396154256138207128837144584),(526,100064081854523),(533,959374476729319477),(543,264946674347497482404600463388),(547,140204713017569),(553,72846340749793457857699976),(560,9150157052351189786665),(561,45084674809881),(562,53332622811205),(563,5704917069),(572,1085498367852109997),(584,109959283810407),(585,8560262141533687939208),(589,76169411041232688092758165),(597,563003286044123209),(602,8634085116382598930465),(603,31435871623017108714364936),(617,216059739791394),(622,218259165700130),(637,10625756950164750401559),(638,864793395251576885),(662,423388948615307290),(663,1906771832616264286537480967405586),(671,436900847008981065),(685,9445746397715535241369),(711,139653010940122),(713,9372026984762097533151),(718,113262651236539),(728,72846451614928575923609761),(745,959373384130699413),(752,572015983460925478),(753,9298212978621948969053),(754,129205435490429),(764,126457260343401),(767,508942496181977135),(772,105561639608375),(780,864793395251806360),(783,139654688751808),(785,4685963945909642813490),(788,2878034374362090684444),(790,737845512822170671365331714087),(791,128651384201310),(798,1040442578087477443),(817,1071985916682657962),(823,16913268948),(839,38085258972482823352860702),(846,1153061708313116735),(853,8855491124150650011712),(854,571992890495352857),(864,4169450606598088564777),(865,1058472919582498986),(870,16712024256),(871,8855491103258720591966),(872,123157517164603),(907,136904634532052),(913,31133492747287097298370578),(924,69826169856097),(926,1008898684031033397),(937,213859441066002),(939,216058464321554),(940,216059135492124),(941,218257487577106),(942,220456510832658),(943,222655534088210),(944,220457182003228),(945,224855362748446),(948,3252489),(949,213310356422684),(950,4686036005705724207134),(951,217708402933788),(953,222656205258780),(954,3186987),(955,213860246470686),(956,65289410679062857581273236),(957,217708537167902),(958,314474552046647362073450242092),(959,3219749),(962,126458065911902),(963,3252501),(965,1541641414099589639752234892959762),(966,153387106943006),(967,85216312385589),(968,3186971),(969,3219739),(974,3318049),(975,3219787),(976,3252517),(979,1153060609002791125),(981,3219805),(982,3219821),(983,1346600480524247074),(986,31132533394994226776055830),(990,23576414949485369715179550),(994,314474552046647362073450184748),(995,3252549),(996,213310087823369),(998,3187015),(999,3252551),(1003,38388006895684299442733100),(1005,106663836426386),(1006,117111143178397),(1010,140754468872373),(1011,508942495980642345),(1013,71032472549158379721228440),(1014,828761848514101396),(1018,33854018603831621241389086),(1019,1035937873579065442),(1021,4464575990479360286761),(1022,959374476527984693),(1025,819738698890780713),(1029,7822284278447064383547),(1039,4575283480918569091100),(1043,70727768735069863544283186),(1057,981883681323606068),(1128,139653010899039),(1156,9372081028500267262046),(1157,112161730027669),(1158,136355549855849),(1159,1116998272918429749),(1162,864791195288543289),(1163,986394983572717723),(1165,65288746528717261354745992),(1167,215509513912350),(1168,2877989338365145890834),(1169,31132717844420014532444178),(1170,986402131136774339),(1171,69826370822199),(1172,9408924951216685138086),(1174,139104127639708),(1176,210472778704296257388619669522),(1177,960675323987496034489292357664),(1178,14351949731601798414357),(1179,13691789493),(1180,30830043577578349324943378),(1181,1058467972921122988),(1182,98532140231007493773918274),(1183,130857655681180),(1184,463910897484898329),(1185,16980213947),(1186,139104127639739),(1188,3800308533151081578537),(1191,3800380596242677555223),(1193,140201558532283),(1195,140754468577483),(1197,132507192058014),(1198,1071985917487964323),(1199,30789882552339),(1200,32439351549988),(1201,6912958543),(1202,468430992672702543),(1203,8389402715),(1204,69825498669118),(1205,118761551667395),(1206,14227636244),(1208,77380144655278989221634208),(1209,8523751503),(1210,8523497551),(1211,468421095658692678),(1212,8523472958),(1213,118761551667401),(1214,69826572509246),(1215,139104396091548),(1216,8523489359),(1217,69825498570784),(1218,8523620414),(1219,69825901346895),(1222,53332488708122),(1223,508960090515644448),(1225,495453140528414793),(1227,69825297129527),(1228,69825498456119),(1229,69826370871351),(1230,69825498406967),(1231,53332488708128),(1232,72241877839983394625495176),(1233,77380144799411770624581785),(1234,68010047216050380687458440),(1236,2693463348083981230100),(1237,16980517057),(1239,56631157735497),(1240,1153045213624926303),(1241,544971292999589924),(1242,46733808017433),(1243,252230719546564633),(1244,9445872513348911431893),(1247,4169450606599229481008),(1248,4169459615997977436233),(1249,292766415130648598),(1250,138553498181652),(1251,8523726945),(1252,1035933479895220392),(1254,16040058974),(1256,69826572542046),(1257,6174711876),(1258,4169459615997977174057),(1260,436900847075991577),(1261,279805884750127966435708051464),(1262,508960090515800137),(1264,66524144902180),(1267,68009936495060139323367560),(1268,76775645045663053291151562),(1269,69826572509278),(1270,51683153862681),(1272,56630352355350),(1273,31132717844423863964196914),(1274,4464607518426470539319),(1275,69826370871355),(1276,56631157809225),(1277,69826572066863),(1278,65288783480752204265234568),(1279,23576045938027306682605586),(1280,139104396091541),(1281,128656686538949),(1284,102266796671027),(1285,864793395117564060),(1286,77380661380308926557708457),(1288,292766415130648614),(1290,9371950397727291424942),(1291,83419239239165634297397269),(1292,53331817521184),(1293,8523333663),(1294,8523276319),(1295,8389402653),(1296,56631157661718),(1297,1153060606452269211),(1298,6308798531),(1299,1135039063197196380),(1300,864791192536858683),(1301,14462756321575989264414),(1302,69822948237338),(1303,855785096552431639),(1304,72846562326919315621159088),(1306,119860995194963),(1307,1071985917353828522),(1308,69826169856094),(1309,8302034751047589240992),(1310,495453140528062499),(1311,68726725288027),(1312,105565599555694),(1313,60755311598650549368701076),(1314,4706090994732827617749172052443158),(1315,116560313409685),(1316,1153058407294771353),(1317,8523206504556082290853),(1318,9445818464106941358256),(1319,1008926177526521949),(1320,8389533803),(1321,6308978758),(1322,8523571270),(1323,418865555228213277),(1324,69825498431519),(1325,499930348655099951),(1326,97926828689898649003040776),(1327,117111478722713),(1328,132507057873052),(1329,1085497268340605086),(1330,132507192090782),(1332,2089014),(1333,72846340934452039373889689),(1335,9445818463007429746864),(1337,918833841128644764),(1338,614091105568215146606508966081),(1339,4706088540918339015584700628803736),(1342,76171182144862936817508547),(1343,1071986469458288813),(1344,123159933067357),(1345,131957099831405),(1347,65289853509024612403929224),(1348,65289853509026811628535944),(1349,69825297080375),(1350,864793395251372126),(1354,1144019870682701883),(1355,126458804101314),(1356,1058468521871622306),(1357,1085498367852232860),(1358,8892402629444485013660),(1359,131403384914083),(1360,4464440855001540362265),(1361,819747501359702073),(1363,72846562344929316084162736),(1365,2064476),(1366,1071985916682657955),(1367,292766415130648624),(1368,8560293671679284551816),(1370,279255616248537126),(1371,139650191310907),(1372,1148550411030372527),(1373,105565599555647),(1374,1315105519970877477),(1375,864790095776915513),(1376,32039412254177979615526942),(1379,15034171487),(1380,22971951954095916701679640),(1381,140754468577477),(1382,2039862),(1383,572025879736836155),(1384,69826572148783),(1385,873797844385079445),(1386,140204713009345),(1387,53881573171253),(1388,2089062),(1389,14630527071),(1390,27505866598602031528951835),(1391,31133492661720353645772818),(1392,140754468872341),(1393,2039910),(1394,58830784970802),(1395,571989592027619350),(1396,1121523865665151129),(1397,508942496181952553),(1399,72542633546349554229035062),(1400,8301994184006326198322),(1401,2271870064389243246587864055808030),(1402,53882177216562),(1403,58829979541554),(1404,1765463286167887918),(1405,1085491219281748149),(1406,109962438058089),(1407,58035302102285563032125462),(1408,69825297129531),(1409,213860716535842),(1410,9372026958920352137279),(1411,1765463285496799278),(1412,959374484983709749),(1414,9445872513348911407290),(1415,2089080),(1416,128657827389637),(1418,164382223220766),(1419,3837283095438514528281),(1420,31434764786843090300485657),(1421,382836758209249309),(1422,28714792440736857998065692),(1423,436884901942722591),(1424,6308929558),(1425,1071986469458256035),(1426,136897720999995),(1427,8855473088856519852091),(1428,69825498677327),(1429,50583239565331),(1430,92367097372725),(1432,9371810782839703584831),(1433,113262651236535),(1434,33852911673072115048087580),(1435,69825498619926),(1437,98531217803721369717325846),(1438,1080956278068961333),(1439,8523669583),(1440,7449755727),(1441,4686035994707587719221),(1442,77379554463061318086918296),(1443,2064621),(1445,22972025781609006702493714),(1446,188186835424369474582719201298),(1447,2804103279580172009500),(1448,4132561623149539852316),(1449,129207516225743),(1450,16710942774),(1451,2039934),(1452,21104029974469335514477812982061695000),(1453,54429584105508),(1454,29017651170518961221894172),(1455,292764765326123033),(1456,382835108740407321),(1457,105561236906037),(1458,283757564930498568),(1459,23576414872910430543773720),(1460,1499238),(1461,69826572574774),(1462,14630756449),(1464,6862873395893990015009),(1466,68726725288013),(1467,562984042241605677),(1468,37056611910404247012571990770710708360),(1470,130857723322411),(1471,265743167897444377),(1472,572025876515373112),(1473,418867204697006109),(1474,81917374799922),(1475,972894621258915890),(1476,105565196853305),(1477,986394981894955163),(1478,98966449619093),(1479,54432134479939),(1480,77380144857966262831554733),(1481,53332622811168),(1482,2576106208444534757723646439161880),(1483,14698496159),(1485,3579091738697908314141),(1487,4685738737890257944601),(1489,4612231016109069262903),(1490,810733705035440277),(1491,8892344072205176938656),(1492,6308929606),(1493,131956831412335),(1494,34088820318250),(1495,1144037462735388731),(1496,6308831299),(1499,959374484850303128),(1500,77380144857966264442167465),(1501,13624737989),(1502,118761551651016),(1503,8389484589),(1504,8388976677),(1505,4095645589514247020552),(1506,8389533741),(1507,1058448727910678691),(1508,123709353992393),(1510,495453140528382022),(1511,495453140528382025),(1512,29017208394613598349262876),(1513,4464621033074113126441),(1514,69826572542014),(1515,69826572410959),(1516,8855301946572114747451),(1517,69825901322319),(1518,75263934175139728844816520),(1519,83569393803297),(1521,9445854494552757969056),(1522,126457663250629),(1523,72846340934460285912662152),(1524,382851052867067929),(1526,140754468511931),(1528,16980213941),(1529,3800349060048760324114),(1530,75264524574546076341141640),(1531,463915846495297561),(1533,119989688071918282883874857),(1536,140754468823227),(1537,62129588461641),(1538,4685981960860727042096),(1539,34155991619645370628620324),(1541,571987942693027887),(1542,122060489220301),(1544,508960090381574217),(1545,69826572460111),(1546,544982287713189913),(1547,69825498406943),(1552,1751970081485447198),(1553,9187564034978299257016),(1554,69824491937865),(1555,35737819324447),(1558,4058752127208774164559),(1559,1058450378587496602),(1561,481942341645885481),(1562,68725584338964),(1563,8389353557),(1565,30789882667043),(1568,218259971137554),(1569,6577365042),(1571,9445881505703953752254),(1572,6510305302),(1573,8523571262),(1574,463922443565129759),(1575,213307940339721),(1576,8707921618526691352629),(1577,77380144857966264442429647),(1578,8523571222),(1579,8892402629997261094961),(1580,8892402629997260054577),(1581,69826169856062),(1582,8389353501),(1583,6510305350),(1584,56631359135817),(1585,69826572542043),(1586,1062978720179380399),(1587,1121528812863496361),(1588,9187564039926101582008),(1590,1144046259231178855),(1591,139103993340097),(1592,5503574038),(1593,69825498677328),(1594,69826370871327),(1595,131405465313438),(1596,139104396083425),(1598,544988885588361241),(1599,932356736383549611),(1600,4543787174429467893747834472808596),(1602,8523726939),(1603,130305551278274),(1604,34155032438498081972142108),(1608,1040442028197167250),(1609,8892344072204908503200),(1611,5704826902),(1612,3579096243395906486328),(1613,9445818456959444754633),(1614,140754468823221),(1615,140754468872379),(1616,15906472092),(1617,1067465274222354596),(1618,1062978718233223331),(1619,23576045938032805247467550),(1620,70126184012814281074090120),(1621,58337459986447837324140680),(1625,56631157760073),(1627,1013424828613927093),(1628,4169464120144743088184),(1629,490928097672495149),(1631,72845197051658138817970329),(1632,382836758209134617),(1633,69826572116015),(1635,490928097269751840),(1636,562985691307679776),(1637,8389304349),(1638,51682549948447),(1639,69825297268767),(1640,4686035994707789045816),(1641,29017651170518961221894165),(1642,572013783632461897),(1643,69825901322313),(1644,30790016999444),(1645,1013427027637182645),(1646,140754468872427),(1647,572010485097439287),(1648,59929893904416),(1649,116561924382917),(1650,878300893853974677),(1651,140204713058485),(1652,7859218298442515480729),(1653,1071986469458370723),(1655,9187564043775398912153),(1656,9335011876332646129820),(1657,69825901371471),(1658,46732935602201),(1659,810737553594581141),(1660,69826572542049),(1661,100063678767145),(1662,70125113998057619821199513),(1663,574473699432992604957456220296),(1664,1071985916682657967),(1666,131956429430987),(1668,102265051635863),(1669,7084387493899240202298),(1670,100066833408057),(1671,2576143350272859847990536810676254),(1673,70126220762172394527023240),(1674,8634062623128440471701),(1676,873787398823288983),(1677,123159329726664),(1678,9187383865151929393300),(1679,101716705083529),(1680,114905475432540),(1682,53881573171255),(1684,140201558548671),(1685,77380144848943669944123561),(1687,72846562344937564031951017),(1688,9371999958213174616116),(1690,873787398487720084),(1691,68726725238869),(1692,864779649745617045),(1693,9445602261084432310432),(1694,3800470672084522426409),(1695,139104932946113),(1696,139653682085999),(1698,139654083764327),(1699,8707921659766498492578),(1700,1013427027838517396),(1702,1139541563380416668),(1704,756674562896650293),(1706,35737684877331),(1708,1144046262788341919),(1709,9335137999664885350570),(1710,1062978718233223323),(1711,126455112474729),(1713,8486403093893734875190),(1714,38387527320874626991898654),(1715,139104395993275),(1717,13691789499),(1723,123709353566356),(1724,105563922088088),(1725,9372081028500267327591),(1726,9408924972110560370878),(1727,161083554103324),(1728,633898146676441610717519790248),(1729,873803341943267476),(1730,9371954865034578108441),(1731,139104932995253),(1732,382851601817575453),(1733,1157548814259364036),(1735,8560212598639050645640),(1736,8892402629445357707420),(1737,959374476527968306),(1738,128657558904986),(1739,72846303896839356083912840),(1740,32439150133274),(1741,1080990369439539262),(1743,138552223940788),(1744,1080992568865448033),(1745,8892402629446632571036),(1746,139104395993269),(1747,16711942336),(1749,15033426015),(1750,41210124826677110246065858751696650388),(1751,9408924974858399916207),(1755,15705358435),(1756,15034122365),(1757,1080990367828803655),(1758,1144046261780742239),(1759,1035951068121186399),(1760,1144052858850607199),(1761,1144046262452797534),(1762,76775275948622850221391954),(1764,128658296529007),(1765,105565331120222),(1767,1053968770064703592),(1772,436900847075991583),(1775,34088820318234),(1777,72846562344933714600403120),(1778,102265185853589),(1779,1144037463138140328),(1780,436895898602479645),(1782,7600900822769125843102),(1783,105565331120191),(1784,138554573144173),(1785,127006478950494),(1787,138552223989946),(1788,16108044413),(1789,153824911901540238392472745097629421240338),(1791,8855473085557985108026),(1793,633898146676459625116834734236),(1796,1144042963649233000),(1797,139650460467310),(1798,72846562344933715607232688),(1800,959373385405841557),(1801,972894630520987810),(1803,122060489162949),(1804,100065759666233),(1805,100067638714425),(1806,9371765743541136859193),(1807,463924642588319785),(1808,824258248618221716),(1809,1080994218401947820),(1810,129207717552335),(1813,837753097467387927),(1814,824258248953856148),(1816,8486511150049094524990),(1817,1135039063198007508),(1818,71939277558298949392384158),(1819,71939388288306286689861830),(1820,1080992568865448047),(1822,105565600006207),(1823,9150593983987880329397),(1824,138553499222213),(1826,56630553681942),(1827,8855301948775836131449),(1828,9445854489604955381913),(1831,8633941019887630368831),(1833,131407344656581),(1834,128658296528990),(1835,105565599555678),(1836,17046552670),(1837,810717760304193591),(1839,279803768207655981692475416604),(1840,72846488535439421625344175),(1841,1085480772847411358),(1842,1144019870952112222),(1843,9445854489604955480217),(1844,122608030015637),(1846,7859231816388424515733),(1848,9445746397714729656473),(1854,8892344072204908503199),(1856,8781713157804248031390),(1857,14351972229807048187922),(1858,77380661380311125581226160),(1862,9371981919625543467102),(1866,8855473085561676226654),(1867,819738703185780789),(1868,102263104979009),(1869,1080992568865448030),(1872,9371765728147973849170),(1873,1121528811856863385),(1874,90068884536773368699174938),(1875,67706930285913130943201306),(1876,8486322012608304758866),(1877,698225385164836807970256019474),(1879,76775645059171102991540426),(1881,1008908579635978298),(1882,8264979084377934274623),(1883,118761551274137),(1884,633898146676441619514552549552),(1885,9371810782839703797886),(1886,139652204838995),(1887,120410080534679),(1888,594281344819634416248291901576),(1889,8486367067297953923135),(1890,9298167936026860560442),(1891,8855274923878597517424),(1893,418870503231848477),(1894,123709353795737),(1895,7379562422875380580415),(1900,76775645045663053291045066),(1901,9445854480807251943593),(1902,113811936993429),(1903,1053962722549907605),(1904,76775645018617812804952158),(1906,1080962877890748475),(1908,255045571884759093871313739806),(1909,7822239241349198676025),(1910,123709756498079),(1911,8191340774156578226328),(1912,117111613096084),(1913,8707921675710759395486),(1914,60480119693379),(1915,873798943896707223),(1918,100065759445074),(1920,756688308402659385),(1922,123153825620023),(1923,105563922063512),(1925,75263934175138629668774024),(1926,8892344075503443386521),(1927,1058448727709048926),(1928,139104932995259),(1932,1148547112294269115),(1934,4169459615997977174063),(1935,18777576763039185889032050067512737820),(1937,139653682086112),(1938,83569192640567),(1940,139654083698785),(1942,9335115465171859439803),(1943,2804229396314603225116),(1945,382835108740366361),(1946,1121520017173127321),(1950,864791196093898877),(1953,14966317118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219a055c0dd04e5 0x2254477887f0066 0x29fc36a40339176 0x17941ce40bf8cae) (w 0x1a4c39380bf01b2 0x3c640ba804d0066 0x2ac01285830dda 0x14406e80770dde)) (q (w 0x239434981208067 0x942c18033015e 0x2d4c02880dd00ee 0x239c02880250b06) (w 0x18bc47540258dce 0x106a019c55d004a 0xcc47240118022 0x47408d82b68067))) (q (q (w 0x371436f8e1e809b 0x21b441b86e911ea 0x17414f4051915e 0x363a03bc2e3051a) (w 0x55c52140ab880e 0x293c47440af8132 0x946a380b7017f 0xc5c37983d708f6)) (q (w 0x12e404d8517086a 0x292467480cb0ef2 0x9c41dd83b9007e 0xcc41a3801904fa) (w 0x2de18680af0686 0x2ae40f48a4f144d 0xf412d8591127e 0x145c37981cb004a)))) (q (q (q (w 0x33a40658779057e 0xd141a380191a3a 0xc341a183310302 0x104400580a681b3) (w 0xf412d8a4d1d82 0x10e206ec2bf0396 0x6f42f4803f0972 0x37600c80bd01ba)) (q (w 0x12e425280330b1d 0xfc49f8a4d062e 0x1bb40de85e70bd2 0x29241a183310302) (w 0xef406e83451902 0x6440ea816302ae 0xce18689370552 0x128449f8a4d1c65))) (q (q (w 0xfc25c8e41086a 0x1644393410d8302 0x6ec12d86f3004a 0x3204019810d007a) (w 0xecc1de8a4901ba 0xd1c00c816302ae 0xd141a18331126e 0xc3415481d50322)) (q (w 0x36401c81ca8067 0x32c15f82a90322 0x2a9a06cc019061a 0x12e43a4843508f6) (w 0x2bc1d1803f077e 0x179c2f48d8f001e 0x145c06c86ed037a 0x34740658779057e))))) (q (q (q (q (w 0xd1c00c81d50066 0xaa40c88331126e 0x23443884033861a 0x17ac33584a30a66) (w 0x3a057c409040e 0x2bc01f80990156 0x64449b86ed11d6 0x33a4138827d0552)) (q (w 0xee43bc85170196 0xc3400c803303da 0xfcc64b88b48157 0x2640078d8f015f) (w 0x2a5c62340d98112 0x1bbc053800b016e 0x33a405580d9007e 0xaa40c883b10776))) (q (q (w 0xee40658271126e 0x64186803303da 0x3c2028d8e8017 0xfc00586f30136) (w 0x33a406580ab01b2 0x9c41dd83b91492 0x24dc0c8803303da 0x2e18680190552)) (q (w 0xce0c881b703d5 0x11dc49b409b814e 0x64055c439086e 0x293c29e88ce816f) (w 0x234c59b88ea81b3 0x144428b8089116a 0x436527870681bb 0x43446e8c49119d)))) (q (q (q (w 0x144428b8089068e 0x234a06ec0dd004a 0x23a208dc8c51892 0x12e421a410d821a) (w 0x9c40f641218812 0x101c055413b837a 0x344c06e8099001e 0x266306830d0032)) (q (w 0x26401f8409016d 0xc3400c860d0276 0xf8c49b409981ba 0x9c413f40ab80a6) (w 0x10dc202803f014e 0x1c404d80530156 0x2c06e830d0032 0x64153824c80a7))) (q (q (w 0x55c3bc8099013a 0x26e06e830d00a6 0x33a404d800d19fd 0x64029803b02ae) (w 0x432029c09901ba 0x26e1a383551d7e 0x29e26780d909d1 0x234c0538c491161)) (q (w 0x26c2198d051d7e 0x184c04483471476 0x2bc02d8937027a 0xc3400c81570ef2) (w 0x26e02980dd0112 0x2c82011c0250045 0x46a055c8b511a2 0x26c4fe80b782c6)))))) (q (q (q (q (q (w 0x374044830d0032 0x26402986150046 0x2dc3bc409b94be 0x8c06e8089061a) (w 0x2de04c80530c2a 0x8c04486ef0155 0x297c04c80530c2a 0x2bc21940538136)) (q (w 0x6406e8a5f0112 0x2641eb896c8133 0x2dc02d8053196e 0x5743bc405394be) (w 0x26e186807b0133 0x2ae2c880250b29 0x2be0c88cab007d 0x55c00c89a50155))) (q (q (w 0x231205bc05307c2 0x36645a84eb09a2 0x29c2d18a4f117d 0x10cc1eb80d881bb) (w 0x125430686150046 0x16c05b8ab1093e 0x6418680d100fe 0x13fc62f40b780a6)) (q (w 0x234c06e80a71162 0x16c4d280a78236 0x6418680d100fe 0xd1c02983e10286) (w 0x65413b8cfc81b3 0x10e425c802f01bb 0x26c00c860d0812 0x10146c7802e821b)))) (q (q (q (w 0x33f40be800f032a 0x8c038809b03da 0xc34068807f0e2e 0x4340298019134a) (w 0x9dc606802e821b 0x2dc04d80d9021a 0x50c02d80a681b3 0x2bc00783d30a66)) (q (w 0xd1c05b80d902ae 0x34403889a500fe 0x14c1f08019061a 0x11dc229802e815f) (w 0x2de65484371d82 0xc34306813b007d 0x14c1f081570032 0x8c05b410d81b2))) (q (q (w 0x2bc08680a70e2e 0x1fc0a1834701b2 0x269404d83e100b6 0x14c186801901a2) (w 0x29e1f1800e8137 0xbc00c84c3086a 0x2be186801908a6 0xc3403d815d1485)) (q (w 0x271445a407b80a6 0x2de04d85110a2e 0x36605b805b0015 0x4365278adb0b45) (w 0x22fc467853d133d 0x8c469810d0237 0x144428d851701b2 0x16c52181430136))))) (q (q (q (q (w 0x2de029830d016e 0x238206cc38b0581 0xd1c05b410d98da 0x2dc30680dc816f) (w 0x145c103863c81bb 0x6405b860d0a22 0x1834689800f0136 0x324405b830d0032)) (q (w 0x643068d13014e 0x37401780b7061a 0x1c4005409b80f6 0x2e05b860d0136) (w 0x48434d847b0dad 0x101c3ed409b8986 0x55c0658071015e 0x365c67e809b007e))) (q (q (w 0x374017800b04fa 0x2dc306813b1a26 0xc3400c805300f6 0x365c5258cfc8017) (w 0x64005827d061a 0x14e13e8cfd0462 0x13e2038c2f51c15 0x1734372407b87d2)) (q (w 0x29e145864f0137 0x2be1fb83fb1241 0x5a205bc0911891 0x177a06ec115025a) (w 0x4860d383fb0cee 0x4b644c85451111 0x22d209dc4cf1469 0x38ac15d415d8a8a)))) (q (q (q (w 0x2a546854169956a 0x9409d41759662 0xb3c43b417d9d7a 0x61e446885f101e) (w 0x23120ccc4b51125 0x6f647581ab804a 0x34a0e5c50b09e5 0x9442e41d5827a)) (q (w 0x76e2b4855f10da 0x7a63a285151db5 0x7ee6548ab10b71 0x177c2ee867915bd) (w 0x1d6c2e486e4840f 0x24c4a78206843b 0x13642e586e4840f 0xa41028d4c845f))) (q (q (w 0x2e3418286fe8053 0x2a22126cae90e8a 0x8d4223425b8982 0x1f40af80cc84bf) (w 0x14543078be684d7 0x9f43098a3084e7 0x27c42ba820684ef 0x17bc26b89af07fa)) (q (w 0x184c21c427f92c6 0xb745c04283898e 0x14041e484448553 0xace26b85730a5e) (w 0x2fcc3a987c9096d 0x68c4fa80910126 0xad409385c70bbe 0x17dc2ed86e10572))))))) (q (q (q (q (q (q (w 0x1dea0d1c1a705aa 0xa3c4b187fb17f6 0x69c55a837106e6 0x122c2ef42b785aa) (w 0x105a15ec9870d12 0x119427342bf8026 0xc5e2b18b0085af 0x13bc279847b1215)) (q (w 0x20604084f2863f 0x13ba193c47b09dd 0x1d1437f432d87ca 0x134466a4333860a) (w 0xd6e186897086ab 0xda638882490e29 0x1d5c26983c309d5 0x226c012888a86e3))) (q (q (w 0x145c00c828286e7 0xb423d8d468507 0x88c1404397801a 0xefc08883588503) (w 0x16f4263851e86b3 0x1514466439d8b7e 0x1bac53b43b1917a 0xf821dac6110a26)) (q (w 0x18d21dcc1630a2e 0x1a4432a86d708e2 0xef623d84f68777 0x31521e9cc4b1189) (w 0xd1c5a343e18122 0xfd60dc818287c7 0xcd21fbc5c715e9 0xddc38943358e8e)))) (q (q (q (w 0x19d464243fb8d16 0xec01e839e8803 0x101e1c98c2e873f 0x1b142e181330b71) (w 0x162401f41338d8e 0x104625180aa881f 0x3922207c587081d 0x94429441b8e6e)) (q (w 0xf4220fc8430ad2 0x15cc5804421893a 0x1b940bb85dc8847 0x145c2e141778b92) (w 0x9d41c4442582c6 0x9d41c783be8713 0x10a62b988c4884f 0x2322217c7350e15))) (q (q (w 0x219444988d719be 0x235466f88c68867 0x10cc33f889116aa 0x234437586e90e32) (w 0x27c00744338dce 0x10d621988ea813f 0x74643800d0335 0x143c27b86fd0a26)) (q (w 0x90a0cdc6e909e6 0x28040cd897f0696 0x1cd43f286eb0cbe 0x106c21a4243885e) (w 0x25fc1a581750486 0x28040cd86e90146 0x1b9c3f286eb0cbe 0x10bc3298735193e))))) (q (q (q (q (w 0x28c09d86e48337 0x28243748db70dce 0x10cc02840a38dd6 0x13cc287850b0a26) (w 0x1bac0ba80a30f4e 0x1f9464f86530dce 0x25fc39a8a010696 0x2312028c19b085e)) (q (w 0x13ca051cefd09ae 0x18444e4419b95c2 0x90e78880510c06 0xd2e1ba833710f1) (w 0x20b416381a7056a 0x14430188e10c22 0x211c1c1886116ae 0x387c46340518486))) (q (q (w 0x135c44f882910ba 0x1bac02842438dbe 0x110421f40519b0e 0x10be3268c048837) (w 0x10ce19b80250c3d 0x2c3476f86f909e5 0xa9c1a844358866 0x2c3221bc1170462)) (q (w 0x10d427784330df2 0x22bc60188f48867 0x10ce21983a0886b 0x10fe0e58d150651) (w 0x214a0edc1db10bd 0x1c42220c83d06d6 0x10cc47444438eda 0x10cc6f88705088b)))) (q (q (q (w 0x23f421a890288a7 0x52c2d244359b42 0xed401e8eb888bb 0x319c3a1827d0a1e) (w 0x10fa232c611061e 0x1bfc1d083130612 0x18441d0850b0e82 0x321c31a431388a6)) (q (w 0x388221fcbbb14fa 0x7c097445380fe 0x11b601288ca825f 0x58c78581d51e69) (w 0x161c26541d58622 0x1dea238c5bd0b86 0x2fec5a0847594b6 0x34f404a86df0dc2))) (q (q (w 0x120e16a81a30f6a 0x100a100c3690401 0x53c24087990f9a 0x274c2d185a1144a) (w 0xf7c27544819752 0x157c2368dbc890b 0x133c4ba446d8b32 0x12566e089088917)) (q (w 0x140c4d780911011 0x20e225acea91ac6 0x2c9c6ff44418882 0x157c46e44b78e22) (w 0x6448d44bb919e 0x133629e8dd88997 0x301a096c12d1115 0x2405042e585ca)))))) (q (q (q (q (q (w 0x15602a800e8013 0x2a6a007c0ed001d 0xb6c66040a18d22 0x134e1478b9e81db) (w 0x27a226ac6f508c1 0x15a428344d9804a 0x13963708bfa89bf 0x81a275c70d1dc1)) (q (w 0x56c2df4207812a 0x1406399842489f3 0xa7e1468063053d 0x146e2b7811f0b45) (w 0x19f428ec36d0e25 0x159e1b78a1a8a9f 0x274a28ec68b0a39 0x13a2073c55501ce))) (q (q (w 0x1dda033c55700ce 0xefa11ec48f047a 0xae217cc16305f2 0x752247c6e10baa) (w 0x142c6338ea3003e 0x15fe2898cee8ad7 0x160e0b1874706b5 0x16262bc836f0e29)) (q (w 0x346a2c5c36b0551 0x9f45dc86d70e8e 0x295c383458d8c0e 0x54a2c8c2870596) (w 0x1a246164153823e 0x36bc2074595930e 0x16de20787268b37 0x2b3441682d31021)))) (q (q (q (w 0x20b440882eb11ce 0x175656688e68b9f 0x20b444782e7059a 0x175e5638784859b) (w 0x211c16382e10ba9 0x70c2eb42c7905a 0x14640ea45d58dd2 0x1bac09785d50baf)) (q (w 0x173c6f88ea3003e 0x333a097c2c7059a 0x145c64945d58afa 0x36e40b18dcf0bcb) (w 0x297c6e745e79be2 0x357c37788eb0bce 0xb5443082cd0b9e 0x23a4416812f11ce))) (q (q (w 0xb5443086f1058e 0x4be416812f11ce 0x2e44163c335005d 0xb1a166c74708fa) (w 0x38dc2c08b910892 0x234a163c747097e 0x192431444498a82 0x28845b445cf91c6)) (q (w 0x173c1be812710c2 0x238a093c3690e2a 0x154c09385e78d0a 0x17a66d5846f0e22) (w 0x12ac2f48b29024d 0x49e6d588d3143e 0x26a255c6f110c1 0x9d436a409b8522))))) (q (q (q (q (w 0x35f22f4c95b007e 0x314c2f443918722 0xa722f4c74712b6 0x624144822f126a) (w 0x133c49b8847014e 0x4bc3b584c50d6a 0x1dcc3f78a830e02 0x238c324864701fe)) (q (w 0x17be09e855a814f 0x4c408850d04d6 0x1f1c05388b514ba 0x180401780ff052e) (w 0x1b54416801f04f6 0x1d1c47186471772 0x131c45184c5094e 0x2a0c2f486e911ce))) (q (q (w 0x1b9c79140a78c7e 0x15ac1f844a78dd2 0x1bac37388eb094e 0x228a253ca830dd2) (w 0x2a0c1f88ea306aa 0x129c0e188c5116a 0x239c5ab88e111ce 0x1ba41f8c6f50dd6)) (q (w 0xb1425086d2894f 0x228c30784c704e6 0x23843a1863f1282 0x20b437588611022) (w 0x2a0c2858c670036 0x118c56645f787e2 0xc1463488a307fa 0xfc440888e11506)))) (q (q (q (w 0xfc62fb81c30276 0x4ec1f886eb031d 0x1ba46db85f70386 0xfc62538810831f) (w 0x129e36a8a6f0d65 0xc4e1d0831308c9 0x173a1d0c7311d09 0x191c47145e78bce)) (q (w 0x1c1c08489a88bef 0xd0c423406580ca 0x185607f8591005e 0x1c443428d6b10f9) (w 0x18542e7857b1516 0x49c50e8e61098a 0x1bc443085f70c7e 0x2a0c11b86051146))) (q (q (w 0x188a093c6ed11d6 0xc8a30ac28f06ba 0x2bdc55a81a115ba 0x944628649051e) (w 0xd742fb861511d6 0x1bc4471886110f2 0x181c4168701025e 0x126416641a19506)) (q (w 0xb1e6d584bf058e 0x1c542ae863f010e 0xe1401f895b06ba 0x49c0d086ed11d6) (w 0x23ac38a84291506 0x173a0d0c35d0dda 0x1c541be82cd98ba 0x16dc475842906d2)))))))) (q (q (q (q (q (q (q (w 0x1bc443085f70e8e 0x11fc46281a1024e 0x234a1c2ca830d36 0x238a1c2c38516da) (w 0xdec389847f8d0e 0x23ac2bb82cd0c2b 0x21842fb855d1afa 0x23140d08a830de2)) (q (w 0x49c1c2803f0232 0x1c4462e85e68aef 0x46446285f706d2 0x15dc0938385007e) (w 0x15de4b388d2870b 0x23ac34c87310b6e 0x2a0c09388c5070a 0xcc442341a18342))) (q (q (w 0x192434286290b22 0x2a2c1be887911c6 0x18542fb87110e2a 0x21840d0802511d6) (w 0xb1c01f43858de2 0x23ac31f808712b6 0x2a0c09381a1004a 0x188a093c3850aba)) (q (w 0xcc443c8375051e 0x944758591108e 0xb1c2bd85ce858f 0x18542fb81270232) (w 0x21840d0802511d6 0x49e47183850de2 0x271c50e876d11c5 0x68643088eb11a6)))) (q (q (q (w 0x682163c99d10c1 0x2a0c31f85e90dda 0x6821c2c1270de2 0x6862cc86f10e1a) (w 0x1b4c2ae85411a41 0x943988391118a 0x2a0c31f81a111d6 0x1b4a0d0c385024e)) (q (w 0x6844698747014e 0x29e0938a830c7e 0x15742df84c51ad5 0x19ac493871110f2) (w 0x21840ad8a830e8e 0x1a6447583850de2 0x173a093ca83014e 0x15b41bd81a1943e))) (q (q (w 0x4642fb87110e26 0x19ac1c286f110c2 0x2a0c053869911d6 0x173a053c12711a6) (w 0x37bc4bc85f70ace 0x11fc37880a7111e 0x29c3788def0e26 0x21841688def079a)) (q (w 0x29e053888f0de2 0x29e05386ed11d5 0x29e05386e911cd 0x1b52093c4bf0741) (w 0x36bc35084c70c3a 0xe4626b86e4870b 0x373a1d0cc371189 0x23ac053847f82ce))))) (q (q (q (q (w 0x1d1c4d183a1004a 0x273436a457b9506 0x1604475803f04ea 0x18fc01280230b0a) (w 0x2a0c3a386f5014e 0x122416645918aba 0xda4296852b0246 0x15142fb87110e2a)) (q (w 0x16441d042cd89a2 0xd7438a43a18af6 0x58c2ae835b0913 0x15ee4758a830e8e) (w 0xbc01f813d04d5 0x7c36a827b04ea 0x131426384bf0c3a 0x19ac2e1850d0e8e))) (q (q (w 0x1bd4475857b0e22 0x15741d088b50a1a 0x2a0c053874702c6 0xd6c1c2426b8c7e) (w 0x9ac2078275071e 0x1d1c37a80a70c7e 0x22d42ad81631506 0x9ae54187470742)) (q (w 0x278414e822119a5 0x21e41ba8b430e0e 0x17dc54184c51ad6 0xa1c60a88eb0b32) (w 0x23121d0c26b1022 0x1b743358023190a 0x1bd4053863f1bc6 0x2a0c13e88eb0e8e)))) (q (q (q (w 0x164605388e08af7 0x59c471867f1325 0x36dc2bd84c71146 0x2a0c4758591014e) (w 0x179e2638d2a8af7 0x173c0328937108d 0x8dc38887130256 0x1b5425384c50cd6)) (q (w 0x1d1c2fb863f0dba 0x23ac2c885951506 0x9ac40880a71b6e 0x3fc08c862880cb) (w 0x131425f802f007e 0x19ac4c940ff8442 0x69407f86d3094f 0x9ec13a8aa103a2))) (q (q (w 0x4c30e806504c2 0x1bd42fb863f0826 0x9ac4088a830e8e 0x23ac2c88595105a) (w 0x357c380812f1b6e 0x133c0334065814e 0x3fe5418c9b116a 0x17dc2e78c3311c5)) (q (w 0x8c369427b8b22 0x1c4c2f4c8c50cd6 0x1bd431f812b0af2 0x1c4416685e88c2b) (w 0x22d407f827b0c2a 0x1d1c37a863f1936 0x1654416826b1022 0x357c6db88eb0b22)))))) (q (q (q (q (q (w 0x19445184c7014e 0x179a07fca830af6 0xfa2bdc74704fa 0x30dc45a44f989f2) (w 0x1d1c2f4cc9b0bcf 0x3fc01288c51506 0x7440d38a688c2b 0x9f4416812f0026)) (q (w 0x228c54180ff04c2 0x1244380826b1022 0x1c9a0e8c5910c2a 0x7440938d29094e) (w 0x3fc30a88a30922 0x16440538db70c7e 0x231207fca830e8e 0x15742c8802513f2))) (q (q (w 0xbdc1d0886083a3 0x24dc1df88470586 0x18fc6f184c50b5e 0x19ac0328a830e8e) (w 0x23ac38a835d0e22 0x3fc2ae88a303a2 0x228c0e8806504fa 0x2de2032c0ff1506)) (q (w 0x14242e18e7d02c2 0x8c46282cd116a 0x378c3698b9104ea 0x1bd447587110cd6) (w 0x9ac00d80ff0aba 0x1d1c03284c70af6 0x166c31f8a83014e 0x18fc07f8065098e)))) (q (q (q (w 0x945b640659506 0x194135c8d301ff 0x164451c88e2859b 0xb344758dab05ef) (w 0x174c068406580ca 0xe860328b0e859b 0x23aa0c7c18f11a5 0x239c0c783a10ad2)) (q (w 0x239c5ab82f700ca 0x1bbc475406580ca 0xbde6308590831f 0x20421d0cdef1895) (w 0xff4541815508c6 0x135c37588610b22 0x20b217bc2f711a6 0x29c6db82f71a7a))) (q (q (w 0x1bac430859107fa 0x157470b832885ef 0x70c4cc871511a6 0x223c01288eb014e) (w 0x944758def00ca 0x1bac43082f7118a 0xca217bc41300ca 0x35044c94087810e)) (q (w 0x36dc26b88c5004a 0xbdc47381670b22 0x1762253c413014e 0xeaa123c5dd048e) (w 0x27fc1ae814905d2 0x12c2ba87270b9e 0x26bc0e8866b0562 0x264c4b2824713e2))))) (q (q (q (q (w 0x234c39783fd0dca 0x2a0c01288c501fe 0x223c2c88db70bee 0xbdc473816700ca) (w 0x12e2538413014e 0x29c17b847f11cd 0x12e02588eb0826 0x8cc03c84a10d65)) (q (w 0x57c62d802f1bde 0x1942c880a70ef2 0x29ac00c84c70e1a 0x1e6541804b1146) (w 0x32fa0e8c0651e79 0x174c01781b704f2 0x74417e807900fa 0x10ec1f283e91d9a))) (q (q (w 0x2a0c26388e30032 0x34203cc04b1146 0x10ec1e78ad31dee 0xcc263851714d6) (w 0x1e478340d18032 0x14242dd88c50a6a 0x332c38388b50a92 0x1f5c46984c70aba)) (q (w 0x238c324851d1472 0x19444785f70b22 0x1e602588a31506 0x1dd4243862d0bc1) (w 0x1e43b585cf163a 0x316c51c89f706de 0x17dc4718dc90c92 0x223c28e80a71b6e)))) (q (q (q (w 0x296203cc59100ca 0x33cc0d081d186de 0x194447851d0bee 0x394c21841a18b22) (w 0x17642ae83f30a66 0x98436b866b0e22 0x42428488c5075e 0x332c38388b50a92)) (q (w 0x223c2c88db70c7e 0x68446984c700ca 0x4bc02588a31506 0x29c03c8d5f0e02) (w 0xeb43358c568467 0x9ec1b7811f0e26 0x4bc6af82330b2a 0x18fc3808079105a))) (q (q (w 0x223c2c880a71b6e 0x68446984c700ca 0x1e602588a31506 0x20b42c48c5d04f5) (w 0x8c3098595118a 0x36dc54180790bda 0x12c4518591014e 0x8e032888f0dea)) (q (w 0x23ac0128c5d1189 0x103c2f440798046 0x2314263872f141a 0x184c01188eb004a) (w 0x47e541804b1146 0x15842d38cc71669 0x1ad4174814d13b2 0x223c02585f71506))))))) (q (q (q (q (q (q (w 0x23142a0807900ca 0x68601188eb004a 0x94462811f0aed 0x23aa08fc02311d6) (w 0x1b6207fc02301fe 0x50c35083af04c2 0x1cbc2dc85c3081e 0x18fc07f88d3098e)) (q (w 0x23ac02588a31506 0x223c08f812f0046 0x22d4288870100ca 0x12c4518811186e) (w 0x8c4758025118a 0x15d4047850281ff 0x258c2e7811f89ae 0x14242dc840f046e))) (q (q (w 0x68446984c70e5e 0x228c2c885f71506 0x23ac01288c50096 0x179c07f80790046) (w 0x8c4758025118a 0x1bfc68f81fa8047 0x183c26385150dba 0x3fe4cc886080f3)) (q (w 0x1e446981a18dd6 0x19444780a70c7e 0x228c37388eb0152 0x8c4738a830096) (w 0x223c0d088ea8097 0x12c3a088d300ca 0x8c4738a830dce 0x8e01188e707e2)))) (q (q (q (w 0x12e3a0850b0dfd 0x19640680691161 0x200c40082d31071 0x29e692885880f3) (w 0x1dba0d0c6791455 0x17c45e742338a92 0x1bc00082fa846f 0x157c2b4837284c3)) (q (w 0xbde5e08b5a84f7 0x6d601e81b51bd9 0xbd217dcd7b11e5 0x23449043738dce) (w 0x1ba40fd408f811e 0x1d0430785150036 0x12846c041fb898e 0x35da1f8cbe5007a))) (q (q (w 0x131c1f882730186 0x1ba40fd85150dfe 0x2fd21f8c7410c1e 0x131c1f884f50186) (w 0x145430787410dfe 0x5d438c40c383f6 0x2fd406485c287e3 0x145430786ff03f6)) (q (w 0x9ca1f9c741098e 0x1bfc5f180c919c6 0x7ec28a860f0e82 0x942061c3f30186) (w 0xfcc061802d08f6 0x30e3078741098e 0x1ac2064c9b90385 0x10b400f41fb953e))))) (q (q (q (q (w 0xbc08b85c317ba 0x58c1df8d9f045a 0x33c2128cae90622 0xfce27984ef00fa) (w 0x205c44a82cf10cd 0x21e42148ab6859f 0x1ba437581c30662 0x266c430443191d6)) (q (w 0x10c444786750dd6 0x1ba447288e111d6 0x121e08b802e8863 0x159426644a78462) (w 0x2e5c0558532899b 0x95c2288d6a89eb 0x12a42b085a084af 0x21b416a88368953))) (q (q (w 0x257c5bf8b4c8ac3 0x181c5dc42df85be 0xb640b88b4e8acb 0x3b1a16cc29d0542) (w 0xa6418e81cd15d6 0x16460b8818b06ca 0x39401882530dc9 0xb6c0378c3709c6)) (q (w 0x1e1c3c8859112c2 0x1dbc3b587a30f62 0x2ddc16c80430ee6 0x1c142378bad0512) (w 0x1c1c1b28ddf020a 0x1664294855885b3 0x11bc144873d0dca 0xd946ef81050e0a)))) (q (q (q (w 0x188401142db8e0e 0x1dcc3f7864f0b23 0x11bc1448b770b37 0xd946ef81050e0a) (w 0xb6616c86b50e0e 0x223a2d0c5e71189 0xc4418045a785b2 0x20b2180c2890586)) (q (w 0x744308185037e 0x145467a8f3316c2 0xa2457486ff1022 0x182c77241bf8e8a) (w 0xc0414c81bf0c06 0x22d42d385a10386 0x1bac20e41bf9b72 0x1ba438688e11a8a))) (q (q (w 0x107601880e48603 0x18845a88b2516ed 0xc0435a82890046 0x1c1c382846f143e) (w 0xb243ff430191a6 0x1e614c80791042 0x1e414e805b0395 0x1bac2858c670ad6)) (q (w 0x223c18081bf0512 0x21c21042c985b2 0x18fc31d86370652 0x2eb40f887051bf2) (w 0xb0c37f886106ea 0x6fc37582c90a16 0x2e1c18085a70e8a 0xc040df850b0512)))))) (q (q (q (q (q (w 0x35fc55e41bf91d6 0x1b9c0df42c98442 0xb6656e8324837f 0x14a426e81711b31) (w 0x2bdc31282d88603 0xf3e1e784a485b3 0x1cc2db85b1084d 0x2eb2210c6930e5e)) (q (w 0x16861ae84dd96fa 0x5f4032815d0a55 0xe1414e84ef061a 0x9d416183d10b52) (w 0x10842ae85871b5e 0x168437680730b6e 0xa243498635087a 0x1cbc012870d037e))) (q (q (w 0x1372032c8e304d6 0x5760df886906be 0x1dba1c2c4d71199 0x884210cb5d0602) (w 0x11bc16e89b31706 0x6fc1c287070e0a 0x13841358599004a 0x8842718420870b)) (q (w 0xb744d9829d1706 0x6fc14483850762 0x11bc1358599004a 0x222a1c2c7070e0a) (w 0xe16012838509ae 0x1a644498ae51121 0x192416c44218d26 0x243c6c942d98b9a)))) (q (q (q (w 0x4b42c386ef07a2 0xb6444986350e02 0x11bc012888b0dca 0xe140df84210e0e) (w 0xa2413587050c7e 0x137434e832089bb 0xb64449863703e2 0xa2444586e50842)) (q (w 0x18fc135872f004a 0xe14383870508de 0x2e0c17b859a8843 0x1ad414482dd0dca) (w 0xe14383870508de 0x1bbc0ae43858842 0x1084382863f0d26 0x5763828023070a))) (q (q (w 0xa2416c83010dc9 0x164403242d988de 0x196382863f02ba 0x1c1c2a482d9052d) (w 0x232c4b0815d8e0a 0xa5e012806514a2 0xfc2db84970b7d 0xd6469d839b081e)) (q (w 0x219c40b838d02c6 0xb8416582e31062 0xc7452882970586 0x1ccc03287010532) (w 0x30dc775429784d6 0x1bbc74b885d0ab6 0xb2c39980250532 0x58c3778e9685b3))))) (q (q (q (q (w 0x103c1c78271077e 0xb0c170882d05b2 0x149c75442718e66 0x5cc3ad8ea50b8e) (w 0x1dbc4b083010dca 0x30dc130895f0152 0x1e2414e87730f62 0xa24382846f0ec2)) (q (w 0xb665e287071706 0xf6c2e38b4b0591 0x156442e88c700c6 0x9ac2cc802505b2) (w 0x9c3f1829d12c2 0x1c1c382846f1706 0x1bb44728289178a 0x19414b82710dde))) (q (q (w 0x6fc473427184d6 0x1b92138c271052f 0x2e3c5a642d98592 0x2af40b98ea50a4e) (w 0x1ec43d184d70dca 0xa244b082210ee6 0x1c1c5c1870508de 0x9c414b8b6312be)) (q (w 0xd8405981b282e7 0x2e8c1348aeb075e 0x1d643d285c7111e 0x9843d18abd0bfa) (w 0x1ec414e84e114a2 0x11bc3b087890ee6 0x8843838b830512 0xa5c5b1870512c2)))) (q (q (q (w 0x1b9455e82df04e2 0x16645ae87a30a52 0xa742708a5104c2 0x1d843c487730f62) (w 0x1c1c5c1828908de 0xa5c5b189610442 0x2ce138870504d6 0xc8c6cc82410431)) (q (w 0x294405981b38512 0x258411087730f62 0x2d8c5c1870508de 0x2ce1388707052e) (w 0x2d74059815d0c9d 0x9c3f8859909c2 0x1c1423789610442 0xa5c5b187071706))) (q (q (w 0x22ea059c26b04e2 0x2eb20aec8cb186e 0xc601883630432 0x39461b8173142d) (w 0x29440d980430062 0x1ec4059812d02ba 0x1d843b987970f12 0x258414e8b830442)) (q (w 0x1c1c237829716c6 0x9403282710e0a 0xb62018c7010512 0x1c1423782890602) (w 0x982032c7070a92 0x1944b082a105c6 0x1dbc3c487b1000a 0xec446087610ee6))))))))) (q (q (q (q (q (q (q (q (w 0xa242918c370a92 0x1c142378bc514a2 0x6fc01886b50e0e 0x377c20e82528167) (w 0x94c07d412d975a 0x23d207dc37706f2 0x3ec70e86f11882 0x138c03186e5025a)) (q (w 0x1e5c3c487b104c2 0x42c3b087730ede 0xa644b082a105c6 0x11bc5e28a510512) (w 0x57601887070e0a 0x1b9407281230259 0x1c1414484e300c6 0x3aaa091cccb0e0e))) (q (q (w 0x62c000812d82e2 0x6cc091829d05c2 0x1dcc3c887750f46 0x29441448ccb015a) (w 0x1c14383846f178a 0x13c096417382ba 0x1ec4372818b0366 0x1dcc16487970f46)) (q (w 0x2f1452882890ec2 0x13e382870708de 0x36640d981710f5d 0x14096c04f020a) (w 0x1c1c0ae81731182 0xc435a8bc514a2 0x3ec19141738166 0x138c03181230dca)))) (q (q (q (w 0xa24002804f0542 0x241c05987070e0a 0x2b43ba87911996 0x5cc01886b5117a) (w 0x2944096404f837e 0xa5c0ae8707178a 0x2e0c2cc8b5c8167 0x2cc0e682e1175e)) (q (w 0x11bc5e28299052e 0x138401887070e0a 0x1447540b3809e 0x1e8c14486e5157a) (w 0x1dcc3d881b30a52 0x1c1c382846f0a92 0xc435a8a51178a 0xb8c47340058166))) (q (q (w 0x1e243d882610247 0x258415087610ee6 0x13840598549000a 0x29445e2846f009e) (w 0x6fc14487050e0e 0x1ba027c8e5000b 0x1e243d880fb186e 0x171c3ae875f0f2e)) (q (w 0xc9447080430b92 0x386c10d8b770de2 0xa6447388eb16a2 0x25840028031037e) (w 0xa84383810b08de 0x1b9438280230c42 0x25840df81230512 0xde429480e48167))))) (q (q (q (q (w 0x86c5bb88eb064a 0x1e0c3c487910ec2 0x1c1423780310512 0x48c03740fb8e0e) (w 0x2cc271804701f6 0x1c1c0858961037e 0xbe2023c2890542 0x160c74b406f8e8e)) (q (w 0x20b4165885f10ae 0x18945d640b385c2 0x6fc14486e508c2 0x14a45ae40fb8e0a) (w 0x11bc03282328247 0x11c38282210e0e 0x3ec271812280cb 0x377c14e8b8316a2))) (q (q (w 0x1414484d505c2 0x1c14110870708de 0x1945ae40fb808e 0x8842cc829d09c6) (w 0x1c1423782c90dca 0x2e0c14480470e0e 0xb8c4db8b508247 0x11c11080050512)) (q (w 0x2044382870708de 0x1c140118621052e 0x14a45818b5c825b 0xd745d68ddf02e2) (w 0xb24372882d06b6 0x16643a3816301f6 0x1dac027812d0512 0x1c14383846f0442)))) (q (q (q (w 0x11bc5a7415d808e 0x11c38282210e0e 0xc941bc80e482e7 0x5cc00081710642) (w 0x1cf40e6800180ca 0xa243b0879702ba 0x1c1c23780470442 0x1bc46940658e0a)) (q (w 0x20b41ae827d0166 0x4145c180fb0646 0x1c1c02780650aa6 0xa5c09683a50512) (w 0x884312864e809f 0x5cc0e682da80cb 0x1f8403286e51606 0x1dcc3b0876b0fde))) (q (q (w 0x2eb46ef8171020a 0x14144889706ca 0x1c1c23780470442 0x160df804f0e0a) (w 0xa243b087970001 0x1c1c23780470442 0x2aec19140018e0a 0xc740e68001020a)) (q (w 0x602787070512 0x2afc39e80fb0245 0x13c38382991aa2 0x324a000c001000a) (w 0x447540058a12 0x300458640018062 0x11e4bd802e8063 0xba027cef71a69)))))) (q (q (q (q (q (w 0xc3465f400f801e 0xee42f789fc80cb 0x1be00c830d02c6 0x13e2032c27d00c9) (w 0x283420782770d3e 0xba059c613098e 0x81407980e9089e 0x107c42240e5841a)) (q (w 0x2044231886081d3 0x220c61b887481f7 0xb145a2410590e6 0x131c5f181970226) (w 0x1d040e181cb0a16 0x142c39b80c88247 0x2fb41a840c98386 0x97c76684ef1d6e))) (q (q (w 0x2702096c50d0e56 0x2c416415d8bf6 0x5ce0b185e482e3 0x13a20b8ccfb02e1) (w 0x21e20cbc4d10a7a 0x23ac54581b38662 0x24da0dfc55d10c2 0x145c0b181bf1476)) (q (w 0x1fc03d8936837f 0xadc240407b8a22 0x2e5207acb9b01ea 0x230a10cc369143e) (w 0x86e10c88b3186e 0x65c08d810316cd 0x22fc46e852d12ea 0xda41be821b119e)))) (q (q (q (w 0x4ec46880bf0e2a 0x23ac05483a5068e 0x46e0df886100f6 0x86210dc7d10805) (w 0x22cc45f8a1d0ad2 0xf1c23383de8433 0x1f0c6218c7313a6 0x302c0948b290eee)) (q (w 0x8cc38388dc8467 0x94e0498b3a8467 0xa4448f837103c1 0x35c29b41e18526) (w 0xdd454583230aba 0x220a130cec5051e 0x8643838233051e 0x24dc198845104c2))) (q (q (w 0x220a130c3a50826 0x8cc14783310e0e 0x78210cc3a50432 0x1a1c610878300da) (w 0xa4c05482990e26 0x1e0c036837083c3 0xabc3bb891f0a0a 0xa642ab81e106f6)) (q (w 0xa443718a1d0152 0xabc281406d8526 0x7863718569130a 0x784459806d11b9) (w 0x1b62f186e312ea 0x1dec3e882530eb5 0x133c2e685c50ec6 0x302c50e8c430916))))) (q (q (q (q (w 0x30845b3893283c3 0x271c2a985510d0a 0x22cc45f8cf90ad2 0x1b4605822f03c2) (w 0x98410c85e3143a 0xe9420988eb068e 0x6fc43081710152 0x1402036ca5f0236)) (q (w 0x237208dc9370982 0x233c41a88bf01ea 0x1c1c25d80bf0276 0x2fe18e80bf020a) (w 0x6ca07ac24b0501 0x46c01283a5017e 0x1ec00580a90826 0x1b61a3886100da))) (q (q (w 0x120a05fc731084d 0x4f42e0410587fa 0xc2c73380d30d8e 0x34e0ac87410a32) (w 0x4e4066849b07e1 0x23ac2ae813f027a 0x146400f81d502b2 0x1d042de40cd8de6)) (q (w 0x19ac0ac80d3019a 0x146400f80510dce 0x55475180c2819b 0x1ba40668a6481a7) (w 0x3464340cd8dd6 0x13cc2878bba8237 0x143c1da413d89ee 0x319c187827d0d2e)))) (q (q (q (w 0x196c18f415988ca 0x13bc5dd84d90a72 0x14421980310df2 0x3aba018c6e90386) (w 0x1b9c277843f1776 0xc601886e90386 0x257427b892500a9 0x13d42c9849f08f6)) (q (w 0x114429c893b09b2 0x70c3738d6b005a 0xff447041718dd2 0x144c408809109be) (w 0x228c0e18acd0062 0x1ba437388d311d6 0x1b9c37488d3086a 0xed400e89a08063))) (q (q (w 0xc4c187827d0afe 0x38220d9c61118ce 0xeda0dfc6e70dd2 0x1bac0df85f90366) (w 0x15a437480310386 0x6ce46986e711d6 0x3c429c81170279 0x1ba40e184791b46)) (q (w 0x1b6437b86d6837f 0x8a431b8d1b0446 0x3d0c77741d58cae 0x2eec09e87dd00fa) (w 0x23ac0df887906ea 0x1ba40e18acd0dce 0x6cc01881d51b46 0x35408d8a9883ab))))))) (q (q (q (q (q (q (w 0x75427a85330c6a 0xc437481c3037e 0x121c09e40d58366 0x1ba40e18b9708a2) (w 0xc40d980d514ca 0x1bec11686dc8237 0x1ba40e184ef0df2 0x46c01684c90cae)) (q (w 0x3545dd80310d2a 0x35434a84f50366 0x2232018c0310366 0x8c38240d584f6) (w 0x62209ec4450237 0xcc474a4189975e 0x23ac2b486eb0dd2 0xc1461188d30dce))) (q (q (w 0x1ba40e180310a1e 0x1bac0b88e948367 0x4f40ac88d30ad2 0x1b9c47586e90386) (w 0x25ec37381b30312 0x1ba40e180310a1e 0x299454d40319b4e 0x1fac5dd8081172e)) (q (w 0x2f94285801b04e6 0x1ba40e183291c4a 0x34c0668d90827b 0x142c194813d1d6e) (w 0x1faa066c6e90386 0x184402581230612 0x70c28580cd02aa 0x7ec02a40cd8dd2)))) (q (q (q (w 0x18dc228849b094e 0x2e426c825504ae 0x3340e580c90dce 0x70c776803f0416) (w 0x328202ac6e91c4a 0x45c02a80d388f6 0x23ac4238b3d10f2 0x70c19481cb0dce)) (q (w 0x48e01880cd0dd2 0xbc0c981fb1645 0x2e426c8e1108a2 0x1b9c091808101a6) (w 0x70c28583290396 0xc406686e91c4a 0xcec0fd835681a7 0xccc70884510322))) (q (q (w 0x1b9c04380b909b2 0x33471281cb0192 0x1ba40e1850b0102 0x11ec5398ca28173) (w 0xca404083090172 0x2e637481c30a16 0xca4064847b0105 0xc406686e90386)) (q (w 0x7a4628888e8107 0x136402a8bbb10f2 0x34c05c88470106 0xca437388eb019a) (w 0x15637481c30062 0x72c043824d0d9a 0xca402a8d950a16 0x20e37481c30062))))) (q (q (q (q (w 0x36540418235063d 0xc4194850b00aa 0x3962018c6e90386 0x23843738d450dce) (w 0xc447586e90852 0xc9c01740558dce 0x14472d88e88107 0x2e601888c4810f)) (q (w 0x1bac03c8cd91599 0x15402d8c67108e 0x21c447850b09e6 0x1b9c4758acd00aa) (w 0x1e42b5888e80f3 0x23ac5668055010e 0x228a03cc6eb0dce 0x204441680879282))) (q (q (w 0x2b3404388108193 0x15406180791d9a 0x20a41b58c4a810f 0x1b9c4758087104a) (w 0x12a043c031159a 0x2042025c6110612 0x1bac374824317ee 0x183c7668acd0062)) (q (w 0x12c043850b0666 0x183c451805500f2 0x12c28580870666 0x23aa025c05500f2) (w 0xc446386e718aa 0x2b3476688130122 0x12e37480790096 0x1b9c475803107a5)))) (q (q (q (w 0x2b3437388eb0c12 0xc14634843080ab 0x21e02588b480f3 0x23ac45184291965) (w 0x12c02a80790062 0x1ba447080870dce 0x15437585d680f3 0x15cc6598ae28187)) (q (w 0x33645186e711d6 0x15406681e91059 0x12c45a8031118a 0x23ac2148f24819b) (w 0x21c56680310dce 0xefc07a832e810f 0x2f740988a4704a2 0x1d1402586eb1e16))) (q (q (w 0x145406681cd00f2 0x21c75181630622 0x10b4212407980aa 0x1d140438ae900f2) (w 0x30c064407980aa 0x33403c81cd003e 0xa1203ccacd15c6 0x4ec3758337068e)) (q (w 0x31bc6db80310096 0x12e374805500f2 0x2b34373834b11d5 0x34fc1b9871880ab) (w 0x12c46888eb00aa 0x13ac02886e70062 0x234447586eb0dd2 0x14437380310096)))))) (q (q (q (q (q (w 0x2e402584488063 0xc601888e90e0e 0x11d2025c2b10a09 0x1b8416a81a309ca) (w 0x51c741876a80a3 0x397c4df40558296 0x24b203cc5fb131e 0x64471640879d6e)) (q (w 0x52c0a3826e8173 0x32609f82588187 0x3362ae853711a1 0x2aa069c2d31291) (w 0x247a01ec03d0072 0x34042db40f58cf6 0x34630980d08247 0x4c61f484b90875))) (q (q (w 0x4ee0f5822b03d9 0x4ec0db8ef70599 0x4c4017849307ca 0x132a098c01905fa) (w 0x4ec023413d813a 0xbf4098803f0376 0x12f421c41318032 0xc3404c413b8812)) (q (w 0x45c11a80828133 0x26603e8098827f 0x228a0aac675046d 0xfdc4f9415999ae) (w 0x18e031893082e3 0xeba0c4c46d11b1 0x6dc5e341938b3e 0x16241b4891e8367)))) (q (q (q (w 0x44e089816a837f 0x10e021810301c5 0x10ba071cbdf111d 0x2f6c3bb410384ce) (w 0x32644cb41c38b12 0x2c620e5c2d106d6 0x5441d741d585d6 0xea408e83ae83c3)) (q (w 0x68635b81a1023b 0x7a60d683670569 0xa520f5c0031e5d 0x15044ee41ed9e02) (w 0x146c59487bc83f7 0x13cc1f48e6c8433 0x1a4436b422389de 0x356424e8c768453))) (q (q (w 0x2342115c63b0c6e 0x18a2116c55d0672 0x4f2117c97501ce 0x144404c813102ae) (w 0x2b443bb80ac8133 0x14345d38936815b 0x25ac709413182c6 0x6dc00482c0827b)) (q (w 0x2e9c0ad83b3027a 0x18ea004c9370262 0xb404184ef08e6 0x112c63f800e8107) (w 0x82c10280e5007e 0x3961438c0a801f 0x2c20abc4db0dc9 0x28445578321033e))))) (q (q (q (q (w 0xfcc2e940b1851e 0x142409f84f2840b 0x19dc103413f888e 0x2ec41fe8bcd0a0e) (w 0x2c61af80b0840f 0x88a119c32d1c25 0xfcc1f54223865a 0xac286807d09e2)) (q (w 0x1ddc6278416846f 0x3ba42ef424387fa 0x19d44b983fd1326 0x93612287bc8497) (w 0x946221856d123d 0x1412129c28d0eb5 0x2c6c40f4255891e 0x12402a42578442))) (q (q (w 0xc8c1d583a9042e 0xa3c1af89c30642 0xd9464c8b0080ab 0x9666708b74842f) (w 0x98650f8b930ed5 0x55e5f9828d02ad 0x1d640e8836d04a1 0x154c2a886491702)) (q (w 0x94616e87070e0a 0x13ca137c6731e39 0x2f6c0df4205840a 0x9c67878e9a837f) (w 0x228a0cec19d178d 0x125c2dd42739822 0x14f4446427b8946 0x2c540fc42819112)))) (q (q (q (w 0x48e397812283f3 0x3e31b800f0c69 0x23a2142c03111cd 0x2372144c8d3147e) (w 0x5f425a42959892 0x131c30e84ef061a 0x1c346d786d51c1a 0xc413a855d0e5e)) (q (w 0xc3405984b4852f 0x13dc00681c702fa 0x18c408b845b1252 0xf4414b8a610caa) (w 0x1bb437780250e1a 0x16c405f85870aba 0x1cbc34985b700e6 0x21e4000884680e7))) (q (q (w 0x1cc54d834511d2 0x1ce63786930246 0x49c059c33514c1 0x34a425f872504fa) (w 0x2cc36940bf80e6 0x1a4c39787250c3a 0x1cc3768d29097e 0x34a059c031017e)) (q (w 0x2044430882d051e 0xe1c377835d10f2 0x23840598f0d017e 0x1ce03987250dda) (w 0x35e2059c28702e1 0x34d205fc03b0a2e 0x298454d800f08aa 0x57c05e80c1153a)))))))) (q (q (q (q (q (q (w 0x161c03986ef06a6 0xf3a007c6930e5e 0xac27b8d491776 0x3c0b2851f1a72) (w 0x12fc2dc85bf017e 0x1a4c397803b0b0e 0xa12007c03100e6 0x12a05ec86104ca)) (q (w 0x29c438404b87fa 0x258c0b8404b8096 0x12a05fc6e1014f 0x218424880bf09ae) (w 0x9446280bd11ce 0x184c09b404b8062 0x306039888e817f 0x57c2078a6104b9))) (q (q (w 0x1cbc28b85c30b72 0x157405140d3898e 0x94263872f0b72 0x202c2a2816e8147) (w 0x30406980a30a12 0x12c01288c51556 0xd74007895319ba 0x21e4377872f00e6)) (q (w 0x3e56c800f12a6 0x16dc16880b110f1 0x3c09188610e5e 0x223c14286930dde) (w 0x2a04381400f80e6 0x18fc042802511d2 0x297c1f5404b801e 0x2a04474407389ee)))) (q (q (q (w 0x2c60a585a28147 0x2fcc49183670575 0x135c29540c187fe 0x28c01288c5158e) (w 0x1a4c0128635087a 0x3e0258085001e 0x185a012c0311219 0xc4379404b8062)) (q (w 0x28e0188520810b 0x21a2069c0310e99 0xc43a741238062 0x4de0188a74824f) (w 0x36b20afc0311c7d 0xc418c41658062 0x5c6018839c82df 0xeba018c0310635))) (q (q (w 0x53417485a518b2 0x24044f588f2838f 0x1a24345878c84cb 0x17d41fe8bcd012e) (w 0xa5e29d88c4812f 0x23aa150ce1b0509 0x142412d42af801e 0xac6239839684b7)) (q (w 0x6d2019c2f10065 0x181409d41b58072 0x4862f981208277 0x342029c60d00a5) (w 0x180458b40d185e6 0x2ee17580ba856b 0x11a0eac60103a9 0x2bbc09140478a12))))) (q (q (q (q (w 0xade72382848247 0x66a15dc7f70509 0xc0c004419b8e76 0x1be288806e8013) (w 0x2312072c2cb01c9 0x116446242c588a2 0xb4e22b88c4859b 0x231216cc5811189)) (q (w 0x113446242db8b0a 0x3de07b88c485bb 0x2312078c0f11189 0x14c446240eb81d6) (w 0xb865c588c485bf 0x231217cc9171189 0x14cc46242fd8a6a 0xc0e29c88c48603))) (q (q (w 0x3f2182c5230b1d 0x148c22d40fd8a46 0xc2e29185968613 0x2c2100c5690401) (w 0x14340cd40b18aa6 0x1af423486be8337 0xc3e04a8050861b 0x1e2a188cd19007d)) (q (w 0x92465c40418082 0xfe40778f1f0d1e 0x6ac29f870d18be 0x263c0a384b108ba) (w 0xe6406140ef8bf6 0x30e32286430296 0x117403c867102b9 0x84c0c140798962)))) (q (q (q (w 0x17e02f80b882bb 0x846108803d05f9 0x282a189c51112f5 0xbf45f88aa70222) (w 0x2c442398bbb1ca6 0x280c76e82fc8633 0x39a4181431b9622 0x10f4180431f8602)) (q (w 0xc9e17c8302864b 0x2fda0fcc24103f1 0xb642df424189ae 0xb6c17e4329897e) (w 0x1284654432d81ee 0xbe417e432f8872 0xb4c16c83008667 0xce61698634866b))) (q (q (w 0x82601f82090d85 0xd2e2458a1d123d 0xd4e31a82c5005d 0x3d219cc6a30671) (w 0xb146b540f58cfa 0x2ba1adc63506b3 0x28f42ed85d9035a 0x822057ca3d03ba)) (q (w 0x351c18183010272 0x18d20d6c339058a 0xca42ce41dd859a 0x18d2104c7471b3e) (w 0x2a7417c43298b1a 0x18ea1b1c0f103ba 0x184c00e4367858a 0xc220f2c1e503ce)))))) (q (q (q (q (q (w 0x3454e895d0056 0xb4e169830083cf 0x8d41808a2305f9 0xf9431e43098e16) (w 0x16ac239830086e3 0x362a1b9c4f309ee 0x2e3418182fd08e6 0x524644437b86e6)) (q (w 0xdf60958ccc8293 0x57c385847b17e1 0xe167668a5f024e 0x13dc06583d70021) (w 0x4625885a50286 0x50e4ab833d063d 0xba644782e91021 0xe121c3cecd050a))) (q (q (w 0x7f21c6c0bd0dde 0xb9c41b41fd87d2 0x15a4580438f9136 0xe5e173882b1046) (w 0xe34673838f111e 0xe361428387067a 0xe7c07e80ab0601 0x75c16086ef1b06)) (q (w 0x3bdc69a80dd0196 0x64427b847307ce 0x114c03f833d071a 0xe1c01580bd0586) (w 0x2f614282e917e2 0xc0a07eca651ab5 0xb1418f4387858a 0x7f603f81fc871b)))) (q (q (q (w 0x2f521cccc4b11d5 0x15cc367439b86d6 0xb3e167887e873b 0x1bc41cfce391909) (w 0x393c631887e875f 0xec62b98c4b1602 0xec44498c631129 0x312a1d9c8eb0763)) (q (w 0x318447043b59576 0xf1e46983b99146 0x13ba1e7c71511bd 0x3bf218dc31f0636) (w 0xf4647584d70ae6 0x7146258eb501a9 0xc0c58882fc87a7 0xfd401c821287af))) (q (q (w 0xb7417e8e111bca 0xc6c18f81430b56 0x84e5f8833d086e 0xf7e27b83731595) (w 0x37940cf803902b9 0x48c17e8e1102d2 0x10dc10985ab05ba 0xf7c18d831f0286)) (q (w 0xcf40ba80bd0766 0xcf40ba81c917e2 0xd3c1a680468073 0xe66d280388247) (w 0x20720a1c31b09e5 0x26140aec89b18fa 0x5d41428039030e 0xc7c1ef4039867a))))) (q (q (w 0x5a65f8833d058a 0xcf40ba8c4b1d75 0xeaa0c3c03902d2 0x5744478a2916e2) (w 0x35c07e81f11d4e 0xc04181855d0272 0x5d414280bd058a 0x32740938bf1067a)) (w 0x7ec1870072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389091381),(2,8892344070555641061536),(3,2804229396314603143186),(4,596755108982859428070765797545),(5,905329640121639065),(7,17114734827),(8,35394427729995449223728991744419414089),(17,15704498285),(18,16108011625),(19,224855228514332),(20,1139541563380555949),(24,16107503721),(25,8560113508450185797768),(27,222656339492894),(28,628950013149099403726086906008),(30,15034212527),(32,1906734691392439098664487938621461),(33,1270046982769172501),(34,139104396075233),(35,1013427027637010588),(37,131957033582792),(38,252231819058225183),(39,7158160948401892696212),(40,36573806518520964456980510),(41,8892371085555798450329),(42,29319771881897334973857847),(43,12215083159),(44,1080990367828877417),(47,64079820763150776181948568),(48,77380587588830130530107572),(49,25692477869176789232009237),(50,8892235973167320187033),(51,562996688168656921),(54,7416460412427028340857),(55,633893310050686328679886561433),(56,1144046262452437174),(57,7859231816389028421780),(58,7315562573),(59,544964694386090003),(60,2454451369135675786967352171110465),(61,959377234502000793),(64,118761551470749),(65,8670942609274748354716),(66,17047535798),(67,9335119983615833448601),(71,2877989338365145849879),(75,314473343784982590041851412504),(76,70125556755953532657803417),(77,58829375463459),(79,873798943896756375),(80,1085496718316355740),(81,123159866572952),(82,122607761555607),(83,3800439140838877356082),(85,123160269275294),(86,38388006967736396056846366),(87,982957640490018018801280598034),(88,563003286044024861),(89,31133197513812975940984885),(91,53332421304345),(92,824258248953847956),(93,4464440851152645595156),(94,1139527816599478329),(95,596756620140111435507130769561),(96,17115392649487009383305373475160637458),(97,18777556488059338794243515370929659934),(100,122608902725799),(102,1144037464211669087),(103,67706930285913130943316006),(104,72846082571938719637774489),(105,1157564759124213952),(106,123158187991104),(108,7121271975399778410646),(110,123158188531867),(113,105563317608481),(114,572023676820955183),(115,8389304397),(116,123157382684724),(117,87421711769690),(118,382841706011459609),(119,42371596817012724477218569346722832440),(120,102814874558554),(121,873801142920011931),(122,1765480880501809182),(123,102815008776282),(124,105564391546937),(125,100065759346758),(126,628950012374241571540485472346),(127,100064081748033),(128,1270046982970499095),(129,38388006967746843095081005),(130,544992184660058153),(131,382841706615603229),(134,1144046262184001718),(135,1008916276217372744),(137,1008911880453030037),(141,1917053),(142,35737886392351),(143,6107160601),(144,4169428074855586521129),(145,1139534415078695093),(146,481941790480883767),(147,1157564758318907584),(148,571987942693027871),(150,9408979012006949945497),(151,1135035760232996921),(152,8892344070555104092313),(153,8892407131947151327391),(154,123153826062439),(155,72846082666530256543350977),(157,8892371093803075444872),(158,972894631259185314),(159,1148557008301629641),(161,1053961074356207706),(164,279798025736176287515989491737),(169,10625896596390231154716),(170,572019281996005449),(171,31133455736699862009528350),(172,109959686447195),(175,1008923427942727861),(178,4056957344718186047839883005968532),(179,126457259958377),(180,9335110970918818979930),(183,16107765865),(184,77380144799411771362508952),(185,1085491218744877209),(186,1144019870952112191),(187,468430991598862371),(189,279798025736176294664358576156),(190,14228111443),(191,1062978718233215141),(192,102266125508775),(195,628950012817058010399314976920),(196,131956428636255),(199,1499262),(201,3579096236798836670512),(203,53332421550100),(204,8634085138375918829601),(205,1139543211977121945),(206,71031291795385533588619427),(208,118478899786353806414454840),(209,544996034964021289),(212,508963939410108451),(213,2089050),(214,71335294367421991145013338),(217,8670811988390464225443),(218,842269348928454819),(222,1032282),(223,14462819367572122329153),(224,102261158723637),(225,14352138903129663479854),(226,8634112159975964926046),(227,4888650045273935604684349617217561),(228,1144046262452797502),(229,4686017983609693544503),(232,69825498456095),(233,292763116193030185),(234,4464440855001540378649),(236,1053968768857178194),(237,123157516902454),(238,1071986469458436186),(239,8633941017688607113310),(240,713082479246378746993755521048),(241,7822284278447064465472),(242,72844569826326987182211224),(243,72846562340419668203036763),(244,3800322043949963690031),(245,2804229396313126699027),(246,864783497633407033),(252,23576378033471526839533598),(253,4612194978517903695945),(254,959379434062127257),(255,279800141430197137805823901726),(256,572025878663045184),(258,9335025395927084187801),(259,4169432591650762858551),(260,5111763975228797887820064219201626),(263,105564391481393),(264,70730425444587573009924186),(267,4685909895017734299704),(268,314466089824101419159082418222),(269,15053002574194771812418),(270,14647178710371409477650),(271,508967238012370989),(273,972894630990676130),(274,11476992165),(276,72846488553457669969150128),(277,76775645045663053290750119),(278,76775054646251209176285279),(279,314474552046665359977875750940),(281,972894630990749858),(283,76472860084835148941729945),(284,35737886384167),(285,1941629),(286,1751961284318208030),(287,5841571669986556092340422500909080),(288,463920794297622553),(289,18611301566632267184857340650411245592),(291,468430992672604207),(293,2576145825548512307835433524723742),(294,23576414949485369715122206),(295,68727060734029),(296,38388007003777288978833461),(297,1787965339506991138),(298,3800475180631012597782),(299,2515288693821041854053952484950053),(300,68725986926624),(301,8301994212603360493704),(302,9445818463005819003055),(303,140204712927405),(304,14315236404484655906848),(306,9298240003512543969374),(309,17114595453),(310,105565599031351),(311,4169450608248966619183),(312,8855473086110156972126),(313,900782054391382107),(315,8892402623947866644649),(317,1076484020496883872),(319,36574175471423985191239735),(320,8265096213702239805504),(321,8892344063958369771673),(322,120),(324,138553498370139),(330,1135030259721920534),(331,122059347935322),(335,382836758209134611),(336,12215287865),(338,105565331071033),(340,4686036011200463487029),(343,16175161470),(344,1058458625595957434),(345,54833230954618237788357117338695614482),(346,4464472393944639283225),(347,1080969476168925309),(349,126457259868258),(350,572014334193557542),(351,18611301549295666284192799434626809881),(354,129206375243866),(355,100064081748027),(356,4021836106215918444572),(358,129206240960602),(359,8855301948775836352624),(361,129207516127322),(363,3579091739247865643085),(364,123710025097306),(365,123710024704090),(366,112713566543962),(367,122609170866266),(368,873787398689087578),(370,34155991619637124090069017),(372,105563317805113),(378,139654084771951),(379,563004383005417517),(380,873801142919979098),(381,9372081028507380973679),(382,14899429466),(383,8265006138417130242111),(384,14899822682),(385,13557252186),(386,139653010939995),(387,8486367065098930667583),(388,140754468716634),(389,1144036914724323419),(390,508967238012346416),(391,36573806518520964456980503),(392,7600932352364429648023),(393,117111747322009),(394,139654084772064),(395,572010485097439291),(396,42041724011790873243103282157116145754),(399,111063157874778),(402,14898905163),(403,909833789907419226),(404,596759038729742038647629684905),(406,123707608784986),(407,72241878047170969931948168),(409,999905782454829146),(410,129207717453914),(412,1062978720179544154),(413,13691740341),(420,16980213953),(421,1765480878622302254),(425,8781713157801966272602),(426,572013783632486473),(427,9298230999066430881948),(428,1058457525815828570),(429,8781713157803375812698),(433,72846562344939210748944474),(435,1062978718434410586),(436,8523595823),(440,1040448625468580035),(441,9482639880914614779994),(445,77681785904452526425702490),(446,5503442975),(448,7121285486198861906070),(449,12215287859),(450,76776124679011271070621849),(451,129206374842458),(452,77380144655275690619691168),(454,1058458624857383002),(455,9371810772940340797497),(456,6577414194),(459,67706708843889218244059193),(460,17046396990),(461,572019282264203319),(462,8855491103258720591963),(463,1080992568865448027),(464,105565331120219),(467,279807698175895011507852288063),(471,1080992565711331419),(472,8855491103258989027419),(473,9372026982010768015451),(474,105565599555675),(475,8634112159975696490590),(476,126457259761755),(477,8892389116999288594608),(478,130306423758996),(483,126458871218267),(485,12027736557651680100423),(486,562985691710423069),(487,1144037457097637950),(488,139650191786075),(489,70730646958641595244601435),(491,128656082157658),(493,53881774465077),(494,562996688169050185),(496,69825095720985),(497,15906382005),(505,9335025395927621263513),(507,56630956286002),(509,69825901060143),(512,69826572509275),(515,1058448729051619482),(517,122608969900226),(519,140202833862830),(520,131406673731742),(522,2292184664666115976777690148749340),(525,32342123319908009335046172),(529,69825095802939),(533,959374476729319477),(539,105565599867029),(544,9371810780640545595444),(547,140204713017569),(553,959367338091905177),(563,5704917069),(568,633902377990565717415929905312),(575,1053968770064703609),(578,97926127704614449493590036),(580,12818833502),(581,8523522127),(583,3800475174583698645014),(584,109959283810407),(586,9372081028506978320487),(596,508960090381574223),(597,1892406),(603,8855473088860479545438),(614,436899197338787871),(617,571989592027619353),(626,14647178719716587266089),(629,8855473088860211109982),(637,10625756950164750401559),(638,864793395251576885),(653,69825498677279),(654,69825901109295),(662,423388948615307290),(663,1906771832616264286537480967405586),(679,69826572197935),(688,9371765736944067092537),(690,77380144857966264375058601),(691,8523358239),(699,15033409627),(701,8892393616748611903657),(705,8892344059559786389657),(708,69825095802911),(709,4686036011200463429685),(714,572014334193713231),(745,959373384130699413),(746,8523497503),(755,14228103259),(767,508942496181977135),(780,864793395251806360),(788,2878034374362090684444),(817,1071985916682657962),(823,16913268948),(853,8855491124150650011712),(854,571992890495352857),(864,4169450606598088564777),(871,8855491103258720591966),(872,123157517164603),(913,31133492747287097298370578),(924,69826169856097),(937,213859441066002),(939,216058464321554),(940,216059135492124),(944,220457182003228),(945,224855362748446),(948,3252489),(949,213310356422684),(951,217708402933788),(953,222656205258780),(955,213860246470686),(957,217708537167902),(958,314474552046647362073450242092),(959,3219749),(967,85216312385589),(969,3219739),(974,3318049),(975,3219787),(976,3252517),(981,3219805),(982,3219821),(990,23576414949485369715179550),(994,314474552046647362073450184748),(999,3252551),(1003,38388006895684299442733100),(1011,508942495980642345),(1014,828761848514101396),(1018,33854018603831621241389086),(1022,959374476527984693),(1043,70727768735069863544283186),(1162,864791195288543289),(1167,215509513912350),(1169,31132717844420014532444178),(1174,139104127639708),(1179,13691789493),(1180,30830043577578349324943378),(1182,98532140231007493773918274),(1183,130857655681180),(1185,16980213947),(1186,139104127639739),(1195,140754468577483),(1197,132507192058014),(1201,6912958543),(1203,8389402715),(1204,69825498669118),(1209,8523751503),(1210,8523497551),(1211,468421095658692678),(1212,8523472958),(1214,69826572509246),(1216,8523489359),(1217,69825498570784),(1218,8523620414),(1222,53332488708122),(1223,508960090515644448),(1227,69825297129527),(1231,53332488708128),(1237,16980517057),(1240,1153045213624926303),(1242,46733808017433),(1251,8523726945),(1256,69826572542046),(1258,4169459615997977174057),(1261,279805884750127966435708051464),(1267,68009936495060139323367560),(1269,69826572509278),(1270,51683153862681),(1275,69826370871355),(1277,69826572066863),(1279,23576045938027306682605586),(1280,139104396091541),(1284,102266796671027),(1285,864793395117564060),(1286,77380661380308926557708457),(1288,292766415130648614),(1290,9371950397727291424942),(1292,53331817521184),(1294,8523276319),(1295,8389402653),(1296,56631157661718),(1298,6308798531),(1302,69822948237338),(1303,855785096552431639),(1304,72846562326919315621159088),(1307,1071985917353828522),(1308,69826169856094),(1312,105565599555694),(1314,4706090994732827617749172052443158),(1320,8389533803),(1321,6308978758),(1322,8523571270),(1325,499930348655099951),(1327,117111478722713),(1328,132507057873052),(1329,1085497268340605086),(1330,132507192090782),(1342,76171182144862936817508547),(1347,65289853509024612403929224),(1349,69825297080375),(1350,864793395251372126),(1355,126458804101314),(1357,1085498367852232860),(1361,819747501359702073),(1366,1071985916682657955),(1368,8560293671679284551816),(1373,105565599555647),(1376,32039412254177979615526942),(1380,22971951954095916701679640),(1383,572025879736836155),(1384,69826572148783),(1386,140204713009345),(1387,53881573171253),(1390,27505866598602031528951835),(1394,58830784970802),(1395,571989592027619350),(1400,8301994184006326198322),(1401,2271870064389243246587864055808030),(1403,58829979541554),(1404,1765463286167887918),(1405,1085491219281748149),(1406,109962438058089),(1407,58035302102285563032125462),(1408,69825297129531),(1410,9372026958920352137279),(1411,1765463285496799278),(1412,959374484983709749),(1421,382836758209249309),(1423,436884901942722591),(1424,6308929558),(1429,50583239565331),(1430,92367097372725),(1433,113262651236535),(1439,8523669583),(1442,77379554463061318086918296),(1448,4132561623149539852316),(1452,21104029974469335514477812982061695000),(1454,29017651170518961221894172),(1455,292764765326123033),(1458,283757564930498568),(1459,23576414872910430543773720),(1460,1499238),(1461,69826572574774),(1467,562984042241605677),(1472,572025876515373112),(1474,81917374799922),(1476,105565196853305),(1478,98966449619093),(1485,3579091738697908314141),(1490,810733705035440277),(1492,6308929606),(1493,131956831412335),(1495,1144037462735388731),(1496,6308831299),(1499,959374484850303128),(1501,13624737989),(1502,118761551651016),(1503,8389484589),(1505,4095645589514247020552),(1506,8389533741),(1507,1058448727910678691),(1508,123709353992393),(1512,29017208394613598349262876),(1513,4464621033074113126441),(1514,69826572542014),(1515,69826572410959),(1516,8855301946572114747451),(1517,69825901322319),(1524,382851052867067929),(1526,140754468511931),(1528,16980213941),(1529,3800349060048760324114),(1536,140754468823227),(1541,571987942693027887),(1545,69826572460111),(1547,69825498406943),(1554,69824491937865),(1555,35737819324447),(1562,68725584338964),(1563,8389353557),(1565,30789882667043),(1569,6577365042),(1572,6510305302),(1573,8523571262),(1574,463922443565129759),(1578,8523571222),(1581,69826169856062),(1582,8389353501),(1583,6510305350),(1584,56631359135817),(1586,1062978720179380399),(1591,139103993340097),(1592,5503574038),(1594,69826370871327),(1596,139104396083425),(1602,8523726939),(1604,34155032438498081972142108),(1611,5704826902),(1613,9445818456959444754633),(1614,140754468823221),(1618,1062978718233223331),(1619,23576045938032805247467550),(1629,490928097672495149),(1633,69826572116015),(1635,490928097269751840),(1636,562985691307679776),(1637,8389304349),(1640,4686035994707789045816),(1643,69825901322313),(1645,1013427027637182645),(1646,140754468872427),(1650,878300893853974677),(1651,140204713058485),(1653,1071986469458370723),(1656,9335011876332646129820),(1657,69825901371471),(1659,810737553594581141),(1661,100063678767145),(1668,102265051635863),(1670,100066833408057),(1671,2576143350272859847990536810676254),(1687,72846562344937564031951017),(1688,9371999958213174616116),(1690,873787398487720084),(1691,68726725238869),(1692,864779649745617045),(1693,9445602261084432310432),(1696,139653682085999),(1698,139654083764327),(1699,8707921659766498492578),(1706,35737684877331),(1710,1062978718233223323),(1711,126455112474729),(1714,38387527320874626991898654),(1715,139104395993275),(1717,13691789499),(1723,123709353566356),(1730,9371954865034578108441),(1732,382851601817575453),(1733,1157548814259364036),(1741,1080990369439539262),(1746,139104395993269),(1749,15033426015),(1755,15705358435),(1756,15034122365),(1757,1080990367828803655),(1759,1035951068121186399),(1760,1144052858850607199),(1761,1144046262452797534),(1764,128658296529007),(1765,105565331120222),(1767,1053968770064703592),(1775,34088820318234),(1779,1144037463138140328),(1780,436895898602479645),(1784,138554573144173),(1785,127006478950494),(1787,138552223989946),(1789,153824911901540238392472745097629421240338),(1793,633898146676459625116834734236),(1796,1144042963649233000),(1800,959373385405841557),(1804,100065759666233),(1809,1080994218401947820),(1813,837753097467387927),(1816,8486511150049094524990),(1818,71939277558298949392384158),(1820,1080992568865448047),(1822,105565600006207),(1826,56630553681942),(1834,128658296528990),(1835,105565599555678),(1841,1085480772847411358),(1842,1144019870952112222),(1848,9445746397714729656473),(1854,8892344072204908503199),(1856,8781713157804248031390),(1862,9371981919625543467102),(1868,102263104979009),(1869,1080992568865448030),(1872,9371765728147973849170),(1881,1008908579635978298),(1885,9371810782839703797886),(1889,8486367067297953923135),(1893,418870503231848477),(1894,123709353795737),(1895,7379562422875380580415),(1900,76775645045663053291045066),(1912,117111613096084),(1913,8707921675710759395486),(1914,60480119693379),(1922,123153825620023),(1926,8892344075503443386521),(1940,139654083698785),(1942,9335115465171859439803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x359402483f71245 0x8e4573828f145a 0x223442f88770af2 0x25a45468979019e) (w 0x2f407e88eb02ea 0x49c35a8621067a 0xe601c8c9d030e 0x172c3bb86710c4d)) (q (w 0x36c56e841b0ed6 0x7dc0f981f501be 0xa3c1908323104e 0xd7c37686aa8093) (w 0x21e443082cf0092 0x111c64e863f0246 0x117c19e80bd0e56 0xe467381ab17e2))) (q (q (w 0x234c07183aa8073 0x2f6443f4049911e 0x2f471e8048819f 0x72201cc039067a) (w 0x240a024c1690de2 0x15c452940db9896 0x37e5eb88af07f2 0x207207ec1450291)) (q (w 0x3f41d541239896 0x312c44d40fd8752 0x36c09180df01fa 0xe422f80bd0092) (w 0xd9443c404997e2 0x5a437886ab11d6 0xd9443f40db867a 0x23415941239206)))) (q (q (q (w 0xd9448f879f18aa 0x23ac0a2c36f06da 0x2014211881c8293 0x57406f814882bb) (w 0xecc310888f0246 0x117c19e804901b6 0x11c6d2803917e2 0x13ca024c34f069a)) (q (w 0xeaa06dc143071a 0x37e0ae8c4b1b0a 0x23a091c6f107a5 0x317c6248bb107f2) (w 0x22bc46f83610abe 0x5740918149910a 0x226a0b4c16d01be 0x2952091c1690246))) (q (q (w 0x5166428145091a 0x52606f815d0292 0x31244ba8bb1011d 0x354625837709ae) (w 0x226c403888d10de 0x48c3108149110e 0x28c09e816d01b6 0x2fc422f833d017a)) (q (w 0x2072091c0490072 0x38c40e241499b0a 0x5261d581990292 0x23ac1b28eb30389) (w 0x1ce444841498292 0x52444d8893111a 0x13dc18f82c50de2 0xfa401c833d017a))))) (q (q (q (q (w 0x5260248bf10246 0x181443b865d038d 0xd941d8866b0e1e 0x5a64758c8507a6) (w 0x157c0a68a1915e5 0x1ad41b08b1f09ae 0x514093888511be 0x5740b48621193a)) (q (w 0xcf414280bd01be 0x2fc4091841308be 0x1bbc44781490092 0x12676680398072) (w 0x2a3443680551109 0xc042ae8175079e 0x36c27b865d0632 0x117c19e80bd070a))) (q (q (w 0x2fc401c804900fe 0x15619e81750732 0xc04181813914c5 0x49c1cc8659058a) (w 0xcf40ba8055193a 0x7a02acbf10092 0x285406582c103ae 0xc0406e8d09007a)) (q (w 0x13dc32e831907ae 0xd3c19e838501b6 0x1245f881fd00fe 0xe402a82f308a6) (w 0x237c1b28876807b 0x32c37883b88197 0x15419e803d0732 0x2fc401c81fd0092)))) (q (q (q (w 0x1964778817e807b 0xcf402a8453007a 0x2fc401c81fd00fe 0x30c03c403d911e) (w 0x228c47288e307f2 0x234c2af8c5f028e 0x5bc1d581ab08be 0x3ba024ce3d03fa)) (q (w 0x21fc42a8871040e 0x36ea02ac1ab0abe 0xfe445140798dda 0x1e413182670c52) (w 0x234c0a5814718be 0xeac1d481ab08be 0x7f401e8ce71d9a 0x1e605e8bf10072))) (q (q (w 0xd7c42c8c6101dd 0x33c0d5855f00aa 0x124310807905fe 0x339c0b78ecd067a) (w 0x2fc401c81fd007a 0x87a024c285017a 0xfe45b38ac914b6 0x2e6c4c7828f009a)) (q (w 0x215c26b8c5f0962 0x221c44a888d01aa 0x117c19e804910de 0x5bc76681ab0152) (w 0xe40fe803d19ce 0xf437780bd17e2 0xf65c682fc8073 0x255c5f68bb70605)))))) (q (q (q (q (q (w 0x362a024c94306f6 0x3bc2026c2fd07ae 0xbf402ac301171a 0x12475d8a8d0aba) (w 0xe8447540798072 0xf5a03cc079017b 0x30e27784f3171a 0x45c19f8cf70445)) (q (w 0x142430c80cb89e6 0x170a03cc03900f2 0x33e2638b45022a 0x2eec180855d0d9d) (w 0x1e4286839d09de 0x32942e940db91d6 0x3be162837301bf 0x1434102820d0105))) (q (q (w 0xc02041c2371286 0x15746258123977a 0x14340418175151a 0x2bc2041c0db00f2) (w 0x20c429886d050e 0x20e03c80390542 0x89c06dcbbb0c75 0x2e1209cc92d06a2)) (q (w 0x359c01c8a090542 0xe4286884709e6 0x250a041c08300f2 0xec40a141458626) (w 0x52601c8846828f 0x5240a28a0915e1 0x20c03c80390542 0x199423d8b0880f3)))) (q (q (q (w 0x211c223825f0542 0x13f2041c0790072 0x196408a84710a1a 0x211c041892d128a) (w 0x1e4223872b0072 0x1862041c079027e 0x4b40418d670072 0xbd4642407980f2)) (q (w 0xe4024808391d6 0x16ac02a804c822b 0x4541d9803900c2 0x13404180c2809b) (w 0xd741cc404d8072 0x20e4a2804c80ab 0x112c01f83950281 0x13b45d284071e5a))) (q (q (w 0x30e1a08943171a 0x315208acbbb1ab9 0x329408a8d350112 0xd0427b8cf11776) (w 0x134024808311d6 0x16ac06140498072 0x45660085b50b66 0x18d201dc03b1db1)) (q (w 0xec69c803f04f6 0x101c08a84ef1776 0x1bc40418049171a 0xee01c804d00f2) (w 0xc7c18085ab09e5 0x13dc5dd83028093 0xf2041c1170222 0x1c2c06d84f71b16))))) (q (q (q (q (w 0x20c1a8892d044e 0x1bc403c403d8072 0x3b3c1fe8ec2822b 0xf46258a55022a) (w 0xee475803b009a 0xf63788573096d 0xf9c37880ef1b85 0x48c2ae89430e12)) (q (w 0x14342778bed00f2 0xe7c475404d8076 0x21c1f980de81df 0x1e402686f101de) (w 0x14342778bbb1aee 0x4e41d9404d8076 0x1f45dd804d063e 0x143401c8d7709de))) (q (q (w 0xfa44a1403b8076 0x12da026c50909de 0x1e417e86f10aba 0xf42798039171a) (w 0x51c475403d80f2 0x21e01d8509009a 0x80c21b822b0305 0x11c04386f1125a)) (q (w 0x23ac01e807d0ba6 0x142427783e509e6 0xee03c803b009a 0xec27b8a0118f1) (w 0x44432f8350807b 0x359c01c830318f2 0xec6b383b4809b 0xf45dd804d11d6)))) (q (q (q (w 0x1424067403d8076 0x66c01d803d0e76 0xee03c86ef0076 0x157436786f11b85) (w 0x49c60088eb0612 0xebc1ce403d8076 0x49c60088eb007a 0xe4030403d8076)) (q (w 0x5d437884b6809b 0x2eec06688eb0e2a 0x24b408b811109ee 0xec093804d0e16) (w 0x1f4051403d807a 0x3c41eb84f709de 0x2e341eb84ee809b 0x1ff40ed40618146))) (q (q (w 0x27fc281407981d2 0xa1c146885706de 0x1a14220829d0dc6 0x77c38a871106d2) (w 0x21e0dc85ea80fb 0x16c5c4807900f9 0x1bc423f40798152 0x1e60308079019b)) (q (w 0x15740668b8900f9 0x2a403c8bbb0602 0xec01c805b00c2 0xedc303808680c3) (w 0x1044066805702ca 0x3dc17c840b0aba 0xf5c678830101ba 0x13cc27b80a31776))))))) (q (q (q (q (q (q (w 0xec01e804d00c2 0x3346e5404d8072 0x1346258c850e1e 0x2992026c28511d6) (w 0xc0c02bc36301ee 0x103471a4061858a 0x11dc51b80a10416 0x2e9427781411776)) (q (w 0x28c0898b8d19ca 0x1f6227863480f3 0x1e655685d300f1 0x103469a84a50621) (w 0x28dc050820b0656 0x13dc0518bbb08ee 0x2ab403e807909e6 0x312c642835d0cd6))) (q (q (w 0x174c27b407980c2 0x33ac03e8ea11776 0x23d434886f10142 0x22bc2af8c6109ae) (w 0x184182807911be 0x13432989430682 0x13601e803b0072 0x1e6074842b1d65)) (q (w 0x1e40e286f11519 0xec5c4814309da 0x157472b40798072 0x1e427b8bbb0602) (w 0x379a03cc285009a 0x31c49f86c503de 0x13dc27780a3018a 0x282c113823101b6)))) (q (q (q (w 0x3374329808306a2 0x13401e803b0072 0xf403c88ea807b 0xf402683b4807b) (w 0x2eec18f403d91d6 0x250c1f4822c809b 0x1844a140798072 0x3004093807d8ca6)) (q (w 0x2e3467b8210810f 0xd041f4831309ee 0x122404380391286 0x1e601d803d00f2) (w 0xe00183c90a5d 0xc49e85d11b91 0xdf44ba877b0f9e 0x92438784d714aa))) (q (q (w 0x30c27b4087863a 0xd041f484c302d6 0x51406586531286 0xe840438c01024e) (w 0xc146258c8511a6 0xe401d803d0826 0x1e3a01ec8eb00f2 0x35475982fd06ca)) (q (w 0xdc203cc55d01d2 0x1e472b4087859a 0xed401c803b007a 0x267a01ec8eb007a) (w 0xf203cc14b0a86 0x1bbc1c140a18dda 0x2cc39186e48187 0xe0c0f48c270126))))) (q (q (q (q (w 0x1bbc4b184d710c2 0x3124050888f11c2 0x211c5c488d30356 0xa1401d8039007a) (w 0xee1b085fe8073 0x2d201ec28b04a5 0x218202ec05d0116 0x238c47588e50736)) (q (w 0x286378808b911e 0x22d2059c16f1c12 0x25dc0bd40b58072 0x250a062c10709fe) (w 0x198a063c301058a 0xb6401f820b0726 0xd4a063c0c705b6 0x25459040cb925a))) (q (q (w 0xd0406540958afa 0x19ac62580298052 0xb440628afe8197 0x228c430828f1602) (w 0x19ec065856710f2 0x32e2be8e98818b 0x19d40b78b690189 0xe405988e5116a)) (q (w 0xfc07b82fc818b 0x33e35286a3019b 0x1c4a06acbd10d7d 0xb6c01f40c5818a) (w 0x218464280c681bb 0x1a8c06e80ce818f 0x211a06fc6a5019f 0x25dc328833d03a6)))) (q (q (q (w 0x92c1fe86e113aa 0x1fbc06f88e10576 0x1c044b98c85006e 0x21e445180c70c42) (w 0xd941b78b6b016a 0x3140b7836b06da 0x2ce44780b311ca 0x23aa062c2d11421)) (q (w 0x37c01440b38166 0x2ce05982848053 0x176c5c48c3b02ad 0x211c1378c750bb2) (w 0x239444788e311c2 0x23ac71c80251b6e 0x62a063c0a1050a 0xa8c14584b317a6))) (q (q (w 0x2c6c035877f0fb2 0x153c314891f0eee 0x19143218c750916 0x239414288e305ea) (w 0x2e2445a888f0826 0x2cc0638285108e 0x23ac19e80390b32 0xbd44fb887880d7)) (q (w 0x1ae475806b111e 0x312c3b180030435 0xa42b98ba90b12 0x19f405a88e1099e) (w 0x2cc20986750cf6 0xe472831d00d6 0xa7c595846f04ad 0x2c6c2e484150eae)))))) (q (q (q (q (q (w 0x247c3bd803d0dca 0x31d4267848b0a9e 0xa401288e11dea 0xcf44238b89190a) (w 0x1c044728003016a 0x932001c06b0c42 0x133c38985d507b6 0xe001888e8053)) (q (w 0xa12035c30d01a9 0x5e40d840038006 0x218414780c50dca 0x1d423386c10de2) (w 0x1d647084cf111e 0x1bc443082d103fd 0x1ea4470888f00ea 0x13ec1d64075806e))) (q (q (w 0xf2c28281070d5a 0x2184168828f1886 0x1f4403a86b90de2 0x32c3bb87630f32) (w 0x2aec44784130b32 0x239433e867b10f2 0x22d46a288e1099e 0x290400180b30072)) (q (w 0xe47582850006 0x359c00140759b4a 0x15cc39d83088167 0xc0598a8d0aba) (w 0x34c2063c6f111d6 0x35c1b289f71bbe 0x7142ae82fd10f2 0x2cc06380031b4a)))) (q (q (q (w 0x36dc0e040d5911e 0x1d445a884709a2 0x2cc06a80c70072 0xe001804511d6) (w 0xc4694045862a 0x2ce47580ff00eb 0x223c05985d116d1 0x49c64e80448167)) (q (w 0x2cc5d540458006 0x64c10f40c791d6 0xe9a06ac6291912 0x37a206bc54b095e) (w 0x35c06a40df9b12 0x15b406f87130a3a 0x238442387110ade 0x234c06388e5116a))) (q (q (w 0x23ac01c80451712 0x223c05980250006 0x15a403a4045850a 0x3952063cdf30167) (w 0x14b2059c0c70166 0x23aa021c4e90086 0x134402140b38166 0x158c0df85890f26)) (q (w 0x152c16b40438a7a 0x2aec4c28074818f 0x23ac02280b300fa 0x146c0218d0e80eb) (w 0x10e29e856309a2 0xda45ed83c51581 0x343c06384e70a56 0x1f62b184d10a36))))) (q (q (q (q (w 0x1ad418b80431169 0xa0403e40438c42 0x1ad446980431112 0x1d402280b30c42) (w 0xe47580390006 0x1f9c19180e11271 0x2bdc062828f0076 0xb441478ae50136)) (q (w 0x239447188611c7a 0x6ac05a84d1111e 0x369401dc33d10f2 0x327400186ef0006) (w 0xa021c0030e56 0x1bbc0018ce70076 0x31c020403b8006 0x157c05b8079144a))) (q (q (w 0x223c0cb82730826 0x218429e84d109ce 0xe446988e5116a 0xec00782990356) (w 0xc37780430006 0x1bb4001403b850a 0xe40be81d88083 0x10401d80030e1a)) (q (w 0x1163958c008087 0x2184470826d014d 0x6ac02180451412 0x10401d80031712) (w 0x10614280030dde 0x1dec022c3f70439 0x133425481e91656 0x218447288e10a7a)))) (q (q (q (w 0x134444788d30706 0x211c0d586ed116a 0xe4021800f1712 0x1bbc01d80410006) (w 0xef2001c2850006 0x8d47118349063e 0x1cfc19b8c6f0e16 0xd1c00140398006)) (q (w 0xcdc63780708077 0x3bc020c6f10006 0xe601c800318de 0x21e4021c3370005) (w 0x36dc45a84cf15ae 0x10401c803b108e 0x75201cc00318de 0x134279403b848a))) (q (q (w 0x2a2c7158a448083 0x1d616980cc809b 0x1e642f89ed101d 0xe44308f0510f1) (w 0x27ac5b440438086 0x239402180391b56 0x7ac003403991d6 0x1f637680388087)) (q (w 0x36dc04dc3910355 0x2b5403e83371412 0xe437780390006 0xefa01cc003068e) (w 0xe203ec15b0716 0x23a4001c0031356 0xc08d88e88073 0xc041668332814f)))))))) (q (q (q (q (q (q (q (w 0x2d637882a08167 0x18a205bc5d5045d 0x122c66582f701ca 0x218407383db012a) (w 0x2d401c86f111d6 0xa1437688b5108e 0x31e11d857a818b 0xa0c03280c90b05)) (q (w 0x1965c48b2d1e1a 0xccc10a81cd0339 0x3724314819f194e 0x3bd412385dd0aba) (w 0x1c1e083c3144a 0x1a45f480e7186a 0x21e466588e1167e 0xa2c1ed85d50002))) (q (q (w 0x133c47486e5051a 0x27fc64b40c98006 0xa3414583db02ae 0x176a066c4cf0dca) (w 0x33428e868b0052 0x44708b3f0192 0xc26788e90baa 0x10e17b80428053)) (q (w 0x133c1718be901ce 0x1f2c24240c99996 0x39c17b802700c6 0x1724064881100ca) (w 0x133c66580290b8e 0xc20988e911c2 0x6cc0c280ec804f 0x6dc1c080a7111e)))) (q (q (q (w 0x14142ae80890666 0x1c1e083c3144a 0x1b94430828b051a 0x13a42a280e707b6) (w 0x20444da84cf00d2 0xc474800110f2 0x171c2e48042800f 0x19c07389b5000e)) (q (w 0x133c474881105c6 0x15c43c40078006 0x30dc053829708f6 0x2ac420283ef0002) (w 0xa0c05f843b0932 0x238400385170032 0x17b4263841311d2 0x211c47580271abe))) (q (q (w 0x91a003c003018a 0x1d4c047876b05ee 0xb8c5f4808d07b2 0xf7472283fd1996) (w 0x91c0664019899e 0xbdc5a88704804f 0xf7466586b5165a 0x5dc00c85d5004e)) (q (w 0x23a42678b3f07fa 0x8246b540298006 0x21e40b180290b06 0x6440883550002) (w 0x133c59f83fd02ee 0x1f12014c00311d2 0xa44478b8905ee 0xf740bb8019004e))))) (q (q (q (q (w 0xff459f85d50c42 0x228c4708dcf099e 0x66001816711d2 0x9e0788a6100ad) (w 0x211c47580070031 0x8c69b4007818a 0x1c0d5800f11d2 0x313438a40078006)) (q (w 0x1c45a40198afa 0x1a441ad4007850a 0xc003866e8053 0x330c3ac834a800f) (w 0xc4748bc5049e 0x23ac37888611996 0xc00388e911ca 0xd44fd806a8087))) (q (q (w 0xd41a5837e806b 0x1d64388812b0f76 0x2f141278d4512fa 0x23ac47080011996) (w 0x166420988e911ca 0x10c0128847074a 0x177a01ac003000e 0x1c4c02bc24507fa)) (q (w 0x54165805c80c7 0x18a405784190242 0x18c1bf8b0715f2 0x1da43df879b02a6) (w 0x1dcc3b087590256 0x2f1412787130ede 0x35144f58ccb0002 0x228c47288eb11c2)))) (q (q (q (w 0x10c012803511d2 0xe942cc8007108e 0x30dc0d540158006 0x10e00188e9006b) (w 0x5202ec6ef0541 0x162c25540158086 0xc44788e90087 0x18c61b81bc80c7)) (q (w 0x6ba031c00311d2 0xaf43d285c917a6 0x1df43ac85951302 0x162c6a2851d0206) (w 0x155c0d581bd1702 0x238438385550a8a 0x223c5c48063004a 0x54474884711ca))) (q (q (w 0x19bc45a8003000e 0x1fd2003c2850006 0x32142ea8c250492 0x28c200ac4d71896) (w 0x6c4ad813b1cc6 0x181428481731cfa 0x19608582a280c7 0x174403180151145)) (q (w 0x23a4011862111ca 0xc47485770006 0x18c021888e80c7 0x1c1400188e9000e) (w 0xc42388e911d6 0x8c3488d2e8087 0x1fd2031c6070c7e 0x32144ba85d506d2)))))) (q (q (q (q (q (w 0x1c12033c4d70ae6 0x18e00188e900c6 0xc469896711d1 0x10e02188e500c6) (w 0x23ac02185731be5 0xd6c63280ce8087 0x21e4382863f0046 0x1a600188e90002)) (q (w 0xa631f80290045 0x2362ea89750c51 0x23a447280290e09 0x1a45d788790006) (w 0x132034c043108e 0x13244e3898500a6 0x21dc7598a0910aa 0xa41dd83390452))) (q (q (w 0x9f4303863f0046 0x23a436887050de2 0xc47280630de2 0xcca014c04300d2) (w 0x7746328ceb01ba 0x3bca026c6910672 0x13443c40538672 0x1c1431f80230002)) (q (w 0x13600188e9108e 0x23940268dab1be5 0xa647580430052 0x10e32585470e05) (w 0x135c2b983690119 0xe40218bc518ba 0x8ec029404d8052 0x14a031c879065a)))) (q (q (q (w 0x154431f86290232 0x36ac1b487070e0a 0x21e450f8c1311a6 0x236378807080d3) (w 0x18ac2e68bc503f1 0xc74180843d0c4e 0x25cc2ae857d011a 0x238c6f889d117aa)) (q (w 0x13401c86b505ea 0x18a046c0030052 0x13401c88470002 0xbd44e34063811a) (w 0x1a2046c6b511a6 0x2344698001178a 0x211c026803900c6 0x1592014c8eb0052))) (q (q (w 0xa2026c6990e62 0x157464d40298dda 0x70c62e876a80c7 0x9dc73e8a6480d3) (w 0xe1c6b5408d8a12 0x18632a8060811f 0x21e44b380af9ad6 0x211c4e38dc90002)) (q (w 0x234c47488eb0052 0x16c02740bf8006 0x33ac0ee802701c6 0x21e44308cc70546) (w 0x18fc5a882210cd6 0x29c2a882170396 0x1c1c38280b1138e 0x1ad44238dab04a2))))) (q (q (q (q (w 0x2fc44788d311d6 0x234c4b3800311d2 0x1c42027c00311d2 0x2bc6a08dcf00c6) (w 0x23a4475800110f2 0x28e202dc0030e8e 0x23464d88e30aba 0x1c02d8d5f0922)) (q (w 0x23ac01488e1108e 0x189a02dc04f0e8e 0x18e38887030a4a 0xe9415585d50f79) (w 0x287402886e4811b 0x20b404688610706 0x312c66b88a3018e 0x238438886890d16))) (q (q (w 0x23ac2b9804f0052 0x211c000805b09ae 0xaca028c00311d2 0x8842ac815100ee) (w 0x1e643278021198e 0x1ddc3cf87ab0f5a 0x2cfc2b3851d123e 0x1c1423780010552)) (q (w 0x211c00384e10e0e 0x23ac35a802911c2 0x223c027859911d2 0x29c001862100a2) (w 0x13e00182888043 0xa46db80c30135 0xc02010c021001e 0x21e4200805186b2)))) (q (q (q (w 0x157452888e30002 0x23ac6a288e90e22 0x16e00188e111ca 0xbe410781850369) (w 0xbf41668ecb00ca 0x1a41808b5d00ea 0x1c1c2a787050c96 0x15744e3805b111e)) (q (w 0x3514528871111c6 0x2f1400384e111d6 0x84472800110f2 0x23a4423802911c2) (w 0x4044c6405b8006 0x234c2a08c49133e 0x31743b087970002 0x6ac0218847178a))) (q (q (w 0x23a401088e500b6 0x1bc07d40658006 0x24c41688a3091e 0xfdc02284e504fe) (w 0x1c43083830dca 0x2f140218c5d0ede 0x239403284d70e66 0x23a401488e10042)) (q (w 0x1bbc001805b0356 0x4740f0406980b6 0x1141648d5504d2 0x3bd401e86e50536) (w 0x223c38281a109ae 0x1e6c032859900d2 0x31743b787610eb2 0x2f1402d81ab0086))))))) (q (q (q (q (q (q (w 0x238401088e5004a 0xc01488e9108e 0xa600188828043 0x22b201ec0031069) (w 0xc46e40458006 0x19600188f280b7 0x2262037c0031201 0xc43540758006)) (q (w 0x23600180d280ef 0x37da049c00314f9 0xc6f8409b8006 0x2c60018dc0814f) (w 0xbea05fc00306ad 0xc09740c38006 0x31e0018494818b 0x992064c0030529))) (q (q (w 0x8414240038006 0x6c12d8e02819b 0x5cc54b816114ca 0x326c26380051cfa) (w 0x298454387470a12 0x58400d830b093e 0x1473e81731936 0x34d2002c509098e)) (q (w 0xda410c40cf81e6 0x34e2b1854112d2 0xa643982010051 0x177a06ac3250c4d) (w 0xafc00981a51786 0x266309809881af 0x21c400cc019012d 0x335c45040979d66)))) (q (q (q (w 0xaac04b80af01a6 0x5405740df874a 0x406f887b114a 0x11200ac6210d6a) (w 0x2be05880650032 0xaac05780151b9d 0x56475816705c6 0x1c00a80991021)) (q (w 0x2cb41718b890542 0x561428847019a 0x12fc003850d0b85 0xa842c181631666) (w 0x2e244088747019a 0x5406682e3165a 0x33200ac285108e 0x33405a801500ba))) (q (q (w 0x43c02b824a802b 0x1c446df812b0312 0x127c05540579b36 0xb3404983d50602) (w 0x19ac04780f705f2 0x15a44e38e9b04e2 0xe400080d310f2 0xaac1d2800711a6)) (q (w 0x27aa02ec01511d6 0x174424884d01d2 0x176377801511d6 0x17602e82a10041) (w 0x23e2be83790e29 0xfa00ac01511c9 0x21e2049c32d066a 0x2f2445140018002))))) (q (q (q (q (w 0x1442ae81551ad6 0x294402e800711c6 0x10040de8001002a 0x84150818f002a) (w 0x601c88e1108e 0x1b9433b830f0571 0x1a2003c1a70346 0x1c52000c001016a)) (q (w 0x11ac15a401596ca 0x14632584ad0e06 0xea00ac57d0029 0x3d448f871313f6) (w 0x4c02880150eb2 0x42c05d401392e6 0x2f1400987070212 0x5618f84f68027))) (q (q (w 0xa1201dc55d01a9 0x2d7c03540018002 0x2e2401040138026 0xa64000c2850002) (w 0x1f5c3bb82608043 0x223c00488e480a3 0x265678cd10002 0x18fc0118a650db1)) (q (w 0x2bec3a382ef00fa 0xb6c180405d8002 0x24dc13a82c5007e 0x4011833500ba) (w 0x18a410a8352807f 0x287c383808f0aa2 0x1a2c6e48d4514c2 0x234c4e3866b0d12)))) (q (q (q (w 0x1a643c88eb11c2 0x24da01fc03f0e09 0x1574180806b858a 0x452889eb11c6) (w 0x1f401f88e480fb 0xd1447588e100d2 0x1d1c002403f8002 0x1c440048dc91a8a)) (q (w 0x228c2bb85090ae6 0xfc47588e119ae 0x39c40b8400590f2 0xac41f682db02b6) (w 0xb1431a847d14ca 0x2bec31f89370e8e 0x2efc472870511c6 0xfec04780b7015a))) (q (q (w 0x133c4698b3f1996 0x1445a8201186e 0xe9447088eb10f2 0x36fc74640058002) (w 0x428482328013 0x13142ae8136807f 0x4c403689371516 0x25f447284d31022)) (q (w 0x21e443086d106ea 0x400288e111d6 0xd941e640058072 0x32ec2378b5080d3) (w 0x1a4383870518b6 0x25f455d8879111e 0x23ac00288e11576 0x3c08d40058072)))))) (q (q (q (q (q (w 0x35a03ec00500d3 0x2661fe8963023e 0x16e203ec07d0071 0x9ac00240ab881e) (w 0x336c00040b18072 0x3b3400040b58162 0x218412088a2816f 0x2dc37781ab1022)) (q (w 0x238400280b1016a 0xadc37780048163 0x6aa03ec07d0162 0x1f400280b18bce) (w 0x95437240058072 0x2d6378800480fb 0x236205dc02d0359 0x23ac4b38877159e))) (q (q (w 0x34e05a82b6819b 0xdd460581291ac9 0xf8c19440d5851e 0x24da06bc0010d22) (w 0x37e00080bb8176 0x37c070c655126d 0x1ac31a40df8002 0x38400080050d22)) (q (w 0x3a04170406b8002 0x2fe05f81dd01d6 0x1ac05a855d1cc9 0xce405f82fd0356) (w 0x8ec002806b0d22 0x405d800480d7 0x2fe06a8866816b 0x1ac069823b0169)))) (q (q (q (w 0x174403388ea80d7 0x1bb435a806b0c42 0x2b3c05f40b5800a 0x142e888eb10f2) (w 0x1bc405a806b0c42 0x46c00286ed000a 0x1ae49b8000800b 0x13600083e30099)) (q (w 0x217a002c0050071 0x351a05ac82b05aa 0x57c31f80231776 0x114c1a181910e0a) (w 0x238205fc0010016 0x53c4c1877707f6 0x2fc0148c17143e 0xbb43db87b90f3a))) (q (q (w 0xaac1d280050152 0xc7a014c021039a 0x7940db8e1105ba 0x9f41f484f7054e) (w 0x57a05fc001126e 0x405f80a30082 0xb1402f8d468083 0x1ac015802d0caa)) (q (w 0xb0c01480410236 0x234c4758001000a 0x18fc1b380c48083 0x114c49b82250e0a) (w 0x36202fc001000a 0xd9c5328181013a 0xb432a82c51536 0xb0c08d806b0056))))) (q (q (q (q (w 0xbac416402b800a 0x104015806b9022 0x2882015c577000a 0x25c4388715055a) (w 0x2dda020c0051d66 0xbb45ac828f06ea 0x1ddc5b387b704b2 0x10450f83fb182e)) (q (w 0xe9400280a900da 0x4010800919e6 0x10670c80048013 0x23ac004c00911a5) (w 0x10601581cd0082 0x15845518cfb0011 0x260158041000a 0x2413e805d0e09))) (q (q (w 0x5f409288fc8057 0x1c5447a888510da 0xb6c1d1825d14c2 0x24dc26281370aba) (w 0x4c42c1835d068a 0xac004874700da 0xac0028e190002 0x2402a85828083)) (q (w 0x140158e190082 0x10616c80dc8057 0x1d1c0b183890b7e 0x24035800115f6) (w 0x156002802b0586 0x9d40208afb026d 0x1c5202ec0010262 0x24dc1ae84c51362)))) (q (q (q (w 0x58c02ec05d077e 0x154551856100da 0x243a380050586 0x2202ac0010056) (w 0x15cc00c409782e6 0x23ac61b88b7113a 0x22dc66b889c8033 0x25c00c409d986e)) (q (w 0xaac02a80a90262 0x1200cc0010012 0x6600c802b00d6 0x158403681310139) (w 0xac02a80191546 0xe400080050012 0x654041802e8013 0x452f84530136))) (q (q (w 0x2400282e90033 0xbe17480048057 0xe42bb802b1b71 0x1fb400680728057) (w 0x7b404d807f0586 0x2222006c001000a 0x141cb888d0402 0x24015838f001a)) (q (w 0xb9c01e400d800a 0x14015800d00ea 0x9e40f2400d8012 0x2040db8191008e) (w 0x476685090466 0x1476682e88057 0x156000800d0012 0x122c2cc80cb0485))))))))) (q (q (q (q (q (q (q (w 0x223c28e88b51146 0x3440b388e111d6 0x3400486b50152 0xbc0008055039a) (w 0x3e4002400d8012 0x12006c009001a 0x26004800d054a 0xb5403b400d8de2)) (q (w 0x3470c402f807a 0x4006806d000a 0xe406b811a807b 0x1c1201ec009007a) (w 0x144b380df018a 0x140178009016a 0x172004c03d001a 0x158401782c30bce))) (q (q (w 0x2409881630e8e 0x1401e8aa300da 0x341528001001a 0xa40574009800a) (w 0x2c05488eb11a6 0x432006c0010556 0x3600680298012 0xf62b189670005)) (q (w 0x5202ac0ad11c9 0x22d449b83e9058a 0x15a474d80030402 0x23ac1d288d3007a) (w 0x24da001c0010012 0x30c10088b5027a 0x12c01980570146 0x23ac0e683a511a6)))) (q (q (q (w 0x2402c801d0556 0x3864000800d0006 0x1bc4001c005001a 0x41f180ba801b) (w 0xf60048070802b 0xf400180cd0029 0xe00680390012 0xdc05683fb11dd)) (q (w 0x23ac01c848b011e 0x3b3417688b50f72 0xaac0e683a50152 0x34ea006c0010042) (w 0xc0402480410b5a 0x560008937058a 0x5466b8acf00cd 0x4f44518dcf0c42))) (q (q (w 0x21e4006801d0066 0xd1401680470096 0x9449b8003000a 0xe447580010012) (w 0x122c0478054801b 0x5645a803911d6 0x360048879001a 0xc00280b71c31)) (q (w 0x1bc400680288007 0xbb2001c003001b 0x1dcc3ac87b90696 0x2b4445a824f1996) (w 0x23ac01088e5178a 0xe4004800510f2 0xc0e683a50152 0xe002800d1c32))))) (q (q (q (q (w 0xb1a006c07b0001 0x23ac469887900be 0x760048003019a 0xbc06386f100c9) (w 0x240018005003a 0x40b189e6803b 0xb0c006801f003a 0x140358003000a)) (q (w 0x5443c40038006 0xe00180098012 0x23ac05785770031 0x2a40018ecd14be) (w 0x1bc400480010556 0xba40028003054a 0xc07c80050006 0x263778003800a))) (q (q (w 0x6ac00580b7078d 0x1470c80010006 0x259c46c400d8012 0x7ea00ac0030356) (w 0x228c00a88d30abe 0x4200ac0030356 0x16c064855f0112 0x5bc00a806f008a)) (q (w 0xb0c005807f016e 0x3402681ab000a 0x1470c80010006 0x2c4001400b8012) (w 0x3432005c0390016 0x2c00180050dde 0xc00482a48007 0xcc40004003800a)))) (q (q (q (w 0x41988002800b 0xcec03080028013 0x6ca005c0010006 0x46a006c0010322) (w 0x4001833b00c2 0xc0c162833a8023 0xe200ac001004e 0x762bb80198022)) (q (w 0x740008ecd0bcd 0x200cc0390032 0x36c27b401d94be 0x894382863f0046) (w 0x7e000807f08a6 0x2013c2f30001 0x644000402985e2 0x86010818c805b))) (q (q (w 0x2017c07f0001 0xcec00040338fda 0xf67088000806f 0x2020c0b90001) (w 0xf9c19340018466 0x1c1c2a084f7058a 0x1c1402080a711a6 0xc01b802f0032)) (q (w 0x10400e801e8083 0x2c1409a8306803b 0x15dc0d588eb1b36 0x36e40048019003a) (w 0x18fc02980a6803b 0xb1407b8302803f 0x29c4698541003e 0xc01b87050e0e)))))) (q (q (q (q (q (w 0x18ea00ec01d0032 0x2cc203820b05be 0x74001800d0126 0x2dc053863f0bce) (w 0x8fa020c019003a 0x1dac3b0823d0f36 0x39c04a87131976 0xdac16883cd0e2a)) (q (w 0x2a443088eb111e 0x2dc45a85990012 0x22d401a8041003a 0x8ba01ac01d016e) (w 0x159c472864d0a9e 0x23ac267888f1996 0x640d580b7116a 0xca00ec01d0012))) (q (q (w 0x19ac67584eb004e 0x179c2b9802f0e22 0x18fc004800311d6 0x7401a8019014e) (w 0x1d9c3bf8020804f 0x1c00b81cf0522 0x135c08289db034e 0x223c43088e1105a)) (q (w 0x2454472864d041e 0xd400480190152 0x1e01386ef003a 0x1c1200bc0190049) (w 0x1bc4003c017000e 0x6600e8704802f 0x2f200ec55d0165 0x6400380090dda)))) (q (q (q (w 0x2392003c039002e 0x234a00bc0230016 0x335c4b388a30056 0x6600b88eb0052) (w 0x302013c06711e9 0x1f428282910526 0x24426b85710aea 0xe84436881d13da)) (q (w 0x240138019111e 0x5c0118621000e 0x5c00482e8802f 0x239200bc8e5000e) (w 0x5e0118017001e 0x24c059802d0369 0x10044f588d30aba 0x8c00188eb1e52))) (q (q (w 0x2d7a00cc8e10d6a 0xa4c6fd8bf304c6 0x123c1ff807d0522 0x1bbc43080fb0122) (w 0x258c00482e9111e 0x640d584d7023e 0x192c326881111c2 0x18a00bc007002e)) (q (w 0x36dc47588e31b92 0x5e00b87048033 0x22d4017cc370029 0xd600b80338006) (w 0x2c841c981bb145d 0x2cc469855d0126 0xc00680290a9a 0xdac07e88e48083))))) (q (q (q (q (w 0x223c003881111d6 0x104430809118e2 0x133c38385450aaa 0xd440882e9116a) (w 0x46c0048017000e 0x30dc00b88b4806b 0x237a00bc0350356 0xd600380790ae6)) (q (w 0x33ac5328133065d 0x628484c70002 0x20dc40e8099115d 0xda020c159000e) (w 0x6c02080010caa 0x7b401385770b32 0x5431086b5000e 0xcc0018009002e))) (q (q (w 0x5612c80508003 0x5428e854f11dd 0x5340e88cc91306 0x1c40888d311d6) (w 0x40c0094015911e 0x20b44728d4504d2 0x7b400a8599167e 0x20440018005111e)) (q (w 0x23840008017000e 0xec51c400191d6 0x238447588e31b92 0x4e0008db70046) (w 0x4c00080230031 0xb92009c0690003 0x6a40d287a10042 0x258c5af86290ede)))) (q (q (q (w 0x83c5e28043023e 0x20b4470888f11ca 0x4c00081ab1022 0x5c003800903da) (w 0x4e00383d08003 0x5637883a1055d 0x5e004800b0002 0x142401f813b03cd)) (q (w 0x5c08d40198d22 0xc0c1628036802f 0x5c382801f01ee 0x12aa00fc0030002) (w 0x1c475881107c2 0x22a00fc01f0002 0x5c00186f1000a 0x2f1a002c001003e))) (q (q (w 0x200bc02d0372 0x601c80050dda 0xc01b844f08f9 0xf404f80ce800b) (w 0x130c3698a65000a 0xc01b83e90caa 0xac04680010bda 0x240018029001a)) (q (w 0x40128d5f02ce 0x2aa002c11b010a 0x1cbc2638509141a 0x6ac0078023009e) (w 0x357c01285ed000a 0xa002c00102ce 0x22d4012811b005e 0x160008039000a))))))) (q (q (q (w 0x4408d8009002a 0x3e4b38034801b 0xf469a80a50165 0x1bc4003808705f2) (w 0x5c006800102de 0x1bc40098003000a 0x265c0f14011800a 0x1bc40018017003a)) (q (w 0x23ac1d08007000a 0x1bc443080110012 0x2840024011800a 0x26008800d0012) (w 0x2600486ed0009 0x1bc40058019001d 0x14003801b0006 0x24000803115fa))) (w 0x2400080310066 0xe400286ed0236 0x50a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1481 94)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R u43 Z1763 43),Z2667⟩,⟨⟨Z466,Z4087,Z466,Z466⟩,(R Z1212 u72 72),(R u7 Z1965 7),Z2818⟩,⟨⟨(R u6 Z635 6),Z4163,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3158⟩,⟨(R u65 Z830 65),Z1561,Z2410,Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4033,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1837,Z2700⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4105,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R u71 Z2003 71),Z2841⟩,⟨(R u7 Z697 7),(R (R (R Z1450 u30 30) u61 61) u157 157),(R Z2274 u107 107),(R u123 Z3254 123)⟩,⟨Z900,Z1585,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),Z1866,Z2755⟩,⟨⟨Z566,Z4122,Z566,Z566⟩,(R Z1369 u89 89),Z2048,(R (R Z2885 u64 64) u184 184)⟩,⟨Z735,(R u94 Z1517 94),Z2332,Z3307⟩,⟨Z935,Z1640,Z2486,Z3613⟩⟩,⟨⟨⟨Z428,(R (R Z4070 u50 50) u114 114),Z428,Z428⟩,Z1163,(R u6 Z1912 6),(R Z2800 u114 114)⟩,⟨⟨Z599,(R (R Z4147 u50 50) u114 114),Z599,Z599⟩,Z1390,Z2117,(R u57 Z2927 57)⟩,⟨Z781,Z1536,Z2384,Z3327⟩,⟨Z994,(R (R Z1718 u2 2) u50 50),(R (R Z2620 u59 59) u179 179),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1778,Z2681⟩,⟨⟨Z474,Z4091,Z474,Z474⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2823⟩,⟨⟨(R u6 Z648 6),Z4167,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2260,(R u94 Z3199 94)⟩,⟨Z856,Z1565,Z2418,Z3417⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4039,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1841,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z527,Z4109,Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),Z2019,Z2847⟩,⟨(R u7 Z704 7),(R u94 Z1457 94),Z2283,Z3292⟩,⟨Z911,(R (R (R Z1609 u30 30) u64 64) u160 160),Z2466,Z3505⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4057,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1880,Z2762⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,Z1378,(R Z2059 u72 72),Z2896⟩,⟨Z751,(R u94 Z1522 94),Z2339,Z3311⟩,⟨(R Z949 u67 67),(R u1 Z1653 1),(R u57 Z2503 57),Z3637⟩⟩,⟨⟨⟨Z437,Z4074,Z437,Z437⟩,Z1181,(R u6 Z1921 6),(R Z2805 u114 114)⟩,⟨⟨Z609,(R (R Z4151 u50 50) u114 114),Z609,Z609⟩,Z1394,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R Z789 u72 72),Z1540,(R u43 Z2388 43),Z3353⟩,⟨Z1000,Z1730,(R u123 Z2640 123),Z3757⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4025 u50 50) u114 114),Z141,Z141⟩,(R Z1053 u69 69),(R (R Z1798 u67 67) u107 107),Z2691⟩,⟨⟨(R u43 Z484 43),Z4096,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z2833⟩,⟨(R u94 (R u70 Z667 70) 94),Z1420,Z2264,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z873,Z1570,(R Z2430 u107 107),Z3441⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4044,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u94 (R u70 Z1100 70) 94),Z1846,Z2736⟩,⟨⟨Z535,Z4114,Z535,Z535⟩,Z1336,Z2028,Z2857⟩,⟨(R u71 Z720 71),(R u94 Z1508 94),Z2317,Z3299⟩,⟨(R Z921 u3 3),(R u94 Z1615 94),Z2471,Z3524⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4061,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1146 71),Z1886,(R Z2778 u50 50)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,Z1382,(R u57 Z2070 57),Z2904⟩,⟨(R Z761 u8 8),(R u94 Z1528 94),Z2343,Z3316⟩,⟨(R Z976 u148 148),(R u65 Z1673 65),Z2594,Z3651⟩⟩,⟨⟨⟨Z450,Z4078,Z450,Z450⟩,Z1194,(R u70 Z1935 70),Z2809⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1403,(R (R Z2165 u105 105) u110 110),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u1 Z798 1),Z1545,(R u43 Z2393 43),Z3376⟩,⟨Z1004,(R (R Z1745 u66 66) u114 114),Z2653,Z3817⟩⟩⟩,⟨⟨⟨⟨Z187,Z4029,Z187,Z187⟩,(R u6 Z1063 6),(R (R Z1824 u44 44) u164 164),(R Z2695 u114 114)⟩,⟨⟨Z501,Z4100,Z501,Z501⟩,Z1269,(R u71 Z1997 71),Z2837⟩,⟨Z686,Z1424,Z2268,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R (R Z894 u66 66) u114 114),Z1576,Z2435,Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4048,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z1850,(R Z2750 u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4118,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z2038,Z2866⟩,⟨(R u71 Z727 71),(R u94 Z1512 94),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3303⟩,⟨Z928,(R u94 Z1627 94),(R Z2482 u110 110),Z3586⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4065,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1153 71),Z1895,Z2787⟩,⟨⟨Z586,Z4143,Z586,Z586⟩,Z1386,(R u57 (R u43 Z2078 43) 57),Z2909⟩,⟨Z772,(R u94 Z1532 94),Z2351,Z3320⟩,⟨Z981,Z1695,(R (R Z2615 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z457,(R (R Z4083 u50 50) u114 114),Z457,Z457⟩,Z1202,(R u70 Z1947 70),Z2813⟩,⟨⟨Z625,Z4159,Z625,Z625⟩,Z1407,(R (R Z2169 u110 110) u122 122),(R u123 Z3084 123)⟩,⟨(R u1 Z808 1),Z1550,Z2398,Z3384⟩,⟨(R Z1025 u5 5),(R u43 Z1751 43),Z2657,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4017,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R Z1769 u3 3),Z2678⟩,⟨⟨(R Z468 u66 66),Z4088,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1213 u72 72),(R u7 Z1967 7),Z2819⟩,⟨⟨(R u6 Z638 6),Z4164,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z840 u89 89) u113 113),Z1562,Z2411,Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4034,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1838,Z2704⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z4106 u50 50) u114 114),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R u71 Z2004 71),Z2844⟩,⟨(R u7 Z700 7),(R (R (R Z1451 u30 30) u61 61) u157 157),Z2276,(R u123 Z3255 123)⟩,⟨Z902,Z1586,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4054,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R Z1874 u5 5),Z2756⟩,⟨⟨Z567,Z4132,Z567,Z567⟩,Z1375,Z2049,Z2886⟩,⟨Z739,(R u94 Z1518 94),Z2333,Z3308⟩,⟨Z937,(R u1 Z1644 1),(R Z2487 u110 110),Z3632⟩⟩,⟨⟨⟨Z431,Z4071,Z431,Z431⟩,Z1172,(R u6 Z1915 6),(R Z2801 u114 114)⟩,⟨⟨(R Z601 u5 5),(R (R Z4148 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2124,(R u57 Z2928 57)⟩,⟨Z784,Z1537,Z2385,Z3328⟩,⟨Z996,Z1720,(R u123 Z2625 123),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R (R Z1794 u67 67) u107 107),Z2682⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2824⟩,⟨(R u6 Z651 6),Z1417,Z2261,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R (R Z868 u2 2) u50 50),Z1566,Z2422,Z3420⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4040,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1842,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,Z1322,Z2022,Z2853⟩,⟨(R u7 Z706 7),(R u94 Z1462 94),(R (R Z2297 u61 61) u173 173),Z3293⟩,⟨Z913,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2467,Z3517⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4058,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),Z1881,Z2767⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,Z1379,(R Z2060 u72 72),Z2897⟩,⟨Z755,(R u94 Z1523 94),Z2340,Z3312⟩,⟨(R Z950 u67 67),(R u1 Z1656 1),(R u57 Z2505 57),Z3641⟩⟩,⟨⟨⟨Z440,Z4075,Z440,Z440⟩,(R Z1186 u8 8),(R u6 Z1923 6),Z2806⟩,⟨⟨Z610,(R (R Z4152 u50 50) u114 114),Z610,Z610⟩,Z1395,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z791 u72 72),Z1541,(R u43 Z2389 43),Z3372⟩,⟨Z1001,(R (R Z1742 u66 66) u114 114),(R Z2643 u113 113),Z3767⟩⟩⟩,⟨⟨⟨⟨Z161,Z4026,Z161,Z161⟩,(R Z1054 u69 69),Z1799,Z2692⟩,⟨⟨(R u43 Z490 43),Z4097,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1232 57),(R u71 Z1991 71),Z2834⟩,⟨(R u70 Z670 70),Z1421,Z2265,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z876,Z1571,(R Z2431 u107 107),Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4045,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1847,Z2742⟩,⟨⟨Z538,Z4115,Z538,Z538⟩,Z1339,(R Z2033 u8 8),Z2858⟩,⟨(R u71 Z721 71),(R u94 Z1509 94),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3300⟩,⟨(R Z924 u3 3),(R u94 Z1616 94),Z2478,Z3545⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4062,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),Z1889,Z2781⟩,⟨⟨Z578,(R (R Z4140 u50 50) u114 114),Z578,Z578⟩,Z1383,(R u57 Z2072 57),Z2906⟩,⟨(R Z763 u8 8),(R u94 Z1529 94),Z2345,Z3317⟩,⟨(R Z977 u148 148),(R u65 Z1679 65),Z2606,Z3663⟩⟩,⟨⟨⟨Z451,Z4079,Z451,Z451⟩,Z1196,(R u70 Z1938 70),Z2810⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1404,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 (R Z3050 u107 107) 123)⟩,⟨(R u1 Z802 1),Z1546,(R u43 Z2394 43),Z3378⟩,⟨Z1013,Z1746,Z2654,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4030,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),(R (R Z1825 u44 44) u164 164),(R Z2696 u114 114)⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R u71 Z1999 71),Z2838⟩,⟨(R u7 Z691 7),Z1426,Z2269,(R u123 Z3242 123)⟩,⟨(R (R Z896 u66 66) u114 114),Z1579,Z2437,Z3472⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4049,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4119,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),Z2042,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z729 71),(R u94 Z1513 94),(R (R Z2328 u105 105) u125 125),Z3304⟩,⟨Z929,(R u94 Z1628 94),(R Z2483 u110 110),Z3608⟩⟩,⟨⟨⟨Z421,Z4066,Z421,Z421⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2788⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,Z1387,(R u57 (R u43 Z2080 43) 57),Z2910⟩,⟨Z775,(R u94 Z1533 94),Z2353,Z3321⟩,⟨Z984,Z1698,(R (R Z2616 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨Z459,Z4084,Z459,Z459⟩,Z1204,(R u70 Z1950 70),Z2814⟩,⟨⟨(R Z627 u69 69),Z4160,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1408,(R u43 Z2181 43),(R u123 Z3086 123)⟩,⟨(R u1 Z811 1),Z1552,(R u43 Z2399 43),Z3385⟩,⟨(R Z1027 u5 5),Z1752,Z2664,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4018,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,Z1773,Z2679⟩,⟨⟨(R Z469 u66 66),Z4089,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1215 u72 72),(R u7 Z1968 7),Z2820⟩,⟨⟨(R u6 Z642 6),Z4165,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z845,Z1563,Z2412,Z3413⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4035,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1839,Z2707⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4107,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u94 Z1307 94),Z2005,Z2845⟩,⟨(R u7 Z701 7),(R (R (R Z1453 u30 30) u61 61) u157 157),Z2278,(R u123 Z3256 123)⟩,⟨Z905,Z1587,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4055,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R Z1875 u5 5),Z2757⟩,⟨⟨Z568,(R (R Z4133 u50 50) u114 114),Z568,Z568⟩,Z1376,Z2051,Z2890⟩,⟨Z745,(R u94 Z1519 94),Z2335,Z3309⟩,⟨Z942,(R u1 Z1647 1),(R u57 Z2499 57),Z3633⟩⟩,⟨⟨⟨Z433,Z4072,Z433,Z433⟩,Z1174,(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨(R Z602 u5 5),(R (R Z4149 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,Z2135,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z786 u72 72),Z1538,Z2386,Z3351⟩,⟨Z998,Z1721,(R u123 Z2629 123),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,(R (R Z1796 u67 67) u107 107),Z2683⟩,⟨⟨(R u43 Z478 43),Z4094,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2829⟩,⟨(R u70 Z661 70),Z1418,Z2262,Z3211⟩,⟨(R (R Z870 u2 2) u50 50),Z1567,Z2424,Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4041 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u94 (R u70 Z1097 70) 94),Z1844,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,Z1328,Z2023,Z2854⟩,⟨(R u71 Z714 71),Z1468,(R (R Z2299 u61 61) u173 173),Z3294⟩,⟨Z916,(R (R Z1612 u64 64) u160 160),Z2468,Z3519⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4059,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),Z1883,Z2768⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,Z1380,(R Z2061 u72 72),Z2902⟩,⟨Z758,(R u94 Z1525 94),Z2341,Z3313⟩,⟨Z951,(R Z1661 u161 161),(R u57 Z2506 57),Z3642⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4076,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1190,(R u6 Z1924 6),Z2807⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,Z1396,Z2158,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z792,Z1543,Z2390,Z3373⟩,⟨Z1002,(R (R Z1743 u66 66) u114 114),Z2647,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4027,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,(R (R Z1820 u44 44) u164 164),Z2693⟩,⟨⟨(R u43 Z493 43),Z4098,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2835⟩,⟨(R u94 (R u70 Z673 70) 94),Z1422,Z2266,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z882,Z1572,(R Z2433 u107 107),Z3445⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4046,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u94 (R u70 Z1103 70) 94),Z1848,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4116 u50 50) u114 114),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R Z2034 u8 8),Z2859⟩,⟨(R u71 Z723 71),(R u94 Z1510 94),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3301⟩,⟨Z925,Z1621,Z2480,Z3550⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4063,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),Z1890,Z2782⟩,⟨⟨Z579,Z4141,Z579,Z579⟩,Z1384,(R u57 Z2074 57),Z2907⟩,⟨Z769,(R u94 Z1530 94),Z2346,Z3318⟩,⟨Z978,(R (R Z1687 u105 105) u113 113),Z2610,Z3665⟩⟩,⟨⟨⟨Z453,Z4081,Z453,Z453⟩,Z1198,(R u70 Z1941 70),Z2811⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,Z1405,(R (R Z2167 u105 105) u122 122),Z3052⟩,⟨(R u1 Z804 1),Z1547,(R u43 Z2395 43),Z3380⟩,⟨Z1019,(R u43 Z1748 43),Z2655,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4031,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1828,(R Z2697 u114 114)⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u71 Z2000 71),Z2839⟩,⟨(R u7 Z694 7),Z1428,(R Z2272 u107 107),(R u123 Z3243 123)⟩,⟨(R (R Z897 u66 66) u114 114),Z1581,Z2439,Z3473⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4050,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,(R (R Z1348 u59 59) u155 155),Z2043,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z730 71),(R u94 Z1514 94),Z2330,Z3305⟩,⟨Z931,(R u94 Z1629 94),(R Z2484 u110 110),Z3610⟩⟩,⟨⟨⟨Z424,Z4068,Z424,Z424⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2793⟩,⟨⟨Z592,Z4145,Z592,Z592⟩,Z1388,(R u57 Z2081 57),Z2911⟩,⟨Z777,Z1534,Z2382,Z3323⟩,⟨Z986,Z1704,(R (R Z2618 u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨Z460,Z4085,Z460,Z460⟩,Z1207,(R Z1952 u110 110),Z2815⟩,⟨⟨(R Z630 u69 69),Z4161,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1409,(R u43 Z2185 43),(R u123 Z3088 123)⟩,⟨(R u65 Z821 65),Z1553,(R u43 Z2401 43),Z3386⟩,⟨Z1032,(R u43 Z1754 43),Z2665,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4019,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,Z1775,Z2680⟩,⟨⟨(R Z472 u66 66),Z4090,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1220 57),(R u7 Z1973 7),Z2821⟩,⟨⟨(R u6 Z644 6),Z4166,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z847,Z1564,Z2416,Z3415⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4037,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u94 (R u70 Z1091 70) 94),Z1840,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4108,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u94 Z1312 94),Z2011,Z2846⟩,⟨(R u7 Z703 7),(R (R Z1454 u61 61) u157 157),Z2280,(R Z3261 u125 125)⟩,⟨Z907,Z1595,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4056 u50 50) u114 114),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R Z1876 u5 5),Z2761⟩,⟨⟨Z569,Z4134,Z569,Z569⟩,Z1377,Z2054,Z2891⟩,⟨Z749,(R u94 Z1520 94),Z2337,Z3310⟩,⟨(R Z948 u67 67),(R u1 Z1650 1),(R u57 Z2502 57),Z3635⟩⟩,⟨⟨⟨Z434,Z4073,Z434,Z434⟩,Z1178,(R u6 Z1920 6),(R Z2804 u114 114)⟩,⟨⟨(R Z604 u5 5),(R (R Z4150 u50 50) u114 114),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1393,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R Z787 u72 72),Z1539,(R u43 Z2387 43),Z3352⟩,⟨Z999,Z1724,(R u123 Z2638 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4024,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),(R (R Z1797 u67 67) u107 107),Z2690⟩,⟨⟨(R u43 Z481 43),(R (R Z4095 u50 50) u114 114),(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2832⟩,⟨(R u70 Z664 70),Z1419,Z2263,Z3231⟩,⟨Z872,Z1569,(R Z2429 u107 107),Z3427⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4043,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),Z1845,Z2729⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,Z1334,Z2025,Z2855⟩,⟨(R u71 Z717 71),(R (R Z1480 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3298⟩,⟨(R Z919 u3 3),(R (R (R Z1613 u30 30) u64 64) u160 160),Z2470,Z3521⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4060,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),Z1884,(R Z2776 u50 50)⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,Z1381,(R u57 (R u43 Z2067 43) 57),Z2903⟩,⟨(R Z760 u8 8),(R u94 Z1526 94),Z2342,Z3315⟩,⟨(R Z973 u148 148),(R u65 Z1670 65),(R Z2511 u50 50),Z3645⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4077,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1193,(R u6 Z1925 6),Z2808⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,Z1402,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u1 Z795 1),Z1544,Z2392,Z3375⟩,⟨Z1003,(R (R Z1744 u66 66) u114 114),Z2652,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4028,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),(R (R Z1823 u44 44) u164 164),(R Z2694 u114 114)⟩,⟨⟨(R Z495 u3 3),Z4099,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2836⟩,⟨(R u94 (R u70 Z676 70) 94),Z1423,Z2267,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z892 u66 66),Z1575,(R Z2434 u107 107),Z3446⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4047,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1110,Z1849,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4117,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R Z2035 u8 8),Z2863⟩,⟨(R u71 Z726 71),(R u94 Z1511 94),(R (R Z2326 u110 110) u125 125),Z3302⟩,⟨Z926,Z1623,Z2481,Z3581⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4064,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),Z1892,Z2783⟩,⟨⟨Z580,Z4142,Z580,Z580⟩,Z1385,(R u57 (R u43 Z2076 43) 57),Z2908⟩,⟨Z771,(R u94 Z1531 94),Z2348,Z3319⟩,⟨Z980,Z1693,Z2613,Z3670⟩⟩,⟨⟨⟨Z454,Z4082,Z454,Z454⟩,Z1200,(R u70 Z1944 70),Z2812⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1406,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3083 123)⟩,⟨(R u1 Z806 1),Z1549,Z2396,Z3382⟩,⟨Z1022,Z1749,Z2656,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4032,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1836,(R Z2699 u114 114)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2002 71),Z2840⟩,⟨(R u7 Z695 7),(R (R Z1449 u30 30) u157 157),(R Z2273 u107 107),Z3245⟩,⟨Z898,Z1584,Z2444,Z3489⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4051,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1122 7),Z1860,Z2753⟩,⟨⟨Z564,Z4121,Z564,Z564⟩,(R u123 Z1368 123),Z2045,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z732 71),(R u94 Z1516 94),Z2331,Z3306⟩,⟨Z933,Z1638,(R Z2485 u110 110),Z3611⟩⟩,⟨⟨⟨Z425,Z4069,Z425,Z425⟩,Z1158,Z1905,Z2794⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,Z1389,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨Z778,Z1535,(R u43 Z2383 43),Z3325⟩,⟨Z990,(R (R Z1716 u2 2) u50 50),(R (R Z2619 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨Z463,Z4086,Z463,Z463⟩,(R Z1210 u72 72),Z1958,Z2817⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1410,(R u43 Z2188 43),(R Z3104 u122 122)⟩,⟨(R u65 Z824 65),Z1555,Z2406,Z3388⟩,⟨Z1034,(R u43 Z1760 43),Z2666,Z4015⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
