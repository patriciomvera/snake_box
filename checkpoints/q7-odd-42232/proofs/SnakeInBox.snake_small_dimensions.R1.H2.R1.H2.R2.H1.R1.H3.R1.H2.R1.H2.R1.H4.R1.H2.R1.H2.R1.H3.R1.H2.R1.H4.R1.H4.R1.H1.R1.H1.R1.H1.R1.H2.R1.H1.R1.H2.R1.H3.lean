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
private def s2433570 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446953) (lf 51132995624981) (lf 3178821)) (node (lf 1237015) (lf 279256166205571098) (lf 15101321423) (lf 1572928)) (node (lf 12819095707) (lf 106115691323553) (lf 130857655943338) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 129207314784459) (lf 68726725247036) (lf 8560118009301034123428))) (node (node (lf 630813) (lf 483379) (lf 122060287819926) (lf 3342687)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 1013431976446263456) (lf 138553095848026)) (node (lf 123705863938201) (lf 5033746499) (lf 1135039063399416012) (lf 123705863938201)) (node (lf 129205167022243) (lf 7315628109) (lf 141303352131776) (lf 129205167022243))) (node (node (lf 1812111379) (lf 4228276263) (lf 423388948615282762) (lf 131951596797976)) (node (lf 837756402579759250) (lf 139100906021021) (lf 60480119423014) (lf 837756402579759250)) (node (lf 1351717) (lf 117111747322053) (lf 909391) (lf 1351717)) (node (lf 15906218155) (lf 14966989007) (lf 3162383) (lf 15906218155))) (node (node (lf 46732801155093) (lf 3825639465) (lf 53332555767837) (lf 1474612)) (node (lf 10805813397) (lf 516155) (lf 1925227) (lf 10805813397)) (node (lf 3154436131) (lf 128106595147973) (lf 132507057856721) (lf 3154436131)) (node (lf 7449600047) (lf 132505178595529) (lf 3211553) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 414377900465750036) (lf 3342663)) (node (lf 10268893331) (lf 104466222637226) (lf 1008928926708908190) (lf 1638472)) (node (lf 14966841503) (lf 106115557105825) (lf 68726792478797) (lf 14966841503)) (node (lf 8560118009301034107016) (lf 129207314768067) (lf 16980476092) (lf 8560118009301034107016))) (node (node (lf 1679533) (lf 33538661834773) (lf 15101272265) (lf 3342701)) (node (lf 7969822190145161576584) (lf 68723839311901) (lf 1153045214162190496) (lf 1917034)) (node (lf 1008894837821505688) (lf 13356277955) (lf 1957999) (lf 1008894837821505688)) (node (lf 3288703019) (lf 14027432133) (lf 3219847) (lf 3288703019))) (node (node (lf 5570224147) (lf 34088618868758) (lf 122610245001371) (lf 109962437656616)) (node (lf 2214830107) (lf 139101174472877) (lf 7584161865) (lf 2214830107)) (node (lf 1315079681447600162) (lf 116561924391109) (lf 131957436268750) (lf 1315079681447600162)) (node (lf 15906218149) (lf 16040714443) (lf 3293455) (lf 15906218149))) (node (node (lf 86321931657363) (lf 3825541145) (lf 68725718556701) (lf 109963645616186)) (node (lf 2214846487) (lf 516127) (lf 61030076801067) (lf 2214846487)) (node (lf 11275657378) (lf 128107668971721) (lf 9445818464107210014896) (lf 11275657378)) (node (lf 16040468655) (lf 132506252353741) (lf 3227941) (lf 16040468655)))) (node (node (node (lf 40134926082057) (lf 132503030833321) (lf 118761551593620) (lf 3178833)) (node (lf 18143619768341) (lf 1548349) (lf 53332622934096) (lf 123159530176596)) (node (lf 53330676293661) (lf 9445602264933595545776) (lf 13429734148749316948012) (lf 53330676293661)) (node (lf 102816082665643) (lf 1679437) (lf 770110) (lf 102816082665643))) (node (node (lf 647215) (lf 270245118056103956) (lf 123709622493337) (lf 3219847)) (node (lf 10404368998033204142098) (lf 106115557187765) (lf 7181459523) (lf 138554572243056)) (node (lf 2885984291) (lf 1613893) (lf 7584211023) (lf 2885984291)) (node (lf 3288703013) (lf 1695823) (lf 3178761) (lf 3288703013))) (node (node (lf 10403111059) (lf 466997) (lf 122060489179290) (lf 1376296)) (node (lf 4093911069) (lf 7084401006900703232156) (lf 7047028777) (lf 4093911069)) (node (lf 99517413531813) (lf 1468216364308684866) (lf 62129856946257) (lf 99517413531813)) (node (lf 3288719399) (lf 1712209) (lf 3227925) (lf 3288719399))) (node (node (lf 117108525670547) (lf 106115288604825) (lf 6510338127) (lf 1523770)) (node (lf 4228112411) (lf 105015844126878) (lf 495454789460115498) (lf 4228112411)) (node (lf 2066251531580122365960) (lf 8560262138234951729288) (lf 9445818463007429755056) (lf 2066251531580122365960)) (node (lf 16040452263) (lf 1080987069898670284) (lf 3244331) (lf 16040452263)))) (node (node (node (lf 110512261243017) (lf 434227) (lf 1777863) (lf 3178845)) (node (lf 84122774184073) (lf 33539064504349) (lf 141302345490649) (lf 138552693194836)) (node (lf 10625756967207516225564) (lf 9445602263833815416992) (lf 139104127639757) (lf 10625756967207516225564)) (node (lf 129205167038635) (lf 6241787981) (lf 141303419248833) (lf 129205167038635))) (node (node (lf 1695919) (lf 103366442524820) (lf 1794139) (lf 109961363914776)) (node (lf 120409073885339) (lf 103916399665325) (lf 6644359207) (lf 120409073885339)) (node (lf 11208532131) (lf 1459208065542299714) (lf 909419) (lf 11208532131)) (node (lf 7315365933) (lf 7449731147) (lf 3244301) (lf 7315365933))) (node (node (lf 46730922074131) (lf 466969) (lf 68725718605901) (lf 105565196386356)) (node (lf 6241624093) (lf 4362592287) (lf 132506789159081) (lf 6241624093)) (node (lf 2751782947) (lf 113263121064130) (lf 508966138500743216) (lf 2751782947)) (node (lf 4228243499) (lf 62128917192777) (lf 3195163) (lf 4228243499))) (node (node (lf 117110136316053) (lf 1531963) (lf 12913153249393756454942) (lf 109964048269376)) (node (lf 10805829787) (lf 292768064666533936) (lf 130857723322570) (lf 10805829787)) (node (lf 97318121824421) (lf 12175256455500821782594) (lf 6577340466) (lf 97318121824421)) (node (lf 35737416622121) (lf 6107586627) (lf 3309873) (lf 35737416622121))))) (node (node (node (node (lf 548883) (lf 11215908654132681343016) (lf 50583239802948) (lf 3342661)) (node (lf 1677910035) (lf 270248416591036442) (lf 15101321375) (lf 128655746220096)) (node (lf 14966579355) (lf 141300197744817) (lf 1941613) (lf 14966579355)) (node (lf 8560081976655523119240) (lf 120410416439491) (lf 17181941996) (lf 8560081976655523119240))) (node (node (lf 147339658756124) (lf 417827) (lf 15101272277) (lf 3178861)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 1153045214564909216) (lf 1835104)) (node (lf 123708011454621) (lf 5570617411) (lf 1135039063399415980) (lf 123708011454621)) (node (lf 837765199746654370) (lf 14027432139) (lf 3162371) (lf 837765199746654370))) (node (node (lf 3422724115) (lf 34088618967078) (lf 423388948615282714) (lf 98967321215016)) (node (lf 981871590655615122) (lf 106115557138605) (lf 60479716769830) (lf 981871590655615122)) (node (lf 29139809902627) (lf 112163609419970) (lf 909359) (lf 29139809902627)) (node (lf 11879686309) (lf 16040730831) (lf 3211535) (lf 11879686309))) (node (node (lf 46732801187861) (lf 3825639449) (lf 68725987057741) (lf 128654940913716)) (node (lf 12684894365) (lf 4228341807) (lf 61030211084363) (lf 12684894365)) (node (lf 319523) (lf 128106595147913) (lf 141303419347153) (lf 319523)) (node (lf 11879702699) (lf 132506252353743) (lf 3277089) (lf 11879702699)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 50583239688212) (lf 3162443)) (node (lf 10671562903) (lf 104466222637210) (lf 1843297) (lf 128656283091016)) (node (lf 1318945) (lf 141300197728433) (lf 68726792478765) (lf 1318945)) (node (lf 1400875) (lf 981897982156300482) (lf 7449862207) (lf 1400875))) (node (node (lf 13691617436) (lf 270246767524986916) (lf 15101272217) (lf 3285391)) (node (lf 7969822190145161560200) (lf 68723570810925) (lf 876643) (lf 1966192)) (node (lf 1008911880453079192) (lf 13624713411) (lf 7584211051) (lf 1008911880453079192)) (node (lf 3020251173) (lf 15906513101) (lf 3227907) (lf 3020251173))) (node (node (lf 5570256915) (lf 34088216215574) (lf 14899962058) (lf 116559507521576)) (node (lf 1946378261) (lf 139101174472861) (lf 7584161833) (lf 1946378261)) (node (lf 95119098552483) (lf 1630279) (lf 131957436268718) (lf 95119098552483)) (node (lf 15906349229) (lf 14966972615) (lf 3326223) (lf 15906349229))) (node (node (lf 99516071190675) (lf 106115288703145) (lf 105180088500219139439820828) (lf 116560715481146)) (node (lf 4228128799) (lf 106115691405487) (lf 495455339820105802) (lf 4228128799)) (node (lf 11678318759) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 11678318759)) (node (lf 12819226795) (lf 132506252353737) (lf 3309861) (lf 12819226795)))) (node (node (node (lf 145138219417609) (lf 132504104607917) (lf 14497259668) (lf 3342673)) (node (lf 252219172996694036) (lf 35738222026805) (lf 53332622934048) (lf 1736788)) (node (lf 53330676293657) (lf 9445602264933595545760) (lf 139104396091627) (lf 53330676293657)) (node (lf 129204361732267) (lf 6241755211) (lf 141304224686305) (lf 129204361732267))) (node (node (lf 148439304618014) (lf 270246767524872212) (lf 119311307448473) (lf 92369177608216)) (node (lf 102815008792731) (lf 106115557187757) (lf 7181459491) (lf 102815008792731)) (node (lf 6644080675) (lf 46734143692867) (lf 7584210991) (lf 6644080675)) (node (lf 4094042157) (lf 6376005711) (lf 3227913) (lf 4094042157))) (node (node (lf 84672462880915) (lf 4362543145) (lf 53332555817045) (lf 131952670539816)) (node (lf 6241394717) (lf 1564735) (lf 7584161865) (lf 6241394717)) (node (lf 94569275629730) (lf 13490512067) (lf 508967238281003088) (lf 94569275629730)) (node (lf 4228259887) (lf 62128917192783) (lf 3277077) (lf 4228259887))) (node (node (lf 117110136283283) (lf 105565532881064) (lf 6510338079) (lf 128655343566906)) (node (lf 6375596059) (lf 1581121) (lf 131407546245323) (lf 6375596059)) (node (lf 3837174995301750325284) (lf 8560262142083443769480) (lf 811091) (lf 3837174995301750325284)) (node (lf 16040583343) (lf 6107603027) (lf 3309867) (lf 16040583343)))) (node (node (node (lf 11275534473) (lf 3959857203) (lf 1777815) (lf 3277149)) (node (lf 88520954929289) (lf 68723570860085) (lf 123710025113761) (lf 123159932829786)) (node (lf 106113677910169) (lf 4765294659) (lf 139104127639725) (lf 106113677910169)) (node (lf 102816082649251) (lf 7315529805) (lf 141304157569248) (lf 102816082649251))) (node (node (lf 13825851550) (lf 101167217803412) (lf 52233044189259) (lf 116558433779736)) (node (lf 120407194820755) (lf 103916399665309) (lf 60480119652422) (lf 120407194820755)) (node (lf 11476967587) (lf 112713432342723) (lf 7449960495) (lf 11476967587)) (node (lf 11879686315) (lf 6375989319) (lf 3260685) (lf 11879686315))) (node (node (lf 46732801122323) (lf 35737953542169) (lf 68725718605853) (lf 109963242962996)) (node (lf 10805813403) (lf 532543) (lf 16108036296) (lf 10805813403)) (node (lf 2751782947) (lf 1646665) (lf 141303419363561) (lf 2751782947)) (node (lf 7449468971) (lf 12396644407632502292552) (lf 3244315) (lf 7449468971))) (node (node (lf 117110136348821) (lf 2287666513556575436826) (lf 15101321435) (lf 116561118134336)) (node (lf 12819112095) (lf 292768064666533920) (lf 130857723322538) (lf 12819112095)) (node (lf 128104984289445) (lf 12175328513094859710530) (lf 8389492828) (lf 128104984289445)) (node (lf 62126769446959) (lf 6107586579) (lf 3178813) (lf 62126769446959))))) (node (node (node (node (lf 548899) (lf 11216124835161333678124) (lf 50583239802900) (lf 3211591)) (node (lf 2080579607) (lf 279255615845777434) (lf 14967070927) (lf 131954281152576)) (node (lf 12819095703) (lf 141300197744801) (lf 68727060930667) (lf 12819095703)) (node (lf 8560118005452542083208) (lf 129206509461699) (lf 17181941948) (lf 8560118005452542083208))) (node (node (lf 1417373) (lf 3959840787) (lf 14564368585) (lf 3195245)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 1153045214564843680) (lf 128657893703776)) (node (lf 123708011454617) (lf 6644359235) (lf 1080994218401956012) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 13758980293) (lf 3187075) (lf 1053937981860438178))) (node (node (lf 5570207763) (lf 34088618967062) (lf 423388948615217178) (lf 102265856147496)) (node (lf 981886983818403986) (lf 106115557138589) (lf 1908841) (lf 981886983818403986)) (node (lf 29140078370853) (lf 116561655931074) (lf 132507192090831) (lf 29140078370853)) (node (lf 15906250925) (lf 13893198023) (lf 3244303) (lf 15906250925))) (node (node (lf 10182836931263069331474) (lf 4362543145) (lf 68725987057693) (lf 131953475846196)) (node (lf 12684861589) (lf 4228341791) (lf 59930565173323) (lf 12684861589)) (node (lf 385063) (lf 128107132035269) (lf 141303419314353) (lf 385063)) (node (lf 11879702695) (lf 123709085556937) (lf 3178789) (lf 11879702695)))) (node (node (node (lf 1597603) (lf 132504104607919) (lf 119311307415701) (lf 3195211)) (node (lf 86871620378770) (lf 103366643761306) (lf 53332690051105) (lf 131954818023496)) (node (lf 53328528793625) (lf 141300197728417) (lf 68727060930637) (lf 53328528793625)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 901214) (lf 10994520702001000833058))) (node (node (lf 385055) (lf 270246767524986900) (lf 14564270233) (lf 3252619)) (node (lf 1269787) (lf 68723570810909) (lf 811075) (lf 2064508)) (node (lf 1335331) (lf 13624729795) (lf 7584211051) (lf 1335331)) (node (lf 4094009387) (lf 15906480325) (lf 3260675) (lf 4094009387))) (node (node (lf 10134659219) (lf 1515577) (lf 14899962010) (lf 119858042454056)) (node (lf 4093878299) (lf 139100905971885) (lf 860233) (lf 4093878299)) (node (lf 99517145063587) (lf 4899528771) (lf 131957436039342) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 3178773) (lf 8707709976289488486564))) (node (node (lf 117108257235091) (lf 106115288703129) (lf 1826911) (lf 119859250413626)) (node (lf 6375612447) (lf 106115691405471) (lf 495455339820105770) (lf 6375612447)) (node (lf 11678310562) (lf 7969930299079227113608) (lf 9445818464107209818288) (lf 11678310562)) (node (lf 16040452267) (lf 1008921229322191048) (lf 3162411) (lf 16040452267)))) (node (node (node (lf 145140366901257) (lf 132504104607913) (lf 118761551593620) (lf 3195219)) (node (lf 252219172996677640) (lf 68723839311931) (lf 53332622835744) (lf 128657088397396)) (node (lf 10625612834976808796184) (lf 9445602264933595480224) (lf 132507057873101) (lf 10625612834976808796184)) (node (lf 102815948431523) (lf 7315497035) (lf 141304224686273) (lf 102815948431523))) (node (node (lf 1433759) (lf 103915996881045) (lf 123709622395033) (lf 102264782405656)) (node (lf 120407194837147) (lf 106115557187741) (lf 7047241767) (lf 120407194837147)) (node (lf 2886000675) (lf 46734412128323) (lf 7584211023) (lf 2886000675)) (node (lf 7315267629) (lf 7449747535) (lf 3178765) (lf 7315267629))) (node (node (lf 1220629) (lf 532537) (lf 68725987057755) (lf 138549740404776)) (node (lf 4093878293) (lf 4362592315) (lf 7584161833) (lf 4093878293)) (node (lf 98967590576290) (lf 13893181639) (lf 508967238281003056) (lf 98967590576290)) (node (lf 7449485359) (lf 53331750395977) (lf 3162391) (lf 7449485359))) (node (node (lf 99516339658901) (lf 105565532881048) (lf 6376087631) (lf 131953878499386)) (node (lf 6375596055) (lf 35738356162593) (lf 130307900137643) (lf 6375596055)) (node (lf 3837174991453258285064) (lf 8560262142083443753096) (lf 811059) (lf 3837174991453258285064)) (node (lf 8781505959783715651750) (lf 5704933443) (lf 3178801) (lf 8781505959783715651750)))) (node (node (node (lf 13423018121) (lf 3557187619) (lf 1827015) (lf 3211615)) (node (lf 119307817394327) (lf 68723570860077) (lf 141302345490593) (lf 1785946)) (node (lf 123708011454623) (lf 5033730115) (lf 139104396091597) (lf 123708011454623)) (node (lf 129204361715875) (lf 6241755205) (lf 141304157569216) (lf 129204361715875))) (node (node (lf 1204243) (lf 103366241058964) (lf 52233044189211) (lf 123155503644696)) (node (lf 120409073901723) (lf 139100906021045) (lf 60480119652390) (lf 120409073901723)) (node (lf 11476983971) (lf 117111478853827) (lf 7449960527) (lf 11476983971)) (node (lf 11611234469) (lf 7449862223) (lf 3293453) (lf 11611234469))) (node (node (lf 29139004497941) (lf 4362543157) (lf 53332555767885) (lf 119858847760436)) (node (lf 10537361557) (lf 4362592303) (lf 16108036264) (lf 10537361557)) (node (lf 3154452519) (lf 44535120453701) (lf 132507192074449) (lf 3154452519)) (node (lf 4228243495) (lf 12396716465226540220488) (lf 3277083) (lf 4228243495))) (node (node (lf 810733705035423890) (lf 279256166205636650) (lf 123710025195727) (lf 119859653066816)) (node (lf 14966595743) (lf 292766964886405152) (lf 1071986469458493610) (lf 14966595743)) (node (lf 128105521225897) (lf 120410282221763) (lf 8389492796) (lf 128105521225897)) (node (lf 62125695672361) (lf 12470404363979179180050) (lf 3277117) (lf 62125695672361))))) (node (node (node (node (lf 141841429446674) (lf 11216124835161333661736) (lf 46734747664404) (lf 3227975)) (node (lf 1252017190694215698) (lf 103916399583387) (lf 14967070879) (lf 119860189937736)) (node (lf 14966579351) (lf 141300197728441) (lf 62129722712109) (lf 14966579351)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 140754468831420) (lf 8560118009301034123400))) (node (node (lf 1679517) (lf 1482805) (lf 14564368537) (lf 3309933)) (node (lf 7969822186296669536392) (lf 68723839311917) (lf 9445746397715736690848) (lf 131956428636256)) (node (lf 864779649745649816) (lf 5570650179) (lf 1135039063399170220) (lf 864779649745649816)) (node (lf 1417261) (lf 15906480331) (lf 3195139) (lf 1417261))) (node (node (lf 1812127763) (lf 30789681332246) (lf 414381199000682522) (lf 105564391079976)) (node (lf 1286173) (lf 139101174472885) (lf 925801) (lf 1286173)) (node (lf 1315075283132653602) (lf 116561924366530) (lf 132507192090799) (lf 1315075283132653602)) (node (lf 12684992677) (lf 14966972619) (lf 3260687) (lf 12684992677))) (node (node (lf 10182981046451145187346) (lf 4362543129) (lf 68725718556749) (lf 105565599039546)) (node (lf 846764701413228692) (lf 516143) (lf 59930565173291) (lf 846764701413228692)) (node (lf 96218610196643) (lf 128107668906181) (lf 9445818464107210014928) (lf 96218610196643)) (node (lf 12819243183) (lf 132505178579145) (lf 3195173) (lf 12819243183)))) (node (node (node (lf 13020446866) (lf 106114751766697) (lf 14497259716) (lf 3342667)) (node (lf 1253401) (lf 104466155389082) (lf 53332689952801) (lf 119860995244116)) (node (lf 53328528777241) (lf 7121298999747529801888) (lf 68727060930605) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 1053962173398221003) (lf 901182) (lf 10994736874783114616866))) (node (node (lf 647199) (lf 252230719546621972) (lf 123709622493385) (lf 3187075)) (node (lf 10404224882845128286226) (lf 95507501207548606221221916) (lf 811043) (lf 131957099724906)) (node (lf 2617548835) (lf 111063963566275) (lf 925807) (lf 2617548835)) (node (lf 7315234859) (lf 1062963875027697860) (lf 3350935) (lf 7315234859))) (node (node (lf 10403094675) (lf 4362543157) (lf 14698496154) (lf 123156577386536)) (node (lf 6241361947) (lf 139100905971869) (lf 860201) (lf 6241361947)) (node (lf 99517413499043) (lf 5302198343) (lf 1974385) (lf 99517413499043)) (node (lf 1433647) (lf 8781650092566125297862) (lf 3195157) (lf 1433647))) (node (node (lf 99516339626131) (lf 101716973658265) (lf 6510338139) (lf 123157785346106)) (node (lf 2080595991) (lf 105565935485086) (lf 495455339819909162) (lf 2080595991)) (node (lf 1384489) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 1384489)) (node (lf 12819226791) (lf 1080978823360118984) (lf 3195179) (lf 12819226791)))) (node (node (node (lf 145140367032329) (lf 1080961229026328744) (lf 14295793812) (lf 3277139)) (node (lf 88520954929301) (lf 33539064504365) (lf 53332488618016) (lf 131955623329876)) (node (lf 10625756950164884652056) (lf 9445602264933327044768) (lf 132507057873069) (lf 10625756950164884652056)) (node (lf 129204227498147) (lf 5436448837) (lf 141304224555201) (lf 129204227498147))) (node (node (lf 1695903) (lf 103366442524836) (lf 1008925627771322520) (lf 105563317338136)) (node (lf 120407060603027) (lf 139101174472891) (lf 7449894951) (lf 120407060603027)) (node (lf 6644129827) (lf 46734412161093) (lf 7584210991) (lf 6644129827)) (node (lf 7315234853) (lf 6375989323) (lf 3195149) (lf 7315234853))) (node (node (lf 29138736029715) (lf 466985) (lf 68725718605909) (lf 102266661453876)) (node (lf 6241361941) (lf 4362592315) (lf 7047028777) (lf 6241361941)) (node (lf 1368103) (lf 13893165251) (lf 508967238012370992) (lf 1368103)) (node (lf 3154468903) (lf 62128917192781) (lf 3227927) (lf 3154468903))) (node (node (lf 117108525703317) (lf 105565532782744) (lf 6376087583) (lf 138550948364346)) (node (lf 6375858207) (lf 35738221944865) (lf 131407411765419) (lf 6375858207)) (node (lf 3837174995301750325256) (lf 1663051) (lf 679987) (lf 3837174995301750325256)) (node (lf 1450033) (lf 5704933395) (lf 3211569) (lf 1450033)))) (node (node (node (lf 13423149193) (lf 3557187603) (lf 1630359) (lf 3318163)) (node (lf 88520954912905) (lf 68723570860061) (lf 1153045214564909264) (lf 131956025983066)) (node (lf 106113677893785) (lf 6644342851) (lf 139104396091565) (lf 106113677893785)) (node (lf 129205167055019) (lf 7315497029) (lf 141304157438144) (lf 129205167055019))) (node (node (lf 1543675923) (lf 846777897163456660) (lf 51133398278171) (lf 1245208)) (node (lf 120409073868947) (lf 139100906021037) (lf 57181181886502) (lf 120409073868947)) (node (lf 93469629776035) (lf 117111747289283) (lf 7449960495) (lf 93469629776035)) (node (lf 12684992683) (lf 14027448523) (lf 3326221) (lf 12684992683))) (node (node (lf 46731190542357) (lf 31339638497305) (lf 68725987057749) (lf 123157382692916)) (node (lf 12684861595) (lf 4362592287) (lf 15638003880) (lf 12684861595)) (node (lf 335911) (lf 468418346611163144) (lf 141303419347177) (lf 335911)) (node (lf 7449468967) (lf 114912858317001) (lf 3178785) (lf 7449468967))) (node (node (lf 954848893111279762) (lf 279256166205636634) (lf 123710025195679) (lf 123158187999296)) (node (lf 10671579287) (lf 141300197744825) (lf 129758144315562) (lf 10671579287)) (node (lf 6789194545579406164104) (lf 129206375243971) (lf 8389361724) (lf 6789194545579406164104)) (node (lf 62126769446957) (lf 1744981) (lf 3350935) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aaa359c0dd0055 0x170c01946b5898e 0x169c31885c28d6f 0x59435cc0070066) (w 0xa942be46bb82c6 0x1afe170858e8d7b 0xaa360c2b10515 0x16d2361c51b0a32)) (q (w 0x1c01185a30c5e 0x1b1e1c484fe8d8b 0x12f22d1c5a3000d 0x16a42db46c98a56) (w 0x170c365c0230b53 0x1b3e1c0802a8d9b 0xaa368c1ef027d 0x13ec28081cb074e))) (q (q (w 0x1b5615f802a8da7 0xb0436146d78582 0x1b6e0af82428db3 0x113236ec0bf0899) (w 0x160a36fc28b0212 0x68428046e1874e 0xb0e161802a8dc7 0x12ea303c62d0c0d)) (q (w 0xb2401546e5869e 0x1ba610a83188dcf 0x103a375c46f0b21 0xe1c22846ed867e) (w 0xa542bf46ef890a 0x1bce10a83168de3 0x163a2ecc6310bb1 0xbba37ac591077a)))) (q (q (q (w 0xd0420746f78212 0x130e29c84c28df3 0xaa37dc52f0b1d 0xed42c646fd8a3e) (w 0x1bfe2388495076b 0x1bf2380c1ef0075 0x15042c646fd8a3a 0x1c1616385848e07)) (q (w 0x9fa383c219045d 0x16bc2e547098536 0x172e31085af8066 0x1c2e1358215061d) (w 0xaa386c2b1046d 0x9ac374470f8a3a 0x1c4613586f28dd3 0x1c3a1dac3b30769))) (q (q (w 0x1642387c2cf059a 0xb6c2c7471385b6 0x1c5e0b381848e2b 0x8e238cc481093d) (w 0x10d4253471b858e 0x9c409280a88e3b 0xac16585848e3f 0x14762c1851f0a3a)) (q (w 0x147228fc2cb0dcd 0xe941a3451d8b2a 0x18bc30546e78656 0x1c86030822c8c17) (w 0x168a391c2a50afd 0xb4c14445a38b4a 0x1c9603084048b4b 0x8aa393c5b50045))))) (q (q (q (q (w 0x1ca612e821b0526 0xde2395c05d0459 0x1cb627884ed072a 0xca397c2190489) (w 0x18c42d346cd8d9a 0x1cc629c84bc8b4f 0x12ea399c3d90aa5 0x14a42c647358a72)) (q (w 0xde430585b48e6f 0x14b42c645b58046 0x1ce6294856a8c17 0x124239dc2910afd) (w 0x57c25e473d87b2 0x1d06030822e8e7f 0x9ce139807904ed 0x12ea13bc2190455))) (q (q (w 0x16323a1c52b0956 0xa6c2bf47458a5e 0x17162e280328e8f 0x163a3a4c2d70b1d) (w 0x86c115474b8a52 0x1d3e07286fc8e9b 0x17023a8c32b0719 0xb5412145c18c5e)) (q (w 0x34424947538442 0xaa3aac4650afe 0x112c0e580df0dc2 0x14920e5c585089a) (w 0x9fa370c027004a 0x17d23abc22105c2 0x148a3acc0330b82 0x1b4a290c5210052)))) (q (q (q (w 0x37e147828901be 0x4a21c2c385065d 0x552094c0f901b6 0x68414445238272) (w 0x1d6e237858c8da7 0x12823aec5390b19 0x12bc25e475f87ca 0x11542bd476182c6)) (q (w 0x1d960cf82888ec7 0x80c01185a90bed 0x155c0da82028b53 0x169c00347678aa6) (w 0x1da615b85848b4f 0xeae2b483ab0add 0x15f22b7c4550d1d 0x187c2de476b8a0a))) (q (q (w 0x35c11645bd8046 0x174156822c8edb 0x1dbe239859080bb 0x77c121477185d2) (w 0x118c011477383c2 0x15f42bd82ad0556 0x1dde156857e8eeb 0x1704019477988ca)) (q (w 0x1dee0cc82888b83 0x1df628a85170055 0x1dfe2a385450075 0x8a3c0c1030515) (w 0x16dc3ba850b0a12 0x14f401985c30c62 0x47401d45b78ef2 0x6405545c38626)))))) (q (q (q (q (q (w 0x1e0e0a8802a8eeb 0xdb209cc13902d9 0x64054478587be 0x44c12d82fa8f0f) (w 0x1d461d2875084b7 0x1a261c4ab0985 0x16b400345ab8b56 0x16b62dd8022800f)) (q (w 0x8a2dcc5b90045 0x171c01940238b7e 0xce2e480328b77 0xff22dfc61507f9) (w 0x18bc2ea43fd8c2e 0x172631785ec8b8f 0x179a2e7c6310b9d 0x18c42f745d58c62))) (q (q (w 0x17b6318860c8bcf 0x16fa2f7c6310c49 0x18b42d945bf8c62 0x174631685d08b67) (w 0x17a22ebc62d0bad 0x18b42d545e98c5a 0x1e31580068b57 0x16ea2d6c62b0b59)) (q (w 0x187c01945bb8c56 0x8e2ff80228067 0x88416a82530db5 0x13e40e0850084a7) (w 0x8e40e381528bff 0x17fc293460d8476 0x1d1c330452789f2 0x185e28286a88c2b)))) (q (q (q (w 0x13e230fc34106d9 0x1642312c55b0abe 0x185c355462b85c2 0x18b638986668c2f) (w 0x13aa317c1030181 0x18ac316452b8a56 0x18c625587308c5b 0x1cc61e583c7065d)) (q (w 0x13ea3c4c77d09f1 0x4fa3c5c1a10efa 0x18ca3c6c1ed03e2 0x8e23c7c25904ae) (w 0x1b323c8c07b058a 0x37a1e9c3d707a6 0xf2c1b947938342 0x88412147958782))) (q (q (w 0x95c12886428f2f 0x1e6e16b86808f33 0x98432c479d8b22 0x97432146598c8e) (w 0x1b32321c65904ca 0x196624986ff08ba 0x1e7e35b85ed06f5 0x1e8608a85ad0bc5)) (q (w 0x168a2ebc5d70b89 0x180619c8601095e 0x160c2c282cb0d85 0x1e8e10d85788597) (w 0x16c1ae83970c01 0xc9619284050806 0xd7617282e30d99 0x1a2a300c2e10489))))) (q (q (q (q (w 0x18c23d2c6af07b2 0x51411547a782be 0x109c20747a9852e 0x1eb61fc85788f57) (w 0xb5c355851d0d01 0x1a723d7c5910c16 0x1ab43d787b188de 0x1ece16b85908f5f)) (q (w 0x1aa423782cb0f39 0x1e763d786ad0d3a 0x1a8a3d7c3fb0b55 0xfdc2d1479d8f3a) (w 0xfcc39247b587ea 0x86c3d447b788a6 0x1b2a3dcc2610f53 0x155a3ddc46108ba))) (q (q (w 0x12bc35c47bd83ee 0xf1c3a847bf895a 0x19c2e885c48f83 0xbec02080c903f2) (w 0x8b413f82f904b6 0x1aa430586aa8193 0x1a04165851d03f3 0x72a12dc59105ae)) (q (w 0x72e2c1825b08da 0x86c16b82930191 0x13b41ca84f08193 0x1f0e008817684b7) (w 0x1ab22dfc5bf0af1 0x51a0e5c79d0396 0x18c116479d8bd2 0x1f1e10d82990f8b)))) (q (q (q (w 0x1aa23e4c19709f5 0x12423e5c6ab0a5a 0x17043dd87cd876a 0x21a2f0c5df0bc2) (w 0x175e12287730bae 0xcd61fa83350805 0x1f3e1fb805b0809 0x1c9c3dd83350b56)) (q (w 0x1f462e085c50d6e 0x163c239847105c6 0x9fa3e9c7c70b1a 0x161c2268291015a) (w 0x2c40ed82848fab 0x1c2d585dd0b8a 0x100c18f8578800f 0x1e3e7800707ea))) (q (q (w 0x5143dd85430d6d 0x1f1c0a1821b000e 0x164423884730b1e 0xc7e0ed86cc800f) (w 0x523ebc353001d 0x2c426b85db0b66 0x77c0b8828502e6 0x5c20b9c1d503b6)) (q (w 0xf5c09a8015040a 0x2c424b828507aa 0x1c9c2ec87bb022a 0x1adc2d885df0bea) (w 0x11c40b987d10b82 0x1f1c2c7859108e6 0x8bc030805b0f52 0x45432c40158436))))))) (q (q (q (q (q (q (w 0xb94171858b0bc2 0x1f1c0a180070fa6 0x1c39441718f52 0xfd41fb85a682e7) (w 0x1a9c29686a48b63 0x178629c86a48bb7 0x16439383350b4d 0x16c4202433580be)) (q (w 0x1adc3dd83350cb3 0x16c420143358b82 0x1f4629786648e53 0x63a3e6c4710f99) (w 0x141fe44e989d2 0x177405847d38002 0x1ea411685ad0082 0x16dc2c647d98436))) (q (q (w 0x1adc2f98471031e 0x50c36585bd0506 0xa6c3a687a90fb2 0x1de417182e50436) (w 0x1ea621c874708c6 0x1f662de86270a21 0x1252273c4e7031d 0x1f341da84630f42)) (q (w 0x9843d443b588e2 0xed435b47a18396 0x1e8432843b58d96 0x4fc01a816a8f43) (w 0x163c0db831e8f53 0x118c10d874d04fa 0x1de414d87470afa 0x16e218fc47108e6)))) (q (q (q (w 0xc7c2c847db8f3a 0x72c3d08799063f 0x11ac2d6861a8f43 0x1e863d086a28c37) (w 0x3be07780470161 0x1f7608a85c10bbd 0x72c34e84550e8d 0x10f42c841cb8f42)) (q (w 0x72c351443d84fe 0x15be22f856e8397 0x2c23d0c3a307d9 0xa0613e8281044a) (w 0x1f3414e839b0d99 0xb942bf857b0922 0x19823efc59105c6 0x88430041cb8396))) (q (q (w 0xb9417186b68c03 0x15f40d7827c8fc3 0xf2c01d47e3853a 0x1f1e13087c68fcb) (w 0x5613081710029 0xcd20b8c18b09f5 0x86c3dc822f0286 0x8ba0a1c06104be)) (q (w 0x18412f821b000e 0x86c14c872a800f 0x9840b98014866b 0x1a4c21c82e1002b) (w 0x50c171800682e7 0x10e4003c47108e6 0x2c40c782848287 0x1a5c2ec85e70a5a))))) (q (q (q (q (w 0x165404181590d6e 0xcd412287970ee6 0xb8435f80c90cf6 0x97c0a186990f72) (w 0x11cc21c821b02e6 0x4bc2d8417388e2 0x18439286b7045e 0x1f3c2eb87970ee6)) (q (w 0x192c3cc82e10d7e 0x86c239847102e6 0x520b9c1cb0c56 0x11c43dc87bb0fc2) (w 0x179c0c7425f8872 0xa1429681590d6e 0xb8435f87970ee6 0x19ec05685950d2e))) (q (q (w 0x9843dc80c9089a 0x11b410d825f0d32 0x1b2a0acc47108e6 0x50c349425f8742) (w 0x1eec35b414382b2 0xa1413f81ad03b6 0x11c423982e10b1e 0x50c325844d015a)) (q (w 0x1db20a1c21b08da 0x50c31541598532 0x125a0a1c1cb02e6 0x165408a869f07a6) (w 0x16ec33e87bb0bc6 0x5417182d70fc2 0x1a3c00387b90f8e 0x11cc238864d0d42)))) (q (q (q (w 0x72c0a1862b08de 0x57c3cb40078d46 0x4562ca8680802b 0x5613082e10029) (w 0x86c0ac41438c9a 0xdc361838c82b3 0x1b414880c10b12 0x1d5c19583a500ee)) (q (w 0x18cc213840f0826 0x1134056844b04f2 0x11bc0a1801508da 0x98417086da8287) (w 0x1c10d81430caa 0x5ce36185888287 0x8b401b8291071a 0x13c060832b074a))) (q (q (w 0x1134225805501ba 0x1a3214cc40f0826 0x16222d8c6790b2a 0x57c0bb464b8a3e) (w 0xcc2fc820502ef 0x135c131847108e6 0x16fa102c5b10022 0x63c0008005026e)) (q (w 0x81429686b70bce 0x11cc23783ff084a 0x9fc14981db08e2 0xa6422680ad050a) (w 0x98c236821b04f2 0x1654297869e840b 0x163c10280c90cfa 0xffc0e587b905c2)))))) (q (q (q (q (q (w 0x11c4239846f000e 0x1d9a064c14304c6 0x165432983d909a6 0x162c01986470bf2) (w 0x11c423982e305ae 0x194c2698558840b 0x140c2ca83d50406 0x162432386cb0bf2)) (q (w 0xa4414986b70066 0xa1413f81ad03b6 0x2b432482050b1e 0x193414c844d084a) (w 0x86c0e582790192 0x11cc237846d000e 0x50c131833508e2 0x13c03e40078d5a))) (q (q (w 0x1c31540c981ba 0x12541cc8492800f 0x124c3e687dc8287 0x76e081844e8397) (w 0xc7a003c0070d45 0x1942003c00705c2 0x1e351800704c2 0x1aaa0edc1db0895)) (q (w 0x143c2aa42058a5e 0x14342a941fd83fa 0x4de09b84e684c3 0x21a14cc4270825) (w 0x10942074087807e 0xcd61f98402863f 0xe6624880ed092d 0xd0a1eac0070cc1)))) (q (q (q (w 0x103c273c32b074a 0x12bc0ad84bc8ab3 0x16fe0db857c8b63 0xa74324c50f0af9) (w 0x119414f857e8c9b 0x118c286857a853f 0x1936326829f0e4e 0x19561ed80230c25)) (q (w 0x1aa2296c52d0b1d 0x14dc2c746798956 0xea346c2e30cfb 0x1942347c4830902) (w 0x172c23c4699802a 0x1cae09284a28b97 0x63a099c133028d 0x16120d5c1310356))) (q (q (w 0x84c2b647678b26 0x1e661f984428edb 0x16323dcc3e90951 0x1bf42c147c788ea) (w 0x1c661f187188fc3 0x187e01587e50c3d 0xc7a23ac4750e05 0x12ac36447e58682)) (q (w 0x1f9e00c83708d93 0xeec3f4c0f70d6d 0x1fb607f808c8fd7 0x12b404180850d75) (w 0x1fbe2bc82450486 0x49a3f8c6cb0fd5 0x15d411540fd81fa 0x75c09a818c8fe7))))) (q (q (q (q (w 0x63607c84a0826b 0x101a0ebc1c10519 0xb3c01547f580c2 0x1e411c47f7859a) (w 0x1fee21184128ff3 0x125a3fec3c7089d 0x13ea087c3dd021e 0x1dcc2c747ff833e)) (q (w 0xa6c2be477385ce 0x14d4238858c9003 0x155c17a84969007 0x1c86131872085eb) (w 0xa22402c2e50edd 0x17f415748078562 0x119c2bd45fd8b5a 0xba404282449013))) (q (q (w 0x19261558648810b 0x1642405c041015d 0x2036174824501ea 0x172a407c53d0b81) (w 0x1f12408c5910dea 0xa9417c42a38546 0x204e1dd84ba8f8b 0x155a40ac11105f5)) (q (w 0x115c202481787b2 0x115c2bf481987e6 0x207615e823c9037 0x1642362c3330d89) (w 0x13e2076c0eb01da 0x1b3240fc44b079a 0x14e42c7482185be 0xc3c2b2859a9047)))) (q (q (q (w 0x116c2bf48258626 0x165c16548278552 0x1fa61d987e89053 0x68a415c25104ed) (w 0xeb41a1482d837a 0x20c60ff86cc905f 0x1f623fec7fd0899 0x16642544833873e)) (q (w 0x75435b483587d6 0x20de2c786f501da 0x15fc246c48d05f5 0xfac217849e9073) (w 0x1b0c16785849077 0x160c16086fc907b 0xfe43d7483f8b0a 0x74e0e9867c87f3))) (q (q (w 0x13cc0e486d101bd 0xae415d802a81bf 0x13ce0d084fe8577 0xa2233ec7a70ce5) (w 0x1e420946d1857a 0x210605f844e8f5f 0x15ea399c4c90e65 0x2fc146484388be)) (q (w 0x211e0da82f8908b 0x112a086c10d0925 0xef42a948498712 0x18411943b38766) (w 0x2136173858e9097 0x7ec418484f8a6e 0x119c19b840283f7 0x15f40da82fc9063)))))))) (q (q (q (q (q (q (q (w 0x11a42bf4851854e 0x30242ac2a910a7 0x35c30d48578012 0x216e06982fa90b3) (w 0x160a42ec16d02fd 0xcb41ac485f8a26 0xd662378712865b 0x148e0c48523030d)) (q (w 0x21861d0839b092d 0x218e0da81b905f9 0xd1a432c00b00f9 0x68427d4867801a) (w 0x21ae15e858890d3 0x1c0a436c13b02a5 0x15cc202486f88e2 0x1f6004807c90e3))) (q (q (w 0x21ce23784550921 0x93e152824f04ed 0x1fb213bc2e10f2d 0x4ec416479780a2) (w 0xcb61e2832c8fdb 0x1cd209bc1af026d 0xe42a543c58956 0x89c00345498a92)) (q (w 0xc962b98324800f 0x61a2a5c1f10075 0x640c447358032 0xdcc1d48346905b) (w 0x1b9c225487586e2 0xefc1d183f090ef 0x115c34d48798896 0x3022b7c56f0d22)))) (q (q (q (w 0x88432b487b80a2 0x48c3be856c8caf 0xefc3d0487d8936 0x21fe28f85868f43) (w 0x202a440c4d90ae1 0x3ce223844101e6 0x5fa405c125094d 0x136439a48838032)) (q (w 0x198e29c86628e6b 0x1b2a442c1010899 0x115c2bd488781aa 0x221608488849113) (w 0x222e25185630941 0x12fa43dc0ff10f5 0x160a268c15f09a2 0x7b40d1483d907a))) (q (q (w 0xd0a0d1c4ff09f2 0x22362098417085e 0x2323c0c1090f01 0x1b0c27d408d809a) (w 0x1d41368238911f 0x13442ba82469123 0x224e16d868489a3 0x105244ac1c702a9)) (q (w 0x144c27e4415884e 0x226605c802a912f 0x226e144828b0332 0x22761fa83f70d75) (w 0x194244fc1b90bf9 0x151c01d48a1899e 0x211e0dc88469147 0x8f241fc593107d))))) (q (q (q (q (w 0xaa139c23704e6 0xea452c2b50566 0x14d43e3419d833a 0x86c21e87468f8f) (w 0x53411b443d8536 0x12a407e849e914f 0x96412a863681fb 0x1dee15f877a9153)) (q (w 0x6d441b80d304bd 0x1f1417d86bd0e46 0x2e4367425f854a 0xb0a367c44d0896) (w 0x157c0e642c3858a 0x115c22347c58aca 0x22b603a82389157 0xa22407c53f101d))) (q (q (w 0x54c11f41c18382 0x1082458c075115f 0x440ba48b386aa 0xe240d1417584d2) (w 0x17a62f485b8916b 0x1c3e2c1870f0ecd 0x105245bc20b02fd 0x54411f441580f2)) (q (w 0x22ee21387ae9173 0x1c72112c2250af1 0xb0c456471d87d6 0xe8c19748ad8056) (w 0xdbe19d836f117b 0x1ff63fe8751089d 0x12f23dcc5990f71 0x202a29dc15d0a76)))) (q (q (q (w 0x7bc177480b8b32 0xac1c08788917f 0x2306243803a8f13 0x1efa461c39b113d) (w 0xb9e3f7857905ce 0x1622160c2c10055 0x117c35147bf8dae 0x8f4137807e8fdf)) (q (w 0xadc2d048c5846e 0x1642463c5890b06 0x232e23688c985a6 0x18c435448cd8896) (w 0x23463a286aa919f 0x1e9e35487a70ca1 0x163c469c5390d51 0xe1c46bc2d311ab))) (q (q (w 0x9b43fc48d98896 0x236423685908ff3 0x1fbc34948d985a6 0x1c2610d87088fdf) (w 0x4fa46dc3670825 0x37406048dd829a 0x23861ea867091bf 0x13ea471c5990ad9)) (q (w 0x4fa472c1f303d6 0x185c35648e78336 0x806100868091d3 0x233646c87511199) (w 0xa9634082a50cc1 0x221401d88e51199 0xca41a2488591b2 0xea41a4434586c2)))))) (q (q (q (q (q (w 0x185c2be434986ca 0x236602788de919b 0x3a475c15f0d91 0x23be22788ed817e) (w 0x104c478c073001d 0x23d6273844a91e7 0x3a47bc2510cc1 0xcac007404d809a)) (q (w 0x167c2b684da91f3 0x23ee41186828b3f 0x23f610d829304fd 0x191247fc2c30479) (w 0xf1c42046458cfa 0x23e4225467d8076 0x7cc27c48418dba 0x240612c863e91f3))) (q (q (w 0x113427388d911b5 0xe1c01d49038896 0x1b7400749058896 0x23a42bd86ac920f) (w 0x242e01c82f09213 0x8e2486c053001d 0x1bc4340490f8586 0x4fc00746f18ce2)) (q (w 0x242e01b890a9223 0x732489c2570db5 0x1e5c21049158332 0x246626c8342922f) (w 0x246e34087230cc1 0x24760f581e70399 0x1d423cdc79b0ce1 0x247e2258903006e)))) (q (q (q (w 0xb5c341492190ee 0xb8433849238ce6 0x234c2c649258b22 0x24a62368924924f) (w 0x2482495c46d124d 0x83401d49299252 0x164428e879a925b 0x24c608188d8925f)) (q (w 0x195a3fec7fd0826 0x64c01d46578432 0x24d6038800e9267 0x13c49bc7c9001d) (w 0x68a49cc44d0d66 0x113c31781a38012 0x9c014844b0c5f 0x113a49dc3470dce))) (q (q (w 0xaa49ec44b1262 0x24d40154937926e 0x13ec0ce8933126b 0x24f41c383411146) (w 0x137c1b3893b0826 0x21ec21048a39252 0x104c243844d01ba 0xd9c45181db0dce)) (q (w 0x24da451c4df06c2 0x23d2499c0b50176 0x9c01483a50c5e 0x24a4451891909b2) (w 0x14e08380529147 0xa0a0cec19d09f5 0x47441a49198536 0x199e16d86669253))))) (q (q (q (q (w 0x1a9a3fec7fd123d 0x1ab4484845f0e8a 0x112c23d846d0d26 0x54411b49098dce) (w 0x1ff41b384da923f 0x13ea3fec8a31212 0xd42a649098326 0x104c4818939126f)) (q (w 0xd041b3844b070e 0x228c3fe84db10ee 0x9c014862e90ef 0x8b2317c3470dce) (w 0x198249cc66104a2 0xc540a088a9045e 0x3c0ce81e90f1a 0x38402a803b0cae))) (q (q (w 0x1dc03d80e500e2 0x1cdc27d40718056 0xec038846d0326 0xd044428413090a) (w 0x19d2038c3670c5e 0x1c2070c52f0c56 0x1ff426d88770b36 0x1c643b84871146)) (q (w 0x1b9a0f4c6bf0ce1 0x13fa317c44b1206 0x24d20f6c4f903da 0xe040ce84fb0326) (w 0xec209873703da 0xd9c01d81ed0dce 0x18bc236847d09b6 0x18be45187fd00e2)))) (q (q (q (w 0x11341b383650319 0x1c4317847f11ea 0x11b445188d080e3 0x192c2d0462f9242) (w 0x136c49d83410b06 0x1ff631780711146 0xa422781a30181 0x18bc1a386e7004e)) (q (w 0x6fc39b888e8183 0x24f407283810056 0x240c24c846d0826 0x1ff406085890b06) (w 0x1132060c0710c5e 0x160c2d0847f031a 0x162428f836706ca 0x76c3a8838109ce))) (q (q (w 0x1c445180c1006e 0x306100865080e3 0xa0c13f81d9031d 0x155c0da8552831b) (w 0xb54110827a8347 0x2c20dac66f0cfe 0x2442100c27d01e2 0x112a13dc4fb0a96)) (q (w 0x1a1216ac38708fa 0x8240e644998a5e 0xe1c40f462f8326 0x1ff603b84128d0b) (w 0x5f6412817d0629 0x3e42ad855d0949 0x207e23f844d1266 0x19aa070c0e10b19))))))) (q (q (q (q (q (q (w 0x19de33b866f08be 0x1132028c051001d 0x1284210812310f6 0xd941b0836708f6) (w 0xb0c135823686c3 0x164429c892286cb 0x34e06982fc86cf 0x2362412c4310f5d)) (q (w 0xb8446a4877806e 0x1532451c67110f7 0xea47ac4f903da 0x7b401d48e791ce) (w 0x244642186a29207 0x1a0234ac45f0d29 0xac43fc492185b6 0x1a0416d88d49247))) (q (q (w 0x24fe0d0828e9277 0x22624a0c195027d 0x2266225844d074a 0x1c442087c111dd) (w 0x23542c584bc9083 0x55c4a049438cf2 0xa240e389271286 0x22142628899032a)) (q (w 0x210649580711082 0x2f436e81c704f5 0xe1c0cc82890332 0x2214225844d0d9e) (w 0x13fa13dc84100e2 0x19f2143c44f050e 0xac072800f00a6 0x24fc1478199033e)))) (q (q (q (w 0xa2a029c2870892 0x112449f467d8892 0x19f413d444989e6 0x1124477888500e2) (w 0x2214038884104f6 0xa1c1d280528893 0x1c4442827b0892 0x1cfc32840539082)) (q (w 0x76c342890280e3 0x14e4389868283b7 0x76c495427b8b1a 0x15b20edc0530656) (w 0x15fa143c3c1079a 0x1c4c34044498fde 0x19f6236827a89e7 0x1a0e2c4833f0da9))) (q (q (w 0x18b21b3c3670b19 0x76c225468588da 0xa22029c0530656 0x83418a41db914a) (w 0xa240f183108657 0x1a5634a86a48dab 0x732420c4851181 0x7ac0d248858586)) (q (w 0xea460c28b051a 0xaac2bf43838706 0xcae175832a91df 0x240e1c3854509f1) (w 0x1d9249fc42b1015 0x151c3ff476591ca 0x239629487c88fff 0x128a456c26d1159))))) (q (q (q (q (w 0xaa1b4c4a506d2 0x113422580b906fa 0x250e1a9832e9283 0x163a0e0c2b30381) (w 0x14bc44942b38f96 0xa32449c5910b1a 0x2516452844f09ea 0x9f24a3c3910055)) (q (w 0x105a4a4c29b0436 0x80c2ab494b80f6 0x1a943d28552929b 0x1cc20b45538d5e) (w 0x19ce29c867280e7 0x99e13282670c65 0x13c2319c4c50f4d 0x10a424f46a5826a))) (q (q (w 0x36c09346af87d6 0x164c2c340f981f2 0x1664092871c8b0f 0xeec19183508e3b) (w 0xde42f686048f4b 0x96e12d832106a2 0x12fa190c5930e1d 0x56e002815b06a2)) (q (w 0x9241a580810841 0x20821a5c15f097e 0x6f4436437990aa 0x1c3e217840e897f) (w 0x1adc1ee80ed0929 0xf7601186cb0c26 0x12ec0ae83bb0b95 0x5762c580f7097a)))) (q (q (q (w 0x12561dd815f0981 0xd2a156c2ad10a5 0xeba1a5c46d0852 0x5741a546138702) (w 0x57621c84c50916 0x1a0431f84351015 0xfac0ae826504d2 0xe7c394415d88da)) (q (w 0x189c303851102b6 0x150c01985c50d6e 0x210c2bf81b90e7e 0x1a8c3f7847108e6) (w 0xd6c2a784c502ba 0x172a0adc69309c2 0x12dc125415d8916 0x15d407b80f50b1e))) (q (q (w 0x92e1de849481eb 0x5721a5c5431099 0xd2c21c80f50496 0x6e41cf888681eb) (w 0x15fc20184050d6e 0x1fbc23884731086 0x15cc1a580f50d46 0x1ab434984c502b6)) (q (w 0x56e2c9885e81eb 0x1ffc14681010075 0x211400786d31206 0x1b3c0cc82bf0d8e) (w 0x94c340415d8a26 0x3d40ae86710a3a 0x11b431984df0ca2 0xaa442d857e81eb)))))) (q (q (q (q (q (w 0x94e28a86128497 0xda6015812306d1 0x16641b485170ed9 0xaa42bf436987d6) (w 0x11cc35b86cb08ca 0x1844087449588e2 0x14540298252821f 0xbac43e831484a7)) (q (w 0xd72313c547041a 0x18408b46c7853e 0x14440a288630466 0x15f42bf866108ce) (w 0x177c44d82910576 0xb7c35b85c10bde 0x150c42a859105a6 0x1ecc2c686710a82))) (q (q (w 0xda208bc4e104ca 0x94c2c6852908f6 0x94c08b868107d6 0x19442a7848b07d6) (w 0x150c1cd83dc822f 0x163438184910372 0x1fbc3aa88430afe 0x1a4c35681170d46)) (q (w 0x18cc26f835b0a9e 0x1fdc2c4411781ea 0x226c3bd82c0828b 0xe041f383ae84a7) (w 0x94c3cd42658a26 0x94e2c8851d05a6 0xb0636b85130b11 0x144c029826504a5)))) (q (q (q (w 0x3d431984df022e 0x1b6036800e81eb 0x1cc20b893311bd 0xeba039c44d1092) (w 0x14541c083e70682 0x252c03d88da822f 0x99605c894484a7 0x3d4029831f09bd)) (q (w 0x1a04132867086d3 0x94c33086bd1002 0x140c289877d0d5a 0x18cc07a811706d2) (w 0xbb401d40f589be 0xb741bc411785d6 0x121c0cf803a84a7 0x2fc36e86ef051e))) (q (q (w 0x6640a881cc817f 0xea132c2b90422 0x112c05e83870ffe 0x1b3a147c46d089a) (w 0xa3e236828f0a2e 0xda62cc811d0dd1 0x2ec01d877f1211 0x241216ac44d05aa)) (q (w 0xa416183690c5e 0x65c0e6436982a2 0x1cec007814b8296 0xde629486be839b) (w 0x73433b800f0f92 0x64c442859e839b 0xe1c3bf890507da 0x734226844b0176))))) (q (q (q (q (w 0x84401484d902a2 0x223205dc84901ea 0x1134424881f11b2 0x239400741938052) (w 0xda434082d50e92 0x1f620e6c6711092 0x1d1c40082ad08ce 0x64c34981cd0cc2)) (q (w 0x19c40d384e10a9e 0x1fbc05d86148327 0x217205dc6710d5a 0x1bc40a5862f04d6) (w 0x1d2a0a5c1510e76 0x52c23180730d8e 0xa40d38415003a 0x118c3ec40738ce2))) (q (q (w 0x1cc33087471002 0x1a8c238829f0176 0x84435686710326 0x3d426c854f034e) (w 0x14c14784e108da 0xec2a3819c80e7 0x52e00688b48177 0x3c05dc9030175)) (q (w 0xe0401580b5016e 0x52c236844d0896 0x1132039c28f00e6 0x1a4c48884a501b6) (w 0x139c20b40b78d5a 0x113422580dd01b7 0x157c2b0877d016e 0x3d426c80730a06)))) (q (q (q (w 0xae448f407388da 0x142c0d6857c816f 0x17b439682e1026a 0xeec3f5834d0bce) (w 0x18c41e2882303ba 0x234c34486a90d5a 0x131421c80730cf2 0x992039c0f509b2)) (q (w 0xb0c188414b8a2e 0x64e10a826b0b32 0x14040cf88410d9d 0x2fc00783890bfe) (w 0x164429482d30f26 0x2fe03989250b1a 0x1ce05f8073124d 0x2b43ea88fd0229))) (q (q (w 0x7a205fc21b089a 0x51433080bf0b16 0x19c4289844b0702 0x2fe039846d02ba) (w 0xa4309855d0f11 0x144c02982c1004e 0x1ce05f8073125e 0x179c2f681350e59)) (q (w 0x4d40d784ea817f 0x17b4225872d06ee 0xeec1a687eb0bce 0xf143ae882303ba) (w 0x234c33c84390c62 0x131413c86a90d12 0x1cc07a84d91146 0x5fa039c0731256))))))))) (q (q (q (q (q (q (q (q (w 0x102a07ac26b02a2 0x151c43e411580c2 0x7ac1454135841a 0x6540a787c482bb) (w 0x1ed411285a2833b 0x73621987ae835f 0x127a0f5c74f0b05 0x2504483421187ca)) (q (w 0x1fa112c151029a 0xb6c37d42658172 0xb0634086ab051f 0xb6c12f42d580e6) (w 0x1a04330825f84ba 0x15ea1d7c6ad06d3 0x68409f43dd88c6 0xfb6128872e827f))) (q (q (w 0xd94387822506c1 0xd961a0870e86c3 0x236220ac167116d 0x64055830f05d6) (w 0xd822a3c20b024a 0xec401d436186ca 0xac414585cb0a8e 0x2a40f4808b109e)) (q (w 0x122c21c81250032 0x3dc169826b0852 0x99411f43658b1e 0xac4112828b0dba) (w 0xd940f4826b08f6 0x1aac297858f05a6 0xea112c47b06c2 0x172c18783b10416)))) (q (q (q (w 0x163c427880d05a6 0x22c10c822d0522 0x2ac05488f700aa 0x10e413881250032) (w 0x99633084290916 0xecc2f5850d0b79 0x213c3a085cb028e 0x3dc13182190ec2)) (q (w 0x10421b0c52f0b1e 0x140c22680530192 0x172c1b083b30d26 0x3dc10c884f00ba) (w 0x18fc13186490b1e 0x10e4112866104ca 0x14bc245816f098a 0x10a423d86ad0d56))) (q (q (w 0xb54355852f0b1a 0x89603984dd09b6 0x227c06a86590d6d 0x213c3b086bf0a1a) (w 0x1a4c3f788430afe 0x89c29782f3039a 0x5f2132c6a31006 0x7a4158828b0252)) (q (w 0x163c23982d304ca 0x136c26e84c50b1a 0x894351859b05aa 0x1ab403986ab0a5e) (w 0xf4c2fc894c82fb 0x200c239884f0066 0x131432487790b1a 0x1aac29782f302de))))) (q (q (q (q (w 0x13740be86610d5a 0x89435182d500e6 0x8961f2861282fb 0x1612132c3810c95) (w 0x15dc15142d58db2 0x14c11287be8547 0xd96236858c86c3 0x19c41b0851b0d9e)) (q (w 0xd86355852f0e92 0x165c029822510fd 0x14c16a81e880a7 0x14bc1b086810b2e) (w 0x7742e540538d56 0x1b2441183bb01ee 0x14c354858d078a 0x14bc26284390916))) (q (q (w 0xb5446340538d56 0x168434087490ce2 0x112a112c6ab0a5e 0x14bc2c6846d04ca) (w 0x5f402982250d56 0x7a2112c07309b6 0x146c2c6846d0d9e 0x5f4355852f044a)) (q (w 0x6c43a6422580e6 0x9042bc41b1852e 0x7742d786090f4a 0x208c401824188e6) (w 0x1aa41e286c90eba 0x14c35182250cf2 0x136c1ad84c50d56 0x1ada029c17d00e6)))) (q (q (q (w 0x1ce29985510732 0x3a0bec06b001d 0xae40ce42258112 0x996107830e833b) (w 0x149a14bc26b121d 0x12ac2954361870e 0xec63ce85f08733 0x1a021e9c16711b9)) (q (w 0x16aa12ec66104ba 0xb843354411895a 0xefc1d183ee8a37 0x149e01b893687df) (w 0x5b2295c52f0d61 0x8140f4454783de 0x13c06e807e8abb 0x39c07d812a80ff))) (q (q (w 0x7b43f684fe81bb 0x7b61d385248257 0x12f20c6c0410319 0x20b20b0c53302c2) (w 0x86c48c43a784e2 0x3d610780f48a67 0x4d229dc4ab0a75 0x12bc0b04135893a)) (q (w 0x37e0d080de82c3 0x1b5224ec15f09a1 0xfcc45544d185d6 0x167e26588ea8ac3) (w 0x5d22efc2c51121 0x14fc2db417589ae 0x18c23084048a7f 0x6140f2816c80c7)))))) (q (q (q (q (q (w 0x1df447141858312 0xb4c29487928313 0x205a0f2c5910b1a 0x2e446044618992) (w 0x160a2dbc2bb0056 0xea41f842d585aa 0xa321d4c37306e2 0x3b417d415d82ba)) (q (w 0x17be49082b28b07 0x13b20aac1c902a9 0x86433044ab8956 0xdc1c1844a8be3) (w 0x65414643838072 0x66428b84fa8bf3 0x17fe30586a88a2f 0x24e2309c1130c69))) (q (q (w 0x19fa30ac6ad054a 0x190c116462f8ea6 0x134e26986888c67 0x1ce2266c4cd0d11) (w 0x23a42bd463587a2 0x1966218872a8c97 0x1242335c5c10c99 0xc3a1cbc39d072e)) (q (w 0x9c43c341bb8376 0x18562f88614873b 0x8b2358c4330fcd 0x17c431946c78be2) (w 0x18bc33746338cc2 0x1b2615386cc8c5f 0x1132367c7a30ce1 0x95434046d391b2)))) (q (q (q (w 0x134e26986aa8dab 0x135635584d50ca1 0x7fe0ff85070aa9 0xa0a0d2c1bd0349) (w 0x4e41d345078162 0xe9e44e82428273 0x18da36cc50d1011 0x16e231bc64704d2)) (q (w 0x8e2323c5090a16 0x11b42ff46d38da6 0x3a412245ff8d56 0x15bc32540e981d6) (w 0x28420d877481d7 0x106e13880a18032 0x7c41d5841f0751 0x6404e816d0072))) (q (q (w 0x27421680a6813b 0xa5c00c8125061a 0x8ec0bc814d0472 0x28204ec41b04e2) (w 0x8e404e81870612 0xaa04ec2710032 0xc3a050c2c31172 0xd410581870e02)) (q (w 0x5b40c341798072 0x15bc2bf417982f2 0x99401543098d5a 0x83c0bc42658586) (w 0x13419d82c30056 0xec1aa887482f3 0xea6006814d0e2e 0x1340bc835306e1))))) (q (q (q (q (w 0x1e403a80970752 0x27421682710032 0x3ae07586ac813b 0x231204ec08b0139) (w 0xc220bcc14d058e 0xb1c2c443098522 0xeae240875e8753 0x1a8434f81af0c99)) (q (w 0x19c42b983f307ea 0x1a8c18982b1080e 0xec34983ab0b36 0x134096814d082a) (w 0x15403a82650676 0x10b413880190eea 0xcc4045805309b2 0x8ea026c1cd013a))) (q (q (w 0xaa0d7c00f029a 0xcec0b6823b81ea 0x6be01c81af001a 0xcec007814d0829) (w 0x47c0d7803b0142 0x9c400c804d012e 0x8da026c08b0112 0xd541b683df0586)) (q (w 0x3c0a684150076 0x1d404b8264835f 0x47c050426584e2 0x10b413882650eea) (w 0x6bc1a9836d117a 0x10b41388019009a 0xe3a026c08b0112 0xd2419783a3077e)))) (q (q (q (w 0x99608f87748143 0x5b21c7c27100ea 0xac0a880f5123a 0x2841b6833b0586) (w 0x14c00c800d06a6 0x10b41c781cd013a 0xf3c24080ea8757 0x1b9c20a803b0a92)) (q (w 0x6bc0a68349068a 0x6429083ab001e 0x22402984d904e2 0x10b404e81cd0116) (w 0xcec3c240eb809a 0x6640d0802b001e 0xbc41aa82b1051a 0xdfc4a141af8076))) (q (q (w 0x534015800f0676 0x82c0f7817f01ea 0x30c1388019035e 0x274029842d071e) (w 0x3ac07ac08b0112 0x2841b6404d809a 0xac187833b01ea 0x8dc04b815102f6)) (q (w 0x5e400783530e36 0x2241c7804d058e 0x10b404e8053039a 0x1e0a026c2710032) (w 0x1224029818506de 0x5f40534089801a 0x27600c8271009a 0x2860a684150075))))))) (q (q (q (q (q (q (w 0x1c7c1c780890139 0x1341ce811b0142 0x2843eb801904e2 0x6413880a700d6) (w 0x226026839d0236 0x1a4c20383f30d39 0xf04029836d0662 0x15404487950796)) (q (w 0x6413880a700f2 0x1344594079809a 0x1f5c210408980f2 0x46c03c80890142) (w 0x64053839d00d6 0x61a026c04d04e2 0x1ae13880190272 0x7a2026c42d0099))) (q (q (w 0x12cc2bc40798f96 0x27610e85110113 0x22ca050c4b10a21 0xc6c1a840eb8902) (w 0xd341a786b881eb 0x5e648f802a8273 0x5ee35f86670b1d 0x13020d7c6d70515)) (q (w 0x82e0af834f0a62 0xdea18dc8190d59 0x15843cc8331876e 0x168a19dc0030082) (w 0x100c1cf87cf013a 0x15e42728560813b 0x27403280430082 0x100c1cf83330a22)))) (q (q (q (w 0xc19c434587e6 0x27405085788673 0xd1419c80650452 0x8c2e986030c52) (w 0x3541cf87270b5a 0x206c2bd84030372 0x9ac05b409d87e6 0x15dc131822c8143)) (q (w 0xce603d87fa816f 0x48405143458dfa 0x6dc42540a380ee 0x18641d0872708d6) (w 0x111c1ca857a8693 0x1cfc2c58912869f 0xdb62bb8573099e 0x1eca1c7c3970805))) (q (q (w 0x1ec209439788de 0xeae1d6840e873b 0x103a1e5c03905dd 0x9c437943cf867a) (w 0x16340f0859087bf 0x101e03d802a83c3 0x105645282ed0629 0x9ac3c882c302f1)) (q (w 0x106e176828882f3 0x18aa20fc7b10d45 0x7240a9446b88de 0x139625687ac8967) (w 0x14862a182e30b1d 0x1b122a4c1a10519 0x100c418805f00b2 0x19aa2b0c3f31032))))) (q (q (q (q (w 0x11bc351456f88e6 0xa2408082ee8c07 0xf2427f4101851a 0xdc1e543c989f6) (w 0xc640f38216806f 0x1bc00742178626 0x4942cc831880df 0x1a741f986928797)) (q (w 0x16140f584128c33 0xa2c082842083d7 0x1d72059c0b30f02 0x7bc0b5464b88de) (w 0x71c11a82d083df 0x14fc2c641c781ca 0x199e2bb84048c9b 0x1282075c42901d5))) (q (q (w 0x15ba335c125086a 0x15be3a284710d1a 0x1cca350c2d30625 0x1a6c34386b98a5e) (w 0x24061469f8d3e 0x2600480c48d8b 0x3a005c00b0185 0x13c007403d807a)) (q (w 0x3e034800e809f 0x1292034c45f0b01 0x27440c40c3823a 0x316239810c813b) (w 0x43623980ed0925 0x14dc249c2dd0b1d 0x124e2a184928a6f 0x10122a1c80f0b1d)))) (q (q (q (w 0x128a02fc46900be 0xbc1bd45818846 0x110c220833b015e 0x12e4123402f87e6) (w 0x15d439f433b8aea 0x164225cc4cb0db6 0x1b9236dc47705be 0x3b408c46dd8a82)) (q (w 0x1c0c2a0881281db 0x14407f800a8233 0x14407f86c480a3 0x3fe21a883480a3) (w 0x1a8a21ac2570ca1 0x142c366454188aa 0x272377c6a90dcb 0x88c044409d88ae))) (q (q (w 0x1a7430c84570ac2 0x18fc34986a90a16 0x1d6c35184230856 0x142435440898d3a) (w 0xee4271879e8447 0x3342228443064e 0xa2a193c45b0afe 0x191a221c2ed017a)) (q (w 0x8a403286a90ba2 0x20642bc80d50086 0x19e434e881b07e6 0x166421584a28453) (w 0x15a2222c1250c2e 0x11f401d820d0e6e 0x1664281805308fe 0x1bba271c46d0c2e)))))) (q (q (q (q (q (w 0x110407883b9064e 0x16342c881e10f32 0x3c61f984570446 0x111404784e30451) (w 0x11b446483de8453 0xc9e30b8599024a 0xac01d81070145 0x7c2b48213041a)) (q (w 0xfa41f583e309be 0x14a425484310b32 0x1a4c21883270b1a 0x1664092846d0452) (w 0x1a4c32c85030c2e 0x28e30b85990452 0x20ac11681b710b1 0x19c4170843d0afe))) (q (q (w 0x88c30b83e9114a 0xa4410c87210916 0x1294083c0a30c7e 0xc5c388824d0cc2) (w 0x8542cc88d7062a 0x22424f42198c2e 0x14a402984d90d12 0x166428188e30ae2)) (q (w 0x1dda044c617042a 0x1fc42e5822988b6 0x1d7441183c501ee 0x13340e781190d52) (w 0x64c01d81a70cc2 0xfa41f583e30056 0x122c33c82230112 0x864091811d0c2e)))) (q (q (q (w 0x8661f588808113 0x1cfa044c8d70111 0x140c2b483278a52 0xee633c86170b32) (w 0x137c1dc81f702ed 0x28c31f835b0022 0x4645084350ca2 0x31c01584290421)) (q (w 0x1bbc29d86a8818f 0x14c2b341778446 0x163c108c69d0a52 0xee628180f708ee) (w 0xee42c680f10421 0x20ec34980c702ee 0x46432885990a06 0x1a241f588a10cf2))) (q (q (w 0x31e30b80890022 0xfac06383270ed9 0x194445080110d12 0x166433c85030112) (w 0x85410c40898c2e 0x93408340c78b32 0x64c18a83170cc2 0x140c47183e90936)) (q (w 0x14a400886170b32 0x1a242c882d30b1a 0x4410a808908da 0x187a008c6170d12) (w 0x10bc25489290246 0x14c34e80f10d26 0x238c2b3876d041a 0x224236858d0a52))))) (q (q (q (q (w 0xfac06380a30036 0x140c30b85990022 0x208c12083c48023 0x21bc354875d0c62) (w 0xd6c00886a30cf2 0xd4c19e86b08037 0x1de43b986e48113 0x13433088f70be2)) (q (w 0x11cc43788a10446 0x1a8c00d86a90eba 0x1194087401b8022 0x185c2a786ef0b82) (w 0x96c27840a38446 0x28c0ee81d90986 0x11bc239801b0c7e 0x234c437875d1046))) (q (q (w 0x1a8c33c835b0d52 0xa7c05f401b8022 0x7741a687f10fd6 0xf143ae88230eb6) (w 0x88c36e88d30c62 0x1334354850b0cf2 0x44351801b0d12 0x6e16f85828023)) (q (w 0x116c23285cb04f5 0x88c37782a90afe 0xd6c26686790dba 0x28e00886810926) (w 0x1a0405182df11a9 0x441b440a38022 0x1a7422680f9104a 0x1a4c22d842f0942)))) (q (q (q (w 0x11b415488550afe 0x1d7424a86a307d6 0x88c354850b0926 0x1a2430b80110d02) (w 0x1a9426140a38146 0x1bbc3f885c9076e 0x1d2416f80a30e4e 0x234c28588230eba)) (q (w 0x124c33c82230d52 0x1dba008c0110d02 0x116c2dc40a385be 0x31e22a88ee817f) (w 0x3c603380010319 0x41e15585bf0fe5 0x43e01c816711cd 0xea0bbc0bd0dbd))) (q (q (w 0x574226844f078e 0x1bc486417782ee 0x6362ed86be80df 0x1052108c78d0a99) (w 0x1b0c3414219823a 0x88e209840f00ee 0x25606880d50129 0x17742d5831d01e5)) (q (w 0xdd2120c5ad0b72 0x102212dc42d00a6 0xb405842df81e6 0x6dc2f48132862b) (w 0xfe40988532862f 0xc5c2bc4327887e 0x14cc0ec81aa869b 0x6ae14d821b04fe)))))))) (q (q (q (q (q (q (q (w 0xe8410d83270699 0xa6c2bf845b1002 0x8c413180f0864f 0x17cc00a83270e9a) (w 0x16b42de85b90ba6 0x1dac10d881b08b6 0x15fc40083a10c92 0xc5409b434d8536)) (q (w 0x141a18ac9490e12 0xc5417182e5026e 0x3c4200805b0af2 0x16f42ee85d30be6) (w 0x8c413180d70b5a 0x19243b5821b0e9a 0xa6c2bf88010742 0x12c098820080b7))) (q (q (w 0x17cc2bc81470356 0x16f418b85dd0bd6 0x19243b5821b0b5a 0x200414d857f0742) (w 0x6ac09883b08097 0x5402580cf0a66 0xa6c3b5857f00b6 0x1aac025c34d0c92)) (q (w 0x1d3411388f680b7 0xc9c05f40f18536 0x6dc14d857f0742 0x186c05fc0f11002) (w 0x6dc245822d0802 0x20041d083170af2 0x86c078829b0afe 0x1743ec413782b2)))) (q (q (q (w 0x6dc025821b04c6 0xa6c2bf83a101e2 0x44270863f1002 0x1ed430d404b9002) (w 0x25243848131087e 0x15e432883df05a6 0x16640928015062e 0x16c025821b0916)) (q (w 0x15fc1d081b70e4e 0x12e07888010536 0xa6c2bf83a10fb5 0x16e0788801036e) (w 0x9f414182e50161 0x2fc02d80010262 0x12c003816f00b7 0x6dc10d85ad0bba))) (q (q (w 0xa6c2bf83a101e2 0x9440ac404b9002 0x12e14d857f0096 0x86c2d685dd00b5) (w 0x15fc1d080f1036e 0x9fa02dc8010536 0x5bc02d80cf0f36 0x12c2bf821b04f2)) (q (w 0x5409b405b8536 0x15fc1138643000e 0x1e02d829b0096 0xaa025c0b902ed) (w 0x9ac386405b8df2 0x2c60cc828c80bb 0x1cd205fc1d30405 0x402067c21504e2))))) (q (q (q (q (w 0x12fc40e40f1806a 0x13432841318da2 0x3fe09280fe826f 0x5f209bc257026d) (w 0x78c1874159829e 0xc3a0bbc2eb0512 0x6ae169858b0f7a 0x9f414280cd01dd)) (q (w 0x7843aa81ca81df 0x78e2ca85848397 0x80616385df02e5 0x78c100841f03f1) (w 0x8042ff41e3858e 0x7240f6421b8a3a 0x8dc2c482010896 0x1474163826d0436))) (q (q (w 0xac426841e383c6 0x166c13680e10403 0x86e420846d03c6 0x218414f87e30769) (w 0x884170852b1086 0x1a8c33881e908e6 0xec0e780e10d26 0x73404782f306aa)) (q (w 0x42e0f1811b0216 0x1084029809b06e5 0x80401d409b885a 0x21e404d83550216) (w 0x78c136859b0436 0x66c476410b8236 0xec175815d0512 0x73e158835306aa)))) (q (q (q (w 0x22bc476809f06dd 0x6440cf819b0b6e 0x9b4175815d0512 0x26a0cdc2b1009a) (w 0x26e420803b07c2 0x66e08d81cf0336 0x10b421080970471 0xdc4373893c812f)) (q (w 0xb0c11c842d013e 0x8e2100c1cd04da 0x27c1d68571061a 0x8041f3837306d6) (w 0x10b4136809b041a 0x26e029819b0236 0x107430688570899 0x66c08f804d04da))) (q (q (w 0x8da100c11b00a6 0xb0c118c02b029e 0x15ac1bc864484ff 0xf9c12d83ad0176) (w 0x27c0be88a104fe 0xd5401d820d0402 0x14c0cd809b06a6 0x9b408f811b0216)) (q (w 0x6b4274409b809a 0x17cc2bc8757050a 0x175c0198049008e 0x18043b9880d077a) (w 0x88435f862b05c2 0x600085d68067 0xb84019880d077a 0x19c411086bf0c56)))))) (q (q (q (q (q (w 0x4dc085c08f0093 0x210444c836a8337 0xac42218177039e 0x9b402983e70336) (w 0x292100c029085a 0x12212dc17d044a 0x8042cd82170562 0x134136808f0052)) (q (w 0x80604d81e3026e 0x23c0248443039d 0xf8443c41cf826e 0x110c0bb88410076) (w 0x22840198644842f 0x8342b1831884ff 0x2ee1f8803b0176 0xa0e1f083c306c1))) (q (q (w 0xa1604584870841 0x85c13f82830175 0x34096834706d6 0x4dc026826d011e) (w 0xb0c0e78285039a 0x10b40f1809b0402 0x85e24283828177 0xa14161826d0da5)) (q (w 0xa0e458802a84ff 0x86c10688c9061d 0xec0bb827f08da 0xa1405d825b042e) (w 0x804161842d039e 0x26e029826d0136 0x2ee2cd86a10b21 0x23241898565061d)))) (q (q (q (w 0x2ee136846d0176 0x91427d82210c89 0xc6414682d30ab6 0x70c02884dd061e) (w 0x22b403a81bd0392 0x10840408239046e 0x4dc026826d0176 0x131404d81e3085a)) (q (w 0x24742af859a8103 0x8240a7830f0632 0x22c03a803b0056 0xd8c12d80a90156) (w 0x9b4040835306aa 0x7d2040c1e3085a 0xec0ce819102d2 0x2ae2ad83550092))) (q (q (w 0x13f431582890c89 0x12241e38237037a 0x156c055809708da 0x9b4047855f060a) (w 0x131404d811b009a 0xa1a055c213026e 0xd5404b82370392 0xec17580488177)) (q (w 0x84c05583110176 0x46c09b826d011e 0x47c015804d09ba 0x219c0a940818102) (w 0x29403a82308157 0xc3c106859a8177 0x22c01d82eb0626 0x23c12d80490176))))) (q (q (q (q (w 0x56411b40bb84da 0x2ec08f802b0472 0x4dc136835306aa 0x228a05dc1e3085a) (w 0xa3437382f111f2 0x70c0288371061e 0x1d404c81bd0392 0x22c11c8237115a)) (q (w 0x10b413680970842 0x2ec04d8081039a 0x47e146890a812f 0x70c0de8051061e) (w 0x9b411f809b004a 0x2641b5823f0156 0x22c24487950782 0x734216804d04da))) (q (q (w 0x25c05d809b0102 0x2c08f848880a3 0x53c187825b0212 0x8dc01581c3037a) (w 0x9b402880a500ea 0x14604b809b085a 0x12243ca809f0471 0x20404b80510236)) (q (w 0x14604d842d04da 0x126047841b0091 0x124362828d0215 0x144013809b026e) (w 0xa402681530276 0xc24136823700a2 0x9e0e681e30136 0x164401d819f0b49)))) (q (q (q (w 0x11b4241848103f2 0xa0c0dd82888093 0x7e42c881e505a6 0x1aaa028c2b104da) (w 0x1aaa03ac8a10356 0xf4402880750df6 0x49402680490cd6 0x9b407f819b0562)) (q (w 0x1242504051804e 0x494216805107ca 0x9c07f819b0562 0x126203888c804f) (w 0x1a2a028c2b10835 0x38203ac5530992 0xeac015408188da 0x266008857a812f))) (q (q (w 0x17204dc2bb02b9 0x744318409f829a 0x1b2a052c52f0aaa 0x15ec06c81ad0726) (w 0x14bc1cc84ab0afa 0x29437d80f70d6e 0x1632052c60b098e 0x131c052852f0766)) (q (w 0x2ae3fe86c2814b 0x1ada05dc3450b0d 0x86401d40ff8a6a 0x42647183e307d2) (w 0x992085c52f0971 0xf5208dc07704e2 0x1f9428f411f9052 0x894053413782e6))))))) (q (q (q (q (q (q (w 0x46c09b40a780da 0xd5c1c2411b823e 0x4f426d8180823f 0xe9403684ff0256) (w 0x104c185851f067e 0x9c41658589081e 0x2ac41488c711c2 0x109c08d86708257)) (q (w 0x109c0558829118e 0x134a08dc4270256 0x147408d412b8a3a 0x10e420f8744826f) (w 0x196c3e88732827b 0xc1c29141598cbe 0x4f20bbc2c90616 0x5dc470413d9052))) (q (q (w 0x14e165882900a6 0x68c2ab85f5017d 0x11cc23882e30b82 0x14bc00a858d0df6) (w 0x1a1c32e866d07b2 0x6c405f41778d36 0x66c29785548337 0x201440185c10bea)) (q (w 0x5600a86a30d1a 0x98c31e86b90c71 0x19ba00ac6ab002a 0x66e33486750d72) (w 0x66c00a81590cc9 0xbcc02985890a06 0x7409588290a3a 0x4f40bb4015826e)))) (q (q (q (w 0x20a4095801505e6 0x5ca00ac51d0d56 0x4f4355404b8096 0x12c46385030d3e) (w 0x14744148015056e 0x5e417f8130802b 0x1b0c28c879100f6 0x20a428e88c70596)) (q (w 0x14e1d480148097 0x12ca095c07b11fd 0x105c1a1800d02f2 0x1b0c28c807b0256) (w 0xbf200ac01500a6 0x78435b4053891e 0x2194417412b8db6 0x10406580ae8263))) (q (q (w 0x7bc0f88792815f 0x24fa065c16902d6 0x4de01d83e30902 0x170201fc03f0489) (w 0x1c4a09ec6db08ea 0x56612a82db091a 0x34a0b4c2690f85 0x1c0411d40d38552)) (q (w 0xb0c37480fb0246 0xf8c1f485990326 0xb6407482fa81f7 0x5ae133863681d3) (w 0x15ec2bf87df1185 0xd3a0bbc7550922 0x4340e5419b88b2 0x104c1a08934833b))))) (q (q (q (q (w 0x16fc11541ab881e 0x4435e41b18556 0x6f606a85fc8377 0x1fe20e1c2150795) (w 0x49421887b90586 0x73e11a84128397 0x13fa0e8c6ed11e5 0xa404b840f074a)) (q (w 0x85413583108053 0xe4c1db85b4812f 0x76427684ef0962 0x20c35d41d98b1e) (w 0x1b20f1c601010a 0x1fc40e41ef8446 0x7d61e788f283e3 0x54a0d5c3cf0355))) (q (q (w 0xac411e823904d6 0xabc010851083f3 0x860dc85fb0c46 0x982100c08305cd) (w 0x14c4039420987ae 0xaac287806880e7 0x13e43d0856a80d3 0x13042568350842f)) (q (w 0x87c2d54219897a 0x88400080328437 0x6a414040018dea 0x20dc17b85d90d96) (w 0xfdc2eb403385ae 0x9220d4c4050cce 0x171c2e0808703be 0xfe021803e810f)))) (q (q (q (w 0xfc03280d51029 0xf7201fc0870b9a 0x50c393404390c2 0x1d9408040658eaa) (w 0x50e0f78412810f 0x1282095c4750255 0x19fa0efc3cd0786 0x6920f7c67b08a6)) (q (w 0x114c39e413b8276 0x1d8c35641a588de 0x131c25e42238d46 0x8ae35a88ce844b) (w 0x4ca118c4510d39 0xd40874133836e 0x82e265820a821f 0x5a2078c41b01e1))) (q (q (w 0x10bc02d416989ae 0x7ae2c981ea80b7 0xba03ac54f00e9 0x153c35a402f88ae) (w 0x8f61c0869c8477 0x1a7211fc3890d39 0xe1c34e4245890a 0x96e23d869c8493)) (q (w 0x1a72130c47d0d39 0x121c34e426588fe 0x9a61be869c84cf 0x1a7205ec0bd0d39) (w 0x2d434e40b98172 0x9fe476869c816b 0x1a72140c44d0d39 0x113c34e42838896)))))) (q (q (q (q (q (w 0xa1e21c838a850b 0x1b12005c4390015 0x10e4004429b8872 0x29628280a48013) (w 0x155a05fc0bf040d 0x16ba103c5550736 0x181430485a702c2 0x1094209416186a2)) (q (w 0xb2621986f8855f 0x1f043a888770501 0xa0c49882848597 0x99c122803a85b3) (w 0xd409d80f085c7 0xa340ae813a806b 0xb9e1bb82828277 0x4ea17bc46f02ed))) (q (q (w 0x94c41142fd80fe 0xbfe236828084a7 0xc1616183e9127d 0x99605e82650501) (w 0xa12183c27f0501 0x11cc0b043098172 0x1d141fa83f70776 0x14bc26384bb0af2)) (q (w 0xc2e11e828282c3 0x67623784550339 0x68c0e98759017d 0x11cc238858b0aae) (w 0x9241308282861b 0xc3e05c828084c3 0x8fc14243118056 0x2e42a480e7001e)))) (q (q (q (w 0x163431a8490801f 0x145c11e802a81cf 0x1f74430431589f2 0x6e40108511053e) (w 0x16bc31485c11086 0xc9e2368282862f 0x213c3b880ff0b19 0xb4018847881ff)) (q (w 0xb62fb861d0406 0x213c2c687e90b1d 0x12ec0b281388407 0x1d842088761097a) (w 0x59611e88f48273 0x9fa1a1c23f09f1 0xd1605c83430f16 0x23c21a3c23d09fd))) (q (q (w 0x136400e434d914e 0x6220bfc17f0302 0xa0a0c0c1230602 0x45c0d741898492) (w 0x146405c8309078e 0x16220d7c58902e6 0x1494015841301ca 0xd3e37e85a08603)) (q (w 0x77a1a8c77f112d 0x13e41088527024e 0x108c20781d109ce 0x77e0e8802a824f) (w 0x103c03d8423069d 0x11bc13d4211882e 0x1bac19343098612 0x1a8c184879b06ce))))) (q (q (q (q (w 0x168410886fd09ce 0x1baa108c5850b12 0x8aa184c6a30f36 0x9cc26d818302ae) (w 0xeac18081c9038a 0x108c05d801d0b12 0x5ca0abc2111176 0x20f428985a10672)) (q (w 0x55e0ab81838b12 0x71633f85e10e29 0x72616c82cb081d 0x1612108c6fd0b11) (w 0x1d42108c2110b42 0x17e4141879701d6 0xac212825b0392 0xa6a115c31f0fca))) (q (q (w 0x3c60ca85f901e2 0x2ec14dc79b0565 0x10940fa822b01e2 0x1ec0ab87e50056) (w 0x2ec03d82108177 0xa143e082808177 0x2ec15781568457 0x2ec0e681568177)) (q (w 0xaf414d40bb8306 0x104a0abc3210176 0x44401941838392 0x11cc33982f905f6) (w 0x71413d858f11f6 0x55c1c882910f36 0x1b5405d82bd0fee 0x55c05d82bd0612)))) (q (q (q (w 0x1fec0e381268067 0x1fdc28c82cf057a 0x16c05d803302b6 0x44605d82cf059a) (w 0x1a04315861305f5 0x2b41a8818b036a 0xa0c142846d0206 0x1e6c14886d5047a)) (q (w 0x168405d87f7057a 0xce0888033107a 0x1d5c02384e50d75 0x19bc23b86010442) (w 0x1bac31686f50c5e 0xa4436a80330f36 0x22ec08880bb057a 0x2ee06480da8067))) (q (q (w 0x1b1a06dc6e10261 0x36c33085890522 0x1fec2118055081e 0x23206dc03311ee) (w 0x11b433884210166 0x61433088930d32 0x34194815509b6 0x9d40b98589105e)) (w 0x36019840f003a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4095456439979768791064),(3,8389091381),(4,837759151358828635),(5,878288799226093659),(6,42041703726899949199086365691174125717),(7,71031328720392280591245402),(8,15704498285),(10,1139539912636825793),(13,35738154893343),(16,960675324430271927756261900340),(17,224855228514332),(19,110513872085145),(20,8670942609274748354716),(22,970574008524695619780045275176),(23,3680006817038777239257711377067613293386104853),(25,139102516674741),(26,1053945679448416415),(27,13893107903),(30,13020446739),(31,18445006028385555409308001761549811733),(33,68725986926624),(36,8301994212053134778540),(37,9335110964320407085237),(38,905329640121639065),(39,106663500800149),(40,869297544567799967),(41,29319956371856070273335344),(45,1013427027637010588),(46,869297544567791780),(47,562996688168656921),(49,436895898602479645),(50,14315236404484655906848),(52,4612194978517299404845),(53,70125113998057620156784793),(54,959373384130699413),(55,7158151941202839290006),(56,92366359560290),(57,14462756321576392335452),(58,70730425489582883863363690),(60,16108044474),(62,810737553594581141),(63,116558635663509),(64,16107954362),(66,30789681274905),(67,8707921654269074694314),(68,8560248627435868070041),(70,86871620378773),(74,274750365541539848),(75,77380144655278989490167977),(76,15704498268),(77,918837140468916378),(78,563011532180070424),(79,869297544567791779),(80,869297544567824553),(81,6510092319),(82,8389533803),(83,65289853445964869355643016),(85,9335119983615833448601),(87,1270046982769172501),(88,1058449279075852442),(90,87421711769690),(91,373831757977559060),(92,102814874558554),(93,7859227316087868842136),(94,102815008776282),(95,1369129474381414440),(96,105564391481393),(97,9445746397715199697055),(98,53332488216601),(99,563003285842599981),(100,98966449619093),(101,129205166997671),(103,8892235973167320187033),(105,4612104888930619752477),(109,626470204061668950373079449752),(110,554655173086694864564186710164),(111,71637525696214962529476771),(112,16107651166),(115,72846488539916075767939164),(116,292766964886421535),(117,123708951306390),(118,1297089473536073756),(119,85232590976020240381853719),(120,6936818039963805515867),(121,698225990808482368784529850389),(122,1468216364308684869),(124,105563922063512),(125,72846082607973014214877320),(126,77379554463061318086918296),(127,215511863140446),(128,864794495098929322),(131,563004383005417517),(132,5192893617573557325512256091717806),(133,62126568177705),(134,6510313503),(135,842269348928454819),(138,414377899526103065),(139,113262651236539),(140,6980124751),(141,76473413586243699258851481),(143,129206509404355),(148,123156108107928),(149,215510588022849),(153,1315111021220003877),(154,72846451614928575923609761),(155,8892344059558712557721),(156,14647210247663898574866),(157,1053945679448416410),(158,213861119041582),(159,1058448727910678691),(161,76473229033234568840495257),(162,139104060276917),(165,8892389092256921264297),(172,53332555604028),(173,139104396075233),(174,103366643802266),(176,4169405566753859764274),(178,8855500134099086581850),(180,328789163828887577),(181,105564391800889),(184,130857723322411),(185,139103993036956),(186,328785315336847385),(187,4612122919274463887412),(188,959378883769442473),(189,12886425710),(190,873797844385079445),(191,72844569826326987182211224),(192,596759038692803501859083378849),(193,1053961074356207706),(194,8560118005452407849096),(196,129207516127322),(198,1080992568462540859),(201,72846082585455016682102953),(205,562999986703933466),(206,563003285842690072),(209,508967238012370989),(210,508960090314416201),(212,2251575272665115565169060220174356),(213,972894630990676130),(215,76473229064748771183124570),(216,562980743304069165),(221,128651249590325),(222,22971952030670855738851349),(224,1067459227311104173),(225,72846082535912671599206553),(229,8892344070555104092313),(231,972894630185443493),(232,972894631259185314),(233,7583703087),(235,1067456478330593434),(236,2231332483792440363723157613674524),(237,918840439607877802),(239,7969952806080502579356),(240,770095),(241,23576488718446166263783449),(242,129205166956638),(244,1523822),(245,1139543211977146581),(246,1080994218401947820),(247,8265096213702239805504),(248,76472380352385195277770904),(250,972894630990749858),(252,7121285485099551572116),(253,34155032438498081972142108),(254,4612194985665399988265),(255,4169459615448221360173),(256,24785857246404465708441623),(257,215511863246929),(258,1966191),(259,508967238012346416),(260,4612194985665400414285),(261,62127709167657),(264,1139533863913488540),(267,596759038729742039198996168880),(268,12027772589197478133798),(269,1787965339506991138),(273,138553498370139),(274,62129789747238),(276,68725584076829),(277,128656082157658),(280,122059347935322),(285,925801),(286,129206375243866),(287,129206240960602),(288,125239032658703183214094897747641415933970),(290,14966972506),(292,129206509461594),(293,562985691710423069),(295,68723839246372),(297,37782879849037789934395436),(301,15101321306),(302,12886376505),(303,8389140533),(304,129207717453914),(306,123707608784986),(307,14966579290),(308,112713566543962),(313,7859177769894965215396),(315,3959881766),(317,15705047134),(319,873801142919979098),(320,14899429466),(321,14899822682),(322,13557252186),(323,927853687049044059),(327,925761),(331,918840439003750548),(332,14295441556),(333,131957100380346),(335,68725986779165),(337,3136320327037581959197),(338,105565196886077),(342,68725181423645),(349,112162871140533),(352,1966272),(353,112163139592373),(356,117111747322009),(362,140754468823227),(367,5719867316703198281584906588340252),(369,14966702170),(371,14898905163),(378,279807698175895011507852288063),(379,4612122918174885150772),(382,70729982713722604927254677),(383,10335543386),(384,76473413581741750241296556),(386,72846082666519809907663001),(387,999905782454829146),(388,123158188736603),(389,129207516110938),(390,279805884528902158734758240296),(391,122058341326938),(392,999911280013049946),(394,72846562344939210748952666),(395,1393949039022783075132686605326340062611488792),(397,138544572702740),(399,14295834820),(400,139104395993269),(402,3652869704494889885749),(405,77380144655277889911382176),(406,13624737991),(408,12175328522440708546626),(410,50583642480708),(413,54430590763030),(417,1071986469458436186),(418,72846562344939210748944474),(419,1062978718434410586),(420,64469768815927816256694085618174754841),(421,47),(422,64382458077957500022628501),(424,9335137998013403054238),(428,6510305345),(430,2878034383708946268188),(434,1826926),(435,128655746875486),(438,6376022057),(455,3579091739247865643085),(459,53332421386299),(462,118761551470749),(467,25692736177641965301940254),(469,130306625151181),(471,16913006772),(484,129758144356522),(489,815247751231381667),(502,4161183766),(503,131955422748872),(508,218259165700130),(510,14757800629119163580434),(548,123159530414140),(560,508967237542551600),(565,6510305339),(570,745551),(585,532527),(586,37782510959191211767087148),(588,131954281144384),(590,328801259463450646),(597,60480388161578),(607,11476992165),(614,1638505),(617,16107765865),(618,16107503721),(626,6107455538),(627,13624737989),(633,1572958),(653,116560715481151),(654,16980517057),(656,483375),(659,16108085407),(662,7584178238),(667,7583834159),(671,4612185976816408109086),(672,123153691680859),(673,213862192758814),(675,12819161250),(676,1058449279075770522),(677,131405465313438),(681,594281949282472113186041315432),(684,118761551651016),(686,1966266),(695,68727060832315),(704,1153045214564884640),(707,1139543212715417788),(719,7584178217),(721,213859441066002),(723,216058464321554),(724,22971951976621062603735068),(726,220457182003228),(727,224855362748446),(728,60480119185443),(729,3252489),(732,217708402933788),(733,220457316237342),(736,213860246470686),(737,633893309792395881202069209262),(738,217708537167902),(741,3542202753600092225566),(743,3219733),(746,3219749),(748,3219739),(751,106115020071065),(755,3219755),(758,3219787),(759,16108044480),(760,1474611),(766,22971952030670855738851356),(767,16108044511),(768,3959881750),(769,15033163867),(771,3252551),(773,7584178270),(778,138551351476244),(781,29017651170518961221894172),(786,1157557611157856458),(787,5192893616666457123424463413010607),(789,770107),(790,12886425694),(792,7181500454),(793,864790095776415764),(804,68727060471853),(805,7181443163),(806,4612167956920139161630),(810,29017208394613598349262876),(811,12483723315),(812,9445746397715535241369),(817,128654940954676),(827,9298167936026860560442),(828,1917027),(830,15705301184),(834,14966849722),(839,15101321390),(842,8634085149369223168093),(855,1153054010859307209),(857,112161730027669),(858,1966185),(859,215509513912350),(861,351317057436106770),(862,68726725025845),(863,901179),(864,869299194237984922),(865,139104127639708),(868,309508586679025420711510655004),(869,216059135492124),(870,2878034374362090684444),(871,102261158723637),(874,1572921),(875,139101912670395),(876,68727060734029),(877,6107439135),(881,1071985917487964323),(884,77380144655277889508679840),(885,6510305342),(890,647230),(891,122608432963758),(893,925758),(894,139104396091548),(895,6510207008),(896,113262516822174),(898,140754468479157),(899,30789882642452),(901,72844901930781155104465056),(902,869297544769216676),(904,77380144655278989020307616),(908,1153054010859258063),(909,1139516820946329748),(910,8892344075503443386521),(913,68725651284021),(914,414377900465627161),(915,213310356422684),(917,9445746397715736567961),(920,122609439637699),(928,3136198723250170396697),(929,62129588469830),(930,925790),(932,7382507579),(937,35738087784486),(941,7382769755),(942,876638),(944,7382827043),(945,68726725288027),(946,1062978717293699247),(947,139104395993276),(948,140754468479163),(952,794655),(953,3758506031),(956,68725986730013),(958,132507057873052),(959,132507192090782),(965,8892402629444485013660),(967,11275534393),(968,959372835851509917),(972,423388948615307290),(973,12886425663),(975,32039412254177979615526942),(978,1468225710895726663),(979,15704850536),(980,765704306636906655),(981,14295793817),(985,6308765755),(986,213860716535842),(987,436899197338689561),(988,8892344072205176938656),(989,1769967986112372780),(991,139104060276923),(995,7584047183),(997,16108044399),(998,6510313551),(1000,131953475838004),(1001,1801489334609272867),(1004,4132561623149539852316),(1006,23576414872910430543773720),(1008,140754468872348),(1009,562984042241605677),(1010,14295867593),(1012,1765463286167887918),(1013,1765463285496799278),(1015,123159530414173),(1018,382851052867067929),(1021,15101239444),(1023,1085497268340482223),(1025,7584096335),(1026,6510043167),(1027,869299194237984938),(1030,3758506015),(1032,432395046411943966),(1036,68725584338964),(1037,68725584339004),(1042,123709353795737),(1043,68725584175133),(1044,139103993340097),(1045,4026966052),(1048,562996688169050185),(1049,4132561623149070090268),(1052,37782510959185164251922488),(1053,9445818456959444754633),(1054,140754468823221),(1055,139104395993275),(1057,68726725288021),(1059,490928097672495149),(1063,925743),(1064,562985691307679776),(1066,68725181521949),(1072,59929893904416),(1076,1071986469458370723),(1077,139104060137653),(1079,794703),(1080,54432000286740),(1081,68725987041360),(1085,1916987),(1089,60755311630180695435149465),(1092,68726725238869),(1093,8892398120349648748704),(1095,1139541563380416668),(1098,103915929772194),(1102,382851603293855774),(1103,32946032777861764011687964),(1104,1376361),(1106,112163139592379),(1108,12886147129),(1117,14295670937),(1119,105565935427742),(1120,8633923006041897058458),(1123,1139542662959595707),(1125,1827007),(1126,131957099831356),(1128,1966174),(1129,1917039),(1132,102265185853589),(1137,72846562344933714600403120),(1140,138554573144173),(1144,959373385405841557),(1147,1474617),(1150,292768064599400474),(1152,1245241),(1157,13893099706),(1161,4161159209),(1162,71335294173757310892351652),(1163,999917877820874904),(1165,105565196886108),(1167,846777897163530409),(1169,959372836052836505),(1170,1523806),(1174,1085480772847411358),(1181,1917120),(1187,11544002637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2433570,get4 s2433570 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2433570 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x225426d81850c65 0x3414880e500fa 0x15400e803304ea 0x3606d87fb0846) (w 0x36006842303d5 0x2ce20980c90455 0x5cc2a480250355 0xafc03e81aa804b)) (q (w 0x96064802501ca 0x75c2c4407d8826 0xa6c06dc6d70602 0xa3c33a40e58fca) (w 0x1f4424c822d0526 0x9432b88f702f6 0x1fec02a80c901ca 0x40e006842f0066))) (q (q (w 0x3f425480e30ecd 0x10bc081859307d6 0x684014400d801a 0x5cc36b84310286) (w 0x38e2ac82828053 0x6fc07ec4e709fd 0x5cc361802905a2 0xa643d580770bde)) (q (w 0x8b2014c00d0066 0x1dc37e85870522 0xcc32b88f700aa 0x10c43308413107e) (w 0xa6014800d0066 0x15616480ab0f7d 0x96c01b838d0505 0x1b5c0ca80f10512)))) (q (q (q (w 0x2407240378056 0x1f9421880370306 0xc7c19e806d00ee 0x2600682990052) (w 0x96c140852711b1 0x13fc27d83c9050e 0x10c402a86c3032e 0x1b403b87e50056)) (q (w 0x2414c831f067a 0x1f82004c029001a 0x164c1f584a90242 0x3421880290012) (w 0x9406480da8013 0x1dfa006c40f0682 0xa14012c345017a 0x109c05d4029847a))) (q (q (w 0xde07182810506 0xda02ac1ed118d 0x1efa036c0330cfa 0x16841a88513047a) (w 0xb8c03682d5033e 0x24019803704ce 0x1b627980090c06 0xcc01b846d124a)) (q (w 0x1b6004806d0612 0x1a8a055c0290dad 0x2ac2c440bb8012 0x2ae16a85a10a26) (w 0x104c36b80770421 0xc7a03bc4330592 0x2ac03b84250166 0x2ae03680090066))))) (q (q (q (q (w 0xcc13d807700f9 0x11bc03684250012 0x5ea019c0ab0176 0x2d40cb888f0a52) (w 0xa0446c804f0d66 0x104c01981830fca 0x1b418f833d084a 0x13c0198684809f)) (q (w 0x2600480330612 0x24a019c21d0435 0x1a4a027c0570106 0x2f414040578012) (w 0x19542ab406d8076 0x1f612a875280ef 0xb0203bc20700ed 0x20fc16040838642))) (q (q (w 0x1d2447e86628127 0xa0433880ad05ae 0xb04190836708da 0x1b3a055c6810126) (w 0x1a4c33083f30cf2 0x24c05580090106 0x100a041c2c102b6 0xf643a187a501ea)) (q (w 0x16bc3dd860905ea 0x28c29b88030d6e 0x1aa42c7860b03fe 0x1ad435586a300ae) (w 0x20f434080830f96 0x14a02bc0830b42 0x1b340fd81a30542 0x11741eb82f480a7)))) (q (q (q (w 0x18e15180628127 0x163c249809300a5 0x1634239847100c6 0x81435586930cc2) (w 0x2402b825d0d46 0x14e34086b50106 0xfcc20280af0f31 0x4ac36d80578bb2)) (q (w 0xe3a031c45308de 0x144c435409388ba 0x1f625b807c8157 0x144c236830b0289) (w 0x2ac31680531276 0xc1a055c0531276 0x14a4236834310d2 0xb6c289858f0b22))) (q (q (w 0x14e340893b00a6 0x19c403e83a70af1 0x195c0bd80a30dea 0x1a4c340825d0d46) (w 0x2405580530f36 0x180c27940538106 0x11d418e879e80fb 0x24c201844103c2)) (q (w 0x24e23783f3021a 0x18e1cb80630d25 0x18c33d81ef0125 0x14c49d84e10d46) (w 0x7c2004c0090106 0x14e15e8549029a 0xb4c14181c103d9 0x18e305852d08da)))))) (q (q (q (q (q (w 0x165c004876900f1 0x20a400440838012 0x18c03a40838106 0x231c00585030f96) (w 0xd40fc88f10f22 0x28402e809f0276 0x1d6004826b058e 0x1e2055c18d0cdd)) (q (w 0x1d6355808300ea 0x182c2368603006d 0x1e43e5855280f3 0x134c04188c70a06) (w 0x2b63ad86a280f3 0x2ac236846f006d 0x1d43558079124a 0x5600480150106))) (q (q (w 0xde0d7830f02e5 0x54212800d0825 0x1f2c1b28282801b 0xd447887910016) (w 0x27c38d80550276 0x9ac02580a100ba 0x20c00482b7001a 0x15630180e0801b)) (q (w 0x5e203ac083001a 0xbfa03cc0090fca 0x109420980e10192 0x1d4006801500f2) (w 0x563db86a2801b 0x197c33281a50cb5 0x18f40d2863880eb 0x1a4c03a80150c82)))) (q (q (q (w 0x2415b8036802b 0xa041968916806f 0x10dc04080758506 0x3400a803700f3) (w 0x151c0c340818106 0x1c14360830309b6 0x74029871b00fe 0x24040826b001a)) (q (w 0x14c041805480a7 0x20c006807880ab 0x1d2029c05500a6 0x5402984370bfe) (w 0x1c6a00ac083001a 0x24163870d05fa 0x11b4237807480ab 0x541358055124a))) (q (q (w 0x2421b80530d46 0x24a00ac083001a 0x1b2029c6a308a6 0x14c01b406d8312) (w 0x138400680830d26 0x1e629781e880a7 0x582029c0530ab9 0x541ad86790be2)) (q (w 0x3402986930d46 0x1a9a00ac6ab0106 0xdc2c8846f0df6 0x1c6c03f86c105a6) (w 0x9ac041800d00aa 0x1aac03c8009002a 0x562978070801b 0x23440418603006d))))) (q (q (q (q (w 0x1aa42cf865080a7 0x14e3558053001a 0x114c3b8805701fd 0x15e029807880ab) (w 0x19d411082e11225 0x14c00680570ca6 0x14e2378054801b 0x2202ac2e300d9)) (q (w 0x14c34940578236 0x1a8c13c805700a7 0x14a02bc083006e 0x1a8c13c80090096) (w 0x3402b8083006e 0xadc0318588801b 0xc3201bc0090d52 0x2b401b404b87b2))) (q (q (w 0x1aac00680830f96 0x19c2006c6ab00f2 0x3201bc6a308d6 0x1632004c0090a3a) (w 0x170a006c4710a7a 0x243564053822e 0x1a040dd86ac80af 0x8fc18340638012)) (q (w 0x97c34040718506 0x1fe2cc872a80f3 0x1abc25481350d1d 0x3e2040c42907d6) (w 0x1abc25082810b32 0x20e12d842907d6 0x1ab431f80611032 0x1c7403c40938012)))) (q (q (q (w 0x24c047809d04b6 0x198400486ad0a9e 0xaac1a4857c80f3 0x87c01985a30b72) (w 0x1fd42bc8333043a 0x98c15688310e4a 0x119c19b81148067 0x18c403886a88127)) (q (w 0x1c9c3da812d025e 0x15dc05b87410556 0x2403082630d5a 0x2e43be80248157) (w 0xcc33c8281004b 0xc6c12d80930156 0x19c4156848b00c2 0x1ab42668689000e))) (q (q (w 0x1fc34040338012 0x274215825b04be 0x1ab403c80330c7e 0x1a4c004854f0cc2) (w 0x1841a587dc8067 0x218408687cd0816 0xaac27087d9073e 0xab42bf80990af6)) (q (w 0x1ab43f786a30e46 0x24019854f0cc2 0x74c03b40338d26 0x57c01640618062) (w 0x1b34260855708ea 0x3dc03087eb0fd2 0x81437d86cb0b1a 0x1aac15686490db2))))))) (q (q (q (q (q (q (w 0xbcc245835b0d5a 0x2401986b50cc2 0xc9422b8478805b 0x7742ab82250982) (w 0x163c07b803103a6 0x4c128804e8063 0x1b3409c835f0416 0x3b401887eb0fd2)) (q (w 0x3dc2d986210bc6 0x16e401185ad0d96 0xab432486d90b1e 0x1a2435582050e8a) (w 0x198435a802d0d5a 0x24179848b0066 0x4e3498009075e 0x74c016c4610431))) (q (q (w 0x1bec40186cd03ba 0x1b2c0398605021a 0x2435586ad0af6 0x1aac03482ad0db2) (w 0x1ab43f786a30cc2 0x2401986b50026 0x34444f40138d26 0x35c06c82328063)) (q (w 0x1664313868e8067 0x115428180e6809f 0x76436640618ec6 0x118c006864d0a7e) (w 0x15f4155857b08ca 0x15ea006c0090d5a 0x1c9a034c50d08b2 0x24b2039c13d104e)))) (q (q (q (w 0x1dfc2b3856907c6 0x20203bc4df0b32 0x20ec03a40798b32 0x1d6211825b0cb2) (w 0x48c15a804f1115 0x76a027c4230efa 0x4241f4807f833e 0xb4c1f6409391c6)) (q (w 0x2442c583ec8157 0x8c40cf82e2815b 0x14a401e823f0a02 0x29a057c58d03ca) (w 0x8c2035c06b02ce 0x57408b82e30492 0x8c2053c0250516 0xa2059c23f08da))) (q (q (w 0xdb424840298a2a 0x218405684ba816b 0x19c1fe83230922 0x2d40a38707008a) (w 0x1b34231857b0736 0x1adc2ea85cf0ef2 0xd2c40685bb0fa6 0x24356857910de)) (q (w 0x15f40db882a815b 0xffc2f880ad0556 0x2435686610026 0x1634239800c815b) (w 0x1ab446986a90022 0x2cc057400d8012 0x12bc35b85a7007a 0x2b41a5880d095a))))) (q (q (q (q (w 0x9445285490be2 0x1c338800d0052 0x24356886f0cc2 0x1f641cd8872807b) (w 0xf43b180c70c96 0x1ab42a786610ef2 0x2ac145403d8012 0x11403388610122)) (q (w 0x118c0a3857b0e0e 0x1b342e785d50fa6 0xd2c40686b70b76 0x24356877910de) (w 0x22942f885790362 0x1c3388029004a 0x1ab4330801307fe 0x1aa022c0090d46))) (q (q (w 0x6413880cf0112 0x91a00cc425042a 0x15d425a80850402 0x133c00680450ae6) (w 0x6443786610c7e 0xf426288a1099a 0x182006c6a30026 0x228410a800d08de)) (q (w 0x1a8c356803d098a 0x564391400d8012 0x1a0435180090d5a 0x1ab400682a50cc2) (w 0x166403a400d8012 0xf600680130033 0x18fa022c5990125 0x194432c815f02d2)))) (q (q (q (w 0x7dc10682150d1e 0x164429482d3008a 0x204344804f0b1a 0x162c12140458b32) (w 0x4ca027c6bb0272 0x11c117833b093a 0x11640cd857b0082 0xfec2bc81070d9a)) (q (w 0x1adc2e285d5009e 0x11dc2f8834b09ca 0x11d40408689008a 0x4c00382290ce2) (w 0x342cc86ad0cc2 0x1332020c009007a 0x36006804100f2 0x16342bd843b09d5))) (q (q (w 0x234c33c86a90022 0xf4356800d0083 0x6dc3ec400d8012 0xe8430a824f01ae) (w 0x198435687230d7a 0x138400686810a9e 0x3433080630012 0xf60048222801b)) (q (w 0x74c0ee86070059 0x1de410486cd0b72 0x163407b864910de 0xb600486fb0d5a) (w 0xa0c036823d00fd 0x1f1c42786cc808b 0x192402280690452 0x1aa416980070ce2)))))) (q (q (q (q (q (w 0x163407b846d014a 0x1aac10286fb0d5a 0x50408740458012 0x34c019827f0182) (w 0x186c0368281047e 0x1af428680730506 0x114340891b0a6e 0x1634354846d005a)) (q (w 0x4c1ff8205014a 0x1c33886490d6a 0x1ab4330800d0d56 0x242ce40078012) (w 0x4e00488e8801b 0x1642004c0090ced 0x1514084402d88ee 0x148440840338072))) (q (q (w 0x13aa01cc2d701d2 0x10a4253404585ce 0x4742cc83eb0906 0x4742cc8580808f) (w 0x176416f404f8906 0x1cc35b839f072a 0x16a4101855680c3 0x98401d40638d96)) (q (w 0x213c031406784ca 0x15f2031c4c70a5e 0x1ae28785550366 0x4e4223800306f5) (w 0x155c2bf83db019a 0x29403180bf08b6 0x17143b083f900d2 0x18442fa86b70bda)))) (q (q (q (w 0x1a001c34b0b82 0x1a4366400791ee 0xcc401740638f8e 0x1a60c780ee805f) (w 0x112016c2e50059 0xc2c188404588da 0x89c003407384b6 0x1a8c22a82f680eb)) (q (w 0x1704032407f80ea 0x22ec0034065892a 0x17642f380688103 0xb8435b81630fc6) (w 0x201411082770c02 0x1384351852110de 0x15c338803710f6 0xc2c0bc8680806f))) (q (q (w 0x172a034c00704b6 0xb5c17c83bd03aa 0xa543d9801b0e92 0x19c4245887b00d2) (w 0x13940f1401b806e 0x88417082770002 0x6016847503d2 0x5fa00dc6710036)) (q (w 0x47438c88e30a96 0x1c441f483ab039e 0x9ac2118193012e 0xb600382150396) (w 0x1c0a8814d03bd 0x6e00d805680d3 0x23640a781970f51 0x8fc140804903ea))))) (q (q (q (q (w 0x21ec141830b09ce 0x96c209840f0ce2 0x19c2024c0070846 0x6c01b80490002) (w 0x443bf856c8037 0x20342e540378a06 0xc5c44e82008093 0x9dc30085390afe)) (q (w 0x1dc42b7886f0442 0x7a434987ef0a42 0xbcc00d86a30ce2 0x6f440c408580ea) (w 0xda044c0751036 0x166410a80fb0186 0x1bd40244037800e 0xb84110862b0ee6))) (q (q (w 0x21424586710002 0x1a0441c84f28003 0x12440d80388093 0x19c434982950442) (w 0x15c000879b0d02 0x96c35740018036 0xe6297806a8037 0x1a5a024c09d0c75)) (q (w 0x20940034085813a 0x24e3f780988123 0x9f2055c179000d 0xb84110852902e2) (w 0x262bf80090d7e 0x2014393835d0a85 0x15f434a8463053a 0x2b6008829f0132)))) (q (q (q (w 0x18aa057c6eb0d21 0x1c0bc830b08da 0xa5a059c67110f6 0x1c11e823f02fa) (w 0x1df400440b58506 0x53411b8291058a 0x11b4000824d016a 0x1c33880b30c56)) (q (w 0x19c43158471015a 0x2ba004c6a30166 0x2404e80810a36 0x153c0008901011e) (w 0x1df410982168013 0xa0c2ef823d0056 0x11c405681e90a52 0x204338862b08da))) (q (q (w 0x43c7802709be 0x2b635180070012 0x2b2057c2570c9d 0x1e3c04780af033a) (w 0x2617980010012 0x70a056c8890d25 0x6a057c007060a 0x604469401b8b32)) (q (w 0xb4c178858f03e6 0xa442528097023a 0x7407d85990afa 0x7401b80070012) (w 0x93412d80af0036 0xb0a00dc0090002 0x4940e180378f72 0x5e2057c0070856)))))))) (q (q (q (q (q (q (q (w 0x242c380811d0f72 0xe74034802d02fe 0x2bc10a85990846 0x964024402d800e) (w 0x93400d80af005a 0x6e004854f0002 0x4dc10680370631 0x49400f80a90116)) (q (w 0x6c3c780270856 0x242cc8001049a 0x2004c057000e 0x1a4a000c0090daa) (w 0x1bc0034009813a 0x7e14884488037 0x29a000c0010ab9 0xde003802d8562))) (q (q (w 0x274003802d0001 0xb6349854f0126 0x4da024c153046d 0x1664195831305da) (w 0xac4047802d024a 0x1c000892304da 0xd2c2e0402d80ae 0x1f3400082790042)) (q (w 0x1bea010c07508be 0x4342bf80210096 0x1a8c22f884302ee 0x1384349816f0d12) (w 0x13401684d30126 0x1d400082f31246 0x247c039404b800e 0x12c003826d0562)))) (q (q (q (w 0x1ac355404b8002 0x11a423385fd0f96 0x9e40258099119a 0x4491869305e6) (w 0x1d4016804d09a6 0x143c444404b800e 0x100c34483370112 0x115c1f9800104f2)) (q (w 0x23c025808500d3 0x4491869305e6 0x15c003802d009a 0x1b6401884968097) (w 0x1aac42183d90afe 0x413c86a30fde 0x1a4c344803180ea 0x449182f3004e))) (q (q (w 0x1b32026c007005a 0x143c085820b05d2 0x8f4371804880df 0x69c0fe802b0a52) (w 0x3c037857d0bfa 0x49413682b104f2 0x194412b868909aa 0x9c355884f0db2)) (q (w 0x12c026869308d2 0xbcc0008923005a 0x17f2007c075000e 0x3c46687cb00d6) (w 0x1b6426a827908d2 0x248c17986930d56 0x1d40258001005a 0x21c400a400f800e))))) (q (q (q (q (w 0x15fc2bd889f01aa 0x1a4c35586d9001e 0x135449182f304f2 0x1c0258001005a) (w 0x1a4349400f80ea 0x23c013800f010a 0xb4000892305e6 0x2007c057000e)) (q (w 0x1c00082bb0052 0xaec28a8346802b 0xc52013c1a10a92 0x13dc11f84f50036) (w 0x1bdc1778231020a 0x6e146815d0516 0x9c0008025002a 0x560038001004a))) (q (q (w 0x7c00d402d8126 0x9a00dc001004a 0x6e00d8007004a 0x26a00fc25b0505) (w 0x941428067047a 0x22024c007004f 0x204016404b811e 0x204004404d801e)) (q (w 0x262a7808f009a 0x9e00380271275 0x1aa4153811904a5 0x2026c6790d02) (w 0x22013c00f004e 0x12c01340678122 0x15c03380090a9e 0xb7423a80608013)))) (q (q (q (w 0xfcc22b800104f2 0x1b6c444881b0372 0x9bc003402790aa 0x18613580068097) (w 0x1a033c151000d 0x8d40034069829e 0x1be158800680d7 0x1a045c2b9000d)) (q (w 0x1d40a440918472 0x1ee03d80068137 0x1a04ec6e9000d 0x1e4400340a78e16) (w 0x2be15d80068153 0x1a059c075113d 0x52c00340b584e6 0x2e603a85fc816f))) (q (q (w 0x1a050c0a1000d 0x23c400340bb873a 0x1460288006817b 0x1a02ec05d000d) (w 0x27c00340bf900e 0x3060fc8006813f 0x1a061c1f5000d 0x7440034097812e)) (q (w 0xfe03a803e818f 0x1a03ac3d3000d 0xfc0d44007869a 0x23c12a82db0b1e) (w 0x1a0422f810d0f9a 0x20400786930d46 0x6640458086807f 0x4e281801300e6)))))) (q (q (q (q (q (w 0x12e02580671105 0x1e9c0388069027d 0xa2445f81e70096 0x2bc015803b0322) (w 0x4841f783a3077e 0x7c13284a3093e 0x3412d80010856 0x2401f86b5001e)) (q (w 0x2144278062801b 0x92c2bf81b90db6 0x23c34082db04aa 0x243498457001e) (w 0x204056800d0102 0x152004c057001a 0xa401280af02ba 0xa2c03d80dc801b))) (q (q (w 0x9405780ab0056 0x2402480b70052 0xcfc398400f8002 0x1c0b2876500da) (w 0x27c05580a10182 0x1aaa014c06f00c2 0x61a007c011001e 0x45c00e80970c4a)) (q (w 0xcbc0b6811f06a6 0x1c3ff833f06fe 0x85404f80ab0182 0x2dc004806f00c2) (w 0xba42c8401d8002 0x2ec4a3403b88ee 0x211c35187d90846 0x138416d83590496)))) (q (q (q (w 0x4405b86810022 0x3c281801d0002 0x74454400f8022 0x44281800f0012) (w 0x284060400f8d56 0x1f1c3ad8002807f 0xb6c17486810052 0x5bc00082050df6)) (q (w 0x143c2a780110a06 0x145400e4003801e 0x91408b400f8156 0x23040948283014e) (w 0x1bc004801904d2 0x405080ab013e 0x31c211803c8033 0xfc003800f0032))) (q (q (w 0x1bc030809f0156 0x1b22003c0030002 0x1a0423a86db0926 0x15ec22c845b0afa) (w 0x1c0018001001a 0xc003893a8007 0xdfc20c832e8007 0xfc05e80c7081a)) (q (w 0x4160809f0156 0x29435440078006 0xe00180070d56 0x1fbc06280210afd) (w 0x83c48a40078d46 0x25200cc06f00ce 0xc405985b3002e 0x15fc286884f0b8a))))) (q (q (q (q (w 0x1fbc00380c51006 0x18fc48080730d46 0x5bc0048279006e 0x1384001869305e6) (w 0x1e00085030032 0x100c0dc839f0111 0x115c00082790afe 0xbcc003801787e6)) (q (w 0x2fa003c0030d26 0x15400cc2eb033e 0x1c444801d8002 0xca003c0030d26) (w 0x85402981230efa 0x234c2554021813a 0x15f405c81ad0d52 0x9e42bd846908ce))) (q (q (w 0x1a4c00380110002 0x15ea003c2f30006 0x6a00bc457002e 0x400380030092) (w 0xcd442a88328037 0x206c2bd81b9002e 0x6c349802988ae 0x6e27080030a9e)) (q (w 0x44c3558551092d 0xb6c35187ef0b1e 0x18fc00080130d02 0x1d403840138012) (w 0x154351819f04b6 0x4009857b08be 0x1c00d80030d26 0x141bd80f28027)))) (q (q (q (w 0x90430785dd0dea 0xe7c01185ad004e 0xcd402f8059054e 0x206400b881b0af6) (w 0x1a4c009845707e6 0x2400082790c7e 0x132002c4e10006 0x15f404c869308ce)) (q (w 0x1400880070006 0x3cc18e802e8007 0x8c2d6860f0bba 0xa9c40c857b073e) (w 0x5c2bf84030552 0xfcc22b800104f2 0xac0cc80fc800b 0x1dfa003c0c70186))) (q (q (w 0x1c3c581a100a2 0x103c209807b0efa 0x1e403b40138002 0x108c3514017809e) (w 0x401b84550026 0x140c00b807e8027 0xbcc01b80130af6 0x2d2009c0030002)) (q (w 0xa443b28101097e 0x42bd857f0a06 0x3400985410006 0x1ac080400d8002) (w 0x1c09f81a10ffe 0x1df406587fb081e 0xc00684230176 0x1a4a003c0130002))))))) (q (q (q (q (w 0x13840038005800a 0xb2006c001006e 0x2c2006c00d000e 0x9400680730116) (w 0x1c27080050002 0x124c0218064800b 0x44c05188510dfe 0x1a04004863f0d46)) (q (w 0x7c06f8070800f 0x22c0cc808700aa 0x5ac003807304b6 0x240008003003a) (w 0x86404d8174800f 0x8140af80390b62 0x179430486510d56 0x11d41a585c10b5e))) (q (q (w 0xc004863f0076 0x1d72001c005000e 0x4435488d3008a 0x102002c0030cf2) (w 0xe02b80050006 0x6403780610041 0x9a414140058b32 0x4a400580a71196)) (q (w 0x17403788c1006a 0x2405580c1017a 0x2a4050809f00b6 0x3c00084cd00c2) (w 0x1e00186b51142 0x2ba005c4250355 0x68403a81010fca 0x1ad400080b70016)))) (q (q (q (w 0x1c00184cd1142 0xda003c0071276 0x1ad400282f300fe 0x15c00080031142) (w 0x15c0038092800b 0x3ac04680908017 0x16640238097022e 0x133435a80090016)) (q (w 0x2284030800100de 0x52002c0050006 0x1400186b500fa 0x15c00387ef0132) (w 0x13840148048800b 0x222404140018002 0x2400280010022 0x1a4c11d84cd0d6a))) (w 0x18057000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u51 := (R (R (R Z4147 u50 50) u114 114) u115 115)
  have u60 := (R (R (R Z4150 u50 50) u114 114) u124 124)
  have u63 := (R (R (R Z4152 u50 50) u114 114) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2433570 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1181,Z2124,Z3632⟩,⟨Z474,(R (R Z1452 u61 61) u157 157),(R u107 Z2413 107),(R (R Z4095 u50 50) u114 114)⟩,⟨(R u71 Z726 71),Z1621,(R (R Z2752 u113 113) u125 125),(R u71 Z726 71)⟩,⟨Z999,Z1886,(R (R (R Z3184 u58 58) u64 64) u190 190),Z999⟩⟩,⟨⟨(R u6 Z262 6),(R u57 (R u27 Z1229 27) 57),(R u107 (R Z2218 u105 105) 107),Z3757⟩,⟨Z574,Z1492,(R Z2483 u110 110),Z4138⟩,⟨Z778,(R u1 Z1653 1),(R Z2800 u114 114),Z778⟩,⟨Z1048,(R u6 Z1925 6),(R (R Z3315 u124 124) u127 127),Z1048⟩⟩,⟨⟨(R u1 Z373 1),(R u27 Z1333 27),(R (R Z2297 u61 61) u173 173),Z4028⟩,⟨(R Z627 u69 69),Z1517,(R (R (R u51 Z2619 51) u59 59) u179 179),(R Z627 u69 69)⟩,⟨Z845,Z1730,(R u63 (R u51 Z2823 51) 63),Z845⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z3382,(R u70 Z1093 70)⟩⟩,⟨⟨Z437,(R u60 Z1390 60),Z2342,(R (R Z4056 u50 50) u114 114)⟩,⟨(R u70 Z670 70),(R u63 (R u27 Z1547 27) 63),Z2700,(R u70 Z670 70)⟩,⟨(R u51 Z911 51),Z1828,Z2897,(R u51 Z911 51)⟩,⟨(R u7 Z1130 7),Z2043,Z3470,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,(R (R Z2142 u58 58) u170 170),Z3651⟩,⟨(R u107 Z504 107),(R (R Z1476 u89 89) u125 125),(R Z2432 u127 127),(R (R Z4106 u50 50) u114 114)⟩,⟨(R u71 Z732 71),Z1627,Z2761,(R u71 Z732 71)⟩,⟨Z1003,Z1895,(R (R (R Z3209 u110 110) u122 122) u125 125),Z1003⟩⟩,⟨⟨(R u70 Z279 70),Z1275,(R u107 Z2254 107),Z3817⟩,⟨Z578,Z1497,(R Z2487 u110 110),(R (R Z4148 u50 50) u114 114)⟩,⟨(R Z787 u72 72),(R u65 Z1670 65),Z2806,(R Z787 u72 72)⟩,⟨(R u6 Z1060 6),(R u70 Z1944 70),Z3320,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z383 1),(R (R (R u27 Z1347 27) u59 59) u155 155),Z2317,Z4036⟩,⟨(R u6 Z635 6),Z1522,(R u51 Z2653 51),(R u6 Z635 6)⟩,⟨(R (R Z870 u2 2) u50 50),(R (R Z1745 u66 66) u114 114),(R (R Z2853 u115 115) u127 127),(R (R Z870 u2 2) u50 50)⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),Z3388,(R u70 Z1102 70)⟩⟩,⟨⟨Z448,(R u60 Z1395 60),Z2348,Z4078⟩,⟨(R u7 Z691 7),(R u63 (R u27 Z1553 27) 63),Z2713,(R u7 Z691 7)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1842,Z2907,(R (R (R Z948 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1146 71),Z2051,Z3491,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨Z161,Z1202,(R (R Z2165 u105 105) u110 110),Z3689⟩,⟨Z528,Z1481,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4115⟩,⟨Z755,Z1635,(R Z2776 u50 50),Z755⟩,⟨Z1032,Z1905,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z1032⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1294 u58 58) u154 154),Z2262,Z3868⟩,⟨(R Z602 u5 5),Z1508,(R u57 Z2505 57),Z4163⟩,⟨(R u1 Z798 1),Z1693,(R u51 Z2812 51),(R u1 Z798 1)⟩,⟨(R u6 Z1069 6),Z1958,Z3351,(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 (R u27 Z1379 27) 60),(R (R Z2328 u105 105) u125 125),(R (R Z4041 u50 50) u114 114)⟩,⟨(R u6 Z647 6),Z1528,(R u51 Z2657 51),(R u6 Z647 6)⟩,⟨Z882,(R (R Z1768 u3 3) u43 43),Z2862,Z882⟩,⟨(R u7 Z1116 7),Z2011,Z3415,(R u7 Z1116 7)⟩⟩,⟨⟨Z454,Z1418,(R u63 Z2390 63),(R (R Z4083 u50 50) u114 114)⟩,⟨(R u7 Z700 7),(R (R Z1586 u91 91) u127 127),(R (R Z2726 u61 61) u181 181),(R u7 Z700 7)⟩,⟨(R Z972 u148 148),Z1849,Z2911,(R Z972 u148 148)⟩,⟨(R u71 Z1155 71),(R Z2061 u72 72),Z3521,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z187,(R u57 (R u27 Z1220 27) 57),(R u123 (R u107 Z2204 107) 123),Z3742⟩,⟨Z555,Z1487,Z2467,Z4121⟩,⟨(R Z763 u8 8),Z1639,Z2787,(R Z763 u8 8)⟩,⟨Z1039,(R u6 Z1920 6),Z3310,Z1039⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1318 u89 89) u122 122),Z2276,Z4020⟩,⟨Z616,Z1512,(R u51 Z2610 51),Z616⟩,⟨(R u65 Z821 65),(R (R Z1716 u2 2) u50 50),(R u63 (R u51 Z2817 51) 63),(R u65 Z821 65)⟩,⟨(R u6 Z1077 6),(R u7 Z1974 7),Z3375,(R u6 Z1077 6)⟩⟩,⟨⟨Z425,(R u60 (R u27 Z1385 27) 60),Z2337,Z4050⟩,⟨(R u6 Z653 6),(R u27 Z1540 27),Z2692,(R u6 Z653 6)⟩,⟨(R u27 Z900 27),(R (R Z1795 u67 67) u115 115),(R (R Z2885 u64 64) u184 184),(R u27 Z900 27)⟩,⟨(R u7 Z1124 7),Z2028,Z3443,(R u7 Z1124 7)⟩⟩,⟨⟨Z463,Z1428,(R Z2404 u43 43),Z4090⟩,⟨(R u71 Z714 71),(R (R Z1609 u64 64) u160 160),(R (R Z2747 u113 113) u125 125),(R u71 Z714 71)⟩,⟨Z978,(R Z1874 u5 5),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z978⟩,⟨Z1168,(R u57 Z2081 57),Z3550,Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1184 u8 8),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3641⟩,⟨(R u27 Z477 27),(R (R Z1453 u61 61) u157 157),(R u107 Z2415 107),Z4097⟩,⟨(R u71 Z727 71),Z1622,Z2753,(R u71 Z727 71)⟩,⟨Z1000,Z1889,(R (R (R Z3205 u110 110) u122 122) u125 125),Z1000⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 (R u27 Z1231 27) 57),(R u107 Z2250 107),Z3810⟩,⟨Z575,Z1493,(R Z2484 u110 110),(R (R Z4140 u50 50) u114 114)⟩,⟨Z781,(R u1 Z1655 1),(R Z2801 u114 114),Z781⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),Z3317,(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z376 1),(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R Z2299 u61 61) u173 173),Z4032⟩,⟨(R Z628 u69 69),Z1518,(R (R (R u51 Z2620 51) u59 59) u179 179),(R Z628 u69 69)⟩,⟨Z847,(R (R Z1742 u66 66) u114 114),(R u63 (R u51 Z2824 51) 63),Z847⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z3384,(R u70 Z1095 70)⟩⟩,⟨⟨Z440,(R u60 Z1391 60),Z2343,Z4058⟩,⟨(R u70 Z673 70),(R u63 Z1549 63),Z2703,(R u70 Z673 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z1835,Z2899,(R u51 (R u27 Z913 27) 51)⟩,⟨(R u71 Z1139 71),Z2045,Z3472,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1194,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3661⟩,⟨(R u107 Z507 107),(R (R Z1477 u89 89) u125 125),Z2435,Z4108⟩,⟨Z739,Z1628,Z2762,Z739⟩,⟨Z1004,(R Z1900 u69 69),(R u63 Z3231 63),Z1004⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1291 u58 58) u154 154),(R u107 Z2256 107),Z3823⟩,⟨Z579,Z1499,(R u57 (R u51 Z2499 51) 57),(R (R Z4149 u50 50) u114 114)⟩,⟨(R Z790 u72 72),(R u65 Z1673 65),(R u51 Z2807 51),(R Z790 u72 72)⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),Z3321,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z386 1),(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2323 u105 105) u110 110) u125 125),Z4037⟩,⟨(R u6 Z638 6),Z1523,(R u51 Z2654 51),(R u6 Z638 6)⟩,⟨Z872,Z1746,(R (R Z2854 u115 115) u127 127),Z872⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),Z3390,(R u70 Z1103 70)⟩⟩,⟨⟨Z450,Z1412,Z2351,Z4079⟩,⟨(R u7 Z694 7),Z1562,(R (R Z2721 u61 61) u181 181),(R u7 Z694 7)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1846,Z2908,(R (R (R Z949 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1150 71),Z2054,Z3495,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1204,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3696⟩,⟨(R (R Z550 u44 44) u140 140),Z1482,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4116 u50 50) u114 114)⟩,⟨Z758,Z1636,Z2781,Z758⟩,⟨Z1034,(R u6 Z1914 6),Z3304,Z1034⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1295 u58 58) u154 154),Z2264,Z4015⟩,⟨Z609,Z1509,(R u57 Z2506 57),Z609⟩,⟨(R u1 Z802 1),Z1695,(R u51 Z2813 51),(R u1 Z802 1)⟩,⟨(R u6 Z1071 6),(R u7 Z1967 7),Z3353,(R u6 Z1071 6)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u27 Z1380 27),Z2330,Z4044⟩,⟨(R u6 Z648 6),Z1534,(R u60 Z2664 60),(R u6 Z648 6)⟩,⟨(R (R Z894 u66 66) u114 114),(R u107 Z1774 107),(R (R Z2880 u64 64) u184 184),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1118 7),Z2019,Z3417,(R u7 Z1118 7)⟩⟩,⟨⟨Z457,(R (R Z1423 u91 91) u124 124),(R u63 Z2392 63),Z4085⟩,⟨(R u7 Z701 7),Z1587,Z2729,(R u7 Z701 7)⟩,⟨(R Z973 u148 148),Z1850,(R u57 Z2926 57),(R Z973 u148 148)⟩,⟨(R u71 Z1156 71),(R u57 Z2070 57),Z3524,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1223 57),(R u123 (R u107 Z2206 107) 123),Z3746⟩,⟨Z558,Z1488,Z2470,Z4132⟩,⟨Z771,(R u1 Z1644 1),Z2788,Z771⟩,⟨Z1041,(R u6 Z1921 6),(R (R Z3311 u124 124) u127 127),Z1041⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1319 u89 89) u122 122),Z2278,Z4021⟩,⟨Z619,Z1513,(R (R (R u51 Z2615 51) u59 59) u179 179),Z619⟩,⟨(R u65 Z824 65),Z1720,(R u51 Z2819 51),(R u65 Z824 65)⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),Z3376,(R u70 Z1086 70)⟩⟩,⟨⟨Z431,Z1387,Z2339,Z4051⟩,⟨(R u70 Z661 70),(R u63 (R u27 Z1541 27) 63),(R (R (R Z2694 u114 114) u115 115) u124 124),(R u70 Z661 70)⟩,⟨(R u51 Z902 51),Z1799,Z2890,(R u51 Z902 51)⟩,⟨(R u7 Z1126 7),(R Z2033 u8 8),Z3445,(R u7 Z1126 7)⟩⟩,⟨⟨Z466,(R Z1449 u157 157),(R u107 Z2409 107),Z4091⟩,⟨(R u71 Z720 71),(R (R Z1610 u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R u71 Z720 71)⟩,⟨Z990,(R Z1875 u5 5),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z990⟩,⟨Z1172,(R u57 Z2083 57),Z3598,Z1172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1187 u8 8),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3644⟩,⟨(R u27 Z480 27),(R (R Z1454 u61 61) u157 157),(R u107 Z2419 107),Z4098⟩,⟨(R u71 Z729 71),Z1623,Z2755,(R u71 Z729 71)⟩,⟨Z1001,Z1890,(R (R (R Z3207 u110 110) u122 122) u125 125),Z1001⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1235 57),(R u107 Z2251 107),Z3811⟩,⟨Z576,Z1494,(R Z2485 u110 110),Z4142⟩,⟨Z784,(R u1 Z1656 1),(R Z2802 u114 114),Z784⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),Z3318,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z377 1),(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R Z2300 u61 61) u173 173),Z4034⟩,⟨(R Z631 u69 69),Z1519,Z2647,(R Z631 u69 69)⟩,⟨Z856,(R (R Z1743 u66 66) u114 114),Z2835,Z856⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z3385,(R u70 Z1099 70)⟩⟩,⟨⟨(R Z442 u2 2),(R u60 Z1393 60),Z2345,Z4059⟩,⟨(R u70 Z676 70),(R u63 Z1550 63),Z2706,(R u70 Z676 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z1837,Z2903,(R u51 (R u27 Z916 27) 51)⟩,⟨(R u71 Z1142 71),Z2048,Z3488,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1198,Z2158,Z3663⟩,⟨(R (R Z521 u67 67) u91 91),(R (R Z1479 u89 89) u125 125),Z2439,Z4109⟩,⟨Z746,Z1629,Z2767,Z746⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z1025 u5 5)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1292 u58 58) u154 154),(R u107 Z2258 107),Z3854⟩,⟨Z580,Z1500,(R u57 (R u51 Z2502 51) 57),(R (R Z4151 u50 50) u114 114)⟩,⟨Z792,(R u65 Z1679 65),(R u63 Z2808 63),Z792⟩,⟨(R u6 Z1065 6),(R u70 Z1950 70),Z3323,(R u6 Z1065 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1375,(R (R (R Z2325 u105 105) u110 110) u125 125),Z4039⟩,⟨(R u6 Z641 6),Z1525,(R u60 (R u51 Z2655 51) 60),(R u6 Z641 6)⟩,⟨Z873,(R u51 Z1749 51),(R (R Z2857 u115 115) u127 127),Z873⟩,⟨Z1105,(R u71 Z2004 71),Z3412,Z1105⟩⟩,⟨⟨Z451,Z1413,Z2382,Z4081⟩,⟨(R u7 Z695 7),Z1563,(R (R Z2722 u61 61) u181 181),(R u7 Z695 7)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1847,Z2909,(R (R (R Z950 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1152 71),(R Z2059 u72 72),Z3517,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1207,(R (R Z2167 u105 105) u122 122),Z3699⟩,⟨(R (R Z553 u44 44) u140 140),Z1485,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4118⟩,⟨(R Z760 u8 8),Z1637,Z2782,(R Z760 u8 8)⟩,⟨Z1035,(R u6 Z1915 6),Z3305,Z1035⟩⟩,⟨⟨(R u71 Z311 71),Z1312,Z2267,Z4018⟩,⟨Z610,Z1510,(R u51 Z2598 51),Z610⟩,⟨(R u1 Z804 1),Z1698,(R u63 Z2814 63),(R u1 Z804 1)⟩,⟨(R u6 Z1073 6),(R u7 Z1968 7),Z3372,(R u6 Z1073 6)⟩⟩,⟨⟨Z421,(R u60 (R u27 Z1382 27) 60),Z2332,Z4046⟩,⟨(R u6 Z650 6),(R u27 Z1535 27),(R u60 Z2665 60),(R u6 Z650 6)⟩,⟨(R (R Z896 u66 66) u114 114),(R u107 Z1777 107),(R (R Z2881 u64 64) u184 184),(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1120 7),Z2022,Z3422,(R u7 Z1120 7)⟩⟩,⟨⟨Z459,(R (R Z1424 u91 91) u124 124),(R u63 Z2396 63),Z4086⟩,⟨(R u7 Z704 7),Z1595,Z2736,(R u7 Z704 7)⟩,⟨(R Z975 u148 148),Z1851,(R u57 Z2927 57),(R Z975 u148 148)⟩,⟨Z1158,(R u57 Z2072 57),Z3545,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1225 57),(R u123 (R u107 Z2213 107) 123),Z3752⟩,⟨Z560,Z1490,Z2471,(R (R Z4133 u50 50) u114 114)⟩,⟨Z775,(R u1 Z1647 1),Z2793,Z775⟩,⟨Z1043,(R u6 Z1923 6),(R (R Z3312 u124 124) u127 127),Z1043⟩⟩,⟨⟨Z368,(R (R Z1320 u89 89) u122 122),Z2280,Z4024⟩,⟨Z622,Z1514,(R (R (R u51 Z2616 51) u59 59) u179 179),Z622⟩,⟨(R u65 Z830 65),Z1721,(R u63 Z2820 63),(R u65 Z830 65)⟩,⟨(R u70 Z1089 70),(R u7 Z1978 7),Z3378,(R u70 Z1089 70)⟩⟩,⟨⟨Z433,(R u60 Z1388 60),Z2340,Z4054⟩,⟨(R u70 Z664 70),(R u63 Z1543 63),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u70 Z664 70)⟩,⟨(R u51 Z905 51),Z1800,Z2891,(R u51 Z905 51)⟩,⟨(R u7 Z1127 7),(R Z2034 u8 8),Z3446,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1450 u61 61) u157 157),Z2410,Z4093⟩,⟨(R u71 Z721 71),(R (R Z1613 u64 64) u160 160),(R Z2750 u125 125),(R u71 Z721 71)⟩,⟨Z995,Z1883,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z995⟩,⟨Z1176,(R Z2086 u43 43),Z3602,Z1176⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1189 u8 8),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3645⟩,⟨(R (R Z496 u3 3) u43 43),Z1462,(R u107 Z2421 107),Z4104⟩,⟨(R u71 Z730 71),Z1626,Z2757,(R u71 Z730 71)⟩,⟨Z1002,Z1892,(R (R Z3208 u110 110) u125 125),Z1002⟩⟩,⟨⟨(R u70 Z278 70),Z1269,(R u107 Z2253 107),Z3816⟩,⟨Z577,Z1496,Z2486,Z4143⟩,⟨(R Z786 u72 72),(R u1 Z1658 1),(R Z2805 u114 114),(R Z786 u72 72)⟩,⟨Z1057,(R u70 Z1941 70),Z3319,Z1057⟩⟩,⟨⟨(R u1 Z379 1),(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R Z2301 u61 61) u173 173),Z4035⟩,⟨Z633,Z1520,(R u60 (R u51 Z2652 51) 60),Z633⟩,⟨(R (R Z868 u2 2) u50 50),(R (R Z1744 u66 66) u114 114),Z2836,(R (R Z868 u2 2) u50 50)⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z3386,(R u70 Z1100 70)⟩⟩,⟨⟨(R Z443 u2 2),(R u60 Z1394 60),Z2346,Z4077⟩,⟨(R Z682 u110 110),(R u63 (R u27 Z1552 27) 63),Z2707,(R Z682 u110 110)⟩,⟨Z925,Z1839,Z2906,Z925⟩,⟨(R u71 Z1144 71),Z2049,Z3489,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1200,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3670⟩,⟨Z527,(R (R Z1480 u89 89) u125 125),Z2444,Z4114⟩,⟨Z752,Z1634,Z2768,Z752⟩,⟨(R Z1027 u5 5),(R Z1902 u69 69),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1293 u58 58) u154 154),Z2260,Z3866⟩,⟨(R Z601 u5 5),Z1502,(R u57 (R u51 Z2503 51) 57),Z4158⟩,⟨(R u1 Z795 1),(R (R Z1687 u105 105) u113 113),(R u63 (R u51 Z2811 51) 63),(R u1 Z795 1)⟩,⟨(R u6 Z1067 6),(R Z1952 u110 110),Z3328,(R u6 Z1067 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u27 Z1376 27),(R (R (R Z2327 u105 105) u110 110) u125 125),Z4040⟩,⟨(R u6 Z642 6),Z1526,(R u60 (R u51 Z2656 51) 60),(R u6 Z642 6)⟩,⟨Z876,(R u51 Z1752 51),Z2859,Z876⟩,⟨Z1110,Z2005,Z3413,Z1110⟩⟩,⟨⟨Z453,Z1415,(R u63 Z2385 63),Z4082⟩,⟨(R u7 Z697 7),(R (R Z1585 u91 91) u127 127),(R (R Z2724 u61 61) u181 181),(R u7 Z697 7)⟩,⟨Z951,Z1848,Z2910,Z951⟩,⟨(R u71 Z1153 71),(R Z2060 u72 72),Z3519,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1212 u72 72),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3703⟩,⟨Z554,Z1486,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4119⟩,⟨(R Z761 u8 8),Z1638,Z2783,(R Z761 u8 8)⟩,⟨Z1037,(R u6 Z1918 6),Z3306,Z1037⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1317 u89 89) u122 122),(R Z2275 u124 124),Z4019⟩,⟨Z613,Z1511,(R u51 Z2607 51),Z613⟩,⟨(R u1 Z811 1),Z1704,(R u63 Z2815 63),(R u1 Z811 1)⟩,⟨(R u6 Z1076 6),(R u7 Z1973 7),Z3373,(R u6 Z1076 6)⟩⟩,⟨⟨Z424,(R u60 (R u27 Z1384 27) 60),Z2335,Z4049⟩,⟨(R u6 Z651 6),(R u63 Z1538 63),(R u60 Z2667 60),(R u6 Z651 6)⟩,⟨Z898,(R u107 Z1783 107),(R (R Z2884 u64 64) u184 184),Z898⟩,⟨(R u7 Z1122 7),Z2025,Z3425,(R u7 Z1122 7)⟩⟩,⟨⟨Z460,(R (R Z1426 u91 91) u124 124),(R u63 Z2398 63),Z4088⟩,⟨(R u7 Z706 7),Z1601,Z2742,(R u7 Z706 7)⟩,⟨(R Z976 u148 148),Z1852,(R u57 Z2928 57),(R Z976 u148 148)⟩,⟨Z1163,(R u57 Z2074 57),Z3546,Z1163⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1226 57),(R u123 (R u107 Z2216 107) 123),Z3756⟩,⟨Z564,Z1491,(R Z2482 u110 110),Z4136⟩,⟨Z777,(R u1 Z1650 1),Z2794,Z777⟩,⟨Z1045,(R u6 Z1924 6),(R (R Z3313 u124 124) u127 127),Z1045⟩⟩,⟨⟨(R u1 Z370 1),(R Z1321 u122 122),Z2283,(R (R Z4025 u50 50) u114 114)⟩,⟨Z625,Z1516,(R (R (R u51 Z2618 51) u59 59) u179 179),Z625⟩,⟨(R (R Z840 u89 89) u113 113),Z1724,(R u63 Z2821 63),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z3380,(R u70 Z1091 70)⟩⟩,⟨⟨Z434,Z1389,Z2341,Z4055⟩,⟨(R u70 Z667 70),(R u63 Z1544 63),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u70 Z667 70)⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R Z1824 u44 44) u164 164),Z2896,(R u51 (R u27 Z907 27) 51)⟩,⟨(R u7 Z1129 7),Z2038,Z3469,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1451 u61 61) u157 157),Z2412,Z4094⟩,⟨(R u71 Z723 71),Z1620,(R (R Z2751 u113 113) u125 125),(R u71 Z723 71)⟩,⟨Z998,Z1884,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z998⟩,⟨Z1178,Z2117,Z3613,Z1178⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
