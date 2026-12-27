import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 127008023044291) (lf 132506789404873)) (node (node (lf 954848893111279762) (lf 3408249) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080961229026328744) (lf 6375989319) (lf 132507192058031)) (node (node (lf 10805813403) (lf 1490998) (lf 10805813403) (lf 10805813403)) (lf 34638710399019) (lf 52232641372183) (lf 16980484285)) (node (node (lf 29140078370853) (lf 138554169589866) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779568176) (lf 53332690001999) (lf 3178785))) (node (node (node (lf 630813) (lf 3490135) (lf 630813) (lf 630813)) (lf 11879686315) (lf 128106595131529) (lf 13355938164705535475786)) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834789) (lf 53331750412361) (lf 132507192107217)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 12765570287955625001034) (lf 1157563658807279808)) (node (lf 56628003282983) (lf 1597507) (lf 53332555735073) (lf 3457325))) (node (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 129206509478091) (lf 7584194605)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 132506252353737) (lf 811091)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 68725718605901) (lf 3178761)) (node (lf 819750800968704162) (lf 5704851525) (lf 1153045214430625952) (lf 3359035))) (node (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 14027432139) (lf 1135039063399170220)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 51132995624981) (lf 2072811)) (node (node (lf 1008894837821505688) (lf 131956025983066) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638576148511) (lf 139103053766869) (lf 3178773)) (node (lf 128104984289445) (lf 56630151028807) (lf 195719646969892) (lf 3490115)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 1035945575865442498) (lf 128108608430249)) (node (node (lf 47830433718291) (lf 3506553) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 14027448519) (lf 1080995317913796782)) (node (node (lf 14832378013) (lf 123157785346106) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 141304224751857)) (node (node (lf 10773132750418941878306) (lf 1966192) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691421857) (lf 123710025195735) (lf 3309861))) (node (node (node (lf 1679517) (lf 3490139) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 1044945627757707400) (lf 1071986469458493610)) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (lf 31339638464533) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 68723839311917) (lf 14967087323) (lf 3195139)) (node (lf 10846928735012546469922) (lf 5570617411) (lf 1585320401323032608) (lf 3309873))) (node (node (node (lf 3422773267) (lf 3359079) (lf 3422773267) (lf 3422773267)) (lf 12819243183) (lf 981897982156300482) (lf 8389500973)) (node (node (lf 720660063086346376) (lf 116559507521576) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947542) (lf 1080987069898653896) (lf 2039929)) (node (node (lf 53330676293661) (lf 138552693194836) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 53332555767837) (lf 3195149)) (node (lf 26940786663461) (lf 117111478853827) (lf 811043) (lf 3162431))) (node (node (node (lf 10182836931263069331474) (lf 3441009) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62126769446953) (lf 14027432133) (lf 62129856929839)) (node (node (lf 981886983952629915) (lf 131953475846196) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136297) (lf 1531274456545771540) (lf 1925307)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 123709890928797) (lf 3211543)) (node (lf 1044928033423917192) (lf 56630687948871) (lf 1612349146651181126) (lf 3342661)))) (node (node (node (node (lf 145138219417609) (lf 3391829) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 1477224663142154308) (lf 136904835670185)) (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 14966972619) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 14430027926) (lf 141304224686273)) (node (lf 99517413531813) (lf 141300197728433) (lf 123710025162911) (lf 3424553))) (node (node (node (lf 148439304618014) (lf 3375457) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 50033081278531) (lf 62129722712109)) (node (node (lf 963857191877664914) (lf 119856968712216) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464594523139899412) (lf 114912858317001) (lf 132507057660081)) (node (node (lf 12819095707) (lf 128656283091016) (lf 12819095707) (lf 12819095707)) (lf 95507501207548606221221916) (lf 1810525) (lf 3326211)) (node (lf 127004935774371) (lf 13624729795) (lf 141302345474257) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 1679437) (lf 139104127639757)) (node (node (lf 87971199090824) (lf 128654135607336) (lf 87971199090824) (lf 87971199090824)) (lf 12752183446) (lf 5704933395) (lf 25233924152)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 68725718556701) (lf 3326221)) (node (lf 10920688686960707141640) (lf 112163609419970) (lf 7181459523) (lf 3375425))) (node (node (node (lf 117108257235091) (lf 3539313) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 15906480325) (lf 61030076833839)) (node (node (lf 6241361947) (lf 105565330604086) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 14765695172) (lf 208915598770268)) (node (node (lf 6644129827) (lf 138553498501216) (lf 6644129827) (lf 6644129827)) (lf 106115691372703) (lf 139103053717661) (lf 3424537)) (node (lf 58827831877675) (lf 113812943986883) (lf 131407277777063) (lf 3293511)))) (node (node (node (node (lf 11275534473) (lf 3359063) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 114912455614661) (lf 1117020816129196200)) (node (node (lf 10256777044239291965458) (lf 3473789) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1482805) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 52233044189267) (lf 141303956119745)) (node (lf 98967590600869) (lf 1153027620231151776) (lf 1008928926440472734) (lf 3162411))) (node (node (node (lf 13825851550) (lf 3490145) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 10330428900450345598996) (lf 131951596797976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12617949332) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 1318945) (lf 1638472) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 53332555816989) (lf 3482023)) (node (lf 100617059360931) (lf 46734412128323) (lf 1013431976714698912) (lf 3408183))) (node (node (node (lf 29138736029715) (lf 3162479) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 7315529805) (lf 1135039063399416012)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 6107586627) (lf 17181909224)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244527) (lf 123709890977997) (lf 3260687)) (node (lf 97318121824421) (lf 1630279) (lf 6644342821) (lf 3522881))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 5436465223) (lf 132507192090855)) (node (node (lf 4093878293) (lf 128655075131446) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 120960574849172) (lf 1711436585126035516)) (node (node (lf 93469629776035) (lf 138553901154406) (lf 93469629776035) (lf 93469629776035)) (lf 864796144299327646) (lf 1826911) (lf 3162395)) (node (lf 10994736874783114616866) (lf 127007486189767) (lf 1071984270166769830) (lf 3424585))))) (node (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 954862087519248530) (lf 3424633) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564880044) (lf 7449731143) (lf 131407411994831)) (node (node (lf 10537361557) (lf 105565599039546) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 1540282755446358086) (lf 16980353213)) (node (node (lf 3020234789) (lf 1917034) (lf 3020234789) (lf 3020234789)) (lf 11806208975238779568160) (lf 53332690001951) (lf 3277089))) (node (node (node (lf 630829) (lf 3539287) (lf 630829) (lf 630829)) (lf 11611234469) (lf 1044949476249747652) (lf 13355938164705535475754)) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 62128917192783) (lf 132507192107185)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 12765570287955625000986) (lf 1157561459784024256)) (node (lf 56628540153895) (lf 4765294659) (lf 1585320401457348688) (lf 3178801))) (node (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 102265856147496) (lf 84122774184073) (lf 84122774184073)) (lf 31339772698647) (lf 1008921229322191048) (lf 811059)) (node (node (lf 53330676293663) (lf 128657088397396) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 68725718605853) (lf 3211529)) (node (lf 1035923583082487970) (lf 5704884293) (lf 843875) (lf 3391803))) (node (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 13758980293) (lf 1957999)) (node (node (lf 87421711769747) (lf 119858847760436) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 46734814781461) (lf 2072795)) (node (node (lf 1008911880453079196) (lf 136354072559706) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 11732417495893935570990) (lf 121510733455517) (lf 3227925)) (node (lf 792726454291169416) (lf 56630687899719) (lf 1603340847549022244) (lf 3178821)))) (node (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 1646665) (lf 136905372803273)) (node (node (lf 30238650343447) (lf 3539321) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 14966989007) (lf 1080995317913600174)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 122609976533143) (lf 141304224751841)) (node (node (lf 95119098552483) (lf 138555109113976) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 123710025195727) (lf 3211559))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608782372) (lf 12396644407632502292552) (lf 132507057856689)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 14832853195) (lf 3219847)) (node (lf 10847144907794660253730) (lf 97322144410151951708749891) (lf 141302345490653) (lf 3375413))) (node (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 87971199107220) (lf 117659019165736) (lf 87971199107220) (lf 87971199107220)) (lf 11437233557518980268054) (lf 5839167571) (lf 3080313)) (node (node (lf 53330676293657) (lf 1736788) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 68725987057741) (lf 3244301)) (node (lf 31339370061861) (lf 117111747289283) (lf 7181492323) (lf 3277119))) (node (node (node (lf 10182981046451145187346) (lf 3457393) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11215908654132681343016) (lf 14832771277) (lf 62129856897103)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136281) (lf 1531270608053633044) (lf 1794235)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 139103322218701) (lf 3227927)) (node (lf 1044931881915957384) (lf 12027664488512367419458) (lf 1612349146651181094) (lf 3162439)))) (node (node (node (node (lf 145140366901257) (lf 3424597) (lf 145140366901257) (lf 145140366901257)) (lf 7315234859) (lf 1477220814650114056) (lf 1117024664621465800)) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 16040714443) (lf 62129856946257)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 122060220711062) (lf 141304224555201)) (node (lf 94569275629730) (lf 141300197728417) (lf 122610245099727) (lf 3457321))) (node (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 58829979639883) (lf 8389501035)) (node (node (lf 963870386419851410) (lf 123155503644696) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608667668) (lf 123709085573325) (lf 141303419314353)) (node (node (lf 12819095703) (lf 131954818023496) (lf 12819095703) (lf 12819095703)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 3350935)) (node (lf 100617059377319) (lf 111063963566275) (lf 123709890896033) (lf 3506485))) (node (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 5167996997) (lf 139104127639725)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 12282282134) (lf 6107619411) (lf 25233924152)) (node (node (lf 123705863954585) (lf 128657222615126) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 10920724715757726105608) (lf 116561655931074) (lf 7181459491) (lf 3408193))) (node (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 15906611405) (lf 13503521126143666798638)) (node (node (lf 2214830101) (lf 109963377180726) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 11208532131) (lf 1835104) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 8265136760400524181660) (lf 3473689)) (node (lf 58827831894059) (lf 118210990497987) (lf 128108608413863) (lf 3342663)))) (node (node (node (node (lf 13423018121) (lf 3408215) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 128106595147973) (lf 1117024664621220008)) (node (node (lf 87421443301523) (lf 3506557) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286643) (lf 8781650092566125297862) (lf 1657386792661942320)) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 52233044189259) (lf 141303419248833)) (node (lf 1368103) (lf 9445602264933595480224) (lf 1004422578034032798) (lf 3195179))) (node (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 12175328519692063703115) (lf 68726792478765)) (node (node (lf 10330428896601853558792) (lf 138548666662936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148048020) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 35736342749213) (lf 117661971955796) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472891) (lf 51133398294605) (lf 3514795)) (node (lf 127005338427555) (lf 5704818755) (lf 1153045214564941984) (lf 3424567))) (node (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 6241755205) (lf 1135039063399415980)) (node (node (lf 50031738740763) (lf 105565196386356) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813353) (lf 6107586579) (lf 2097401)) (node (node (lf 123708011454621) (lf 1753174) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 139103322218715) (lf 3293455)) (node (lf 92919941079177) (lf 47833655337027) (lf 7315431461) (lf 3547567))) (node (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 6376005711) (lf 132507192090831)) (node (node (lf 6241361941) (lf 131953610063926) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 120960574849172) (lf 17249050861)) (node (node (lf 1351717) (lf 1884262) (lf 1351717) (lf 1351717)) (lf 864796144299262110) (lf 53332690034775) (lf 3277083)) (node (lf 129204361732267) (lf 127008023060679) (lf 127558852591782) (lf 3457353))))) (node (node (node (node (node (lf 141841429446674) (lf 3342667) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 963883583378350274) (lf 136904835915977)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 1080969475564863656) (lf 7449862223) (lf 131407411994799)) (node (node (lf 10805813397) (lf 109963645616186) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 141304224522429)) (node (node (lf 3557105701) (lf 136355548954736) (lf 3557105701) (lf 3557105701)) (lf 11806208975238511067168) (lf 52232909938767) (lf 3178789))) (node (node (node (lf 147339658756124) (lf 3359067) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 936859236700815496) (lf 13355929156955920744490)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 53331750395977) (lf 141303419363561)) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 12765570287955624935450) (lf 3162371)) (node (lf 56628540137507) (lf 5033730115) (lf 1585320401457348640) (lf 3211569))) (node (node (node (lf 3422740499) (lf 3506533) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 105564391079976) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 1080978823360118984) (lf 679987)) (node (node (lf 35736342732825) (lf 131955623329876) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 53332555767885) (lf 3227913)) (node (lf 1035927981531652258) (lf 11953868503918762827842) (lf 876643) (lf 3440955))) (node (node (node (lf 46732801155093) (lf 3375473) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 14832738507) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 51132995510293) (lf 2072763)) (node (node (lf 1008911880453079192) (lf 138553095848026) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11732417495893935505438) (lf 123709890928845) (lf 3277077)) (node (lf 1044931881915957412) (lf 56630151012419) (lf 195720318058532) (lf 3227973)))) (node (node (node (node (lf 13020446866) (lf 3342673) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 44535120453701) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 16040730831) (lf 1080995317645164718)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 14899929286) (lf 141304224751809)) (node (node (lf 99517145063587) (lf 2031736) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744817) (lf 123710025195679) (lf 3227943))) (node (node (node (lf 13691617436) (lf 3342685) (lf 13691617436) (lf 13691617436)) (lf 12684992677) (lf 1044949476249731208) (lf 7584194667)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782356) (lf 12396716465226540220488) (lf 141303419347153)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 14967070875) (lf 3227907)) (node (lf 96218610196643) (lf 13356277955) (lf 123710025113761) (lf 3391797))) (node (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 84122707067016) (lf 119858042454056) (lf 84122707067016) (lf 84122707067016)) (lf 105015642742935) (lf 6107603027) (lf 25233924152)) (node (node (lf 10625612834976808796184) (lf 119861129461846) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139100905971885) (lf 68725987057693) (lf 3260685)) (node (lf 26940786647049) (lf 117111747322053) (lf 6913024067) (lf 3326271))) (node (node (node (lf 10182981059645553156114) (lf 3482023) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11216124826914795126824) (lf 15906513101) (lf 62129856897071)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 1531274456545656852) (lf 138554170359994)) (node (node (lf 2886000675) (lf 131956428636256) (lf 2886000675) (lf 2886000675)) (lf 106115691405471) (lf 139103322218653) (lf 3277079)) (node (lf 1044931881915941000) (lf 12027736546106405347394) (lf 1612345298024710182) (lf 3211591)))) (node (node (node (node (lf 145140367032329) (lf 3473749) (lf 145140367032329) (lf 145140367032329)) (lf 3288703013) (lf 1477224663142154248) (lf 1117024664621465768)) (node (node (lf 10256632915856673923090) (lf 3416479) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 14966972615) (lf 62129856716849)) (node (node (lf 2214846491) (lf 1523770) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 122060220711062) (lf 141303956250849)) (node (lf 98967322140834) (lf 869299194305052832) (lf 122610245099679) (lf 3506473))) (node (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 58829979607107) (lf 7315742797)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 123709085573321) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 53332555817037) (lf 3416479)) (node (lf 127005338443943) (lf 1613893) (lf 141302345474209) (lf 3522869))) (node (node (node (lf 84672462880915) (lf 3391851) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 5436448837) (lf 139104396091597)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 5839151171) (lf 25233924152)) (node (node (lf 123708011454623) (lf 131955757547606) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 105181121531399715726917660) (lf 3211535)) (node (lf 10920724719606218145800) (lf 116561924366530) (lf 7315677253) (lf 3440961))) (node (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 8707854109071898132676) (lf 13503521126143398363182)) (node (node (lf 4093911069) (lf 116560447045686) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 14765695124) (lf 208915598639164)) (node (node (lf 11476967587) (lf 128658296356966) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 9298167940976811278492) (lf 3490073)) (node (lf 58827831861283) (lf 127007083520195) (lf 130857454854342) (lf 3375433)))) (node (node (node (node (lf 13423149193) (lf 3424599) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 128106595147913) (lf 1925227)) (node (node (lf 100615582834835) (lf 3539325) (lf 100615582834835) (lf 100615582834835)) (lf 31339638579237) (lf 1712209) (lf 1657386792527724592)) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 51133398278219) (lf 1157563659344281824)) (node (lf 30239321546787) (lf 1153027620231053472) (lf 1843297) (lf 3260715))) (node (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 113813212455107) (lf 8389533805)) (node (node (lf 10330428900450345598984) (lf 1245208) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366241058964) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 53328528793629) (lf 119860995244116) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665325) (lf 68725718605909) (lf 3547567)) (node (lf 127005875298467) (lf 46734412161093) (lf 9445746397716005126304) (lf 3473719))) (node (node (node (lf 46731190509587) (lf 3244399) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622121) (lf 7315497029) (lf 1080994218401956012)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813337) (lf 1744981) (lf 2040040)) (node (node (lf 123708011454617) (lf 123159932829786) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211743) (lf 123709890977949) (lf 3326223)) (node (lf 128104984289447) (lf 56629748359235) (lf 195720318304324) (lf 3359043))) (node (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 7449747535) (lf 132507192090799)) (node (node (lf 6241624093) (lf 136351656640566) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 1761367) (lf 17249050845)) (node (node (lf 2751766563) (lf 131957099724906) (lf 2751766563) (lf 2751766563)) (lf 860289795624386718) (lf 53332690034767) (lf 3490077)) (node (lf 102815948431523) (lf 118211393151171) (lf 130857387475110) (lf 3490121))))) (node (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 1035941177416278210) (lf 136904835915945)) (node (node (lf 30238247673875) (lf 3473785) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 14027448523) (lf 1080995317913796814)) (node (node (lf 12684894365) (lf 116560715481146) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 3557138469) (lf 138554572243056) (lf 3557138469) (lf 3557138469)) (lf 11806208974138999439392) (lf 52232909938719) (lf 3227941))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 8560226109437932765320) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (lf 33538930286629) (lf 62128917192781) (lf 132507192074417)) (node (node (lf 10805829787) (lf 1572928) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 12765570287405265141786) (lf 3187075)) (node (lf 56628540203047) (lf 5570601027) (lf 1585320401457250336) (lf 3244337))) (node (node (node (lf 5570224147) (lf 3539301) (lf 5570224147) (lf 5570224147)) (lf 11879702695) (lf 129206509461699) (lf 8389501005)) (node (node (lf 720660063086346376) (lf 109962437656616) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947558) (lf 1080987069898670284) (lf 203416228479026)) (node (node (lf 53328528777241) (lf 136353669906516) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 68725987057749) (lf 3178765)) (node (lf 1384489) (lf 112713432342723) (lf 811075) (lf 3277117))) (node (node (node (lf 46732801187861) (lf 3408241) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446957) (lf 15906480331) (lf 62129856929871)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 1531274456545771588) (lf 1925339)) (node (node (lf 1335331) (lf 1785946) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 139103322218709) (lf 3326229)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 1892455) (lf 3293509)))) (node (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 40136939708425) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 13893198023) (lf 1076488969238724782)) (node (node (lf 14832607389) (lf 131953878499386) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 14899929238) (lf 141304224686305)) (node (node (lf 99517413499043) (lf 2064508) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744801) (lf 123710025162959) (lf 3408169))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 15906218149) (lf 58829979623499) (lf 68727060930667)) (node (node (lf 819742003801809042) (lf 117657945423896) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363446580124630417428) (lf 12396716473473078771788) (lf 141303419347121)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 999920078253801626) (lf 3260675)) (node (lf 100616656707747) (lf 13624713411) (lf 141302345490593) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 1053962173398212802) (lf 132507057873069)) (node (node (lf 87971199107208) (lf 123156577386536) (lf 87971199107208) (lf 87971199107208)) (lf 12752183462) (lf 5704933443) (lf 25233924152)) (node (node (lf 10625756967207516225564) (lf 123159664394326) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100905971869) (lf 68725718556749) (lf 3293453)) (node (lf 10920724719606218145828) (lf 954875284611965122) (lf 6913024035) (lf 3350935))) (node (node (node (lf 99516071190675) (lf 3506545) (lf 99516071190675) (lf 99516071190675)) (lf 11216124835161333678124) (lf 14832738501) (lf 61030076833871)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 121510330671253) (lf 2072701)) (node (node (lf 3422871587) (lf 136354475212896) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 139103053717709) (lf 3408153)) (node (lf 1400875) (lf 12027736550504854511682) (lf 1612349146650951718) (lf 3227975)))) (node (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 1477224663142137864) (lf 1080992019110232232)) (node (node (lf 10256777031044749778962) (lf 3441021) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 1794139) (lf 141303956250817)) (node (lf 98967590576290) (lf 1153027620231151792) (lf 1008928926708908190) (lf 3522857))) (node (node (node (lf 1695919) (lf 3473761) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 12175256455500821782594) (lf 7315742765)) (node (node (lf 18143619751945) (lf 128653061865496) (lf 18143619751945) (lf 18143619751945)) (lf 12617949348) (lf 132505178595529) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 68725987057755) (lf 3449251)) (node (lf 127005875314855) (lf 4899512387) (lf 1153045214564942032) (lf 3359031))) (node (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 6241787981) (lf 139104396091565)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 104465886920854) (lf 5839151123) (lf 17181909224)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 123709890978005) (lf 3244303)) (node (lf 10920724719606218129416) (lf 116561924391109) (lf 7315677221) (lf 3473729))) (node (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 5436465227) (lf 13503516619794991923246)) (node (node (lf 6241394717) (lf 123157516910646) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 14295793812) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 864796144299327662) (lf 9298154428528259072156) (lf 3522841)) (node (lf 10994520702001000833058) (lf 118211393167559) (lf 130857454854310) (lf 3408201)))) (node (node (node (node (lf 368669) (lf 3473751) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 128107132035269) (lf 59930565173291)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 53331750412365) (lf 141303419363565)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 51133398278171) (lf 1157563659344150720)) (node (lf 56627600613411) (lf 1153027620096835744) (lf 53332689952801) (lf 3309867))) (node (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 120410416455883) (lf 7584194637)) (node (node (lf 10330428900450345582600) (lf 98967321215016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366241058964) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 35736342749209) (lf 123159530176596) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 51133398294557) (lf 3383707)) (node (lf 127005875364007) (lf 5167980613) (lf 1153045214564843680) (lf 3522871))) (node (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 10404224882845128286226) (lf 116560312827956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136309) (lf 51132995625029) (lf 17181909224)) (node (node (lf 864779649745649816) (lf 128657491050586) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638576148527) (lf 121510733455565) (lf 3391763)) (node (lf 128104447402121) (lf 47834058006599) (lf 195720318304292) (lf 3457347))) (node (node (node (lf 810733705035423890) (lf 3375481) (lf 810733705035423890) (lf 810733705035423890)) (lf 864788446912544936) (lf 7449731147) (lf 132507192058063)) (node (node (lf 85837127663781805736280084) (lf 138550679928886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 47834326425623) (lf 17249050813)) (node (node (lf 3557072931) (lf 136355146301546) (lf 3557072931) (lf 3557072931)) (lf 1581121) (lf 53332690034719) (lf 3490079)) (node (lf 129204227498147) (lf 127007486173379) (lf 136905372803303) (lf 3539273))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13da369c2e50da5 0x63415d499180f6 0x265605285109327 0x1b34439889f10fd) (w 0x1cdc44b49978d8e 0xc24cdc6f11333 0x223c3aa499d8eaa 0x267e00280310e52)) (q (w 0x14324d0c1a5034e 0xc9c37949a387f6 0xb24d3c63d134b 0x1b2a328c6530ca2) (w 0x194e40c873f10fe 0x21fc4d4c89f0f6d 0x26b636882c71357 0x94392888d0e8d))) (q (q (w 0x19c4d8c005135f 0x1c9400249b380be 0x26d633285ea8e4b 0x943a4c72b0e91) (w 0x26ba3aac755136f 0x203a4d7c005030e 0x204427449b98e7e 0x26e440c49bb8e6a)) (q (w 0x26f60d182c69373 0x210a4dfc08f0591 0x270e2ee89c18e72 0x213a4e2c05709d1) (w 0x1ef63de89c790da 0x20fc4e4c8951101 0x273612b80389397 0x1882429c89f10a5)))) (q (q (q (w 0x188a4e7c5c50c66 0x27324e8c5c50c5a 0x22343f149d3892e 0x8d40fb49d59002) (w 0x1ca42e3800493af 0x1334363472b8e56 0x276e1a1802c93b3 0x17824eec5c30bbd)) (q (w 0x227c42449df8782 0xa2418e82aa93c3 0x1dec42f879c93c7 0x27264e487ac8f3b) (w 0xfa428149e58da2 0x1fba4f3c4d30b0a 0x17ea3f7c75710fa 0x12142f449e987f6))) (q (q (w 0x1b524f5c3e90a06 0x1ff24f6c739110e 0x27b43c947fd8e76 0x27be1fd851093db) (w 0x1cfc4f8c87f0da9 0x1f0639f87c093e7 0x1e324fac70d0db1 0x21b4443478d90fa)) (q (w 0x170c2f049f78ff6 0xf861f085e893f3 0x21a24fdc5370de9 0x1b424fec883110a) (w 0x27043d849ff9396 0x280e44a88109403 0x20ec3d94a058fee 0x21b440a4a07902e))))) (q (q (q (q (w 0x282e2758a099086 0x205a506c70d0db5 0xd240164a0f8e76 0x284e44086ce9423) (w 0x13ac50ac8110e6a 0x1ed639e87b4942f 0x74a50cc27d073d 0x1cd442549ed93da)) (q (w 0x28760db82d29437 0x224a50fc7190dad 0x288e4408a21912a 0x81a512c6d50dea) (w 0xf2c2784a2782ea 0x1e4e39c87929453 0x13aa515c3170de9 0x9f41ce4a2d8996))) (q (q (w 0x28c61a38398945f 0x2772519c43d0765 0x184436e4a358c7a 0x1cdc44186cc946f) (w 0x1de644687789473 0x1f4251dc7371105 0x13c23dbc7b7113e 0xfec28947d1879a)) (q (w 0x28fe30586d6947b 0x22243bac83b0ee9 0x290e32b802c9483 0x1fdc522c895107d) (w 0x1eb644a87ac948f 0x226a524c5ff0dad 0x205e40b86f50e76 0xe2525c7371069)))) (q (q (q (w 0xfec2fa4a4d84a6 0x29460db85f6949f 0x17b2529c36905a1 0x170c2f44a558b86) (w 0x29664cc881294af 0x290a52dc9990f5d 0x195435f4a438caa 0x297e50589de94bb)) (q (w 0x1e5a3c8c8850f21 0x212452a47978e7a 0x101a4f8c9f10e7e 0x168420b4a61875a) (w 0x298e36284ea8b43 0x299640888951065 0x148a523ca47082d 0x169a533c4d30af6))) (q (q (w 0xc741834a698952 0xc4399875c94d7 0x1d7613e83948e67 0xe52536c335056d) (w 0x18f43794a6f84e2 0x17a2539c31714e3 0x29de2e58a7587c6 0x1f2e3ac885f0f95)) (q (w 0x75a53cc9e11079 0x227c40c4a7b84d2 0x26e64dc850294fb 0xb4a40ec8851039) (w 0x280c2764a7f8336 0x1ce442185e09503 0x66c2fb4739902a 0x2a0e50188809087)))))) (q (q (q (q (q (w 0x1692542c3d90bf9 0x19fc2fa4a878af6 0x2a2e1fb85129513 0x21b43fd4a8d8b1e) (w 0x2a3e51d86ca8ff7 0x1cd4548c8810d95 0x13ac54ac8111527 0x2a660d681e8952f)) (q (w 0x2a6e35f824b0d69 0xe5a54ec9cb0d95 0x163c2db4a9f84fa 0x2a8e36089de9543) (w 0xae2552c3f90be9 0x5740674aa7868e 0x4a4099839a9553 0x2ab600780be9557))) (q (q (w 0x11bc1ea4aaf85e6 0x2ace05680389563 0x197a1e7c46f079d 0x2ad6239802d0ada) (w 0x16ea544c4031511 0x17da55bc15b0ada 0x284255cc6810376 0x6dc0f54a118696)) (q (w 0xebc23183d49577 0x20064468800957b 0x2afe21a842f1361 0x148c29080d901ba) (w 0x139a560c1f103ea 0xf04561c5dd1412 0x2a4e5498892958b 0x1774563c99b1081)))) (q (q (q (w 0x1bd2565c3c11593 0x283c2744acd864e 0x18cc3784acf9112 0x2b4e1f1850295a3) (w 0x1772392c7270e49 0xf042ee47279416 0x2b5e03284e895ab 0x266c4414ad98996)) (q (w 0x2b7617b86ce95b7 0x17d23a3c7470049 0xc441554adf8c12 0x28b2570c2f10512) (w 0x1841564a2d80ca 0x86410a838695c7 0x2b9e047850695cb 0x1ca23aac7550061))) (q (q (w 0x143c58729911e 0x2ba631685dc8f17 0x18cc3794aeb8b8a 0x2bbe02b82ba95db) (w 0x171431a83c30bb9 0x26ae4d582c895e3 0x2bce26784d11361 0x13e257ac1a30bd9)) (q (w 0x2be62988af7876a 0xb2257dc70f0e0d 0x1bda57ec08f06ae 0x13543924aff8c66) (w 0x2c0e1df85dc9603 0x1b52582c07b0579 0xf8c2f64b0785fe 0x2c2e254869c9613))))) (q (q (q (q (w 0x2102586c4a90d2d 0x2c3e57689999332 0x52c00782f9017d 0x2c4e52c86f69623) (w 0x225c39b88410bbd 0x1cf639e87d88e6f 0xaca3ecc2fd0da1 0x17142ef4b1593ca)) (q (w 0x1cd441f85de962f 0x17ea41fc6cf1102 0x6f42fe4b19837a 0x2c7626589969637) (w 0x13a258fca9d0bbd 0x2a744ef4b218996 0x2c962bd85a29647 0x132c2734b278952))) (q (q (w 0x2cae18782aa9653 0x1a62596c3c109cd 0x23c2824b2f84d2 0x2cce50a8b209663) (w 0x21fa59ac62b0bbd 0x52c2d24b3794fa 0x2cee0c282ae9673 0x206439f88310b49)) (q (w 0x2cf613481d49033 0x2c8259fc1850565 0x292c44149b99372 0x220e0a586cf0b4a) (w 0x225443a4a4b85fa 0x21cc3634b419036 0x1cec437473f8e7e 0xc44183473b9616)))) (q (q (q (w 0x170c0d285ea90e7 0x2d1605280ce9687 0x277a567cacf0da1 0x2d1e0c282ab1402) (w 0x1eea5a4c8851099 0x286c43a47bb910a 0x68c36385eb1437 0x2d3625485a29697)) (q (w 0xaba5a7c1a30bd5 0x1fbc0184b5180ca 0x1cd44088b2c8fdf 0x2d4e0c289dc9023) (w 0x20e25aac3b509ed 0x15c5aa473b8e76 0x2d660c282aa96af 0x225a5adca211065))) (q (q (w 0x2b6c3664a399472 0x2d7e03d80d096bb 0x22425b0c89f10c9 0x170c57a4b6393c2) (w 0x2d9e31e8ada96cb 0x224c3784b698d9a 0x29f441847358e6a 0x2dae18e86f49063)) (q (w 0x2da25b6c4d31661 0x18bc3784b6f8a62 0x20e641d883896e3 0x207c436884f0bd1) (w 0x141a427c3e30a06 0x2d9c3654b7387c6 0x1d5e3ab803096cf 0x204636588111101))))))) (q (q (q (q (q (q (w 0x295a5bac62d162d 0x2a0c2734a5787c6 0x21b44354a838d96 0x2dde1aa82ce90d7) (w 0x2d9a5bcc1b10bed 0x21ac3eb4b7b8a62 0x27ce4f988488faf 0x16a240fc9c7103d)) (q (w 0x10425bec4a90296 0x2e062548b7f8782 0x2b525c1c3c109d9 0x1a5a5c2c5c30c7a) (w 0x1f6c3df4b878c7a 0x2e261878a248f7f 0x1fe25c5c0f50b49 0x105444b87f9910a))) (q (q (w 0x2e3e38b86da971b 0x1dc25c8c7171491 0x22144204771910a 0x1cde39b86f09083) (w 0x1a5c39ac73510cd 0x139c4cd88129727 0x2214409499b8782 0x266e31e899a9027)) (q (w 0x27725cac2690d39 0x2142834b9782f6 0x1ce639c84e69733 0x1db25cdc2890555) (w 0xc404a875910be 0x2e661ec8b98812b 0x140a42cc88d10b1 0x17725a0c6c71682)))) (q (q (q (w 0x112a53cc5e914f2 0x28041554b9d875e 0x270e4e18878973f 0x17a23a9c88d0ea5) (w 0x286e1f186c71436 0x2e862e185c512e9 0x2e7e0c28b9f16a5 0x270e1e089c313b1)) (q (w 0x23be144828711dd 0x1ce60c283c10e71 0x168a4ecc4cd1659 0x21d43634ba3881a) (w 0xf042668ac290eb 0xa3c1ab82c69587 0x2b125d3c2e1174b 0x11b42614ac58b86))) (q (q (w 0x243418b89209753 0x2eb637589149757 0x2ebe1b880a105a1 0xaec15b810b0101) (w 0x199431786969763 0xe2c1674bb38952 0x15ac2b6802c976b 0x15c42b7802c976f)) (q (w 0x15345c586f48ae3 0xdda5c5c897106a 0x143a1bbc3790066 0x19721bcc133026e) (w 0xb5a5dcc029004e 0x21342f54bbb837a 0x6dc167484d910a 0x1fae44687ea977b))))) (q (q (q (q (w 0x2efe01887530f45 0x196632c802b0cb5 0x196e01887530e81 0x1bcc5e0ca2110cd) (w 0x170c2f54bc38d32 0x1c6c26086bc978b 0x2f263608506978f 0xeca5e5c4d31279)) (q (w 0x184436f4bcd888e 0x21265b088488dbf 0x1bca5b0c63d1785 0x183436c4bcf861e) (w 0xed424e842497a3 0x2f265e485e897a7 0x14325eac19b03c5 0x224c3794bd78af2))) (q (q (w 0x14dc3784893912a 0x2f6e00b80ce97b3 0x65a5eec47d0d39 0x5ec5ea4bdf82ea) (w 0x8e411b82c697ab 0x1f9643e87e497c3 0x1d2601287490f49 0x20bc3f34be384d6)) (q (w 0x1ca639480048fcf 0x1af23e5c7cb0061 0x24f25f2c6b708da 0x18bc3794be78a6e) (w 0x2fae36085dc97d3 0x1d3a5f6c4d30a05 0xab23a7c025105e 0xcbc1564bef81f6)))) (q (q (q (w 0x9041634bf180c2 0xcbc37a42438486 0x2f225fac54d17e7 0x1d4c0184bc987c6) (w 0x1934327802c8ea7 0x2fe6269893a97ef 0x21525fdc8931101 0x22143d74855912a)) (q (w 0x2ff600b80d08f5f 0x108a5fdcbfb0d9d 0x21b442b4bff87f6 0x300600b842a90af) (w 0x300e35b848d0d7d 0x301624c848b0d79 0x17f2603c157073d 0xac1a94c098806))) (q (q (w 0x52c177838286a7 0x303611082829817 0x2e72607cbad12cd 0x83c4eb4b9d88c6) (w 0x2f7e1118bde93af 0x29da55bc713156d 0x170c53c4a778cca 0x1cde31e873694f3)) (q (w 0x12608c5c51385 0x1cbc002472d8e5a 0x1639880048e5f 0x92398c74d0049) (w 0x1d44012474b8e96 0x1d363ac8030804b 0x132018c75b0061 0x1df407f404d8ebe)))))) (q (q (q (q (q (w 0x4963bf812481ff 0xeaa10fc7a1043d 0x1f841d547518fba 0xeae3ef83aa8eb3) (w 0x1b1a3adc8790d8d 0x21ec363475f90ee 0x87e436821e8d8f 0x20821d5c86d0755)) (q (w 0x20ec414477d9076 0x3fe41d80fe8eff 0x1d62092c83b0249 0x1f6c3bb47599076) (w 0x1e8644f88248eef 0x1f0a3a8c89f0ea1 0x225441347c3912a 0x13644a804c8fb7))) (q (q (w 0x1d7a3eec89510e9 0x22343cc475f910a 0x1f2644687c88f33 0x200a3cdc88f0f35) (w 0x21f43a247df911e 0x1d8e43e87628e8b 0x1e1a3b5c87d0ed5 0x21f4396478790fa)) (q (w 0x1cbe42f872e8e5b 0x1d32398c85f0e61 0x20bc3f8474d90be 0xc641780308fc3) (w 0x1f323b3c7cf0ecd 0x1f3c00247cd8f9e 0x963e78024800b 0x27723e7c2451819)))) (q (q (q (w 0xbe41c347f18306 0xb841c048038296 0xbb45ac482186ae 0x181436e48258512) (w 0xae41168192904f 0x20be03a88298576 0xb2a41dc18513c5 0xa407244ff89fe)) (q (w 0x21b652d86f290bf 0x21d618e863d1076 0xb42417c007105d 0x43427848778156) (w 0xf24212487989ee 0x21f61e6842490f7 0x23544bd8b651201 0x12a40078414910b))) (q (q (w 0x18f4319897c911b 0x22562e285dc911f 0x260c493831715d9 0x2e8431985dc913f) (w 0x2d6644a898293c7 0x26244bd86650c41 0x18cc4c14b659306 0x10225accb59181b)) (q (w 0x12441d94c13892a 0x18042fa4491892a 0x305e0dd85fc982b 0x30664b9853712cd) (w 0x306e17f800f03ad 0x307617582e91141 0x307446082ff1149 0x14260478508983b))))) (q (q (q (q (w 0x307e03e83450571 0x308625384a30ea9 0x308e1ab83170701 0x309624584950855) (w 0x259a613c28f058d 0x30a64b9895b0af6 0x1412412c3111049 0xf0c2734c2b89a6)) (q (w 0x1d1c617c545185b 0x19c02f83190e4a 0xabc5cd85c70b92 0xa2450187ad0fba) (w 0x53439887829863 0x30d60cd81d49867 0x87a61bc6370fe1 0x2b04311421f8c6e))) (q (q (w 0x1f72560c7a110a6 0x30c44404c398512 0x30ee0c282f50d9e 0x171461ec6e11305) (w 0x31063b1874a987f 0x87a621c0dd1361 0x60c189826303e2 0x1ac3978764843f)) (q (w 0x311e17a86cc988b 0x2c2a624c4890985 0x29942734c4b84d2 0x313e3f587e2989b) (w 0x60618c81810555 0x168a18cc0a505a1 0x314e29a8c51894a 0x267a62ac7530fc5)))) (q (q (q (w 0x1f7262bc1a1033e 0x17462e88c5989b2 0xaba62dc0a50a1d 0x29143d685e116ae) (w 0x317e36d898c98bb 0x31863668c5d1101 0xa2446a818505ea 0x23b461e8c5f0b8a)) (q (w 0xe8c1f74c63931e 0x14c4360852298cb 0x15c3ed84f518ba 0x1cb2633c7ad055e) (w 0x14cc5964c6989b6 0x13443924b2d899a 0x138c2f04c6b899e 0x602271c2af0d82))) (q (q (w 0x31b617a81818512 0x31be2a48545136d 0x133436d8c3b1319 0x318c46a894b12ce) (w 0x31c633c85f49877 0x1d1c29dc53b1859 0x1724033805f0e4a 0x1f7463682af0b8e)) (q (w 0x1b344408a030f5a 0xbd42668289030a 0x233c4ae86db12de 0x23b46318c3b127e) (w 0x318e371898e9877 0x6142f24c3b9876 0x6144f28b9a98e7 0x18fc253869698eb)))))))) (q (q (q (q (q (q (q (w 0x31e6007841698ef 0xab263dc12d0735 0xa2418d8c7d80ce 0xc440a1838298ff) (w 0x320e26585049903 0x1e76070879d03f1 0x139a642c3c10bc9 0x30c21dcc4cf0772)) (q (w 0x2914144818509c6 0x30c636788810f5a 0x321e11d8241039d 0x2a8e1e08aa309cd) (w 0xe2644c4030071 0x194c2824c8b8b26 0x2944f746538996 0x249c1ab8900991b))) (q (q (w 0x3246265895a991f 0xee2649c1770409 0x1d5c396874718de 0x2aba1dcc753133a) (w 0x3c1e08aa30b42 0x1ec43fd89c100ca 0x16863d98775141e 0x2a8e26784d10e51)) (q (w 0x277a395c5c90e55 0x18045274aaf8b86 0x32561e0841298df 0x239a64bc063017d) (w 0x271c3ad4c998b8a 0x134402f84e89937 0x327e17a8c74993b 0x1d1a650c05f0561)))) (q (q (q (w 0xbd462f4ca38c92 0x135c0218504994b 0x187e30f81f8994f 0x1afa654c4a10b4d) (w 0x26643794cab84f6 0x31462a58c50995b 0x31d2657cc4100d5 0x1cc44154cb1863a)) (q (w 0x32c462f45538aa6 0x23546528c3b11aa 0x2f9e2a38be69057 0x30ee18b814b0705) (w 0x1bca62fc4610985 0x32c618f8ca58c92 0x23b2659c6490fe1 0x1eb459d482b9056))) (q (q (w 0xc6c5714b3b9102 0xc6c5f74ae38512 0x2cee59d8c4697df 0x105a5f7c28917dd) (w 0x311e007841518ca 0x3196081805100fd 0x31e265ac1b9059d 0x6fc2fe4cb7876a)) (q (w 0x169c22b85a49973 0x5343a687829977 0x1e0e0078412829b 0x148a542c19b1509) (w 0x3dc2d34cbd81b2 0x32f265fc4a9169a 0x12a463c4cbd8a72 0x15240338b209983))))) (q (q (q (q (w 0x112e247844a9987 0x33161d6841b07a1 0x1d52663c489098d 0x314e2d38c530282) (w 0xbcc5718181136d 0x332626585028303 0x168a538c31d14e1 0x1a62665cb6b16b6)) (q (w 0x140a666c2650c8a 0x15c27b4ccf89aa 0x296e52d82ac99a3 0x1cae0c28ca10e55) (w 0x13d20b8c1710c3d 0x319c4b3461f8ac2 0x61415780570c3e 0x170c4bd461f8f5a))) (q (q (w 0x32864d18c5d18cf 0x97c1df81811339 0x24e42548c1b18f2 0x30a44b3857d1942) (w 0x25cc14481850dc6 0x1fec3c988810f5a 0xbd44c486cd110e 0x6062bc898d11aa)) (q (w 0xed43708aeb1305 0xabc02b8a4509f2 0x22043d68289030a 0x75a60dc2f50d9a) (w 0x50405b8c2104be 0x306c29885a50b46 0xa245718185055e 0x221c3c9898f12e6)))) (q (q (q (w 0x1eb463688891072 0xbd44c486cd1102 0x13e205bc8d5131a 0x17246224c6d80ae) (w 0x187c62e80dd0b8e 0xabc18d86e312ce 0xa2405b818518ea 0x22043d6898f09ba)) (q (w 0x263446a82f50d9a 0x97c643869a816f 0x12a42d48181029a 0x32842be857f1272) (w 0x14c42b08c2912ce 0x61463a8c1b0636 0x1e4c41c80b70af2 0x2204443888910d6))) (q (q (w 0x1c8c4c4837f0d9a 0xbd44b982891056 0x2de4c788d5131a 0x31d20a6c3db199d) (w 0x2dc38889270622 0x263417a898f1056 0x30c44a540b791aa 0x25cc4c682f5016e)) (q (w 0x1d143a540b791aa 0x66c5bb89008303 0x1f4c0e788210702 0x20943d887ad0f26) (w 0x9a41768311030a 0x1c3449387091312 0x20ac4c780b711aa 0x97e18e8c9e816f)))))) (q (q (q (q (q (w 0x2dac44f86e71831 0x26243da8717113a 0x97c4c688751076 0x210c0e8431b91aa) (w 0x1d2c66682650cc6 0x1d0c39686050026 0x1cac033805f1272 0x13dc4a583c10786)) (q (w 0xed42e385c900ae 0x31cc2ef82b112f6 0x1e443d7886b16a6 0x1bcc44b88991082) (w 0x1c5c4c481850c7a 0xc6c17682f3124e 0x2dc18e825f131a 0x4e415828911aa))) (q (q (w 0x2de1d7846307a1 0x67c2f541d189e2 0x52c1c242658b9e 0x4c476431b85f2) (w 0x8ec12081d48027 0x168c5ad86f08b9f 0x191632286f28c3f 0x31443a34723863e)) (q (w 0x1bd2395c8351716 0x20ae2a687b58642 0x1d1c2a586430de1 0x1b72421c7231056) (w 0x172c3ee4b778bfe 0x74c11b826e9837 0x159c27a4c3183ae 0x31460ae8b44988b)))) (q (q (q (w 0x2baa63ac1050b81 0x21ac34b4c9f8782 0x33364e0875a9943 0x334e2c8858f0071) (w 0x2dd2503ca0709d5 0x33564208b75830a 0x325266bc3ad07a1 0x132c4644c95801e)) (q (w 0x336e50786c699b3 0x337644887a10a41 0x7e266fc7190db5 0xab2670c16b0422) (w 0x19456e89c99392 0x339613d86ba99c7 0x148a673c04f00fd 0x12fc2e04ce9899a))) (q (q (w 0x33b61da84f099d7 0x2982677c49714c1 0x2a82678c511092a 0x19e42fb4aa18972) (w 0x26d62e589b499e7 0xab267acc1f13b5 0x141a67bc059051a 0xb2a26ac4d507b6)) (q (w 0x267267cc2c9047e 0x48e4db84810246 0x33ee2e4828b0fb9 0x26ba652c32d1949) (w 0xa2c3af49af82fe 0x33342ee4cfd8b92 0x33fe22983c4999b 0xaaa680c12d02bd))))) (q (q (q (q (w 0x1ebc2ef8d038d86 0x29144334d059082 0x1772684cb2f1a0f 0x6146824d0b99da) (w 0x1b32686c32705da 0x1d7a687c69713fa 0xeb42044d1189a6 0xd341a7802c9a27)) (q (w 0x141c40f85ec9a2b 0xa4013865e903f 0x346603d82b89a2f 0xada68dc187162d) (w 0x4b40b14d1d845e 0x348639f88909a3f 0x348e1e183bb1361 0x61c0bf8d2580ce))) (q (q (w 0x29942d24d27993a 0x10a4663842c94cb 0x3340948162998f 0x9a44104d2981a2) (w 0x21b643682ac9043 0x281a695c6c109d5 0xf044ef82af0d82 0x16841574a07830a)) (q (w 0x172439245a1830a 0x28c0b14d2d8b8e 0x34c63c281889a5f 0xe0c3ea8a3b0fb1) (w 0x61441f47d98296 0x34d60a385a89a67 0x34de15785db09d9 0x280c3ee85d509cd)))) (q (q (q (w 0x34e633c8c6e8bab 0x1bc269dc4e5055d 0x265a2eaca210baa 0x2a4c3794d3d89a6) (w 0x6cc1b782d49a7f 0x3f407c8b209a83 0x115422b8b289a87 0x351e26684e89a8b)) (q (w 0x32026a4c2f719c5 0x172c5a54c8186b6 0xc3c5fd4b4b8cca 0x353639f887e9a97) (w 0xcc639887c70661 0x14126a7c9a90595 0x17144cb40938126 0x354e3df82ca9aa3))) (q (q (w 0x1bc26aac3a5086d 0x1c4454f4d578a9e 0x356e59b85069ab3 0xcb43224d5d8d9e) (w 0x31cc22d86f08c8b 0x7042fe4d5f8c8e 0x28fe38b8a3e9ac3 0x16826b1c1850e6d)) (q (w 0x160465445a180ca 0x1ebc44b8acc8b03 0xc9c0328547055a 0x35962bd8b309953) (w 0x31f26b3c6070db9 0x6040084c7d864a 0x35a610a83808303 0x1a6e13484a90d35))))))) (q (q (q (q (q (q (w 0x35ae266853d09d1 0x2b526b6c53d0de9 0xaf2695c3c11a56 0x11ec2564d4b9a96) (w 0x11e42574d6f8b52 0x35ce3c687a69ae3 0x35d614984d10fb9 0xaaa6bbc2370701)) (q (w 0x35da0b7c16f02d2 0x5542dc4d77847e 0x35ee14687dc9af3 0x70a6beca210fa5) (w 0x94c0e14d7f84aa 0x360e0528a529b03 0x78c6c2c2490505 0x2ca26c3c1b7177a))) (q (q (w 0x15ec2824d898a8e 0x1b1456b4d8b89a6 0x104a56bc5471952 0x1d040084ca987ba) (w 0x363e25c86b49b1b 0x178253fc08514fd 0x277a6c8c3b70b8e 0x281e0c28a070d86)) (q (w 0x18619780610565 0x2e7a6c9c5430de9 0x32a25cfc3110512 0x60c0e74ca9801e) (w 0x1f2c1b34d9584c6 0x134c2bd850286cf 0xaca6cbc3e30f97 0x281a191c323030e)))) (q (q (q (w 0x29426ccc3c11416 0x1a842de4d9b8c06 0x192419486f29b3b 0x31e46b884129b3f) (w 0x1946cc4da1801e 0x368e04780b89b33 0x36960bf828b055d 0x26c26d3c3691779)) (q (w 0x36ae0c18da982fa 0x321e0d08c870bd5 0x26740e78217136d 0x1fc46d4421798ae) (w 0x120428247f193ba 0x321c10b4c578a0e 0x85e2e18dab0fe2 0x26be1e183bb135d))) (q (q (w 0x5826d4c1050571 0x1b941be4dad8212 0x36c6082839a9b5f 0x8126d4c3471b51) (w 0x13bc2124db38446 0x1f626dac10d0ae6 0x8a414147d985fa 0x36e66a686ca9b6f)) (q (w 0x32844434dbb8b8a 0x36f623883d09943 0x52693cd271641 0xe8c6674dbf8e86) (w 0x5242a485a4999f 0x1b344e58aea9b83 0x130438d85c09b87 0x1c4413e86be9b8b))))) (q (q (q (q (w 0x2c0e3238b029b8f 0x180c6e4c1b50bed 0x373626085b69b97 0x334a6e7c4cd132d) (w 0xfec2fa850d0d02 0x4040724dd18c02 0x374e29786eb024e 0x31a26eac10101cd)) (q (w 0x43c0164c6989b2 0xd43454dd788e6 0x1f726ecc25706fa 0x8c40164ddb8bae) (w 0xcf419f802c9bbb 0xadc0858ddc9bbf 0x240404ddd8576 0xf3e08683cf1bc3))) (q (q (w 0x378e1698d8105a1 0x188227fc6c509fd 0x9f435b4de58c5a 0x91451382b69bcf) (w 0x41418683950dd2 0xda401382b90206 0x10ac689842c848b 0x344e03d84f4944f)) (q (w 0x344067804f0165 0x37ae522881a9bd3 0x1772565c5471595 0x12a41e086971a0e) (w 0x219c5108b709bdb 0x2dc26f7cbb30a8e 0x14f43784df18a8e 0x18cc56389e29be7)))) (q (q (q (w 0x37d631e8ac8958f 0x1a26fbc8090959 0x18cc2ef4df98ec6 0x1b2c4e585e09bf7) (w 0x338c0328a629bfb 0x13c5d84a6385ee 0x18b458f4ce38576 0x11ec24286969bff)) (q (w 0x380e19483809c03 0x29ea702c3170de5 0x225a53dc00f05f2 0x139a686c9a51a1a) (w 0x1bd21dec54f077a 0x3dc1c14e078aa2 0x21360d1884c81ef 0x2b42704c1730325))) (q (q (w 0x5ec15b4e0b8a6e 0x177c707c30f1c1b 0x384631985c515da 0x16a256bc2ef15ad) (w 0x378a709c45f08b2 0x176c5854e158162 0x1fe443581d718f2 0x169c41a88370f22)) (q (w 0xbe40a582690952 0x2fac2734e17801e 0x3866004807e97d7 0x22042e18a450bb9) (w 0x1f9e3f387a89c37 0x206a6ffc5c51bfd 0x1e2c0d44e1d8fba 0x17240b485de8f17)))))) (q (q (q (q (q (w 0x38862a38df49c3f 0xa1c1654e238782 0x389e00583d49c4b 0x38a600381731761) (w 0xe0c1c3823904d9 0x38b603d8bfc9c57 0x2cde3658b371b15 0x2faa717c1af059d)) (q (w 0x64a5f5ca03148a 0x2146c54e3182ea 0x31cc5008b9a9c67 0x2082500c2db030a) (w 0x208618b8e051afa 0x2b2a71ac4cb1335 0x170c6854acb8b86 0x1fe465b84f09a17))) (q (q (w 0x21466a98850996f 0x1bca6a9c4ff1661 0x1ec15d4e37863a 0x19416e82ac9c73) (w 0x38f618e886c9c77 0x2ec467180071bc5 0x38fe003807e99c7 0x2ca2720c0a505a5)) (q (w 0x14dc5154e439406 0x391e14782ca9c8b 0xe2724c07100a9 0x12242164aa5954a) (w 0x5d46d94e4b8852 0x324e1268c9282eb 0x33fa0b8c21302e1 0x1a046e54213874a)))) (q (q (q (w 0x2e7e1768b9e99ff 0x34ca6d9c5c51bc9 0xdc3444dcb85ea 0x18dc68d46878d0e) (w 0x278e30e89e28d13 0x1682441c2fb1105 0x2f9c37845a185e6 0x3796056850e9a37)) (q (w 0x7aa726c2550071 0x5c0f64e4f802e 0x394e09989d29ca3 0x10a4215846907a9) (w 0x33272bc4091cab 0x58c0b28105002e 0x39660d982ce82cb 0x131a72dc0a30a1d))) (q (q (w 0x257272ec48708c2 0x25765f3893f0a7a 0x3925f3c5c30bb9 0x18f44874e5f80a6) (w 0x398e0c288c29cc3 0x132c732cd210de1 0x236414788d69ccf 0xf041f18a789cd3)) (q (w 0x39b60df82ce9cd7 0x3fa737c4951499 0x17465e83210b3e 0x1ca44eb843701ba) (w 0x26743cd87df1546 0x84425182351842 0x1a5c34c83bb02d6 0x17146fa8af10bbe))))) (q (q (q (q (w 0x225c420889b0c66 0x273c44887a110d6 0x2b4444c885713a2 0x6fc2fb405d8a8e) (w 0x1e6e1e08a78886f 0x1aea3efc1b103d1 0x273e2d6815b17ee 0x236253cc22104fd)) (q (w 0x26c0064e718026 0x317e2438c5e9ce7 0x39d6315849d0d69 0x3532054c0a90019) (w 0x353636884cb051e 0xe7a73bc28f132d 0x183c35f4e7984f6 0x39f60ae85be9cf7))) (q (q (w 0x39fe0d181a50311 0x393a740c71b1bcd 0xfdc2864e838c1e 0x3a1e082815e9d0b) (w 0x1ab62dd86ad0b71 0x2c272fc12f1cbd 0x18244f44e898012 0x123c1d8844893d3)) (q (w 0x3a3638b8bd09d17 0x3a3e2b285690059 0x143c748c04f015d 0x17ec72985f69d27) (w 0x1a7c6ce4e5385a6 0x36762a38ad08d3f 0x381274ac0770571 0x8bc15f4d7d9afa)))) (q (q (q (w 0x43c1a84e978462 0xaec67a810f845a 0x1b0c1654e999a32 0x3a6e4f089a915ea) (w 0x3a7624a84991635 0x37ea74fc2ef19ed 0x1b8c4b34dfb8b8a 0x3a6603d8e989d43)) (q (w 0xb2751c1071a31 0x258a752c5630abe 0x35a2753c96f0a66 0xf8c5a04d698432) (w 0x1d5621787549d53 0xcde19c83370059 0x1092101c2030071 0x63415b4eab8032))) (q (q (w 0x3abe134831a9d5b 0x2c92758c56917ed 0x313629983c1189a 0x34062e08d010b6d) (w 0x3ace45b82fd1241 0x3ad617e82eb11e1 0x3ad445482e51149 0x3ade03c802c9d6b)) (q (w 0x3ae62668533159d 0x8ca4edc34513b5 0x2932359c6b30d52 0x29418c8baf151a) (w 0x356c3654a8d9c82 0x180c6e34d5b8996 0x3af613986b89d77 0x13d275fc193057d))))))))) (q (q (q (q (q (q (q (q (w 0x89c1404ec19d1e 0x17dc0df8aa48503 0xbfc00789ec954b 0x1b5452080ba93db) (w 0x2f62520c2ff001e 0x9c0c94ec39442 0x105a5d8cbb10102 0xeca6b8c4131ae2)) (q (w 0x10f621e849b08d2 0x57a762c03b0131 0x9a45e14ec7820e 0x3b2618789fa9787) (w 0x9fa3c3c7870e95 0x3b2e35e86b50456 0x3b3633f86810071 0x3b3e34286830071))) (q (q (w 0x3b461b8836f0071 0x325a104c2770411 0x92435d4145828a 0x268c245887a992f) (w 0x3b567298bbc9da7 0x131276bc1b70c06 0x17f276cc5c10b1e 0x52c4b94edb8802)) (q (w 0x3b7e19383829dbb 0xb52770c4010019 0x6dc4f442d58142 0x3b8e13881e293d3) (w 0x13c2772c5ab09e1 0x21e403f4ee78a62 0x1de406f4ee989ee 0x261c446897081bf)))) (q (q (q (w 0x34223bcc8d31176 0x310a775cb750c5a 0x52c0c04c4381b2 0x64415f41818292) (w 0x3bbe1da8ee69ddb 0x16fa778c2970e7d 0x11bc4ed4ef38982 0xbc451c89a69deb)) (q (w 0x1f7e0c687de9def 0x3be601689db1d29 0x109c77dc4610765 0x27941564efd878e) (w 0x206c3dc8d529dff 0x9f430181ea9aa7 0x3c0e1b7839c9e03 0x11bc2e04f0584e2))) (q (q (w 0x1c6c6754f0788d2 0x3c26373896699d7 0x3c2e0d086710bd5 0x5042d281210179) (w 0xd7c1b0899c9e1b 0x27ce4f98bc486bf 0x1b1a73ec71b1cf9 0xf8c26584110ffa)) (q (w 0x3c462a3891e9e1f 0x3c4e40a89c116b1 0x260278ac5c51bf9 0x1b2c4c64f179bfe) (w 0x22045228b589e33 0x36244a54f1b8d96 0x3c4c78ec95b12e6 0x2d646838bb29e27))))) (q (q (q (q (w 0x25cc49c898312f6 0x263a5d9c98f1312 0x20f278dc98d1e36 0x68c04782e71d36) (w 0x240445e83e313c6 0x260c4c7895b12f6 0x3c6a74dc93911aa 0xed43738f1f8dc6)) (q (w 0x164c789898e9e43 0x1b8c36d852f0e32 0xdec7908f238dce 0xf5455e802901ca) (w 0xd40058007076a 0x2eb2792c6eb006e 0x276c15b4f278026 0x251426589549e53))) (q (q (w 0x17ae2e585ea9e57 0x2602500c31d1401 0xa245354f2d95d6 0x3cb6796898694d7) (w 0x2452797c17b1bf9 0x2c2449c4f318026 0x2eca584c95b12f6 0x162c74e8f1b171e)) (q (w 0x39429786e70dc6 0xed41e8802908c6 0xdf41bd800b000e 0x118e01a86eb006e) (w 0x8260bc820903c5 0x14ba799c10301c9 0x3a7658d8e9d0926 0x3ca403e818f0059)))) (q (q (q (w 0x3c9c38d8dcc9e6b 0x3adc0584f378c1e 0x6bc16982090316 0x3cdc30a418b800e) (w 0x82466f8f308413 0x13d479a850d0316 0x162c0c58f268413 0x3a7479a82090b26)) (q (w 0xd400384f51e66 0xdc1be837b006e 0x106c1e686e7006a 0x1bac79284630842) (w 0x293412781788317 0x4c429742098072 0x8261048463826e 0x263274ec00b07a5))) (q (q (w 0x38144934f258d9a 0x2eb444f898e9e6b 0x227e37189c11132 0x5ec1b78ba10bc2) (w 0x263279bc257182e 0x3ce65d0817b1bfa 0x3ce279dc71b0d75 0x25ca79cc039182e)) (q (w 0x3cf64a589831b3a 0x270444c8f3f931e 0x3ce436d87190bc2 0x305c5d08f3706ee) (w 0xe412b817b0dc6 0x199418b8b609e6f 0x260c493898904d2 0x23544c7897b122a)))))) (q (q (q (q (q (w 0x8243738f369e73 0x106c1da8abd08c6 0x26d2231c18b1d3a 0x2d640d1883d13c2) (w 0x25ec4c189891202 0x263274ec8d5131e 0x1b3279bc9831e2a 0x18b44c34eb59d6a)) (q (w 0x118a7a0c88f1302 0x8040bc44638dd6 0x3d0e0bd8f368403 0x291e254800f148d) (w 0x235445e89891bf6 0x260c49c898f12e6 0x181c0cc807b1e8b 0x162427a8f430bfe))) (q (q (w 0x14bc3718c17080a 0xac10480e502f6 0x1c1da83d10052 0x95c01984630016) (w 0x305a072c18b173a 0x39612b80e50836 0x63405785111d35 0x249c4768d1906de)) (q (w 0x2bb47028e37061e 0x37ec31989c11132 0x1c5d68983131e 0x8240bd86e30066) (w 0x118c00583b5080e 0x666072818b173a 0x262448082df1b85 0xed479b42099306)))) (q (q (q (w 0x94c127817902f6 0x3ce41b78e9c88c7 0x118c308860b0dc6 0x1b9c1da80e50332) (w 0x14bc3738b9c81cb 0xe20ccc1370262 0x3960c5819901ca 0x3920c5c18f0465)) (q (w 0xeb41e940e58dd6 0xac1a844638836 0x11a41eb4c178052 0x2442f4e9b883e) (w 0x263a42fc3d307ae 0x227e44f8f3796b2 0x3d1e1da8f438dc6 0x3c7a793c60f1e4d))) (q (q (w 0x2b2c4b94f1f876a 0x24e44c7897b181a 0x1aec38a8f499296 0x17f41248e9b0c16) (w 0x1b8c231825304ae 0x26647024f4b9e3e 0x3d3e44786f29e9b 0x2ba64c08ae9130d)) (q (w 0x3a743088cdf1e91 0x3d2c7a3836f076a 0x118c37185fd1e3e 0x34278fc25304ae) (w 0x3d1e02980b11e66 0x23b2799c0511e65 0x2bac4c442098412 0x263454e8f4b9306))))) (q (q (q (q (w 0x3d4e38886ba9ea3 0x388a7aac3b51e35 0x263c4c489730b8a 0x3d5e4a589831272) (w 0xdec7aa8f230071 0x2af41da852f026e 0x20a47934f239e3e 0xe424d86a50b6e)) (q (w 0x374c7a346a58c1e 0x1a1c2f882d300a6 0x4c41be8f330d4a 0xe424d852d0a1a) (w 0x4c4296885f0842 0x118c55e80e51e46 0x10863718f1f1d36 0x24e441e89e114ed))) (q (q (w 0x262479b895b12f6 0x68c4da452d9306 0x217e3038d608d4b 0x10820cac1950465) (w 0x11a426144218dd6 0xeb42024d61883e 0x14bc79984f4880b 0xdc0198b9d1e3f)) (q (w 0xd40cc4f238842 0x227e1da889e8333 0xe405583fd0019 0x3d52793c50f0a1a) (w 0xdbc6454f47971e 0x3d1e7a3889e9eb3 0x14447adc04f0019 0x106e20d83c91ebb)))) (q (q (q (w 0x23b27afc58b0071 0x3c7a7b0c90105be 0x6647aa8605016e 0x18440278de29ec7) (w 0xebc05b8f65801a 0x3d8c78d8f1f09ea 0x3cda7b1c199076a 0x22f44c488d5148e)) (q (w 0x2362523c9731272 0x33c5234e639cc6 0x181c2fe801d059a 0xf247b24f678c0a) (w 0x1b6c1c78f671766 0x12641da8f1b09ea 0x6647ac8599092a 0x181c5d9438f9ec6))) (q (q (w 0x3d8c7af838e9eb3 0x14421c7c19906de 0x13d474880751dc2 0xed47a84f5f9a26) (w 0x3d140c288ec9ea3 0x142c7708e4911aa 0x3ccc30385fd1ebe 0x37641da8bb309ea)) (q (w 0xdf401b859904a6 0x16647a884f50836 0x6641c7837d006e 0x106c66f8f508837) (w 0x3d1c1c7837d1e46 0x10840cc80e5113e 0x21ca072c6eb0dc6 0x1de449b41998512))))))) (q (q (q (q (q (q (w 0x25ec6f78972871f 0x263c4a589391312 0x3d84366441b9306 0xa244e44421931a) (w 0x1de648a88ed0d9a 0x2ba2072c6e701c9 0x21ce5228a210de2 0x263c7a08ba11591)) (q (w 0x3c6c3058605113f 0x11bc1eb8531076a 0x9ec7a949c981ca 0x272637189c89593) (w 0x26164c58df51309 0x26145488f4110e5 0x26162fe8ba090e7 0xdf26f7ca9d1129))) (q (q (w 0x26144394e49806e 0x95c1b7871f0d76 0x1aca791c24904a6 0x33944c6838b1e5e) (w 0x3c8c1bb898510e6 0x1ace127825304ae 0x32439c36f1e71 0x8cc798818f105e)) (q (w 0xddc124824f0716 0x184430288730db6 0xed41e886b30c16 0x331475285610a62) (w 0x155c01b8d6108de 0x3852359c0e51392 0x21ce306801d01a2 0x21cc4c2c7210db5)))) (q (q (q (w 0x3392439c37702c6 0x3c6c439889f0e2e 0x2400583c90bfa 0x95c1298d610d66) (w 0x14c41da80370066 0x158475284ef0aae 0x33144e485630a1a 0x3d52359c0e508de)) (q (w 0x21ce07289c90ac2 0x4c4868ac71225 0xddc09982d2958f 0x17fc6c08b8f06f6) (w 0xe2c0ca4d618c1a 0x181c36d8829071a 0x35844c2889f0416 0x14c41da83d10016))) (q (q (w 0x158475284ef0aae 0x1acc072846f1392 0x276c15c419590e6 0x18443028ac7130a) (w 0xed443981950c16 0x13bc2ab846f0a62 0x65607289c90ac2 0x652105c257192d)) (q (w 0x236a072c0e50a52 0x320cac31d062e 0x4cc098805580aa 0x39637380e4871b) (w 0x2ca2294c28f1695 0xd472446b3942a 0x2524265895890e7 0x27260998038913f))))) (q (q (q (q (w 0x8ce12782490465 0x392127cc8b0a19 0x2b445d540e58dd6 0x6144754a158dea) (w 0x2d2e2e285e0958f 0x2b4220fc41f0b6d 0x260c4c78f371332 0x1a0413a8f3a9917)) (q (w 0x340dc80388d03 0x23bc73441b9859e 0x325e18e830a91df 0x276c016818b0019) (w 0x37120c5c07d00ea 0x64415b4d6182aa 0x23ac51688ba9b03 0x25a270ac9591292))) (q (q (w 0xa3c3ee4e498a8e 0x2a5c07d8a829cd3 0x1e1e3c381889e37 0x2a5a791c7bb0f89) (w 0x42c6d84f3780ca 0x3d161478b409b63 0x7e2481c3271205 0x8f61858307047a)) (q (w 0x249a7a3c11d01c1 0x252a7a8c8ed05e2 0x4bc2974c919922 0x249c4478e049ea7) (w 0x3d4a7aac915131e 0x151c4834f53826a 0x24527b1c9131212 0x14c0064f65991e)))) (q (q (q (w 0x3a1e74385ba80a7 0x31e27b3c62f0d31 0x125420349f793ee 0x25ac6c489429ed3) (w 0xe24a9c98112a6 0x240c46c4f6b8142 0x68c5d34903832a 0x39267248978974f)) (q (w 0x18f45cf4f6d9282 0x208631e88209edf 0x3c7a500c63d1401 0x3dc626280350916) (w 0x337c7048c17056d 0x3a727b9c02b059e 0xed41ea8f730dce 0x1814308860b01ca))) (q (q (w 0x38827b9cf2107a6 0x26244a589730b86 0xed4710c98f12f6 0xf4c302860b1ee6) (w 0x1b9c7a14f739e42 0x182c3738f389e87 0x3c841e986050c22 0x3dcc7988f2119be)) (q (w 0xf4e79083d30c22 0x23544768f6f124d 0x23b450089009edf 0x24544c7898911aa) (w 0x3dce38a86da9403 0x3dd61da8cdf1e85 0x1b6c7904f779e42 0x62a7bccf770e42)))))) (q (q (q (q (q (w 0xb415b8223044e 0xf344ed84f500fa 0x320c5cf7907a6 0x13bc75282bf031e) (w 0x18444ed882f0316 0x3de41e983cd1e42 0x3ddc79086111e62 0x20be3738bb28317)) (q (w 0x20ba5d9c0c10729 0x62e7bb83b50316 0x2e3c417c3b51e85 0x62e790818b1e87) (w 0x291a7bccf530161 0x181c1da86e71a26 0x18141e8846f0bfe 0xb3c0de8f5a9ef7))) (q (q (w 0x3dec27a8a0105a2 0x17fc30383d108de 0xf4c7bb818b0c0a 0x1b8c79080e5076a) (w 0x80610080388317 0x260c44786651785 0x25ec4c488d5124e 0x2c3c4f143d3931e)) (q (w 0x2c3e5108f4e911f 0x3d3a7bbc5471285 0x1bac0c54f7b9132 0x2fa61938be88317) (w 0x234a7bec71b0b6d 0x223c4c74ac7958e 0x126435d4f7f9306 0x132c5694f818916)))) (q (q (q (w 0x3dfc18b89269f07 0x26027c2c915131e 0xed47c24f878b8a 0x1b9c3758b8f0bfe) (w 0x23427c2c6e31e42 0x3dfa7c4c89518e6 0x22544734f7f861e 0x2e842ee4f899f12)) (q (w 0xed442f8e9c9f17 0x25aa74ec3ad0016 0x163401c4f779eee 0x12643454f8d8b16) (w 0x93e2ca824e9f1f 0xb447bc8d131e61 0x93c7c7861710be 0x241da83c91eb2))) (q (q (w 0x3e341d683af0016 0x164c2ca8038849f 0x204c44a89529ef3 0xc3c37988971082) (w 0x3cc40158193056e 0xed44c78f4107ae 0x18140e182ce87af 0xf5e0058e9d07ae)) (q (w 0x3de41eb86111ead 0x93e7c68f8f049e 0x291a1ebcf5f1401 0xcc30b83d7014a) (w 0x2ecc05743d78a22 0x3dfc0198e5904e2 0xf5c30386db0e42 0x3dd42cc84f50a22))))) (q (q (q (q (w 0x2c00483b50792 0x93c0198037075a 0x3d5c3028e20849f 0xed41278f7507af) (w 0x62c3738f2101ca 0x16e2127c6eb1f0a 0xb4442f49539ee2 0xd40198f530d16)) (q (w 0x254c7ac86171e3e 0xeb41da83c90796 0x2c37580091ba6 0x16e242fcf43075e) (w 0x217c1eb8dd31d36 0x1b9c371824f1e86 0x62c00483af1e42 0x37ea072c0e5076a))) (q (q (w 0x9342fe418b9332 0x29147a5424f84a2 0x385c45d43af9102 0x1a943de8ba687af) (w 0x260c4938901122a 0x2452352c97b11aa 0x24a23dec927062e 0x322a42fc93f0952)) (q (w 0xed437380e50a62 0x339401640e58dc6 0x1d4c3d1826e92a7 0x28062ab84f09333) (w 0x16e2523c4cb16e5 0xeca5b9c5b70726 0x155c6894bb387e6 0x105422a84ae9ba7)))) (q (q (q (w 0x46c05e4e218826 0xbd417f88a29d3b 0xc7414483049e3f 0x3a760908e9c9e43) (w 0x3886399880d1c41 0x327a1c5cd0bd1 0xc5c5e14f59813a 0xbec17e88a09787)) (q (w 0x3dc676882d09ebf 0x37ea7bac3f30019 0x1fa41e24f7f830a 0x49c080815e9f0b) (w 0x1c6c0ae8ef28203 0x29145108e109f1b 0xf0c32385dc9f1f 0x15446a186f49f23))) (q (q (w 0x38c61118e309a87 0x380a703c32f1c0d 0x3dc37a426384c6 0x1cf44408a210656) (w 0x117c2ee40f79116 0x3b4443b81b89c07 0x2f9a0dcc3f707e6 0x52c70985a908aa)) (q (w 0x222441c8881148a 0xdac4e7839a9c27 0x1ed27c9c67d04ea 0x11e42f447b58aa2) (w 0x1c6c0aa8a189f2b 0x3e660ae839e9f2f 0x1d1a7cdc71b1431 0xcf46c04f9d994a)))))))) (q (q (q (q (q (q (q (w 0x139c0338af29f3f 0x276c1cb4fa189da 0x13aa7d1c27d0e36 0x1b041de4fa5854a) (w 0x11f45bf43bd9606 0x21dc006447d8906 0xa9454b4fa79c5e 0x3eae0c881e29f53)) (q (w 0x2b740328a811101 0x3eb600380809503 0x29143d684e30fb9 0x195c1a4870689c7) (w 0x3aae0ae8eaa9f5f 0x273e13a867d139d 0x31ea7d8c2890e7d 0x2a3c4c64c7b826e))) (q (q (w 0x3ed63738c0c9f67 0x1c927dbc6e71305 0x3ca2778cc6b1de2 0xab27dcc02d0322) (w 0x3a5c0724fbb98da 0x263c7088fb69f7b 0x1b2c4408a451442 0x3ed471b4e11931a)) (q (w 0x22045108e1111da 0x263c37589150d96 0x55c5214e11931a 0x3ed63888707073e) (w 0x13ca708c6e31c21 0x2212566cacd0a62 0xdbc72c4fbf938e 0x41408382b89f83)))) (q (q (q (w 0x9441685549f87 0x6b60d68ee28aab 0x26446898ef51a31 0x3bd66c0802c905b) (w 0x1ec4c88fbd1d49 0x3a5c7524fbd9a26 0x164c2ca8a4c9d2f 0x3f1662d8e410632)) (q (w 0x78a7e3c5c3163d 0x13a27e4c22d0452 0x5dc0e24fcb8d8a 0xc3c3834fcd849a) (w 0x27744d785dc9f9f 0x1b1463e4fd18b86 0x2454188877898fb 0x3f4e02f89ae8ef3))) (q (q (w 0xabc63585db09d5 0x3f5631f87471b4a 0x19b45e282370d31 0x24527ebc9c710d6) (w 0xc3c19d82ad0512 0x6560ca86f29fb3 0x247a7edc15b0b79 0x18cc70289191b3a)) (q (w 0x3dde50a8f631eee 0x20a415d818f1d49 0xbd441d4fdd89f2 0x3c5e78b89869077) (w 0x23ea7efc2770729 0x248a47dcf2b1cd2 0x1bd4730863d062e 0x4cc0674e698de2))))) (q (q (q (q (w 0x189c0bc4fe18256 0x380e22d8e028c4f 0xe0c11a81150f39 0xd5c4d541158702) (w 0xd5e6ff8922846b 0x1e764b5814b116d 0x986130866d16c1 0x3f4a491c5471ccd)) (q (w 0xb9c16549ab80ce 0x33d46c04b61811e 0x399e00480ae99eb 0x223a7e9c6db1c21) (w 0x3c4a447c3c1062e 0x3c4e4a589390782 0x38447f1c60b1e91 0x264458888bc9fcb))) (q (q (w 0x2e7c44b88ed0ee2 0x30344b9892715a2 0x235449c89151306 0x13c427b853100ae) (w 0x1c5c306860b1fca 0x1aa40728e110e2a 0x2c464bd898f1fa6 0x297a5cfccd91195)) (q (w 0xae415b805702f6 0xbcc5a34a5f8782 0x33663db8ba6968f 0x2bba588c6e71621) (w 0x28d42748fd382f6 0x1bc444b88411026 0x32444b9863d0a8e 0x2e127f2c9891296)))) (q (q (q (w 0x2c447f24f4d9e9a 0x3d344934fe7931e 0x3d3631e894b1272 0x38447f4ccdf1e71) (w 0x3f9e58886e71fce 0x252c49c83c10a59 0x38447f386110a5b 0xaf27f3c6e71622)) (q (w 0x3ce27f5c2270452 0x143428780ad0372 0x3fb658886e70c2e 0x260c4428b631b39) (w 0xf647f689731296 0x3fa47f386e70a1a 0x2d8e5888e110dce 0x3f9e4a583c11271))) (q (q (w 0x106c66f8f4d1311 0x24545b186110dce 0x20a220dcb111c22 0x106c4c74b639eb6) (w 0x3fa633289828837 0x17a44258a451469 0xecc1ec89891fd2 0xadc0bd818f001a)) (q (w 0x276c7528ba10a56 0x1d44c7855f1e72 0x196407284f109ee 0x14ae20d8b110dce) (w 0x157c7528cf50e41 0x39450084f10db6 0x106c58886e70cb2 0x3cc420dce110a56)))))) (q (q (q (q (q (w 0x263c7b789148a57 0x337c2954cf59312 0x2c4420d8cf51c22 0x2c44373852c8a57) (w 0x14b6708852b0c22 0x3fa44a5879b1271 0x1b9c1ec8f411312 0x1844588852d0a1a)) (q (w 0x24e2295ce110a56 0x26247f4895b14ae 0x23b471b88971692 0x2c4448a86e71e82) (w 0x1962296c98f0836 0x3cc450080e50dce 0x2c44296879b8c22 0x14b6708852b0836))) (q (q (w 0x2d241588bd50bd9 0x1bc418e88970f5e 0x23b413b898f122a 0x1b6c06188ef0e42) (w 0x15c0278ee918b6 0x13c427b85311d4a 0x2e847a080e51402 0x2c4430b86e70cb2)) (q (w 0x14341ec850f0836 0x1e6c708852b0a5a 0x3844295841b1622 0x18b459740c392f6) (w 0x14ae38586da8837 0x242a296ccdb09cd 0x168445e479b8026 0x1686476893911aa)))) (q (q (q (w 0x378a061c6e30185 0xf042964b118156 0x11cc23586be97ab 0x2f562e18bd499b7) (w 0x271636289c50571 0x14602881030101 0x3c3c2ee86631ce9 0x1d6c4e083c114ae)) (q (w 0x1b72081c4cb0b86 0xb7445440c38186 0x326c0814cf585b2 0x38dc2ed82b08207) (w 0x203c44887ab145a 0xc7414484cb0e7e 0x2d1c4654a2d80ca 0x36661798d989937))) (q (q (w 0x4a40af4e758996 0x3ce631e89889e1f 0x2bf614782e315f9 0x40e26585c30205) (w 0x3dbe67a82e31145 0x22d45b58a5915b1 0x135c5804a599eda 0x235466c8c3a95b3)) (q (w 0x25cc45e8f651202 0xf044824b01924e 0xab47d887aa9877 0x1afc60184c28f57) (w 0x37b63168dec99b3 0x8f2233c4670cb9 0x69c2f54f6d807a 0x50c2d24fed8ce2))))) (q (q (q (q (w 0x151c6908b6a8287 0x8c46eb4fef8512 0x37560938dd49baf 0x35521e7c4ef079d) (w 0x1c447d74d5588a6 0x3dbe1bf8f6e9f5f 0x325a7f8c1bf1911 0x195c5644c978512)) (q (w 0x3eae13b8faa9593 0x2c9271ec2891c79 0x172c7854b258a66 0x3b4e1fb8ed29e17) (w 0x3aaa2d7c5af139d 0x132c62645ad8b5a 0x31363208fd4939f 0x3a52122c33f0489))) (q (q (w 0x1c588433f868a 0x19040c389dc9623 0x3aae03384e89d2b 0x19e033854909d1) (w 0x263252ec4bd14b9 0x13046004fd58186 0x3f4664e8fd09803 0x37b27f9c70917a1)) (q (w 0x4b45ed4ded8cca 0x18446128599026a 0x132c7f74ff5802e 0x252c371898f12e6) (w 0x1ada7f7c95b122a 0x140a5d4c6bd1752 0x204c40e8d89081a 0x2dac7fa8897125e)))) (q (q (q (w 0x25e43cd8a591996 0x1b042bc82991c92 0x25444a089691216 0x3f547f786e30b86) (w 0x182c2608a9a8f37 0x18ac49c8f390e2a 0x22447c181950072 0x263c363873f0efa)) (q (w 0x256c26582890532 0x28fc49c490b9296 0x25a638c82890206 0x28fc4958e8d1935) (w 0xc741448969115e 0x28b41f188aa92d3 0x28b614484cb1682 0x22bc4658b471255))) (q (q (w 0x25a4306860b145a 0x36c24b4c31d0512 0xe4041827506de 0x37a406880cf013a) (w 0x57451f860d003a 0x252c4b48719143e 0x38da041c2991216 0x324439f88911e72)) (q (w 0x162c2bc80830512 0x3f543cd898f0b1a 0x319c4bd89150dc6 0x3c443784083931a) (w 0xa3c48040cf9c0a 0x52c3b080688f37 0xa546e085a50e4a 0x36245908ccf052e))))))) (q (q (q (q (q (q (w 0x204c40e875f1072 0x132c51588971136 0x15e44938c630a8e 0x252c4ad80c312e6) (w 0x20a23b0c9150106 0x170c3b0490b80ae 0xa3c754476192f6 0x1b9c789898e92d3)) (q (w 0x1c5c37186d90c16 0x23b4371898f1fca 0x20e3b0808312f6 0x7b40f482470389) (w 0x20e041898c8ec3 0x263c49c888f1305 0x1b6430586e7124e 0xf4a36cc94b0e2a))) (q (q (w 0xc5c7a68a370dce 0x1b64493898f1312 0xf4e48a897b0dc6 0xf1236cc60b0db9) (w 0x29d42f48c7707ce 0x34245a9488f8b86 0x29660a385a4945b 0x1f5e34c87d7070d)) (q (w 0x3d0a446c3e31119 0x132c4dc4a9b87ce 0x2d1e149872c9373 0x20a52dca5b0de9) (w 0xb4a041c6c90dd6 0x37b44c14c9b949a 0x25ec4b989891272 0xdcc72c4ccb9742)))) (q (q (q (w 0x36c6665894a9a13 0x24944c38eeb11a5 0xb426f6c98111d6 0x2612724c2d3149a) (w 0x11a426349858dc6 0x9fa754c42b0852 0x3c4635f86b50496 0x1b72789c60d0db9)) (q (w 0x261437186e71fc6 0x2abe5578978930b 0x7aa580cb011229 0x9ce1398f438366) (w 0x326e0528c9b0631 0x213216ec2dd16a1 0x235448088971fd2 0x263c2a386f112f6))) (q (q (w 0x1b8c7a4484d9312 0x39741d94b518dce 0x341f984251e93 0x2c441b78019196a) (w 0x1b74072884d1f8a 0x25cc7a08659146e 0x2e84371894b0072 0x26143738b51147e)) (q (w 0x1bac06185950b26 0xb6452d40838106 0xa1c71d40c3850e 0x2616082839e909b) (w 0x20c3758cdf07a5 0x234c73a88ba87a7 0x25644a4893711d6 0x2c465c2898894b7))))) (q (q (q (q (w 0x2f425a8c97b1272 0x342401c4b858e2a 0x32d63088e4e97a3 0x125e2fb84970bf5) (w 0x123e249848f0be9 0x17ee2fd8e4d0be9 0x23b446a8d991179 0x24c271dc94b1272)) (q (w 0x95c3454e4f990a 0x29344e985f69ceb 0xa41a949d38bf6 0x393e6fd8e4e86a7) (w 0x3d364c48b2f11a9 0x6144634fc5924e 0x9442fb4fd58782 0x91c2fb4251849a))) (q (q (w 0x12642fa4fe38496 0x324471d4fe5892a 0x2ae655c80389c77 0x58a7f7cbc11729) (w 0x219c5ca4ff59f86 0x24dc1eb89709fef 0x20a21ebc92511a6 0x6dc76a4bb19762)) (q (w 0x37263428dc89dab 0xb9c047885115e9 0x1a5a428c3e30346 0x212434d4af59a0e) (w 0xc5c44987b89093 0x20746a985088f73 0x1b72284c8971442 0x3a5c4c8889381ca)))) (q (q (q (w 0x28d26a9cd1300f6 0xc9c0614e979082 0x3fe617688a08187 0x17e26b1c5c51ac5) (w 0x5441ca4ffb836a 0x18b465086ca9ffb 0x386e70d86ca9943 0x3ffe13c819103d9)) (q (w 0x400625486650d2d 0x17b44df835d1341 0x1b0436284d70cd6 0x23c57384d51792) (w 0x1b1418344d587c6 0x26867a3830a89af 0x2dee1da8b7b09e1 0x168a5e4c3f50765))) (q (q (w 0x3cb27a3c45b08aa 0x3d045228a210de2 0x84c4ea8d549e5b 0x52c1718da293ab) (w 0x400e1778e3c9b47 0xe6a139c01704e5 0x18247fd50059b5a 0x255c7a288fc9ff7)) (q (w 0x341e6838b0aa00f 0x40261dd8dab1bf5 0x8540e487e704d5 0x2bac34c89b5111e) (w 0x221c522886b138e 0x1b2c3168dff1102 0x23ec48747e78cca 0x23ee7028906911f)))))) (q (q (q (q (q (w 0x24a4dac6071b91 0xa1c58e40938b06 0x2bae1e08a968b07 0x32820fbc1f70c49) (w 0x24462b4b1d8cce 0x2bc262bc7530e4a 0x2f12504cc2f1412 0x18c434c4c2f834e)) (q (w 0x1f843c4463184ce 0x81e11182068f13 0x271c47a8fed0fcd 0x2a42111c6cb110e) (w 0x33e23f0cba1111e 0x1d1c3968c570122 0xb7c2c140918e96 0x7123f3c5c50b07))) (q (q (w 0x702447ce5102e6 0x19b46174c5782ee 0x244c7b18b66985f 0x21245a74ca1921e) (w 0x402e3be85069093 0x2202806c1510739 0x355a587c6cd161e 0xbfc4544d578c86)) (q (w 0x402444a500f918a 0x8d2804c62f15e2 0x188211ac6cd051e 0x35540fb447788ee) (w 0x46408b82c883ef 0x3244049895a8233 0x35562698d648127 0x9aa6b2c9af09d5)))) (q (q (q (w 0x8dc10a81ab1ae6 0x8bc01641ab82d2 0x40466b383d29ae7 0x16a402b813901a1) (w 0x20dc40a894b09da 0x105c0c085a8a027 0x205450187fb1066 0x405626689668303)) (q (w 0x3a8e03e8ea301a1 0x405e24684990b7d 0x32444a58fe70e4d 0x1d2c6348552a033) (w 0x380c150832f0fba 0x28842e28ad115da 0x29146fd817f0d12 0xa3402c82aea037))) (q (q (w 0xd6418d501d85ee 0xfd477e425d84ba 0x3bf6099837c8637 0x102620480090165) (w 0x407e0c681af03d1 0x1f82810c00d0166 0x260c4c687e19bfe 0xdc0198408a047)) (q (w 0x3bb40164409838a 0x55c2348eed93b6 0x5c5fe842b0852 0x7ac5268394a04b) (w 0x409e01b803304e2 0x7ac1ca82cd0389 0x14cc4b242cda04e 0x28d44bd502792ba))))) (q (q (q (q (w 0x2204522898f1312 0x1bd2814c98d0d96 0x362c4b2502b92ba 0x29f4815895912e2) (w 0x40b6440887f1442 0x25844b68d8b12a9 0x255c6c5896e92ab 0x20744aa8b6712c6)) (q (w 0x40ae4ae902b112e 0x40b481586cb1315 0xfe42588426a057 0x6d413881eaa05b) (w 0x276c7ef802ca05f 0x10ac21484692063 0x345fe83f500ee 0x1f7c04d813302a2))) (q (q (w 0x2ca04dc609002e 0x1bc2468a51149e 0xe41fc90250856 0x5c304902f0136) (w 0xb413b82cc8137 0xb367ad83c713b6 0xe481083f71ca9 0x1236005818d1532)) (q (w 0xe405982711e85 0xb3421483f107e6 0x1dc060848d1eb6 0x26c00b807b00de) (w 0x102404f8f748167 0x39440f5818d0366 0x409404d801704e2 0x7ac13e9028859b)))) (q (q (q (w 0x2a9c3b081c502f6 0xfc48108007013a 0x28dc166803907ee 0x26c00b80b3204a) (w 0x1b943709022813b 0x5ec7168a372052 0x1d8409982b50eba 0x5c04d80a30142)) (q (w 0x2ce04e815117fa 0x38b4059800b1cad 0x27401a80a302a2 0xada04ec09b002e) (w 0xb360c680b3868e 0x12ec2128ab10b71 0x25c44ae8b668813 0x2532246c96f12da))) (q (q (w 0x40aa3aec4cd0996 0x2ac47a98ead061e 0xb340058085157a 0x362c4188b24929b) (w 0x20c64a3896312ae 0x25b63ae902709d1 0x25b449d8d8b1279 0x220443f8a0314fa)) (q (w 0x3d4c24688310d96 0x109424e8e5d08d6 0x2c1668409129a 0x4d4308860f010a) (w 0x1092418c1332062 0x20c47ad83c71df6 0x20c6099903100ae 0x25044a28223127d)))))))))) (q (q (q (q (q (q (w 0x256a111c93b128e 0x25064a5898d1ab6 0x1dc418894d87b2 0x21400b815117fa) (w 0x194a418c09d0c22 0x252c4c6895b1852 0x36245e985a88ca7 0x362c1ec896512ba)) (q (w 0x29f44408a031ab6 0x1b2c444883910fe 0x256431e8d1a92df 0x288453e895512de) (w 0x2556365888110fe 0x3a9c2bd88191b15 0x12344aa896312ae 0x251c59b893c92ab))) (q (q (w 0x255624689551276 0x4e40ae80c1154e 0x21400b88311bd2 0x2743088e110c1e) (w 0x5744aa4831905a 0x5c5fe8aa70272 0x1844708860f010a 0x194a4b7c82d013a)) (q (w 0x2743088e11010a 0x25342124653905a 0x2744168611010a 0xdbc818494d802e) (w 0x293e25a84bb0072 0x252c4c6875d152d 0x194c527894d076a 0x25bc02b80770182)))) (q (q (q (w 0x384441880a1105a 0x1022329c09d0c22 0x3bc442144098b1e 0x133c44b896512c2) (w 0x2a3c43f86c1099a 0x1b2c19a8a971942 0x102438e89730732 0x6b401c894b131a)) (q (w 0xf1c7ad8167031a 0x2ff402b80772062 0x28c708860f002e 0x27423183b50c22) (w 0x32204c653105a 0x3eac016471d9326 0x2c1e381c51063 0x6b238ec0370e3a))) (q (q (w 0x3bb41e3800d031a 0x3040ab871d0072 0x27c04d80170812 0x102632980a3014a) (w 0xfdc21284b11e51 0x340c681ad0072 0x1dc06090308e3b 0x2ff40ab8eec9087)) (q (w 0xfcc2128efb1086 0x27c00b84090e3a 0x1132204c6530146 0x3a6c1d98461090e) (w 0x210e0ab8bfc890f 0x8cc0e2494d80ee 0x276c01681911f56 0xfcc2438425078e))))) (q (q (q (q (w 0x184470880170016 0x294416809b013a 0x2ba2119c94d0ca6 0x22045228f2d12ba) (w 0x1a1c24d858f0d96 0x6b401c8ba1131a 0xed474d8463157a 0x8cc006871d031a)) (q (w 0x384430780170cb2 0x194c41680a3013e 0x102404e86110136 0x118e374837c8467) (w 0x341e384431765 0x78c7d5818d005a 0x5c231827104a6 0x28c04f894d014a))) (q (q (w 0x8ce20482330ca6 0x10947d583c70059 0x102601b848b038a 0x165c13887131f31) (w 0x29400b84090072 0x341f983470146 0x2534119809f059a 0x2743088e110ca6)) (q (w 0x341f9850d0136 0x194c04f8233059a 0x10943078f488137 0x2aa477a83c70852) (w 0x2534166800d068e 0x5c04d80cd00de 0x1d748038910813b 0x2e844c182230fc2)))) (q (q (q (w 0x30a4059817b0dc2 0xdfc37283970e1a 0xfd41ec83471552 0xe46a0827107e6) (w 0xb34006815107e2 0x5c066806f00f6 0x408a111c09b17b6 0x32d40f186e102f6)) (q (w 0xfd41118a4d06d6 0xe46a0827107e6 0x345ed815107e2 0x334037807b059a) (w 0x3562111c09b002e 0x1b8c1118e8304a6 0x2741f8803904e2 0x341a38bdb02a2))) (q (q (w 0x26c066806f059a 0x14442cc409d802e 0x6340d680388447 0x5445548222835b) (w 0x3dd400b809b17b6 0x1bc5548599035a 0x2f6c0a88017019a 0x405454b42238136)) (q (w 0x2522119c98d1296 0x20e44b685a512ba 0xb3644088891406 0x384421283b50465) (w 0x309424a848b0c22 0x33403d80570446 0x2992111c09b002e 0x255c753896d0af6)))))) (q (q (q (q (w 0x1f2a119c94712c6 0x25b449d893d0a02 0x21fc1668a0314fa 0x123411986cb1102) (w 0xb36307823392aa 0x10ac0b983f10019 0x9f425b81eb1ca2 0x2aa41668233002e)) (q (w 0x334037807b00ae 0x26c5ed8139002e 0x3942119ca37013a 0x12c4016819104ee) (w 0x5c30483f90856 0x20c708436b929a 0x2aa4066807b0107 0x8cc1b5809b002e))) (q (q (w 0x8ce111809b1516 0x24521b5cf750a25 0x24044a584cb1e8a 0x18a45d08c2912b6) (w 0x934016830d08da 0x64415a8a4d1c9a 0xf64513876103d6 0x375401c8d4104e2)) (q (w 0x341fa83b10106 0x8cc0a881ad06d6 0x2aa44a6807b0446 0x2f6c00b80cd00de) (w 0x184416642b58136 0xfd404182b5059b 0x1ec02b8aa9001a 0x6b41b5809d0272)))) (q (q (q (w 0x88c5ed81510466 0x26c00b80cd00de 0x11a47ff802c856b 0xb3451384291d52) (w 0x18248178038859b 0x26c5ed8151002e 0x20c16643c78466 0x6b41b582b5078e)) (q (w 0x54404e82230466 0x15c03d806f0272 0x334554894d17b6 0x7aa041c09b002e) (w 0x263a04dc017111e 0x1bc006409d8a8e 0x39440d88196835b 0x5c041827d1e02))) (w 0x8b47f08fde8447 0x394401c81510446 0x88e00b902f04fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(9,123157383282747),(18,224855228514332),(24,222656339492894),(38,126033542186047456325828627),(40,116558635663509),(41,106663500800151),(42,873787398487720084),(46,37783101322572609461329950),(48,93091900048575592447320089),(51,12544222866021097578525),(65,905329640121639065),(72,31243054231885711940260636898297901523169381171228),(73,12618536833292333146143),(74,23576045938027306682605586),(77,574473698879455158262861996185),(78,138544975421525),(84,968380583385489559),(89,139101174407332),(91,13624737989),(97,4612100385330925314068),(103,114856217869494648656535611),(111,14351828114618972332050),(114,129758010237125),(123,13909408017268712341533),(127,129660688624812113319378964),(128,105563922063512),(129,633898146454499650953439420466),(135,9298154414233064259749),(138,29231214808626033813761762493379106538569716686866),(140,11437233557518980227103),(145,28714792440736857998065692),(146,129660762420795607546544150),(161,12986944728738600329247),(162,84627943612281336904228872),(166,1540282755446284355),(178,67707262354320913016799382),(183,11363464596172608692259),(184,1342132618984276011),(186,102266259726501),(192,56660310941868741843692061357165084712),(197,209465354575908),(202,14020390286112150356027),(204,11584848046354197815322),(213,3763424048353619796005),(214,873797844385079445),(220,7933005284634569138334),(232,120960574906568),(251,33070154573203964195338958588485237834499903291426),(256,7600900822769125843102),(257,1058459173606678686),(259,1053937981793280162),(260,8855491097761028186180),(261,9445818463005819003055),(265,1459212463790161989),(267,3992318001811002084079546990054010034137038866),(271,15680214383551335211049),(273,596757225156414555084433989785),(282,4464404832252842139670),(286,6369414459848786694579663816376346),(289,11437481256048577101871),(290,869297544702107805),(295,127006881996971),(296,127558852403371),(302,96717644530287048156061721),(303,563016477834649641),(304,4612194981814492168239),(305,96718677547956825762406441),(306,1612349146650714147),(313,72846340826355751168843929),(320,1080961229026295973),(362,855784545655709849),(366,93090424304546096995401753),(396,118210252169369),(397,8560329694428586860680),(401,11363487114170745593876),(408,22971952030670855738851356),(411,112163139592379),(415,106115020071065),(425,1135019818925662388),(427,8855301913036674564132),(431,1765453939111059511),(435,2877975834164675854366),(443,105565935583414),(444,14429970591),(454,873803341943267476),(455,6653254344321361949748314594312262),(469,128451984265228652957433923),(471,207274049880132),(476,56494157425063861239738686805641494546),(478,13135613073079688339529),(487,995405482033348757),(489,136904634491092),(491,5111721877711196084341933939236958),(496,13208364209366475857993),(514,963883583378350277),(525,13577312605488443564073),(527,77379849651506592546889925),(528,206724830511284),(539,1071984270166646959),(542,8781650092016235233475),(549,1053954476615459010),(563,1080994218401947820),(571,109411845445267746617696335),(574,1477241706377764937),(583,127558852665547),(584,122609439637699),(587,127558852665510),(618,487341180215430467547065320303931559436313),(619,11584929111147557642266),(625,126034132639500296744484900),(639,93694961127440391994794022),(644,115153652698023243884576793),(660,34156102471260893585268777),(661,16980582625),(662,3615976216347537866802),(669,1531273906789957709),(681,29017651170518961221894172),(682,37480242601799905119141916),(696,139103053717676),(704,12986944724889437282336),(705,4464553466435654311989),(720,60452932565286300966101042),(726,557140422709347577403647787169),(727,72846451614928575923609761),(743,10920972421984172711944),(744,1878059874593038386),(746,15385147558010427162674),(757,1612349146919657510),(765,1044962120969011358),(783,4612172460519766851664),(787,8818602124757169373347),(792,13577312605488443564077),(802,1711436585461260333),(808,139104127639708),(812,138554573168874),(813,145690525548574),(832,72846488535439421625344175),(836,195720250826797),(845,111225344864155832655814697),(847,72846599242925462586622112),(850,70730646814523108365762673),(854,8892398120349648781472),(857,4464526444837890195512),(867,235302065684530),(873,206716306726967),(876,16712081609),(879,140754200109225),(913,1711436585461309485),(914,213859441066002),(915,3984938119419493122068),(916,216058464321554),(917,126951526295940548000292908),(918,218257487577106),(919,220456510832658),(920,220457182003228),(921,224855362748446),(922,202868284817500),(923,563012082405703716),(924,29622077164319030540410921),(925,13023910282176974364720),(926,3547457),(927,227055728476210),(930,3252489),(931,213310356422684),(932,167680623869980),(933,217708402933788),(934,220457316237342),(935,222656205258780),(936,124825206806384765433315395),(937,213860246470686),(938,264946674347497482404600463388),(939,217708537167902),(940,129660910084843282132140099),(941,233103042428978),(942,119861129420883),(943,231453774987314),(945,3252501),(947,3350805),(949,3252503),(952,3449113),(954,3514649),(955,3547417),(956,56221691984918084860682260),(958,3514711),(959,3514715),(961,12101392913613734617113),(963,22971509232241996432949276),(964,2679077),(965,19949268479188917723349010),(966,3252519),(968,3449129),(969,3481897),(971,3547433),(972,3186987),(973,12214296627),(974,8634085116382598930465),(976,3383643),(981,242661032893111665791353634836),(982,3416373),(983,3449141),(986,1711436583582261277),(987,2629943),(988,1400688210837250107),(989,3449143),(990,105565599539261),(991,3547447),(992,3383611),(993,3416379),(996,3187007),(997,1540284404982276166),(998,3350847),(999,131954281685163),(1000,120960574922953),(1003,279807698323324831315656048672),(1004,4464548950739855573017),(1005,3416411),(1006,229254751731762),(1007,8560329681232299581576),(1010,3252549),(1011,4464593998832300646453),(1013,3187015),(1015,179775386009630),(1016,881445952768691939758376714258),(1020,3449161),(1021,3481929),(1022,3514697),(1024,3187019),(1025,96717644530287597978984473),(1032,544986138151632969),(1033,3449173),(1035,187475121897532),(1036,1544788004811014176),(1038,3449175),(1039,31133455808773400576704534),(1040,4612194960923368546345),(1042,1387144423317872681),(1043,16711999689),(1044,99517077930132),(1045,1711436584387567645),(1046,117110941851801),(1047,14698455232),(1048,61662338058802992224895112),(1052,3514721),(1053,11363757365882918445097),(1055,544994935116857380),(1056,3449189),(1057,7416460405278592147604),(1060,2292184663154737395370965915328553),(1062,11363577188362450542617),(1063,33249260510085932840009801),(1064,255045269985431156882185461785),(1065,3383659),(1066,3416427),(1067,3481963),(1068,3187055),(1071,8265096218101628436561),(1077,3481969),(1078,37782916629923850497703956),(1081,113812272791734),(1082,4612194957624632320041),(1083,118210252169363),(1084,14295793821),(1085,7859249834636969795720),(1086,7859249836836194402440),(1089,36573585135081779057991705),(1090,1612415122651021382),(1094,812122821726079749789688602649),(1097,136905037144261),(1098,195720318378052),(1103,1135024768069632083),(1143,102266796671027),(1149,114855775120615281863065665),(1153,864793395117137981),(1157,99517077930005),(1169,37782916801083178608140338),(1184,1117010369559707670),(1193,633898146676459625116834734236),(1198,1008926177526521949),(1204,255045270243748639153852997687),(1218,9445602263833278390421),(1224,117111143178393),(1225,99517145047188),(1226,118210789040281),(1227,544989436484976690),(1228,33852800929542432855785502),(1229,4612194975768520573001),(1230,215509513912350),(1231,2877989338365145890834),(1232,52177918696914427649436388845980712978),(1233,127008492937417),(1234,1711436585125814325),(1235,1711436585461358645),(1236,3383607),(1237,382843905034723349),(1238,4464391319804625436710),(1239,3136257270044453732370),(1240,2804202360970796040210),(1241,25692477869176789232009237),(1242,1121525515335098537),(1243,216059135492124),(1244,3468402264857574424596),(1245,1878051627853299732),(1246,93695551328666912121307177),(1247,93694961032856553415655449),(1248,3481957),(1249,3984938122718229372978),(1250,12544632746364417777715),(1251,3481959),(1252,113262516879511),(1253,3088741),(1254,131405465510046),(1255,3579078225700204445769),(1256,1630365194897940522),(1257,1044962120968954014),(1258,3320792278522405650501),(1259,1342104578082299938),(1260,1531274456948449353),(1261,112163139592373),(1262,195720318345252),(1263,1603335349118509092),(1264,3383655),(1265,1603407919570575428),(1266,20737630264),(1267,1540287703517159503),(1268,1040449724912951465),(1269,108211478892380371997573199),(1270,4464440851153048338457),(1271,127008023060630),(1272,544992184458739750),(1273,544996034964029478),(1274,139104932921537),(1275,13909205359683929710617),(1276,195719982514212),(1277,1711436584387829820),(1278,3088753),(1279,23958855736),(1280,123709756711108),(1281,3416405),(1282,2793801),(1283,107597534220988089853354004),(1284,481938492147515469),(1285,1607831801718931476),(1286,16980582593),(1287,3514709),(1288,139101912703165),(1289,27918278712),(1290,14020579443897663463516),(1291,4464494916890578583572),(1292,9445818439364976648352),(1293,33249260510082084213694514),(1294,127005875314838),(1295,136904768757953),(1296,3416445),(1297,3121529),(1298,563016480049299512),(1300,120960574922947),(1301,1711436584052072507),(1302,34156213174254879254159401),(1303,9445818439365110866080),(1304,9445872482560639410336),(1305,932357836096700611),(1306,1603350194404778020),(1307,16711753897),(1308,25569468472),(1309,3449209),(1310,1040453574143320214),(1311,136905372541121),(1312,4464440851152175808532),(1313,139104396091548),(1314,3416421),(1315,12618036865013413126166),(1316,140754200436967),(1317,4464548966684787482649),(1318,113262516822174),(1321,106115422937238),(1322,196819494158374),(1323,1612349146651091017),(1324,12986944728738600034329),(1325,623986465153501347355651407996),(1326,77380587593332631518388400),(1327,6936790977129120153673),(1328,1035941177416278213),(1329,102763159162152673310318617),(1331,12765583798754507153434),(1332,12987016787982039982112),(1333,11585118262331840045082),(1334,106115422920868),(1335,7121298999746925764768),(1336,1711436585461309493),(1337,1711436585461358651),(1338,13208364209366475923529),(1339,13208377722364716834889),(1340,864788446912536744),(1341,89464679944441726964629529),(1342,3383639),(1343,12281241623),(1344,4464526443737237594137),(1345,544986138151632964),(1346,130857386434599),(1347,12986944727639021772832),(1348,1085495069049020623),(1349,999917328669417622),(1350,8302003217603054985369),(1352,3407993),(1353,3121273),(1354,2793593),(1355,544982289659494420),(1357,1612349146651091011),(1358,2924665),(1359,9445818439365111021737),(1360,9445818456959310553295),(1361,216059739791394),(1362,8781695141206379913374),(1363,139101174407316),(1365,9445602263833278406807),(1366,84627500849882925092773908),(1367,107603696140611235883851812),(1368,121510263562434),(1369,968387181864665239),(1370,1067481769648562348),(1371,1139534415682609309),(1372,8892375605648972603550),(1373,8560329682332281020552),(1375,32342123319906909152313362),(1376,68623626614880074489707731788935872571),(1377,3984938123268387938377),(1378,3984960641266122113097),(1379,1135006073419169829),(1380,9335137999663073337517),(1381,4612172463818503004233),(1382,114855812059152071080288309),(1383,4464526443738177142804),(1384,208915598762076),(1385,12618036868861838114889),(1386,1603340847549161545),(1387,102763306790157804699557913),(1388,213860850753570),(1389,207266331328604),(1390,206716306628633),(1391,1071983718397690025),(1392,11363739320698083385380),(1393,11363460092572981239833),(1394,11806208971939237896224),(1395,12617964804669589348377),(1397,544982289659535380),(1398,208915598762044),(1399,12148047893),(1400,195720251088973),(1401,3136320333084090449948),(1402,1607847196761096272),(1403,120960574455877),(1404,117107921231941),(1405,9335137998564702781628),(1406,11437373174605591011353),(1407,1711436585058926652),(1408,4543735176414825744601141123801144),(1409,1603350193397932105),(1410,959370086870974617),(1411,206716306530329),(1412,13208904702351500918822),(1413,13577312604388260913200),(1414,13577312605488510935113),(1415,8855491066420986871864),(1416,13135162713118159315017),(1417,1535796199658586172),(1418,4464382312605236363284),(1419,195720318378020),(1420,1044962120432017571),(1421,1071983718196240547),(1422,544997684500103247),(1423,66527702040612),(1424,1531274456680013844),(1425,544989436686442532),(1427,106389641527147773230243913),(1428,1531274456680013892),(1429,11364045560524539576356),(1430,1531277205727518793),(1431,13577312605488510672937),(1432,12617996332616565317657),(1433,4464526444837890097172),(1434,195728975347748),(1436,12986944728738600329241),(1437,4464364296557258154004),(1438,89464679908407982143356936),(1439,11363464596172608708628),(1440,3615985224646304251954),(1441,1612349146650828835),(1442,968374535937269896),(1443,1787965339641208866),(1444,3449191),(1445,195720250949668),(1446,12987016787982040137801),(1447,13208364209366475661353),(1448,13135162770849029660757),(1449,1603340847884443689),(1450,14295400517),(1451,14294753301),(1452,195728774242372),(1453,3121505),(1454,563016481123303480),(1455,959366237170901128),(1456,93694961001328056549556249),(1457,873797844787806359),(1458,109416642166248084786135114),(1459,68727597834332),(1460,563016481458847800),(1461,1711436584052023349),(1462,12617996334815924117529),(1463,995364245246713912),(1464,1711436585461702748),(1465,8302034753246813757629),(1466,1603343596931948585),(1467,16712081639),(1468,1071984270166532259),(1469,959335448227749957),(1470,106389641527147772022104089),(1471,1477227412391010374),(1472,12101573072443377524806),(1473,1531274456545697812),(1474,136905372737705),(1475,1657393389933281360),(1476,851249057170686008),(1477,1891580569482674205),(1478,1715915443392790536),(1479,16712081601),(1480,136905372786881),(1481,4612194985665668808784),(1482,13577312604387119996969),(1483,195724143591527),(1484,1540340484101824594),(1485,11363464597822077575204),(1486,128656686538949),(1487,963886879764799528),(1488,15705358435),(1489,106389051217826614434390085),(1490,11437274092115052650534),(1491,11437445232199628939305),(1492,633898146676441619514552549552),(1493,8633941019887496151101),(1494,1794106),(1495,106115154305177),(1496,7822234731155253559442),(1498,1157531219791372454),(1499,139103322218668),(1500,131957302050973),(1501,1040435979809480854),(1502,127006345191593),(1503,167680758104094),(1504,3121521),(1505,37783101322573157069447209),(1506,196819964190758),(1507,72846562326919315621159088),(1508,1040442578087477443),(1509,981901272838471763),(1510,1058459725174702275),(1511,208919893876844),(1512,927844339857825950),(1514,3800443657084633423922),(1515,14430027871),(1516,1711436585126076507),(1517,905316444572688534),(1518,13577312606038266601520),(1519,12080996517),(1520,11437233557518980358191),(1521,22971951976621062603735068),(1522,9445818464106941358256),(1523,195720318345284),(1524,14020088508102268690485),(1525,1878060424416108612),(1526,1540282755714834502),(1527,11363613216609780801565),(1528,93091900048575593386844185),(1529,1711436584051974173),(1530,1711436584387518493),(1531,132507057873052),(1532,963886874597425235),(1533,563016481123041336),(1534,905316444572688532),(1535,8560329699926614810820),(1536,72846340934452039373889689),(1537,9445818463007429746864),(1538,9445818460807802511536),(1539,9445602263833278390425),(1540,1071983719337287846),(1541,96717644530288698296016921),(1542,15704498285),(1543,737338),(1544,3984978655114875707442),(1545,1035950524204638402),(1546,1085498367583789254),(1547,1135019818925662394),(1548,123159933067357),(1549,1878059875398467634),(1550,819747501359702073),(1551,117110941851805),(1552,34155733437280435375947804),(1553,96718677547955176495046704),(1554,1044957722989633672),(1555,11437260581316170539046),(1556,123159933796447),(1557,1540282755714834454),(1558,1531274456545771597),(1559,1612350795918270511),(1560,6166585413865649138679527527186440),(1561,22971951954095916701679640),(1562,10921224623563372568584),(1563,1603340298128564265),(1564,1878054926186668085),(1565,900822185760301114),(1566,2072682),(1567,2072675),(1568,152287461081116),(1569,27505866598602031528951835),(1570,139103322153108),(1571,6653437517734143567478510691098649),(1572,1008921229187940551),(1573,111225344855148633401073705),(1574,56498437082824244556181539837693886484),(1575,2679109),(1576,8302003213204337139848),(1577,479133691420902080673191778141755505082393),(1578,178675874381854),(1579,819750801170038951),(1580,1878054926790713394),(1581,122060220588185),(1582,126038375449184045097173028),(1583,123159329726664),(1584,64379764447928394629660708),(1585,1794172),(1586,98966449619093),(1587,1884259),(1588,218259165700130),(1589,213860716535842),(1590,120960574849045),(1591,1085498367583903945),(1592,1085496718383702214),(1593,1603340845535633449),(1594,9445746396615687774357),(1595,1657386792662081613),(1596,12101424440460393652249),(1597,9445737374571684036767),(1598,93090424430653484034334749),(1599,11363577187812761837597),(1600,96717644530287048760139807),(1601,1540282755446382614),(1602,1603340846676647972),(1603,886454532439454422123831173156),(1604,1040449724778659998),(1605,138554169327684),(1606,1040449724912951449),(1607,105565330595899),(1608,14363033683),(1609,102266125508775),(1610,12101446958458664722457),(1611,11585118260682169860122),(1612,128654940856372),(1613,968387181864534169),(1614,1531274456545533971),(1615,1603343596932210761),(1617,1747465382211977244),(1618,208915598319661),(1619,1540282755445907475),(1620,99135717566478937183559705),(1621,77380144848956864553558189),(1622,196271215050812),(1623,25390246315180194898550802),(1624,208915598368813),(1625,1603350193733214249),(1627,127247560041142858834845721),(1628,1071983718196240559),(1629,1585320401457225760),(1630,104575662488404121520398365),(1631,12987016787982039982109),(1632,99136086609449551277662233),(1633,12544222867120810532893),(1634,128106796474565),(1635,72544109475046431921832072),(1636,1540282755446382662),(1637,8855491124152260690005),(1638,486442641329258546),(1639,1540282755446251587),(1640,14295793685),(1641,123710025162926),(1642,1896077572711030825),(1643,112163609436357),(1644,633898146602654643219580125360),(1645,9445818460807668277424),(1646,14056842373115293614154),(1647,16711950529),(1648,1342130966160039973),(1649,69521056871586679282237592),(1650,77380144857966262831554733),(1651,810733705035440277),(1652,12765570287955625025562),(1653,8892344074404200194208),(1654,14765695045),(1655,1076486768202145989),(1656,8486506694834220736662),(1657,1085496718383702182),(1658,864774695164502069),(1659,11363464596172608577555),(1660,11437233557518980341782),(1661,229253677752355),(1662,231452701007907),(1663,132506654728361),(1664,77379554481075716596400280),(1665,11363640238757300838436),(1666,15532644931812305838116),(1667,13171484234766650777648),(1668,102816619552937),(1669,1603402427918024807),(1670,563009331411722281),(1671,4464621033075992297528),(1672,1896069325300359218),(1673,120960574726297),(1674,139101912670389),(1675,138554371817629),(1676,117110606307481),(1677,14020507397294648033377),(1678,130304745840813),(1679,1008928924963709084),(1680,209463542431794),(1681,3136257265096450080786),(1682,25692219556208013668950034),(1683,102762089260012943863881765),(1684,8265006121922510094472),(1685,13135613063733839470612),(1686,26106159122),(1687,67707778863150578502148247),(1688,14314907612571175788578),(1689,4464598508477295796265),(1690,12986944727638283100185),(1691,6896781869252390906636369075257364),(1692,1085496718316462281),(1693,762599174861357561160967536676),(1694,4464553468634811793458),(1695,68727597793340),(1696,869295345141883030),(1697,14021056788617881100317),(1698,1531271707766693965),(1699,1531274456948449300),(1700,4464494904794943995929),(1701,54709944536219619337011256),(1702,36573621997040880392273975),(1703,15237262836703147900950),(1704,544994384287301682),(1705,1121516718034165913),(1706,12618009845614806229017),(1707,1711436585461522509),(1708,9335137974922853712041),(1710,4464503924089967542294),(1711,14021128846211247677481),(1712,8892344074403931758751),(1713,4612194984015327305769),(1714,841824919413230137012828405778),(1715,16711999657),(1716,11806208975238511042597),(1717,1531292598890307604),(1718,1711436583985127484),(1719,7140240110045289810226628444880928),(1720,831994842449487004186045874184),(1721,130305819451548),(1722,1878054926387961875),(1723,11806208974138999431207),(1724,8302034753246813757599),(1725,1878054926186618899),(1726,1445724207110955067),(1727,1076486766054400162),(1728,103366241132713),(1729,968380035307593881),(1730,1080969476504428716),(1731,594281041407439254392038260872),(1733,1540284404982276118),(1734,213307940339721),(1735,77380144857966264442429647),(1736,195717969240100),(1737,1711436583984922653),(1738,10920765256401179451430),(1739,12618036870511374032969),(1740,3136315827835799674905),(1741,1085498367583641769),(1742,1711436585058967637),(1743,208915598417965),(1744,6815701749346197538292087801585689),(1745,84628386433223247282774036),(1746,1387139475112747028),(1747,1040437629345521833),(1748,1139516820744839325),(1749,2804202359321729925138),(1750,1008927823371681944),(1751,1139515721300426910),(1752,8855491124152260788424),(1753,1630365194897940554),(1754,4543806986609470246422481086881928),(1755,1080969476370210990),(1756,66527030820914),(1757,66527634800690),(1758,130305551278274),(1759,215509111209993),(1760,12986944728738130567197),(1761,544997684500004920),(1762,8892344074403931758752),(1763,76473450484245892672528553),(1764,1058473471284469929),(1765,544994935116832809),(1766,9445818456959444811977),(1767,4464553468634677575730),(1768,1085494518890553545),(1769,1013430326977274009),(1771,15906611389),(1772,8855513644347206090934),(1773,1878060973500547109),(1774,130305819582628),(1775,112162871140533),(1776,954870333856481429),(1777,1035928530884771990),(1778,122060220588191),(1779,77380144857966264442167465),(1781,2924887),(1782,623994323982949552891488075886),(1783,66527702114372),(1784,14020088508102268952661),(1785,1711436585126027349),(1786,563012082405703748),(1787,14462751801482010001480),(1788,14646948997100780822546),(1789,195721459228708),(1790,66527030706212),(1791,66528037658660),(1792,1657386792527847503),(1793,195719647174733),(1794,1711436585125814331),(1795,1711436583582212125),(1796,94569275646117),(1797,1711436585058967643),(1798,12617949221),(1799,12147204133),(1800,2031835),(1801,113945058964857730441420825),(1802,841875396936855634204349661252),(1803,34155733495842075348115481),(1804,878300893853974677),(1805,66527702081604),(1806,188572821504050),(1807,195720317820963),(1808,6652907677583645515864133500911624),(1809,4612194979067860787273),(1810,11437233557519181594646),(1811,116561924366499),(1812,954862638013374616),(1813,6491123774564741343056225133461536),(1815,104465886945443),(1816,11476992165),(1817,1540314092198912087),(1818,4612194975768654815305),(1819,1711436585125765173),(1820,117110136406169),(1821,7896161336631934386328),(1822,4612172439626495467540),(1823,810737553594581141),(1824,118209782268057),(1825,1878051627987542084),(1826,14020088499305101926459),(1827,11437247068867953737750),(1828,113261979877526),(1829,1044948926493917320),(1831,107603031922717144818294820),(1832,8560194570494699405465),(1833,1044962119962255526),(1836,104465886994601),(1837,122060220391577),(1839,102265051635863),(1840,1080966173539803194),(1841,837768498012176421),(1842,4612172461069388365874),(1843,878301993499820183),(1844,14020606465495427686492),(1845,4058770141606545367113),(1846,127006345191599),(1847,1004412131129745566),(1848,1008908583193346100),(1849,873787398823288983),(1850,1080995317913600191),(1851,4464553463685130420279),(1852,9445818439364976681120),(1853,77380144848943669944123561),(1854,8892344075503913148569),(1855,88255385108873683681992741),(1856,72846562344937564031951017),(1857,8892235963821471350937),(1858,122060220784841),(1859,633893310382813289848211964053),(1860,963877533245440151),(1861,119860459299015),(1862,136905372475561),(1863,123709890928812),(1864,819742003801809045),(1865,8191322742713088147605),(1866,1603343596663513133),(1867,1896084170183860260),(1868,76170481055981100927983769),(1870,10330604554030355259400),(1871,11363487116369768685587),(1872,2072666),(1873,959366236969574536),(1874,121510733455532),(1875,9150593986731289845845),(1876,72544109475047531433476232),(1877,12544200348022960726045),(1878,103366241099939),(1879,96718234970215894479085593),(1880,8892398125847408255189),(1881,8633941001195530043449),(1882,1693459025222631545),(1883,959378882359926933),(1884,4464548965035050205204),(1885,76473450484245342916714665),(1886,72846562344937562890952873),(1887,6936791017816621072532),(1888,123709353722004),(1889,1878069771338784859),(1890,10256777044239291965461),(1891,864795043109781656),(1892,1711471770639016027),(1893,633898146676441610717519790248),(1894,132507192058014),(1895,131407411994782),(1896,113262651236535),(1897,69823399142077063520346248),(1898,127558852468905),(1899,132506654793897),(1900,5192891137763990203152342659432608),(1901,1071983719337189542),(1902,123149664657433),(1903,96718677547956825762471968),(1904,1040449724778561682),(1905,7121231435306550722696),(1906,1157548814259364036),(1907,14295793757),(1908,959374484850278546),(1909,4169459615445604016169),(1910,7527140876318724554900),(1911,14294949957),(1912,124835942883499305475727394),(1913,9445818456959444656288),(1915,563016481458626613),(1916,918840439003775129),(1918,860289795624386711),(1919,4464382312605236477972),(1921,9445602261084499468448),(1922,9445602261084432310432),(1923,1153045213423902880),(1924,1925210),(1925,1612347497383321641),(1926,871594416043363449824990142472),(1927,864779649611399319),(1928,633898146602654634422681567400),(1929,16712081577),(1930,66527634685988),(1931,9298240005711365873700),(1932,3080440),(1933,544982289659494429),(1934,12544794894100998365252),(1935,810731503931039785),(1936,11585118262331840045098),(1937,2580791),(1938,25234964536),(1939,8191322743263917785246),(1940,112163139526820),(1941,1080981572541087827),(1943,90717830266948),(1944,123157786034344),(1945,102265185853589),(1946,1711473419906547771),(1947,4464494916890578559001),(1948,16107151469),(1949,72846562344933714600403120),(1950,1711496516295360637),(1951,1711506412571197652),(1952,138554573144173),(1955,1585320401457225797),(1957,195729177788484),(1958,13577884594527158501441),(1959,1711499815500619836),(1960,105565196853305),(1962,14020660535082456973498),(1963,9298240005718077505736),(1964,873798943896707223),(1965,106663500767381),(1966,968382784556253333),(1967,756688308402659385),(1968,100067638714425),(1969,9298167936026860560442),(1970,105565600006207),(1971,13577366650333441122352),(1972,1035950523265114306),(1973,927842140230459543),(1974,52178243255081260601996605983754985491),(1975,810731500172943415),(1976,113262651170966),(1977,16712081633),(1979,940910600817609879935061016701),(1980,122610245099694),(1981,1909658199104921660),(1982,8892344075504718577857),(1983,1603350194001715241),(1984,9445818463006825767088),(1985,12618036868861838139465),(1986,15052921508301967499330),(1987,138554169589859),(1988,13135135721761327120452),(1989,1603410125640269892),(1990,8892344075503443386521),(1991,229260322119787),(1992,1603350193397997645),(1993,5192893616666457123424463413010607),(1994,13208364209366475874383),(1995,8892344059559652171935),(1996,9445746381770938777753),(1997,8892344059559652171936),(1998,14316384837781590286364),(1999,102816485318825),(2000,841827035144198526891679121442),(2001,72846082585455016682102953),(2002,102761830983068566870712357),(2003,968380585264734377),(2004,36573142359167619555549221),(2006,954852741670437013),(2007,1139543211641413805),(2008,1860040527677186101),(2009,3449080),(2010,76473450412166856815542425),(2011,1794154),(2012,918840439003750556),(2013,762637562979068767858810331186),(2014,1049459123996237977),(2015,1914156297684844614),(2016,106115154436265),(2017,12148023453),(2018,13577884607725190365292),(2019,66527702081572),(2020,851275448671584392),(2021,1531274456545517588),(2022,126456052408487),(2023,1153060608667254845),(2024,881516070650818640474148347932),(2025,12147007509),(2026,7379454280955094016037),(2027,1914091971288031279),(2028,93096623032126379175354388),(2029,77379554490089513994952861),(2030,8080633278769701126292),(2031,7121298999746791547040),(2033,127558852419759),(2034,127558852796623),(2035,14228717637),(2036,128650444660839),(2037,99517682000020),(2038,1612347497383387183),(2039,14056927950303568338985),(2040,8523364145387386757278),(2041,139104932995241),(2042,1008911881795281054),(2043,15348200035463236952105),(2044,6198790591647723200536),(2045,8781690621113876734121),(2046,7121298999746992791705),(2047,8892375578158967365768),(2048,111225344855154132972740681),(2049,37782916652443497901793300),(2050,5192851522472700311601660032172184),(2052,881451091072499805440369197074),(2053,1932092074401251350),(2054,9445602264932790034585),(2055,7084306412612870471737),(2056,136903896236201),(2057,1049837232027758277897650569284),(2058,14630428755),(2059,1153052911347556512),(2060,7896161336627101974548),(2061,15385147566257502584885),(2062,11363739314099469885459),(2063,8560113508450185797768),(2070,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b52119cfd309d5 0xf3427d42b58c0e 0x346403d87051a2a 0xdae2e987dc859b) (w 0xb7c1e3c2871b9d 0xfc620e801c85bf 0x1e1a204cea7128d 0x1a6470f82150392)) (q (w 0xe8c1f5441d93ba 0x121e29c8a5888c7 0x18144bd81851469 0x61431e8d04891b) (w 0x14066cb896689f7 0x2d2440e87bb09a9 0x1666372891489ab 0x174e1938311131e))) (q (q (w 0x277c0c28b8511a9 0x194e4a588410b86 0xbb40c28d0313bd 0x1ebc4208b8511aa) (w 0x30f22e9c5d31296 0x21044a58687993e 0x1c76370898e8e0b 0x171c0c389b309d5)) (q (w 0x17742f286c10b92 0x1c144c783bd0c7a 0x252c40988411312 0x287a382c40b1fce) (w 0x194c493897b0bfe 0x1c722e9c7050ba6 0x171427389830a8e 0x3fcc4c746538d82)))) (q (q (q (w 0x277a3b0c4e70a8e 0x174c4b986531082 0x204c4a5840b1fce 0x133480889668ca7) (w 0x61446a87611296 0x1c142e989730ca6 0x102c7f3894b1026 0x334415745d39f66)) (q (w 0x31cc2ef83b50d86 0x21040c287af0c7a 0x23545ba89830e3a 0x21045bb8d671312) (w 0x34444b346538ba6 0x34c09e80fe8e0b 0x2f8c3d187250ea6 0x1a5c34e866b04d6))) (q (q (w 0x226444d84a910d6 0x249c38c86f912e6 0xaa415383b70db6 0x2f9c6178b0302fe) (w 0x25ec2e18a351d2a 0x210416d88d51ace 0x14c44c7863d1692 0x2f8c39a869c81a7)) (q (w 0x13dc02b82ad065e 0x1b6c38c89730952 0x2f9c6178b03076a 0x25ec2e18b531d2a) (w 0x210429880d30ca6 0xa1c2e98b490f5e 0x34e4c7863d124e 0x2f9c46a8d6712f5))))) (q (q (q (q (w 0x34c27883b518e6 0x263c2e988410c7a 0x3fe5c7898881a7 0x2352069c92701a6) (w 0xc9c15581851e26 0x263c3d780d305b2 0xa6451d8421050e 0x3da428840d38582)) (q (w 0x3ba402780090a1e 0x15bc1e8465389ee 0x3a4405784f50012 0x1be6678850e815f) (w 0xac66286fd09e1 0xed47738ba28dfb 0x2d2441c88950bd2 0x1a5c434886f1082))) (q (q (w 0x12a44c18fe90c5a 0x25cc49c897b0b86 0x14342bc86e11312 0x2f9a37ec70b0dfa) (w 0x12a47f4862d15ea 0x25cc49c897b1306 0x13c41da86e11312 0x181c38586fd0ae2)) (q (w 0x1bf636d8ff30c22 0xac03f8007032d 0x4d4057407f8052 0x1b72057c5110a1a) (w 0x49c0b146fd8dfa 0xd47484107820e 0x143a093c6f914c2 0x323c61347358b22)))) (q (q (q (w 0x249429e89188ec3 0x1eee3ae8bca8f5f 0x3c423f0c53d1915 0xf0449b488f897e) (w 0x25366b584eb127b 0x24ea4aacc0d131d 0x22da3aec7bb0eba 0x14cc4b347bb8dd2)) (q (w 0x20bc278493b9296 0x25b6375896692c3 0x25be414804f1761 0x2422513cc19131d) (w 0x247c47b88b315fa 0x29463748982949f 0x394c1674a5995a2 0x206a547c1bd14cb))) (q (q (w 0x1bac4b24a999c86 0x2a3c0c94aa99226 0x1e763ce8920957b 0xc12574c6e9120d) (w 0x11bc2ba4af583e6 0x3a8c6a989911a26 0x2cde01f85d4964b 0x1a41518d2d0fb9)) (q (w 0x1d1c3988765166e 0x139c10e80f908ba 0x280c2668d6d0de2 0x272c6fd42a39442) (w 0x1c6436f49cb8da2 0x1ec274894a8dbf 0x4240af4b3780ae 0x3b320afc5b70b7e)))))) (q (q (q (q (q (w 0x2e8e4f78c6f0146 0x3fd25d8cd7d1845 0x2ece5a283190256 0x334068870d1a5d) (w 0x346751807b164a 0x13a2592c2810729 0x4d42884bcb80c6 0x17ea5e9cfe50bf6)) (q (w 0x32617c50b026a 0x27e051809f1572 0x252a647c4010a1e 0x1f4622409d813a) (w 0x1f3c0f14ca19486 0x11bc27a4bdf97be 0x1c82668c4f7196b 0x33c636d86dd0c1a))) (q (q (w 0x31c2682c4bb10f9 0x183c5e34d118bfe 0x183c2154d2f84fa 0x198c3144d5b8982) (w 0x36262bc8a4a9afb 0x3882141c22b0505 0x18e43784dd5801e 0xfc428946398a9e)) (q (w 0x2ecc72080a503be 0x18f45ec41df8dba 0x268c6128ea887e3 0x13c2289c3fb0c0a) (w 0x1a944c44bb388e2 0x286e2698a1a8d4b 0x2e4e25485371725 0x2945a2812d02c9)))) (q (q (q (w 0x32ba096c01718b6 0x46d282ab01f2 0x11bc74c416582fe 0x344a657cd131322) (w 0x5ac3c34de99d4a 0x1f14182853f13be 0x18dc187852d1382 0xf043ad875f0c6a)) (q (w 0x1d6e2668c1114be 0x7023afc07b1889 0x31d468041c182e6 0x31d600b8d5a8f8b) (w 0x323e5448c8f0a19 0xb26adc28f1aa1 0x13c427a83cd00fa 0x390e1fc8c149c5b))) (q (q (w 0x33ca726ccd30a29 0x395e0db8e558c06 0x2f6a626c0fd1899 0x324c6794e5d82ba) (w 0xcdc1b6839a9d33 0xc3c7cb892686db 0x249a74dc6f31c0a 0x1b4c210894b183e)) (q (w 0x225c3fc8a3b16fe 0x17d448a83d91d36 0x24e467f80390dd2 0x127425c84c1131e) (w 0x1af4315864b17ee 0x180c33c898d0d6e 0x1d82369ce571202 0x263c48a8c230f6e))))) (q (q (q (q (w 0x249c48086e10dd2 0xb9412d87b78336 0x2634369827d124e 0x1ad2369ce571202) (w 0x17da5bfc64d097e 0x1b4e33c86030da6 0x252a74dc6e91229 0xb943db4ea58a7a)) (q (w 0x96c72b8901124e 0x1ede33c86030bee 0x3a663748e990c51 0xc123dbc71b0f6d) (w 0xa3c18b87611e46 0x18a448a8f6503de 0x249c4808e8b0dd2 0x66c33c85f5131e))) (q (q (w 0x1c3c38d86e719e6 0x3a6c3dc876083df 0x33cc0cd81ef0c56 0x1c3c4c782e50c06) (w 0x395c480871b124e 0x1ae20f7c98d0da6 0x1edc0f7864d097e 0x180c33c898d0da6)) (q (w 0x1ae42308e9883df 0x118633c802b0c9a 0x357443f86c51a9d 0x256c175808f0daa) (w 0x130c1118c6f117a 0x66c2fa83d90912 0x19e44c686b91caa 0x11840f78e571202)))) (q (q (q (w 0x3c72369c60304fa 0x2f6478447b79fce 0x263436588811442 0x1c7c369862b12e6) (w 0x1b4e370898f03de 0x288437389fb12cd 0x245418b8c230fa6 0x263c37489271202)) (q (w 0x249c12d82e50dc2 0x19e44c68de70d6e 0x25cc72b89010c06 0x2f623dcc6d303de) (w 0x1bc44c74c239472 0x55c4ed8a189a9f 0x3d8417288bd124e 0x27272ac90105d6))) (q (q (w 0x1bc449388ed183e 0x22045108e051c6e 0x1ba448a8e551e4a 0x192c3268bf7131e) (w 0x25cc36987b90c56 0x7be4c68e5703de 0x53a369cc1f1f71 0x11cc278414f8f02)) (q (w 0x1ee6369878188e2 0x27d272aced11779 0x3f9c1d74e998c0e 0x1714147875a9d4f) (w 0x258c4a38911126a 0x1d6e14c88fd12fe 0xbae45e82eb1201 0x171449883c11285))))))) (q (q (q (q (q (q (w 0x22045228b1f0bca 0xe5c1aa875b0d96 0xd1c0e3860903c2 0x1d6e3718e9902f6) (w 0x2045dc8fc31431 0x1ee41a386e10572 0x37642fb40818df6 0x23f61cf839903b2)) (q (w 0x2446095887313a5 0x7642fb84970d15 0x23f4488839704e2 0x2874372875b04e3) (w 0x1cc02786511486 0x1bec0408aa7056e 0x13e1a387b90c56 0x2cc1a386e504e1))) (q (q (w 0x255c4dc894680e7 0x3a9c36540818812 0x3b84614808104e3 0x11c437183b307b2) (w 0x3432e84671f32 0x1bc117818d03c2 0xd1c55382b700ae 0x3a64039804f0106)) (q (w 0x7841cf406f8f72 0xadc0608e5300e7 0x6dc50e8bbd154e 0x1bec027834700de) (w 0x28640848fb480df 0xd1c13e87111486 0x204370806e8103 0x14f4589404f809e)))) (q (q (q (w 0x3f942fd406f9ad6 0x42611781928103 0x13d20f0c62d1a1d 0x14321d9c07d0ad2) (w 0xc32204c511185e 0x7f601581fd1bbe 0x1026286858f0811 0x16446bc44678802)) (q (w 0x80c3428258892f 0x108a0ddc0390376 0x3b1a12cc3f50792 0x173462c45f78712) (w 0x1b9c74586288b9b 0x194638d8fda8bf7 0x1a2e29b8cdd17b1 0x24520b0cfc302c1))) (q (q (w 0x249c48088d5174e 0xa1c16e46fb92f6 0x249c5be898885bb 0x280c7e8475b92e6) (w 0x18fc0c048fd948a 0x260c31690188303 0x190420e49119312 0x2764750441d9d2a)) (q (w 0x22f45be88351026 0x27043434935924e 0x181c00e8fe72026 0x102c25489350dba) (w 0x209c49c468789ba 0xdc1bd46878d0e 0x1a6c493437b806a 0x24d63418c088d37))))) (q (q (q (q (w 0x251e3358f950d2d 0x407415980fd1a45 0x19417b8da50bb6 0x298c3628c4c92af) (w 0xbdc3208957152e 0x22043d68a0300ca 0x3904480495795ba 0x348a4b1c19b0346)) (q (w 0x3694159828d064a 0x263a191c323055e 0x19f401c43258a56 0xec036467d8cf6) (w 0x1c82036c0bd017e 0x182e36e86db0c16 0x1c644c48a7b124d 0x2d6c59349b98e2a))) (q (q (w 0x25cc4b38a2717b2 0x3a3449349d3931e 0x298e17b82ef131a 0x3452589d00b0d8d) (w 0x2edc7888707097e 0x261415c4b5b8e1e 0x1aae1a38a430d56 0xd1c4c2c7130e0d)) (q (w 0x1cee39d8b7c974f 0x170257dc56715f5 0x2edc5d34bb982ba 0xe7c19f827b1486) (w 0xcfe0ae8711068e 0x277c154c2a909d5 0x302639f883d101e 0x39e2626c2751e05)))) (q (q (q (w 0x1ad21a4cbb70692 0xe7a1c8c6b90722 0x252a62cc15d0e36 0x16844a54cdda02a) (w 0x29c00645a192e6 0x245414488ec814f 0x230c14488be9a1f 0xd4019868e9af3)) (q (w 0x256c26989669bb3 0x1c2638486da9bbf 0x2bc09a8e9109ed 0x3eba057c50d0a22) (w 0x394e01580270ae6 0x24a649684cd1251 0x1d522b5c56b1421 0x33d446d47558866))) (q (q (w 0x3b642dd4cf59ede 0x25c45be89369cf3 0x3a364c389251176 0x22fa4e1c5c31385) (w 0x231274ac8db05f2 0x3a5674a82f305de 0x3a544548ff91145 0x14fc4dd876e9d2b)) (q (w 0x13ec44b49bb828a 0xbb617689a7064e 0x26244c7899b1271 0x2dd24cdc94b09f7) (w 0x269e134862d1a0e 0x24e2683c4010be9 0x249c4b988d51896 0xe5c0958dac9d33)))))) (q (q (q (q (q (w 0x1a1c4b94dad873e 0x235c17788f09d4f 0x260a177ccf5114a 0x62c5764cf59bf6) (w 0x17920c5c983131e 0x400449c4cad995a 0x21ac4c1898912f6 0x13c429886f11132)) (q (w 0x28044b98f4118c6 0x1b7430880e50dc6 0x359c80886e30cb2 0x15c4178fdc9d53) (w 0x182c49c800f017e 0x260c1e98f8f0ede 0x235417c86e3131e 0x34a2417c9270296))) (q (q (w 0x123446a4ed980f6 0x3b9e308898911da 0x275c2bf84db1979 0x1e643a98725004a) (w 0x2b0a3f4c7e30fd2 0x142c5dd49d78a66 0xd141ca4ac39dc2 0x316c09b8c9a9777)) (q (w 0x2b0a770c9950806 0x2654770887790ee 0x1ba44be4ac398b6 0x3442da8b5e9dc3) (w 0xd3c15c40d19a26 0x3ba67de83d28b6b 0x148407783a51361 0x29437c40ef8a46)))) (q (q (q (w 0x34606886da9deb 0x11416282410129 0x141c53a85ed0b0e 0x206c4258f8313ce) (w 0xb1636183e3099a 0x3bee07a80fd0b49 0xa02780c4d31b75 0x137c2ee4f038492)) (q (w 0x16e2788c6c10de2 0x2744b94f1d82ba 0x38140678918813b 0x3c0c1cc40cf9ec6) (w 0x26e445e4f03873e 0x2f065e08b0a9373 0x312e4608c4b11e5 0x15a427a81051cf1))) (q (q (w 0x50e29981429cf3 0x39a058c0070161 0x1c0754f23800e 0x2600480e6800f) (w 0x32038c0710019 0x38c00640ab8156 0x3603a800c81c7 0x251a03ac2c10ec1)) (q (w 0x1bbc7bb40e78b86 0x135617184d481d7 0x33a3b0c0631375 0x8c20e40cf8dde) (w 0x251e1ec8bd6883b 0x1314244858f0a19 0x29c07180549377 0x10261fd840881c7))))) (q (q (q (q (w 0x1ca43ab835f15e9 0x16f21afc28f0e5a 0x1b142714af582aa 0xa8c6b544e38d82) (w 0x117437842a39406 0x2204510854f0d66 0x18c5674bd78d9e 0x27341cd45518aa2)) (q (w 0x19440ad849918f6 0x192c32b8a43156a 0x13043078d2f0d7e 0x6cc669465784fa) (w 0x2a0a4e6ce4118b6 0x60c6424ab5899a 0x219c5854f258c82 0xf04320826717d6))) (q (q (w 0x380411d87529e5b 0x3d0e2548b0d0d3a 0x3d160bf84e319f5 0x131401a848b1d0d) (w 0x3a1e06b8732898b 0x14dc2bd88191b2d 0x75454284129033 0x2a162e28a5e83ab)) (q (w 0xb3c16981330161 0x63c0ff81789e93 0x5e65008e8f0dda 0x3a227a9c1bd1e91) (w 0x4ce16782d30266 0xe4c0b1870b182d 0x3a8c5af80a1005a 0x346400e80cd045a)))) (q (q (q (w 0x359c36d807b1c72 0x32d41e84163904e 0x209c6b381930016 0x8b615d82b9045a) (w 0xe4e1ae813f0709 0x2c842738c9d1a49 0x32d62ec8d3a993b 0x574692c71b145d)) (q (w 0x3d8e14389969a77 0x1f7451a82a10de5 0x3da62e18a451442 0x288e3658a231c0d) (w 0x13b420b80650021 0x1d043a3845f08b2 0x6140c3817f18d6 0xf043608dfd15aa))) (q (q (w 0x3dd623783d09edf 0x143213cc2791cf5 0x4bc0044f778806 0x4bc791400980a6) (w 0x81c53640098012 0x24186824d02ee 0x9141b48a53059e 0x12dc35a4053866a)) (q (w 0xba46a8412f8c02 0x9ec0164177851e 0x276c1cc839702b6 0x1c5469442078e36) (w 0x91603d86db1d46 0x2872029c0530dd9 0x3b3435c4d29814a 0x1004201809e9e47)))))))) (q (q (q (q (q (q (q (w 0x3e0e23584c2813f 0x144428680a30101 0xdae148836a8103 0x3b3401c82750d6d) (w 0x363e38d8ecd1b1e 0x1a3a151c53d0545 0x28ca7cac6b71806 0x2ac01c83fd0796)) (q (w 0x3f041688e2f015a 0x13344084a338da6 0x19fc7214f978a7a 0x3eae25b80389c87) (w 0x2fca7d9cce51d1d 0x130473d4bf38a86 0x3ed638d827d1cf7 0x1143a3830301bd))) (q (q (w 0x16943ee8523022e 0x1f6c26985051df6 0x29f441c86f5043a 0x220443f88891442) (w 0xe206fc57b0a6e 0x2d140a88c5b184a 0x33208bc01704e6 0x394500407180e2)) (q (w 0x1c943fd8ca884e7 0x139c1488293102a 0x9042f443038a5a 0x16446f242418bda) (w 0x37962c78e848a5b 0xeb40d68f590199 0x407c2608c01085a 0x23428240cd802e)))) (q (q (q (w 0x2372600c4d30b0e 0x3bee46389171a1a 0x249c6068d0d11a9 0x183400e824511da) (w 0x9165c786dd0db2 0x28842ee8eef0de1 0x14f4562460d948a 0x104434985dc8db3)) (q (w 0x1a4e1e083e314ae 0x13c24e4c2571391 0x3a3c2db8a5788d2 0xbb446a4fbd805a) (w 0x262449388ed1f87 0x2d542ee4fd1931e 0x21b442085d300ae 0x18f4436c5c3112e))) (q (q (w 0x24e44bd8a7305b2 0x24544c48289124e 0x316c2c78c9a96ab 0x240c5aa89010a5a) (w 0x337c7e8860711da 0x2f425aac98f0dba 0x2f462968c5b0b1e 0xb6431e886d1349)) (q (w 0x249c49c897b064e 0x2f444808287131e 0x3f4430388ed16aa 0x14ac36e8cdf1312) (w 0x240441088d485b3 0x2b0c410c98f124e 0x1b7466f89890c0e 0x21b648a86db0e16))))) (q (q (q (q (w 0x25ec4b3863d1385 0x2404147898f1272 0x185c1e9894b139a 0x1c2c4c4891510da) (w 0x37d2436c6dd0db6 0x3f9c4b385c30a7a 0x259a4e1c98f12f6 0x263c4a58fe70fc2)) (q (w 0x1c2c43686eb0dd2 0x331428647e18db6 0x344c4c885ab0aca 0xb6436d86dd0fc2) (w 0x143c78785b885b3 0x1bb23f0c3b319be 0x2352436c3770376 0x211c3cb89391372))) (q (q (w 0x8047a0817b0bca 0x17cc142886d0dd2 0x142c2038e490c0e 0x343f0858f0b22) (w 0x11a423884f504e6 0x33141d6802b0aca 0x1c2c66f82d9076a 0x340fe81788403)) (q (w 0x3a3c38584010be6 0x249c1718bb083fb 0xa164808f41131e 0x1a3414187cf0c51) (w 0x7140f1825b050a 0x3e7c0c8800b122a 0x7f430b88bd080e 0x3a4c01a803306f2)))) (q (q (q (w 0x3a3c3858cdf0036 0x3a2c1d9850f0012 0x3c9a0e2ca010aca 0x36047e481b3035e) (w 0x341b9817884b7 0x10042f9803903fa 0x14b412d86171eee 0x143c7478009038a)) (q (w 0x3b9427b8a0109e2 0xecc16c801b0402 0x20844c440098e16 0x2600486dc82f3) (w 0x63401683cb0155 0x396412481e30322 0x27242fe41c58366 0x71430b81bf1cda))) (q (q (w 0xe427a8e910dba 0x163c2c885ab1dca 0x6c004850d0a22 0x13da004c3b305b2) (w 0x6fe7488e6707a2 0x23b2004c0090db5 0x7f64c781c59c7a 0x80670c8e3f1eb9)) (q (w 0x37b47a081c51229 0x198c3428e75061a 0x3a5430b8cb9049e 0x249a0e2cc6500ae) (w 0x18a47a0898f2006 0x22f448a8bdf0496 0x34240d981e311da 0x71602b801b038a)))))) (q (q (q (q (q (w 0x263c4938fc31311 0x65c0e286dc8493 0x3a4433083d10016 0xa4013810b0072) (w 0x1444100858f0b22 0x1b6c38587190a1a 0x2427a84f1016e 0x1c647e8419785b2)) (q (w 0x71600486db0e16 0x1f3c18681fd1229 0xbbc7a081e71b0a 0x181c15a89b5036a) (w 0x1be439a8c89038a 0x1fc1a98e3f1eb6 0xeb41e880290056 0x13d402b8c65032e))) (q (q (w 0x1c6416c801b09e2 0x1fe00486db0e16 0x14346738cd709ed 0x16ac2b285690a1e) (w 0xb6400486db00fe 0x65e0fd862880ff 0x15f429a849f0b45 0x290453f89ec838b)) (q (w 0x1a5461a85fc83cf 0x29e435c41fb8cc6 0x5ec4fc41fd84a2 0x16142c38756849f) (w 0x1ac0008f6c84a3 0x85411d8be284b7 0xada141c6970d3a 0x2aea142c3471e06)))) (q (q (q (w 0x6cc7e442e38c12 0xbbe76880391fbe 0x316c24a8ed10631 0xc3c15c430d932a) (w 0xdce3ad893886a7 0x22f446a8cc11311 0x133427388150ff6 0x15c1a943799296)) (q (w 0x127e1e08894880f 0x3a62285cfbf110d 0x61443588ed1e52 0x2b4439b889902f6) (w 0x1b8c4c782730abe 0x18144c185c511aa 0x14c44c48fe912f6 0x16ac7f38c8a8b57))) (q (q (w 0x1b8c7a086591d52 0x26247f4897b0c0a 0x337c0bc45ab8a62 0x1b8c3758f57122a) (w 0x196407284f11d52 0x3fa44bd86050dc6 0x23b22f9c5ab1312 0x177c7bf817b056e)) (q (w 0x39427846618b8a 0x3962d586e30cb2 0x13c4747833d0dd9 0x9cc7bf866111da) (w 0x225c1da8fe71082 0x263c3178ad11916 0x196430388d50c0a 0x260c4c48fe912f6))))) (q (q (q (q (w 0x1e3c3fb81d484e7 0x23b42788f8f076a 0x249c124826905f2 0x263c4c1866319be) (w 0x3c4c48fe912f6 0xcf645e893911aa 0x38ec4888f531215 0x26247f4897b067a)) (q (w 0x3d5219ec9830b8a 0x27044b388990dd6 0x1fc4a58c9f0a7a 0x263c4c1898919be) (w 0xc3c7bd45ab9272 0x324464f8a5f1382 0x171449c89891296 0x5ec0c546619306))) (q (q (w 0x198468c8e39061e 0x1b6c38c824911da 0x9cc29885ab067a 0x25ec3028607131e) (w 0x3a620c5c9891fd2 0x61443588ed00a6 0x306456887371132 0x263c3178f5701ca)) (q (w 0x1714302860711aa 0x260c4c48fe912f6 0x19944bd40538316 0x3964c489830c0a) (w 0x26240c5cfe912f5 0xcf67518ed884e7 0x37ec0bd8aef1299 0x2c2c42f892d1252)))) (q (q (q (w 0x2104409886b172a 0xcf468d88971132 0x3fba2d5c269003a 0x22ac330c3f10952) (w 0x383c40146659162 0x2274420873d1bf6 0x1cec49683f1112e 0x16ae13485ab0cca)) (q (w 0x2d34623857f0fdd 0x1fe441c88a9164e 0x246444b889b067a 0x17144eb83f10952) (w 0x179c2d5891d122e 0x310403645ab803a 0x219c3b88a211b3e 0xbe40a5800f10d2))) (q (q (w 0x24b445884a9172a 0x152c2a3833d123a 0x16ac4ae85370a9a 0xe3a2a6c299003a) (w 0x60c29c85350246 0x22ec53d8e8d1d5e 0x1fe441c873d07ae 0x21bc438833d0f22)) (q (w 0x12a45ca894910d2 0x3e1c49b892513ae 0x3d0400e854d12ca 0x20e45be88a0871f) (w 0xfc4464889b067a 0x231429b85c51c46 0xe3c46988cd118e 0x1dc4036438f803a))))))) (q (q (q (q (q (q (w 0xe3c4b9406d8faa 0x39430386670cd2 0x2f045b8438f84e6 0x269c47543d79df6) (w 0x9a41eb854d926e 0x24946b188da87af 0x14dc49243d787ae 0x269c47145ab923a)) (q (w 0x16ac2a68efb0a6e 0x15c06143d787ae 0x232c56184f71896 0x20e45be8b271142) (w 0x226c46483b510d6 0x17147118df51132 0x231445f853717b2 0xf5c46988cd118e))) (q (q (w 0x247c17688e48187 0xe3c0618971119e 0x3d0430380e51312 0x19844b540c384e6) (w 0x24c4468895f1242 0x394061897d1302 0x30e1398f410c0e 0x4fc007806d0725)) (q (w 0x34643b2899d117a 0xc3c39889b71296 0x2b4457685430a7a 0x22f2036c2e11272) (w 0x26444ad8ddf15ce 0x252c1da840d00fe 0x21ac64f8895172a 0x225c44c8841103a)))) (q (q (q (w 0x1b209fc9011272 0x2b4457685410652 0x240413488ed027e 0x14c46a824912ce) (w 0x260c7a086670cd2 0x9cc06180e50c0e 0x1b64c789271312 0x22f46238f0d0fdd)) (q (w 0x2c2c4c881cd0396 0x1fe4435883911da 0x226c1da81850ee2 0x1cdc25488971132) (w 0x25cc4e98ad11916 0x19a466f8c191eae 0x262446a89390cce 0x3d0407286070bce))) (q (q (w 0x1b613985c500da 0x30e2bd8cbf18a5 0x1b64c1806d131d 0x14e03680530be5) (w 0x23b2036ca0d124d 0x2834493833d134e 0x21a42988cb681cb 0x249c74c82690e76)) (q (w 0x252c07288bd141a 0x259c4b984a913ae 0x235400e80530dc6 0x18b430289390c0e) (w 0x260c4c4818b0b8a 0x1782029c0530a56 0x3965228a030466 0x1b7209fcf7509ed))))) (q (q (q (q (w 0x2d84480405380a6 0x273c4b341cd92b6 0x15c57c42338dc6 0x20e405f8c7916fa) (w 0x52c25487750ffa 0x3322170c2f9001e 0x337c7aa42ed9532 0x1bc429e89670dd6)) (q (w 0x260c4c4862f0dde 0x28347e24325864a 0x23545a98a4510ce 0x5ec0ef8ce28653) (w 0x2b042ef85791852 0x2cbc43488651082 0x17144c4862d124e 0x25cc49d8cdd12ce))) (q (q (w 0x245450681df91aa 0x25ec19488ed0dca 0x18b44eb89390c0a 0x25cc4b385c51312) (w 0x18446d8432989ba 0x16621c7c4dd0c0e 0x24e4302897b0a52 0x235419489d71202)) (q (w 0x337468d898f071e 0x25cc26e805312ce 0xc942e289890c5a 0x18147ab43299306) (w 0x137419486e307a6 0x37c46314329864a 0xc944b989831312 0x26246f8898e871f)))) (q (q (q (w 0x27d4753439392e6 0x23b4775806c87af 0x24ec1eb8988881b 0x332c1ebc4dd12e6) (w 0x153637286a48a53 0x23b437281df1229 0x14c493854d145a 0x2624316897b11aa)) (q (w 0x14a451b89f51306 0xe3c1c984dd07ae 0xc964c183250652 0x1a6c170c2e110dd) (w 0x25cc4c485131272 0x30c4ad4329924e 0x7c40f984330652 0x27446d98915117a))) (q (q (w 0x215441c86e5067a 0x269c433886f11da 0x260c02989270d36 0x7446a86e312ce) (w 0x181449c84a90c0e 0x30e4b989890dba 0xca60468089133d 0x30e4a58a0d0185)) (q (w 0x1b64c4826900d9 0x256c6ef8c29109d 0xe3e51b86fd1272 0xc3c4208b97056d) (w 0x18b434c87d710d2 0x283449382f90296 0x23544b9898300a6 0x1b4206897b1312)))))) (q (q (q (q (q (w 0x172c45e838f11aa 0x14c4c486e31306 0x1b64a580c312f6 0x316c5a288791a3d) (w 0x7442489011dea 0x25ec0e389731272 0xb3436d4393924e 0xb363168a2d11da)) (q (w 0x262450689270726 0x249a1c9c97b0b96 0x14c5068989059a 0x213c49c42cd9306) (w 0x256c6ef8c29059a 0x172c37180530726 0x2352166c98312f6 0x172c03682cd071e))) (q (q (w 0x14c37180c312f6 0x13c2036c94b1306 0x2b444b385311126 0x25cc4a5865907e2) (w 0x2624192806d131e 0xb3629580c39306 0x260c5f48cdf124d 0x30c476898f1312)) (q (w 0x3e3c433438f859a 0x18b41c780531e9a 0x263c49389891306 0x212c53a4393859a) (w 0x247c7897b12b6 0xe4c51b8d671272 0x252c061805319be 0x263c4c185c5064a)))) (q (q (q (w 0x24e2004c38f059a 0x25ec53b80c3946e 0x225c5a48d6712b6 0xb364c180091312) (w 0x1fc4c78b9312e5 0x24e464f894b0dfa 0x18b44b382cd146e 0x260c4c480531d52)) (q (w 0xb3600488971082 0xc964c48b2f124d 0xe3e4c48b0d12e5 0x283434381df0a99) (w 0x25cc036853309ba 0x26243718967059a 0x1b9448a80531306 0x15fc56041df8a56))) (q (q (w 0x18141e9896719ba 0x252c04e805d0dba 0x25cc4c785c50c5a 0x27543f4821280bb) (w 0x24e4251805d09ba 0x25cc1c78f670d2e 0x29b448a81f319be 0x5f40c183a508a6)) (q (w 0xc946fd8b5902f6 0x27446d981df131e 0x14c16688d50c5a 0x225c42089831312) (w 0x1e8444c885710d6 0x225a02ec0091122 0x260c4c4800919aa 0x23520efc05d11da))))) (q (q (q (q (w 0x77e0ef82cd946e 0x14c0ef838f1271 0x18bc004889910d6 0x77e4c18989131e) (w 0xb321c7c5d311d9 0x24e44c482cd96ea 0x2444b8841071e 0xe3e4c1805d11da)) (q (w 0x9221c9cbe712f5 0x287a1ebc8ed146e 0x1fc4c783d71dce 0x2444b8841071e) (w 0x1c121c7c1df00ba 0x24041438ea90b8a 0x14c19288d5056a 0x263c317889910d6))) (q (q (w 0x29dc4bd805d11da 0x260c00488971692 0x337c1c7895b1312 0x123436b405383be) (w 0x92436f871911aa 0x24e451b898f1312 0x2444b884100a6 0x14e0ef805d11da)) (q (w 0x262464f852b00d9 0x2444b88411306 0xb3449c405380a6 0x210402e88ed00a6) (w 0x26244c18009112e 0x2437082488013 0x1b6370800880a7 0xad64c781df8e12)))) (q (q (q (w 0xc22166c5651a01 0x26dc0fc835b01aa 0x201c40487990ea6 0x1a740be84550956) (w 0x1f0451a8cb30bba 0x2244335884110d6 0x2f0c13088971132 0x170c48a83171c0a)) (q (w 0x187437482690c7a 0x263c49389890012 0x1c6446a859d0816 0x25ec36d87150e16) (w 0x1ba400440d5904e 0x89431443258d22 0xadc6ee81fb1d16 0xbe40078e8f0aca))) (q (q (w 0x2e5445e84f102f6 0x1e4443581631372 0x225c44c86630c2e 0x2f0c47686dd0db6) (w 0x249c12481791c0a 0x18f4377800919be 0x354348893911aa 0x58e5008325122a)) (q (w 0xd441128ddd0c51 0x8b415b807d182e 0x32b4331861702f6 0xc5c5e188ed0dba) (w 0x2dc66f89270492 0x1bbc0048163076a 0x35434888d50c7a 0x7520b1c325122a))))))))) (q (q (q (q (q (q (q (q (w 0x198c30b87910ff2 0x2f0c17c86dd112e 0x337c49382691c0a 0x24e446a88bd001e) (w 0x3547f389150d22 0x5e634880d505b2 0x38d40eac53d1e11 0x58c4a5817912b6)) (q (w 0x24e431e8009064a 0x2438e80d50d22 0x1efc0e640d58d22 0x2b9c40f88230d86) (w 0x240404783e30346 0x1b14428416392b6 0x24044ad81630d82 0x5e61a986f482c7))) (q (q (w 0x73618186471945 0x35606a8f731311 0x29620fdc4bf0599 0x2214580884b1442) (w 0x3545c78b7712f6 0x235445e890105ce 0x8961ec8709131e 0x21428785791699)) (q (w 0xf4427b80570176 0x1ddc41b88850802 0x1fd43ff87fb13c2 0x8944c484a9082a) (w 0x3c06a897307b2 0x22f448082e71272 0x4d40df422591aa 0x13c20dfc50d0a22)))) (q (q (q (w 0x6fc112853119ae 0x1b9c3708a26837f 0x52c4938b910012 0x104c3ff8777017e) (w 0x13d41da812700ae 0x24e445e853109e2 0x2622112c3d912e6 0x249c2bc8b91169a)) (q (w 0x2fc042814b0a1e 0x49c3bb88370176 0x13d43ff87fb00ae 0x22f41da846f0826) (w 0x8b61ec89731272 0x9a62548b8d07e1 0x2fc3b98b771f7d 0x26245c789270296))) (q (q (w 0x15c4c7896704d2 0x13c427b856f0abe 0x25cc1ec8225045a 0xb9c49c800f01aa) (w 0x6fc46a88bd1202 0x4d47488cd0844b 0x6fc112850d0a22 0x28ac74d8982826b)) (q (w 0x2fc3b78a211f1e 0x263c493814b05f2 0x194c30b8709171e 0x3c06a89730dba) (w 0x14c446a8939117a 0x6fe27b805709e2 0x259c3708269131d 0x8964c480090dce))))) (q (q (q (q (w 0x3544b981bf16ee 0x235449c88bd001e 0x8944b941bf87b2 0x3545bb8939001e) (w 0x8961ec88d5117a 0x8b60a582f90179 0x249c5c786170db9 0x104c3ff8777045a)) (q (w 0xed411286f9010a 0x3544b983d9037e 0x235449c88bd001e 0x18f4513861e837f) (w 0x185c7678cb91ef2 0x2624004898f0952 0x1b6c5c7870d0dba 0x2b406a89731272))) (q (q (w 0x89628685790a22 0x9a64b98a691311 0x16942988961144d 0x1dc441a82690e12) (w 0x894493814b045a 0x144428680850af2 0x3544b98135037e 0x235449c88bd001e)) (q (w 0x35b42038d6a826b 0x23b448a86eb12ce 0x280c5108ad71456 0x6fe384898f1296) (w 0x1d346ca823f04c5 0x12943b4876d136e 0x169401d80990902 0x2fc786841318f2)))) (q (q (q (w 0x1fdc4198145045a 0x3c3b7878f0fa6 0xee204cc2f90296 0xec11f817d090a) (w 0x2cf453d8eaf0d36 0x51411680bf1d3a 0x1e5c39e88691e4a 0x1fe45228a030eee)) (q (w 0x385c63c87f70ffe 0x3c4c484a91fce 0x25cc0a5894b1272 0xee45e892705f2) (w 0x3f9c56585c30399 0x33743b0894b1272 0x2ddc4bd83d312ce 0x252c49c800f1202))) (q (q (w 0x22f449382f912e6 0xec384809d131e 0x51609a80d511aa 0xb047f381bf0131) (w 0x1c244c7809d028a 0x13f446a89270076 0x3544b98939117a 0x23b201dc1351296)) (q (w 0x13b402b806502f2 0x17204cca031442 0x1761e986e716ee 0x25ec67189c1049d) (w 0x139c38b8a49102a 0x1744b38cdd06f2 0x2744a589731272 0x51601d813501aa)))))) (q (q (q (q (q (w 0x294c44b8b6b1229 0x2ec27680851026 0x23b20bcc2f300ca 0x2643b78179028a) (w 0x235449c88bd001e 0x2744c7803b1296 0x4d47f3813501aa 0x35404e899a8133)) (q (w 0x4d4476805d19ba 0x168201dc03b171e 0x240401d8299050e 0xee09a80d50132) (w 0x3f9c4ec8a0518f1 0x26244b3893b0952 0x252c01d87090dc6 0x25cc46a88bd026a))) (q (q (w 0x2d3201dc93901aa 0x1fec4198b81128e 0x25cc49c88151406 0x176384898901aa) (w 0x17427386e719b9 0x1c2400484dd1fce 0x174373893a80bb 0x3544b987090012)) (q (w 0x2ddc27d405d89ba 0x3f9c64586e719ba 0x137406a805d013a 0x1bd41878a5e8133) (w 0x27644768813112e 0x170c4b38cdd0e72 0x24e404c897b07a6 0x35402e809d131e)))) (q (q (q (w 0x294202ec8d509ba 0x924069889715da 0xc9c1bf86ef1202 0x252c06888ed1272) (w 0x3cc400e803b00ba 0x1744a580d101aa 0x3a6a04cc01d0076 0x2e3c4c4800910ea)) (q (w 0x240416d8099124e 0x252c06888ed11aa 0xad400e803b00ba 0x347c38b86168133) (w 0x3bd45a28c5b10f2 0x26436d8ac30dba 0x35401d805d1296 0x1ba4798403b803a))) (q (q (w 0x18f44e98d5300bb 0x28344c48009131e 0x256c49c80d50e2e 0x1c8204cc6db0076) (w 0x35436d809900da 0x263c02e824480db 0x26419e806d0e12 0x206a036c01d01aa)) (q (w 0xf4c4b38d970546 0x263c4a5895b12f6 0x3544b98b770e12 0x3fda04cc03b1272) (w 0x151c7f3863d17d6 0x262425489271296 0x235438e89731272 0x2d403680990012))))) (q (q (q (q (w 0xf4c280409981aa 0x29f452480d192f6 0x1c244c787b7101e 0x34e4ad893912e6) (w 0x12a4119809d09f5 0x256c49c89731312 0x34a09acc911296 0x1b404c81350e2e)) (q (w 0xd9a036c03b01aa 0x8b4605808d011e 0x1b9c4e9408d864e 0xb8474c40998c7a) (w 0x24e44b988d5124e 0x21d45d689d281a7 0x263c17989890c7a 0xf8c688897a826b))) (q (q (w 0x377c281414587b2 0x4d40a286e71852 0x35403688bd0dc2 0x24e401d895b11aa) (w 0xac2fd41458efa 0x5bc396417984fe 0x1ea4137832719ee 0x191c324874b0e9e)) (q (w 0x17fc679416f846e 0x66c0b78b5312f6 0x36440eb81d300c2 0x51442287950f66) (w 0x1b844c781350d22 0xec4ad80d5030a 0x22f41798939001e 0x23209ac8d500da)))) (q (q (q (w 0x3b7c40182390026 0x1dc441c873d0b02 0x269444b889b113a 0x25cc493814b064e) (w 0x23541798299001e 0x263c6068b8f131e 0x256c09a80090e12 0x22f449c80d50076)) (q (w 0x2ddc068401380da 0x27440784fb14fa 0x25cc4a58c910f6e 0x2364c7895b1272) (w 0x29f45848a7f0a0d 0x256c4bd83e313c2 0x1b9c41740d19272 0x256c4bd881912ce))) (q (q (w 0x249c4b9814b1272 0x77c4c7806d117a 0x35401d801311da 0x262431e80d2826b) (w 0xec046813516ee 0x77c4c7806d117a 0x2644c7408d81aa 0x24e44c4895b0dc2)) (q (w 0x3fa04ccb770012 0x25ec4b9895b111a 0x1b404688bd0132 0x235449c80d50076) (w 0x2c60588b6281a7 0xb4c167813306e2 0x1fd44f08b090336 0x25ec2e1816301a6))))))) (q (q (q (q (q (q (w 0x4c476808d0132 0x24e401d806d117a 0x1b6a009c0d511aa 0x378c0b982b70716) (w 0x3a24058403b85a6 0x2201dc3710076 0x4c51f806d8dce 0x26241f8898e811b)) (q (w 0x259c4b98a3f141a 0x259c6c5881b1442 0xec1688085011a 0x256c06a89730026) (w 0x30a428483f08077 0x1b9c4ad897312ce 0x28344c48009131e 0x240417381a3147e))) (q (q (w 0x23544bd88bd0076 0xf4a01dc01301aa 0x2f641da89671322 0x25ec41e889117ce) (w 0x354c6ef40998c7a 0x256c491873f1296 0x1fc474388048163 0x114c02488410872)) (q (w 0x1a2c2918df5112e 0x259c6148a2707e2 0xfa41f3866d011a 0x256c46a85ed178a) (w 0x1b143d089e10c3a 0x262431e80990162 0x28fc00486e1131e 0x4c4bd85c30076)))) (q (q (q (w 0x259a058c0d512e6 0x240404682d31c66 0x29f4058819b0346 0x24370898f0132) (w 0x256c01d8a3f1312 0x4c06a897311aa 0xa5c48a403b92f6 0x5f43f68a6d0e52)) (q (w 0x120c51a83eb02f6 0x17b45e283bb1082 0x278439f8df5112e 0x252c66e893b1a36) (w 0x258c4168ee90132 0x13f44bd85c30816 0x28344c7863d0dba 0x49204cca3f1312))) (q (q (w 0xa4c1b181410afe 0x1ccc14b8049008a 0x1fcc0be87290f9a 0x21041f58a350fda) (w 0x37d444b889b0746 0x25cc4b38a2707e2 0x19b4373898f0b86 0x23542f68bc50906)) (q (w 0x225a024c4fd0b86 0xfc40bd80b19d2e 0x2345da8967056e 0x23540cd81a31202) (w 0x1b6c4bd80d512e6 0x28344c78a3f1312 0xf4c49d408d8026 0x212c510860d0de2))))) (q (q (q (q (w 0x170c205808d0092 0x18f4004837f12f6 0x26445e8989131e 0x4c01d8a0d147e) (w 0x12646a80d512e6 0x15d41ec846b10f9 0x2d2427888790bda 0x399444b83b519ba)) (q (w 0x259c51383f11bea 0x263c31e85c312e6 0x2624004897b0dce 0x283451f80990032) (w 0x3544b980130076 0xee046804911aa 0x4c06a81df0c15 0x209c009403b8076))) (q (q (w 0xfc201dc03b0093 0x25cc784808d8162 0x25ec46a818501aa 0x28fc00489890092) (w 0x1c74009803b11da 0x4e0098a3f0012 0x4c01d805311d9 0x263c4aa8d0c8093)) (q (w 0x249c024870900ba 0x235401d88ed0026 0x3e405f401381aa 0x3dac168403b81ea) (w 0x1bd44c740499cda 0x1b847a54053944e 0x31fc5708a45135e 0x263436788810f5a)))) (q (q (q (w 0xab402f8927122a 0x263436788810f5a 0x17648a89270622 0x26246e18b571dfd) (w 0x252c48a89270622 0x26347a88d0f00ba 0x1b844c186e511da 0x17147e98b1e80bb)) (q (w 0x128c58e40998c5a 0x34e14a873e8163 0x15fc0a140d58b92 0x13a404c8c3c81eb) (w 0x14cc26688811406 0x259c02e89730d96 0x2664c689890dc6 0xe941098e1f0fd1))) (q (q (w 0x31dc4e886310d32 0x62c5b285eb1fae 0x17144c4862d12f6 0x3fe4e3886b1306) (w 0x268c45e85311b11 0xf12092c99109e2 0x333c099c3ed189e 0x256c61487cb1e8e)) (q (w 0x20e407f85e7024a 0x22243ed885514fa 0x2c4440888710fe 0x259c20589730d96) (w 0x260c4a5898d1312 0x1b8454e8f4b076a 0x174493898d0132 0x14cc55a40998dc6)))))) (q (q (q (q (q (w 0x15fc7a1874681ff 0x52c1b982690a72 0x24e44b98b0b04ce 0x22f2092c9271312) (w 0xefc0bd81251c72 0x260c7a5862d1bfe 0x291437186e112ce 0x20e4443886b1102)) (q (w 0x262402e86cb1112 0x1764c680991272 0x252c7f380ff1d41 0x26344b9809900ba) (w 0x17479c898e80bb 0x25cc5ec8c0e8133 0x1b2c4408a211c0a 0x2644c78927131a))) (q (q (w 0x27f434e405d80ba 0x17147db40998d96 0x3fc5bd85dc81ff 0x29144c6898f0c7a) (w 0x22045108bd912ce 0x262431e89731e32 0x2746a740ff931e 0x3c644408a2101fe)) (q (w 0x3fe4c4898f0c7a 0xd1c092ce0d0bbd 0x220452288ed026b 0x3fc02e898d0d96) (w 0x5160bd80b28287 0x3f5c4ad89ef12f5 0x5042cf8c21199e 0x24e405d80bf010a)))) (q (q (q (w 0x29f444382f70952 0x1b2c444877510fe 0x66c52a897a8177 0x5c72881e30c12) (w 0x9dc2b884f08283 0x15c05d88bd0282 0x13741e283a309ee 0xed43658887138e)) (q (w 0x12a449c874b0fca 0x26bc6358d7a8177 0x1d1400a80bb1296 0xa0c3a3874b0952) (w 0x6140bf818711aa 0x1741bf89730286 0x5ec443886b01fe 0x220452285dd0bbe))) (q (q (w 0x2ee4c689890d96 0x9ac6e58f2911d9 0x46c11d80310f52 0x3d1c2d480991c02) (w 0x114422d845518ee 0xdfc4b980bb0046 0x20e4443886b00ba 0x177c0bd85dd1112)) (q (w 0x26343658881148a 0x2a8c4a540bb9312 0xd1c15f807b166e 0x9ac6e5817d11da) (w 0x22f4018899d0f52 0x168c0a3813d1c02 0x20e4501837f0b52 0x29142ef817b1112))))) (q (q (q (q (w 0x26411d801f1102 0x1b2c443886b0d2e 0x50e29c8ea08063 0xc64c689890062) (w 0xf1409e8fd718a9 0x1f2c66785a50266 0x221c4b9895b1852 0x222441c887f14fa)) (q (w 0x4ce28b80210d96 0x50400b83d91b69 0x547eb865a827b 0x27bc2bf80bf12f6) (w 0x339c0a3848705ee 0x15c13b813d117a 0x13c427b85710ade 0x252c75085170266))) (q (q (w 0x1dd444389c712e6 0xed436588891072 0x235414c893901da 0x13a47088cdc802b) (w 0x61400a84dd1356 0x263436588811406 0x2cc476401582f6 0x12a42518143002a)) (q (w 0x5ec05d8031093a 0x1744b985df0bba 0x1b2c4408a4501fe 0x235200ac98d1312) (w 0x2632018c90105d2 0x2ee00988d505ea 0x1b2099c3171449 0x4a036c0131e26)))) (q (q (q (w 0x3afc476413d9e26 0x2354009898d05ea 0x50e54a8b368283 0x14c468c8cdd0282) (w 0xbd447682ff117a 0x50646a8013131a 0x50e00981431319 0x13340a181930575)) (q (w 0x15944a588bd12ce 0x249c0a089db0a62 0xbd447682ff05f6 0x50e46a8013131a) (w 0xc3c0a18a9300a5 0x506009898d0282 0x1b3c4408a03166d 0x3afc2988013131a))) (q (q (w 0x2e247478cdd0282 0x4c4c7898d0a62 0x9c2bb41418282 0xa8c4c741438056) (w 0x375c10541479296 0x1c6c0ae8c59073a 0x180c6f3416384ea 0x6fe5108a7082df)) (q (w 0x4a0e6c02f01c1 0x2e144c441d39ace 0x4c71b80530c7a 0x1b4510831d0dde) (w 0x31a40b58c9680a7 0x338479041d78a3e 0xa240eb8dda83bf 0xc7437a8e370f86)))))))) (q (q (q (q (q (w 0x7340b841d79442 0x38408e8f2114d6 0xa24270805f0fba 0xc7437a8e370f86) (w 0x8f429e8a211c0e 0x1dec3b2879f04b6 0x329467d87310e9e 0x38dc22f87c30512)) (q (w 0x288418e86f501f6 0x18743d6831d0562 0xa245108e37181a 0x7366968f9c82e3) (w 0x117c3ee817100b2 0x288437a80fb1c6e 0x1eb4144831d0562 0x1d94652873080b3))) (q (q (w 0xc7437a8e3708be 0xbdc4c641719442 0x1384020817100d6 0x3ec5cd805300b2) (w 0xc741588a210dea 0x1a7a020c7ad0512 0x300c35e8c051bae 0x1660ae8c590972)) (q (w 0x117c2a181d70e95 0x38dc10d831d0dea 0x13842a980411442 0x86c2ce87ad055a) (w 0x38dc22f85d70fba 0x104510831d0dea 0x4740ef41718512 0x8f402580e1005e)))) (q (q (q (w 0x1dec3e1828915da 0x117c3a7879f0e62 0x38dc10d831d0dea 0x147c017c0411442) (w 0x1f0c7908a6b02d6 0x288418e86f50082 0xd5469d88bc8097 0x25cc18382f71ea2)) (q (w 0x1bd441580f117de 0x288418e82890532 0x14c4c687c30f5a 0x26c2070c1bf1312) (w 0x25ec2e185cd1606 0x183c30189671272 0x7b2078ca451c22 0x9f40bd811d8036))) (q (q (w 0x2f9a0ebc3551a76 0x1bdc4bd853115ee 0x3ed4697862b1d9a 0x34940aa80f103ae) (w 0x22f467b80651296 0xd540b582111a76 0x28845228307192e 0x262402980410f86)) (q (w 0xab402b80e1037e 0x75e3d6831d0512 0x35841da8ecd0725 0x14c4032894b09e6) (w 0x18ac72886f7117a 0x9f47da860f1a5e 0x2d408e41df80ae 0x28840bd81df04fa))))) (q (q (q (q (w 0xf40c380f1148a 0x1eb418e82ad03ae 0x6fc4c480e102fe 0x47614480530082) (w 0x3b440cd89ad1201 0x34ec02c81e506aa 0x5fc078811d117a 0x1c6c13e80e1030e)) (q (w 0xa2415681d7007a 0x26340df89890f5a 0xc74020817b00a6 0x259c06e80f0807b) (w 0x29ac708816b0422 0x3b441aa80591e42 0xbdc7b088bd1a76 0xa2414c871b007a))) (q (q (w 0x14c4c680410f86 0x6fc4c4827d01c2 0x40b589a0807b 0x1dec3ee804b005e) (w 0x86c22f87310bae 0x25cc4fd8e370dea 0x1f0c510831d0512 0x5c2017c0e10082)) (q (w 0x384017803d1ea2 0xbe029898d0532 0x235201ec9f7160d 0x14c4c6802f1076) (w 0x28dc4e1402f8f5a 0x74c00990111296 0x602020c13d1312 0x12a44ec8ac51e5a)))) (q (q (q (w 0x283449c8fe7124e 0x74c4bd8041146e 0x40444b3893b19ba 0x25cc00981c71296) (w 0x1492020c13d1312 0x1d4c21c80d70afe 0xa0c13587a31002 0xdfc678404b842a)) (q (w 0x219c3d08b0b0096 0x19b433583bf076e 0x2e4c6fa860d1122 0x259c51383f1011a) (w 0x18f4004861d038e 0x12a42e186fd131e 0x10436e86111272 0x4f44c489730026))) (w 0x25ec09e80090dce 0x83 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(3,981886984288174235),(4,16712073450),(6,959373385405841557),(9,2039976),(10,1117024664016486498),(18,224855228514332),(23,229256563482677),(24,100066833408057),(29,10330451431642890444808),(30,4464472393944639283225),(32,136904634532055),(36,1040444776372428953),(38,126033542186047456325828627),(39,9335119981415266427049),(40,116558635663509),(42,873787398487720084),(44,633898146455049156085924888729),(46,136355549806784),(48,93091900048575592447320089),(51,12544222866021097578525),(54,2040027),(55,4612172457220627726356),(56,7859186762798689599624),(57,77379849507372709350514848),(58,11437846049267728703526),(63,9187559536327413899464),(64,1044962121572991129),(65,905329640121639065),(72,31243054231885711940260636898297901523169381171228),(73,12618536833292333146143),(74,23576045938027306682605586),(76,544997684567212080),(77,574473698879455158262861996185),(78,138553499222109),(79,72846340961481333786484887),(83,873798943896756375),(84,968380583385489559),(85,968380584794800279),(87,76472491149953675489099928),(88,544997684500242511),(89,139101174407332),(91,13624737989),(93,11274756149),(97,16711491656),(102,596757224935031098305372561561),(103,940902137525071708801393852509),(104,124830077341364652383944786),(105,1860040527677186083),(106,227054654545955),(111,933444572574871298600235360332),(113,7158160948402228273300),(114,15385399762888094793796),(115,13578415989046484197455),(117,114856586948539145317204093),(119,470966416113736319603704212603372017197074),(122,12986944727088863125535),(123,13909408017268712341533),(127,138555110064352),(128,105563922063512),(129,633898146454499650953439420466),(131,1008911882332151963),(132,130303403532450),(135,9298154414233064259749),(138,29231214808626033813761762493379106538569716686866),(139,596757224566096222328873885849),(140,11437233557518980227103),(145,28714792440736857998065692),(146,1603384833584496738),(147,569517405213673166895515369621),(150,67707778903700019390783641),(151,77380144857966264375173321),(153,4612231004564197171256),(154,13135221297301945155682),(158,2040049),(159,995412629060599956),(160,5111724359939094497328913026662553),(161,1135028616763703469),(162,139101174407205),(163,1878139597306421272),(166,1540282755446284355),(167,14315105781949426548764),(175,77379554490082915851157656),(176,1008905833139126424),(177,72846082662024456885887129),(178,6247190154822971281194417232568344),(183,77380144857966264375058601),(186,102266259726501),(187,4464593996081776746537),(188,4827797864399374831678445520765096),(197,128658296414319),(202,14020390286112150356027),(203,8781713157803979694253),(204,11584848046354197815322),(213,3763424048353619796005),(214,873797844385079445),(220,7933005284634569138334),(221,71032915225967506482290846),(224,819750800968704165),(226,1585320401255915597),(230,114852564995306347093524498),(232,120960574906568),(234,129201005633621),(240,4464621033075925188664),(243,55312820688220437656838164),(247,1117025214511505577),(251,33070154573203964195338958588485237834499903291426),(253,633898146196740694758883819672),(254,4888650045273936100141338100850856),(256,7932991763387843281045),(257,1058459173606678686),(259,8892344065607301841077),(260,8855491097761028186180),(261,9445818463005819003055),(265,1459212463790161989),(267,3992318001811002084079546990054010034137038866),(271,15680214383551335211049),(273,596757225156414555084433989785),(278,84628386334130859327799304),(282,4464404832252842139670),(286,6369414459848786694579663816376346),(288,1612345298024710191),(289,11437481256048577101871),(296,1783477685348655150),(300,8560329698827103183043),(302,96717644530287048156061721),(303,563016477834649641),(304,4612194981814492168239),(306,1612349146650714147),(312,1080992567658086521),(313,131957100691567),(316,77380144848943669944098985),(320,1080961229026295973),(322,77380587588807589803393184),(337,1878069770197835800),(340,102761830983068567139164197),(354,1029997245882990746734183211032),(362,855784545655709849),(366,11363577185613537116185),(367,4464553468634677567541),(369,8523301086196040802440),(373,100065759666233),(374,3468402264857574424644),(375,510089633608660625748821000328),(390,118210453495961),(396,118210252169369),(397,8560329694428586860680),(401,762596756419404507145402875924),(404,26297014565956549695709207),(408,22971952030670855738851356),(411,112163139592379),(415,9335137992515241025689),(420,77380587593328784301367456),(427,8855301913036674564132),(431,52174369245524134358627785199549923346),(437,1878059873988960291),(438,77378779596215884910428319),(443,105565935583414),(445,113812339941562),(454,873803341943267476),(456,72846562344937562891100349),(469,128451984265228652957433923),(471,207274049880132),(473,123709353795741),(478,13135613073079688339529),(483,36573622015055278700421173),(487,995405482033348757),(489,136904634491092),(496,13208364209366475857993),(514,963883583378350277),(516,1044962122244219081),(525,13577312605488443564073),(526,911231467481445197567542747164),(527,77379849651506592546889925),(528,206724830511284),(539,1071984270166646959),(542,8781650092016235233475),(549,1053954476615459010),(560,8892389116999288594608),(561,12027664488512367419461),(563,1044962122244219075),(571,109411845445267746617696335),(574,1477241706377764937),(583,127558852665547),(584,122609439637699),(587,8302025743298779947167),(591,1603340848153141321),(610,42540164200561700643981368677119492245),(618,1042379669033115437227533852697),(619,11584929111147557642266),(625,15384967409075583623204),(639,93694961127440391994794022),(645,1697983515571060806),(662,123709488029855),(669,1531273906789957709),(680,37783396357874051482624025),(681,29017651170518961221894172),(682,37480242601799905119141916),(693,1139534415615500477),(696,139103053717676),(705,4464553466435654311989),(716,2072634),(726,557140422709347577403647787169),(727,72846451614928575923609761),(730,139100368904340),(742,1878057675569782834),(743,10920972421984172711944),(744,1878059874593038386),(746,15385147558010427162674),(763,860291443482411160),(765,8781713157804114108586),(787,8818602124757169373347),(796,1711436585058869325),(802,1711436585461260333),(808,72846082666534654589804701),(811,633901773564549390001686151337),(812,138554573168874),(830,132507192090782),(832,72846488535439421625344175),(836,195720250826797),(841,7261984150551355839013738349502537),(853,77380587593335382176440501),(854,8892398120349648781472),(857,4464526444837890195512),(867,235302065684530),(873,959378883769442473),(876,37782916823597878075867209),(893,11438017259179817222312),(898,1896135296467787826),(913,1711436585461309485),(914,213859441066002),(915,3984938119419493122068),(916,216058464321554),(917,126951526295940548000292908),(918,218257487577106),(919,220456510832658),(920,220457182003228),(921,224855362748446),(922,123709487833238),(926,3547457),(927,227055728476210),(931,213310356422684),(932,167680623869980),(933,217708402933788),(935,222656205258780),(936,124825206806384765433315395),(937,213860246470686),(938,32342123319908009335046172),(939,217708537167902),(940,129660910084843282132140099),(942,119861130461267),(943,1139534415078531225),(945,3252501),(947,3350805),(949,3252503),(954,3514649),(956,56221691984918084860682260),(959,3514715),(960,15906545869),(961,12101392913613734617113),(963,22971509232241996432949276),(964,2679077),(965,19949268479188917723349010),(966,3252519),(969,3481897),(972,3186987),(973,12214296627),(974,8634085138375918829601),(976,3383643),(981,242661032893111665791353634836),(982,3416373),(983,9298113881829974696000),(986,1711436583582261277),(987,12544794894100998979709),(988,1067470222628659369),(989,102814538612760),(990,105565599539261),(993,3416379),(994,77379554481075716596367509),(996,3187007),(997,1540284404982276166),(1000,120960574922953),(1004,4464548950739855573017),(1005,3416411),(1006,229254751731762),(1007,8560329681232299581576),(1010,3252549),(1011,4464593998832300646453),(1013,3187015),(1016,881445952768691939758376714258),(1021,3481929),(1024,3187019),(1032,544986138151632969),(1035,187475121897532),(1038,3449175),(1042,1387144423317872681),(1044,99517077930132),(1045,1711436584387567645),(1046,117110941851801),(1048,61662338058802992224895112),(1052,3514721),(1055,544994935116857380),(1056,3449189),(1057,7416460405278592147604),(1062,11363577188362450542617),(1065,3383659),(1066,3416427),(1068,3187055),(1077,3481969),(1081,113812272791734),(1083,8523400182981572673719),(1085,7859249834636969795720),(1089,36573585135081779057991705),(1090,1612415122651021382),(1095,5192893616968946841758949233229992),(1098,195720318378052),(1103,1135024768069632083),(1143,102266796671027),(1149,114855775120615281863065665),(1150,126034501655466357584994332),(1153,864793395117137981),(1178,1058472920455176358),(1182,1135017065582338117),(1184,1117010369559707670),(1190,102767992727026588422127636),(1193,633898146676459625116834734236),(1194,16913350765),(1195,36574175498446683272290329),(1204,255045270243748639153852997687),(1206,1531994),(1207,7822234731155253559447),(1218,9335115474518916210876),(1224,117111143178393),(1225,99517145047188),(1226,118210789040281),(1227,544989436484976690),(1228,33852800929542432855785502),(1230,215509513912350),(1233,127008492937417),(1234,1711436585125814325),(1236,3383607),(1237,382843905034723349),(1239,3136257270044453732370),(1240,2804202360970796040210),(1241,25692477869176789232009237),(1243,216059135492124),(1245,8855450583508270547144),(1246,93695551328666912121307177),(1247,93694961032856553415655449),(1248,3481957),(1249,76170813119896824822243413),(1250,12544632746364417777715),(1251,3481959),(1252,131405465510039),(1253,563016481055899684),(1254,1013428125940654233),(1256,1630365194897940522),(1257,76170591758913508307820617),(1259,3984938126017167007817),(1261,112163139592373),(1262,195720318345252),(1263,1603335349118509092),(1265,1603407919570575428),(1266,20737630264),(1267,1540287703517159503),(1268,1040449724912951465),(1269,108211478892380371997573199),(1271,127008023060630),(1272,544992184458739750),(1273,544996034964029478),(1276,195719982514212),(1277,1711436584387829820),(1278,3088753),(1279,23958855736),(1281,3416405),(1283,107597534220988089853354004),(1284,481938492147515469),(1285,1607831801718931476),(1287,3514709),(1288,139101912703165),(1289,27918278712),(1290,14020579443897663463516),(1291,4464494916890578583572),(1292,9445818439364976648352),(1293,33249260510084283572494386),(1294,127005875314838),(1296,3416445),(1297,563016479579480093),(1298,563016480049299512),(1300,120960574922947),(1301,1711436584052072507),(1303,9445818439365110866080),(1304,9445872482560639410336),(1305,64987621986560912378994857),(1306,1603350194404778020),(1307,16711753897),(1308,25569468472),(1309,3449209),(1310,1040453574143320214),(1312,4464440851152175808532),(1313,139104396091548),(1314,3416421),(1315,12618036865013413126166),(1317,4464548966684787482649),(1318,113262516822174),(1319,767590531287221683572158758999),(1322,196819494158374),(1323,120960574955725),(1325,623986465153501347355651407996),(1326,77380587593332631518388400),(1327,6936790977129120153673),(1328,1035941177416278213),(1329,1085460422754476057),(1330,127558852468902),(1331,12765583798754507153434),(1332,12987016787982039982112),(1335,7121298999746925764768),(1337,1711436585461358651),(1338,13208364209366475923529),(1342,3383639),(1344,4464526443737237594137),(1345,544986138151632964),(1346,6936790982076922478665),(1347,12986944727639021772832),(1348,1085495069049020623),(1349,999917328669417622),(1350,8302003217603054985369),(1351,127558852468899),(1352,3407993),(1353,3121273),(1355,544982289659494420),(1357,1612349146651091011),(1359,9445818439365111021737),(1360,9445818456959310553295),(1361,216059739791394),(1362,8781695141206379913374),(1363,139101174407316),(1364,138546787336250),(1365,9445602263833278406807),(1366,84627500849882925092773908),(1367,107603696140611235883851812),(1368,121510263562434),(1369,968387181864665239),(1371,1139534415682609309),(1372,8892375605648972603550),(1373,8560329682332281020552),(1374,8560329682332012576933),(1375,32342123319906909152313362),(1378,3984960641266122113097),(1379,1135006073419169829),(1380,9335137999663073337517),(1382,114855812059152071080288309),(1383,4464526443738177142804),(1385,12618036868861838114889),(1386,1603340847549161545),(1388,213860850753570),(1389,207266331328604),(1390,206716306628633),(1391,1071983718397690025),(1392,11363739320698083385380),(1393,11363460092572981239833),(1394,11806208971939237896224),(1396,129206844031034),(1397,544982289659535380),(1398,208915598762044),(1400,195720251088973),(1401,3136320333084090449948),(1402,77379554490089513994952863),(1403,120960574455877),(1405,9335137998564702724284),(1406,11437373174605591011353),(1407,1711436585058926652),(1409,1603350193397932105),(1410,959370086870974617),(1414,13577312605488510935113),(1415,8855491066420986871864),(1416,13135162713118159315017),(1417,3615953696699328118806),(1418,4464382312605236363284),(1419,195720318378020),(1420,1044962120432017571),(1421,1071983718196240547),(1423,66527702040612),(1424,1531274456680013844),(1425,544989436686442532),(1426,594269556538388458217621725344),(1428,1531274456680013892),(1429,11364045560524539576356),(1430,1531277205727518793),(1432,12617996332616565317657),(1433,4464526444837890097172),(1434,195728975347748),(1436,12986944728738600329241),(1437,4464364296557258154004),(1439,11363464596172608708628),(1440,3615985224646304251954),(1441,1612349146650828835),(1443,1787965339641208866),(1445,195720250949668),(1447,13208364209366475661353),(1448,13135162770849029660757),(1449,1603340847884443689),(1452,195728774242372),(1453,5132046388157991830479959915593896),(1454,563016481123303480),(1455,959366237170901128),(1457,873797844787806359),(1459,68727597834332),(1460,563016481458847800),(1462,12617996334815924117529),(1463,995364245246713912),(1465,8302034753246813757629),(1466,1603343596931948585),(1468,1071984270166532259),(1471,77380144857965714686615757),(1473,1531274456545697812),(1475,1657393389933281360),(1477,1891580569482674205),(1482,13577312604387119996969),(1484,1540340484101824594),(1486,128656686538949),(1487,963886879764799528),(1488,15705358435),(1489,1085494518219350169),(1490,11437274092115052650534),(1491,9335115474518916210869),(1492,633898146676441619514552549552),(1493,8633941019887496151101),(1495,106115154305177),(1497,130306893586637),(1499,139103322218668),(1500,9445746396615688069273),(1501,7121298995898702102685),(1502,127006345191593),(1503,167680758104094),(1507,72846562326919315621159088),(1508,1040442578087477443),(1509,12544200348022960529433),(1510,1058459725174702275),(1511,208919893876844),(1513,1044962122110001350),(1514,3800443657084633423922),(1515,4612231001816760426552),(1516,1711436585126076507),(1517,905316444572688534),(1518,13577312606038266601520),(1520,11437233557518980358191),(1521,22971951976621062603735068),(1522,9445818464106941358256),(1523,195720318345284),(1526,1540282755714834502),(1528,93091900048575593386844185),(1529,1711436583984865309),(1530,1711436584387518493),(1531,132507057873052),(1532,963886874597425235),(1533,563016481123041336),(1534,905316444572688532),(1535,8560329699926614810820),(1536,1540281106178498585),(1537,9445818463007429746864),(1539,9445602263833278390425),(1540,242661940399196172998576349234),(1542,15704498285),(1543,737338),(1544,3984978655114875707442),(1545,1035950524204638402),(1546,1085498367583789254),(1549,1878059875398467634),(1550,819747501359702073),(1551,117110941851805),(1553,4612231013362437939256),(1554,1044957722989633672),(1555,11437260581316170539046),(1556,123159933796447),(1557,1540282755714834454),(1558,1531274456545771597),(1559,8560329704325131124887),(1560,6166585413865649138679527527186440),(1561,22971951954095916701679640),(1563,1603340298128564265),(1564,1878054926186668085),(1565,900822185760301114),(1566,2072682),(1567,2072675),(1569,27505866598602031528951835),(1570,139103322153108),(1572,1008921229187940551),(1574,9445818439364641153184),(1576,8302003213204337139848),(1579,819750801170038951),(1580,8892344059559652229273),(1581,122060220588185),(1582,126038375449184045097173028),(1583,123159329726664),(1584,64379764447928394629660708),(1587,1884259),(1588,218259165700130),(1589,213860716535842),(1590,120960574849045),(1591,1085498367583903945),(1592,1085496718383702214),(1593,1603340845535633449),(1594,8892344063958369771673),(1595,1657386792662081613),(1597,9445737374571684036767),(1598,93090424430653484034334749),(1599,11363577187812761837597),(1600,96717644530287048760139807),(1601,1540282755446382614),(1602,1603340846676647972),(1603,886454532439454422123831173156),(1604,1040449724778659998),(1606,1040449724912951449),(1607,8892375605650046771353),(1608,14363033683),(1609,102266125508775),(1610,12101446958458664722457),(1612,128654940856372),(1614,841827035218026043279745056802),(1615,1603343596932210761),(1616,9335137999114458538165),(1618,208915598319661),(1619,1540282755445907475),(1620,99135717566478937183559705),(1621,77380144848956864553558189),(1623,1135024216569454745),(1624,208915598368813),(1625,1603350193733214249),(1626,762600988545306953025147281458),(1628,1071983718196240559),(1629,1585320401457225760),(1630,104575662488404121520398365),(1633,12544222867120810532893),(1634,128106796474565),(1635,72544109475046431921832072),(1636,1540282755446382662),(1638,486442641329258546),(1641,123710025162926),(1644,633898146602654643219580125360),(1645,9445818460807668277424),(1650,77380144857966262831554733),(1652,12765570287955625025562),(1653,8892344074404200194208),(1654,14765695045),(1655,1076486768202145989),(1657,1085496718383702182),(1658,195728774242340),(1660,11437233557518980341782),(1661,229253677752355),(1662,231452701007907),(1663,132506654728361),(1665,11363640238757300838436),(1666,8301994212603360493704),(1667,1071984270166909123),(1669,1603402427918024807),(1671,12483723315),(1673,120960574726297),(1674,139101912670389),(1675,138554371817629),(1676,117110606307481),(1678,130304745840813),(1680,209463542431794),(1681,3136257265096450080786),(1683,102762089260012943863881765),(1684,1040449723704877209),(1685,13135613063733839470612),(1686,26106159122),(1687,8892402623947866644649),(1688,14314907612571175788578),(1689,4464598508477295796265),(1690,12986944727638283100185),(1691,6896781869252390906636369075257364),(1692,1085496718316462281),(1693,8892344059559786389657),(1694,4464553468634811793458),(1695,68727597793340),(1696,869295345141883030),(1697,14021056788617881100317),(1698,1531271707766693965),(1699,1531274456948449300),(1700,4464494904794943995929),(1701,54709944536219619337011256),(1702,36573621997040880392273975),(1703,208924121595996),(1704,544994384287301682),(1706,12618009845614806229017),(1707,1711436585461522509),(1708,9335137974922853712041),(1709,4464593996081776754743),(1710,4464503924089967542294),(1711,14021128846211247677481),(1712,8892344074403931758751),(1714,841824919413230137012828405778),(1715,16711999657),(1716,11806208975238511042597),(1717,1531292598890307604),(1718,1711436583985127484),(1719,7140240110045289810226628444880928),(1720,831994842449487004186045874184),(1721,130305819451548),(1722,1878054926387961875),(1723,11806208974138999431207),(1724,837768498012119080),(1726,1062978718233084015),(1727,1076486766054400162),(1728,103366241132713),(1729,968380035307593881),(1730,1080969476504428716),(1731,594281041407439254392038260872),(1733,1540284404982276118),(1734,213307940339721),(1735,72846488539946320928448670),(1737,1711436583984922653),(1739,12618036870511374032969),(1740,3136315827835799674905),(1741,1085498367583641769),(1742,1711436585058967637),(1744,6815701749346197538292087801585689),(1745,84628386433223247282774036),(1746,1387139475112747028),(1747,1040437629345521833),(1748,1139516820744839325),(1749,2804202359321729925138),(1750,77379517592082922199187608),(1751,1139515721300426910),(1755,1080969476370210990),(1756,66527030820914),(1757,66527634800690),(1758,130305551278274),(1759,215509111209993),(1760,12986944728738130567197),(1762,8892344074403931758752),(1763,76473450484245892672528553),(1764,1058473471284469929),(1765,544994935116832809),(1766,9445818456959444811977),(1767,4464553468634677575730),(1768,1085494518890553545),(1769,1013430326977274009),(1770,54500619694765224065958981640206401561),(1771,15906611389),(1772,131407344877727),(1774,130305819582628),(1775,14631485523),(1776,954870333856481429),(1777,1035928530884771990),(1778,123709488226505),(1779,77380144857966264442167465),(1780,986405428530610329),(1781,2924887),(1783,66527702114372),(1785,1711436585126027349),(1787,14462751801482010001480),(1788,14646948997100780822546),(1789,195721459228708),(1790,66527030706212),(1791,66528037658660),(1793,195719647174733),(1794,1711436585125814331),(1795,1711436583582212125),(1796,94569275646117),(1797,1711436585058967643),(1799,12147204133),(1801,113945058964857730441420825),(1802,841875396936855634204349661252),(1805,66527702081604),(1806,188572821504050),(1807,195720317820963),(1808,6652907677583645515864133500911624),(1810,11437233557519181594646),(1811,116561924366499),(1812,954862638013374616),(1813,6491123774564741343056225133461536),(1814,990909029500231852),(1815,104465886945443),(1816,11476992165),(1820,117110136406169),(1821,7896161336631934386328),(1824,118209782268057),(1825,132506654990537),(1826,14020088499305101926459),(1827,11437247068867953737750),(1829,1044948926493917320),(1830,1013428126947328150),(1831,107603031922717144818294820),(1833,76473450430195000831123629),(1834,1040444776573755561),(1835,1085496718316200105),(1837,122060220391577),(1838,8301940162808614428822),(1839,102265051635863),(1840,1080966173539803194),(1841,837768498012176421),(1843,878301993499820183),(1844,14020606465495427686492),(1845,4058770141606545367113),(1846,127006345191599),(1847,1004412131129745566),(1848,1008908583193346100),(1849,873787398823288983),(1851,4464553463685130420279),(1852,633897843965294802699697062045),(1853,77380144848953015792959657),(1854,8892344075503913148569),(1855,88255385108873683681992741),(1856,72846562344937564031951017),(1857,8892235963821471350937),(1858,122060220784841),(1860,963877533245440151),(1863,123709890928812),(1864,819742003801809045),(1869,1925178),(1871,11363487116369768685587),(1872,2072666),(1874,116556621914203),(1877,12544200348022960726045),(1878,103366241099939),(1880,8892398125847408255189),(1881,8633941001195530043449),(1882,1693459025222631545),(1883,959378882359926933),(1884,4464548965035050205204),(1885,76473450484245342916714665),(1886,72846562344937562890952873),(1888,123709353722004),(1889,1878069771338784859),(1890,10256777044239291965461),(1891,864795043109781656),(1892,1711471770639016027),(1893,633898146676441610717519790248),(1894,132507192058014),(1895,131407411994782),(1896,113262651236535),(1897,69823399142077063520346248),(1898,127558852468905),(1899,132506654793897),(1901,1071983719337189542),(1902,123149664657433),(1904,131953945608298),(1905,7121231435306550722696),(1910,7527140876318724554900),(1911,14294949957),(1912,124835942883499305475727394),(1913,9445818456959444656288),(1915,563016481458626613),(1916,918840439003775129),(1918,860289795624386711),(1919,4464382312605236477972),(1920,544994384891535410),(1921,77380107761789741217128608),(1922,9445602261084432310432),(1923,1153045213423902880),(1924,1925210),(1925,1612347497383321641),(1928,14021128846213328314451),(1930,66527634685988),(1931,9298240005711365873700),(1933,544982289659494429),(1934,8302034753246813757593),(1935,810731503931039785),(1937,72846488539946319787458718),(1939,8191322743263917785246),(1940,112163139526820),(1941,1080981572541087827),(1943,90717830266948),(1944,123157786034344),(1945,102265185853589),(1946,1711473419906547771),(1947,4464494916890578559001),(1948,16107151469),(1949,72846562344933714600403120),(1950,1711496516295360637),(1951,1711506412571197652),(1952,138554573144173),(1954,1878047777616207907),(1956,963870936712634520),(1957,195729177788484),(1959,1711499815500619836),(1960,105565196853305),(1961,1040449173949014168),(1962,14020660535082456973498),(1964,873798943896707223),(1965,106663500767381),(1967,756688308402659385),(1968,100067638714425),(1969,4464553463684929085493),(1970,105565600006207),(1972,126035128889809657284673589),(1975,7221379717263090432829185858117660),(1976,113262651170966),(1979,127008492937423),(1982,8892344075504718577857),(1983,1603350194001715241),(1984,9445818463006825767088),(1985,1008927826593300680),(1986,15052921508301967499330),(1987,138554169589859),(1988,13135135721761327120452),(1989,1603410125640269892),(1990,8892344075503443386521),(1991,229260322119787),(1992,1603350193397997645),(1993,5192893616666457123424463413010607),(1994,633898146602663654818626011310),(1995,563016479982395465),(1996,9445746381770938777753),(1997,8892344059559652171936),(2000,841827035144198526891679121442),(2001,72846082585455016682102953),(2002,102761830983068566870712357),(2003,968380585264734377),(2004,36573142359167619555549221),(2005,1085482422651699358),(2006,954852741670437013),(2007,1139543211641413805),(2008,1860040527677186101),(2009,5192893617573557325527650999599297),(2010,8892393616748611903657),(2012,918840439003750556),(2013,762637562979068767858810331186),(2014,9445746397715535069340),(2016,106115154436265),(2019,66527702081572),(2021,1531274456545517588),(2022,126456052408487),(2023,1153060608667254845),(2026,7379454280955094016037),(2028,93096623032126379175354388),(2033,127558852419759),(2034,127558852796623),(2035,14228717637),(2037,99517682000020),(2038,1612347497383387183),(2040,8523364145387386757278),(2045,8781690621113876734121),(2046,7121298999746992791705),(2047,8892375578158967365768),(2050,5192851522472700311601660032172184),(2052,881451091072499805440369197074),(2054,9445602264932790034585),(2055,7084306412612870471737),(2059,1153052911347556512),(2061,15385147566257502584885),(2063,8560113508450185797768),(2070,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f403689d30185 0x1044ad8013131e 0x24370813d1312 0x1060098d67027a) (w 0xa1c14683b70f15 0x21043828cfd0bba 0x212c44b826114aa 0x249c7b489a5064e)) (q (w 0x71c3858719131e 0x170c1f180410026 0x135406889008097 0x1c6449388971122) (w 0x377c303897b0b86 0x24e403689890db6 0x104009807f12b6 0x29cc74d4053827a))) (q (q (w 0x2609e89890012 0x28d403d817b0575 0x225c0298841117a 0x377c02588ed0012) (w 0x1fc4bd863d12b6 0x262449c80130c0e 0x1c2c4c7806d027a 0x10436d8719124e)) (q (w 0x1c2c4e140098dba 0x241e9894b0082 0x359c09e89890db6 0x260098a370026) (w 0x4e0168e8f0fa1 0x1bc419586470e9d 0x15043a740418dea 0x2a42020c0410a86)))) (q (q (q (w 0x19f479d404b805e 0x1692029c1550b66 0x120c1f5406d9ade 0x1fe132819f14aa) (w 0x17f2046c0d50f0d 0x2b476740c39d9e 0x35e1e484f081a3 0x3b02070c3491b89)) (q (w 0x3c603d8e390322 0x284208ec53d1651 0x4f67da86570caa 0x33aa0b8c27d1d05) (w 0x12e401c41818aca 0x6fe2a78c2c833f 0x74e5d484890d79 0x2d1a0ebc60f1bcd))) (q (q (w 0x19450341df8522 0x18241fd80808423 0x8967668aa4842b 0x163c7bb4233975e) (w 0x91663d85be847f 0x34644ed83cd09ed 0x5746e2424980f6 0x96e04188d4849f)) (q (w 0x20c38980e10509 0x58c66940e182ba 0x166a130c4c11cfa 0xe641308873026e) (w 0x57438d8dc51cfa 0x34641a18ec084c7 0xba4480426580f6 0x5dc4c1425b84b6))))) (q (q (q (q (w 0x1b9c6488269922a 0x1bac6e9808311aa 0x14f45b4426f9202 0x263c141c94b1312) (w 0x50c77c429392ce 0x57412d82931b8a 0x50e4ed8d1904de 0x15c4ad8b331295)) (q (w 0x14c412d83350572 0x50c25d8bb90aca 0x4dc1ce42b181c2 0x252215ac67d0d4e) (w 0x502166c9591666 0x108c33c8c130016 0x2e07080830722 0xaec02b8a250599))) (q (q (w 0x2c15a86291c62 0xac4131830f0dda 0xac137825b0106 0x14c40ae8f070b7e) (w 0x2ee423284730aca 0xa4c07081430976 0x9bc12d8bb90aca 0x2e07081430976)) (q (w 0x2c38d82650525 0x2e12d826f01c2 0x235437286e104d1 0x51c50941418106) (w 0x9243ae89670282 0x506480825b016a 0x26dc619880900d9 0x350c049821d08ba)))) (q (q (q (w 0x29f441c8aff1a9e 0x22244c18a031442 0x1a44373888110fe 0x2744c786cf0d66) (w 0x25cc364837f01fe 0x102c371895b1296 0x2c480825b016a 0xd0c68c400b8282)) (q (w 0x2e0a0800b1bd2 0x24e24c85fd0c29 0x50601b88731649 0xf641fd850b0d99) (w 0x98e2cb81438a1a 0x396c14081370729 0xadc0a082630066 0x2c1a3825b0dca))) (q (q (w 0x165c28741418106 0x2a9c06081510016 0x24c61242638282 0xdc1fb8a8b0382) (w 0xadc06280c104c6 0x2c04186c9154e 0x165a049c141068e 0x304212850f07ee)) (q (w 0x396a062c151018a 0x82c6d78141826e 0x1c1c23780c51462 0xae477c8655097a) (w 0x20b404987111ca6 0x24e37183470016 0x1b344408a211e7d 0x24c416825b0dce)))))) (q (q (q (q (q (w 0x2d40a38966818b 0x20b412d86cd1102 0x64a049c0c50126 0x20c0a140c59c4e) (w 0x28c065414384b6 0x96c149414782a2 0x38604980e1105a 0x3840ae82611b89)) (q (w 0x50a070c0930016 0x2c04980e10b12 0x25ec2e180148017 0x24e3078422802b) (w 0x17ea070ce8f1c59 0x1bc20a1c62908ca 0x86c3c340cf819e 0x7061e089df0bba))) (q (q (w 0x1d2a10dca4f129d 0x149c2928c690a72 0x26344f9897a84b7 0x98e60686f084c3) (w 0x29ba132c0fd0aa5 0x1b4a134c0371da2 0xd1c02787070ade 0x15c413d8dac809f)) (q (w 0x13d2137ca430e0e 0x4dc7374281801a 0x15e42978c288527 0x7cc0f887548563) (w 0x8b476280be83e7 0x2bea116c14b05f2 0x19fc61742b59942 0x31bc4d189ef0c02)))) (q (q (q (w 0xb665088984859b 0x2f43a980f3029d 0x18a42f88d7e817b 0x39cc06440f39926) (w 0x1e340d440c982a6 0x4342da414f8eae 0x6a65f08be282a7 0x332108c2f30421)) (q (w 0x12c421640cd8c1e 0x89c0f542db879a 0x3d6403841eb83d2 0x392c1e481eb035e) (w 0x1c600b82db005a 0x13c2050c0a117b5 0xb41e6842d08d6 0x1c401c81b303d6))) (q (q (w 0xed45664071802e 0xacc68180570bc2 0x31a43ee42b3864e 0xfe425b842a85b7) (w 0xb9e3b5875685c3 0x2cea174cf5905a5 0x147c242f385ea 0x1b0c145828d0bc2)) (q (w 0xbe61d786cc800b 0x2f3203cc0791085 0xb0c52a430387fa 0x17d2161cb131096) (w 0x74e13e860303a6 0x3c12e82e70459 0xf045058c84845b 0x276c08682b885cf))))) (q (q (q (q (w 0x5cc0e1431d805a 0x70e1268c5682e7 0x125416981371499 0x12ac012880c849b) (w 0xcae399880c864b 0x10d421781f11361 0x1cfc3108623052a 0x11a4262433590a6)) (q (w 0x14cc5ea433d8f8a 0xd4e778880686a3 0xb721b1c6e91819 0x163c0af42dd830a) (w 0xac44743678072 0x239c03288b686e7 0xe2e4b78f7086f3 0x13d21c7c3c11bdd))) (q (q (w 0x159c0c08faf1d6e 0x9f47cc439382ba 0xe8e5648bb68733 0x12fc25c8ed1040d) (w 0x52c5df826a874b 0x168c2d4823b0afe 0x18fc25385350132 0x8e01181c518ee)) (q (w 0x35421d7c28719f1 0x1ba44ba43b9850e 0x119c0558510877f 0xf4e1fd86011632) (w 0x4ac0ad8a4d1061 0x1c6c7d189db1432 0xe0a1ebc4b9097e 0x21fc4d4835d0232)))) (q (q (q (w 0x403a1aec88b0e7a 0xff421e43e99ebe 0x2954120814e87d7 0x2a4c13143ed8b86) (w 0x101e2e28d3c87e3 0x28646f3812b1d99 0x1b4a206c27d072e 0x1ae220ac27d08c2)) (q (w 0xa473c442b8cf2 0x10e61b7839a886b 0x10f62758f1b00d1 0xb1a229ca8d0015) (w 0x3162148ce1f0522 0x334c62d445584fa 0xa9e15386f288bb 0x544050445f8bbe))) (q (q (w 0x1c603c80710143 0x346203cc01d18a1 0x11be0ae818113b6 0xe5c7688bb31f01) (w 0xa02239c6d304fa 0x121671784819452 0x33ac2db84730712 0x1b4c2b283a50e36)) (q (w 0x121e25d8bb888e7 0xe540b081291ee1 0x164474841299da2 0xe564d189ef09ea) (w 0x290a244c647136d 0x1c6c1d187070ca2 0x4dc24c8038891b 0x56c1cd85bd04ae))))))) (q (q (q (q (q (q (w 0x19545218a110ada 0xe6e35086a30e36 0xa02251cc0d1c09 0x363471040d781ae) (w 0x22c11a44a58ea6 0xc7c5fd408b85ca 0x8645fd42358c76 0x3dbc27544a78c76)) (q (w 0xf747d089b30a92 0xf0420b841308b2 0x2b5444387fb1406 0x29144ef817f030e) (w 0x3dba209c5c31102 0x4417b8f3715c6 0x1eb450183c10826 0x277c0c288870ff6))) (q (q (w 0x104e2e18881148a 0x105e0db89351ca9 0xe2258c28d0e59 0xeec77844c587ee) (w 0x1d8c21e44d581aa 0x2a5a21ec74b1a46 0x1d2a270c6c10bb2 0x26dc6fb44f39bf2)) (q (w 0xb4c7148de289f7 0x52c0a4806a8a03 0x249c1888e2b055a 0x1e9c3978765122a) (w 0x133463484d909b6 0x222c39e88810f5a 0x1ac633873e80d7 0x714621406b90fe)))) (q (q (q (w 0x320406e85d106be 0x240418881991306 0x3d9448a81ef124e 0x61446a806b1dae) (w 0x1f0c348818702fe 0x1cf444488391102 0x1882035c6cf1116 0x71431a842f0cea)) (q (w 0x220442a885d0e96 0x6662e288891072 0x14120e2c0091319 0x3c0a1afc4d31c3a) (w 0x1334750407380e6 0x188c0f98620885f 0x96c29a852483e7 0x13666d6870684b7))) (q (q (w 0x18a20d5c1c90355 0x1b340e241c983a2 0x13a40318d2283a3 0x19475c406389ce) (w 0xf8c3ee82c28a07 0xb0e2e184d31a7a 0x2462e385c90121 0x34c2282c2410ce5)) (q (w 0x17344de84db0e4a 0x120c33945098fba 0x142e0d28b4313e2 0x4fe006813f0501) (w 0xa061f385051535 0x329c363877f0a45 0x11661584d3008a 0x37e44080df1d85))))) (q (q (q (q (w 0x1852282c0090c31 0x2430d45138012 0x149600486128a47 0x1c7a294c0091315) (w 0x244bf452b8012 0x108600484208a6b 0x7ba2a6c0091281 0x2400a41ef8012)) (q (w 0x3fe00480fe802b 0x98202ec00900b9 0x2403542618012 0x1ae0b681148013) (w 0x23ac29482f11249 0x7ac6c28bbc822b 0x259a0b6c1b705c6 0x18240b642e38a5e))) (q (q (w 0x3b346cd416d802e 0x14be09585f685e3 0x71229aceb30a69 0x3d840e245539ea2) (w 0x16062b787d08aeb 0x4ba09ec7130279 0x182476a412f8cfe 0xb8630082e08b3f)) (q (w 0x88a2d0c6cb0a51 0x1c4c1a442238c12 0x16ae53180ba8693 0x2ab208bc60f022d) (w 0x3c5c29445b585fe 0x16fe1188d1c8a53 0x7ea264c9bb0991 0x180411941fb8052)))) (q (q (q (w 0x16638d80588467 0x1aaa19ec3cf0679 0xc03f43cf8d52 0x1fe36180908007) (w 0x259a048c44512cd 0x164c4b3443f887e 0x155e2ab8966888b 0x259a2acc55912cd)) (q (w 0x15744b3455b8ab6 0x16262c489668abb 0x259a2c5c58b12cd 0x16544b3458d8b1a) (w 0x15862b089668b27 0x259a2b1c56312cd 0x145c074455f8abe 0x113e28b844e81d3))) (q (q (w 0x1132224c5170891 0x145c003444d8a2e 0x15ce28b8572800f 0x165a2bbc5170aed) (w 0x145c37645958a2e 0x145e28b859a8b2f 0x32d22cdc4cd1299 0x180c20645d38d86)) (q (w 0x5961458164881b 0x1fa00fc01f0839 0x404a407f8d82 0x62f68241029e) (w 0x2560ac855d0b71 0x53e72082530631 0x94e6698e850071 0x1eaa20ec60114c9)))))) (q (q (q (q (q (w 0x93462d42898512 0x35b2126c0a5132a 0x22ea2ecc4cd1a42 0x17ae17b8915005e) (w 0x2b6a2f6c5cb12d1 0xf822f8c6cb0a7a 0x149a1f0c5cb0cde 0xa5c09d811b157e)) (q (w 0xe0c10781f50d8a 0x36c18483070702 0x14cc40840db86b6 0x6946b485088237) (w 0x14642d4413b858e 0x348a0fac4a914d2 0x15fc19543098a7e 0xcae2d4806d08f6))) (q (q (w 0x348a1adc53d0265 0xa54621447b80b6 0x14263ed87dd19d2 0xbb61f383bb05d9) (w 0x1f0c65e80d909ad 0x31a43a540d98fb6 0x149e2a48bca89af 0x3eb22f9c71102dd)) (q (w 0xac0c98e091c82 0x1034383810d0ae6 0xd1c0598aa71d42 0x111401c410d8e22) (w 0xf8c589440d8b26 0xec422544458b96 0x276c25f8e7c8763 0x12e42c585bc8897)))) (q (q (q (w 0x9d412a86ba8ae7 0x12e424c86b48b27 0x17de0aa8ecc8933 0x107e20f849308e9) (w 0x124e2ac855d0059 0x9e01580270aed 0x32e2069c0d31de1 0x3b1a2ffc0391d9a)) (q (w 0x145c16b85c1014a 0x91c16bc5b71d42 0x130410580330e0e 0x95416b42478e1e) (w 0x130410582470d76 0xce019870f0e0e 0x12e40ee84990b6d 0x7747c085b683bb))) (q (q (w 0x1aea0eec4b9059e 0x9fc2828f81083e 0xd341bd81dd06e6 0x1c3c38386e51a2a) (w 0xb420eec4b9006e 0x156a123ce6d1566 0x202a16bc5311a8e 0xbd446a441f8e5a)) (q (w 0x1740a28dfe85eb 0x131a0a2c8ed01fe 0x64212846b0916 0x13c44c883fb1346) (w 0x290c5088c068917 0x1c4413e8dc70caa 0x1c4c5db85c08933 0x26c33f8222898f))))) (q (q (q (q (w 0x5c4307827d04aa 0x9561a58c068137 0x181636589fd1619 0x181e13b82311f31) (w 0x131a051c0a317b5 0x1c4c303865d08da 0x2914510845e88db 0x574236865888bf)) (q (w 0x280c1548c8488db 0xa9c2f242a9948a 0x952153ca451442 0x95613e8a430e22) (w 0x17942e482190f0d 0x26c0eb44c78bba 0x1c1c13b8bb68137 0x13c213bc7131f32))) (q (q (w 0x1cc43e346079e0e 0xcce2a485450666 0x15ac5dc84bb1421 0x28a13bc71304ee) (w 0x3e0c10540a382a2 0xe24439837d0e0e 0x272439a45458e22 0x34ec74080591d9a)) (q (w 0x177a02cc60304fa 0xb8a2b5c649030e 0x28bc23581370262 0x54413e86bf19b2) (w 0x1836756800c8c17 0x78c0f2860f0035 0x193c029839e83c7 0x156424989db04f6)))) (q (q (q (w 0x18465e9850c83cb 0x181a1e4c3c91791 0x25cc2b7871302ba 0xde417b8a168c0f) (w 0x15fc4ce4613916e 0x25544d2898e8c2b 0x181e3038a108c2f 0x60230ccd0f1b75)) (q (w 0x27fc44a461b82ba 0x249c17289008c3f 0x3d22317c1c50c43 0x14940f641af835e) (w 0x1c3c0fd46318036 0x18ee2b38d1303f7 0xae4383807d1485 0x159c387863b1a2a))) (q (q (w 0xb40c883e88c77 0x346415c82b700fa 0x22e2328c1c51a2a 0x14d41ab82fd1bfe) (w 0x346415b86e102f6 0x14d2329c63b038a 0x5ec6ff85358dc2 0x195e0e2863b1172)) (q (w 0x18c40f481b31b6d 0x18ec6c3801b0a4a 0xfa4009801b0ca6 0xa4015862f038a) (w 0xd5c29a41e98ca2 0x7a40bd865705fa 0x7a63af863b038a 0xd5e49382fb11a9)))))))) (q (q (q (q (q (q (q (w 0x76c17443e9838a 0x3d6402a8107018e 0xfa40c684f90796 0x18bc71c807b1a32) (w 0x31e328856f03d2 0x41e45e82fd124d 0x3a2063c1c5018e 0x2ac7d38055071a)) (q (w 0xa44c984f90796 0x3a6240802c80ab 0x1d5a0edce1b12f5 0xf840d28c1b18d2) (w 0x2e94147808b1fda 0x24e448a898312f6 0x271c4d48901117a 0x1b3c440888710fe))) (q (q (w 0x18d43a4826c8117 0x6646348291033a 0x21fc4d48881148a 0x1d41c281f5046e) (w 0xc4c4d488390e7a 0x22244458db9062a 0x1b2c14787d910fe 0x24544c185c50296)) (q (w 0x24044b988bd1272 0x3a847b2808b0bce 0x344c49380c70dca 0xed417c4199838a) (w 0x7d615a81e989e2 0x6660e280c70332 0x260a11bcba1163d 0x1b544408a451696)))) (q (q (q (w 0xa4623484c884db 0x7d60e280c703e9 0x27c2174cf1512d5 0x25ec0cd8f15081e) (w 0xadc76b82d302f6 0x2e405f88d5010a 0x22243ba814b0b6a 0xed479740b98daa)) (q (w 0x2e402b84f9057a 0x346445e89730b8a 0x17449389831272 0x714063819903ea) (w 0x35544ad40bf8dc2 0x29f445e89731202 0x256a0ccc6cf10fe 0x6642b043138af6))) (q (q (w 0x31c0e280bf0ace 0xaf40c888288333 0xe160c782b6862b 0xe360578401001a) (w 0x1b941c6808b124d 0x2fc2b081990ae2 0xc52045c0c7038a 0x22c0ccc2bd031e)) (q (w 0x172045c0bf0ae2 0x22f218ac0bf0ace 0x24e449389830172 0x159c0e2831512e6) (w 0x15c04580c7017e 0x15fc2be822c8173 0x249c45e89151496 0x1dd44b988d51272))))) (q (q (q (q (w 0x1b94445873d1112 0x2e605c84f6862b 0xc521c6cf150f39 0x5ec174838d150e) (w 0x2e41da84ef057a 0x360436a88891072 0x714063808b0582 0x15c42b085670a62)) (q (w 0x22e3708d19017e 0x240205cc56703e9 0x249c45e895b1b46 0x26a402b86e50436) (w 0x2e4444877510fe 0x113205fc1c51d6a 0x256a0fac44f0636 0x2c6415883d917da))) (q (q (w 0x7d41e4800d000e 0x18047218ed50032 0x12b2003ca7d00fa 0x32ec04483e7083e) (w 0x1f2c06a89e70b4e 0xc4c0a584d31b16 0x22f44ad891512f6 0x20e40038973124e)) (q (w 0x102c43f888914fa 0x17475086cf0d22 0x2fc04581c5018e 0x220a003c0b90dca) (w 0x249c45e88d50626 0x15842b88d8112e6 0x71405c80070a62 0xb41c280d6800f)))) (q (q (q (w 0x22603e808b0b02 0xfec24586090c21 0x2fc2898cc6817f 0x384c12e832a817f) (w 0x25ec46a814b1496 0x25cc49388bd122a 0x222c41c873d0dca 0x1a4416686cd1112)) (q (w 0x13bc6c08019017e 0x2e404485310ac2 0x1f40038581005a 0x22c20581c5018e) (w 0x5ec78a8982800f 0x71427c82bd076a 0x6642b84089800e 0x9b2003c0070112))) (q (q (w 0x2c140bd84f7076a 0x714063800700f6 0x1bfc19e40078dc2 0x34542b78c4509e2) (w 0xd340094089800e 0x2bf44ad408b869e 0x2e648088bd122a 0x345404581fb0111)) (q (w 0x1f644934089800e 0xc3c0e28973117a 0x22400383411eca 0x2e605c89268117) (w 0x1cf445e8edd0705 0xf7c19440bf9116 0x15ec3e58d8b029a 0x24e44ad897306b2)))))) (q (q (q (q (q (w 0x59c05f88bd122a 0x1b3c493887f14fa 0x71406384811d42 0x34542b78341061e) (w 0x169a0b3c089000e 0x23520ccc4a10afa 0x36c0cc822d090a 0x24e44c189730296)) (q (w 0x2fc1aa88bd122a 0x13f41608341061e 0x20e444087db0f86 0x22243ba888b0e7a) (w 0x71468a856f0d9e 0x3a8437080c70112 0x249c003808b02ce 0x2260038d150b02))) (q (q (w 0x256c4c1828f1e01 0x222045c901122a 0x1c68a856f1a26 0x36e4107807e800f) (w 0xc14269831301b2 0x256c4b9828f06ba 0x1cf41c08901122a 0x222c3e189a914fa)) (q (w 0x22a03fc88110fe 0x2263728ea10dc2 0x23b449385530ef1 0x1b9402b81c5000e) (w 0x2475040bf988a 0x74444087ad15c2 0x343c48a805d12e6 0x23b40e289270aa6)))) (q (q (q (w 0x1e00380bf0dca 0x165405580191da5 0x32340568b1b15be 0x264f789a307f6) (w 0x265a05fc5391a69 0x10c43ac40c79742 0xa2c25840d987ca 0xeb435085f481b7)) (q (w 0x13c40828dbd0b82 0x59e5218567188a 0x7120cccfe705f1 0x746370800704e2) (w 0xe20fac4cd0a75 0x133479b41fb8b1a 0x86e2e18692841f 0x280c3ee8fa513bd))) (q (q (w 0x171c4d9422d948a 0x6243c4846284bb 0x7c20d85e901ce 0x5a4522886b138e) (w 0xbe41308881110e 0x18b40e286cd107e 0x26240c589830b8a 0x2734480401f92f6)) (q (w 0xd5c17e82e5117a 0x2e54133818881cf 0x199c23b41698132 0x1e1440381690956) (w 0x3d2c57883bb1de2 0xa54522885510d6 0x36ec440888710fe 0x18b42e286cb1bfe))))) (q (q (q (q (w 0x252c4c48c91122a 0xa640e289271306 0x744205859d000e 0x324430c41698dca) (w 0x1c0b481c51306 0x334c4d141698dca 0x12aa133cffb0313 0xfec133426d86a6)) (q (w 0x5f41368b9484cf 0xf0c443887f10d6 0xbe4366883f0776 0x26244c185c50c5a) (w 0x199c13388d506ae 0x102c2ce86630316 0x62e4c48983124e 0x2ffc20d860911a9))) (q (q (w 0xed4443849d10d6 0xbe400f86cd03c2 0x26244c184fd0816 0x7e493829901ce) (w 0xbe441f89ab1dfd 0x343c47685530622 0x18b42e2818b003e 0x260c4a58989122a)) (q (w 0x1b940b481c5124e 0x7e37081d1000e 0x622048c09108e9 0x28f2073c3fb1972) (w 0x334a068c0e701a2 0x34607380d10d0a 0xc92073c5890a19 0x13340bb41699a8a)))) (q (q (q (w 0x23c43f388da8313 0x62e48c89211236 0x24520e8c5c51285 0xa946e741e19a9a) (w 0x171426684eb0bc2 0x23d447c88d70782 0x29142ba8dd111e6 0xb946a842679406)) (q (w 0x260c48a84cd051e 0x3a84493894b1202 0x71437086e5000e 0x177407689ae84db) (w 0x9c63158a430bbe 0xac6266853f1d55 0xc6215ec6890e8d 0xac469142e9849a))) (q (q (w 0x291450186890bc2 0x3544440828b051a 0x61426685c50da2 0x17740768d228563) (w 0xb5a188c62b1486 0x34547f5870700ae 0x180435f837316b6 0x39216bc70f0982)) (q (w 0xc4416b80e59fce 0x13346a880d5052e 0x87c41288ed1d42 0x280c3d686e5122a) (w 0x2204443887f148a 0x3b5c1ab88d50da2 0x252c493826d003e 0x87e4c185c5000e))))))) (q (q (q (q (q (q (w 0xa346918fa50bc1 0x1a2463f8af285af 0x1f747a2831195e2 0x1b544408a450f5a) (w 0x17142a98d0f11da 0x13340724315922a 0x396003894b1d42 0x171431587010249)) (q (w 0x2edc0ee868e824b 0x39ec13c86b50496 0x1304136870f0c1e 0x94467441dd803e) (w 0x348c3968c430a7e 0xf9c3ac424b8776 0x3ec2e28dab157e 0x92c2f084eb09ce))) (q (q (w 0x30dc57884cd0b8a 0x18c298803281f7 0x57c45e83670b1e 0x3ec4ad82e90a5a) (w 0x77446a8c371e16 0xa5c07284c1024a 0x1f6c3ee89c701aa 0x21fc4448a451406)) (q (w 0x9b43878881110e 0x3a8426689150b8a 0x87c4bd86e5062a 0x1c4a5801f1306) (w 0x3ee09084a48067 0x2c4c5a0824113ce 0x1fdc40d884b058a 0x256c49c80e507c6)))) (q (q (q (w 0xbec45e89cd019a 0xcc36a835705fa 0x1b9418a8ea1099a 0x9b400f86910b3a) (w 0x1714003894b124e 0x7e10f897b1306 0x19474f8d651629 0x7e370801e8067)) (q (w 0x280c3ee8fa50bc5 0xcd441e40e5948a 0x2b142ee82970a7e 0x13342e58c110782) (w 0x7e00f81c48243 0x31f4033412580ba 0x77657882bc82bf 0x20320c1c1830bbd))) (q (q (w 0x10cc25680690ece 0x171431b8182843f 0x31ac4ef80028307 0x29143a38dab0fd6) (w 0x133c44389c71102 0xa9478a424b89a2 0x1f741468d2309d6 0x280c2e28f4518d6)) (q (w 0x94652281dd0d12 0x13ec31b8ae50bbd 0x22f2136c5c50b52 0x1a44136814b1746) (w 0x8e43a942799272 0x1b41c38383100e 0x1b207cc14901f2 0x22f40ef814b1016))))) (q (q (q (q (w 0x1a4476b82151202 0x3e413c406d9272 0x249c348806d06ae 0x52c5fe88bc80db) (w 0x85c13688d50272 0x3e602b893901f2 0xb9445e812d1201 0x25ec07c835705fa)) (q (w 0x1a44189857d00da 0xfc49c8973124e 0x148410f85a280db 0xa640368dc11672) (w 0x3d429984cd0d22 0xfe01f8973124e 0x3d44476815f04a1 0x139c27483bb007e))) (q (q (w 0x14cc59681f50fba 0x20e439e8ea1099a 0x1eb43ed8793138e 0x22244458a451406) (w 0x249c0928881110e 0x7c4b989830b8a 0x71436580071296 0x149c23d40078dc2)) (q (w 0xfe2be8614803f 0x1b64d984e1055d 0x1474701816504b5 0xeba07ac5190a3e) (w 0x25e3b4899d012e 0x3e62bf81190b49 0x25f204bc729012e 0x100405741198c3e)))) (q (q (q (w 0x1e04278839507a2 0x76c2b38007174e 0x1c6898ba70c56 0x159c04484f1076a) (w 0x4963158fce8113 0x1b8404483b50411 0x2af2044c56709e2 0x1c059804f0a46)) (q (w 0x5ec11780e1046e 0x159c5d380b30c56 0x22400386e10e26 0x343c203895a809f) (w 0x13c75086e5187a 0x181c2368706825b 0x23b405d82f7117a 0x1b84389859d025a))) (q (q (w 0x13e0278567000e 0x3b442968e6d0071 0x35ca096c007047e 0x2e9c059807d0f02) (w 0x4e66228567000e 0x163c0ae8a610401 0x10d414885b70b82 0x8ac1cb414989e2)) (q (w 0x284416c865d1da2 0x4e40a485811bca 0x159c0278c45025a 0x22400386e10e26) (w 0x2265478108809f 0x25f47958a851265 0x18b4173412d928a 0x252c4c18c911272)))))) (q (q (q (q (q (w 0x2cc02b817b025a 0x1b841a3804f154e 0xbac6ad412d800e 0x24544c189011922) (w 0x1b84027800b0dca 0x109209cc12d000e 0x3dc42d98ab107f2 0x64084896f174e)) (q (w 0x56c0ae8fad1bc2 0x2a9c059859f1e06 0x1c4c1a3812d0272 0x23b2096c04f000e) (w 0x240464881398772 0x4b42ba804f1306 0x52e2668bf88293 0x1c1a0a4c6e10291))) (q (q (w 0x57e31585db1656 0x23820b2c22d1101 0x19720efc8df0996 0x121c00b827703d6) (w 0x7ae00387130c12 0x2dd448a8da711a9 0x220443f8a451f62 0x14c469342098b8a)) (q (w 0x203c7f38b1703d6 0x343c7d88ccd107a 0x1b940db88bd122a 0x82436880bb05ee) (w 0x1c4c185c50c5a 0x2624476804f1296 0x57e0af85de83d7 0x256c64886e103d5)))) (q (q (q (w 0x4b6027812d0292 0xc220a4c46d04ed 0x27444e2829703e2 0x354429873f141e) (w 0x277448a883d108a 0x15c0bd86e50e4e 0xd1c7508aa70166 0x252c4c4862d000e)) (q (w 0x3ec42cc41eb809e 0x52445e41f190fe 0x7c436a80bb05ee 0x39ac49c81eb11da) (w 0x25ec13989830c5a 0x252c4c4895b1922 0x4b402780071742 0x2cd45d3412d8dc2))) (q (q (w 0x271415b853102f6 0x291400383470fba 0x182420441499406 0x5dc60888d51272) (w 0x1b942668915051e 0x13c096894b1d42 0x26244c1862d1202 0x114c17586d483d7)) (q (w 0x48460d89391102 0x1b942668915051e 0x24044a580071d42 0x85e07e85548243) (w 0xa1c440842f1835 0x4842ba88ed0daa 0x18b40f5897b04e6 0x252c4c489831202))))) (q (q (q (q (w 0x1172090c12d009e 0xa120f5c15d1e0a 0xfec4f489a30b5a 0x297c3938939076a) (w 0x3a8455384cd00ae 0x87e0038713068e 0x2ec17b8d291179 0x16244d18fe6845f)) (q (w 0x7c452284cd1e96 0x23b411786d11102 0x252c090812d043e 0x260c31685c5009e) (w 0x14fc19a421f9312 0x1cfc5078297138a 0x5ec58b883d108a 0x1b9405984cd122a))) (q (q (w 0x252c00383471d42 0x22f2117c62d0b8a 0x2ee05d82f703d6 0x2ec36a842f03e1) (w 0x87c139822f11da 0x252c4c489830b8a 0x13c00387130242 0x325446e404f825a)) (q (w 0x13a05dc8a3117e 0x16c026404f8dc2 0xa3c26680dd010e 0xa240928ccc809b) (w 0x3c7c46a40878b8a 0x1c7e08cd281bb 0x24c41bc8d2a8243 0x4b60bf8c5c824b)))) (q (q (q (w 0x13120f5c0571dd9 0x2944ca80a31a82 0x12676880488147 0x53e0a781731c81) (w 0xf2c768849107d5 0x5ce369860d1466 0x3cda0f8ced1048d 0x29147f389391ede)) (q (w 0x221c3fd88811406 0x255c69b421f9296 0x12a41e2422f80ca 0x1c943a587e3017e) (w 0x8c6dd84db18d2 0x1374011cea10ba2 0x21ac480828712e6 0x2dd44448839110e))) (q (q (w 0x5fc2ba82f90d12 0x2204522862d162e 0x260c4c4804f0842 0x2fe45e88ed0dc2) (w 0x19c01d8aa31b7d 0x252c64f884d04a2 0x24044b988bd017e 0x22243ba87ad1406)) (q (w 0x2c5c0bf8b750aea 0x10844408a450c5a 0x1b844c18989009e 0x3d404b403b91da) (w 0x17446dd84d309b6 0x17143ed87ad050e 0x18b458b817f0d12 0x13c2033c0b1148a))))))))) (q (q (q (q (q (q (q (q (w 0x2d41da80670ac2 0x19e4c1897309ba 0x54661821512b5 0x19c4a5819904a2) (w 0x18b45ba88d50076 0x20e4370898305f2 0x22245228a031352 0x15d4210888110fe)) (q (w 0x23b402789731202 0x1b14011403b9312 0x37fc00a817f0412 0xbe43168b750d12) (w 0x1c26e86e11306 0x291417b803b1312 0x20e4443886b1102 0x23b445e8add1112))) (q (q (w 0x52011c04f12e6 0x2b8c117821f0b3e 0x1b9448a8f311a1e 0x1eb417b803b1312) (w 0x220450180231296 0x13c47688bd15ba 0x1c430480148047 0x256c56c87a280cf)) (q (w 0x61c694820904d6 0x5404c866902fe 0x1b2c25486051bfe 0x372c46a80671272) (w 0x1b844c185c50c5a 0x13c4b9800706fe 0x8c01d898911da 0x28c648820880cf)))) (q (q (q (w 0x2dd47f3801511aa 0x1b844c18f4b0c5a 0x19c3658881148a 0x2624003803b0046) (w 0x30f200ac8ed009e 0x5414c8989028a 0x1eb47dd4015809e 0x23d403188a48047)) (q (w 0x13e00a81c48077 0x1c4433c864b02dd 0x6c55d4067800e 0xf0430940979a52) (w 0x2c664c85c51262 0x2fe47c82df11cd 0x139c16f853f0381 0x280c133836b15e2))) (q (q (w 0x1b3c1e08881148a 0x23ca07ac4cd0aea 0x2fc07a88dd1ec6 0x2fe2ba84cd0162) (w 0x3d6003825500b1 0x19c0e380bf1d41 0x9f4301813d012e 0x71402780f5000e)) (q (w 0x12fc16c40bf9296 0x2fc2b381671d76 0x180c0038711027a 0x140c45240bf809e) (w 0x3d62ba83c711ee 0x3d4472811b11b9 0x19c75084cd0162 0x1c13e8603012e))))) (q (q (q (q (w 0x24042e282de8163 0x3b3430588ed1306 0x95424c85f318be 0x25c03387110162) (w 0x1c027827d0c06 0x2c64a580bf038a 0x3d65558c7b0a1d 0x3b3435e8ffb1f55)) (q (w 0xfec52e8a1101ea 0x1c13e87110162 0x8a058c04f0c06 0x336c2348707061e) (w 0x7cc3158ebb19b2 0x22043d6885515c6 0x22f448a85c50da2 0x1c440e288ed1306))) (q (q (w 0x23bc750806704fa 0x1c76a85750dca 0x4dc80640238c06 0x198c0898023191e) (w 0x33fc54481d30072 0x180c05f80b1059a 0x1c027827d0e22 0x5541b8839c8047)) (q (w 0x3f9c10788bc80cf 0x1c1a058c8ed1296 0x29143d682711fb2 0x156c2688881017f) (w 0x3cdc17b80650daa 0x252c7f388bd0162 0x1b845d081c511da 0x1c09e80230e22)))) (q (q (q (w 0x33ac16c40b1809e 0x1c0ae82550692 0x2be09380ae81eb 0x2bc0908ab71f79) (w 0x159c6228faf09e2 0x1c4409e80f50162 0x2be0118007009e 0x22042688531017d)) (q (w 0x2a0417b80650b86 0x22f44bd8add1e6e 0x714476894b1fce 0x8c02780070e22) (w 0x2fe14682708163 0x1c1c6ec82572009 0x297450881d71f2a 0x1c13e860f0e22))) (q (q (w 0x137c7d8833281eb 0x2fc5f38689055a 0x21fc52287ad11fa 0xbdc03286d51102) (w 0x23b44a588bd12f6 0x3b44c18973038a 0x2e8407a862b1486 0xdfc37780b10dc2)) (q (w 0x2bc011804f000e 0x2fe051809a8163 0x15240ee8c6b0fb9 0x277c578817f1f42) (w 0x22045228a030d12 0x15d448086d1050e 0x3d64c188ed038a 0x343c75084cd06a1)))))) (q (q (q (q (q (w 0x3f9c4bd80f51b06 0x2fc4b989391296 0x2c412a86e11742 0x8c02780070e22) (w 0x33bc28840b1815e 0x13d423480c10d76 0xe74508870309e2 0x3060038711072e)) (q (w 0xe7c530870309e1 0x21cc2ca85450a1a 0x50475086e50e22 0x30412680070182) (w 0x9f43888255017e 0x5fc26b40bf800e 0xc3c50882ab08a2 0x2bdc2ee40c1800e))) (q (q (w 0xe7c3158a43020a 0x2b8c06084d91b5a 0x29143d687dd0d12 0x24542d586d11102) (w 0x71447688bd1a1e 0x3a845d080bf187a 0x2bc05886e10dca 0x1c13e87110046)) (q (w 0xba42a24023809e 0x6445db81610106 0x4ac5218707056e 0x2a7c50c86e51b52) (w 0x8c0038711068e 0x195426c4023809e 0x1c441a38d190da6 0xad2057c00704fa)))) (q (q (q (w 0x3562058c007068e 0x2fe003833b06d2 0x3d62098aa30e85 0x416003834714bd) (w 0x297404d8a1109b1 0x1c13e87110c1e 0x1b940958a430a8a 0xd1c50c8a9f1b52)) (q (w 0x36ba04dc0070e22 0xf5c0aa8a430416 0xd1c50c8a9f1b52 0x3e52089c0070e22) (w 0xbdc30788bd04aa 0xf8c3688d411272 0xd7c5a08881010a 0x1c4468788ed0fba))) (q (q (w 0x25ec0e2800704fa 0x13c05f84d31dae 0x300c30789388237 0x252c7688a43020a) (w 0xe7c0578a9f1b52 0x1b845d0811b068e 0x25cc189871109a6 0x1c13e8ed71d42)) (q (w 0x8c4ad8023009e 0x240409c8982815f 0x3a84370812189a6 0x256c0e280af0aea) (w 0x13c01180af0136 0x19bc2c380008137 0x46c222884b05ee 0x23b460d8d3d1436))))) (q (q (q (q (w 0x2fc16081c71a1e 0x25ec1f181c51306 0x256c269804f1dae 0x4144a540018046) (w 0x3a8426980010162 0x1b845d0895b1272 0x26c09e80231dae 0x712000c04f000e)) (q (w 0x3a8437085750242 0x6c08940af8002 0x2fe003813d067e 0x405f80af12b5) (w 0x602780230136 0xac40c28c611295 0x260c46a8d0f0b8a 0x1b840e2800105ea))) (q (q (w 0x1b940008e711d42 0x4341e780888047 0x22600380b30002 0x275c49c81b9084d) (w 0x18ac1e786b11296 0xa40a980c50e0e 0x5847d6818f073e 0x6428080ad12de)) (q (w 0x2245d0814f12e6 0x2a9c1a38ea10002 0x8c37087110166 0x9ba044c007009e) (w 0xd1c3888d19183e 0x8c044809b800e 0x60c3a34089809e 0x35477889c1197a)))) (q (q (q (w 0xbb440788150f42 0x25ec2998a091642 0x260c46a89151296 0x2e844b9831312b6) (w 0x2a3c1c540af8296 0x430082331c86 0x9ec70440bf800e 0x1c4400082cf072e)) (q (w 0x2ce00380b3068e 0x260c4a58a851271 0xd1c00080af017e 0x1b9455380570dc2) (w 0x3a8404d80890296 0x13e02780070046 0x252c4c181891229 0x3a8400088d51202))) (q (q (w 0x71402786e50dc2 0x2260be81ce809f 0x13c011809b0029 0x279416e4023838a) (w 0x260c15888ec809f 0x447682f51296 0x178204dc00111aa 0x2be52287ad02be)) (q (w 0x1eb47a283111871 0x17143688881148a 0x71404d8ea0817f 0x21dc530409b8dc2) (w 0x3ef4100852f0b1e 0xb641a585810302 0x3ebc1c987130e0e 0x159c00384f109ea))))))) (q (q (q (q (q (q (w 0x334c3588438818b 0x1c040ad8ab70b82 0x159c38980c51486 0x343c6a840c5800e) (w 0xe4c06e86e5187a 0x40038023002a 0x1b140578a12820b 0x1c4c0c281050d82)) (q (w 0x541c980dd0ace 0x2be00080070046 0x232c4688d79080d 0x3a8437086e5015e) (w 0x8c00a839301ba 0x23b4000809b000e 0x270461f85e0815f 0x4160c282af0f62))) (q (q (w 0x2b8c31580c10e0d 0x29143d685dd0d12 0x22840438a130b8a 0xed408288d11186) (w 0x31402b84f111de 0x1b9447680af09ea 0x3a8437087130ace 0x8c00a839301ba)) (q (w 0x714000809b000e 0x1c3618134810f 0x2be6a889828137 0x3a840a586e10136) (w 0x18ac36a8881148a 0x8c0438007174e 0xe8c33f8de28183 0x3b447d68de116c6)))) (q (q (q (w 0x40598aa7074a 0x3162b68007067e 0x24540a5879b015d 0x3a8437080c1018a) (w 0x8c04380150dca 0x30600088d4815f 0x30405782ff1179 0x8c00a8007067e)) (q (w 0x334c24640af810e 0xd1c05983a506de 0x36ac64240b3800e 0x171c49881f5009a) (w 0x37444a188b711f2 0x26c0638d510fba 0x1b544408a451406 0x18ac370833f1d42))) (q (q (w 0xe6c0598a4301da 0x21c00a80af000e 0x13344a5409b8046 0x3a845d3809b0183) (w 0x26e0118087000e 0x35440bb82970075 0xee36a88811406 0x22dc47c804d00c5)) (q (w 0x280c06a803b1286 0x30436a888110fe 0x14c45db80c5041a 0x1b8419f8ea10136) (w 0x8c0438015000e 0x1b540a488808077 0x243448385c5099a 0x1b843728ea10076))))) (q (q (q (q (w 0x2e9a01dc023010e 0x1c06280b30736 0x17142668e76809b 0x234446488c31182) (w 0x2bc0268c1d0076 0x1b9419f8ea10002 0x8c04386e1002a 0x21c00a80b1000e)) (q (w 0x2252000c1c50046 0x29143a3833109aa 0x272c440887f094e 0x1b542a88bd717f6) (w 0x447588a301ba 0x237c47081df181a 0x44758c9911ce 0x55424985ba800f))) (q (q (w 0xe413d82b10b1a 0x4bc34086bf11a6 0x180438d862b181a 0x348a00ac0010982) (w 0x265c2a8828b051a 0xcb407288a10047 0x2e7c3678bfb1102 0x42e28d3311a6)) (q (w 0xbca00ac59f002a 0xde46068d330d86 0x37400a898111a2 0x272a00ac0010b3e) (w 0x263c46a8983030a 0x18cc699403b8002 0x23244a181d11292 0x167c06e8007002a)))) (q (q (q (w 0x2aea00ac00106fe 0x492026c27d0c06 0x2fec197808784a2 0x22045228a0301ba) (w 0x250a04dcc0d0d96 0x291404d88c91efe 0x296c00386cb1102 0xdfc00a801b009a)) (q (w 0xf5421640078002 0x130460a8b7f07ea 0x6433c871b0c02 0x1c72b8e3b1cae) (w 0x9f403382f0800f 0x1c0e240158e36 0x38540328322800f 0x445d8ac7124a))) (q (q (w 0x23b476b803a8137 0xc9c01940af9ea2 0x381c4938c91117a 0x1eb45108a030136) (w 0x395c7a886cf1102 0x7144a580af11da 0x227c7b14007800e 0xce00088ff1f0e)) (q (w 0x31ac27585d30045 0x1eb450180651b4a 0x2292011c6cf1102 0x8c45b88af0fce) (w 0x2884131854f0e8e 0x1b3c196832f1102 0xcc606857517f6 0xce476894b0aea)))))) (q (q (q (q (q (w 0x22045018d6b1e11 0x26e03285750d9e 0x7bc46a804f1201 0x1c0198575117a) (w 0x1e0e2894b11da 0x23ac6068c9915a9 0xe8405540338002 0x2c6c3f58e4d07de)) (q (w 0xf6423c88071972 0x22fc05d803d1b42 0xef40198e570cf2 0x221c5228a030ff6) (w 0x23741e086cb1102 0x1a4447588df1146 0xf4c27e85e70b3a 0x25b2019c001000e))) (q (q (w 0x22044898a030b36 0xbdc03286cf017e 0x13e00089811176 0x98c011c0230e8d) (w 0x280c51081250c72 0x2204196832f148a 0x303417b8add17f6 0x22dc1c788aa8157)) (q (w 0x13e0278c0d0156 0x84446940ab87a6 0x2be00088bb126e 0x229c48284e31b31) (w 0x2bc0178e631186 0x1b4444086e9148a 0xf4c0558e5701ba 0xbc57489428157)))) (q (q (q (w 0x2b74057c8812036 0xcc05588ad1292 0xce00080070b3a 0x2132055c5891345) (w 0x2bc43448b83042e 0x22045228a030f5a 0x16244d189370d9e 0xa1c0328997099a)) (q (w 0x23fc4c08f871176 0x21a058c0010b3a 0x28846f985891346 0x22041978a451406) (w 0x2c460686cf17f6 0x23b401980070aea 0x280c2cd8f08810f 0x22ec03286cf1102))) (q (q (w 0x3c22032c0011a72 0x1b3c058c8810546 0x15d4032809b0167 0x1c04388ed0066) (w 0x2cfa003c1c51296 0x17842aa84e501fa 0x291450187ad193a 0x220431a86370516)) (q (w 0x1b441588d331aa2 0xce00088d3158e 0x42c1859f11fd 0x24dc0b286ce80cb) (w 0x16740198065127a 0x5417a40338002 0xcc08a80658aea 0x26047c3889f0002))))) (q (q (q (q (w 0xce00088ed12b2 0x93c4908f7f1189 0x291451082630a62 0x1b3c5fd8881064e) (w 0x167c0c54087981a 0xfe41118bfb064e 0x3034003808718ea 0x393c7ea8f888137)) (q (w 0x30343688881148a 0xb541ba89028177 0x6dc00a82f117f6 0xc9c22a818a802b) (w 0x546068bfb061e 0x23b4003809b0176 0x3d4200ac033181a 0xac4554403380ca))) (q (q (w 0x19600088d3017e 0xb7c04dc5890a1d 0x34a404088ff013e 0x26047c380650c06) (w 0x21c05d40658002 0x2ee1518880810f 0x20404f809b0d9e 0x19405a80870c06)) (q (w 0x1c4768033002a 0x2d405886ca802b 0x44758015000e 0x206000898e80cb) (w 0x5400380b50165 0x252c03280810066 0x2ec3654007838a 0x6cc0cf8f3a802b)))) (q (q (q (w 0x9f403381e30cfa 0x3ea46fe40338e36 0x31ac6dc828d1a46 0x29145118f910e8e) (w 0x1b2c4408a21194a 0x175401188b480cb 0x1b0436185c3037e 0x280c5118f4500ca)) (q (w 0x1b2c4408a21194a 0x44c788bd05ee 0x17042d78cd28047 0x8a043c4c11b9a) (w 0x192011c8ed000e 0x26e36a88811e8a 0x34ea04fc97b0b86 0x3e3463a81710526))) (q (q (w 0x202058cf5105ea 0x8c0588007013e 0x22042d0402391da 0x24f44bc85c3045a) (w 0x27e000889f126e 0x17c51081cd0459 0x204457588810a9e 0x132c1e086cb1446)) (q (w 0x24aa02fc951125e 0x19467d84cb1ede 0x221c5228a030ff6 0x170c3658a231102) (w 0x4202fc09f00be 0x3e846b880fd1a92 0x31ac0108741100e 0x8b43fd86c51ede)))))))) (q (q (q (q (q (q (w 0x5fc0c38a451406 0x2c8c4408887030a 0x25e42e180118d96 0x16743488937127a) (w 0x32944d940218002 0x280c5108aeb077a 0x1b042e485c7148a 0xf0436580111102)) (q (w 0x27344554011925e 0x15d417a82f71ede 0x280c5228f4519f6 0x1fec0328a211c0e) (w 0x170c02f8881110e 0x8c01080110d96 0x1a442ce800711da 0x167405786ca800f))) (q (q (w 0x1c46f80011292 0xedc1ee8410800f 0x1d1c4068725095e 0x350422e4011804a) (w 0x381c16b4021814a 0x28847a287dd194a 0x712011ca451406 0x313422e4007800e)) (q (w 0x1b2032c71b02ba 0x1b042e485c7037e 0x1b0c362802280db 0x26a011c6cf1102) (w 0x8e652802300da 0x280c51087ad0102 0x23b4036c6cf1102 0x3f2a04fc94b0137)))) (q (q (q (w 0x151c14f829b102e 0x45c6488db8814b 0x25ec45e80a50b86 0x167c17b808112e6) (w 0x3d442ba88ed05ea 0x27e4a58007013e 0x280c3d68a210045 0xb52011c6cf1102)) (q (w 0x2be0db82f106e2 0xa7448980f51811 0x17c5578d8302fe 0x24f43658881148a) (w 0x24dc17b88bb12e2 0x2bc00089790b86 0x23b417b82f51176 0x1c04f85751ea2))) (q (q (w 0x6a058c0010136 0x2422026c04d015e 0x22aa057c8b31b06 0x17547b789051b06) (w 0x1fec0578547014a 0x221c5228a03005e 0x17c3658a231102 0xbd4058804d05ee)) (q (w 0x3d442ba809f11da 0x7144a580070136 0x15d42cf82f4800f 0x972026c8ed0136) (w 0x8b467d863f0c82 0x261c44f82a915d6 0x1b2c4408937127a 0x30ec153409f8002))))) (q (q (q (q (w 0x220404f802f1cc2 0x34a4027409f8d96 0xbd46d3809f082e 0x23b4003809b0aea) (w 0x42c134404d809a 0x12ec01c82ef005a 0xf641da8425096a 0x15c265854d152e)) (q (w 0x5c5fe895b010a 0x57405180a11cba 0x15d417a82f7117a 0x13e476806d11da) (w 0xbd417b80211179 0x23b402f806d0aea 0x2362026c04f009a 0x2204510819512da))) (q (q (w 0x1345b486cd0a7a 0x23ac00388e90c7a 0x13e0268f510002 0x13c0408f510045) (w 0x1c07f894b009a 0x12c48a40078002 0x3fa011c2f51b4e 0x1c0e2404b8002)) (q (w 0x130430086b4800f 0x13e13a8038809b 0x6476682e1178e 0x17e300824f1ac2) (w 0x1b6260860103f9 0x3a3a04dcf091819 0x180402f84c11956 0x3e4c669409f8e36)))) (q (q (q (w 0x97c74d40a18e36 0x22045228f7f1306 0x44c788d50d9a 0x3b8448740a591da) (w 0x334c054850e815f 0x31c46e48b791912 0x2a630184670cf2 0x1674366901b1101)) (q (w 0x260c4c7800709ba 0x2c600088ed03de 0x263c059cc2312e5 0x7bc60680b10002) (w 0x4052898f1312 0xa8456c87dc814b 0x123c5ce84f08163 0x16e408082e31e12))) (q (q (w 0xbc60740bb8aae 0x29447686cd1102 0x2d72052c001131e 0xbca05fc6430a82) (w 0x372c1da86c318da 0x2f7433b40c198e6 0x1d3c430824317c6 0x3140d48698818b)) (q (w 0x23546d38901050e 0x249c31e85e70182 0x406c5b485311dee 0x137434880ff0b3a) (w 0x26a4443886b148a 0x2454510864510fe 0x263c3668881005e 0x47c1b240c18002)))))) (q (q (q (w 0x1e8c1638e250f92 0x6ac6d3826b1202 0x179446a86c30476 0x357c7018b870d3a) (w 0xcbc060845708b6 0x26a432286f3122a 0x2914510802f10d6 0x249c440888710fe)) (q (w 0x3bdc31e8b690d9a 0x1c47680a5131e 0x912052c0010bce 0x8ac35e8ecd02aa) (w 0x17c04f8e8f0462 0x1202fc6010982 0x162e18a751536 0x27e2608fb3010d))) (q (q (w 0x27c029836d0cf9 0x3a3c2b2864f04f6 0x406c46840c1810e 0x2e843668dcb1102) (w 0x1c26e88ed181a 0x31604080a50b3a 0x1ad435b84b9009d 0x19ca027c71b0cfa)) (w 0x1d1c002885913ce 0x32942698bf30fba 0x170c6438a211abe 0x165228185146a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,108210888596563415215185955),(2,38094378721882656206477405629417692053533838712873),(3,1736884),(4,589329282431033491740064931931),(5,7416460412427028340857),(6,959373385405841557),(8,446469076681538150126690701300108426969106),(9,1013427027637010588),(10,563016479982395416),(15,6896259451301888551526920022597653),(16,8302003213204337270937),(17,69822587350184746132381749),(18,224855228514332),(19,1135028616360730715),(23,229256563482677),(24,100066833408057),(25,4888645093211289078149017997967512),(29,1053934679902060597),(30,4464472393944639283225),(31,1765464386619269166),(32,14943574136288721772588),(34,103366773562278190124818451),(36,1040444776573755545),(37,1966304),(38,77380144857966264375320777),(39,72846488553457669566374046),(40,116558635663509),(41,596758434229893701691321483425),(42,36558131129574392660836143337873506395),(44,596758434082319745803110129817),(46,16107962560),(47,633898146418155671237577679016),(48,93091900048575592447320089),(49,841827035144225535294028587026),(50,8892344071654615736473),(51,9445746381770603233439),(53,29231214808626033813761762493379106541318495756306),(54,4888650045273899179627744626827432),(55,4612172457220627726356),(56,70125556755953532657803417),(57,77380107941936476433195168),(58,11437846049267728703526),(60,68010010354100626812895385),(63,4203995398484405489122272552489661380356964408),(64,124),(65,905329640121639065),(67,633898146565729627676484378817),(68,10920724719606218145827),(69,8634040099083123630171),(70,8376838211446350210145322847739932),(72,71335294317884045786644570),(73,8892267502764704694441),(74,8302034746646321111130),(75,70126220901794429275603113),(76,544997684567212080),(77,8389501018),(78,138553499222109),(79,42540184515162581979675413961265193153),(80,596758131629494906062047248571),(81,7933005281335363051673),(82,127005673594936),(83,873798943896756375),(84,8892389116449130209449),(85,1040455223410761818),(87,131948912394298),(88,1032559564415918357106424848418),(89,8264704361503002419256),(91,13624737989),(92,11437945201585779294360),(93,4706091024355606051115466537238618),(94,381132203269586920405971937932700366839816),(95,4612231016110814240824),(96,5192893616666457087406662382788795),(97,1058472919313989790),(98,8634089635379550298168),(100,68009235419694051460546696),(102,72846082571938719637774489),(103,114856217959603480078295148),(104,8671010169866900021431),(105,124835942883499306549526587),(106,227054654545955),(107,990909029500231842),(108,1062183687162683063663138996291),(109,218257487732787),(111,113945870626103323007836236),(112,1013427027637084332),(113,7158160948402228273300),(115,123709488152666),(116,8117526758670178992284),(117,114856586948539145317204093),(119,470966416113736319603704212603372017197074),(120,1013427026294808729),(121,4787230568707640663702781943931042),(123,13909408017268712341533),(124,7140175732629590661422546061508639),(125,446469076539558807020939743597786644545559),(129,633898146454499650953439420466),(131,105563317805113),(132,130303403532450),(135,9298154414233064259749),(140,72544182798101381363826744),(142,12544348970109534642244),(145,28714792440736857998065692),(148,554659404400850506356599685272),(150,126038375449184045097173027),(151,9445818463007362638025),(153,4612231004564197171256),(157,38093954964135672985697073046385757660462923005989),(159,959376684813295778),(161,8781713157805254959274),(163,968380033428299924),(165,117661971996755),(166,1540282755446284355),(167,8486470648442867982489),(177,72846082662024456885887129),(180,6896256976026383625100016845422620),(182,72544072477968894795260057),(185,4827745864268411458886455277199509),(186,102266259726501),(188,4827797864399374831678445520765096),(203,8781713157803979694253),(204,8855491114255044780088),(214,873797844385079445),(215,963870936913961112),(221,71032915225967506482290846),(223,1531292598487629901),(225,100067035119783),(226,120),(228,71939794188740099810328746),(234,129201005633621),(237,126451958251588),(240,56219515165546692278157367),(241,8892123369982295048344),(242,633898146565729628224763633754),(243,55312820688220437656838164),(244,8855491118653963706424),(245,7527140876318724554773),(247,132506923622569),(248,1040449725248577719),(251,33070154573203964195338958588485237834499903291426),(253,1013432525530710106),(257,1058459173606678686),(259,8892344065607301841077),(261,9445818463005819003055),(265,1459212463790161989),(269,886472674627851054566368518217),(274,8892375605648637223070),(281,8892371085555798565017),(282,4612231012810131701805),(286,6369414459848786694579663816376346),(287,127008694264015),(288,1612345298024710191),(289,11437481256048577101871),(292,959377234502000793),(293,62641958632215579374022155774168735772),(295,8892344074403931758745),(297,1013428127148654750),(300,8560329698827103183043),(304,126451219628070),(305,208922913775708),(306,29017651170518961222033452),(320,7424248313858473830319408588374083),(321,8855391987229184974904),(328,1080982122096296133),(337,1878069770197835800),(345,7708197155790752938143221694242852),(353,36573806482497116448415794),(354,1029997245882990746734183211032),(358,132506655056073),(365,15386372540408009211938),(368,1085494517682479240),(369,999920077112557658),(373,100065759666233),(374,3800452668132514504771),(378,92367097372725),(380,1080992561550098488),(385,1058464123825193155),(390,118210453495961),(393,117654254510171),(398,995407680788406444),(408,22971952030670855738851356),(411,112163139592379),(427,105564391546937),(429,37783396384897299118514232),(433,12550381677),(443,105565935583414),(445,113812339941562),(456,72846562344937562891100349),(458,571996308344734793358038712472),(460,77380144799395826833367193),(466,8892344068356080853173),(469,128451984265228652957433923),(472,128656552321223),(473,123709353795741),(479,126456387420262),(491,72846082607973014214877320),(496,1612347497383583817),(502,886396200846194710691126198302),(504,128651250049116),(514,963883583378350277),(518,122609976328282),(522,596758131887785350791488250025),(523,8671010164367865340073),(526,1085494517279678630),(527,185272138743826),(533,72846488553457669969150128),(539,1071984270166646959),(542,462804125310120418611111156828288617480210),(543,113813212455002),(548,927853687049044059),(549,72846082666519809907663001),(554,8892344059559652171929),(559,15385147566807392395317),(560,8892389116999288594608),(567,8892344070555104092313),(569,72846082625987412858675369),(574,1477241706377764937),(576,990909029768667298),(580,1769983380348567580),(585,123709890592858),(587,8302025743298779947167),(591,1603340848153141321),(593,1711496509650378811),(611,881445951772531728233001189404),(619,3357681261968605069340),(633,22971509232235398490660882),(639,93694961127440391994794022),(642,128108541313192),(644,567607272973848033493036158716600534917164),(645,60819442209413351824545827444327039011),(651,1004420378473513051),(657,131957033337000),(658,131957033582792),(660,1135039063197188132),(661,141304157438144),(662,123709488029855),(683,123709890928730),(684,123709890863194),(686,123709890469978),(687,121510330736730),(689,121510330343514),(693,1603350193397735469),(697,77380144799410671515336794),(698,12215287865),(699,9298154425229186924635),(708,123710025162842),(709,123710025097306),(710,123710024704090),(713,77380144848943669407244455),(714,1008928925903208539),(715,138554170097755),(719,127007083389097),(735,15906283693),(742,1878057675569782834),(743,10920972421984172711944),(748,4612127421224354021426),(757,126039814691591342772396085),(758,264950301715306199639514374199),(760,563016481123295317),(763,8892407130847639511201),(765,8781713157804114108586),(767,8892371088304913178782),(774,7859186777094219964565),(776,127558852731078),(779,1711506412569894965),(781,8892344070555909496985),(784,105565331071033),(787,8818602124757169373347),(812,138554573168874),(830,132507192090782),(832,72846488535439421625344175),(854,8892398120349648781472),(873,959378883769442473),(876,37782916823597878075867209),(893,11438017259179817222312),(913,1711436585461309485),(914,213859441066002),(917,126951526295940548000292908),(918,218257487577106),(920,220457182003228),(926,3547457),(927,227055728476210),(931,213310356422684),(933,217708402933788),(935,222656205258780),(936,124825206806384765433315395),(939,217708537167902),(954,3514649),(960,15906545869),(961,12101392913613734617113),(963,22971509232241996432949276),(969,3481897),(972,3186987),(976,3383643),(982,3416373),(983,9298113881829974696000),(986,1711436583582261277),(987,12544794894100998979709),(988,1067470222628659369),(989,102814538612760),(990,105565599539261),(993,3416379),(1005,3416411),(1006,229254751731762),(1007,8560329681232299581576),(1010,3252549),(1016,881445952768691939758376714258),(1021,3481929),(1024,3187019),(1032,544986138151632969),(1038,3449175),(1044,99517077930132),(1045,1711436584387567645),(1046,117110941851801),(1052,3514721),(1056,3449189),(1066,3416427),(1081,113812272791734),(1085,7859249834636969795720),(1090,1612415122651021382),(1149,114855775120615281863065665),(1193,633898146676459625116834734236),(1194,16913350765),(1206,1531994),(1207,7822234731155253559447),(1228,33852800929542432855785502),(1230,215509513912350),(1233,127008492937417),(1236,3383607),(1243,216059135492124),(1246,93695551328666912121307177),(1247,93694961032856553415655449),(1248,3481957),(1251,3481959),(1252,131405465510039),(1254,1013428125940654233),(1261,112163139592373),(1262,195720318345252),(1265,1603407919570575428),(1267,1540287703517159503),(1268,1040449724912951465),(1269,108211478892380371997573199),(1271,127008023060630),(1272,544992184458739750),(1273,544996034964029478),(1276,195719982514212),(1277,1711436584387829820),(1281,3416405),(1287,3514709),(1289,27918278712),(1290,14020579443897663463516),(1294,127005875314838),(1296,3416445),(1298,563016480049299512),(1301,1711436584052072507),(1305,64987621986560912378994857),(1306,1603350194404778020),(1308,25569468472),(1309,3449209),(1312,4464440851152175808532),(1314,3416421),(1315,12618036865013413126166),(1323,120960574955725),(1331,12765583798754507153434),(1337,1711436585461358651),(1342,3383639),(1345,544986138151632964),(1348,1085495069049020623),(1350,8302003217603054985369),(1351,127558852468899),(1352,3407993),(1353,3121273),(1360,9445818456959310553295),(1369,968387181864665239),(1372,8892375605648972603550),(1383,4464526443738177142804),(1385,12618036868861838114889),(1388,213860850753570),(1390,206716306628633),(1398,208915598762044),(1402,77379554490089513994952863),(1409,1603350193397932105),(1415,8855491066420986871864),(1416,13135162713118159315017),(1421,1071983718196240547),(1425,544989436686442532),(1430,1531277205727518793),(1432,12617996332616565317657),(1447,13208364209366475661353),(1448,13135162770849029660757),(1449,1603340847884443689),(1452,195728774242372),(1454,563016481123303480),(1455,959366237170901128),(1459,68727597834332),(1460,563016481458847800),(1462,12617996334815924117529),(1463,995364245246713912),(1465,8302034753246813757629),(1468,1071984270166532259),(1473,1531274456545697812),(1477,1891580569482674205),(1484,1540340484101824594),(1486,128656686538949),(1492,633898146676441619514552549552),(1493,8633941019887496151101),(1495,106115154305177),(1501,7121298995898702102685),(1502,127006345191593),(1507,72846562326919315621159088),(1511,208919893876844),(1516,1711436585126076507),(1522,9445818464106941358256),(1523,195720318345284),(1528,93091900048575593386844185),(1529,1711436583984865309),(1530,1711436584387518493),(1531,132507057873052),(1533,563016481123041336),(1536,1540281106178498585),(1542,15704498285),(1543,737338),(1545,1035950524204638402),(1551,117110941851805),(1555,11437260581316170539046),(1557,1540282755714834454),(1560,6166585413865649138679527527186440),(1561,22971951954095916701679640),(1569,27505866598602031528951835),(1572,1008921229187940551),(1574,9445818439364641153184),(1580,8892344059559652229273),(1588,218259165700130),(1589,213860716535842),(1592,1085496718383702214),(1594,8892344063958369771673),(1601,1540282755446382614),(1603,886454532439454422123831173156),(1607,8892375605650046771353),(1608,14363033683),(1609,102266125508775),(1618,208915598319661),(1620,99135717566478937183559705),(1623,1135024216569454745),(1624,208915598368813),(1625,1603350193733214249),(1634,128106796474565),(1636,1540282755446382662),(1641,123710025162926),(1645,9445818460807668277424),(1650,77380144857966262831554733),(1653,8892344074404200194208),(1654,14765695045),(1657,1085496718383702182),(1658,195728774242340),(1660,11437233557518980341782),(1661,229253677752355),(1666,8301994212603360493704),(1667,1071984270166909123),(1669,1603402427918024807),(1673,120960574726297),(1675,138554371817629),(1676,117110606307481),(1681,3136257265096450080786),(1684,1040449723704877209),(1686,26106159122),(1687,8892402623947866644649),(1693,8892344059559786389657),(1695,68727597793340),(1697,14021056788617881100317),(1701,54709944536219619337011256),(1704,544994384287301682),(1707,1711436585461522509),(1710,4464503924089967542294),(1711,14021128846211247677481),(1712,8892344074403931758751),(1717,1531292598890307604),(1722,1878054926387961875),(1723,11806208974138999431207),(1726,1062978718233084015),(1735,72846488539946320928448670),(1737,1711436583984922653),(1739,12618036870511374032969),(1742,1711436585058967637),(1744,6815701749346197538292087801585689),(1749,2804202359321729925138),(1762,8892344074403931758752),(1764,1058473471284469929),(1766,9445818456959444811977),(1770,54500619694765224065958981640206401561),(1771,15906611389),(1774,130305819582628),(1778,123709488226505),(1781,2924887),(1783,66527702114372),(1789,195721459228708),(1793,195719647174733),(1794,1711436585125814331),(1796,94569275646117),(1797,1711436585058967643),(1799,12147204133),(1820,117110136406169),(1825,132506654990537),(1826,14020088499305101926459),(1827,11437247068867953737750),(1834,1040444776573755561),(1835,1085496718316200105),(1839,102265051635863),(1843,878301993499820183),(1844,14020606465495427686492),(1855,88255385108873683681992741),(1856,72846562344937564031951017),(1860,963877533245440151),(1863,123709890928812),(1869,1925178),(1874,116556621914203),(1880,8892398125847408255189),(1884,4464548965035050205204),(1886,72846562344937562890952873),(1888,123709353722004),(1889,1878069771338784859),(1892,1711471770639016027),(1893,633898146676441610717519790248),(1894,132507192058014),(1895,131407411994782),(1896,113262651236535),(1898,127558852468905),(1899,132506654793897),(1901,1071983719337189542),(1905,7121231435306550722696),(1910,7527140876318724554900),(1911,14294949957),(1913,9445818456959444656288),(1918,860289795624386711),(1923,1153045213423902880),(1924,1925210),(1928,14021128846213328314451),(1934,8302034753246813757593),(1937,72846488539946319787458718),(1939,8191322743263917785246),(1940,112163139526820),(1941,1080981572541087827),(1945,102265185853589),(1946,1711473419906547771),(1948,16107151469),(1949,72846562344933714600403120),(1950,1711496516295360637),(1952,138554573144173),(1959,1711499815500619836),(1960,105565196853305),(1961,1040449173949014168),(1962,14020660535082456973498),(1964,873798943896707223),(1965,106663500767381),(1970,105565600006207),(1972,126035128889809657284673589),(1976,113262651170966),(1982,8892344075504718577857),(1984,9445818463006825767088),(1989,1603410125640269892),(1991,229260322119787),(1992,1603350193397997645),(1995,563016479982395465),(1997,8892344059559652171936),(2003,968380585264734377),(2010,8892393616748611903657),(2012,918840439003750556),(2014,9445746397715535069340),(2016,106115154436265),(2019,66527702081572),(2022,126456052408487),(2033,127558852419759),(2034,127558852796623),(2035,14228717637),(2037,99517682000020),(2040,8523364145387386757278),(2046,7121298999746992791705),(2047,8892375578158967365768),(2052,881451091072499805440369197074),(2059,1153052911347556512),(2061,15385147566257502584885),(2063,8560113508450185797768),(2070,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13c207852d1109 0x30461885051272 0x144db895b0f4a 0xdfc38d896d17e6) (w 0x271c3c9861d09ba 0x329443f8a7d110e 0x28846af802f122a 0x26245a9862b13f2)) (q (w 0x25ec46a8185146a 0x163668881148a 0x61400282b3124d 0x291451087ad11aa) (w 0x29400386cd1102 0x1647680c50102 0x1c6c0438eb11f69 0x23b480d89828183))) (q (q (w 0x1c26e86cd1102 0xcda062c0810b3a 0x31e38d83990c36 0x1ab206ec12d18d1) (w 0x15a40ad83390142 0x2944bd40a197ee 0x1bcc10c85de81cb 0x19f469740ed8c92)) (q (w 0xfb41f180671272 0x27ac60082871202 0x71c269873f19f6 0x271c2e1827d0e36) (w 0x3d643f8a7d110e 0x1b5206ec6c501b9 0x10c43a840f581ea 0x36c00883b707ba)))) (q (q (q (w 0x37467d87dd051a 0x170c348859d0e96 0x5ec01989008023 0x22f45f88061050e) (w 0xcc2b580108067 0x2c0c443887f0ff6 0x304050893915ba 0x31c45e80f512b6)) (q (w 0x29143d6802f122a 0x2040038a130b86 0x23b407280c5000a 0x185a002c0c51e12) (w 0x23b4493802f1d36 0x1b344408a210023 0x160008081000a 0x406c01783bf1229))) (q (q (w 0x13742ce86cd1102 0x3f426b82648067 0x28d43798e0302fe 0x291431e8b691ed2) (w 0x1b344408a21194a 0x23b401989890b86 0x1c26e8081000a 0x27c2002c59d014a)) (q (w 0x1ba401d403389fe 0x1d2c06d83a11f4e 0xee143890106d2 0x186323854b16b9) (w 0xf140bf83e103ed 0x2d642ef8bd9074e 0x137474d89551306 0xbc44389c710aa))))) (q (q (q (q (w 0x1d3c3cf874b0fca 0x2fd40308025100a 0x1f745228a2101da 0x42e186cd1102) (w 0x90c0d382608143 0x66c33889f28183 0xda437482cf1306 0xec05080c11202)) (q (w 0x2914076887f1352 0x2fd401789150b86 0x18436688811442 0x1bcc0bf80b08077) (w 0x256c37489550bbe 0x2fd403087470076 0x23b40178973122a 0x22045228a2101da))) (q (q (w 0x20407285c30d9a 0x400280a5000e 0x2884008898e800b 0x400286cd1102) (w 0x463248488800b 0x196201dc00111a5 0x432f40a18002 0x2c600088ba814b)) (q (w 0x345a062c0010a55 0x47aa40c78002 0x3760008f4081b7 0x2552072c0010a51) (w 0x43d740f58002 0x4060008cae81ff 0x43a04ec0010139 0x42f541058002)))) (q (q (q (w 0x43600085768217 0x9a087c0010b2d 0x140e240018002 0x646828952804f) (w 0x93c609815b0cfa 0x37342608dc51ac2 0x12545fb887b0e36 0x37340ad80190a2e)) (q (w 0x13046e28d61049e 0x15cc768839c8227 0x173c2f741158e36 0xf8c6ea800f0342) (w 0x46e29b893e822f 0x9c7a8830d0ae9 0x47c17b88bc823f 0x3e9a08fc8ed004e))) (q (q (w 0x4861f983f71da2 0x4842868fc10819 0x47e08f81c4824b 0x1c2093c3211b25) (w 0x365c60740718c1e 0x25cc49c895b005e 0x21fc53e808112f6 0x42a095c6cb1102)) (q (w 0x170c440845f06c6 0x1c405888b50d96 0x3d442ba80070256 0x9c17a82f7023e) (w 0x3cea038c1c511da 0x12e480b85c11bae 0x34ec1cc815d1da2 0x1c6c13e80270aea)))))) (q (q (q (q (q (w 0x42c80d87ba823f 0x2a4417b80b10b3a 0x3d4408f800709ba 0x23b4038802705ea) (w 0xbd44764071838a 0x9c03885751dae 0x1c60258027838a 0x220480d802f015d)) (q (w 0x167400386cb09ba 0x1e01388e900e2 0x170c31e845f1521 0x25ec4768005000e) (w 0x12d478e40078102 0x23b2017c58b004f 0x1c00285750046 0x8f2003c1c50102))) (q (q (w 0x3d4400240238f32 0x8a002c1c5000e 0x15042a187471886 0x8e14c8004800f) (w 0x2894038c53712e5 0x42e7c78982815f 0x4ae784811f800a 0xf2c1818ed11465)) (q (w 0x183408f80050da6 0x2bc18782b9124e 0x1436688810256 0x30340578f08825b) (w 0x4b448a8e05062e 0x4b636688811442 0x4d6002814f1c71 0xc1098c690a41)))) (q (q (q (w 0x1d2c3f6803f0fca 0x14dc03089f90022 0x23542e18fc7190e 0x291427e897b12e6) (w 0x271c3c988810fb6 0xe26e840b110e 0x235400181e71271 0xae40bd8057117a)) (q (w 0xc3c190831f056e 0x22040958915015e 0x1409681350d9a 0x157c77640038102) (w 0x1403d8d130ac6 0x4ae0958880807f 0x2184285412d8d9a 0x1f743a5874f18d2))) (q (q (w 0x1a440308e0b0182 0x12c4b985c3051e 0xc7c190897b1202 0x221c4e38a21015e) (w 0x1b34440887f1352 0x2040018915025a 0x2e7421f83b08007 0x39c79982e31e12)) (q (w 0x3e2a057c5890a5a 0x13c41da8f09181a 0x1b344408a450aae 0x35f44f940e78006) (w 0x78c05b819b1f9a 0x18ac606817b1f6a 0x170c1da8be70bc2 0x1b344408a4504fa))))) (q (q (q (q (w 0x18ac0298f9a8273 0x3a3c5ae82630686 0x14e09c84f10a62 0x12cc1fe8b730c19) (w 0xe42b280550a1a 0x14b47e086d319a6 0x147c1854055800a 0x1e1c14a80d502d6)) (q (w 0x150427883b50bc2 0xc5c51585310a86 0x25ec2e180ed124e 0x21fc5228a210f86) (w 0x8c0e386cd1102 0xc48a80e700aa 0x11bc13e805280ab 0x1436688811442))) (q (q (w 0x18f42988d0a80a7 0x37ec003413996d2 0x4ec0d283171456 0x14c7b28075124e) (w 0x173407681391312 0x25ec480828f0b86 0x28843e189a90e7a 0x220443f888b148a)) (q (w 0xc48a80e70d9a 0x3a2029c02300aa 0x140c8818d1d1e 0x14e029808080ab) (w 0x155c27a80af09e1 0x13c04f850480eb 0x3e3c4c18bf70cfa 0x1429683b30e36)))) (q (q (q (w 0x7fc2248628809f 0x24e400983cd1bca 0x3406c84af007a 0x1f7414b8dab0742) (w 0x20344fc817d18d2 0x13c43a58025076a 0x1504315867d09ea 0x381425185310a86)) (q (w 0x262402789270266 0x22f409c85c31966 0x1d44bd891511aa 0xecc2ce852d026a) (w 0x291451088890006 0x1402986cd1102 0x1d5c044872c8007 0x120c1d480471332))) (q (q (w 0xb2c5a787dd06c2 0x68c65989bd0182 0x4e41bf828f0b86 0x240448a88d5110a) (w 0x26a4001897b0df6 0x21fc5228793138e 0x14c3668881110e 0x3ef42c98cd28007)) (q (w 0xb3c103802b0f02 0xf600283a50766 0x3ef42b2818f1e51 0xdbc2c78aa11e4e) (w 0xecc296803d1da2 0x20201ec71b000a 0x11f433940038006 0x4842f482411272))))))) (q (q (q (q (q (q (w 0x1432027c5c307b2 0x7c5414053881a 0x133475c801501aa 0x4442d804f00a6) (w 0x36742e18b5d01da 0x245404e86911056 0x25ec4a5804b12e6 0x280c51087fb138e)) (q (w 0x2204443887f148a 0x467e080030d9a 0x245404e8133124d 0x1a2008c0030022) (w 0x2b3c5418297003e 0x92c3b280d50fba 0x170c7c8882b0e62 0x245446a809d1966))) (q (q (w 0x13f44bd894b12e6 0x2884501887f0006 0x443668881148a 0x34a008c0810046) (w 0x9941dd87471e22 0x2d743798be70642 0x170c51080ed10fe 0x563668881148a)) (q (w 0x303400fc67d0d75 0x14f400a404f8c56 0x22045228f9116ba 0x13a00ac5c30d9a) (w 0x141d2871b00ce 0x1f7414b806280a7 0x133429e88bd01aa 0x18f44c4809b00ca)))) (q (q (q (w 0x3b44a58915002a 0x21fc5228a031442 0xc2e186cd1102 0x18a034c0110b3a) (w 0x14f46b580d500b6 0x1a44bd405b899a 0x4cc0ea8c0c80c7 0x252c48a8927002a)) (q (w 0x442ce800312f6 0x31aa008c08100c6 0x3043ee88630a16 0xa3c07680250e8e) (w 0x3674348882b00c2 0x25cc48a89010b86 0xc4bd894b0096 0x22045108a450022))) (q (q (w 0x21fc4d48887138e 0x79404340258d9e 0x18e0028c0d0e36 0x1c6c0ae81e50b75) (w 0x3682034c0050b12 0x1d60be8ca9083e 0xf5c0f28af5009d 0x1438d8c0d04fa)) (q (w 0x13c03a88d4809f 0x3f9c45e801b1646 0x162403180691272 0x35d43ee87fb099a) (w 0x191c44088871312 0xa3c3668c0d0c7a 0x245448085c3002a 0x44001897b1296))))) (q (q (q (q (w 0x309a00ac0250b3a 0x2bb4182830700d6 0x35d44d4873d01da 0x3dc5228a210f86) (w 0x1b34440887f1116 0x170c18b828f0bb2 0x252c48a89271202 0x547b2800312f6)) (q (w 0x124a001c0110102 0x37c78440118b7e 0x3e3c4c1897300c2 0x5600286cd1102) (w 0x3a3c08981171271 0x256c13e827b11aa 0x22f438d86910b3a 0x7a012c00508de))) (q (q (w 0x30044f3802500ce 0xe942378bf7117a 0x1460f895b0e36 0x28d470786f2803f) (w 0x4b400f89890c7a 0x170c7c78983002a 0x271c3fd87931442 0x291443f8a7d110e)) (q (w 0xc4ad86cd1102 0xf9c1d5401f800a 0x34c4f1805b0876 0x348c4f5843d1002) (w 0x3e443da82970e8e 0x32444a580d50e7e 0x29f4076895b003e 0x29145018a21138e)))) (q (q (q (w 0x1b34440888710fe 0x8c48a80030b86 0x35c002401f92f6 0x39fc04d89dc804b) (w 0xcc0d28ad90f0a 0x1f744d480ed09a6 0x220443f8a451442 0x24042e1828f0d9a)) (q (w 0xc4bd895b122a 0x7e0408023003e 0x1d1c019c2970e49 0x21843ee80d50502) (w 0x10426989e70a86 0x271c001895b1e12 0x380c43f8a7d110e 0x2bb42518a730266))) (q (q (w 0x3b448a8927062e 0x220452285c31442 0x20400f897b0d9a 0x2a3401080788007) (w 0x81c2b98ed0803f 0x1c6c014815b0aba 0x3b41984021800a 0x40400240298046)) (q (w 0x241c24f8904809f 0x147c7890c80c7 0x1ae70280fe80d3 0x4a203ac2a31289) (w 0xadc7218193044e 0x8cc3008a8f1daa 0x19e41c84079800a 0x2fec25e862b181a)))))) (q (q (q (q (q (w 0x180403c830f13b6 0xc4808079800a 0x1b040768746810f 0xf640ce8d5d15b2) (w 0x7bc2fc88d500c2 0x391c0cd8a450cf2 0x2884415887f1352 0x2672044c6cf1102)) (q (w 0x26dc311862508fe 0x1bcc2e282350602 0x98c60689830a96 0x25cc1b0882b0112) (w 0x23c14789bf19f2 0x245445e895b010e 0x21fc51088551352 0x2c16686cf1102))) (q (q (w 0x14001860100f2 0xfd40538f7080f3 0x2a3c6388e43044a 0x288479e40878c02) (w 0x20a2044c6cf1102 0x13da04fc07b151e 0xfd4765800d0832 0x33cc6388437037a)) (q (w 0x1430086791cae 0x303479a8914814f 0x220451080a7015f 0x1e406280030d9e) (w 0x12f411085fa814f 0x10dc35b86b504fe 0x180433c8e5718e2 0x2884067862b01d6)))) (q (q (q (w 0xc05386cf1102 0xa053c079018a 0x1fc04d40c1859a 0x249c0308e05062e) (w 0x22045108f6512e6 0x29c06086cf122a 0x424097407980f2 0x8cc4b782b71ee2)) (q (w 0xc3c0028601151e 0x17c0438c0d17f6 0x1e4001871b0b3e 0x17c3dc8fb480ff) (w 0x3a94378405f800a 0x19e4784804d0c56 0x3e6a026c71b00be 0x16ea043cd2f0bee))) (q (q (w 0x29e38d81550b1a 0xb401c84712059 0x2f1c063827504f6 0x3063008ecd1b1e) (w 0x640608ea5014d 0x2fec298830f010e 0x28840268c0d04c6 0x1c6c02f86cf1102)) (q (w 0xc03c807f0016 0x167c04f404d800a 0x10aa03fc0050c02 0x38c7478bf71fd6) (w 0x8940de8025001a 0x1304300825919e6 0x6dc20e4087800a 0x942c68ab8813f))))) (q (q (q (q (w 0x130430085570176 0x21c00c82e1021e 0x5e203fc09f00fe 0x1bc4315842b00da) (w 0x31c421b8f091d4a 0x27c26086010cf2 0x220451080af00fe 0x13400180790d9e)) (q (w 0x3b3475e803880ff 0x141d98bf6810f 0x8a411382b6813f 0x180404f842b01c2) (w 0x3c8a04fc0050982 0xadc6ee858d0452 0x4c0c780bb079a 0xecc0128d1309e2))) (q (q (w 0x1426086010aae 0x1e4026809f021e 0x7bc001409f8006 0x21c0d680c8814f) (w 0x31d43ef82e107ea 0x142608601002e 0x1e405580b8810f 0x1b3c43f89a900fe)) (q (w 0x23ea057c04d0006 0x285405780ff0a7a 0x2e636788811442 0xc0538c0d010e) (w 0x21e04f804d00f2 0x3ffc21684710149 0x2e400284c1002e 0x1804043862b014e)))) (q (q (q (w 0x27c02680790006 0x1b47f18178802f 0x180433c842b18e2 0x1ef45fd406d8982) (w 0x2967528b5c810f 0x1b4053cc0d010d 0xc03c804d002e 0x1a40358a1480db)) (q (w 0x352a035ca21181a 0x170435781bb0212 0x2542ae858d0b16 0x56431583770006) (w 0x2940028bf700ee 0x5c03680a70c56 0x1304026807f013e 0x3a94784401780f2))) (q (q (w 0x220451086f100f3 0x1b4315809f0d9e 0x1b403580ae80db 0x27c00b86cf1102) (w 0x30c5874017809a 0x38e418783431c12 0xfe45d780831a32 0x292026c0050092)) (q (w 0x220478480750c7a 0x1ae05a80170d9a 0x2d74298802f0095 0xc0248017181a) (w 0x303405280050016 0xc005804d00d6 0x22017c005002e 0x27bc06880ad1d9e)))))))) (q (q (q (q (q (q (q (w 0x13bc1fa84288013 0x2a3c0128829001a 0x16cc039406b800a 0x3ca41fa84250b62) (w 0x159400684ef0686 0x3d4c01288291d1e 0x3c24004804b00d6 0xc2cf8019002e)) (q (w 0x5c1414009800a 0xbc0048f09004b 0x1b600b804a80d7 0x11d40d8862716f1) (w 0xf3425d848100aa 0x18243698c1f0aca 0x1ce001806d000a 0x399c2248685032d))) (q (q (w 0x334c2c883b30026 0x268c4f78de51a0a 0x48a03ac00507f6 0x150c67c82c90e46) (w 0x23c1478b6d0a0e 0x24042698b69017e 0x24544ad8989117a 0x29f44d488811442)) (q (w 0x1d403fc6cd10fe 0xc039801900da 0x3c24035802f002e 0x7a200ccf09004a) (w 0x6400b804b0aae 0x12a012c019021e 0xa5c691402f8156 0x25f408c8d5101aa)))) (q (q (q (w 0x3542035c9451e56 0x32444a59009052e 0xc7c03588d51306 0x3d3c07e859f00d2) (w 0xbc5228c0d04c6 0x1b3c4408a2110fe 0xc00b8019004a 0xc0558088805f)) (q (w 0x24042e281e080d3 0x1a44ad89831296 0xbe0128019005e 0xbc4a5853d04c5) (w 0x9436788811442 0x3c2405040198032 0x22012c019002e 0x2d7429e894b009a))) (q (q (w 0x6405080250c56 0x1fa004c003002e 0x1b45ae8531072a 0x6431580170006) (w 0x14004800b004a 0x9400c862b014a 0x21c00b8f388013 0x29cc4c440098012)) (q (w 0x11842614017924e 0x9f40548a890856 0x79c45e40198c06 0x960bd893911aa) (w 0xc3c15c82b700ae 0x2401e80710dea 0x80a017c005009e 0x33140068469092e))))) (q (q (q (q (w 0x70c67985fd1db6 0x13d427880b70c52 0x1400c8679047e 0x3c24298853712e6) (w 0xb6a026c0090006 0x1ea461885d702fa 0xc84007874b0e9e 0x240445e8647051e)) (q (w 0x1e4c48a893911aa 0x1bc44408887043a 0x1a441bf86cd0dea 0x64017804d009e) (w 0x28e478480030012 0x1f476080b28033 0x643158bf70c9e 0x46a00cc0051e12))) (q (q (w 0x204449c402f8a7a 0x244a584cd0a7a 0x105200ccf090032 0x18a2026c0050c06) (w 0x814016800d0886 0x3d4c3408ce51052 0x19e438d846f074a 0x34b2016c005183e)) (q (w 0x1cac00a8a670086 0x24e44ad86491856 0x25cc5ec85370626 0x28ec51087db14fa) (w 0x3c24366888110fe 0x6401680190012 0x30ca00ac003009a 0x2db42d2828f01f2)))) (q (q (q (w 0x24544ad89010c92 0x14dc1898b8b00c2 0x28ec784897317b2 0x29f44d488811442) (w 0x1b34444883910fe 0x290467c80bc8087 0x23c600800f0b0a 0x22f4269828f1662)) (q (w 0x24e446a895b1202 0x10c2ce846f122a 0x22244d48a7d0eea 0xdfc78486cd10fe) (w 0x24001804d0032 0x31c2007c015000a 0x3a0423086b91892 0x5633c860304fa))) (q (q (w 0x252c7f3811d12b5 0x1864408a030087 0x3c24004800f0da2 0x1f415c400f8032) (w 0x3c32689db17ee 0x3c31580a5000a 0x6d4771400f9e12 0x6c14884970072)) (q (w 0x15411f8d1309e2 0x26245b780050766 0x2400780030096 0x1561418f088033) (w 0x1e0a00cc00f0032 0x235445e8b691dde 0x262430883d91272 0x1b3444387fb009e)))))) (q (q (q (q (q (w 0x6400780090a46 0x6600780550006 0x5d41028e39035d 0x1a0c01584410c52) (w 0x1ee472a8fc10da6 0x14c4689404f800a 0x3c244c4807f16d2 0xc00c804f001e)) (q (w 0x1b347848061000a 0xada02ac0190012 0x18f4379830f004a 0x20a402b807b1312) (w 0x1b344408a21151e 0x2402a85230006 0x1fa012c005001e 0x18f4379830f1a32))) (q (q (w 0x288478480251312 0x6400786cd1102 0x184784400f800a 0x64004800f0d9a) (w 0x80c0a181c8801f 0x2fdc2ff8401027e 0x19e411f83b30a5a 0x39144b94019800a)) (q (w 0x288400c8915124e 0x2400186cd1102 0xaea00cc00f1e12 0x3145d4800d03b2) (w 0x2a246798b791a0e 0x1433c86030152 0x35dc0ce81f8801b 0xa3c613879f060a)))) (q (q (q (w 0x381418b86490082 0x249c48a88d51202 0x28843e189a90e7a 0x1b34440887f1116) (w 0x2400c8f65001a 0xc0078f090c3a 0x24147cb8906801b 0x249c1ad894a8033)) (q (w 0x3c24004800d0032 0xcc003400d801e 0x1e2a185410e8e 0xf6c0a6851b0755) (w 0x35400385c7076e 0xc5c70284d30c92 0x249c49c895b0266 0x28843e18a7d122a))) (q (q (w 0x1b34440888710fe 0x3c784861d0012 0x5c48a4007801a 0x1b344408a21001e) (w 0x291467a4007800e 0x7b40bd86cf1102 0x1c001860304fa 0xa2001c0090036)) (q (w 0x3f448685c51c06 0x3660682630de6 0x24c445b81e711a1 0xae40bd80571bf6) (w 0x2902007c005056e 0x13e46d58057008e 0xed422d83b70fba 0x2d646fd85c5051e))))) (q (q (q (q (w 0x23544c188bd1202 0x2914006800f1272 0x344c00186cd1102 0x1bcc298830f01fa) (w 0x1c606800904c6 0xe51c800506fe 0x323c0a38fe50b29 0x180c3dc805900f6)) (q (w 0x1c0874017800a 0x967f38b588033 0x243668881148a 0x3cd2001c003000e) (w 0x303436688811442 0xe48a8003000e 0xc5c48b849f1231 0x28843798bab00c6))) (q (q (w 0x12a014cc0d148a 0x116c17c40338006 0x2d74019859d04ca 0xdfc006831f181a) (w 0x1b344408a451442 0x13740018007161e 0xdc47f8400d8032 0x25bc16982d10a2a)) (q (w 0x3400481988033 0x288406d8003000e 0x1c00186cd1102 0x1e38d805e8007) (w 0x24a001c0030101 0x1436984bd079a 0x18ac5498bd88013 0x12dc33d86b8801b)))) (q (q (q (w 0x1065598f708067 0x361f8800d0065 0x280c5108cb100b5 0x24fc365888110fe) (w 0x2401788bd001a 0x183c09080a3024a 0x267e0804104fa 0x12006c12b0d95)) (q (w 0x5cc15c402f905a 0x27ec131830f0cf6 0x147e080410a6e 0x24e4596894a8067) (w 0x288400689730066 0x2436588811406 0xbfc46a4009922a 0xa8c4a54033917a))) (q (q (w 0x220401980b5026a 0xc004800d0d96 0x13b47c884f28013 0x252c2e180ed1aea) (w 0x25ec04e89011fce 0x8c5228a211406 0x22045108127005e 0x2d4005800d0d96)) (q (w 0x2448a800305d6 0x26c3794009800a 0x11e5fb8090805f 0x256c22c85c301bd) (w 0x14dc76185a312f6 0x222441c89730626 0x2400686cb1102 0x3601880028013))))))) (q (q (q (q (q (q (w 0xb4202acfb90009 0x14472f82b90712 0x45402a843f05c6 0x146002802104fa) (w 0x14c42ac81eb1705 0x7c01e802100a2 0x147e0804119a6 0x14426686d880a3)) (q (w 0x170c2ee8845141e 0x25ec4a58fe71272 0x14c0338fc104a6 0x9f4004871b007a) (w 0x14225845480a3 0x12fc0b18cea80af 0x15c09b837d13b6 0x140ae8d3b08aa))) (q (q (w 0x24001805105d6 0xc00f803280a3 0x14401880510012 0x8402a40518006) (w 0x2204023810a80ab 0x140ed86cb076a 0x15e2398004808f 0x841d2804700a9)) (q (w 0x14004827d00a6 0x140048fb50022 0x447f381da8023 0x2413e805300ae) (w 0x15c2f8894a8023 0x9f400480530022 0x32442f689828023 0x2454480895b1272)))) (q (q (q (w 0xdf41058bf712f6 0x12fc7be85790b1a 0x11541a289db0ab2 0x1c6c005846f1a76) (w 0x1400880510012 0x86008800305d6 0x256c49c828f0585 0x2c4bd89151202)) (q (w 0x14010801100a2 0x46001801105d6 0x3162010c58b03f5 0x156424989db04f6) (w 0x57462680210b7a 0x11e00283a50e36 0x4400480030066 0x14e00880030062))) (q (q (w 0x1423780010639 0xe46eb8f8080ab 0x3bcc626806718b2 0xe6127815d0e36) (w 0x1a9c3148c9305a5 0x332404283d90846 0x3c1c232881b1906 0x192432380550a12)) (q (w 0x15e41d2862b01ea 0x14c40ae871b1de6 0xe4237824f0002 0x37ac2ef4001800a) (w 0xafc042817b1856 0x276c08680770196 0x3ba01cc00502ba 0x3546598be7008a))))) (q (q (q (q (w 0x2244420881d0f42 0x170c37b806f112e 0x11441e87f080ab 0x14243a3881b01a6) (w 0x114402a8321063e 0x170c17680010072 0x245446a895b1296 0x93c2bc853112f6)) (q (w 0x574008871b1de6 0x144004846f0296 0xb12000c00500a6 0x252c02181031406) (w 0x14144bd895b1272 0x1c6c05a846f0002 0x24029801100a2 0xc0088033000a))) (q (q (w 0x20400180110062 0x2204510802e8003 0x1468c830f0d96 0x260008003020e) (w 0x28aa008c1070005 0x288448a8927013a 0xbe00086cb1102 0x3b2468c40098012)) (q (w 0x2204510801112e6 0x2400080050d96 0x41a004c081005e 0xc000800901e2) (w 0x27340834011800a 0xbe00180010012 0x2b4c4f5824101f5 0x252c1f18a470b86)))) (q (q (q (w 0x16744ad89391922 0x29f444389c70ff6 0x3344bd86cb10fe 0x71c0048691016a) (w 0x41c002802f0022 0xc1ab80010006 0x3c400240098002 0x400486208023)) (q (w 0xbfc05840018006 0xc3401940098076 0x9f404b402f9dae 0xa01cc60313d2) (w 0x3d2017c001005e 0xc3c37989fb1e12 0x28843db80051a32 0x8cc36588811406))) (q (q (w 0x3b5c04089730066 0xbe0008003005e 0x100c2c78b1b0031 0xf401c81f10cfe) (w 0x3a00cc00500ca 0x2600480f5179e 0x28840048bf70059 0x307c3658881148a)) (q (w 0x6476b800708de 0x140008003005e 0x111c67280f2800f 0x6b41ff85f517ee) (w 0x1c6c16980cb00ee 0x19fc0ae8ed7074a 0x126a004c0050092 0x320c1ff84470af2)))))) (q (q (q (q (q (w 0xe9400480851eb2 0x2600280490cfe 0x6f458d8b9905a5 0x29f44e080250012) (w 0x19fc021880f102a 0x252c1198049008e 0x2044ad80331922 0xc01780191dae)) (q (w 0xd5a003c0070002 0xc00380011dae 0x2600b803e800f 0x3e4c18fe71bdd) (w 0x20c00481ef01ea 0x1c17580050002 0x1c00180310006 0xc00582ea8013))) (q (q (w 0x295a005c005000e 0x21cc5dd401788d6 0x5c77684c302ae 0x158a00bc00500f6) (w 0x3ff409881110116 0x54403d89db1dda 0x157c6764019800a 0x644c1808b1bde)) (q (w 0x5c35c8ecd181a 0x9f430187b9009a 0x24000800b0102 0x3bf2004c005000e) (w 0x55c5dd80cb1b92 0x180c00a8bf700ee 0x3a00ac00504fa 0x2040048015181a)))) (q (q (q (w 0xbac00380010016 0x3df2004c003000e 0x2f9466d8ecd026e 0x34ec22a89db097e) (w 0x1438d827d0c06 0x4001800905d6 0x1c0064001800e 0x1c31040018002)) (q (w 0x12c000c0030002 0x24e410d8988800f 0x29143fd89c712f6 0x252c3658881110e) (w 0x20c00f80f112b6 0x407c2404009800a 0x4c29280090036 0x1c2b28c1f0056))) (q (q (w 0x2600280010da6 0x1b2c4408a4516a1 0xd412980811296 0x232005cfc10082) (w 0x28d42e181bf01da 0x21fc6a1897b1312 0x22045108a03148a 0x20401184cb0d96)) (q (w 0x252c005800d92b6 0x71c00089150012 0x441754009800e 0x24005c0070006) (w 0x18f42638d3e801f 0x29144bb8d570782 0x8c36588811442 0x291451087b51622))))) (q (q (q (q (w 0x24e404086cb1102 0x2454175894b0106 0x240e380010006 0x392004c005001e) (w 0xaec187817b1a7e 0x3a2406e8f5b0572 0x8fc008804f035e 0x395450e80070002)) (q (w 0x140048bbd06e2 0x4620b8024801f 0x4401280431e11 0x1b2c4408a03148a) (w 0x20400780090b3e 0x131a005c00b0013 0x2204190854f148a 0x18f43658d3f16ce))) (q (q (w 0x24544a58fe71312 0x20c00581c70002 0xbac04080050046 0x12004c0030012) (w 0x5745af400b8492 0x2c00e8007000a 0x2400180330012 0x27ac0b480988017)) (q (w 0x170c659863d0396 0x26243da821b146a 0x29f4040897b11aa 0x280c51087fb138e) (w 0x2204443887f148a 0x3e4a586cb0996 0x3c4ad801f0061 0x240008003122a)))) (q (q (q (w 0x3e003859d0016 0x14c452280270049 0x2d9c44080211e12 0x262431e86cb0be2) (w 0x12401b80811296 0x3c00380010016 0xcc00480030062 0x172004c0090006)) (q (w 0x14004800101e2 0x1c4e6800c8017 0x71c00089151296 0x41427840078016) (w 0x160028e391a32 0x2401480791cd1 0x436588811442 0x17f420280050102))) (q (w 0x2ef450e837b1392 0x1c694816d036e 0x2431080090002 0xc00481070006) (w 0x1ba4001800906ae 0x1b2c08f88808003 0xe280810002 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h63 h64 h92 h108 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1786,Z2679⟩,⟨⟨(R Z469 u66 66),Z3859,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1212 u72 72),(R u7 Z1976 7),Z2839⟩,⟨⟨(R u70 Z661 70),(R (R Z4076 u63 63) u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1430,Z2188,(R u125 Z3193 125)⟩,⟨⟨Z856,Z4160,Z856,Z856⟩,(R Z1609 u64 64),Z2387,Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3722,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),Z1841,(R Z2721 u61 61)⟩,⟨⟨Z506,Z4015,Z506,Z506⟩,Z1274,Z2016,Z2888⟩,⟨⟨(R u7 Z704 7),Z4097,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,(R Z2297 u61 61),(R Z3314 u127 127)⟩,⟨Z905,Z1640,Z2450,Z3531⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3778,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),Z1881,(R u50 Z2766 50)⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,Z1322,Z2054,(R u57 Z2926 57)⟩,⟨⟨Z746,Z4117,Z746,Z746⟩,Z1514,Z2337,Z3351⟩,⟨(R Z945 u67 67),(R u50 Z1707 50),(R Z2487 u108 108),Z3589⟩⟩,⟨⟨⟨Z433,Z3824,Z433,Z433⟩,Z1172,(R u70 Z1935 70),(R Z2805 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4053,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1380,Z2124,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z787 u72 72),Z4136,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1546,Z2361,Z3412⟩,⟨Z990,Z1752,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),(R Z1798 u67 67),Z2683⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,(R u57 Z1223 57),(R u71 Z1991 71),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z674 70),Z4082,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),Z3301⟩,⟨⟨(R Z866 u2 2),(R (R Z4164 u63 63) u127 127),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1616,Z2409,Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3739,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R Z1849 u108 108),(R Z2749 u113 113)⟩,⟨⟨Z513,Z4019,Z513,Z513⟩,Z1283,Z2028,Z2896⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1496,(R u125 Z2305 125),Z3319⟩,⟨(R Z919 u3 3),(R u1 Z1655 1),(R (R Z2461 u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3784,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R u50 Z2771 50)⟩,⟨⟨(R Z575 u108 108),Z4037,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1345 u59 59),(R Z2063 u72 72),Z3052⟩,⟨⟨Z755,Z4121,Z755,Z755⟩,Z1522,Z2342,Z3373⟩,⟨Z952,Z1721,(R u57 (R u50 Z2497 50) 57),Z3606⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3828,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1181,(R u70 Z1944 70),Z2810⟩,⟨⟨(R Z630 u69 69),Z4059,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1384,(R (R Z2140 u44 44) u58 58),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z795 1),Z4141,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,Z2368,Z3424⟩,⟨(R Z1001 u92 92),Z1763,(R (R Z2615 u52 52) u59 59),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3708,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),(R (R Z1820 u44 44) u52 52),Z2693⟩,⟨⟨Z490,Z3873,Z490,Z490⟩,(R u57 Z1231 57),(R u71 Z1999 71),Z2859⟩,⟨⟨Z682,Z4087,Z682,Z682⟩,Z1482,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3305⟩,⟨Z882,Z1628,Z2415,Z3510⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3758,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),Z1863,Z2757⟩,⟨⟨(R Z522 u67 67),Z4023,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1294 u58 58),Z2038,Z2901⟩,⟨⟨(R u71 Z726 71),Z4108,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1502,Z2329,Z3327⟩,⟨Z928,(R u65 Z1679 65),Z2475,Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3792,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),Z1905,Z2787⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z4043,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u57 Z2074 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,Z1531,Z2348,Z3380⟩,⟨(R Z974 u52 52),(R (R Z1742 u66 66) u114 114),(R u57 Z2505 57),Z3614⟩⟩,⟨⟨⟨Z451,Z3832,Z451,Z451⟩,Z1194,(R u70 Z1950 70),Z2819⟩,⟨⟨(R u6 Z642 6),Z4064,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4145,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1566,Z2374,Z3434⟩,⟨Z1013,Z1773,Z2627,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3716,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1826,(R Z2697 u114 114)⟩,⟨⟨(R Z500 u3 3),Z3877,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1269,(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4091,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2277,Z3309⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1636 u92 92),(R Z2433 u127 127),Z3517⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3762,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),(R Z1875 u5 5),Z2761⟩,⟨⟨(R Z550 u44 44),Z4028,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2045,Z2908⟩,⟨⟨Z739,(R (R Z4112 u63 63) u127 127),Z739,Z739⟩,Z1510,Z2333,Z3335⟩,⟨Z935,Z1698,(R Z2483 u108 108),Z3574⟩⟩,⟨⟨⟨Z424,Z3818,Z424,Z424⟩,Z1158,(R u6 Z1921 6),(R Z2800 u114 114)⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,Z1376,(R u57 Z2081 57),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,Z1536,Z2357,Z3386⟩,⟨Z978,Z1746,(R u50 Z2551 50),Z3619⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,Z1202,(R u7 Z1965 7),Z2833⟩,⟨⟨(R u6 Z650 6),Z4072,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,(R (R Z2168 u105 105) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4156,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1583 u127 127),Z2382,Z3441⟩,⟨(R Z1027 u5 5),Z1778,(R Z2643 u113 113),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1789,Z2680⟩,⟨⟨(R Z472 u66 66),Z3860,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1213 u72 72),(R u7 Z1977 7),Z2844⟩,⟨⟨(R u70 Z664 70),Z4077,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R (R Z2191 u44 44) u59 59),(R u125 Z3194 125)⟩,⟨⟨(R u50 Z858 50),(R (R Z4161 u63 63) u127 127),(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1610 u64 64),Z2389,Z3472⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3724,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R Z1846 u108 108),(R Z2722 u61 61)⟩,⟨⟨Z507,Z4016,Z507,Z507⟩,Z1275,Z2019,Z2889⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,(R Z2299 u61 61),(R Z3315 u127 127)⟩,⟨Z907,(R u1 Z1644 1),(R (R Z2456 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1884,Z2767⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,Z1330,(R Z2059 u72 72),(R u57 Z2927 57)⟩,⟨⟨Z749,Z4118,Z749,Z749⟩,Z1518,Z2339,Z3352⟩,⟨(R Z947 u67 67),(R u50 Z1710 50),(R u57 (R u50 Z2490 50) 57),Z3591⟩⟩,⟨⟨⟨Z434,Z3825,Z434,Z434⟩,Z1174,(R u70 Z1938 70),Z2806⟩,⟨⟨Z607,Z4054,Z607,Z607⟩,Z1381,Z2126,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z789 u72 72),Z4137,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1556 u63 63),Z2362,Z3415⟩,⟨(R Z998 u92 92),Z1754,(R (R u50 Z2566 50) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),Z1799,Z2690⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,(R u57 Z1225 57),(R u71 Z1993 71),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2214,Z3302⟩,⟨⟨Z872,Z4165,Z872,Z872⟩,Z1617,Z2410,Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R Z1850 u108 108),Z2753⟩,⟨⟨Z516,Z4020,Z516,Z516⟩,(R Z1291 u58 58),(R Z2033 u8 8),Z2898⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1497,(R u125 Z2310 125),Z3320⟩,⟨(R Z921 u3 3),Z1661,Z2464,Z3563⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3786,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2781⟩,⟨⟨(R (R Z576 u92 92) u108 108),Z4038,(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,(R Z1346 u59 59),(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z758,(R (R Z4122 u63 63) u127 127),Z758,Z758⟩,Z1523,Z2343,Z3375⟩,⟨Z962,Z1724,(R u57 Z2499 57),Z3610⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3829,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1184 u8 8),(R u70 Z1946 70),Z2812⟩,⟨⟨(R Z631 u69 69),Z4061,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1385,(R (R Z2141 u44 44) u58 58),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z798 1),Z4142,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2369,Z3425⟩,⟨(R Z1002 u92 92),(R Z1768 u3 3),(R (R Z2616 u52 52) u59 59),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3710,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),(R (R Z1823 u44 44) u52 52),(R Z2694 u114 114)⟩,⟨⟨Z493,Z3874,Z493,Z493⟩,(R u57 Z1232 57),(R u71 Z2000 71),Z2862⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1483,(R (R Z2221 u108 108) u123 123),Z3306⟩,⟨(R (R Z894 u66 66) u114 114),Z1629,Z2419,Z3512⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3759,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1866,(R u50 Z2758 50)⟩,⟨⟨(R Z526 u67 67),Z4024,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1295 u58 58),Z2039,Z2903⟩,⟨⟨(R u71 Z729 71),Z4109,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1505,Z2330,Z3328⟩,⟨Z929,(R (R Z1687 u105 105) u113 113),Z2476,Z3569⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3801,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2788⟩,⟨⟨Z581,Z4046,Z581,Z581⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 Z2076 57),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z772,Z4127,Z772,Z772⟩,Z1533,Z2351,Z3382⟩,⟨(R Z975 u52 52),(R (R Z1743 u66 66) u114 114),(R u57 Z2506 57),Z3615⟩⟩,⟨⟨⟨Z453,Z3833,Z453,Z453⟩,Z1196,(R u70 Z1951 70),(R Z2830 u63 63)⟩,⟨⟨(R u6 Z644 6),Z4065,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R (R Z2165 u105 105) u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),(R (R Z4146 u63 63) u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2377,Z3436⟩,⟨Z1019,Z1774,Z2630,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3718,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1828,(R Z2699 u114 114)⟩,⟨⟨Z501,Z3878,Z501,Z501⟩,Z1270,Z2005,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4092,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2278,Z3310⟩,⟨Z898,Z1637,(R Z2434 u127 127),Z3519⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R Z1876 u5 5),Z2762⟩,⟨⟨(R Z551 u44 44),Z4030,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2048,Z2909⟩,⟨⟨Z742,Z4113,Z742,Z742⟩,Z1511,Z2334,Z3337⟩,⟨Z937,(R u50 Z1701 50),(R Z2484 u108 108),Z3575⟩⟩,⟨⟨⟨Z425,Z3820,Z425,Z425⟩,Z1163,(R u6 Z1923 6),(R Z2801 u114 114)⟩,⟨⟨Z596,Z4050,Z596,Z596⟩,Z1377,(R u57 Z2083 57),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z781,(R (R Z4131 u63 63) u127 127),Z781,Z781⟩,Z1537,Z2358,Z3388⟩,⟨Z980,Z1748,(R u50 Z2560 50),Z3620⟩⟩,⟨⟨⟨Z463,Z3840,Z463,Z463⟩,Z1204,(R u7 Z1967 7),Z2835⟩,⟨⟨(R u6 Z651 6),Z4073,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R (R Z2169 u108 108) u122 122),(R u125 Z3186 125)⟩,⟨⟨Z845,(R (R Z4157 u63 63) u127 127),Z845,Z845⟩,(R Z1584 u127 127),Z2383,Z3446⟩,⟨Z1034,Z1780,(R (R Z2644 u113 113) u123 123),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3670,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),(R Z1794 u67 67),Z2681⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R Z1215 u72 72),(R u7 Z1978 7),Z2845⟩,⟨⟨(R u70 Z670 70),Z4078,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),Z3200⟩,⟨⟨(R u50 Z860 50),Z4162,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1612 u64 64),Z2393,Z3488⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3733,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R Z1847 u108 108),(R Z2725 u61 61)⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,Z1277,Z2022,Z2890⟩,⟨⟨Z709,Z4100,Z709,Z709⟩,Z1493,(R Z2300 u61 61),Z3317⟩,⟨Z913,(R u1 Z1647 1),(R (R Z2458 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3782,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1139 71),Z1886,Z2768⟩,⟨⟨Z564,Z4035,Z564,Z564⟩,Z1336,(R Z2060 u72 72),(R u57 Z2928 57)⟩,⟨⟨Z751,Z4119,Z751,Z751⟩,Z1519,Z2340,Z3353⟩,⟨(R Z950 u67 67),(R Z1715 u2 2),(R u57 (R u50 Z2493 50) 57),Z3593⟩⟩,⟨⟨⟨Z437,Z3826,Z437,Z437⟩,Z1176,(R u70 Z1940 70),Z2807⟩,⟨⟨(R Z627 u69 69),Z4055,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,Z2135,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z790 u72 72),Z4138,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1558 u63 63),Z2366,Z3417⟩,⟨(R Z999 u92 92),Z1758,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3696,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1800,Z2691⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,(R u57 Z1226 57),(R u71 Z1994 71),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1475 u89 89),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3303⟩,⟨⟨Z873,(R (R Z4166 u63 63) u127 127),Z873,Z873⟩,Z1622,Z2412,Z3501⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3749,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1100 70),(R Z1851 u108 108),(R u50 Z2754 50)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,(R Z1292 u58 58),(R Z2034 u8 8),Z2899⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R u125 Z2318 125),Z3321⟩,⟨Z925,(R u65 Z1670 65),Z2470,Z3564⟩⟩,⟨⟨⟨Z391,Z3787,Z391,Z391⟩,(R u71 Z1148 71),(R Z1902 u69 69),Z2782⟩,⟨⟨(R (R Z577 u92 92) u108 108),Z4039,(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,Z1365,(R u57 Z2070 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z760 u8 8),Z4123,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1525,Z2345,Z3376⟩,⟨Z963,Z1730,(R u57 Z2502 57),Z3612⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3830,(R Z446 u2 2),(R Z446 u2 2)⟩,(R Z1186 u8 8),(R u70 Z1947 70),Z2813⟩,⟨⟨Z633,(R (R Z4062 u63 63) u127 127),Z633,Z633⟩,Z1386,(R (R Z2143 u44 44) u58 58),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u1 Z804 1),Z4143,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1563,Z2371,Z3427⟩,⟨(R Z1003 u92 92),(R Z1769 u3 3),(R (R Z2618 u52 52) u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3712,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),(R (R Z1824 u44 44) u52 52),(R Z2695 u114 114)⟩,⟨⟨(R Z495 u3 3),Z3875,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1234 57),(R u71 Z2002 71),Z2869⟩,⟨⟨(R u7 Z688 7),(R (R Z4089 u63 63) u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1484,(R (R Z2222 u105 105) u123 123),Z3307⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1634 u92 92),Z2421,Z3514⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3760,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1869,(R u50 Z2759 50)⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,Z1312,Z2042,Z2906⟩,⟨⟨(R u71 Z730 71),Z4110,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,Z2331,Z3331⟩,⟨Z931,Z1693,Z2477,Z3570⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3803,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2793⟩,⟨⟨Z583,(R (R Z4047 u63 63) u127 127),Z583,Z583⟩,(R (R Z1373 u92 92) u123 123),(R u57 Z2078 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1534,Z2353,Z3384⟩,⟨(R Z976 u52 52),(R (R Z1744 u66 66) u114 114),(R u50 Z2547 50),Z3616⟩⟩,⟨⟨⟨Z457,Z3835,Z457,Z457⟩,Z1198,Z1952,(R Z2831 u63 63)⟩,⟨⟨(R u6 Z647 6),Z4066,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4153,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2379,Z3437⟩,⟨Z1022,Z1775,(R (R Z2641 u113 113) u123 123),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3719,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1835,Z2700⟩,⟨⟨Z503,Z3879,Z503,Z503⟩,Z1271,Z2011,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4093,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2281,(R Z3311 u127 127)⟩,⟨Z900,(R Z1638 u92 92),Z2435,Z3522⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),Z1879,(R u50 Z2764 50)⟩,⟨⟨(R Z552 u44 44),(R (R Z4031 u63 63) u127 127),(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1320 u89 89) u122 122),Z2049,Z2910⟩,⟨⟨Z743,Z4114,Z743,Z743⟩,Z1512,Z2335,Z3339⟩,⟨Z939,Z1704,Z2485,Z3577⟩⟩,⟨⟨⟨Z428,Z3821,Z428,Z428⟩,Z1168,(R u6 Z1924 6),(R Z2802 u114 114)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,Z1378,Z2117,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z784,Z4132,Z784,Z784⟩,Z1540,Z2359,Z3390⟩,⟨Z984,Z1749,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3621⟩⟩,⟨⟨⟨Z466,Z3854,Z466,Z466⟩,Z1207,(R u7 Z1968 7),Z2836⟩,⟨⟨(R u6 Z653 6),Z4074,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2170,(R u125 Z3187 125)⟩,⟨⟨(R u50 Z849 50),Z4158,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1586 u127 127),Z2384,Z3456⟩,⟨Z1035,Z1783,(R (R Z2646 u113 113) u123 123),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R Z1795 u67 67),Z2682⟩,⟨⟨Z477,Z3862,Z477,Z477⟩,(R u57 Z1220 57),(R u71 Z1988 71),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z673 70),Z4079,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u50 Z863 50),Z4163,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1613 u64 64),Z2395,Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1848,Z2742⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1280,Z2025,Z2892⟩,⟨⟨(R u71 Z714 71),(R (R Z4101 u63 63) u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,(R Z2302 u61 61),Z3318⟩,⟨Z916,(R u1 Z1649 1),(R (R Z2460 u44 44) u64 64),Z3547⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3783,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1142 71),Z1890,(R u50 Z2770 50)⟩,⟨⟨(R Z574 u92 92),Z4036,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1344 u59 59),(R Z2061 u72 72),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z752,Z4120,Z752,Z752⟩,Z1520,Z2341,Z3372⟩,⟨Z951,Z1720,(R u57 (R u50 Z2496 50) 57),Z3602⟩⟩,⟨⟨⟨Z440,Z3827,Z440,Z440⟩,Z1178,(R u70 Z1941 70),Z2809⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,(R (R Z2138 u44 44) u58 58),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z792,(R (R Z4139 u63 63) u127 127),Z792,Z792⟩,(R Z1560 u63 63),Z2367,Z3420⟩,⟨Z1000,Z1760,Z2594,Z3639⟩⟩⟩,⟨⟨⟨⟨Z161,Z3707,Z161,Z161⟩,(R u6 Z1060 6),Z1803,Z2692⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,(R u57 Z1229 57),(R u71 Z1997 71),(R Z2858 u127 127)⟩,⟨⟨(R u70 Z679 70),Z4086,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3304⟩,⟨⟨Z876,(R (R Z4167 u63 63) u127 127),Z876,Z876⟩,Z1623,Z2413,Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3756,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1860,Z2755⟩,⟨⟨(R Z521 u67 67),Z4022,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1293 u58 58),(R Z2035 u8 8),Z2900⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R Z2324 u105 105),Z3323⟩,⟨Z926,(R u65 Z1673 65),Z2471,Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),(R Z1904 u69 69),Z2783⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z4040,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u57 Z2072 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z763 u8 8),Z4124,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1526,Z2346,Z3378⟩,⟨(R Z973 u52 52),(R Z1741 u66 66),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨Z450,Z3831,Z450,Z450⟩,(R Z1187 u8 8),(R u70 Z1949 70),Z2818⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,Z2161,Z3158⟩,⟨⟨(R u1 Z806 1),Z4144,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2372,Z3433⟩,⟨Z1004,(R Z1772 u3 3),(R (R Z2619 u52 52) u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨Z187,Z3713,Z187,Z187⟩,(R u6 Z1073 6),(R (R Z1825 u44 44) u52 52),(R Z2696 u114 114)⟩,⟨⟨(R Z496 u3 3),Z3876,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1235 57),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4090,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,Z2276,Z3308⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1635 u92 92),(R Z2432 u127 127),Z3515⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3761,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R Z1874 u5 5),(R u50 Z2760 50)⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2043,Z2907⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2332,Z3333⟩,⟨Z933,(R u50 Z1696 50),(R Z2482 u108 108),Z3572⟩⟩,⟨⟨⟨Z421,Z3806,Z421,Z421⟩,(R u71 Z1156 71),(R u6 Z1920 6),Z2794⟩,⟨⟨Z584,Z4048,Z584,Z584⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2080 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1535,Z2356,Z3385⟩,⟨(R Z977 u52 52),(R (R Z1745 u66 66) u114 114),(R u50 Z2548 50),Z3617⟩⟩,⟨⟨⟨Z459,Z3837,Z459,Z459⟩,Z1200,(R u7 Z1962 7),(R Z2832 u63 63)⟩,⟨⟨(R u6 Z648 6),Z4069,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u127 127),Z2380,Z3439⟩,⟨(R Z1025 u5 5),Z1777,(R (R Z2642 u113 113) u123 123),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3721,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,Z1837,Z2707⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,Z1272,Z2013,Z2887⟩,⟨⟨(R u7 Z703 7),Z4094,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2283,(R Z3313 u127 127)⟩,⟨Z902,(R Z1639 u92 92),Z2444,Z3524⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),Z1880,(R u50 Z2765 50)⟩,⟨⟨(R Z553 u44 44),Z4032,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1321 u92 92) u122 122),Z2051,Z2911⟩,⟨⟨Z745,Z4115,Z745,Z745⟩,Z1513,Z2336,Z3341⟩,⟨Z942,(R u50 Z1705 50),(R Z2486 u108 108),Z3579⟩⟩,⟨⟨⟨Z431,Z3823,Z431,Z431⟩,Z1170,(R u6 Z1925 6),(R Z2804 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4052,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1379,Z2122,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R Z786 u72 72),Z4135,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1545,Z2360,Z3403⟩,⟨Z987,Z1751,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3627⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3858,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1210 u72 72),(R u7 Z1974 7),Z2838⟩,⟨⟨Z656,Z4075,Z656,Z656⟩,Z1395,Z2185,(R u125 Z3188 125)⟩,⟨⟨(R u50 Z854 50),Z4159,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1587,Z2386,Z3465⟩,⟨Z1037,Z1784,Z2678,Z3660⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
