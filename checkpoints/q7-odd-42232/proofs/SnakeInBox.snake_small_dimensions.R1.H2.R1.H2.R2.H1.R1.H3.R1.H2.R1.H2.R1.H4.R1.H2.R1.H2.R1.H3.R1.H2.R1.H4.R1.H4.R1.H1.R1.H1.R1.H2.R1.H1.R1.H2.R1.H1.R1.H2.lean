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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14966989007) (lf 141303419347177)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 16711688345) (lf 122060220711062) (lf 3449251)) (node (lf 14966579351) (lf 1581121) (lf 1008928926440472734) (lf 3359031)) (node (lf 819750800968704162) (lf 1646665) (lf 1117020816129196200) (lf 3162463))) (node (node (node (lf 147339658756124) (lf 117659019165736) (lf 147339658756124) (lf 147339658756124)) (lf 132503030833321) (lf 12396716465226540220488) (lf 2039929)) (node (node (lf 10805780629) (lf 123159664394326) (lf 10805780629) (lf 10805780629)) (lf 35738222026805) (lf 53332555817045) (lf 3244303)) (node (lf 123708011454623) (lf 5570601027) (lf 1013431976714698912) (lf 3440961)) (node (lf 58827831894059) (lf 8560226109437932765320) (lf 68726792478797) (lf 3408231))) (node (node (node (lf 5570256915) (lf 126455917625396) (lf 5570256915) (lf 5570256915)) (lf 29140480991253) (lf 5704933395) (lf 208915598770268)) (node (node (lf 2214830101) (lf 1884262) (lf 2214830101) (lf 2214830101)) (lf 95507501207548606221221916) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 1351717) (lf 11953868503918762827842) (lf 6644342821) (lf 3375433)) (node (lf 3288703013) (lf 1679437) (lf 1135037413930401964) (lf 3457393))) (node (node (node (lf 10182981059645553156114) (lf 116560715481146) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282405033) (lf 120960574849172) (lf 141303956250817)) (node (lf 2214846487) (lf 35738356244511) (lf 53332690034775) (lf 3522857)) (node (lf 1368103) (lf 56630151012419) (lf 1071984270166769830) (lf 3391829)) (node (lf 3288719399) (lf 14832738501) (lf 132507192058031) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 14966972615) (lf 141303419314353)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 1116992775226982552) (lf 51133398278219) (lf 3383707)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 53332555735073) (lf 3506487)) (node (lf 26940786663461) (lf 1477224663142154308) (lf 61030076801099) (lf 3440993))) (node (node (node (lf 13691617436) (lf 128654135607336) (lf 13691617436) (lf 13691617436)) (lf 1080969475564880044) (lf 132505178595529) (lf 3080313)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 51133398294605) (lf 3391763)) (node (lf 864779649745649816) (lf 13356277955) (lf 1153045214430625952) (lf 3359043)) (node (lf 96218878664867) (lf 58829979623499) (lf 7584194605) (lf 3359083))) (node (node (node (lf 10403111059) (lf 1474612) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 6107586627) (lf 1711436585126035516)) (node (node (lf 6241361941) (lf 1917034) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 123709890977949) (lf 3277089)) (node (lf 3020234789) (lf 117111747322053) (lf 195719646969892) (lf 3490121)) (node (lf 7315365933) (lf 5436448837) (lf 62129856929839) (lf 3359091))) (node (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 16711688375) (lf 1761367) (lf 1157563659344150720)) (node (lf 4228112411) (lf 34638576148511) (lf 53332690001951) (lf 3457325)) (node (lf 30239724216359) (lf 12027736546106405347394) (lf 132506789404873) (lf 3539285)) (node (lf 4228243495) (lf 5436465227) (lf 1080995317913600174) (lf 3375485)))) (node (node (node (node (lf 145140367032329) (lf 138548666662936) (lf 145140367032329) (lf 145140367032329)) (lf 62125695672361) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (lf 34638710399003) (lf 12765570287955625001034) (lf 3178765)) (node (lf 53330676293663) (lf 12953575585) (lf 1585320401323032608) (lf 3440955)) (node (lf 1333088032240467976) (lf 114912455614661) (lf 1071986469458493610) (lf 3539297))) (node (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 132506252353741) (lf 2072811)) (node (node (lf 87421711769747) (lf 1785946) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860061) (lf 68725718605853) (lf 3211543)) (node (lf 2617548835) (lf 1613893) (lf 811043) (lf 3178821)) (node (lf 129204361715875) (lf 12175256455500821782594) (lf 8389500973) (lf 3162479))) (node (node (node (lf 46730922074131) (lf 116560447045686) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 51132995624981) (lf 1153060608667254972)) (node (node (lf 10805813397) (lf 138555109113976) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 123709890928845) (lf 3227941)) (node (lf 95119098552483) (lf 116561924366530) (lf 1612349146651181126) (lf 3342667)) (node (lf 11879686309) (lf 7315628109) (lf 61030076833839) (lf 3506547))) (node (node (node (lf 954848893111279762) (lf 1523770) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953493673) (lf 1540278906820018198) (lf 3187075)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 123710025195735) (lf 3244337)) (node (lf 56628540203047) (lf 118211393167559) (lf 128108608430249) (lf 3473751)) (node (lf 11879702699) (lf 5302214727) (lf 1657386792662171696) (lf 3473789)))) (node (node (node (node (lf 13423149193) (lf 102265856147496) (lf 13423149193) (lf 13423149193)) (lf 11216124826914795126824) (lf 53331750395977) (lf 811091)) (node (node (lf 1261025489527685140) (lf 136353669906516) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584834534455803985946) (lf 14967087323) (lf 3293453)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 123710025113761) (lf 3277119)) (node (lf 11342766217) (lf 128107132035269) (lf 62129722712109) (lf 3457381))) (node (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 1080987069898670284) (lf 1925307)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 68725987057741) (lf 3424537)) (node (lf 3422871587) (lf 5704818755) (lf 7181459523) (lf 3162439)) (node (lf 1417261) (lf 981897982156300482) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 12819292327) (lf 1531270608053633044) (lf 141304224686305)) (node (lf 14832345237) (lf 9298023808193998979228) (lf 139103322218653) (lf 3408169)) (node (lf 94569275629730) (lf 56629748359235) (lf 128108608413863) (lf 3211601)) (node (lf 15906349229) (lf 14832738507) (lf 132507192090855) (lf 3408249))) (node (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 16711590057) (lf 14899929286) (lf 3260675)) (node (lf 10671579287) (lf 864796144299327662) (lf 123710025162911) (lf 3424565)) (node (lf 127005875314855) (lf 127008023044291) (lf 136904835670185) (lf 3391835)) (node (lf 11745452199) (lf 7449862223) (lf 132507192107217) (lf 92369177608216))))) (node (node (node (node (node (lf 548899) (lf 109961363914776) (lf 548899) (lf 548899)) (lf 16040583343) (lf 16040730831) (lf 132507057856721)) (node (node (lf 10256777031044749778962) (lf 119860189937736) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16711491737) (lf 1794139) (lf 3482023)) (node (lf 14966841503) (lf 1441187619047702576) (lf 1004422578034032798) (lf 3408183)) (node (lf 1035923583082487970) (lf 44535120453701) (lf 1117024664621220008) (lf 3318163))) (node (node (node (lf 1417373) (lf 119858042454056) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 12396716473473078771788) (lf 3080313)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026797) (lf 53332555817037) (lf 3260687)) (node (lf 123705863938201) (lf 5033746499) (lf 1153045214564941984) (lf 3506497)) (node (lf 58827831861283) (lf 1044945627757707400) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 82814444134824463330082835) (lf 128654940913716) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125476) (lf 6107619411) (lf 208915598770236)) (node (node (lf 4093911069) (lf 131957099724906) (lf 4093911069) (lf 4093911069)) (lf 106115557187757) (lf 123709890978005) (lf 3277083)) (node (lf 2751766563) (lf 112713432342723) (lf 7315431461) (lf 3408201)) (node (lf 7315267629) (lf 5436448843) (lf 1957999) (lf 3482023))) (node (node (node (lf 117108257235091) (lf 117660227125306) (lf 117108257235091) (lf 117108257235091)) (lf 12282405017) (lf 14765695124) (lf 141303956119745)) (node (lf 4228128799) (lf 35738356211759) (lf 53332690034767) (lf 3162411)) (node (lf 25841275035683) (lf 56630687883331) (lf 127558852591782) (lf 3424597)) (node (lf 4228259887) (lf 15906480325) (lf 131407411994799) (lf 3539321)))) (node (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 16040714439) (lf 132506789224625)) (node (node (lf 100615985488019) (lf 1638472) (lf 100615985488019) (lf 100615985488019)) (lf 1116998272919339160) (lf 51133398278171) (lf 3178761)) (node (lf 53328528793629) (lf 12953575613) (lf 1585320401457348688) (lf 3522871)) (node (lf 22542605918217) (lf 1477220814650114056) (lf 13355938164705535475786) (lf 3473761))) (node (node (node (lf 385055) (lf 131952670539816) (lf 385055) (lf 385055)) (lf 3691421747) (lf 132506252353743) (lf 3080313)) (node (node (lf 50031738740763) (lf 126458467762266) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 68725718605909) (lf 3227925)) (node (lf 1008911880453079196) (lf 13624713411) (lf 843875) (lf 3424579)) (node (lf 129204361732267) (lf 50033081278531) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 84672462880915) (lf 102266795671606) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136010772) (lf 6107586579) (lf 17249050845)) (node (node (lf 6241624093) (lf 136355548954736) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 121510733455565) (lf 3457315)) (node (lf 3557105701) (lf 954875284611965122) (lf 1603340847549022244) (lf 3539273)) (node (lf 90673421238059478307651620) (lf 6241787981) (lf 62129856897103) (lf 3391859))) (node (node (node (lf 117110136316053) (lf 128655343566906) (lf 117110136316053) (lf 117110136316053)) (lf 12282306713) (lf 47834326425623) (lf 1157563658807279808)) (node (lf 4228112407) (lf 11732417495893935505438) (lf 52232909938767) (lf 3440943)) (node (lf 56628003282983) (lf 12027736550504854511682) (lf 132506789404841) (lf 3359063)) (node (lf 7449468967) (lf 5436465223) (lf 1076488969238724782) (lf 3391869)))) (node (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446957) (lf 53331750412365) (lf 9445818464107209818288)) (node (node (lf 819742003801809042) (lf 126458065109076) (lf 819742003801809042) (lf 819742003801809042)) (lf 33539064487979) (lf 12765570287955625000986) (lf 3195149)) (node (lf 35736342732825) (lf 17248559295) (lf 141302345490653) (lf 3522875)) (node (lf 1333091880732508168) (lf 128106595147973) (lf 1941613) (lf 3375461))) (node (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 132506252353737) (lf 2072795)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 53332555767885) (lf 3227927)) (node (lf 2885984291) (lf 4899512387) (lf 7181492323) (lf 3195205)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 139104396091627) (lf 3244399))) (node (node (node (lf 46732801122323) (lf 119858981978166) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036711974) (lf 46734814781461) (lf 141304224751857)) (node (node (lf 12684894365) (lf 2031736) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 139103322218709) (lf 3309861)) (node (lf 99517145063587) (lf 116561924391109) (lf 1612349146651181094) (lf 3490125)) (node (lf 12685025453) (lf 100344827939109294114947140) (lf 13503521126143666798638) (lf 3539315))) (node (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 12953493657) (lf 1540282755446259734) (lf 3195139)) (node (lf 10805829787) (lf 106115691372719) (lf 123710025195727) (lf 3309873)) (node (lf 10847144907794660253730) (lf 127007486189767) (lf 136905372803273) (lf 3490135)) (node (lf 11879702695) (lf 7449731147) (lf 13577312605488510795824) (lf 3506557)))) (node (node (node (node (lf 368669) (lf 105564391079976) (lf 368669) (lf 368669)) (lf 11216124835161333678124) (lf 62128917192781) (lf 811059)) (node (node (lf 1261021641035644936) (lf 138552693194836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584825526706189451290) (lf 14967070875) (lf 3326221)) (node (lf 10625612834976808796184) (lf 1597507) (lf 141302345490593) (lf 3350935)) (node (lf 8560081976655523119240) (lf 114912455598217) (lf 8389501035) (lf 3506533))) (node (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 3959840787) (lf 5839167571) (lf 1794235)) (node (node (lf 981886983818403986) (lf 1835104) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 68725987057693) (lf 3473689)) (node (lf 87650737709102135901454371) (lf 5167980613) (lf 7181459491) (lf 3227975)) (node (lf 3288703019) (lf 1053955576194228418) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 46732801187861) (lf 1490998) (lf 46732801187861) (lf 46732801187861)) (lf 12819292311) (lf 1531274456545656852) (lf 141304224686273)) (node (lf 14832607389) (lf 1564735) (lf 139103053717709) (lf 3424553)) (node (lf 98967322140834) (lf 47834058006599) (lf 131407143297191) (lf 3244369)) (node (lf 8707709976289488486564) (lf 14027432133) (lf 132507192090831) (lf 3424633))) (node (node (node (lf 47830836387863) (lf 128655746220096) (lf 47830836387863) (lf 47830836387863)) (lf 16711590041) (lf 14899929238) (lf 3326211)) (node (lf 12819095707) (lf 864796144299327646) (lf 122610245099727) (lf 3473717)) (node (lf 127005338427555) (lf 127008023109831) (lf 1117024664621465800) (lf 3440987)) (node (lf 12819226795) (lf 100949364644900102929465414) (lf 141303419363561) (lf 98966247473176))))) (node (node (node (node (node (lf 141841429446674) (lf 116558433779736) (lf 141841429446674) (lf 141841429446674)) (lf 8781505959783715651750) (lf 13893198023) (lf 141303419347121)) (node (node (lf 10256777044239291965458) (lf 126457259802696) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 864791196094234776) (lf 52233044189267) (lf 3514795)) (node (lf 8191210140627843104918) (lf 1441187619047702560) (lf 1843297) (lf 3424567)) (node (lf 1035927981128999074) (lf 40136939708425) (lf 1925227) (lf 3375457))) (node (node (node (lf 1679517) (lf 123156577386536) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 114912858317001) (lf 3080313)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 68725987057755) (lf 3293455)) (node (lf 123708011454621) (lf 5570617411) (lf 9445746397716005126304) (lf 3522881)) (node (lf 10994520702001000833058) (lf 1044949476249747592) (lf 8389533805) (lf 3457383))) (node (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125460) (lf 5839151171) (lf 208915598639164)) (node (node (lf 6241394717) (lf 136355146301546) (lf 6241394717) (lf 6241394717)) (lf 106115557187741) (lf 123709890977997) (lf 3440927)) (node (lf 3557072931) (lf 117111478853827) (lf 195720318304324) (lf 3424585)) (node (lf 4094009381) (lf 5167996997) (lf 62129856929895) (lf 3506545))) (node (node (node (lf 117110136283283) (lf 119859250413626) (lf 117110136283283) (lf 117110136283283)) (lf 16711606453) (lf 14295793812) (lf 141303419248833)) (node (lf 6375612447) (lf 35738356211743) (lf 53332690034719) (lf 3260715)) (node (lf 30239321546787) (lf 56630687948871) (lf 130857387475110) (lf 3473749)) (node (lf 7449485359) (lf 15906611405) (lf 1080995317913796814) (lf 3187075)))) (node (node (node (node (lf 13020446866) (lf 128653061865496) (lf 13020446866) (lf 13020446866)) (lf 62126769446959) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 117661971955796) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 52232909905947) (lf 3211529)) (node (lf 35736342749209) (lf 141300197744829) (lf 1585320401457348640) (lf 3359035)) (node (lf 26940786647049) (lf 1477224663142154248) (lf 13355938164705535475754) (lf 3490145))) (node (node (node (lf 148439304618014) (lf 138549740404776) (lf 148439304618014) (lf 148439304618014)) (lf 3959857203) (lf 123709085556937) (lf 17249018089)) (node (node (lf 50031738707987) (lf 128657491050586) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860085) (lf 51133398294557) (lf 3277077)) (node (lf 1008911880453062808) (lf 13624729795) (lf 876643) (lf 3457347)) (node (lf 102815948431523) (lf 58829979639883) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 12148056213) (lf 1744981) (lf 17249050813)) (node (node (lf 10805813403) (lf 138554572243056) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 139103053766869) (lf 3522851)) (node (lf 3557138469) (lf 112163609419970) (lf 195720318058532) (lf 3162443)) (node (lf 11879686315) (lf 7315529805) (lf 62129856897071) (lf 3424627))) (node (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 16711606441) (lf 1540282755446358086) (lf 1157561459784024256)) (node (lf 6375596055) (lf 11732412989545260630046) (lf 52232909938719) (lf 3178801)) (node (lf 56628540153895) (lf 118210990497987) (lf 136904835915977) (lf 3408215)) (node (lf 7449600047) (lf 6376005711) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 11275534473) (lf 98967321215016) (lf 11275534473) (lf 11275534473)) (lf 62126769446953) (lf 53331750412361) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 128657088397396) (lf 1253401) (lf 1253401)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 3244301)) (node (lf 53328528777241) (lf 12953559201) (lf 123710025212065) (lf 3277117)) (node (lf 1333091880732491784) (lf 110514274869385) (lf 7584194667) (lf 3391845))) (node (node (node (lf 13825851550) (lf 105565196386356) (lf 13825851550) (lf 13825851550)) (lf 3691405347) (lf 1008921229322191048) (lf 2072763)) (node (node (lf 120407194820755) (lf 128657893703776) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 68725987057749) (lf 3277079)) (node (lf 3422855203) (lf 46734412128323) (lf 6913024067) (lf 3227973)) (node (lf 1053944579064430763) (lf 12175328519692063703115) (lf 132507057873101) (lf 3285391))) (node (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711958) (lf 1531274456545771588) (lf 141304224751841)) (node (node (lf 14832378013) (lf 2064508) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 123709890928797) (lf 3211559)) (node (lf 99517413499043) (lf 1630279) (lf 1612345298024710182) (lf 3408207)) (node (lf 15906250925) (lf 14027432139) (lf 13503521126143398363182) (lf 3252619))) (node (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 16711688373) (lf 12617996332616565440534) (lf 3219847)) (node (lf 10805829783) (lf 105015911309487) (lf 123710025195679) (lf 3375413)) (node (lf 127004935774371) (lf 127008023060679) (lf 136905372803241) (lf 3539287)) (node (lf 12819243183) (lf 6375989319) (lf 1657386792661942320) (lf 3539325)))) (node (node (node (node (lf 630813) (lf 109962437656616) (lf 630813) (lf 630813)) (lf 106114751783085) (lf 62128917192777) (lf 679987)) (node (node (lf 1261025489527685128) (lf 1736788) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855787295844155546) (lf 999920078253801626) (lf 3162383)) (node (lf 10625756967207516225564) (lf 4765294659) (lf 123709890896033) (lf 3375425)) (node (lf 1400875) (lf 1044949476249747652) (lf 7315742797) (lf 3539301))) (node (node (node (lf 1812127763) (lf 119858847760436) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 6107603027) (lf 138554170359994)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 68725718556749) (lf 3490073)) (node (lf 11476983971) (lf 5704851525) (lf 7315677253) (lf 3293511)) (node (lf 3020251173) (lf 1053962173398221003) (lf 1135039063399416012) (lf 3408241))) (node (node (node (lf 10182836931263069331474) (lf 105565599039546) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 104465886920854) (lf 121510330671253) (lf 141304224555201)) (node (lf 1302559) (lf 35738356244535) (lf 139103053717661) (lf 3457321)) (node (lf 98967590576290) (lf 56630151028807) (lf 130857454854342) (lf 3342673)) (node (lf 1433647) (lf 14832771277) (lf 132507192090799) (lf 3449251))) (node (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (lf 12953395353) (lf 14430027926) (lf 3350935)) (node (lf 14966579355) (lf 864796144299262110) (lf 122610245099679) (lf 3506485)) (node (lf 127005875298467) (lf 963883583378350274) (lf 1117024664621465768) (lf 3490139)) (node (lf 16040452267) (lf 14027448523) (lf 141303419363537) (lf 100065759117336))))) (node (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 16040714443) (lf 132507057660081)) (node (node (lf 118208171548823) (lf 128656283091016) (lf 118208171548823) (lf 118208171548823)) (lf 1116998272919437480) (lf 52233044189259) (lf 3547567)) (node (lf 1318945) (lf 1441187619047604256) (lf 53332689952801) (lf 3473719)) (node (lf 1384489) (lf 44535120437257) (lf 61030211084363) (lf 3408225))) (node (node (node (lf 1679533) (lf 126455112319016) (lf 1679533) (lf 1679533)) (lf 864788446912544936) (lf 123709085573321) (lf 3080313)) (node (node (lf 50029859676187) (lf 1753174) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311931) (lf 53332555816989) (lf 3326223)) (node (lf 123708011454617) (lf 97322144410151951708749891) (lf 1153045214564843680) (lf 3547567)) (node (lf 10994736874783114616866) (lf 1044949476249731208) (lf 7584194637) (lf 3539303))) (node (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 5839151123) (lf 1711436585126035516)) (node (node (lf 4093878293) (lf 138554169589866) (lf 4093878293) (lf 4093878293)) (lf 139101174472891) (lf 139103322218715) (lf 3178785)) (node (lf 29140078370853) (lf 117111747289283) (lf 195720318304292) (lf 3457353)) (node (lf 7315234853) (lf 6241755211) (lf 62129856929871) (lf 3539313))) (node (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 12953510057) (lf 120960574849172) (lf 1157563659344281792)) (node (lf 2080595991) (lf 34638576148527) (lf 53332690001999) (lf 3309867)) (node (lf 56627600613411) (lf 12027664488512367419458) (lf 136905372803303) (lf 3490133)) (node (lf 4228243499) (lf 8707854109071898132676) (lf 1080995317913796782) (lf 3219847)))) (node (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 119860995244116) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399019) (lf 50033349713947) (lf 3227913)) (node (lf 53328528793625) (lf 12953575601) (lf 1585320401457250336) (lf 3391803)) (node (lf 1333091880732508196) (lf 1477224663142137864) (lf 13355929156955920744490) (lf 3514795))) (node (node (node (lf 1433759) (lf 1376296) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 132505178579145) (lf 17181909224)) (node (node (lf 10404368998033204142098) (lf 138553095848026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 68725718605901) (lf 3326229)) (node (lf 1335331) (lf 111063963566275) (lf 811075) (lf 3490115)) (node (lf 129204227498147) (lf 58829979607107) (lf 8389501005) (lf 3457387))) (node (node (node (lf 29138736029715) (lf 109963377180726) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 51132995625029) (lf 16980484285)) (node (node (lf 10537361557) (lf 1966192) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 121510733455517) (lf 3178789)) (node (lf 10773132750418941878306) (lf 116561655931074) (lf 1892455) (lf 3260747)) (node (lf 15906218155) (lf 6241755205) (lf 61030076833871) (lf 3473779))) (node (node (node (lf 810733705035423890) (lf 138550948364346) (lf 810733705035423890) (lf 810733705035423890)) (lf 16711606425) (lf 1540282755446358038) (lf 3162371)) (node (lf 6375858207) (lf 106115691405487) (lf 12913148743045081579550) (lf 3211569)) (node (lf 56628540137507) (lf 127007083520195) (lf 136904835915945) (lf 3424599)) (node (lf 91277957943850287122169894) (lf 7449747535) (lf 1657386792662171728) (lf 3441021)))) (node (node (node (node (lf 13423018121) (lf 100066832859176) (lf 13423018121) (lf 13423018121)) (lf 11215908654132681343016) (lf 62128917192783) (lf 9445818463007429755056)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3260685)) (node (lf 53330676293661) (lf 12953460897) (lf 141302345490641) (lf 3162431)) (node (lf 11879653543) (lf 128107132035271) (lf 68727060930667) (lf 3424613))) (node (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 1080978823360118984) (lf 1925339)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 53332555767837) (lf 3408153)) (node (lf 2886000675) (lf 5167947843) (lf 6913024035) (lf 3342661)) (node (lf 1053944579064422562) (lf 120410416455883) (lf 132507057873069) (lf 3309935))) (node (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 1531274456545771540) (lf 141304224751809)) (node (lf 12684861589) (lf 139100905971869) (lf 139103322218701) (lf 3227943)) (node (lf 99517413531813) (lf 47833655337027) (lf 131407277777095) (lf 3178833)) (node (lf 15906218149) (lf 13758980293) (lf 13503516619794991923246) (lf 3375481))) (node (node (node (lf 47830433718291) (lf 119859653066816) (lf 47830433718291) (lf 47830433718291)) (lf 12148088985) (lf 122609976533143) (lf 3227907)) (node (lf 14966595743) (lf 105015911309471) (lf 123710025162959) (lf 3391797)) (node (lf 127005338443943) (lf 127007486173379) (lf 132506789159081) (lf 3359067)) (node (lf 16040468655) (lf 7449731143) (lf 1657386792527724592) (lf 3383707)))) (node (node (node (node (lf 630829) (lf 116559507521576) (lf 630829) (lf 630829)) (lf 132504104607919) (lf 12396644407632502292552) (lf 203416228479026)) (node (node (lf 1261025489527668744) (lf 119861129461846) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 1810525) (lf 3211535)) (node (lf 123705863954589) (lf 5033730115) (lf 1153045214564942032) (lf 3408193)) (node (lf 58827831877675) (lf 936859236700815496) (lf 7315742765) (lf 3359079))) (node (node (node (lf 5570224147) (lf 123157382692916) (lf 5570224147) (lf 5570224147)) (lf 33538661834789) (lf 5704933443) (lf 2072701)) (node (node (lf 1946378261) (lf 138553901154406) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 68725718556701) (lf 3522841)) (node (lf 93469629776035) (lf 5704884293) (lf 7315677221) (lf 3342663)) (node (lf 7315234859) (lf 1053962173398212802) (lf 1135039063399415980) (lf 3441009))) (node (node (node (lf 10182981046451145187346) (lf 109963645616186) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12953510069) (lf 14765695172) (lf 141303956250849)) (node (lf 2214846491) (lf 35738356244527) (lf 1826911) (lf 3506473)) (node (lf 98967590600869) (lf 56630687899719) (lf 130857454854310) (lf 3375445)) (node (lf 3288719403) (lf 15906513101) (lf 132507192058063) (lf 3473785))) (node (node (node (lf 47832446984211) (lf 1572928) (lf 47832446984211) (lf 47832446984211)) (lf 16711688361) (lf 122060220711062) (lf 3416479)) (node (lf 12819095703) (lf 860289795624386718) (lf 1008928926708908190) (lf 3522869)) (node (lf 127005875364007) (lf 1035941177416278210) (lf 1080992019110232232) (lf 3277149)) (node (lf 12819226791) (lf 14027448519) (lf 141303419363505) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155246bc06b08c9 0x1fdc3eb48d986aa 0x236e30f86250f92 0x190446ec6810fdd) (w 0x238634f802c91bf 0xb433987e70d3d 0xdd423c48e3800a 0x239e15b864291cb)) (q (w 0x1f5c31148e98b4a 0x1dac476c68911d7 0x23c63fb870091df 0x1f9434848f38fae) (w 0x1447ac0210cde 0x23e6029805b11ef 0x154a337c66f0009 0x19d434948fb8b8a))) (q (q (w 0x1a7c47ec0210d27 0x140a688f48d3f 0x19fc3b0845691eb 0x14c339800491ff) (w 0x1bdc12249018cea 0x5b412949038cfe 0x241e03e8254920b 0x1e92484c6830f31)) (q (w 0x2436383890b8f86 0x1e54487c7ed0fb1 0x244e10180349223 0x162a3d4c7f70f51) (w 0x163248ac52d0b36 0x244a48bc52d0b2a 0x77c0d249198816 0x19cc29780049237)))) (q (q (q (w 0x14ac2a346758cea 0x247e19e8548923b 0x1bd4490c7f70f3d 0x8ac0b682470aaa) (w 0x8b415682429247 0x1b0c3da86e4924b 0x249e32f862e8dcb 0x243c37b49298ace)) (q (w 0x11b2495c629121f 0x24b622184eb06ca 0x1cee35087d50e75 0x1542497c3750ac5) (w 0xd961b2846d07f2 0x11f23a4c6850e91 0x1a24386493186ea 0x1b5e3ea86d68e1b))) (q (q (w 0x24ce3a387c30fbd 0x154249ac52b0a91 0x1294322435d86ba 0x1f6c3ee87be926f) (w 0x24ee48486fa9273 0x1bf249ec7ed0ec1 0x91c49fc7670f1e 0x1e643e187649283)) (q (w 0x1d9a4a1c4590f33 0xb4401447678d0a 0x251e3ec8626928b 0x11643b089498cfe) (w 0x1bfe34386fe9297 0x1e82240c4fd0901 0x198c317494d8cfe 0x25463f687ea929f))))) (q (q (q (q (w 0x255632289538fb2 0xd1c22f49578c56 0x1bd43fb87c892b3 0x1a0c36e495b8c3e) (w 0x1b7615386448d07 0x24724aec43b08b1 0x1f6c312495f8b4a 0x1f9436049618d02)) (q (w 0x258e34087da8d83 0x1c0638087f70e39 0x18ba38ec34908bd 0x1e3c35e49658ae6) (w 0xa24b3c7e10d7b 0x1fb43ca49698b76 0x11ea4b6c74312d7 0x1fb437b496f89e2))) (q (q (w 0x18ba4b8c71f0def 0x1a043c449738ace 0x25de0ff803492eb 0x1b624bcc3750ab9) (w 0x5e42af497b92d6 0x25fe295855492fb 0x1d8a4c0c52b0aa1 0x237437c498391ba)) (q (w 0x25a62dc8968930b 0x19124c3c5b90c2d 0x1f7436d4989930a 0x1b8634386e08db7) (w 0x23ac344879f12fd 0x262e194837e91d7 0x1162284c509071d 0x1fb43c3498d8c3a)))) (q (q (q (w 0x25b41c7498f8ec2 0x264e20e850e9323 0x1a9a4cac2ad052d 0x1e0233ec02d0cfa) (w 0x169432146a78fca 0xd7c2a84781854e 0x1c624ccc533132f 0x1e4a38cc6a30f6a)) (q (w 0x8540ca499b9242 0x267e3fb876a933b 0x1dba4d0c16d0321 0x5842af476f8fba) (w 0x269649e87d89347 0x15724d3c4e10a19 0x1f0c3a349a98bbe 0x185c0fb860c8e8f))) (q (q (w 0x26b648886229357 0x15724d7c619123d 0x3fc18c49b186e6 0x8ac42d49b381ea) (w 0x26de007809e936b 0xd2a4dcc3e106a1 0x2cc24e434b87c2 0xa426c85c08167)) (q (w 0xdec4d449bb87ca 0x49426c85229353 0x17840bd855e937b 0xb4e1698944937f) (w 0x251619583d706a1 0x151a3a6c7e50e99 0xea447b49c19276 0x2a405689c3875e)))))) (q (q (q (q (q (w 0x67c0d184930922 0x15143cc8454938b 0x1faa4e3c33d0f33 0x237c3cb49499292) (w 0xcf44e5c5451393 0x273e02c8244939b 0x115a4e8c2b70c89 0x19024e9c7e10ece)) (q (w 0xd7c23649d58b36 0x19be338866e93af 0x1512338c9430a89 0x16422b49d9867a) (w 0x1f6a4eec43b13b7 0x1a4401049df91be 0x8b415082428d23 0x278e150830493c3))) (q (q (w 0x9124aec05912b9 0x70418449e580aa 0x1f423849e7838a 0x1a7e34f802c93d3) (w 0x1512339c7e70ce5 0x27b629689eb8b2a 0x15124f7c59b0c85 0x27c6296859d067e)) (q (w 0x23da4f9c8f304a9 0x15524fac43f0882 0xcc423349f782da 0x196432849f9893e) (w 0x27f625a864093f7 0x1f44ffc2dd04a9 0x280e222866e9403 0x93a502c33b0a89)))) (q (q (q (w 0xd7c2aa4a0780d6 0x282e20e85f69413 0x1e5a506c41d0bdd 0x8cc12a48dd91ba) (w 0x284646e89ee941f 0x151a509c119136d 0x1a063f786810f2e 0x1c9250ac7930a8d)) (q (w 0xcf44a146878d0e 0x14b42a3472593b2 0x19fc3ca8546942f 0x158a3cac6270fb2) (w 0x10ec22b4a1982fa 0x28764d6891e9437 0x142a50fc49f0a15 0x1152510c41d09c2))) (q (q (w 0xcf422a4a238876 0x289e10a85f0944b 0x151a514c07d08dd 0x267c3eb4a2b8b26) (w 0x28be08c850c945b 0x1432518c14b048d 0x11bc3b586890f0a 0x64a3b5c07d0232)) (q (w 0x52c49a4a33842a 0x14344ba87da946b 0x1f2a3edc1190c4e 0x187a4bac76d0fda) (w 0x8ac344c6890f92 0x1dcc3c787088f93 0x282c34287c48e13 0x28de15082968d0b))))) (q (q (q (q (w 0x28e6295816f0aa5 0x247a4e9c9d30c51 0x28ee0a582431276 0x1c123d1c7dd0f45) (w 0x25343e547058fba 0x25360b6861f0aa6 0x154a51ec41d0a15 0x1641234a3f82da)) (q (w 0xdd42b683a49483 0x1cee39d802c9487 0x2892522c5930a89 0x24723b0c67f0ec2) (w 0xcc42324a478296 0xa1c035828a9493 0x1a16342878c850f 0x90a525c04d1491))) (q (q (w 0xdd42be4a4d8456 0x29460a58242949f 0x1e1a529c2690cd5 0x277c3124a5592a2) (w 0x1eee3fb87ba94af 0x29663fa86ff0485 0x27da52dc6450296 0x16944ef4a5d8a56)) (q (w 0x1fac32049df8c4a 0x267c3c2467f8cfe 0x2986156864494bf 0x90a324c5a50c91) (w 0x110c51449899312 0x29962d2854494c7 0x1902533c49f13bd 0x1e3c3c64a698b2e)))) (q (q (q (w 0x29ae2e186128f1b 0x1dc43e187a50aa1 0x29b61af87a588da 0x1f62350c6a10059) (w 0x9523b0c6230ec2 0x165450b4a6f8e12 0x26061af898094e3 0x269631189a508a9)) (q (w 0x6423e0c7c30f81 0x157a539c16d001e 0x23b43cf4a7582ea 0x29de485877091db) (w 0x29e620e81190a21 0x17ba53dc5c50aa1 0x1c9c3854a7d8b4a 0x29fe061850c8e17))) (q (q (w 0x1fbc3a2c7dd0e89 0x19844b94a81871a 0x1ae63ee86b89507 0x19023cbc7dd0f2d) (w 0x19fc3de46818d02 0x237c3b1467f8bde 0x2a1619e88df88aa 0x2a123b1c7dd0ec5)) (q (w 0x8542fb4a858b4a 0x2a261168242950f 0x11b23d8c7e50f61 0x15124bac61f12ea) (w 0xeea4cdc5511336 0x24ec1214a8b8656 0x1a763f2869c951b 0x22f24bdc97b0321))))))) (q (q (q (q (q (q (w 0x291a547c52b0a5a 0x212a546c14b151a 0x2892548c22d0456 0x25b41c54a93887a) (w 0x2a561c1850a92db 0x1e623e5c7cb0c3d 0x94a3ccc33d087a 0x271a54bc23305ba)) (q (w 0xf7c21a49c78a56 0x21ac153887a87bf 0x2a6e31d88709533 0x10742e285970bdd) (w 0x135c26c8028953b 0x137426d802889af 0xbde17b891889b3 0xdf41ff840b0c21))) (q (q (w 0x12ec53f8644953f 0x11ca53fc7ef0f12 0x2a861af8623145a 0xbe617d802f05f1) (w 0xbee07f810308f5 0x151c2a6852f0681 0x1ce63f287389547 0x2a96016869d0dd9)) (q (w 0x16f62de80270b7d 0x16fe016869d0d15 0x190c345c9510f79 0x14ac2a94aa78be2) (w 0x199421986149553 0x2ab6221888e9557 0x2a9a3cfc7bb0f3d 0x1c6417547bb8b4a)))) (q (q (q (w 0x2abe2e585cd005a 0x1fae3f687eb0c85 0x17da558c4a50c81 0x1f9c3994ab387de) (w 0x78c0f082528e67 0x1cd63ea87348fcf 0x2ad601083410d2a 0x1a4e01086930ddd)) (q (w 0x19cc0024ab7842e 0x1c6638c802c8ce7 0x223a55cc35508f1 0x165c321488f894a) (w 0x2af6221846c9577 0x1a6601087830d31 0x91255fc0c90489 0x94a560c055057e))) (q (q (w 0x19120f6c1ed03d6 0x2b1625d8ac3857e 0xa234ec69d0059 0x2232563c5b50b6e) (w 0x1fac3ec4ac98886 0x1eae3f687aa9597 0x189a37cc7dd0df1 0xdd41ce4acb9596)) (q (w 0x1ebe3e187ae959b 0x2b3e30784030c2d 0xc1216cc02705b1 0x7341144ad18232) (w 0x8d40a7854695a7 0x2a6c4584ad58c36 0x2a2e1eb8a8a95af 0x26f248dc1bb1235))))) (q (q (q (q (w 0x17144cc49bd8cba 0x266e295899a9333 0x12340c5a50d01 0x19e400246778cee) (w 0x1633d80048cf3 0x8233dc6970041 0x1a6c01046958d2a 0x1a5e351802c8043)) (q (w 0x10a016c6a50059 0x1b1407840438d52 0x1a6e366813a81e3 0x72a09dc6cb0275) (w 0x1bac0f741cb8dd2 0x1a8e394832683df 0xc9a352c72f064d 0x1cb419346a98e56))) (q (q (w 0xf4e3a983d2864f 0x187a1fdc75507f5 0x1f3430f46c58f9e 0x1b363e8861e8d97) (w 0x4ea30fc7d30c3d 0x1f0c0e5413b8f86 0xc9e3e183268397 0x1df2374c78f0ee5)) (q (w 0x1e3c35246eb8f1e 0xf4e3c783d28d4b 0x1c4a35fc7270d7d 0x1c9c34d47138e4e) (w 0x1c9e3fb87768d37 0x1c3a351c7f70d45 0x1fb43bc470f8fda 0x10e3f680428e53)))) (q (q (q (w 0x1aa2395c7ed0f95 0x1f7436546a98fba 0x1b8e3f286e28d97 0x1a3a38bc7e50e2d) (w 0x1f54355468f8faa 0x1ace3ea86b28d57 0x19da368c7d50da1 0x1ed43a746778faa)) (q (w 0x19e63da86788e5b 0x1a5a33dc7b50cf5 0x1e0c39e46978f6a 0xb63c1802c8e5f) (w 0x12357c71b0d5d 0x1c6c01040058e36 0x7c60f88ad28043 0x247238dc22b15a9))) (q (q (w 0x1c04181473d8292 0x8cc16e816d04a6 0x1d4e08c83088e9f 0x29423aac2dd0605) (w 0x52c4924773845a 0x11ae23582568eef 0x190a3bcc025016d 0x16943bb877d930a)) (q (w 0x36422f4783855a 0xd241cf478f88ca 0x230452e885a8f6b 0x3c1c647c3905e) (w 0x20bc44587cb883a 0x230a3e6c8131176 0x15123e7c5a50b36 0xa9c4f747d18a5a)))))) (q (q (q (q (q (w 0x15123e9c8c910fe 0x23223eaca8f0b36 0x17142c547dd8fa2 0x1f9646488cf1182) (w 0x1f743f6c59b1191 0x1fde2b4855c8fbb 0x4fa528c17b0ac9 0x22c252ec1fd0402)) (q (w 0x652569c8bb094a 0x1f42394ad5801e 0x106c20b869e88e7 0xb74153830295b3) (w 0x100420483a495b7 0x1194194847c95bb 0x2b86119825295bf 0x22ec45384e11161))) (q (q (w 0x1dce150877295c7 0x1152572c2a911ed 0x2ba62598ae7867e 0x14c154866f0d22) (w 0x2a24297853100b6 0x24f437b872b048e 0x1439f4aeb845a 0xfc61f8873f86d2)) (q (w 0x46c1d9872d0d91 0x1e14285850d07d2 0x2ac1f8846d133e 0xcfc02d805900a6) (w 0x14bc298852d067a 0x1dcc24984910a56 0x1ca439584551436 0x10f4116893d0dee)))) (q (q (q (w 0x19ec364472d8942 0x1641548aed8236 0x1dcc54480a90786 0x1bfc24984911436) (w 0x1b3430f877b0ece 0x52c21e822d0d96 0xcf4029873e8ef7 0x14bc29584551436)) (q (w 0xf0c572473f8a62 0x124454480a9015a 0x1da439386ff0926 0x14bc298873f0ebe) (w 0xfac0a5843d0ef6 0x11bc285850d01c2 0x1cb43b6878708da 0x22d21e1c43d0942))) (q (q (w 0x22ea396c52d0c62 0x20bc57188a70786 0x1cf21e1c89d1162 0xf0c424473f8b3e) (w 0x72e2cf81ca8787 0x1d3a1e1c3c310e1 0x2bac3ec474f842a 0x23223bdc14b0c4e)) (q (w 0x2bbe2968ae58c62 0x1a52578c56d0c5d 0x2b447b4af38d56 0xa7c515865095eb) (w 0x4ea515c14b1512 0x1a5433b88e102c6 0x38405480ad11fa 0x6e41d683230752))))) (q (q (q (q (w 0x12442868493138a 0x2b94515849f09b2 0x1bac237882f0296 0x1e4c3c286f50dd2) (w 0x1a2436686c512ea 0x1bae221822d15de 0xa8c107819f0395 0x1bac42441cb8292)) (q (w 0x1ab2375c8bb11aa 0x22c23c2c05f0cf2 0x1bae57188a70dd6 0xf0a4e2c62511a5) (w 0x17d21e1c28d0dd6 0x85450546eb8416 0x2bde205837c9457 0x2be602c84a108ad))) (q (q (w 0x112c22480ab11c5 0x2bf639c873095f7 0x51e15481470485 0xc6257fc2150605) (w 0x10642854107820e 0x1cc2581c4a31603 0x59c4714b058d3a 0x11243954b0782d6)) (q (w 0x1a72585c5391613 0x4ec20a810f02c6 0x142c286805f0682 0x127c35587350346) (w 0x194434a86910cee 0x15242c9859d0896 0x14b458585470e56 0x2b9414f82ab0552)))) (q (q (q (w 0x1bdc3c682470486 0x1f643ef87e112d6 0x20bc0a5844d0c4a 0x292c123413b845a) (w 0x58e4b586f70a92 0x59c24a85cf15f5 0x15442aa85d10b0e 0x1bd43938689152a)) (q (w 0x117c026849f048e 0x151c2a4833108ca 0x14b40b187a10f0e 0x204a154c14b045a) (w 0x9a4140885b14e6 0x1e7437f877310fe 0x14b40b186d90552 0x118a154c14b045a))) (q (q (w 0x1bfc123804d143e 0x165420e85470f3a 0xaa44608567119e 0x18bc29681630f0e) (w 0x216a154c14b045a 0x21fc0b6858784d2 0x16542e28a270aa6 0x15cc2b688cf1182)) (q (w 0x1e843de82a91116 0x8b40a5852d02c6 0x9bc42d42a98c5e 0x1aae3a987551026) (w 0x4ec46982a915c9 0x4ee42488d5105e 0xaa631281630fb1 0x14b4116882f0296)))))))) (q (q (q (q (q (q (q (w 0x29ce08c809c943f 0x9bc43f8813001e 0xa043e64a9584d2 0x25cc16e88cf10fe) (w 0x2a5442d87c304aa 0x23023e6c82f1116 0x15cc2b688cf14f6 0x1c0c3a187a10f9a)) (q (w 0x1cc1aa81630d6e 0x234c23d862f08f2 0x20bc0a5852d143e 0x4ec26f8ae5045a) (w 0xf0c46a88b11092 0xf0e0a581628277 0x124a3e6c31d06d5 0x118c0b1849f0c32))) (q (q (w 0x1bdc123804d0e52 0x29ee2258676943f 0x289209dc13b1175 0x19ba512c43d0942) (w 0x276a54ac43f0882 0x91a4a0c0591282 0x1d1c35d4b0d9276 0x18642298548961f)) (q (w 0x8b40a34b11848e 0x12dc25988fc828f 0x8542b388ce8967 0x1c7c29583031182) (w 0xa8437a86f70d12 0x216c43f82dd0ee6 0x204c317826f0502 0x20bc116814b1282)))) (q (q (q (w 0x2c4e44e84a1087a 0x10f4589877b11a5 0x4ec417889d1162 0x21e414088088ef7) (w 0x8b4123877300b2 0x1cb43444b138296 0x20941168b130dea 0x2244454843d1172)) (q (w 0x1572396c13b0ef6 0x12a45734b138bb2 0x14c33786910953 0x91c297853100b6) (w 0x24f437b872b028e 0x8b40a586250fb2 0x22a439688b7087a 0x4ec3bd8891104a))) (q (q (w 0x18cc46a413b9092 0x153209dc13b0e5b 0x24ac544477b8296 0x106c2f7492b8296) (w 0x3c1c74b158b4e 0x91405f8296962f 0x2c6607b8318817f 0xaac58dc05b0489)) (q (w 0x4441824b1d845a 0x25c41224b1f8542 0x2c8e02c8ad11643 0x2c9621f85390d95) (w 0x1b9605786e5034d 0x1152593c33d0a99 0x2baa19ac43f066a 0x25ac116814b1622))))) (q (q (q (q (w 0x2bae31387d90dee 0x2ca60f281eb031d 0x2cae19e89af08a9 0x2852596c37b0069) (w 0xb7442d4a158d12 0x10ec4534b2f90fe 0x2c8e1508b229663 0xcd20d9c13d0365)) (q (w 0x1a8433b86910966 0x26da19ac69d11c2 0xcf459584b38a12 0x1d1c4848059001e) (w 0x1bf435e87670df6 0x10fc22086728a13 0x19d629886749657 0x27a599c56912f1))) (q (q (w 0x25245304b3580ae 0x1fbc37c8776966f 0x12d459dca611673 0x2cfe48586c4967b) (w 0x2d06220805308ad 0x20ba5a1c5b10d21 0x2cf609d88bb167a 0x185a5a2c4150a1d)) (q (w 0x12e45804b478446 0x2d26579805e9603 0x1fa437c870d017d 0x8b41568ac50fde) (w 0x2d2e156892a817f 0x1306260867b0efd 0x8b4122804d08c5 0x28d4460477f893e)))) (q (q (q (w 0x28d622f833115e2 0xb745a6c28110fd 0x12ca5a7c26f10b6 0x134198888b001e) (w 0x127c231845f146a 0x22745a784b39026 0x1bf448487470d7a 0xab4530877f0df6)) (q (w 0x22744178b4b11a6 0x20bc45d813b1672 0xf4057477f967a 0x9bc259403d81ce) (w 0x1b0c01e825510b6 0x190c0df84b90cf6 0x1fd414b829514c2 0x1d1c478870d0d7a))) (q (q (w 0x1bd437e86ff1212 0x2d2c46987770df6 0x4ec156877f017e 0x20bc45d8483045a) (w 0x223a05fcb3d113a 0x2b4c59d40e7896a 0x2fe09d80bf105e 0x190a09dc2a715a1)) (q (w 0x16c439e41bf8b62 0x2fe05f88488967 0x1dfe3ec86f71461 0x2792447c22d1645) (w 0xe324f2c22d0556 0xaac55f4a3186aa 0x1dfe3bf8624946b 0x2b8251ac22d1469)))))) (q (q (q (q (q (w 0xe3a479c62511e6 0x1f36007838d0f9a 0x2afe067804700dd 0x1592591c14b0321) (w 0xf2c2864b3982fe 0x1a5c3644b3d8a1e 0x3c1c5411b8236 0x2d3e05484928d93)) (q (w 0x107451e80c50a1d 0x2d4e1508ad096a3 0x286a5a7c4a7169d 0xeea50dc4b700b6) (w 0x9431b83bb880a 0x2afc0378329093a 0xd325aac46308be 0x10e25abc3290726))) (q (q (w 0x43c34f4b5987fe 0x2d762878b0316b7 0x2d7e4f2814711f9 0x2d525b0c56d12f1) (w 0x2d5623d8463008a 0x2d8e10885ad0be1 0x912222c44508d9 0x25443814985930a)) (q (w 0x2d9e266846296cb 0x1345b38a1f1161 0x287e37b814b048e 0x58c5b3c52b1181) (w 0x2d7c4704b6991ca 0x2b5458b820b0676 0x138c5b4888b083a 0x52c3198ae31162)))) (q (q (q (w 0x1f6437b88bb045a 0x18943ef87470d06 0x137c469882f119e 0x18c44f688c895ab) (w 0x1344b584670662 0x1bdc116814b048e 0x6525afc6250fb2 0x43c04b8ad90416)) (q (w 0x2d7c24f850d0a16 0x8b44f2814b048e 0x1f7c34188d51176 0x1bdc0a387e10f1a) (w 0x234c46786250fb2 0x1342334097905e 0x14bc2988784828f 0x22c450f8163015a))) (q (q (w 0x24ac12382ab0c66 0x113411680970296 0x18943ec86f711aa 0x17d204bc8d3105e) (w 0x2b5408d820b1652 0x1394445841d0a22 0x2b8c4588b6909c6 0x2d7c155849f099a)) (q (w 0x25c26f814b1256 0x1f843e086830f1a 0xc0431287d90fbe 0x8b405f866d119e) (w 0x235441788d31176 0x19b61ab8444812f 0x196c43f82a11255 0x234c46a80bf012e))))) (q (q (q (q (w 0x2bac44e4097905e 0x20bc45d88d3012e 0x1e163478694812f 0x1dcc37b871f0d55) (w 0x194c46782150542 0x25c417865710fe 0x25e45d80bf11aa 0x2b4a355c49f08c5)) (q (w 0x1fd453087d30c6e 0x1ddc46786ff0cc2 0x20bc5a588d30f06 0x2a8a04bc0bf012e) (w 0x2fe39988fd0292 0xf5e19583d70699 0x59c2a9473388be 0x46418345378a6e))) (q (q (w 0x25e04b8848943f 0xabc2d6c5ad0c85 0x29fc58086909547 0x8442fb4ad58f12) (w 0x143c25d8b5a95d7 0x2d6e20e8a3d1602 0x2d7e25d82b10c89 0x1caa5b4c2a115fd)) (q (w 0x78410d4b6b8a66 0x118a5b6c1950322 0x3442944b6f89a6 0x2dce19e89ec96e3) (w 0xd25bac9090d89 0x11625bbc4f909ee 0x52c538493f927e 0x29c25bcc79714e3)))) (q (q (q (w 0x2c5a5bdc6fb1212 0x130c2314b0f961e 0x2dfe194834c96fb 0x118c23284d116ad) (w 0x2e0e3b386cc9703 0x1242389c7130fe9 0x24025c2c7e90e4e 0x69a480cb250a76)) (q (w 0x912592c133037a 0x2e1e313890f921e 0x17aa5c4c2230c25 0x1140374b8b881a) (w 0x124e21e8492971b 0x14a25c7c4310a51 0xcc422f4b918c06 0x11f4204898a9727))) (q (q (w 0x2e5e2ec855e972b 0x91247dc53311f5 0x95a5ccc04f0462 0x23825cdc25503d2) (w 0x3be47e83f501de 0x2e76298822f0e55 0x23d20dfc2bd037d 0x2dd42a248f5828a)) (q (w 0x2e861e28340973f 0x90a07bc0f70251 0x1be42a38ba38c36 0x44c1844ba58f2e) (w 0x2fc3ac4ba78576 0x2dd453840bf883e 0x25ac3de4b758a5a 0x15125d5ca271753))))))) (q (q (q (q (q (q (w 0x52c5d24b939726 0x24e43124bad856e 0xa9c3a74baf8bde 0x94c0758aae8e9f) (w 0x2484478855304ae 0x2a340b68793056e 0x2abe115852b148e 0x9fc5d8c14b105d)) (q (w 0x240c3814bb390fe 0x2ed639587029207 0x2be25dbc4430d95 0xb5c0144af9887a) (w 0x29dc2aa4bb985aa 0x8c2e04a7788e2 0x53450b4023804a 0x2eee34487e88b83))) (q (q (w 0x2ef619f833911ed 0xe9a4c7c98f0a19 0x1d525acc3a316b2 0x1df41224755842a) (w 0x14bc29888f68efb 0x2f0610a818e977f 0x247c1238619127d 0x91a49fc14b067a)) (q (w 0x19ba284c14b0a12 0x29aa5e1c52f0a62 0x154c2c982070822 0x242c2a28193071e) (w 0x1c1c4b586830e8e 0x14ac0b68ae10e06 0xe3e367814e8327 0x46418289610e41)))) (q (q (q (w 0x2f160a5879494d7 0x11525e3c1150a21 0x14f649e872b0a7a 0x19025e4c44f0e55) (w 0x119a5e5c9510a7a 0x7b42f84bcd899a 0x10f422b4bcf841a 0x2c7e1708b1e97a3)) (q (w 0x25362e285331299 0xb025e9c29f1595 0x95a160c67b0e2a 0x29bc514471591e2) (w 0x14b446d4a6f80fa 0x2f5e385825697ab 0x11c25ecc31f0761 0x16b2516c627145a))) (q (q (w 0xf3c32045ad857a 0x15925edc5af0ef6 0x52c3404bdd8302 0x142602c850897bf) (w 0x2742273c4e71689 0x12d412286f90fde 0x28a25a2c2b700b2 0xce433b4be189c2)) (q (w 0x278e16e89e297c7 0x95258dc2b51635 0x20611582e50102 0xc0a5f2c4b513a1) (w 0x10742fa4be78382 0xa7c12745f5842a 0x2fae329897297d3 0x93a5f6c4ab0c89))))) (q (q (q (q (w 0xfb42104bd397a6 0xfac2114bef8a22 0x1b5e36b86f097e3 0x2fce11b84410e55) (w 0x90a5fac1e10605 0x2fd209cc1390262 0x4842904bf583d2 0x2fe6118872a97ef)) (q (w 0x8a25fdc9510e3d 0x12d4511422983ea 0x110c270846e9447 0x2d1430e89da97fb) (w 0xd641c54bff896a 0x300e215860c9803 0x3016199852f0a91 0x52c49f861b123d))) (q (q (w 0xafc02a824a927f 0xa841168a8c980f 0x30060078c009813 0x302e1078149031d) (w 0x11b2176c71905d9 0xd7c38cc44309c2 0xacc0a6824a981b 0x303e32a862e8567)) (q (w 0x24fe19e8943127d 0x16c44a1c2b90c85 0x2c5c5f8838a9823 0x304e3ac8bf1801e) (w 0x26249fc059127d 0x8bc1234c1580fa 0x50c47b4c17828a 0x154a60dc1491833)))) (q (q (q (w 0x23f2594c16b1652 0x2c1c470818f0386 0x247439e8c188387 0x11c41fa846e8e7b) (w 0x1cf459481c2960f 0x1a920e1c52b1836 0xed61b28363076a 0x23d619f833911e9)) (q (w 0xd3260cc0d10631 0x12d455a4c1d87c6 0x190456283210972 0x4255ac9510e56) (w 0xc742224c1f8d1a 0x308606b806e888b 0x308e08b84b70a19 0x3096312891113d9))) (q (q (w 0x309e5f982350ced 0x30a621986650a51 0x30ae32d82250c2d 0x157a502c5af1409) (w 0x30be2b58c2d82ee 0x236a618c4330a3d 0x17845bb4c33887a 0x15a41ba855d08f2)) (q (w 0x3cc06680b6986b 0x29ea61bc49d0c76 0x36c0144a7b8892 0xc42f440db87ca) (w 0x1caa61cc20305fe 0x9ec00a4c3b8a7e 0x19f43dc4c3d84f2 0xb241658028987f)))))) (q (q (q (q (q (w 0xd2c00480708593 0x1874235407181b2 0xb2e2ca858a81b3 0xd2e0a589c10ee5) (w 0x91a235c2250c1d 0x118a4e0c5490c36 0x12d44e64c4180d6 0x17bc5d48544939b)) (q (w 0x29a2621c41d067a 0x2fec1824c45896a 0x237e2cb88de988f 0x27262cd89c90fa9) (w 0x1082624c5a51395 0x166c2a34c4b8eb2 0x188c4888548989b 0x263602c898c989f))) (q (q (w 0x1c92628c5950f29 0xfe42f7472580b2 0xae41814c5387da 0x315e153864298ab) (w 0x1fba4cec00f1339 0x19125d6c8e7175a 0x316e15d8c59897e 0x91262ec94911cd)) (q (w 0xc1262fc2b70456 0xf3428840c5818a 0x150c5054c6187a2 0x1d143e08195162e) (w 0x143c3c4878b0db6 0x3c08c8215083a 0x3196004806e98c7 0x319e140827500dd)))) (q (q (q (w 0x3142634c22b120d 0x1cac3b64c518a5a 0x30fe61f85d698d7 0x31b629881310a8d) (w 0xcf4637c4b51891 0x31ce115825698e3 0xc1418481e30431 0x2abe2d28aae98eb)) (q (w 0x2a22507c2dd141d 0x2a260a5877b1276 0xa9c62b8bfb0ea9 0x273629589cc97f7) (w 0x1e9a5c9c52b1725 0x36451447a797ae 0x31de156864297af 0x1df263cc2a70ea9))) (q (q (w 0x12d452b4c7b855a 0x31fe003806e98fb 0x2932640c4a50db9 0x8cc12b4c83856e) (w 0x18e031804a990b 0x6ca4d8c9b10069 0xc7c5d041b383f2 0x30be2f08c2e9743)) (q (w 0xb2a191c32307e1 0x186c61342cb8a5a 0x179401985e687e3 0x17062cf85c08bcb) (w 0x11ea2f3c5850fa9 0x80401a47d58122 0x240e4818906984f 0x25c63b9897116d1))))) (q (q (q (q (w 0x263e08c898f13b5 0x39c44884ab1151 0x22a6295854481cf 0x20cc5b4c2dd0275) (w 0x1fee41a88310ff6 0x1902643c14b1031 0x8cc4184c899776 0x5fc2af4c8b9066)) (q (w 0x266e19e899a991b 0x14640928ac70c25 0x323e0e682268a33 0x1832648c0971065) (w 0x32649c5930822 0x15dc30b408d811a 0x1b4438d8bce992b 0x1c6e34886950d3a))) (q (q (w 0x325e0b6816f029d 0x4a264cc37108f1 0x15c44974c9b81a2 0x32762b7855e925f) (w 0x327e202832d0771 0x328626884d50051 0x24a4bdc97b1269 0x329623d8ca3808a)) (q (w 0x10da653c4b513a9 0x32a6291852707ba 0x23c44fb861b04ad 0x75c1274cab9242) (w 0x31362968c4c995b 0xa2657c6331161 0x90a267c4cf0996 0x32c60a6891d0392)))) (q (q (q (w 0x93a5f3c1c517cd 0xea434f4287850e 0xb1416180288d3f 0x6c60d880348587) (w 0xb162af8af70ac5 0x256e3b9852b12b5 0x2b1a57bc215143d 0x24ec3bb4cb389aa)) (q (w 0x3dc28f4cb594e2 0x19844b240f78a52 0x1a60348028996f 0x32e621e84a113a5) (w 0x1826304860103b5 0x118a615c56b1855 0x5fc4d84cbb9942 0x1afc3fa417f8abe))) (q (q (w 0x18ac4b3809a9363 0xdc0424967801e 0x34e0698128997b 0x1a52553c215154d) (w 0x7541134cbf8da2 0xd2660c6150c1a 0x2cd22f0c5df0bc2 0x7d430941138226)) (q (w 0x330e1bc8564966b 0xc12662c1191175 0xde40064cc7856e 0x332e24f845e9993) (w 0x3336232878f00dd 0xa5a667c2ad1575 0x1f2c45c47138e26 0x1f2e4168811119a))))))))) (q (q (q (q (q (q (q (q (w 0x334653885951755 0x332a57ac0a915e9 0x8ec3444ccb8662 0x33564a488e899a7) (w 0xd0c1d083d5065d 0x1db43818bd68687 0xf6c1f0852897af 0x2e3e3328b8e99af)) (q (w 0x154a66cc6371161 0x2720b5c16b0ba2 0x336e087850d01da 0x337617382e911c1) (w 0x1b32476c8ed1551 0xd7c21d83890e92 0x16542968b9e99bf 0x338e25a887899c3))) (q (q (w 0x313a46fc4b511bd 0x25ac3ee4ce58a5a 0x22da673c6230fb2 0x22de462889911be) (w 0x231645d8a231139 0x229a45bc8b71195 0x2abc42d48c5918a 0x237e41788c11092)) (q (w 0x23043ee8ba91539 0x233c45d888b1192 0x339c46a4a2391aa 0xc3c3094a9d91a6) (w 0x52c414430f8626 0x2a3c2a485e71086 0x1f46558792955f 0x204c1af85e702da)))) (q (q (q (w 0x235445388c110b6 0x32ae445882f1192 0x18dc673c6331539 0xbf41348ce98662) (w 0x18ec019803105fe 0x33b604b8a9a99d7 0x154a677c39308f1 0xab454445538a66)) (q (w 0x265611689949513 0x21c2678c141189d 0x28244454cf3812e 0x11e2504c8a71182) (w 0x33c05b4b5596aa 0x25dc0fd813e819f 0x3ec24e4cf5806a 0x33d667a8cf78206))) (q (q (w 0x21fa67cc00b069d 0x1f4c46a4cfb98ae 0x18cc48487f11536 0xbcc54785490fa7) (w 0x33f61018a510282 0x2a3c0a08c4f11a5 0x3406332861299ff 0x340e01a8a5119fd)) (q (w 0x22744648ca71175 0x15e413a815e9a0b 0x80c67e82f91a06 0xa9c3dd4cfd806a) (w 0x21fc46782150b8a 0x235446088711192 0x18dc67e4d03905e 0x251467b8cf5004e))))) (q (q (q (q (w 0xe4c005833106a2 0x23ea1a8cceb19f2 0x1f740b687931242 0x230446488cf10b6) (w 0x234a67bc82f11aa 0x233267cc8c919ca 0x33f63e788c70b2a 0x33e21a8c63b06a1)) (q (w 0x3c4c84d078282 0x3134684c41d1323 0x22ec4178813119e 0x342e464888b11aa) (w 0x159c2b7815f00d6 0xdf427884631a0e 0x50424e863314a2 0x940138cf5016e))) (q (q (w 0x2c0038331069a 0x2a2c101802f06a2 0xe4c52840b799d6 0x32aa05bc203016e) (w 0xbcc0a9809308fa 0x31dc43f884904f6 0x166c48487f118ae 0x2a6c46488d5189a)) (q (w 0x504319802f000e 0xcc41bf8cf519fe 0x2dc6758a8b0016 0x232461288ce82bf) (w 0x5041988cf886a3 0x29460ff81fb027e 0x18cc68182f319ed 0x57c52885790ae6)))) (q (q (q (w 0x2de31b8331016e 0x3ec24e86371515 0x2dc01a415f8206 0x2de31d8ceb02be) (w 0x29461c98329069d 0x33ae1cc83db06a5 0xd3c1a980090ef1 0x33d63ee88d48ef3)) (q (w 0x33e631987d38fa6 0x15dc6764cff8662 0x339e1988ce69a0f 0x23043f689cd1175) (w 0x343644e888b11aa 0x33ac2b986130cbe 0x7fc101856503ea 0x343e673863314a2))) (q (q (w 0x27ae46389eb1199 0x3446198827f19ed 0x3442689c3110a51 0x339c6878cff05e6) (w 0x80c52886330aca 0x10ec45b4ce783fe 0x226644c88d1114a 0x33a452c43b1299)) (q (w 0xc4c6894047808e 0x23244f688ce819f 0x22de1a888d28627 0x31c24f6c3311539) (w 0x235446788bb0a5a 0x33fe44e88c91116 0xbf4687c26913d9 0x251424e810305fe)))))) (q (q (q (q (q (w 0x97c6834d1199ce 0xd420785fb0a3e 0x219a2fdc2fd05fe 0x25c3e7886118fa) (w 0x33c12f88d51132 0xbfc2fd85e50ae2 0x126c23c80fb05fa 0x15cc2b685e48bf7)) (q (w 0x1de401a840f0bf6 0xcc468880fb0936 0x339c6758a51128a 0x24844cc440f8c66) (w 0x229c460888b0f26 0x126e46488cf19ea 0x2f722fdc16d11f5 0x56c0ed48998ade))) (q (q (w 0x103e31d840e82b7 0x23ee1cc83db0869 0x118a4a2c32906f9 0x2a2c4ccc49d008e) (w 0x29462078033005e 0x20ba0afc03102bd 0x21fc42487ed0696 0xe4c4a24bdd9536)) (q (w 0x1f4e19887d298fb 0x1140064ce79a1e 0xd14688c47d1a0f 0x23ec18743938726) (w 0x339c17f80330406 0x1592187c7d302be 0xa046554d1398fa 0xe6468989ed0aea)))) (q (q (q (w 0x7d4528861309e2 0xbfc019820303fe 0xcc4187866519ce 0x33d2187c7d302be) (w 0x204c467882f1a12 0x20ca673c8bb1116 0x15bc5114c87990e 0x194664847c9a13)) (q (w 0x344e62084631946 0x212245bc331116d 0x18c4178d0b0296 0x159468984771992) (w 0x288c23180470ade 0x14040ff8c390662 0x118c1c982ff0066 0xbfc0198501116e))) (q (q (w 0x15fa031c15f1a1e 0x159413f80cf0732 0x18c2788c7d116e 0x30e401981ff14a2) (w 0x1f4c1878d0f05fe 0x18cc207815f016e 0x8b451b40638c76 0x33e3e58888816f)) (q (w 0x10ec29985c50f49 0x233c45388c106be 0x21220afc8c91116 0x235446488cf199e) (w 0x8b445242ff90e2 0x212446088a710b6 0x232444e88cf105e 0x8b4487430f90e2))))) (q (q (q (q (w 0xe4e43888490c4a 0x233a031c63700c5 0x19044f5440f91be 0x272a3d2c96b12a2) (w 0x1f2e46a8cfd151e 0xcc454e85730ada 0x18c1f08353093e 0x312446543538c66)) (q (w 0x33f43d247d391a2 0x2a3a3d2c7d3128e 0x184c3d287d38aca 0x7fc10182f30cd2) (w 0x33c430448a583ea 0x1e945c488d3061a 0x80c45282f90fa6 0x340a0fdc1fb03fe))) (q (q (w 0x9d4679430d85e6 0x15b418682f90c13 0xd340fd85730af2 0x133c266849f0662) (w 0xcc47d83e116ae 0x7ee03183530986 0x15fa186c62d0c25 0xc3617c830d04da)) (q (w 0xc343e586611711 0x7ec1a28565153a 0x80c0ff81f511f6 0x130c24f83310066) (w 0x2d5c1a984cd099e 0x27b20fac06307c2 0x7ee0318353099a 0x21ba0ffcbdd11a9)))) (q (q (q (w 0xc3604b886b1392 0x56a3d2c2f904ca 0x1e9411182750616 0x56e0db85750ace) (w 0x96413685650afd 0xbf417c80310bd2 0x9a461c889885fb 0x2c0ad82fd0f96)) (q (w 0x130c24f8331069a 0x2d5c1a984cd099e 0x7ec0fa806307c2 0x9d413282f882b7) (w 0x56c2bc856d061a 0x130c24f833103f6 0x18e0318353099a 0x20d20adc2031669))) (q (q (w 0x320fac2ad054e 0x3fc07d81fb8096 0x18e31b806281ff 0x204a101c4c90051) (w 0x2274424887f131e 0x299446a42fd9176 0x15cc1a6430b919e 0x18e31d8062861b)) (q (w 0x2a621a9c7fb107d 0x26e23d2c64513aa 0x52c42347cb8986 0x148407989988fa7) (w 0x14b42a447fb893a 0x22de1cc851e914b 0x235467a88dd13a9 0x2a4464548cb9192))))))) (q (q (q (q (q (q (w 0x237e156829a91a3 0x2a2a47dc1211851 0x54409f490f880e 0xc2e5b3830a931f) (w 0x21d2459c4b51165 0x53a4dcc85105ba 0x1c1438849c9997e 0x27ae02c894a9397)) (q (w 0x217206bc0d71831 0x79c0d349ed856e 0x2ba0f3c29b052e 0x2cc444e4a3781d2) (w 0x299607c849c94a3 0x235443f87cf18ad 0x4045324a9190e2 0x219c25a886094cb))) (q (q (w 0x242c5044a9990de 0x2cd659788709663 0x148a024c0490019 0x13c46774bdd9936) (w 0x30e62cb85f09833 0xdfa499c933162d 0x2cc4362437f8812 0x2944119816d0a66)) (q (w 0x2324460882f10b6 0x27b44194b3190e2 0x274442e4c7d83ea 0x20ce32281f51066) (w 0x22fa645c16d152d 0x3022459c8931166 0x2d9436e4cbf8b4a 0x16945fd4b659916)))) (q (q (q (w 0x33262d28a8897f7 0x20bc43f874f10b5 0x1d3e43888c1119e 0x10dc01884011331) (w 0x147c1fe8a8a999f 0x13c43fd43fd893a 0x57e0af889c8ff7 0x31ba677c63719ed)) (q (w 0x233c44e88bb0a56 0x33e2637c8d51182 0x18dc6814cf98c6e 0x15b42bc85731a17) (w 0x33ba687cce9069e 0x15cc1988d0f04d2 0x33a41a7856d0af2 0x33a42bc8d0a869f))) (q (q (w 0x21fa677cce904ea 0x32fe4178849197e 0x233c4178cc91091 0x33bc685c87111aa) (w 0x33be67483310af2 0xf6c3fd86370935 0xcc467783d7069a 0x32aa677c34f0f96)) (q (w 0x18dc05080f704d2 0x941ed85290ff6 0x15d4186865f07ae 0x1f2c1988cef0ae6) (w 0xc36674834f16fa 0x1f423e5c27519f1 0x1f2c68547fb8f2e 0xc342b3856f0f97))))) (q (q (q (q (w 0x2352186cce90662 0x15e4132874f8e9e 0x15e41868cf319d2 0x9d46744cab99d2) (w 0x33a42bc8cf31956 0x18dc5114cab861a 0x288e18683311956 0x9d4655c33119f1)) (q (w 0x33a4511857519e6 0x31046734a23861a 0x159c2b783310c6e 0x342c2b6834d07c2) (w 0xc3451185670ade 0x18cc6748331069e 0xd3e50885e6861b 0xc32508c4b51129))) (q (q (w 0xadc55d430d8c76 0x1f4e3e9882c9447 0x20bc42d822b1299 0x6b409f494d919e) (w 0x188c49c8a0a99df 0x23241a788d49a1f 0x10042068612869f 0x345e21d89d69a2b)) (q (w 0x23541a782a710fd 0x35c633434f90e2 0x118c294860b19f2 0x14a206bc65f0662) (w 0x35e32f80d719d6 0x34463380a10251 0x2cc2305c00908c6 0x35c3058cf904d2)))) (q (q (q (w 0x15d42b980090662 0x18ec2b384f109ea 0xc3431b806319d2 0x18262ba860881af) (w 0x18242b38331069d 0x33a431b80d70c76 0x2a3c2a240d78c66 0xcc444c8cf68c13)) (q (w 0x22d2633c3290016 0x13d401a4a119422 0x10342f44cf789e6 0x15fc13488989a33) (w 0xd1467c8d091a32 0x33dc194800b0662 0x319c1328cf29a37 0x319c2bc8cfe98cf))) (q (q (w 0x319e67b8d191a36 0x33e2305c60b0a51 0xbc198860b0cc6 0xcc1a28347086e) (w 0x344c685460b98ce 0x344c0448ce69a27 0x339e23e802f0afe 0x344e141826d0125)) (q (w 0x339a68cc27f0cd5 0x182c280847d1a26 0x2c0048331068a 0x319c01780330652) (w 0x1f2c2b7815e8a03 0x15e43e5415f8662 0x137c19884f102be 0x15b4637415f8a02)))))) (q (q (q (q (q (w 0x14040af860b99fe 0xc3431b8ce90662 0x118a06bc63b01ae 0x33e41408275157e) (w 0x57e195849d0662 0x60c240825d1661 0x57c3bc802f14ca 0xca42b985750ace)) (q (w 0xcac005863b093a 0x60e667852082bf 0x17a444c826919f1 0x15fc4cc8031005e) (w 0xd141a381831a12 0x2461b83290662 0x57c195800b0c76 0x30dc67585208307))) (q (q (w 0x35c0af81830c16 0xcac67486370c66 0x18c198830d0012 0x35e46e8c4c80c7) (w 0x57e3ec896b0625 0x20420c1c00f0325 0x2cec422419398c6 0xc3641588cd10da)) (q (w 0x21c42fd890d1915 0x20bc464887f10b6 0xa9c438432b9182 0x12062998554868f) (w 0x232a1a3c34710fd 0xcc431b8063093e 0x1bb410d40638c66 0x130c22f45018d3a)))) (q (q (q (w 0x148c26282028bd3 0x182e2618c408407 0xe2c1c683c90845 0x1f2e072809c8ef3) (w 0x21b6156822d0529 0x1de2076c0ed0f95 0x15423bcc67d0eba 0xa9c55347cb8a6a)) (q (w 0x26660a58c4c91bb 0xd02532c4c31861 0x3340944aa78e6e 0x16bc2a240cd81e6) (w 0x291403140f3867e 0xafc62c4a458662 0x83e1078c549677 0x254415d80c50c89))) (q (q (w 0x3163f186870fb2 0x80e01481250405 0x27d261bc3d10a89 0x150c22d89a5018e) (w 0xf24454445b8286 0x25ac08c8c610a22 0x31563f0878d0fb2 0x154262cc1430329)) (q (w 0x90422c43eb87d6 0x319e120894a98c3 0x25ac37b8b110e55 0xb0c17783189623) (w 0x16ec168865085df 0x87c2ee851885a3 0x31be11686888a33 0x2932081c1031631))))) (q (q (q (q (w 0x234a49dc5491276 0x173c1d8496192c2 0x2c660d2858d0b1e 0x315c667c6370fd9) (w 0x235443f863b10e2 0x2322673c9610fde 0x18cc6734ce98c6e 0x8ec11c866e99d7)) (q (w 0x33e619c844f0e56 0x216a684c2e111c1 0x97c3e14d13982a 0x242c522839f06aa) (w 0x18a43ec87df12d6 0x10cc2938127002a 0x230429588d30b02 0x33ac1388ceb0cca))) (q (q (w 0x2a54669866e9a37 0xfdc21d836699a7 0x8e429b897f1796 0x313c19c8cd302ce) (w 0x1604417838108b6 0x1f7c485893d0fae 0xabc34887390c82 0x2304295896b01e6)) (q (w 0x188c3ec895116be 0x116e45d889d11a6 0x25443228d1d84e2 0x234c68d86230fb2) (w 0x18ec43888d519d6 0x2cdc4244d1b893e 0x2354469849f1a36 0xed259bc63b10e2)))) (q (q (q (w 0x1d3467c866f0bce 0x25ac07984bf0d22 0x14ac39582390476 0x346e6698690876b) (w 0x347e3328c310b01 0x222c19e863719e9 0x234c4d6889d0aee 0x2cde6758b371a3e)) (q (w 0x29843228d1d1091 0x12d431187d912a2 0x234c44e8b371176 0x18ec43888d519d6) (w 0x33d60a38244966f 0x1f644b586f7148a 0x130c460852b0c52 0x9c4424822d055a))) (q (q (w 0x234c3328a650b02 0x18ec43888d519d6 0xa4c3954a65966e 0x2e841a0858f0642) (w 0x190425c86950e6a 0x1fb44648a9d1596 0x25445af87ab11a6 0x12cc31b88bb11aa)) (q (w 0xa4e31187d912d6 0x234c2c0882f0702 0x21c446a88c10a56 0x299459b844d0c76) (w 0x29941388cea94cb 0x21246678c7694cb 0x188c3ec895114ca 0x234c46a863b10e2)))))))) (q (q (q (q (q (q (q (w 0xfbc1f54a658c66 0x2cde47e87590842 0x3cc25a8c230a16 0x333e26f852b113a) (w 0x12e425d8b370a1d 0x118259bc7db0232 0x1f0a230c9d1093e 0x17746804ceb9216)) (q (w 0x347610f85930fda 0x120c44e8a510769 0x17a445388711182 0x235c4094d1f89e2) (w 0x347c45d8ccf166e 0x267c42485b1148a 0x1914321896b1216 0x1f7c3eb87e11256))) (q (q (w 0xa9c3c487ef0fb2 0x17b443f89610c4a 0x137c460852b11a6 0x16041c0882f14ca) (w 0x24ae31d887111aa 0xce432382b10e79 0x3cc454823b076a 0x1cac485899f0966)) (q (w 0x1f5c3f0896b12a2 0x18a429587d90fbe 0x2304241889d14a2 0x29142f443b5914e) (w 0xed431487d912d6 0x13d421980351a3a 0x230429584f109e6 0x188c22d8954876b)))) (q (q (q (w 0x21c4469889d096a 0x1134149445b9176 0x21c449583b508b6 0x160441783810c76) (w 0x2994460852b11a6 0x23bc68b429391aa 0x25ac522845e876b 0x130c460852b0fb2)) (q (w 0x229c1da889d0c52 0x137c46988c109e2 0xa4c2bb888b14ca 0x116e1388848876b) (w 0x514371874d1631 0x6fc3ca833315aa 0x18e43f688c9153a 0x13ec27e803503ba))) (q (q (w 0x25444b184df0906 0x1f644b58a050f56 0x14ac46988bb0c46 0x23be146888b11aa) (w 0x5bc495c26710b5 0x111c0df8ad50cde 0x229c50489d70cda 0x137c138884911de)) (q (w 0x267c3ef890b12c6 0x188c3ec89510fae 0x14ac46a888b1176 0x21b2477c8d31182) (w 0x2c9401d81e7146e 0xab44928245028a 0x13f401a81dd045a 0xee424848309f6))))) (q (q (q (q (w 0xf4337813711bd 0x2824550866d088e 0x1b04371803b114e 0x6fc4f7872b15aa) (w 0x9c442482ad045a 0x339c477887114fe 0x1bdc387890b133e 0x1f7c3eb896312a2)) (q (w 0xed445d86230fb2 0x235414985771116 0x230429588d30906 0xee3198a6509be) (w 0xf6262842d0a3d 0x117c036839901ed 0x776261860b16fa 0x2a6a149cc190bd1))) (q (q (w 0x25442d2887f18ae 0xe6601d88d5119e 0x12fc1608cf90d21 0x25443218641038a) (w 0xa4c44e80f3076b 0x169411e83990602 0x25ac4af852b0616 0x15ec46a88c1119e)) (q (w 0x2f2426042938076 0x190415f823f079e 0x21240a689510c86 0x169424182930733) (w 0x233c4af830b0a0a 0x1f644b588d50076 0x53a149c8c10a56 0xae434a81350da2)))) (q (q (q (w 0x25443218c5b0e56 0x77444e8a5101e6 0x15f40c3887f0cce 0x257c29585a50af6) (w 0xec46787d912d6 0x8f414988d51182 0xf3c1da84c083bb 0x190c32081c50196)) (q (w 0x8f40ee830112a2 0x14142d2852b0906 0x1f644b5895f0616 0x2354460803b119e) (w 0x25ac185895f0732 0x230429584830fb2 0xec46788d50b4a 0x77646986230a0a))) (q (q (w 0x291446b89fd1139 0x2304295896b12a2 0x233c46989470b4a 0x77445d88d50076) (w 0x13bc0088cda8527 0x1a5462986a70d1e 0x316c07987db0d22 0x1e121ccc5a5096a)) (q (w 0x192462a80110576 0x117c026849f013e 0x11a41cc889d08ca 0x1f0429583810906) (w 0x1f843c686bd0fbe 0x254408c85a51286 0xe6631187d912d6 0x13a438d826110b5)))))) (q (q (q (q (q (w 0x316c07983650fb6 0x14ac0c3843b096a 0x23c43ef890b0f82 0x16944a187d7133e) (w 0x188c3ec896b12a2 0x9840268d1286cb 0x22744ef849f08ce 0x29141cc88a706ca)) (q (w 0x1f643f0896b0d7a 0xa4c40981190c46 0x234c2bd857d030e 0x233c46a88c10a56) (w 0xa4e0ee88bb0076 0x21fc1498c5d1091 0x233c46a85a511a6 0x8fc55a42938076))) (q (q (w 0x257c0a689510c86 0xe043ec896b0616 0xa4c13888490b4a 0x77445d857d0af6) (w 0x233c46a88c10a56 0xee46986230076 0x2c6a0eec29f0ca1 0x18cc01d42938c3a)) (q (w 0x21c415083928077 0xd9602988f48617 0x173455481e10be1 0x21c21c9c90b0f82) (w 0xa7c1638245045a 0x7d60fa8642858f 0x21e21ccc1250a49 0x166c62b8875194e)))) (q (q (q (w 0xed63d28a991422 0x2a3225fca11118d 0x27da262c233055a 0x30da277cc8b121a) (w 0x37c37244fb879e 0x37e181830503be 0x20320efc2dd13e5 0x1eea27ec8b50232)) (q (w 0x1c4a292c20d0b9a 0x8cc1538c5705ba 0xd9602d83648af7 0x2cc2305c07d04ad) (w 0x15d42b9826908d2 0x2afc1fe46498076 0xa04231827508be 0xec32483fd8986))) (q (q (w 0x199e00480928c93 0x207c41c859b0989 0x1a9e430889510a2 0x1b063c989210f85) (w 0x1b04445833d155d 0x11e41aa88d50d4e 0x15d42b988a704ea 0x9a4324803b07fa)) (q (w 0x2a2442046498076 0x22fc2cd8275067a 0x209c45e8893110a 0x15cc1fe864910d2) (w 0x179a1fec03b0aea 0xcf41a745e78d82 0xff42b9888b113a 0x180c031434f8076))))) (q (q (q (q (w 0xd3c261851f08be 0xec2b98d0c869f 0x21fc277885a87fb 0x216a301c27504ca) (w 0x7fc4248269098a 0xd5430187ed105e 0x21c44178a8f08f2 0x111c5af873c83ff)) (q (w 0xccc362896b12a2 0x8cc3d0890b0676 0x20bc42d87c30bce 0x222c679826506be) (w 0x7fc45388bb10e2 0x15d42b988c90fda 0x23541a7803b151e 0x284c40941ff9182))) (q (q (w 0x1fbc42486b911ae 0x22ec43f89d51812 0x222c43888c90fda 0x119424f804d105e) (w 0x15d42b983fd08be 0x18c01d865f0cc2 0x230446a81ff0c02 0xd3e3808c8a83ff)) (q (w 0x216a0ffc63703fd 0x9d468143fd84ca 0x179e0ff86370076 0x2274445833d0935) (w 0x7440e9824e8937 0x227419e888a8c03 0x19262e288c88c07 0x179e01d82790bcd)))) (q (q (q (w 0x169426246a799e6 0x52c02c8922898b 0x20ac42c880f108a 0x32fc43846c1912e) (w 0xea368c8cf11aa 0x7fc2f386d104d2 0x1c4e3c188488dcb 0x18dc187471b905e)) (q (w 0xc3e37285e703fe 0x321c42187771051 0x1eac48e89170fa6 0x15443d0896b0dee) (w 0x814360819d0c92 0xc445478cfd0bca 0xd410e83550c6e 0x61401e820306e2))) (q (q (w 0x4840938093000e 0x198c23c83970a4e 0x15fc4b785e70da2 0x1a9c01d830f03fe) (w 0x1c6c438403d8dca 0x7fc31b849a830b 0x80e01d803d0af2 0x192444e899b1115)) (q (w 0x18dc1aa8cfd119e 0x15e40ff820308f2 0x222a01ec03b007a 0x233c32488a71302) (w 0x212463b87ef0f46 0x7fc438863719fa 0x16f2101c8d50bce 0x33cc2f480630c6e))))))) (q (q (q (q (q (q (w 0x7fc101830f8af2 0x80e01d803d0bce 0x119402282831999 0x15fc31b85bd00c6) (w 0x80c23d85e703fe 0x7fc187803b007a 0x230401d803d0bce 0x7fe2ca8a26807b)) (q (w 0x21a2101cb8308a9 0x1424409430f812e 0xc46424888b105e 0x185a01ec6330079) (w 0x204a1cbc3e507ba 0x8b45a243e5968a 0x15142e18c928937 0x242419e898119be))) (q (q (w 0x142621d852b0d8a 0x179601e86610c5d 0xf9643f83e51091 0x1c144ff45e7913a) (w 0x216c5b2882e8d4f 0x21c4360c4b510fe 0x1b161328279113a 0x2ffc372c2831025)) (q (w 0x1d8c43f884919e6 0x227425a88330fde 0x22ec46a85e50d8a 0x9fc67945e59182) (w 0x1b0444e46c584ea 0x179a360c26504f2 0x1b44136828311a2 0x1b1445d88710d82)))) (q (q (q (w 0x17962f288c111aa 0x4ea274c4e911c1 0x2da22f3c8751372 0x1422360c7f50d0e) (w 0x150c1244509967e 0x1fa437a895d18ee 0x8b421d86890ebe 0x2082124c059055a)) (q (w 0xf431745439476 0x233a38dc5e50cbe 0x1fbc0fa873d8b4a 0x1e1621d88d10d96) (w 0x1c6c3c282790e9d 0x1e16453852b113a 0x1b4613682650da1 0x28023c2c71b0f0a))) (q (q (w 0x1e1446047a38466 0x1ddc41547859536 0x212430f81850dfe 0x9d413f88d114a2) (w 0x9a429587850e36 0x61654d88c10f0a 0x315c11986a70fdd 0x233c2d2885b10fe)) (q (w 0x11ec039871b0da2 0x253c54d88c1030a 0x142201ec5e5007a 0x23520c2c43b0a56) (w 0x1c043d1403d807a 0x21d442888050276 0x14264dc8891111a 0x240a2f2cad90a21))))) (q (q (q (q (w 0x260c4ee461f80b2 0x1a9e459880b14c2 0x204a223c4471405 0x235443888bb0936) (w 0x126e44e887f1092 0x216c417834f0275 0x21fc45d8813166a 0x91463786f4869f)) (q (w 0x185c56784348da3 0x1e162ca8c428e37 0x204c424888f10fd 0x8cc5da87a28f77) (w 0x204c43f8a5110b6 0xf23e9c8a710e2 0x5c42a9403d8c66 0x44428645d18ba2))) (q (q (w 0x12d45dd8a608223 0x76406d480b845a 0x1c622e807081b7 0xb421e2c3c517b1) (w 0x8b446f42d18cb6 0x209e11589fe901f 0x5aa415c22d18f5 0x146c28c416b8a66)) (q (w 0x146e115861e8a33 0x187e2d4814d1239 0x115a41cc05b08ad 0x261a02dc05b096e) (w 0xf44694841885e 0x216618b8616908b 0x216a442c5c50f09 0x202a447c8131452)))) (q (q (q (w 0x18cc46a88bb0876 0x202e4538871113a 0xf7e30a83df0c1d 0x22fc18782830d4d) (w 0x228c4498869047a 0xc3e40586330a56 0x197c2b984331355 0x164c445873d0d4f)) (q (w 0x1fa468b81f5006a 0x235436686890dd2 0x202e21d822d047a 0x229a434c9cf1025) (w 0x30a2405c89d1016 0x222c331843310b2 0x298463b849f0b26 0x10ec0c286890fd2))) (q (q (w 0x20820c2c663045a 0x1a9c13f8593151a 0x220413f85428d4f 0x8b40c280350d4e) (w 0xd7c4014185855a 0x8b421d89750492 0x208451d88808493 0x6142ba85730492)) (q (w 0x227414082ad045a 0x1cf463b41859016 0x8b452886890fd2 0x13d427984df030a) (w 0x18cc422830f11aa 0x6165b388c110e2 0x92662b8ce30c81 0x1e8a187c23310b5)))))) (q (q (q (q (q (w 0x21222a1ca290e12 0x9ec3e946a784ea 0x2304424852b04ca 0x202e5d58a468fa7) (w 0x1b2a410c1150a19 0x1fc63948458456 0x1f2e1b187ca90b3 0x2206171820d060d)) (q (w 0x289a448cbe511a9 0x1f3c32485fb0f3e 0x233c464885b105e 0x1e7e460887f11aa) (w 0x115411b823517c5 0x1912449c7630d96 0x22144644897930a 0x230445d88cf1116))) (q (q (w 0x8ac1f24885951e 0x22743dd88ba87cb 0x10e23ddc871166a 0x228e1d283a307b6) (w 0x12fa1f2c3e51091 0x12fe32286430b36 0x185c30681f7044d 0x126c1418cf29167)) (q (w 0x99424dc63b0c66 0x237e13c849a917f 0x23541a7c34f10e1 0x22fc46f827b1182) (w 0x1b1431d849b0c66 0x8ac44b449b8c76 0x225e11589ce8d8b 0x22fe464894d1091)))) (q (q (q (w 0x1f4a10ec21d05dd 0x188431d81850d4e 0x13c431d803c830b 0x158a01ec49b030a) (w 0x15720c2c55f0816 0x1572177c407080a 0x204a202c563184e 0x222c424882f127e)) (q (w 0x24642af440b913a 0x20ba24dc40512ee 0xb62310c87f15fe 0x289c41742d9804a) (w 0x31a440947d3919e 0x237e453884910b6 0x7f60fc81fd0abd 0x23be0fb81f30abd))) (q (q (w 0x1026204840d0ab9 0x2a1a481c9bf0069 0x14b43c2490d8d16 0x22240c988b88f0b) (w 0x30b20c9c87d105a 0x1e9c4fb49198bc6 0x1e9e1af816d00fa 0x1e9c1af861913d1)) (q (w 0x24fe2bc862e9247 0x1e9a4a1c2b70485 0x1c0409d494d8466 0x250c1a9413b920e) (w 0x1fbc3fa86f90d0e 0x1fac381435391a2 0x2f5c23947eb854e 0x250e3f789510ede))))) (q (q (q (q (w 0x4ac06880d508c5 0x25563cb895e8257 0x211a4aec2b70d89 0x21f4416886f12e2) (w 0x25c62968bde90df 0x1dca4bac1770ac1 0x16545d7497796f6 0x10742e285ee9303)) (q (w 0x261e30e8296930b 0x117a14dca370535 0xcba4cdc33114ce 0xf24285432f86de) (w 0x43c56c49ab879e 0x26fe08c8c149373 0x25d206dc0db1959 0x2ea450549758ae2))) (q (q (w 0x166e2cd8c5c93af 0x142643085091135 0x277634e82b90d21 0x2182083c29f020d) (w 0x15bc48c49f398ae 0x6960d2858e93fb 0x2c1a4ffc5c71301 0x280634e866f00fe)) (q (w 0x1baa501c2110be1 0x5c455446eb8b92 0x84c2cc85f09413 0x1b4e39786d29423) (w 0x19dc500807f1735 0x60203fc6950d22 0x17345044181827a 0x1b0636086dc8e5f)))) (q (q (q (w 0x77a500c6e908e1 0x19ba0efc6250466 0xfa42c54a09846e 0x6961e281a487d3) (w 0x38607180e104a9 0x85a071c44317c1 0x7840e081730dae 0x12943b543c58262)) (q (w 0x235457184430daf 0x11a431a863b15ae 0x1b5a509c87f0a0a 0x141423488b115c6) (w 0x22044f385e48daf 0x1a1c3c388cf1636 0x24f432984e50dfe 0x235417e89410ed2))) (q (q (w 0x4645a284a115f2 0x21fc409889d0a0a 0x1eea17ec8490456 0x23c4413807312de) (w 0x21c415089cf0dea 0x21fc409889d0c76 0x1796424885b0456 0x227421e82fd0c5d)) (q (w 0xadc25586c485fb 0xbf445d8c0f11aa 0x16413f887f1162 0x9b442d82831026) (w 0xbf613c8849113a 0xa8428d85e5114d 0x2274141881310e2 0x21fc13c884910b6)))))))))) (q (q (q (q (w 0x9fc17e863b166a 0x10f445842fd84da 0x1a5453d84c08a37 0x13ec11f82bf0e56) (w 0x254429689d513de 0x25ac62681450b82 0x82416f8a1e8bcb 0xd0e1b783428413)) (q (w 0xe861b984250741 0x109621e843b113d 0x1caa21dc4b511a9 0xad434846c58a76) (w 0x8ac61942b58cde 0x22e4250889a8ed3 0x2722073c0e7115e 0x17c463681c10312))) (q (q (w 0xc741b347bb923a 0x208625388209103 0x29c44af8ae511a9 0x9b45d8489b8296) (w 0x225c02c885b0496 0x257a44fc6f9113a 0x25062b688c10296 0x25be0a585a51749)) (q (w 0xa845a986e50c41 0xa9414b49cf90fe 0x9d4132887f166a 0x50c60d884915ea) (w 0x18bc2ba882f0296 0x167c2ca88cf0ca6 0x25ac2a485450b3a 0x112c30e86190e1e)))) (q (q (w 0x232431a88710892 0x150c42d4a1f8c62 0x28ee60688b0946f 0x2354522c63510e1) (w 0x21a2530c2b70542 0x1be43b18813131a 0x52c5d1891e931b 0x1e5c4c68283105e)) (q (w 0xe04301889d0df2 0x18c446a498d94c2 0x102a532c5a514c3 0x20bc140814b135e) (w 0x1e5c4c6887f04fe 0x26361c0889d047a 0x4d7c57505f9 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(16,224855228514332),(17,138554371817629),(22,222656339492894),(29,136355080093915),(30,136904634491092),(33,126033542186047456325828627),(35,102265185853589),(36,106663500800151),(45,12544222866021097578525),(49,129758010237125),(52,959378882359926933),(56,995405482033348757),(63,3813849393540736320832597240708246112265551900),(64,11437373174605322559519),(70,968380583385489559),(75,123157383282747),(89,8191345281055142961309),(91,11584848046354197815322),(95,59152836550375828698353982977071194140),(98,1697925783357997085),(102,105563922063512),(103,6653254344321361949748314594312262),(105,864795043109781656),(107,209465354575908),(108,11437373184502000967718),(109,1067474619869798548),(111,3568263526443607643281464705391200399272402962),(112,1396146124410331167),(113,12618009845614806229017),(115,1135030266031145053),(118,1261060124546637832),(119,28714792440736857998065692),(120,126940679326662691903455254),(121,1603350193397997645),(123,77379554481075716596400280),(127,873803341943267476),(129,9445737374571684036767),(131,9445602264932789231649),(136,12986944728738600329247),(137,10330559522981749661704),(141,23576414872910430543773720),(149,1008923427405570206),(156,1387141674136035363),(157,2535541387120615099370119813808153),(163,120960574849045),(173,9445818463005819003055),(175,207274049880132),(177,15385543878074022903844),(181,1612347497383321641),(191,8781695141206379913374),(192,819750801170038951),(193,42540184180869501483526750468869267481),(194,127558852665510),(201,5111721877711196084341933939236958),(210,33070154573203964195338958588485237834499903291426),(216,1058459173606678686),(217,102266125508775),(223,208915598319661),(225,487343506080444590341741575926080321323026),(229,15680214383551335211049),(238,1153060608667254845),(239,544971292999606294),(243,6369414459848786694579663816376346),(246,1396176911071592495),(247,126941269622481847776002086),(248,131954281685163),(250,14020390286112150356027),(253,873787398487720084),(254,127558852403371),(255,13577312605488443564073),(257,3615976216347537866802),(260,96717644530287048156061721),(263,11806479192865823367209),(270,77378779596215884843425952),(276,1080969476504428716),(292,114856217869494648656535611),(323,614082641869839596455638401188),(329,11363577201007505350685),(333,52177918696914427649436388845980712978),(340,7858857964834807758884),(345,1387144422915153940),(346,188186835645752921465572048914),(352,22971952030670855738851356),(353,112163139592379),(354,8560329699376322068646),(355,11364333866226364620820),(356,112162871140533),(357,1630365194897940554),(360,1139543211641413805),(361,139101912703165),(364,1135019818925662388),(374,2877975834164675854366),(375,127558852665547),(379,1076469725167837367),(380,105565935583414),(381,14429970591),(382,136904768651433),(383,14020660535082456924340),(389,6862999509877695881236),(390,76171181910645516603883612),(391,12214296627),(392,60452932565286300966101042),(393,195729177788484),(401,3763473600595984924690),(403,128451984265228652957433923),(405,70730646814523108365762673),(407,1040442578087477443),(410,56494157425063861239738686805641494546),(417,8560329694428586860680),(419,105565599539261),(421,3984938108422833217577),(423,554655172902200408276506484839),(424,131957099798596),(425,63309027034433033272842455582503346212),(430,13208364209366475857993),(434,382843905034723349),(447,1035950523265114306),(455,14314907612571175788578),(457,1914091971288031279),(459,9445818460807668277424),(460,77379554490089513994952861),(464,70126220865768382243831944),(474,940910600817609879935061016701),(477,1053954476615459010),(481,15385543878074022903849),(482,3763424048353619796005),(489,129661279064764051601571908),(491,13624737989),(495,633898146676441619514552549552),(498,58035080853984605171785783),(500,109411845445267746617696335),(501,13208364209366475874383),(504,15386372533259505950771),(509,125732343947000001010942022),(510,16711589942),(514,1044962120969011358),(516,127558852796623),(517,7822320306145646018642),(519,72544035498905756379357242),(530,119861129420883),(541,138544975421525),(546,1540282755446251587),(547,213860850753570),(557,12953395252),(560,114855812059152071080288309),(565,77380144857966264442167465),(569,12617996332615760011289),(576,1612347497383510054),(585,12765570287955625025562),(589,1044962120968954014),(596,1531273906789957709),(601,1603350193733214249),(607,114857251076368393546211388),(608,29017651170518961221894172),(610,37783101291021020971835433),(615,121510733455532),(619,139103322218668),(620,139103053717676),(627,12986944724889437282336),(628,14462684255184784834606),(631,31133455732202860324511785),(637,195719647174733),(638,8634085116382598930465),(640,33852800929542432855785502),(644,5111721881943174430861171079970900),(652,72846451614928575923609761),(653,14630428755),(658,4612194981814492168239),(667,1612349146650714147),(670,15385075500416389234738),(673,28412966863743518599733273),(681,1612349146919657510),(701,4612172442925231693850),(707,16711688246),(717,563016481055973429),(726,1711436585461260333),(734,138554573168874),(735,145690525548574),(736,195720250826797),(744,1612347497383387183),(752,132507192058014),(754,15385147566257502584885),(755,6490896017780346056247993675767833),(756,123709756711108),(762,111225344864155832655814697),(765,13208377722364716572713),(768,99517682000020),(769,14228717637),(772,1603410125640269892),(773,11437373169107428753433),(783,1603343596663513133),(784,11806780990669128712252),(804,128650444660839),(819,878301993499820183),(822,1540282755446284355),(823,213859441066002),(824,3984938119419493122068),(825,216058464321554),(826,26374594578),(827,218257487577106),(828,220456510832658),(829,220457182003228),(830,224855362748446),(831,4612194985665668808784),(832,563012082405703716),(833,3481897),(834,13023910282176974364720),(835,3547457),(836,227055728476210),(837,3121521),(839,3252489),(840,213310356422684),(841,167680623869980),(842,217708402933788),(843,220457316237342),(844,222656205258780),(845,130869835760325128897200163),(846,213860246470686),(847,264946674347497482404600463388),(848,217708537167902),(849,124825206806384765433315395),(850,129660910084843282132140099),(851,16711688244),(852,127243058445614023782727747),(853,14295400541),(855,3350805),(857,3252503),(860,3449113),(862,3514649),(863,3547417),(864,37782510945674365168443417),(866,1878059873988919331),(868,12101392913613734617113),(869,231453774987314),(870,235302065684530),(872,29621708116834919939194900),(873,2679077),(875,539779639639348965569301241881),(877,3449129),(878,1711436584052072507),(880,3547433),(881,3186987),(882,16711491608),(884,3514711),(885,13577312603837364035625),(891,3416373),(892,3449141),(895,3547445),(896,2629943),(898,3449143),(900,2810167),(901,3547447),(902,3383611),(903,3416379),(905,810716659987210281),(906,1860016886029533206),(907,3187007),(908,1540284404982276166),(909,633898146602654643219580125360),(910,120960574922953),(914,32644613074284487991795737),(915,3383643),(916,3416411),(917,229254751731762),(918,1794172),(919,1612350795918270511),(921,120960574906568),(922,3252549),(924,3187015),(925,179775386009630),(926,16107151469),(927,1603340298128564265),(930,3449161),(931,3481929),(932,3514697),(934,3187019),(935,76171182108810498486485160),(937,11806353092076122800153),(938,96718234826097957422948393),(944,544986138151632969),(945,3449173),(947,3514709),(948,4464553468634677567541),(949,240188780772717484930513690649),(951,3449175),(953,1387144423317872681),(955,1387177408666705961),(956,6652907677583645515864133500911624),(957,1603340845535633449),(958,4612172440176049930260),(959,544964695325745172),(960,1711436585461358651),(961,563012079788138537),(962,4169459615447751761993),(966,3514721),(967,14295793821),(970,66527702040612),(971,3449189),(972,3984938123268387938377),(975,76171182126845788119548072),(977,11437373174605591011353),(978,14020579443897663463516),(979,255045269985431156882185461785),(980,3383659),(981,3416427),(983,3481963),(984,3187055),(986,7859249836836194402440),(989,61151708623732728471742026891674312732),(992,3481969),(993,1612415122651021382),(996,1860040527677153333),(997,1612349146651091011),(998,6653437517734143567478510691098649),(999,131957099831405),(1000,195720318378052),(1001,13577884594527158501441),(1002,122060220588191),(1005,4464548966684787482649),(1006,195728774242372),(1010,109416642166248084786135114),(1011,1396146124410462255),(1013,1400688210837250107),(1014,15704498285),(1019,1085498367583789254),(1021,231454446280772),(1029,34156213174254879254159401),(1031,11585118260682169860122),(1040,12986944728738532925465),(1043,11437274092114985525270),(1045,563009331009069076),(1049,14020390289414376366172),(1052,12544200348022960726045),(1056,77380587593332631518388400),(1058,1896069324696117301),(1068,11437373169107630080019),(1076,11363878943281715257394),(1078,11585118262331840045098),(1079,623979815102172696469723553854),(1088,12027664488512367419461),(1090,8855491124152260690005),(1095,12618392685118707392594),(1096,14020660456457375326261),(1097,127254089670637592743919671),(1099,11363577188362450542617),(1100,616566079247609626062098907298),(1101,1603343596663513129),(1103,15533280022922917224473),(1105,72544109475047531433476232),(1106,195720250949668),(1108,195720318345284),(1113,633898146602654634422681567400),(1115,77379849651506592546889925),(1119,72544183072858346055589970),(1122,12544794894100998365252),(1125,138554169327684),(1128,102266796671027),(1131,117111143178393),(1132,1612398074918617126),(1133,66527030820914),(1134,37783101322573157069447209),(1135,11437945196087818256446),(1136,215509513912350),(1137,2877989338365145890834),(1138,127008492937417),(1139,1711436585125814325),(1140,1711436585461358645),(1141,66527366266918),(1142,66527836299302),(1143,127558852419759),(1144,3383607),(1145,544969643732164646),(1146,3136257270044453732370),(1147,2804202360970796040210),(1148,25692477869176789232009237),(1149,8892344074403931758751),(1150,216059135492124),(1151,1878051627853299732),(1152,1042464293988116463651232563221),(1153,8892375605648972603550),(1154,11437445230550093021225),(1155,11437373172956055093273),(1156,3481957),(1157,3481959),(1158,14056927950303568338985),(1159,131407344656581),(1160,3088741),(1161,131405465510046),(1162,1630371791967707210),(1163,1630365194897940522),(1164,1058473471284469929),(1165,1342104578082299938),(1166,195720318345252),(1167,1603335349118509092),(1168,3383655),(1169,846782119921117446570435223577),(1170,1387177408666705956),(1171,136905372795105),(1172,136905372786913),(1173,12953395254),(1174,1540287703517159503),(1175,1040449724912836774),(1176,127008023060630),(1177,13909205359683929710617),(1178,195719982514212),(1179,1711436584387829820),(1180,3088753),(1181,3615868116210773565476),(1182,3416405),(1183,140754200109225),(1184,881488572200549796995114901545),(1185,14056842370364098265113),(1186,963883583378350277),(1187,3407993),(1188,3121273),(1189,544982289659494420),(1190,255045269985431159081544261657),(1191,136904768757953),(1192,3416445),(1193,3121529),(1194,1896084170183860260),(1195,68727597662268),(1196,120960574922947),(1197,31132865413871204544430121),(1198,4612100385330925314068),(1199,1603350194404778020),(1200,3449080),(1201,3449209),(1202,140754200436937),(1203,4464440851152175808532),(1204,139104396091548),(1205,3416421),(1206,1607825203843858440),(1207,15532721522143297708073),(1208,4612194984015327305769),(1209,140754200436967),(1210,8781690621113876734121),(1211,4169446081556575068201),(1212,1071984270166909129),(1213,3800335546501367627784),(1214,1071984270166646953),(1215,196819494158374),(1216,544997684701651024),(1217,3121493),(1218,111225344855154132972740681),(1219,11584929111147557642266),(1220,4612100382582012002340),(1221,1035941177416278213),(1222,1896152346548314165),(1223,779216205366214819),(1224,13171335596735547645977),(1225,12987016787982039982112),(1226,11585118262331840045082),(1227,13208364209366475923529),(1228,1603350194001715241),(1229,959335448227749957),(1230,89464679944441726964629529),(1231,3383639),(1232,10920936392636995239944),(1233,130857454854183),(1234,544986138151632964),(1235,12986944727639021772832),(1236,1085495069049020623),(1237,1585320401457225797),(1238,2924665),(1239,136905372631209),(1240,3121433),(1241,9445602263833278406807),(1242,12214247475),(1243,10330505466592283009044),(1244,279803768318201326599965736985),(1245,1067481769648562348),(1246,1139534415682609309),(1247,84628386433223247282774036),(1248,13135468926553383272468),(1249,32342123319906909152313362),(1250,3080440),(1251,3984960641266122113097),(1252,22971509232241996432949276),(1253,2580791),(1254,4612172463818503004233),(1255,792356887858973070994400829493),(1256,1711436584052072501),(1257,544986138151632916),(1258,208915598762076),(1259,13171484234766650777648),(1260,1603340847549161545),(1261,12544200348022960726041),(1262,309508586679025420711510655004),(1263,68727597834332),(1264,1387144423317872676),(1265,11806208973589176557600),(1266,1387141124380139545),(1267,1441187617906663456),(1268,12617964804669589348377),(1269,4464494916890578559001),(1270,7084387462558729584693),(1271,208915598762044),(1272,195720251088973),(1273,114855775120615281863065665),(1274,3136320333084090449948),(1275,13208332681418425950249),(1276,117107921231941),(1277,9335137998564702781628),(1278,1121525515335098537),(1279,544997684500103247),(1280,1932092074401251350),(1281,13577312605488510509097),(1282,1603350193397932105),(1283,959370086870974617),(1284,1751936542622244898),(1285,13577312604388260913200),(1286,13577312605488510935113),(1287,1396151622572630038),(1288,13577312605488443564077),(1289,58035338860682764261711897),(1290,486442641329111076),(1291,195720318378020),(1292,1044962120432017571),(1293,12544222867120810532893),(1294,544989436686442532),(1295,15385724105074796027972),(1296,106389641527147773230243913),(1297,14020088508102268690485),(1298,1531277205727518793),(1299,13577312605488510672937),(1300,12617996332616565317657),(1301,111225344855148633401073705),(1302,544983389171138582),(1303,12986944728738600329241),(1304,1477290084553793544),(1305,10920981434130827100168),(1306,1387159816480661533),(1307,55009593172209736765366297),(1308,1612349146650828835),(1309,12618554787767459176521),(1310,12987016787982040137801),(1311,13208364209366475661353),(1312,11363577184513824161817),(1313,9187518998432739565704),(1314,2072634),(1315,1603340847884443689),(1316,14295400517),(1317,14294753301),(1318,1387141674270367780),(1319,74962256302719313584382120),(1320,14363033683),(1321,9482761497898112516279),(1322,3121505),(1323,68727597793372),(1324,1715904446934171684),(1325,4612100382582012002345),(1326,131403384914083),(1327,2892119),(1328,1925244),(1329,12617996334815924117529),(1330,15771508845),(1332,1711436585461702748),(1333,4464548950739855573017),(1334,33249260510085932840009801),(1335,28412966863741869063815193),(1336,1603343596931948585),(1337,10330613566177009647624),(1338,1071984270166532259),(1339,31133455808773400576704534),(1340,106389641527147772022104089),(1341,218259165700130),(1342,1657393389933281360),(1343,1891580569482674205),(1344,1715915443392790536),(1345,136905372786881),(1346,4612194975768520573001),(1347,13577312604387119996969),(1349,128656686538949),(1351,15705358435),(1352,14020660535082456973498),(1353,1531274456948449353),(1354,213860716535842),(1355,1396151622572630054),(1356,9298167936026860560442),(1357,1794106),(1359,596758434119163686108693807280),(1361,1711436585461309485),(1362,167680758104094),(1363,15052921508301967499330),(1364,196819964190758),(1365,72846562326919315621159088),(1366,981901272838471763),(1368,1711436585126076507),(1369,13577312606038266601520),(1371,22971951976621062603735068),(1372,14899929159),(1373,1711436585461702716),(1374,1540282755714834502),(1375,98966449619093),(1376,11363757328498918924313),(1377,1711436584051974173),(1378,1711436584387518493),(1379,132507057873052),(1380,963886874597425235),(1381,68727597793340),(1382,8560329699926614810820),(1383,9445818463007429746864),(1384,11806353092076257116185),(1385,123159933067357),(1387,737338),(1388,34155733437280435375947804),(1389,11806479192865622122544),(1390,1044957722989633672),(1391,968391030960472212),(1392,1396149973305188390),(1393,123159933796447),(1394,2072682),(1395,1531274456545771597),(1396,1531277205324841037),(1397,13577312604387119833129),(1398,22971951954095916701679640),(1399,2072675),(1400,140754200355017),(1401,152287461081116),(1402,27505866598602031528951835),(1403,96718234970215894479085593),(1404,12544222869319833788441),(1405,27506124907062259125338139),(1406,2679109),(1408,12987070831177568460873),(1409,12986944728738533318729),(1410,178675874381854),(1412,1878054926790713394),(1413,1878059874593038386),(1414,1607814207385141268),(1415,10367430497531695800345),(1416,15385025956970049716260),(1417,1085496718383702214),(1418,1657386792662081613),(1419,12101424440460393652249),(1422,1387155418434150429),(1423,11806353092076055732255),(1424,1445688469291941908),(1425,1333094629511577608),(1426,1342130966160039973),(1427,1603340846676647972),(1428,108209781791925588034134052),(1429,216059739791394),(1430,1040449724778659998),(1431,105565330595899),(1433,1085498367583903945),(1434,105565600006207),(1436,1071983718196240559),(1437,1711436583582212125),(1438,1585320401457225760),(1440,1531274456545533971),(1441,1747465382211977244),(1443,77380144848956864553558189),(1444,25390246315180194898550802),(1445,563016477834649641),(1446,16711360576),(1447,104575662488404121520398365),(1448,12987016787982039982109),(1450,67103500542410881588691096),(1451,128106796474565),(1452,72544109475046431921832072),(1453,58488567395540523664531307707026997273),(1454,479133691420902080673191778141755505082393),(1455,1711436584387567645),(1456,1121527164602867913),(1457,13577366650333440614441),(1459,1884259),(1460,96718677692073663307112473),(1461,1878059875398467634),(1462,752757008528521616776694628360),(1463,139103322153108),(1464,9445746396615687774357),(1465,1603343596932210761),(1466,4169446090902021226537),(1467,123710025162926),(1468,1896077572711030825),(1470,123709756711060),(1471,112163609436357),(1472,1049462422531268756),(1474,14056842373115293614154),(1475,544968543817842708),(1476,77380144857966262831554733),(1477,1076488969238864046),(1478,810733705035440277),(1479,8892344074404200194208),(1480,77380144853461015077814432),(1481,1603402427918024807),(1482,8486506694834220736662),(1483,1085496718383702182),(1484,1387141674135920659),(1485,1396146124410445846),(1486,229253677752355),(1487,486442641329258546),(1488,1459212463790161989),(1489,1387163115082653732),(1491,11806479192864883712025),(1494,563009331411722281),(1497,136893493059621),(1498,170980635459634),(1499,1896069325300359218),(1500,139101912670389),(1501,209463542431794),(1502,3136257265096450080786),(1503,445898147504554002),(1504,10920981434130827100196),(1505,26106159122),(1506,544994935116832809),(1507,12986944727638283100185),(1509,15385147558010427162674),(1510,1139531116543770772),(1511,911217564834510601242729136175),(1512,1531274456948449300),(1513,6678460026393996501100),(1514,66527634800690),(1517,14021128846211247677481),(1518,633893310382813289848211964053),(1523,1441187619047579685),(1524,99516809379901),(1525,139104932995303),(1526,1711436583985127484),(1527,7140240110045289810226628444880928),(1528,6815701749346197538292087801585689),(1529,1878054926387961875),(1530,1441187618913378343),(1531,8302034753246813757599),(1532,1878054926186618899),(1533,4612194960923368546345),(1534,1540284404982276118),(1535,102763306790157804699557913),(1536,99135717566478937183559705),(1537,77380144857966264442429647),(1538,195717969240100),(1539,11363757328497979400217),(1541,1333101226849804326),(1543,139104932921569),(1544,208915598417965),(1545,7951516687150691082033133873602585),(1546,10330568524683647590420),(1547,169328347734036),(1549,2804202359321729925138),(1550,130305551278274),(1551,215509111209993),(1552,851279295821291666),(1553,12986944728738130567197),(1554,66528037658692),(1556,8892344074403931758752),(1557,76473450484245342916714665),(1559,132506654728361),(1560,9445818456959444811977),(1561,544989437089194034),(1562,1085494518890553545),(1564,13577366650333441122352),(1565,1878060973500547109),(1566,16711590025),(1567,4095654622004349616158),(1568,120960574726297),(1570,14020088508102268952661),(1571,1715907196317302816),(1572,563012082405703748),(1573,14462751801482010001480),(1574,195721459228708),(1575,66527030706212),(1576,66528037658660),(1577,1657386792527847503),(1578,113945058964857730441420825),(1579,1711436585125814331),(1580,1333091880732483592),(1583,11363757335096324431892),(1584,102761830983068566870712357),(1585,34155733495842075348115481),(1586,878300893853974677),(1587,36573142359167619555549221),(1589,188572821504050),(1590,195720317820963),(1591,1860040527677186101),(1592,4612194979067860787273),(1593,1396146124611698710),(1594,792373507637297527227737767968),(1595,1711436585125765173),(1596,96718677764131257345040425),(1598,864793395117137981),(1599,810737553594581141),(1600,14020088499305101926459),(1601,11363757335096324431908),(1602,1396148323769171990),(1604,4612172461069388365874),(1605,11437445232199628939305),(1606,1071984270166646959),(1607,864788446912536744),(1608,1008908583193346100),(1610,77380144848943669944123561),(1611,88255385108873683681992741),(1612,122060220784841),(1613,864779649745617045),(1614,1121527164602491046),(1615,119860459299015),(1616,123709890928812),(1617,819742003801809045),(1618,8191322742713088147605),(1619,1711436585058967637),(1620,77380107905923623541080224),(1621,14698455232),(1623,2072666),(1624,13135468945794836873261),(1625,8892398125847408255189),(1626,4612194984013112713257),(1627,136905372541121),(1628,544988887333380116),(1629,123709353722004),(1630,10256777044239291965461),(1632,633898146676441610717519790248),(1633,1071983719337189542),(1634,123149664657433),(1635,11806479192865823432736),(1636,4612194962572635971625),(1637,14294949957),(1638,959374484850278546),(1640,4169459615445604016169),(1641,124835942883499305475727394),(1642,563016481458626613),(1643,1153045213423902880),(1644,1925210),(1645,106395802739668388193443848),(1646,1765453939111059511),(1648,508965587268436018),(1650,66527634685988),(1652,1794154),(1653,1914156297684844614),(1654,123160000626856),(1655,842268249215500451),(1656,90717830266948),(1657,123157786034344),(1658,93095405637093355451490354),(1659,123710025195694),(1661,1711473419906547771),(1662,138554573144173),(1663,9298240005718077505736),(1664,72846562344933714600403120),(1666,1711496516295360637),(1667,106663500767381),(1668,14462598670297579610158),(1669,9298239979326845288516),(1671,4464621031975742414896),(1672,968382784556253333),(1674,9445818463006825767088),(1676,9482761497898112516265),(1677,8376877828248317688804182776365084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23524b0c98d12c1 0x21c415b898d8c6a 0x216c0a58773149a 0xa04137882f10fe) (w 0x22c2526c6f90506 0x29344e24a67976e 0x26844604a4d92c6 0x19844458973001e)) (q (w 0xcec5df49a1996e 0x1694445877b0a8e 0x230446a8af1057a 0x29c40a5889b15ca) (w 0x1694524877a857b 0x233c15e865711aa 0x13402780c71342 0x29041218247113a))) (q (q (w 0x20bc14282890296 0x8f437c86db0f2e 0xa26409822b04a2 0xaf646785950ff5) (w 0x2423d837f08f9 0xdfe2328ccd008a 0x15d43fdc6530c5d 0x2426d834c9137)) (q (w 0x2686651809308c6 0xc4080898b08f1 0x2e5423d4a419342 0x29061bf8a411513) (w 0xa0c2b7827904da 0x273a546c93f0c5e 0x21c459a88270e02 0x21fc45d884910b6)))) (q (q (q (w 0x278a413c635119e 0x5724e7c2a11642 0x94013806f000e 0x11e408089a082bb) (w 0xaf439049a188fa 0x2324438811913c6 0x22ec409884910b6 0xcc431a863110fe)) (q (w 0x9e432b889b08be 0xa0c546826d0caa 0x235215eca8d0c96 0x21fc424885b18be) (w 0x13439086f91137 0x9fc026889a93c7 0x30443484a8d857a 0xb8c20a84bb0d3a))) (q (q (w 0x2c04287850d05ca 0x216c15b811915a2 0x22ec44588131092 0xaf413f89e310fe) (w 0x1be43f786fd0f1a 0x278e15e88d5151a 0x1bc19480250699 0x11e423d8045199a)) (q (w 0x11e2022c9e309be 0xca456f80930202 0x11941f0834d0012 0x1df2022c04508c6) (w 0x273a037c82b13da 0xc465149cf8456 0x11ea4c5ca891316 0x2cbc57049e389f2))))) (q (q (q (q (w 0x21f4255887493db 0x2a762128aac951b 0x2352550c4311165 0x10944464aad8fda) (w 0x2f2c38f4425953a 0x21c425a8b690466 0x142446a887f10b6 0x223649488ba8a13)) (q (w 0x9ec44685091025 0x142613a892914a2 0x21fc5718a37114d 0x2194250876a953b) (w 0x218c430884b10ba 0x21764098ae3153a 0x21e442a854310cd 0x2b8c409885d1142))) (q (q (w 0x294413d85090c66 0x216a284c92904ea 0x223443f88a70ed6 0x39c13a842515c6) (w 0x142431d86351252 0x142613d8812884b 0x179c4024425884a 0x18dc25f4543896a)) (q (w 0x21d438f82a712a2 0x2a6446a84b50a86 0x18ec446892904f6 0x1b0440944bf84ea) (w 0x2354438887f10b6 0x9d413d863b097e 0x104452144bf911a 0x1e3422a85110c06)))) (q (q (q (w 0x22743f787f30ec6 0x21c431c8aac8a87 0x10f42a186dd0c82 0x227440988b10232) (w 0x12fc07388d510fe 0x544948275111a 0x39e5f5842504f6 0x109644e84a11161)) (q (w 0x9d425fccab08bd 0x39c44684a51162 0x150e5f588d5093e 0x150a2f3c63b1161) (w 0x2b4c46a454384f2 0x150e13285428d83 0x229c409813b10e1 0x22ec43f885b11aa))) (q (q (w 0x1e8c433413b966a 0x1dae43c88551012 0x1b5e45884430dad 0x2754402c6391191) (w 0x254436e88711013 0x21ea431c78710bb 0x68414a44fd89fa 0x464431850c90cb)) (q (w 0x150c13a850910fe 0x27442e86b690c7 0x11ec4458073001e 0x20bc453811911ca) (w 0x9e42a1827510fe 0x1426284886309be 0x216c43882330275 0x4ec1468a128277)))))) (q (q (q (q (q (w 0x204c42d850908d2 0x9ec132892904ea 0x4ee49488bb0c7e 0x142631489111899) (w 0x150e1d685cf0b15 0x19422cdc59b10fd 0x21762698b6f1842 0x147c29380d50251)) (q (w 0x13409f80fe81ab 0xa54122819d0253 0x2784150822d0282 0x96438786f705b6) (w 0x2ccc04385e084b3 0x26445b948639262 0x39a433c33d083a 0x15c22b40e784ca))) (q (q (w 0x16662cc8aea911b 0x1024202810108f9 0x11dc08084049223 0x10ee21d889c9323) (w 0x284e45184030749 0x2a764b4806d16dd 0x2abe23283e108c5 0x31ca216c42d0f69)) (q (w 0x8ac03e89230e12 0x159c589470982da 0x27a41158c6a8f6b 0x256e116895a9247) (w 0x2ad611285771555 0x1f6a56ac1cd0335 0x16945584adf89be 0x228e56e88a295d7)))) (q (q (q (w 0x2b761ba856d11ca 0x19fa57fc32b119d 0x2d2233fc41d094a 0x460b8243018e) (w 0x2dc407b4b01828a 0x2c660048ccc960f 0xa258dc23317a9 0x117c231834900da)) (q (w 0x1fde1b987f69643 0x5e4597c56b172d 0x6ce0d98b969663 0xb0e16182f10631) (w 0x89418c82db11e5 0x315c14f887f10b6 0x18e443889490c86 0xd408f8b2f02c2))) (q (q (w 0x2b1c21588d5185e 0x183c30a85930b66 0x2cc42b585d911a6 0x2b6c38089ec823f) (w 0x18c431c88d510e2 0xbc60b0887f10b6 0x2cc408f8225040e 0x47e2ec856b0abe)) (q (w 0x2272380c63910e1 0x2cc417848f38956 0x17642b5855f040e 0x18e40d9859085e3) (w 0xbc633282f08367 0xa9c4f689cb0529 0x21c459a819d0466 0x216c64f86390b22))))) (q (q (q (q (w 0x17642ae88d510fe 0x199431b8b9702c2 0x1fac4f649cb8cb2 0x5844e585930e02) (w 0x196446a856b172e 0x2cc442d866510fe 0x10c430847eb823e 0x47c17887eb0b6a)) (q (w 0x6ca08fc56b0bb2 0x9c2da861107aa 0x187438a41b38bb2 0x1f43158a2d0fae) (w 0x9f45998813114e 0x15741aa83ff086a 0x234c3088b2f02c2 0x47c598885b0bb2))) (q (q (w 0xbc62b582250366 0x33621eac6031189 0x188c3ec89511562 0xbc42c988bb11a6) (w 0x18c446a811f0cd2 0x18dc49b88b085e3 0xa9c56d871f12a2 0x18e443f885b10e2)) (q (w 0x183c103863111aa 0x2cc42b585d908d6 0x47e178811f1176 0x2352178c9491561) (w 0x116c43f45b58c82 0x1f644a88c5718ee 0x235431c8871138a 0x47e08f85930b66)))) (q (q (q (w 0x57a08ec6c70239 0x10120afc6230c06 0x75c0ac44058812 0x1b426a846282b3) (w 0x11ec07a852083af 0x11e207ac03509f2 0xa72204c47d1322 0x6b601381ad0592)) (q (w 0xde423c84f70811 0x5ec52e855e8593 0x1b1e27c8bf688b7 0x5ec0d885e30409) (w 0xd141ce417b806a 0x2b544c7420586de 0x14d4584415182a2 0x18dc64f8590873b))) (q (q (w 0xe6633283988a6b 0x1c562528b851561 0x216c4178c8b10e1 0x233a3f5c8c110fe) (w 0x231645d887f14f2 0x187e30f85a90f75 0xbf23ddc63315c5 0x209a4c7c579089a)) (q (w 0x303c141881300fa 0x195c32982bd114e 0x9b442d85790c5e 0x209e13c898f113a) (w 0x1e243b18a93195d 0x9ec43f881314f2 0x284c2ae498f9092 0x15b413d8375002a))))))) (q (q (q (q (q (q (w 0x14144c7888b104e 0x2bda4c7c8490bda 0x1a1c24987530522 0x14343c387910e52) (w 0x46428288b115c6 0x263c319887f042a 0x20bc31a88711026 0x17d62fa887e8523)) (q (w 0x2fc1c381611465 0x17dc25584af0abe 0x1f444ea85c30b8e 0x2fe2cb8215144e) (w 0xe1e3f7870511bd 0x1e461198bb515c1 0x263e339833711f9 0x1f4c41783ef150d))) (q (q (w 0x14c40b943ef8bda 0xfac2f741738a56 0x2e1432043eb8b96 0x18a413788d29397) (w 0x284e2a489090fbe 0x176e2ed85dd0069 0x27404f803700c1 0x2ac452a8a2080c3)) (q (w 0x235445d88b10d82 0x22c40268bcc8bbb 0xa845288443048a 0x18d4438822d18de) (w 0x23543ec87d70dee 0x14b4180859b0c52 0x9b446988a71192 0x2cc4424826710fe)))) (q (q (q (w 0x5e42b183790652 0x2b2a2cdc2610ad6 0x4a252ac8d5155a 0x2784122819d0282) (w 0x1a2438886f5052a 0xa8411682db0d96 0x2bd41e6858a8253 0x1124246848f07f6)) (q (w 0x68446a8caf15f6 0xa544f781a3033e 0x1ebc38687ef052e 0x14b437d86f50df2) (w 0x33320cec3551192 0x6d40a88017072a 0x227407f804b027e 0x9144348141009a))) (q (q (w 0x964094819d13c2 0x3ec438822d0542 0x30bc24d85c305ee 0x96c2b1855f030a) (w 0x14b40bc856b05b6 0x9ac4248b311192 0x166c130826710fe 0x3ee52a88d28097)) (q (w 0x32ba07fca010d99 0xa8407d80ff0886 0x21fc464852d045a 0x110c56b40fb914e) (w 0x24445380fb145a 0x158c2af83550bc2 0x12c12e807311a6 0x984424826d04ce))))) (q (q (q (q (w 0x12e2b58b3102f2 0x3ee22f8a8b0939 0x22cc32884311771 0x11e207fc65909ae) (w 0x197432841299146 0x142a0c2c2cf02f3 0x29e20cec50d1372 0x134c4fd41b58d0a)) (q (w 0xacc15a824a84b3 0x335c5ab425b982e 0x2394206840884d7 0x2272159c56d06ea) (w 0xc4444e42b58a36 0x22c00642f79176 0x21c411688488117 0x204c51b887e8623))) (q (q (w 0x256c46043cd90e2 0x2124438887f105e 0x2c8c1c2893487f7 0x10260b689f70296) (w 0x1a0c381896b0a56 0x15d441787071216 0x18d4425448f8ff6 0x222c24788170ee6)) (q (w 0x1bdc3fd85750ae6 0x1024426448f8e06 0x1c0c4b5852b1036 0x123c383890b0d06) (w 0x1fec2ba85731116 0x18d43f544099092 0x10243fd85750ace 0x10263fd85671182)))) (q (q (q (w 0x123e45384431161 0x15cc2b3823d1482 0x126e14086330ff6 0x201c42987a71155) (w 0x186422188831046 0x9d4520451b8c3a 0xa043fd85730ace 0x166c13a883a8b37)) (q (w 0x15d4140849b0a36 0x18cc3fd85730ace 0x40465184648937 0x11e423e89a10d0b) (w 0x1fac67587068d9b 0x229c37ac6cd06aa 0x18d424d86330a36 0x1fec2b985670aea))) (q (q (w 0x1c4613d84088a37 0x123a24dc49b0a36 0x1adc04e451b8c66 0x287c45d8119001e) (w 0x22c443f882f1026 0xcc431985751116 0x159c1bf8a8900e6 0x126c28d826504de)) (q (w 0x2e4241dc7fb0ae6 0x134c5b7885d1936 0x2a2404780911076 0x159c28d826506fe) (w 0x126c13787fb0ae6 0x9a424d40918ca6 0x24631982b50122 0x180c0a5852b1425)))))) (q (q (q (q (q (w 0x212441788c10816 0x1fec2b985670aea 0x1026204844d0122 0x60c42d449b84f6) (w 0x20bc46088711026 0x1fec2b385750ca6 0x18d459a849b067a 0x15cc445840904ca)) (q (w 0xb743c841838ff6 0x102613a818285bb 0x102420582810305 0x1fec2b98575089a) (w 0x1bd20c1c89d0122 0x18d42b985750b36 0x60e3fd85670306 0x229c438894d1025))) (q (q (w 0x15d40c18a8f105e 0x18d43fd85670c62 0x216c3fd85731116 0x60e3fd85671182) (w 0x1c440c144098502 0xfec13281838812 0x1fec2ba85670122 0x2460c182690c6a)) (q (w 0x24ba0c1c3ad0d3d 0x29e444443fb82ea 0x233443e88111172 0x12b447f86b68813) (w 0x21bc466449b8226 0x48427c8ca88a37 0x260c4ed459b8062 0x194e409887f1122)))) (q (q (q (w 0x23a415b896f0fdd 0x2354542888a8d3f 0x275c53846f5919e 0x28a2388c2150b2a) (w 0x20ba3c8c50f14be 0x232442488cf16ea 0x222c433882e8ff7 0x232446788bb1026)) (q (w 0x180c670483b913a 0x294442d8233109b 0x214e46488cf10e2 0x222a426c84d119d) (w 0x21fc45d882f1456 0xa4614888ba90bb 0x219e47382b714b1 0xf4434c56f05f9))) (q (q (w 0xace159897890df 0x1272448c1771939 0x130c55f83d719ee 0x2122451cb7d0bd2) (w 0x2344232804d00de 0x2a7c31d8593183a 0x2c621bbc03506ee 0xc41be88ab928a)) (q (w 0x157c2ae819706ee 0xa0c45188d50cd6 0x9b413f863304f2 0xdde437856f0c5e) (w 0x11427884c316a9 0x11613682790506 0x21bc022889106ed 0x109c214866a86ef))))) (q (q (q (q (w 0xdcc2b08199074a 0x126417c810486fb 0x1e3c683812d0c76 0x3405a845f08ca) (w 0x4b659a8386820b 0x18ec09681f510e1 0x4141c886110b26 0x18bc31988d50cd6)) (q (w 0x130c27a80fa884f 0xdbc00680b5084e 0x157c2ae8175032e 0x22441be80350566) (w 0x15bc317828306ee 0x9b413f863304f2 0xe1c17f40b590de 0x127431d84f1166a))) (q (q (w 0x130c32f8abf121e 0x9e41418b7d0bd2 0x18bc136827f0c66 0xdde05a886f0ade) (w 0x21fc4248aad10cd 0x18ec0cd88d10282 0x12641bec45f072a 0x17fc13688d504f2)) (q (w 0x18bc319827f0cd6 0xe1e2b7886f016a 0x54426780b30051 0x33344878349072a) (w 0xd4c43f40b3800e 0x66c24f81411066 0x2cc082839506fa 0x9e42b183870c76)))) (q (q (q (w 0x1784136828311aa 0x19ac2fe82050bfe 0x18bc319827f06ee 0x2ce2b7886f016a) (w 0x2cc0cc855b0749 0x9fc1bb866b0bfa 0x2d42b7862f0c66 0x118c55f80fa8167)) (q (w 0x18ec096883281f7 0x216a07dc0fb093e 0x41640988a71286 0x21fc4248aad11cd) (w 0x3ec26f8105025b 0x22ac16240fb82c2 0x2cc02280fb0ac6 0xddc46a866b0bbe))) (q (q (w 0x9fc13c82830c66 0x21bc2b7862f04da 0x35c4f74045816a 0x18ba059c8c911aa) (w 0x19ac31740b59a32 0x3ee31980b481af 0x13446a863b00dd 0x216c11580fb16fa)) (q (w 0x9e413f826d1092 0x1be319886f19fa 0x233c46089851115 0x19043f887c11192) (w 0x33f4396845f093e 0x18c31985e91176 0x18cc2de806f0af2 0x249a022c04510de)))))))) (q (q (q (q (q (q (q (w 0x3ee022806f8aea 0x233c4248941105d 0x112c5a741058af2 0x19bc010891b09ca) (w 0x1cc439b86e30d3a 0x2d615e80b48333 0x1e62162c6370089 0x15b415943538942)) (q (w 0xadc1158a5a8567 0x8ac0a58a1486ef 0xe1e0b68b2286fb 0xf0e115852b0785) (w 0x1512213c44317a9 0x113e30c8641089e 0x21d221dc43b1175 0x92654c8c570492))) (q (q (w 0x213a24cc68b1415 0x442267c8171456 0x1c04941118942 0x156e00380b88127) (w 0x2e2003c0070175 0x23c00640098012 0x2c6058800c811f 0x39a006c0650019)) (q (w 0x14cc2a1406584f2 0x2ee12889ec8173 0xed2073c52b07d5 0x15c24d43b58c7e) (w 0x92631f824887d7 0x87224dc01f0c3d 0x134465085130a2a 0xffc27b8478843b)))) (q (q (q (w 0x2c40fd4515886e 0x3374432408b8116 0x8cc33b86730d42 0x15140a2898e8163) (w 0x2c422a1c6750a8e 0x91a2b1c6190c3a 0xc622fec23100a6 0x49420681031226)) (q (w 0x16ec4b489bb0732 0x15dc55a86170b66 0x11e21ccc2250866 0x15b41ba81290a2e) (w 0x9e400a8af11486 0x16a40a48b26881b 0x314c0f2869c8b77 0x17fe20e8a0d0bee))) (q (q (w 0x158e0a285631739 0x10dc018840117b9 0x302c02b86948063 0x1b6c4498ae908ae) (w 0x292c125461f8ec6 0x301c5cc88f68d17 0x1cde4b586f70966 0x11c4496807b0ef1)) (q (w 0xd7c22187430eda 0x281460287368edb 0x145239bc52b12d6 0x75c07b877987b6) (w 0x26a3ccc27508be 0x3dc0268411161e 0xcc400781d708c6 0x6bc09f483388be))))) (q (q (q (q (w 0x17a4650863d02aa 0xb94086830690cb 0x4a413f801490cf 0x4a657883750cc6) (w 0x2bc243aca5315e1 0x8ac46d48918caa 0x257c11f86429127 0x14ac4b589510e56)) (q (w 0x188c4a98b3a847f 0x22ae1f0834c9147 0x11e2459c2211929 0x3e400448cd86f6) (w 0x3e42ad40098092 0x21c20240098012 0x1b12024c47d08f2 0x87c3074087846a))) (q (q (w 0x178460185e1006a 0x134423140f98cca 0x183c56785ea880b 0x12ac21e87608ab7) (w 0x1fde2ef87f68d8b 0x328247fc4290069 0x12c4561490f9712 0x249e2198c949227)) (q (w 0xdfa497c665044a 0x18c2f4494184ea 0x19bc3a38c009287 0x115411a82370eca) (w 0x311c32242038406 0x15540f585508ecb 0x155627c87d483d7 0x11ba3eac4f71931)))) (q (q (q (w 0x11be22184ed00f6 0x20744398bad106d 0x15146658640928b 0x32224a6c96b12a2) (w 0x129422187150b12 0x254e2b7897c8b13 0x256e3fa86870c41 0x31f44ad85a503e9)) (q (w 0x233c4388b3511aa 0x52c31c80b283eb 0x21fc424882f056e 0x303c137828303ea) (w 0x2ce60788d5129e 0x21240fac69f105d 0x256e46a88cf10fe 0x25840268a490a89))) (q (q (w 0x14ac3f7877d0f2e 0x230415b85a511ce 0x8ac46a887f1116 0x15bc424826d10b6) (w 0x2cc14088cf12b6 0x14a43bc845e8167 0x19545b784d30142 0x1de62ca8ae48143)) (q (w 0x1e7437f87731489 0x52c44e8779164e 0x21fc4458849105e 0x2cc05082830502) (w 0x2fec41740a1919e 0x2ce46a887f10b6 0x233a050c27b0141 0x6b443887798166)))))) (q (q (q (q (q (w 0x11940068ca505f6 0x328423d834d0012 0x284261851309a2 0x99432a81d704ea) (w 0x3d2004c2c904f2 0x93400683db08b6 0x2422f8463069a 0x2631682c906f6)) (q (w 0x195413c82750f3d 0x243a7863904ca 0x195413a826504f2 0x118c1328ca28013) (w 0x11e423e84f90a26 0x1192004c0a10012 0x3d66518667069a 0x6b623c847d09f2))) (q (q (w 0x341268cef10c9 0x2d5c1bc855908ca 0x3284269857f035a 0x1e64132827909a2) (w 0x2605080090c5e 0x2354126c82b1091 0x6ac2c8859305f7 0xd410e88710c7a)) (q (w 0xee4683859b08f6 0x32842698c7f050a 0xdec2ab837909a2 0x17a422f878f0ade) (w 0x18bc00480a106fe 0x3324467421d809a 0x2c3222dc8d51092 0x20bc4da87dd0296)))) (q (q (q (w 0x342c31c88d51092 0x15bc07b83150ca2 0x30740128cd707b6 0xca40388b571316) (w 0x284026821d0662 0x93210ec62f0012 0x134c28d830d0b4a 0x9ac22f424d893e)) (q (w 0xb6c17a8871049a 0x32a401a847704ba 0x15fc64d837b0ab2 0x874134826d0aaa) (w 0x240508b81009a 0x335c28a421d8c5e 0x117c2318c9b0a52 0x31fc688424d8142))) (q (q (w 0x178c465426b98ca 0x9ac23283311672 0x93424f84d509a6 0x284134826d0afe) (w 0x13dc01a862f0012 0x93610e847909f2 0x9340d68ca30809 0x87423c847d09f2)) (q (w 0x7d4467421d8142 0x256a0fac8d510fe 0x11f427c8ca304da 0x87432a866308f2) (w 0x936050800908c6 0x87432a866312b5 0xbec438426b8012 0x66c11481f1053a))))) (q (q (q (q (w 0x15bc4fe817719fa 0x2a244f18b2d04d6 0x57416c8c7f1a0e 0xca41a68025004e) (w 0x118c0268abf049a 0x198c050801708be 0x576004821d0caa 0x11e45c68b7f08c9)) (q (w 0x144c26884d508f6 0x284004821d02ba 0x5760d585908013 0x142a0a8c17502a1) (w 0x5de27184a30826 0x6ae0fe8c8f0c21 0x27402a810f0305 0x13b435041f18136))) (q (q (w 0x79455b41fd89d6 0x8762f785f70382 0x2172114c8c51115 0x52c3e0884904be) (w 0x250c4ea86810fe2 0x14b4417863311aa 0x1924460856d1192 0x232a126c49f119e)) (q (w 0x16f4022824d0c06 0x23042b6863319fa 0x93624f88cf0c92 0x21c422d82750ef1) (w 0x20bc319863b0c06 0x9d442e426b808a 0x52c3e08849053b 0x250c4ea86810fe2)))) (q (q (q (w 0x16f424f824d04d6 0x20bc31988d519fa 0x15b4464852d008a 0x93646786491182) (w 0x16f4031845f04d5 0x1924460856d0c66 0x2122031c24d119e 0x13a45ad424d84ca)) (q (w 0x1e343de859911fa 0x12ec20e879b12d6 0x7d412642d98972 0x18ec54842f584d2) (w 0x12ac48488b10fe2 0x9a4004889d16e6 0x222c46a88c9119e 0x23042b782f485f7))) (q (q (w 0x230217ac8cf0c92 0x233c464856d0b8a 0xdee32488c0861b 0x10744864405919e) (w 0x201c401845b95d6 0x99417284ce88ef 0x2bdc5d3814915b2 0x1f043438c4d150e)) (q (w 0x1fbc3f887f50f2e 0x11dc0da888315d6 0x1cea0dac21504f6 0x28f43e6847789ca) (w 0x1d143c688011442 0x10743f787f304f6 0x6d443b887315d6 0x2bcc03041b58a9e))))))) (q (q (q (q (q (q (w 0x1ef435c89511822 0x2a1c08c800f0f7e 0x21dc4418807083a 0x12ec25c84b504f6) (w 0x6d611e81b5094a 0x129c25180ef019d 0x26742048af70292 0x1e3434381931022)) (q (w 0x1f1c13d86db0e8a 0x107454387bf0f8a 0x6d4457888910fa 0x29e43fc40cf99fa) (w 0x2bac3f9827b0f1a 0x208c40e881b094a 0x182067c0cf105a 0x23f435688e1021a))) (q (q (w 0x31345d381490cf6 0x1fd43cb86b90d0e 0x275419d833d0fde 0x3c10a852d1892) (w 0x1c8435c80608327 0x172406788ba836b 0x1014186856f0b8e 0x251424c8a68819f)) (q (w 0x222438888468813 0x102610a84090933 0x102443e89711069 0x21dc252887c8813) (w 0x1294388883c896b 0x102425a8499128a 0x133c026895c8813 0x29e43fc826f08ca)))) (q (q (q (w 0x207c19887c10f1a 0x31c462487f10fe6 0x20542528ab10a5a 0x20b4411881d1036) (w 0x1a7c41f44098812 0x102445c882510f2 0x15bc18688cf019e 0x22d2067c40519fa)) (q (w 0x20a4456887b08b6 0x33c46188c7110e 0x101467e856f061a 0x3c0da8866819f) (w 0x1ab44708813021a 0x12ac33d88fd04f6 0x43644589d50962 0x229c24789e91025))) (q (q (w 0xcc41c1800911ae 0x2dcc3e88a87113a 0x1fc43cb876f0f82 0x6d642d888b0fde) (w 0x27bc25782b90219 0x85442481b513aa 0x20bc0fa88b110b6 0x33f42e385c905ea)) (q (w 0x33c186856f1192 0x235443f88cf080a 0x43653886a6819f 0xdf442441b5919e) (w 0x216c0048275091e 0x180c25584548707 0x1d9c1c1889d056a 0x22c429681b50f36))))) (q (q (q (q (w 0x1f3466d873a836b 0x282c46b818d1026 0x1d143e0878d1092 0x1fcc198814b0d72) (w 0x1a0420e87ef0fe2 0x22ec2ee89d51196 0x17240da8ad319fe 0xbd4417888b0b8e)) (q (w 0xc342b7854f119e 0x101429680cf19fa 0xc7423b836a819f 0xe3458b8a21147a) (w 0x1fbc3f987450f1a 0x3c20e84a514d2 0x13845a88b5c836b 0x232406788d4861b))) (q (q (w 0x33c17a8062819f 0x1d143df829c80c7 0x1b340078355071a 0x1074417827b1026) (w 0x3c51840cf9116 0x1d2414088130d9a 0x29c4388879b10fe 0x165441780cf1092)) (q (w 0xc32067c88b083a 0x1dbc3e087890b32 0x9ec409888f0ee2 0x229c247837d1092) (w 0xd4c44e80cf15c6 0x18cc45888bb083a 0x20bc2e485c700c6 0x16542b6888b0ade)))) (q (q (q (w 0x2324467837b0a5a 0x1f4419429d90b6 0xdf4424827b1026 0xe0c26988a7091e) (w 0x15bc41786330012 0x14b42ca856d1116 0x216c46488cf06f6 0x214a17ac0630caa)) (q (w 0x5045f443538c6a 0x21c44ce8755009a 0x9d431a887f0ce2 0xd4c05088130816) (w 0x2dcc3ce86e10d0e 0xbd444e82b50c06 0x20bc0318633053a 0x16542b6888b0ade))) (q (q (w 0x2324467837b0a5a 0x1c4442440a190b6 0x21c217ac27b053b 0x99431a88490696) (w 0x14b4050826910fe 0xdec2b7882f0b2a 0x18e03188cf1192 0x28613d828312b5)) (q (w 0x21fc4458711105d 0x28460788bb1092 0x233c5b0828304f6 0x232420280630b86) (w 0x227415a87248143 0x222c388882f016a 0x204c45d85950a5a 0x2324467884910fe)))))) (q (q (q (q (q (w 0x2844bc8c0f0c66 0xd2e2e18063080a 0x9e445d80cf1075 0x303c4bc834b04ca) (w 0x101446780630b86 0x22c2067c0a11192 0x64c25582fb04d6 0x21fc2e385c903ea)) (q (w 0x20bc445889d11aa 0x28440980d705fa 0x233c03188c9019e 0x18c20285c312f2) (w 0x2844bc80088143 0x101403185c301ae 0x22ac23240a1819e 0x64e031894e819f))) (q (q (w 0x6d456b426b8142 0x20bc2e485c70f06 0x22ec46a88131092 0x18bc32b88c91116) (w 0x9d413f812904d6 0x233c03180a10502 0x1a02050c4050a9e 0x171c2968a7105b2)) (q (w 0x52c46488a70b92 0x4a605088cf11aa 0x123c0dac22b0ff5 0x22ec094863310b6) (w 0x4a6134823d0142 0x9ae453860b10b5 0x222c41781290d4d 0x4a613f82811026)))) (q (q (q (w 0x229c2478ae30f21 0x254c42d804505b3 0x170c14188130232 0x1074094887f080a) (w 0x222c45d80a1119e 0x1f043e78a0a85f7 0x27431986bb11aa 0x464007807d05b2)) (q (w 0x22ec05088a7083a 0x204a1a5c8cf042a 0x232442d834b05ea 0x20bc45d812910fe) (w 0xbd6467888b05f6 0x222c417829d1191 0xbec17a8265119e 0x4a6094887f1176))) (q (q (w 0x2c5c53c804d13f1 0x1af43a4878d013e 0xa760078119083a 0x8d43b7832308d9) (w 0x162438a87ef046e 0xf3217ac4e11562 0x9d417dc27b0c6a 0x14b42ca837d1092)) (q (w 0x216c5718827105e 0x4a405088cf1192 0xc8e050848f11aa 0x99442489771489) (w 0x209c41788cf1192 0x2354134887f0252 0x35a191c72d0646 0xc8c180863f00c6))))) (q (q (q (q (w 0x219c4ee864281af 0xbd21a5c7210fde 0x23241c0854f0886 0x4a420288b110b6) (w 0x9d467642f58646 0x35e06b82f510fe 0xc8c06b863f10e9 0x1f3c45d84050252)) (q (w 0x2bc206bc27f0646 0xc8c31f80d70cd6 0x2844538129080a 0x4a6115884c81af) (w 0x35c46a8063181d 0x18fc13681f485eb 0x12ac2f3432390b6 0xbd4191824c86a7))) (q (q (w 0xc8e42d826910b6 0x1b2a0c9c19301ad 0xdf6528889d1202 0x157c339816110b1) (w 0x2df453385390a76 0x13404088e106fa 0x8ac3f7877d0e0a 0x229c2cb8a23056e)) (q (w 0x1c144d1826a8103 0x2fa1bec27b1026 0x1c0c383896b0d06 0x2b5c2af816104d6) (w 0x1efc3f78c79174e 0x944282837d0e42 0x204c13c882f042a 0x21fc040884904f6)))) (q (q (q (w 0x171c17a83230326 0x101405088c90b92 0x35c2e18063119e 0x23842768474817f) (w 0xae41a588fd0ede 0x29a432184b1095e 0x2f021a5c07d0b2e 0x1aa42c7898f037a)) (q (w 0x7f44708677075e 0x1a1c23a8867174e 0x1fd436d876f0f5e 0x5841a587ef0fe2) (w 0x165c2ae855f06aa 0x1f413c882f042a 0x186c453827b1026 0x2b5c11a82370c3a))) (q (q (w 0x20442480bf0466 0xbd4191819310fe 0x28446485c90b8e 0x35c2e18063119e) (w 0x9d417f4063880a 0x22c431d8a910103 0x165c31f86410956 0x6d2050c8c9119e)) (q (w 0x9a4424885b04fe 0xff418840bf84ea 0x346a06bc8710466 0x68c1e383af095a) (w 0x245c1658455033e 0x1e4c3cd87a90ece 0x21c42968b73067a 0x99419541938c6a))))))))) (q (q (q (q (q (q (q (q (w 0x222c2b68579036b 0x64e46486350326 0x17f41d783a904b5 0x1ea437f80590596) (w 0x9bc3c9879d1026 0x20bc45f8a470296 0x21fc2b685791182 0x64c42488c90b2a)) (q (w 0x6f603188cf017e 0x204c137812910b5 0x21240de888b0e4a 0x18c2ca852d0326) (w 0x2fc22688c9119e 0x235445882b5181e 0x28622680a10e5a 0x23244678c450e59))) (q (q (w 0x235205fc0a11176 0x4a645d88cf188a 0x8f413a827b0521 0x276c4094193904e) (w 0x1e6c43f87670502 0x64c4248a7119a2 0x1e144458827105e 0x232446780631176)) (q (w 0x113445d8425056a 0x9d413488be8327 0x96e0c98884837b 0x932148c63515fd) (w 0x18c43f82911016 0x233c2ca88c1105e 0x96c41381bd1192 0x113415a81931182)))) (q (q (q (w 0x232405080bf0252 0x2fe32b862e8143 0xbec094ccd11091 0x20bc43f88a715c6) (w 0x20bc094887e8327 0x222c14e8722837b 0x2cd44098add15ee 0x6f431a827b187a)) (q (w 0x21fc45d88cf0326 0xa743e24193905e 0x2b7444585f504b7 0xa4643f88bb119e) (w 0x64c43f82650251 0x216a094c8cf105e 0x107408c879104da 0x222c4538ae31026))) (q (q (w 0x4a441380b50506 0x4a643f88bb119e 0x9ec61e82911025 0x123c05a882f037a) (w 0x233c03180bf0252 0x229a05fc6331192 0x6841d68291061a 0xb2c4388813033e)) (q (w 0x1e3431a827b122e 0x1ef43e288490f56 0x18c43f85f50e22 0x20bc31988b11192) (w 0x222c20e856f0032 0x22ec46780bf0ada 0x233c3cb810c8253 0x1dc471410d905e))))) (q (q (q (q (w 0x11f4453419380f6 0x1cc1aa81370326 0x1b840f8838d0322 0x1e6c3ce86bd0e92) (w 0x9d44248a710296 0xebc1d6820b0422 0x1efc48b82cb0be6 0x204c007810d0f5a)) (q (w 0x10742ca81290502 0x15bc2b6882f1116 0x23244678063017e 0x18cc45888bb113a) (w 0x4361e187a0817f 0x2274134885b0bf6 0x29b2094c8491182 0x222c453848f15c6))) (q (q (w 0x6d20dec827057a 0x6d6467863504ea 0x21240948cd110fd 0x14cc0de882f036a) (w 0x18c46786331192 0x2fe44e80bf1182 0xc48d828d0101 0x21fc37387510762)) (q (w 0x289c34c8021082e 0x245c5b18c390bde 0x25ac3d487bd122a 0x117c19887d10f26) (w 0x12ec25c8045105e 0x2bac4ea88b1093e 0x165c45d889d00c6 0x233c05080bf11aa)))) (q (q (q (w 0x2c44c40819192 0x2d5c1a680330806 0x224407b83db086e 0x9e419581d708be) (w 0x18d426988cf181e 0x20432a826504ea 0x2e13d80a1113a 0x91412382a11765)) (q (w 0xcc43e8879d0dfe 0x21c45b7845f009a 0x35e269863501ae 0x2274040800b1092) (w 0x232446785950142 0xe0c578840e8017 0x250c13f882f196a 0x21fc13486630c5e))) (q (q (w 0x227404088491446 0x14b446785950142 0x2c2de88d51192 0x19bc11b86ca8253) (w 0x13041d7848910b6 0x245413281430d22 0x1e5c3d58c4d09f6 0x20bc3e987bf0f7a)) (q (w 0x20428280a100c6 0x190406581290a5a 0x232455d82b90b2a 0x2c46a887f119e) (w 0x2e094827504f2 0x2064678a2710fd 0x2864678a0d1175 0x20bc2ca82750101)))))) (q (q (q (q (q (w 0x2324467806304f2 0x4a600587f10f82 0x233c0058b790fdd 0x6d609488491192) (w 0x1b920dec84510b5 0x227402288b115f2 0x212400587ef0ec6 0x6d441788bb0252)) (q (w 0x14b4247868883e3 0x9b442d80450456 0x20bc2bc81f1016a 0x2c3f488c9036a) (w 0x222a0dac1291092 0x1f0403181b50142 0x23542cb800b0fe2 0x227a050c8c9119e))) (q (q (w 0x20bc13f887f056e 0x21243cb881314e2 0x20ba0dac8cf11aa 0x6d44678a710506) (w 0x212400587ef0f2e 0x23020dac8c90252 0x144c19888e51152 0x226c026846308ca)) (q (w 0x165c0fa826d127e 0x7c6467884911aa 0x23540f88105129d 0x1be43cb81b50012) (w 0x2324094800b0fde 0x14b453340a18142 0x9b442d822b008a 0x1f040318081105e)))) (q (q (q (w 0x212446a85970fe2 0x232400587ef0252 0x11605088a7119e 0x9a413f828910b5) (w 0x2c3f780450502 0x1b92022c1291092 0x29c44174063913e 0x2dcc06b80be8103)) (q (w 0x232446789610b2a 0x212400587ef0f2e 0x202050c0450252 0x114050888b104e) (w 0x1fbc3cb81291092 0x2e46788c90016 0x7d2022c65f12c9 0x2a040c00b0c62))) (q (q (w 0x2354050c0910c62 0x235411e840e817f 0x2bc433181f481af 0x416022856d181e) (w 0x9d413280b30e01 0x15b4607800b1092 0x1160828045119e 0x20bc46a84c501ad)) (q (w 0x216c46780451182 0x15cc005863104d2 0x18bc2b980810c5e 0x18e413a874e8103) (w 0x2c3188265008a 0x204424862f0ae6 0x2ce26880f68103 0x69c17080a50531))))) (q (q (q (q (w 0x1d64371869d11fa 0x50c1e4841f0eae 0x257c25985450bee 0x172c3cb87c10e1a) (w 0x14943f787f10fd2 0x21c41538c5711ba 0x18e410a85a50a56 0x21fc467800b0b0a)) (q (w 0x20bc282838111aa 0x20432f86550cc6 0x2a022c0451182 0x1c4a040c5ed0c72) (w 0x204438882f04ea 0x7d41268778814b 0x21c42f6863f014a 0x12ac66c40818102))) (q (q (w 0x2c0408a60814b 0x1c2c13540818bda 0x27a453b87750c36 0x216c03e835f02da) (w 0x1c2442440d7914e 0x3de14082751026 0x35c30c861d0f4d 0x222a06bc85b114e)) (q (w 0x2d0a07bc85b01ee 0xfac082c2030b5e 0x180c007852b138e 0x9ec13a881310fe) (w 0x222c417826510b6 0x12ac15a88c1008a 0x24446a803d1162 0x6d644e8081119e)))) (q (q (q (w 0x9bc0f8c7c910b5 0x52c29589350f26 0x11441786030816 0x212401e82b51182) (w 0x233c32f8973036a 0xe143e141b58102 0x24ec36c87a1070e 0x21fc42d82b70786)) (q (w 0x24446a828104de 0x20bc0a580451116 0x233c49488c10a56 0x191a0fac1b50102) (w 0x92c3f6804d0d56 0x21fc43882b70c72 0x1bfc3f882690eee 0x5b43ce890910b6))) (q (q (w 0x3c198897b126a 0x222c0fa881306fe 0x235449488c1008a 0x233c0da814b0122) (w 0x7d641788490102 0x1db2101c96d1269 0x1bdc485820b83d6 0x82a108c35f0df6)) (q (w 0x90c11787370f42 0xcc42f488b10422 0x9a443f82b70406 0x2354282800f01ae) (w 0xd7c295814b0122 0x233c49488c1114e 0x1e8437b8c828407 0x216c07b87c310fe))))))) (q (q (q (q (q (q (w 0xd7c101881304de 0x21240a581f5114e 0x24a4460809111aa 0x20bc04088cf036a) (w 0x2ca07bc0451116 0x1fb44a640b38862 0x13bc3d088710c72 0x2cc0d683550f86)) (q (w 0x9d443f81d70a56 0x216c13d881301ae 0x24a446080f704ca 0x24432f88d5036a) (w 0x1144458081119e 0x25444044045905e 0x23043e1834f0f42 0x235402282750276))) (q (q (w 0x4343e140818122 0x21241428a831182 0xd54417885b0102 0x11ec26f8a3c8103) (w 0x1194026809b00e6 0x1e2c3e18379069a 0x1d2c3a389210d7e 0x233c20e838d0e82)) (q (w 0x11445d83550102 0x20bc409888b001e 0x11f408080f48103 0x2dfc22f40f588f2) (w 0x20607a8081093e 0x2c31b86310d81 0x27c08c887f1506 0x1341c5874b0d7e)))) (q (q (q (w 0x117c23183311316 0x22ec4458813093e 0x28f446740f586aa 0x11ec43f84df1506) (w 0x26c04f80730232 0x1344c586bf0f16 0xe2c231874b0e8e 0x222c409833107c2)) (q (w 0x2baa07bc3551176 0x2502086c41d1502 0x4ec67541ad9506 0xddc04f88490d76) (w 0x233c0d6887f0232 0x13446a88b1021a 0x117c23284db0996 0x22ec1aa80f501ee))) (q (q (w 0x216c445800f008a 0x3d6040882f1026 0x11f40808ca3155d 0x20604080f508f2) (w 0x46404f89b113a1 0x99446a887f1092 0x11445d8091035a 0x20bc4458813001e)) (q (w 0x13422f849f0102 0x43446a40f588ca 0x2c31b88b10c62 0x11445d80f5119e) (w 0x20bc4458813001e 0x1344e040f586aa 0x1d0c231896b0dee 0xd340a5838b07c2))))) (q (q (q (q (w 0x204c00782651092 0xcc41aa882f1116 0x3d604080f50652 0x3de45d8993119d) (w 0x143424f84bf0d81 0x1ae43c480f70122 0x9a443f811914e6 0x11f423c807309be)) (q (w 0x11445d808101ea 0x20bc4458813001e 0x24f45ff824c8103 0x3d604888d5113a) (w 0x1a5c60581e9041d 0x106435886b511fa 0x143401b808507ea 0x27c66d838b162e))) (q (q (w 0x1d0c3c3811314e6 0x3c35b86d90e3e 0xfe419a40858232 0x17d401b81e90286) (w 0x3b4519899d15ee 0x16ec0898a73013e 0x1afc37086870f7e 0x1d2c3a2896b127a)) (q (w 0x180c6318b170e86 0x222c00788cf083a 0x21fc45d8119113a 0x14ac08240379026) (w 0x22744458603139a 0xf445882b507d6 0x216c1f280651182 0x22ec44e888b001e)))) (q (q (q (w 0x10ec46a881310fe 0x11441780370122 0x3d404240ed8102 0x10ec07682510c06) (w 0x21fc01b809111aa 0x222c4098469105e 0x20444e80451176 0xda042c269006f)) (q (w 0x8ac17b40378d4e 0x21442d8037047a 0x201201bc081008a 0x29343f7808193de) (w 0xdc13d8849056e 0xdc13d804519e6 0x2c3c18700810b 0xdc0428b4c81db))) (q (q (w 0x18e46794037817e 0x28ea05fc27b010b 0x2fa07ac8c1007a 0x20205fc00b008a) (w 0x1fbc140887f056e 0x24446a8cf3149a 0x11413d8849017e 0x1ec03e82ec8103)) (q (w 0x1ee15b8a7315a2 0x20bc43f825b10b9 0x177205fc88b1176 0x233c2d287831536) (w 0x1ed4460410591aa 0x11b2086c35506be 0x43431b8ae3091e 0x20bc0228631020a)))))) (q (q (q (q (q (w 0x1ba44458037114e 0x89c0138534821b 0x2e6409c86768227 0x1a64379821b056e) (w 0x7842d785b10d2a 0x23042b38b968273 0x301c0b08139148e 0x1bf460281950322)) (q (w 0x17b4086879b0dbe 0x52c31888d5020a 0x3c01b88a7008a 0x20bc04088131116) (w 0x78c04b807a820b 0x1a1c2738cc70ea6 0x1fcc3fa86b90f1a 0x46415b88e70fde))) (q (q (w 0x8f400788bb10fe 0x41a03dc8d5105e 0x241c04e824305b6 0x19842c3807d0456) (w 0x1bfc0ca820700f6 0x1e7447886bd0dc2 0x52c4cc87930f36 0x232404888d50fda)) (q (w 0xdc45381050016 0x204c445800f008a 0x3d203dc82f0102 0x1d7c37a899f00ca) (w 0x227452883d50876 0x2354453888b1176 0x230413280d680cb 0x20bc04088131116)))) (q (q (q (w 0x35e01b807b1092 0x4ec46785a5017d 0x204c01b806501ae 0x235403d88490102) (w 0x212413a80450142 0x18dc005403780f6 0x1ee4aa87ee80cb 0xf32040c03d0849)) (q (w 0x2b8c24786d7131a 0x229c42d887f1176 0x329c40240a19026 0x18d446a861f0fde) (w 0xad421282dd10e2 0x204c45d889d007a 0x20bc0b6887f04f6 0x14ac13a826510b6))) (q (q (w 0xe8a05fc0451182 0x253419887a111b2 0x4a43f688cb0ae6 0x1b0206bc8d50a56) (w 0x18d431c80d70c76 0x20bc0b6827b002a 0xdc460826510b6 0x233a05fc0bf008a)) (q (w 0x2354390809115ee 0x1fac1a78b350e0a 0x99413d8813017e 0x230402288bb105e) (w 0x28205fc27510fe 0x35e022827b0c6e 0x35c094813b0e59 0x2fc13d80450142))))) (q (q (q (q (w 0x4ec46a40a184ca 0x35e13d840d0122 0x2fc06b82750141 0x3b446a40a1806e) (w 0x233c41780a11092 0x32dc05fc00b0c62 0x2840424037806e 0x1a2c2a54085808a)) (q (w 0x14b43f787970df2 0x2144648aad025a 0x235415b882f0296 0xdc43f80bf0122) (w 0x194a042c0a11092 0x262442d861d04de 0x21444e843b06ee 0x2fc04888d5056e))) (q (q (w 0x11445d803710fe 0x20bc05088490296 0x11603d8aea806f 0x1ee06180c7013d) (w 0x216360864511a9 0x25ac47a86310625 0x1f6437b8b1d13c2 0x21fc43888d30c4e)) (q (w 0x17240d081ee8143 0x258c1068bf505be 0x28205fc7e30d0e 0x1f6437b824500a6) (w 0x21fc15088d30c4e 0x292c5c3405390e2 0x21fc15088cf184a 0xc44029889d10e2)))) (q (q (q (w 0x232431a884911a6 0xfbc68440538c62 0xa7c1308621017e 0x8ec127885b0ce6) (w 0x114c5ea82330472 0x1e540a0887f009a 0x1f7c3e085950a5a 0x28619c87e30d0e)) (q (w 0x1a2205fc41713fd 0x35e29880c38472 0x2b92076c4e50221 0x269449e84570142) (w 0x188c250843d0fb2 0x18cc45880531176 0x234c467863510e2 0x2e8463681988143))) (q (q (w 0x245c50885f1063e 0x1f942a98393162a 0x233c2ca88c106f6 0x242c3e088c90a5a) (w 0x204c24f8ade81eb 0x41646b845f11ca 0x41e1b48afd0681 0x2b8c38c89ab088a)) (q (w 0x3d42a78105114e 0x1ca43d5899f0f1a 0x1f643ef87d70fc2 0xe0445d8623017e) (w 0x227446988cf1162 0x26b418983311192 0x21fc46980a10c62 0x1a42050c63300a6)))))))) (q (q (q (q (q (w 0x3dc25384e50bfe 0x282c10981190452 0x21fc467888b1176 0x3de13b881281eb) (w 0x165419d885d01ea 0x18c445888c90626 0x1f043ec896b0c66 0x188c3f0878d0fbe)) (q (w 0x28444588cf00a6 0x1cf446a405391a6 0x2ac456b40a180a6 0x1f644a88c571176) (w 0x235443f88d30c46 0x17da029c0530142 0x33a2050c6231272 0x266c2a240f58a5a))) (q (q (w 0x234c46a85a501ea 0x254455888b112d6 0x169445d89c50fb2 0x16d207ac8d5119e) (w 0x1f644a880f50876 0x233c46a85a5138a 0xfc412f885a81eb 0x436138882e820b)) (q (w 0x41439584411836 0xce442485470d2a 0x1f644b58545113a 0x52408641058c46) (w 0x1f644b58547020a 0x212402988d30c46 0xd040c48d0e820b 0x8dc03a873504ae)))) (q (q (q (w 0x204c0a48c1b0d2a 0x23c41388273105e 0x216c22686230fae 0x404049410d84be) (w 0x229a049c8e51262 0x9c43e1809313d2 0x222c139800d1026 0xc84199831d049e)) (q (w 0x97c42d810d0636 0x22ec42482cf020a 0x1f7c48580f500a6 0x5042a287d7133e) (w 0x188c3ec896b0a8e 0x2302080c8cf11a6 0x11141c988a71262 0x1cc087850715b2))) (q (q (w 0x1074445809b013e 0x1af43eb899f0fbe 0x204a082c6230fc2 0x1194026810504fa) (w 0x1cd4198844d0682 0xea082c41d0d2a 0xee1cf83a706ea 0x227447a8a9517f1)) (q (w 0x10743478011020a 0x20bc10e86910d2a 0x4040a58145029a 0x1f0402983011176) (w 0x25ac2a285470fbe 0x234c46786230fb2 0x8dc03a82568203 0x212433b825f10b6))))) (q (q (w 0x85c5e281430312 0x46c350802d0de6 0x28462980e503ca 0xf2458a89ab0a22) (w 0x40400f83cf066e 0x1f0402983011176 0x1e343eb88f10fbe 0x25ac2a385450fc2)) (q (w 0x233c46986230fb2 0x2f1413988488203 0x204c01686f3042e 0x142c08a810b18a6) (w 0x1f843c683010a22 0x17bc05081e50036 0xb631187df0f82 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(3,981886984288174235),(4,9187559536327413899464),(5,16712073450),(6,959373385405841557),(16,224855228514332),(17,138554371817629),(22,3914804669150418796087636505788445),(24,42540164200561700643981368677119492245),(27,2039976),(29,74961481458399576199823496),(30,136904634491092),(33,126033542186047456325828627),(34,4612194981816639905828),(35,102265185853589),(36,1044962121572991129),(37,132506654793897),(41,136355549806784),(45,12544222866021097578525),(48,693329840980653572514457526280),(49,15533280022930232148021),(50,16712073435),(52,959378882359926933),(55,136905372737705),(56,995405482033348757),(61,1261041432714747912),(63,3813849393540736320832597240708246112265551900),(64,1121522765280321629),(66,1711506411900059708),(67,1878059873988960291),(69,7158160948402228273300),(70,968380583385489559),(71,968380584794800279),(72,16980582641),(73,8523364146486831243416),(75,123157383282747),(80,544997684567212080),(82,129201005633621),(88,52174369245524134358627785199549923346),(89,633898146196740694758883819672),(90,75264487753124319992651945),(91,11584848046354197815322),(92,13355929156956256428111),(93,1396221441560993830),(95,544997684500242511),(97,1860040527677186083),(98,1697925783357997085),(102,105563922063512),(103,995412629060599956),(105,864795043109781656),(106,77379554490082915851157656),(107,227054654545955),(108,11437373184502000967718),(109,1067474619869798548),(111,3568263526443607643281464705391200399272402962),(112,1396146124410331167),(113,12618009845614806229017),(115,13578415989046484197455),(118,12986944727088863125535),(119,28714792440736857998065692),(120,126940679326662691903455254),(121,1603350193397997645),(122,138555110064352),(123,12148088856),(124,72846488539946320928448670),(125,1121524965176991913),(127,5132046388157991830479959915593896),(128,9150666047623057391644),(129,9445737374571684036767),(131,252565158334463871949644275778),(137,4827797864399374831678445520765096),(142,14315105781949426548764),(143,1117025214511505577),(149,1008923427405570206),(163,120960574849045),(168,8560329676834253070472),(172,130303403532450),(173,9445818463005819003055),(174,8781713157803979694253),(175,1080992567658086521),(177,15385543878074022903844),(181,1612347497383321641),(185,1324112719359836199),(187,1585320401255915597),(188,9335115474518916210876),(189,71032915225967506482290846),(191,8781695141206379913374),(192,819750801170038951),(193,32342123319908009335046172),(194,9335115474518916210869),(201,26297014565956549695709207),(206,7139687984254186013068631975624729),(210,33070154573203964195338958588485237834499903291426),(213,4888650045273936100141338100850856),(216,1058459173606678686),(217,8892389116999288594608),(222,1896115505258446901),(223,208915598319661),(225,487343506080444590341741575926080321323026),(229,15680214383551335211049),(235,123709353795741),(238,1153060608667254845),(239,544971292999606294),(243,6369414459848786694579663816376346),(245,1612345298024710191),(246,1396176911071592495),(248,1860086708239482933),(253,873787398487720084),(254,1783477685348655150),(255,13577312605488443564073),(258,8560329698827103183043),(260,96717644530287048156061721),(270,7464206541236642162910255657558044),(276,106394327572159028538343449),(287,126035128889809657284673589),(292,940902137525071708801393852509),(300,9335137998564702724284),(323,614082641869839596455638401188),(329,11363577201007505350685),(333,52177918696914427649436388845980712978),(340,7858857964834807758884),(345,136904701567177),(346,14631469139),(350,1139547609352544425),(352,22971952030670855738851356),(353,77378779596215884910428319),(354,136905305579689),(355,11364333866226364620820),(356,1044962122244219075),(360,1139543211641413805),(361,139101912703165),(364,554663031952662717140528529433),(375,127558852665547),(376,563016481123344475),(380,105565935583414),(382,136904768651433),(389,6862999509877695881236),(391,12214296627),(392,12483723315),(393,195729177788484),(403,128451984265228652957433923),(407,1040442578087477443),(417,8560329694428586860680),(419,105565599539261),(424,131957099798596),(425,102812726566997),(430,13208364209366475857993),(434,382843905034723349),(445,128658296414319),(455,14314907612571175788578),(457,1914091971288031279),(459,9445818460807668277424),(460,633901773564549390001686151337),(462,1878057675569782834),(464,70126220865768382243831944),(474,114856586948539145317204093),(477,1053954476615459010),(482,3763424048353619796005),(489,129661279064764051601571908),(491,13624737989),(495,633898146676441619514552549552),(500,109411845445267746617696335),(509,1040449724912836771),(531,544994384891535410),(534,8301994212603360493704),(541,138553499222109),(546,1540282755446251587),(547,213860850753570),(551,14021128846213328314451),(560,114855812059152071080288309),(565,77380144857966264442167465),(567,1540281106178498585),(569,12617996332615760011289),(576,1612347497383510054),(583,14631485523),(585,12765570287955625025562),(589,911231467481445197567542747164),(596,1531273906789957709),(601,1603350193733214249),(608,29017651170518961221894172),(619,139103322218668),(620,139103053717676),(637,195719647174733),(638,8634085138375918829601),(640,33852800929542432855785502),(644,68727597785124),(652,72846451614928575923609761),(666,8781713157804114108586),(667,1612349146650714147),(670,15385075500416389234738),(673,118790096345335697382801426),(682,123709488029855),(685,633898146602663654818626011310),(689,229253879078947),(701,4612172442925231693850),(726,1711436585461260333),(734,138554573168874),(735,145690525548574),(736,195720250826797),(744,1612347497383387183),(749,132507192090782),(750,76170591758913508307820617),(752,132507192058014),(754,15385147566257502584885),(755,1531994),(765,13208377722364716572713),(768,99517682000020),(769,14228717637),(772,1603410125640269892),(819,878301993499820183),(822,1540282755446284355),(823,213859441066002),(825,216058464321554),(826,26374594578),(827,218257487577106),(828,220456510832658),(829,220457182003228),(830,224855362748446),(831,37783101322573159217193033),(833,3481897),(834,8228207231359444517015),(835,3547457),(836,227055728476210),(840,213310356422684),(841,167680623869980),(842,217708402933788),(844,222656205258780),(845,130869835760325128897200163),(846,213860246470686),(848,217708537167902),(849,124825206806384765433315395),(850,129660910084843282132140099),(855,3350805),(857,3252503),(862,3514649),(864,138553499271261),(866,563016479982395465),(867,8302025743298779947167),(868,12101392913613734617113),(869,231453774987314),(870,76472491149953675489099928),(872,29621708116834919939194900),(873,2679077),(878,1711436584052072507),(881,3186987),(882,16711491608),(885,13577312603837364035625),(891,3416373),(892,3449141),(896,1925178),(898,3449143),(903,3416379),(907,3187007),(908,1540284404982276166),(909,633898146602654643219580125360),(910,120960574922953),(914,32644613074284487991795737),(915,3383643),(916,3416411),(917,229254751731762),(919,1612350795918270511),(921,120960574906568),(922,3252549),(924,3187015),(925,179775386009630),(926,16107151469),(927,1603340298128564265),(931,3481929),(934,3187019),(944,544986138151632969),(946,4612100385331395133472),(948,4464553468634677567541),(949,767590531287221683572158758999),(953,1387144423317872681),(957,1603340845535633449),(958,4612172440176049930260),(959,544964695325745172),(960,1711436585461358651),(966,3514721),(970,66527702040612),(971,3449189),(977,11437373174605591011353),(978,14020579443897663463516),(981,3416427),(984,3187055),(989,139103255052383),(992,3481969),(993,1612415122651021382),(997,1612349146651091011),(1002,123709488226505),(1005,4464548966684787482649),(1006,195728774242372),(1011,1396146124410462255),(1013,11438017259179817222312),(1014,15704498285),(1019,132506654990537),(1031,11585118260682169860122),(1040,12986944728738532925465),(1043,139104932667561),(1052,12544200348022960726045),(1056,77380587593332631518388400),(1073,1085494518219350169),(1076,136904701542569),(1078,11585118262331840045098),(1079,136903896236201),(1088,12027664488512367419461),(1094,12544200348022960529433),(1097,544989436484968501),(1099,11363577188362450542617),(1105,563016479579480093),(1106,195720250949668),(1108,195720318345284),(1113,77380144848943669944098985),(1115,77379849651506592546889925),(1126,127008492937423),(1128,102266796671027),(1131,117111143178393),(1133,66527030820914),(1135,11437945196087818256446),(1136,215509513912350),(1138,127008492937417),(1139,1711436585125814325),(1140,1711436585461358645),(1141,66527366266918),(1142,66527836299302),(1143,127558852419759),(1144,3383607),(1145,116556621914203),(1146,3136257270044453732370),(1147,2804202360970796040210),(1148,25692477869176789232009237),(1149,8892344074403931758751),(1150,216059135492124),(1151,1085482422651699358),(1153,8892375605648972603550),(1154,11437445230550093021225),(1155,11437373172956055093273),(1156,3481957),(1157,3481959),(1159,5192893617573557325527650999599297),(1160,1044962122110001350),(1161,1711436583984865309),(1164,1058473471284469929),(1166,195720318345252),(1167,1603335349118509092),(1169,29621892683360896285057049),(1170,1387177408666705956),(1171,77380144848953015792959657),(1173,12953395254),(1174,1540287703517159503),(1175,8892393616748611903657),(1176,127008023060630),(1177,13909205359683929710617),(1178,195719982514212),(1179,1711436584387829820),(1182,3416405),(1187,3407993),(1188,3121273),(1189,544982289659494420),(1190,1878118150991347810),(1192,3416445),(1195,68727597662268),(1196,120960574922947),(1198,4612100385330925314068),(1199,1603350194404778020),(1200,231461425324085),(1201,3449209),(1203,4464440851152175808532),(1204,139104396091548),(1205,3416421),(1210,8781690621113876734121),(1215,196819494158374),(1216,544997684701651024),(1219,11584929111147557642266),(1220,4612100382582012002340),(1221,569517405213673166895515369621),(1224,8560329704325131124887),(1225,12987016787982039982112),(1226,11585118262331840045082),(1227,13208364209366475923529),(1228,1603350194001715241),(1231,3383639),(1234,544986138151632964),(1235,12986944727639021772832),(1236,1085495069049020623),(1237,1585320401457225797),(1239,136905372631209),(1241,9445602263833278406807),(1243,10330505466592283009044),(1246,1139534415682609309),(1247,84628386433223247282774036),(1249,32342123319906909152313362),(1252,22971509232241996432949276),(1253,37782916783066031587999818),(1255,2398342472200383365140),(1256,1711436584052072501),(1257,544986138151632916),(1260,1603340847549161545),(1263,68727597834332),(1264,1387144423317872676),(1266,1387141124380139545),(1267,1441187617906663456),(1269,4464494916890578559001),(1271,208915598762044),(1272,195720251088973),(1273,114855775120615281863065665),(1274,3136320333084090449948),(1281,13577312605488510509097),(1282,1603350193397932105),(1283,959370086870974617),(1284,1751936542622244898),(1285,13577312604388260913200),(1287,1396151622572630038),(1291,195720318378020),(1292,1044962120432017571),(1293,12544222867120810532893),(1294,544989436686442532),(1298,1531277205727518793),(1300,12617996332616565317657),(1302,544983389171138582),(1303,12986944728738600329241),(1306,1387159816480661533),(1308,1612349146650828835),(1311,13208364209366475661353),(1314,2072634),(1315,1603340847884443689),(1316,14295400517),(1319,74962256302719313584382120),(1320,14363033683),(1323,68727597793372),(1326,131403384914083),(1329,12617996334815924117529),(1330,15771508845),(1331,1896135296467787826),(1333,4464548950739855573017),(1335,28412966863741869063815193),(1336,1603343596931948585),(1337,10330613566177009647624),(1338,1071984270166532259),(1340,106389641527147772022104089),(1341,218259165700130),(1342,1657393389933281360),(1343,1891580569482674205),(1347,13577312604387119996969),(1349,128656686538949),(1350,9298113881829974696000),(1351,15705358435),(1354,213860716535842),(1355,1396151622572630054),(1357,1794106),(1358,9335137999114458538165),(1360,5192893616968946841758949233229992),(1361,1711436585461309485),(1362,167680758104094),(1363,15052921508301967499330),(1364,196819964190758),(1365,72846562326919315621159088),(1366,16913350765),(1368,1711436585126076507),(1369,13577312606038266601520),(1371,22971951976621062603735068),(1372,14899929159),(1374,1540282755714834502),(1376,11363757328498918924313),(1378,1711436584387518493),(1379,132507057873052),(1380,963886874597425235),(1381,68727597793340),(1382,8560329699926614810820),(1387,737338),(1392,1396149973305188390),(1393,123159933796447),(1394,2072682),(1395,1531274456545771597),(1397,1711436585461620827),(1398,22971951954095916701679640),(1399,2072675),(1402,27505866598602031528951835),(1405,27506124907062259125338139),(1408,762596454446149974025375604760),(1409,12986944728738533318729),(1410,178675874381854),(1411,77379554481075716596367509),(1413,1878059874593038386),(1417,1085496718383702214),(1418,1657386792662081613),(1421,544994384287326263),(1422,1387155418434150429),(1423,11806353092076055732255),(1424,990909029500231852),(1426,1342130966160039973),(1427,1603340846676647972),(1428,108209781791925588034134052),(1429,216059739791394),(1430,1040449724778659998),(1432,1085496718316200105),(1433,1085498367583903945),(1434,105565600006207),(1436,1071983718196240559),(1437,1711436583582212125),(1438,1585320401457225760),(1440,1531274456545533971),(1443,77380144848956864553558189),(1445,563016477834649641),(1447,104575662488404121520398365),(1451,128106796474565),(1452,72544109475046431921832072),(1455,1711436584387567645),(1459,1884259),(1461,1878059875398467634),(1462,752757008528521616776694628360),(1463,139103322153108),(1465,1603343596932210761),(1467,123710025162926),(1470,123709756711060),(1475,544968543817842708),(1477,1076488969238864046),(1478,810733705035440277),(1479,8892344074404200194208),(1481,1603402427918024807),(1483,1085496718383702182),(1484,1387141674135920659),(1485,1396146124410445846),(1486,229253677752355),(1487,486442641329258546),(1488,1459212463790161989),(1489,1387163115082653732),(1500,139101912670389),(1501,209463542431794),(1502,3136257265096450080786),(1505,26106159122),(1506,544994935116832809),(1507,12986944727638283100185),(1511,911217564834510601242729136175),(1512,1531274456948449300),(1513,6678460026393996501100),(1514,66527634800690),(1517,14021128846211247677481),(1523,1441187619047579685),(1526,1711436583985127484),(1527,7140240110045289810226628444880928),(1528,6815701749346197538292087801585689),(1529,1878054926387961875),(1530,1441187618913378343),(1534,1540284404982276118),(1536,99135717566478937183559705),(1545,7951516687150691082033133873602585),(1546,10330568524683647590420),(1549,2804202359321729925138),(1550,130305551278274),(1551,215509111209993),(1553,12986944728738130567197),(1556,8892344074403931758752),(1557,76473450484245342916714665),(1559,132506654728361),(1560,9445818456959444811977),(1561,544989437089194034),(1562,1085494518890553545),(1565,1878060973500547109),(1567,4095654622004349616158),(1568,120960574726297),(1572,563012082405703748),(1573,14462751801482010001480),(1574,195721459228708),(1575,66527030706212),(1576,66528037658660),(1578,113945058964857730441420825),(1579,1711436585125814331),(1580,1333091880732483592),(1584,102761830983068566870712357),(1587,36573142359167619555549221),(1590,195720317820963),(1591,1860040527677186101),(1593,1396146124611698710),(1594,792373507637297527227737767968),(1595,1711436585125765173),(1600,14020088499305101926459),(1601,11363757335096324431908),(1602,1396148323769171990),(1604,4612172461069388365874),(1606,1071984270166646959),(1608,1008908583193346100),(1611,88255385108873683681992741),(1616,123709890928812),(1617,819742003801809045),(1619,1711436585058967637),(1623,2072666),(1624,13135468945794836873261),(1625,8892398125847408255189),(1628,544988887333380116),(1629,123709353722004),(1630,10256777044239291965461),(1632,633898146676441610717519790248),(1633,1071983719337189542),(1634,123149664657433),(1637,14294949957),(1641,124835942883499305475727394),(1642,563016481458626613),(1644,1925210),(1646,1765453939111059511),(1650,66527634685988),(1656,90717830266948),(1658,93095405637093355451490354),(1661,1711473419906547771),(1664,72846562344933714600403120),(1666,1711496516295360637),(1674,9445818463006825767088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4082c4a7195d 0x2c12016c8d3119e 0x41c1a0810b0726 0x2b8c38c84450a1a) (w 0x267c3ef88bb114e 0x188c3f0878d0fae 0x16fa00ec483003a 0x27c46080110726)) (q (w 0x454410893109ca 0x13413e8813171a 0x2274657801d08ca 0x1e3435e87df1176) (w 0x2f419886230fc2 0x76417823d1116 0xea085c115013d 0x4408588130026))) (q (q (w 0x19cc45382b50d1a 0x286c1b284571682 0x20bc00e844d0672 0x24f445d814b028a) (w 0x188c3f086bd0fb2 0x46445833111a6 0x541cf8a4f074d 0x45428687bb04e2)) (q (w 0x4442482731026 0x107420b888b020a 0xcc4080802d0822 0x14c45d85470a8a) (w 0x1e343ec896b01ea 0x234c46786230fc2 0x105c271850a8023 0x7615389568027)))) (q (q (q (w 0x1d92016c26d006d 0x46415b863b166a 0xa0c13c88131092 0xdc24f827f10fe) (w 0x22ec04888d5005a 0xdc2ba82fd0986 0x11aa016c037058a 0x4cc407403b8ad6)) (q (w 0x21b2080c48b14f6 0x40461d4105964a 0x191463b870f045a 0x2492080c951055a) (w 0x40434a410b8dee 0xab432283d10962 0x42c4a88c77038e 0x1bdc12284510982))) (q (q (w 0x14fc39581c70a0a 0xab43228c7707a2 0x406116810b12a2 0x2bc01580e90209) (w 0x8b44f781e70082 0x1b9c33d86c30e1e 0xab432283d10d32 0x42c4a88c77038e)) (q (w 0x2654099848b0057 0x1914085870f10da 0x1912020c951055a 0x1bdc4a882ad146a) (w 0x4099829a815f 0x1b0c39580410056 0x71c1e8867b0a7e 0x22ec49b8c770c8a))))) (q (q (q (q (w 0x1c3c4a882ad045a 0x2bc08080af0216 0xae499862a8003 0xdc13689cf10b5) (w 0x2be13c80368083 0x2124136895d10b5 0x9fc43f88d5015e 0x3a604886c1006e)) (q (w 0xa0c01b4101809a 0x2f0c53d81f0820b 0x86437686f1028a 0x1a1c4c4830913ce) (w 0x1fa43fa82e30456 0xadc4e8876510b6 0x464424804f04da 0x41440980af01d2))) (q (q (w 0x61c31b88b10d82 0x24446a85ed1176 0x2be01b827f10fe 0x23f420985a107a5) (w 0xcc437686ef0d3a 0x279c23282190306 0xb8c17286870612 0x262402a87f30fea)) (q (w 0x40407480850eca 0x17b40c388b10d82 0x22ec08c80af1192 0x235413f887f056e) (w 0x9b442d822b0122 0x2a6a02ac0371026 0xb4231804d0082 0x204c08c884900aa)))) (q (q (q (w 0x22ec01b827f10fe 0xdc141803704f2 0x10613c8848805b 0xdc2ba802d05f9) (w 0x1060208036805b 0x25843c4827f0451 0xb401b85791116 0xbf401b40558082)) (q (w 0x15bc0408054810b 0x204c45d8037010a 0x125202ac0370506 0x1a741d980a709ca) (w 0x87410b86ed0e9a 0x29e437240818382 0x1ef43938a0b0102 0x172c19d83330f0e))) (q (q (w 0x31244a687e90b9a 0x1b0457580450cfe 0x2c2c281871162 0x14ac15e88d50b4a) (w 0x2d42bc888b083a 0x233c45d803700aa 0xb40058637005a 0xb403240819182)) (q (w 0x1cc4504885a80cb 0xc7c5d0813504da 0x1144e58c891892 0x1b0424785dd15c6) (w 0x23542d280651162 0x15422688bb006e 0x23042958081114e 0x2c318802d119e)))))) (q (q (q (q (q (w 0x18cc16c4045805a 0x464413888b083a 0x216c13f887f0cd6 0x9b43178813016a) (w 0x15402282830ade 0xdc45d802d119e 0xdc31b80fa805b 0x248c42d4045805a)) (q (w 0xdc141826d1026 0xb4037803680ab 0x123c1af805480cb 0x24460852b114e) (w 0x18bc13c856f1092 0xb4032888b006e 0x5cc6394055808a 0x2f3c36a807d037a))) (q (q (w 0x5342a188a7091e 0x233c0c380090b4a 0x1c143cb804500ca 0x2e6464187f10f82) (w 0x2b04331887f056e 0x216c11587ef0df2 0x204c13c884904da 0x195446a80370506)) (q (w 0x2124474802d00aa 0x194467803704f2 0x198c43f865511aa 0xda004c02d00aa) (w 0x29943924045935e 0x9e414188491026 0x2444e888b006e 0xad402288cf0016)))) (q (q (q (w 0x24460803d0a56 0x26004803710d2 0x1df40268a491151 0x9b442d822b056e) (w 0x169447387ef0f2e 0x209c46a8065119e 0xdc004827f10fe 0x1b540b9400b8082)) (q (w 0x299c17182570cea 0xacc45388df00fa 0x1c145be800b1182 0x1df43f7804d009e) (w 0x1694141881311ce 0x9b4467885b0456 0xadc11e818700ca 0x21fc41388d50082))) (q (q (w 0xdc016800904fe 0x2fb403187ee8017 0xadc44e886f1162 0x21fc41388d50082) (w 0x24005803704fe 0xa4650871c8013 0xaec2d786988017 0x1a62016c6450c82)) (q (w 0xb601684b1095e 0x48428e85db1a01 0xf65f7850c806f 0x59c4bf83f706cd) (w 0xd1422f40418a6e 0xe642dc82d2808b 0x13445c7404f925e 0x18e25e8ae680ab))))) (q (q (q (q (w 0x1961ef83ff0c29 0x1262b883750091 0x2332037c5e102fd 0x40c293408189ee) (w 0x2460938c28810b 0x277a053c49f0309 0x2be44e88cf0956 0x46460852b0021)) (q (w 0x14d205acca11641 0x1902074c59107b2 0x71c4e440fb8492 0x40619e891f0a8a) (w 0x1a52082c76b1141 0x125c24a8a7b094e 0x234c47688c08217 0x4463f68640821b))) (q (q (w 0x118a08ac0cb0981 0x1274571411b801a 0x67c0c1412989be 0x32f404f412d8342) (w 0x962099c11914e6 0x177c4c84135953a 0x2ccc47289310ad2 0x4ee16981788273)) (q (w 0x27434e80c10239 0x3063f38ab6813b 0x1342a4833108c1 0x47615b824b1746) (w 0xe920b3ca7b0e55 0x1a820b9c3730852 0x13744b441798d66 0x15240028aa682ff)))) (q (q (q (w 0x1630d822f0462 0x8942b580650ab9 0x8240bc813280cb 0x12343654133801e) (w 0x5e662b857b0fde 0x1d720c0c1f90301 0xf6c01841838cfa 0x334c3ab4031960e)) (q (w 0xd427b80d48323 0x9e0138aa0832b 0x66642180591019 0x154168806908c5) (w 0x85a034c12709a6 0x7942728119154a 0x128c050850b0a22 0x5dc58a85a70836))) (q (q (w 0x8ac5cd401f803e 0x67e1158bd4824f 0xc120d0c6391179 0x1f5c47882e501c2) (w 0x18420d6c7e30d0e 0xbcc18c41b58bb2 0x31b411a8252837b 0x71e4ac811a8383)) (q (w 0x24c423184f91945 0x145c30841e991ca 0x1fb462b41ef8c1e 0x116022811a83e3) (w 0x2b2a0efc07903bd 0x19da0fac5a3055e 0x15044a541f98462 0x23f462542038c32))))))) (q (q (q (q (q (q (w 0x76e11081da840f 0x91408c811700bd 0x21c443f82a118ea 0x112c37886790d5a) (w 0x1bdc21e8a7b0892 0x17e3f186870fb2 0x1f5c02f8b670d11 0x2c40bb8af480bf)) (q (w 0x232458f80ad1616 0x21fc42d82a1016e 0x12c59a8871023e 0x5140a5882f00be) (w 0x1f6438785ed029a 0x1f8c34387e10f1a 0x374095405f8c4e 0x204c041806b0146))) (q (q (w 0xa9403040a380e6 0x28c007811914d6 0x1ac4356888b0032 0xad433986791262) (w 0x10f4221844b091e 0x283c585872b00e6 0x1f6441784830466 0x1f8435e87d711e2)) (q (w 0xc042828097047a 0xea42ea858a8033 0x1ecc34a81770b3a 0x1f843c687d90f56) (w 0x2446940618a5a 0x95c38280f0812f 0x43c03c82e90156 0x10f465740a38466)))) (q (q (q (w 0x1634096858a8163 0x42c2518494816f 0x42e0c483c481e3 0x25a087c7330b21) (w 0x15c5de412b8c4a 0x32e202bc45508ae 0x14c403f412d80b2 0x7ac2e9407f8a5e)) (q (w 0x112c337838e82ef 0x626395839d120a 0x28e447583f70ba5 0x33c08d41eb82de) (w 0x5dc3e540cf801a 0x242c0411b86c6 0x82e004857c82ef 0x19a2106c0090b05))) (q (q (w 0x24145420f8012 0x85600482868423 0x4208fc009023d 0x2407a40118012) (w 0x14e004805281eb 0x17a086c0090219 0x4dc06f40098012 0x37e24e88b080bf)) (q (w 0x13a09bc4db0e39 0x15a40b9404f8cba 0x41e18e810682e7 0xc2012c0250165) (w 0xc020403180e2 0x10630d807e8007 0x22c2038c3b71161 0x131c458407f8986))))) (q (q (q (q (w 0x86e26488b08167 0x22c210ec4f11161 0x13d4458422989e6 0x8de26688b0846b) (w 0xee2122c483077d 0x120c1de42498906 0x1e24180068497 0x18f2126c48309fd)) (q (w 0x120c28142598906 0x9961178b0084b7 0x10200dc01b0935 0x86c29040418c32) (w 0x8b436842698246 0x10f45dd8bec845b 0x14cc2e7835c84d7 0x3944e1849684db))) (q (q (w 0x68c30e823b0212 0xa5c18183050376 0x2ae17080ab0532 0x622072c4a10ec1) (w 0x426129816f17ce 0x10744c984850a21 0xfb427281828313 0x720c1c511007a)) (q (w 0x1445de426f8956 0x2d3c054898684eb 0x1a52054c7290e1e 0x12dc446427994f6) (w 0x5140b7869a84f7 0xeea0d1c52d0346 0x1a4c5b6427f865a 0x22dc20383e68503)))) (q (q (q (w 0x30e0618cd28507 0xa1601a85e11671 0x974294808901a5 0x22628f8caf04b6) (w 0x56c017865103e6 0x222069c6590866 0x56c06986130402 0xbc32c86510866)) (q (w 0x345414186128113 0x984013822702ee 0x19643288bb905aa 0x2ca069c42b0066) (w 0x1d6a0adc49f17a2 0x6342fb41f38cee 0x13460a809b0a0e 0x138403e823708ce))) (q (q (w 0x1f0426f88e5114e 0x22ec3f086bd0fbe 0x24c434288e48137 0x26ac0838473114e) (w 0x97c409885b0136 0x314405f833104e6 0x14c45d83130b2a 0x11341c0884901ea)) (q (w 0x1f5c4cf87d912d6 0x26e2c287e10f1a 0xe7c1ee84010871 0x235c1ba88e5002a) (w 0x5342a3410788be 0x244423c414d8b62 0x96e1a2832e8403 0x23820ccc1991295)))))) (q (q (q (q (q (w 0x239c46a425d89ca 0xc445ea4283955a 0x9632c8024850f 0x1a82144c1c70051) (w 0x5bc5b5828b94f6 0x8cc0ef85d104da 0x21c446488c1152e 0x23c442d88131116)) (q (w 0x1f643ef87d71216 0x1a4c10c41df8c4e 0x29ec0e081650b3a 0x23c43ec896b00c2) (w 0xc1c0c481e10fae 0x23c43c686870176 0x1f8c46d82a50546 0x8cc53587d70fc2))) (q (q (w 0x232429681190c46 0x22ec409888b10e2 0x2cd40ef854f10b6 0x310443f8635195e) (w 0xcc41a84061812e 0x4d40e0c45f0313 0x18604b806103c3 0x1f644b588a51191)) (q (w 0x78404b42198c56 0xa3667288b483c3 0x26dc148c261105d 0x18ac3f086bd0232) (w 0x93c1988cf08533 0x14b414c804d08ce 0x222c13188131176 0x1840f0887f1192)))) (q (q (q (w 0x229a030c631012e 0x204c45d885b01c6 0xa6e31387d7133e 0x8da14ec4e1114d) (w 0x25c03084d30536 0x93c0ab82108537 0x8542b581508547 0x1b341bc800d02aa)) (q (w 0x77c43f4017802e 0xa6c26c8635002e 0x184269823700a6 0x18426c82a3012e) (w 0x21fc14c8812802f 0x134c04b88bb1116 0x546026801700c2 0x1f6c27284e30265))) (q (q (w 0x222c43f881310e2 0x1f8435e88bb105e 0x77e31a87e30d0e 0x13f20a8c15108c9) (w 0x269c0ef429999ca 0x93c0a0828d0532 0x1e340a8833108ba 0x944130862b0fc2)) (q (w 0x134c24f8097002e 0x339200bc061046e 0x14b405d80190262 0x232442d88710fd6) (w 0x2cd43eb88f110fe 0xcc431a88bb0c4a 0x5c131827711ae 0x18411b84d3012e))))) (q (q (q (q (w 0x134c0f040178c62 0x229c4df885a8033 0x18d4082887f1026 0x1af43eb88f1009a) (w 0x25c31280190fc2 0x9141a1824a80c3 0xd5455e88a6820b 0x340038a190252)) (q (w 0x98400a810504b6 0x267c03685690fee 0xd8c0f98420800f 0x24b42878b3d00ee) (w 0x110c5fe871901ae 0x21c4460829d0232 0x22ec43f8813114e 0x1f844cf878d000e))) (q (q (w 0x189c2f683810fae 0x5c04b8053195e 0x1e00c863500c2 0x21fc409829d0fb5) (w 0x127c11b80619176 0x1e04b8019000e 0xe543088b8b08f1 0x4f40d4819b0736)) (q (w 0x25a42bb822103b6 0x554049821500a6 0x117c09b8029008a 0x1b400c8017000e) (w 0x11f41aa848080ef 0x26404f80730316 0x20bc4608ce50232 0x22ec43f88c91026)))) (q (q (q (w 0x1f7c3f0890b0d7a 0x98402981390c4a 0x25c22f833100ee 0x5c00c8007009a) (w 0x41c2b8820080e7 0x93423f407786ea 0xdb4019802f1946 0x183c52e800d036e)) (q (w 0x15dc11081db0ab6 0x1faa017c13902ae 0xbc31287d711e2 0x5fc09c86350c96) (w 0x4dc014809700a6 0x5c00c806d000e 0x2d62017c073046e 0x60a019c0770416))) (q (q (w 0x4643ed8c550412 0x204c43888c1105e 0x1a1c31a88bb10fe 0x18943f087e30f1a) (w 0x5401985ed0272 0x8dc22e802f04c2 0x4dc00c8073093e 0x5c1c08097000e)) (q (w 0xcc40a08218800f 0x1c04b8467049e 0x2dbc03080968033 0x6411b849f000e) (w 0xdc407e824c805f 0x23c23e847b03f6 0xd1412782a302aa 0x8dc26c802f08ca)))))))) (q (q (q (q (q (q (q (w 0x5c0038b6f0032 0x11941988218800f 0x1c0358a070282 0xc2003c631012e) (w 0x136c5b7845f0c9a 0x2a00bc0071772 0x229a00cc2d705aa 0x216c40988710f46)) (q (w 0x640128016805f 0x21fa00bc0071772 0x25c45d881314d6 0x1c1668b35053e) (w 0xbc43f4019802e 0x204c6628304804b 0x64a017c7e30d0e 0x1c645fe866d06b6))) (q (q (w 0x229c45d82df09c2 0xbc40988711116 0x21fc3eb899f025e 0x25c0e38caf0c4e) (w 0x2ee426d82cd053e 0x143a018c017000e 0xa42019c41509c6 0x46405580330266)) (q (w 0x21c444588c91176 0x944166829f1026 0x1f64394870f08d2 0x1af43f186870f1a) (w 0x5c04b86270fc2 0x640188caf0c62 0x2ee409b887f000e 0x2ee426d8c41000e)))) (q (q (q (w 0x6ec0204007800e 0x110c14e80a911b6 0x22ec11981ad052a 0xc0c42d8871114e) (w 0x1c3c478899f0d0e 0x5e3ec87d70fc6 0x1c424830b10fd 0x2dbc31a804d012e)) (q (w 0x27840048cae8033 0x22ec09587d90dee 0x21fc188887100a6 0x6431a8849012e) (w 0x129c5e34007800e 0x6654788da8013 0xc61b083ab0d49 0xdaa019c22f03f1))) (q (q (w 0x2b841c682e90e76 0x1572020c10b031a 0x307429483290bf2 0x134c5b7845f01a2) (w 0x57c04b406192d2 0x12a2035c631000e 0x10f44f54073887a 0x53c369888080ef)) (q (w 0x6c0ff855101ce 0x4c44b587c11216 0xd4408687d90fbe 0x165404b86250f2a) (w 0x233c1bd88c90a5a 0x84c0a7401b9182 0xfa2047c0a1150e 0x1d5c047841f0b8e))))) (q (q (q (q (w 0x27c419c8cd30d9e 0x25ac3d587c10626 0x1f643ef87d70472 0x14b43118c5117aa) (w 0x233c52888710b2a 0x25c43f88c9113a 0xe042828007047a 0xa1a047c63500d6)) (q (w 0x23c04b88c914a2 0x2392047c635000e 0x107a049c97516ee 0xdd404940998322) (w 0x50c04c8a868127 0xcfc3ef87d70f82 0xd4431287950672 0x233c464852d0b2a))) (q (q (w 0xdec2e38093105e 0x21fc1c085050b86 0x20ba04cc8cf1192 0x1f0456681ff0ae2) (w 0x260419887df0822 0xe041a8801b0c4a 0x8f446788c908d2 0xd945c3401b90fe)) (q (w 0x212415083510f2a 0x14b404c801b0622 0x227446788710b2a 0x23c04b887f1192) (w 0x18c403580070c6a 0x1ae10e84788037 0x30ca047c43d1635 0x10f422c85490482)))) (q (q (q (w 0x215c418833d0a5a 0x25ac61a884f10a2 0x23c4384099927a 0x227442d88c9013f) (w 0x18c431a8007195e 0x5dc01340a9812e 0x151405e88f48157 0x3462c989690a8e)) (q (w 0x39e21e84ad1071 0x2ef207ec5c10d21 0x24f42e0854901ce 0x1f64117823112d6) (w 0x10f4296862917aa 0x2f45de40e78296 0x4162c989690a8a 0x1804328804d02b5))) (q (q (w 0x185c01380ff1772 0x9e32c84330ad2 0x12b440988fd1825 0x222c301845504c6) (w 0x35c11d8105004e 0x2124657843d17aa 0x18d443881cb0ee6 0x24f437b874713e2)) (q (w 0x1f643ef87d712d6 0x1414025882f0c52 0x21fc054801b0bda 0x23242968007113a) (w 0x2ef46308548804f 0x2c744fa404b8462 0x1cac2b189f10b82 0x18ac3ec896b0dee)))))) (q (q (q (q (q (w 0x21c429683111092 0x19440558bb881ff 0x11542c98261093e 0x1964445860313b2) (w 0x6c657843d0152 0x24f44b58007113a 0x4140e582908157 0x34c2f541078a5a)) (q (w 0x22cc30681f709ae 0x2a432c8577124e 0x124a069c01b0866 0x19dc57a84ad03fa) (w 0x1a92094c339177a 0x14b460d89c306c6 0x152422c84550192 0x27c421e852d0252))) (q (q (w 0x127c04440c98e7e 0x204c0ca84f700ae 0x229c131855501aa 0x20bc39f816b0192) (w 0x2ac219810701a6 0x1cac48580d70476 0x1f844b5893d0e52 0x19643ec87df0fae)) (q (w 0x21c4296887f0152 0x18d407f8caf087a 0x6c46480271182 0x18c43158007113a) (w 0x9e029801b812e 0x3f2029c29300b5 0x5242a3408993e2 0x174357875c8153)))) (q (q (q (w 0x2a2055c3ad0842 0xa054c52d0b3e 0x306c39c8a95123e 0x242c3ec896b0d22) (w 0xe220843f0fbe 0x2ef422c824119c9 0x158c54a872b0462 0x2242e0893d0a5a)) (q (w 0x279c2a3408992d6 0x14b428882070b3e 0x46443188128193 0x34e44585ed0192) (w 0xc143ab81e30d39 0x45c063803d0612 0x21fc2f680d3007b 0x20bc08c80f6818f))) (q (q (w 0x230401e81c30192 0x17b414e84e3018e 0xf601c88bb10fe 0x28bc24880ab0a15) (w 0x17b411e803d1846 0x21fc07684a1087a 0x22201cc0391176 0xce401c884900a6)) (q (w 0x1cc395845508ae 0x32bc21e84a1144a 0x1a0c485878d0d0e 0x25ac49e86f70e52) (w 0x1f643ef87e10fc6 0x2324296887f004e 0x1c44e801b1176 0x1e31880970c46))))) (q (q (q (q (w 0x97200dc27b04e9 0x80c123402789c6 0x7b461f403991f2 0x13ec13280f0807b) (w 0x14e242848b0912 0x1ac44708083024d 0x1394070850c8107 0x20e33980830157)) (q (w 0x622063c59303b9 0x326269845f0c62 0x229a069c25f000d 0x18d45728311084e) (w 0x294458d40d5995e 0x386464887110b6 0x2b22076c19f1091 0x99c41740f7887a))) (q (q (w 0x3f63ec896b14e2 0x3fe3eb8c6f1489 0x22746578635013d 0x27e464885b0192) (w 0x212431580b101fd 0x2274464852d01a6 0x27e31880c9013e 0x2b403a80510085)) (q (w 0x2e7a021c233087a 0x1d6296822d018e 0x58a056c267000d 0x10741a040b1828a) (w 0x19bc34a87310012 0x7c5ea844b14f6 0x22ec2268caf1616 0x1f7c3e0885b0456)))) (q (q (q (w 0x170453887e10f1a 0x165450b814506a2 0x27c09587d912d6 0x212431888c9119e) (w 0x2cac60f40099026 0x225c044805b00f6 0x204c004889d16e6 0x1bdc49e885b1176)) (q (w 0x51453887e10d7a 0x1f644b58595142e 0x2324467809f0256 0x20a004c8490c62) (w 0x2f54221844b00a6 0x1ca437b822b1616 0x285c0a285c10a5a 0x7e05f896b0b2a))) (q (q (w 0xcc400f823708bd 0x232445d844d012a 0x286c02488a6803f 0x22740af80890022) (w 0x29c44178009003e 0x18c446483510b2a 0x25ac49e88f10f1a 0x4ac3ec87d70fc2)) (q (w 0x212404f88bb10b6 0x3f44644009919e 0x2446780070c62 0x1a004c8490c4e) (w 0x126004801f84e2 0x2fc37580410141 0x18c4464859518a2 0xac18e863510e2))))))) (q (q (q (q (q (q (w 0x222c20e800f071a 0x1f0446780070602 0x153c47887df0e8e 0x18943eb899f01c6) (w 0x27c45d8049105e 0x26c572404190b6 0x2411e88cf0082 0x124417809f0c4a)) (q (w 0x9cc40940418a9e 0x10600380090082 0x10446085fb15c9 0x18943ef890b119e) (w 0x32bc42d8049105e 0x9d401e8a028083 0x8cc29e80d70156 0x20bc2a7863510e2))) (q (q (w 0x9ec250801311e2 0x204c49e889d087a 0x13940ce403d90b6 0x4439781c30b52) (w 0x306c628803d1182 0xce4409827b00a2 0x1cc4d2801304e6 0x1c21e84a11972)) (q (w 0x1f5c46780091176 0x1f043ec893d12d6 0x1e343ef890b0d06 0x12441786250fc2) (w 0x27c020889d10b6 0x2600480d3195e 0x270a008c6f719e9 0x9c07882970556)))) (q (q (q (w 0x17443398afb19ba 0x68c65880b90896 0x1eac3958b0b1216 0x25ac37b870f0e52) (w 0x8ac3ec87df0fc6 0x15c3fe40138a56 0x2404b402790a2 0x17642d9803a807b)) (q (w 0x66201dc0070cb6 0x1062968887067a 0x12642b87691085 0x11543b484ad0201) (w 0x24f404c808713e2 0x189c19e87d912d6 0x224c4274051887a 0x1040248051106e))) (q (q (w 0x9f40034049887a 0x61c0248cae80a3 0x1c02782670076 0x227404b803d00a2) (w 0x30ac218813a8093 0x13c02484d300c2 0xf42b580070cb6 0x215409687fc8093)) (q (w 0x39441b40538ed2 0x10f40208053107e 0x1c133803b195e 0x25c003803d04fa) (w 0x11ea020c89d0092 0x23fa029c9b30206 0x14c2f0861512ea 0x1041ba884105a6))))) (q (q (q (q (w 0x15ac00382250cb6 0xa7c0084041807a 0x1c6c1cb83db0ca2 0x279405b85931856) (w 0x18a43ec86f70f56 0x232440988710a5a 0x89432d80971092 0x18d44688caf0076)) (q (w 0x9f42b5800704ce 0x19401a85c301ba 0x10409c8c2f1352 0xf432d856b0092) (w 0x1dc4094011800e 0xee424889d0c06 0x1bdc06882c70ca1 0x2cc22087d912d6))) (q (q (w 0xec4f580590c56 0x212444e86031026 0x196c3188a8f012e 0xf4003804f0022) (w 0x2b44c586cc8077 0xec2698b6f08be 0x1c01e804f00a2 0x167447b403b8022)) (q (w 0x17043f180130346 0x9e2009c7d912d6 0xb4c12183c1028a 0x24aa01ec007053e) (w 0xe744f2844b0026 0x18a43ec86f70e56 0x204c460831110e2 0x2b9445d80971092)))) (q (q (q (w 0x18d46578a8f00a2 0x1c008803b0c62 0xb3c09a4011803e 0x3b44644013800e) (w 0x32bc318844310b6 0x7c4538097015a 0xaa444e40118022 0xc4429680e70296)) (q (w 0x25c00888c9105e 0x446488caf0c62 0x1c12f801f8c6a 0x1060a1818e8077) (w 0x173c66e85010ce6 0x2aa4482816b0146 0x19ca024c23302da 0xb9c66e850118b2))) (q (q (w 0x1e4145404f85d2 0x94c12a816902ca 0x11242258233009e 0x4e455c87c2809f) (w 0x138c027800f1116 0x22ec2f6830109be 0x44417803b10b6 0x9cc409863510e2)) (q (w 0x1c22188a7003e 0x2c0c60d8280809f 0x208409c888b001e 0x2a402780491182) (w 0x1a0c48588f10f1a 0x1f5c3f088a712d6 0x112c22487d90fbe 0x204c58d86290886)))))) (q (q (q (q (q (w 0x216c4178ae510e2 0x17b431a82731176 0xec00883010012 0x32bc04b8007003e) (w 0x23240738848803f 0x32bc008882f113a 0x15201dc631012e 0x1974328813b062a)) (q (w 0x6f2024c4d3000e 0x26f42948b770c0e 0x1244b4864f024a 0x12600384d30cba) (w 0x1bec4848aef0a91 0x1942027c14b048e 0x17044f28593007a 0x14b44b586f70a8a))) (q (q (w 0x20643fc8075128e 0x2344198804f1052 0x118c024804d08be 0x134c31a884901aa) (w 0x1a465786310cba 0xec003801f0012 0x214201dc0970022 0x15140a48bbd04be)) (q (w 0x186c119823b0a8e 0x2f54464403d800e 0x34c43880f7061e 0xec31a8caf0c62) (w 0x10c60d8b268093 0x215c297888700e6 0x1cac61a8895101a 0x35c01e801917aa)))) (q (q (q (w 0x1f643eb896b127a 0x18c41398caf0c56 0x34c4b480bd0b26 0xec0048049000e) (w 0x10f444e4019803e 0x32bc0c28019007b 0x6600f803b000e 0x2f5458d823b004d)) (q (w 0x9e31587d9127a 0x203442b804300ad 0x24f406b8027112a 0xf431587d90fae) (w 0x127c26b80d30372 0x18c41398caf0032 0x6600f803b000e 0x2fcc02b8105014d))) (q (q (w 0x2a412f884b010e 0x18ac3ec896b127a 0x21843ff852d087a 0x9cc657801910d6) (w 0x2400386310c6a 0x205a003c01f0076 0x20a440f8819011e 0x32bc00880d3000e)) (q (w 0x4c01d86310c6a 0x25c00f803b0012 0x23240a58508800f 0x2600388d5105e) (w 0x2352008c21d11c9 0x319c6274013800e 0x2a5446d8231177a 0x25ac45180f30d22))))) (q (q (q (q (w 0x188c3ec8951037e 0x14a428c8b768033 0x6200fc4331862 0x6631587d90ac6) (w 0x108c19983590711 0x84348875d0cde 0x6fc59d804a804f 0x24f44a885630e56)) (q (w 0x18c01c403b92d6 0xe630c85310a5e 0x1f6430d861d0075 0xe400c403b8c4e) (w 0x1bdc00981bf0076 0x189c3ec893d12a2 0x6604b889d1092 0x183201cc00701e9))) (q (q (w 0xd201dc4330ad2 0x5cc555803d843e 0x24447d80150bc2 0x15a40d540438ad2) (w 0x33643f640498866 0x24c404685e08097 0x10cc5a38ca0809f 0x14633285690086)) (q (w 0x26644648b4b0e01 0x20bc31287d912d6 0x14e424800711aa 0x8141fd804f0125) (w 0x11ea027c56b0866 0x29d45968b77011a 0xb242ec8b131232 0x17943ec40558ad6)))) (q (q (q (w 0x6422685050c4a 0x212408f88c911aa 0xbc445d4057800e 0x15c00388d500b3) (w 0x2354467811f0fda 0x117a029c00700a6 0x37c66c82ef1516 0x15e03f8521019a)) (q (w 0x18943ec800115ad 0x1c46a80531092 0x16ac2578a5680a7 0x186c0a3877e80b7) (w 0x1863bd8bc50662 0x7b455b8ab30bad 0x17c2031c6990f6e 0x216c11580630182))) (q (q (w 0x153c030882f04ce 0x127c66a887f0b4a 0x3d428285e513be 0x1f044b5844d0bda) (w 0x16b43eb88f10fbe 0x235431287d912a2 0x3ac1754061800e 0x1bb41298c730e2e)) (q (w 0x42c133821710b6 0x1534417861b03ca 0x2f6c27d8a7d0bee 0xafc03083cb079e) (w 0x1f0447885ad0c86 0x1f5c4b589510002 0x189443f87d90fbe 0x235466a85a513be))))))))) (q (q (q (q (q (q (q (w 0x153c00c884900a6 0x4840424053800e 0x7640ea86150bc2 0x10cc02180511942) (w 0x1f2c00240438ad2 0x7a002c52b132e 0x176a028c433121e 0x88c02880370586)) (q (w 0x7c65084d10b6e 0x1f642f28828806f 0x1fb45478625178a 0x141400c844d1092) (w 0xf2028c01300a6 0x176c306860f0856 0x24b42e9403d8cca 0x1cac34880050f62))) (q (q (w 0x2f6c0df84431226 0x257c2958b2912a2 0x1f0a002c96b0296 0x222c01e83850aaa) (w 0x1bbc01b8b6d02ee 0x244c00288fd114e 0x113418086650bce 0x1f7c48586830b0a)) (q (w 0x21c40df87d7133e 0x24d44a88bdb0002 0x257c4678a470b26 0x25ac460882f0296) (w 0x21fa002c6250fb2 0x20bc0a58005023a 0x1f644b589510dee 0x4c02980190c4a)))) (q (q (q (w 0x24ba002c84900a2 0x7e332801f1966 0x1f6442485e51191 0x141400c844d0c4a) (w 0x2c453d40378026 0x14602988c0807b 0x16c432181c50a8d 0x18e115892a80c3)) (q (w 0x1f5c29584430d12 0xf630e803c80cb 0x1a8a032c0650c55 0x9c19983590756) (w 0x2e7439582310066 0x17b42828695007a 0x18c56040278a56 0x53401340339026))) (q (q (w 0x1f7c3eb87470066 0x7c4458627140a 0x1bdc13e8065114e 0x644a3852b12d6) (w 0x14401b80050026 0x1601b8cd91092 0x21fc00087010505 0x1f644a8801f9092)) (q (w 0x1c00980050c4a 0x40d08870800b 0x141431287d90bca 0x9e408a4027889a) (w 0x190c27d81450196 0x16944ef823f12be 0x1f644a881bf12d6 0x9c467852b0c4a))))) (q (q (q (q (w 0x113400980051092 0x1628280530032 0x22013c0d911d5 0x8ac42d82670c72) (w 0x16bc25c8a568013 0x51413681a48067 0x151c55883210682 0x1c0455688c90fba)) (q (w 0x1f7c48587ab089a 0x1b9c34a87350002 0xcc01087510d32 0x25ac4a88061158a) (w 0x14ac31287d90e56 0x52c5944037800e 0x5c4086403d8a56 0x20bc495806383da))) (q (q (w 0x1a0c0048037007a 0x1f5c47887df1216 0x18943ec800110e2 0x4c02888491176) (w 0x600280530032 0x1f644a8801f11a9 0x600380010c4a 0x83a002c0070b79)) (q (w 0x1c0114009800e 0x7e0038a8c8033 0x962011c0070875 0x13e42934007800e) (w 0xde09086650866 0x79a000c001012d 0x12c43488af50dc6 0x8f4000403d895e)))) (q (q (q (w 0x25440258c5680a3 0x255c25288ba80a7 0x1a6130800080cb 0x21fa039c2630001) (w 0x21c203ac00104be 0x1d431287d900a6 0x1d443882a700ca 0x9c400040538026)) (q (w 0xba03ac87f00cb 0x189400e849f1882 0xa9c0298301166a 0xbe03a88710002) (w 0x241447e83f719b9 0xcc5af84b3147e 0x20bc3e1852b0466 0x21c4460885b1176))) (q (q (w 0x23c43ef890b12a2 0x18943ec896b0fae 0xbe0298013005e 0x3364545807104fd) (w 0x1554035804701be 0x1fb43044047843a 0x1fc22f833119b2 0xbc31287d912d6)) (q (w 0x169424f8b9280a7 0x313401e406b93be 0x4240b782a70dba 0x19459a80bb10fe) (w 0x8cc295839d00c2 0x23c434388c110b6 0x1f8c4b589510e1e 0x14c31287d90fae)))))) (q (q (q (q (q (w 0x14e028806910e2 0x55c0a98ca10511 0x14c00940718002 0x118c023845e80a7) (w 0x97c000404780fe 0x6bc124859080eb 0x222c00583490faa 0x3401884230056)) (q (w 0x1cac11d8c1b0636 0x1d7449a814314f6 0x117c34a80210662 0x12bc2c985db08c6) (w 0x315c0f8849f0962 0x233c03a887f003a 0x204c035852b0966 0x11c4608871105e))) (q (q (w 0x75c282855500e6 0x25ac4a887e1005e 0x402986250fb2 0x1a8402086768057) (w 0xfdc192803f0a02 0x95c51f872b05d2 0x5b4259890500c6 0x1ac18082330a56)) (q (w 0x216c438882f0f86 0x23c401588c10fd6 0x1f5c4b586831216 0x14c31287d90fbe) (w 0x7443f402b8026 0xac13388710046 0x8ec00d805c805f 0x35c39589d3134a)))) (q (q (q (w 0x2d7c33d80030d5a 0x8c259852b01e6 0x227445d8871105e 0x1f5c01584691182) (w 0x1f644b58951127a 0x4c028802f0c4a 0x1a4422780c28007 0x22a415881150672)) (q (w 0x1843eb8a570c86 0x1f644b5852b12a2 0x176c309401b8c4a 0x6a011c5930fda) (w 0x25ac0798a570956 0x6e29586250fb2 0x6c00e80a50fd9 0x230444e887110fe))) (q (q (w 0x1d400185050056 0x7ac54a40038026 0x1a44031872b0f72 0xcc11980610042) (w 0x14ac65385ed16be 0xe445d887110b6 0xc01588c1113a 0x242c3ec895112d6)) (q (w 0x189c3eb88f10fbe 0x149c18b80228043 0x8743328433006e 0xbe13980008047) (w 0x50c60081f317e1 0x204c50e8065105e 0x8c017888b0c06 0x2fcc3958747087a))))) (q (q (q (q (w 0x16bc3ec87df119e 0x6c11986250b4a 0x2274438885b0a56 0x1414001802b1182) (w 0x17c570401b8042 0x1844f78295052e 0x1c3c5f988f10d0e 0x1f8c062896b12a2)) (q (w 0x9ac31287d90fae 0x216c29582a70466 0x230444e887110fe 0x4c00d8b350056) (w 0x11400040038006 0x325c025891c8037 0x9c0b784470d9e 0x1cac47880610886))) (q (q (w 0x1f643eb896b12a2 0x216c29582330c4a 0xc46088a710e2 0x86009805100ea) (w 0x1a44011c23b0cdd 0x1edc39580d70236 0xb4221892d0962 0x242c00188a719b2)) (q (w 0x13ec3eb899f0fbe 0x27bc0f88781003a 0x184438887f054e 0x1f644b5852b12a2) (w 0x4c01088c10c4a 0x14403082c08007 0x9e03a885a8043 0x111c30c80610d21)))) (q (q (q (w 0xcc1aa8165145a 0x176408f8561105e 0x23c4642816112d6 0x1f644a88b5f0fae) (w 0xfcc470402b8c4e 0xa3c47e858d0b1e 0x12e4321852d03ea 0xac08887ed1192)) (q (w 0x2e6c45d82e916be 0x9c03e8233120e 0x23c44388813114e 0x1f643eb89510f56) (w 0x15a413981390c4e 0x3412013c0010006 0xae31387d912a2 0x3304006839108c9))) (q (q (w 0x2c4c646817d06de 0x15a42ec8b31172e 0x33ec43840318002 0x254401880378fda) (w 0x2400186270fb2 0x73429a4031804e 0x183c3068227085e 0x17645988b13191a)) (q (w 0x3ec2c983b50ad2 0xc431387d912a2 0xc601380090006 0x12a020c1390005) (w 0xcc62b82a7002e 0x254459a88bb10fe 0x10431388710fb2 0x10a00bc0270062))))))) (q (q (q (q (q (q (w 0x1902013c00104e2 0x336401d859311e6 0xc633280270bb2 0x199409082350a45) (w 0xd41f183a08077 0x6410f82230052 0x15a42f080f91556 0x64479803a8033)) (q (w 0x44424f8065002a 0x189c3ec89510062 0x5c1398665004e 0x6d200cc0010006) (w 0x22c6508ac70c02 0x1bc0be801b001a 0x10cc2b48205172e 0x8d448140278002))) (q (q (w 0x15a403f80570036 0x540b980070866 0x9e0348073004e 0x164c0da80490225) (w 0x323466c88f30c82 0x10cc2b485d91626 0x254401b802700d2 0xc00b86270fb2)) (q (w 0x36c0da40278032 0x6c0068ca10c02 0x15a410285d914ea 0x7ba014c0010866) (w 0x178409f8221039e 0x8d4038800b02ea 0x1fc02b81d70036 0x4219856904ee)))) (q (q (q (w 0x110c0bc8a6e8037 0x21fc46482330a5a 0x2cd442d8871114e 0xa400d88130fda) (w 0x640138277009e 0x6e0008003002e 0xa600081d7158d 0x2d40e981d10429)) (q (w 0x10cc2b48029036a 0x310410840298002 0xa4003800100fe 0x5c00c80270036) (w 0x47c001401b8006 0xc613b80008053 0x9c00b80110049 0xc31387d711e2))) (q (q (w 0x12ac4f940258032 0x25443d28025003e 0x1fb401886270fb2 0x7e00d80190052) (w 0x2c4c02488ef0225 0x10cc2b485d9036a 0xa61a38aca804b 0xa2018c8f314ad)) (q (w 0x7c01280358fda 0x9600180170032 0x18140bd815917a5 0x86c11a82290a52) (w 0x164c17c800304d2 0x456380670246 0x9401a85930062 0x64013801b003e))))) (q (q (q (q (w 0x7c10880170866 0x2bc00bc019004e 0x6e00b80388033 0x199c12485e302b9) (w 0x2ddc27c81d70016 0x239449887d5085a 0x3ba005c00106ea 0x12c45cd82551546)) (q (w 0x1f41198a6308e2 0x216c22189df00b6 0x21c445388cf1026 0x267c47887d912a2) (w 0x2c00fc6250fae 0xc03280150036 0x336403a802f002e 0x702005ccd90032))) (q (q (w 0x2c00b803900fe 0xaa003c00b000e 0x1d407080030022 0x442008c0070016) (w 0x2544008889d0956 0x2c00386270fb2 0x5c66c8004800f 0x7a400f4005800e)) (q (w 0xc00d8a57093e 0x140038593002e 0xc4000807504e6 0x1600280070b26) (w 0x1401480170e79 0x21fc3c088ce800b 0x6d40d98434800f 0x15ac11280551352)))) (q (q (q (w 0xf6c36381b08017 0x15946618b57001a 0xf5c2c88181172e 0x1764040846308be) (w 0x129445d80010016 0x140018cd9093e 0x14fc0a18166801b 0x1a5434c86f316da)) (q (w 0x16bc11982b1001e 0x222c417885b1026 0x1f7c0e4868310e2 0x189432286410fb2) (w 0x3401785ed0602 0xc002800b00ea 0x162005c94919b2 0x2b1c2db806d1976))) (q (q (w 0x466c800b0b26 0x12ac3b0888a8017 0x2c002889d087a 0x2ac576400b99b2) (w 0x16c4531850d0466 0xcc43888a710b6 0x2ac4252829d14fe 0x25444b18cd91176)) (q (w 0x1f5c4cf88f10fb2 0x3631287e10f1a 0x13ac4b38b9b0139 0x28a403e846f001e) (w 0x216c40984430466 0x21c4445882f114e 0x1af4006850504e6 0x1f5c3f088f1133e)))))) (q (q (q (q (q (w 0x2c1808cd90c4a 0x1d4000800500ca 0x360578cd88017 0x204c4ef8ccb0d91) (w 0x8041aa888b105e 0x1f7c3a3802f119e 0x2c002820d0c4a 0x2c006800300ca)) (q (w 0x1d4139801e801b 0x4006800b19b2 0x6c4074810e8017 0x2b1c1428379019e) (w 0x176404081d70aaa 0x320445d400d8002 0x2544006887110fe 0x1400186250fb2))) (q (q (w 0xf7a006c00b19b2 0x26a45cb8009032e 0x262ec856b00aa 0xa545fa8165034d) (w 0xb41198ae10dce 0x216c62b82a70b62 0x1a1c43f8871105e 0x1f8c4a8870f11e2)) (q (w 0x2431287d90fae 0x1614002800d166a 0xe001800b19b2 0x2642f86c510c1) (w 0x2443f826f1139 0x2c66c80050006 0x1a44011803c8007 0xc9a004c4b1095e)))) (q (q (q (w 0xccc1ab866d090e 0x16c406b80090a5e 0x741538c570886 0x21c443f888b114e) (w 0x1f5c4a8870f133e 0x1431287d90fbe 0xc0058cd90b0a 0x2c00388708007)) (q (w 0xc31287d912a2 0x14b427d80208007 0x44432180cb10d6 0xfc4b340078fda) (w 0x1cac2338c1b009a 0x8cc19883cf0666 0x216c3ee8c4d0a5a 0x222c41788c91026))) (q (q (w 0x1f644b5800700ea 0x32c62080650c4a 0x140888643093e 0x418080030fda) (w 0x180c3ee40019292 0x1431287d912d6 0x33ea000c0010006 0x1fb431287d912a2)) (q (w 0x4c43880010006 0x2272001c6390003 0x1f644a8811106a6 0x1f72000c0010c46) (w 0x25ac24f845f0662 0x1fb452b86250fb2 0x4c00180010006 0x12e))))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1375 92)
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
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4019,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2896⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R u92 Z1420 92),(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨(R u71 Z730 71),Z1587,(R Z2433 u127 127),Z3572⟩,⟨(R Z945 u67 67),Z1799,(R Z2697 u114 114),Z3750⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4038,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1202,(R Z2034 u8 8),Z3052⟩,⟨⟨(R u92 Z565 92),Z4124,(R u92 Z565 92),(R u92 Z565 92)⟩,Z1482,Z2330,Z3385⟩,⟨Z775,(R u1 Z1649 1),(R Z2483 u108 108),Z3616⟩,⟨Z1019,Z1848,Z2761,Z3786⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4057,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1277,(R u57 Z2074 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),(R (R Z4157 u63 63) u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1502,Z2351,Z3441⟩,⟨Z845,(R Z1715 u2 2),(R u50 Z2551 50),Z3652⟩,⟨(R u6 Z1069 6),Z1905,(R Z2804 u114 114),Z3829⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4079,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u92 Z1403 92),(R (R Z2165 u105 105) u108 108),Z3308⟩,⟨(R u7 Z691 7),Z1537,Z2383,Z3515⟩,⟨Z898,Z1758,(R Z2643 u113 113),Z3708⟩,⟨(R u7 Z1116 7),(R u70 Z1949 70),Z2839,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1168,(R u71 Z2002 71),Z2903⟩,⟨⟨Z510,Z4111,Z510,Z510⟩,(R u92 Z1425 92),Z2281,Z3341⟩,⟨Z742,(R (R Z1613 u28 28) u64 64),Z2450,Z3578⟩,⟨Z952,(R (R Z1820 u44 44) u52 52),Z2712,Z3760⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4043,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1213 u72 72),Z2043,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z590,Z4132,Z590,Z590⟩,Z1486,Z2334,Z3403⟩,⟨(R Z786 u72 72),(R u65 Z1670 65),(R Z2487 u108 108),Z3621⟩,⟨Z1031,Z1860,(R u50 Z2766 50),Z3801⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4062 u63 63) u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u58 58),(R u57 Z2081 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),(R (R Z4161 u63 63) u127 127),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2359,Z3472⟩,⟨(R u50 Z858 50),Z1730,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3658⟩,⟨(R u6 Z1077 6),(R u6 Z1918 6),Z2810,Z3833⟩⟩,⟨⟨⟨Z460,Z4084,Z460,Z460⟩,(R u92 Z1408 92),Z2170,(R Z3313 u127 127)⟩,⟨(R u7 Z700 7),Z1546,Z2389,Z3531⟩,⟨Z903,(R Z1769 u3 3),Z2679,Z3715⟩,⟨(R u7 Z1127 7),(R u7 Z1962 7),(R Z2856 u127 127),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4030,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1176,Z2011,Z2908⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,Z1431,(R Z2297 u61 61),Z3372⟩,⟨Z749,(R u92 Z1619 92),(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨(R (R Z975 u28 28) u52 52),Z1826,(R Z2749 u113 113),Z3764⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4048,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),Z2051,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z607,(R (R Z4139 u63 63) u127 127),Z607,Z607⟩,Z1491,Z2339,Z3424⟩,⟨(R u1 Z795 1),Z1693,(R u57 (R u50 Z2497 50) 57),Z3632⟩,⟨Z1043,(R Z1874 u5 5),(R u50 Z2771 50),Z3818⟩⟩,⟨⟨⟨Z425,Z4066,Z425,Z425⟩,Z1322,Z2124,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z670 70),Z4165,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,Z2366,Z3491⟩,⟨Z872,(R (R Z1744 u66 66) u114 114),(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨(R u70 Z1095 70),(R u6 Z1925 6),Z2819,Z3840⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4089 u63 63) u127 127),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u92 Z1412 92),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨Z709,Z1563,Z2409,Z3547⟩,⟨Z916,Z1777,Z2683,Z3721⟩,⟨(R u71 Z1139 71),(R u7 Z1971 7),(R (R Z2881 u52 52) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4034,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1186 u8 8),Z2022,(R u57 Z2926 57)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4120,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1452 u61 61),(R u125 Z2305 125),Z3378⟩,⟨Z758,Z1637,Z2470,Z3610⟩,⟨(R u92 Z985 92),Z1837,Z2757,Z3780⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4052,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1234 57),(R Z2061 u72 72),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,Z2343,Z3434⟩,⟨(R u1 Z806 1),(R u50 Z1701 50),(R u57 Z2505 57),Z3642⟩,⟨Z1057,(R Z1900 u69 69),Z2793,Z3825⟩⟩,⟨⟨⟨Z437,Z4073,Z437,Z437⟩,(R u92 Z1353 92),(R (R Z2141 u44 44) u58 58),Z3304⟩,⟨(R u70 Z677 70),Z1533,Z2371,Z3509⟩,⟨(R (R Z894 u66 66) u114 114),Z1749,Z2630,Z3690⟩,⟨(R u70 Z1103 70),(R u70 Z1940 70),Z2833,Z3859⟩⟩,⟨⟨⟨Z480,Z4094,Z480,Z480⟩,(R u92 Z1416 92),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3323⟩,⟨(R u71 Z723 71),(R Z1582 u127 127),Z2415,Z3566⟩,⟨Z933,Z1786,Z2693,Z3735⟩,⟨(R u71 Z1148 71),(R u7 Z1978 7),Z2888,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4020,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2897⟩,⟨⟨(R Z496 u3 3),Z4104,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u92 Z1421 92),Z2276,Z3335⟩,⟨(R u71 Z732 71),(R (R Z1609 u28 28) u64 64),(R Z2434 u127 127),Z3574⟩,⟨(R Z947 u67 67),Z1800,(R Z2699 u114 114),Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4039,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R Z2035 u8 8),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4126,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1483,Z2331,Z3386⟩,⟨Z778,(R u1 Z1653 1),(R Z2484 u108 108),Z3618⟩,⟨Z1022,(R Z1849 u108 108),Z2762,Z3787⟩⟩,⟨⟨⟨Z391,Z4058,Z391,Z391⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4158,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1509,Z2356,Z3446⟩,⟨(R u50 Z849 50),Z1720,(R u50 Z2560 50),Z3653⟩,⟨(R u6 Z1073 6),(R u6 Z1909 6),Z2806,Z3830⟩⟩,⟨⟨⟨Z451,Z4080,Z451,Z451⟩,(R u92 Z1404 92),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3309⟩,⟨(R u7 Z694 7),Z1539,Z2384,Z3517⟩,⟨Z899,Z1760,(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨(R u7 Z1118 7),(R u70 Z1950 70),Z2845,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4026,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1170,(R u71 Z2003 71),Z2904⟩,⟨⟨Z512,(R (R Z4112 u63 63) u127 127),Z512,Z512⟩,(R u92 Z1426 92),Z2283,Z3351⟩,⟨Z743,(R u92 Z1614 92),(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨Z954,(R (R Z1823 u44 44) u52 52),(R Z2721 u61 61),Z3761⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4044,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1220 57),Z2045,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z596,Z4134,Z596,Z596⟩,Z1487,Z2335,Z3415⟩,⟨(R Z789 u72 72),(R u65 Z1673 65),(R u57 (R u50 Z2490 50) 57),Z3625⟩,⟨Z1034,Z1863,Z2767,Z3803⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4063,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2083 57),(R u125 Z3187 125)⟩,⟨⟨(R u6 Z653 6),Z4162,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2360,Z3483⟩,⟨(R u50 Z860 50),(R Z1741 u66 66),(R (R u50 Z2566 50) u58 58),Z3660⟩,⟨Z1079,(R u6 Z1920 6),Z2812,Z3835⟩⟩,⟨⟨⟨Z463,Z4085,Z463,Z463⟩,(R u92 Z1409 92),Z2185,(R Z3314 u127 127)⟩,⟨(R u7 Z703 7),(R Z1558 u63 63),Z2393,Z3539⟩,⟨Z905,(R Z1772 u3 3),Z2680,Z3716⟩,⟨(R u7 Z1129 7),(R u7 Z1965 7),(R Z2858 u127 127),Z3874⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4031 u63 63) u127 127),Z187,Z187⟩,Z1178,Z2013,Z2909⟩,⟨⟨(R Z521 u67 67),Z4117,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1433,(R Z2299 u61 61),Z3373⟩,⟨Z751,(R u92 Z1620 92),Z2464,Z3596⟩,⟨(R (R Z976 u28 28) u52 52),Z1828,Z2753,Z3775⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4049,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),Z2054,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z610,Z4141,Z610,Z610⟩,Z1492,Z2340,Z3425⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R u57 Z2499 57),Z3633⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),Z2781,Z3821⟩⟩,⟨⟨⟨Z431,Z4068,Z431,Z431⟩,(R (R Z1344 u28 28) u59 59),Z2126,Z3301⟩,⟨⟨(R u70 Z673 70),(R (R Z4166 u63 63) u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2367,Z3495⟩,⟨Z873,(R (R Z1745 u66 66) u114 114),(R (R Z2616 u52 52) u59 59),Z3677⟩,⟨(R u70 Z1097 70),Z1926,(R Z2830 u63 63),Z3841⟩⟩,⟨⟨⟨Z474,Z4090,Z474,Z474⟩,(R u92 Z1413 92),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨(R u71 Z714 71),Z1565,Z2410,Z3550⟩,⟨(R Z921 u3 3),Z1778,Z2690,Z3722⟩,⟨(R u71 Z1142 71),(R u7 Z1974 7),(R Z2882 u52 52),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4035,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1187 u8 8),Z2025,(R u57 Z2927 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4121,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1453 u61 61),(R u125 Z2318 125),Z3380⟩,⟨(R Z760 u8 8),Z1640,Z2471,Z3613⟩,⟨Z1000,Z1838,(R u50 Z2758 50),Z3782⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4053,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1235 57),(R u57 Z2067 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z631 u69 69),(R (R Z4146 u63 63) u127 127),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1497,Z2345,Z3436⟩,⟨Z814,(R u50 Z1705 50),(R u57 Z2506 57),Z3645⟩,⟨(R u6 Z1060 6),(R Z1901 u69 69),Z2794,Z3826⟩⟩,⟨⟨⟨Z440,(R (R Z4076 u63 63) u127 127),Z440,Z440⟩,(R u92 Z1354 92),(R (R Z2143 u44 44) u58 58),Z3305⟩,⟨(R u70 Z679 70),Z1534,Z2372,Z3510⟩,⟨(R (R Z895 u66 66) u114 114),Z1751,Z2639,Z3691⟩,⟨Z1105,(R u70 Z1944 70),Z2835,Z3860⟩⟩,⟨⟨⟨Z481,Z4097,Z481,Z481⟩,(R u92 Z1417 92),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3327⟩,⟨(R u71 Z726 71),(R Z1583 u127 127),Z2419,Z3568⟩,⟨Z937,Z1789,(R Z2694 u114 114),Z3737⟩,⟨(R u71 Z1150 71),Z1979,Z2890,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4021,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1158,(R u71 Z1997 71),Z2900⟩,⟨⟨(R Z500 u3 3),Z4107,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u92 Z1422 92),Z2277,Z3337⟩,⟨Z735,(R (R Z1610 u28 28) u64 64),Z2435,Z3575⟩,⟨(R Z948 u67 67),Z1803,Z2700,Z3758⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4040,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,Z2038,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z583,Z4129,Z583,Z583⟩,Z1484,Z2332,Z3388⟩,⟨Z781,(R u1 Z1655 1),Z2485,Z3619⟩,⟨(R Z1025 u5 5),(R Z1850 u108 108),(R u50 Z2764 50),Z3789⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4059,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2078 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4159,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1510,Z2357,Z3463⟩,⟨(R u50 Z854 50),Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3654⟩,⟨(R u6 Z1074 6),(R u6 Z1912 6),Z2807,Z3831⟩⟩,⟨⟨⟨Z457,Z4081,Z457,Z457⟩,(R u92 Z1405 92),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3310⟩,⟨(R u7 Z695 7),Z1540,Z2386,Z3522⟩,⟨Z900,Z1763,(R (R Z2646 u113 113) u123 123),Z3712⟩,⟨(R u7 Z1120 7),(R u70 Z1951 70),(R Z2853 u127 127),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4027,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1172,(R u71 Z2004 71),Z2906⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,Z1428,Z2289,Z3352⟩,⟨Z745,Z1617,(R (R Z2458 u44 44) u64 64),Z3589⟩,⟨Z963,(R (R Z1824 u44 44) u52 52),(R Z2722 u61 61),Z3762⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4046,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1223 57),Z2048,(R u92 Z3096 92)⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1488,Z2336,Z3417⟩,⟨(R Z791 u72 72),(R u65 Z1679 65),(R u57 (R u50 Z2493 50) 57),Z3627⟩,⟨Z1035,Z1866,Z2768,Z3805⟩⟩,⟨⟨⟨Z421,Z4064,Z421,Z421⟩,(R u92 Z1309 92),Z2117,(R u125 Z3188 125)⟩,⟨⟨(R u70 Z661 70),Z4163,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2361,Z3486⟩,⟨(R u50 Z863 50),(R (R Z1742 u66 66) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3661⟩,⟨(R u70 Z1086 70),(R u6 Z1921 6),Z2813,Z3837⟩⟩,⟨⟨⟨Z466,Z4086,Z466,Z466⟩,(R u92 Z1410 92),(R (R Z2191 u44 44) u59 59),(R Z3315 u127 127)⟩,⟨(R u7 Z704 7),(R Z1560 u63 63),Z2395,Z3545⟩,⟨Z907,Z1774,Z2681,Z3718⟩,⟨(R u7 Z1130 7),(R u7 Z1967 7),Z2859,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4032,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1181,Z2016,Z2910⟩,⟨⟨Z527,Z4118,Z527,Z527⟩,(R Z1450 u61 61),(R Z2300 u61 61),Z3375⟩,⟨Z752,(R u92 Z1625 92),Z2465,Z3602⟩,⟨(R (R Z977 u28 28) u52 52),Z1829,(R u50 Z2754 50),Z3776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4050,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1231 57),(R Z2059 u72 72),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1493,Z2341,Z3427⟩,⟨(R u1 Z800 1),Z1698,(R u57 Z2502 57),Z3635⟩,⟨(R Z1054 u69 69),(R Z1876 u5 5),Z2782,Z3823⟩⟩,⟨⟨⟨Z433,Z4069,Z433,Z433⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2138 u44 44) u58 58),Z3302⟩,⟨⟨(R u70 Z674 70),(R (R Z4167 u63 63) u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2368,Z3500⟩,⟨Z876,Z1746,(R (R Z2618 u52 52) u59 59),Z3682⟩,⟨(R u70 Z1099 70),(R u70 Z1935 70),(R Z2831 u63 63),Z3854⟩⟩,⟨⟨⟨Z477,Z4091,Z477,Z477⟩,(R u92 Z1414 92),(R Z2196 u59 59),Z3320⟩,⟨(R u71 Z717 71),Z1571,Z2412,Z3563⟩,⟨Z928,Z1780,Z2691,Z3724⟩,⟨(R u71 Z1144 71),(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4036,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1191,Z2028,(R u57 Z2928 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R (R Z4122 u63 63) u127 127),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1475 u89 89),(R Z2324 u105 105),Z3382⟩,⟨(R Z763 u8 8),(R u1 Z1644 1),Z2476,Z3614⟩,⟨Z1004,(R Z1846 u108 108),(R u50 Z2759 50),Z3783⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4054,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u57 Z2070 57),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,Z1499,Z2346,Z3437⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R u50 Z2547 50),Z3649⟩,⟨(R u6 Z1063 6),(R Z1902 u69 69),(R Z2800 u114 114),Z3827⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4077,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1374 u89 89) u123 123),Z2161,Z3306⟩,⟨Z686,Z1535,Z2374,Z3512⟩,⟨(R (R Z896 u66 66) u114 114),Z1752,(R (R Z2641 u113 113) u123 123),Z3696⟩,⟨Z1110,(R u70 Z1946 70),Z2836,Z3861⟩⟩,⟨⟨⟨Z484,Z4100,Z484,Z484⟩,(R u92 Z1418 92),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3328⟩,⟨(R u71 Z727 71),(R Z1584 u127 127),Z2421,Z3569⟩,⟨Z939,(R Z1794 u67 67),(R Z2695 u114 114),Z3739⟩,⟨(R u71 Z1152 71),(R u71 Z1988 71),Z2893,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R u71 Z2000 71),Z2901⟩,⟨⟨Z507,Z4108,Z507,Z507⟩,(R u92 Z1423 92),Z2278,Z3339⟩,⟨Z739,(R (R Z1612 u28 28) u64 64),Z2444,Z3577⟩,⟨Z951,Z1812,Z2703,Z3759⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4042,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1210 u72 72),Z2042,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z584,(R (R Z4131 u63 63) u127 127),Z584,Z584⟩,Z1485,Z2333,Z3390⟩,⟨Z784,Z1661,(R Z2486 u108 108),Z3620⟩,⟨(R Z1027 u5 5),(R Z1851 u108 108),(R u50 Z2765 50),Z3792⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4061,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2080 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4160,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1511,Z2358,Z3469⟩,⟨Z856,Z1724,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3656⟩,⟨(R u6 Z1076 6),(R u6 Z1914 6),Z2809,Z3832⟩⟩,⟨⟨⟨Z459,Z4082,Z459,Z459⟩,(R u92 Z1406 92),(R (R Z2168 u105 105) u122 122),(R Z3312 u127 127)⟩,⟨(R u7 Z697 7),Z1545,Z2387,Z3524⟩,⟨Z902,(R Z1768 u3 3),Z2678,Z3713⟩,⟨(R u7 Z1124 7),Z1952,(R Z2854 u127 127),Z3868⟩⟩⟩,⟨⟨⟨⟨Z161,Z4028,Z161,Z161⟩,Z1174,Z2005,Z2907⟩,⟨⟨Z516,Z4114,Z516,Z516⟩,Z1430,Z2294,Z3353⟩,⟨Z746,(R u92 Z1618 92),(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z1825 u44 44) u52 52),(R Z2725 u61 61),Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4047 u63 63) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),Z2049,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4138,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2337,Z3420⟩,⟨Z792,(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2496 50) 57),Z3629⟩,⟨Z1037,Z1869,(R u50 Z2770 50),Z3806⟩⟩,⟨⟨⟨Z424,Z4065,Z424,Z424⟩,(R (R Z1320 u89 89) u122 122),Z2122,(R u125 Z3193 125)⟩,⟨⟨(R u70 Z664 70),(R (R Z4164 u63 63) u127 127),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1520,Z2362,Z3488⟩,⟨(R Z866 u2 2),(R (R Z1743 u66 66) u114 114),Z2594,Z3666⟩,⟨(R u70 Z1093 70),(R u6 Z1923 6),Z2818,Z3839⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4088,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u92 Z1411 92),(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨(R u7 Z706 7),Z1562,(R Z2408 u63 63),Z3546⟩,⟨Z913,Z1775,Z2682,Z3719⟩,⟨Z1132,(R u7 Z1968 7),(R (R Z2880 u52 52) u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4033,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1184 u8 8),Z2019,Z2911⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,(R Z1451 u61 61),(R Z2302 u61 61),Z3376⟩,⟨Z755,(R u92 Z1630 92),Z2469,Z3606⟩,⟨(R u92 Z982 92),Z1831,Z2755,Z3778⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4051,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),(R Z2060 u72 72),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z627 u69 69),Z4144,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,Z2342,Z3433⟩,⟨(R u1 Z804 1),(R u50 Z1699 50),(R u57 Z2503 57),Z3641⟩,⟨(R Z1056 u69 69),Z1880,Z2783,Z3824⟩⟩,⟨⟨⟨Z434,Z4072,Z434,Z434⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),Z3303⟩,⟨(R u70 Z676 70),Z1526,Z2369,Z3501⟩,⟨Z882,Z1748,Z2626,Z3689⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),(R Z2832 u63 63),Z3858⟩⟩,⟨⟨⟨Z478,Z4093,Z478,Z478⟩,(R u92 Z1415 92),Z2214,Z3321⟩,⟨(R u71 Z721 71),Z1572,Z2413,Z3564⟩,⟨Z931,Z1784,Z2692,Z3733⟩,⟨(R u71 Z1146 71),(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4037,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1198,(R Z2033 u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4123,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1481,Z2329,Z3384⟩,⟨Z769,(R u1 Z1647 1),(R Z2482 u108 108),Z3615⟩,⟨Z1013,(R Z1847 u108 108),(R u50 Z2760 50),Z3784⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4055,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1274,(R u57 Z2072 57),Z3158⟩,⟨⟨(R u6 Z638 6),Z4156,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,Z2348,Z3439⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1710 50),(R u50 Z2548 50),Z3651⟩,⟨(R u6 Z1067 6),(R Z1904 u69 69),(R Z2801 u114 114),Z3828⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4078,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u92 Z1402 92),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3307⟩,⟨(R u7 Z688 7),Z1536,Z2382,Z3514⟩,⟨(R (R Z897 u66 66) u114 114),Z1754,(R (R Z2642 u113 113) u123 123),Z3707⟩,⟨(R u7 Z1113 7),(R u70 Z1947 70),Z2838,Z3862⟩⟩,⟨⟨⟨Z490,(R (R Z4101 u63 63) u127 127),Z490,Z490⟩,(R u92 Z1419 92),(R (R Z2221 u108 108) u123 123),Z3331⟩,⟨(R u71 Z729 71),(R Z1586 u127 127),(R Z2432 u127 127),Z3570⟩,⟨Z942,(R Z1795 u67 67),(R Z2696 u114 114),Z3746⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),Z2894,Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
