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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 837765199746654370) (lf 131956025983066) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 12913148743045081579550)) (node (node (lf 1237015) (lf 3539273) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 12175328513094859710530) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 12396644407632502292552) (lf 132507192090855)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 16711950537) (lf 141304224751857))) (node (node (node (lf 368669) (lf 3309867) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 112163609419970) (lf 1585320401457348688)) (node (node (lf 118209782161559) (lf 3539285) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 5436448843) (lf 61030076801099)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 5704933395) (lf 141303419363565)) (node (node (lf 56628003282983) (lf 117660227125306) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 50033349713947) (lf 3195139))) (node (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 118210990497987) (lf 811075)) (node (node (lf 10268893333) (lf 3408225) (lf 10268893333) (lf 10268893333)) (lf 103366241058964) (lf 14832738501) (lf 7315742765)) (node (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 14832804037) (lf 811091)) (node (node (lf 819750800968704162) (lf 136352327729216) (lf 819750800968704162) (lf 819750800968704162)) (lf 35738356162593) (lf 53332555767885) (lf 3195149))) (node (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 1477220814650114056) (lf 1892455)) (node (node (lf 981886983952629915) (lf 3506535) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552431766) (lf 14966989007) (lf 139104396091565)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 15101255893) (lf 2072795)) (node (node (lf 128104984289447) (lf 126458065109076) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 123709890928845) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3522851) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 126458870415456) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 10773132750418941878306) (lf 109963377180726) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472877) (lf 1117015867253227720) (lf 141304224686273))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 1966192) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 15101321437)) (node (node (lf 963857191877664914) (lf 3473751) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464596172608782372) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 6107586627) (lf 141303419363537)) (node (node (lf 10846928735012546469922) (lf 128655343566906) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 11732412989545260630046) (lf 12765570287405265141786) (lf 3326211))) (node (node (node (lf 3422740499) (lf 3391803) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 127008023060679) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 5436465227) (lf 7584194637)) (node (node (lf 53330676293657) (lf 128653061865496) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051482) (lf 1761367) (lf 2039929)) (node (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 68725987057693) (lf 3326221))) (node (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126824) (lf 14027399367) (lf 1612349146650951718)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 16040714443) (lf 1135037413930401964)) (node (node (lf 2886000675) (lf 1376296) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 15101255881) (lf 1794235)) (node (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 139103322218653) (lf 3227927)))) (node (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 5167980613) (lf 1008928926708973774)) (node (node (lf 10256632915856673923090) (lf 3244369) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 120410416439491) (lf 1117024664621465800)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 101717107974313) (lf 132506252353741) (lf 1076488969238724782)) (node (node (lf 99517413531813) (lf 128655075131446) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 1117015867253129368) (lf 141303956119745))) (node (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (lf 3288719403) (lf 56630151028807) (lf 15101305041)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 7315628109) (lf 15906726059)) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 51132995625029) (lf 132507057660081)) (node (node (lf 127004935774371) (lf 1523770) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 53332555817037) (lf 3482023))) (node (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 127008023109831) (lf 7315677221)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 5302214727) (lf 8389501005)) (node (node (lf 106113677910169) (lf 1245208) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 12617996332616565440534) (lf 25233924152)) (node (node (lf 10920688686960707141640) (lf 128656283091016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691389105) (lf 105181121531399715726917660) (lf 3260687))) (node (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 15638012101) (lf 130857454854342)) (node (node (lf 4093878293) (lf 3244399) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 8781650092566125297862) (lf 62129856929839)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 14430052505) (lf 208915598770236)) (node (node (lf 8560118009301034123400) (lf 126458199326806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 1826911) (lf 3424537)))) (node (node (node (node (lf 110512261243017) (lf 3522857) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 1843297)) (node (node (lf 100615582834835) (lf 3391829) (lf 100615582834835) (lf 100615582834835)) (lf 31339638579237) (lf 1053955576194228418) (lf 1117024664621220008)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 1080987069898653896) (lf 1657386792662171696)) (node (node (lf 25841275035683) (lf 1490998) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244527) (lf 52233044189259) (lf 1157563658807279808))) (node (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 12027664488512367419458) (lf 15101206689)) (node (node (lf 10330428896601853558792) (lf 3342685) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 15906480331) (lf 68727060930667)) (node (node (lf 35736342749213) (lf 100065759117336) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 1531274456545771588) (lf 8892402629997261095088)) (node (node (lf 100617059360931) (lf 119859653066816) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299327646) (lf 68725718605909) (lf 3178761))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 44535120453701) (lf 195720318304292)) (node (node (lf 10404369013426501156891) (lf 3359079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 7449862223) (lf 132507057873069)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 14967038151) (lf 17249018041)) (node (node (lf 97318121824421) (lf 1638472) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171377) (lf 123709890977949) (lf 3391763))) (node (node (node (lf 117110136348821) (lf 3408201) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 62128917192783) (lf 61030076833839)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 15101239449) (lf 1711436585126035516)) (node (node (lf 58827831894059) (lf 138552827412566) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 53332690001999) (lf 3162395))))) (node (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3162443) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 12175328519692063703115) (lf 136904835915977)) (node (node (lf 14832378013) (lf 3506545) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 12396716465226540220488) (lf 132507192090831)) (node (node (lf 3020234789) (lf 1474612) (lf 3020234789) (lf 3020234789)) (lf 106115557138605) (lf 15101141145) (lf 141304224751841))) (node (node (node (lf 630813) (lf 3457325) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 1917034) (lf 12685025453) (lf 12685025453)) (lf 116561655931074) (lf 1585320401457348640)) (node (node (lf 100615985488019) (lf 3359063) (lf 100615985488019) (lf 100615985488019)) (lf 33538930286629) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 6107619411) (lf 132507192107217)) (node (node (lf 56628540153895) (lf 119859250413626) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 12765570287955625001034) (lf 3219847))) (node (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 127007083520195) (lf 811043)) (node (node (lf 10805780631) (lf 3440993) (lf 10805780631) (lf 10805780631)) (lf 846777897163456660) (lf 15906480325) (lf 68726792478797)) (node (node (lf 35736342732825) (lf 117657945423896) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 14832803989) (lf 811059)) (node (node (lf 1035923583082487970) (lf 138551351017536) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11806208975238779568176) (lf 68725987057749) (lf 3244301))) (node (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 1477224663142154248) (lf 1612349146651181126)) (node (node (lf 981886983818403986) (lf 3539303) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465886920854) (lf 16040730831) (lf 1135039063399416012)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 14430150857) (lf 2072763)) (node (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 139103322218709) (lf 3326229)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 128657893703776) (lf 3020251173) (lf 3020251173)) (lf 5167947843) (lf 123710025162911)) (node (node (lf 47832447000599) (lf 3408207) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 132505178595529) (lf 131407411994831)) (node (node (lf 95119098552483) (lf 116560447045686) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 1008923978503880856) (lf 141304224555201))) (node (node (node (lf 1679517) (lf 3244337) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 15101321425)) (node (node (lf 963870386017198226) (lf 3490135) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363464596172608782356) (lf 7315529805) (lf 13355929156955920744490)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 6107586579) (lf 141303419363505)) (node (node (lf 10847144907794660253730) (lf 131953878499386) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691405495) (lf 999920078253801626) (lf 3350935))) (node (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 118211393151171) (lf 7181459523)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 5436465223) (lf 7584194605)) (node (node (lf 10625612834976808796184) (lf 131951596797976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11584834534455803985946) (lf 47834326425623) (lf 3080313)) (node (node (lf 31339370061861) (lf 119860189937736) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421873) (lf 68725718556749) (lf 3162383))) (node (node (node (lf 10182836931263069331474) (lf 3227973) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11216124835161333678124) (lf 13490512009) (lf 131407277777063)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 14966972615) (lf 1957999)) (node (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 16711950551) (lf 138554170359994)) (node (node (lf 8560118009301034123428) (lf 1736788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 139103053717709) (lf 3277079)))) (node (node (node (node (lf 145138219417609) (lf 3424553) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315267629) (lf 1835104) (lf 7315267629) (lf 7315267629)) (lf 5704851525) (lf 1008928926708973726)) (node (node (lf 10256777031044749778962) (lf 3342673) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 129206509461699) (lf 1117024664621465768)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 132506252353737) (lf 1974385)) (node (node (lf 94569275629730) (lf 131953610063926) (lf 94569275629730) (lf 94569275629730)) (lf 9298010295745849426076) (lf 1117015867118911640) (lf 141303419248833))) (node (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (lf 3288719399) (lf 56630687899719) (lf 17248821469)) (node (node (lf 31337759301641) (lf 3440987) (lf 31337759301641) (lf 31337759301641)) (lf 103916265447589) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 51132995624981) (lf 132506789224625)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 68725987057755) (lf 3514795))) (node (node (node (lf 10403094675) (lf 3162431) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 963883583378350274) (lf 6644342821)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 7449731147) (lf 8389500973)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 1540282755446358038) (lf 25233924152)) (node (node (lf 10920724715757726105608) (lf 131954818023496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691389089) (lf 123709890978005) (lf 3293455))) (node (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 15638077641) (lf 130857454854310)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 1712209) (lf 62129856897103)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 16711868569) (lf 208915598639164)) (node (node (lf 8560118009301034107016) (lf 128657222615126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 53332690034775) (lf 3473689)))) (node (node (node (node (lf 11275534473) (lf 3162411) (lf 11275534473) (lf 11275534473)) (node (lf 90673421238059478307651620) (lf 1884262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111478853827) (lf 53332690051153)) (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 30239321546787) (lf 105565599039546) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 51133398278219) (lf 1157561459784024256))) (node (node (node (lf 1695919) (lf 3359031) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 12027736546106405347394) (lf 9445746397716005126304)) (node (node (lf 10330428900450345598984) (lf 3162463) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366442524836) (lf 14027432133) (lf 62129722712109)) (node (node (lf 53328528793629) (lf 102264782405656) (lf 53328528793629) (lf 53328528793629)) (lf 34638710399019) (lf 1531274456545771540) (lf 9445818464107209818288)) (node (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 51133398294557) (lf 3211529))) (node (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 40136939708425) (lf 195719646969892)) (node (node (lf 87421711769747) (lf 3408231) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 100949364644900102929465414) (lf 139104127639757)) (node (node (lf 864779649745649816) (lf 109962437656616) (lf 864779649745649816) (lf 864779649745649816)) (lf 33539064504365) (lf 14967038103) (lf 16712016057)) (node (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 121510733455565) (lf 3522835))) (node (node (node (lf 810733705035423890) (lf 3424585) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607913) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 53331750395977) (lf 13503521126143666798638)) (node (node (lf 29139809902627) (lf 128654940913716) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 16711852233) (lf 17249050861)) (node (node (lf 58827831861283) (lf 1753174) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 53332690001951) (lf 3244315))))) (node (node (node (node (node (lf 548899) (lf 3293473) (lf 548899) (lf 548899)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3195211) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 12396716473473078771788) (lf 132507192090799)) (node (node (lf 3557105701) (lf 102266795671606) (lf 3557105701) (lf 3557105701)) (lf 106115557138589) (lf 16711950489) (lf 141304224751809))) (node (node (node (lf 630829) (lf 3440943) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 136355548954736) (lf 15906250925) (lf 15906250925)) (lf 116561924366530) (lf 1585320401457250336)) (node (node (lf 118209782145171) (lf 3408215) (lf 118209782145171) (lf 118209782145171)) (lf 31339638464533) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 5839151171) (lf 132507192107185)) (node (node (lf 56628540137507) (lf 123157785346106) (lf 56628540137507) (lf 56628540137507)) (lf 11732417495893935505438) (lf 12765570287955625000986) (lf 3227907))) (node (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 118211393167559) (lf 7181492323)) (node (node (lf 10805780629) (lf 3473761) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 15906611405) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 123155503644696) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 14295802005) (lf 679987)) (node (node (lf 1035927981531652258) (lf 1572928) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11806208975238779568160) (lf 53332555767837) (lf 3260685))) (node (node (node (lf 46731190542357) (lf 3457347) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 1477224663142137864) (lf 1612349146651181094)) (node (node (lf 1286173) (lf 3359083) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 13893198023) (lf 1135039063399415980)) (node (node (lf 2885984291) (lf 128654135607336) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 16711868629) (lf 1925339)) (node (node (lf 101716705222821) (lf 131955623329876) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545760) (lf 123709890928797) (lf 3162391)))) (node (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 7315234859) (lf 131956428636256) (lf 7315234859) (lf 7315234859)) (lf 5704818755) (lf 122610245099727)) (node (node (lf 47832446984211) (lf 3178833) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 132506252353743) (lf 131407411994799)) (node (node (lf 99517145063587) (lf 123157516910646) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 1117015867253227672) (lf 141303956250849))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 2031736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 17248821471)) (node (node (lf 963870386419851410) (lf 3539287) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363446580124630417428) (lf 6241755205) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 102157552558725185994768402) (lf 141303419347177)) (node (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1810525) (lf 3416479))) (node (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 127007486173379) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947542) (lf 6376005711) (lf 68727060930637)) (node (node (lf 10625756967207516225564) (lf 136349643374616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11584825526706189451290) (lf 52232641372183) (lf 25233924152)) (node (node (lf 26940786647049) (lf 123158724870216) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 68725718556701) (lf 3211535))) (node (node (node (lf 10182981046451145187346) (lf 3342661) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318524526761) (lf 14027399365) (lf 128108608413863)) (node (node (lf 4093911069) (lf 3162479) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 16040714439) (lf 62129856929895)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 15101255833) (lf 2072701)) (node (node (lf 8560081976655523119240) (lf 119861129461846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 139103053717661) (lf 3375385)))) (node (node (node (node (lf 145140366901257) (lf 3457321) (lf 145140366901257) (lf 145140366901257)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 5704884293) (lf 1008928926440472734)) (node (node (lf 10256777044239291965458) (lf 3277139) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1482805) (lf 129207314800843) (lf 1080992019110232232)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 1008921229322191048) (lf 62129856946257)) (node (node (lf 98967590576290) (lf 136351656640566) (lf 98967590576290) (lf 98967590576290)) (lf 1564735) (lf 1794139) (lf 1157563659344281824))) (node (node (node (lf 148439304618014) (lf 3473717) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 56630687883331) (lf 15101304993)) (node (node (lf 18143619751945) (lf 3490139) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447573) (lf 13758980293) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 1035945575462789314) (lf 7315431461)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 6375989319) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 100066832859176) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 1540278906820018198) (lf 25233924152)) (node (node (lf 10920724719606218145800) (lf 136352864600136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744825) (lf 123709890977997) (lf 3326223))) (node (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 53331750412365) (lf 62129856897071)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 15101239497) (lf 1711436585126035516)) (node (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 53332690034767) (lf 3490073)))) (node (node (node (node (lf 13423018121) (lf 3195179) (lf 13423018121) (lf 13423018121)) (node (lf 11879686315) (lf 131957099724906) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 53332689952801)) (node (node (lf 100615985504407) (lf 3473749) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834789) (lf 1053962173398212802) (lf 59930565173291)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 56627600613411) (lf 109963645616186) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 51133398278171) (lf 3162371))) (node (node (node (lf 13825851550) (lf 3408183) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 12027736550504854511682) (lf 843875)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366442524820) (lf 14832771277) (lf 8389501035)) (node (node (lf 35736342749209) (lf 105563317338136) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 1531270608053633044) (lf 9445818464106941382832)) (node (node (lf 127005875298467) (lf 128655746220096) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 68725718605901) (lf 3227913))) (node (node (node (lf 46730922074131) (lf 3408193) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446959) (lf 1477224663142154308) (lf 1603340847549022244)) (node (node (lf 837756402579759250) (lf 3424615) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168982) (lf 14027448523) (lf 139104127639725)) (node (node (lf 1008894837821505688) (lf 116559507521576) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 33539064504349) (lf 14430036119) (lf 140754200363192)) (node (node (lf 92919941079177) (lf 119860995244116) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 139103053766869) (lf 3178773))) (node (node (node (lf 954848893111279762) (lf 3457353) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912544936) (lf 58829979607107) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 62128917192781) (lf 13503521126143398363182)) (node (node (lf 2751766563) (lf 131953475846196) (lf 2751766563) (lf 2751766563)) (lf 103916399665325) (lf 14295834777) (lf 16980484285)) (node (node (lf 10994520702001000833058) (lf 123159932829786) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 52232909938767) (lf 3277083))))) (node (node (node (node (node (lf 141841429446674) (lf 3457315) (lf 141841429446674) (lf 141841429446674)) (node (lf 1417261) (lf 1785946) (lf 1417261) (lf 1417261)) (lf 4899512387) (lf 123710025195679)) (node (node (lf 30238650343447) (lf 3260747) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 120410416455883) (lf 128108608430249)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 114912858317001) (lf 132507192058063)) (node (node (lf 3557138469) (lf 105565330604086) (lf 3557138469) (lf 3557138469)) (lf 139101174472885) (lf 16711753881) (lf 141304224686305))) (node (node (node (lf 147339658756124) (lf 3178801) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992677) (lf 138554572243056) (lf 12684992677) (lf 12684992677)) (lf 116561924391109) (lf 1585320401323032608)) (node (node (lf 118209782210711) (lf 3424599) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 5839151123) (lf 132507192074417)) (node (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (lf 11732417495893667069982) (lf 12765570287955624935450) (lf 3260675))) (node (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 127007486189767) (lf 6913024067)) (node (node (lf 12416393365) (lf 3490145) (lf 12416393365) (lf 12416393365)) (lf 31339772698647) (lf 8707854109071898132676) (lf 8389533805)) (node (node (lf 53330676293661) (lf 126454038577176) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455804051498) (lf 120960574849172) (lf 203416228479026)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 68725987057741) (lf 3293453))) (node (node (node (lf 46732801155093) (lf 3490115) (lf 46732801155093) (lf 46732801155093)) (lf 11215908654132681343016) (lf 128106595147973) (lf 1612345298024710182)) (node (node (lf 1946378261) (lf 3391851) (lf 1946378261) (lf 1946378261)) (lf 35737953558581) (lf 14966972619) (lf 1080994218401956012)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 14430150809) (lf 1925307)) (node (node (lf 128104984289445) (lf 136353669906516) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 139103322218701) (lf 3211543)))) (node (node (node (node (lf 13020446866) (lf 3227943) (lf 13020446866) (lf 13020446866)) (node (lf 3288703013) (lf 136354475212896) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3211601) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 106115288719541) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 99517413499043) (lf 126456051843126) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 1117010369560772760) (lf 141303956250817))) (node (node (node (lf 13691617436) (lf 3375413) (lf 13691617436) (lf 13691617436)) (node (lf 1433647) (lf 2064508) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 15101321377)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 7315497029) (lf 16040960235)) (node (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 1744981) (lf 132507057856689)) (node (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 53332555817045) (lf 3449251))) (node (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 127008023044291) (lf 7315677253)) (node (node (lf 32437673615379) (lf 3391845) (lf 32437673615379) (lf 32437673615379)) (lf 11437233557518980268054) (lf 7449747535) (lf 68727060930605)) (node (node (lf 123705863954589) (lf 138548666662936) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 1540282755446358086) (lf 25233924152)) (node (node (lf 10920724719606218145828) (lf 126457259802696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744829) (lf 105180088500219139439820828) (lf 3244303))) (node (node (node (lf 99516071190675) (lf 3162439) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 6241394717) (lf 3211631) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 16040845519) (lf 62129856929871)) (node (node (lf 87650737709102135901454371) (lf 105565196386356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 16711868617) (lf 208915598770268)) (node (node (lf 8560118005452542083208) (lf 123159664394326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 8265136760400524181660) (lf 3408153)))) (node (node (node (node (lf 145140367032329) (lf 3506473) (lf 145140367032329) (lf 145140367032329)) (node (lf 7315234853) (lf 131956831289446) (lf 7315234853) (lf 7315234853)) (lf 11953868503918762827842) (lf 1004422578034032798)) (node (node (lf 87421443301523) (lf 3375445) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286643) (lf 981897982156300482) (lf 1117020816129196200)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 1080987069898670280) (lf 1657386792662171728)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 52233044189267) (lf 1157563659344150720))) (node (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 56630687948871) (lf 123709890896033)) (node (node (lf 10330428900450345598996) (lf 3277149) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973625493) (lf 14832738507) (lf 7584194667)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 9150449853405433495704) (lf 51132995510293) (lf 9445818464107210014896)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327662) (lf 51133398294605) (lf 3383707))) (node (node (node (lf 84672462880915) (lf 3309887) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 1646665) (lf 195720318304324)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 7449731143) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 102265856147496) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 1540282755446259734) (lf 17249018089)) (node (node (lf 10920724719606218129416) (lf 138551887888456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691323553) (lf 139103322218715) (lf 3358995))) (node (node (node (lf 117110136316053) (lf 3375433) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 1663051) (lf 127558852591782)) (node (node (lf 85837127663781805736280084) (lf 3342703) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136297) (lf 53331750412361) (lf 61030076833871)) (node (node (lf 93469629776035) (lf 123157382692916) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899516968988) (lf 16711950549) (lf 1711436585126035516)) (node (node (lf 58827831877675) (lf 136353804124246) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 53332690034719) (lf 3522841)))) (node (node (node (node (lf 13423149193) (lf 3260715) (lf 13423149193) (lf 13423149193)) (node (lf 11611234469) (lf 136355146301546) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 53332555735073)) (node (node (lf 118208171548823) (lf 3490133) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 1679437) (lf 59930564976683)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 30239724216359) (lf 116560715481146) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 52232909905947) (lf 3187075))) (node (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 113812943986883) (lf 876643)) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (lf 101167217803412) (lf 15906513101) (lf 7315742797)) (node (node (lf 53328528793625) (lf 109961363914776) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487979) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 68725718605853) (lf 3178765))) (node (node (node (lf 46731190509587) (lf 3440961) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 12101424440460528091144) (lf 195720318058532)) (node (node (lf 981871590655615122) (lf 3457383) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167352037526) (lf 14027448519) (lf 139104396091597)) (node (node (lf 1008911880453079196) (lf 117659019165736) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860085) (lf 122060220711062) (lf 2072811)) (node (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 121510733455517) (lf 3227925))) (node (node (node (lf 954862087519248530) (lf 3490121) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 12175256455500821782594) (lf 132506789404873)) (node (node (lf 10805813397) (lf 3457393) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 62128917192777) (lf 13503516619794991923246)) (node (node (lf 3557072931) (lf 136351522422836) (lf 3557072931) (lf 3557072931)) (lf 103916399665309) (lf 16711852185) (lf 1153060608667254972)) (node (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 52232909938719) (lf 3490077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa3a9c2f30ea5 0x24cc4894a31831a 0x28ce3a3874d120a 0x1dbc51ac7af1255) (w 0x28e63e68034946f 0xd43d089230f99 0x6940d38a3b800e 0x12462488402947b)) (q (w 0x1dc251fc4131399 0x290e3638a4186d2 0x1b7636e86db005d 0x29163db89130e95) (w 0x5e432c4a479146 0x292e499883a9493 0x1d441658a4d9226 0x1e7449087be949f))) (q (q (w 0x294e0038a51804e 0x1a52ac06100d2 0x1bb4332479d8f3a 0x1f063d187c094af) (w 0x1f363e68a59804e 0x2946003818714a1 0x14ea52dc7b7112d 0x277a52ec7ad1132)) (q (w 0x296c4514a3f947e 0x29860d182ca94bf 0x234a531c08b0599 0x299e32b8a658f62) (w 0x237a534c0590a75 0x24a448a4a6b9202 0x1ab2537c8cf14db 0x95401e46ad8c7e)))) (q (q (q (w 0x239649988e494e3 0x1af43524a73924a 0x1adc3534a758c7e 0x13b45384a778c7e) (w 0x220c490886894f3 0x29f611881fc94f7 0x1e8c3d08641000d 0x29fe28e87468f47)) (q (w 0x1962540c383005d 0x104c32d4a838c7a 0x2a1e49988d8950b 0x2a26142835f0551) (w 0x207e3fe88f3103d 0x20c2545c31505bd 0x2a363a88a6d94da 0x148c2fe84370a9d))) (q (q (w 0x1f3c4888872951f 0x2a46224867690e7 0xc9c549c78f0eb9 0x153c26c8662952b) (w 0x246c3aa4a97886e 0x21fa54dc7b11533 0x2a6c40a487f8f66 0x2a7648987549537)) (q (w 0x1edc4234a9f8f6e 0x2a8618d875c908f 0x24444074aa38f0a 0x2a96480891a901f) (w 0x18f432d4aa790fa 0x10c621886629553 0x23f2555c5b30ee5 0x1d42556c9171232))))) (q (q (q (q (w 0x299441a4aaf94de 0x2ace49488989563 0x232441b4ab590f2 0xab455cc89f156f) (w 0x234c480889c9577 0x227a55fc53d157b 0xc4416f4ac18f66 0x2b161c4802e9587)) (q (w 0x1eb4563c9150e9d 0x2b2e29e8ac99132 0x2b36198827b03e1 0xfaa41cc7b51071) (w 0x2a7c41d4acf84f6 0x2b4e307855e95a3 0x74a552caa51029 0xc3c16e4a9b9536))) (q (q (w 0x2b5e3d688da95ab 0xb7a56cc3270eb9 0x24a44934adb836e 0x1dcc56fc91515bb) (w 0x80a571c75515c3 0xcc43ae4ae582e6 0x2412574c68515cf 0x2bae3a3882f1266)) (q (w 0x1dca40ac7b11029 0xc5416e4aed86b2 0x2bc628d853c95df 0xf92579c27b07d1) (w 0x100a57ac387061e 0x1b1c5414af7890a 0x1ebc48b874c95f3 0x1fe649087f895f7)))) (q (q (q (w 0x216a57ec7af122d 0x1fd257fc83b1266 0x2c0648e87f59192 0x233a581c6e1005d) (w 0x2c1e43c8b059252 0x24ba418c9291061 0x1ece44f87730f66 0xf2584c7af1185)) (q (w 0x6dc5614b0b84a2 0x2c3e2248670961b 0xb72588c1b70ce5 0x18f43334b138756) (w 0x2c5e31e8662962b 0x20ca58cca351135 0x1b7c5814b1b946a 0x2c7636f873e9607))) (q (q (w 0x1dca58fcabf1509 0x24644094b219636 0x20663da88189027 0x2a743db88d91629) (w 0x2c8e363876e953b 0x14f230fc61f08c9 0x76415d4b258e8a 0x226449488c0964f)) (q (w 0x2c1e58384649653 0x2cae29185f30b49 0xd22596c4ff0c49 0x1eac3ea4b2f86be) (w 0x9ec1f047ab806a 0xde415d47d58646 0x22ee49088ba9663 0x2002567c323159d)))))) (q (q (q (q (q (w 0x1dc23f2c7e51242 0x2cd61ac8b338d8e 0x191459bc4330cc5 0x1f4447988549673) (w 0x2cee54388cc90ab 0x228a59ec26503ad 0x297c2a74b3f9266 0x229e48c88a69683)) (q (w 0x153a5a1c9331199 0xb7a5a2c7b71146 0x2acc29f4b47832e 0x1ec4469865a9693) (w 0x65c33947b1913a 0x2d2e559891491a7 0x19c25a6c5f30c45 0x240443e4b4f8e0e))) (q (q (w 0x2d4657e874a90fb 0x1eb45a9c9150e95 0x2d5e29e889916ab 0x6b60c681ad03dd) (w 0x2d6639f82490e69 0x6d40f882490ce5 0x2d76537874a96b7 0x2a125afc27b07c5)) (q (w 0x111c3384b618e82 0x2d961c382bc96c7 0x2d9e092812f07cd 0x27ec5b4c56513d5) (w 0x2db600880bc96d7 0x16044f74b6f8602 0x15ac4e44b718ade 0x7024e6cb71139a)))) (q (q (q (w 0x2dc633886770e12 0x1ba25b9c0a70079 0x2dd6262802f0bd2 0xb6a5a7c451169d) (w 0x6ec3394b77862e 0xe2c5624b798e12 0x2dee0db81f0958b 0xb5c15f4b7d862e)) (q (w 0x12d421242d782e2 0x24844414b7f87fe 0x11f423c8a529107 0x168c06680d31703) (w 0x2e0e0fb81fb0b4a 0x2e1632b8abd0a71 0x2d544934b878826 0x195c51b88d096ab))) (q (q (w 0xaaa5c5c4131713 0xda43b94b8d80ce 0x2474560853a971f 0x2e4e35e876e9723) (w 0x1e725cac4330a9d 0x2afc32b479d8f3e 0x195a5cbc0670f3f 0x19c29d4b998826)) (q (w 0x245a5cec51b1737 0xc143a74b9f946e 0x1efe3df80269743 0xbfc14283530551) (w 0x2e961a983c49747 0x2bc2522ca4511b1 0x18c1554af180ce 0x85410783c8974f))))) (q (q (q (q (w 0x2eae04585549753 0xd25d6c4290aa9 0x248c3d047cd8f9a 0x50c03180b68f43) (w 0x18fc35b8656975f 0x1dc41a882ba9763 0x2ed614587469767 0xafa5dbc6bd0ee1)) (q (w 0x24cc3f64bb980b2 0x1e043ae4bbb9076 0x105432b4bbd8cfa 0xb325dfc63f0d7e) (w 0x14845294bc1949a 0x68c3334bc38a3e 0x2f1e1728754978b 0x16b45e4c4050a8d))) (q (q (w 0x2f3633582e29797 0x1dba5e7c7870efd 0xe5c1664bd18b86 0x1af43bb4bd38116) (w 0x2f5e292879c97ab 0xb025ecc4110cad 0x16b42a34bdb80ee 0x2f7e186875497bb)) (q (w 0x199a5f0c30f07d5 0x13fc38f4be38866 0x2f9e27f871697cb 0x23425f4c3150575) (w 0x296c4824a35946a 0x2fae51a8bb694b7 0x5e415f4bed8cae 0x1ebc468865897df)))) (q (q (q (w 0x233432c47af9256 0x1ed63da886097e3 0xac2430c30b0ea1 0x18fc32c4bf3951a) (w 0x1eb4467865897eb 0x19da467c74f122a 0x6f433d4bf7837a 0x2fee28d8a3297f3)) (q (w 0x14ea5fecb5d0cb1 0xcac3ae4bff8a36 0x300e5ae8a849803 0x13fc602c5f30c41) (w 0x302628d8538980f 0x14e2605c3510551 0x99438c4c0d8826 0x30460458552981f))) (q (q (w 0x244a609c6b50cb1 0x5243114c15967e 0x30660c282ac982f 0x228c3db88bf0c45) (w 0x22c0a485531837 0x307e13281d4983b 0x1dca5a0cb4117fd 0x2c2448b4c2186a2)) (q (w 0x5243a78623122f 0x14e2611c30b1613 0x10cc209854f14be 0x24a44834a5f8a36) (w 0x24143a34c25914a 0x232442147b78f6e 0x10a45a249059156 0x309e1a98348968b))))))) (q (q (q (q (q (q (w 0x30a631e81a50cc9 0x2a12615cb910ea1 0x30b60c282a91562 0x20fa46ec91911b9) (w 0x2b5c483483f9232 0x68c3a3866515af 0x30c627f8620985f 0xab2619c1a30cc9)) (q (w 0x245c3a54c3580ce 0x21cc01a49179862 0x30de35a865690e7 0x1eb63d688991819) (w 0x2a0a44ccb431075 0x6141544b43830a 0x30ee56e88c09873 0x1d3257dcafb1255))) (q (q (w 0x24cc47c4c3d973e 0x24c441c82a8987f 0x310e31e8bc49883 0x1d34622c6c7173d) (w 0x312659f88be988f 0x1de2625c35f0ee5 0x24ac3b94c4d8d8e 0x2c8659082a8989f)) (q (w 0x195a628c5231821 0x1ae43b74c538d8e 0x231e46488c698ab 0x198a62bc6eb0e75) (w 0x153c454890111be 0x155262cc43311bf 0x31143a54c5b8866 0x1f3e3e78034988b)))) (q (q (q (w 0x1eb63a587ad1229 0x2c5a62ec6b717e9 0x2adc1554b178866 0x2d2c29c489f913e) (w 0x240447f4ab78e96 0x2d2e1ca82da91ff 0x236262fc5ad1889 0x29ac4544a9f953e)) (q (w 0x13fc0a4862698c3 0x3196209845c98c7 0x14fa633c32f07c1 0x1b1c5cc4c698826) (w 0x1b1c38b4c6b8c7a 0x2116431884498db 0x188a637c0730579 0x246443d4c7181da))) (q (q (w 0x31ce3b483ba90f7 0x23423f8c9190fe1 0x1ebc3b748d19232 0x14e451b889a8f5f) (w 0x226a63ac413146f 0x1b1c63a489b9232 0x31de132871e98eb 0x155263cc6cb0cb1)) (q (w 0x1ec429c4c7b8102 0x31f614282a88f63 0x2443e888f30fd5 0x10a463d4c7f806a) (w 0x23b649088ec9903 0x320e3a38c250a9d 0x2cee3318b3b0cad 0x242a642c3ff0931))))) (q (q (q (q (w 0x24843e54a6794ce 0x1d1c56b86628f97 0x30946084ad78866 0x18fc50a4c25976a) (w 0x299c53f4c878c7a 0xa0c4c24a678826 0x104c3d84a7f850a 0x14746064c89830a)) (q (w 0x14e455a84609917 0x2ed2646c4130022 0x1d1a52dc53914b6 0x14745c24907920e) (w 0x1a2c6004b858826 0xa2c1cb82ca976b 0x2e1a648c2ef191f 0x12fc28a4b878c7a))) (q (q (w 0x26a41ac89bc9927 0x325e3b489b0992b 0x32661d9809d05b9 0xafc15d810500f9) (w 0x1bb435c8716820b 0x4cc1dd4c9b89fe 0x327e265854e993b 0xba650c5f90c4a)) (q (w 0xba2f3c5e70bd2 0x29e22f6c5ed0bd6 0x13b439c4ca3876a 0x1dca652c45309be) (w 0x24ac46185c918e2 0x1d2c60a855698e3 0xdc1db4ca78866 0xa437343b78772)))) (q (q (q (w 0x6dc16d43b98056 0x197c32084169953 0x24844374cab8cb2 0xd43e5882690df) (w 0x1b8c01686e4995b 0x1dc456e88fa8dc7 0x18f433246e58e32 0x1e4c289873c995f)) (q (w 0x32ce29189dc9963 0x236265ac4930805 0x1b9246cc717187e 0xd443b846e58d8e) (w 0x32de345875c987f 0x32e609180f902b9 0x1dc265dc19703d1 0x2502493c929124e))) (q (q (w 0x16cc3b74cbd8116 0x3306267871e997f 0x32ea661c0190191 0x8cc1654cbb82f2) (w 0x24444354cc5846a 0x9c20b87c310d7 0x9c3e08828998f 0x1a664c2670f83)) (q (w 0x215401a47a18f42 0x1cdc25f873c90ab 0x18e631c873e897f 0x1dc2665c5b313b9) (w 0x148c2a74ccd8d72 0x9c45e87c6999f 0x334607982aa8f8f 0xb2a669c0530579)))))) (q (q (q (q (q (w 0x1dca11fc23f047a 0x335e2e48cd586e2 0xaa23e5c7cb0069 0xba108c211041e) (w 0x276a66cc6d70db2 0x249c48a4cdb8a46 0x337e07c83e499bb 0x20ca473c92911cd)) (q (w 0x33743a748339232 0x23ae48088ea99bb 0x1cfa670c2eb14c5 0x1cf2271c73709c6) (w 0xfaa671c4ef09c2 0x55c1f54ce582aa 0x18ec0ac858e99cf 0x33ae228867a99d3))) (q (q (w 0x33b60a482fd0789 0x1d0c14681890cb1 0x1d145d6867899df 0x228c16882cd032e) (w 0x1d3c48989331076 0x325c50346798116 0x228e25a8c849077 0x2cc253ec20914f9)) (q (w 0xc6464c4bad864e 0x2ce63768b38990b 0x2cea5d7c2fd175d 0x1b1c3d74b3b8c7a) (w 0x299e31f8a668f5f 0x1a33cc2f90cf1 0x1e9c00347a58f4a 0x1e3d480068f4f)))) (q (q (q (w 0x9a3d4c7c5004d 0x1f2401347c38f86 0x1f163e88034804f 0x13a01ac7d30069) (w 0x1f6c02747c98fae 0x13e3ec804e8fa3 0x5ba07bc7ff01ed 0x201c0b747d39012)) (q (w 0x86e411821a82df 0xfea120c8250481 0x21941fd47d790ce 0x136e44584da87f7) (w 0x1d1a296c8950a59 0x24243a347d99216 0x1ffe48687468fb7 0x5ba3a3c90f0e8d))) (q (q (w 0x240410d416f9202 0xfee48083fa8437 0x22d2403c8c91155 0x232407b48099192) (w 0x1f5e46487d681ef 0x21323fbc8630fed 0x218c3e8482390c6 0x1f4e43187d28fa3)) (q (w 0x1f22412c933115d 0x24a442447c99266 0x213649488b09093 0x241a027c929009d) (w 0x24643ed48639252 0x206e490881a8fb7 0x2072429c92110a5 0x248c442481d9246))))) (q (q (q (q (w 0x1ef648887bc90cb 0x1fa23efc9110fbd 0x244440647e99222 0x1e9648887a4901b) (w 0x1e9a433c8f3110d 0x23cc3d447a791e6 0x1f1647987c48f53 0xd2402c8bd1009)) (q (w 0x21643f14035917a 0x1e42c80068fc7 0x33ba013c859004d 0x60c54148598506) (w 0x52418383c8910b 0xe5c17783c2910f 0xa1417d8c389117 0xaf41138192912b))) (q (q (w 0x22be03988ab857e 0xb3a458c1851511 0xac06e454b8a96 0x22f658d8770916b) (w 0x23261af86c71162 0xb72457c009115d 0x22c44b548f3814a 0xc1c17789389203)) (q (w 0x25541788934920f 0x4c40544907920e 0x184c01c86109213 0x184e01b86148c23) (w 0x25a450d8c431331 0x13fc00884629217 0x1b1c35e8a1c921b 0x244631f8656921f)))) (q (q (q (w 0x288c4e28359176d 0x321c35e86569233 0x248e4888a229243 0x28a450d86ed0d49) (w 0x1af451149299446 0x100a491c9231267 0x19c2273c4eb09ce 0x6ec33d4c398cfe)) (q (w 0x310e094815c8377 0x326650985b3140d 0x33be186801103ad 0x24d2678c6bd1321) (w 0x24e2679c2f905ee 0x33ce6798955061a 0xaf267ac08b0aad 0x1ce267bc079070a))) (q (q (w 0x1f32236c46d08e2 0xf0a67cc4fd09f2 0xb2a67dc39706b2 0x17cc5034cfd8516) (w 0x225267fca1313f6 0x148c2a9489586a6 0x340e1ad8a529a03 0x1704682c4150a71)) (q (w 0xd6c3ce87bf1a0f 0x1904321806900c2 0x20c443182ad18fa 0x21d2684c2851566) (w 0x134443ac43b000e 0x1204433880289a3 0x188c26484818296 0x153c59f88bf0c42)))))))) (q (q (q (q (q (q (q (w 0x19c03080d109a2 0x18fc209841500d2 0x168c31e86410c86 0x14e45ff88950b4a) (w 0x2acc418884d10c6 0x219e2d7851d050a 0x342e0a587a91005 0x334250806706b6)) (q (w 0x168c5ff889518fa 0x22cc56088390b4a 0xa143ed87ff0e8e 0x21d23a3c1850a3a) (w 0x14e45ff841300c2 0x21d632186410c7a 0x33406984a11a05 0x20e42d285a318fa))) (q (q (w 0x21d444b88a1104a 0x14743a386410c86 0x242250c4cb030a 0x334069814b0fca) (w 0x21d43ed40918222 0x2442d288b31136 0x128417482fb0602 0x188431184cb0222)) (q (w 0x2294460854f0aa6 0x147414285af10ce 0x18fc3af8a0a8123 0x27ec0488a128943) (w 0x27ac503896919fe 0x1d1e36088848123 0x86a048c0911305 0x2e0c353421b8d82)))) (q (q (q (w 0x218a3f2c82511ca 0x2444d84867850a 0x1d3c68489148123 0x288a43ac1850606) (w 0x340e31f88b38ebe 0x294a686c7df0f85 0x20416e4d0f81a6 0xd44609877e9a23)) (q (w 0x15fc4a8830118fa 0x6640b74d13830a 0x29643e187a51472 0x11e408880cd01a6) (w 0x2e0c103847b07ee 0x17b42d186230b4a 0x6144598d130b5a 0x201c404855312d2))) (q (q (w 0x320c46688bf105e 0x340c3db87ff0fb2 0x86a404c523050a 0x60c1aa825f03ee) (w 0x28bc40489828437 0x19f43ae48099426 0x20264048a069a27 0x3456119882904d5)) (q (w 0x27ea058c0b10c45 0x1d32404ccff1012 0x28b44b48d178606 0xa1429187b71226) (w 0x27ec4c18d03140e 0xce40488809145e 0x202612d871c8123 0x114a681c26517c9))))) (q (q (q (q (w 0x13dc3e64d1989da 0x19c2d7853a9a37 0x347e59485389a3b 0x14ac29480d11475) (w 0x348e43788689a43 0x6061ad81810551 0xf0a692c0a105b9 0x4dc1f34d2784ca)) (q (w 0x34ae27d86209a53 0x1f2c4344d2d8b62 0x6840ce8a3a9a5f 0x34ce29488629a63) (w 0x6643e54d358c96 0x105c0b784f7027e 0x7ec310862300da 0x1e942d687df10d6))) (q (q (w 0x14ac3bf87c30f7e 0x218c32d86b50d7e 0xd6c31f8d350cb2 0xaa4459835106ba) (w 0x2c1441888c7055a 0x1d3448a891b123a 0x25a40c2852f0606 0xc844cc416f850a)) (q (w 0x666443888b12a2 0x5bc1adc5651459 0x74a0b7c983145e 0x4467787cb0466) (w 0xd744a889d90f7e 0x159c2b186bf0d82 0x20c440a86590552 0x1d3448a891b160a)))) (q (q (q (w 0xa144b481850606 0x17dc459835b0c7e 0x281c4c1816f0bea 0x10f20b7c091145e) (w 0x14ac3d2435b87de 0x5be0b78a129a6f 0x303269cc6430f49 0x1e72606c51d0b5e)) (q (w 0x2e6a69dc51f0a42 0xc0455dc0671576 0x1d0429a865a9a7b 0xa140c04d3f855a) (w 0x29626a0c3030303 0x25426a1c5c50b82 0x61469e8d458ae6 0x16bc28e8969050a))) (q (q (w 0x21d45164d3d93d6 0x27ac503851d1a7a 0x21d60b7809112d2 0xc0469ec5731289) (w 0xab40338d3c9a8f 0x34f60c28d47050a 0x34f441784a10f6d 0x28440488961050a)) (q (w 0x21d44ef89fd0a3a 0x1c04338409182de 0x34f62db8d048943 0x1a4030879d0f7e) (w 0x350415686410c86 0x2454559883110c6 0x147414281850e9a 0x27f40488a0f0606)))))) (q (q (q (q (q (w 0x5bc43a89df12c2 0x1d8451740919306 0x197a048c09102df 0x2a3463e4875830a) (w 0x13f438b4d47830a 0x442324d498d92 0x353602080d69a97 0x353e15580e70691)) (q (w 0xaaa094c12907cd 0xa141ae8d5180d2 0xd4c0a083c49aa7 0x355e28d85529aab) (w 0x207e06b881f03fd 0x14e26acc4130cbd 0x3422204c51f0812 0x2c1414281851a7e))) (q (q (w 0x34263a789151062 0x356e11b823d039d 0x35762098b610a71 0xf26afc4510079) (w 0x357c2af8d618c1a 0x2fc63db8bf09ac7 0xe5c4cc4d658c7e 0x146c4fd4d67938a)) (q (w 0x35ae0ba82009ad3 0x1e943df8d430811 0x10263e58a390f9e 0x104c6ae861f16dd) (w 0x21f453280670022 0x20dc3fa8ac1106a 0x147c29087a08c3f 0x1e8e32187a296df)))) (q (q (q (w 0x2a126a1c4490abd 0x19fc5874d5d8c7a 0x35be20984609adb 0x25ea6b8c0650179) (w 0x2d546254d738c7e 0x24ac41988b09aeb 0x170c6bccc4b1aef 0x35f626b854e9af7)) (q (w 0x14ea6bfca6b0fb1 0x351a6c0c52100c2 0x1841574d838606 0x361e36987be9b0b) (w 0x201401a814b1941 0x1fea1d3c3a710ae 0x8e41a680d71a72 0x360428d8285074e))) (q (q (w 0x2ffc0348c0907ea 0x4840898622874f 0x43c31143a7874e 0x1e943fd80d70bf6) (w 0xe9c1a4834702da 0x36043ed83f500d2 0x27ec28d8c0917fe 0xc0451689510ae6)) (q (w 0x35ec174830305f6 0x226c4538847118e 0x312c4958925125e 0xd7c50989690b86) (w 0xe9e2ca82850122 0xfd600080050a59 0x1ea402087fd01ad 0x14b614281810556))))) (q (q (q (q (w 0x31f40c0817b14a5 0x1a7634e81fe8ff7 0x1dc2402c4f70c49 0x215e3638a83146a) (w 0x188a695c5c71a55 0x1b269cc92f118e 0x211c6a74d0d9a1a 0x335c49589251066)) (q (w 0x351a6a7c28506be 0x1ea445b4d8986be 0x1f5c3ff45cf8b9e 0x8e40ff869d0d3e) (w 0x14b608c852c8d3f 0x229c22f861b0a9d 0x14b41a6884b10f6 0x1fec292842b0d3e))) (q (q (w 0x25444ec805b0022 0x27ec2bf857b080a 0x16441085650a8e 0x604155817b0f8e) (w 0x5ee2d6828518fa 0x117e08e81130175 0x28e427b842f08c5 0x8ec11a81d48a5b)) (q (w 0x2764008845f0a5a 0x15fc4a88b6b0af6 0x1fd436989eb14b2 0x20d441b881510fa) (w 0x335c3b885c702f6 0x28b42ca835f1896 0x35dc4f589691b12 0xe9c4b48a130122)))) (q (q (q (w 0x45c02380d682f7 0x2e409f8d4c822f 0x15ec4ec80110176 0x1ff408b857f12a2) (w 0x1dc410685c70f52 0x24c41a483471896 0x20dc41c88470fea 0x362451688b1105e)) (q (w 0x2441af817b1a9e 0x25a45098595050a 0x25420bdc3a713d6 0xc04516845f8afe) (w 0x27ac0bd852d8606 0x332a0bdc3a712d2 0x15cc67f43a78b86 0x188425384808d3f))) (q (q (w 0x1e72240c5390c46 0x132440084810c9a 0xfe431186210296 0x169406680d301a2) (w 0x28b44a8869f0b46 0xc0c17d83010fb6 0x284c1428d7b0a3a 0x2094495889b140e)) (q (w 0x312c49788c7124a 0x32646bc43f99932 0xfe44f5852d12d2 0x246048817b12d2) (w 0x5ee1ac81490789 0x1dc21fcc4b30a29 0x14b61b084818da6 0x260a34fc6d31109))))))) (q (q (q (q (q (q (w 0x20c460c40918122 0xd745d347fb922a 0xd7466848b7850a 0x1fee3fd8d16974f) (w 0x33f25d3c285174d 0x1192526c74d149a 0xd6e008846306b6 0x188a60cc1bf0cf5)) (q (w 0x200a665c6250952 0x1692668c14b0f8a 0x3bc3124d17819a 0x345a6a6c4ff1862) (w 0x13fc6a54d178b6a 0x17140348bfe9a9f 0x35e609f87cc9aef 0x29626bdc6251a5a))) (q (q (w 0x60618088b70302 0x153a6c4c683161d 0xd7c5994d8b8a36 0x312c61d86209667) (w 0x98436787189b1b 0x3646292854e9b1f 0x20f258dcb1b0555 0x36143d14d9395ba)) (q (w 0x5b434e47a3830a 0x1a7631e8a1a82db 0x96c20881811471 0x276427f8cef1a96) (w 0x33fc50385f50ac6 0x20c450981850ec2 0x246c43e8815122a 0x25a41818a290e9a)))) (q (q (q (w 0x2ec45114d85945a 0x2c142a384050ebe 0xa140c282ad00b2 0xc0c3a689151062) (w 0x33e412d81d69b2b 0x188c310813f016a 0x6141568d950b5a 0x28bc5098285116e)) (q (w 0x2474463891b102a 0x1d3448a88311a82 0x25a451683031452 0x365e02c85469a83) (w 0x16b448b857d13b1 0x284c6a089511b2a 0x28b44b48a29145e 0x96c6ad871c922f))) (q (q (w 0x13fc3138d8519a2 0x158c2fa85f713b2 0x16b42ee8cff140e 0x6146a38d9506ba) (w 0x23fc40a88c7122e 0xefc3a6891b123a 0x284c048879b1452 0x28bc4b48a2d0606)) (q (w 0x245e2158d908f37 0x1e244e283531a8d 0xc0c51780910f36 0x1e923cdc969145a) (w 0x147429c464b8c96 0x1e6c68489ea9a83 0x25a45098a2d0606 0x65c5a589988f37))))) (q (q (q (q (w 0x73c44581990786 0x20d4418881510ba 0xbec1a98185112a 0x27143c08a2904ca) (w 0x28bc3cd89690f0a 0x360a0ccca130122 0x1d9464c479b86be 0x1e3c4988c4b1232)) (q (w 0x23244588a291072 0x222e4b4879b145a 0x98437588d303a1 0x1a0c00a87c31b1e) (w 0x1844ec87bb0f4a 0x104c20a87a300d2 0x1904321857f13d6 0x21d432c82af1436))) (q (q (w 0x204c41988ff1686 0x1dc4495892d11a2 0x1e3c51481850d8e 0xbec18089c512a2) (w 0xd7c3cd8a2d1116 0x24414289690332 0xffc25a8420802b 0x19240ce86648123)) (q (w 0xc1c0a483c68333 0x5600a898283a3 0x192611b823d03a9 0x355a3d1cc3b0edd) (w 0x229c4638bff0162 0x1b3c3b840b19136 0x1efa445c3610d9f 0x234e4618c711a56)))) (q (q (q (w 0x35e25a5c2610e3d 0x30c469586250b92 0xd8c3b94d0989fe 0x1dba6a3c5c91a57) (w 0x351c3df85c70d9a 0x1d042a74d799116 0x19144314d838cc6 0x74c119826a9b0b)) (q (w 0x104c5d84d9583ae 0x366e47f87169b33 0xf26ceca650fb1 0x14f2305c60b0c12) (w 0x61462e4d9f9572 0x35ba6d0c8d118bb 0x146c4ae4d6f8022 0x2e3617e8b8c9b47))) (q (q (w 0x24c26d2cac10ffd 0x20942d148239046 0x1fdc4564da7924a 0x59410581fe9b53) (w 0x2e8453682aa9b57 0x9e439d4a6d80ce 0x36be28e85a49b5b 0x19ca6d8c92b1895)) (q (w 0x191452b4db38e02 0x1b4c2038a5294af 0xa1c32c865b0da2 0xaa4031805b0e86) (w 0xbf441988d10562 0xa241554db586d2 0xc7c0f74db780b6 0x10ac2aa4db9836e)))))) (q (q (q (q (q (w 0x8ec1674dbb8a4a 0x48451c4dbd859a 0x2ae429d412189aa 0x36fe1af85b90556) (w 0xb6a090ca590241 0xa1c4314dc1862a 0xdbc2404dc38c86 0x29460bf8a508903)) (q (w 0x105a6e2cd9d0cad 0x1d0c1544dc78946 0x372646888330cb2 0x367631f8d9d18b9) (w 0x1d326e5cb0511f5 0x25426e6c717155a 0x218c41e4dcf8116 0x374e2fc8cf49ba3))) (q (q (w 0x146c033889f0a79 0x347628e8d1c9bab 0x375e1c6838f005d 0x376621a84371475) (w 0x75405d83c105a1 0x22b440a87f7108a 0x10cc0088bab1152 0x199a6edc1a30116)) (q (w 0x377e2aa8ddd98c2 0x1ba601580290dd1 0xcb46f0c0770579 0x37960c38bf49bc7) (w 0x379e369836b0ef1 0x24926f4c2290575 0x170c3b94deb8f6e 0x10542068a529bdb)))) (q (q (q (w 0x1e8e3d18c309bdf 0x2eaa594cb290c45 0xaaa6f8c7ff100e 0x1d5c31d48bd917a) (w 0x37d63a0853c9be7 0x2a1415687411b3d 0xab26cfc1850826 0x1e7230fc1850c3e)) (q (w 0x315a6fbc6410c86 0x199435a825709e6 0x29ac32b81d508ca 0x2104582881510fa) (w 0x18f40d18cfd107a 0x217c57e886083ab 0x233a430c149078a 0x51431348cf830a))) (q (q (w 0xab432a853e98af 0x218c32785389bf3 0x1c046b6464f9566 0x14de29b82ac9bf7) (w 0x1dba6fec53110c5 0x28ca6ffcadd0c9e 0x17742a34e018a46 0x38165aa87709c07)) (q (w 0x381e0d983b105c1 0x1c62704c35f19b9 0x2ffa705c25d047e 0x14ea706c0f501e2) (w 0xc145364e0f8a3a 0x35561cd8d549c23 0x30be3768645185d 0x36fa709c7b71225))))) (q (q (q (q (w 0x213c1b94dbf80ce 0x292c16743738f52 0x385e04785529c2b 0x28ca6dfc51d1b7d) (w 0x21141674e198c7e 0x38765aa87729c37 0x2d7a70fc3f108fd 0x30542aa4b5f8f12)) (q (w 0x1b3a710c74f182b 0x12b43b746cf86de 0x19ea711c6d110ea 0x19c30f4e258382) (w 0x19c44f8b9c8c3f 0x17e62fc8804913f 0xaac419892b171d 0x20161b480670b86))) (q (q (w 0x2e92713c5f31821 0x35425d2c2e7072e 0x170c5c74d5186ce 0x38ae10783c29c53) (w 0x1c7613284ff0e39 0x38b628e85b90a75 0x2e62717c5b90ee5 0x140a6fac4131bea)) (q (w 0x1412718c627099a 0x203c4154e338996 0xa3c29088629c6b 0x38e648285549c6f) (w 0xaa271dc2330785 0x38ea71ec16b02c6 0xa244314e3b8476 0x390656e885c9c7f)))) (q (q (q (w 0x70a721c2530385 0x2845894e4584a2 0x91c1404e478632 0x6dc65481e91c93) (w 0x36e63428db89c97 0x3022726c7850eb9 0x17cc2a94e4f8b86 0x1d145cd4e518a46)) (q (w 0x1182729c5c3100a 0x1ee40094e55885a 0x39660a480b69caf 0x7ba72dc50d0e69) (w 0x2045a34e5d832e 0x101c320865a968f 0x367c3a18a849cbf 0xecc0544d9f830a))) (q (q (w 0x398e12283e89cc3 0x39961b880630561 0x3952733c5bf0ee5 0x10cc6b74e558022) (w 0x97c0c181ce9cd3 0xea642a83a89cd7 0x215629185f30a9d 0x61c1584e6d8866)) (q (w 0x2afc6cf436586ca 0x1a045884e6f8826 0x39ce391863a9ce3 0x1dc273ac12b0151) (w 0x38cc2304e7786d6 0x223c73cc0111a96 0x39be0338e6e9cf7 0xab273ec08b016d))))))))) (q (q (q (q (q (q (q (q (w 0x32a273fc17f050e 0x294a740c3170756 0x3a160c18e8382fa 0x2242a98115016d) (w 0x6846ad86649d0f 0x73c1098a589ab7 0x3a0a698cd311472 0x154a741ca83110a)) (q (w 0x34c2744c55509aa 0x18f47428e831ab6 0x10d424187d69a63 0x10345284e8b952e) (w 0xcac0c94a51882a 0xaf2746c2bd0582 0x40c0ae4e8f81fe 0x3a4e3b183bc9d23))) (q (q (w 0xf4e1c383d31d1d 0x372747c21f0401 0xc2c4304e9581fa 0x3a5e111828090c3) (w 0x18fc74cce130e95 0x366e6cd891a9d37 0x2ce274ec4c30841 0x170c6634a45948a)) (q (w 0x1dbc66b83f30b8e 0x5a74fcadd10c6 0xfbc6c84ea18f76 0x3a8e13187cc9b23) (w 0x188a752c12f0151 0x2ec2753c1470b8a 0x1e92754c74d14de 0x1cfa755ce37051a)))) (q (q (q (w 0x2f62756c78904f6 0x6d43394bd98da2 0x28ca758c6811d5f 0x3e406e4eb38a3a) (w 0x3e62d587690246 0xba69bc5291a6d 0x1c3a75ac4c50212 0x3ade12a83bd0072)) (q (w 0x360a75cc65110c5 0x23da6c1ca87167e 0x2c03e4ebb8f56 0xb7c72282dc9d7b) (w 0x152e3a2854a9d7f 0x1d72760c6b70d49 0x3b163458ec3863e 0x2612763c27b0e6d))) (q (q (w 0xc3c15e4ec986b2 0x90c57282ba9d97 0x3fc1a783e10ece 0xc3c0148ecb01f6) (w 0x10a425042438756 0x3b362e18b8a95cb 0x104c38b8dcb0cad 0x2b7462a4ecf89fe)) (q (w 0x3b4664d85c311f6 0x1dba62ac5c318a9 0x1ae451b4ed38b72 0x3b563638b88946f) (w 0x1aa76bc88f0a05 0x1af432c4ed98fbe 0x1d2c537865a9db7 0xb8c0f182dc9dbb))))) (q (q (q (q (w 0x84e10983c283c7 0x29b4592c0671649 0x1440824a6d860a 0x1adc5fe4edf857e) (w 0x133426c87169dc3 0x3b8e1b583c2899b 0x2cf2772c3590ee1 0x35f259ec011060e)) (q (w 0xc5c6544d7d89b2 0x3ba628d8ab69dcf 0x14e2751c25d1d45 0x1dca207c5cb081e) (w 0x3bb61b68eeb8b9a 0xf12777cafb1481 0x1b2c3df40ef81de 0x3bce184874c9de3))) (q (q (w 0x2e4a77ac1710325 0x5e415d4ef78b66 0x2edc32c8ef986a2 0x394a77dc6bd0c7e) (w 0x1fbc05e4e5385fa 0x352c32a8be49dfb 0x204c43d88ff03ae 0x13fc31288c3118a)) (q (w 0x44183814904ca 0x33861418ce0918b 0x245431e8b050cad 0x3c061928de09dff) (w 0x2292770c63f1dc1 0xd4415e4f0390c6 0x3aec37f4f0580b2 0x190c0b186589d77)))) (q (q (q (w 0x3c262e18ed49e0f 0x20fc1674f0b8826 0xb3a786c2831256 0x342124f0f8506) (w 0x240b881049e23 0x8d441482689e27 0x20a61e283c914b2 0xf141e4823504d1)) (q (w 0x3c5e21b8dd29e2b 0x381278cc1af05b5 0xd447024f1b86d2 0x14fc02c82c29e3b) (w 0x64a78fc41302f2 0x2047284f2182e6 0x21d45588c7c9e47 0x31d2792c2e9030a))) (q (q (w 0x18f47664f278a36 0x238e70d88e29d9b 0x1dc270dc54b1821 0xda46204f2986be) (w 0x1dc19482be9883 0x19c17582aa9e57 0x22f61af88bc9e5b 0x2c649580b1125d)) (q (w 0x41476f80091d7d 0x28418982de9e5f 0x3cce0b886769e63 0x2bb279acab31811) (w 0x2d1c0e94f378b66 0x204e3f888130176 0x39d279cc28b059d 0x2d8c01e4e7580aa)))))) (q (q (q (q (q (w 0x5ce0b98e8e96c7 0x5b26b5c24b1ad5 0xfc46e3416d841a 0x371e18b8e06841b) (w 0x1342703c7091d61 0xbf440243f787ee 0x201631f8ec089a3 0x36fa747c303119d)) (q (w 0xbbc6ed4dbf850a 0x2e2e31e8b8a9bb7 0x3792755c7431d55 0x1a6c4904de58d82) (w 0x2c261848b089243 0x1dba30fc3010c3d 0x94c01e4eb1874e 0x3cee00c81f09d83))) (q (q (w 0x29e279ec01903e5 0x2bac44a4f3f825e 0x19c17e8e589e83 0x3d0e0d982da9cb3) (w 0x2ca60a48b291735 0xe9c4ef85b913f9 0x3d1631e8656874f 0x3d1e178839702f5)) (q (w 0x26aa7a4c05501b9 0x24044aa4f4b8d8e 0x3d360c289569203 0x146c7a7cdeb0edd) (w 0x25b4145896a9ea3 0x3d5628d8b869ea7 0x104c59dc4331675 0x6fc18d82da9eaf)))) (q (q (q (w 0xd8c30e80f69eb3 0x11fc069805f1a2e 0x21945b787a114fa 0x8c467c8a39103a) (w 0x10340b2820b09f2 0x2efc32c87170e32 0x24bc35e863f1daa 0x209447f892b11a2)) (q (w 0x23ac53b8a75124a 0x17e2e18b93125a 0x7ba07bc1bf0ce5 0x6cc5bb481d8362) (w 0x3b5610e827c90cb 0x3d6e098813305b9 0x25b27aec25505b5 0x1d0463a4f5f802a))) (q (q (w 0xfe626e83f89ec3 0x137635a84f30e69 0x146c709c28b1c25 0xa2c5194f638ea2) (w 0x3d9e13c83ea9ecb 0x382a7b4c68d0e7d 0x1f0c3e5880d10b2 0x6940c448598f7e)) (q (w 0x1a3479d4e0b8346 0x56e07f815a9e77 0x2a27a4c12b1e91 0x1a1c5484f6b8016) (w 0x139420084969523 0x2ce46308556892f 0x1444554c618866 0x3db60048a8b062a))))) (q (q (q (q (w 0x17862f085e5005d 0x17962a385750841 0x24212802d0329 0x3cfc3394f6f8016) (w 0x39ca79fc2df0cee 0x161c00d47218e42 0x2e4a739c68308ea 0xc9415e4f718b86)) (q (w 0x4241c84f7380ea 0xb3a7bac2270213 0x2a1c5258bc50e86 0x2e2e35e8b8a9eef) (w 0x3de627584ef17f1 0x6527bdc2fd1b6d 0x18fc76d4f7d844e 0x3dfe3b08a069db7))) (q (q (w 0x3e062ef85db005d 0x61c54182190551 0x283c2d78a029f07 0x38ae10a8e2a9f0b) (w 0x320a109c2190425 0xeac16d4f878866 0x3e2e23c87cc9f13 0x34663398d190ced)) (q (w 0x2bae44a863d15d5 0x7427c6c18d0575 0x1a0c7264f8f84ca 0x3e4e0df82da9f23) (w 0x16bc2098d1f1809 0x252418589bc980b 0xc2c17c89869a3f 0x24f417989389f2b)))) (q (q (q (w 0x16bc6154f959f2a 0xe145404f978a3a 0x146c60a874a9503 0x3e663408eac982b) (w 0x9fa7cdc4df08a5 0x6fc5b1427f8442 0x4454d4f9d8ce6 0x2a940e74a9b861a)) (q (w 0x1d5458080b8839f 0x32fa552c30d0022 0xa40c94b0195ba 0x3d0a7cfc10500fa) (w 0x8841404f438622 0xb0a7d0c1f103de 0x38cc2324fa386a2 0x41c03e4e3388c2))) (q (q (w 0x13c425d84029f4b 0xfc04a4485890a 0x3ea61888ca89f4f 0x1f0a7d5c3511555) (w 0x89413e4fad901a 0xf2112c73d0e6a 0xf27d7c7070e12 0x35c27d8c3b30762)) (q (w 0x97c0eb4d718286 0x91c39d4e2b9c56 0x1a0479f8ee69f67 0x2b6a7dac1b7062e) (w 0x5245094fb7862e 0x3eee1b483c49f73 0xb827dec44f001d 0x6dc5484fbf813a))))))) (q (q (q (q (q (q (w 0x3f0606085469523 0x352666c35f1999 0x208c1a440d58ff2 0x343a411c35f1e52) (w 0x6441614d0f819a 0x3f1614987b69f87 0x3f1e17f8afb1485 0x100a40ec18d1039)) (q (w 0x3f2620c84750966 0x302429c851d13d9 0x3f3654682aa9f97 0x386a7e7c54700b2) (w 0x7c270dc8a5107a 0xfa27e8c27b0d02 0x1b1c5fe4fd38762 0x3f5e3b28a069fab))) (q (q (w 0x3f660d086f90cc9 0x4fc311811f0175 0x3f7619182c29fb7 0x3f7e1d083a31471) (w 0xe4a54fca9f195d 0x1ffa1c9c02b005a 0x10cc28d845d10fe 0x3f8e31f8dc49fc3)) (q (w 0xbfc7544fe58d6e 0x28ac51389c31442 0x3fa62e18a369fcf 0x3fae44e8a651245) (w 0x1f27f6c63f1db9 0x3fbe15d82c10652 0x28b27f8cee11441 0x234432f4ff38e96)))) (q (q (q (w 0x245458289229feb 0x3fa45074ff78e96 0x27aa7f4ca1f13ce 0x28927fcca131c9e) (w 0x3fe44fd4fe99fd2 0x326a7f5cfeb1ff3 0x288c50d89231b96 0xaea64dca1313b2)) (q (w 0x326c5144ffb8656 0x234432d4c9b945e 0x28b47fb8a2e9ffb 0xf541e8873a9fef) (w 0x25ec0c2896487a3 0x321c32d892107ab 0xbd47bb88cc9fff 0x10cc49081a30116))) (q (q (w 0x27ec50d899912a2 0x27644b48a23145e 0x3ff66438ffc9eef 0x1d94800c7611fed) (w 0x11c42115003880a 0x267a803c00d200b 0xaea804c9a10a36 0x4036540900b861e)) (q (w 0x403e4f2851b13e9 0x1082332c6450cc9 0xd7c7925011801a 0x404e5d88a209e4b) (w 0x195a597c285165d 0x404c5135015921e 0x3b72809cb05202a 0x544d8501582f2))))) (q (q (q (q (w 0x286c5f189d8a02f 0xaf480b4be393f6 0x1cec1e585452033 0x326c1e8868b0f1e) (w 0x18142778f791fee 0x3742d587650ec2 0x108401584b50976 0x401c0068009080a)) (q (w 0x1da401d83bd0776 0x3ec06e44b58072 0x12d623884b49ef3 0xf4585824d02ed) (w 0x4cc09685aaa037 0x28b280dd01b203b 0x3b944e2501f8e9a 0x325c48c8a2ea043))) (q (q (w 0x24663b08a65125a 0x321c0bc8edd1459 0x40963c9873aa047 0x27ac5118f711425) (w 0x1bb41ac86e4a04f 0x288c4e28a2904ca 0x25a45178a1b1362 0x25a477989c48dcb)) (q (w 0x23345438a569de7 0x28a44cc89230346 0x25a45178a1b1446 0x288c7f68a2ca053) (w 0x40b67ca874ca057 0x243c51086b7144d 0x2c1e0088b06a05f 0x1564229503189fe)))) (q (q (q (w 0x3742d581bb2067 0x3400484210056 0x12d44518255006e 0x40d423381baa06b) (w 0x15947bb41bb84aa 0x260c6f183b1031a 0x3b947948351138a 0x1af4532892d176e)) (q (w 0x325c5118a2f1db6 0x406c81181790ec2 0x12d44519007080a 0x10148154de38376) (w 0x944126817702f2 0x1b941d89028849b 0x93434786890ec2 0x1d9420281bb1bc6))) (q (q (w 0x16ac3b288a28377 0x3182126c133025a 0x289c4a789970116 0x275c5108a1913f2) (w 0x9340dd803c8dcb 0x108a0ddc769096a 0xe42233c46707fa 0x109a25ac02b005a)) (q (w 0x22d2630c46f0976 0x108e21184270016 0x246445ac923145d 0x10146f1c7611233) (w 0x40062029000a00f 0x286c4998ecd1425 0x406e4f589d9145e 0x3184344873b0f1a)))))) (q (q (q (q (q (w 0x94412a867b048e 0x408e800876108ce 0x1dc2815ca351dc9 0x1a3c8145035921e) (w 0x2dfc20285ab0846 0x5e47fe892aa06f 0x1b941a881e9206a 0x18bc2c283eb003a)) (q (w 0xcc480d87910c06 0x40dc2f890290d1e 0x408c80383b1080a 0x119c3b0867b2002) (w 0x91c1288255006e 0x27dc28d8fe888cf 0x2452372c9e71456 0x3fa6372874b2026))) (q (q (w 0x3de27feca7f1045 0x2ec45144f7980a6 0x28b45ae8bb19446 0x401e3c4873aa003) (w 0x405a809c4051fed 0x1cec0c983cb0576 0x408e18d878f0d16 0x28a4509863f1e15)) (q (w 0x27ac51189d9145e 0x40e600a899ea06f 0x18142779023206d 0x3184213803d005a) (w 0xeec1de81bb2026 0x119c5bf85ab0266 0xc3c455446788e2 0x4b42388422a047)))) (q (q (q (w 0x2ce2233c76108ce 0x286c4ec88cd150e 0x288c51488b513f6 0x295e0d18a56a077) (w 0x119a712c6851c49 0x12ec28a44678ed2 0x3aa44d5446f88de 0x3fda81ec9a9135a)) (q (w 0x1014237873b0eae 0x11bc2bb8ff688df 0x91c12a803b080a 0x3b944e0503f88ce) (w 0x410648d892d0e96 0x24443a1882312f5 0x40f48208a650cae 0x3f9c4c04823921e))) (q (q (w 0xb7c58682e51046 0x19ec1fe800f00aa 0x32c20286910d32 0x3f9e02a80a89047) (w 0x15942bf875b05be 0x410e1fe8452a083 0xe541db90411045 0x3fd4495482388e2)) (q (w 0xd440bc890f206a 0x3fd619182bd057e 0x38244be8ea912f5 0x3ff44bf4e09921e) (w 0xfac172903d1c12 0x28bc4878ff50726 0x108422985671972 0x1a643ca867b07fa))))) (q (q (q (q (w 0x11c406584050d22 0x114c33d8c9a8727 0xfac07e80dd0016 0x15fc3ab875b1972) (w 0x11c420283930aca 0xe4e45185ab1ef2 0x158434890430cf5 0x208c1d883930aee)) (q (w 0x228c2d58471207e 0xdc12a8251048e 0x119c0dd83950076 0x93601c824c8727) (w 0x18ae315862d0e75 0x16aa411c4051231 0x19f40488e452082 0x93480986890d16))) (q (q (w 0x25fe1d88d609233 0x1e3c39d83cb2031 0x13841e88ff70d16 0x15144bf861509de) (w 0x9340dd84051232 0x3a0ddc82308ce 0x91c23743d180a2 0x6ec1de803b04aa)) (q (w 0x15dc80941bb849a 0xf20ddc4670376 0xbb44c1446f8c0a 0x12ec28c49199332) (w 0xf4336866b09e2 0x1a0c04885ab2082 0x14661d8824d2026 0x101428c84711935)))) (q (q (q (w 0x3f9c7db86908a33 0x15e434c80910b56 0x14642bb856108e2 0x40c445a4519849a) (w 0x27644a88a2912d2 0x3d344b6466d9426 0x35863428c9a92ff 0x3fdc704c57f0cda)) (q (w 0x1464237840508e2 0x4002237c24d0762 0x159430a4519880a 0x18542b285189c8b) (w 0x93423783bd0076 0x3d342bb85189e9b 0x6ec23783bd0726 0x1d84233824d1046))) (q (q (w 0xa1461341bb8ed2 0x2684608893a849b 0x1bb446f4393a012 0x286c219851b0c8a) (w 0x288c4ec8a2913f6 0x28a4666898288cf 0x11be4d88a2f1446 0x28a450d8ed11425)) (q (w 0x288c51789eb13b2 0x286c52289fa8a33 0x208e51189d91452 0x237e51689190e99) (w 0x2e220ddc7650375 0x1a0c517902f190e 0x16b42028ff70d12 0x29160dd84c1084e)))))))) (q (q (q (q (q (q (q (w 0x29125c4c279200d 0x2d744884a458ec2 0x333601d83bc984f 0x2912768ca810579) (w 0x3eca0ddc1bb0a82 0xd644b7454184aa 0x15c0074a4586be 0x3ece097812d1e9b)) (q (w 0xafa0ddc7650375 0xa2c6174fe78626 0x2b265648c08985f 0x3fd64d0808b1275) (w 0x33327fec311057d 0xc4c03e4ccd8072 0x27e2800c2c10576 0xba803c9e90a36))) (q (q (w 0x2ca44a850138bb2 0x284c4f58983138a 0x4066097803c9653 0x314e5148c53145d) (w 0x40c64f58ac913f5 0x13c2210c6890841 0x2e4c64a503d8c0a 0x240c9503f8ee6)) (q (w 0x41160c28980a083 0x2a62823c63f0cb5 0x22d44a88a6505f2 0x2e4a54cca2d1332) (w 0x288c51788b5146a 0x1c241399024a093 0x3c0dc803ca097 0x29fc7a941b985b6)))) (q (q (q (w 0x3d4e1af834c94ff 0x6bc00780511ff9 0x78c18882db03be 0x413e28d8dc4a09b) (w 0xfa2828c1910575 0x62c0bb505385ca 0x2604578894ea0ab 0x314a82bc9f913d2)) (q (w 0x170c5044c538d3a 0xcde19b88aaa0b3 0x261282dc3971369 0xa2c43143938726) (w 0x2d5c0798ab6a0bb 0x416e82d898aa0bf 0x212a7d6cfad0311 0x19c5ab5061907e))) (q (q (w 0x337e07e8cdea0c7 0x7fa832c3691335 0x8e61a683490472 0xaea833c11901ad) (w 0xbfc4e250698622 0x35a44f5506b9306 0x41b609585aa9ad3 0x28bc4e2890f1dc9)) (q (w 0x4c4836506f9362 0x26942e1899ea0db 0x29ac5f15071935e 0x41d66b389b0a0e7) (w 0xaea83bc055001d 0x1ae438c50798646 0x41f65538d4aa0f7 0x27cc5058e4f13c5))))) (q (q (q (q (w 0x41cc3ec507f9442 0x35a414581a30c8a 0x288c50d89691332 0x27401e50739362) (w 0x2914832896c813b 0x25b45c7899aa0cb 0x3242840c773148a 0xcb403e4c918346)) (q (w 0x2862841c2c10576 0x42164f09059a0b2 0x32466488d9315d9 0x27aa6c9c6c71e49) (w 0x12d415d446788ce 0x18f47844f259dea 0x286c51489eb1426 0x1d946f14f09945e))) (q (q (w 0x260c6c989989bc7 0x26c45178a2912d2 0x400c2bb90049b27 0x11c43b28c9aa10f) (w 0x378a64dd087080a 0x1d947bb5089880a 0x159415f8ef51b82 0x422419385450afe)) (q (w 0x1084016868b080a 0xec30944218d12 0x1a2c21090168c27 0x400c80281bb1936) (w 0x41b40544421a10e 0x15fc3b2866c9937 0x1a0c33e8685080a 0x400c80290870842)))) (q (q (q (w 0x2fac49044218ec2 0x2454559907e8cdb 0x1b947f4874b0c7e 0x2fae56e90348dcb) (w 0xaea7f4c5c313c5 0x412063c2c1018e 0x40d2802c75b0b0a 0x1da42105087925a)) (q (w 0x33a63c98ce88843 0x259a325c64b0f9d 0x376c4a85045a08a 0x27644fd8999138a) (w 0x2f92845ca1b12d2 0x28ba846c74b155a 0x1cea847ca230cda 0x2e52270c4e109de))) (q (q (w 0x22c78750918a36 0x423c1ac89c4a127 0x4032847c9b1145e 0x18fc5f6509582f2) (w 0x425e18882bc97db 0x41ca84cc63f1441 0x1d6c2c2890905ba 0x180c34586890aee)) (q (w 0x400c3b4800b0cfa 0x426e21087650376 0x24247bb8aef202d 0x406c202857f0aca) (w 0x1da433e868b0d12 0x108400587652136 0xb727bbd0030376 0xc6c2bf85651212)))))) (q (q (q (q (q (w 0x3dde3b08f76a137 0x21d6488887512c9 0x21d643a891112f5 0x342028e252051) (w 0x3fa4505502987fa 0x26342e1898a9fd3 0x284430f894ea13b 0x427e4eb89e912ce)) (q (w 0x428630286070079 0x3892851c4ef0e1d 0x358485186952136 0x2c202841b1bc6) (w 0x358685083fd001a 0x3896306860f0079 0x234444d891120fd 0x40041a887711256))) (q (q (w 0x405c015802d0326 0x1014517902f084e 0x70c6e09016a0ff 0x2c814907f0d06) (w 0x1a3c81b5029801a 0x428c6b08e252052 0x15dc7224d61a142 0x38966b080370076)) (q (w 0x364a722c3270575 0x64c6f18f59200a 0x119a6c9c02d0d2a 0x10142138d930d0a) (w 0x34005860308e2 0x109e7128d610be2 0x119e81b86831e11 0x6ec2028e25084e)))) (q (q (q (w 0x3ddc21087652006 0x88c01744278ed2 0x1d6c66f83e507d2 0x101420e8de30f1e) (w 0xffc2d5800b01f2 0x337e84f89808eb7 0x70c56982e320e5 0x1d6c211803720da)) (q (w 0xff4344868b0cfa 0xffc00687690b56 0x3a540148e8c8847 0x382206ec0dd1ef2) (w 0x108c202841b0aee 0x3e46308df28eb7 0x109c211875b08ce 0xffc80187650ec2))) (q (q (w 0x6ec20284210016 0xffe8188a2c8377 0x2ec2210ca351db5 0x752211c915160a) (w 0xf543d841d58022 0x27141ac89b087ab 0x119e286903c884f 0x41223adcd692115)) (q (w 0x10143b281bb0b5a 0xc9c45541bb8ec2 0x1f2c413826a946b 0x151c03b859095a7) (w 0x35862ea901298c3 0x18ea6c9c51b18b5 0x142439d447388e6 0x118c25385049bc7))))) (q (q (q (q (w 0x45405d4e0988c2 0xc0c18689369c4b 0xd7c14283469e13 0x389608f8e249eb3) (w 0x1eae3d588931c11 0x3a704c6470cc5 0x1cc2a34f778132 0xc241858934a007)) (q (w 0x404e7d882dca00b 0x105a814c1851db5 0xc3c16d503190da 0x2c1456e8efaa07b) (w 0x10543688656a0db 0x17347068772a0ff 0x3c8610f8f209c1b 0x30de2028c370375))) (q (q (w 0x3b8a775c3711dd5 0x3bc3b9425f84be 0x1ed448a8add06da 0x175426340ef923e) (w 0x195a771c6d7091e 0x23cc0dc508b8962 0xc3c22284411f62 0x426e07686268373)) (q (w 0x3b8e36b81bb1dc5 0x14fc55b80f11785 0x196284fc17d0caa 0x173469542138426) (w 0x42860be81d69a57 0x198a851c50f098d 0x65c16d50a58996 0x42a66c88416a14f)))) (q (q (q (w 0x42ae3c98153159d 0x42b6197815907d5 0x1efa857c793159d 0xdf482850b18902) (w 0x14e40348bc286fb 0x144477150b38a7e 0x1e4c54083e29dc7 0x14f285ac27b0646)) (q (w 0x1d0420750b78542 0x133c632440f97b2 0x10cc67a50b989ae 0x3c64479800ea177) (w 0x2d5a85fc317217b 0x6440f450c18542 0x2d2448a50c38646 0x1f25a4cba100ce))) (q (q (w 0x34fc43150c58012 0x3f8269fcb051062 0x121c38850c789e6 0x6ec26390250a82) (w 0x334c07c50c98a22 0xf8c86484b90b56 0x1dfa669c27b0646 0x78a864c6e10712)) (q (w 0x211416841e38152 0x1440c78ebea197 0xb415e900d00fa 0xa143db50cd861e) (w 0x4a60998128a19f 0x11fa5a8cb511459 0x7f435386ab0dee 0x43463b2893288ff))))))) (q (q (q (q (q (q (w 0x27143b489b11dca 0x434e5a8892b145e 0x434a86ac7651445 0xa443ce50d78ec2) (w 0x103429888630526 0x436e1cd8a38a1b3 0x3c7e4ec8f1f1805 0x266286ec4291629)) (q (w 0x35a470950df9cfa 0xfac2b48999178e 0x28b434b863517c2 0x1da44d88a1b0c7a) (w 0x9e42ea8a810f26 0x2b3a5e3d0d71ac2 0x17545408bc70c6a 0x1e725e3d0d70f26))) (q (q (w 0x10e26b0cd3b1f8a 0x2c546ff84d70a36 0x35840ce82910332 0x115c84f8edd081a) (w 0x2acc489869712d2 0x21bc3b7891b14d6 0x2c1483f83610f7e 0x2b746a38a1b0c7a)) (q (w 0x27ac516874b122a 0xc8c78f4e139426 0x3c7e1a88e130d1a 0x24545598add0ee6) (w 0x18f45168bc70e96 0x26c451790d71436 0x2f1e2d689eb0ed2 0x16b45e38d751305)))) (q (q (q (w 0x1da44d88a2f145a 0x1e744908e8a978f 0x17343df888321b2 0xa441498b0520fe) (w 0x1efa6bac63d10c6 0x10340328e8b9ac2 0xa446ba83ff17fe 0x29ac59f907f0d3e)) (q (w 0x24745828ab310c6 0x1d4448a891b1226 0x15a418689fb1ad2 0x25a4239815912a2) (w 0x286c31e8a2d0d2e 0x22d21ffc79313d6 0x1a344ec84130eca 0x644806447393d6))) (q (q (w 0x1d9466988b5805e 0x55c4a882f91332 0x1e4c51690af215a 0xf2669d0d704f6) (w 0x23cc07c8f43090e 0x5640a983cd1532 0x3b8c288863b19d2 0x246c3a88cd31502)) (q (w 0x1e4c191847314ca 0x1a344ec8413145a 0x1da44d88bc707fe 0x27ac2ca90d7145e) (w 0x27ac708895088e7 0x26c44c1828506be 0x27ec8638ce891e7 0x260c14288f30ada))))) (q (q (q (q (w 0x1a344ec841308e6 0x18f4516859507fe 0x26c451790d71436 0xffe5e389eb0ed2) (w 0x312c3b98f1f1305 0x1d2c48a8ab315ba 0x27ac1ff8a130b86 0x435c50d863d145a)) (q (w 0xffe3b489b1145e 0x1d9415d89331491 0x16aa239ca1b0c7a 0xf40178f79090e) (w 0x26641d89051057a 0x299448d875105f2 0x42bc1f1815708e6 0xc8c13d85d32156))) (q (q (w 0x11ce3c9857912a2 0x29ac32c8cbb17c5 0x18f448a891b160a 0x2c82648f39436) (w 0x1d4417c899903c6 0x18ec0a983cd11e6 0x1d9428889330ac2 0x254400e84731502)) (q (w 0x174c51785790646 0x78e13d87930aea 0x1494239c56113f5 0x2a243df817f0f3a) (w 0x2f647c18db7116e 0x2454582883110c6 0x286c31e83050ea2 0x2542292c28506be)))) (q (q (q (w 0x260c2928a498af2 0x1a5c4ec81e30a4b 0x28bc86b8a2d0aea 0x78e1ff87691362) (w 0x1aac1f9833f10c5 0x1f0c435820d082e 0x3fdc66e876f0b8e 0x239c51689331446)) (q (w 0x284c5178add1a8e 0x2454582869f0eca 0x15f44a8874b061a 0x1a5c4b48457067f) (w 0x28bc50d863d145a 0xffc29787691362 0xe0c82841e383c6 0x43521ffc3231f02))) (q (q (w 0x435c54cc3231df6 0x24545828add145e 0x78e51681e30e96 0x78c4c190d11e51) (w 0x26c43a5891515ba 0x78e5168a2f0ed2 0x1dfc1f581551605 0x1d840f14bc78f12)) (q (w 0x140c26790a483c7 0x188465dca59111e 0x27ac83f85c31d4e 0x1892669c5f10c7a) (w 0x5242e385c91976 0x1c148124cbb9846 0x3b8e13986b51266 0x16544f58d691ae9)))))) (q (q (q (q (q (w 0x15d44fd89b11436 0x15f44a84efb8c06 0x284c6698cbb1e3f 0x29ac59f86d31df6) (w 0x24743b98771160a 0x24ac48a891b1226 0x2d4477983591186 0x18f45168713138a)) (q (w 0x115c0f185f11436 0x1da44d88a2f0d2e 0x1ddc1b18e829977 0x3d141498d75081a) (w 0x29ac59f869f20fe 0x24745828add10c6 0x18f448a891b1226 0x5641d890528eef))) (q (q (w 0xc3417b89511332 0x35a43bb875099a7 0x27ec50d859513d6 0x9cc7718cd30aea) (w 0x181c3c98513007a 0x2b823bbc6030c0a 0x27ac2e1874b1c26 0x2b8650989b1145a)) (q (w 0x1ddc570852f067d 0x115c3b489b11976 0x18f4516869712d2 0xcfe51781e31436) (w 0x1ad44cc831111e5 0x254400e862b0116 0x4242315c9fb0af2 0x18ac2924777948e)))) (q (q (q (w 0x2cfc6c185570dd6 0x27ec21985f11226 0x1a344ec8a1b0c06 0x1814303803d04e2) (w 0x155e1d888648a4b 0x15e44a882f91332 0x1d443028607007a 0x1da44d890d30a4a)) (q (w 0x180c4fd877713d6 0x78c2f88a2d1436 0xcfc34689d9145e 0xa9c7ee89828a4b) (w 0x14fc0bc835100b2 0x170c2098c030ee6 0x206c441847e8c57 0x2ff420388d302fe))) (q (q (w 0x24cc5118ff70902 0x183c01e822f0ece 0x2bf42f885950c1a 0x2c145ec88e715ba) (w 0x28b4509874b122a 0xce44ec8a2f0c7a 0xc5c1d582e088ff 0x234c3ce81a51332)) (q (w 0x149c0cb80810902 0x2f8c5ca8ca7122e 0x2a644c1847f13f6 0x29ac5828afd0be2) (w 0x2b744898b3f1236 0x2764509874b122a 0x28b450d863d145e 0x7a458587d488ff))))) (q (q (q (q (w 0x2ff43b8817906a2 0x1e462187651266 0x151c306860f003a 0xc8c1ff8c610ace) (w 0xffe13d8a2d0c7a 0x11411c90671eb1 0x2a24155817f1b56 0x25423bbc28506be)) (q (w 0x246418283b11a4a 0xf4117877705ca 0x260c2ca860d0c1e 0x1e740b48f52845f) (w 0x329c48b8527022e 0x206c11789fb17c6 0x2edc43188d30ff2 0x260c1af82850902))) (q (q (w 0x11fc4d88c7107fe 0x30dc869862b13d6 0x20c44248a6b167e 0x2bf45828ab315ba) (w 0x1d2c48a891b1226 0x1a344ec85251426 0x28b42ca8a2f067e 0x78c2f88a1b0c7a)) (q (w 0x40415e41178ec2 0x22e42e841e381fe 0x4144017422f804e 0xffe7728c96867f) (w 0x28a456e86c7138a 0x1efa23fc117145e 0x8542e6837321b2 0x41fc56e87710ede)))) (q (q (q (w 0x11fc1df857513d6 0x18f462986c7052a 0x286c5148b0515f2 0x11fe08b8691145e) (w 0xa742568dfd0b9d 0x2b743b8876f06e2 0x165423f8983030e 0x2be462986190d8e)) (q (w 0x2c1451781171452 0x1d2c50d863d122a 0x2f444f5447f945a 0x2d4c3638add0ace) (w 0x313402c8fa28a4b 0x27ac6b485c30a76 0x5e45598add0afa 0x14943a58fd5122a))) (q (q (w 0x28b434886930652 0x18f451781171452 0x149623f8a131436 0x1ef430080171fb5) (w 0x1efc3e184cd1176 0x170c776907f1846 0x27aa2e8c30b0d8e 0x16542a485d10ac6)) (q (w 0x246c47f863d08ae 0x39dc48e88c70fea 0x24545828add0d8e 0xc444cc45d18e96) (w 0xd442fd82c310b2 0x2a5c6268c2300b2 0x170c776907f0a76 0x3f540bc81c70a36)))))))))) (q (q (q (q (q (w 0x29ac47f8ab30c7a 0x244c59f8a4b1236 0x2b74363830b1cee 0x18063a58915160a) (w 0x151c834805921bd 0x311466e85ad06a2 0x27ec30089eb0d8e 0x2c143fa8c370ba2)) (q (w 0x3f5448a891d02f2 0x25440a4874b0616 0x1a4434981c70a4a 0x28bc50d863d145a) (w 0x11fc50981171452 0x149478d89828a4b 0x28bc3638a2d138a 0x2eca292c1171452))) (q (q (w 0x3f5448a817915ba 0x18f451683230e96 0x28a451786c71436 0x1dc414e8e9e8ba3) (w 0x2be40c3860195ba 0x115c48a8b0518a6 0x14942e889830d8e 0x11fc50986930d22)) (q (w 0x28a45178a1b0c7a 0x45e516874b022e 0x14ea23fc63d17f9 0x294432b45258e8a) (w 0x35422e8c63d1506 0x1d8408b462b8e8a 0x1dde0308a50822f 0xab469d86550a79)))) (q (q (q (w 0x216636487bf1cfe 0x1bd465782330e31 0x26c2432ca6b11fe 0xd441bd82ab050a) (w 0x22ee52287709173 0x26ea479c1570c75 0x1af477289b51ee2 0x291e81f90711fd2)) (q (w 0x288254cc28b0691 0xb243db4ae19fd2 0x63c7c04bb38cce 0x2f462a388ab057e) (w 0x3a2a61bc3031161 0xd241a380e702ca 0x14fc36987450a3e 0x104c5428ecd0a72))) (q (q (w 0x41fc49288471136 0x170c3b9892b11a2 0x17ec51e4c438c7a 0x3fc45134c4d8a4e) (w 0x403c82e899298a7 0x285c8428b229327 0x2c8e1918ed0942f 0x3d2c3638359137d)) (q (w 0x3a653c76f0ee6 0x32ee27684e90806 0x422a669c19120d1 0x43c40f4d51895a) (w 0x43e1e183c50462 0x3f611380fd005d 0x26fa118c3971781 0x13a424c481f9dc2))))) (q (q (q (q (w 0x2f062e18f50937f 0x216a3bbc0690eed 0xbd41674d75950e 0xa2c8274d838116) (w 0x273c4c786bd0826 0x285450c89e113e2 0xf524c7cc87134e 0x104c5c587b1212a)) (q (w 0x260c14f877087ab 0x37143cf8a65125a 0x409486686b51ffe 0x55c1e683d7005e) (w 0xf542d6863b0b0a 0x27ac28d89d90826 0x1434643868b0d12 0xf5608b8ccd0aee))) (q (q (w 0x2c144f584131245 0xf5e6438b3711b6 0x3ec45c5c54920e5 0x429c6ef4dfd93f6) (w 0x27ac28d8d111c27 0x276418d8433190e 0xb5c51a4b8b9716 0x16416e82db12f2)) (q (w 0xc6c6e2879f050a 0x263c20986bd0a36 0x28544f089cf1432 0xb5e6438b8b134e) (w 0x3e4233800b08a9 0xf542ea84871be6 0x152408b86890dd6 0xf5c4ec40f98a1a)))) (q (q (w 0x28bc08b868901f2 0x1a2c34482d71bfa 0x37ca07cc549022e 0xaf460483cd0b5a) (w 0xa1402c8ac112f2 0x24846e2879f11aa 0x104c35e851b0636 0x273c50c898f0a1a)) (w 0x37f44d38a1513c2 0x1a242a482d701f2 0x45c2bb8c870d16 0x1f3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(10,123157383282747),(19,224855228514332),(26,222656339492894),(39,126033542186047456325828627),(47,37783101322572609461329950),(72,13624737989),(78,927842140230459543),(88,115153763410032676890648601),(99,103366241058969),(106,14351828114618972332050),(110,75262495275046689679040658),(119,13909408017268712341533),(123,1071984270166646959),(124,2854838430085516101905168026259474819457695831),(126,112162870960283),(130,7822248249101095469202),(132,9298154414233064259756),(135,29231214808626033813761762493379106538569716686866),(139,136355080093915),(144,28714792440736857998065692),(148,9445737374571684036767),(173,864779649745617045),(182,1342132618984276011),(183,1794172),(185,102266259726501),(189,792319407653467451461401509913),(192,118788325313792732328960025),(204,1612349146650714147),(214,70124486754715368412176520),(220,64987179291726390381420702),(221,129758010237125),(231,13909097259547165507620),(232,96717644530288697490612249),(234,348489188809682956153051139841527734673433),(241,101167217778845),(262,1459212463790161989),(264,11363446580124630523949),(265,881510025652614532573623066660),(269,15680214383551335211049),(274,633898146676441610717519790248),(279,37480242601799905119141916),(280,113943656841151549989601302),(284,6369414459848786694579663816376346),(287,11437481256048577101871),(288,126941269622481847776002086),(289,7121289991998452179101),(294,11584848046354197815322),(303,96718677547956825762406441),(319,1080961229026295973),(411,614076294640320205283031974036),(415,7527118359970660556956),(429,6653437517734143567478510691098649),(434,11363487114170745593876),(441,22971952030670855738851356),(446,842274297536159913),(457,846815672224806747541147992122),(467,1008926177526521949),(468,2877975834164675854366),(475,105565935583414),(476,131957302050973),(488,106663500767381),(489,9334921801040624099485),(506,14757800630218742456355),(507,3763473600595984924690),(508,123159329726664),(509,128451984265228652957433923),(511,1711488263313522753),(516,56494157425063861239738686805641494546),(519,13135613073079688339529),(528,209465354575908),(529,207274049880132),(531,105565599539261),(536,13208364209366475857993),(559,16711852056),(566,8892402629995180630192),(567,14020660535082456924340),(569,15101239382),(575,66527702081572),(576,208915598319661),(578,8781650092016235233475),(584,986402131136774339),(587,119860459299015),(592,1085496718383702214),(602,1135019818925662394),(607,9445818464106941358256),(614,1657386792527847503),(616,37782510914149167374155801),(621,125732343947000001010942022),(622,9445818464106940571729),(624,9445818463006825767088),(625,9445818463007429746864),(627,122609439637699),(652,76171182126845790267277512),(658,1531274456545517588),(662,208915598368813),(667,762599174861357561160967536676),(672,9445818463005819003055),(677,93694961127440391994794022),(683,106115154436265),(743,29017651170518961221894172),(744,107598382906339412232339474),(752,123709890928812),(754,8302025742198999892116),(755,139103322218668),(758,139103053717676),(764,12986944724889437282336),(768,69288544848913867081129281626046824485),(773,123710025162926),(776,123160269373654),(777,123160269340847),(783,29319587400939201322360857),(789,93090424430653484034334749),(796,77380144848956865694269601),(804,10920972421984172711944),(805,32342418481323986898894866),(807,15385075500416389234738),(818,1612349146919657510),(822,1035896640953155644),(828,589329584920319404785757773849),(846,1884259),(847,1603350193733214249),(854,1630363545428901930),(871,1711436585461260333),(878,139104127639708),(881,138554573168874),(882,623996742056138886411045208132),(884,138554371817629),(910,111225344864155832655814697),(912,72846599242925462586622112),(931,1603340298128564265),(937,206716306726967),(941,569517103424944621858099363992),(955,382843905034723349),(973,563016477834649641),(974,213859441066002),(975,3984938119419493122068),(976,216058464321554),(977,37783101313559912447180873),(978,218257487577106),(979,220456510832658),(980,220457182003228),(981,6652907677583645515864133500911624),(982,544986138151632969),(983,563012082405703716),(984,3615976216347537866788),(985,187475121897532),(986,3547457),(987,227055728476210),(990,3252489),(991,213310356422684),(992,167680623869980),(993,217708402933788),(994,220457316237342),(995,222656205258780),(996,124824616366432827151122451),(997,213860246470686),(998,2878034374362090684444),(999,217708537167902),(1000,130869245464505973024653331),(1001,130869835760325128897200163),(1002,72844901930781155104465056),(1003,129660910084843282132140099),(1004,233103042428978),(1005,231453774987314),(1007,3252501),(1009,3350805),(1010,68623626614880074489707731788935872571),(1012,3252503),(1016,3449113),(1018,3514649),(1019,3547417),(1020,3186971),(1021,4464364296557258154004),(1023,235302065684530),(1026,1630365194897940554),(1027,3514711),(1028,13577312605486631477289),(1030,3252517),(1031,3252519),(1033,8539350060382232735795873960894472),(1034,3481897),(1036,3547433),(1037,3186987),(1038,70126220762172394527023240),(1039,8855301913036674564132),(1041,8855491124151589601401),(1042,3383643),(1044,53171391649458777133047818628333043740),(1048,3416373),(1049,3449141),(1052,3547445),(1053,737338),(1055,3449143),(1058,3547447),(1059,3383611),(1060,3416379),(1062,3416411),(1065,3187007),(1066,1540284404982276166),(1067,563012082740985892),(1068,462835196582496211404239174350389391884308),(1072,4464548950739855573017),(1073,229254751731762),(1074,1914091971288031279),(1075,1878054926186668085),(1077,3252549),(1079,3187015),(1081,179775386009630),(1082,13135135721761327120452),(1085,3449161),(1086,3481929),(1087,3514697),(1089,3187019),(1090,1603340847884378153),(1091,96717644530287597978984473),(1093,1711436585461309485),(1098,1387144423317872681),(1100,2924855),(1101,3449173),(1103,227807264501303328064137478169),(1105,128656686538949),(1107,3449175),(1109,828761848514101396),(1111,959367887847751827),(1112,11363757331797856657449),(1113,2072682),(1114,7527140877419041595548),(1115,11363460092572981239833),(1116,93096623032126379175354388),(1117,14020390286112150356027),(1118,37782916625420250870333460),(1122,34155733495842075348115481),(1123,3514721),(1124,4612194957624632320041),(1127,4464598508477295796265),(1128,3449189),(1129,126951526295940548000292908),(1132,1616854396015837264),(1134,3449191),(1135,206724830511284),(1137,13245014476742516326422),(1138,3383659),(1139,3416427),(1141,3481963),(1142,3187055),(1145,77379554490089513994952861),(1151,3481969),(1152,762626076966171254961583095862),(1154,2810167),(1155,819747501359243321),(1156,1004420374849577106),(1157,1612415122651021382),(1158,99136086609449551411879961),(1159,131957099831405),(1160,195720318378052),(1163,1540282755446284355),(1164,100067638714425),(1168,1603407919570575428),(1169,195728774242372),(1171,229256563884092),(1172,109416642166248084786135114),(1177,15704498285),(1215,837768498012176421),(1225,1032514536209345353748117733435),(1247,1076488967493869762),(1254,136895640813640),(1291,940910601038997837015751303270),(1304,828761848581218452),(1305,544989436484976690),(1306,9187347842952517140628),(1307,37783101309053563436679236),(1308,215509513912350),(1309,2877989338365145890834),(1310,31132717844420014532444178),(1311,1008922878186094661),(1312,1711436585125814325),(1313,1711436585461358645),(1314,864790092890742843),(1315,940910600817609879935061016701),(1316,15101239320),(1317,3383607),(1318,4464391321453960028198),(1319,4464391319804625436710),(1320,3136257270044453732370),(1321,2804202360970796040210),(1322,25692477869176789232009237),(1323,13208377722364716572713),(1324,216059135492124),(1325,29622077164319030204915767),(1326,1878051627853299732),(1327,3800452668132514504777),(1328,93695551328666912121307177),(1329,93694961032856553415655449),(1330,3481957),(1331,3984978655114875707442),(1332,1531305793096949842),(1333,3481959),(1334,102763159162152673310318617),(1335,3088741),(1336,131405465510046),(1337,3121515),(1338,1630371791967707210),(1339,1630365194897940522),(1340,131404995747998),(1341,2711877),(1342,1342104578082299938),(1343,102266796671027),(1344,112163139592373),(1345,195720318345252),(1346,1603335349118509092),(1347,3383655),(1348,11363757331797856657444),(1349,1121496924677259414),(1350,20737630264),(1351,1540287703517159503),(1352,1040449724912951465),(1353,1121528813937238200),(1354,1121528813937238197),(1355,108211478892380371997573199),(1356,11584834534455804092442),(1357,4464440851153048338457),(1358,544992184458739750),(1359,544996034964029478),(1360,1153058409375342775),(1361,1139547610493231287),(1362,4464440851152175808532),(1363,3088713),(1364,195719982514212),(1365,1711436584387829820),(1366,3088753),(1367,23958855736),(1368,2924853),(1369,3416405),(1370,2793801),(1371,544986138151632964),(1372,2793781),(1373,227806659927695040259314450457),(1374,2924885),(1375,1607831801718931476),(1376,3514709),(1377,824258248953872534),(1378,139101912703165),(1379,27918278712),(1380,4464526444837890195512),(1381,4464494916890578583572),(1382,75264524646595421894131848),(1383,77380144655277889508679840),(1384,20871847992),(1385,33852800929542432855785502),(1386,869299193969549462),(1387,33249260510082084213694514),(1388,1153058409375342773),(1389,1040432681274646678),(1390,3416445),(1391,3121529),(1392,9298212978621948969053),(1393,563016480049299512),(1394,1085496718383702087),(1395,1153058409375342761),(1396,1153058409308233897),(1397,31132865413871204544430121),(1398,1711436584052072507),(1399,1121500773102297238),(1400,12544177830023884349465),(1401,77380144655278989221634208),(1402,77380587377136758183862432),(1403,932357836096700611),(1404,1603350194404778020),(1405,25569468472),(1406,3449209),(1407,2629943),(1408,1878069771338784859),(1409,139104396091548),(1410,3416421),(1411,13171335596735547645977),(1412,36573585135081779057991705),(1413,113262516822174),(1414,1040432131384615062),(1415,1071984270166909129),(1416,1071984270166646953),(1417,869297544769233046),(1418,196819494158374),(1419,1612349146651091017),(1420,3121493),(1421,14056689230934203318292),(1422,77380587593332631719747760),(1423,29621818896386251586568212),(1424,37782326334113491792052260),(1425,918840439003750548),(1426,12544168813477774123033),(1427,6936804533563909546151),(1428,554661217752650394307654287442),(1429,12765583798754507153434),(1430,12987016787982039982112),(1431,11585118262331840045082),(1432,869297544769216676),(1433,1711436585461309493),(1434,1711436585461358651),(1435,13208364209366475923529),(1436,13208377722364716834889),(1437,4058770141606545268804),(1438,89464679944441726964629529),(1439,3383639),(1440,28413151353713250492006420),(1441,1603340847884443689),(1442,1860096053819924562),(1443,101167350997015),(1444,4464526443737237594137),(1445,13577312604387119833129),(1446,12986944727639021772832),(1447,1085495069049020623),(1448,3449080),(1449,3407993),(1450,3121273),(1451,544982289659494420),(1452,9445818463007429755055),(1453,8560329682881969725576),(1454,2924665),(1455,76473450290568017609162921),(1456,1603328202158710820),(1457,8781695141206379839646),(1458,1139516820946329748),(1459,9445602263833278406807),(1460,16711868500),(1461,16710811732),(1462,84627500849882925092773908),(1463,216059739791394),(1464,72846340961471986796920994),(1465,968387181864665239),(1466,1067481769648562348),(1467,869299193969451174),(1468,1085495069048692899),(1469,70126220762173494508462216),(1470,70126220802705891154796680),(1471,14228742341),(1472,32342123319906909152313362),(1473,856686849419560108617013616683),(1474,3984938123268387938377),(1475,3984960641266122113097),(1476,76473450493255290950525101),(1478,93090424349585941761245209),(1479,1711436584052072501),(1480,1697907642758479892),(1481,208915598762076),(1482,12618036868861838114889),(1483,32644613074284487656251417),(1484,1603340847549161545),(1485,12544200348022960726041),(1486,12544200349122673680409),(1487,207266331328604),(1488,206716306628633),(1489,11363739320698083385380),(1490,11806208973589176557600),(1491,11363613216609780801565),(1492,11806208971939237896224),(1493,12617964804669589348377),(1494,1121502422638174372),(1495,10330469444392132485142),(1496,195729177788484),(1497,1022646675111050293410137563159),(1498,1153058409979224233),(1499,208915598762044),(1500,101167217803285),(1501,2547993),(1502,1139547611097522360),(1503,195720251088973),(1504,37782916801083178608140338),(1505,3136320333084090449948),(1506,13208332681418425950249),(1507,626470505776470891033460605081),(1508,120960574455877),(1509,117107921231941),(1510,8818593132952688189590),(1511,9335137998564702781628),(1512,66196547819683041766604948),(1513,767549120891854861372280422425),(1514,1711436585058926652),(1515,1751948089373245458),(1516,1603350193397932105),(1517,959370086870974617),(1518,117111142907997),(1519,206716306530329),(1520,77378373745326066475860128),(1521,13208904702351500918822),(1522,13577312604388260913200),(1523,13577312605488510935113),(1524,1121499673590669476),(1525,1878133001713328188),(1526,563009334230417468),(1527,101167217672229),(1528,486442641329111076),(1529,4464382312605236363284),(1530,195720318378020),(1531,1044962120432017571),(1532,1071983718196240547),(1533,4464553466435654320178),(1534,66527702040612),(1535,1531274456680013844),(1536,1153058409375244457),(1537,544989436686442532),(1538,29319808824936074954014793),(1539,106389641527147773230243913),(1540,1531274456680013892),(1541,11364045560524539576356),(1542,1531277205727518793),(1543,13577312605488510672937),(1544,12617996332616565317657),(1545,195728975347748),(1546,544983389372465174),(1547,12986944728738600329241),(1548,1071983718196240559),(1549,1544788004811014176),(1550,240188780772717484930513690649),(1551,89464679908407982143356936),(1552,208919893876828),(1553,4464548966684787482649),(1554,29622150960302523693850649),(1555,66527702114372),(1556,1612349146650828835),(1557,4464526443738177142804),(1558,242661940067096226279310377001),(1559,34156102471260893585268777),(1560,12987016787982040137801),(1561,13208364209366475661353),(1562,93090424309049696622772249),(1563,11363757365882918445097),(1564,1085498367583789254),(1565,3121505),(1566,563016481123303480),(1567,208919893876844),(1568,115154796297076621940506660),(1569,309516143240251341830344900667),(1570,68727597834332),(1571,563016481458847800),(1572,2892119),(1573,1711436584052023349),(1574,2089328378258941740597820128682023),(1575,230905831194684),(1576,12617996334815924117529),(1577,9298240005711365873700),(1578,14020088508102268952661),(1579,12986944727638283100185),(1580,33249260510085932840009801),(1581,12618036865013211799574),(1582,1603343596931948585),(1583,121504424468593),(1584,614085967448978315447620894901),(1585,106389641527147772022104089),(1586,1477227412391010374),(1587,58337681405927365620793497),(1588,1531274456545697812),(1589,13134644792563941941321),(1590,1657393389933281360),(1591,959370087072440467),(1592,1891580569482674205),(1593,986393884329623710),(1594,4612194975768520573001),(1595,13577312604387119996969),(1596,1603343596327903268),(1597,1540314091527749702),(1598,11363464597822077575204),(1599,23576045938027306682605586),(1600,1540340484101824594),(1601,3615985224646304251954),(1602,106115154305177),(1603,15705358435),(1604,29622077164319030540410921),(1605,1531274456948449353),(1606,27808430166964307958767641),(1607,11437274092115052650534),(1608,37782732306603249683062825),(1609,1067476271016558792),(1610,8633941019887496151101),(1611,1794106),(1612,123159933067357),(1613,66499000716590270525923474),(1614,1004408282839204014),(1615,12617996332616565530703),(1616,106398090135930782821769248),(1617,1076469725167837367),(1618,596758434119163686108693807280),(1619,14020606465495427686492),(1620,1040435979876753577),(1621,107606351922296704683540516),(1622,167680758104094),(1623,196819964190758),(1624,72846562326919315621159088),(1625,981901272838471763),(1626,1058459725174702275),(1627,1153058409979248809),(1628,123156108107928),(1629,1076474123549687954),(1630,7822104082230603603991),(1631,1711436585126076507),(1632,13577312606038266601520),(1633,60755311598650549368701076),(1634,11437233557518980358191),(1635,25390246441303527272054812),(1636,22971951976621062603735068),(1637,1585320401457225760),(1638,113812272791734),(1639,1540282755714834502),(1640,23576414872910430543773720),(1641,846777347407716521),(1642,1711436584051974173),(1643,1711436584387518493),(1644,132507057873052),(1645,963886874597425235),(1646,563016481123041336),(1647,5111721881338268745142994316787762),(1648,11437373172956055117849),(1649,9445818460807802511536),(1650,77378373745326615895974041),(1651,77379554359467531004412061),(1652,41210956487186993291531205094705529025),(1653,1071983719337287846),(1654,96717644530288698296016921),(1655,89464975092337560468619289),(1656,1053942376752324662),(1657,819747501359702073),(1658,12617996332615760011289),(1659,959372835851509917),(1660,34155733437280435375947804),(1661,96718677547955176495046704),(1662,11437260581316170539046),(1663,123159933796447),(1664,1540282755714834454),(1665,111225344855148633401073705),(1666,1531274456545771597),(1667,1531277205324841037),(1668,58488567395540523664531307707026997273),(1669,22971951954095916701679640),(1670,25390246315180194898550802),(1671,27505866598602031528951835),(1672,104465954168855),(1673,1153058409979633848),(1674,14462751792134214746151),(1675,104575662488404121520398365),(1676,8560329699376322068646),(1677,240184851173444856839588266012),(1678,12544222869319833788441),(1679,8633941001195530043449),(1680,27506124907062259125338139),(1681,2679109),(1682,968378385838825625),(1683,96718234826099057001693225),(1684,9445602264933595480097),(1685,1711436583582261277),(1686,12986944728738533318729),(1687,178675874381854),(1688,3992318001811002084079546990054010034137038866),(1689,1878054926790713394),(1690,1878059874593038386),(1691,218259165700130),(1692,1715924790651093024),(1693,213860716535842),(1694,1531273906789957709),(1695,126034132639500296744484900),(1696,1531274456948449348),(1697,1040453574143320214),(1698,16711868440),(1699,1711436584387567645),(1700,1657386792662081613),(1701,12101424440460393652249),(1702,12987016787982039982109),(1703,99136086609449551277662233),(1704,195719647174733),(1705,11363577187812761837597),(1706,96717644530287048760139807),(1707,1540282755446382614),(1708,1603340846676647972),(1709,886454532439454422123831173156),(1710,1603338097897578532),(1711,1040449724778659998),(1712,124835942883499305475727394),(1713,8523382168581385207958),(1714,486447589131436068),(1715,105565330595899),(1716,14363033683),(1717,102266125508775),(1718,1085498367583903945),(1719,12101446958458664722457),(1720,84627943612281336904228872),(1721,128654940856372),(1722,2941249),(1723,12544222867120810532893),(1724,14316384837784073674811),(1725,479133691420902080673191778141755505082393),(1726,1540292101295194191),(1727,197368914526258),(1728,1531274456545533971),(1729,93694961001328056549556249),(1730,1878059875398467634),(1731,1747465382211977244),(1732,1121527164602867913),(1733,1540282755446382662),(1734,37782510954696409239478325),(1735,13577366650333440614441),(1736,1540282755446251587),(1737,12618036865013413126166),(1738,6166585413865649138679527527186440),(1739,120960574849045),(1740,1603343596932210761),(1741,1697919189308506192),(1742,4169446090902021226537),(1743,107597534220988089853354004),(1744,1896077572711030825),(1745,954855485818429480),(1746,187473309876274),(1747,14056842373115293614154),(1748,2810137),(1749,1342130966160039973),(1750,77380144857966262831554733),(1751,12765570287955625025562),(1752,1891580569146843189),(1753,1085496718383702182),(1754,127244054529256658508742681),(1755,11363464596172608577555),(1756,9187518980837935972488),(1757,1540278906216013846),(1758,11437233557518980341782),(1759,37782289553216984526004249),(1760,1121500773102297254),(1761,229253677752355),(1762,486442641329258546),(1763,869295345141883030),(1764,15532644931812305838116),(1765,3023205),(1766,4464621033075992297528),(1767,83568722632727),(1768,170980635459634),(1769,103366736637257697078992921),(1770,215427259018350419494434127897),(1771,139101912670389),(1772,31133049908326391303356434),(1773,255041945254959781412753186841),(1774,1544791303614152742),(1775,31133455808773400576704534),(1776,959370087072440473),(1777,77380144857966262764544176),(1778,195720250826797),(1779,1711436584052072493),(1780,1067456478129332397),(1781,209463542431794),(1782,1711436584387780668),(1783,3136257265096450080786),(1784,29621892683360896285032473),(1785,75264229467180991491211424),(1786,13135613063733839470612),(1787,26106159122),(1788,6896781869252390906636369075257364),(1789,1085496718316462281),(1791,15385147558010427162674),(1792,4464553468634811793458),(1793,1139531116543770772),(1794,68727597793340),(1795,132506654728361),(1796,1612349146650951747),(1797,88255385108873683681992741),(1798,14021056788617881100317),(1799,1531274456948449300),(1800,4464494904794943995929),(1801,3854113441940431118540207274115094),(1802,15237262836703147900950),(1803,12617996332616565317663),(1804,544994384287301682),(1805,1029994525652250587690699112473),(1806,68727597662268),(1807,12175256455500821782597),(1808,4464503924089967542294),(1809,14021128846211247677481),(1810,10330604554030355259400),(1811,103366736655276494440292377),(1812,14020088499304699273269),(1813,792371088051650842042852253704),(1814,1531292598890307604),(1815,1711436583985127484),(1816,7140240110045289810226628444880928),(1817,831994842449487004186045874184),(1818,2498855),(1819,1878054926387961875),(1820,1400667318371532822),(1821,11806208974138999431207),(1822,11363464596172608692259),(1823,1878054926186618899),(1824,3121473),(1825,1076486766054400162),(1826,1121502422705283236),(1827,968380035307593881),(1828,1080969476504428716),(1829,4868350291209779315008970356457608),(1830,1139547610493231288),(1831,12544348973408069525572),(1832,1540284404982276118),(1833,102763306790157804699557913),(1834,99135717566478937183559705),(1835,213307940339721),(1836,84628386424216047893815318),(1837,77380144857966264442429647),(1838,8560118005452407636007),(1839,195717969240100),(1840,64684652652883257077194898),(1841,77378373754333815083688096),(1842,93091900048575592447320089),(1843,1711436583984922653),(1844,99135717629538678218235929),(1845,10920765256401179451430),(1846,12618036870511374032969),(1847,25692699261632521009700889),(1848,1085498367583641769),(1849,75264155603631956639121576),(1850,117658147291287),(1852,6815701749346197538292087801585689),(1853,7951516687150691082033133873602585),(1854,84628017358724685541613588),(1855,1387139475112747028),(1856,1040437629345521833),(1857,881445952768691939758376714258),(1858,2804202359321729925138),(1859,846835614888675926856542920724),(1860,1540278906820091926),(1861,8376877828248317688804182776365084),(1862,9187325324954648723604),(1863,544994935116832809),(1864,1008927823371681944),(1865,1139515721300426910),(1866,851282594758877330),(1867,1080969476370210990),(1868,66527030820914),(1869,66527634800690),(1870,130305551278274),(1872,215509111209993),(1873,34155032438498081972142108),(1874,963875333819523218),(1875,12986944728738130567197),(1876,544997684500004920),(1877,15386372533259505950771),(1878,76473450484245892672528553),(1879,1071984270166581417),(1880,14020507397294648033377),(1881,4464553468634677575730),(1882,130306960498860),(1883,8855513644347206090934),(1884,1878060973500547109),(1885,4095654622004349616158),(1886,954870333856481429),(1887,8486331036854419472534),(1888,131405465313438),(1889,1153058409375260841),(1890,1153058409979240617),(1891,77380144857966264442167465),(1892,6863008519275973943350),(1893,869298094457921684),(1894,4612172463818503004233),(1895,34156213174252132622835785),(1897,1711436585126027349),(1898,864788446912536744),(1899,14462751801482010001480),(1900,14646948997100780822546),(1901,195721459228708),(1902,66527030706212),(1903,7822248249101095469207),(1904,66528037658660),(1906,1711436585125814331),(1907,1040437629546848425),(1908,544986138285875268),(1909,1711436583582212125),(1911,4612231013360290168885),(1912,1747458785142210588),(1914,94569275646117),(1915,1711436585058967643),(1916,101167216959525),(1918,15347943288499343622152),(1919,207265190436932),(1920,959372836119945369),(1921,188572821504050),(1922,101167216959509),(1923,195720317820963),(1924,810731503931039785),(1925,4612194979067860787273),(1926,14056671215985937924118),(1927,11437233557519181594646),(1928,116561924366499),(1929,7822248249101296885912),(1930,6491123774564741343056225133461536),(1931,103366958043226976517808153),(1932,855785096552456355),(1934,103912238424172),(1935,14295834648),(1936,11476992165),(1937,1540314092198912087),(1938,5111674833571630311806885086691495),(1939,4612194975768654815305),(1940,1711436585125765173),(1941,959366237774971033),(1942,93090424327065194845323289),(1943,569516497928940579173858312344),(1944,968374537346662553),(1945,1044962120431870115),(1946,1878051627987542084),(1947,14020088499305101926459),(1948,11437247068867953737750),(1949,72845197051658138817970329),(1950,70125113957525223174865049),(1951,8560329686730864517286),(1952,29621708139352918076047401),(1953,855784546662473897),(1954,195720318345284),(1955,96718677692073663307112473),(1956,102265051635863),(1957,1080966173539803194),(1958,873787398487720084),(1959,4612172461069388365874),(1961,94905288791508336031121434),(1962,3984960641266256355401),(1963,4058770141606545367113),(1964,11585118262331840045098),(1965,122607896027295),(1966,1076461478293659814),(1967,1008908583193346100),(1968,4612194979617281056841),(1969,36573621997040880392273975),(1970,4464553463685130420279),(1971,77380144655277889710039200),(1972,77380144848943669944123561),(1973,963877533245440151),(1974,9187302806956243468435),(1975,954871434978828435),(1976,1711436585058967637),(1977,869298094323507353),(1978,9298154414233064259749),(1979,873798943896707223),(1980,102265185853589),(1981,11363487116369768685587),(1982,103915929772194),(1983,2072666),(1984,121510733455532),(1985,107605761603952953134563373),(1986,9150593986731289845845),(1987,31133455840301347552960562),(1988,869297544769233062),(1989,264946674347497482404600463388),(1990,846777897163497635),(1991,96718234970215894479085593),(1992,9335174024611331842232),(1993,1040435979876753583),(1994,864791194214801465),(1995,4464548965035050205204),(1996,76473450484245342916714665),(1997,963885232645791938),(1998,8781695141206379913374),(1999,524942193923181557990164701330),(2000,594281343638898662748470952072),(2002,995412076083191954),(2003,10256777044239291965461),(2004,1040435979809628329),(2005,1711471770639016027),(2006,22971509232241996432949276),(2007,132507192058014),(2008,113262651236535),(2009,873803341943267476),(2010,1085494516742807721),(2011,1040437629076971670),(2012,123149664657433),(2013,96718677547956825762471968),(2014,1040449724778561682),(2015,7010591510957521100953),(2016,990909029164458135),(2017,6936804533563641110676),(2019,563016481458626613),(2020,8560212598639050645640),(2021,12544767872495180750916),(2022,4464382312605236477972),(2023,544757999817130445397331189810),(2024,72846303896839356083912840),(2025,77378373727311667630825632),(2026,563016481458896932),(2027,1925210),(2028,13208350698567593484329),(2029,871594416043363449824990142472),(2031,1765453939111059511),(2032,255045269985485213823152980018),(2033,486447589131583538),(2034,508965587268436018),(2035,824258248618221716),(2037,8634085150474573422660),(2038,66527634685988),(2039,64080005230591513344573586),(2041,3080440),(2042,7896044216645155479575),(2044,12544794894100998365252),(2045,1121499673456353444),(2046,824258248953856148),(2048,64080005239605309669081234),(2049,990909029164687507),(2050,756688308402659385),(2051,1135024768069632083),(2052,963886880972759098),(2053,869298094457921700),(2054,918840439138066596),(2055,1080981572541087827),(2056,112163609419939),(2057,927847638459932822),(2058,90717830266948),(2059,123157786034344),(2060,113262516879511),(2061,9298212981921290027208),(2062,990912328102305951),(2063,25234964536),(2064,1711473419906547771),(2065,7121267470700773654676),(2066,72846562344933714600403120),(2067,1711496516295360637),(2068,1603350194001715241),(2069,1607853793696292923),(2070,1693459025222631545),(2071,138554573144173),(2072,15052921508301967499330),(2073,1004415980024684738),(2074,1711499815500619836),(2075,9298240005718077505736),(2076,8265096210409544024148),(2077,76171182126845789596090436),(2078,869299193969549478),(2079,14020579443897663463516),(2080,94569275629715),(2081,963883583378350277),(2082,1135006073419169829),(2083,195720250949668),(2084,138554169327684),(2085,72846488535439421625344175),(2090,779216205366214819),(2091,841875396936855634204349661252),(2092,9298194964216057405525),(2093,7822284278442500808763),(2095,544982289659494429),(2096,2580791),(2097,4464494916890578559001),(2098,864793395117137981),(2099,10404369016175146000402),(2100,846777347407683748),(2101,105565196853305),(2102,1878102211830980715),(2103,14020660535082456973498),(2104,9298167936026860560442),(2106,105565600006207),(2107,106663500800151),(2108,869298094323605668),(2109,13577366650333441122352),(2110,13909205359683929710617),(2111,1603350193397997645),(2112,14020390289414376366172),(2113,75263454537274165730443410),(2114,9298194964223439454301),(2115,1909658199104921660),(2116,14698455232),(2118,4464621031975742414896),(2119,9298212981919142330436),(2120,12618036868861838139465),(2121,93694961005834405761302553),(2123,846777347407683732),(2124,138554169589859),(2125,12986944727638283362333),(2126,8265096208206829166646),(2128,10920724719606218121224),(2129,72846488485888830205403332),(2132,846848913330968638203718336581),(2133,72846082535912671397879967),(2134,77379554359467530467483801),(2135,72846082535912671397879968),(2136,14316384837781590286364),(2137,841827035144198526891679121442),(2138,72846082585455016682102953),(2139,102761830983068566870712357),(2140,1477241706377764937),(2141,103366958029716177233043481),(2142,7932973754488771240105),(2143,7932973756138441334953),(2144,36573142359167619555549221),(2145,58337349310489194053025928),(2146,954852741670437013),(2148,9445872508950931841197),(2149,15975159621799385546774),(2151,1860040527677186101),(2154,1794154),(2157,14462598670297579610158),(2158,196825936879654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a16bc56b13f5 0x45a1eac8cd150e 0x248207cc0f905ae 0x104c84743d587aa) (w 0x3e434489d913d6 0xd6433640f9822e 0x15dc07c43d78826 0x104c7f540f9822e)) (q (w 0x406a233c9eb13b2 0x19b608b80f90d12 0x263e0cb83951b81 0x2cdc5c5d06d11b5) (w 0x2a2c7308dc09bfb 0x41b446d8be3032e 0x3a0a730c3270afe 0x2c1456e85271a8e))) (q (q (w 0x29ac20884070fb2 0x242c1ea828b11b6 0xf5621989691332 0x2f8c183898f02f5) (w 0x398442e88db138a 0xc544a888af20da 0x25a480b83d50afe 0x27ec50989b113b2)) (q (w 0x1a2451189330aca 0x3e408b8c870d16 0x3e650d8a2f0cda 0x3e607c8757022d) (w 0x3a1eacda312bd 0x5e458f466d82e2 0x104c15e82bb00b2 0x263e1808c2c8eaf)))) (q (q (q (w 0x22b258fc28b1be1 0x2eac04582f52196 0x3e63b280f89b47 0x14ec5dcc1791771) (w 0x234444d831515f2 0x1dbc145892b1332 0x284c36385c31782 0x28a44f58d6913f6)) (q (w 0x40ac6354df18c7a 0x3e46f881169cc3 0x154c08886229cef 0x24ac49788a7118e) (w 0x1bb402f876f0bf6 0x267c80489a520e2 0x39dc4d589a91342 0x28bc07c8765205e))) (q (q (w 0x2bbc0408e129cef 0x276473089c49c27 0x1a52730c6c713d6 0x3e473b81170b02) (w 0x2764209903a9cef 0x39dc3478e8393d6 0x39de3b280f9022e 0x3a7e11082230581)) (q (w 0x39dc08b856f0d29 0x104c4ec4ed181f2 0x39845144ee393d6 0x1d942b585189ddb) (w 0x3e408b8ed10d1e 0xf444554e779cee 0x3bce3768a229da3 0x45c07c857b0d29))))) (q (q (q (q (w 0x3bcc6fe4efb9cee 0x28bc51489d913f6 0x1d942b28c871446 0xcac3478e7701f2) (w 0x405c6fec1171df6 0x3e434a81170b02 0x39de77689b08d2b 0x27ac4ec8f0b1425)) (q (w 0x1d9428c4eed8c7a 0x1a5434780f90a33 0x1d947414efb822e 0x45c34a868f01f2) (w 0x1a542b58efa8d2b 0x2c5c4ec4695822e 0x23745148ef313f6 0x40bc4c18f291256))) (q (q (w 0x37f407c89b10eca 0x15d480b40f9945e 0x1a546fe80f90d1e 0x45c34a8565022e) (w 0x35a464440f99436 0x1a564c189d912d2 0x104c30f87450f61 0x26744bf89a51276)) (q (w 0x547af899f12ae 0x369429c4c898c7a 0x3a0e00a89a69bfb 0x27644b4861f12a1) (w 0x1d8407c461f9306 0x3bee0528ebe81f3 0x24ea78dc4131bf9 0x40244b6897f1576)))) (q (q (q (w 0x3d4653f9039002a 0x1cfa616c35f1859 0x37aa7d1c4c5097a 0x35a4576863d0516) (w 0x3f1651789c51332 0x276478dc63d1e35 0x3fa6178817a9fbb 0x291a7f5c4d112a1)) (q (w 0xa142684ff18eca 0x1d1453482bc9fef 0x3ffe3b2901a94d3 0x14e02980fb00f9) (w 0x2a4a07dc0f91529 0x1bac26e4a9381f2 0x104c58b8fe10cae 0x146c31e87d914ca))) (q (q (w 0x28bc2e18f5089bb 0x170c6444f51a072 0x3d4481c856f19be 0xccc7418a1314fe) (w 0x2a4c17283310636 0xe5470940fb81f6 0xd6431e84331886 0x27ec6b489d91f8a)) (q (w 0x27ac2c389b1138a 0x189c44885029527 0xa4414987a51942 0x3d3c20a840d0292) (w 0x27144fd8d6912a2 0x231c4998ff91362 0x24ac497889b114e 0x115c3b28c87207e)))))) (q (q (q (q (q (w 0x1c4c4f58a930b16 0x170c4f54a9381f6 0x2a4e5178a931887 0xaf415f84b501f9) (w 0x15bc7ff40fd80a6 0x37aa549ca1b1526 0xa142e18b8f0c7a 0x27ac4e28d691306)) (q (w 0x28bc54980fb1362 0x13446a24c899436 0x27ac4e28983050a 0x322454980fb1362) (w 0x3fac4c144d1945e 0x13445094a93938a 0x2664648896889a3 0x27ac4d885c3138a))) (q (q (w 0x2542644c3150656 0x260c80b8e53066a 0x4204495889b138a 0x3ec64489eb0b86) (w 0x286c5098a2f09a2 0x3ec6f889b081f7 0x3ec2b7851889a3 0x14642688a2e8a33)) (q (w 0x18f41428bc089a3 0x28a44fd89830d8e 0x3bb228cc9b113d6 0x134428c8a290ade) (w 0x3c2a07dca2f01f6 0x3ec50d44d19ec2 0x17ec51c40fb9426 0x416c7f4898a8a33)))) (q (q (q (w 0x1ed47a34c89936a 0x5e45424c919262 0xb9c175893c9943 0x3e43c6875c85cf) (w 0x5e472e4cdf81f6 0x351646e8db5162a 0xaac4178d690f6d 0x18f4142895100ce)) (q (w 0x35fc26e4a45948a 0x24fc4a1851b1aff 0x10cc58f4e138c7a 0x27644fd89511332) (w 0x8a431c4b1f9ad2 0x5c47be819507d6 0x18e613d81f103e6 0x2bc47948655055d))) (q (q (w 0x1edc44b8925105e 0x19c1af82850a36 0x3a0e4c7895e9cbb 0x146c737c3011cdd) (w 0x298c26e89889ddb 0x18f4431883d11b6 0x161458f4f0b8a36 0x2c7e31e80fb0b02)) (q (w 0x2bc44b64f519436 0x255c452832b1566 0x104c2198ddb1756 0x3d862c0899c9bb7) (w 0x26844d3893b1bb6 0x40244c285851336 0x3ec66f89eb1ea2 0xb9452289829bb7))))) (q (q (q (q (w 0x376c18a832113d6 0x16044e74a4599be 0x258c4a3851b1cde 0x27ac52289f112f2) (w 0xc8418f831501f6 0x3d82522ccdf1bb6 0x25b44ab893b1cde 0xc7c1908a452012)) (q (w 0x337c4f58ddb062a 0xc8607d856b01f6 0x258c4a38eed139d 0x25c24b1c9f112f2) (w 0x13747ef895b0302 0x3c2c83f8901152e 0x233441788a511b6 0x146c3db88631c26))) (q (q (w 0x30b44af44dd8c7a 0x18f426e89c912ea 0x24ec737899c89bb 0x1374804896d12ae) (w 0xccc2b58a7f12c6 0xc6c2c083270662 0x337c17289eb0642 0xc8607d80f90f1a)) (q (w 0x3ea26ec6c71451 0xbc45e949018b02 0xc543ae49638516 0x24041908e7692f3) (w 0x2a8458f43219436 0x3ec190879101f2 0xd7c1758dd48643 0xc8450d49018516)))) (q (q (q (w 0x15ac07d4321992e 0x18f46bf40fb8642 0x3ec51743218a36 0x291657f896281f7) (w 0x26d44c5894102f6 0x250417889df13b6 0x2c7e82d898b136a 0x24da5e9c3350eb9)) (q (w 0x2e72616c2e705e2 0x42144a38c4b1632 0x2f5e2938bd699bf 0x26c45098ff712a1) (w 0x35fe4e28983145e 0x27aa6edc3dd03e5 0x32f44ed4d7f9afe 0x384e209899c997b))) (q (q (w 0x39de39f84e30a29 0x1b9a767c6b71d9d 0x37444b14f0b8972 0x27146b489990516) (w 0x37464fd89b112a2 0x26d44a089631315 0x33844c84f5193b6 0x3ee3b080fa9ec3)) (q (w 0x19927e2c0410471 0x188a7f0c6f9034e 0x3fa62fd81418282 0x312a79ec32f1e79) (w 0x3fae14285c31bd6 0x387a75ac22b1d69 0x13ac8194e1f8946 0x3ffe1878b649fef))))))) (q (q (q (q (q (q (w 0x30b2804c7892191 0x6fc6af4c2d877e 0x3d4e1428f529abf 0x430a5c4c6e11711) (w 0x6fc6b1502b84ea 0x22f614288bc9ac7 0x30127ecc6451fb1 0x1e4c31c4c058a36)) (q (w 0x216636588588c73 0x3dca121c37f0485 0x2477d437f870a 0x3dce034853a9df7) (w 0x1a603485c50a75 0x28b258ec50f1639 0x36042e8503381f6 0x1e043458bd28ba3))) (q (q (w 0x3b0e3478ec297a7 0x266281dc6ed1d9d 0x3faa81fc9511822 0x1d845178a130a36) (w 0x3fae4fd89b113d6 0x324e39e8c930e6d 0x229c72784590a9d 0x161c49589cf1136)) (q (w 0x286466f8d8d1896 0x269c3a085f120b2 0x18f44f889e11412 0x11668198feb0ec2) (w 0x1e34344851316b1 0xf435a89d909ba 0x201c49290911176 0xa5451787ff0f6e)))) (q (q (q (w 0x25424d3c51b050a 0x27ea4f0c9c5171a 0x18e24d3c9eb134e 0x16044ec46398662) (w 0x1e4414283211413 0x7431c8e8296b3 0x2d644a185811392 0x2d661af8285052a)) (q (w 0x320c72e8433127d 0x27225c6c2850a36 0x2e344a1895f131e 0xa145ac868b0d12) (w 0x269c4f5858506be 0x269e26e8f28931f 0xa146b487b7124a 0x181c30285f1131e))) (q (q (w 0x1d848198459145e 0x116634e8a1b1362 0xa2c4cc498f945a 0x5243ee806a96b3) (w 0xa4475386230f3a 0x393c5ff8d910526 0x226c45387db118e 0x146c576892b125e)) (q (w 0x308453447dd8b86 0x2e365598add10c6 0x2416608890512c5 0x17c44e287dd02dd) (w 0x27ac4fd80fb1426 0x22aa3eec9b1131e 0x18f43ee4c2180b2 0xa2c7c347dd9436))))) (q (q (q (q (w 0x320c21989d899bf 0x2a5434489990516 0x27ac28d80fb0be2 0x119c5174d8d93f6) (w 0x363455086890eca 0x37c44d8878f0ec2 0x260c4d88761145e 0x1f744c7863d1436)) (q (w 0x2eec73e44679436 0x1f760a482f112c6 0x3742233c4671459 0xf5c511498f8b0a) (w 0x1d944e28a2f13b2 0x1e344c789790d12 0x160473043d793d6 0x18f41eb8a2f1452))) (q (q (w 0x26c450d89830ec2 0x266431e8cde87af 0x398c01e498f93b2 0x1e447d882db0c5e) (w 0x16044c74d8d864e 0x17c450d89fb1ad2 0x3ec30386051b1a 0x170c1418f4e931f)) (q (w 0x35a451789991266 0x10ea6c6c9eb1426 0x97438c4dd19d12 0x13fc46c8b389be3) (w 0x36a46ab48d98dda 0x5143114e599cb2 0x2436219890c9cbb 0x28ba704c4351c11)))) (q (q (q (w 0x25c02b4e299c52 0x146c5a0405780de 0x2c6e58d87729683 0xfa41f1810102b9) (w 0x1d243b484669cc3 0x210647f884088cf 0x28a44ec903b1445 0x27ac6438a1b1426)) (q (w 0x2a4e1418a929cc7 0x284c4c182850c3d 0x2bba741c9b113d6 0x28627c3ca8b1616) (w 0x2a4c4c14a17942e 0x3fae3c08ec49527 0x1dcc3b886bd15c1 0x1cd4124827ca067))) (q (q (w 0x357450c503b8e7e 0x9c40d981f09abb 0xcc43c78cb684e3 0x41361758c34996f) (w 0x398613983b11cc1 0x15bc3b287612035 0xa0c796446788ce 0x406e00e81f29e5b)) (q (w 0x26c2827c0ff07d5 0x11641eb8983131e 0xf5e23387490ed2 0x253a22cc2290329) (w 0x275c4c089671dda 0x724c7c9f913d2 0x18e634586390b0a 0x28a2776c48b098d)))))) (q (q (q (q (q (w 0x31ae50d89d918d6 0xf5c301876901f5 0x13b433b40fb88ce 0x139433843d78ce6) (w 0x3b0433844e589d2 0xc7c65444ed8cee 0x414e23581f0a0a3 0x1c3a34ac63f0d29)) (q (w 0x416633b867104a6 0x260c4b48e6f12a1 0x41764f5905b93b2 0x1242839cd5913a1) (w 0x111c7394491889a 0x2c2c53c8672a103 0x349c4b44a7989da 0x18fc3cf4d27938a))) (q (q (w 0x18fc6c650858826 0x41ca6c6c9831446 0x303c4b450739db6 0x6144ad508b9452) (w 0x1a54511495b8826 0x33844a8469593d6 0x423e4fd89831332 0x93e125824f0ce5)) (q (w 0x19ca84acd9913b1 0x19c2122c249048a 0x4172275c4eb09de 0x2de401e509f9ad2) (w 0x42963c78aa096f3 0x3b3a853c44d0ce1 0xcac8294ecf8c7e 0x3e7e7cf88aaa0a7)))) (q (q (q (w 0x13b6272840109d9 0xc7c861cf3f1951 0x1c3475750c7836e 0x22c4718bc48e1b) (w 0x238e21981a305ea 0x2bfc0bd4eaf8516 0x29147a3417b94c6 0xd64493883c948b)) (q (w 0x374c51e8f0e924f 0x374e0458dbb0116 0x19c2864c1b71f41 0x100433850cb88a6) (w 0x43460da8674a19b 0x1d2a633c15118cd 0x346a6cdc6b71b36 0x2edc4d44d1b89f6))) (q (q (w 0xf840ed822ca1a7 0x8a439c41db84ea 0x1d2a116c27703e6 0x6440f94eff9dfe) (w 0xe7c51e50d784ee 0x43660cb8b14947b 0xd3286fc7450691 0x12b422e5067a0ce)) (q (w 0x101462f8c60a1c3 0x1a4c00d847498bf 0x438e35589f28d27 0x1882872c4430805) (w 0x387a873c4ad094e 0x33e253dc20d14f6 0xbc473e4cf9827e 0x29cc53a50e98292))))) (q (q (q (q (w 0x29d617e88bc94e7 0x4342875ce9107cd 0x372c5f250d18d0e 0x43b631f8c249b97) (w 0x27a2777c6bd1ddd 0x3b6a58fc99f163e 0x26aa877c40d1d0a 0xd4469449939326)) (q (w 0x1c36342870c9357 0x37fa694c5fb1c2d 0x382c1654e178516 0x2fee1418bfaa1e3) (w 0x1aaa879c41316ad 0x1bbc6cd41fd83fa 0x26a41cb89909b37 0x1e740468e88872f))) (q (q (w 0x98438c4e898f96 0x20263788808a1eb 0x2af66838abd177d 0x1c62657c1a7195d) (w 0x80a683c2630d76 0x17043df50f7843e 0x321c4c98b52a1f3 0x3a240468dbc9327)) (q (w 0x2363e187bf0f4a 0x2fee31f82ed17f5 0x3cf4744c1710389 0x32be37a8caea1f7) (w 0x1552648cc9115d9 0x38e47a850fd900e 0x276c4cf898b197a 0xa2c31f8f4e997b)))) (q (q (q (w 0x110c8638e729c73 0x1a146004f518d06 0x440631f8deaa1ff 0x2fae3a68beb1229) (w 0x440e4ac830d1279 0x1ae45df90ef1221 0x1d341458230a1df 0x2536178894c8463)) (q (w 0x7f2264c4c90d49 0x4441664e1f9c3e 0x34a44fd41138226 0x156482c51059ad2) (w 0x148c71345598c1a 0xda42dc889e9c4f 0x217c676489f85fa 0x260c8478951107e))) (q (q (w 0x441e528853ca11f 0x83c0d58e3504cd 0x39420b1c1630466 0x16441d80b71b52) (w 0x36a62d98c1c8357 0x20ec5178cff0a46 0x18642a487630ed2 0x33fc6d44e35938a)) (q (w 0x36a630c8549140e 0xa342aa8d291bb1 0x281a694c745051e 0xc9c67b51098a3a) (w 0x10c0788a52a217 0x27ac771879ea21b 0x34dc2e7510f9ad2 0xa741b888630f86)))))))) (q (q (q (q (q (q (q (w 0x18fc5c98bb71aa2 0x3b6c0bf8de515ba 0x16c1565111960a 0x27aa889c3050512) (w 0x445e2e191158afa 0x74612c839903a1 0x96665481b71e7d 0x330a88cc4431f91)) (q (w 0x1b9288dc09702a2 0x160c2be8571080a 0x2d8c23a87070e16 0x215c514511d888e) (w 0xf346614857945e 0x447e037809915aa 0x94c39c86b517f9 0x7c4287911f038a))) (q (q (w 0xcbc346801904f6 0x236c88b8b8ca23f 0x2c546b48a1313d6 0x10a422085830afa) (w 0x65c88f800f1f92 0x215c13d868d03e2 0x2c8c00c8a1b0c7a 0x6340bc82bd06a2)) (q (w 0xcbc15f8b65145e 0x44727e4c587145a 0x446c5ad803d0a0e 0x3f243439119001e) (w 0x2c8c5b28587031a 0x2d6e1978019057e 0x28b44fd8c152229 0x28b47708992982b)))) (q (q (q (w 0x161c60a49939446 0xf260ac4290102 0x110404f800f035a 0x6460a809b088a) (w 0x3f0c017409b865e 0x2c2c1f0409f9502 0xec01b826f03e2 0xf8416c81c4835b)) (q (w 0x281260ac1ad03e2 0x3ba43b283a70b5e 0x27ac5098a2d0dca 0x94c0e246e593f6) (w 0x1b9413d873903e2 0x11d420284c316ca 0x2be450d46e5831a 0x24545828a2f1452))) (q (q (w 0x1b92774ca2d0e96 0x3ba4346850f0136 0xcbc00c809916ca 0x15f406085830b0e) (w 0x11d2372c1790ae2 0x64346850f0136 0x3f261978b648137 0x26c77451158182)) (q (w 0x1b9400791150832 0x2a040c681790b0e 0x3cec79e8171182a 0xcbc00c827b0d1a) (w 0x2d94774409b8186 0x161c060809b02f2 0x37b4517409b865e 0x28b43a5891515ba))))) (q (q (q (q (w 0xd441c389eb1426 0x160c2c3809b0586 0x26e19780c10afa 0x2812372c3a70ee5) (w 0x1b944fc8a111ca2 0x24544898add167e 0x283472889f4982b 0x394450749f59402)) (q (w 0x27d46228a0313ee 0xe9c372892b114e 0x1b943a58a2a8dcb 0x13ac2d546e5982a) (w 0x9ec13786e5007a 0x3ebc23646e58102 0x6d41de83e90f2a 0xd441bc86e503e2))) (q (q (w 0x2d9415e8b7f0d0e 0x3c88d809900aa 0x161c20c84c30982 0x30c2b8857d0b06) (w 0x1a1c1978019103a 0x11d202ac0c10136 0x11b622380998a0e 0x110c283c1d90ced)) (q (w 0x25c097800f07c2 0x30c16181ad007a 0x1a1c1978019103a 0x3a372c0c10136) (w 0x7c204bc0972232 0x11b20dac1b504de 0x26c343801900aa 0x11d4285879480ab)))) (q (q (q (w 0x2c5b2842507d6 0xf42238b7d015a 0x2b65408687036a 0x2a0405685070585) (w 0x161c01e844700aa 0x30c2b8857d0b06 0x26c34381b50182 0x2a0202ac019065e)) (q (w 0x15401c86e5012e 0x6404d8687103a 0x1d7c4c94055865e 0x3fba04dc763012f) (w 0x3112056c18d070e 0x283c5068a11074e 0x147428d89ec884b 0x1b96815802e8a0f))) (q (q (w 0x7a43af81791325 0x64413a8f3c8f2b 0x6487d81f09327 0x170c51749ed865e) (w 0x2454559853b13eb 0x27ec509874b0a36 0x319a500c9eb145a 0x5546614a0d8766)) (q (w 0x283e02a832f00ea 0x7160ec8a0d0389 0x161c2b885831401 0xf6c79e4a018afa) (w 0x1541978cc30586 0x2b7442b8a16941b 0x12fc516874b122a 0xf7c56a89ed04a6)))))) (q (q (q (q (q (w 0x161c2c18351079a 0x330c507809f0afa 0x7640bc8055065e 0xaf45008059141a) (w 0xf421f809887bf 0x34e465f40998832 0x27dc3638f850be6 0x28944f38a031456)) (q (w 0x33fc3114419884a 0x16bc5a64857874e 0x215c4f489f9140a 0x10643a5891d118e) (w 0x10663468117084a 0x245456e84dd0edd 0x28b4509874b0b86 0x161c2c1857d13d6))) (q (q (w 0xf7c79d4425945e 0x4dc20c842504f6 0xcbc50080591986 0x15c42be858300aa) (w 0x12f42f743df8b0e 0x1d845818bc71d5a 0x160c197827b0d1a 0x10661c38a0f0afa)) (q (w 0x262212c06f001d 0x31433681ad038a 0x7c41ef838700de 0xbc0c6832f0032) (w 0x2d945078f3d0322 0xb820d6c3df065e 0x5e40ec809b0766 0x2b40078099018e)))) (q (q (q (w 0x9bc0178fc900de 0xcbc00c81ad04ea 0x15c42be858700aa 0xf7c20c8387141e) (w 0x40040ef8ac28133 0x79c74983e08137 0x3141c3832f018e 0xf841d78096815b)) (q (w 0x2b415d817903ce 0x3141c3832f0136 0xeb43ca409780de 0x9bc6e383e104a2) (w 0xe1c19780c5012e 0x106404c832f16ca 0x161c02a801907be 0x15650785710afa))) (q (q (w 0x25e02a86871325 0x6402a86872231 0x3c5078097005e 0xcbc00c8687103a) (w 0x1bc5ad405580aa 0x6c40ca405580aa 0x9ec1978fd11e7a 0x30e204bc01900aa)) (q (w 0x8b204cc4750e52 0x3dbc04c866f08d2 0x4bc2be80c900fe 0x87c11381db07d6) (w 0x54404b80290452 0x9ec7e88f3d007a 0x6419781b500aa 0x7bc13a819480ff))))) (q (q (q (q (w 0x35a429e409783e2 0x139424c409993d6 0x2b65dc853c8137 0x962063c685218d) (w 0x1a143ae41ad8d0a 0x33845dd90e8838b 0x87e326886283b7 0xbb4116c2831d65)) (q (w 0x28442d789e884eb 0x279a170c3a7140a 0x16d472e42ed9f0a 0x15fc6e78b6a874f) (w 0x1b1c6e443df8a5e 0x161c4a84419830a 0x340b88d188cdf 0x1e5648289988e53))) (q (q (w 0x215e43b8b3f1cd9 0x26c24c9ce6d140d 0xd4c51789f98ec6 0x2c944f04a0186d2) (w 0x1614419889b12a2 0x115c77189eb077e 0x36644594a059402 0x28ba506c8d113d6)) (q (w 0x295429e4a0f8ebe 0x1d043218641030e 0x103c36386570cbe 0x23445148a0d145e) (w 0x115c77189eb1136 0x6145b0905c941b 0x271431c89690b0a 0x27ac14a88d1140a)))) (q (q (q (w 0x283a502ca0d08ae 0x18fc29c8a230b86 0x2f4c5174a178e82 0x14e403385c312a2) (w 0x23445424a258a7a 0x3b8c5028a13142e 0x285e44d89eb08ae 0x19c63485c521f1)) (q (w 0x35a469d857312a2 0x61c4b48a2513d6 0x284c50b818502fe 0x27ac44d8a0d140a) (w 0x3bc2502c4571dc6 0x28145a84a0d8d92 0x285e3b18a2e940b 0x406080812302bd))) (q (q (w 0x48e4b888bd1339 0x33f20afc3590ee9 0x305c4db47759ace 0x32ca592c94313de) (w 0x1c1c1124b4d8a0e 0x20ec2dc904896a3 0x2d6e5178ee313d6 0x16e446a8ac11f95)) (q (w 0x27ac511883b1222 0x2d6a5b0ca2f1dc6 0x420c11583910672 0x26a21c8c0090dd2) (w 0x26c25adc99d210a 0x35a44a88b7f920a 0x17c44e2899913f6 0x2c0c2f4814f0c76))))))) (q (q (q (q (q (q (w 0x2a5439183910ec6 0x16044bc856b0b0a 0xe4633e878d0aee 0x2eee03e81070efd) (w 0x144481d4c15856a 0xb041c68dd71967 0x104c4eb4c15982a 0x3386716853d1987)) (q (w 0x34e63b5833916c1 0x34e46b3c933145d 0x2460a856b0b02 0x2a542c28c010eba) (w 0x34e633e878d0aee 0x14c03e80ff0269 0x33f47fa82d09b93 0x33c667889969b9f))) (q (q (w 0x181c2d586350269 0x2a6486989ae9bdb 0x373c41e8add1092 0x37b406590751332) (w 0xb041a884b50136 0x181c3b483b71b92 0x65c1c88c151a72 0x19c433b87071d82)) (q (w 0x161454a80090156 0x15dc60089790ad6 0x12843c6875d05ca 0x104c5f640ab8cfa) (w 0x26444c4899719e2 0xa2c7f140cb9316 0x35a451189b11ace 0x141c4ed43919dc6)))) (q (q (q (w 0x2ac5b843b7969a 0x19f43c68c0112f2 0x3e6c01d8b508157 0x16045b8850788a6) (w 0x25e46008a950ad6 0x2ac799867d0f1a 0x30042b58a950a0e 0x2ae33e878d0b02)) (q (w 0x265a065c3910195 0x32c1c889871d92 0x1da46b38b608197 0x1dfc06585078672) (w 0x1cdc39f87010c62 0xadc0c98e9f0452 0x15dc2c08a950566 0x3004006856b0eba))) (q (q (w 0x2ac33e878d12f2 0x266428383908197 0x1e344bc85770b02 0x254215bc67d0ad6) (w 0x26644fd89691b46 0x1d943b383b720ea 0xadc3808673032e 0x10a42bb8585152a)) (q (w 0x3004055800d16e2 0x19f42b5878d12f2 0xa2c31f8da4856f 0x3b8c4cc8a230132) (w 0x1df4746805916b6 0x305465e86b50dc2 0x1d8c3b0875f076e 0x2dc421480cb056e))))) (q (q (q (q (w 0x15dc055800b001a 0x25e4600875d0b02 0x2a543c685850ad6 0x2c6457640998cfa) (w 0x3b8c4e289b11ff2 0x162a065c5c30157 0x32c4f542b78132 0xcb45de8a13145e)) (q (w 0x26433e8a95056e 0x27bc28d89de8197 0xa2c6ff885c856f 0x26644d885c31e8e) (w 0xe4658f8a2f138a 0x2542283c0991425 0x32c2c385070722 0x19f454a80991ad2))) (q (q (w 0x33fc3ca89fa8723 0x16bc60e4631938a 0x267c4c2899b1346 0x254467f86311342) (w 0x263448289a48c63 0x254431889ef1376 0x161c1c8876119fe 0x19f454a8d690196)) (q (w 0x30744cc40cb8132 0x33fc28389c513f6 0xb8433e8a95076e 0x32c3b487630132) (w 0x18c65c989e28723 0x412444b8b450941 0x25442c38ee31c9e 0xedc33e8a2f13d6)))) (q (q (q (w 0x33fc3b1839105c2 0x27ec06587690132 0x14e2065c0991426 0x25021c8c9df147e) (w 0x40ca482c5c31912 0x21741ac8add0eca 0x28bc2e18905136a 0x264065857320e2)) (q (w 0x19f454a87690a0e 0x266464889509347 0x268c51789b1138a 0x2a5406585730ed2) (w 0x2522283c5070cfa 0x32344d949a38ece 0x3b8a54cc4290892 0x24ac44d85390ade))) (q (q (w 0x1d9c6b34b1f93d6 0x2bb43b789b1168b 0x27ac503851d163e 0x141c1708a2f138a) (w 0x19f40658099152a 0x38ac7ed8d1a8a0f 0x23046a58d7103a2 0x205443e87f70f6a)) (q (w 0x14e444e88a11566 0x26c44ec8ee30022 0x281c28e907512d2 0x26f25a6c95113d6) (w 0x2a646fe84a10c7e 0x26cc28e828b0826 0x25644da89b91336 0x118249ec93d130e)))))) (q (q (q (q (q (w 0x18fc43e8a0b15ca 0xa2c1c88dfd113a 0x269451f851d0022 0x26344ef89fd139a) (w 0x24f45a68961128a 0x15cc2a48099152a 0xb943b187610cfa 0x32c283856f177a)) (q (w 0x9c4498e328723 0x299c3ff86c110fe 0x28fc008828b0c7e 0x282c28e85b70b76) (w 0x27f42b789cd134a 0x1d843b1875f128a 0x32c28385490ae6 0x277c4c689610e26))) (q (q (w 0x16bc50340cb8132 0x141c3b085b793d6 0x404474640cb8196 0x2c0c36f80790a8e) (w 0x24f63c0877f0dc2 0x375c81d84bb0a8d 0x24f41c682b50efa 0x2a545de87810af6)) (q (w 0x91413e499b8cfa 0x26e681d84bb1cee 0x39da4e6cbdd0195 0x26e64dc802d1d3e) (w 0x3a7400683fd16e1 0x1d7415a89cd1372 0x15ec04c867d152a 0x1f744d849b98196)))) (q (q (q (w 0x26645b587dd92a2 0x14bc5038769138a 0x284c2d989cd8afe 0xafc4fec059145e) (w 0x32c4cd89b90eb2 0x19f454a80990b5a 0x2a660068d18947f 0xae411388ab1dea)) (q (w 0x19f44dc8759147e 0x26e6065857b0aca 0x8841148ca516e1 0x28fe68c8ef502e2) (w 0x2dc41fe89fd0a8d 0x16b44cd8a3f001a 0x15ec33e8a950132 0xb024cdc0cb0aca))) (q (q (w 0x1fb452589630356 0x241c0a480110176 0x2dac4a889d907be 0x14bc4e2899912d2) (w 0x266c509857b0afe 0x2a5404c80cb1372 0x29144d840cb8cfa 0x28bc4fd89510357)) (q (w 0xcac5de8a95138a 0x2640658a130cfa 0x26e63b48a069337 0x284c4cd8a2f0b66) (w 0x264065832b177a 0x42744cb499b9332 0x266c2bf8c4293fb 0x2b848808a46947f))))) (q (q (q (q (w 0x2a5451f82b70eca 0x1da483889fd0516 0x2641958bbd05c2 0x19f4065899b0afe) (w 0x32c1958bbd145e 0xcac5de8a2e856f 0x2414509499b8196 0x266c7f889310f6a)) (q (w 0x1594170876920e2 0xcac5de82b70ae6 0x26433e8a950196 0x3b4400589088197) (w 0x32746e08aef037a 0x3e7a15bc3150c26 0x3702309c8ab00a2 0x184c5bc81bd025e))) (q (q (w 0x3c92482c3150cfa 0x3e7c005809b005a 0x139448282df037a 0x3f412c85ab0eca) (w 0x2ef41708769152a 0x2642d680cb062a 0x358c16f49058cfa 0x241415b855b0c1e)) (q (w 0x1da433e8a9504b2 0x32c18a8bbd05c2 0x29cc52342b78132 0x19c43758a2f15c2) (w 0x1d9423b800f0802 0x32741dd85ab00ae 0xb7c57781bf037a 0xb843b483150b5a)))) (q (q (q (w 0xafc39488aa80af 0x10062c38573062a 0x15c0df812d0775 0x100406082df15de) (w 0x431c1708769062a 0x19f404c8a95056e 0x15e0658315177a 0x32c0dfc67d218d)) (q (w 0x6f4853800e856f 0x2a47c382df0e0e 0x22bc33e85650afe 0x32c18a8057056e) (w 0x100664c8a2e85c3 0x32c18a8bbd0132 0x326c80e8aee8ab7 0x448368efc920b))) (q (q (w 0x276451183070292 0x27144b48a2f12a2 0x228c6cb499b9426 0x156c3b289051336) (w 0xadc45782e10072 0x15c2bf857b0aca 0x16b40658315177a 0x15e04c867d152a)) (q (w 0x2445e880591335 0x1f744fd40918af6 0x242065c9c51332 0x2ef404c8a950e02) (w 0x432a048c57f0cfa 0x19f404890cd09ca 0x2f42048c5650af6 0xdc0e089050a86))))))))) (q (q (q (q (q (q (q (q (w 0x16aa0e0c8af0aca 0x2f442a1876901ba 0x11340e08615115e 0x34338867307fa) (w 0x150c2d541c18aca 0xe415f87691d2a 0x19b47fb84530576 0x15ec0e086730ce2)) (q (w 0x284a0e0c8af0aca 0x1ca415f8059139a 0x22bc0078d19037a 0xade2bd85650b2a) (w 0x1da448280cb1425 0x159445580590a86 0x241c0bd40cb915e 0x28bc4fd89511362))) (q (q (w 0x41d450989c51332 0x34065803c82f7 0x7043838709056e 0x19f404c8a950122) (w 0x258c4d240918afe 0x32e4dd898d128a 0x70650385231b51 0x266451789fb12a2)) (q (w 0x2f215bca13138a 0x230c3f888131772 0xc1c0a480110c46 0x33fc4b4895113b2) (w 0x15ec2b28091056e 0x26402b8bbd0afe 0x2a544e2867d152a 0x6fc04c8a130cfa)))) (q (q (q (w 0x43a478287728123 0x230c46087f115ba 0x26644a881490c46 0x2a544fd8a2f138a) (w 0x15fc33e8bbd00ae 0x6aa0dfc0910aca 0x26640d5c9511372 0x28bc2ca89fb138a)) (q (w 0x26454a81bf19fe 0x15fc33e8565177a 0x24604c8a130122 0x6fe5c987671445) (w 0x230456e8aed1362 0x3cfc16d42b780ae 0x25422adc1bd05c3 0x28bc15b86230292))) (q (q (w 0x2a544e28057177a 0x185604c8a130cfa 0x1dba336cf351149 0x302444d892b168a) (w 0x2a544f58ee30156 0x24433e80570132 0x18542c38549177a 0x64a30acbbd145e)) (q (w 0x147441d47098ab6 0x226c56e853915da 0x52431188c31182 0x15cc2b789511dc6) (w 0x185451789c513f6 0x2a5402b8bbd0122 0x1ca604c8a130cfa 0x18c43eec767133d))))) (q (q (q (q (w 0x188c4608add15da 0x276c2b989410292 0x1ca44ef89b513d2 0x15c04c8a950c2a) (w 0x18565de80910cfa 0x18fc02c8bef0cb9 0x272c4ff8c690826 0x3b8c6a0463193ba)) (q (w 0x234444d863116d6 0x359c517876f1256 0x33fc2a4856f0ece 0x2ef402b80990ed2) (w 0x1262318c6150122 0x16ac7a890810eca 0x89c08484f304b2 0x3f415e8627096a))) (q (q (w 0x258c4cc82b7057e 0x26c420280590292 0x393c5ff89c512a2 0x18543188a130be2) (w 0x26402b8bbd0122 0x20f444d867d152a 0x26c45768add1256 0x18c42c589fb138a)) (q (w 0x19f454a80570122 0x4265de8099145e 0x24408485870155 0x28bc33e8a9500ae) (w 0x27ac3188bbd0132 0x7e41a340ab8122 0x19745dc8c688213 0x18fc49588d11136)))) (q (q (q (w 0x276477189b102be 0x359c51189c5145e 0x2ac2b789eb0eca 0x15c5de80910c62) (w 0x2bb2055c67d152a 0x281c4d8851d163e 0x33fc51789eb138a 0x24430a86310156)) (q (w 0x26433e8a95177a 0x15944fd409180ae 0x1db404883150a0e 0x26c4145817a8157) (w 0xce471a415f9332 0x2664055854902be 0x26433e8a9512a2 0x244196832b062a))) (q (q (w 0x2ae04c8a130eda 0x37fa0bdc8571219 0x37dc43142278086 0x1f84113806b053e) (w 0x3c425787bf0f52 0x38bc3b785390432 0x89e56e8ab30a3a 0x3b6a14fc32306f9)) (q (w 0x1a9215bc75114de 0x27121bec47b0dee 0x14ec4f544999dde 0x271225ac05900ee) (w 0x26644fd895116fe 0x1640bb8fb28a0f 0xd1c15581f50c2b 0x2e8c1a9828502f2)))))) (q (q (q (q (q (w 0xb4c4248831072a 0x13fc5838d9885a7 0xc541c846318826 0x14ea02bc09100ae) (w 0x1aec5a5472980ca 0x204e4fa89ea8d77 0x24241ece8903e5 0x19f425048578656)) (q (w 0x22ae3458acc9147 0x24165d582831e05 0x2baa4cdc5f31839 0x1a3465849bb850a) (w 0x147455d49cb84f6 0x8740f649cd8b5e 0x27d656a8014843b 0x1dba4fec0110f55))) (q (q (w 0x2a92361c5cb0d86 0x1b1c65f49ff8092 0x291e18a82bc947f 0x2bca539c52315ad) (w 0x3c46864acd865e 0x5fc0008e7f0552 0x2a140b28fac95c3 0x299442583470b76)) (q (w 0x1afc36083511bfa 0x1d5c20987d90fb6 0x38623ecc51d14ce 0x1e40174ae58516) (w 0x2bce1898d2495d7 0x157a583c4471871 0x144c2c74b1f8c16 0x16e4503458f8c76)))) (q (q (q (w 0x19f4199875c968b 0x3fe444d8db09697 0x14bc3b68a131026 0x16bc2b78fdc969b) (w 0x14bc2338a070a3a 0x26641458a1b1426 0x7c2233c54916d6 0x15fc762801d107a)) (q (w 0x2ac46cf483d8d16 0x6141748283186a 0x1a046d942e980ce 0x21625a8c1b71563) (w 0x35ac6d9485981ea 0x24641ca8a4c96b7 0x266413d90ab07ce 0x1dc47728351138a))) (q (q (w 0x27141728cf6949b 0x1d4c3a688df13d6 0x24ac43d8afd18ca 0x19c44d88429149a) (w 0x53c55881970ece 0x28bc4ec8e07007a 0x3364279850d0a26 0x1cdc39e86b50daa)) (q (w 0x26643408701145a 0x2bfc3ba414f96a2 0x1d9c51789b119f6 0x65c4e289990ebe) (w 0x271417982570ea7 0x2664516814f04f6 0x1c04340867316a2 0x29363b389b0829f))))) (q (q (q (q (w 0x1d4a57fc5b913d5 0x2d444cc89c505e6 0x1c04340867304ae 0x1d9c5ad86b28ea7) (w 0x1d4e3c9875296b7 0xd643ba9061068d 0x26c483a81f50516 0x266424b87670d66)) (q (w 0x1c043388a2f138a 0x1e4c3b28db3032e 0x249c3ba4b618f0e 0x2d8435a8a4d124f) (w 0xbcc3408db3032e 0x1e4c4e28787145e 0x28b40a78b511332 0x1b5c288873896c3))) (q (q (w 0x28b40a7875316c2 0x2d6a0a7c6810e02 0xb436b87390966 0x1d1470a44b38e02) (w 0x22c3aa8e211226 0x35b44a889fb05f2 0x10a426f851500fe 0x1ce455881970ce2)) (q (w 0x2d444cc8701145a 0x1a0413d84b3029e 0x2ac67718ff88ea7 0x2b745adccbf1fad) (w 0x284c516874b122a 0x53c3cb87530d6a 0x281a3a9c75f145e 0x217456e87651556)))) (q (q (q (w 0x26644d8835919f6 0x1d7c5178767138a 0x1cdc4e2825705e6 0x1a043808a2d1d8e) (w 0x53c5098b511332 0x2bec65f4b618ea6 0x2de63b78a2e96e3 0x27140aa8a81159d)) (q (w 0xbe448c82f312a2 0xc8c67b4b7f9332 0x1dbc4e289831026 0x245456e8ee51e52) (w 0x1d9c4d88b7f203e 0x1b5436b8cd9145e 0x284c3a98b610d6a 0x53e5168b51029e))) (q (q (w 0x2c8c75a84c30a8d 0xcfa3a9c323057a 0xcfe1918cf71502 0xc8c04890ab0b21) (w 0x266433c89fa96c3 0x7641f0839512a2 0x9643578a2d0ce6 0x20040a646798dc6)) (q (w 0x16440a98678829b 0x6d4226803d16c2 0x6342018fbd003a 0x439415e80730576) (w 0x130c1918de10972 0x10043d14679867e 0x28a44ec8a13145e 0x19e42bb876519fe))))))) (q (q (q (q (q (q (w 0x6d401e8b610dc6 0x100c00e844d1f7a 0x130c25c86b521ca 0xaf40398de1067e) (w 0x19e619182bb031a 0x26644fd85231755 0x244c59f8951140e 0x155c357ca2d0e96)) (q (w 0xf841d986ae8f47 0x1d943d1803d02a6 0x1a140f386e30b22 0x10a42268fbd0d02) (w 0x3c87284030cf2 0xaec6f08073031a 0x130c25c8323057a 0x1dc45174679867e))) (q (q (w 0x28b43a5891515ba 0x1e8e7d88fa88d5f 0xc8c3428ddb15b1 0x200435a86ae9003) (w 0x1d4c03b82b9003a 0x130c25c800f21ca 0x19e633c8351067e 0x1abe340827b03d5)) (q (w 0x5dc35786b10dc5 0xc8c33c81b1031a 0xcfc26184c52006 0x148c1458d648363) (w 0x26644d88a2313f6 0x5e43b18761140e 0x19e619183870576 0x19e2358c78515b1)))) (q (q (q (w 0x100c2268fbd0f46 0xe1c15d818d001e 0x131480181b10db6 0x1ad419f84c30972) (w 0x1a1435841b18646 0x157c2248592898b 0x1b6e77184228cf3 0x275431f828b0fb1)) (q (w 0x287c50189e7135a 0x26623a9c295132a 0x278a17cc95105f2 0x197c31f89d10826) (w 0x1d2c48a8b0517fa 0x79c1f183950ea6 0xe1c19181c70d0e 0x1d4e3b084c502f2))) (q (q (w 0x1f41dc81e3159d 0xe1c191875f057a 0x19ca1dcc77b0362 0xfac1f281d91d6e) (w 0x49c6668a788fb3 0x19cc1eb870e9003 0xf8c13781d9135b 0x1d4c137c7d91002)) (q (w 0x1b745818fb70ec6 0x2d9415d807100a2 0xc8c35a877b0772 0x9ba038c3870362) (w 0x9be1c383230ec6 0x9be137838720f1 0xbb44fb8b4113cd 0xee636d874a85db))))) (q (q (q (q (w 0x10a47de8cff05da 0x42b426187610806 0x79c00786e71e16 0x1640378229031a) (w 0x1541c38b650576 0x1314137832300e2 0x79c1f5406f8362 0x3ffc83480bf1e7e)) (q (w 0x1bc0db8b0d1f52 0x1be1918071070e 0x3ef43388cbb20b1 0x1be3bd806e817f) (w 0x2c0c5678103178d 0xe1c191827b0f12 0x40c3af806e8207 0xebc01e406f80e2))) (q (q (w 0x40e114819280e3 0x62e0c5821d20a9 0x1aca10ec6471a65 0x23ca137c765092e) (w 0x369c65f42ed8f26 0x78c0ae43af8b66 0x3b4c58c8e2c892f 0x191e141904c898b)) (q (w 0x284c4e28c631451 0x281c28e8b288db7 0x2c1455985d08dbb 0x33847828e2e8ba3) (w 0x230c460889b15ba 0x288c35b910e8dcf 0x31e43e147539452 0x1b7415f806502f2)))) (q (q (q (w 0x23442ca858712a2 0x14bc29d8059082a 0x27e23bdc89b0a3a 0x1f6c02187a50522) (w 0x147429d840d0ef6 0x1e0c4ec87591136 0x1e04514863d0f0a 0x414c33a477b8826)) (q (w 0x6441dd8e4904aa 0x3ea40db8edf025e 0x2442c3868f161a 0x161c2b787630a0e) (w 0x20062d78f7e8fb3 0x1e0c50987d91652 0x23ce29781c50b0e 0x284c2d7852f0db9))) (q (q (w 0x3ec2c08587140e 0x1b7629783bf11e6 0x230c44d877b0a71 0x161c4a881490c46) (w 0x3ec50d8a070b5e 0x14bc3c289c50fb2 0x27ec3c18a130a36 0x33fa3bdc32b0ade)) (q (w 0x15bc3bd87d98ec2 0x15ec4f5477b8f06 0x30923bdc77b11e7 0x35a407d8cff0c7a) (w 0x25444cc857b0b02 0x7142c38ec31436 0x15bc4d889fb0ef6 0x27123bdc32b0ec6)))))) (q (q (q (q (q (w 0x160467f86dd1c9a 0x15bc6b4868f0ef6 0x33fa36ec7610a5e 0x22c83a8e590ed2) (w 0x15bc03389fb03b6 0xcc44cc8951138a 0x284c36e831f066a 0x23cc3bd89830b02)) (q (w 0x226c6458f7e83b7 0x27144a88c631186 0x15bc4ec46dd8ae6 0xcf47c746dd8dba) (w 0x21343da8daf110e 0x33fc31188c11196 0x9940a48619140e 0xec1dd433d938a))) (q (q (w 0x1d8419e477b8072 0x1d8c4d889510dba 0x1c744e2433d92d2 0x232e3858cea8e3b) (w 0x31da479ca0513b1 0x1c4c8458969099e 0x27562c08798899f 0x279e343831f0eba)) (q (w 0x444c15880f51bdd 0x19c1828e7f0caa 0x29b43a2885893ef 0xc1436589f716ae) (w 0x24544188ab300ce 0x161c4ec48599742 0x286c4fd8cff14be 0x14bc07d8a070b5e)))) (q (q (q (w 0xd9c6f749f79426 0xab473f82b10512 0x161450942b186ca 0x28b407d8a070b5e) (w 0x246c29787b10ea2 0xf21b2c65b14ca 0x301a1b3c7030e0a 0x281c2008cbf1876)) (q (w 0x3b12382ca2f1426 0x28b44cc89c50f1e 0x280e18282eb05fa 0x3c640ca82071051) (w 0x36d442f8ced072a 0xda40e3829502f2 0x35d458a48298292 0x95c0cb84330792))) (q (q (w 0x36e40f981ef1436 0x5241b4831f1052 0x15ec4ec8a030e26 0x2714297868b16d6) (w 0x28bc2e485c70f1e 0x3b143c68a131fd6 0x297e72083c89053 0x2dec5118257176e)) (q (w 0x209c78a4a6d96a2 0x3fa46f382350f96 0x24ac67683c90bf2 0x20a46a2885f1186) (w 0x5245368a1b0866 0x27145098b6b06d2 0x1e3c3c689d9003a 0x3b142bd831f145e))))) (q (q (q (q (w 0x2bc0e3852f1fd6 0x20a63458a030e26 0xaac50380591c05 0x433c1a98d690a46) (w 0x20c43b189b1050a 0x1d4451789151226 0x18fc1df82ff0932 0x319a24cc9fb1446)) (q (w 0xecc357801d1efa 0x1a0413d8317012e 0xc747df46af836e 0x126624c8a2c90bf) (w 0x113c1fe8b5120a2 0x260c34081b70cee 0x15fc5024a6d938a 0x22ec5bd892b003a))) (q (q (w 0xc7c5178d670e56 0x27645a88feb1d8a 0x29b41da89b11306 0x19dc221800d0d5e) (w 0x1a040db86731f5e 0x260c35789c50932 0x3ebc1fe800d16a2 0x19dc22784430ce6)) (q (w 0x3ea2227c681036e 0x1a0422783111e7e 0x359c66e444f836e 0xc4412c4499945e) (w 0x430a395c6810d5f 0xb4a536c1b70d02 0x5e430a42d385ca 0xd1c5d182ab03ea)))) (q (q (q (w 0x1f6c3db884b105e 0x7d61a98285072a 0x136c68784ab0d49 0x3484294859f0b42) (w 0x7dc0fc8a2f1efe 0xd241a38bb703f6 0x20cc47588471256 0x288c31f8835105e)) (q (w 0x11ac00e44db8852 0x3ecc0bb82050316 0x2e8c155817900b2 0xd4c16981f509b6) (w 0x1bac65189b1050a 0x19cc1eb8e0714f2 0x6dc34083950cee 0x260c5a88a230c7e))) (q (q (w 0xc7c516831d05ca 0x1cac5368317138a 0x12645164177889e 0x7d687e87fe8317) (w 0x62c0fa85231efd 0x288c31f828506a6 0x20ea0c5c9fb138a 0x27ec0c58e210a46)) (q (w 0x19cc2148faf014e 0xb8c0408a2d0cee 0xb9418f831702ee 0x6dc395898314da) (w 0x2b620bbc68116a2 0x1cbc1f5418b8f22 0x1dfc2888dd6840b 0xb4e3c385e72076)))))))) (q (q (q (q (q (q (w 0x2c0c397904f0579 0xc9c7c842e3870e 0x113e15c8bba87af 0x12661c3878b0efd) (w 0x136e3118cf90c41 0x2a2a2cfc5e3179d 0x12622d0cdc11d4a 0xdfc13c8b030bce)) (q (w 0x1e24192838707d6 0xa9429e437f82b2 0x233444b8a85054b 0x9cc7e946158f6e) (w 0x1dfc1e584e08e57 0x179c1c48f66906b 0x1ce41ee87348713 0x212e6888e50908f))) (q (q (w 0xb7457a8125092d 0x2bd601b8e6094f3 0x2d860ac879307d5 0x27aa5bfd10913d5) (w 0x3a30fca130c3e 0xa144c14bb98146 0x33fc2834bbb9362 0x2ae45124bbd876e)) (q (w 0x284c4f58ee313c2 0xa144a949e19306 0x15ac7414a2592ae 0x2f1e0c289cc9573) (w 0x2f3e01c80370e21 0x15bc5738ec51779 0x2f1c4f54bbd8b02 0x284c5dd895112d2)))) (q (q (q (w 0x1d845de8f7f1306 0x16043ae82e50ec6 0xc9c2834bbd8f02 0xedc67f8bbd062a) (w 0x1d8c3b0856f0b02 0x1d6a283c7810eba 0xc5404c8bb5064e 0x141c3c0858b0eba)) (q (w 0x2b9c50089c48133 0x27ac771905d1baa 0x260c4fd8bbb12a2 0x1d8c3b083b70132) (w 0x141c3c0875d05ca 0x27141a989e08133 0x29fc4c189b116fe 0x1d8455c8ae71d8a))) (q (q (w 0x2642b585070ec6 0x75450d40998f02 0x2544771899912d2 0x15c83a89d91362) (w 0x26418a8bb5064e 0x1d7417287630a0e 0x16bc34a40998f02 0x141e3af8f7f1426)) (q (w 0x15cc2c38bd32072 0x1d8c04c8585065a 0x3d0204cc7810eba 0x27144b485230c7e) (w 0x27ec51189b11776 0x1d7c3b18f7f1306 0x43b2196c0990aca 0x26c44a889990a46))))) (q (q (q (q (w 0x1d8c7bf89fb1446 0xcb418d86958ebe 0x15dc67f857f0eba 0x1d843c080990aca) (w 0x25443ca89c4865b 0x27ec29187959362 0xcb418a8327140e 0x33fc2bf875d0ec6)) (q (w 0x1e0404c85650aee 0x3b1434a432d8ec2 0x15dc2bf8cff065a 0x1e043b080990aca) (w 0x25a44dd8a1a8133 0xcb64c189b1138a 0x1a564fd8523140d 0x27863b089bb8aca))) (q (q (w 0xe1c15e85431279 0x113c082493d864e 0x4022082cfff05c6 0x113e01680290bde) (w 0x2dfa500c3870575 0xd924f0c76113c2 0x3b8c0c282fb0c7a 0x27144b48a1b20ba)) (q (w 0x1a2433e868b1306 0xd9629789e10132 0x19f42b9858513ed 0x2c1465049f78132) (w 0x18f418a88791e5e 0x286c4a8875b1cd2 0x1a2c29789fb12d2 0xd9404c86890cfa)))) (q (q (q (w 0x241c0ea475b93ee 0x286c4d889511332 0x1a2c3c089c512d2 0x27dc20980990cfa) (w 0x352a0eac76320ea 0x25144b0887f09e6 0x1df42d788d50a82 0x321c3ab87b10cb6)) (q (w 0x370405383bb0ebe 0x5e47cf81711516 0xc547978efb0ad6 0x1e044fb875b03aa) (w 0x278404c867d0d16 0x14bc1b284130ec6 0x1a244ec8761140e 0x18d41c441d58132))) (q (q (w 0xe2600481c286cb 0xb7416d80a904a6 0xf6c1e68153204a 0xb6c1c489088777) (w 0x20d430b438985ba 0x1cac6f983890766 0x1dfc56285110776 0x1d8404c867d0d16)) (q (w 0xc6c1b2856b0b0a 0x339a1ddc78103aa 0xeec581877d0e5e 0x75418d80990f02) (w 0x8163be82048777 0x416c1edc5730a0d 0x2784344868b1ffe 0x75404c83bb0a5e)))))) (q (q (q (q (w 0x13c400684548e5f 0x15cc06086111d7e 0x264344867d0d16 0xeec0ea831b0ec2) (w 0x162c77d807c88ab 0x41c2f784b708aa 0x1ccc393803d0e5e 0x1dfc1f283eb0766)) (q (w 0x1d84344867d0d16 0x81439583bb0a5e 0x1e0404c81d50636 0x2784344905c840b) (w 0x2643458205070e 0xe1c1ed852f03aa 0x14bc344868b040a 0x8161dd809903aa))) (q (q (w 0x1a24345857320b5 0x1a2c283809913c2 0xeec29780990d12 0x314820807c87b7) (w 0xe1c7ff82bb03c6 0xeec227820507b6 0x1d8404c868b0636 0x26c20f1c1d50a5e)) (q (w 0x14ec44b87b716b2 0x1dfc15e85ad00b2 0x1d7c1c382e3190e 0x27843c08763064e) (w 0x26433e81e303aa 0x7544fb905c83ab 0x264344868b0a5e 0x78e4f581d593c2)))) (q (q (q (w 0x3abc4a842058aca 0x321c4b489fb1362 0x264344893c8777 0x1a2c10283ba87b7) (w 0x1d8c04c867d0ebe 0x266404c868913b2 0x81604c867d1436 0xeee04c867d1435)) (q (w 0x201c736858513bd 0x18f42198bc511c2 0x27744ae898b13b6 0x1a2c2b9857f138e) (w 0x7543b080990d12 0x2762102c3bb040a 0x2e521ddc0990d12 0x286c4fd84331bba))) (q (q (w 0x168467f8c87032e 0xc5445785770ebe 0x1d8404c867d0d16 0xcb4102857f13c2) (w 0x1a2c33e89e10776 0xa143ff432d8132 0x75419689ea8777 0x7560ea8b690ec6)) (q (w 0x2a2c7b680c10209 0x2fa41b2844f1dea 0xf6c1c382e30efe 0x1d8404c868b1ffe) (w 0x8140ea831b0f02 0x183 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(10,123157383282747),(19,224855228514332),(26,222656339492894),(39,126033542186047456325828627),(41,116558635663509),(42,905329640121639065),(43,9187564043225374564520),(47,37783101322572609461329950),(52,12544222866021097578525),(55,9335119981415266427049),(56,927847638929727662),(63,596757225156414555084433989785),(70,31243054231885711940260636898297901523169381171228),(72,1121528813870055605),(75,574462515688425413388788842632),(76,139104932995304),(77,8634121188616904990914),(78,927842140230459543),(79,61662338072320388378099860),(85,1121528813870030973),(86,102765483884260872266743845),(88,115153763410032676890648601),(95,594281949577759687684109123730),(96,139104932995253),(99,136904701305001),(101,767590531287221683572158758999),(106,14351828114618972332050),(110,75262495275046689679040658),(119,13909408017268712341533),(123,1071984270166646959),(124,1049465171914481850),(125,136904634491092),(126,623985859952658728897794498712),(128,1008911882332151963),(129,130303403532450),(132,94904624722236330264117295),(135,29231214808626033813761762493379106538569716686866),(137,11437233557518980227103),(139,136355080093915),(144,28714792440736857998065692),(145,495232237406155066083593617428),(148,9445737374571684036767),(160,12986944728738600329247),(166,14315105781949426548764),(167,1117025214511505577),(173,864779649745617045),(175,623989487541801334725881954456),(177,3763424048353619796005),(182,1342132618984276011),(183,1794172),(185,102266259726501),(187,132506654793897),(189,279805582297429244527849578521),(192,118788325313792732328960025),(197,1121523865665151157),(204,1612349146650714147),(213,45943793268272983743930423),(214,1121523313157791913),(216,8744797139563191902377),(218,70126220802706440843501704),(220,64987179291726390381420702),(221,129758010237125),(223,208919759659100),(224,65891069291912714382663705),(226,1153058409308160169),(231,13909097259547165507620),(232,96717644530287048156061721),(237,139104932667561),(241,139104932995284),(250,3615953696699328118806),(254,60153611234756722313895573175625154594),(262,1459212463790161989),(264,11363446580124630523949),(265,881510025652614532573623066660),(269,15680214383551335211049),(270,1878057675569782834),(271,1878059873988919331),(274,633898146676441610717519790248),(275,126035128795224718052622357),(278,36573622015055278700421173),(279,37480242601799905119141916),(280,4464404832252842139670),(284,6369414459848786694579663816376346),(287,11437481256048577101871),(288,126941269622481847776002086),(289,869297544702107805),(290,127558852419759),(294,11584848046354197815322),(295,127558852403371),(300,1044962119492493481),(303,96718677547956825762406441),(311,8781713157804114108586),(312,72846340749794557503545480),(314,4464553468634677567541),(319,1080961229026295973),(335,869297544567824553),(338,102761830983068567139164197),(344,762596756419404507145402875924),(347,563016481055899684),(361,5132046388157991830479959915593896),(363,16711950422),(368,1044962119492493478),(369,633901773564603450789400608949),(371,864774695164502069),(372,3136275285543548690457),(374,72846082666534654589804701),(380,100065759666233),(400,633898146454499650953439420466),(411,614076294640320205283031974036),(414,5132066181898074868755793412063317),(415,959378883769442473),(429,6653437517734143567478510691098649),(435,132507192090782),(441,22971952030670855738851356),(446,109411771653785653128945743),(447,9335137992515241025689),(452,4665506394781947418004091710013592),(456,616566985868101783550061510748),(457,846815672224806747541147992122),(459,8633913996089433268287),(467,12986944728738532925465),(468,2877975834164675854366),(471,37782916796577929981739082),(475,119861130461267),(476,1080992567658086521),(477,1927594522087743541),(488,106663500767381),(489,9334921801040624099485),(490,963886879764799528),(491,9335174024611331842229),(495,136903492296727),(506,14757800630218742456355),(507,3763473600595984924690),(508,123159329726664),(509,128451984265228652957433923),(511,1711488263313522753),(512,138553499271261),(516,56494157425063861239738686805641494546),(519,13135613073079688339529),(524,127244054709397895025958953),(528,209465354575908),(529,207274049880132),(530,873797844385079445),(531,105565599539261),(536,13208364209366475857993),(556,130304208838818),(559,16711852056),(563,9187514499781384126523),(566,70126220865768382243831944),(567,14020660535082456924340),(569,15101239382),(575,66527702081572),(576,208915598319661),(578,8781650092016235233475),(584,1040451924338966723),(587,8264970106869923430552),(588,9335115474518916210869),(592,1085496718383702214),(601,8892389116999288594608),(602,12544601205777688658002),(607,9445818464106941358256),(610,563009333156814868),(612,109411845445267746617696335),(614,1657386792527847503),(615,13577560305117283606593),(616,4612194978517769429065),(621,7139687984254186013068631975624729),(622,16107151469),(624,9445818463006825767088),(625,9445818463007429746864),(626,127558852665547),(627,122609439637699),(629,127558852796623),(630,1044962120767660190),(652,14462684255184784834606),(658,1531274456545517588),(662,208915598368813),(667,762599174861357561160967536676),(672,9445818463005819003055),(677,93694961127440391994794022),(683,106115154436265),(684,72544183298066368662560983),(685,1044962119492493475),(711,42540326499454122751438858546780045464),(719,9335137998564702724284),(720,75263528301732462565982354),(731,119860995301469),(743,29017651170518961221894172),(744,126034501655466357584994332),(752,123709890928812),(754,8302025742198999892116),(755,139103322218668),(758,139103053717676),(764,12986944724889437282336),(768,69288544848913867081129281626046824485),(773,123710025162926),(777,64079857656638373778096279),(778,242661940399196172998576349234),(783,67707668218725379429564466),(789,93090424430653484034334749),(792,34156102444240946027896857),(796,75264524615074074403963049),(803,11363577185613537116185),(804,10920972421984172711944),(805,32342418481323986898894866),(807,15385075500416389234738),(818,1612349146919657510),(822,1544785255562125380),(823,16711753752),(828,614088083216772623535688581270),(841,5030631862445380626379100524970136),(842,14631485523),(846,1884259),(847,1603350193733214249),(854,1630363545428901930),(855,1044962119425368233),(856,1139547610493231285),(861,13577312603837364019241),(865,1711436585058869325),(871,1711436585461260333),(877,106394327572154623780790297),(878,626472923443638134717561929813),(881,138554573168874),(882,61662338058802992224895112),(883,7160314572321919689082770851274834),(884,138554371817629),(898,76170591758913508307820617),(900,70126220762173494240018597),(902,1121525515335098537),(910,111228259463237426083340329),(912,72846599242925462586622112),(916,12544200348022960529433),(917,77380144655275690619691168),(931,1603340298128564265),(937,72544183216991128464932884),(939,56826302738912110654931017),(954,93698835389545637040545830),(955,382843905034723349),(957,113812339941562),(970,58035302350036321713184850),(973,563016477834649641),(974,213859441066002),(975,3984938119419493122068),(976,216058464321554),(977,8523323609692205654185),(978,218257487577106),(979,220456510832658),(980,220457182003228),(981,6652907677583645515864133500911624),(982,544986138151632969),(983,563012082405703716),(984,3615976216347537866788),(985,187475121897532),(986,3547457),(987,227055728476210),(990,3252489),(991,213310356422684),(992,167680623869980),(993,217708402933788),(994,220457316237342),(995,222656205258780),(996,124824616366432827151122451),(997,213860246470686),(998,2878034374362090684444),(999,217708537167902),(1000,130869245464505973024653331),(1001,130869835760325128897200163),(1002,72844901930781155104465056),(1003,129660910084843282132140099),(1004,139103255052383),(1005,231453774987314),(1006,129206844031034),(1007,3252501),(1009,3350805),(1010,68623626614880074489707731788935872571),(1012,3252503),(1016,3449113),(1018,3514649),(1019,3547417),(1020,3186971),(1021,4464364296557258154004),(1024,139094731235413),(1026,1630365194897940554),(1027,3514711),(1028,13577312603837364035625),(1030,3252517),(1031,3252519),(1033,138552692973661),(1034,3481897),(1036,3547433),(1037,3186987),(1038,70126220762172394527023240),(1039,8855301913036674564132),(1041,8855491124151589601401),(1042,3383643),(1044,75264524561021531415027737),(1048,3416373),(1049,3449141),(1052,3547445),(1053,737338),(1054,42540346781865237228252318966090154153),(1055,3449143),(1056,3023159),(1058,3547447),(1059,72846562344937562891100349),(1060,3416379),(1061,103370168168561747327410263),(1062,3416411),(1065,3187007),(1066,1540284404982276166),(1067,1121528813870031017),(1068,36574175498446683272290329),(1071,7010586999661312336025),(1072,4464548950739855573017),(1073,229254751731762),(1074,1914091971288031279),(1075,1878054926186668085),(1077,3252549),(1079,3187015),(1081,179775386009630),(1082,13135135721761327120452),(1085,3449161),(1086,3481929),(1087,3514697),(1089,3187019),(1090,1603340847884378153),(1091,96717644530287597978984473),(1093,1711436585461309485),(1098,1387144423317872681),(1100,2924855),(1101,3449173),(1103,309512516093857612069979176985),(1105,1121528814138876102),(1107,3449175),(1109,9187564022331767832712),(1112,11363757331797856657449),(1113,2072682),(1114,7527140877419041595548),(1115,11363460092572981239833),(1116,93096623032126379175354388),(1117,14020390286112150356027),(1118,4612172439626495467540),(1122,34155733495842075348115481),(1123,3514721),(1124,4612194957624632320041),(1125,1058472920455176358),(1127,4464598508477295796265),(1128,3449189),(1129,126951526295940548000292908),(1132,34156139382774986936344649),(1134,3449191),(1135,206724830511284),(1137,255045269985431156882185461785),(1138,3383659),(1139,3416427),(1141,3481963),(1142,3187055),(1145,231461426364469),(1151,3481969),(1152,309511307094174456653900324889),(1154,29621892683360896285057049),(1157,1612415122651021382),(1158,812122821726079749789688602649),(1159,131957099831405),(1160,195720318378052),(1163,1540282755446284355),(1164,100067638714425),(1168,1603407919570575428),(1169,195728774242372),(1171,3894673291858337252261433631498278),(1172,109416642166248084786135114),(1177,15704498285),(1190,9150269673678358126647),(1197,7379454280955094016037),(1201,11437373174605591011353),(1212,1153058409375260853),(1215,837768498012176421),(1223,623986465153501347355651407996),(1225,12618554787767459176521),(1229,240188176272914189468507234329),(1233,102814538612760),(1235,1711499808185212981),(1237,9445602264932789231649),(1238,8855491125252241866918),(1244,1531994),(1245,136903829135443),(1247,1076488967493869762),(1253,8892402623947866644649),(1254,240187873819958729394325061657),(1258,9482761497898112327872),(1264,16980582483),(1267,623997044287580266623596421289),(1270,4706088541220902511881684694409369),(1274,67706967197416231460323387),(1276,2072634),(1278,54500619694765224065958981640206401561),(1279,36572699497683416791547923),(1280,1139516820946329764),(1281,1085460422754476057),(1282,231461425324085),(1284,16711950408),(1286,213312839983132),(1287,1925244),(1291,1532028),(1298,837768498012119080),(1304,828761848581218452),(1305,544989436484976690),(1306,9187347842952517140628),(1307,37783101309053563436679236),(1308,215509513912350),(1309,2877989338365145890834),(1310,255039224581533808241873838098),(1311,1711436585461620827),(1312,1711436585125814325),(1313,1711436585461358645),(1314,37782510923156367031590937),(1315,1121499673590669460),(1316,15101239320),(1317,3383607),(1318,1925178),(1319,4464391319804625436710),(1320,3136257270044453732370),(1321,2804202360970796040210),(1322,25692477869176789232009237),(1323,13208377722364716572713),(1324,216059135492124),(1325,29622077164319030204915767),(1326,1878051627853299732),(1327,14056711751131564736544),(1328,93695551328666912121307177),(1329,93694961032856553415655449),(1330,3481957),(1331,3984978655114875707442),(1332,102765631471777038054629427),(1333,3481959),(1334,1085494516138827945),(1335,3088741),(1336,131405465510046),(1337,33249260510084283572494386),(1338,37782916652443497901793300),(1339,1630365194897940522),(1340,5192923323901673228366377509101720),(1341,3320792278522405650501),(1342,1342104578082299938),(1343,102266796671027),(1344,112163139592373),(1345,195720318345252),(1346,1603335349118509092),(1347,3383655),(1348,11363757331797856657444),(1349,1121496924677259414),(1350,20737630264),(1351,1540287703517159503),(1352,1040449724912951465),(1353,58035080853984605171785783),(1354,1121528813937238197),(1355,108211478892380371997573199),(1356,8560329699376321839267),(1357,4464440851153048338457),(1358,544992184458739750),(1359,544996034964029478),(1360,1153058409375342775),(1361,1139547610493231287),(1362,4464440851152175808532),(1363,3088713),(1364,195719982514212),(1365,1711436584387829820),(1366,3088753),(1367,23958855736),(1368,12544794894100998979709),(1369,3416405),(1370,2793801),(1371,544986138151632964),(1373,227806659927695040259314450457),(1374,481938492147515469),(1375,1607831801718931476),(1376,3514709),(1377,824258248953872534),(1378,139101912703165),(1379,27918278712),(1380,4464526444837890195512),(1381,4464494916890578583572),(1382,77380144655278988214927513),(1383,77380144655277889508679840),(1384,20871847992),(1385,33852800929542432855785502),(1386,869299193969549462),(1387,33249260510082084213694514),(1388,1153058409375342773),(1389,1040432681274646678),(1390,3416445),(1391,3121529),(1392,6247190154822971281194417232568344),(1393,563016480049299512),(1394,4464593996081776754743),(1396,1153058409308233897),(1397,959378882964062357),(1398,1711436584052072507),(1399,1121500773102297238),(1400,12544177830023884349465),(1401,968378385771700377),(1402,633898146159757123073441390744),(1403,932357836096700611),(1404,1603350194404778020),(1405,25569468472),(1406,3449209),(1407,116556621914203),(1408,1878069771338784859),(1409,139104396091548),(1410,3416421),(1411,1085498367583838409),(1412,36573585135081779057991705),(1413,113262516822174),(1414,1040432131384615062),(1415,1071984270166909129),(1416,1071984270166646953),(1417,869297544769233046),(1418,196819494158374),(1419,1612349146651091017),(1420,3121493),(1421,37782326334113491792052244),(1422,77380587593332631518388400),(1423,1013428126947328150),(1424,37782326334113491792052260),(1425,918840439003750548),(1426,871577495398877371008102924374),(1427,6936804533563909546151),(1428,554661217752650394307654287442),(1429,12765583798754507153434),(1430,12987016787982039982112),(1431,11585118262331840045082),(1432,869297544769216676),(1433,1711436585461309493),(1434,1711436585461358651),(1435,13208364209366475923529),(1436,13208377722364716834889),(1437,4058770141606545268804),(1438,89464679944441726964629529),(1439,3383639),(1440,3468402264857574424596),(1441,1603340847884443689),(1442,119855156797525),(1443,101167350997015),(1444,4464526443737237594137),(1445,9445854494553160556697),(1446,67707741667879468701016117),(1447,1085495069049020623),(1448,1085496718316200105),(1449,3407993),(1450,3121273),(1451,544982289659494420),(1452,12214296627),(1453,1711497059406544993),(1454,2924665),(1455,76473450290568017609162921),(1456,72846082535912671599263897),(1457,8781695141206379839646),(1458,1139516820946329748),(1459,9445602263833278406807),(1460,16711868500),(1461,16710811732),(1462,84627500849882925092773908),(1463,216059739791394),(1464,4612231013362437939256),(1465,968387181864665239),(1466,1067481769648562348),(1467,869299193969451174),(1468,208924121595996),(1469,70126220762173494508462216),(1470,70126220802705891154796680),(1471,14631469139),(1472,32342123319906909152313362),(1473,856686849419560108617013616683),(1474,3984938123268387938377),(1475,3984960641266122113097),(1476,9335137999663073337517),(1477,1616893433443491947),(1478,1032497610029993780726429556818),(1479,1711436584052072501),(1480,1697907642758479892),(1481,208915598762076),(1482,12618036868861838114889),(1483,32644613074284487656251417),(1484,1603340847549161545),(1485,12544200348022960726041),(1486,12544200349122673680409),(1487,207266331328604),(1488,206716306628633),(1489,11363739320698083385380),(1490,11806208973589176557600),(1491,11363613216609780801565),(1492,11806208971939237896224),(1493,12617964804669589348377),(1494,1121502422638174372),(1495,10330469444392132485142),(1496,195729177788484),(1497,1022646675111050293410137563159),(1498,1153058409979224233),(1499,208915598762044),(1500,873798943896756375),(1501,12483723315),(1503,195720251088973),(1504,37782916801083178608140338),(1505,3136320333084090449948),(1508,120960574455877),(1509,117107921231941),(1510,8818593132952688189590),(1511,131407344877727),(1512,66196547819683041766604948),(1514,1711436585058926652),(1515,213860850753570),(1516,1603350193397932105),(1517,959370086870974617),(1519,206716306530329),(1520,77378373745326066475860128),(1521,13208904702351500918822),(1522,13577312604388260913200),(1523,13577312605488510935113),(1524,1121499673590669476),(1525,8855491066420986871864),(1528,486442641329111076),(1529,4464382312605236363284),(1530,195720318378020),(1531,1044962120432017571),(1532,1071983718196240547),(1533,4464593998832300646453),(1534,66527702040612),(1535,1531274456680013844),(1536,1153058409375244457),(1537,544989436686442532),(1538,3579078225700204445769),(1539,106389641527147773230243913),(1540,1531274456680013892),(1541,11364045560524539576356),(1542,1531277205727518793),(1543,13577312605488510672937),(1544,12617996332616565317657),(1545,195728975347748),(1547,12986944728738600329241),(1548,1071983718196240559),(1549,1544788004811014176),(1551,89464679908407982143356936),(1552,828761848514101269),(1553,4464548966684787482649),(1554,29622150960302523693850649),(1555,66527702114372),(1556,1612349146650828835),(1557,4464526443738177142804),(1558,810731500172943415),(1559,34156102471260893585268777),(1560,12987016787982040137801),(1561,13208364209366475661353),(1563,11363757365882918445097),(1564,1085498367583789254),(1566,563016481123303480),(1567,208919893876844),(1568,115154796297076621940506660),(1570,68727597834332),(1571,563016481458847800),(1572,2892119),(1573,1711436584052023349),(1574,2089328378258941740597820128682023),(1575,230905831194684),(1576,12617996334815924117529),(1577,9298240005711365873700),(1578,14020088508102268952661),(1579,12986944727638283100185),(1580,33249260510085932840009801),(1581,12618036865013211799574),(1582,1603343596931948585),(1583,41210611658986329527743069457329561669),(1584,614085967448978315447620894901),(1585,106389641527147772022104089),(1587,58337681405927365620785305),(1588,1531274456545697812),(1589,13135162770849029660757),(1590,1657393389933281360),(1591,959370087072440467),(1592,1891580569482674205),(1593,986393884329623710),(1594,4612194975768520573001),(1595,13577312604387119996969),(1597,1540314091527749702),(1598,11363464597822077575204),(1599,23576045938027306682605586),(1600,1540340484101824594),(1601,3615985224646304251954),(1602,106115154305177),(1603,15705358435),(1605,1531274456948449353),(1607,11437274092115052650534),(1609,633898146676441619514552549552),(1610,8633941019887496151101),(1611,1794106),(1612,123159933067357),(1615,12617996332616565530703),(1619,14020606465495427686492),(1620,1040435979876753577),(1621,107606351922296704683540516),(1622,167680758104094),(1623,1612350795918270511),(1624,72846562326919315621159088),(1625,5192893616968946841758949233229992),(1626,1058459725174702275),(1627,136905372475561),(1628,123156108107928),(1631,1711436585126076507),(1632,13577312606038266601520),(1633,1135017065582338117),(1634,11437233557518980358191),(1635,25390246441303527272054812),(1636,22971951976621062603735068),(1637,1585320401457225760),(1638,113812272791734),(1639,1540282755714834502),(1640,23576414872910430543773720),(1641,846777347407716521),(1642,1711436584051974173),(1643,1711436584387518493),(1644,132507057873052),(1645,963886874597425235),(1646,563016481123041336),(1647,255045270243748639153852997687),(1648,102767992727026588422127636),(1649,9445818460807802511536),(1650,77378373745326615895974041),(1652,41210956487186993291531205094705529025),(1654,96717644530288698296016921),(1655,89464975092337560468619289),(1657,819747501359702073),(1658,12617996332615760011289),(1659,959372835851509917),(1662,11437260581316170539046),(1663,123159933796447),(1664,1540282755714834454),(1665,111225344855148633401073705),(1666,1531274456545771597),(1667,13577312605488443564077),(1668,58488567395540523664531307707026997273),(1669,22971951954095916701679640),(1671,27505866598602031528951835),(1672,104465954168855),(1673,1153058409979633848),(1674,14462751792134214746151),(1675,104575662488404121520398365),(1676,8560329699376322068646),(1678,12544222869319833788441),(1679,8633941001195530043449),(1680,27506124907062259125338139),(1681,2679109),(1683,96721149875561502410768440),(1684,846782120290115378439476592662),(1685,1711436583582261277),(1686,12986944728738533318729),(1687,178675874381854),(1688,3992318001811002084079546990054010034137038866),(1690,1878059874593038386),(1691,218259165700130),(1693,213860716535842),(1694,1531273906789957709),(1695,126034132639500296744484900),(1697,1040453574143320214),(1699,1711436584387567645),(1700,1657386792662081613),(1701,12101424440460393652249),(1702,12987016787982039982109),(1703,99136086609449551277662233),(1704,195719647174733),(1705,11363577187812761837597),(1706,96717644530287048760139807),(1707,1540282755446382614),(1708,1603340846676647972),(1709,886454532439454422123831173156),(1710,107603696140611235883851812),(1711,8523364145387386757278),(1712,124835942883499305475727394),(1715,16913350765),(1716,14363033683),(1717,102266125508775),(1719,12101446958458664722457),(1720,84627943612281336904228872),(1721,128654940856372),(1723,12544222867120810532893),(1724,14316384837784073674811),(1725,479133691420902080673191778141755505082393),(1726,1540292101295194191),(1727,76170591731935346488148120),(1728,1531274456545533971),(1729,93694961001328056549556249),(1730,1878059875398467634),(1731,1747465382211977244),(1732,1121527164602867913),(1733,1540282755446382662),(1734,76170960720872112580378804),(1735,13577366650333440614441),(1736,1540282755446251587),(1737,12618036865013413126166),(1738,6166585413865649138679527527186440),(1739,120960574849045),(1740,1603343596932210761),(1741,544997684500103247),(1742,4169446090902021226537),(1743,107597534220988089853354004),(1744,1896077572711030825),(1749,1342130966160039973),(1750,77380144857966262831554733),(1751,12765570287955625025562),(1753,1085496718383702182),(1755,11363464596172608577555),(1756,9187518980837935972488),(1757,1540278906216013846),(1758,11437233557518980341782),(1759,37782289553216984526004249),(1760,1121500773102297254),(1761,229253677752355),(1762,486442641329258546),(1763,869295345141883030),(1765,13171484234766650777648),(1766,4464621033075992297528),(1768,6937391252185303855905820214050838),(1769,31243054253666275948816636309211225686604125511698),(1770,215427259018350419494434127897),(1771,139101912670389),(1772,31133049908326391303356434),(1775,31133455808773400576704534),(1776,959370087072440473),(1777,77380144857966262764544176),(1778,195720250826797),(1780,1067456478129332397),(1781,209463542431794),(1783,3136257265096450080786),(1784,13577312605488510672943),(1786,13135613063733839470612),(1787,26106159122),(1788,6896781869252390906636369075257364),(1789,1085496718316462281),(1790,3615976216347537866802),(1791,15385147558010427162674),(1792,4464553468634811793458),(1793,1139531116543770772),(1794,68727597793340),(1795,132506654728361),(1796,1612349146651091011),(1797,88255385108873683681992741),(1798,14021056788617881100317),(1799,1531274456948449300),(1800,4464494904794943995929),(1801,900822185760301114),(1803,126035128795221419316699191),(1804,544994384287301682),(1805,1029994525652250587690699112473),(1806,68727597662268),(1807,33070154573203964195338958588485237834499903291426),(1808,4464503924089967542294),(1809,14021128846211247677481),(1810,10330604554030355259400),(1811,12618009845614806229017),(1812,14020660456457375326261),(1814,1531292598890307604),(1815,1711436583985127484),(1816,7140240110045289810226628444880928),(1817,831994842449487004186045874184),(1818,58035338860682764261711897),(1819,1878054926387961875),(1820,37782916841612826139648055),(1821,11806208974138999431207),(1822,11363464596172608692259),(1823,1878054926186618899),(1825,1076486766054400162),(1826,1121502422705283236),(1827,968380035307593881),(1828,1080969476504428716),(1829,4868350291209779315008970356457608),(1830,1139547610493231288),(1832,1540284404982276118),(1833,102763306790157804699557913),(1834,99135717566478937183559705),(1835,213307940339721),(1837,77380144857966264442429647),(1839,195717969240100),(1841,8855491124152260788424),(1842,93091900048575592447320089),(1843,1711436583984922653),(1845,10920765256401179451430),(1846,12618036870511374032969),(1847,3136315827835799674905),(1848,1085498367583641769),(1849,75264155603631956639121576),(1850,117658147291287),(1851,633898146602654643219580125360),(1852,6815701749346197538292087801585689),(1853,7951516687150691082033133873602585),(1854,84628017358724685541613588),(1855,1387139475112747028),(1856,1040437629345521833),(1858,2804202359321729925138),(1859,846835614888675926856542920724),(1861,8376877828248317688804182776365084),(1862,9187325324954648723604),(1863,544994935116832809),(1864,1008927823371681944),(1865,1139515721300426910),(1867,1080969476370210990),(1868,66527030820914),(1869,66527634800690),(1871,99517682000020),(1872,215509111209993),(1873,34155032438498081972142108),(1875,12986944728738130567197),(1876,544997684500004920),(1877,15386372533259505950771),(1878,76473450484245892672528553),(1880,14020507397294648033377),(1881,4464553468634677575730),(1882,15906611389),(1884,1878060973500547109),(1885,4095654622004349616158),(1886,954870333856481429),(1887,8486331036854419472534),(1891,77380144857966264442167465),(1893,869298094457921684),(1894,4612172463818503004233),(1895,4169459615447751761993),(1896,7158165462447820128407),(1898,864788446912536744),(1899,14462751801482010001480),(1900,14646948997100780822546),(1901,195721459228708),(1902,66527030706212),(1904,66528037658660),(1905,14228717637),(1906,1711436585125814331),(1907,1040437629546848425),(1909,1711436583582212125),(1910,71334740911058234872725699),(1913,128650444660839),(1914,94569275646117),(1915,1711436585058967643),(1916,101167216959525),(1919,66527702081604),(1920,959372836119945369),(1921,188572821504050),(1923,195720317820963),(1924,810731503931039785),(1926,14056671215985937924118),(1927,11437233557519181594646),(1928,116561924366499),(1929,7822248249101296885912),(1930,6491123774564741343056225133461536),(1931,103366958043226976517808153),(1932,855785096552456355),(1933,3800443657084633423922),(1934,103912238424172),(1935,14295834648),(1936,11476992165),(1937,1540314092198912087),(1939,4612194975768654815305),(1940,1711436585125765173),(1941,959366237774971033),(1942,11363577188362450542617),(1943,569516497928940579173858312344),(1944,968374537346662553),(1947,14020088499305101926459),(1948,11437247068867953737750),(1949,72845197051658138817970329),(1950,70125113998057619821199513),(1951,8560329686730864517286),(1953,855784546662473897),(1954,195720318345284),(1956,102265051635863),(1957,1080966173539803194),(1958,873787398487720084),(1959,4612172461069388365874),(1961,11585118260682169860122),(1962,3984960641266256355401),(1963,4058770141606545367113),(1964,11585118262331840045098),(1965,122607896027295),(1966,1076461478293659814),(1967,1008908583193346100),(1968,767593553232475498467872383001),(1969,36573621997040880392273975),(1970,4464553463685130420279),(1972,77380144848943669944123561),(1973,963877533245440151),(1976,1711436585058967637),(1977,12544200348022960726045),(1978,9298154414233064259749),(1979,873798943896707223),(1980,102265185853589),(1981,11363487116369768685587),(1983,2072666),(1984,121510733455532),(1985,107605761603952953134563373),(1988,869297544769233062),(1989,264946674347497482404600463388),(1990,846777897163497635),(1991,96718234970215894479085593),(1993,1040435979876753583),(1994,864791194214801465),(1995,4464548965035050205204),(1996,76473450484245342916714665),(1998,8781695141206379913374),(2000,594281343638898662748470952072),(2001,9445818460807668277424),(2002,995412076083191954),(2003,10256777044239291965461),(2004,1040435979809628329),(2005,1711471770639016027),(2006,22971509232241996432949276),(2007,132507192058014),(2008,113262651236535),(2009,873803341943267476),(2010,1085494516742807721),(2011,1040437629076971670),(2012,123149664657433),(2013,96718677547956825762471968),(2014,1040449724778561682),(2016,990909029164458135),(2017,6936804533563641110676),(2018,52178243255081260601996605983754985491),(2019,563016481458626613),(2021,12544767872495180750916),(2022,4464382312605236477972),(2023,544757999817130445397331189810),(2026,563016481458896932),(2027,1925210),(2028,1612347497383321641),(2029,871594416043363449824990142472),(2031,1765453939111059511),(2032,1612347497383387183),(2034,508965587268436018),(2035,824258248618221716),(2038,66527634685988),(2041,3080440),(2044,12544794894100998365252),(2045,1121499673456353444),(2046,824258248953856148),(2047,1139516820879220884),(2050,756688308402659385),(2051,1135024768069632083),(2052,1139543211641413805),(2053,869298094457921700),(2054,918840439138066596),(2055,1080981572541087827),(2057,927847638459932822),(2058,90717830266948),(2059,123157786034344),(2060,113262516879511),(2061,70125077064037075755761816),(2064,1711473419906547771),(2065,7121267470700773654676),(2066,72846562344933714600403120),(2067,1711496516295360637),(2068,1603350194001715241),(2070,1693459025222631545),(2071,138554573144173),(2072,15052921508301967499330),(2074,1711499815500619836),(2075,9298240005718077505736),(2078,869299193969549478),(2079,12618392685118707392594),(2081,963883583378350277),(2082,1135006073419169829),(2083,195720250949668),(2084,138554169327684),(2085,72846488535439421625344175),(2091,841875396936855634204349661252),(2092,8855491125252242129094),(2094,7822320306145646018642),(2095,544982289659494429),(2097,4464494916890578559001),(2098,864793395117137981),(2099,52177918696914427649436388845980712978),(2100,846777347407683748),(2101,105565196853305),(2102,1878102211830980715),(2103,14020660535082456973498),(2105,107603031922717144818294820),(2106,105565600006207),(2107,106663500800151),(2108,869298094323605668),(2109,13577366650333441122352),(2110,13909205359683929710617),(2111,1603350193397997645),(2112,75264155603635255375331496),(2115,1909658199104921660),(2116,14698455232),(2118,4464621031975742414896),(2119,529893349580447690293749727292),(2120,12618036868861838139465),(2121,93694961005834405761302553),(2122,1603391426090852437),(2123,846777347407683732),(2124,138554169589859),(2125,12986944727638283362333),(2127,7896161336631934386328),(2128,10920724719606218121224),(2129,72846488485888830205403332),(2130,1121528813937238199),(2132,846848913330968638203718336581),(2135,72846082535912671397879968),(2136,14316384837781590286364),(2137,841827035144198526891679121442),(2138,72846082585455016682102953),(2139,102761830983068566870712357),(2140,1477241706377764937),(2141,103366958029716177233043481),(2142,7932973754488771240105),(2143,7932973756138441334953),(2144,36573142359167619555549221),(2146,954852741670437013),(2148,4868352778877179779426981237825672),(2150,1071984270166810819),(2151,1860040527677186101),(2152,8781690621113876734121),(2154,1794154),(2155,72846340749793457857699976),(2156,196823789396038),(2157,14462598670297579610158),(2158,196825936879654),(2159,11584929111147557642266),(2160,12101482991104444407878),(2161,896339318498755681022972084266),(2162,1040442578087477443),(2163,1585320401457225797),(2164,84628386433223247282774036),(2165,5192851522472700311601660032172184),(2167,881451091072499805440369197074),(2168,51513507555304144872061742390299688997),(2169,544982289659535380),(2170,13577312605488510509097),(2171,1053937981793280162),(2175,1153058409308135593),(2177,7084306412612870471737),(2178,12618536833292333146143),(2179,841824919413230137012828405778),(2181,1121513418157105309),(2182,22972025817643301749407765),(2184,15385147566257502584885),(2185,11363739314099469885459),(2188,8560329694428586860680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec4038b9513f5 0x19f464389831362 0x3044f0868913b2 0x33fc04c87630ebe) (w 0x1d840f185650aee 0x26604c867d1436 0x25ba060c47b1f15 0x2732082cc2d05ce)) (q (w 0x29743f741d58506 0x26620f1cd710b76 0x27ac503895103aa 0x2c645cd41d59426) (w 0x8164a889c51c52 0x290c1b484191255 0x31d44ec42e785f6 0x27ac196ca29145e))) (q (q (w 0x1adc6e58c5c86cb 0x312460843bb84ca 0x236450d43db8c4a 0xdc276441993b2) (w 0xde274870f137e 0xde01b90cd0135 0x25a204dc32b1461 0x288c4c18a291b3a)) (q (w 0x27643188968889f 0x288c5148a1312a2 0x200436e445593d6 0x13b67718fe4896f) (w 0x26c46b489990516 0x28a2283ca231452 0x340c4ec44ed89da 0x18464e28a1312d2)))) (q (q (q (w 0xfac1f181271d21 0x1a2619e8a128c63 0x1e640f985810039 0x6447fd8a810446) (w 0x300442b8761005a 0x1c3e19580fb0d0a 0x266451788131c71 0x288c50989b11ad2)) (q (w 0x15bc81b4727a05e 0x1da41e78fa90e4e 0x215c3428c010f32 0x27ea1e7c76101f6) (w 0x18fc145856f1782 0x26c44cc8a2f206e 0x2c344f58a231426 0x1da41e78e8d00a2))) (q (q (w 0x3ec3b08857205e 0x4162028c0090e1e 0x3f42d584e508a6 0x160431987910ad6) (w 0x1d8400580510c5a 0x1a1460088570ed2 0xda028c32b01f6 0x3f42d543cf8916)) (q (w 0x7440e800f079e 0x18b42c086330f22 0x300442b87690ec2 0x3f619580fb0d0a) (w 0xe43938fbd20b1 0x1d84006825901ba 0x1a1419588570ed2 0xe602880fd01f6))))) (q (q (q (q (w 0xe404dc09b001d 0x26a01cc05100a6 0xdc1e7802b00fa 0xde07d88570d0a) (w 0x2c8c26080bf0e4d 0x3e9404d800d04b2 0xcac3b480390b56 0x1a1460080fd0f32)) (q (w 0xdc3b080fb10ae 0x2074007403780a2 0x41642c5846b0886 0x3f401b84eb0ab2) (w 0x1a1442b832b00a2 0x1d8481b403781f6 0x14657480fa8073 0x31c393856f0071))) (q (q (w 0x1e4407d87690ec2 0x1da46bf405180a2 0x14401b856b0ec2 0x26046618b9680fb) (w 0x42644f4894f200e 0xe5c7b0409ba05e 0x18fc52580c7137a 0x146c578879f112e)) (q (w 0x29d44d040bf80ce 0x2fe03380bf136e 0x3764d982fd0245 0x19c06e8413017d) (w 0x26c4c189eb12a2 0x40bc01b80fb0ed2 0x26e03e80510ec2 0x26c4f385810e4d)))) (q (q (q (w 0x1da43b0805100fa 0x16046bf405181f6 0x1f63b080370ed2 0x3b8c4fd89011331) (w 0x260c4d88951145e 0x8840ca409b93d6 0x36e45bd8a99017f 0x7404d831f036e)) (q (w 0x1a143b4876100fa 0x2dea03ec03701f6 0x35fa04dcdb9017e 0xdc03e87610ad6) (w 0xde0288cb70ed2 0xe2028c3350359 0x363201cc0370b0a 0x161442b80510ae6))) (q (q (w 0xdc07d87610072 0x290201cc0370b0e 0x1464e289831ace 0x28bc5098369211d) (w 0x3c3203ec9c51306 0x260c517805107be 0x65205fc9990ec2 0x7c40f78a9904ee)) (q (w 0x25ac17e898681bb 0x2fc07ec1051272 0xe42bf8197036e 0x1a1418f809a817f) (w 0x71406e87988137 0x9b44d640dd8d0a 0x4141228280820b 0x48e76d8a22820b)))))) (q (q (q (q (q (w 0x16b43b7892b11a2 0x2c1fe807b0a8e 0x40bc5178d190cee 0x7b40bc81950052) (w 0xa654c801d020a 0x11640ca802d1ced 0x297a082c1e500f7 0x284c02883690292)) (q (w 0x95c4e289511306 0x1d64014810503da 0x26c07e8a2f01ba 0x1a143b080bf1532) (w 0x15ec00e85770aca 0x25a014c0390afe 0x210478740979532 0x284c1ef8be505d6))) (q (q (w 0x25444c189d91332 0x95c2bb857b1452 0x65c3b08cb7205e 0x740148331012e) (w 0x1594342857b0afe 0x2264787409b8072 0x26641ef82eb1db6 0x288c4a88983145e)) (q (w 0x1d8404d81f302f2 0xa41988097032e 0x15942bd857f003a 0x25c0db86850072) (w 0x159434280290662 0xe42bf857b003a 0xf7459389ac8053 0x124428b8eec8137)))) (q (q (q (w 0x3e0403c8545005e 0x31bc0c8800f057a 0x28bc2108bb6817f 0x5e405f83511446) (w 0x1e640da809b03e6 0x3004195881d0dc6 0x15dc00e802910ae 0x1d84342857f0af6)) (q (w 0x15dc01c40298072 0x288c20c8a288137 0x284c2b289fb0af6 0xe481780290136) (w 0x28c63940398ec2 0x65c2d08a8b1b82 0x20f401d8c928137 0xcc43c7827b0af6))) (q (q (w 0x149c51e40a38d16 0x1f6c53182cf1b76 0x229c2bd8d2913b2 0x1bdc37c892b107e) (w 0x2fe178808b1446 0x229c1cf8db71ba5 0x266403e8833107e 0x20a450183691256)) (q (w 0x28bc219898300a2 0x27644e2857f12a2 0x1d842bd856513f6 0x3ec37580390146) (w 0x2fc1ff40518cc2 0x28bc3308c8701f6 0x2f8a03ec7611ace 0x9c483688db0136))))) (q (q (q (q (w 0x144195807d1332 0x288c5178951138a 0x15fc2bd89fb003a 0xe434580a30aca) (w 0x321c07d86eb0ec2 0x42245e840518cc2 0x276400880bd00b2 0xc5483687ef0af6)) (q (w 0x1d845178a2301f6 0x27140a48969060e 0x1445c58b1680fb 0x17dc2958d1680a3) (w 0x1f2c3ce802714fa 0x26e434886d1036 0x2e1205fc7650071 0xe141f040dd8b5e))) (q (q (w 0x4166208b8e81fb 0x656141818517e1 0x3f9a0d6c38f0579 0x8f463f41b580ee) (w 0x199c2ff80490592 0x42445478555166e 0x10cc28e88a511b6 0x3d431141e58e86)) (q (w 0x148c74d424581da 0x91e123827e84db 0x1d043b785310cad 0xf43858b6284e3) (w 0xc0403388bc84ff 0x27ac4a889691306 0x170c5cd42819362 0xbf64098a128593)))) (q (q (q (w 0x91e1f5824707c9 0x28a42bb870516d5 0x148c4cd438f8a5e 0x17fc0478d56872f) (w 0x3f619180fc811f 0x2a20a0c5af0281 0x2406f40a98012 0x2600480e2879f)) (q (w 0x3a005c00b01bd 0x36c00740a5814a 0x3e039800e81b7 0xdf202bc85700ad) (w 0x215c1c840738c8a 0x38e162877481bf 0x78a1bece351361 0xc5c12c41e380ca))) (q (q (w 0x1f3c7ef81088723 0x42614587a50f42 0x192a1eec1530c75 0x1aa435586f10dde) (w 0x1d043a28d3e87fb 0x2acc1138e2c87ff 0x2b24257876e844f 0x1d3c48a8add0b96)) (q (w 0x10860de8bb88833 0x114e2e680651855 0x13bc0948a7107cd 0x2c0c5ba82ed02ae) (w 0x272c39f86d50dc2 0x116613d85130d1a 0x3562248c51d156d 0x1f2a260c6cb0306))))))) (q (q (q (q (q (q (w 0x2f9c38f84cd046e 0xc641f444e589fe 0xffc6e1431982b2 0x2c451f44eb82fe) (w 0x1eaa058c5f30b72 0x22942aa8a8f0112 0x145e219852310f2 0x16cc2f98c1b1cd9)) (q (w 0x168631f87568ab3 0x2a2c2e6c12f0151 0x18b618a81bd05b6 0xb6c545812f1ed5) (w 0x194c29b412f862a 0x5643c98acc8a6f 0x192e1418a328c67 0x218c57c829d0ee1))) (q (q (w 0x19de31e8b0515ba 0x1aa63a58adf1dd5 0x14fc23280670025 0x1ee43df84b10956) (w 0x6140c3817f1a76 0x104c3a08edd1732 0x1c9e13b8f688e1f 0x2e83b812b0015)) (q (w 0x2e005812b079d 0x92c0ba90f71661 0x2c4c16d800b069e 0xde4121830f0756) (w 0x19fc28587348017 0xa2c17b8e188257 0x55c13c802e82eb 0x1e4c54083e507c6)))) (q (q (q (w 0x3afc2bb86128487 0x40345f0818f092e 0x244016838304f2 0x3ec3b5424b8f1e) (w 0x3bd454580a90aca 0x2c3b543cf8326 0x26c41bc87568017 0x2a041e58de287cb)) (q (w 0x1cbe0508ada8797 0x1cba399c4bd0a29 0xa3410f472f863a 0xf41398736843f) (w 0x1e4c7d78e5b1f5e 0x89e2dc82268eb3 0x1c423adc3150121 0x2bda39bc73709c6))) (q (q (w 0x29401e844b083a 0xc5c56a8f19014e 0x1eb23bac33f0aae 0x2c1a3c0c5b90a3a) (w 0x142c01e47918e0e 0x335240ec7390fff 0x144c7b448338b7e 0x21063c9827b106b)) (q (w 0x1243df834101a9 0x188c43185a50222 0x21342918553048a 0x2cfc46387730432) (w 0x2454489891d15ba 0x395206ac5f30b66 0xa3c44e879d10fa 0x4466fe8539051a))))) (q (q (q (q (w 0x198a122c3131bc1 0x154a11ec667047a 0xd0629185ff0112 0x2eb46ef80f90d29) (w 0x65c0e181710102 0xc6c6e08aef0712 0x2c5207cc9fb1436 0x3a1c4c4331716)) (q (w 0x65c545812f0152 0x92c1e782bf0712 0x1db407c83ab0766 0x27644fd8433190e) (w 0xc6c57a85651436 0x15dc2bd8cb70f1e 0x2664852867d0afe 0x65c7c489b08713))) (q (q (w 0x2a1c41c86671162 0x40a418088cd11ae 0x276421983891306 0x15ec50d895113f6) (w 0x321c2b2831b0afe 0x288c4cc90a50cfa 0x3d3a1c4ccb712d2 0x16cc29183af0d42)) (q (w 0x22663428b10879f 0x195a457c5b9170d 0x10cc58b845d0e2a 0x95480c47158826) (w 0x260c17389689163 0xb9e5178a29138a 0x17d42d884f50c41 0x2a945a38a9a89eb)))) (q (q (q (w 0x93c76a8738917b 0x24060bc8aa891b3 0x302483c5c31575 0x2e405d8063027e) (w 0x17f42ff87ce80c7 0x1b40008fc4827f 0x83c11b8cc89213 0xaea49ec7170e3e)) (q (w 0x2dea4b0c387048e 0xd44523499b8d0e 0xde3b280369343 0x2762014c7650051) (w 0x353c51449ad8db6 0x227443e895112d2 0x26fe4f5851d0a72 0x24424e3c0591341))) (q (q (w 0x203487849cd8826 0x354452c87c31fbe 0xa2c57c86f30c7a 0x1dc479483631436) (w 0x2c14623888b0d8e 0x244c525891515ba 0x5e4805480d8e9a 0x286c57c89c513b7)) (q (w 0x3ca44cc83511306 0x2cd4363880d0ee2 0x245456e8b051362 0x1842406ca2f0e9a) (w 0x61447f8983201a 0x2e4c3d7892d02f2 0x1d8451785770bb6 0x1a0c511863f12d2)))))) (q (q (q (q (q (w 0x16b45148ef31436 0x2774771904893bb 0x1a0c3b0902f0072 0x16b45148ef31436) (w 0x40dc2b5850693bb 0x39124f0c7610ed2 0x23fc4c186110706 0x1ebc4968179030a)) (q (w 0x27842bb8f811726 0x28bc81785ad13ba 0x18fc01c89690ec2 0x3bcc50d86831446) (w 0x48416843839452 0x118c68480f50392 0x1dc43b78be50d76 0x292c4618bd90cb2))) (q (q (w 0x2c1456e88ff10fa 0x1fbc3f987ed0fe2 0x254400882f50172 0x1641ef857f09fe) (w 0x27842bb85471426 0x1b8c0dd902f1332 0xe44b48761145e 0x288c37886ef0c7e)) (q (w 0x3bcc50d868313b2 0x260a168c3831452 0x1964814817917d2 0x146468449dd8c7e) (w 0x231c47d86bb14b2 0x172427f88d5160a 0x33c3e445198b8e 0x28e441d89250526)))) (q (q (q (w 0x29640428527206a 0x101c0c18e8506a2 0x146432b865913ba 0x40bc2ca85c90b8e) (w 0xe44b48761145e 0x288c37886ef0c7e 0x153405c40cf9452 0x118c5f28c310396)) (q (w 0x1fc443d88ff118e 0x1ebc495892d125e 0x254400880cf1726 0x27ec02c857f09fe) (w 0x15dc2b285471426 0x28bc37181bb205e 0x18fc01c89690ec2 0x286c34189d91446))) (q (q (w 0xb441c18a291de6 0x6ee3168c20819f 0x15dc84f8753062a 0x18fc5148ef31436) (w 0xd4484343839446 0x35a46cc875714ca 0x18fc4ec8a2913d6 0x16141c145279446)) (q (w 0x286c34186850ad6 0x18422a6ca291de6 0x61447f89830016 0x32645c987af125a) (w 0x28bc35c9037019e 0x18fc341868512d2 0x288c5148ef31436 0x1bb450d400b8a9a))))) (q (q (q (q (w 0x33e5148a230d06 0x28a42a6cef31435 0x1bb62bb89ea8dc7 0x1f2651487539b32) (w 0x2dfc77185b90a71 0x2354560857713d6 0x1f2650389d90f92 0x25441ad8fdb10e5)) (q (w 0x2f942bf81cd0396 0x1fc443d88ff118e 0x13fc495892d125e 0x284c3828b930f5e) (w 0x1bc43e48c99206e 0x28a44b489d90dde 0x40bc06786850cc2 0x35ea067c6e30c7e))) (q (q (w 0x28ba1adc5f31a9a 0xb42067ca23019e 0xd6a005c0cf0016 0x229c47f88c30d76) (w 0x15fc4a8903f1152 0x159467f89fb0d2a 0x284c27f80dd13d6 0x1bbc0058761140e)) (q (w 0x276434289690de2 0x153431f86b70d06 0x141a067ca231452 0x15dc2b582d18ec6) (w 0x1534341800b019e 0xecc24b40cf9452 0xd6a283ca7912c2 0x231c40c81d704c2)))) (q (q (q (w 0x61418088d511ae 0xc6c283898318ba 0x4446289c50f0a 0x25a437886ef015e) (w 0x260a35dca2909fe 0x17cc35d43bb8776 0x15fc4a88b6b0d77 0x281c50980dd13d6)) (q (w 0x2764342800b0ec2 0x153431f86b70d06 0x1f260678a231452 0xc543cf856b0375) (w 0x27ac5bf8ee320ba 0x33c3e485850aee 0x1a1434186b70c7e 0x1d845148a230a9a))) (q (q (w 0x2b432d400b8016 0x284a056cb051566 0x28a44f59037096e 0x1bac6c4856b0aca) (w 0x393481b40cf8dc6 0x15ac0058565019e 0x1b8c00586eb161e 0x260c17489688377)) (q (w 0x27644a889eb1332 0x15bc19883270aee 0x33c0dd83330636 0x15bc198845485d3) (w 0xba406781bb0666 0x14643d740cf8aca 0x1bc4377863f18ba 0x28bc0c28a2313f6)))))))) (q (q (q (q (q (q (q (w 0x113a0ddc0cf1452 0x2664174c6950506 0x33c50981bb0ec2 0x6ec5094333852a) (w 0x6ee00583331546 0xcce4fd8d831331 0x10a4231906d10f1 0x1ac41938a2f0ce2)) (q (w 0x288c509898309fe 0x2c37580110376 0x27644b486e31452 0x1c120ddc57f12a2) (w 0x3934517890f0072 0x6ec19889d913f6 0x6ee0678a290016 0x6ec81b8aa305a1))) (q (q (w 0x281a0ddc00b019e 0x40dc227c761180a 0x27ec51484ff13d6 0x11564ec8a13019e) (w 0x27ec34a8cff07b5 0x22644cc8039096f 0x1bac2bf89510292 0x13fc0dd89c50dc6)) (q (w 0x276450980cf1452 0x243c5f2451988aa 0x1d843f98a2f11fe 0x4404584b70176) (w 0x33c4fd84ff0292 0xbbc51482651426 0x6ec4e2899908be 0x276428c896908aa)))) (q (q (q (w 0x25a41dd8a2285df 0x281a1ddca2913b2 0x25e43cc87610d76 0xbbc2bf89510776) (w 0x284c4fd84550a32 0x2c51189c513b2 0x2f2a0ddc1bb019e 0x2f46a58c6300b2)) (q (w 0x13fc3fa887f118e 0xbbe18380110292 0xa3445383f70a9d 0xf3c1d7892b051e) (w 0x362a1d7c5f3197e 0x1d8c3ca43bb8cda 0x6544c186b10b0e 0x76c4b4863f0d6e))) (q (q (w 0x2c511899919fe 0x28bc0dd80cf1452 0x6ea0cac0cf0d2a 0x16dc19e43cf8af6) (w 0x2a8c2c383cf13d6 0x2c5098a2f03b6 0x5bc0ca81bb1452 0x25e42c38b28832b)) (q (w 0x33fc64c87990af6 0x6ec067800b0d2a 0xcf60ca83bf0eda 0x25e43b485871afd) (w 0x2c19e87990af6 0xefc0ca876d0376 0xebc4dc815e867b 0x243c2bd8d690b0e))))) (q (q (q (q (w 0x19845118a131332 0x6ec22b80cf0dc6 0xcf40ca83bf0eda 0x198429183ae82bf) (w 0x281c4cc8a2308ae 0xcf60ca81bb0dc6 0x1a84351805d07f9 0x25445ff91050c9a)) (q (w 0x226c45388eb0fb6 0x24ac496828b0b0e 0x1da45bc89eb1362 0x26642bd8d6905fa) (w 0x6ec067833d1446 0xcf651481950eda 0x169402080e721dd 0x1542073ca0719fe))) (q (q (w 0x42042148fb11a22 0xc6c31084f31ce6 0xb74210803c879f 0x110c7d88f9305b6) (w 0xff618d8e732102 0x2bc140862d1469 0x13cc31380eb0296 0x17ec3e2880307fa)) (q (w 0x1640738769079e 0x2094463840517fe 0x28dc468889b114e 0x27ac4958925125e) (w 0x35a44e282fd16f2 0x1db437886ef0af6 0x57c4b4833d1446 0x1b8c06781bb032a)))) (q (q (q (w 0x6544878a131452 0x19d42238fb081cf 0x57e4f381b71dce 0x35a41d78039140d) (w 0x115c06786610af6 0x26644878a231426 0x6543b680e702be 0x1bac00586e30376)) (q (w 0xb42073c0cf13f6 0x28bc2c08577019e 0x41720afc2c501ce 0x57c4cc89791132) (w 0x16143c185770b02 0x1bac0b78a2f0d2a 0x33c07386e30016 0x6562dc89b882bf))) (q (q (w 0x22641c141bba0de 0x1b8c37585850b02 0xa060738999019e 0xa0c2c08d6909d9) (w 0x2c2bb818b1306 0x33c07382811446 0x33e2bb80e68017 0x24ac46885812129)) (q (w 0x33c4f58a291446 0x6ec5bc40e781ce 0x2c06789eb01ce 0x288c0af876d0d72) (w 0x1604293400b9452 0x41bc237856b064e 0x1dbc2dc8a070ed2 0x28a435c876d0a5e)))))) (q (q (q (q (q (w 0x16ec74540cf9446 0x7dc0fd84a508fa 0x2b0453b88050a72 0x104c46688d511ca) (w 0x1d8c4d8863f1b32 0x2c5148a231412 0x5bc5178a0716fe 0x19ba067c52f019e)) (q (w 0x39e46a8ac11736 0x3cba0afc9691686 0x196467f81790ae6 0x23f447c88d10fca) (w 0x28a435b89c5181e 0x16dc5bf8a070c7e 0x6ee18a89691426 0x6ec3c285870a0d))) (q (q (w 0x260c3b183151362 0x27643418a1b02be 0x18fc51486b701ba 0x284c2db8b7f140e) (w 0x1a3c731415f8a5e 0x27e20ddc52f0d0a 0x27643418a1b185e 0x25a40af80dd1332)) (q (w 0x2dfc7588a2f0376 0x284c297800b140e 0x33c31f8a290d6e 0x1a0c81b415f9446) (w 0x14bc0af876101f6 0x31540b7415f819e 0x33c5098a231452 0x28a462a8a2e8377)))) (q (q (q (w 0x161c34442819426 0x3172168c1db0d62 0x25a4168898301ce 0x284c76789d903b6) (w 0x2dfc5118a290016 0x39e2978a130b6e 0x33c0af81bb0502 0xba44c140cf9446)) (q (w 0x2ba456c85651332 0x57e3b087851542 0x1c740ddc2ef1205 0x15ec4ec4281938a) (w 0x15fc4a8828105a3 0xba65098a2912d2 0x22645bd82492191 0x5241ed8999063e))) (q (q (w 0x27ec67f895109fe 0x15942bf89d9003a 0x284c51482e903b6 0x2c0af89bb138a) (w 0xd6c4fd415f8ec2 0x7dc0fc847b0aca 0x29dc40289b112a2 0x239c46387630afe)) (q (w 0x2c38e88fb1206 0x25a43b08a071446 0x1a0c4ec84ff0d0a 0xba65098a2902be) (w 0x141c5b58e271331 0x229c62e8983064e 0x25a45098a2911a2 0x27ac3c2857f12a2))))) (q (q (q (q (w 0x49c1e9815c85df 0xc9c1c383e307d6 0x21451d415d8f0a 0x5a45b5833d8112) (w 0x1fd440c806303a6 0x31740c288d511ae 0x9840ae89830602 0x11f423d825704b6)) (q (w 0x23f453b88050e36 0x254400882ef11d2 0x13fc35b82e90afe 0x1a14341896913b2) (w 0x288c514800b02be 0x1d845038a1313d6 0x5760bd82d080c7 0x27ec34a8cff18b1))) (q (q (w 0x57e0ed856513b2 0x25a4503815d1425 0x288c322895102be 0x2dac0058a290ec2) (w 0x15fc4f580631436 0x15fc4f5406393d6 0xc9c836415d819e 0x23ec4688c5d1306)) (q (w 0x1ae41408be711fa 0x281c01c896905a2 0x284c4f5800b147e 0x28a40678063145e) (w 0x5760ae89511446 0x33e0ae80cf0dd9 0x28bc4a880b11425 0x76c2c3858113d6)))) (q (q (q (w 0x286c59c89d90af6 0x3a044d8415d93f6 0x33fc3cc8b83207e 0x15ec2c3858105fa) (w 0x71434a89fb140e 0xe3c4f5415f8656 0x1db40af89d91b32 0x18a0afca290d6e)) (q (w 0x57c517878301ce 0x23440ae8685038a 0x209449588dd114e 0x28a453b832b124a) (w 0x288c067892d11d6 0x39e01c8a070016 0x15bc4ec8d9916d1 0x23445118a2901ce))) (q (q (w 0x2712073c0cf1256 0x284a0aeca29181e 0x33fa0afca2917ce 0x16bc4ec8daf0ade) (w 0x2094509806301ba 0x343c31f86b7124a 0x201423e847903f6 0x29dc0fb8761140e)) (q (w 0x33c49688eb1452 0x1d8c4d8800b1446 0x27620e2c58102f7 0x23440bd81c50ea6) (w 0x288c51480cf1256 0x15dc2c08ee282f7 0x161c7ed8950838b 0x28bc4f582fd00be))))))) (q (q (q (q (q (q (w 0x26c106405f9426 0x13e402f852f14f6 0x1c5c4ec81cd0396 0x714509815f20f6) (w 0x128c5d689b103f2 0x5e40be818307e2 0x28bc0ae8edb1246 0x1adc53b880502f6)) (q (w 0x28a400580e712d2 0x24ac3f888d11446 0x209449688eb11fe 0x33c49788c7124a) (w 0x33c6d0892a80bf 0x17c4c18a231452 0x281c68e866e81cf 0x24ac44d89eb0072))) (q (q (w 0x284c02f8983019e 0xe62bd80e712d2 0x2c01c815f13b1 0x1ae4067892d11fe) (w 0x2e5118a29145e 0x31744b440398aee 0x2814504800a81cf 0x260c067892b0072)) (q (w 0x15dc031400b80be 0x288c5148a051b32 0x260c067892b11a2 0x39a01cc00b00be) (w 0x2c01c89d903b6 0x24ac468805f1306 0x2e5148a23019e 0xe66c583f70b45)))) (q (q (q (w 0x264031c75f0015 0x3c9a073ca2f019f 0x5764f58769168a 0x27ec79385b91fad) (w 0x2c2bb89eb0ad6 0x283c2c0871313b2 0xcca0bdc7130016 0x377c4568743108a)) (q (w 0x22c21981a31756 0x31ea0e2c9fb1332 0x26c444b8b13167e 0xc6c1808dbf173a) (w 0x1d1447141cb8b72 0x26644fd81c50e82 0x9864d08772838b 0x5ec5148057213d))) (q (q (w 0xa062c085850ad6 0x2a1c28b87430479 0x271444b8ab3113e 0x10cc00881cb173a) (w 0x28a404c8a2f0b72 0x5e431e87b08397 0x260c18a8f2f1dc6 0x71450385b90396)) (q (w 0x25441408a1b01f6 0x15ac2c289fb1ad2 0x16044ec861912d2 0x5ec5148099145e) (w 0x1b446c3417b93d6 0x15dc0bd41118222 0x52418380ba82f7 0x284c5968a288397))))) (q (q (q (q (w 0x38bc4e38e2c8503 0x260c4d88769140e 0x2acc56e8e5315da 0xb4604c8a2f13d6) (w 0x1f14735823b04bd 0x13ec3f387eb14b2 0x188c01f809509aa 0x2f47ed84611a96)) (q (w 0x21e44608d710396 0x443f7881110ba 0x102204ac3070292 0xfc11d817d09b2) (w 0x307c59e8f8f0e3a 0x35c40e580bd1c4a 0x20643da88fd0982 0x21ec5828ab30fee))) (q (q (w 0x23146a588791102 0x4451484ff1dc6 0x284c0a489eb13b2 0xfe4a889c5060e) (w 0x3b8c766863d0221 0x2dfc0f189eb13b2 0x15c50d80fb140e 0x276400889991526)) (q (w 0x27141838a1313d6 0x26417e8a2f12a2 0x15940bd8969007e 0x3b8c16880948223) (w 0x28bc17e8111058a 0x25a44e2803f0132 0x284c4ec89510a92 0xfe2b289eb02f6)))) (q (q (q (w 0x16403382611305 0x2565598add0a7e 0x3ec3b2805700bd 0x3cbc53289008223) (w 0x1e3c689889d1436 0x281c5bf89bf0a72 0x27ac50989d90222 0xc6c2b2817b05fa)) (q (w 0x312c4d841e3807e 0x20444d8b131256 0xc0403380b90a7e 0x78c4c1423b8636) (w 0x4404a87ef0476 0x27ac4b489d912a2 0x5ec17e8a2f007e 0xd7c58d40958aca))) (q (q (w 0x1594771809483c7 0x8ee17e8364812b 0x260c0888b7f02f6 0x18f41f2425f8aca) (w 0x1e3c6898a1b08ce 0x2dfc12f832713b2 0x27ac0bd89830222 0xfe04a803f0aca)) (q (w 0x187a088c1e31361 0x266401f82950506 0xfe2b2817b012a 0x3b8c6458ab51a95) (w 0x28a450385b709fe 0x27ac01f80990ec2 0x284c4b489510aca 0x293201fc9d902f6)))))) (q (q (q (q (q (w 0xfa04ac00b1192 0x18c3cc403f8ae6 0x39b411388a480c7 0x27ec50d80fb140e) (w 0x78e04c8a2f13d6 0xda462788f31305 0x3ec4c9425f9306 0xbf419642619436)) (q (w 0x284c51484ff089e 0x35a44f589fb13b2 0x1e3c5a581e285d3 0x27640bd8a1305d2) (w 0x97a177c0af007e 0x78c02b8a2f05fa 0x27640bd8a130132 0x35a411d425f807e))) (q (q (w 0x97c005823b8ebe 0x2bc0bd82ef138a 0xea212fc57f007e 0x72c67680890116) (w 0x1d94382408986d2 0x6ec30842ef8d8e 0x27645098969138a 0x232464b87048377)) (q (w 0x28bc1808a290d8e 0x10cc4518a1a8667 0x1a542a7435b8852 0xccc1ad876519fe) (w 0x5ec12f89510ebe 0x276401f89fb12d2 0xb4137435b900e 0x1d9467f426f84fa)))) (q (q (q (w 0x36dc71e87a486cb 0x1f1c416826b06d2 0x8cc36886d30f86 0x286c33e8db284d7) (w 0x39940cb826b1686 0x20dc72f81d703a6 0x1c4c1ad88d5102e 0x6143af8a2f0666)) (q (w 0x4401f89fb02f6 0x97c4a8830113b2 0x5404441d392d2 0x17e47dd8887046a) (w 0x24c43f888c70f6a 0xda4520892b125e 0x4450989c50292 0x28bc4b48301052a))) (q (q (w 0xaa41ca89aa802b 0x22c1418a630176 0x95c00a878f0712 0x1fd440c883903ae) (w 0x233446a88d71496 0x28bc49981852052 0x74c0058a230132 0x440bd803f13f6)) (q (w 0x97c4a8830113b2 0xfc14a909f12d2 0x15c130401584be 0xbf444b832d167e) (w 0x284c4f58d691562 0x22651789fb13b2 0x714503876500f9 0x27644fd8a1b0ab2))))) (q (q (q (q (w 0x25444e28a130292 0x33c4b48a2f04be 0x5ec01f80151306 0x28a436381ba80fb) (w 0xfc044807d0156 0x544c1825f12a2 0x1f60bd80cf145e 0x27ec3af82ef145d)) (q (w 0x24400589d91452 0x2b44524089864e 0x27ac6b48ee304c2 0x286c31e89d913f6) (w 0x150c24484c68123 0xf2c1258a47005e 0x3ec41d98cd90e06 0x28bc57a80f90712))) (q (q (w 0x101404c878f214a 0x118c2308a2909e6 0x27ec2198011121a 0x24488582c50c7a) (w 0x286c0e28a13064e 0x97c03e89510112 0x25a44ec817b007e 0x3b42048c0151306)) (q (w 0x4bc1d980a98152 0x2f8c0cb8a8b1b82 0x7140488877150e 0xc9c0448a1b0c7a) (w 0x254400a898300fa 0x25a44ec803f04be 0x15ec789401582f6 0xfe19382df1d7e)))) (q (q (q (w 0xecc01f8f6b0151 0x1d94005403f864e 0x542bd80fa80fb 0x15ec78986128123) (w 0x5401f8dc115de 0xde44d8403f864e 0x2acc4318c2514d2 0x16dc6ef8cff1c36)) (q (w 0x286c4f58d6901f6 0x27ec0458a13064e 0x266417a81a30af6 0x286c31e8951007e) (w 0x161c00a817b12d2 0xfe00a856f002a 0x305a054c56f0029 0x2e3467f89511182))) (q (q (w 0x35a407d85b70b0e 0x33c517857b13d6 0x5ec50983150152 0x271450d863d002a) (w 0x285c3ca40a9807e 0x284c67f86950382 0x25444fd8999138a 0x4be2bd801481f3)) (q (w 0x2a40bd809101f1 0x15bc00a8587007e 0x1d9407c403f802a 0x2460bd80150b0e) (w 0x24402f80ab02dd 0xfc2c3817b01f2 0x18c4bc4091802a 0x1a0c0bd80910eb6))))))))) (q (q (q (q (q (q (q (q (w 0x363a048c015007e 0x3c4c6f786730dd6 0x19402e8a3502c2 0x23fc5ff8ff900b2) (w 0x1dbc495892d1136 0x28a436389eb05fa 0xc9c54a8a2f0af6 0x15bc4fd809107ae)) (q (w 0xfc341858712a2 0xfe00a817b12d2 0x28ba048c0b1140d 0xfc4c18301012a) (w 0x2c3af8a2912d2 0x3c8c589409592a2 0x266459f8a070636 0x2eec14188970ed2))) (q (q (w 0x27ac6b489070592 0x25404c857b145e 0x5ec50989510602 0xfc4c18185002a) (w 0x542c389fb12d2 0xb9a04ac0150ade 0x2c3af8095007e 0x27ec67f80388153)) (q (w 0x229c4128a070ae6 0x24ac4928769040a 0x405c3a28289050e 0x27ac17e8b21171e) (w 0x2645178369025e 0x2544e282fb0152 0x115c0bd8a130cc2 0xfc4c18185002a)))) (q (q (q (w 0x3a1c698403992d2 0x2cfc53288150fee 0x10346388437150e 0x2274450889b082a) (w 0x33fc1448b41112e 0x19c68e87b113f6 0x25442b78301120e 0x281c31e81850b0e)) (q (w 0x284c07d85b716fe 0x540738a1b13d6 0xfc4c1803902f6 0x5600a857b12d2) (w 0x2f201cc9d512f1 0xb7201fc0ed01e2 0x28ba04acf93013a 0x2ec204ec4010ee6))) (q (q (w 0x2e8c5828a510ebe 0x1d3c48a88311aa6 0x2a64e289b1145a 0xe6437881f90481) (w 0x1ed457e825d1c76 0x18405440ab923e 0x1d3c48a88310556 0x26c44e28353145a)) (q (w 0x159c4d689508153 0x380c2d686950ac6 0x218c02c88c71f9e 0x3f3448a891d080a) (w 0x28a43a68ea90c7e 0x27ac4d889c506a6 0x28b48358bbb0152 0x1d7c51187631306))))) (q (q (q (q (w 0x2ac26790da8153 0xd4417283111a4e 0xb0415f89990f42 0x3a6c14582910526) (w 0x5e44e280590a6a 0x23fc35b863f17fa 0x103448f87b51236 0x2c627c8d9a8157)) (q (w 0x190c076c2910f6d 0x5062fb8140825f 0x2acc29d80ab1165 0x16bc28e8915156e) (w 0x281c0548a130e96 0x28a43b189b10ec2 0x3c1c04d40ab945a 0x341c38c83f1041a))) (q (q (w 0x19944328d4914ee 0x1adc50d854d1252 0x23fc511863f1452 0x348c20b409b94d6) (w 0x439c6c881618876 0x158c4fd8cff10aa 0x2cfc463809b0cc2 0x244c48e884d11ce)) (q (w 0x1d2c05889151236 0x28a450384571426 0x2ec451189eb145a 0x28b4055875f16ba) (w 0x124204dc761138a 0x13943df40ab8b5e 0x26b414085b50bee 0x284c5f282630292)))) (q (q (q (w 0x5be4e28a2913b2 0x5e40b78f2b12a1 0x1adc77084110c22 0x1d7c5038a231762) (w 0x23fc48a8b050ec2 0x1d2c48e88c71236 0x26c4ec8a290152 0x2ac7bf40a9945a)) (q (w 0x26c05489eb1dc6 0x28ba04dca2d1426 0x20ea054c09b09ba 0x2b747728a13197e) (w 0x2714516874b122a 0x26e04d80a9145e 0x2a63a58aad0e3d 0x180204ec3510139))) (q (q (w 0x288c5d88edb0c7e 0x2c145178a290d8e 0x171c1b78cc68157 0x1dbc3b886410b92) (w 0x42a20b7cbfd0cbe 0x1f0c49e886b0c36 0x1b1c5ad417b8b8e 0xdc42e487788347)) (q (w 0x61c0d180aa8377 0x14bc5828a2d02de 0x1b1c56e898308ae 0x24545098a2f1452) (w 0x18fc86a40ab9fe6 0x1f2c12d80a882df 0x364474384cd0c36 0xc340be841717ae)))))) (q (q (q (q (q (w 0x1f0c0bd805910d6 0x171c10a85470f7e 0x31143b885ad0b92 0x195c202857d12a2) (w 0x1b1c29783bf1faa 0x38820bdc9fb08ae 0x3a1443780851ba2 0x8547d687bf061a)) (q (w 0x154c08d80d88347 0x16404283610fa2 0x151c3fc8df7004e 0x32ac202886910da) (w 0x15f44a881a30cbe 0x1dc42d685c90b8e 0x190c31e8641188a 0x27ec0bd87410e86))) (q (q (w 0x115c05582950ac6 0x23fc582891f145a 0x1fd44898b3f1236 0x2b7465f852f123a) (w 0x284c04d8ff3122a 0x2ae5178a290d8e 0x2b7465f816f140d 0x28a43638ff3122a)) (q (w 0x195a06cca13145e 0x245458280d918be 0x1b1c7f98a2d0156 0x3a1206cca2f1452) (w 0x2a9405e8083028a 0x1644b48999039a 0xb041728323061e 0x46e0bc83791662)))) (q (q (q (w 0x118c33084d70879 0x21bc18681cd101a 0x26c46a38d791992 0x101c2b389510236) (w 0x3f5432b8bd9041e 0x13fc51786c7077e 0x5bc2a482371452 0x1fd443e8b0501b2)) (q (w 0x2b7465f8a07123a 0x57c5098be5122a 0x23fc51680ab13b2 0x1b1c04d8ff31236) (w 0x2cb206cca2f1452 0x444c01984cd0296 0x37dc40181850dfe 0x1efc3d48cc911da))) (q (q (w 0x18fc62286cf0b8e 0x1b1c5f282370c7a 0x3a3c5ec893c8067 0x260c0dd80331faa) (w 0x276427f815f01b2 0x28b41df8a130156 0x2b745828a2f0d8e 0x246c47f89151062)) (q (w 0x26c7f9891d118e 0xbf45bc40339452 0x3fcc48a8add0066 0xce5148a2f0d8e) (w 0x3aac15d830f1331 0x26c47ef83468157 0x41a427c8b311332 0x5944b4893d0646))))) (q (q (q (q (w 0x218c2908d3b1d0a 0x296442883770156 0x284c3df87c30f8e 0x23fc424876d077e) (w 0xe1c32c81791236 0x195c4f5840d1306 0x2ae3a58915160a 0x2ac0c1907912d1)) (q (w 0x2454582865902f2 0xe1c5148a2d0e96 0x2ae01989830136 0x423206cc1791401) (w 0x21ac16784170392 0x3a143e1828f0106 0xc944b489510306 0x292c06c82e50646))) (q (q (w 0x2664297874b1226 0x3660bc83872016 0x25442b18bab13f5 0x101c1f789d91e02) (w 0x402c4cc80d907e6 0x284c4c183870156 0x244c59f80330136 0x2c1432c81790cae)) (q (w 0x28a4516874b122a 0x3662b189fa8157 0x276405e861d1b22 0x215406c411b89fe) (w 0x46a0a5ce03140e 0x1fd44898b3f060a 0x16478f874b123a 0x14bc20b83ef0296)))) (q (q (q (w 0x10143a58913167e 0x13fc4ec87c310d6 0x52e18280bc8237 0x27ac5288d3b1c7d) (w 0x13fc3de80170236 0x61c49e87bf0f86 0x284c055818502fe 0x23fc019809b077e)) (q (w 0x2c1432b86591236 0x28b4514874b122a 0xa3c04182ce8157 0x260c3d2900d1332) (w 0x3a3c0be830d0392 0x1f3c01a882d04ce 0x133408a823719a2 0x352487386270152))) (q (q (w 0x127c256840b094e 0xefc50980ab004a 0x292c48d88ff0136 0x195c48e88c71226) (w 0x2454582865902f2 0x2ae5148a2d0e96 0x1dc25a8b6f13d5 0x260c1c383250586)) (q (w 0x20b41338e8f02fa 0x13344a880351472 0x189c31081450276 0x24744638ab3077e) (w 0x2454582865902f2 0x1c5c05482370042 0x863a5891b11fe 0x8408dc5b51efd))))))) (q (q (q (q (q (q (w 0x34ba010ca2d1452 0x58420b813b10ca 0x33fc42a8d910c46 0x2cfc48d8a1313f6) (w 0x1d2c48e88c71226 0x3dfc2b185950046 0x52a09dc9d913d6 0x15c44a8414b828a)) (q (w 0x1eec00b814b02bf 0x1ddc6c087a113f6 0x5fc09d840d1aee 0x24545598a13030a) (w 0x28b43a5891d0fea 0xc9415d401793b2 0xc8c187890a8277 0x52e21484490576))) (q (q (w 0x2dc34980810cf1 0x52c15d82e50646 0x27ac032853b1ad2 0x17c43fa891b14d6) (w 0x4ec4a881450c46 0xcc48a8ab3070e 0x24744638a130136 0x1f620a5ca2d0e96)) (q (w 0x514311814b0ac6 0x260c1c3813b12a2 0x13e44ec811b002e 0x2ac01084f309fe) (w 0x196432b8179080a 0x2c14019809b1426 0x1d2c48e88c7122a 0x188200bca2d1452)))) (q (q (q (w 0x45a010c4f90bea 0xbdc4b440ab8d02 0xc0c51641179332 0x5208dc01512d2) (w 0xd64571413b996e 0x20a486b8982828b 0x15fc2bd8951003a 0x1a2c0bb80fb1f02)) (q (w 0x1f600a831f00fa 0x260c0bc82830209 0x7417890d703e6 0x28bc345857f12a2) (w 0x32dc4e282770132 0xcd40d54105802a 0x165465b89c5020a 0x26451789990b5a))) (q (q (w 0x15944fd8a131f02 0x15ec03e85d3002a 0x19c1758110820b 0x1da45dd89eb12a2) (w 0x4464c18099145e 0x161c2b98ee31699 0x260c4d881110b0a 0x27ac07d80df0ed2)) (q (w 0x16b404c8a2f020a 0x5405f807d1332 0x27ac1138a2e80fb 0x37e3408ec6817f) (w 0x406a082cadd1665 0xcc413d857f0af6 0xc406b41118d16 0x5e408889c48297))))) (q (q (q (q (w 0x280c4cc8a89148a 0x14bc5b580151052 0x15fc4a885771426 0x5be4188add134e) (w 0xa400a417b81f6 0x38bc4f5402982f6 0xa456e835f140e 0x5947a9402982de)) (q (w 0x3d620b7c59d1a6e 0x5bc75c417b9b56 0x1dcc7948849050a 0x5b20b7cadd06be) (w 0x4647ac8b2f0296 0x14cc030886301ae 0x1dcc7948849050a 0x16e456e8eeb06be))) (q (q (w 0x1f8441089090472 0x370c3d487c70ffa 0x12c442482850902 0xd7c3b980f31e52) (w 0x20c41af82af15ba 0x2b7479489330d36 0x37dc858414b850a 0x218c0a5805b02db)) (q (w 0x1dcc0798f290962 0xa141af82af15ba 0x12043d4405b9062 0x1dcc79484b10fc2) (w 0x28b20a5cadd06be 0x1140a5806d060a 0x31f4014805b0a66 0xabc56e877301e6)))) (q (q (q (w 0x116418828506be 0x16e13d87930631 0x1cf46718eb50e41 0x5645b0850d09c6) (w 0x3242c1801e8297 0x16fc0b787c2803f 0x85c1af87730962 0x173c0228add1e52)) (q (w 0x186441882ab0a66 0x12c43288863042e 0x2b741af87731e52 0x5ea0b7c285008a) (w 0x13406b80310232 0x21241428bb70472 0x1f1c41087a90ffa 0x85c1af87730962))) (q (q (w 0x1360228add1e52 0x3d6459781650b3a 0xd7c3b980451092 0x16c4a840d795ba) (w 0xc148358919072a 0x3a45d38a130692 0xa1414a87731a8e 0x21244188add06be)) (q (w 0x4145148029145a 0x65c5688f0e81d3 0x22c0bc801d03da 0x294a08cc47312a2) (w 0x286c31e821d17b2 0x1a343408a0713b2 0x26620bdcb050156 0x4660f983170232)))))) (q (q (q (q (q (w 0x18cc13d8179003a 0x27ac0bd8575072a 0x18cc4a88db700ce 0x3d4c1ca81650416) (w 0x28b402288490692 0x3a40828a290052 0x20c41af82850556 0x19c2ba89ea8347)) (q (w 0x9ec3468f3d12a2 0x7408c89ea8357 0x6ac13d80af00ce 0x61c0bd8179145a) (w 0xd7c15581a30082 0x28a4074817f1062 0xa140148045020a 0x65c52789988233))) (q (q (w 0x52c0f583951f62 0x4644a8832f0c66 0x3a40c3817f02f6 0x68c020879304f6) (w 0x28a441882850556 0x5e40148a2d020a 0x5ea020c35f008a 0x5941058a0701a6)) (q (w 0x52c7ac8b2f0156 0x254402d8fb1072a 0x10417283051232 0x212414282950f26) (w 0x3a40148a2d008a 0x1060828a2904f6 0x134000816520cd 0x19443fe886301ae)))) (q (q (q (w 0x1dcc10b84b10f52 0xa145098aab1e52 0x1144248add06be 0x41ac0b7404581d2) (w 0xa5407480450082 0x2f7a020c029145a 0x30dc4b44045a0fa 0x20c40148a2d0082)) (q (w 0x10612a883c8053 0x36ec85d8f171899 0x292c59f8f0f1756 0x136219808b05d6) (w 0x2d425b807d0a8d 0x13fc22e8463080a 0x16e02c8a131452 0x9ec051804107c5))) (q (q (w 0xaa41a8805b0f1e 0x1344178877055a 0x284c22b84330b16 0xbac00a83310506) (w 0x1062a48a1b12a2 0x254417580fb03a9 0x1044ec407d9332 0x1f4297857b16d6)) (q (w 0x100460340419332 0x293203eca13140e 0x1d7c51782ab06be 0x54088800b00b6) (w 0x10cc4a882eb0506 0x13ec8708c6280b7 0x28e44168a5904d2 0xf241ce839f006a))))) (q (q (q (q (w 0x2ea42fc82a7211e 0x27140a490e9175e 0x540e3817900b6 0x25441758a13052a) (w 0xdf202dc4331332 0x1044e28149174a 0x20bc3f6887700b6 0x276402688bf10b6)) (q (w 0x15942bd83df16d6 0x25444cc8a130a5e 0x24ac04e40419436 0x322c31e889b0eae) (w 0x1b6c04c80571436 0x284c5038b7f0b6e 0x544c1832b13d6 0x276400a8951006e))) (q (q (w 0x15c11d805e806f 0x15c0f1404d81f6 0x281c2db8c071452 0x2bc2b989fb009a) (w 0x260c4ec8a13006e 0x28bc17e8b8e806f 0x2714479892b019e 0x16dc7718fca80b7)) (q (w 0x27ac5098573009a 0xdc461889b1306 0x1b744f5404d80b6 0x27ac40080991452) (w 0x281c5bf86e680bf 0xbf457689b10ed2 0x1342c5805f145e 0xdc19588c115ba)))) (q (q (q (w 0x544e2805b1306 0x1ea01bc9eb1426 0x22ac5da81f302e2 0xcc43c7827b0d16) (w 0x1342688a28809b 0x28bc4ec8a13002a 0x7401b89eb05fa 0x32dc174404d819e)) (q (w 0x1342b98015006e 0x27ac07d8090806f 0xd9481f404d93f6 0x24ac453804d018e) (w 0x28a400586c70ede 0x25446b489fb1426 0x540ed82fd145e 0xdc2c3856f0276))) (q (q (w 0x15c3cc90fe809b 0x305c16888c080af 0x3ec07c8cff0072 0x2714102898300ae) (w 0x35a44a882fd009a 0x1a3c2b7858703b6 0x284c00a89eb006e 0x284c0288a22806f)) (q (w 0x54195852f16d6 0x1d9401b857b13b2 0x286c5178559140e 0x15fc4a889c50292) (w 0x14bc5b5857b13b2 0xe606780371426 0x33fc7368c490501 0x2c3b28a13140e)))))))) (q (q (q (w 0xe44c180411052 0x284c00a89c50292 0x25442978b6b0aca 0xdc2bd89d90afe) (w 0xbbc5b540399436 0x15ec4ec8a290a5e 0xdc005875f145e 0x28c129883c8083)) (q (w 0x1043c7827b1156 0x7400a80390662 0xe601b857b0afe 0xdc2bd85650111) (w 0x1d9403e404d8072 0xbac1678843118e 0x22c02689830506 0x2dec0f88999032e))) (q (w 0x744a8852f16d6 0x28a42bd89d90afe 0x5419886851c9a 0xe401b813b0016) (w 0x9b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,224854557343762),(4,981886984288174235),(5,16712073450),(7,959373385405841557),(10,2039976),(11,1117024664016486498),(15,68008866511834724789567636),(16,12987016787981905911887),(19,224855228514332),(20,229256563482677),(25,138555110064352),(26,222656339492894),(27,16711942356),(28,16711991520),(31,10330451431642890444808),(32,16712073440),(34,4464472393944639283225),(38,136904231624880),(39,126033542186047456325828627),(41,116558635663509),(42,905329640121639065),(49,1157562009539838144),(52,12544222866021097578525),(55,9335119981415266427049),(56,927847638929727662),(57,13355929156956256428111),(63,596757225156414555084433989785),(68,75264155675696697636823221),(70,31243054231885711940260636898297901523169381171228),(71,12617982821817884532767),(74,8523323608043005337753),(75,38552297644279794076473799429449891976),(76,16980582641),(77,136355549806784),(79,61662338072320388378099860),(82,968380584794800279),(84,544997684567212080),(86,126037305911849630906859588),(88,544997684500242511),(95,1878139597306421272),(96,32342123319908009335046172),(99,136904701305001),(101,767590531287221683572158758999),(106,933444572574871298600235360332),(108,14295834710),(109,873787398823321755),(110,3984938126017167007817),(111,77380144857966264375058601),(113,11437846049267728703526),(115,2039932),(118,1860040527677186083),(119,13909408017268712341533),(123,1071984270166646959),(125,136904634491092),(126,58337681374402168229200029),(128,1008911882332151963),(129,130303403532450),(132,52174369245524134358627785199549923346),(135,29231214808626033813761762493379106538569716686866),(137,11437233557518980227103),(139,100066833408057),(141,11274756149),(144,28714792440736857998065692),(145,195728774242340),(148,9445737374571684036767),(149,77380144857966264375173321),(151,227054654545955),(157,16712081601),(159,1783477685348655150),(160,12986944727088863125535),(162,4612231004564197171256),(166,14315105781949426548764),(167,1117025214511505577),(173,864779649745617045),(174,7822261729110228918345),(175,14430052376),(176,252565158334463871949644275778),(177,3763424048353619796005),(182,114852564995306347093524498),(185,102266259726501),(186,4464593996081776746537),(187,132506654793897),(192,118788325313792732328960025),(197,1121523865665151157),(202,102812726566997),(204,1612349146650714147),(214,1139511872942481556),(216,8744797139563191902377),(218,959367338091905177),(220,64987179291726390381420702),(223,208919759659100),(229,84628386334130859327799304),(231,13909097259547165507620),(232,96717644530287048156061721),(242,1029997245882990746734183211032),(250,3615953696699328118806),(254,60153611234756722313895573175625154594),(262,1459212463790161989),(264,11363446580124630523949),(265,881510025652614532573623066660),(269,15680214383551335211049),(270,1878057675569782834),(271,1878059873988960291),(274,633898146676441610717519790248),(275,1878069770197835800),(278,36573622015055278700421173),(279,37480242601799905119141916),(280,4464404832252842139670),(284,6369414459848786694579663816376346),(286,1612345298024710191),(287,11437481256048577101871),(289,72846082585455016682127541),(290,959370087005331609),(291,633897842784581568847011946656),(294,11584848046354197815322),(295,127558852403371),(300,1044962119492493481),(310,544994384891535410),(311,4827797864399374831678445520765096),(312,14021128846213328314451),(314,4464553468634677567541),(319,8671014676764122529950),(335,869297544567824553),(338,102761830983068567139164197),(344,762596756419404507145402875924),(347,563016481055899684),(361,5132046388157991830479959915593896),(363,16711950422),(368,1044962119492493478),(369,633901773564603450789400608949),(374,72846082666534654589804701),(380,100065759666233),(382,138553499222109),(400,633898146454499650953439420466),(411,614076294640320205283031974036),(414,26297014565956549695709207),(415,959378883769442473),(416,1540281106178498585),(435,132507192090782),(441,22971952030670855738851356),(446,7083986621300971331609),(447,9335137992515241025689),(456,1044962120096473257),(457,846815672224806747541147992122),(459,29319845736439719253172249),(467,12986944728738532925465),(475,119861130461267),(476,1080992567658086521),(477,3468402264857574424644),(488,106663500767381),(489,9334921801040624099485),(490,963886879764799528),(494,77379554490089513994952863),(506,14757800630218742456355),(508,123159329726664),(509,128451984265228652957433923),(511,15384967409075583623204),(519,13135613073079688339529),(524,4612231001816760426552),(529,207274049880132),(530,873797844385079445),(531,105565599539261),(536,13208364209366475857993),(553,37783396357874051482624025),(556,633901773564549390001686151337),(566,70126220865768382243831944),(569,15101239382),(575,66527702081572),(576,208915598319661),(578,8781650092016235233475),(587,8264970106869923430552),(588,9335115474518916210869),(592,1085496718383702214),(601,8892389116999288594608),(607,9445818464106941358256),(610,563009333156814868),(612,109411845445267746617696335),(614,1657386792527847503),(621,7139687984254186013068631975624729),(622,16107151469),(624,9445818463006825767088),(625,9445818463007429746864),(627,122609439637699),(629,1878047777616207907),(634,1585320401255915597),(658,1531274456545517588),(662,208915598368813),(667,762600988545306953025147281458),(672,9445818463005819003055),(677,93694961127440391994794022),(683,106115154436265),(685,1044962119492493475),(711,42540326499454122751438858546780045464),(719,9335137998564702724284),(720,56826302738917058457256009),(742,963875334557728919),(743,29017651170518961221894172),(744,126034501655466357584994332),(752,123709890928812),(754,8302025742198999892116),(755,139103322218668),(758,139103053717676),(773,123710025162926),(777,64079857656638373778096279),(778,242661940399196172998576349234),(789,93090424430653484034334749),(792,633893008114343298656281952408),(793,8892344059559786389657),(796,75264524615074074403963049),(803,11363577185613537116185),(804,10920972421984172711944),(805,4464553463684929085493),(807,15385075500416389234738),(827,126035128889809657284673589),(828,614088083216772623535688581270),(846,1884259),(847,1603350193733214249),(852,563016479579480093),(854,1630363545428901930),(855,1044962119425368233),(865,1711436585058869325),(871,1711436585461260333),(881,131957100691567),(882,61662338058802992224895112),(884,138554371817629),(900,70126220762173494240018597),(902,1121525515335098537),(903,7221379717263090432829185858117660),(906,7261984150551355839013738349502537),(915,77380144848943669944098985),(916,12544200348022960529433),(917,77380144655275690619691168),(919,1040449723704877209),(921,1008927826593300680),(923,633898146602663654818626011310),(931,1603340298128564265),(939,56826302738912110654931017),(940,72846488539946320928448670),(954,64987621986560912378994857),(957,113812339941562),(960,563016479982395465),(968,132506654990537),(973,563016477834649641),(974,213859441066002),(975,3984938119419493122068),(976,216058464321554),(977,8523323609692205654185),(978,218257487577106),(979,220456510832658),(980,220457182003228),(981,6652907677583645515864133500911624),(982,544986138151632969),(984,3615976216347537866788),(985,187475121897532),(986,3547457),(987,227055728476210),(991,213310356422684),(992,167680623869980),(993,217708402933788),(995,222656205258780),(997,213860246470686),(998,2878034374362090684444),(999,217708537167902),(1001,130869835760325128897200163),(1002,72844901930781155104465056),(1003,129660910084843282132140099),(1006,129206844031034),(1007,3252501),(1009,3350805),(1012,3252503),(1018,3514649),(1021,4464364296557258154004),(1023,1085482422651699358),(1027,3514711),(1028,13577312603837364035625),(1031,3252519),(1033,138552692973661),(1034,3481897),(1037,3186987),(1038,596759038729728511354462388382),(1039,8855301913036674564132),(1041,8855491124151589601401),(1042,3383643),(1044,75264524561021531415027737),(1048,3416373),(1049,1711436583984865309),(1050,77380144848953015792959657),(1053,737338),(1055,3449143),(1056,8892393616748611903657),(1058,3547447),(1059,72846562344937562891100349),(1060,3416379),(1061,103370168168561747327410263),(1062,3416411),(1065,3187007),(1066,1540284404982276166),(1067,1121528813870031017),(1068,36574175498446683272290329),(1071,7010586999661312336025),(1072,4464548950739855573017),(1073,229254751731762),(1075,1878054926186668085),(1077,3252549),(1079,3187015),(1081,179775386009630),(1082,13135135721761327120452),(1086,3481929),(1087,3514697),(1089,3187019),(1090,1603340847884378153),(1093,1711436585461309485),(1098,1387144423317872681),(1111,37782916823597878075867209),(1112,131405465510039),(1113,2072682),(1114,7527140877419041595548),(1115,11363460092572981239833),(1116,93096623032126379175354388),(1117,14020390286112150356027),(1118,455617247277708161600534552596),(1123,3514721),(1125,1058472920455176358),(1127,4464598508477295796265),(1129,126951526295940548000292908),(1132,4888650045273936100141338100850856),(1135,206724830511284),(1138,3383659),(1139,3416427),(1142,3187055),(1151,3481969),(1154,29621892683360896285057049),(1157,1612415122651021382),(1160,195720318378052),(1163,1540282755446284355),(1164,100067638714425),(1168,1603407919570575428),(1169,195728774242372),(1171,3894673291858337252261433631498278),(1177,15704498285),(1190,9150269673678358126647),(1197,7379454280955094016037),(1201,11437373174605591011353),(1215,837768498012176421),(1223,623986465153501347355651407996),(1229,69822882502625414641688712),(1233,102814538612760),(1244,1531994),(1253,8892402623947866644649),(1254,1603340848153141321),(1261,869298094457921573),(1270,4706088541220902511881684694409369),(1274,67706967197416231460323387),(1276,2072634),(1278,54500619694765224065958981640206401561),(1279,36572699497683416791547923),(1281,1085460422754476057),(1286,213312839983132),(1287,1925244),(1298,837768498012119080),(1305,544989436484976690),(1308,215509513912350),(1309,2877989338365145890834),(1312,1711436585125814325),(1314,37782510923156367031590937),(1316,15101239320),(1317,3383607),(1318,1925178),(1320,3136257270044453732370),(1321,2804202360970796040210),(1322,25692477869176789232009237),(1323,13208377722364716572713),(1324,216059135492124),(1325,29622077164319030204915767),(1328,93695551328666912121307177),(1329,93694961032856553415655449),(1330,3481957),(1331,3984978655114875707442),(1332,102765631471777038054629427),(1333,3481959),(1334,1085494516138827945),(1335,3088741),(1337,33249260510084283572494386),(1339,1630365194897940522),(1343,102266796671027),(1344,112163139592373),(1345,195720318345252),(1346,1603335349118509092),(1347,3383655),(1350,20737630264),(1351,1540287703517159503),(1352,1040449724912951465),(1355,108211478892380371997573199),(1357,4464440851153048338457),(1358,544992184458739750),(1359,544996034964029478),(1362,4464440851152175808532),(1363,3088713),(1364,195719982514212),(1365,1711436584387829820),(1366,3088753),(1367,23958855736),(1368,12544794894100998979709),(1369,3416405),(1371,544986138151632964),(1374,481938492147515469),(1375,1607831801718931476),(1376,3514709),(1377,824258248953872534),(1378,139101912703165),(1379,27918278712),(1380,4464526444837890195512),(1381,4464494916890578583572),(1382,77380144655278988214927513),(1383,77380144655277889508679840),(1385,33852800929542432855785502),(1386,869299193969549462),(1387,33249260510082084213694514),(1389,1040432681274646678),(1390,3416445),(1392,6247190154822971281194417232568344),(1393,563016480049299512),(1394,4464593996081776754743),(1397,959378882964062357),(1398,1711436584052072507),(1400,12544177830023884349465),(1401,968378385771700377),(1403,932357836096700611),(1404,1603350194404778020),(1405,25569468472),(1406,3449209),(1407,116556621914203),(1408,1878069771338784859),(1409,139104396091548),(1410,3416421),(1412,36573585135081779057991705),(1413,113262516822174),(1414,1040432131384615062),(1417,869297544769233046),(1418,196819494158374),(1419,1612349146651091017),(1422,77380587593332631518388400),(1423,1013428126947328150),(1426,871577495398877371008102924374),(1429,12765583798754507153434),(1430,12987016787982039982112),(1432,869297544769216676),(1434,1711436585461358651),(1435,13208364209366475923529),(1437,4058770141606545268804),(1439,3383639),(1444,4464526443737237594137),(1447,1085495069049020623),(1448,1085496718316200105),(1449,3407993),(1450,3121273),(1451,544982289659494420),(1452,12214296627),(1455,76473450290568017609162921),(1456,72846082535912671599263897),(1458,1139516820946329748),(1459,9445602263833278406807),(1461,16710811732),(1462,84627500849882925092773908),(1463,216059739791394),(1464,4612231013362437939256),(1465,968387181864665239),(1467,869299193969451174),(1468,208924121595996),(1469,70126220762173494508462216),(1470,70126220802705891154796680),(1471,14631469139),(1472,32342123319906909152313362),(1476,9335137999663073337517),(1480,1697907642758479892),(1482,12618036868861838114889),(1484,1603340847549161545),(1487,207266331328604),(1488,206716306628633),(1489,11363739320698083385380),(1492,11806208971939237896224),(1496,195729177788484),(1497,1022646675111050293410137563159),(1498,1153058409979224233),(1499,208915598762044),(1500,873798943896756375),(1501,12483723315),(1503,195720251088973),(1505,3136320333084090449948),(1508,120960574455877),(1510,8818593132952688189590),(1511,131407344877727),(1514,1711436585058926652),(1515,213860850753570),(1516,1603350193397932105),(1517,959370086870974617),(1519,206716306530329),(1520,77378373745326066475860128),(1522,13577312604388260913200),(1523,13577312605488510935113),(1525,8855491066420986871864),(1529,4464382312605236363284),(1530,195720318378020),(1531,1044962120432017571),(1532,1071983718196240547),(1533,4464593998832300646453),(1534,66527702040612),(1535,1531274456680013844),(1537,544989436686442532),(1540,1531274456680013892),(1541,11364045560524539576356),(1542,1531277205727518793),(1543,13577312605488510672937),(1544,12617996332616565317657),(1545,195728975347748),(1547,12986944728738600329241),(1548,1071983718196240559),(1553,4464548966684787482649),(1555,66527702114372),(1556,1612349146650828835),(1557,4464526443738177142804),(1561,13208364209366475661353),(1564,1085498367583789254),(1566,563016481123303480),(1567,208919893876844),(1570,68727597834332),(1571,563016481458847800),(1576,12617996334815924117529),(1577,9298240005711365873700),(1579,12986944727638283100185),(1580,33249260510085932840009801),(1581,12618036865013211799574),(1582,1603343596931948585),(1584,614085967448978315447620894901),(1587,58337681405927365620785305),(1588,1531274456545697812),(1589,13135162770849029660757),(1590,1657393389933281360),(1592,1891580569482674205),(1595,13577312604387119996969),(1599,23576045938027306682605586),(1600,1540340484101824594),(1601,3615985224646304251954),(1602,106115154305177),(1603,15705358435),(1607,11437274092115052650534),(1609,633898146676441619514552549552),(1610,8633941019887496151101),(1615,12617996332616565530703),(1619,14020606465495427686492),(1620,1040435979876753577),(1622,167680758104094),(1623,1612350795918270511),(1624,72846562326919315621159088),(1625,5192893616968946841758949233229992),(1626,1058459725174702275),(1628,123156108107928),(1631,1711436585126076507),(1632,13577312606038266601520),(1633,1135017065582338117),(1634,11437233557518980358191),(1636,22971951976621062603735068),(1637,1585320401457225760),(1638,113812272791734),(1639,1540282755714834502),(1641,846777347407716521),(1643,1711436584387518493),(1644,132507057873052),(1645,963886874597425235),(1646,563016481123041336),(1647,255045270243748639153852997687),(1648,102767992727026588422127636),(1650,77378373745326615895974041),(1652,41210956487186993291531205094705529025),(1655,89464975092337560468619289),(1657,819747501359702073),(1658,12617996332615760011289),(1659,959372835851509917),(1662,11437260581316170539046),(1663,123159933796447),(1664,1540282755714834454),(1666,1531274456545771597),(1669,22971951954095916701679640),(1671,27505866598602031528951835),(1674,14462751792134214746151),(1675,104575662488404121520398365),(1679,8633941001195530043449),(1680,27506124907062259125338139),(1685,1711436583582261277),(1686,12986944728738533318729),(1688,3992318001811002084079546990054010034137038866),(1690,1878059874593038386),(1691,218259165700130),(1693,213860716535842),(1694,1531273906789957709),(1697,1040453574143320214),(1699,1711436584387567645),(1700,1657386792662081613),(1704,195719647174733),(1705,11363577187812761837597),(1706,96717644530287048760139807),(1707,1540282755446382614),(1708,1603340846676647972),(1709,886454532439454422123831173156),(1710,107603696140611235883851812),(1711,8523364145387386757278),(1712,124835942883499305475727394),(1715,16913350765),(1716,14363033683),(1717,102266125508775),(1719,12101446958458664722457),(1721,128654940856372),(1723,12544222867120810532893),(1726,1540292101295194191),(1730,1878059875398467634),(1737,12618036865013413126166),(1738,6166585413865649138679527527186440),(1739,120960574849045),(1740,1603343596932210761),(1743,107597534220988089853354004),(1750,77380144857966262831554733),(1751,12765570287955625025562),(1753,1085496718383702182),(1758,11437233557518980341782),(1761,229253677752355),(1762,486442641329258546),(1763,869295345141883030),(1766,4464621033075992297528),(1770,215427259018350419494434127897),(1771,139101912670389),(1772,31133049908326391303356434),(1775,31133455808773400576704534),(1776,959370087072440473),(1778,195720250826797),(1780,1067456478129332397),(1781,209463542431794),(1783,3136257265096450080786),(1784,13577312605488510672943),(1786,13135613063733839470612),(1787,26106159122),(1788,6896781869252390906636369075257364),(1789,1085496718316462281),(1791,15385147558010427162674),(1792,4464553468634811793458),(1794,68727597793340),(1795,132506654728361),(1796,1612349146651091011),(1797,88255385108873683681992741),(1798,14021056788617881100317),(1799,1531274456948449300),(1800,4464494904794943995929),(1801,900822185760301114),(1803,126035128795221419316699191),(1804,544994384287301682),(1806,68727597662268),(1807,33070154573203964195338958588485237834499903291426),(1808,4464503924089967542294),(1809,14021128846211247677481),(1811,12618009845614806229017),(1814,1531292598890307604),(1815,1711436583985127484),(1816,7140240110045289810226628444880928),(1817,831994842449487004186045874184),(1819,1878054926387961875),(1825,1076486766054400162),(1827,968380035307593881),(1828,1080969476504428716),(1829,4868350291209779315008970356457608),(1830,1139547610493231288),(1832,1540284404982276118),(1834,99135717566478937183559705),(1835,213307940339721),(1839,195717969240100),(1843,1711436583984922653),(1846,12618036870511374032969),(1847,3136315827835799674905),(1848,1085498367583641769),(1850,117658147291287),(1851,633898146602654643219580125360),(1852,6815701749346197538292087801585689),(1853,7951516687150691082033133873602585),(1854,84628017358724685541613588),(1855,1387139475112747028),(1856,1040437629345521833),(1858,2804202359321729925138),(1863,544994935116832809),(1865,1139515721300426910),(1867,1080969476370210990),(1868,66527030820914),(1869,66527634800690),(1871,99517682000020),(1872,215509111209993),(1873,34155032438498081972142108),(1875,12986944728738130567197),(1878,76473450484245892672528553),(1881,4464553468634677575730),(1885,4095654622004349616158),(1886,954870333856481429),(1887,8486331036854419472534),(1891,77380144857966264442167465),(1893,869298094457921684),(1896,7158165462447820128407),(1899,14462751801482010001480),(1900,14646948997100780822546),(1901,195721459228708),(1902,66527030706212),(1904,66528037658660),(1905,14228717637),(1906,1711436585125814331),(1907,1040437629546848425),(1909,1711436583582212125),(1914,94569275646117),(1915,1711436585058967643),(1916,101167216959525),(1919,66527702081604),(1920,959372836119945369),(1921,188572821504050),(1923,195720317820963),(1924,810731503931039785),(1927,11437233557519181594646),(1928,116561924366499),(1929,7822248249101296885912),(1930,6491123774564741343056225133461536),(1932,855785096552456355),(1933,3800443657084633423922),(1934,103912238424172),(1936,11476992165),(1942,11363577188362450542617),(1944,968374537346662553),(1947,14020088499305101926459),(1948,11437247068867953737750),(1949,72845197051658138817970329),(1951,8560329686730864517286),(1953,855784546662473897),(1954,195720318345284),(1956,102265051635863),(1957,1080966173539803194),(1958,873787398487720084),(1962,3984960641266256355401),(1963,4058770141606545367113),(1965,122607896027295),(1966,1076461478293659814),(1967,1008908583193346100),(1969,36573621997040880392273975),(1970,4464553463685130420279),(1973,963877533245440151),(1976,1711436585058967637),(1977,12544200348022960726045),(1978,9298154414233064259749),(1979,873798943896707223),(1980,102265185853589),(1981,11363487116369768685587),(1983,2072666),(1985,107605761603952953134563373),(1990,846777897163497635),(1993,1040435979876753583),(1994,864791194214801465),(1995,4464548965035050205204),(1996,76473450484245342916714665),(1998,8781695141206379913374),(2000,594281343638898662748470952072),(2001,9445818460807668277424),(2003,10256777044239291965461),(2004,1040435979809628329),(2005,1711471770639016027),(2006,22971509232241996432949276),(2007,132507192058014),(2008,113262651236535),(2009,873803341943267476),(2010,1085494516742807721),(2011,1040437629076971670),(2012,123149664657433),(2016,990909029164458135),(2017,6936804533563641110676),(2019,563016481458626613),(2023,544757999817130445397331189810),(2027,1925210),(2028,1612347497383321641),(2031,1765453939111059511),(2032,1612347497383387183),(2038,66527634685988),(2046,824258248953856148),(2047,1139516820879220884),(2050,756688308402659385),(2051,1135024768069632083),(2052,1139543211641413805),(2053,869298094457921700),(2055,1080981572541087827),(2057,927847638459932822),(2058,90717830266948),(2059,123157786034344),(2064,1711473419906547771),(2065,7121267470700773654676),(2066,72846562344933714600403120),(2067,1711496516295360637),(2068,1603350194001715241),(2070,1693459025222631545),(2071,138554573144173),(2072,15052921508301967499330),(2074,1711499815500619836),(2078,869299193969549478),(2081,963883583378350277),(2082,1135006073419169829),(2083,195720250949668),(2085,72846488535439421625344175),(2091,841875396936855634204349661252),(2095,544982289659494429),(2097,4464494916890578559001),(2098,864793395117137981),(2100,846777347407683748),(2101,105565196853305),(2102,1878102211830980715),(2103,14020660535082456973498),(2105,107603031922717144818294820),(2106,105565600006207),(2111,1603350193397997645),(2121,93694961005834405761302553),(2123,846777347407683732),(2124,138554169589859),(2125,12986944727638283362333),(2127,7896161336631934386328),(2128,10920724719606218121224),(2129,72846488485888830205403332),(2135,72846082535912671397879968),(2137,841827035144198526891679121442),(2138,72846082585455016682102953),(2139,102761830983068566870712357),(2140,1477241706377764937),(2142,7932973754488771240105),(2143,7932973756138441334953),(2144,36573142359167619555549221),(2146,954852741670437013),(2151,1860040527677186101),(2152,8781690621113876734121),(2156,196823789396038),(2158,196825936879654),(2159,11584929111147557642266),(2161,896339318498755681022972084266),(2162,1040442578087477443),(2163,1585320401457225797),(2164,84628386433223247282774036),(2165,5192851522472700311601660032172184),(2167,881451091072499805440369197074),(2169,544982289659535380),(2170,13577312605488510509097),(2175,1153058409308135593),(2177,7084306412612870471737),(2178,12618536833292333146143),(2179,841824919413230137012828405778),(2182,22972025817643301749407765),(2184,15385147566257502584885),(2185,11363739314099469885459),(2188,8560329694428586860680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c14182eb059d 0x6dc47e8999107e 0x25c3638be5032e 0x2dac2b28a13052a) (w 0x15fc00e89510a5e 0x4ec514857b13b2 0x1a147268a2f006e 0x95c01c80150662)) (q (w 0x2244c1404d809a 0xdc2bd8565009a 0x18c87f404d8072 0x13400a803910ae) (w 0x2664522837c8073 0x10404c8829145e 0x1344e280391306 0x14bc2bf8b6b12a2))) (q (q (w 0xde5098015006e 0xc7c4a889051331 0xda01cc015066a 0x1b1c7aa40418aee) (w 0x28a40058a0f0b72 0x1044f580fb140e 0x7ba026ca1b13b2 0x225c0bc8a8721b2)) (q (w 0x16e401c8af10f62 0x28bc4a8801d1306 0x1e342c2868b176a 0x54219804d0132) (w 0x276477189eb006e 0x2dfc5038a1b0c7a 0xdc16b804101f6 0x1362c280368073)))) (q (q (q (w 0x7bc4fd81972125 0x299432f81790ad6 0x14f444b889d1496 0x1a1477182eb00ce) (w 0x5401c80c71332 0x1344a8801d006e 0x1044f58a2f0d8e 0x57449389b080a3)) (q (w 0x3e844fd82f1032e 0x27640c5856b138a 0x31c4cc870d0d0a 0x5401c87130016) (w 0x13400e8951006e 0x2e51780410d8e 0x13601b856b1ad1 0x13400580511305))) (q (q (w 0x1e0c3ae400b8082 0x27ec1b48dd4809b 0x266414182eb138a 0x25444c186390ad6) (w 0x1e342c28bb502ee 0x134517800b1452 0x10477189eb006e 0x2e00a80390d0a)) (q (w 0x27ec6ea836901cd 0x15ac4e289990506 0xcc418f898312a2 0x2c172832b066a) (w 0x27ac01b80151dc6 0x2e01b85810082 0x1dbc1b686d10f8d 0x16f43e340158ee6))))) (q (q (q (q (w 0x2cc200ac0150b7e 0xa45a940378646 0x1061928b608073 0x54c31b83672049) (w 0x1467188622809b 0x67458a84d70871 0x4bc7d640578332 0x16bc28e8b9080b7)) (q (w 0xe1c805405f8e96 0x1ee2dc8c0880c7 0x2b1203ec32f1e75 0x22642084590dbe) (w 0x341203ec27b00f9 0x137c39e40918b96 0x1a3476340979926 0x211448f902c8133))) (q (q (w 0x28e0338d9e813b 0x3214055cfaf1f39 0x31e2d68498816b 0x2662067c05512d1) (w 0x2d92067c0cf05ee 0x5d451140d780b2 0x16e462340e79362 0x39a074c9eb1452)) (q (w 0x1544b487630ebe 0x39c05f8ac681cf 0x2bc2be83b7140e 0x14205fc999019e) (w 0x12bc52c8d0b111e 0x2de470691050432 0x2b7459f88c717aa 0x244c48e8a231566)))) (q (q (q (w 0x2b243898765122a 0xcc17e8a2f0e9e 0x27ac5098749077e 0x2bc22b876113f6) (w 0x2fc2c18999019e 0x64a05fc5710afa 0x18f400b40cf9e22 0x2bac2f240179436)) (q (w 0x173416d40e78bc2 0x85c7d640f985be 0x3ee2098a850cae 0x41615c82b503e5) (w 0x1552065c0cb13dd 0x16d43e141119766 0x4662d485a71a6e 0x4ee5168a9f1435))) (q (q (w 0x173a0a5c9330edd 0x63401b415d81ea 0x8a4006819282df 0x1dfc2f5833e801b) (w 0x18c20bdc38700de 0x2c0c3bf85ed04f2 0x1b7c20f90a28317 0xca47e141998bd6)) (q (w 0x68e0c68ffc833b 0x6ae2f885ab19fd 0xb720ddc12507c1 0x56e0ad8127024a) (w 0x3060fc81f70181 0xc1c0e58fa70179 0x3ac0a641c18292 0x390a05dc0bb0f96)))))) (q (q (q (q (q (w 0x3ae6b586b30cd6 0x1d145438b3f0221 0x1f3c40781a88223 0x6a608381ac829b) (w 0x1efa0d6ccc51991 0xc0405141c597ae 0x7bc11081f08147 0x74e69b88628397)) (q (w 0x197a0eac7e90f9d 0xb7a0ebc74d14de 0x1fea0edc31d1eee 0x1c81841e38606) (w 0x1d0c14382890cb6 0x7b6211874c800f 0x37620f8c44b1969 0xb1c58a41f99fc2))) (q (q (w 0x19c2102c1f511b6 0x25e13d8681012e 0x440e881d50381 0x104c55f8d588383) (w 0x5c60b881c283a3 0x11f423c81f714a5 0x1edc35286a70522 0x16bc78d41c391ca)) (q (w 0x82e3b3893283ab 0x32ca10bc1850c8d 0x19c4a4423b805a 0x184c809424192f6) (w 0x96e0cb8dde8497 0x179a12ec413184d 0x3ec4121425f9712 0x98618785110a1a)))) (q (q (q (w 0x99a135c32f19c9 0x8dc2fb8149195a 0x16c405486210c4e 0x13d46a486c909fa) (w 0xa0c6de4025804a 0xa061418e1884ef 0x1b92142c7671429 0x2b3c09381571616)) (q (w 0x14443c990b51502 0x39d41a7428f8a1a 0xe7c08983c4854f 0x247c3da89131496) (w 0xad68029102855f 0x195a161c44b0909 0x8f40a642c7880e 0x52a164c63d162a))) (q (q (w 0x18fc70042cf96aa 0x35f43788a3885a3 0xb9e05987aa85af 0x5345ef8aa713f9) (w 0x10cc33387b702d6 0x2a1c01a88f50dfa 0x3eba0b5cb3f1afa 0xf8c5678ec7024e)) (q (w 0x12cc19f42e984f6 0x1c0439c42eb84f6 0xb6616c8f3e85df 0x80e1a7824f0405) (w 0x93e29e905f00d5 0x35f42668c9f1b99 0x244c59f891b11fe 0xbd6078837285e3))))) (q (q (q (q (w 0xa36783828d0595 0x1dc217dc27b16c1 0xc0632c82a38546 0xf8424b81252025) (w 0x2962092c30f1f62 0xc8c1f143078da2 0xeb4038431584f6 0x1dfc1768b0280e3)) (q (w 0xf2176c79304be 0x18ec12a813309de 0x2b142f4815707ce 0x1c943c986df1606) (w 0x24cc77243198e46 0x1f2c72b87aa8637 0xc9614987a4863f 0x21c11843278f9e))) (q (q (w 0xd8466e423185e6 0x85466e43298d8a 0x1c3c29e432b8d8a 0x10b48598a550b8a) (w 0x104c23284610956 0x2e6448d887d1566 0x2c14542817f030e 0x1c3a196c63d122a)) (q (w 0x4c1829063116e 0x20c45598413065a 0x2a140c2891b10fa 0xcb631e8915160a) (w 0x6dc4658fb11dcd 0xcce14487a48663 0xcd6097840d1ac1 0x1f0c6f787df049d)))) (q (q (q (w 0x1d043298b56849f 0xd6e76c87c2869f 0x3afa1afca591dad 0x37c21b2c2df1e26) (w 0x51c036436d8de2 0xd4c78a82ab0292 0x1e9c3f089b1138a 0x34dc294852b1056)) (q (w 0x1ed448a88310a3a 0x1a743db406d923e 0x343a036c91300da 0x34c69a810909ea) (w 0xd4c1268a231aaa 0x26c40a789c51332 0x25a4036817720ea 0x1c4c0c3817f030a))) (q (q (w 0x247446389151092 0x1b63a7891f0f6a 0x1afc23c86fd0d49 0x239c47887c309ea) (w 0x18fc48e88c7122a 0x9360058a2c8213 0xd4e2918f030aa5 0x27ea062c0c5092d)) (q (w 0x14747bf43778a46 0x1a9c06086a486fb 0x4642d885a68183 0x1dfa1c1cd0f0233) (w 0x7240b143898c62 0x7261a889da82c7 0x37ba1c7c74d0499 0x19629c853b00ca))))))) (q (q (q (q (q (q (w 0x27021cec0671f2d 0x2c7ca8995129a 0x10cc4318204873f 0x81631e85231c02) (w 0x23632086430119 0x1bea1d4c23d0df5 0x6946148a9d09ae 0x10d41d48e08875b)) (q (w 0x245406a8b008753 0x371c1d889f481ab 0xede0058696875f 0x1a421e5c00b0d31) (w 0x2c2c943cf8016 0xf6e005859087af 0x1e5a1efc00b1455 0x2c50f43e18016))) (q (q (w 0xf9e005858c87cb 0x237a1f8c00b0b11 0x2c67443f78016 0x10060058c6087fb) (w 0x163a0a7c00b029d 0x2c00b44098016 0x102e0058678802f 0x26a019c00b0065)) (q (w 0x2c19b409b8016 0x4ee005813a866f 0x43a005c00b00d9 0xbfc4e1406d82d2) (w 0x32a2087c98107be 0x6dc4cd81cb1c92 0x72e2d58a0682d3 0x6600c868702d1)))) (q (q (q (w 0xf920b4cfaf1ce1 0x41ac12642ff9a3e 0x105648c824c87cb 0x22204fc323013d) (w 0x1c1c09540898f16 0x108618790128257 0xf7a211c6870721 0x1a1c03f442d8e96)) (q (w 0x10de501811a80ff 0x2db20b0c3ef02c1 0x314c1ef4439861a 0x8ae1158de887bf) (w 0x93205ac67f0169 0xc8c174443b9046 0xb8e39682e285d3 0x23202bc00500ad))) (q (q (w 0x123c503408d8e86 0x112e2438a06888f 0x281a227c60d140d 0x174c5034455892a) (w 0x11762ea8a0688b3 0x281a22fc5d7140d 0x180c50344618bb2 0x119e3028a0688cb)) (q (w 0x281a237c607140d 0x122c50344798c1e 0x121e2ee8a06890b 0x281a245c5df140d) (w 0x1654070448f8bb6 0x12462ca849c81c3 0x2224ac5950935 0x16542f740098b2a))))) (q (q (q (q (w 0x12762ca876a8937 0xb62251c5950c2d 0x147467042d585aa 0x12963a1853685b3) (w 0xba2088c7430221 0xa1c57042e98d02 0x2363a0808c894f 0x8f40a6800118fd)) (q (w 0x94457940018cce 0x19fc170414d9e62 0x14746f58e2e84a3 0x26c4014894e85c3) (w 0x191466f44b1860a 0x1d2c2dc8b9e896b 0x191437b8430896f 0x4545c085a88863))) (q (q (w 0x7ec3a282930272 0xd241e183c50412 0x3461cd80d10696 0x189a08ac5af0f59) (w 0x4e627f8b2d0b2e 0xe0a1a5c5bb1bdd 0xa4c68b89171702 0x3a644268b3f025e)) (q (w 0x148c3a589151226 0x13062f983838c7e 0x37ba266c5b90289 0x10341dd44cf80ba) (w 0x33486f43bb886a 0x134642688491a2e 0x1ca226acd370f85 0x6943e944d98b8a)))) (q (q (q (w 0x7ee31f81fb02fe 0x431226fc78901bd 0xb40c98ef51e62 0xba43bf81070936) (w 0xe1c0318fff1efe 0x113c01e41078f12 0x10cc0fa447988f2 0x119c31d449b8c8a)) (q (w 0x1f046ca44e58a1a 0x13ce225803c89db 0x13d628684ef0e69 0x131a27cc1531f5d) (w 0xba238c47109d2 0x3582274c45d08c2 0x1a0413e40ed81da 0x1c1c39d87350446))) (q (q (w 0xb4a111c03b0a1a 0x3e40c9425984b2 0xacc12c86811dea 0x3d6c2514259871a) (w 0xace15f815b0c76 0x3ff431d80c302b5 0x7840ec84f50187 0x30a0adc3110a1a)) (q (w 0x56c39b84e103be 0xec18882db05ba 0x11c439d40c38a1a 0x30c11d827d076e) (w 0x1d8c6eb838d0ef6 0x143401d87870efe 0x3e4c5b982dc8077 0x16b4707845e8187)))))) (q (q (q (q (q (w 0x7663d2889082b7 0x1c7a0efc30312d1 0x39f405c861d039a 0x22c243854700b2) (w 0x23fc2b189fb0be6 0x284c48e87f51236 0x58467a80d88173 0x33cc4cc80b921ce)) (q (w 0x5e4780900b12a2 0x3b841c380b1080a 0x26c5098bb10d6e 0x14bc22b89830066) (w 0x2cfc48a8b05038e 0x1a6c48e88c71226 0x2c0c562826a8173 0x1e2413d8ead0dbe))) (q (q (w 0x27b4383807e81b3 0x1f4346827b04a6 0x1fe1c5826a80fb 0x5863a58aad17cd) (w 0x7865828add0601 0x2c1455982a51ab1 0x2b74151865e84d7 0x1e2403f427d960a)) (q (w 0x3eb203fc27b1606 0x195c32f8643042a 0x1f603e80988547 0x17041ba87a9109d) (w 0x1ccc2a042a58b8a 0xf3466683bd0efe 0x4b40e542bf8f12 0x39dc56684bd0266)))) (q (q (q (w 0xb6e0a8827b0e7e 0x72180cf8d001d 0x7a60f481eb0d1a 0x9e436c804d07d5) (w 0x13622e84e91502 0x2b2a0f5c41b21c9 0xc0e4a48241060a 0x3a8a1bac5f71471)) (q (w 0x6f407c438b8286 0x359c5208a2e8837 0x13865dd8e9a88e3 0x378227acaaf1221) (w 0xbcc4cc44fb8702 0xe340ce44fd938a 0xe3627e824c833b 0x7ca07cc1af01f1))) (q (q (w 0xeda283c01d079e 0x79e39a873b03ce 0x79c38882531eb9 0x1e1c3bf82590076) (w 0xacc111803a83cf 0x15d43bf856103ce 0xe3417285110dbe 0x15e43af8f7f0f0e)) (q (w 0x1e458141e78bc6 0x79c6eb82bd0efe 0x79e2f182e50f0e 0x1e401781910569) (w 0x375c12282bd0576 0x88e126838d05ca 0x207c1858ee11295 0xaec3af817905fe))))) (q (q (q (q (w 0x9341c682e5048a 0x1d7c17f425383ce 0x252c0bc8ee104b3 0x3a5a159c24d03ce) (w 0xf3c28381ef0366 0x94c0f38e4b003a 0x93415a8575003a 0x88c01682e5071a)) (q (w 0xc2c40f825883df 0x9340f781790566 0x25a20f3c57903ce 0x9340f7c9c50612) (w 0x3240ee81da84a7 0x10747bb8f4d0202 0x914129818d0a8e 0xe3417281b500ee))) (q (q (w 0x32611185eb03ce 0x4064a8830b1389 0x32a456d868705a9 0x9340648100831b) (w 0x3d347d980e08193 0x151c20e80a5217a 0x2bda070c02b0346 0x3c6400785450aba)) (q (w 0xb747a180a7007a 0xb0484b800c8347 0x2c0c36f807901ce 0x286a0edc59f0dc2) (w 0x34dc3e741dd9dfe 0x10c40d28d8503cf 0x323c14582311fc2 0x27644d88a231436)))) (q (q (q (w 0x29ac525899912a2 0x1d3c48a891b1226 0x1afc3e082688447 0x42469b828d0336) (w 0x244c5258915160a 0x38c1e381390466 0xd5452588c70f6a 0x247448f8e9906ae)) (q (w 0x1d2c14588611226 0x26c4511863f0292 0x2664509895113b2 0x3dfc83a82230cc2) (w 0x159c4e280c90ec6 0x2ff2071c561049a 0x411c5114109990e 0x5e43aa8915160a))) (q (q (w 0x100420283db17b6 0x4e6071824d0192 0x27ec4d8809d12c5 0x15e404ec99912a2) (w 0x271407181390ec6 0xdb419340e3849a 0x3a6c09782f1080e 0x23fc48981ed0d6e)) (q (w 0x28a451187551236 0x27ec4d883410a46 0x2cfc4a889d9138a 0x76c09cc7551226) (w 0x3dfc3b1824d0192 0xe0a111c0e3048a 0x17cc61386c10d7e 0x276451189fb1362)))))))) (q (q (q (q (q (q (q (w 0x88c20084051426 0x15847bf8763049a 0x3fb422d8a9c8447 0x2b0c0bc8a1b032e) (w 0x25a4040906902ee 0x52421c80b7017a 0x2de3aa891d0fea 0x151c16084052029)) (q (w 0x284c31f80b700b2 0x288c4ec824512a2 0x38c111809b138a 0x2de3af824d0192) (w 0xcda05ec5f313f5 0x2da071c2c10322 0x63c07142238a86 0x2dc2f682230582))) (q (q (w 0x17dc2fa81c081c7 0x27144a889b11846 0x1fd4509896913b2 0x1d8c48f87b5123a) (w 0x121c2d683db0a92 0x38c6698755058a 0x2dc2f1824d0bda 0x148c0ba40e38192)) (q (w 0x26644fd89b112d2 0x6742b387631446 0x9340718077048a 0x1d7c05b85ed090e) (w 0x2662071c575016f 0x27144a889fb21d2 0x292c02c87630196 0x38c48e87f51226)))) (q (q (q (w 0x12520cec24d205a 0x27ea111c4912232 0x2fdc0d58429199e 0x88c0f5800f0012) (w 0x19fc3c886af0036 0x140a004cb3f00f2 0x332c042843503b2 0x21540978a8f0c4a)) (q (w 0x2f40a485231ca2 0x25444fd89b11436 0x231c0048a13138a 0x115c489891d167e) (w 0x26c7bf874f0e26 0x67405b824d0192 0x2c92004c0e30ec6 0x2c22042c9ef017a))) (q (q (w 0x27144a88969017a 0x17b40d5ccd31426 0x67400485ad090e 0x2da004c24d01c6) (w 0x288a004c0090ac6 0xb0420281791fda 0x26004824d0a8e 0x27144a883971331)) (q (w 0x292c46380cb010a 0x1d8c3a78913123a 0x121c2d6824d0192 0x2dc2ba824d0356) (w 0x242f684870b5a 0x2dc2be80b70ac6 0x10140eb40098ebe 0x26c44b189fa810b))))) (q (q (q (q (w 0x27205bc99912a2 0xe0412689c50ac2 0x21844e2409d8012 0xd441268a1312a2) (w 0x274004838120ea 0x2de05b89c4813b 0x27ec21785fd199d 0x1d544898b3f13b2)) (q (w 0xf1409e838a8197 0x254406589c50786 0x247c3da8f7f1452 0xd4412680c90eaa) (w 0x38e0048dd7093e 0x3aec21988850591 0x50c3df8a0d0e32 0xd3209ec7cb0782))) (q (q (w 0x7fc0668e5f064a 0x98c1328ea30312 0x202c410813d0792 0x1f2c01a87cf025e) (w 0x27ec1cd83990a46 0x244c06589b113b2 0x23fc48a8849160a 0x247c3da891b14d6)) (q (w 0x271451489510eaa 0x38c7bf81390d36 0x93406482950ac2 0x375c24f838106a2) (w 0xd604e82c50012 0x2f3c09981311799 0x1cec31d84ef0946 0xf1412b81370e7e)))) (q (q (q (w 0x28ea065c9c50786 0xd0c356847d08f6 0x5ac0978e990526 0xe6c1cc85230c7e) (w 0x26c44ec89fb1446 0x271438982c512a2 0x247c47387b50196 0x15843a789151226)) (q (w 0x1e1c7bf86df0a22 0x93406480350ebe 0x375c2f5838106a2 0x15d430c809d0012) (w 0x25447dc83c4806b 0xf6a065c91f0f6a 0x17d431240cd806a 0x68c07040e389ee))) (q (q (w 0x38c0e089690622 0x288c509814901a2 0xe544a889b113b2 0xb141c083510196) (w 0x245442688490a92 0x1fd448f87b5118e 0x375c2f5874f123a 0x1d7c0648035049a)) (q (w 0x2404e80cd1efe 0xd142d4409d938a 0x66405e87b708ee 0x26c509863f0a46) (w 0x158c4d889fb1446 0x244c065884d0ebe 0x934064874f122a 0x375c04e838106a2)))))) (q (q (q (q (q (w 0x27147bf80350012 0x9b204ec579006b 0x26c44fd8a230516 0x159c7bf80cd9332) (w 0x241c08035049a 0x3a64104808c81a3 0xd1c29180bd09a2 0x27ec509828b055e)) (q (w 0x1ed41e189991362 0x247c4248a4b167e 0x342070c9151226 0x18fc10940d18ebe) (w 0x27ec5118a130982 0x2c143da89b113b2 0x27ea071c915123e 0x38c1ca8a131096))) (q (q (w 0xc4c24f83811efe 0x244c59f81b502f2 0x159c04e80d10e9e 0x246eb80350afa) (w 0x27143af80c9049a 0xd63af80cc8013 0x6204ec7631efe 0xb445114019863a)) (q (w 0x41ac7bf89fb1776 0x93400487630ebe 0x2c7bf40c98ac2 0xe3c48a88311746) (w 0x2eec4d8809b1426 0x260c12689c507ca 0x2600480c90ec6 0x28ca005c5b518ad)))) (q (q (q (w 0x1bc406040c9990e 0xa1c19940318062 0xe8c439843c81a3 0x58c0e68cfd08c6) (w 0x4c677181ec81c7 0x1d7c00483b90499 0x4e628e8d3c826f 0x418a09ec46f0079)) (q (w 0x18f438a41438a3a 0x218c85b8a8482d7 0x29520cccb051566 0x15b44a8419d8c82) (w 0x31dc13181888347 0x1bbc26441898152 0x202c44681890a02 0x2ec45df840d1ac2))) (q (q (w 0xa4458288e711fe 0x3a6c48a891b1226 0x1adc31f874b1dc2 0x27ac5148d691362) (w 0xa5412689c51446 0x4dc22b86190012 0x35a427041898ec6 0x240c4824d1446)) (q (w 0x1d7c09b85690ec6 0x62622384c6826f 0x25ba0d5c51d02e9 0x26f44db898717f6) (w 0x18fc4f141c1936a 0x75e7b189b0839b 0x14f432d82a11d65 0x25ac209863f0a3a))))) (q (q (q (q (w 0x15a44c4898b1322 0x7ae5598b05082a 0x147414582f31c31 0x27ac4cc8a231362) (w 0x1d8c0048f7f138a 0x8ea0ffc24d0ebe 0x3945284209876e 0x1ad458186590cae)) (q (w 0x14742dd8f728427 0x8c66f287be8447 0x379432d82231bdd 0xa1c1448b051566) (w 0x18fc3a88e19122a 0x37ba111c1850a3a 0x1ad4581865701ca 0x1dfc02c815a8467))) (q (q (w 0x8ec1698dd71d3e 0x1e1c289867f0e7e 0x254452c8e7a82b7 0x2b429c83130b76) (w 0x8cc0ad89d91dc6 0x147470c812f0526 0x86c44a89831efe 0x21f45df87631362)) (q (w 0x244c5828ab31062 0x25a43a889151236 0x1c4c30c817703de 0x27ac4e281ff026e) (w 0x56e511863f0012 0xa246f790b70cb5 0x37946a98bc28477 0x218c2758253977e)))) (q (q (q (w 0x1d5448a8b051062 0x18fc1f28bbb1306 0x8246eb42599362 0x1ad418885ad0efe) (w 0x3b8c5cc80ad0a72 0x14740ff878713b2 0x244f581371efe 0x25a2056cab3160a)) (q (w 0x196410d817920d2 0x18fc35a877d0466 0x179c01d87108413 0x20d439387350492) (w 0x144c0ff87870d1a 0x4fc6d7403b826e 0x37bc3d28d0f0b76 0x10d43eb413f881a))) (q (q (w 0x3cc31f8e851702 0x4fc32d853d0a72 0x1d1c5df851d0c7e 0x3cc2b489fa81e7) (w 0x82401d89691fb2 0x29ac0978293015a 0x2c14559884d10c6 0x245448d8913123a)) (q (w 0x26c431f89c503fe 0x1d8c12c8f7f0a3a 0x4dc511815b1436 0xc7a01dc00913d6) (w 0x8f454780f3823e 0x236c0f281f51906 0x2b42198879114a 0x15b42c189fb13b2))))))) (q (q (q (q (q (q (w 0x1d54185830912a2 0x9647bf851d0076 0x4dc38986190ec6 0x18fc00489eb138a) (w 0xee0ad8a1b1446 0x19c7bd910717e5 0xee3af803a815b 0x2acc43190b70cb9)) (q (w 0xec126411f960a 0x1a204dc09b0077 0x2efc11841378c56 0x65c86e855e827f) (w 0x19620adcf310142 0x1f8c44941f58306 0x7fe23d850300d6 0x7d631f86c103e9))) (q (q (w 0x44471b821f03f1 0x218c48d8a6b1226 0x2a1402b4111922a 0x1efc742886f1a76) (w 0x246c5358915160a 0x3fb20fcc5210a3e 0xa246f7853d0542 0x11e2104cd3b10c6)) (q (w 0x8220adc15b029a 0x3794559863f09d6 0x1962104cb05027e 0x189c1af86c11752) (w 0x5240af421b8c7e 0x8d43e541498436 0x1441e483c5111a 0x27640a4814701e2)))) (q (q (q (w 0x144185815e80a3 0x271438980bd0bea 0x1882028c9d91426 0x3a9c60b85a303fe) (w 0x1474389829500a2 0x284c4e281410b5e 0x4dc10440438086 0x14ec021906b1306)) (q (w 0x16bc606813910c6 0x231c3da8f7f0a3a 0x2c145598831109a 0x26c48a891d123e) (w 0x284c511863f138a 0x1d2c00489eb0076 0x133a004c75f049a 0x1914088403b89b2))) (q (q (w 0x1462fa83748087 0x26e52a834f0559 0x462078c23f1d75 0x16742cd8d51094e) (w 0x24c13b41118b2e 0x188a049c7e71472 0x24c089c5f70226 0x13d450e40938f42)) (q (w 0x2762b0809c826f 0x18c0bd83cb0e11 0x15d40848009061e 0x18c35a81790452) (w 0x1d7c3c585e30932 0x27ea04ec09d0012 0x1d8c4598bbb05a2 0x29220a0c09d1efe))))) (q (q (q (q (w 0x2740a08983060a 0x5d44b4409d8ac2 0x288c4d889991ad2 0x2743b1849900de) (w 0x296a037c0090ebe 0x26646b48ee30c7e 0x1d8c4f58a231362 0x1d7c04e806f0b5a)) (q (w 0x5062ad810280df 0x287480785a113a5 0x1adc0e8414793ca 0x27ac5118d6913b2) (w 0xc3c02c8179028e 0x2740378fff00c6 0x1be004875f070e 0x26646b482f915c9))) (q (q (w 0x2fc3b189b11446 0x1bc004875f013a 0x40c31a8498828f 0x91c0ab8159218a) (w 0x3ffc031830f0846 0x1e2c1c3806f028e 0x260a037c09d0012 0x26646b481478502)) (q (w 0x1bc20a809d1446 0x57e28e8cda8293 0x1dfa0a4c75f0291 0x5ee35a86551816) (w 0x25d20e8c1991229 0x25a20ffc9730a36 0x433c62e89b11d02 0x18fc48a8913160a)))) (q (q (q (w 0x37142c18ee28437 0xc143b189511776 0x18fc35b821b0ea2 0x260c04e80091446) (w 0x5ec32c42299452 0x35a43af822882f7 0x1be04e806f0292 0x244c0218b3f011d)) (q (w 0x266405f82f90ea2 0xa4c0fb834a8087 0x1edc5608a7714d2 0x233446a812f11ca) (w 0x1d8c3cf8a831362 0x18c187805902f2 0xe1c7bf80431ffe 0x1adc7ab89d90012))) (q (q (w 0x10e04e89eb1452 0x23e48990cf13f1 0x526182858312a1 0x10c4c1808f0eaa) (w 0x288c35b8f5713b2 0x27ec6b48a1b0dc6 0x27464389eb1452 0x1262021c75f00de)) (q (w 0xaec2d681791826 0x241c3886314d2 0x2762037cab3160a 0xa2c53381f78ad2) (w 0x27ac7bf87631362 0x1adc4cc809d0086 0x8ba114ca291446 0x1d5c0fb422f81ea)))))) (q (q (q (q (q (w 0xe1c7bf830f0a3a 0x1cbc4a841f78012 0x3b8a118c11b060a 0x24545828bb10ad2) (w 0x7dc4c182310ea2 0x2744f582290086 0x70a0fbca230c7e 0x2b041498a690b76)) (q (w 0x2fd446688d50f6e 0xc3c28e89b102f2 0xe1c7bf876300c6 0x1adc31f89eb0012) (w 0x68e18281a28387 0x68c3aa837d011d 0x7dc37181c31306 0x27ac5148a230c7e))) (q (q (w 0x10e021809d0452 0x24dc4a98d6f12e1 0x10e3af8042811f 0x34c041805d009d) (w 0x25a2027c28b0a3a 0x9046fa40839e12 0x16404f409d93a2 0x2567d8809481a7)) (q (w 0x5360a681711e61 0x10747d884e70585 0xc3c19f83010eea 0x30e7d880c282e3) (w 0x2a411f82111991 0x70e27f828302c2 0x3b8c4ec870f20c5 0x21f448a8ab3160a)))) (q (q (q (w 0x37e20fbc9eb1236 0x105a108c06710b2 0x1f0c434800b09fe 0x3a6c2958d370f3a) (w 0x8a67bf8d35004a 0x26641418a130a5e 0x2474463891b11fe 0x10540f68de518ba)) (q (w 0x2c1435b8bf502fe 0x28a402183f7122a 0x25444c1875f1446 0xfc5b78ea08463) (w 0x3664796820900d2 0x284c4a8823113d6 0x1fd44188ab31332 0x5fc62e8415123a))) (q (q (w 0x245458286b717ea 0x288c514804307ee 0x24a01fc9830ebe 0x3a6c291852b0222) (w 0x213441882831a6a 0x2fd40bf8de50c7e 0x1a60588b050d6e 0x10440e180f52135)) (q (w 0x3f3c2be89d909fe 0x241df8069090e 0x317435b88310506 0x14bc0578405160a) (w 0x27ea034ca231426 0x4c41048d770ae2 0x7b401f806913d6 0x292c463875f1446))))) (q (q (q (q (w 0x2454489891d1566 0x284c4cc841507ee 0xfe51489830086 0x5fc10d87450451) (w 0x31746f28ee1002e 0x1d7c51181ed0d6e 0xfc51480090a5e 0x23fc48a8b05060a)) (q (w 0x2e8448e88c71236 0x10c509898312a2 0x7dc0c6801680d3 0x2eec45b83170422) (w 0x243b189b1202e 0x20c4182803f1452 0x2454559806913d6 0x10c4c189511742))) (q (q (w 0x27ec5eb882680d3 0x61c397821b04ce 0x5c05486f102fe 0x1d2c27f81611dc2) (w 0x3a3c4b4857d13b2 0x1d7c511863f0d6e 0x10c5098009077e 0x1a401f8a291306)) (q (w 0x15c46b4821a8127 0x2ec435b8ee3002e 0x2454582875f1446 0xfc03480930e96) (w 0x260c0218a290012 0xc41078cc8807f 0x18fc35b8ee10152 0x1d8c4d8875f1446)))) (q (q (q (w 0x158c4ec84ff0016 0x231c713802513f6 0x247447388ff167e 0x1d3c48a891b1226) (w 0x26641df895105f2 0xd2005c009038e 0x24191856709f6 0x284c514800b007e)) (q (w 0x35c02f400b8086 0x10c509800b13d6 0x3dfc01f80090646 0x202407180a88017) (w 0x288c35b8ee10162 0xfbc3b189b10ebe 0x13fc0088463008a 0x28a400483bf13b2))) (q (q (w 0x292c48d887d11fe 0x244c59f8e270cc2 0x2c4b482f70e9a 0x964cc80431426) (w 0x28a401280b91165 0x10c3a6803f052a 0x2664005896905ee 0x3c044a840258cc2)) (q (w 0x2401f8387004a 0x286c52b88b2804b 0x246c5358a29004a 0x2c4b482f70e9a) (w 0x43d2012cf7f1332 0x4bc08984cf01e2 0x1d8c4d8828b0c9e 0x8452589690cc2))))))))) (q (q (q (q (q (q (q (q (w 0x27ac28e84d90b5e 0xc64cc89511566 0x34c436585f709b5 0xc450d8017195e) (w 0x136402e8e851dc2 0x8405f840d12a2 0x17c09c89d9156e 0x24606851d0b5e)) (q (w 0x244c514803f1426 0x23fc48a8ab3160a 0x231c48d8a6b102a 0x25a417b874d123a) (w 0x944f589990016 0x22ca005cf7f0086 0x2403181791dc2 0x2e01f8a290016))) (q (q (w 0x5e4188d970555 0x4641a4835d1701 0x1e846908fdf00a2 0x3e0c039852b1fc2) (w 0x218c69a8a6b03f6 0x20c4424884d11ce 0x245448d891f160a 0x24e2010c63d0506)) (q (w 0x932012c98b00ca 0x1b5406f40318016 0xd600487890e02 0xc5c397801d16f5) (w 0x27442098302807f 0x25ea021cd730c7e 0x3ea02fc99104ea 0x2efc29c82750b76)))) (q (q (q (w 0x2c1455981eb043e 0x10543a78413122a 0x192c4c440698a3a 0x10c02f806912e2) (w 0x71c7bf84150a3a 0x1a04044803f006a 0xc42b6800904f6 0x17e2b089eb049a)) (q (w 0x8b44c6839d1271 0x4544b84069882a 0x1474021806912ee 0x1a0401f80351efe) (w 0x9d2021c00904f6 0x260c51189990c7e 0x137c1fc8faf05b6 0x1e24021807f01b2))) (q (q (w 0x9ec340803f006a 0x17c12680090062 0x4a4205404393d6 0x43443ff406996ce) (w 0x2b140348faf0e7a 0x10c2b88449163a 0x1a04004827b0f12 0x5a021c05f0062)) (q (w 0x3e8c25d877f06a2 0x30435a8f991cee 0x245441888e7116e 0x25444d8863f0ea2) (w 0x1e2412689831446 0x29fc7bf803504f6 0x241c884150ec6 0x1bac08685670d02))))) (q (q (q (q (w 0x381c5a78097007a 0x1a0402f80430ac6 0x5e00480310f12 0xd60a983b307d1) (w 0x27ac771814312a1 0x22e43bf40439306 0x17e58288310426 0x1d5422f8521122a)) (q (w 0x10c831830500ce 0x260c4f58ee312a2 0x1e243af8c87049a 0xc40048089002e) (w 0x17a021c56d0ac2 0x18f448a85210b5a 0x418c5a4830500ce 0x3b8c4a88a1b1742))) (q (q (w 0x1e24126898313d6 0x17e00b80310012 0x43aa034c2890425 0x1cdc3bf8bcf04aa) (w 0x1e2458e8ac50132 0x1ce004827b0d1a 0xaac29890cf0549 0x17440348f451bca)) (q (w 0x24544898b051062 0x286c18280670eaa 0x9344c189eb12a2 0x2c0c0728a231426) (w 0x1d7c64380730d6a 0x241df876d00be 0x17e02180170062 0x171409f8d3b10c5)))) (q (q (q (w 0x2a145df817f2166 0x24545828ab31bca 0x10544cc87510506 0x1a65118983049a) (w 0x2eec7bf851d03a9 0x3b8c50d80691c8e 0x15c450989d913d6 0x2402f875f190e)) (q (w 0x294a02fc043002e 0x247c01081fb0d7e 0x8648a8b051bca 0xaa424f817f09a9) (w 0x1a60048351158a 0x2c0c07f8bc90cad 0xe2431883eb0d6a 0x844cc831700d2))) (q (q (w 0x8746f288b70a56 0x2454582883110c6 0x2eec4d884370ea2 0x9344c189511436) (w 0x321c2b388b31426 0x17c3af87631efe 0x9ec3c480170086 0x31200bc0310012)) (q (w 0x1dfc15d81910bce 0xf4c0938b03057a 0xe1c1918315159e 0xc400b80090f12) (w 0xcfc36f8388802f 0x9ec3c483871e02 0xe1c0ed40218012 0xeac5af40438012)))))) (q (q (q (q (q (w 0x17e004831706f6 0x1a61968b6f0f75 0x1d5a039cfb50011 0xe22049c009070e) (w 0x1a3458e807d158a 0xafc004827b0f12 0xf4c3b181271606 0xe1c1918acf062a)) (q (w 0x3a4a03ec0090f12 0xa3c0a98b030a82 0xe1c567831507a6 0x1cda04bc0090f12) (w 0xc14346895100fe 0x10cc3a88dc713b2 0xd4c64189150102 0x1e245dd898310c6))) (q (q (w 0x286c126800904f6 0xc402f852300e6 0x138c34689d880ff 0x27ac7d88b030126) (w 0x2f84010831507a6 0x1d7c643807f070e 0x284c05e87890a46 0x9ec18b80731efe)) (q (w 0x27ec00b80310012 0x51c5114021802e 0x1d7c04cc5231332 0x93401084151efe) (w 0x5c010807d13f6 0x17fc00040218062 0x126c46d83050dee 0x36147008a7300fe)))) (q (q (q (w 0xb140e38bbb1306 0x10cc1268a2300be 0x148c01880731436 0x27aa000c01713f6) (w 0x148c00080430126 0x321c4fd89d91efe 0x5c18b80730ebe 0xc400480210112)) (q (w 0x105404c824c8003 0x10e0008f7f0ebe 0x2241bf801d012d 0x10c4fd405f8012) (w 0x5c010800100be 0x2eec16840018062 0x27ec51189830236 0x3dfc3af824d0002))) (q (q (w 0x345454d40178ec6 0x27644a8818119de 0x7d42b185670d7e 0x2c1441888150cb2) (w 0x27ac3aa89151236 0x26c431f8223030a 0xefc0ef8a2312d2 0x93438980010012)) (q (w 0x3dfc3af8031002e 0x5e3b180011ebe 0x408382e30281 0x86004830f00c6) (w 0x3744ec81b908e9 0x1ad4171873113d6 0xac0d480cf0efe 0x125c862818f17c2))))) (q (q (q (q (w 0x6c1b280a70c26 0x84643814d1426 0x3ffc1c38f7f0002 0x1d7c3c4830f00c6) (w 0x860048031002e 0x1e247808cf70315 0x84021c009070e 0xc400b8009061e)) (q (w 0x345c0fa87be8043 0x20940978d6114ca 0x2ffc1dd8897113a 0x27ac50d85af157a) (w 0x27ec51189691362 0x57c6438a13017a 0x1e442ad824a80bf 0xc3c000867f016a))) (q (q (w 0x9e477a40738012 0x1e24000903d07c6 0x241878063070e 0x27ac2d089d880fb) (w 0x402f80731446 0x3ffc02c875f070e 0x10c010815f0ec6 0x2400b8f7f061e)) (q (w 0x6ac4d840218062 0x25a44cc89eb1446 0x1d8c3af8f7f0002 0x1e82018c24d0042) (w 0xe847ef8ad32142 0x21c0f3405f8746 0xb2c166819f0336 0x14a4295828b00be)))) (q (q (q (w 0x442b189d880bf 0x1c4c1df85f500be 0x2664509804305ca 0x26c400089690042) (w 0xe1c78089510ec6 0x2429189fb002e 0x3a14276405f8062 0x158c4ec80111a5a)) (q (w 0x231c0fa805f074e 0x27ec58288151496 0x245448d8913123a 0x1d44291852b0a52) (w 0x22cc4d8895102ea 0xb94509899912d2 0x1c4c3b180431e02 0x8400083bf0016))) (q (q (w 0xc40048017070e 0x85a00bcf7f049a 0x88c4c14021951a 0x260c0ef89eb1446) (w 0xc600089690002 0x2c14418817b0cb5 0x13ac12988668087 0x1d4448a8b051062)) (q (w 0xc47bf405f8c7e 0x3862018c75f049a 0x20c3b188b31776 0x1ce00080170af2) (w 0x1d043a28043158d 0x178c3c5818500e6 0x2400b85790106 0x289416840438002))))))) (q (q (q (q (q (q (w 0x1d8c021895f12ca 0x15e40418f7f0ebe 0x260c0008031002e 0x93401880170ac2) (w 0x37bc031898a8063 0x196432b81790306 0x243a1828b0526 0x18e70c8a228087)) (q (w 0x57c3af812f0086 0x245458289131efe 0x2c0c07286b50eaa 0x5c01880090932) (w 0xc3c03740738016 0x26a44cf83930c7e 0x55c20485f100e6 0x1d7c3b184991606))) (q (q (w 0x24547bf815f0f16 0xdfc3aa8913167e 0x5c01880090016 0x97c3838ebe80e7) (w 0x3ec48628ebd1da2 0x1f47ff830f04c2 0x17a4004837f0002 0x57c5ac806280ff)) (q (w 0x1d7c039807f1362 0xc400587631efe 0x44b44063802e 0x18c186895080e7) (w 0x2c004837f00e6 0xbb2031c031002e 0x1f413083b10c16 0x3562039c009070e)))) (q (q (q (w 0x274409c804f1d0a 0x278c4a489910c82 0x10c70c88630ad2 0x244c5828ab3025e) (w 0xdfc7bf8755122a 0x2c0c07286b50ebe 0x18c004831900e6 0x10e00b80310016)) (q (w 0x10c03ec51d13d5 0xc40048f7f0932 0xa4c0124043802e 0x24545598e1902ea) (w 0x13c03240258eaa 0x944f189491322 0x24544898ab3025e 0x1fc103807d0eaa))) (q (q (w 0x3dfc02185ad0bce 0x2c004875f06fe 0x31a012c0170062 0x87c71b80650466) (w 0x1bc0fa830f130a 0x1d5448a8b051566 0x267c49d863f0a3a 0xdfc7bf80251352)) (q (w 0x2c004875f0ec6 0x1262012c0170062 0x2403f80730632 0x18fc28e8f648087) (w 0x25944ae895712aa 0x18c0218cf3004a 0x1d8c1bf8f7f0002 0x5c018875f0016))))) (q (q (q (q (w 0x3416040258012 0x2c0c36f807901ce 0x42f1859f2012 0x2c0128009070e) (w 0x612680170062 0x1efc1b983351221 0x2454489832b160a 0x114c20c8cdd056e)) (q (w 0x260449b80830eaa 0x25d40ff89330002 0x26046b9897b12e6 0x13a420440098002) (w 0x9e4111846f02a6 0x412c39f8967007a 0x1e4c35a89330256 0x2e00085130cfe))) (q (q (w 0x114c14382891bdd 0x47c49a800d9466 0x1d3c66e891506de 0x18fc467896707aa) (w 0x2e211800b0002 0x24cc467874303c5 0x2c51089650482 0x2e00084230106)) (q (w 0x25a45118185056d 0x233a00bc001145e 0x278c0e689e90d7a 0x20c004800b12ba) (w 0x2e00083bf0846 0x9613d868116f9 0xdc4018c2090139 0x2c14559808319ba)))) (q (q (q (w 0x10e499874b122a 0x10c4ae902913c5 0x243a58915160a 0x2c00e8025131e) (w 0x25ca004c001077e 0x2e0008981098a 0x10e0c281cf0ea9 0x2572027c00112ce)) (q (w 0x2c02784c50086 0x11bc1ec810b00b2 0x54c09a82dd0c52 0x1ad466c80db1772) (w 0x65c0de827f04ae 0x1cf439a8fb10886 0x1e4461c8db301ee 0x1c043c9867f0a26))) (q (q (w 0x2d4484f8b510106 0xd40b440098012 0x2e3c9827b062e 0xac2004c0090499) (w 0x41144e1905700ce 0x5a021c001129e 0x13e835898302ee 0x35a44a883690159)) (q (w 0x2acc0218eeb138a 0x1d3c48a883115ba 0x13c4c18b5120d6 0x26004824d13d6) (w 0x265c84c90070c95 0x129400640438002 0x19c73f8d3b0a7a 0x1d3c48a88311566)))))) (q (q (q (q (q (w 0x250c5fd8938801b 0x172c3df800d1292 0xdc448a8add0296 0x105466e874f06de) (w 0x27ac20a80431266 0x38b47eb40439306 0x10543a789151566 0x844cc404f80ce)) (q (w 0x10544a8814f12d2 0x27ac4c180090086 0x35cc5cc4009849a 0x8600089811266) (w 0x2c7c21e83ed0149 0x223460c8bf910de 0x11473c84290996 0x2d443808953011e))) (q (q (w 0x2acc43e840f0042 0x1d2c48a891b160a 0x25cc49b89710826 0x198430c87131302) (w 0x400485690a92 0x2acc16c89b88043 0x1d3c02f8915135e 0x28844a7830500ce)) (q (w 0x343df40438002 0x274361814b001b 0xdc45828ab315ba 0x2e8466e891506de) (w 0x24fa022c933060a 0x24cc022894904ba 0x1162b480438086 0x253c4eb80a312cd)))) (q (q (q (w 0xffc737405f8002 0x25fc4ab893b133a 0x1d9c582805f0052 0x2d440418751122a) (w 0x278a022c569008a 0x245488880290fba 0x25044f48ba100bf 0x2430c8021008a)) (q (w 0x8bc79640218002 0x20c45df8de518d2 0x1d3c48a8b051566 0x28cc28e856913ae) (w 0x42644a7828300ce 0x430c89971442 0x2acc2b48030808b 0x337448a8371160a))) (q (q (w 0x105402289330e9e 0xc64c180210012 0x245455982d91fad 0x37ec4a780670e9e) (w 0x89c7eb40458002 0x19e3a78063922a 0x8420a8045009e 0x27ac00480311306)) (q (w 0x7443a74009849a 0x42c18cc313ae 0x105400581de8043 0x4010810f0063) (w 0x260c0049099200e 0x160c00440218002 0x41cc4ad8874808b 0x24cc3a88915160a))))) (q (q (q (q (w 0x217c1da9064809f 0x6dc005816919ba 0x70419782fa8017 0x24cc66e835106d2) (w 0x24022804f0016 0x2e01089331306 0x2452010c03120d5 0x15b40054031844e)) (q (w 0x2e00489830042 0x2405780630e95 0x11600089810016 0x19a027c001145d) (w 0x840058009015e 0x9344f58045009e 0x2e018874a8013 0xa246f790c11db9))) (q (q (w 0x41fc3df8d3b1d32 0x2b742408b050d52 0x251a010c74b122a 0x18f40488dff001a) (w 0x13ac01087410e86 0x2b742408ab30d52 0x2544182874b122a 0x260c0048001145e)) (q (w 0x24542758020801b 0x160c00640318eaa 0x66448a842c801b 0x275c6618a190c7a) (w 0x662022c001200e 0x172c0308add02da 0x1aa43d690f3122a 0x273c28d84130e96)))) (q (q (q (w 0x1c3c4e4406193e2 0x21f40108dc30a36 0x245448d8b051566 0x18431e874b0d52) (w 0x38440094045808a 0x22348598e3301ea 0x1c3c69d80230f72 0x2acc0cc887d0e8a)) (q (w 0x6140bf8187160a 0x1d2c60189151236 0x330c50c863d0027 0x430c871313ae) (w 0x103c2408a548047 0x2c145598add21e6 0x24543a086430c82 0x273c209874b0026))) (q (q (w 0x1c3c2b6893e8027 0x2c142758dc3060a 0x8456e8eeb1566 0x11448a891b10fa) (w 0x8c009874b0c7a 0x18640048983001a 0x17c3a540098e26 0x25cc00089e90c32)) (q (w 0x3bac11d40098012 0x2b7427588630902 0x932006cb051566 0x24404d40098012) (w 0x4e3a086430c82 0x24543a187450019 0x4c018400d8e9e 0x13c006c481001a)))))))) (q (q (q (q (q (w 0x24545598add1062 0x864c180138e9e 0x1ecc292402393d6 0xc62e1829b052e) (w 0x18f42b88d691d31 0x284c50d89510062 0x77c2118305009e 0x8c83584151306)) (q (w 0x32011c9eb0012 0x2454559883115ba 0xecc42f400d8e9e 0x185202fc1b702d2) (w 0x5fc14c89af00d2 0x2c140228d5d1c8e 0x2844661874b122a 0x18f44eb8305129e))) (q (q (w 0x253c02f80011432 0x41ac4c1830503be 0x840048023082a 0x17c00e40618002) (w 0x391c4d24025804a 0x391c49f405f928a 0xc46ff870f133a 0xa443e805f0b86)) (q (w 0x245448d8b051566 0xc14022874b0d52 0x260c0ef8061004a 0x8483584150046) (w 0x2612689eb0012 0x8420a842303bd 0x1b2c0ce40239306 0x43cc0cc8dc30d92)))) (q (q (q (w 0x330c513900704d6 0x43a5891513ae 0x3d2c709827c804b 0x1d2c48a80250052) (w 0xcc43978042804b 0x10540ef8e81004a 0x8c4c180090042 0x4c0a489828043)) (q (w 0x68c00940239306 0x8c0108983008a 0x22ec4dc896c8027 0x1d342dc891515ba) (w 0x25f43638013188e 0x41ac00089810012 0x41ac00640218026 0x27ac0098021009e))) (q (q (w 0x2600080090066 0x77c74080391361 0x4e0008032801b 0x1cd2004c0090499) (w 0x173a010c5130cfe 0x3d432c8d51042a 0x144c33f88d88047 0xc67eb8932804b)) (q (w 0x40a4511879b1499 0x25a43a68915160a 0xe64c18001145e 0x18643a691111229) (w 0x288c51780090a5e 0x10e0008983029e 0x28bc022cb711425 0x53c49980430002))))) (q (q (q (q (w 0x401c8a2f1452 0xa745eb88628073 0x2454014883a8087 0x28bc01c89830e9a) (w 0x16f461e40398002 0x444c524405f8d9a 0x1860c28e8f1bee 0x8fc6648cc10dfd)) (q (w 0x1c62031c7c711ea 0x26641418063035a 0x1efc03089691d02 0x3f1c4e286c70cc2) (w 0x1c4c01986192222 0x246c47f88310a5e 0x2b7436789131496 0x1d3448a80291362))) (q (q (w 0xe92019c001145e 0xb2c7878853023a 0x3a041338999104e 0x25a43a1823702c6) (w 0x3544636871f0cbe 0xcc25484ad1c46 0x1b3c3b889b106e2 0x2b7401488ff1496)) (q (w 0x245448d8913160a 0x1b1c623874d138a 0x260c01c8a2f1f8e 0xce00086610012) (w 0x18f459b8e09000d 0x24548888964800f 0x24cc643874d1d1e 0x2e0440d81fc8073)))) (q (q (q (w 0xe44c140618f7e 0xcc30c80090a5e 0x2a3c37d4039809e 0x218c3df800711da) (w 0x388c24085231066 0x2be431e8d5b15ba 0x26e42398b05030a 0x29ac40a869b0a5e)) (q (w 0x26c44898b3f1236 0x245450d89690052 0x13c01980090e9a 0x288a003c9830072) (w 0x1d3448a89832222 0x13c30c80090a5e 0x18e0198a1a8073 0x1b4c3b882150cb1))) (w 0xcf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(3,1013408883480141880),(4,1736884),(5,563016479982395416),(6,69822587350184746132381749),(7,959373385405841557),(9,1966304),(10,14943574136288721772588),(11,1053934679902060597),(12,72544072477968894795260057),(15,68008866511834724789567636),(16,77380144857966264375320777),(17,881445952584314585860524376125),(18,4888650045273899179627744626827432),(19,224855228514332),(20,229256563482677),(24,8389501018),(25,127005673594936),(26,77379554359465331914047647),(27,869297544567791780),(28,1053966019943407672),(29,6896259451301888551526920022597653),(31,574474001627499970123768660137),(32,72846082535912671397937305),(33,1032559564415918357106424848418),(34,8264704361503002419256),(38,5192893616666457114417263889784922),(39,124),(40,1765464386619269166),(41,116558635663509),(42,905329640121639065),(43,108210888596563415215185955),(45,8376838211446350210145322847739932),(47,4612231016110814240824),(48,4036581900696964979126647729511120528990240786),(49,98964167508024),(50,841827035144225535294028587026),(51,1711563579859943469),(54,29231214808626033813761762493379106541318495756306),(56,113262651236539),(61,12544348970109534642244),(66,887275654293684260),(70,56830784611920710303708419111967244316),(72,1531292598487629901),(74,8523323609692272779417),(79,7527140876318724554900),(85,8892375605648637223070),(90,8892371085555798565017),(91,11437945201585779294360),(93,381132203269586920405971937932700366839816),(94,117654254510171),(95,7416460412427028340857),(97,8523364149236348682423),(100,8634112120936322236466),(101,113949523324606703244640312),(102,8634040099083123630171),(104,218257487732787),(105,7527140876318724554773),(106,113945870626103323007836236),(112,4203995398484405489122272552489661380356964408),(116,8855391987229184974904),(117,4787230568707640663702781943931042),(118,124835942883499306549526587),(119,13909408017268712341533),(121,446469076539558807020939743597786644545559),(123,1071984270166646959),(124,7896035226495780937880),(126,58337681374402168229200029),(128,105563317805113),(129,130303403532450),(130,70124671222156655263391880),(132,1053968764762947620),(137,7140175732629590661422546061508639),(139,100066833408057),(144,28714792440736857998065692),(145,195728774242340),(146,554659404400850506356599685272),(149,9445818463007362638025),(151,227054654545955),(152,8855491114255044780088),(155,72544182798101381363826744),(157,126451219628070),(158,1013432525530710106),(162,4612231004564197171256),(165,208922913775708),(166,69521167552051121539555481),(167,132506923622569),(173,108206793779719254123012186),(174,29017651170518961222033452),(175,117661971996755),(181,886472674627851054566368518217),(183,869297544567791779),(184,4827745864268411458886455277199509),(185,102266259726501),(186,4464593996081776746537),(196,71335294317884045786644570),(202,102812726566997),(216,8744797139563191902377),(218,959367338091905177),(221,58337681405931764137058455),(223,208919759659100),(226,3210107309378928656412),(228,869295345543651365),(229,999920077112557658),(233,15386372540408009211938),(235,56219515165546692278157367),(236,185272138743826),(238,126451958251588),(240,15385147566807392395317),(242,1029997245882990746734183211032),(244,72844569826326987182211224),(246,1080992561550098488),(247,105564391546937),(248,1058464123825193155),(250,195720250761257),(252,62641958632215579374022155774168735772),(257,4746658321255195987923600290365594),(258,36573806482497116448415794),(261,12550381677),(262,1459212463790161989),(274,633898146676441610717519790248),(275,1878069770197835800),(277,130304477405357),(284,6369414459848786694579663816376346),(286,1612345298024710191),(287,11437481256048577101871),(289,72846082585455016682127541),(290,959370087005331609),(294,120),(295,462804125310120418611111156828288617480210),(296,8892371085555194585254),(301,50476453439590549953232918),(304,8892344068356080853173),(311,4827797864399374831678445520765096),(312,14021128846213328314451),(322,126456387420262),(327,72846082607973014214877320),(335,869297544567824553),(337,881445951772531728233001189404),(339,64684541958910216168997015),(346,864783497633407033),(355,1603340847549063235),(356,886396200846194710691126198302),(359,128651250049116),(363,970648358126779305362058788894),(368,4612127421224354021426),(371,446469076539516715548336027138915521732631),(372,633898146602650122576448626857),(373,596758131887785350791488250025),(375,72846488553457669969150128),(378,22971952030670855738851349),(380,100065759666233),(381,72846082535912671599206553),(382,138553499222109),(384,64382458077957500022628501),(387,1769983380348567580),(397,1711496509650378811),(400,633898146454499650953439420466),(404,4612231012810131701805),(408,8671010164367865340073),(414,26297014565956549695709207),(415,959378883769442473),(416,1540281106178498585),(429,22971509232235398490660882),(435,132507192090782),(441,22971952030670855738851356),(443,14362042451),(463,105565331324985),(468,7424248313858473830319408588374083),(470,60819442209413351824545827444327039011),(471,8265010640367020851259),(475,128108541313192),(485,131957033337000),(488,106663500767381),(491,123159531028632),(493,123159665246360),(494,77379554490089513994952863),(495,1135039063197188132),(496,141304157438144),(499,123159665344664),(504,123159665344712),(506,14757800630218742456355),(509,128451984265228652957433923),(510,4888617854601231513186226014847169),(512,67707963429699097655279797),(516,5192893613644031880424195819307160),(522,12215287865),(525,8523359633541422145688),(528,927847638392807574),(529,1040442027794686121),(530,873797844385079445),(531,105565599539261),(536,1612347497383583817),(541,1080992568866160840),(549,113813212455002),(551,122609976598618),(554,129206509461594),(556,123709890928730),(558,123709890863194),(560,123709890469978),(562,123710025162842),(563,123710025097306),(566,70126220865768382243831944),(567,123710024704090),(568,1711506412569894965),(569,15101239382),(572,122609976328282),(575,66527702081572),(576,208915598319661),(578,112713566543962),(581,121510330343514),(583,121510330736730),(590,138554170097755),(592,1085496718383702214),(600,126039814691591342772396085),(601,8892389116999288594608),(602,264950301715306199639514374199),(603,563016481123295317),(607,9445818464106941358256),(614,37783396384897299118514232),(618,3357681261968605069340),(622,16107151469),(626,77380144799410671515336794),(628,123709890592858),(633,923349535719407706),(636,8892407130847639511201),(638,105565331071033),(662,208915598368813),(672,9445818463005819003055),(677,93694961127440391994794022),(683,106115154436265),(685,1044962119492493475),(773,123710025162926),(777,64079857656638373778096279),(793,8892344059559786389657),(804,10920972421984172711944),(827,126035128889809657284673589),(847,1603350193733214249),(855,1044962119425368233),(884,138554371817629),(917,77380144655275690619691168),(919,1040449723704877209),(940,72846488539946320928448670),(954,64987621986560912378994857),(957,113812339941562),(960,563016479982395465),(968,132506654990537),(974,213859441066002),(976,216058464321554),(977,8523323609692205654185),(980,220457182003228),(982,544986138151632969),(986,3547457),(987,227055728476210),(991,213310356422684),(993,217708402933788),(995,222656205258780),(998,2878034374362090684444),(1002,72844901930781155104465056),(1018,3514649),(1027,3514711),(1033,138552692973661),(1034,3481897),(1037,3186987),(1038,596759038729728511354462388382),(1053,737338),(1056,8892393616748611903657),(1059,72846562344937562891100349),(1060,3416379),(1062,3416411),(1073,229254751731762),(1077,3252549),(1086,3481929),(1087,3514697),(1089,3187019),(1093,1711436585461309485),(1111,37782916823597878075867209),(1112,131405465510039),(1114,7527140877419041595548),(1118,455617247277708161600534552596),(1123,3514721),(1129,126951526295940548000292908),(1139,3416427),(1151,3481969),(1157,1612415122651021382),(1163,1540282755446284355),(1168,1603407919570575428),(1169,195728774242372),(1177,15704498285),(1233,102814538612760),(1244,1531994),(1253,8892402623947866644649),(1254,1603340848153141321),(1278,54500619694765224065958981640206401561),(1279,36572699497683416791547923),(1308,215509513912350),(1317,3383607),(1318,1925178),(1324,216059135492124),(1328,93695551328666912121307177),(1329,93694961032856553415655449),(1330,3481957),(1333,3481959),(1334,1085494516138827945),(1344,112163139592373),(1345,195720318345252),(1347,3383655),(1351,1540287703517159503),(1352,1040449724912951465),(1355,108211478892380371997573199),(1358,544992184458739750),(1359,544996034964029478),(1362,4464440851152175808532),(1364,195719982514212),(1365,1711436584387829820),(1368,12544794894100998979709),(1369,3416405),(1371,544986138151632964),(1376,3514709),(1379,27918278712),(1386,869299193969549462),(1387,33249260510082084213694514),(1390,3416445),(1393,563016480049299512),(1398,1711436584052072507),(1404,1603350194404778020),(1405,25569468472),(1406,3449209),(1407,116556621914203),(1408,1878069771338784859),(1410,3416421),(1414,1040432131384615062),(1417,869297544769233046),(1419,1612349146651091017),(1429,12765583798754507153434),(1434,1711436585461358651),(1437,4058770141606545268804),(1439,3383639),(1447,1085495069049020623),(1448,1085496718316200105),(1449,3407993),(1450,3121273),(1465,968387181864665239),(1467,869299193969451174),(1482,12618036868861838114889),(1499,208915598762044),(1500,873798943896756375),(1515,213860850753570),(1516,1603350193397932105),(1525,8855491066420986871864),(1532,1071983718196240547),(1534,66527702040612),(1537,544989436686442532),(1542,1531277205727518793),(1543,13577312605488510672937),(1544,12617996332616565317657),(1555,66527702114372),(1557,4464526443738177142804),(1561,13208364209366475661353),(1566,563016481123303480),(1567,208919893876844),(1570,68727597834332),(1571,563016481458847800),(1576,12617996334815924117529),(1580,33249260510085932840009801),(1581,12618036865013211799574),(1587,58337681405927365620785305),(1588,1531274456545697812),(1589,13135162770849029660757),(1592,1891580569482674205),(1600,1540340484101824594),(1603,15705358435),(1610,8633941019887496151101),(1619,14020606465495427686492),(1624,72846562326919315621159088),(1628,123156108107928),(1631,1711436585126076507),(1638,113812272791734),(1643,1711436584387518493),(1644,132507057873052),(1646,563016481123041336),(1657,819747501359702073),(1659,959372835851509917),(1662,11437260581316170539046),(1664,1540282755714834454),(1669,22971951954095916701679640),(1671,27505866598602031528951835),(1685,1711436583582261277),(1691,218259165700130),(1693,213860716535842),(1697,1040453574143320214),(1699,1711436584387567645),(1704,195719647174733),(1707,1540282755446382614),(1709,886454532439454422123831173156),(1711,8523364145387386757278),(1715,16913350765),(1716,14363033683),(1737,12618036865013413126166),(1738,6166585413865649138679527527186440),(1750,77380144857966262831554733),(1758,11437233557518980341782),(1761,229253677752355),(1783,3136257265096450080786),(1787,26106159122),(1789,1085496718316462281),(1794,68727597793340),(1797,88255385108873683681992741),(1798,14021056788617881100317),(1803,126035128795221419316699191),(1804,544994384287301682),(1806,68727597662268),(1807,33070154573203964195338958588485237834499903291426),(1808,4464503924089967542294),(1814,1531292598890307604),(1815,1711436583985127484),(1819,1878054926387961875),(1834,99135717566478937183559705),(1843,1711436583984922653),(1846,12618036870511374032969),(1852,6815701749346197538292087801585689),(1858,2804202359321729925138),(1868,66527030820914),(1893,869298094457921684),(1901,195721459228708),(1905,14228717637),(1906,1711436585125814331),(1915,1711436585058967643),(1916,101167216959525),(1920,959372836119945369),(1934,103912238424172),(1936,11476992165),(1947,14020088499305101926459),(1948,11437247068867953737750),(1954,195720318345284),(1956,102265051635863),(1973,963877533245440151),(1976,1711436585058967637),(1978,9298154414233064259749),(1979,873798943896707223),(1980,102265185853589),(1995,4464548965035050205204),(2001,9445818460807668277424),(2004,1040435979809628329),(2005,1711471770639016027),(2006,22971509232241996432949276),(2007,132507192058014),(2008,113262651236535),(2010,1085494516742807721),(2011,1040437629076971670),(2016,990909029164458135),(2027,1925210),(2028,1612347497383321641),(2031,1765453939111059511),(2046,824258248953856148),(2050,756688308402659385),(2053,869298094457921700),(2055,1080981572541087827),(2064,1711473419906547771),(2065,7121267470700773654676),(2066,72846562344933714600403120),(2067,1711496516295360637),(2070,1693459025222631545),(2071,138554573144173),(2074,1711499815500619836),(2081,963883583378350277),(2085,72846488535439421625344175),(2101,105565196853305),(2102,1878102211830980715),(2103,14020660535082456973498),(2106,105565600006207),(2111,1603350193397997645),(2135,72846082535912671397879968),(2140,1477241706377764937),(2143,7932973756138441334953),(2161,896339318498755681022972084266),(2167,881451091072499805440369197074),(2182,22972025817643301749407765),(2184,15385147566257502584885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2440934 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd44ec83671395 0x266416483170866 0x370c54b83410506 0x1e4c0e385230f6e) (w 0x246c535863d04f6 0x11cc3aa8913167e 0x24563857912a2 0x260c0318039000e)) (q (w 0x11c2003c0391fae 0x260c4e28029149a 0x1d3448a8add0073 0x1e000804f000e) (w 0x444401482851361 0x14bc30c874d122a 0x3d426a815c80d3 0x2be43b88d5102fe))) (q (q (w 0x2c143638c470cee 0x1d3448a8add0902 0x260c0348a290c7a 0x24297804f000e) (w 0x2a72003c6190066 0x1d9c00b40698a96 0x1f0c06883ed217e 0x5e14189990756)) (q (w 0x1be36885c71879 0x105c0bf84311c3d 0x248c32c8cbf07e6 0x14bc5268d671446) (w 0xa448d8a6b11ce 0x1f1c41087c310d6 0x335c03780271112 0x218c5828add00ce)))) (q (q (q (w 0x431e874d122a 0x18f40c28d5a80e7 0x8fc0d3813a80fb 0x65c37c8a9e80ff) (w 0xeac3b38b771446 0x1f44b4807f1332 0x29ac40a801700e6 0x19c4898a4b1236)) (q (w 0xa44d8863d160a 0x1d3448a8add19ae 0x5fc021401780de 0x1d9c6b386590ee2) (w 0x1bc3df801713f6 0xa450989b119ae 0x2c1456e80671306 0x18c31e874d122a))) (q (q (w 0x1c0198009009e 0xe451740078002 0x1c3a6891515ba 0x1b4c18340078002) (w 0xce0008966802f 0xf8201cc001129d 0x437440438002 0x1ce000906e80c7)) (q (w 0xf7a03ec001205d 0x46b340838002 0x2260008812810f 0x3dd2047c00105f9) (w 0x425840938002 0x6000849c812f 0xfa204cc0070499 0x26e3c984e51f62))))) (q (q (q (q (w 0x2764e88aa51291 0x440d086490cd1 0x277a051c43313fa 0xc144a840a58b66) (w 0x260c04c80090ace 0x11147d890be8153 0x2a412640ad8882 0x2c61b18e668153)) (q (w 0x27ec0148e6d1075 0x13c50d8a1313b2 0x1d2c48a8913167e 0x78410580968053) (w 0x251c3a5863d122a 0x24014857d0072 0x260c04c83050152 0x15e40044029849a))) (q (q (w 0x25c88889a28153 0x2d4c18280390c32 0x26405480090a5e 0x277a004c9830052) (w 0xa665f876f0b72 0x1c20a800d1305 0x26126804f0012 0x1a006c81b0471)) (q (w 0x1e126800920d6 0x16fc3df8d0f0019 0xa5400340098b7a 0x2b740188ee4801b) (w 0x2662d98a12812f 0x41b451140a995c6 0x3f5c060c0070173 0x31e0038311018b)))) (q (q (q (w 0x10740f88fb10ee9 0xc040608007067e 0x2a41a882bd138a 0x1d3448a8311018e) (w 0x2a47eb40cf800e 0x26c477283591266 0x1d3448a8add019e 0x34618780c4819f)) (q (w 0x5340da40d7800e 0x34dc2d140d9800e 0x1444358057041a 0x2aa400b87c310e2) (w 0x11fc6ad85b300de 0x286c50989690c7a 0x24544268b050a92 0x115c48d8a6b102a))) (q (q (w 0x22f44ec40518a5e 0x1644a8896900a2 0xd8415d82bd02f2 0x26c4054835106c6) (w 0x24544e2830f01ae 0x1c06780d90e9a 0x245404b89b080a3 0xd6405480510e9a)) (q (w 0x14602780511362 0x1d3402bc0c51229 0xeb204bc0070646 0x1f0c3e38d3711ea) (w 0x1bc77b807f10c6 0x284c31e828b0e26 0xd8c50d89990026 0x29ac56e80a906c2)))))) (q (q (q (q (q (w 0x24544898a4b1236 0x26c44e280970e9a 0x159c065409780a2 0x1441df90750e9a) (w 0x25e04b89b106b2 0x298452c84d71fbd 0x1bc6a3869f1866 0x25a4485863d0516)) (q (w 0x26c450d89991426 0x292c48d8a6b15ba 0x1d3448a8b051226 0x1584028804f012e) (w 0x25e22a84f080a3 0x8f44ec90b90df5 0x18f421480ad0cc6 0x1a341b3881c8153))) (q (q (w 0x11e42af83d7014e 0x2ada062c00702b6 0x3e5c005812f0076 0x23bc05480c50a3a) (w 0x52c03386b5002e 0x351c7b8863d187a 0x26c4047871304f6 0x286c4f580131426)) (q (w 0x2acc56e887d14d6 0x245448d8913160a 0x5e2ab80510e9a 0x26c404781451389) (w 0x1aa00bc051002e 0x30ac55b82930076 0x7e43f0812f10c6 0x18f483f8d470f52)))) (q (q (q (w 0x26c44b4808f0d3e 0x152450d89eb1426 0x2b74559891300a2 0x5c3a68915160a) (w 0x3b200bc04f001a 0x57420687bf04e2 0x30f43b88f4506c6 0x18f456e80671226)) (q (w 0xee3a68915160a 0x24cc035c3670e75 0x16e401d40a98d6a 0x2454582907f187a) (w 0x2a201dc63d0e9a 0x9843c9830f006a 0xa4c03240c5800e 0x16e44a8812f10c6))) (q (q (w 0xec018856d0a3a 0x2b7403389eb1362 0x24544898b051566 0x1864028863d0e9a) (w 0x1740324017802e 0x14742dc8e2d025e 0x13c00b8a1a80bb 0x23dc1d68d3a802f)) (q (w 0x9c3df807f10c6 0x351c037828b00ce 0x266431e8f710e26 0x27ac0098a131362) (w 0x2c1400b80511436 0x246c535891515ba 0x9e3a789131496 0x5f472a81d91cf1))))) (q (q (q (q (w 0x38bc17a8e2c80cb 0xf74054407f801a 0xc8c13d828f009a 0x13600387931266) (w 0x300c026806512d1 0x27647718951003a 0x147423285690ada 0x28a471b886310fa)) (q (w 0x1b1c36889151236 0x18f401d828b0e9a 0x286c4f589b11332 0x9c30c801700a2) (w 0xd240368cfc804f 0x1ed40338bb7068e 0x2b744248e371496 0x244c48f80ef160a))) (q (q (w 0xa2c170874d122a 0x27144cc863d06b2 0x14450d89eb1362 0x5c027802720ea) (w 0x9e11584e8802f 0x284c03780d51fad 0x2454187906d1446 0x245201dc0070e9a)) (q (w 0x136003874d01a2 0x25a42ba80a313b1 0x1c4c30c89fb04f6 0x1aa028c57912a2) (w 0xd045478051006a 0x9842bc8cd912a2 0xc3c67b89fb0f26 0x7243b84051800e)))) (q (q (q (w 0x14451486c715f2 0x41b4511803b009a 0x205456e863d061e 0x2cfc48d8a6b10fa) (w 0x1d3448a8b051226 0x136003801713f6 0x174241843507f5 0x93c44180ed1242)) (q (w 0xa4c3df8def152e 0x4bc3db907f1a56 0x27ec0268d6913d6 0x2b745358b3f00ce) (w 0x246c4898b051566 0x5c31e874d122a 0x13650d800d1362 0x202c70580311505))) (q (q (w 0x148c03481a517ae 0x2b744318a4b00ce 0x1d3448a8913160a 0x26c44cc863d0516) (w 0x13400b8a1b13f6 0x1e72026c04f001a 0xea43df80518526 0x16fc47a8863025e)) (q (w 0x3f5c00a8523151e 0x246c535801713f6 0x5146a88913167e 0xd645db831b166a) (w 0x2b7403389b1138a 0x1d3448a8b050c7a 0x56027804d1436 0x3ec200bc09d12c9))))))) (q (q (q (q (q (q (w 0x55c230824309ca 0x1c3c9830f0056 0x1367bc81ca8057 0x34032c06706e5) (w 0x267c4e6899c80d3 0x1c83689a880d7 0x2762df806880db 0x28e003831101f1)) (q (w 0x1e440c982210249 0xc3c2ad86af2016 0x2a600380b50cfe 0x1ad44998701108d) (w 0xd445408cdd0a1e 0x2a6003867f0152 0x1efa065c0151332 0x38845eb874100ce))) (q (q (w 0x25a403784290336 0x2c14380814f0cea 0x244c5258f39032e 0x1d3c48a8add1a8e) (w 0x1aac2698a38819f 0xca419d8a590d4e 0x288c2e387710c7e 0x351c067814b1266)) (q (w 0x298c6de8a130746 0x27ec065808b0516 0x239c52589b112a2 0x1d3c48a891315ba) (w 0x19fc05480bf0ac6 0x1082054c007002a 0xa43098d43089e 0x2d46fd8a911266)))) (q (q (q (w 0x1c33f830f0ab6 0x110c5dc84208053 0x156c25087910156 0x2ae003867f061e) (w 0xf9a065c6af000d 0x245456e80b50052 0x2b7481340298e9e 0x37ec067c74f122a)) (q (w 0x36e05480d1802a 0x27ac0448d691c2d 0x1d3c48a8a131332 0x2a401480db1362) (w 0x11a41124029802a 0x1c045a884a101ee 0x40844d840a98cfe 0x2b7405480db9266))) (q (q (w 0x10c00a874f122a 0x38401840438052 0x27140378ee506b2 0x245456e90751426) (w 0x158c054c74f1362 0x2a406880290086 0x4aa014c0290086 0x184c15d84210206)) (q (w 0x19fc187855b016a 0x24cc66e8351000e 0x1e4c21185750156 0x1dba021c029002a) (w 0x3f5c01086b515fe 0x863c985750e02 0x1c4e584f9215d 0x54c23784088153))))) (q (q (q (q (w 0x130c23640ab8f26 0x9cc13c802f007a 0x3ebc3ac8cb100c6 0x2bfc05540638cfe) (w 0xd44054801b00c6 0x24cc0a58cdd0b5a 0x245456e80210ad2 0x10c05f85750e9e)) (q (w 0x6e00380150052 0x1c0db831104a1 0xbbc012826e8043 0x3f5c57f876f0d6a) (w 0x19fc38084a101ee 0x36c2ba80210a26 0xa43a7891515ba 0x2da010c01b002a))) (q (q (w 0x292c01080290ad2 0x160c00d874f1226 0x109c66e401b8052 0x9657f8c3c8043) (w 0x4a014caff1fad 0x3a2021c01b0aea 0x18e0218fd70036 0x36f4166888b0241)) (q (w 0xa2c62885550b7e 0x148c623805f0116 0x27ec51489511332 0x292c48a8add1362) (w 0x17e3a68913167e 0x32a054c5690025 0xa4c6f740ab8d0e 0x287409b8e19025e)))) (q (q (q (w 0x386205bc9e5201e 0x35a44f590ef0526 0xd8405b89691446 0x40d407a80ab00da) (w 0xc3c58289330296 0x245456e89130152 0x6c03180430e9e 0x33a036c007002a)) (q (w 0x18fc0eb40a98ad2 0x27ec51189eb1332 0x10c031806d0152 0x8400d84dc8087) (w 0x12cc28a401b8086 0x9ec2b08b4f05de 0x22f44a840218d02 0x10e0bc89d912d2))) (q (q (w 0xd4415e82bb00b2 0xc3c2b080990ee6 0x18e00385670036 0x3f5c2d985611425) (w 0x19440be81d280db 0x1f0c3e3882d1b2a 0x1b4414583630022 0x27644b4899912a2)) (q (w 0x246c10c88151362 0x1d343b9876f122a 0x1b42b38713077e 0x5400d802100c6) (w 0x112010cafb1fae 0x8435a80458ac2 0x16e405240219fae 0x16e43d689d880c7)))))) (q (q (q (q (q (w 0x6c036c9eb0a3a 0xbaa010cfd70042 0x1aca052c0070d02 0x804017800f091a) (w 0x106c8258dad2046 0x1c043c9857904c2 0xbe003830f19ee 0xec59580471bed)) (q (w 0x27ec3698d0111a6 0x32fc2d980bd13b2 0x2b744268b3f1426 0x1d3448a891315fa) (w 0xbc010801b1fae 0xee00a80a50042 0x188c14581131a15 0x27ec4cc86d318a2))) (q (q (w 0x2f4638806f1362 0x3f5c5098cbf0b66 0x292c48a8add15fa 0x24744638913167e) (w 0x36f405d40478e9a 0xd0400885fd154a 0x148c1458c110116 0x25a44fd899912a2)) (q (w 0x18642bc89b113b2 0x292c59f87f5008e 0x3f5c3a68913123a 0x540528021077e) (w 0xee01d80118036 0x27ac771807b13f5 0x1be48a8ab3008f 0x3f5c00d803b0ea2)))) (q (q (q (w 0x3b2c00840218042 0x1b5c5408cd900f2 0x1ad401280070042 0x4a008cfd70042) (w 0xee00880218ac2 0x4401d80e91fad 0x8040da80a28077 0xb424486b302e6)) (q (w 0x1e8c2ab833f0e16 0x17a016c0070362 0x447eb80130af2 0x1bc00a803b005a) (w 0xec00d874d1fae 0xd4402182ba80f3 0x1dc51486c70ee2 0xc3c2ad902300b2))) (q (q (w 0x543a6891515ba 0x4400d80790796 0x3c0402f4043800e 0x28a4363877106a2) (w 0x245456e8fd70086 0x1c01d80110e9a 0x1d340378fd68023 0x4601d801b0022)) (q (w 0x26c44e28f371425 0x1d3448a8add0ac2 0x267a01dc0111fae 0x27aa021c99d0f02) (w 0xec02189c5099a 0xee0088fd70036 0x16f43df80510011 0x16641fd40098b7e))))) (q (q (q (q (w 0x1904203842b122e 0x148c369812f0012 0x27ec0a283591dca 0x2cfc4d889c513b2) (w 0x246c4898add1092 0x1a6c00d874d122a 0x2601d80111fae 0x1d3c48a8b050245)) (q (w 0x1a0413d81f302f2 0x7400480150646 0x1a2008c0070036 0x3d44d4863f1aa2) (w 0x56499814b0ee2 0x27444a488bd12c9 0x3b2c0bc80591db6 0x76003830f2016))) (q (q (w 0x3a1402c804b1549 0x12b420388630a8e 0x3b6c31f828b080a 0x288c4a889991246) (w 0x5400e89d912d2 0x443a68915160a 0x16b41a880f50ace 0x24cc00d814b0ee2)) (q (w 0xee57d83bf0012 0x1dc41a88f010021 0x24cc3a6891515ba 0x72008c0070012) (w 0x712021c007048a 0x3b6c0ba84ad02fa 0x27ec4cc89691246 0x3d41b080431446)))) (q (q (q (w 0x337461e801506a2 0x24545828add077e 0x6c00489330ea2 0x2008c03b0022) (w 0x3b8c49140018012 0x1d3448a8b050077 0x4600880090036 0x1d3448a8add2041)) (q (w 0x26c400880091266 0x26cc4e689b48023 0x1dc464a806b06b2 0x12e4998b0515ba) (w 0x1a028c0110025 0x12b40f6405f867e 0x30f4028861902ba 0xefc00a83611266))) (q (q (w 0x1d3448a8b0515ba 0x14bc008800917d6 0xecc6af40018002 0xc3c16f8ad50abe) (w 0x1463098015800e 0x24000801b0261 0x245456e80730022 0x600480110e9a)) (q (w 0x261d784790029 0x25a000c001009d 0x2240a540118e06 0x142c0088a1316aa) (w 0x11e42af80a7007a 0x4605685570ac6 0x5635a8b55197d 0x6e28587030e71)))))))) (q (q (q (q (q (q (q (w 0x1a60038b730841 0x5616780150035 0x2acc56e852d00b9 0x277c3a589151226) (w 0x158c0318951002a 0x9ec34685710022 0x2452008c55700d2 0x3b2a00ac74b018e)) (q (w 0x52c1a8870302e2 0x155c03485b31556 0x30344f5401b800e 0x54509801b13b2) (w 0x1d2c48a8ab315ba 0x2452008c9b10022 0x25a200ac74b01ae 0x27aa00dc951061a))) (q (q (w 0x6c05780d9044e 0x4400a874b122a 0x15c3a540118002 0xd6a02bc00105ca) (w 0x19c71b853f20fe 0x266477189eb0c7a 0x2b745598a1b011e 0x2c42b3800d160a)) (q (w 0x15c3a5891515ba 0x417c80af017e 0x4600380111362 0x622018c0310ee1) (w 0x6ec01e405799b2 0x100c21f84211f62 0x151c18084850aae 0x1c19f848f083e)))) (q (q (q (w 0x3c2428402807b 0x4140f4846b035e 0x107c2a3803d0572 0xcfc247827b0d1a) (w 0x18f406a403d800e 0x188450d89fb0956 0x284c05e85b31602 0x1d2c48a891d118e)) (q (w 0x200ac011002a 0x6940e2405d85f2 0x199c74c806717b2 0x10cc6a3828b0c7a) (w 0x26c4509899913f6 0x2b7453589d91436 0x1d2c48a891b160a 0x54008805d017e))) (q (q (w 0x45c0004011800e 0x17645a8006802b 0x3d2476583cd15a9 0x17422581cb00a6) (w 0x1c015827b0136 0x11740698c6880a7 0x158401580530b5a 0x155c034860b0ada)) (q (w 0x14744574053800e 0x195c46a8ac100a6 0x27ac77189d90c7a 0x158406285691436) (w 0x9ec008800105ca 0x14c2b682f880a7 0x6a029c0110002 0x14c00880010ada))))) (q (q (q (q (w 0x26c22e8a8080a7 0x1c13d815905f6 0x176015805c80c7 0x101448a80570171) (w 0x15e00381dd0e96 0x3de40d984f30395 0x10140bc854703d2 0x41728f451506)) (q (w 0x12e4026854680d3 0x198c37590250986 0x10cc03488cd150e 0xcfc04d862f13b2) (w 0xd41308459007a 0xb94031827b0f26 0xd6003863d0002 0x17400082e500ad))) (q (q (w 0x9ec062802b04c2 0x210401380070022 0x1c00082e50022 0x9c77181dc804f) (w 0x14c50d89fb006a 0x9e008827b018a 0x286c4ec88af13d5 0x14c02a857902be)) (q (w 0x9c008827b018a 0x96c0f4402b800e 0xb1c1488179067a 0x18f458288630cb2) (w 0xb9c62d40358866 0xd443c88a50682 0x336451186f70df2 0x1c4c17286eb204a)))) (q (q (q (w 0x2544291827b0c32 0x118a01aca1b0866 0x316c44780b30a0a 0xa4443f88070f42) (w 0x238420385fd0526 0x2c5c59d8c5915ae 0x127c4ec8433006a 0xb9467b833f0aea)) (q (w 0x18f413086190e26 0x1c4a88a1b0a46 0xd425b89ea806b 0x9c01589b113f6) (w 0x14c0088001018a 0x12d4511402784f6 0x26644fd89d91ad2 0x150466c8a1b1362))) (q (q (w 0xff42f8846f077a 0xe14540845d0a22 0x2fc2bc863305f6 0x443c9800105ca) (w 0xbe4003802700a6 0x812015c0270002 0x26644fd89d90516 0x14c05f8a1b1362)) (q (w 0xbe4003802b004e 0x4f2013c001004e 0x9e4020402b88ce 0x18ec22e84e91502) (w 0x1e4c0ac872b0056 0x6c015c00704c2 0x9c008800105ca 0xd60138001022e)))))) (q (q (q (q (q (w 0x79201ec5830021 0x27ac02383211566 0xedc50d89fb13b2 0x1e4c0578579007a) (w 0x4401a802700a6 0x13c00080270036 0x245456e80308023 0x1c12283510e96)) (q (w 0x9e00880010202 0x2bb2018c1010001 0x2b744d889c5011e 0xd6008874b122a) (w 0x3eac1224027804e 0x245456e80311426 0x9c00880070e96 0x402013c04f006a))) (q (q (w 0x400880270af2 0x9c2b681008063 0x3ca01ac0010022 0x18f45ca8a97047a) (w 0x35a44f584331b26 0x21f430c89fb13b2 0x244c59f891b14d6 0x2bc2c18a1b0e96)) (q (w 0xc40e380270e26 0x440008101006a 0x13f4008800103de 0xe2008c0010022) (w 0x6a013c033061a 0xfa018cfb50ace 0xce3408a9104f6 0xc34050800b0011)))) (q (q (q (w 0x26c44b4801b13d6 0x40188033009e 0x3f5c04340098022 0x9141a887711556) (w 0x2acc56e8ab1000e 0x6c05a874b122a 0x247da804f1426 0x142004c0110002)) (q (w 0x1c1c228860917f2 0x15b42b080330186 0x30fc00e4031800e 0xba00ec027010e) (w 0x2c1456e801d19b2 0x15e467b874b122a 0x240188fb50aea 0x1c008800105ca))) (q (q (w 0x124c6d680ea803b 0x1094226867119b2 0x1e4c16f801f00ea 0x1c1c0ac8fb504c2) (w 0x13c200fc007012a 0x355c22684930be2 0x98400f80811eee 0x417280950e0e)) (q (w 0x320416f401f800e 0xec00f81bd17f2 0x225c44e8b3f14ca 0x2540158707008e) (w 0x6c6b489eb016a 0xc47da804f13f6 0x4400082e50012 0x29b40f74009803a))))) (q (q (q (q (w 0x400482e50022 0x288c7718c268013 0x1542b3814f010e 0x2417c80070022) (w 0x142439c401d8002 0x7408b401f8e0e 0xbe200ec0090002 0x1c0048001017e)) (q (w 0x12f425d8400804f 0x333407e402b800e 0xac04f851502aa 0x122a015c00700ee) (w 0x319c096810b019a 0x54403b8a81013e 0x1014200402f800e 0x288c0668c27091e))) (q (q (w 0x3ebc0038933005e 0x6c4052802b0e72 0x9c027827b0d02 0x1c004801d0022) (w 0xbe400e802707e2 0xff2013c0010012 0x12fc7d18faf0266 0x18cc17d8a810a22)) (q (w 0x9ec34080550af2 0x9c17c80070f26 0x24008800105ca 0x2400a4011803a) (w 0x2427e40118022 0x4c004c0010022 0x27640b58a288023 0x2c1443e8a6b1436)))) (q (q (q (w 0x27ac3a589151236 0x1542b6857913f6 0xd043e64013800e 0x222c37a86f30162) (w 0x27645148fd7162e 0x127c4a88a1b0876 0x29ac56e856113f6 0x24544898b3f1236)) (q (w 0x15d44d880130e96 0x1c004833f0022 0x2c146354013809e 0x13c4f5874b122a) (w 0x19c02d40158ad2 0x28a457c863d0122 0x2c144898e0d1436 0x1d2c48a8add1566))) (q (q (w 0x27ec027800d0a36 0x4c4f58015003b 0x440e380091362 0x42bc82f88027) (w 0x381404140158022 0xaf47fe835102f2 0x3e47b5807d07a2 0xb942b08579005a)) (q (w 0x3edc00880090002 0x1c0098fa90766 0xae198803a804f 0xac01d80471fad) (w 0x1d2c48a8ab3160a 0x13c01380130156 0xa8a00ac0150027 0x24541b185cb160a))))))) (q (q (q (q (q (q (w 0x1b1c3a58e05188a 0x26c44f58ee31452 0x15400a81c70012 0xbe40278007001a) (w 0x42009c0010026 0x400d80158af2 0x160c01d40278026 0x12dc48a8fd7160a)) (q (w 0x27ac51486c70e96 0x440048027009e 0x4e00980010036 0x27ac008856d0039) (w 0x540e380091362 0x9140498fc08023 0x329a00ac007036a 0x2b74009804b0052))) (q (q (w 0x13c004874b122a 0x22c433d9043002a 0x6dc7d48b0d0ef6 0x24008872f0032) (w 0x4c27e80070026 0x400981010002 0x6000801303de 0x1c7028ef917f9)) (q (w 0x464dc80008013 0x33746a880f500c9 0xce4499814b190e 0x24545828add0002) (w 0x27aa009c00d0e9a 0x1d9c000400b8016 0x2acc56e807e802b 0x2b7404c81be8033)))) (q (q (q (w 0x44000874b122a 0x2bc2be800a8037 0x15e4036400b8022 0x13c005801b0022) (w 0x7618880068017 0x1a013c323000d 0xaf4003402986f2 0xb616080068057)) (q (w 0x1a017c30f000d 0x3ea400340318faa 0xd658680068067 0x3eb201cc00d06e5) (w 0xa7c003403b801a 0xfe0d88006807b 0x1a007c00f000d 0xdc0034041a016))) (q (q (w 0x11e0b78006806f 0xa8a003c2e9000d 0x54499400d801a 0xc665c80308097) (w 0xdc0bc80150211 0x2201bc04b0002 0x321c0258009803a 0xfd40b38862809b)) (q (w 0x19c6a8803b0f52 0x1dc407a8b050cb2 0xe7c48a8c3d15ba 0x71c005804d205a) (w 0xdc2a4804b0a5e 0xe7c022404d990e 0x54643804d0012 0x116025800b006e))))) (q (q (q (q (w 0x21ac0028457082d 0x19643e1803b07b6 0x14bc0058067001a 0x171c61e877101ea) (w 0xe7c61e8c871426 0x40b448a8b0515ba 0xddc01140058016 0x59c3db80050c32)) (q (w 0x354403386590076 0x2c1456e877101ea 0x40b461e89151226 0x321c297800b073e) (w 0x71c00a8c870012 0x1601b80450096 0x1edc291859b21c5 0x19c01d816702ca))) (q (q (w 0x262df85bd0cb2 0x245410c84af0031 0xce43a58e1d156e 0x1dbc28e85b90002) (w 0x1d2c48a8add0b72 0x52c0ca89ea801b 0x43a5891515ba 0x1600a80050033)) (q (w 0x1400582b50025 0x52c2de809c8027 0x381448a8b0515ba 0x24cc00083390e96) (w 0xefc011c015190e 0x2a9420b40378022 0x18406480030092 0x288c0be8fd91a6e)))) (q (q (q (w 0x1644b48a1b12a2 0x1f0c016865710d6 0x5e458288e714d6 0x16f42df835106d6) (w 0x33745fe89151236 0xad40098751187a 0x419c852f006e 0x321c49980050016)) (q (w 0x42001c011002a 0x401401240138046 0x2c00880030026 0xe00a8933000a) (w 0x1c43c980310405 0x9ec01f801f000e 0x1a04023805f007a 0x1600080290016))) (q (q (w 0x282c003c1f50071 0x26e465f85bd12d2 0x2c1456e814b01ea 0xce43a58e05122a) (w 0x1449983bf0002 0x5a009c003002a 0x25244f989910116 0xe410a8edb0016)) (q (w 0x2b740a580f50b7a 0xce43a58915160a 0x5e4998e050002 0x5c02c80850a8d) (w 0x442de8039042a 0x52c67985ad01ea 0x24545828add0086 0x15d42b0874b1c0a)))))) (q (q (q (q (w 0x5449980050026 0xefc001800b0672 0x26e2002c0010052 0x41df89eb001a) (w 0xd040464005800a 0x25444cc89fb0012 0x16f41cf89c506d6 0x2cfc0a580cb0b7e)) (q (w 0x2c1456e88e71496 0x1d2c48a89131c0a 0x1a04008801b0ac2 0x14001800b038e) (w 0x42006c0151266 0x3415a8c3d0132 0x5449980050016 0x4a00bc5750027))) (q (q (w 0x1c4de40138ac2 0x44344ff400792b2 0x101c70c817d1d0a 0x288c49185231db6) (w 0x25a44a889d913f6 0x5c009800706d6 0x1dc407a80110b7a 0x30f448a8b0515ba)) (q (w 0xce400682b50e9a 0x24cc002800b0002 0x2bfc0084005802a 0x1400c400d8296) (w 0x4e0108005802a 0x3dac0078f1d0055 0xd401980a3076a 0x3e0058001003a)))) (q (q (q (w 0x9c3a580c11229 0x18fc0044017802a 0x2c1456e88e71446 0x40b461e89151226) (w 0x4c0078017073e 0x24cc001800b038e 0xa9a001c011002a 0x1041d58b131e42)) (q (w 0x2c0008029005e 0x148c1a082d68013 0x27ec5118a29181e 0xdac52c896912a2) (w 0x2c1447f8b3f000e 0x246c48985bf0b7a 0x1d3461e8beb122a 0x2c0008339056a))) (q (q (w 0x4400a8933000a 0x19a003c0130006 0x18fc01c8b0515ba 0x288c48a85bf0b7a) (w 0x33cc3a68c3d17d6 0x4c00383bf0012 0x5449980110006 0x1400580010672)) (w 0x2b7400a800c8003 0x13c000874b122a 0x49a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h63 h64 h108 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1051 u69 69),Z4136,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R Z2408 u63 63)⟩,⟨⟨Z474,Z3660,Z474,Z474⟩,(R Z1213 u72 72),(R Z1875 u5 5),Z2680⟩,⟨⟨(R u70 Z673 70),Z3830,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R Z2033 u8 8),Z2833⟩,⟨⟨Z856,Z4061,Z856,Z856⟩,Z1514,(R u108 Z2266 108),Z3301⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3524,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1742 u66 66) u114 114),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z510,Z3715,Z510,Z510⟩,Z1277,(R u6 Z1909 6),Z2712⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,(R u57 Z2074 57),Z2887⟩,⟨⟨Z905,Z4080,Z905,Z905⟩,Z1545,Z2294,Z3319⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3577,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,Z1774,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u108 Z557 108),Z3759,(R u108 Z557 108),(R u108 Z557 108)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1949 70),(R u50 Z2760 50)⟩,⟨⟨Z749,Z4021,Z749,Z749⟩,Z1434,(R u108 Z2154 108),(R u57 Z2926 57)⟩,⟨⟨(R Z945 u67 67),Z4099,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1595,Z2340,Z3373⟩⟩,⟨⟨⟨Z431,Z3619,Z431,Z431⟩,Z1176,(R (R Z1823 u44 44) u52 52),Z2594⟩,⟨⟨(R Z630 u69 69),Z3791,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1373 u123 123),(R u71 Z1993 71),Z2794⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,Z1490,(R u108 Z2250 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z984,Z4117,Z984,Z984⟩,Z1634,Z2366,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1060 6),Z4141,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,Z2413⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,(R u57 Z1226 57),Z1881,Z2690⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,Z2040,Z2839⟩,⟨⟨(R Z866 u2 2),Z4065,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1522,(R u108 Z2270 108),Z3305⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),(R (R Z4164 u63 63) u127 127),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R u108 Z2462 108)⟩,⟨⟨(R Z522 u67 67),Z3721,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1291 u58 58),(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u57 Z2081 57),Z2893⟩,⟨⟨(R Z919 u3 3),Z4085,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1560 u63 63),(R Z2302 u61 61),Z3327⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3591,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),Z1780,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3763,Z574,Z574⟩,Z1336,(R u7 Z1962 7),(R u50 Z2765 50)⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,(R Z1451 u61 61),Z2170,Z3052⟩,⟨⟨Z952,Z4103,Z952,Z952⟩,(R Z1613 u64 64),Z2345,Z3380⟩⟩,⟨⟨⟨Z440,Z3632,Z440,Z440⟩,(R Z1186 u8 8),(R u108 Z1830 108),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R u71 Z2000 71),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z804 1),(R (R Z4047 u63 63) u127 127),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u108 Z2254 108),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z998,Z4121,Z998,Z998⟩,Z1638,Z2371,Z3425⟩⟩⟩,⟨⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨(R u6 Z1071 6),Z4145,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 Z1705 50),(R Z2429 u127 127)⟩,⟨⟨(R Z495 u3 3),Z3691,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1234 57),Z1889,(R Z2694 u114 114)⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1403,Z2051,(R Z2858 u127 127)⟩,⟨⟨Z882,Z4072,Z882,Z882⟩,Z1531,(R u108 Z2274 108),Z3309⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3564,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1113 7),Z1752,(R u108 Z2472 108)⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,(R Z1295 u58 58),(R u6 Z1925 6),(R u125 Z2735 125)⟩,⟨⟨(R u71 Z730 71),Z3879,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,Z2122,Z2901⟩,⟨⟨Z928,(R (R Z4089 u63 63) u127 127),Z928,Z928⟩,Z1565,Z2331,Z3335⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3603,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1789,(R u50 Z2548 50)⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,(R Z1347 u59 59),(R u7 Z1971 7),(R u50 Z2770 50)⟩,⟨⟨Z771,(R (R Z4031 u63 63) u127 127),Z771,Z771⟩,Z1481,(R Z2192 u44 44),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z974 u52 52),Z4108,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1618,Z2353,Z3386⟩⟩,⟨⟨⟨Z453,Z3644,Z453,Z453⟩,Z1196,(R u108 Z1839 108),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3821,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,Z2005,Z2810⟩,⟨⟨(R u65 Z821 65),Z4051,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R u108 Z2258 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1002,Z4126,Z1002,Z1002⟩,(R u1 Z1647 1),Z2382,Z3434⟩⟩⟩,⟨⟨⟨⟨Z187,Z3515,Z187,Z187⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,Z2435⟩,⟨⟨Z503,Z3708,Z503,Z503⟩,Z1271,(R Z1901 u69 69),(R Z2699 u114 114)⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R Z2063 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z899,(R (R Z4076 u63 63) u127 127),Z899,Z899⟩,Z1536,Z2278,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R Z1768 u3 3),(R u108 Z2479 108)⟩,⟨⟨(R Z551 u44 44),Z3749,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R u70 Z1941 70),Z2755⟩,⟨⟨Z742,Z4017,Z742,Z742⟩,Z1428,(R (R Z2138 u44 44) u58 58),Z2908⟩,⟨⟨Z935,Z4093,Z935,Z935⟩,(R Z1583 u127 127),Z2335,Z3351⟩⟩,⟨⟨⟨Z421,Z3613,Z421,Z421⟩,Z1168,Z1800,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R Z604 u5 5),Z3784,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u7 Z1978 7),Z2783⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,Z1485,(R u108 Z2201 108),(R u108 Z3097 108)⟩,⟨⟨Z978,(R (R Z4112 u63 63) u127 127),Z978,Z978⟩,Z1624,Z2359,Z3403⟩⟩,⟨⟨⟨Z466,Z3653,Z466,Z466⟩,Z1204,Z1860,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,Z2019,Z2819⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,Z1508,(R u108 Z2262 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1019,Z4130,Z1019,Z1019⟩,(R u1 Z1659 1),Z2387,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z477,Z3661,Z477,Z477⟩,(R u57 Z1220 57),(R Z1876 u5 5),Z2681⟩,⟨⟨(R u70 Z674 70),Z3831,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R Z2034 u8 8),Z2835⟩,⟨⟨(R u50 Z858 50),(R (R Z4062 u63 63) u127 127),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1518,(R u108 Z2267 108),Z3302⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3531,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),(R (R Z4161 u63 63) u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1743 u66 66) u114 114),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,Z1280,(R u6 Z1912 6),Z2713⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2076 57),Z2888⟩,⟨⟨Z907,Z4081,Z907,Z907⟩,Z1546,(R Z2297 u61 61),Z3320⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3578,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),Z1775,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u108 Z560 108),Z3760,(R u108 Z560 108),(R u108 Z560 108)⟩,(R Z1321 u122 122),(R u70 Z1950 70),Z2761⟩,⟨⟨Z751,Z4022,Z751,Z751⟩,Z1439,(R u108 Z2156 108),(R u57 Z2927 57)⟩,⟨⟨(R Z947 u67 67),Z4100,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1609 u64 64),Z2341,Z3375⟩⟩,⟨⟨⟨Z433,Z3620,Z433,Z433⟩,Z1178,(R (R Z1824 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3792,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R u108 Z2251 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z986,Z4118,Z986,Z986⟩,Z1635,Z2367,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1063 6),Z4142,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1699 50),Z2415⟩,⟨⟨Z484,Z3682,Z484,Z484⟩,(R u57 Z1229 57),Z1883,Z2691⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,Z1394,Z2043,Z2844⟩,⟨⟨Z872,Z4066,Z872,Z872⟩,Z1523,(R u108 Z2271 108),Z3306⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3547,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4165,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,(R u108 Z2466 108)⟩,⟨⟨(R Z524 u67 67),Z3722,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1292 u58 58),(R u6 Z1921 6),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u57 Z2083 57),Z2894⟩,⟨⟨(R Z921 u3 3),Z4086,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1561,(R Z2324 u105 105),Z3328⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z1783,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3764,Z580,Z580⟩,(R Z1344 u59 59),(R u7 Z1965 7),(R u50 Z2766 50)⟩,⟨⟨(R Z760 u8 8),Z4028,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1452 u61 61),Z2185,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z962,Z4104,Z962,Z962⟩,Z1615,Z2346,Z3382⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3635,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1187 u8 8),(R u108 Z1834 108),Z2627⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z806 1),Z4048,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u108 Z2255 108),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z999,(R (R Z4122 u63 63) u127 127),Z999,Z999⟩,Z1639,Z2372,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3510,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1073 6),(R (R Z4146 u63 63) u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u50 Z1707 50),(R Z2431 u127 127)⟩,⟨⟨(R Z496 u3 3),Z3696,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1235 57),Z1890,(R Z2695 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,Z2054,Z2859⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4073,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1532,(R u108 Z2275 108),Z3310⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3566,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),Z1754,(R u108 Z2473 108)⟩,⟨⟨Z535,Z3737,Z535,Z535⟩,Z1306,(R u70 Z1935 70),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,Z2124,Z2904⟩,⟨⟨Z929,Z4090,Z929,Z929⟩,Z1566,Z2332,Z3337⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3606,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R Z1794 u67 67),(R u50 Z2551 50)⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,Z1353,(R u7 Z1974 7),(R u50 Z2771 50)⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,Z1482,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4109,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1619,Z2356,Z3388⟩⟩,⟨⟨⟨Z457,Z3645,Z457,Z457⟩,Z1198,(R u108 Z1842 108),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,Z2011,Z2812⟩,⟨⟨(R u65 Z824 65),Z4052,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R u108 Z2259 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z1003,Z4127,Z1003,Z1003⟩,(R u1 Z1649 1),Z2383,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3517,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1079,(R (R Z4157 u63 63) u127 127),Z1079,Z1079⟩,Z1721,Z2437⟩,⟨⟨Z504,Z3710,Z504,Z504⟩,Z1272,(R Z1902 u69 69),Z2700⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,(R u57 Z2067 57),(R Z2882 u52 52)⟩,⟨⟨Z900,Z4077,Z900,Z900⟩,Z1537,Z2281,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3572,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R Z1769 u3 3),Z2485⟩,⟨⟨(R Z552 u44 44),Z3750,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),Z2757⟩,⟨⟨Z743,Z4018,Z743,Z743⟩,Z1430,(R (R Z2140 u44 44) u58 58),Z2909⟩,⟨⟨Z937,Z4094,Z937,Z937⟩,(R Z1584 u127 127),Z2336,Z3352⟩⟩,⟨⟨⟨Z424,Z3614,Z424,Z424⟩,Z1170,Z1803,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z607,Z3786,Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),Z1979,Z2787⟩,⟨⟨(R Z786 u72 72),Z4036,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1486,(R u108 Z2203 108),(R u108 Z3098 108)⟩,⟨⟨Z979,Z4113,Z979,Z979⟩,Z1627,Z2360,Z3410⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3654,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1207,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,Z2022,(R Z2830 u63 63)⟩,⟨⟨Z847,Z4058,Z847,Z847⟩,Z1511,(R u108 Z2263 108),(R u125 Z3186 125)⟩,⟨⟨Z1022,(R (R Z4131 u63 63) u127 127),Z1022,Z1022⟩,Z1661,Z2389,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3473,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2410⟩,⟨⟨Z478,Z3663,Z478,Z478⟩,(R u57 Z1223 57),Z1879,Z2682⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R Z2035 u8 8),Z2836⟩,⟨⟨(R u50 Z860 50),Z4063,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1519,(R u108 Z2268 108),Z3303⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3539,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4162,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1744 u66 66) u114 114),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z516,Z3718,Z516,Z516⟩,Z1283,(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u57 Z2078 57),Z2889⟩,⟨⟨Z913,Z4082,Z913,Z913⟩,(R Z1558 u63 63),(R Z2299 u61 61),Z3321⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),Z1777,(R u57 Z2499 57)⟩,⟨⟨(R u108 Z566 108),Z3761,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1322,(R u70 Z1951 70),Z2762⟩,⟨⟨Z752,Z4024,Z752,Z752⟩,Z1440,(R u108 Z2158 108),(R u57 Z2928 57)⟩,⟨⟨(R Z950 u67 67),(R (R Z4101 u63 63) u127 127),(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1610 u64 64),Z2342,Z3376⟩⟩,⟨⟨⟨Z434,Z3627,Z434,Z434⟩,Z1181,(R (R Z1825 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z633,Z3801,Z633,Z633⟩,Z1375,(R u71 Z1997 71),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z798 1),Z4043,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,(R u108 Z2252 108),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z988,Z4119,Z988,Z988⟩,Z1636,Z2368,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1067 6),Z4143,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1701 50),Z2419⟩,⟨⟨Z490,Z3689,Z490,Z490⟩,(R u57 Z1231 57),Z1884,Z2692⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,Z1395,Z2045,Z2845⟩,⟨⟨Z873,Z4069,Z873,Z873⟩,Z1525,(R u108 Z2272 108),Z3307⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,(R (R Z4166 u63 63) u127 127),Z1105,Z1105⟩,Z1749,(R u108 Z2467 108)⟩,⟨⟨(R Z526 u67 67),Z3724,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1293 u58 58),(R u6 Z1923 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2086,Z2896⟩,⟨⟨Z925,Z4087,Z925,Z925⟩,Z1562,Z2329,Z3331⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3596,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z1784,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2767⟩,⟨⟨(R Z763 u8 8),Z4029,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1453 u61 61),Z2188,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z963,Z4105,Z963,Z963⟩,Z1616,Z2348,Z3384⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3641,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1190,(R u108 Z1836 108),Z2630⟩,⟨⟨(R u6 Z647 6),Z3818,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,(R u71 Z2003 71),Z2807⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R u108 Z2256 108),Z3158⟩,⟨⟨Z1000,Z4123,Z1000,Z1000⟩,Z1640,Z2374,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3512,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u50 Z1710 50),(R Z2433 u127 127)⟩,⟨⟨(R Z500 u3 3),Z3703,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1269,Z1892,(R Z2696 u114 114)⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R Z2059 u72 72),Z2862⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4074,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1534,Z2276,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3568,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),Z1760,(R u108 Z2474 108)⟩,⟨⟨Z538,Z3739,Z538,Z538⟩,Z1307,(R u70 Z1938 70),Z2753⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,Z1421,Z2126,Z2906⟩,⟨⟨Z931,Z4091,Z931,Z931⟩,Z1572,Z2333,Z3339⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R Z1796 u67 67),(R u50 Z2560 50)⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,(R u7 Z1976 7),Z2781⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,Z1483,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4110,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1620,Z2357,Z3390⟩⟩,⟨⟨⟨Z459,Z3651,Z459,Z459⟩,Z1200,Z1848,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,Z2013,Z2813⟩,⟨⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R u108 Z2260 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1004,Z4128,Z1004,Z1004⟩,(R u1 Z1650 1),Z2384,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3519,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1086 70),Z4158,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2444⟩,⟨⟨Z506,Z3712,Z506,Z506⟩,Z1274,(R Z1904 u69 69),Z2707⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z902,Z4078,Z902,Z902⟩,Z1539,Z2283,Z3317⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3574,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),(R Z1772 u3 3),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1946 70),(R u50 Z2758 50)⟩,⟨⟨Z745,Z4019,Z745,Z745⟩,Z1431,(R (R Z2141 u44 44) u58 58),Z2910⟩,⟨⟨Z939,Z4097,Z939,Z939⟩,(R Z1586 u127 127),Z2337,Z3353⟩⟩,⟨⟨⟨Z425,Z3615,Z425,Z425⟩,Z1172,(R (R Z1820 u44 44) u52 52),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3787,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),Z2788⟩,⟨⟨(R Z787 u72 72),Z4037,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1487,(R u108 Z2205 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z980,Z4114,Z980,Z980⟩,Z1628,Z2361,Z3412⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3656,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1210 u72 72),Z1869,Z2678⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,Z2025,(R Z2831 u63 63)⟩,⟨⟨(R u50 Z849 50),Z4059,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1512,(R u108 Z2264 108),(R u125 Z3193 125)⟩,⟨⟨(R Z1025 u5 5),Z4132,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2393,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3483,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1057,(R (R Z4139 u63 63) u127 127),Z1057,Z1057⟩,(R u50 Z1696 50),Z2412⟩,⟨⟨Z480,Z3666,Z480,Z480⟩,(R u57 Z1225 57),Z1880,Z2683⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,Z2038,Z2838⟩,⟨⟨(R u50 Z863 50),Z4064,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1520,(R u108 Z2269 108),Z3304⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3545,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1100 70),Z4163,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1745 u66 66) u114 114),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z519,Z3719,Z519,Z519⟩,Z1286,(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u57 Z2080 57),Z2892⟩,⟨⟨Z916,Z4084,Z916,Z916⟩,(R Z1559 u63 63),(R Z2300 u61 61),Z3323⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),Z1778,(R u57 Z2502 57)⟩,⟨⟨(R u108 Z569 108),Z3762,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1330,Z1952,(R u50 Z2764 50)⟩,⟨⟨Z755,Z4026,Z755,Z755⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z951,Z4102,Z951,Z951⟩,(R Z1612 u64 64),Z2343,Z3378⟩⟩,⟨⟨⟨Z437,Z3629,Z437,Z437⟩,(R Z1184 u8 8),Z1828,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3803,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1376,(R u71 Z1999 71),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,(R u108 Z2253 108),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z990,Z4120,Z990,Z990⟩,Z1637,Z2369,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3501,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1069 6),Z4144,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2421⟩,⟨⟨Z493,Z3690,Z493,Z493⟩,(R u57 Z1232 57),Z1886,Z2693⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1402,Z2049,(R Z2856 u127 127)⟩,⟨⟨Z876,Z4071,Z876,Z876⟩,Z1526,(R u108 Z2273 108),Z3308⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3563,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1110,(R (R Z4167 u63 63) u127 127),Z1110,Z1110⟩,Z1751,(R u108 Z2468 108)⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,(R Z1294 u58 58),(R u6 Z1924 6),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z729 71),Z3878,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2117,Z2898⟩,⟨⟨Z926,Z4088,Z926,Z926⟩,Z1563,Z2330,Z3333⟩⟩,⟨⟨⟨Z391,Z3602,Z391,Z391⟩,(R u71 Z1152 71),Z1786,(R u50 Z2547 50)⟩,⟨⟨Z592,Z3776,Z592,Z592⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2768⟩,⟨⟨Z769,Z4030,Z769,Z769⟩,(R Z1475 u89 89),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4107,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1617,Z2351,Z3385⟩⟩,⟨⟨⟨Z450,Z3642,Z450,Z450⟩,Z1194,Z1837,Z2639⟩,⟨⟨(R u6 Z648 6),Z3820,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,(R u71 Z2004 71),Z2809⟩,⟨⟨Z814,Z4050,Z814,Z814⟩,Z1499,(R u108 Z2257 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1001,Z4124,Z1001,Z1001⟩,(R u1 Z1644 1),Z2377,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3514,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1076 6),Z4154,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1715 u2 2),(R Z2434 u127 127)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,Z1270,(R Z1900 u69 69),(R Z2697 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R Z2062 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z898,Z4075,Z898,Z898⟩,Z1535,Z2277,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1763,Z2476⟩,⟨⟨(R Z550 u44 44),Z3746,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1309,(R u70 Z1940 70),(R u50 Z2754 50)⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,Z1426,Z2135,Z2907⟩,⟨⟨Z933,Z4092,Z933,Z933⟩,(R Z1582 u127 127),Z2334,Z3341⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3611,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1163,Z1799,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,(R u7 Z1977 7),Z2782⟩,⟨⟨Z781,Z4034,Z781,Z781⟩,Z1484,(R (R Z2195 u44 44) u59 59),(R u108 Z3095 108)⟩,⟨⟨(R Z977 u52 52),Z4111,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1621,Z2358,Z3401⟩⟩,⟨⟨⟨Z463,Z3652,Z463,Z463⟩,Z1202,Z1852,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z656,Z3825,Z656,Z656⟩,Z1384,Z2016,Z2818⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4055,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1507,(R u108 Z2261 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1013,Z4129,Z1013,Z1013⟩,(R u1 Z1653 1),Z2386,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3522,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1089 70),Z4159,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2450⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,Z1275,Z1905,Z2710⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z903,Z4079,Z903,Z903⟩,Z1540,Z2289,Z3318⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3575,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),Z1773,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z554,Z3758,Z554,Z554⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1947 70),(R u50 Z2759 50)⟩,⟨⟨Z746,Z4020,Z746,Z746⟩,Z1433,(R (R Z2143 u44 44) u58 58),Z2911⟩,⟨⟨Z942,Z4098,Z942,Z942⟩,Z1587,Z2339,Z3372⟩⟩,⟨⟨⟨Z428,Z3616,Z428,Z428⟩,Z1174,(R Z1821 u44 44),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3789,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),Z2793⟩,⟨⟨(R Z789 u72 72),Z4038,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1488,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z981,Z4115,Z981,Z981⟩,Z1629,Z2362,Z3415⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3658,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1212 u72 72),(R Z1874 u5 5),Z2679⟩,⟨⟨(R u70 Z670 70),Z3829,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,Z2028,(R Z2832 u63 63)⟩,⟨⟨(R u50 Z854 50),Z4060,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1513,(R u108 Z2265 108),(R Z3210 u122 122)⟩,⟨⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2395,Z3456⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
