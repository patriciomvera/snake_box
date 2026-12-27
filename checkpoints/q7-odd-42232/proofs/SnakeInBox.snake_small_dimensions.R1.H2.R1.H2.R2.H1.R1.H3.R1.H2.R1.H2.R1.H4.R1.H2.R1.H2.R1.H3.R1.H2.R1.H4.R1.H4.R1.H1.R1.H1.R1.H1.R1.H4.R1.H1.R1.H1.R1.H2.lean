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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 3020251173) (lf 1035941177416278210) (lf 62129454243913)) (node (node (lf 1237015) (lf 1638472) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 7449731147) (lf 7584210991)) (node (lf 10805813397) (lf 1548349) (lf 52232641372183) (lf 8389492796)) (node (lf 99517413499043) (lf 106115691421873) (lf 6510338135) (lf 3309861))) (node (node (node (lf 368669) (lf 102266661453876) (lf 368669) (lf 368669)) (lf 15906349229) (lf 936859236700815496) (lf 132506789159081)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 53331750412361) (lf 1080995317913796782)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 423388948615282762) (lf 141304224686305)) (node (lf 96218610196643) (lf 5570601027) (lf 122610245099679) (lf 3211583))) (node (node (node (lf 3422724115) (lf 1490998) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 981897982156300482) (lf 495455339820105770)) (node (node (lf 84122774184073) (lf 136354475212896) (lf 84122774184073) (lf 84122774184073)) (lf 104465886920854) (lf 132505178579145) (lf 132507191877809)) (node (lf 10625612834976808796184) (lf 9298023808194401697948) (lf 51133398294557) (lf 3260675)) (node (lf 26940786647049) (lf 1459212463857246274) (lf 141302345474257) (lf 3178833))) (node (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 14027432139) (lf 132507057873101)) (node (lf 981871590655615122) (lf 35737953443865) (lf 1744981) (lf 6577340466)) (node (lf 6644080675) (lf 106115691405495) (lf 139103053766869) (lf 3326223)) (node (lf 1044931881915941000) (lf 56630687883331) (lf 61029808365639) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 57729796874311) (lf 66528037642313)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14027448523) (lf 7449960495)) (node (lf 14832345237) (lf 68723839311931) (lf 51682885550102) (lf 16980484285)) (node (lf 98967590600869) (lf 141300197744817) (lf 6376087639) (lf 3162411))) (node (node (node (lf 1679517) (lf 119858847760436) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 1044949476249731208) (lf 1080992019110232232)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680295) (lf 62127843418185) (lf 1974385)) (node (lf 10671579287) (lf 139101174472891) (lf 423388398255423514) (lf 141303956250817)) (node (lf 127005338443943) (lf 6644359235) (lf 1008928926440472734) (lf 3350935))) (node (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 1053962173398212802) (lf 131407411765419)) (node (node (lf 87971199107220) (lf 1966192) (lf 87971199107220) (lf 87971199107220)) (lf 66524279136309) (lf 1080978823360118984) (lf 141303419314385)) (node (lf 123705863954585) (lf 35738356244535) (lf 68725987057749) (lf 3227913)) (node (lf 3837174995301750325256) (lf 117111747322053) (lf 1013431976714698912) (lf 3342685))) (node (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 14027432133) (lf 139104396091597)) (node (lf 1946378261) (lf 94298575369917379513745432) (lf 50583239802900) (lf 2097401)) (node (lf 3615787041520735256611) (lf 106115691372703) (lf 123709890928797) (lf 3277077)) (node (lf 10994736874783114616866) (lf 12027736550504854511682) (lf 495453140528185382) (lf 98966247473176)))) (node (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 468418346611146760) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 1736788) (lf 47832446984211) (lf 47832446984211)) (lf 270246767524986900) (lf 13893198023) (lf 132507192090855)) (node (lf 4228128799) (lf 68723570860077) (lf 14430027926) (lf 901182)) (node (lf 30239724216359) (lf 869299194305052832) (lf 6376054815) (lf 3178801))) (node (node (node (lf 647215) (lf 128654940913716) (lf 647215) (lf 647215)) (lf 7449468971) (lf 58829979607107) (lf 61030211084363)) (node (node (lf 963870386419851410) (lf 128657491050586) (lf 963870386419851410) (lf 963870386419851410)) (lf 279253966913945622) (lf 12396716465226540220488) (lf 508967238012370992)) (node (lf 14966579351) (lf 106115557138605) (lf 999920078253801626) (lf 1157563659344281792)) (node (lf 127005875298467) (lf 13624713411) (lf 53332622934096) (lf 3342661))) (node (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 6241755211) (lf 62129722712141)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 6107603027) (lf 9445818464107210014896)) (node (lf 123708011454621) (lf 4362592303) (lf 68725718556749) (lf 3260685)) (node (lf 97318121808009) (lf 116561924366530) (lf 1153045214430625952) (lf 3342687))) (node (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (lf 864788446912544936) (lf 15906480325) (lf 1080994218401956012)) (node (lf 4093911069) (lf 34638710399003) (lf 14765695172) (lf 2072763)) (node (lf 93469629776035) (lf 860289795624386718) (lf 139103053717661) (lf 3195163)) (node (lf 102815948431523) (lf 118211393167559) (lf 131407143297191) (lf 116558433779736)))) (node (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 136353669906516) (lf 87421443301523) (lf 87421443301523)) (lf 103915996881045) (lf 16040714439) (lf 132507192058031)) (node (lf 6375596059) (lf 68723839311917) (lf 52233044189259) (lf 7382745150)) (node (lf 56628540203047) (lf 1153027620231053472) (lf 123710025195679) (lf 3178809))) (node (node (node (lf 1695919) (lf 105565330604086) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 120410416455883) (lf 61030076801099)) (node (node (lf 252215324504653832) (lf 1835104) (lf 252215324504653832) (lf 252215324504653832)) (lf 12752183462) (lf 123709085573321) (lf 132507192107185)) (node (lf 53328528793625) (lf 139101174472861) (lf 68725987057755) (lf 3187075)) (node (lf 1035927981128999074) (lf 46734143692867) (lf 53332488618016) (lf 3342663))) (node (node (node (lf 46730922074131) (lf 1523770) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 7315529805) (lf 68727060930637)) (node (node (lf 10404224882845128286226) (lf 138554169589866) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 5839151171) (lf 9445818463007429755056)) (node (lf 1008911880453079196) (lf 4228341791) (lf 123709890977997) (lf 3211535)) (node (lf 1044931881915957412) (lf 56629748359235) (lf 7181459523) (lf 3342701))) (node (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 5436465223) (lf 7584211051)) (node (lf 6241624093) (lf 279256166205571098) (lf 1761367) (lf 138554170359994)) (node (lf 1315075283132653602) (lf 292768064666533936) (lf 9298167940976408625308) (lf 3211553)) (node (lf 1053937981860438178) (lf 127007486173379) (lf 127558852591782) (lf 126454038577176))))) (node (node (node (node (node (lf 548883) (lf 98967321215016) (lf 548883) (lf 548883)) (lf 4094009387) (lf 1035945575865442498) (lf 62129454243881)) (node (node (lf 17044108140563) (lf 126457259802696) (lf 17044108140563) (lf 17044108140563)) (lf 3959840803) (lf 6375989319) (lf 7449960551)) (node (lf 12684894365) (lf 35738222026805) (lf 51682885648454) (lf 8389361724)) (node (lf 99517413531813) (lf 106115691421857) (lf 53332690001951) (lf 3162407))) (node (node (node (lf 630829) (lf 105565196386356) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 62127843434569) (lf 1080995317913600174)) (node (lf 10805829783) (lf 106115557187765) (lf 423388948615282714) (lf 141304224686273)) (node (lf 100616656707747) (lf 6644342851) (lf 1008928926708973774) (lf 3244351))) (node (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 1053955576194228418) (lf 495455339819909162)) (node (node (lf 88520954912905) (lf 138553498501216) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558581) (lf 132506252353741) (lf 141303419347177)) (node (lf 10625756950164884652056) (lf 9298023808194401632412) (lf 68725718605901) (lf 3293443)) (node (lf 2066251531580122365960) (lf 112713432342723) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 13758980293) (lf 132507057873069)) (node (lf 981886983818403986) (lf 66524816023593) (lf 51132995624981) (lf 2039929)) (node (lf 2886000675) (lf 106115691405487) (lf 121510733455517) (lf 3178773)) (node (lf 58827831894059) (lf 56630687948871) (lf 495453140528414790) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 44535120453641) (lf 66528037642281)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 14027448519) (lf 7449927759)) (node (lf 14832607389) (lf 33539064504365) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 1368103) (lf 141300197744801) (lf 6376087631) (lf 3195179))) (node (node (node (lf 1679533) (lf 123157382692916) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 1663051) (lf 1117020816129196200)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 62128917192781) (lf 62129856946257)) (node (lf 12819095707) (lf 103916399665325) (lf 14967087323) (lf 141303956119745)) (node (lf 127005875314855) (lf 5570650179) (lf 1004422578034032798) (lf 3178821))) (node (node (node (lf 3025491222364862709779) (lf 138550679928886) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 84122707067016) (lf 2031736) (lf 84122707067016) (lf 84122707067016)) (lf 35737953558569) (lf 1080987069898670284) (lf 141303419314353)) (node (lf 123708011454623) (lf 4362592315) (lf 53332555767837) (lf 3178765)) (node (lf 3837174995301750308872) (lf 954875284611965122) (lf 1153045214564941984) (lf 3211615))) (node (node (node (lf 117108257235091) (lf 119859653066816) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 14832771277) (lf 139104396091565)) (node (lf 4093878299) (lf 1531963) (lf 46734747664404) (lf 2040040)) (node (lf 11208532131) (lf 105015911309487) (lf 139103322218701) (lf 3227927)) (node (lf 96218878664867) (lf 113812943986883) (lf 495452590436827174) (lf 100065759117336)))) (node (node (node (node (lf 40134926082057) (lf 1376296) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 10256632915856673923090) (lf 126458065109076) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 252230719546621972) (lf 14966972619) (lf 132507192090831)) (node (lf 6375612447) (lf 68723570860061) (lf 122060220711062) (lf 770110)) (node (lf 56628003282983) (lf 1153027620231151792) (lf 105784551419033653416149022) (lf 3211569))) (node (node (node (lf 148439304618014) (lf 131953475846196) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 12175256455500821782594) (lf 61030211084331)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 252231819058266134) (lf 12396716473473078771788) (lf 508966138500743216)) (node (lf 14966841503) (lf 106115557138589) (lf 1810525) (lf 1157563659344150720)) (node (lf 127005875364007) (lf 13624729795) (lf 53332622934048) (lf 3162439))) (node (node (node (lf 84672462880915) (lf 117660227125306) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688745) (lf 7315497035) (lf 62129722712109)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 5704933443) (lf 8892402629997261095088)) (node (lf 123708011454617) (lf 4362592287) (lf 68725718556701) (lf 3293453)) (node (lf 128104984289445) (lf 116561924391109) (lf 7181492323) (lf 3228003))) (node (node (node (lf 99516339658901) (lf 128655746220096) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 15906611405) (lf 1135037413930401964)) (node (lf 6241394717) (lf 34638576115739) (lf 14765695124) (lf 1925339)) (node (lf 1351717) (lf 1581121) (lf 8265136760400524181660) (lf 3244315)) (node (lf 129204227498147) (lf 127007486189767) (lf 130857454854342) (lf 117657945423896)))) (node (node (node (node (lf 11275534473) (lf 136350717116456) (lf 11275534473) (lf 11275534473)) (lf 15906250925) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 12617949348) (lf 16040845519) (lf 131407411994831)) (node (lf 4228112407) (lf 68723839311901) (lf 52233044189211) (lf 141304224751857)) (node (lf 10846928735012546469922) (lf 1153027620096835744) (lf 123710025162959) (lf 3309881))) (node (node (node (lf 13825851550) (lf 116560447045686) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 252219172996694024) (lf 126458870415456) (lf 252219172996694024) (lf 252219172996694024)) (lf 12752183446) (lf 132505178595529) (lf 141303419363561)) (node (lf 53328528777241) (lf 139100905971885) (lf 53332555816989) (lf 3195139)) (node (lf 1035927981531652258) (lf 46734412128323) (lf 123710025212113) (lf 3162443))) (node (node (node (lf 46732801122323) (lf 126456320278586) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681343016) (lf 6241755205) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 136355548954736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 5839151123) (lf 811091)) (node (lf 1335331) (lf 4228309039) (lf 139103322218715) (lf 3244303)) (node (lf 8560081976655523119240) (lf 47834058006599) (lf 7181459491) (lf 3285391))) (node (node (node (lf 810733705035423890) (lf 116561655005256) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187619) (lf 6376005711) (lf 7584211047)) (node (lf 10805813403) (lf 270248416591036442) (lf 52232641470535) (lf 2072701)) (node (lf 1315079681447600162) (lf 292768064666533920) (lf 1826911) (lf 3277089)) (node (lf 1053944579064430763) (lf 127008023044291) (lf 130857387475110) (lf 128653061865496))))) (node (node (node (node (node (lf 548899) (lf 100066832859176) (lf 548899) (lf 548899)) (lf 7315234859) (lf 1646665) (lf 66527500755017)) (node (node (lf 30238247673875) (lf 128656283091016) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 7449731143) (lf 61030076833839)) (node (lf 14832378013) (lf 35738222026797) (lf 51682885648406) (lf 17249050861)) (node (lf 94569275629730) (lf 141300197744829) (lf 6510338127) (lf 3227943))) (node (node (node (lf 147339658756124) (lf 116560312827956) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 1044945627757707400) (lf 1117024664621465800)) (node (node (lf 100615985488019) (lf 128657222615126) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 62128917192783) (lf 1080995317645164718)) (node (lf 12819112095) (lf 106115557187757) (lf 423388948615217178) (lf 141304224555201)) (node (lf 127004935774371) (lf 5033746499) (lf 1008928926708973726) (lf 3277119))) (node (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 1053962173398221003) (lf 486447590205374506)) (node (node (lf 720660063086346376) (lf 1884262) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 132506252353737) (lf 132507057856689)) (node (lf 10625756967207516225564) (lf 9298010295745849426076) (lf 68725718605853) (lf 3350935)) (node (lf 3837174995301750325284) (lf 117111478853827) (lf 141302345474209) (lf 3342673))) (node (node (node (lf 10182836931263069331474) (lf 109964048269376) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849705) (lf 14832738507) (lf 139104127639757)) (node (lf 1286173) (lf 66524816023577) (lf 51132995510293) (lf 17181909224)) (node (lf 6644097059) (lf 106115691405471) (lf 123709890928845) (lf 3195157)) (node (lf 58827831861283) (lf 12027664488512367419458) (lf 495453140528414758) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 468414498119122952) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 119860995244116) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 14966989007) (lf 7449927727)) (node (lf 1302559) (lf 33539064504349) (lf 14899929286) (lf 7449862207)) (node (lf 30239321546787) (lf 141300197728433) (lf 6376087583) (lf 3244331))) (node (node (node (lf 13691617436) (lf 1474612) (lf 13691617436) (lf 13691617436)) (lf 3154468903) (lf 58829979623499) (lf 1117024664621220008)) (node (node (lf 819742003801809042) (lf 123159932829786) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638307581975) (lf 62128917192777) (lf 508967238281003088)) (node (lf 14966579355) (lf 103916399665309) (lf 14967070923) (lf 141303419248833)) (node (lf 100617059360931) (lf 6644392003) (lf 1843297) (lf 3195205))) (node (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 5436448843) (lf 1941613)) (node (node (lf 87971199107208) (lf 2064508) (lf 87971199107208) (lf 87971199107208)) (lf 35737953558553) (lf 1080987069898653896) (lf 132506789224625)) (node (lf 106113677893785) (lf 35738356211743) (lf 68725987057741) (lf 3195149)) (node (lf 97318121824421) (lf 112163609419970) (lf 9445746397716005126304) (lf 3277151))) (node (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 15906513101) (lf 1135039063399416012)) (node (lf 6241361947) (lf 34638710399027) (lf 414377900465750036) (lf 2072811)) (node (lf 11476967587) (lf 105015911309471) (lf 139103322218653) (lf 3277079)) (node (lf 102816082665643) (lf 118210990497987) (lf 131407277777063) (lf 102264782405656)))) (node (node (node (node (lf 145138219417609) (lf 126455112319016) (lf 145138219417609) (lf 145138219417609)) (lf 12684992683) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 10256777031044749778962) (lf 128657088397396) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 270245118056103956) (lf 16040714443) (lf 132507192090799)) (node (lf 2080595991) (lf 35738221977645) (lf 122060220711062) (lf 7382745150)) (node (lf 56628540153895) (lf 1153027620231151776) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 12175328513094859710530) (lf 59930565173323)) (node (node (lf 18143619768341) (lf 136354072559706) (lf 18143619768341) (lf 18143619768341)) (lf 279253966913847318) (lf 114912858317001) (lf 141303419363565)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 53332555817045) (lf 1157563658807279808)) (node (lf 819750800968704162) (lf 111063963566275) (lf 436900847076114464) (lf 3211591))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 5436448837) (lf 68726792478797)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 5704933395) (lf 9445818464107209818288)) (node (lf 864779649745649816) (lf 4228341815) (lf 105180088500219139439820828) (lf 3326221)) (node (lf 128104984289417) (lf 1630279) (lf 6913024067) (lf 3309923))) (node (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 1080969475564880044) (lf 8707854109071898132676) (lf 1957999)) (node (lf 4093878293) (lf 279256166205636650) (lf 14295793812) (lf 1925307)) (node (lf 29139809902627) (lf 35738356260897) (lf 9298167940976811278492) (lf 3277083)) (node (lf 129204361715875) (lf 127008023060679) (lf 130857454854310) (lf 123155503644696)))) (node (node (node (node (lf 13423018121) (lf 138549740404776) (lf 13423018121) (lf 13423018121)) (lf 12684992677) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 12617949332) (lf 8781650092566125297862) (lf 131407411994799)) (node (lf 6375596055) (lf 68723570810925) (lf 51133398278171) (lf 141304224751841)) (node (lf 10847144907794660253730) (lf 4765294659) (lf 123710025162911) (lf 3277117))) (node (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 120410416439491) (lf 58830516477995)) (node (node (lf 252219172996677640) (lf 128657893703776) (lf 252219172996677640) (lf 252219172996677640)) (lf 12282282134) (lf 132506252353743) (lf 132507192074417)) (node (lf 53330676293661) (lf 139100905971869) (lf 51133398294605) (lf 3219847)) (node (lf 1384489) (lf 46734412161093) (lf 141302345490653) (lf 3195211))) (node (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 11216124835161333678124) (lf 7315497029) (lf 13429734148749316948012)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 6107586627) (lf 811059)) (node (lf 2617548835) (lf 4228309023) (lf 123709890977949) (lf 3260687)) (node (lf 1044928033423917192) (lf 56630151028807) (lf 13060772241828601151522) (lf 3309935))) (node (node (node (lf 954848893111279762) (lf 117661166649416) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959873587) (lf 7449747535) (lf 62129856897103)) (node (lf 10537361557) (lf 279255615845777434) (lf 52232641470487) (lf 68726792364093)) (node (lf 95119098552483) (lf 292768064398032928) (lf 53332690034775) (lf 3293473)) (node (lf 1417261) (lf 127008023109831) (lf 1908841) (lf 131951596797976))))) (node (node (node (node (node (lf 141841429446674) (lf 102265856147496) (lf 141841429446674) (lf 141841429446674)) (lf 3288703013) (lf 44535120453701) (lf 66527500754985)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 92484965266054652776169490) (lf 7449862223) (lf 7449960527)) (node (lf 12684861589) (lf 35738222026781) (lf 47834259308566) (lf 17249050813)) (node (lf 98967590576290) (lf 106115691323553) (lf 6510338079) (lf 3309863))) (node (node (node (lf 1417373) (lf 117659824472116) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1044949476249747592) (lf 1117024664621465768)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 34638441930775) (lf 53331750395977) (lf 1076488969238724782)) (node (lf 14966595743) (lf 106115557187741) (lf 414381199000682522) (lf 141303956250849)) (node (lf 100617059377319) (lf 5570617411) (lf 1008928926708908190) (lf 3309887))) (node (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 1053962173263995074) (lf 495454789460115498)) (node (node (lf 720660063086346376) (lf 1917034) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 1008921229322191048) (lf 132507057660081)) (node (lf 106113677910169) (lf 1564735) (lf 53332555767885) (lf 3178761)) (node (lf 3837174991453258285064) (lf 117111747289283) (lf 1153045214564942032) (lf 3277149))) (node (node (node (lf 10182981046451145187346) (lf 116561118134336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132504104607919) (lf 15906480331) (lf 139104127639725)) (node (lf 2214830107) (lf 66524279021593) (lf 50583239802948) (lf 17181909224)) (node (lf 6644129827) (lf 106115691372719) (lf 139103322218709) (lf 3227925)) (node (lf 10994520702001000833058) (lf 12027736546106405347394) (lf 468430992672604198) (lf 92369177608216)))) (node (node (node (node (lf 13020446866) (lf 119858042454056) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 468418346611163144) (lf 66527500509225)) (node (node (lf 30238650327059) (lf 123159530176596) (lf 30238650327059) (lf 30238650327059)) (lf 270246767524986916) (lf 16040730831) (lf 110620845065368920025317422)) (node (lf 2214846487) (lf 68723570860085) (lf 14899929238) (lf 901214)) (node (lf 56627600613411) (lf 141300197728417) (lf 6376054863) (lf 3309867))) (node (node (node (lf 385055) (lf 126455917625396) (lf 385055) (lf 385055)) (lf 4228243499) (lf 58829979639883) (lf 1925227)) (node (node (lf 963857191877664914) (lf 1785946) (lf 963857191877664914) (lf 963857191877664914)) (lf 279253966913945638) (lf 12396644407632502292552) (lf 508967238281003056)) (node (lf 12819095703) (lf 139100906021045) (lf 14967070875) (lf 1157563659344281824)) (node (lf 127005338427555) (lf 13356277955) (lf 53332690051105) (lf 3227973))) (node (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 5167996997) (lf 68727060930667)) (node (node (lf 87971199090824) (lf 128658296356966) (lf 87971199090824) (lf 87971199090824)) (lf 66524816023607) (lf 5839167571) (lf 9445818464107210014928)) (node (lf 123705863938201) (lf 4362592311) (lf 68725987057693) (lf 3244301)) (node (lf 128104447402149) (lf 116561655931074) (lf 1153045214564843680) (lf 3318163))) (node (node (node (lf 117108525670547) (lf 1572928) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 14832738501) (lf 1135039063399415980)) (node (lf 2214830101) (lf 34638710399019) (lf 121510330671253) (lf 2072795)) (node (lf 11476983971) (lf 864796144299262110) (lf 139103053717709) (lf 3162395)) (node (lf 129204361732267) (lf 127007083520195) (lf 128108608413863) (lf 105563317338136)))) (node (node (node (node (lf 145140366901257) (lf 128654135607336) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 114912455614601) (lf 136904835915977)) (node (node (lf 10256777044239291965458) (lf 131955623329876) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 270246767524872212) (lf 14966972615) (lf 132507192058063)) (node (lf 4228112411) (lf 68723839311925) (lf 1794139) (lf 7382745150)) (node (lf 56628540137507) (lf 9445602264933595480224) (lf 123710025195727) (lf 3195187))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 252219172996694036) (lf 138553095848026) (lf 252219172996694036) (lf 252219172996694036)) (lf 105015642742935) (lf 132505178595533) (lf 132507192107217)) (node (lf 1318945) (lf 139101174472877) (lf 53332555817037) (lf 3162371)) (node (lf 1035923583082487970) (lf 1613893) (lf 53332622835744) (lf 3227975))) (node (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 6241787981) (lf 68726792478765)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 6107619411) (lf 9445818464106941382832)) (node (lf 1008894837821505688) (lf 4228341807) (lf 123709890978005) (lf 3162383)) (node (lf 792726454291169416) (lf 47833655337027) (lf 6913024035) (lf 3309933))) (node (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 1695823) (lf 62129856929895)) (node (lf 6241361941) (lf 279256166205636634) (lf 120960574849172) (lf 1794235)) (node (lf 29140078370853) (lf 35738221944865) (lf 9298154428528259072156) (lf 3178785)) (node (lf 837765199746654370) (lf 118211393151171) (lf 1071984270166769830) (lf 1245208)))) (node (node (node (node (lf 13423149193) (lf 100067638165556) (lf 13423149193) (lf 13423149193)) (lf 15906218149) (lf 1044949476249747652) (lf 136905372803241)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 12148048020) (lf 1712209) (lf 1080995317913796814)) (node (lf 6375858207) (lf 68723570810909) (lf 52232909905947) (lf 141304224751809)) (node (lf 10847144912193109418018) (lf 5033730115) (lf 122610245099727) (lf 3162431))) (node (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 129206509461699) (lf 495455339820105802)) (node (node (lf 88520954929301) (lf 131956428636256) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 123709085556937) (lf 141303419363505)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 68725718605909) (lf 3227907)) (node (lf 26940786663433) (lf 1459208065542299714) (lf 123710025113761) (lf 3342667))) (node (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 11216124835161333661736) (lf 7315628109) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 138555109113976) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 6107586579) (lf 679987)) (node (lf 2885984291) (lf 96111964126363120197550110) (lf 121510733455565) (lf 3293455)) (node (lf 1044931881915957384) (lf 56630687899719) (lf 1892455) (lf 3342703))) (node (node (node (lf 954862087519248530) (lf 123158724870216) (lf 954862087519248530) (lf 954862087519248530)) (lf 3691405347) (lf 6375989323) (lf 7584211023)) (node (lf 12684861595) (lf 855787295844155546) (lf 47834326425623) (lf 8389492828)) (node (lf 99517145063587) (lf 292766964886405152) (lf 6510338139) (lf 3227941)) (node (lf 3288703019) (lf 963883583378350274) (lf 66528037642343) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232c46285ff1191 0x238e03b84f491c3 0x1442472c17f053d 0x1d6401948e78146) (w 0x1cec3f2875891d3 0x664475c0070066 0x10f41da48ed832e 0x23c61fa850c91df)) (q (w 0x1c42479c3170e01 0x199401648f586aa 0x179c45d46658cce 0x1cdc3f1874a8bcf) (w 0x18c333c007004a 0x1cde39b800691ef 0x179247cc73900b6 0x1cf43a648fb8cee))) (q (q (w 0x23f63ac873d804a 0x50c3a687e50ef1 0x2341584143804a 0x2406125803a91ff) (w 0x2402481c6970075 0xcc401649058932 0x9e4187828e920f 0x1ede3f087b69213)) (q (w 0xfd42fc490b8eb6 0x243e1fa8510921b 0x178a3c2c7e10f09 0x14e4381491187ba) (w 0x245638f86e89227 0xe6a48bc3370059 0x168428a491984de 0x24762bf87129237)))) (q (q (q (w 0x145248fc72b0dc9 0x5b40fc492187f6 0x1b9e30c86e69247 0x1c0a492c3c709e1) (w 0x9bc1cc49278612 0x24ae19a83949253 0x1c3a496c67f0e1d 0xed2497c503090a)) (q (w 0x1f943b84931886e 0xcc06d87590ee3 0x1c4c24387109267 0x24de31186ea926b) (w 0x13c23b7c7e30edd 0x1a0c2f549398792 0x24ee30e86e48bd7 0xb249ec67b0e21))) (q (q (w 0x11f4387493f8cd6 0x25062c285b708fb 0x1c662c586870e31 0xea4a1c6110dc9) (w 0xfd42f94945848e 0x25262c08712928f 0xaea4a5c1ab0be9 0x19a449f494d86c2)) (q (w 0x19ac080802c927f 0x1a2c387494f8cd2 0x254e1d7840092a3 0xbda4aac6df09d5) (w 0x1d143b04957861e 0x1d863e887458066 0xa6a4acc26f0721 0x11ec23e495b8646))))) (q (q (q (q (w 0x25761ef85e288fb 0xd7c3ae87db0f49 0xd3c38947a58066 0xaf24b0c58112bf) (w 0xd3c38849638316 0x259e1aa894892cb 0xaf24b4c57d0b65 0x62c2fd496b8362)) (q (w 0x25be34b85f292db 0x166c4b8c3f10a25 0x25d60d081dc92e7 0x240a4bbc26f0725) (w 0x166c2e349038d32 0x25ee1f985f292f3 0x3324bec3350539 0x4bc1cb497f82a6))) (q (q (w 0x4c05e49818246 0x1b5a4c2c2db1307 0x183440949878d32 0xf42306c8c91102) (w 0x2ac01d498988de 0xf2e23783ca9317 0x11cc016856d0ce5 0x25be1fe896e931b)) (q (w 0x263e0a8856d0b95 0x264634c81af0be9 0x77a48bc339122d 0xc041cd49938356) (w 0x265e0b5829e932b 0xcfe1a08027067d 0xd061d8846307a1 0x1c523ddc7e30f75)))) (q (q (q (w 0x10b433347158696 0x1f3c3ee44318862 0x1f76019868f0ebe 0x1c0a4ccc0610521) (w 0xf7c281499b862e 0x1cde39c8736933b 0x133c39cc06109d1 0x26863a58024933f)) (q (w 0xa3a4d1c61b0be5 0x269616c82790606 0x10ca4d3c05d0521 0x26a6323864108a6) (w 0xca4d5c2770561 0x4fc1bf48fd91fa 0x1cee3f2873a935b 0x26be26984d50ccd))) (q (q (w 0x26c604683490561 0x1c3a4d9c6830bc9 0x1a0c2f149b58b02 0x26e60d885f8936f) (w 0x1c3a4ddc1b10bf5 0x1eec3a549bd8cea 0x16da3a5c0250866 0x133c27447bb8272)) (q (w 0x27061a38712937f 0x139a4e1c6790e1d 0x19d436949c5899e 0x272612c86ae938f) (w 0x16ca4e5c08d0a09 0x28c06649cd827e 0x274625685b0939f 0xa4a4e9c1950bc9)))))) (q (q (q (q (q (w 0x242c01949d580c2 0xdd61ba85b29217 0x275e33b85d30bc5 0x33a4ecc3f50c4d) (w 0x19ec38749db80ee 0x277e187870293bb 0x1bfa4f0c4d71395 0x19d436a49e38c9e)) (q (w 0x1d6e3ad803293cb 0x1c424f3c34b0e21 0x6942fa49e98cea 0xf54040851493d7) (w 0x27be39486e893db 0x103a4f8c7291285 0x13405849f38a02 0xa3a4fac0cd019e))) (q (q (w 0x1f6c3b649f784f2 0x27e601980930eba 0x1d5a4fdc3b10885 0x4bc28a47578fc6) (w 0x9e413b883693fb 0x2174184887293ff 0xda404f82ba9403 0xa6c083807c9407)) (q (w 0x193c3564a05853e 0x281e25686770c02 0x2732504c13306dd 0x15b40164a0b8afe) (w 0x15bc016456b8ad6 0x4c43f45718ae2 0x2e405b813f1022 0x283e2c88712941b)))) (q (q (q (w 0x3c42d94a1186ba 0x1422509c54f0e06 0x4cc2874a1587be 0x9c3384a17825e) (w 0x6c41604a198052 0x28761a588389437 0xbda50fc8f50e22 0xae2510c27d06aa)) (q (w 0x1f8c3d94a238356 0xcc3ab87908f67 0x19b4015866e944b 0x1cb426286d68cdb) (w 0x289e26b888c8cdf 0x1432514c43f0769 0x3ec0ab4a2b87ee 0x15fc3874a2d8242))) (q (q (w 0x28c6341870e945f 0x1792519c4bf0b91 0x55a51ac1970bae 0x14e437f4a37824e) (w 0x1eb63f287ac9473 0x1a3d7c7e10f5d 0x6940c3473b8e76 0x1b4423686d69477)) (q (w 0x28f629c888c88db 0x140a51fc64f0e01 0x290e2c48a4189ae 0x1d4e01287cf0ea5) (w 0xa42522c0f70521 0x1c4a523c05d063e 0x292e1ae8a498b0e 0x293611b8235055d))))) (q (q (q (q (w 0xc7c18e854d0049 0x1c0a527c7010dfe 0x294e2a78a51863e 0x103c208839d0781) (w 0x1d5e3ab803294ab 0xb252bc0f70e05 0xea52cc6610cc6 0x2da34ac6950d26)) (q (w 0x130c2e64a5b80ae 0x195c32a802494bb 0x1d643f2874d149e 0x1d3652986870066) (w 0x22323acc0fb0729 0x52c01d4a4f8b12 0x298600c80ce94bf 0x1b62531c019084d))) (q (q (w 0x1b5a532c6d1091e 0xe6a533c49b091a 0xff42fd4a69829a 0x29b600c80cc94d7) (w 0x29be09f82d706f5 0x27ea538c21104e9 0x1c944c749fb88c6 0x17ae2e985ea931f)) (q (w 0x1a39fc73f000d 0x1d0c00347418e82 0x1d0e3a88024800f 0x923a7c74f0049) (w 0x1d7401940258eaa 0xce3af80328ea3 0x1772143c797050d 0x1f4c2ee47558faa)))) (q (q (q (w 0x1d763f187828bbb 0x1e7a3afc7e30f11 0x1f943b247838fc6 0x1e263f2878a8ecb) (w 0xa1a3c5c7e50f79 0x1f843a442878fca 0x1d9e3f087668e93 0x1dfa3b5c7e10ed5)) (q (w 0x1f8439f477f8fc2 0x17763f085dc8e7f 0x1d0a3a0c7db0e81 0x1f6c3a847438fb6) (w 0x1df63e7877c8ea3 0xca003c7cf000d 0x1ea401240338f9e 0x1e5e11c8a70804b))) (q (q (w 0x1e7e42b853910a9 0xb2c3d4c195055d 0x1baa3dec27d0692 0x1e7c37f47cf8c2e) (w 0xa7410e81848f3f 0x1f5603887d3853e 0x37a3edc4ff0565 0x277c41647e18052)) (q (w 0x1f5600487d48fc7 0xc3c41585391051 0xaea3f1c7e30e02 0x1f8c3cf47e58152) (w 0x1f8e32788c68f3f 0x1082538c60b1195 0xf242104a73878a 0x29de09880ae94eb))))))) (q (q (q (q (q (q (w 0x168e2d280370b45 0x23222d2c3550e25 0x257c41b47e38fc6 0x19dc31f4a79909a) (w 0x211c4e1884494f7 0x169450e4a7d8b4a 0xd5441c4a1d8e26 0x287453c4a7f8696)) (q (w 0x26ce2e989b2943b 0xed253cc4970805 0x17ca540c4970926 0x16944304a838c26) (w 0x6bc2fd4a859092 0x9141248170950f 0xb9c00981ca9513 0xb4c16887e69517))) (q (q (w 0x201417387ea951b 0x2342844a8d951a 0x1e4199829c811b 0x12ac25288fc951f) (w 0x16c409d8139094b 0x230446d87ff0b66 0xd2418483789523 0x123424b84269527)) (q (w 0x2a5e13e82ae952b 0x2a662bf85811139 0x22b454dc589113d 0xb244024a999532) (w 0xb7440f4a9d9006 0x21ba54eca9d05a2 0xb744114a9f8696 0xb644014aa19012)))) (q (q (q (w 0x23f2550caa105c6 0x2a8e2d989410a8e 0x10d2552c4d70a09 0x1134553c8e90f16) (w 0x12142d883ad0c72 0x140c29a86e10a42 0x22e445088af09ae 0xd6438782791122)) (q (w 0x192226c71306ae 0xfc05a88e90eca 0x148c282848501de 0x134428184e90b66) (w 0x20ac41488270a6a 0xd641ab844d104a 0x20b2226c7130e1e 0x23a23b2c81305ba))) (q (q (w 0x113442c48298ee2 0x5040738522889b 0x16cc23e87510ef6 0x20ae26885350b62) (w 0x1132554c7770281 0x1d0c3bd444d9532 0x1dac3ad4aab8282 0x27e61ab89f8955b)) (q (w 0x1ecc39b85d707cd 0x3623d9c3bf0f56 0x9e437048299052 0x101c22a87b2955f) (w 0x11e427484e700b6 0x242c1f344078752 0x1ece1ab870f090a 0x14a2485c6170dc9))))) (q (q (q (q (w 0xb6c4fb4ab1808a 0x19a559c2f10282 0xa544fb803d05b6 0x14ec29b89a10616) (w 0x34c559403d84f2 0x1dec01e85230b66 0x12143a887570ed2 0xf608d83570e1e)) (q (w 0xaea559c0d70ccd 0xd5c47e4ab58102 0x18e45584ab786b2 0x5d44638ab18e7e) (w 0xd2c3ad803d0dda 0x12141d4811b06ae 0x140c28287130e1e 0x22e440984e10dc2))) (q (q (w 0x2ae645084d704f2 0x22ba129c2530d61 0x1134466882d1572 0x131a226ca9905d6) (w 0x2ac42ee4ab98916 0x121401e875b02ea 0x140c28283a90bc2 0xd5c1ac870f0db6)) (q (w 0xac201ec7130696 0xb541bc45dd86aa 0x270c44b45e184b2 0x6544d94ab1912a) (w 0x16c429b8a549577 0x7240ae819e957b 0x5dc147419f8396 0xaea560c30b157f)))) (q (q (q (w 0x9641bc4ac38146 0x206c2f088da958b 0x126c09885a6958f 0x2b26478890f128e) (w 0x14dc565c4a70b61 0x1eaa567c9a1159b 0x16dc55e81390eae 0x64c0c788ea957b)) (q (w 0x7940ba816895a3 0x1794342875b0e7e 0x1b8426f84dd15a2 0x16e2569c2790ba6) (w 0x13743704ad58282 0x143a56cc5d915af 0x4fc05d4adb8146 0x129c1e04add8026))) (q (q (w 0xf060098abd081a 0xfa41e08ac30fed 0x21043a287b10f72 0x2b6444084e109f2) (w 0x1a1c457834704f2 0x1c3c1ac83570d06 0x22021e0c7130b4a 0xf061e08abd8c1e)) (q (w 0x232446286131591 0xf0438789c30d06 0x2b7e2bf88ae8783 0x1ba446543c18782) (w 0xf06409844d0782 0x2334226c6ed118d 0x1c4a1e0c3c115c3 0x137c39f4ae38696)))))) (q (q (q (q (q (w 0xf061e0882c95cb 0x2b9e2bd80810a1d 0x1cda1e0c3c11171 0x1ce2574c4d309aa) (w 0x26ba575c53509a2 0x23d24d7c17502ee 0x14dc39e4aed8cf6 0x2bc6575882a95df)) (q (w 0x1c4c1a5835706b2 0x2b02579c891115e 0x2bd616e8ac184f2 0x2bde2a585470e79) (w 0xf061e08adf15e5 0x23d2579c24f0d61 0xf0445c4af98cf2 0x2bee34885f28783))) (q (q (w 0x1d6a1e0c3c11059 0x39c12880670ece 0xde4537837b007e 0x24ca073c29105ee) (w 0x1bbc46649338462 0xb7446543c18782 0xd2c18180e694df 0x4c20840e784f2)) (q (w 0x1904229864695fb 0x2c0600981c895ff 0x5e2581c127072d 0x18c1484b058efe) (w 0x1412583c279061a 0x19e443a4b09899e 0x19e44634b0b90e6 0x19ec4384b0d9192)))) (q (q (q (w 0x2c4623e85b0961f 0x1ddc3bc875715ee 0xbdc49982f49627 0x293455680949267) (w 0xa4402d8b158562 0xeec2734b1784f2 0x16c27443bb89a6 0xeec39f8b1989aa)) (q (w 0x1d6c47489a115ee 0x16141ab8b1b8eae 0x2c1c38787110b0e 0x36c11882fc963b) (w 0x1d0439f87750eb6 0x2c861d186e0963f 0x2c6458f84d309ce 0xbd414684ea963f))) (q (q (w 0x1a3411887550746 0x1d4c47486e10d12 0x9e42a38af7135e 0x9e458f817702ea) (w 0x161c3888b0702ea 0x1d5258fc7130b0a 0x1d5637084eb0746 0x712591c23111f9)) (q (w 0x3a592c22b046a 0x1d2400b4b2787da 0x71406d860f0ee6 0x8c411a81c305fa) (w 0x9740e147738456 0x129c2558163002e 0x50406d85b905fa 0x1e444d0877115ee))))) (q (q (q (q (w 0x1d5c47487470eee 0x161c2c287731636 0x2b0458387110e26 0x9e4149806100b6) (w 0x2c4c0a08aa2802f 0x129e1fe803a8387 0x14543b9c59f0075 0x28c4874aa3894e)) (q (w 0xd5c38681c29627 0x5d458f8b1d06b2 0x269258dcac1160e 0xd9c01d4b1d963e) (w 0x27e61ac89f89653 0x25a0fbc16f03ed 0x135439d4b2b808a 0x19e445e4b2d89a6))) (q (q (w 0x1a0c45e4b2f917e 0x2cce2c08b089663 0xeee4d083bb0e75 0x13a259ac05f00b2) (w 0x23a457b8b35165a 0x184c4a34b358eae 0x2ce625285b0966f 0xeee3ab83bb11d1)) (q (w 0x277a588c5851621 0x7a417d4b3b8a92 0x2cfe2c78950967b 0x36a497c58f125d) (w 0x9e4583829100b6 0x2d0e31d81e89683 0x26825a2cadb10d1 0x277c2a885531582)))) (q (q (q (w 0x2cec45c4b478eae 0x2d2e08885b29693 0x23a423e81410b6d 0x1dd406d4b4d8ef2) (w 0x2b041488743007e 0x19fc32e4b4f84f2 0x23a42c28b4c96a3 0x14125a6cac10e7a)) (q (w 0x199a26dc4db008a 0xd645a64b5382ea 0x1c3a5a6c34b06ae 0x1e3c2c281e90e9a) (w 0x1cf43a982fb11d2 0x27dc5608b4f02ea 0xd5c1ac8279061e 0x145c4ef854d14a6))) (q (q (w 0x36c5958a5a96ab 0x1db439e820505f6 0x16bc3a888e90eea 0xd6413c85850b02) (w 0x197252dc35706aa 0x7a2595c7530fae 0x2aac2db4b578c6e 0x1614588847d0a9a)) (q (w 0x2d463a68b509557 0x15ec2c08adb1151 0xf045378b5496b3 0x2d7613686d896b7) (w 0x2aae39e8aab11d1 0x2aaa5adc6e916b5 0x1c044fb854d041a 0x2d7e18789df14a6)))))))) (q (q (q (q (q (q (q (w 0x1c3c47487d716a1 0x83452d873d0ea6 0x294c38089f70a9a 0xd641878b5f13be) (w 0x203252dc34b06ae 0x2d462bd858115b6 0x142428180470125 0x2b2e2a68aca8127)) (q (w 0x19725adcb5b1025 0x1f5c38886890d02 0x2b0439e875311d2 0xc3c4ef87010a9a) (w 0x1c4c5afc5850b0e 0x2d7e5298b5e96c3 0x1ffa5b1ca5316c1 0x1c4c374884916b2))) (q (q (w 0x2d8c16282dd05b6 0x1c441068b2296b3 0x153413c89f705ea 0x294c18789df0e02) (w 0x1d3a591c5850b0e 0x2c8c3894b65960a 0x2d465a887e69647 0x206a5b3ca9d05be)) (q (w 0x2c8c3898b670dd2 0x2d661e08b5b16b2 0x1f1e2aa87430f8d 0x2b043e380ed05ed) (w 0xc3c4ef870108be 0x2d6445c4b5b84f2 0x2d9e08b8b4e96b3 0x45608a804501b5)))) (q (q (q (w 0x2da60a087570eed 0x277a5b5c105019d 0x2dbe4578b6d8a72 0x16cc3ab80ef1551) (w 0x2dbc1e04aa99622 0x146c38943c196b2 0xf0445c4b5985ee 0x28f62a48a3c8783)) (q (w 0x131a5b6cb6d101d 0xa1406d4b7188c2 0x23f217cc2f505f2 0x16c4588831108b2) (w 0xd5c1ac87030dfe 0x3740074b738e26 0xf061e0882c81bb 0x103a2eec27d0bb9))) (q (q (w 0x23a25bac47d090a 0x94a5bbc35906ae 0x81417a42538d02 0xea5bcc3110e02) (w 0x1c8c3fe4b7b892e 0x2b6c5bec8010fde 0x1ddc0a085b9094a 0x16142c3857b0eae)) (q (w 0x2b525bfc34b06ae 0x229c5c0c4a50eee 0x22ac43487230eae 0x16042c2858716fe) (w 0x1ffa5bfc34b06ae 0x2e0e2bd8af515b6 0x2e0c45482dd1699 0x8e2c08b7f0046))))) (q (q (q (q (w 0x2c1a5bfc3471585 0x2dfc4544b8385ba 0x8c2c08b830ffe 0xb7458d80168047) (w 0x2c6e2bd8ada802f 0x145c58d80171151 0x1dc45a04b1b8b02 0xde417b825111d2)) (q (w 0x9e458d830305aa 0x2c6e2c285870a2e 0x2c6400b83031265 0x145c13c8b1b0ffe) (w 0x237a3ffc5850b0e 0x1ffc5c189338dde 0x22441e080230e22 0x2bd45c181c28047))) (q (q (w 0x1c4c1a5835706b2 0x270c37988d68fff 0x237c43b872311b6 0x2c6e389834b0ffe) (w 0x219c39186f31561 0x1c4c1a58b1b1136 0x205a011c3c10046 0x1c8c40c89c30de6)) (q (w 0x2d44389834b1012 0x8e1e08023103a 0x2bd414981751669 0x2ac603082db04f2) (w 0x161c2c283571196 0x9e458f82929637 0x145c58fc06105b6 0x269a58dcb1b166b)))) (q (q (q (w 0x22424d3c279061a 0x2ac258dc8131636 0x2cc5484b519622 0x237c43b87231582) (w 0xd2c1ab835916a2 0x2ce2548c2db0e26 0x2bd43918897134e 0x2a4444d889910ce)) (q (w 0xd2c1ab835905b6 0xc2c2524b398e26 0x206458382910b62 0x202416f80610e46) (w 0x2ce440e881b1016 0x1c4c1ac83570696 0x9e41e080231636 0x1ddc2558ad48047))) (q (q (w 0x1c8c3ab8b4d108e 0xd5c1a58a7f1096 0xb742c2858706aa 0xb7458e80168eef) (w 0x1dde5c18777002f 0x236c34087571701 0xc3418588770e46 0xb1447a8b170606)) (q (w 0x1ddc46f884906aa 0x16042c285870a2e 0xd5c58f47779122 0x2b562c285871562) (w 0x2b5442483551669 0x7a417e4b178a2e 0x1e2433c80db1637 0x63447488970ee2)))))) (q (q (q (q (q (w 0x2a5c5268723010a 0x39c43389a70562 0x20ec57a835511ea 0xb6c58b889b1132) (w 0x161c28b82790eee 0x57459640e78b0a 0x18439c88e90526 0x2c6458a8a97149a)) (q (w 0x201454e835511ea 0x1604073881b1016 0x39e13c85870b0a 0x201441d8b390ffd) (w 0x8c07385a5150a 0x5a011c3c105d6 0x145c57a8af716ee 0x226a073c9330b0a))) (q (q (w 0x24ca073c0e70dde 0x1cf23bbc51715aa 0x2ddc356893388be 0x1ddc4484a858e1a) (w 0x1bbc40e40e781ce 0x2bd40e140e781ce 0x1c4c1a5835706b2 0xea425687b28387)) (q (w 0x232a3bbc5030b6e 0x16da0e1c54b0386 0x29123d9c141094a 0x2bd43d98a9d861a) (w 0x225c33f87510ef6 0x226443382dd0e46 0x1c3c13c81c31136 0x1c4c1a5835706b2)))) (q (q (q (w 0x1a1c4d787548387 0x5d4558875312a2 0x1c3c13c8af50526 0xb6c389835706b2) (w 0x151c465875580c2 0x70e0e188910a96 0x27dc5a0820105f5 0x1b824d7c30b04f2)) (q (w 0x19ec38983590eee 0x2b0c40684cf0e1e 0xd2c1a387e70282 0xd6433f87510ef6) (w 0x1694402871306ae 0xb7c4d747778e1e 0x23a43b88af70eee 0x152c39188190cfe))) (q (q (w 0x207440d880b1012 0xd641ab834b0386 0x8c07387130e1e 0x8e13c83c10a2e) (w 0x50445984a50b71 0x21ac57b877b0e46 0xd5c1a58b770ea2 0x2b5457a8b83002e)) (q (w 0x203c45b888d116a 0x5e2bf85870b0a 0xd643ff882b1169 0x39e389834b06ae) (w 0x1ecc554830d0521 0x1d443bd834b04f2 0xd5c1ac870f0cfe 0x14ec57741c38e26))))) (q (q (q (q (w 0x19fc5bb8af50386 0x219c16e8723112e 0x39c44d8899111a 0x39e389834b0e1e) (w 0x22d42a585470ea9 0x16c22a5caeb1522 0x2ddc39e84a50a6e 0x2bd444b867f134e)) (q (w 0x226444688670e46 0x39c16d854b1136 0xd2c1ab83590e1e 0x2bc440540e78e26) (w 0xd5c1a580e7101e 0x8c00b871306b2 0xef41f340178782 0x141c37084e70bae))) (q (q (w 0x1edc3e68593099e 0x1d6c3a8873d000a 0xd645bb89f90776 0x1cf2002c35706aa) (w 0x8e5bb8a8508ae 0x229a00bc0171171 0x2df4073c84715b6 0x20e45a287ee8777)) (q (w 0x1d56391886e8a97 0x29fa3bbc2791539 0xeec391886915b6 0xeee1a5835516fa) (w 0x221a3ffc195152d 0x211a402c8650e46 0x22ba407c8390e46 0x20ae2bf88198dde)))) (q (q (q (w 0x1dec3d949af919a 0xd640e187510eee 0x19fc389834b06ae 0x1c8c45341c38e1e) (w 0x13c03d47b390d2 0x1d5446449f981fa 0x22ba3aac7130696 0x2ddc2d8873d0a6e)) (q (w 0x14de1ab8359094a 0x2bd438787130cfe 0x1b82542c2dd134e 0x9e401ec4d7007a) (w 0x21ac39188b29523 0x2aa60d682b8953b 0x2a4558c00f0076 0x143c1f883ed0156))) (q (q (w 0x138454887b30a1a 0x1c4c1a5880f068e 0x2b3455b47b38b4a 0x2014307801316ea) (w 0x269c5428a9d0f66 0xd2c38783c115ea 0x70a3d9c2dd0e26 0x2a720e1c2dd15ea)) (q (w 0x1ecc0e183bb007a 0x138413c83c10dde 0x26bc389834b002e 0x1b841d48502807b) (w 0xea6043873b09b2 0xa4c0ba81c10172 0xeec02a84f28777 0x2ddc2b082791142))))))) (q (q (q (q (q (q (w 0x70404080b88777 0x1544628293121e 0x1acc1dd888109e6 0x16c422d845f15fa) (w 0x9e45bb84a50e7a 0x15844d3835706b2 0x182c33f867b0a6e 0x269c57a870f0e26)) (q (w 0x6cc2fd43bb85ba 0x183c0098b74894b 0xeee1dd87548a6f 0x1d562d98b1116d1) (w 0x203c3778ac30b45 0xd2c1a385a516fa 0x26bc01e83bb0e26 0xeec0e183c1002e))) (q (q (w 0x204c00b89af0782 0x10d42944017919a 0x270c37688d6807b 0x237c43b872311b6) (w 0x26bc389834b002e 0x114429440178782 0x1a7401d41c38a46 0x1ece2fd83bb8d36)) (q (w 0x261405d8057012d 0x194435640978026 0x5c45c46518952 0x20161aa88fe802f) (w 0x3a407c75f03d1 0xd9c25348ff87f6 0x1c4c5aa8b6e935f 0x294c5aa8b60950b)))) (q (q (q (w 0x5c542857f115e 0x145c52d8b22950b 0x5e00b8a8516da 0x5c52dc2dd1025) (w 0x110a00bc8cb1172 0x10541e64a858922 0x122c2654a91875e 0x178618185e0953b)) (q (w 0xb6c4d38ac10e79 0x103c1dc83e8959b 0x2a5c41c43e995fa 0x17861a585e095ab) (w 0x1c7c38d88c910de 0xfa600983e895d7 0x2332577c4cf0a05 0x204c00b83c115d6))) (q (q (w 0x2bc633d88c495d7 0x270c57bc6f3118d 0x7a258bc7291192 0xf0258ec2fb02ea) (w 0x232258bc017162e 0x2c7e1e080170e52 0x1e7c2a6865b156d 0x2c5c17589df14a6)) (q (w 0x1c3c33f871315d6 0x14cc4ef479f963e 0x15345668b76962f 0xb6c5af89df0b0a) (w 0x39e07387fc963f 0x1fdc4508adb1081 0x2c8e1aa85810af6 0x15ec07382c516bd))))) (q (q (q (q (w 0x196c39e40e78b02 0xc3c34088e90e02 0x161c2a6854f0e22 0x2c8c07389df0b0a) (w 0xf043cf8729163e 0x140a00bc01715d6 0x2a7c38940e789b2 0x1e7e16d8b5e8783)) (q (w 0x2d8c16a82c50a95 0x15ec2c08a9f0f3e 0x5e57580170782 0xb164848b671639) (w 0x204a2a5c2db1331 0xb1200bc8b9002e 0x1d4c3c7830f04f2 0x59e0b38b56858b))) (q (q (w 0x39a3cfcacd11d1 0x134427340e787ae 0x242600b882c87af 0x2bae1d884630799) (w 0x63c2f24b1d89e2 0xda4594418f8bae 0x2c8e09f837c963f 0x7240e3820704b9)) (q (w 0x2ca6054800e840f 0x2cd611582350391 0xc4459cc65b0e01 0x196c12b86b29683) (w 0x2d3618987028d67 0x196437f4b518a9e 0x2d045a889a10a9a 0x2d5e30886ea96ab)))) (q (q (q (w 0x2d7e2f186db0a05 0x21bc5b0c7251199 0xc0c5634b638696 0x2d8c3894ac790ee) (w 0x8c58c800496c7 0x16242c78279160e 0xc041278390800b 0xc0c56240238d62)) (q (w 0xb6c5b3c86f158b 0x21aa5b6c8c9153e 0x2d141a585890dde 0x15ec1a58a7f0fde) (w 0x2d162c4881890d7 0x144c0c580a315a9 0x21c443483f50bf6 0x19d433d8ac50fde))) (q (q (w 0x21ac2bd8b450e22 0x21da56ac8c916da 0x2b545b6c2dd05aa 0x24245b18b610e62) (w 0x1b840b281c695ab 0x103c1d484ff02ea 0x51425480bb012e 0x9e400989a7159a)) (q (w 0x17ca04bc60b05ba 0x24c1ea83a98c5a 0xd5c1ac87510eda 0x273c45544ff91a6) (w 0x25c400815309fe 0x1d44474876d0ef6 0x212c33a867b0cfe 0x1694387835906ae)))))) (q (q (q (q (q (w 0xdcc00f85ad0e26 0x13fe44488dd11be 0x12a4356845d15f9 0x2ea5b0c70d156e) (w 0x2b340a284a913e6 0x1a043a888e90ef6 0x16442c78b610e22 0x27ce4d380131582)) (q (w 0x2d8e23e8483081d 0x2ec25481130f3d 0x143c1ea8081081e 0x12a6009857b0a1a) (w 0x2d8c5b087110d02 0x4c4d389f31156 0xb74560860b0b5a 0x127c01182908f3f))) (q (q (w 0x155c06785c900aa 0xd1c38680051136 0x54c2bd82790b5a 0x162c488b71002) (w 0x1c4433c86f311b1 0x182c2c488b7000a 0x1616e8ac111ba 0x2c543c780451635)) (q (w 0x47411a86790066 0x2a5c47a818d126a 0x273c42583550562 0x20040a980051156) (w 0xb7456084ff0f3e 0x1c9446f88dd1112 0x8e00f827906e6 0x25a58dcae310e9)))) (q (q (q (w 0x2ddc3a8876d0ef6 0x1c3c1ac83570cfe 0x2b8c43287130b4a 0x143c2ce84a6812f) (w 0x21a405182c10366 0x1db41d483d50126 0x19ec33f88710ea2 0xd1c1ac83570cea)) (q (w 0x1c4c2d2870f143a 0x2b8c43b80970fde 0x25e2d682eb1636 0x1dd40f48ad901b5) (w 0x1d44474873b0f1e 0xfc07482310066 0x24d438881750232 0x269414882f705ea))) (q (q (w 0x21d41a583031582 0x8c65b6827911b6 0x21940098b6316c1 0x21a21d4c60b0696) (w 0x1a0443289f30952 0xea449a8711158a 0x16b43058ac1134e 0x21dc1a58ac68753)) (q (w 0xea61188b6d0752 0x12a61de853d09cd 0x1f342c984d10e7a 0x2d9a3b6c75111d2) (w 0x25c11883a910d6 0x8c398809796da 0x1132011c90915aa 0x14f433342319386))))) (q (q (q (q (w 0x14a429080d701a6 0x12bc01287c48753 0x232411888cc8f9b 0x71c113825c90d7) (w 0x19e438841cb8396 0x162c2c68ad2934b 0x23c440c844d118a 0x13ca4f9c57b1142)) (q (w 0x182c4f94ac78ace 0x16c06b804a93e7 0x15aa569c4d104f2 0x2d144f94ad5866e) (w 0x21ac46488cb119a 0x21e41a58ac490d7 0x54c4e749f391ba 0x2c6e08085d0958b))) (q (q (w 0x1c425b0c1530729 0x2dbe1ab8b678d02 0x1fdc4508ac51081 0x2c1c3b68b630026) (w 0x224457a82dd0b5a 0x143c054807a8edb 0x2202583c98f158e 0x21045628b070eda)) (q (w 0x1c4447a83591142 0x2d145b7844d0cf2 0x232c2bd801f0c16 0x144a118c9090462) (w 0xac426480810916 0x173c425846b06aa 0x54c4558ac50b96 0x15ec3cf8801000a)))) (q (q (q (w 0x237c44484ff05ba 0x24241b988c90462 0x21ac00f802304f2 0x2db404b89f2800b) (w 0x16484886b000a 0x8e2ce859b0075 0x233a002c0051025 0x25e38789c30cf6)) (q (w 0x164a118c72b0dd1 0x155c27944ff8ec2 0x1db61d783cc8ec3 0x21e23cfc71d0dd1) (w 0x8c43cf88dd0bc2 0x172a002c0051212 0x1440945e182a6 0x150c2a28ab6800b))) (q (q (w 0x1ddc32c8ab690d7 0x2b0418789df0e02 0x1c4c537870f0cfe 0x1c424f9c0051192) (w 0x2cf2319c2f50c66 0x2684162875f0a36 0xb163bb8279061e 0xbdc5ac8119169d)) (q (w 0x19643278175058a 0x2d041478b6f0eee 0x9e416e89df0e02 0xa3e46488cb061e) (w 0x2dbc49a8119168d 0xb16187827905ee 0x151439e8b6f11d1 0x162c4ef8b410a86))))))))) (q (q (q (q (q (q (q (q (w 0xa3c4f949df8b1a 0x1cac437428f800a 0x29be57189f38dd2 0x2d6a560c231153d) (w 0xb1616285ad13be 0x2b0416282d513e5 0x24241478a6f1192 0x5840bc4005800a)) (q (w 0xa3e1f3850682c3 0x8060af820103d1 0x2332162c0051025 0x1a1c57043e79032) (w 0x117c29249df8e1e 0x2b44347842d0c8a 0x137439d817502d2 0x1f7c0e186db09be))) (q (q (w 0x277c5bb8ab70e8a 0xd64354827907ce 0xbc4185830d06ae 0x17420b4c70f05de) (w 0x5d608083970d8e 0x23321f3c26d0da9 0x9e41488055158e 0x1cb45b0464585ba)) (q (w 0xb2347c8791002 0x191448447df8986 0x5a616281691122 0x2b1c2e5894f0e15) (w 0x15ec46687210ace 0x15414846458602 0xb742b3894f89e6 0x224413c8645119a)))) (q (q (q (w 0x5a6162890902d2 0x1c843858175127d 0x1916026807a82eb 0x130c2e881530576) (w 0x13cc0ba89170672 0x212443b87210ace 0x24240b488df1132 0xd2c1aa8347058a)) (q (w 0x1a1c0e18ab682d3 0x1bb445788c709a2 0x134429141758dde 0xc340ba870e8387) (w 0x149a0bac2f10616 0x162c2998ab7085a 0x24fc457870b09a2 0x21bc22686ef131e))) (q (q (w 0xc341a581750af6 0x233439082f10616 0x21bc5b087f682eb 0x266434787210617) (w 0xd2c1a3827902ea 0x130c2e8417585ba 0x245c0a9856b061b 0x1c8443787f7066e)) (q (w 0xb7418089990696 0x131400f444d84f2 0x42c08385d1019e 0x54c1cc8219068a) (w 0x21e4400872d0d1f 0x5d41808999089a 0xd1c13c82eb05ba 0x24240b488cb0696))))) (q (q (q (q (w 0x16244504169858a 0x113612e819e82eb 0x1ba243bc58b0e1d 0x24240b489df8e4e) (w 0x125c4a94169858a 0x12f44bc4a6f8a22 0x224413c894e92f3 0xb6e58b830f05b6)) (q (w 0xd2c1a3830b02d2 0x253e16289090e5a 0x2b060168b7b14e9 0x253e1a5894f10dd) (w 0x152a568c6910be9 0xc2a2a5c30f04f2 0x24242a5886f0e5a 0x5a41a58347058a))) (q (q (w 0x162c4a8494f929e 0x5a42a582da95c3 0xb6c34787f685b7 0x253c19f872d068e) (w 0x242417581690df6 0x174c47d4169858a 0xcfe547890685b7 0x120c347c11f11d1)) (q (w 0x5524a7c73d11f7 0x58c0f34b07824e 0xebc20141e7845a 0x2c5e2628426845b) (w 0x2cf619d833d0059 0xf861f083e311d5 0xf8e01480270ce5 0x16ca5a2c0770539)))) (q (q (q (w 0x10a25a3c535026e 0x56254ec425153a 0x2d3e06780cb0246 0x5624ebc3df13ad) (w 0x4bc0624b598142 0x12c409d85b896b7 0x2d8e3488b3696c3 0x29361ad8a4d0e21)) (q (w 0xafe0d38367057d 0x24b25b6c30f0e01 0x3d44df492d8b1e 0x115c4e24b7581f2) (w 0x13442744b7b88aa 0x2dfe16f899896fb 0xc82524c3591491 0x2d2a190c7430f3a))) (q (q (w 0xe7c21945838b06 0x1e762a886fe873f 0x2261ae80890561 0x36259cc31d1671) (w 0x4743894b4b807e 0x12ba5c0c35d0562 0x1a1c3ab4b8388fa 0x2e1e0da85fa970b)) (q (w 0x13fa5c4c7291275 0x1baa5c5c713126a 0x48c0584b8d8c32 0x163c1ed8502971f) (w 0x5de0bb8b529723 0x1c4a5a9c31706f1 0x120c2f14b938b12 0xc5618a8abe972b)))))) (q (q (q (q (q (w 0x13a24a1c7271285 0x1c0a55fc4d10a7e 0xee43334b978a7e 0x2e6623c84b28ccf) (w 0x89e119822706f1 0x6da5cdc14b0b91 0x28c4a64b9d848e 0x2e8611e8274973f)) (q (w 0x44e08881130e25 0x14125d1c5491389 0xaea5d2c4d70afa 0x1d1c00a4ba7868e) (w 0x2ea623e84b28e8f 0x14125d5c4bd0d9d 0x2044b14bad8b12 0x2ebe341871092c7))) (q (q (w 0x140a5d6c4d71759 0x252a2bec4d70afa 0x1adc2e64bb18c2a 0x2ed62c489c29767) (w 0x10325dbc129015d 0x2e660098afd1732 0x288a5dcc0ab0575 0x16042d84bbb86c2)) (q (w 0x1a3e23d868e977b 0xa725dfc6f106e1 0x37a5e0c3350202 0x16243874bc381fe) (w 0x2f1e23883cc978b 0x2f2645187ff10a5 0x2ef25e5c6771061 0x25b2255c4ab0a8e)))) (q (q (q (w 0xd5447a82af0cea 0x151e22e8b2a855f 0x25b6262872d0ba1 0x24d4089822b11d1) (w 0x16bc1bd4bcd8e22 0x9bc36c4bcf8e06 0x3c447e4bd18e46 0x2b2c2d885b30942)) (q (w 0xd7c3c189a08943 0x17d23c1c30f063a 0x2f5630a8bd38352 0x1b825ebc4c50b8d) (w 0x3b44144bd989a2 0x14a62948521022e 0x17cc28686990045 0x1272414c61307ea))) (q (q (w 0x37a5edc6970b36 0x14c437b812101f6 0x137626e8ae497bb 0x2b96239810b0059) (w 0x92c1b880370d45 0x196418989a097bf 0x2d9a5f0c6ff0e06 0x8840164b678452)) (q (w 0xcac196802c97c7 0x2f8a5f3c29b17cb 0x2f8e14f829b020e 0xf2c5f4c00b00f9) (w 0x2e7415d43cb8212 0x2aec42e4beb857a 0x1b7c3ed4bed906e 0x2fbe13786d08fb7))))) (q (q (q (q (w 0xa6a5f8c309106d 0xe4437a82391246 0xa7407e810105fe 0x66a491c361004e) (w 0x10a25f9c0330f0e 0x13ca116c427045a 0x295c14b4bf580ee 0x82c1bc4297863e)) (q (w 0x2664030895494af 0x134502495585be 0x19e44f34999853e 0x11ec24386ac97ef) (w 0x2fe618c837888f7 0x1c425fdc3090e01 0xad25fec68106b6 0xef42734bff859e))) (q (q (w 0x154c3814c018aa2 0x1c42602c31b1807 0x302633a8c07868e 0x1c4c605c11b0a09) (w 0x303e00480de981b 0x30462a285430e79 0x2672609c0f70f8d 0xdea4cec4d70b12)) (q (w 0x15fc4af4c1581e6 0x30660b58184982f 0x16e622f84590b71 0x1ea60dc5490dfd) (w 0x341e84c1d8016 0x240b58a04983f 0x308e03b8a609843 0x612612c1a30571)))) (q (q (q (w 0x1dc14f4c2782da 0x30ae2c289509853 0xaf2616c00900f5 0x16044e14c2f8146) (w 0x15fc29c85b09863 0x30d602a829c9867 0x1c0a61bc355152d 0x1445db4c398a92)) (q (w 0x25ee4bd803a976f 0x30ee212848b0851 0x59a0fbc24103ed 0x1a645ea4167840a) (w 0x180630089d697ab 0x2a2a4dbc5d3136d 0xb5418a49d78c1e 0xb1614482c4862b))) (q (q (w 0x5a2545c60713a5 0xc7c3c14169837a 0xea626883a88f07 0x1a7e34f80390d41) (w 0x1200bc289002d 0xa240b44005837a 0x1a8618b878282d3 0xaba203c6db080d)) (q (w 0x2ac28742af84fa 0x30f6124803a8f07 0x241261fc01903c1 0x281c4634c41825e) (w 0x109c23483d09887 0x311e2018c45884a 0x143a624c1a70571 0x11842654c4b8142))))))) (q (q (q (q (q (q (w 0x11ac2bc4c4d8912 0x223c29f88ac8af3 0x2f2c4174a3d947a 0x14406f4bcb9066) (w 0x208413e881e989f 0x31460d982b89043 0x148411b84810fb9 0xea629c7130e1e)) (q (w 0x125c4a24c558b2e 0x31660d985f498af 0x3a62dc1a503b9 0x2640074c5d9436) (w 0x2dc62448b7098bf 0xe6a053c0a7001d 0x188436c4c6184da 0x148408c8b4a98c7))) (q (q (w 0x58c40741198a4e 0x3b432789a1044e 0x2a5c17b82f508be 0x9f44938bfb1682) (w 0x54c2e742278612 0x2d2e3968bee901f 0x1432632c6831061 0x4cc01d4c6787e2)) (q (w 0x1bfa635c24b18d3 0x4040aa4c6d8a7e 0xff425e8bda98df 0x313e0948c4e97b7) (w 0xb02638c00b015d 0x186c4864c738152 0x12441d98440921b 0x2dec107873c98eb)))) (q (q (q (w 0x284c38186ff11d2 0x292c59f868d0b62 0x31de2c089b50a92 0x31e62b285690059) (w 0x143c63dc04d0159 0x17e462085f498fb 0x1ad45d94c41857a 0x8dc1078aaa8d6b)) (q (w 0x1c4c381845d016a 0x139c27485b31426 0x133c2a489b50dfe 0xa725d9cb330b02) (w 0x87c1514c7f80e6 0x42c1a14c818442 0xa7c19f810b843a 0x1c9c49d433f968a))) (q (q (w 0x89e16782269277 0x26ea641c34f10e9 0x61a642c4970936 0x1dc19f4187843a) (w 0x321e0818b44867f 0x32262b1855f0059 0x184c34b83f30bed 0x323626786e09917)) (q (w 0x2312647c20f0641 0x295a648c8130c0e 0x24d43ee4a57841e 0xb8c4344c938e22) (w 0xc940164c95901a 0x1b242e54327864e 0x7d60fa803a8d93 0x2f82113c349044d))))) (q (q (q (q (w 0x16343ab88e91822 0x2dbc5a08713126a 0x21ac3ab8be09823 0x21da435c3591682) (w 0x30444358c978cfe 0x1cf45e6486b96de 0xde42a1854514ae 0xd2c4938bfb06f6)) (q (w 0x5fc14d4c118612 0x326e0d1800e9933 0x2c1e2e88b070b8d 0x32763fd82e510e5) (w 0x82c5e680f31265 0x2d4c1bd88f31336 0x1d40164933862e 0x241e199890696a7))) (q (q (w 0x327e36586c30445 0x2512293c53f0a4d 0x28c5618a0312e6 0xdd44a44ca1985e) (w 0xdd62c085490e06 0x141a651c1ab0579 0x18545e84ca5899e 0x2e163448b8497a3)) (q (w 0x224445084d10a05 0x31e42794ca7915e 0x32ae10b82729953 0x32b62fa81b312f5) (w 0x71e1738013038d 0x32be17380130171 0x281403e80270309 0x40426485c8940b)))) (q (q (q (w 0x11a41da4cb18052 0x1452659c437093a 0x55265ac1b3094e 0x1e1c0cf4cb78206) (w 0x1e1e3bf874e833f 0x1b5c367821b04e1 0x32ee48185fa9973 0x31aa0fdc26903f5)) (q (w 0x8f436a4c6b8936 0x23c42468a72997b 0x33066208a22997f 0x1322661c1ab0c2a) (w 0x17ea662c5d10b36 0xda44d74cc787f6 0xdac1b6803a935f 0x332e13181d69993))) (q (q (w 0x31ca666c5bd09e1 0x204a639c03b0366 0x193c4e44abd957a 0x334612381b4999f) (w 0xea069c0d31565 0x60c1514ab38142 0x11bc2b88b3d19a7 0x3356471807709e6)) (q (w 0x173a66bc2850dc1 0x11bc4834cd9898a 0x316e0bf8c5a99b7 0x3376016890718fd) (w 0x108c66fc4610769 0x18540ef4ce18786 0xd9c1cc4ce384de 0x11a423785d099cb)))))) (q (q (q (q (q (w 0xc36396830c99cf 0x1a160c986850bc9 0xd12407c72d101d 0xea1a2c0290056) (w 0x83c47e4ce98b42 0x33b622c8c8e99d7 0x1d84677cc6f0b91 0x155c5eb84c50e5a)) (q (w 0x33ce10487c699e3 0x22e267ac54913c5 0x133c4504cf78a92 0x33ee2c088b899f3) (w 0x33d44604cfd9142 0x235e46d88d71132 0x236e46385d31189 0x33d64638a311189))) (q (q (w 0x33fe4538581117d 0x340645d85811145 0x340e45585811185 0x1b5204bc0971191) (w 0x2312138c2710e66 0x1c44682c8c70d06 0x22f459187fa9a0f 0x34043894b2390e6)) (q (w 0x26da591cb23175e 0x2284462888107be 0x15ec3894d09918e 0xd1c686c5311a17) (w 0x344601480df1a1f 0xd04004800d07a2 0x2242689c6f7006e 0x345637f8cf799ee)))) (q (q (q (w 0xa6a68bc4150a19 0x174c5454d19920e 0x207442588d30cee 0x2a2e46f88dd11b2) (w 0x346e2e3838b0b91 0x34324abc27912ad 0xf34014846301be 0x1bdc0068009068e)) (q (w 0x2ebc42e4d0d806e 0x75a68ec90910b6 0x37a0fdc17103f6 0x125429840fd81fa) (w 0xb2642c9bb190a 0x347e68c80790302 0x188468e872d17ad 0x5f45a980ae9a43))) (q (q (w 0x240d182bd03f6 0x3486690862683f7 0x8c4691c90910b1 0x347c28681fb1a42) (w 0x7ec6914d2189e6 0x347c690859f0b2e 0x2427980fd190a 0xdbc1a38039006e)) (q (w 0x1bcc01b803906e2 0x343420e84150792 0x14c20fdc6f71a26 0x2162642c1330256) (w 0xd1c68343c18782 0x344e39686d49a1b 0x340241ac0051069 0x1c4c3888cff0cf6))))) (q (q (q (q (w 0x34965d788c69a43 0x23244208af9118d 0x2332694c8591a4f 0x15ec4e04d2b8fc6) (w 0x2468883cc9a5b 0x7ec4fd8035001a 0x344420a8a869a23 0x9e44164d118496)) (q (w 0x34466888d0c9a5f 0x21ba698c7350dd1 0x1bcc6884d3384b2 0x14c437989fa9a23) (w 0xea69ac1330256 0x7ee0fd8d351a22 0x20b2688c1810445 0x7ea69bc86f062e))) (q (q (w 0xebc1e741fb8dee 0xac1a14d39882a 0x2f742e443438052 0x34e42fd8d069a77) (w 0x34f6123824b068e 0x34fe20d846907a5 0xf3c1e9800b0fc1 0x34763108d1c8fc3)) (q (w 0x33a6a0c7e30e01 0x350e02880af01fa 0x3f246bc8d711bd 0x1c8c36a40fd809e) (w 0x34763098d1c9a8b 0x3472687c3411a1d 0x127435d85c70fa6 0x34761a386210076)))) (q (q (q (w 0xaf40288bdd1a85 0x3f468e869f0bda 0x14bc286812b06e2 0x1f8420e803b093a) (w 0x7ec687812b0a5e 0x34f469f8d390682 0x2e1e30c8b868a5f 0x2db2297c6f70a5d)) (q (w 0x20b442c88cd0fc6 0x231430088a09a1f 0xffa300c881118e 0x34762fd83ff875e) (w 0x350e29880fd09e5 0x14bc01c803513f6 0x34d601b8d349a8f 0x34726a4c57b0781))) (q (q (w 0x34b46a34d1d8c26 0x353669a836f1a97 0x3a6a7c41507fd 0x354e2798d5180e2) (w 0x3a6a3cd0b1a8d 0x143401d80a907ee 0x1f4c6914d558a1e 0x2bac29880fd1aaf)) (q (w 0x341c69a86130c2a 0x7ec1a38d0b068e 0x20b416488409ab3 0x3576026800e9ab7) (w 0x344a6afc4bd0075 0x17341c3803b0d2e 0xd1c683872d1abe 0x35346ac83671a6a)))))))) (q (q (q (q (q (q (q (w 0x353469a836718aa 0x31944174d599ab2 0x35646a3837098cb 0x24226a3cd35068e) (w 0x2bac007861b0faa 0x34d442c8d430762 0x35646aa8d209ab3 0x35661b38d35068e)) (q (w 0x350c4fd84891a35 0x346e6968d591a6a 0x1442696c619012d 0x13cc63d807111fe) (w 0x352c1b84d5997ea 0x7ec6a68d471a36 0x7ee37b852f1a6a 0x14be4398baf10e1))) (q (q (w 0x346e13c830305ed 0x209e42982c5104d 0x203269ac9070541 0x14c25e4c83d1792) (w 0x3464231829f01fa 0x216c33d885e9a8f 0x1c445e589571a97 0x218441a881a9797)) (q (w 0x20d6266849c9037 0x2fb642d8bed100d 0x212c4698abb1039 0x4c2064d4d91b2) (w 0x13cc02685109abf 0x358e2d288409ac3 0xb4c3fb4d6590b2 0x1bcc0fd4d679082)))) (q (q (q (w 0x35a637f88cc83f7 0x22e26b5c6131a19 0x4941b487310b9e 0x12742fd803b036a) (w 0x1c4c38885810cea 0x35ac683861b1142 0x35ae286800d068e 0x34f46b586171a19)) (q (w 0x34e469f898907a6 0x342c0fd846f0682 0x27144484d3d868e 0x35126b6c8a11ad7) (w 0x1bbc69e4d4584da 0x35a66958d689a7b 0x348a6b7c03906e1 0x85c10c826b0542))) (q (q (w 0x1c4a6b8c9e90daa 0x155c1a38d7399fa 0x11bc5488d3d0a1a 0x14c0074d3d83f6) (w 0xa8c0c0800e80a7 0x32f61258cbc9aeb 0x34f26bbc9070539 0x21ba0fdc1fb0a56)) (q (w 0x207269ec859124e 0x218c42588d30ffe 0x4bc09580528fff 0x7ee37981fa8257) (w 0x224a6b7c0371add 0x20926bcc895175e 0xb2412c851058a 0xb443d44d7b8aba))))) (q (q (q (q (w 0x35f6097803a8f53 0x88a6bfc6210799 0xf32111c243047a 0x1dcc28642438c3a) (w 0x36062cb849c8ee7 0x2356468868311a9 0x235433d8679119d 0x216246ac711119f)) (q (w 0x33dc4e24d8394fe 0x23346c2c8911142 0x21bc68d882c9b0f 0xdc4fd4d1b90b2) (w 0xb441a487fe9b13 0x237c40e884b10f2 0x14cc69e434990c6 0x237e1db8d848fff))) (q (q (w 0xaea6c2c5571311 0x11bc2988d8b989e 0x363e14e8d229b1b 0x36462988c4f0a1d) (w 0x2bac1e6802908de 0x6cc1384d939a2e 0x14c462782c10bda 0xa4015846908de)) (q (w 0x7ec57583cd0c56 0x365e1db8d869b2b 0x366642e834b10e5 0x36646cdc9b31189) (w 0x1b541278b239646 0xd416086a70316 0x14c46a18c4f006e 0x93c0c58b229b3b)))) (q (q (q (w 0x125405786d50582 0x2c8e6ce89fb006e 0x327415c818b1b35 0x1a0c4f34b239646) (w 0x1e40388b22993b 0x1ccc6cb84f317ea 0xd2c43c4b239196 0x32246b88d3d10c6)) (q (w 0x2c8c299898909de 0x365420d86131a46 0x364c2fe873303f6 0xa42318d8c9647) (w 0x118e0fd8b231afe 0xd41388d8313d1 0x3422138caeb1a86 0x11a423782710c2a))) (q (q (w 0x17f41e683cf0056 0x22f2138c4631b26 0x34045e48949175e 0x2a345f68a1d14fe) (w 0x1ffc5fa88de93d3 0x232c1a48d2313d2 0x118c13886130c42 0x362a138c5fd1b26)) (q (w 0x2bac1e685310052 0x2f746c48cf08693 0x118e279807117ea 0x341c46fca9f10b1) (w 0x350a53fc61313d3 0x2a7e29885c90242 0x2bac1e683cf08d2 0x9c453f8d851647)))))) (q (q (q (q (q (w 0x228463b88b884e3 0x353442088c51122 0x345c2988c4f0576 0xd0401486130c42) (w 0x29fe2fe83d1079e 0x13cc6918d1f1aa1 0x29fc1a486210792 0x216415788408693)) (q (w 0x259c4244c77951a 0x31dc43088a91182 0xdc6a78d2317ea 0x18ac5758d430a1e) (w 0x313c2878d089093 0x21862fe85310052 0x2364425868311e9 0x2182454c86311a6))) (q (q (w 0xa462788490c2a 0x29fc57583cd0a62 0x13f45e448498692 0xd542d285dd0dc2) (w 0x2a345f6884104fa 0x236c4658d2317ea 0x212430986211a2e 0xd262fe8a7f0692)) (q (w 0x2c8c424c41b0b8d 0x9c40fd83490e5a 0x355c0c08d348693 0x33f46b248619a46) (w 0x35fc6bb8d229183 0x11bc4c484ef1b0a 0x32a138c2710692 0xd2606787d5171e)))) (q (q (q (w 0x6c450d850b1975 0x167c2d08c73001e 0x1c453b8c5c94ff 0x13cc53f8d2317ea) (w 0x216253fc3cf0a56 0x2e3e4208b2386aa 0x15ec3158a7f1ac9 0x2f262bd8cf494ff)) (q (w 0x15ec53f861519e9 0x317667c84ea94ff 0x2f22639c3551089 0x9c40fd8a7f0c26) (w 0x2ac63f28ab094ff 0x347265dc59f0b42 0x33c601d86990366 0x33c43158c490075))) (q (q (w 0x33c62ca85970b32 0x33e634c82671a25 0x15ec0fd8cf11ac9 0xea678c27114fe) (w 0x30f415c4d1d84ce 0xf043968d1d0daa 0x35942cc85970af6 0x15ec53f8cf10836)) (q (w 0x20ea138c1fb04e2 0x1bbc1384a7f86aa 0x22f46cc894884e3 0x16045184cf1914a) (w 0x20864ff88209a6b 0x21b24ffc0fd0541 0x21626a6c869136a 0x14426a6cd4d13ce))))) (q (q (q (q (w 0xc3c17d4d719aba 0xb4688800e9aef 0x35fe03c8071120e 0x20da6c5c14b12d9) (w 0x9c26c6c84d069e 0x265c00742718de6 0x31dc46b49978bf6 0x1f4c004899691af)) (q (w 0x265e313862d082a 0x15ec6c9ca7d10b1 0x365e07e85311b2b 0xedc6cdcd171b0d) (w 0x4c409380cc9b3b 0x1f40d88d971b3a 0xd044c4841d001e 0x10542fd83d10052))) (q (q (w 0x1a415d88d6824f 0x189c4cb8127009a 0x3152093c62d082a 0x2a1c69d841d8b32) (w 0x6cc6b248d7801e 0x15ec2cc85970076 0x235c0278531132f 0x262420d8127053e)) (q (w 0x10542fd8c190682 0xf4401586270c5a 0xaec63b881a824f 0x17243988c4f02a6) (w 0x105431388490a62 0x206e1a0862d0836 0x17ec0938d23132e 0x262431684150c4e)))) (q (q (q (w 0x18b2093c3d10052 0x15ec3874c559b3a 0x49c33a8c551b2f 0x2402787d298ab) (w 0x365c20d85311a76 0xd044c4862d18aa 0x206a62ac1270cea 0x19d462a8d231b2e)) (q (w 0xf440148989024e 0x206e63b88ca824f 0x14c262ac9bb001d 0xb0462780af1b12) (w 0x1c440d8c550bda 0x31de2798bf500f2 0x36263ea8c551181 0x6040b882150541))) (q (q (w 0x32246c485ed0fa6 0x189c68b8c7709de 0x856093862d082a 0x206c62a85ed0571) (w 0x14ac2798bf500e2 0x18b420a8627042a 0xe3c14d4215824e 0x14b442485c90e62)) (q (w 0x105400788d70302 0x12544fd48d78836 0x3c0c0817098ab 0x2a7c2cb86a3048a) (w 0xb446b85ed18aa 0x36143b0807900e2 0xf2420d8627042a 0x348c10ac62d024e))))))) (q (q (q (q (q (q (w 0x13415d81b48bdb 0xe40a9807b0012 0x17244fd873102a2 0x265c20d8a9f1092) (w 0x359246bc6270c5a 0x315454f857b0572 0x36143b088d70bf6 0x105431382150bda)) (q (w 0x7ec093862d0836 0x2ecc41f412784e2 0xd2c15d883d1076 0x2164627835506b2) (w 0x14342988d21119a 0x17b62bd8d64842b 0x68c007804d053d 0x235e15d82b9039e))) (q (q (w 0x8544cbc57b012d 0x23345c78bca842b 0x313c02782bf053a 0x52c1c7803b01a2) (w 0x12742988d3b0e62 0xd0469f88490b92 0x265c30d869f1a72 0xa469c8341042a)) (q (w 0x8561e7861b07a2 0x3c35181a50bf5 0x13c01b80351a9e 0x14c42798d430a1e) (w 0x2bac10a8531189e 0x13e1e680290c4a 0x21263898a23171d 0x13e027857b0c4a)))) (q (q (q (w 0xaec15c804d1935 0x21641aa88411767 0x7ac0b84bcb9a42 0x1d4016817d03d7) (w 0xec0d08cbb18f6 0x14442d0859f1ae2 0xf242798bcb0a1a 0x85402784150c36)) (q (w 0x6a44de85fa809f 0x165c2ca803b1a9e 0x2bac54f857b0b32 0x2f2e1e684690c4a) (w 0x143262acc25001d 0x60c14d4c778b2a 0x1c44639885c9937 0x2a7c21588cf0c7e))) (q (q (w 0x186c46d841b1a56 0x186c2798bb3132e 0x13e10a804f1796 0x49c02785331ad1) (w 0x21ba027c27103f6 0x216442088c9044e 0x85646f8d1a824f 0x210a113c17d02e1)) (q (w 0x2162138c85b0b4a 0x23d4420499795c6 0x1bcc0274bcb90b2 0x31ce6998812809f) (w 0x222a027c6ef009d 0x172268dc89f0a92 0x3fc3ac4d338836 0xbdc11781e881ff))))) (q (q (q (q (w 0x82c356475985f6 0x45c06d420b8d62 0x2c3c43a4d3b85ea 0x215c2c08852961f) (w 0x14c26c4c34b1a9f 0x21c26cec1310252 0x214a6cfc85b0696 0x217442b885b1a6a)) (q (w 0x146028800e9b43 0x20c642e82c51061 0x1ab407c845719e5 0x28fc4f186790d5e) (w 0xb1441949e38c9e 0x31bc2e54cf390be 0x369632786ae9b47 0x1c4c6cc86831b3d))) (q (q (w 0x22f45d188949b4f 0x22ea6d4c8d9114a 0x234c45188931746 0x2e8e3878da90d06) (w 0x36a6427834b10c9 0x22ec42b8c9d10d9 0x2b8c587870e993b 0x36ae04f803a961f)) (q (w 0x36b646e8549117d 0x367a6d7cd1b1155 0x12346a14d9f9462 0x14426d8c4c9006e) (w 0x16842cf8c7b0802 0x33ba6dacd911b67 0x27ec29680370912 0x217433d8cce99df)))) (q (q (q (w 0x201c42d885f109a 0x208c3de881e999f 0x333c162882f1006 0x27e46d985308f7b) (w 0x20bc576881e9007 0xa6a40fc2c51066 0xae41188c190686 0x2e3c68348238056)) (q (w 0xf4441186f31067 0xf3c30b862303f6 0x1bcc04b4aed809e 0x367460c8d470af6) (w 0x2e3e1a082bb0572 0x333e42083551a0d 0x1bcc6958d151151 0x2bb40158d31171e))) (q (q (w 0x18741e8898903f6 0x13c1e786170c46 0x20c46cf871295db 0xaec62785310af6) (w 0x1ef44544c4f8de6 0x22a62fe8c4f0f7b 0xd044c481fb0de6 0x188c30e83d10052)) (q (w 0x2bb402783cf0c2e 0x207e40f885887a3 0x348c027823107a1 0x13c1e7862315da) (w 0x33bc6cb8a9e879f 0x2fd420d86f3119e 0x8c41e787611b0a 0xaec3de43d1809e)))))) (q (q (q (q (q (w 0x14b467785c9017e 0x7ec2fe86f31152 0x106c1e787611b0a 0x14b6027862307a2) (w 0xec0078aa9103d 0x4042e485970b32 0x36140fd852d00de 0x188c20d83cf0ec2)) (q (w 0x13c11883d1009e 0x15ec11883c080df 0x2bac1e68469153e 0x13c1e78d8500de) (w 0x2872037c04f13be 0x2a7c2bd88230462 0x14b6162882c87a3 0x184430c87bd90b2))) (q (q (w 0x2bac1e6846907a2 0x361403786170c32 0x1be02783cf03f6 0xf460378d31009d) (w 0xa6c10982171afd 0x241c2798079005a 0x207e1e883cf0792 0x207c2778d751911)) (q (w 0x13c31189070faa 0x348c1e883cf0792 0xf46037804f0c46 0x235c6da86011191) (w 0x18a42798bf50de6 0x2bac1e6802908de 0x1f5667e83c08c03 0xe4240fccfd012d)))) (q (q (q (w 0x10041318511017e 0x36442d0859f0076 0x1bcc5d9881f1006 0x207a401c62909e6) (w 0x200c69848238de6 0xa42378601068a 0x7ec1e88aeb079a 0xd16037804f079e)) (q (w 0x33c450e86831a01 0x306415c83d19a9a 0x2b2300c6f30536 0x167c20085111976) (w 0x1c43008d910b42 0x2bac1a18b4509e6 0x27bc237802b0052 0x180630e82430c3e))) (q (q (w 0x200e37989091b41 0x213441b896110a5 0x28c50e48a990ae 0x10042888d6100f6) (w 0x200c6c8859f0af6 0x11bc30089ef09e6 0x187c1218aeb0052 0xf3c0fd83450c3a)) (q (w 0x2ba03dc06f009e 0xc0438043459b3a 0xd413983910c03 0x364c2bd8d4317ba) (w 0x212c57c88d891af 0xaec46b886311ba 0x1c45fa87d5068a 0x235e27986f31a56))))) (q (q (q (q (w 0xec0d782b91b25 0x16842cf800f0af6 0x1c437988d71b22 0x1bcc694407189e6) (w 0x184430c807091af 0xf34014846f0056 0x1864691861715d6 0x7ec1e7806f00f6)) (q (w 0x2242037c6ef009e 0x152444a407198ba 0x21041a7886e80f7 0x25861918b44879f) (w 0x2104437834f1a0d 0x2bb637b806e953f 0x225a5d9c317147d 0xd3c4214c4f9b5a))) (q (q (w 0x1cb42e34c5d90e2 0x320e64188469977 0x5c2677c2771081 0x165c5d14cf183e2) (w 0x361a68ac57b0b3e 0x204a6a1c59f0b2e 0x21126a3c84113a6 0x1b526b0c87312be)) (q (w 0x1c0a6bac48d0936 0x257c4204d7f99ee 0x270c6414d8590de 0x1c3a6b0c7131ac2) (w 0x12946b24d9f9b4e 0x165c34cc03b0d32 0x31246b24da18af6 0xebc6d0862b1b4f)))) (q (q (q (w 0x165c2cc803b0af6 0x368657686f703f6 0x36846d6c61319e9 0xea6d0c6f30af6) (w 0x36d62d08db39b4e 0xaea5e4c6f31791 0x241c5a28d6514ee 0x1a6253bc57b1a46)) (q (w 0x29dc34cc59f0b42 0x2c1e38bc90c2a 0x36d253bc57b075e 0x15ec3158ba31a2a) (w 0x1a646c34ba38de6 0x15ec1d78a771746 0x1bdc0fd8d49076e 0x15ec6d68da115da))) (q (q (w 0x36cc31346998de6 0x2e8e6288d6494ef 0x165c2cc803b14ee 0x21243164a778af6) (w 0x189a424c57b0c4a 0x2e8a2f6c5ed1892 0x168401d85ed0af6 0x21241e28d431b0e)) (q (w 0x7ec1db869914ee 0x17b637786f715da 0x172234cc5fd1a11 0x17b45ee86c98d92) (w 0x2126576800b0762 0x8524ffcbc313fd 0x2f0c07e8959053a 0x246c34c421581a2)))))))))) (q (q (w 0x2f7431582151b3a 0x27fc69142158a62 0x37e06f8027030a 0x367415d80cd1035) (w 0x85430a801f01be 0x14c40058bdd075e 0xec400686f30dee 0x8561e28d9a81bf)) (w 0x7ec1db884901be 0x37e57685ed0dde 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1080962870575276073),(3,222655534088210),(11,123156577083445),(17,123710025162926),(18,224855228514332),(25,222656339492894),(30,6693457640906494178224127781388314),(39,74962108728768922662748346),(40,106663500800151),(41,873787398487720084),(55,8707912661913830965434),(56,117661971808276),(61,8634031058343663771741),(68,252231819058208793),(70,423386198426705945),(73,84023812842954239150112792),(75,131957100691550),(83,968380583385489559),(105,27505866598602031528951835),(110,986394981894971547),(111,74962293209728156765479109),(115,51682885574723),(126,102265185853589),(127,1153027620230897819),(133,9298154414233064259749),(137,270367),(138,1270064574820999191),(140,698225990808482368784529850389),(147,8855301948775836131449),(149,873803341943267476),(161,29017023774026831604449304),(176,1315105519970877477),(179,1342132618984276011),(180,34638576132137),(186,14362075227),(187,22972025781609006702493714),(195,103915929772194),(199,495453140527947811),(207,8194351002233120889101939206594568),(225,423388948615307290),(227,36573843294895179458445337),(229,6166129849513340479509106300059656),(243,1342104577746755623),(245,788225053687054499),(250,1058459173606678686),(251,102266125508775),(253,1062977619862528191),(256,1342130966160039973),(259,6166129849513340479510205811703816),(261,508967238012370989),(266,623992207993965465351881252932),(273,8707723493685574607012),(275,779216205366214819),(278,70126184003807081819349128),(280,16711950529),(289,9187564044324349452482),(297,508963937866604585),(312,1035930181091246174),(323,118779101842672837326028818),(327,807167736432570919158876225558),(331,562980743303954461),(343,1040440369533616183),(351,869295345141883030),(354,131952670105653),(365,508965588745117734),(380,698225385275562317755575418908),(389,9445746380121670418456),(390,8892344074404200194208),(394,292763116193030185),(400,22971952030670855738851356),(403,112163139592379),(415,76170481055981100927983769),(416,14228742341),(417,1135019818925662394),(418,66499000716590270525923474),(420,529902718829467323392454721672),(442,563003285574426689),(463,12175256455500821782597),(468,232760233584327519685652611106),(477,131407411994782),(480,12886425694),(485,8154415753665008828565),(487,12886392895),(488,70730646958653690275643574),(491,50583642480708),(496,31133049908326391303356434),(497,138554371817629),(499,77380144857966262831554733),(500,54168150451399864650200342213901492249),(511,963883583378350277),(515,3652869704494889885749),(526,123710025195694),(536,32342123319906909152313362),(550,3390113460851455305293176993968246139669258248),(561,328071086194753260266044824237048669315233),(566,9445818464106941358256),(573,508966138500866127),(574,663631),(592,2535541389237231457416395994005534),(594,1071983718196240559),(595,1040449724778659998),(596,409874300838453321),(597,508960090045980749),(621,51682885197843),(622,218259165700130),(639,29017724957496355705962526),(659,4612095892728226332698),(660,1906771832616264286537480967405586),(662,131953476304955),(663,1053968769527316542),(667,4464612008831958196249),(675,4132561623149070090268),(677,4612068856834864521241),(693,139103322218668),(696,139103053717676),(700,9298167940976408666268),(702,53332421566534),(705,436899747228803103),(721,123160269373654),(722,6308716599),(732,59929893904416),(750,32439351566358),(752,9445746397716005003417),(755,69521499237614443184046118),(757,58830784872486),(758,9150648038180068745413),(768,12684599404),(774,131954818482281),(793,4021872127317698371634),(802,810733705035440277),(808,4169459615448221458505),(818,139104127639708),(819,210472778962622732014591377426),(822,138554573168874),(823,72846562326919315621159088),(834,3948071662766516461609),(839,1765463286167887918),(842,132507192090782),(847,131957436268774),(848,309507981736482249234144673822),(857,4612194982365254492201),(858,72846599242925462586622112),(868,8892380105951139299488),(883,140754200354985),(906,60479448293435),(908,58829979639870),(923,213859441066002),(924,414377900465627161),(925,216058464321554),(926,216059135492124),(927,218257487577106),(928,220456510832658),(929,220457182003228),(930,224855362748446),(931,213307940339721),(932,3252489),(933,27203708975719462916685852),(934,37783027522080015229763614),(935,217708402933788),(936,220457316237342),(937,222656205258780),(938,240188780772613882345525837848),(939,213860246470686),(940,737844302162181460226912567322),(941,217708537167902),(942,3186983),(943,3186987),(944,123709756711060),(946,98967321780281),(947,3252501),(949,3252503),(950,112163609436357),(951,3186971),(952,3219739),(953,986406529183105182),(955,418867204697006109),(958,3318049),(959,3252517),(961,122060220588191),(962,3252519),(963,161083554103324),(964,3219755),(965,3219787),(971,131954281685163),(974,68726725189709),(975,16980582625),(978,23576414949485369715179550),(980,4464575970687882510377),(982,3219781),(983,3252549),(985,1058472919313989790),(987,3252551),(989,436900846270406681),(990,131953879056552),(995,29017651170518961221894172),(998,29017208394613598349262876),(999,16711999689),(1001,99517077930132),(1002,123159665180858),(1005,3210107306630955065382),(1006,33854018603831621241389086),(1007,1085491219281576092),(1008,7822320315492702863515),(1009,131957099831405),(1010,118210252169363),(1023,121508921294973),(1025,69521499755592178046763176),(1026,3209999211993493815321),(1031,8892344075503913148569),(1036,2072666),(1039,1080992568866242774),(1040,102266796671027),(1041,1080990369440293078),(1042,8855392020768249675860),(1043,8855401027967504416854),(1044,1085494518890553545),(1045,16979337311),(1048,8855491099960051826794),(1049,128658297012406),(1050,4868367632043137927903439725592774),(1072,67707373039298301555703956),(1077,68727060783163),(1083,7382720591),(1108,8265105220907736416314),(1120,123159665131702),(1127,131957100691567),(1130,131957100691518),(1131,131956093698230),(1133,15705358435),(1135,12886425663),(1136,136355549855849),(1137,117111143178393),(1138,99517145047188),(1139,118210789040281),(1140,215509513912350),(1141,2877989338365145890834),(1142,31132717844420014532444178),(1143,986402131136774339),(1144,127008492937417),(1145,68726725025845),(1146,7382458423),(1147,210472778704296257388619669522),(1148,14351949731601798414357),(1149,1765463285496799278),(1150,2878034374362090684444),(1151,1040449724778561682),(1152,131405465510046),(1153,132507192058014),(1154,131404995747998),(1155,112163139592373),(1156,123157383282747),(1157,140754200355017),(1158,1040449724912836774),(1159,127008023060630),(1160,4058752127208774033481),(1161,68725987041340),(1162,16980582593),(1163,139101912703165),(1164,9445818439364976648352),(1165,986406529182982294),(1166,6510305342),(1167,136904768757953),(1168,1040453574143271062),(1169,7121289991998452179101),(1170,120960574922947),(1171,68725651284027),(1172,9445818439365110866080),(1173,9445872482560639410336),(1174,7584014415),(1175,5839142991),(1176,932357836096700611),(1177,562985691710423093),(1178,647230),(1179,16711753897),(1180,120960574922953),(1181,136905372737737),(1182,7584145470),(1183,139104396091548),(1184,6510207008),(1185,136905372786913),(1186,113262516822174),(1187,1071984270166909129),(1188,6510272574),(1189,1071984270166646953),(1190,106115422937238),(1191,28714792440736857998065692),(1192,6912983119),(1193,1035941177416278213),(1194,4464494909193460293657),(1195,562984042241630234),(1196,8892199942722308874400),(1197,106115422920868),(1198,4058752127208774099017),(1199,6308765751),(1200,959372836052836505),(1201,12281241623),(1202,7382507575),(1203,53332152901687),(1204,436899747497435168),(1205,127005875265686),(1206,8892344074403931758752),(1207,1085495069049020623),(1208,999917328669417622),(1209,1013428127551529110),(1210,8560077473055761522824),(1211,9445818439365111021737),(1212,9445818456959310553295),(1213,8781695141206379839646),(1214,139101174407316),(1215,1013416029299327112),(1216,9445602263833278406807),(1217,2693476858882863341588),(1218,2693463348083981230100),(1219,77380144830941916288123055),(1220,121510263562434),(1221,968387181864665239),(1222,1067481769648562348),(1223,1139534415682609309),(1224,1085495069048692899),(1225,8560329682332281020552),(1226,1153027619291398205),(1227,12483018817),(1228,954862637811957911),(1229,68725651284021),(1230,56630956449865),(1231,414379000178581529),(1232,213310356422684),(1233,1071983718397690025),(1234,7584178238),(1235,265743167897444377),(1236,817073675336435017756311044138),(1237,279253966913970198),(1238,3578961117264539418649),(1239,8523364145388058042551),(1240,26296534919090934823403545),(1241,58830852251686),(1242,7382769751),(1243,58830852251718),(1244,1044962120432017571),(1245,1071983718196240547),(1246,1957982),(1247,50583374045204),(1248,1564766),(1249,7584178270),(1250,50583374045252),(1251,8892393620597372223599),(1252,4169459615997977174057),(1253,423386199232012313),(1254,436900847075991577),(1255,968374535937269896),(1256,508960090515800137),(1257,4058752127208773836841),(1258,3136198723250170396697),(1259,4464440855001540362265),(1260,74962256302719313584382120),(1261,959366237170901128),(1262,7584145502),(1263,16712081633),(1264,423388398590812185),(1265,37783101309060161244708948),(1266,9445818463005818880111),(1267,7382507579),(1268,128658297061562),(1269,1071984270166532259),(1270,122060219670551),(1271,16712081601),(1272,136905372786881),(1273,16711950400),(1274,7896026206651404198024),(1275,270248416993779748),(1276,98966449619093),(1277,128656686538949),(1278,999917328065355935),(1280,8633941019887496151101),(1281,106115154305177),(1282,64079746917623837158973586),(1283,4612194984016065863753),(1284,1004408282839204014),(1285,436899747497254937),(1286,554657590089229868143734865940),(1287,5838979103),(1288,5838921759),(1289,68725987065885),(1290,463922444504735766),(1291,14429970591),(1292,131957302050973),(1293,1040435979809480854),(1294,105565600006238),(1295,105565330980923),(1296,32989308706842),(1297,127006345191593),(1298,167680758104094),(1299,981901272838471763),(1300,1058459725174702275),(1301,122060220784835),(1302,123156108107928),(1303,7382769755),(1304,7181492318),(1305,8302034753246612496544),(1306,495453140528062499),(1307,1008928922883293336),(1308,68726725288027),(1309,8523206504556082290853),(1310,1008926177526521949),(1311,68727060914236),(1312,51683154124870),(1313,6107619398),(1314,3431364644477501587485),(1315,4611938249146934468633),(1316,6510043167),(1317,6510010399),(1318,30790016974895),(1319,981901273375367252),(1320,68725651185693),(1321,68725986730013),(1322,97926828689898649003040776),(1323,490928097672495149),(1324,132507057873052),(1325,92367097372725),(1326,77380144799411771899748512),(1327,1013423178809458849),(1328,905316444572688532),(1329,8560226109437932544153),(1330,9445818463007429746864),(1331,9445818460807802511536),(1332,9445602263833278390425),(1333,1071983719337287846),(1334,905316444572688534),(1335,8486506694834220736662),(1336,136347026006057),(1337,7859249834636969795720),(1338,7859249836836194402440),(1340,1035950524204638402),(1341,4169450608248899780682),(1342,1080992565643952187),(1343,954863182198333499),(1344,122609439637699),(1345,1085498367583789254),(1346,1053954476615459010),(1347,1071983718196175011),(1348,131403384914083),(1349,623996742056138889707432247420),(1350,819747501359702073),(1351,117110941851805),(1352,128106796474565),(1353,4611978784842518552624),(1354,1044957722989633672),(1355,279255616248537126),(1356,123159933796447),(1357,1008923970718392411),(1358,72544109475046431921832072),(1359,128658297061558),(1360,864790095776915513),(1361,8523382168581385207958),(1362,51683154124822),(1363,32039412254177979615526942),(1364,104465886994595),(1365,2535541383796032129875900111224856),(1366,153387106943006),(1367,53881573171253),(1368,7933027799883725594782),(1369,968387181260513431),(1370,12752183319),(1371,2878034383708946268188),(1372,1008921229187940551),(1373,481942341645951017),(1374,109962438058089),(1375,68725584338964),(1376,4523504766942617071336596155105416),(1377,118210252169369),(1378,8302003213204337139848),(1379,139103322153108),(1380,8560329704875088339145),(1381,563003286044123209),(1382,14499483147946537852953),(1383,117269383594357727250710556),(1384,1085496718383702182),(1385,3357690259822614855699),(1386,1139534415615500477),(1387,53882177216562),(1388,58829979541554),(1389,122060220588185),(1390,29319144643054283937488918),(1391,14630527071),(1392,6912958543),(1393,6308765755),(1394,130306960498860),(1395,14429184023),(1396,213860716535842),(1397,13624737989),(1398,1062977619862528194),(1399,51682885673030),(1400,15435964527),(1401,797199263834374224),(1402,544967994061987881),(1403,1794154),(1404,62129588101175),(1405,1085496718383702214),(1406,3837283095438514528281),(1407,495454789460140074),(1408,31434764786843090300485657),(1409,77379480572492335946268831),(1410,1787953244006555682),(1411,77379554481075716596400280),(1412,51682885672982),(1413,1080992566315180096),(1414,16108044399),(1415,1080990367291785275),(1416,6510313551),(1417,1040449724912951449),(1418,18444782921879008325203193786251018258),(1419,8892375602350102462600),(1420,50583239565331),(1421,9445746396615687774357),(1422,120960574906568),(1423,113262651236535),(1424,45084607799346),(1425,12482764855),(1426,4095645589514247020580),(1427,968384434159239314),(1428,968380584794800279),(1429,4132561623149539852316),(1430,216059739791394),(1431,1080992568462663776),(1432,1053965465556934752),(1433,53332153114646),(1434,4095645589514247020552),(1435,1085498367583903945),(1436,68727060471853),(1437,563003285439995957),(1438,139101912670389),(1439,6912925775),(1440,68727060521005),(1441,90069069184355891866329122),(1442,117110606307481),(1443,725132872629575765),(1444,1008875041712463925),(1445,72846562344937564031951017),(1446,68725651234845),(1447,8265006121922510094472),(1448,68725986779165),(1449,959378882359926933),(1450,1747465382480584763),(1451,16712081639),(1452,67707778863150578502148247),(1453,7047376899518871273608),(1454,77380144848956864553558189),(1455,4058752127208505663558),(1456,6815166954715606865514731088879641),(1457,1085496718316462281),(1458,2804103279580172009500),(1459,7583703087),(1460,23576414872910430543773720),(1461,995381839580528776),(1462,68726724976693),(1463,7583785007),(1464,123159329726664),(1465,4612122919274463846428),(1466,47834460561437),(1467,215509514051643),(1468,562984042241605677),(1469,47834460725325),(1470,50583642480660),(1471,4464494904794943995929),(1472,30790016974879),(1473,1513262256791060552),(1474,213862461562910),(1475,616566079247609626062098907298),(1476,136905372541121),(1477,3542180233401858375710),(1478,16711999657),(1479,21925089445146249601885651705449962743786366140584),(1480,47834259382345),(1481,6107619390),(1482,4058752127208774164559),(1483,68725584339004),(1484,6815166956831374614784073030508569),(1485,8302034753246813757599),(1486,1035932928931324066),(1487,968380035307593881),(1488,1080969476504428716),(1490,53332421566486),(1491,12282150975),(1492,1513271053890756684),(1493,77380144857966264442429647),(1494,6107619350),(1495,7181492286),(1496,1085498367583641769),(1497,563012083009462325),(1498,62129588363351),(1499,117658147291287),(1500,118210252169375),(1501,1040437629345521833),(1502,53332488675408),(1503,1139515721300426910),(1504,1139516820744839325),(1505,851282594758877330),(1506,7382720599),(1507,130305551278274),(1509,12483739758),(1510,215508440195105),(1511,37782510959185164251922488),(1512,76473450484245342916714665),(1513,1071984270166581417),(1514,132506654728361),(1515,9445818456959444811977),(1516,53882177364018),(1517,8892371098751414689994),(1518,8191345281055142977682),(1519,8855513644347206090934),(1520,14315236413280614834220),(1521,130305819582628),(1522,112162871140533),(1523,112162736873636),(1524,954870333856481429),(1525,1035928530884771990),(1526,70730646787499310638235706),(1527,77380144857966264442167465),(1528,6863008519275973943350),(1529,23576045938032805247467550),(1530,120960574726297),(1531,62129588150331),(1532,4611978786491785936941),(1533,68726725025851),(1534,7583752239),(1535,4464404833902042333206),(1536,562996688169050185),(1537,68725181480989),(1538,68725181521949),(1539,1564782),(1540,1958079),(1541,423386199232077855),(1542,51682885648415),(1543,837759151493054619),(1544,562999985562935352),(1545,29017651170518961221894165),(1546,3431387165774643134493),(1547,53332421386295),(1548,94569275646117),(1549,68726725288021),(1550,878300893853974677),(1551,116561924366499),(1552,954862638013374616),(1553,7859218298442515480729),(1554,104465886945443),(1555,94569476980901),(1556,117110136406169),(1557,6913007695),(1558,810737553594581141),(1559,118209782268057),(1560,62129588412503),(1561,68725987041360),(1562,12617949205),(1563,32439351566374),(1564,68725986992188),(1565,1044948926493917320),(1566,131405465313438),(1567,8560194570494699405465),(1568,1044962119962255526),(1569,8633639238578811445321),(1570,8560244123836442230920),(1571,574473699359205628662618013832),(1572,104465886994601),(1573,122060220391577),(1574,131956429430987),(1575,9298240000219713241181),(1576,127006345191599),(1577,277330609097704149235897352222),(1578,873802793596821650),(1579,1004412131129745566),(1580,1071984270166646959),(1581,8560329681232299581576),(1582,1035933479626129471),(1583,873787398823288983),(1584,9445818439364976681120),(1585,77380144848943669944123561),(1586,1053968768722395188),(1587,122060220784841),(1588,122609372487854),(1589,16040845503),(1590,68726725238869),(1591,864779649745617045),(1592,963877533245440151),(1593,105564391481393),(1594,119860459299015),(1595,123709756727494),(1596,123709890928812),(1597,819742003801809045),(1598,8191322742713088147605),(1599,103366241001625),(1600,130304276013204),(1601,1080969475899916351),(1602,990912328102305951),(1603,959366237238042777),(1604,121510733455532),(1605,1085494517682479270),(1606,53881908928562),(1607,32946032777861764011687964),(1608,126455112474729),(1609,4132548110150694977566),(1610,7896071247043240837177),(1611,7584047183),(1612,103366241099939),(1613,103366241132713),(1614,8486511185788524126304),(1615,77682376290325531360313508),(1616,8302003217603054985369),(1617,127005875314838),(1618,47834460635158),(1619,981902380738789446),(1620,123709353722004),(1621,1080961229026295973),(1622,8781695141206379913374),(1623,4464440851152175808532),(1624,594279229125681128750839996565),(1625,8781650092016235233475),(1626,69823657405488098287272086),(1627,864795043109781656),(1628,633898146676441610717519790248),(1629,8892344075504718577857),(1630,9445818463005819003055),(1631,571993285771895304358878273672),(1632,1044962119425269926),(1633,132506654793897),(1634,5192891137763990203152342659432608),(1635,1071983719337189542),(1636,113262516986039),(1637,7121231435306550722696),(1638,1157548814259364036),(1639,128658296979515),(1640,860287595661549730),(1641,846776247359185044),(1642,1139527815861182617),(1643,53881573171219),(1644,9445818456959444656288),(1645,995403832497774773),(1646,918840439003775129),(1647,941365035351441603),(1648,8560212598639050645640),(1649,8892371081156141301896),(1650,9445602261084499468448),(1651,1153045213423902880),(1652,1004423127856955566),(1653,32946106618881253572853788),(1654,32946217245302501107204124),(1655,12214247475),(1656,842268249215500451),(1657,1080966177231274096),(1658,15705358430),(1659,123159530414173),(1660,72846488535439421625344175),(1661,15033163863),(1662,15034138719),(1663,1080987070233444447),(1664,1035951073959657567),(1665,1135030265761988703),(1666,15705358447),(1667,15705358398),(1668,1053968771004825704),(1669,1826878),(1670,15705358527),(1671,1135039063197696180),(1672,71333560148283137287602339),(1673,72846562344933714600403120),(1675,1049460773398061253),(1676,112163139526820),(1677,8265105231898758324310),(1678,1085480772847411358),(1679,7859231815839272689813),(1680,1080990369440251966),(1681,123157786034344),(1682,15704318014),(1683,131957100298299),(1684,131957100331190),(1685,138554573144173),(1686,9187559541276423823454),(1687,12080078899),(1688,1135044011402985664),(1689,70428231027305395770663072),(1690,58830785093719),(1691,105565196886077),(1692,128107333345477),(1693,5719862355572906663225815044677650),(1694,105565599539292),(1695,128107333427397),(1696,131957099831356),(1698,76473450493255290950525101),(1699,6715371508047794724962),(1700,14966849722),(1701,1080990366889271354),(1702,1008923977161588846),(1703,1008923976758190138),(1704,959373385405841557),(1705,990909029030469794),(1706,8191322743263917785246),(1707,1008908582387990676),(1708,571994797002983810091447500958),(1709,100067638714425),(1710,106663500767381),(1711,3837251568591855493145),(1712,1080992566315761758),(1713,12214583355),(1714,12483739742),(1715,100065759666233),(1716,138554573144156),(1717,116554407272516),(1718,117661972004932),(1719,113812272791734),(1720,968382784556253333),(1721,15034138686),(1722,9445818463006825767088),(1723,4611951759945816686618),(1724,1053968770869657662),(1725,1013431426891743404),(1726,113262516879511),(1727,123159530414140),(1728,71939388288306286689861830),(1729,105565600006207),(1730,12886392926),(1732,8265105217603093667903),(1733,8892344074403931758751),(1734,864793395250847802),(1735,1008909683107627156),(1736,67103500542410880850542748),(1737,1080992565913108574),(1738,1080992568396169398),(1739,1826926),(1740,1053947878404079679),(1742,990912328102043799),(1743,1053968769528315998),(1745,633893310382813289848211964053),(1746,4612194985665601798192),(1747,855786195527213150),(1748,900825491073204287),(1749,927842140230459543),(1751,9298167937128117018710),(1752,4868323064690234347309129371549882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6607e84f30fc1 0x1c04180829b1a1d 0x17ec0e78d2b119a 0xd4351862d0c4a) (w 0x1bdc1d78699006e 0xec429886ef0de6 0xec45ee8d33039f 0x8540e746998016)) (q (w 0x17b437780df0d32 0x27a206fcaed076e 0x1bcc37b89ef0c22 0x99c1cb41cf81be) (w 0x25c6288d60842b 0x345c380968bdb 0x186440f4699875e 0x1ee03d88bc9037))) (q (q (w 0x207e41f85491075 0x1a8a424c5990075 0x16843b949ff8936 0x33cc61888568ee7) (w 0x209e48488271062 0x2e1c15d834517ea 0x206c3b989ff0c52 0x3400583c50ee6)) (q (w 0xd1620e83af0762 0xa6a3b9c59f19d1 0x209c01581850c02 0x209e4668d2b07a6) (w 0x209c30b81b70571 0x34b434cc00d0d32 0x10744ff83450ee6 0x15ec2f643458af6)))) (q (q (q (w 0x10761a286e90e56 0x18a46288d590f79 0x10742d48d2d006a 0xe42bd800d078a) (w 0x364a2f6c345006a 0x1dce6d3862918a2 0x2e3c013807d0fa5 0x28c69186e90e6a)) (q (w 0x188c30b85111066 0x17b420e85a90ee6 0x7ec1a28039006a 0x37c1d7800d0016) (w 0x73c2bd8aed0de6 0x86401641cf8dee 0x1ca407f83950732 0x2f0c14e880281ff))) (q (q (w 0x184430f853101fa 0x6dc16083d0868b 0x3fc1a280351b3a 0xebc28683c70d92) (w 0x1bdc298800b17ba 0x184430f83b1001a 0xb04308883281ff 0x1f8401a8d9d036e)) (q (w 0x187430f861101fe 0xec400686f70a62 0xd166d885c881ff 0x14c407e8bc31b1d) (w 0x1a8c15d8b8687a3 0xf4401b80351b3a 0x2f0c14e43d18c52 0x206c1e8441d81fa))))) (q (q (q (q (w 0xf1428683c7068a 0x1bdc0058bdd075e 0xd1607f83b1001a 0xf465ee8d3f0b91) (w 0x367448d82bb1181 0xd434c45ed8fc2 0x1a7c6918cfd083a 0x17b431186171a2e)) (q (w 0x1bdc07f834507a2 0x1bcc37781cf0a62 0x2c1d883af01be 0x14ac06fc1fb15da) (w 0x91412085fa81ff 0x13c1e28d08839f 0x13e2fe86f30dee 0x13c0fdca910a19))) (q (q (w 0x13e06f80ff08de 0x90c00686f71aad 0x155c277846f0c3e 0x208a027c04f01be) (w 0x11bc0278a910a1a 0x13e06f855701fe 0x35b2121c99b1059 0x3fc1e983459a2e)) (q (w 0x13c06f853308de 0xedc1a2404f876e 0x11bc1e980ff0a66 0xec61188cfc868b) (w 0x1f521e8c3b71ad9 0x155c6b4861510c2 0x14341e884ef1912 0x1bcc37b806f075e)))) (q (q (q (w 0x3fc06f846f0a66 0x15841a2404f809e 0x2362027c0df009e 0x24cc469406f9266) (w 0x1c44632806f175e 0xf9c01640df8a5e 0x37e55080de81ff 0x9763ab879104b9)) (q (w 0x8521a2c55709e1 0x15646bd421586c6 0x10761f683b487a3 0x3172295c4b70da9) (w 0x1c4c3878c830cf6 0xbbc57f8ab68a5f 0x2fd22f6c3110626 0x1154259461f8aae))) (q (q (w 0x1fa2206c40d081e 0xbd222ac2dd05ce 0x2fca34cc30f04f2 0x1f1420646c98bae) (w 0x26c007440d8e8a 0x154c2a889a08ee7 0x21444f388668fab 0x216c341885c8fc3)) (q (w 0xb8c17287e68fd3 0x200e58f82ba8fcf 0x12f44838b1f0725 0x1b3639684c30d9a) (w 0xae2054c0a9164d 0x62c54f80df068e 0x17f446388c51366 0x236c3418d4681bf)))))) (q (q (q (q (q (w 0x5a43d2481b918a 0x1a145d78483023e 0x204c416870f136e 0x15ec28648238d06) (w 0x236c411482787aa 0x206e462881b054a 0x208e38788270bc5 0xdcc2fe881b118d)) (q (w 0x79c32340df81be 0x37e37780de9037 0x3ee09080fb02a9 0xefa090c7210e15) (w 0x13e44df80710aa2 0x2334001804107ca 0x30e427f40719122 0x1c414383e105da))) (q (q (w 0x2cb43ad86e10f6e 0x120c47d811f0f5a 0x1a1455d818f175e 0x1a0c46d870f136e) (w 0x3362038c891119a 0x1c20c7c72d02a6 0x13c2038c289080a 0x13142ab85c908c6)) (q (w 0x1c3c2bd882319fa 0x18ac2fe851700e2 0x204c34180df11b6 0xe9c1f240718dde) (w 0x1ed206fc48309f6 0xe941f284330f16 0x1c4462428795fe 0x154c5ba870280e3)))) (q (q (q (w 0x1644474873d05db 0xf861098c26874f 0x300a038c071118d 0x117437f43e5863e) (w 0xe9c2a88d6b0867 0x9545fc43a79122 0x1c6379807088c7 0x13ee18d8c150e05)) (q (w 0x1c0a3d6c55908e9 0x2c7c55847b58636 0x2d82411c3f107da 0x8cc0e248278f82) (w 0x71659287110452 0x20c62db87c10961 0x3442035c06b001d 0xd9401d483383e6))) (q (q (w 0x12c43dd486186c6 0x9439e87c511d2 0x16d608985b48f77 0xa8a038c0711195) (w 0x54c1cd49338212 0x170c34a8d1294ef 0x1cb448c4ab18296 0x2bfe1958c9a95db)) (q (w 0x79c32b82030e01 0x26a40b1819b06aa 0x1d6c3c4878b0f0a 0x120c47d83d9023e) (w 0x26cc4db8baf0466 0x341444088c7119a 0x145c37988db118a 0x1c431081bd0bfa))))) (q (q (q (q (w 0x1cb4483839280e3 0x1c467a416384de 0x160443f40718de6 0x1f94007419b90fa) (w 0x1bbc038487d984a 0x1e2c0f389a880e3 0x60c0eb41e78f12 0x2c96004807c9353)) (q (w 0x2d861938363072d 0x2e1e33583370e15 0xc9419383d114b9 0x2c0e0998b02864b) (w 0x2e3e0f88181193d 0x2e8e5748cd70e6d 0x1c2c1cd814d127d 0x12fc2e34bc38e46))) (q (q (w 0x249c4004bc98ab2 0xa72400c7ed0fde 0x279a081c1010206 0x232443788590cf6) (w 0x2fce46280710dee 0x23145fcc9dd1191 0x30562a686fe9807 0x332a613c3c90689)) (q (w 0x1bdc5e541a18342 0x1f941f68c549873 0xd1c37b8bcb0a1a 0x232433d871118ab) (w 0xe9a62ec595118a 0x1bdc42c8b6f1682 0x232446688a10b1e 0x347c1e28d5098cb)))) (q (q (q (w 0x319461383450ec2 0x189c3128bf318ba 0x127c3584c2780e2 0xe9c2ae8b670b92) (w 0x2ce42c7857b00fe 0x278c57b407f905a 0x145c03f89e389c2 0x33c066804d0b5a)) (q (w 0x22842fe801902a6 0x2e0a03fc8cd0cf6 0x1544358873d0f86 0xe9c1f2899f16ce) (w 0x278c59c858f1122 0x309c416807f0fee 0x16b420285fd0a2e 0x233446288c90cf6))) (q (q (w 0x18945f98c5d1142 0x19ec38780710c4e 0x1fe03888c9118a 0x238c5fa8cdb1689) (w 0x267e60382b8874f 0x1c3c388857b18a9 0x231433d86250c4e 0x1c3a4f1c0711192)) (q (w 0x231433d89e319fa 0x1c6038807f1192 0x1c203fcc811911 0x8640eb40718dde) (w 0x1a400749e3843a 0x21b4493885695ef 0x2fce04e800e9707 0x214a613ccf71a79))))))) (q (q (q (q (q (q (w 0x173262ac869124e 0x2fec42c4c5d82a2 0x90c4374c6590de 0x320603d88d88487) (w 0x2e3a641c27d0dc1 0x9a41c8432b8656 0x49409780cc971f 0x332e1818290993f)) (q (w 0x5c253dc5d314f5 0x2c143c646498c92 0x20b416c886e8f1b 0x2c162ea873e85b3) (w 0x216266bc4c3120d 0x29fc4284cdb84fa 0x33a6374807094ff 0x2eba688c00b0159))) (q (q (w 0x1c439488c711be 0x2032674c8c519d2 0x1dc1a44d1592ce 0x33a63798ce88693) (w 0x231c45c8c311141 0x345e67486f31192 0x216468289e713e5 0x345c03889f38de6)) (q (w 0x347e6ae87d29a2f 0x279c055882310dd 0x1bcc2878ccf0a1a 0x22e2696cce90c52) (w 0x281c4378d338462 0x220437988c713ce 0x232433d8d2d0c46 0x345c0388ce910b2)))) (q (q (q (w 0x19ec4644a07919a 0x345e33d88dc99d3 0xa6a503ca071189 0x1bbc5034d2d843e) (w 0x11cc23586d8940f 0x351e4da88a09a87 0x21626abca070dd5 0x48c0aa4d2f9a5e)) (q (w 0x9f416689b09ab3 0x26c667489e6859b 0x14326b5c8f5107d 0x19c2054c50f0152) (w 0xfc3ac446788ce 0x2b961108ae48eb3 0xe7a1e5c4ef0795 0xd9c624439f889e))) (q (q (w 0x2e1e3918b86889f 0x35da6b6c1b3094d 0x19ac6a24d7784f2 0x26a613489a89a8b) (w 0x1a12551c1b31545 0xfc465f46858ba6 0x161448004997f 0x1432658c1091961)) (q (w 0x1cb41924d7b87f6 0xcb61968922864b 0x31fa293c4d10a4d 0x16b400b49238666) (w 0x71e30781c698ff 0x1d325f0cb4117c1 0x18c274474d8d12 0x298e2628a6280c7))))) (q (q (q (q (w 0x7840ee823b0375 0x35266a48d569b0f 0x344a6c7c6f31a81 0x18743754d9b94b2) (w 0x4ee09d85b29b43 0x22e44668c431101 0x1aba621c8c9118a 0x231c30182590cee)) (q (w 0x966462886f1026 0xaf233bcce91369 0xb0c4d54da7928a 0x26ae1b58c488587) (w 0x310e37786f31885 0x109c21284690995 0x943d883be9b5b 0x352637b8d489b63))) (q (q (w 0x9946d9c1a703bd 0x28c6d38ac284cb 0xb1e16389d49b4f 0x310a0c4c1891511) (w 0xed24eacd4913de 0x2e2404b4c43989a 0x15ec6a486f313aa 0x23224eac6f71aae)) (q (w 0xdea12ccd2b04b2 0x1bdc4f94d498226 0x86436c49f393aa 0x36de2e986409b6b) (w 0x36e634a8a590c95 0x17e26ddc9ab0075 0x17ca24cc5f50932 0x17ca6dec4950922)))) (q (q (q (w 0x2bba6dfc5f9187a 0x370644888a119fa 0x1b9a677ccef1059 0xfe44774dc38e3e) (w 0x371612586a291df 0x36fc4a289050be9 0x125424889ba920b 0x371e20985c8892b)) (q (w 0x17d26e4c3fd0a19 0x17d2122c241048a 0x17ca11fc23f0476 0xea6e5c4970936) (w 0x40c0ac4dcd9322 0x281650287d29b9f 0x2f4a660c1ab1981 0x13c3754bd38d3a))) (q (q (w 0x2fd403b807f11c6 0x37460d485f680ff 0xe426e9c3170521 0x23bc01d4dd5828e) (w 0x375e168884091df 0x22026ecc6091101 0x127c4e34ddb8c0a 0x9ac0c181e0938f)) (q (w 0x377e69586fe9bbb 0x37862ff8605110d 0xed26f1c75716a9 0x26b44264de587de) (w 0x9924d6c8570fda 0x18244684de78032 0x3742304cde11106 0x376c4624dd18c36)))))) (q (q (q (q (q (w 0x43c05a8b689bc3 0x37ae5fd88509bd3 0x16c42d984791bd1 0x284c4df8aef1612) (w 0xc1439e44798a92 0x2104167886e860b 0x23246ec88ca9bd3 0x29c653888129bb3)) (q (w 0x95c3574ded9192 0xb8c40942578ca6 0x36c17d465390de 0x5be0b781b49bdf) (w 0x1f565a087d517c1 0xe625f0c1b10571 0x19643ce4df1828e 0x202417387ee8f3b))) (q (q (w 0x195432b874e9be7 0x37de37b88589beb 0x37e643789c91025 0x43e088810f0561) (w 0xb26fdc18b0bed 0x2acc2874dfd843e 0x1e464380ce9567 0x123c24d85ce990f)) (q (w 0x137e26f86e09bff 0xdc2700c3ef19c1 0x28f44664e03825e 0x100c00580b09c0b) (w 0x381e59187128807 0x38260bf81a303b9 0x100a705c00f0162 0x100e0dd8039006a)))) (q (q (q (w 0x334e4838cd30059 0x109c212814d08d2 0xe42706c01914c2 0xd413181df128a) (w 0xadc0dd4e0f8072 0x383e70781df0722 0x384651e8535116d 0x22844488b331171)) (q (w 0x384e51e87029667 0x22bc45c8ba51141 0x384e70988cc9c2b 0x108e1f984b50845) (w 0x6a60d4826303bd 0x385e4838b8f0059 0x1cc213842508d2 0x51c0078a6107de))) (q (q (w 0x6462d8099025e 0x251c05840998c36 0x109c034848f1296 0x26401d83f31c1a) (w 0x26600c861b0352 0x241c01682691c1d 0x31124a5cd5d0786 0x25d401d8e0b07e2)) (q (w 0x36ca4bac00d02fe 0xfb401d80b104c6 0x35744a5842507d6 0x1a403980bf12ea) (w 0x2c604c801900ee 0x69c201809d164d 0x98c61f81df02fe 0x100e70680990032))))) (q (q (q (q (w 0x60c01683c91665 0x10a4004809b1b0e 0xfc41f5848b1c16 0x54c0a684030076) (w 0x640588a611c1a 0x2cca058c0990102 0xb425f8c230102 0x8b404f8d870306)) (q (w 0x26403980370142 0x2c40a38a610032 0x100c0068c468807 0xdc05081471846) (w 0x2c604c80190162 0x5fc201c3350535 0x10844c485c89297 0x133c44e4975897e))) (q (q (w 0xc047094b3389a2 0x26246ce8c991847 0x26264a5800d0682 0x311e5998e1109d1) (w 0x311c4458ba51119 0x31342358d9d1172 0x252c4ba89890842 0x4c43108081001a)) (q (w 0x10824c4c12f1c2e 0x26246ae83c319be 0x26260978e1700aa 0xf544488ca51141) (w 0x29840398989189b 0x2c40408019028e 0x228454c8b089313 0x54c70a4c5b9122)))) (q (q (q (w 0x644c489f5194b 0x2c431180710102 0x29824c4c3a70132 0x188c0388081194a) (w 0x316a652c0990162 0x2c431180710102 0x108262dc3a70132 0x641d38081189a)) (q (w 0xec1b38e16989b 0x13aa6c3c4b9097e 0x31341db88911666 0x1cc05f8c5b1b0e) (w 0x27c1d38ca500aa 0x2c431180711312 0x166c4ba49898132 0x22cc5d18b5492eb))) (q (q (w 0x1b6c26884d3116e 0xe5419184eb10b2 0x22444ba872f1172 0x56c0bf81a10076) (w 0x1cc70b83c31aba 0x188400c8a6100aa 0x188c04c80a100e2 0xe9c0588d39076e)) (q (w 0x239400744d39312 0x23964d4802c8db7 0x1b6c00683c30376 0x5fc0d046db8072) (w 0xec66983c3001e 0x134c05f814d0db6 0x28c04e80990032 0x3462269c9890142)))))))) (q (q (q (q (q (q (q (w 0xec1f88421096a 0x1b6e007817f0342 0x25d603980bf1c2d 0x25d4530814d19a5) (w 0x1b6c1f6842119be 0x28404e801909a6 0x122422244d39312 0x122669f83b508c2)) (q (w 0x1cc4bac14d14c1 0x26a411181ba94c3 0xf0c483802d0306 0x341f684890842) (w 0x2c431180710032 0x262405183a70132 0x38146b4448994c2 0xec34f849d0b36))) (q (q (w 0x34fc69c83410342 0x122400786db02fe 0x1c431080190cda 0x26241d380a1013a) (w 0x134c05886230132 0x122637a83708683 0x3c1e1843b0839 0x75c4d4817f005a)) (q (w 0x642448263048e 0x28404e8a610146 0xd0626983411312 0x10844d483c30059) (w 0x107601c848d0376 0x169c131872514ed 0x28c00c841d0076 0x3c1f683350142)))) (q (q (q (w 0x29841a0809d1296 0x2c431180711312 0x3c1f6850d0132 0x262404e83411296) (w 0x10843108c428133 0x3462058c3c3084a 0x2c41a0c02d0306 0x29844a5800f12fe)) (q (w 0x6404c80cb00d2 0x25fc54c8ca68163 0x252c00783ed07aa 0x64065806900ee) (w 0x2c605886ef0132 0xea20ec5110b51 0x10720d0c17f0342 0x264536814712fe))) (q (q (w 0x16a40d08b270032 0x64065806912fe 0x107604c8a6d028e 0x224427584d1115d) (w 0x16cc51e889a8877 0xedc21d4489988e 0x186c31180710842 0x107454a8497091a)) (q (w 0x64065807700aa 0x14042be441d8132 0x1224623888b111a 0x25fc21dce151172) (w 0x64065807700aa 0x2c404c8a6d026e 0x60c1348c3e8913 0xfcc21384b5005a))))) (q (q (q (q (w 0x134e53080190c36 0x60c1f58ce10059 0x77c61f816b001e 0x2754038806914c2) (w 0x26400c897f0196 0x11bc5ee43eb89a6 0xb425a84390852 0x275403883eb04d2)) (q (w 0x29b4530897f0912 0x6404c80cb00d2 0x2644b884d3083a 0x2c9c28943eb883a) (w 0x2f742bc822c8913 0xecc21d89d500e2 0x29844bf800f07de 0x2c409b807700aa))) (q (q (w 0x51c1f581a10912 0x32c034841d14da 0xb2269c0990032 0x10946d684691bba) (w 0x6a401d422d845a 0x51c00c861b0a03 0x15e61f5809914da 0x10ec4ea80710459)) (q (w 0x68424484d30af2 0x51c058841d07d6 0x15403b8069026e 0x32c4bf8a6114da) (w 0x25a204cc0990032 0x226c45588b70a6a 0x68633b88c48163 0x2f2a116c8a11172)))) (q (q (q (w 0x30fa1f5c8c519d2 0x2641378ce31476 0x327c5c7441d8032 0xec0a3841d043a) (w 0x640d4826f187e 0x10ee30c8cc0883b 0x1974244c5db0dc1 0x176432e427b84f6)) (q (w 0x4ee29d813a89a7 0x14ee1ec83dd11d5 0xf322bcc1ab1219 0x2b4279800b0ade) (w 0x29bc287457d98f6 0x287c6c687108b53 0x1434098857c8c47 0x3ac647457d8a22))) (q (q (w 0xf7433e85e88cef 0x8fc4c343dd832a 0x21e429f88668cfb 0x227c4e688688d3f) (w 0x2ccc51346db8fe6 0x25a629f88909297 0x222a4c3cabf1199 0x212a4a5c94b1666)) (q (w 0x223a4c4c83917e2 0x22ba4d4c89f099e 0x27364378841182e 0x212a4eac0790539) (w 0x134502481f903e 0xb845064a058fa6 0x283643688110fea 0x20fc3fa82cd10ad)))))) (q (q (q (q (q (w 0xd1c4a442cd90da 0x310415c4a1f8576 0xc1251dc1b1144f 0x15fc5714305860e) (w 0x2fd42378574860f 0x15d6643807f11c6 0x1cda51ec58913b9 0x139c22e8b1904f6)) (q (w 0x1b8431a852694c3 0x29840328041007e 0x139c22e83b90cba 0xc1df43b989a2) (w 0x298426986e08a4f 0xee429380650516 0x943b487b10fb2 0x3d422e89a10e86))) (q (q (w 0x2e5c37f84e7041e 0x4946e743b989a2 0x2d62269c9cf1586 0x15d406580cf0e3e) (w 0xe42293cc8700ee 0x6c450245759956 0x144231ac2b90576 0x1c7e6e58dbf0262)) (q (w 0x1ec628581311b7d 0x28404e8dcd001d 0x24fc03c8ac68fb3 0x23c4124802294c3) (w 0x29be1fa85f30bf2 0x144a519c5651465 0x17643704b1987ea 0x131421044d989b2)))) (q (q (q (w 0x29d625f8a74964f 0x31e03a814f018d 0x19ba0a7c57b0b49 0x76a599c26f0c42) (w 0xe9421a42118422 0x135c2c485290a06 0x9d610d8274874b 0x254434584830bd1)) (q (w 0x14a6009840c886b 0x2d5632b831d0e01 0x36b25acc3e10535 0xfd430b88f1152a) (w 0x2f7623884f09747 0x1c4a5f8cbc51079 0x13aa60bc70f046e 0x30fe39d8b2d073a))) (q (q (w 0x2fd4471846f067d 0x310e6448bf4867f 0x2c1a0dac16b0369 0x2b9c2ee4b1b9636) (w 0x169427e85dc95cf 0x292c60b84a089fb 0x373447f44a18afe 0x1434287809d0142)) (q (w 0x1e4016409d92de 0x313627884f30792 0x316e429827d1079 0x22da644c3f31505) (w 0x8c28a4c9f8b12 0x226429f88b4994b 0x6ac30a8ad0916b 0x337e0a98a6c994f))))) (q (q (q (q (w 0xe5a69cc1f715a1 0x192a69fc32706ca 0x1b4c23086f51a72 0x1186348802b0cc2) (w 0x227269cc5890b49 0x22ac42988a710d6 0xd0654783409ad3 0x361e41f85a510ad)) (q (w 0x3636238847309e1 0x2c7c5114dad8682 0x185413781d89b67 0x27f609989fc9b9f) (w 0x1f450c81031231 0x36b419a86ed053a 0x2f7c2fa407d8e0a 0x28661cd8395039a))) (q (q (w 0x2f7e0928d6f1209 0x7342fa84990d45 0x28645ef839304c6 0x98e3788d28839b) (w 0x134332893f1946 0x13603e897d00da 0x100c19a86f10399 0x23fc54c8d9280db)) (q (w 0x11c437886ef076a 0x3c338846714ee 0x1a410f817f03a6 0x13419a897d0536) (w 0x74c1cd406980da 0xa6c05f8c4100db 0x6ac6518a2312fa 0x1c14026833500d2)))) (q (q (q (w 0x24640828bc280d3 0xcd41378723127e 0x1f4376806880fb 0x2b7c45c404d809a) (w 0x1f62bf887e80d3 0x612082cdcb1b7d 0x1c7c28641cd843e 0x1e42b484f283a7)) (q (w 0x143c09185c888cf 0x1ec428646658b3a 0x2f9417f46a38a22 0x1a8a0f8c02b03e2) (w 0x1c161fd850d0b36 0x6be0d78a890be9 0x107a38fc59d1735 0x2a261f78a19878a))) (q (q (w 0x5f60be8211044d 0x2b5a108c383196d 0x31d432542278baa 0x1cb462e4ad78de6) (w 0x1a341ab871095bf 0x17c02c86669737 0x134455f84e71802 0x40e08181568ccf)) (q (w 0xb1a0abc5871bc5 0x15fc45c42c784ee 0x19de33b85229787 0x2f7e01b803906dd) (w 0x1cd2535c69b14d5 0x187637586e90c3a 0xe541cd823d04e5 0x31062bf8a309803))))))) (q (q (q (q (q (q (w 0x2daa0bdc15d02f5 0x1c943854b6b80e6 0x48265bc33518bb 0x162457141218ace) (w 0x36fe0a985d09b27 0x9b449f856b196d 0x1c8c19a839b1246 0x99c672492382a6)) (q (w 0x15ac19b8c6099cb 0x1b4c1c686ce866f 0x28c5018aa298c3 0x1cb41cd4aa3985e) (w 0xaf46c24ddd82a6 0x143c288857b0bde 0x382e3cf88cc9bc7 0x1a8a6f1cde30c51))) (q (q (w 0x185c1fa88f10936 0x38362c489ca8d47 0x3a707c175115d 0x134444840a5814a) (w 0x1bc442c4e11915e 0x4c463d84f49c27 0x15f628685110afa 0x38564518a311149)) (q (w 0x2e1a38dc71b0dd1 0x15ce01580270ae6 0x172a486c1a51219 0xfec2f94cc5998a) (w 0x3e477800e9c2f 0x23be5978d6b10ad 0x251a591cb230e21 0x1d3438746a38d46)))) (q (q (q (w 0x35ae29986fe928f 0x2d3a45dcb311175 0x4cc4824b3180ee 0x23fc2858a1a969f) (w 0xcce199839091ff 0x17e408282b71969 0x369a2fcc9af06d2 0x239c1fe8adb0266)) (q (w 0x1f963f288fe9c33 0x23fe56d88e71c32 0x2fd429385c513b5 0x171630b86a28a4f) (w 0x22fc29c83b9188d 0x1a8e44b88b311ba 0x2b0c66489730c39 0x149c374461d8146))) (q (q (w 0x3a1a4c01f0692 0x11e2007c09f0136 0x8f4655409b982e 0x149e36f84e888f3) (w 0x25ce01d869b12f5 0x24ba623c1530b91 0x2dbc0ab4cc9899e 0xd1c1ca41578b0a)) (q (w 0xe6c23c83949c33 0x386e02a8abe88f3 0x2c3e3878b0f1a95 0x15a427981011989) (w 0x12a626884a8998b 0x2b2057c009015d 0x2407040ad8012 0x2600480e29a97))))) (q (q (q (q (w 0x2aea005c00b01c1 0x9f440240e18c0e 0x96637d825881c7 0x1324245859b0a19) (w 0x20160a585cc8917 0x16ca1dcc3b9157d 0x1c4270ec5870226 0x38863408e1f86a2)) (q (w 0x387a507c353141d 0x2e143884e238d1a 0x154421989c49c4b 0x389e02f84e88867) (w 0x28458c4e298aa6 0x24041cb4e2b8b3a 0x2b7c0a8849b1606 0x197c335893f131a))) (q (q (w 0x13143108b330db2 0x69c011465f84de 0xe62335cc2f15b6 0x12346d1490182a6) (w 0x31da264c4c9006e 0x4bc057498d87ea 0x5c2057c2b9057a 0x31e437c818103e6)) (q (w 0x6c40574171868a 0x56438e834283e7 0x276c04f802d071e 0x7c065821d190e) (w 0x1ba403b8c29168a 0x24a20acc7cf171a 0x1c4a1c7c1530e5a 0x2dc24edc58d06a6)))) (q (q (q (w 0x9bc5f786d30e5a 0x29143814c778c2a 0x291613b82c9063e 0x2e02488c68b1221) (w 0x512643c2c904ee 0x1a2c5ca4da38226 0x11bc1e6495192a2 0x38b6594850e972b)) (q (w 0xe9426d80030079 0x4a4005403d89ae 0x4a46a544db80a2 0x15fc2d2412989b6) (w 0x184c25d86ce89b7 0x38c6136802c9c5f 0x241c1ca839302a2 0x27bc6954e338e5a))) (q (q (w 0x1fdc17388cb1c6b 0x1fdc170886f1026 0x134c6a342e19026 0x34ac3938d051172) (w 0x2d5c6d0801f0dd2 0xb544658841105a 0x204c43782e30596 0x2b0a269c2e11a56)) (q (w 0x27bc4654727963e 0x34ac409882d05ba 0x38d42694da189a6 0x30362c88c0c9c6b) (w 0x38de0a9896d1a11 0xc04381853317e9 0xb846d08e39968a 0x14cc71b4e3b919a)))))) (q (q (q (q (q (w 0x38de69587031afe 0x341464785ed175d 0x271422e88c7118a 0x332471b86fd16ea) (w 0xdcc1708e3b1122 0x236c6d0828909a6 0x228471a88cb1922 0x25c431545ed919a)) (q (w 0xa6a71bca651aea 0x1c9c0518e370702 0x30bc5618b9d02d6 0x1c9c1c2829a8e4f) (w 0x2b0c6178b9d02d6 0xb84695864d0bda 0x232c168884109a6 0x17b66d088131c6a))) (q (q (w 0x2bdc27583b71501 0x32d400f80c500aa 0x6c445784d1121e 0x280c61780a31546) (w 0x22441c585ed163e 0x21042698385168a 0x204c71a88cb05a2 0x1cb46b982e11b42)) (q (w 0xe1626983471a56 0x9b425e83d10b8d 0x14aa393c39b1ae6 0x33f2295c9070702) (w 0x22bc2bd872702a6 0xd1c4508b930e26 0x240c58f83850a56 0x232c16888411406)))) (q (q (q (w 0x17b417088131c6a 0x193469584d31b42 0x1c9e48e88b88a57 0x14ac5518ac5115e) (w 0x2c7c1c28e2f003e 0x280c481864d068e 0x232c168884109a6 0x17b417088131c6a)) (q (w 0x13c00743859a56 0xfe42f98bad115e 0x20401d81b10ee6 0xaec62882b91142) (w 0x280c48183851586 0x232c16888410bda 0xb8426988131c6a 0x2b7a007cd2b0c9a))) (q (q (w 0xf9c170c02d07a2 0xb821c2c72d0f5a 0x36042cb83e70872 0x22e2170c72d097a) (w 0x195c47e44d38a72 0x204a2f6c8c70a57 0x2eec3c28793089a 0x216432b8df50e7a)) (q (w 0x1024463886f118a 0x21042848a150816 0x283c1ae811b0b6e 0x1aa42f68a490226) (w 0x102660b87130fc6 0x1024205c687118d 0x33ec22f870f0a9e 0x11345888408889b))))) (q (q (q (q (w 0x33ec45c8a131596 0x160c50985ec8813 0x305c387840b1596 0x113667d88b90e26) (w 0x1b4a2c1c0a31945 0xff43ec47859206 0x2f5401d47ad87f6 0x2a8e23584c68fb3)) (q (w 0x144428680a10209 0xee629f83b8973b 0x12225eac17f1b9d 0x14fc333848984fe) (w 0x231c32b88af1c22 0x373459446679122 0x36061fd83fd0156 0x199c37b85dd10b1))) (q (q (w 0x1b42333c08105a6 0x3686481803b04ce 0x199e3fb86671081 0x1cb42cd859d1b41) (w 0x240c70b8b289c23 0x1f8c708850c9c6b 0x19d45e54e378c9a 0x31e413686d11a7e)) (q (w 0x36042e580a10cce 0x220428785cf0986 0x36840a58e1107ea 0x19343968e3707fa) (w 0x1b9446546678fc6 0x199e3f1872d0cce 0x1f8a2a5c54b1025 0x8bc3884d819286)))) (q (q (q (w 0xe7c36e8b850c8e 0x2dfc4aa8c0d0bda 0x1bf429f8cc90f7e 0x38a427480251342) (w 0x231c32a865700c2 0x1bdc457439f899e 0x38a41908b9712ab 0xdcc46386550cae)) (q (w 0x22841cf82eb099e 0x240c5d58da0873f 0x152c0bd4b7f8e5a 0x4c4eb88590392) (w 0x3c4638657073e 0x5ee409860f0df6 0x241c0398b5b0729 0x136447c8290873f))) (q (q (w 0xc2a2a5c30f04f2 0x152c42c8365064e 0x1fdc1cf882d04f6 0xdcc35484cf02f6) (w 0x7c261814b0e5a 0x220437d800f1342 0x1dfc45087e3098a 0x3943a987d71bea)) (q (w 0x5ee46386570caa 0x1fdc06381310bc1 0x224452a85690026 0x3946fa87af02f6) (w 0x93c136860f005a 0x2fbc3688813003e 0x127c39688c70caa 0x232c26288810986))))))))) (q (q (q (q (q (q (q (q (w 0x19343f18b7f1b02 0x9b463c417b8cce 0x4e45c289b484f7 0x12c2193c8c70b6e) (w 0x26843e2832708fa 0x1f8c3548a13004a 0xc9e46386550cae 0x2a7a1cfcb5713e5)) (q (w 0x12c646587e313de 0x1c3c2bd8adb1c1d 0x1b8c25889f31a0a 0x152e5ab87e28963) (w 0x27c43f144b18962 0x1b4453286a68b6f 0xfdc1e389308ccf 0x30940558b290076))) (q (q (w 0x1a9e1a0844f0576 0x305c2d981130bd9 0x22e429c857f1426 0x1f8c137864d1a26) (w 0x183c009819e8b67 0x204c007803304ba 0x280c51183570fee 0x1bdc46f885906e6)) (q (w 0x1c3c1a38e0f0b1e 0x1f8c35486fb0e22 0xa94450810d0bbe 0x1b4a0cfc8c70cae) (w 0x8f41328dd1082e 0x328c097803b1206 0x6ac64586131446 0x105e5d887e284cb)))) (q (q (q (w 0x9963f1864d04c9 0x12ec39983890da5 0x25143758ca51c5e 0x240c2fb81b3056e) (w 0xaec30983f513fa 0xe2637d864d0fc6 0x26e41c480ab1c69 0xe263f1861307ea)) (q (w 0x1dfe3f189031505 0x2c5c3d7ccfb0e1d 0x19d445087e30c26 0x1dfc04f801b0be6) (w 0xe2413287e30c26 0x37346ae87608eff 0x22bc2ab85c90246 0x184c26784d71122))) (q (q (w 0x15ec67d87e3098a 0x1d8604085070a12 0x1d8247ccb571195 0x1dfc1ea83f307de) (w 0xb023b0c3891142 0x19d42f8c5f1180e 0x13a2498c7610eff 0xdf41bc80b50dfa)) (q (w 0x163c21985ed06a2 0x141c5778e290116 0x155c2e440b5899e 0x2e4c1be88af026e) (w 0x21bc05a8891174e 0x1b3c369872d049e 0x3c309864d1262 0x1d841c488a10df6))))) (q (q (q (q (w 0x131413287f707aa 0x6cc42440b58fc6 0xd1c26b82c1115e 0xe2445087130a06) (w 0x2d42bd83d50ec2 0x22e467d8326816b 0xe2445087f7016a 0x287c45c40b59102)) (q (w 0x9963b083891142 0x5241b687ff0b91 0xaf458f8945169e 0x13143b086130576) (w 0x220405a87e304ca 0x1c4433a8a82816b 0x1f8c3b082bb068e 0x322205ac881016a))) (q (q (w 0x220405a81498d2e 0x290c45740b58fc6 0xb06707870e84cb 0x19d405a819f1195) (w 0x36043f184f91206 0x67c33a87ae833f 0x22bc2f8891a833f 0x22840558675145e)) (q (w 0xc9e3f18903033e 0x67c45080ab0efd 0x167428a87e31206 0x228405583271172) (w 0x67e3f18903033e 0x16bc193cc170bd9 0x22e4381813908be 0xe641c8872d0602)))) (q (q (q (w 0x2ec127813701de 0x4c23b81c90172 0x3c0c582b70076 0x17ec25285fd1026) (w 0x2ca43fb8e171762 0x144404080ab0146 0x26ec05a87e30df6 0x2b743fb40b9833e)) (q (w 0x17b205dc0810146 0x1c4c1a980ef8816 0x284c3878c171596 0x3c05d85150af6) (w 0x2e443786fb1026 0x6ac2fb40b9816a 0x1f8c0cf80b90c2a 0x12940118d548173))) (q (q (w 0x2e445c89bb0156 0x129401140bb833e 0x2e445c80bb0a2a 0xadc2fd40b9833e) (w 0x117c6a485ec8177 0x13ec69e89350dfa 0x185437d800f10de 0x6cc1b585f50fc6)) (q (w 0x26bc1a3819f044a 0x4cc3c141398172 0x2e41fe81390076 0xae21c4cbb90273) (w 0x2e41c485039ada 0x67c20b40b98272 0xe264aa88588273 0x17b220bc9431211)))))) (q (q (q (q (q (w 0x1bc49a87110d12 0x266c22f86fb09f6 0x151449785ec80df 0x29522d7c45f09ae) (w 0x3cc5d4837f0382 0x1eac3e08c05052e 0x1f8c35487570bda 0x266c22f860f062e)) (q (w 0x374c18a8c128383 0x7046648b910dbe 0x117c03783510b5e 0x283c20485ad1336) (w 0x4c30f87f680df 0x332423e840f1122 0x1fda0e0c60f07b6 0x3dc448861f1306))) (q (q (w 0x7042f68c0501e6 0x102422f85af115e 0x19544634297941e 0xf6c0e08264862b) (w 0xa5c3da85ec8383 0x10240e08a0f062a 0x724009814284cb 0x13ec3888463046a)) (q (w 0x994128835106fa 0x16b4507806f105a 0x152c465860f0812 0x21bc09c8813001e) (w 0x228437d80b5062a 0x54c192406f8172 0x72400987f70616 0x2adc114823310b2)))) (q (q (q (w 0x231c5c28711068e 0x22bc0e2820d1342 0x1cb460b857b0b12 0xc543f1860f0812) (w 0x4e601883731142 0x1fda0a1c5b700dd 0x3cc07b85e1130a 0x1cb418f87030a66)) (q (w 0x3cc05e42298fc6 0xa7c18080550e06 0xe1205ec0130536 0xb8425e8491009e) (w 0x1fdc501803b16fe 0x22bc114882d017a 0x7142bd858902e6 0x4e43078409182e))) (q (q (w 0x228411281431196 0x1bc5d8800f1026 0x1f8c05a819f0172 0x1f8a09cc6fb0c9a) (w 0x2ad45d641c5901e 0x165c38988af068e 0x1b3401d81c50af6 0x280c0a98b7f19ca)) (q (w 0x3c45084090e5a 0x67c05c8bb10df6 0x1bc32687e3016a 0x5cc12e89d6838b) (w 0x840e287f7017a 0xc5435481c10bda 0x2284204813906e6 0x2ec440986fb001e))))) (q (q (q (q (w 0x2d40cf80b900de 0x3cc4c240218fc6 0x17618f805d0e06 0x17b41ed847d081d) (w 0x183c18a801300ba 0xd7c3b587a2817b 0x163c49a809302d2 0x1e9438940f387b6)) (q (w 0x8a4381857b0eee 0x2f407985ed063e 0xc542048021105a 0x204c1b988a1054a) (w 0x2e40378bb1001e 0x1bec3f180b5033e 0x129401d40218272 0x142445783d505c2))) (q (q (w 0x1c4c606811b09ae 0x1024010810d0b22 0x2ec400781431196 0x67c05c88a100de) (w 0x1f8c32686fb016a 0x1be719882c8043 0x1f8c20480b5948a 0x21740a98b608173)) (q (w 0x1c3c29b86870fee 0x1f8c39682670b4a 0x2e42f6858f017b 0x10245088cf90986) (w 0x8442083150c9a 0x89430988811026 0x1bec3f18615001e 0x162c61c88ae8173)))) (q (q (q (w 0x210449a80bd0e1a 0x184c44088130042 0x193467c84c30c2a 0x2d42f640bd8fc6) (w 0x193467c84c3017a 0x8940108841062a 0x102c38740b58fc6 0x15fc1c440bd8b0a)) (q (w 0x2f42f68a1316a2 0x89418a80b51172 0x170c0a88d90816b 0x241c22183970dee) (w 0x16342618d7b115e 0x20b43968cf90af6 0xd7464388b90e26 0x2e445080b51496))) (q (q (w 0xe401088410c9a 0x216205ac7e304ce 0xc542c385ed16a2 0x324a05cc9350e26) (w 0x2e042f683130c66 0xd8c49a885904fa 0x1aa411280b5068e 0x8442085df062a)) (q (w 0x1bec3f18615001e 0x2934189852a816b 0xdc40868633126a 0x216418a827d068e) (w 0x2d401088c71082 0x1f8c30a86fb001e 0x22e41fe82e0817b 0x163452588a1115e))))))) (q (q (q (q (q (q (w 0x21043f1864d1422 0x12441c240f38042 0x224209cc4bd05c2 0xac43fb852712c2) (w 0x3c407a8081016e 0x153c1fe87030a2a 0x13c09c88b919fa 0x2914416857b0c9a)) (q (w 0xc5438886890a56 0x240c1a3871301e6 0xd9401d8477118e 0x2d405e80211082) (w 0x1f8c30a86fb001e 0xe1c23285cc81e3 0x35ec5ed86d5088e 0x1a4707872d097a))) (q (q (w 0xec389857b01e2 0xd1c05e83651206 0x2f63f180b50c9a 0x2f6c22384650b8d) (w 0x15ec2c488a11af6 0x3c63f184bd115e 0x10ac26b8bdb1141 0x1c0c07585250a46)) (q (w 0x1c4c1ae85ed0a8a 0xc5439680f1182e 0x11dc45780211082 0x292c19340f18fc6) (w 0x21045098143862a 0x3c445c84770042 0x22bc07888b90afe 0x67e34488c681e3)))) (q (q (q (w 0xe520e0c35b0e22 0x17b42a287030602 0x22e4396814b0382 0x210418a857f0b16) (w 0x22bc05e87e30042 0x2d4078803b021a 0x12043188aa6817b 0x3ac29285230756)) (q (w 0x3bc0e2c5450e06 0x22bc18a8c170e1e 0x2d4078803b021a 0x16946fb40bd817a) (w 0x3be0108841017a 0x17b445c8b511bed 0xec23b80f30272 0x193402783151206))) (q (q (w 0x1f8c05a80bd0382 0x3bc2bd80211082 0x9f41898632816b 0x3be37b885906aa) (w 0x3bc2f686871871 0x70418a80b5021a 0x231c0108841017a 0x28443a688c6816b)) (q (w 0x2f642088b9136a 0x3be45c89671081 0x3c05cca4d0171 0x216413e83551172) (w 0x3c637d80211082 0x9f41aa80b91171 0x2e6010884110b2 0x240c2f983fd0fb1))))) (q (q (q (q (w 0x3bc45080f10fc6 0x2dfc01086f710b2 0x3ce32687e3016a 0x22e407984db115d) (w 0x19343f180b516fe 0x30ca09cc0211082 0x99c36981c1893e 0x2dfc45c80f3115e)) (q (w 0x1f8c481864d016a 0x1f8c05a896e8453 0x256a12ec2290076 0x12ec64585b3036a) (w 0x2f4226882d1102 0xec23b825d1142 0x14e409c88590452 0x2dfc45c80f3115e))) (q (q (w 0xc543f1864d1206 0x50a05ec0b50042 0x15fc29c8a131622 0x4e6010884101e7) (w 0x4d40a1c9eb01b9 0x321445085a11c2e 0x2204235844d1b3a 0x51c20e8b71098e)) (q (w 0xb4c13787f70da6 0x21043f1864d001e 0xdc05a86fb0042 0x1bdc05c4135817a) (w 0x4e445785ad026a 0x31dc0a18530826b 0x168470b88f101e2 0x1bdc42c80ef1142)))) (q (q (q (w 0x4e445781350a66 0x2d401087e30c9a 0x1b3a077c5ad017a 0x3bc45c872d02f6) (w 0x3be05a87e30c9a 0x1cb436084c31a7d 0x3d42f640f18296 0x22444578abf0b16)) (q (w 0x9b43818c7907a2 0x3c42e686d90a66 0x1c4442c857b06b6 0xc5432688f50e1e) (w 0x1f8c3968675021a 0x2d401088410296 0x37da05ac0ef017a 0x210407988af11ea))) (q (q (w 0x22e407786750042 0x3cc4aa40b5816a 0x2e205ec0211082 0x2d443785ad059e) (w 0x2e605e80211082 0x6fc207839d0821 0x1f0c0ce8ba90c1e 0x268439e875d0e6e)) (q (w 0x2f44788880817b 0xdf45ff828104fe 0x44c08e8b811142 0x1f8c35485ed141e) (w 0x2e416785df062a 0x257c2bd83cf126a 0x8442080b510de 0x841e78711033e)))))) (q (q (q (q (q (w 0x21041678a57016a 0x2d401083cf10de 0x210416783cf09f6 0x23e405a886f0042) (w 0x31e42f040218fc6 0x231c3b38df4816b 0x3d4020828b00ca 0x2e5c2688abf0dc2)) (q (w 0x10601088db115e 0x2cc02083d10b95 0x1b4412589008173 0x1c405c826d0cce) (w 0x1b8c010864d0082 0x54c05987e30e5a 0x99c4de86d08173 0x1c42cc85970076))) (q (q (w 0x1cb437180210c9a 0x17b205ec57b0fc6 0x148408b8481038a 0x1c3c3898c170386) (w 0x3be268853f062a 0x2e405980bd0081 0x15ec4e089288083 0x2e63f1872d02a6)) (q (w 0xb401d8131018d 0x7c368826d04ce 0x130c26284bd0c56 0xf9c63c40bd8e5a) (w 0x1c3c33a80bd0ba2 0x10444886e30172 0x8439681530af6 0x1c0a05cc64d0fc6)))) (q (q (q (w 0x9b42998a770602 0x224405c80b50bc2 0x1063f1872d0082 0x2e61a380211a0d) (w 0x1f8c137872d0732 0x1c0c1808392817b 0x9bc39685c70a66 0x8446240c78fc6)) (q (w 0x3ce2a28a5081e3 0x257408f894f09fe 0x28c43418baf136e 0x37841128951118e) (w 0x220401d81fd105a 0x131425e802d02c6 0x236c18a80c70986 0x1f8c2d680f10042))) (q (q (w 0x2f605e81510296 0x2f2063c4c518c5 0x17403740b98172 0x1c3c388811f0bda) (w 0x130c33a82250496 0x193436c86d10cce 0x25443f1872d062a 0x1fdc01088db01e2)) (q (w 0x43447e405d8082 0x12f4016803b01ca 0x137a037c20d0986 0x14ec27f87a5050a) (w 0x1c444ae85e3023e 0x1bc36786750e1e 0x7240ae81950326 0x93c136826713ae))))) (q (q (q (q (w 0x1014009862b00ba 0x1b8c1b983150c9a 0x1fdc3f1872d0b5a 0x3c44a888130082) (w 0x324437d800f11b6 0x31e45eb405d8042 0x2afc5e488ae80df 0x2244072802d00be)) (q (w 0x231a02fc7e300de 0x3c418a85ed0d0a 0x19d403886ce817b 0x163438880e5915e) (w 0x476371864d023e 0x47438780ef01c9 0x1bc448805f017a 0x1fdc39686e30c9a))) (q (q (w 0x3c44a888130082 0x13140108c9111b6 0x1f8c05c805d1102 0x15145a687a480bf) (w 0x22bc08e8193017a 0x1c3c38885e513a6 0xf9c36c867500e2 0x2204262805f04da)) (q (w 0x204c648895100ba 0x8446d864d0172 0x1cb4371837301e2 0x9bc063405f8fc6) (w 0x16fc1cc406f8e5a 0x1f8c396864d1a26 0x1c4c1a3870f0cea 0x174137805f0af6)))) (q (q (q (w 0x2b0202ec7e31102 0x31e42e88d8b02a2 0x1c445780ef1122 0x344c36783e704ce) (w 0x15ec371870f0cea 0x1bc020801b00be 0x84396805d098a 0x231a020c64d0fc6)) (q (w 0x10467d80f11462 0x37c15486e080bb 0x1d145a887b90f4a 0x26dc2c38233129e) (w 0x195c51889b3175e 0x236c18a8c2b118e 0x22e41b980f10042 0xea02fc4050082))) (q (q (w 0x273c0a38adb152a 0x32a038c0191bce 0x293429540b980d6 0x356c677884114a6) (w 0x1f8c04c8071105a 0x17f402e88a1062a 0x161c61580211922 0x3c402f88c71462)) (q (w 0x209a02fc0411172 0x1aa42f687570a9e 0x191a038c3150fc6 0x8cc11785eb050e) (w 0x161c02f87f700e2 0x30ac5188baf0afe 0x101402e88c71a0a 0x22e4078802111b6)))))))) (q (q (q (q (q (q (w 0x2d440f3405d8082 0x8cc1ec894f11f6 0x26dc5188baf145e 0xc544888d051366) (w 0x195c078802111b6 0x10445c8881118e 0x106078805d1bb6 0x10446589ef0fc5)) (q (w 0x17602786e48083 0x266a027c04f0689 0x11bc583405f8a72 0x1e0a038c0290986) (w 0x166c63340bd8b3a 0x37e1f68a18818f 0xebc57b87730195 0x38242628a630852))) (q (q (w 0x15144aa40cb8032 0x2ebc46f831b0e06 0x10443780f1118e 0x11fc40d85ea81cb) (w 0x26842f6894f0ebe 0x28c44f3835301ca 0x231c6828657175e 0x388c01088db062a)) (q (w 0x106078804110de 0x35f2072c53f124d 0x11a427840ef8496 0xb463c85c701e3) (w 0x4d62a2874e823b 0x1bd469588f31059 0x4e63de88cd10de 0x50e4628ce90e21)))) (q (q (q (w 0x369a0aec2a51b06 0x210405e8adb0b36 0x8c409c861902ba 0x166c6dd415d8dd6) (w 0x14ba0bdc0bd15b6 0x20416141938af6 0xd3c41681930a1e 0x21bc0ae817b1082)) (q (w 0x8c437581390c32 0x2a4c42041398f3e 0x1c744648c73119a 0x57647f861910b2) (w 0x57442082cb1025 0x8c443788ff0c32 0x1c420aec6eb0dd2 0x2324437834b15e2))) (q (q (w 0x57642c815d0462 0x14fc37f86f50961 0x57437b8891115e 0x576374871d119a) (w 0x238c2de856503f5 0x1ba4375815d17ea 0x35642e441398272 0x57623382310a1e)) (q (w 0x142c20086191bc5 0x1594234815d0b36 0x8c409c8a91075e 0x35440f8817082bb) (w 0x31e438e83fb0bde 0x64e467862282f7 0x1a9413a87970c95 0x340dd81d70326))))) (q (q (q (q (w 0x18a42008aff0306 0xdc01a8a1702f6 0x31e4118801d18fa 0x31d4233850f0252) (w 0x35520cec3450aca 0x326c4f181a70346 0x35441b58170833f 0xfec2f7803b02f6)) (q (w 0x2f40cf86291b92 0x143c63c8129033a 0x333427a834509e2 0x119c09c801d02ba) (w 0x2ca20aec6eb0e3a 0x60c0bf802d078e 0x69c624823d03ae 0x314407785fa82e3))) (q (q (w 0x1bac0b886290366 0x333401d84f318f6 0x14442cd859d0b7a 0x4e400e815d0a1a) (w 0x1c3a0aec6e908ce 0x5ee37a8171961a 0x67660e8c2d1ae1 0x1a746e282ff1a1d)) (q (w 0x27e431484a5039e 0xc0c16b8290833f 0x1fdc42c827910de 0x1540cf89ab105a) (w 0x41c01d8c7b0dd6 0x14440ce859b0b3a 0x1ba438e872b0a1a 0x67e09c815d09e6)))) (q (q (q (w 0x143c2bd817b0f79 0xf340148c2d1aba 0xebc279813902ba 0x16a45c684f1033e) (w 0xf340148c2d1aba 0x13c4279819f075e 0x13d20cfc15d0272 0x143c28686450eda)) (q (w 0x67c2de85650ad2 0x4e609c815d0dd2 0x71a0aec1ef0c95 0x1d620cfccaf12c6) (w 0x21da0ddc0670002 0x6fe4ed8757170a 0x71619a84790535 0xea0e3c61b1325))) (q (q (w 0x79e58f81cf98a2 0x1baa0f7cd1711a5 0x4ec567404f809e 0x4ee2bf8255037e) (w 0xd220f8cb9509e9 0x21c47541fb8f9e 0xd42d5408b8116 0xb1442c42258072)) (q (w 0x130c2b28b068453 0x8ee11d839084ab 0x222a12ec3d50849 0x1cac4854265949e) (w 0xa1e1a3863484eb 0x185c4f980691805 0x267a145c2310dd6 0x2164054861d1842)))))) (q (q (q (q (q (w 0x2102054c86f13ce 0x21bc33d80a912ca 0x27cc70788c50516 0x1f3c60188c90af6) (w 0x31446d582ba8153 0x243c09880ac852f 0x63415940ad91e2 0x117408c84ec8553)) (q (w 0x32f208cc73d08a6 0x54c6ee839915ca 0x2c82158c2670e5a 0x57c5b242b38742) (w 0xb0e148829505aa 0x1a0406d851b0e29 0x33cc5d98201005e 0x3b414482eb037a))) (q (q (w 0xb2e0af81791336 0x36c01781670dc1 0xb5c03380e509c6 0x1d9c3b782cb13ee) (w 0x1d3c4d087810f1e 0xc3c161803f0ea6 0x117c34c827916f2 0xd2c4ab80ed11e6)) (q (w 0x18bc02040e59336 0x2de43a987d70cba 0x3b4479845f04f2 0x1aa44cd834b12ae) (w 0xc3c5cb40e581ca 0x21ba161c8af1122 0x186429642cb81ca 0x27cc144891f0c22)))) (q (q (q (w 0x2242161c2cb0586 0x22ba161c2c31692 0xc3c45c89131b1e 0xb5601780da8597) (w 0xa5402a805d09ed 0x22bc3948b2b041a 0x9e4020862f10de 0xb2c35482c301ca)) (q (w 0x117c3268a531226 0xc3c381853316da 0x39443782311172 0x8343c3816080bb) (w 0x13740af8d7681cb 0x17446542c38a3a 0xb5e07286e08597 0xbdc6bb822f0401))) (q (q (w 0xb5a100c30f04f2 0x2db422f82790586 0x8be18787030a8a 0x27dc14a82df0375) (w 0x1da43c78005045e 0x22d43a187530e9e 0x9e428b8b970a8a 0x2db422f8b39147e)) (q (w 0xc3c02e86a90e06 0x255c16a81668587 0x59c6f742d58d32 0xb540b3c35706b2) (w 0xb56271805b0dc2 0x1dd43b4878f0376 0xb7c07b87430ea6 0x28fc13c89f7052a))))) (q (q (q (q (w 0x1c0c5b6845f1672 0x57c69d42d7861e 0x1b840bc82010092 0x3943ba87810f1e) (w 0x28fc13c87430ea6 0xc3c381845f1672 0x57c3c6404996da 0x1240768d770402)) (q (w 0x1c0c16b800502f3 0x1aa459c830f147e 0xb5414a42e18586 0x2db413c80050092) (w 0xf94161830f0e06 0x22643ea875f0ede 0x12602e82e10d52 0x1c0c59c8a3f02f1))) (q (q (w 0x5e616582d7061e 0x24243bb85ad0f8d 0xb2c0bc81bd05ba 0x2db422f8b390512) (w 0x124270830f0e06 0x1b84002816082f3 0x80428e878104f2 0x117c2a287530f1e)) (q (w 0x28fc59c870316da 0x160bc830f0d52 0x6ec0b0c2df1195 0x1d0c3a987690f1e) (w 0x151400289f7052a 0x117c02484e102f2 0x2db43818a3f1672 0x1602e830f04f2)))) (q (q (w 0x2e5c03340499192 0x1dd43b4878f02ce 0x175c2ea8741000e 0x329c17d88c5007e) (w 0x356c1028b791026 0xa244658b2b05ba 0x1244fb800500ba 0xa5438180f708be)) (w 0x2db4020862f061e 0x1740b082790dc2 0x3c30f13ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,68727060521013),(3,562995037357908004),(4,981886984288174235),(5,981891931754954907),(7,1135035760232996921),(11,123156577083445),(16,128658363621485),(17,123710025162926),(18,224855228514332),(25,222656339492894),(30,54832804994306000492479495522027520046),(32,15704498285),(36,131949784424501),(38,9335119981415266427049),(39,1121526064688619733),(40,106663500800151),(41,873787398487720084),(46,136897586749493),(47,563003285842698293),(49,414377900465627165),(52,15034171487),(53,959373384130699413),(54,77379849507372709350514848),(55,8892393616748611903657),(56,77380144799402424507302040),(61,8634085149369223168093),(62,1008916274069856328),(63,1121516718034165913),(68,252231819058208793),(69,26297014565956549695709207),(70,423386198426705945),(73,84023812842954239150112792),(75,131957100691550),(76,905329640121639065),(77,4612122919274128515136),(78,8892375605650046771353),(82,873798943896756375),(83,968380583385489559),(84,9298280541412453327029),(86,8523364146486831243416),(87,963870936712634520),(88,76170370380024652183117856),(90,77379554490085664697450649),(92,7859186762798689599624),(93,8781690619464139595927),(94,123709488029855),(99,123709488226505),(101,596757224935031098305372561561),(105,27505866598602031528951835),(110,986394981894971547),(111,8560257641233065255107),(112,544994385696579625),(113,391845606932799513),(114,4021836106215918444572),(115,51682885574723),(119,131405465510039),(120,120960574955725),(121,68725584076829),(125,105563922063512),(126,102265185853589),(127,633898146676459625116834734236),(129,1008905833139126424),(130,1044962122109862046),(133,9298154414233064259749),(135,252231819058225183),(137,270367),(138,1270064574820999191),(140,65304045202340959243213383827496206364),(142,9445746397715535069340),(144,9335137998564702724284),(147,8855301948775836131449),(148,119857237680279),(149,873803341943267476),(154,14610384307464784412716),(156,9187559536327413899464),(157,2170458015464106012764178538111001),(161,16108011582),(164,132506654990537),(167,14965760055),(171,563012082338619451),(172,75264155626141707432009881),(174,8781713157803979694253),(176,136343267483673),(177,72846082585455016682102953),(180,34638576132137),(183,819750801170038951),(184,16108044382),(186,14362075227),(187,22972025781609006702493714),(189,16107659358),(190,8560068465856640999560),(195,103915929772194),(196,8818354411384903893155),(199,8892344075503443386521),(201,8855491124150113091766),(205,1008923977697714248),(206,7932991763387843281045),(207,55312820688220437656838164),(208,131956831166551),(212,8560329687829772050568),(215,1044962118888358051),(218,819750800968704165),(223,1751959085026648110),(224,114907354505307),(225,423388948615307290),(226,77380587588807589803393184),(227,8523301086196040802440),(229,6166129849513340479509106300059656),(230,130303403532450),(231,1040444776372428958),(233,127558852731078),(243,1040444776573755550),(245,788225053687054499),(247,1135039062928752751),(248,995412629060599956),(249,1040449173949014168),(250,1058459173606678686),(251,102266125508775),(253,75264155626139508274430105),(259,6166129849513340479510205811703816),(261,508967238012370989),(264,860291443482411160),(266,77380144655277889911382176),(273,8707723493685574607012),(274,122610177982639),(275,56630956286002),(276,131953878958133),(278,131956832207062),(279,119990499692630378218324005),(280,16711950529),(285,7121298999746925748384),(287,127558852419759),(289,105565196886108),(290,127558852403371),(297,508963937866604585),(298,633898146196740694758883819672),(299,4169459615448221196329),(300,8855491124150112944253),(302,1044945627622998087),(305,139104328958134),(306,981902380738797652),(312,1035930181091246174),(314,1121523315909402817),(317,8892344074954492879025),(323,69823288326490336575815743),(325,136905305432257),(327,807167736432570919158876225558),(331,1040444776372428953),(340,2066283061725517602838),(343,1040440369533616183),(344,72846082662024456885887129),(345,4631060530),(351,869295345141883030),(352,14631485550),(354,131952670105653),(355,382836208453320729),(357,68727530283061),(358,67706930285913134701740119),(364,105565196853305),(365,508965588745117734),(374,68725315903517),(380,698225385275562317755575418908),(386,1769956439361036347),(387,53332421386299),(390,8892344074404200194208),(400,22971952030670855738851356),(405,77682376290324982141395107),(406,869297544702107805),(409,7121298995898702102685),(411,77380587593328784301367456),(415,1135024216569454745),(416,959378883769442473),(417,1135019818925662394),(442,563003285574426689),(452,737338),(455,8892344059559786389657),(463,16712081627),(466,54832804986877150998897191570270175250),(467,117110941851801),(468,232760233584327519685652611106),(472,136903560536159),(476,563011532180070424),(477,131407411994782),(480,12886425694),(485,995405482033348757),(491,50583642480708),(494,34155991790794803000041513),(496,11476992165),(497,138554371817629),(498,68725181423645),(499,77380144857966262831554733),(500,54168150451399864650200342213901492249),(501,131956831895734),(511,963883583378350277),(513,139101174407332),(515,3652869704494889885749),(518,2271887396154256138207128837144584),(523,9187564043223226974267),(529,70126220865768382243831944),(536,32342123319906909152313362),(537,68725315903565),(538,57181517504550),(541,136904701305001),(551,106115154436265),(554,810731503931039785),(560,8892389116999288594608),(563,123709353795741),(566,9445818464106941358256),(572,77380107761789741217128608),(573,508966138500866127),(580,58829375463459),(581,8855450583508270547144),(586,1040445327000658083),(588,127558852665510),(592,309514329667081500747184398380),(594,1071983718196240559),(595,1040449724778659998),(596,50033483948105),(597,508960090045980749),(612,42540164200561700643981368677119492245),(617,123153691680859),(620,58829711106098),(622,218259165700130),(637,562985691710423069),(638,391858801273667639),(639,29017724957496355705962526),(640,70126220861258183398899848),(641,8523364145387856650398),(660,18611301549295666284192799434626809881),(669,31132533399492327435911186),(675,4132561623149070090268),(693,139103322218668),(696,139103053717676),(697,76473450430195000831123629),(698,594269556538388458217621725344),(700,1040449724912951465),(702,76472491149953675489099928),(705,1040449723704877209),(721,123160269373654),(722,6308716599),(730,436900847076114463),(732,59929893904416),(738,136904701567177),(750,32439351566358),(755,69521499237614443184046118),(764,8560329699925608095927),(768,12684599404),(772,1080990367828877417),(774,131954818482281),(783,1013430326977274009),(785,105565600006254),(794,69823288358016634351583384),(802,810733705035440277),(804,8818602124757169373347),(808,4169459615448221458505),(809,105564391546937),(815,633901773564549390001686151337),(818,1013430876867526815),(821,1013428125940654233),(822,138554573168874),(823,72846562326919315621159088),(827,18112638216880695341848762481616830516),(830,9445818460808339390639),(834,481942341645885481),(839,1765463286167887918),(842,132507192090782),(844,562984042241630250),(847,9298113881829974696000),(848,309507981736482249234144673822),(849,623994323614131783702259040280),(851,64987621986560912378994857),(857,4612194982365254492201),(858,72846599242925462586622112),(868,255045571884759093871313739806),(877,67707741969657479119470678),(883,140754200354985),(898,1044962122244219075),(908,58829979639870),(909,16980582641),(911,8302025743298779947167),(915,15033131070),(924,414377900465627161),(925,216058464321554),(926,216059135492124),(927,218257487577106),(929,220457182003228),(930,224855362748446),(931,213307940339721),(932,3252489),(933,27203708975719462916685852),(935,217708402933788),(936,220457316237342),(937,222656205258780),(938,240188780772613882345525837848),(939,213860246470686),(941,217708537167902),(946,98967321780281),(949,3252503),(951,3186971),(952,3219739),(953,873798943896707223),(955,418867204697006109),(958,3318049),(962,72846488539946319787458718),(964,3219755),(965,3219787),(974,68727060734029),(978,23576414949485369715179550),(980,4464575970687882510377),(982,72846340961481333786484887),(984,8560329704325131124887),(985,1058472919313989790),(987,3252551),(989,18611159567476680676047782345984671769),(990,131953879056552),(995,29017651170518961221894172),(998,29017208394613598349262876),(999,16711999689),(1001,99517077930132),(1002,1747465382480486459),(1004,1085494517615108254),(1005,3210107306630955065382),(1006,33854018603831621241389086),(1007,1085491219281576092),(1008,954868686601961556),(1010,8523400182981572673719),(1011,756688308402659385),(1012,1053968769125048378),(1024,9298023806542851833880),(1025,113262651170966),(1026,77379554490089513994952863),(1031,8892344075503913148569),(1036,2072666),(1039,9298167936026592124982),(1040,102266796671027),(1041,7933005284634569138334),(1042,8855392020768249675860),(1044,1085494518890553545),(1045,16979337311),(1048,960675323987496034489292357664),(1049,71335294173754012357468323),(1050,4868367632043137927903439725592774),(1072,113262651236539),(1077,68727060783163),(1086,968380585264734377),(1108,8265105220907736416314),(1117,1053968771675185248),(1120,123159665131702),(1127,131957100691567),(1130,131957100691518),(1131,131956093698230),(1133,15705358435),(1135,12886425663),(1136,136355549855849),(1137,117111143178393),(1138,61662338058802992224895112),(1139,118210789040281),(1140,215509513912350),(1142,31132717844420014532444178),(1143,8855491120851175522400),(1144,127008492937417),(1145,68726725025845),(1146,7382458423),(1147,210472778704296257388619669522),(1149,1765463285496799278),(1150,2878034374362090684444),(1151,127008022913177),(1152,9445746381771072995481),(1153,132507192058014),(1154,1044962120968954014),(1155,112163139592373),(1156,123157383282747),(1158,1040449724912836771),(1159,127008023060630),(1162,16980582593),(1163,139101912703165),(1164,9445818439364976648352),(1166,6510305342),(1167,136904768757953),(1168,1040453574143271062),(1169,9335137992515241025689),(1170,120960574922947),(1171,68725651284027),(1172,9445818439365110866080),(1173,9445872482560639410336),(1174,7584014415),(1175,5839142991),(1177,995398883889938589),(1178,647230),(1179,16711753897),(1180,120960574922953),(1181,136905372737737),(1182,7584145470),(1183,139104396091548),(1184,6510207008),(1185,136905372786913),(1186,113262516822174),(1187,4612167956920139161630),(1188,6510272574),(1189,119861130461267),(1190,106115422937238),(1192,57181517660239),(1193,1035941177416278213),(1194,1531994),(1195,562984042241630234),(1196,8892199942722308874400),(1197,106115422920868),(1198,4058752127208774099017),(1203,53332152901687),(1204,116556621914203),(1205,127005875265686),(1206,8892344074403931758752),(1207,1085495069049020623),(1208,999917328669417622),(1209,8671014676764122529950),(1210,7416460405278592147604),(1211,9445818439365111021737),(1212,9445818456959310553295),(1213,8781695141206379839646),(1214,139101174407316),(1215,1013416029299327112),(1216,9445602263833278406807),(1217,2693476858882863341588),(1218,2693463348083981230100),(1219,138544572702740),(1220,9298023806544864845878),(1221,968387181864665239),(1222,1040455223679312073),(1223,1139534415682609309),(1224,1085495069048692899),(1225,8560329682332281020552),(1226,1153027619291398205),(1227,12483018817),(1228,954862637811957911),(1230,56630956449865),(1232,213310356422684),(1233,1071983718397690025),(1234,7584178238),(1235,265743167897444377),(1236,1008923978503028819),(1237,102816619552937),(1238,554655172902065240907748671536),(1239,8523364145388058042551),(1240,131948308078651),(1242,7382769751),(1244,1044962120432017571),(1245,1071983718196240547),(1246,1957982),(1247,50583374045204),(1248,1564766),(1249,7584178270),(1250,50583374045252),(1251,8892393620595224207441),(1252,4169459615997977174057),(1253,423386199232012313),(1254,119859653820513),(1256,508960090515800137),(1258,117110606307485),(1260,74962256302719313584382120),(1261,6107439135),(1262,7584145502),(1263,16712081633),(1264,423388398590812185),(1266,9445818463005818880111),(1267,7382507579),(1268,128658297061562),(1269,1071984270166532259),(1270,122060219670551),(1271,16712081601),(1272,136905372786881),(1273,16711991515),(1274,7896026206651404198024),(1275,270248416993779748),(1277,128656686538949),(1279,1080995317913739438),(1280,8633941019887496151101),(1281,106115154305177),(1282,7822234731155253559447),(1283,1049465171914481850),(1284,1004408282839204014),(1285,436899747497254937),(1286,554657590975137507224735367188),(1288,5838921759),(1289,68725987065885),(1290,463922444504735766),(1293,1040435979809480854),(1294,105565600006238),(1296,32989308706842),(1297,127006345191593),(1298,167680758104094),(1299,127558852468902),(1300,1058459725174702275),(1301,122060220784835),(1302,123156108107928),(1303,7382769755),(1304,7181492318),(1305,8302034749398321799328),(1306,495453140528062499),(1307,1008928922883293336),(1308,68726725288027),(1309,127558852468899),(1310,62129319927895),(1312,51683154124870),(1313,6107619398),(1315,4611938249146934468633),(1316,6510043167),(1317,6510010399),(1318,30790016974895),(1323,490928097672495149),(1324,132507057873052),(1325,92367097372725),(1326,77380144799411771899748512),(1327,1013423178809458849),(1328,9335137999114458538165),(1330,9445818463007429746864),(1331,9445818460807802511536),(1332,9445602263833278390425),(1333,1058472920455176358),(1334,905316444572688534),(1335,1044962122244219081),(1336,136350717059177),(1337,7859249834636969795720),(1338,8301994212603360493704),(1339,9445746381770938777753),(1340,1035950524204638402),(1341,508966138702258250),(1342,1080992565643952187),(1343,954865387798429759),(1344,122609439637699),(1345,1085498367583789254),(1346,1053954476615459010),(1347,1071983718196175011),(1348,8560329698827103183043),(1349,623996742056138889707432247420),(1350,819747501359702073),(1351,117110941851805),(1352,128106796474565),(1354,1044957722989633672),(1355,279255616248537126),(1356,123159933796447),(1357,1008923970718392411),(1358,72544109475046431921832072),(1359,128658297061558),(1360,864790095776915513),(1361,1008927826593300680),(1362,51683154124822),(1364,104465886994595),(1365,2535541383796032129875900111224856),(1366,153387106943006),(1367,53881573171253),(1368,596758434229893701691321483425),(1369,999917328602087577),(1371,2878034383708946268188),(1372,1008921229187940551),(1373,481942341645951017),(1374,109962438058089),(1375,68725584338964),(1377,118210252169369),(1378,8302003213204337139848),(1379,139103322153108),(1380,8560329704875088339145),(1382,14499483147946537852953),(1384,1085496718383702182),(1385,3357690259822614855699),(1386,1139534415615500477),(1387,8781713157804114108586),(1388,58829979541554),(1389,122060220588185),(1391,72846082666534654589804701),(1392,6912958543),(1393,6308765755),(1394,15906611389),(1395,968326150646857783),(1396,213860716535842),(1397,13624737989),(1398,8892344059559652171936),(1399,51682885673030),(1401,797199263834374224),(1402,544967994061987881),(1403,873797844385079445),(1404,62129588101175),(1405,1085496718383702214),(1406,3837283095438514528281),(1407,102816485318825),(1408,31434764786843090300485657),(1409,9445737374571684036767),(1410,1787985683558973458),(1411,77379554481075716596400280),(1412,51682885672982),(1413,1080992566315180096),(1414,16108044399),(1415,1080990367292538974),(1416,6510313551),(1417,1040449724912951449),(1418,18444782921879008325203193786251018258),(1420,1040453574143320214),(1421,77379554481075716596367509),(1422,120960574906568),(1423,113262651236535),(1425,12483149879),(1426,954852741670437013),(1427,8892344063958369992840),(1428,968380584794800279),(1429,4132561623149539852316),(1430,216059739791394),(1431,1080992568462663776),(1432,67707705076185278780219528),(1433,8892402623947866644649),(1434,4095645589514247020552),(1435,1085498367583903945),(1436,68727060471853),(1437,563003285439995957),(1438,139101912670389),(1439,6912925775),(1440,68727060521005),(1441,90069069184355891866329122),(1442,117110606307481),(1443,725132872629575765),(1445,72846562344937564031951017),(1446,68725651234845),(1448,68725986779165),(1449,959378882359926933),(1450,68726657818669),(1451,16712081639),(1452,103366241116328),(1454,77380144848956864553558189),(1455,4058752127208505663558),(1457,1085496718316462281),(1458,2804103279580172009500),(1459,7583703087),(1460,23576414872910430543773720),(1461,995395033988538504),(1462,68726724976693),(1463,7583785007),(1465,4612122919274463846428),(1466,47834460561437),(1467,215509514051643),(1468,562984042241605677),(1469,47834460725325),(1470,50583642480660),(1471,72846488539946320928448670),(1472,30790016974879),(1473,8265006138413305036892),(1474,213862461562910),(1475,1139543211641413805),(1476,136905372541121),(1477,3542180233401858375710),(1478,16711999657),(1479,7121298999746791547040),(1480,47834259382345),(1481,6107619390),(1483,68725584339004),(1484,6815166956831374614784073030508569),(1485,6912696367),(1486,1044962121572991129),(1487,968380035307593881),(1488,1080969476504428716),(1489,75264487748620720365183112),(1490,53332421566486),(1494,6107619350),(1495,7181492286),(1496,1085498367583641769),(1498,62129588363351),(1499,117658147291287),(1500,118210252169375),(1501,1040437629345521833),(1502,53332488675408),(1503,1139515721300426910),(1504,1139516820744839325),(1505,15033163867),(1506,7382720599),(1507,130305551278274),(1509,12483739758),(1510,215508440195105),(1511,37782510959185164251922488),(1512,76473450484245342916714665),(1513,1058473471284469929),(1514,72846303896837706816471203),(1515,9445818456959444811977),(1516,53882177364018),(1517,8892371098751414689994),(1518,130306893586637),(1519,113812339941562),(1520,127006345191587),(1521,130305819582628),(1522,112162871140533),(1523,112162736873636),(1524,954870333856481429),(1525,1035928530884771990),(1526,70730646787499310638235706),(1527,77380144857966264442167465),(1528,963870383198134326),(1529,968380583385440407),(1530,120960574726297),(1531,62129588150331),(1532,16106971230),(1533,68726725025851),(1534,7583752239),(1536,77380107761789741485588640),(1537,16108011614),(1539,1564782),(1540,1958079),(1541,423386199232077855),(1542,5839142943),(1543,837759151493054619),(1544,562999985562935352),(1546,68726725288013),(1547,770095),(1548,94569275646117),(1549,68726725288021),(1551,116561924366499),(1553,1135030266031145149),(1554,104465886945443),(1555,1008922877649961085),(1556,117110136406169),(1557,6913007695),(1559,118209782268057),(1560,62129588412503),(1562,12617949205),(1563,32439351566374),(1565,1044948926493917320),(1566,131405465313438),(1567,14499523686938978713618),(1568,58830785093723),(1569,986405428530610329),(1570,8560244123836442230920),(1571,8302034753246813757593),(1573,122060220391577),(1574,990909029500231852),(1575,9298240000219713241181),(1576,127006345191599),(1577,277330609097704149235897352222),(1578,7896071256939113971798),(1579,1004412131129745566),(1580,1071984270166646959),(1581,963872587053187123),(1582,9335115474518916210876),(1583,873787398823288983),(1584,72846562344937562891100349),(1586,105565599539308),(1587,122060220784841),(1588,122609372487854),(1589,16040845503),(1590,68726725238869),(1591,864779649745617045),(1592,963877533245440151),(1593,105564391481393),(1596,123709890928812),(1597,819742003801809045),(1598,8191322742713088147605),(1599,92365486776373),(1600,9298212978621948969053),(1601,53881573171255),(1603,66524144902175),(1606,53881908928562),(1607,32946032777861764011687964),(1608,126455112474729),(1609,4132548110150694977566),(1610,7896071247043240837177),(1611,7584047183),(1612,103366241099939),(1613,103366241132713),(1614,8486511185788524126304),(1615,1135026961187070039),(1616,8302003217603054985369),(1617,127005875314838),(1619,1085496718316200105),(1620,123709353722004),(1621,1080961229026295973),(1622,8781695141206379913374),(1624,72543851211623300177567893),(1625,8781650092016235233475),(1626,69823657405488098287272086),(1627,9335115474518916210869),(1628,633898146676441610717519790248),(1629,8892344075504718577857),(1630,9445818463005819003055),(1631,69823399142077063520346248),(1632,127558852468905),(1633,132506654793897),(1634,633897843965294802699697062045),(1635,1071983719337189542),(1636,5839167567),(1637,2398342472750139326484),(1639,128658296979515),(1640,860287595661549730),(1641,7527140876318724554900),(1642,1139527815861182617),(1643,8892344068356080902325),(1644,9445818456959444656288),(1645,12482699315),(1646,918840439003775129),(1647,8301940162808614428822),(1648,8560212598639050645640),(1649,8892371081156141301896),(1650,9445818439364641153184),(1651,1153045213423902880),(1652,16107036775),(1653,32946106618881253572853788),(1654,32946217245302501107204124),(1655,12215287859),(1656,842268249215500451),(1658,15705358430),(1659,123159530414173),(1660,72846488535439421625344175),(1662,15034138719),(1663,1080987070233444447),(1664,1035951073959657567),(1665,1135030265761988703),(1666,15705358447),(1668,1053968771004825704),(1669,1826878),(1670,15705358527),(1672,878301993499820183),(1673,72846562344933714600403120),(1674,7895963121615360155688),(1676,112163139526820),(1677,8265105231898758324310),(1678,1085480772847411358),(1679,873797844787806359),(1680,1080990369440251966),(1681,123157786034344),(1682,15704318014),(1683,131957100298299),(1684,131957100331190),(1685,138554573144173),(1686,130304745840813),(1687,12483723315),(1688,1135044011402985664),(1689,16711688288),(1690,58830785093719),(1691,105565196886077),(1692,50033618018359),(1694,105565599539292),(1695,77378779596215884910428319),(1696,131957099831356),(1697,9445818460807668277424),(1698,9335137999663073337517),(1699,14362198113),(1701,981874339568910491),(1702,1008923977161588846),(1703,1008923976758190138),(1704,959373385405841557),(1705,990909029030469794),(1706,8191322743263917785246),(1707,1121522765952409786),(1709,100067638714425),(1711,3837251568591855493145),(1712,1080992566315761758),(1713,12214583355),(1714,12483739742),(1715,100065759666233),(1716,9298239996921313181782),(1717,14832083052),(1719,113812272791734),(1721,15034138686),(1722,9445818463006825767088),(1724,1053968770869657662),(1725,127008492937411),(1727,123159530414140),(1729,105565600006207),(1730,12886392926),(1731,1008908583326974046),(1732,8265105217603093667903),(1733,8892344074403931758751),(1734,15906545869),(1737,50033618067515),(1738,1080992568396169398),(1739,1826926),(1740,1053947878404079679),(1741,596759038692803501859083255964),(1743,1053968769528315998),(1745,1297089473536073756),(1746,4612194985665601798192),(1748,900825491073204287),(1750,1067470222628659369),(1751,9298167937128117018710),(1752,2804229396314603225116),(1753,1040444776573755561),(1754,77380144848956864553525421),(1755,495455339820146730),(1756,8892389100502520152220),(1758,127558852665547),(1759,9445746396615688069273),(1760,123159665344582),(1761,1139547610426122409),(1763,68010268698594050414518432),(1764,127008492937423),(1765,127558852796623),(1767,8892371081156141301924),(1770,7121298999746992791705),(1771,100063678767145),(1772,136355549610089),(1773,109959283810407),(1774,8892344059559652229273),(1775,1135039063197196380),(1776,126457259958377),(1778,1040442578087477443),(1780,105565331071033),(1781,7822257225510265978945),(1782,136355549347945),(1784,9445602264932790034585),(1785,7084306412612870471737),(1787,1794106),(1788,7084306391171655893096),(1789,1071984270166769703),(1790,130305819451548),(1791,1153052911347556512),(1792,8560329694428586860680),(1793,860289795624386711),(1794,1135030266031145053),(1795,12483018807),(1796,8560113508450185797768),(1797,16711950460),(1798,409875400349900825),(1799,14631485535),(1801,2072634),(1802,1053968771003957334),(1803,1071984270166909123),(1804,1153027620096704575),(1805,81922005622869),(1806,6510313503),(1807,7382507567),(1808,7583834159),(1809,6912745519),(1810,213862192758814),(1811,414377900465430553),(1813,8523409190180961378457),(1814,999917327796854946),(1815,77380144857966264375173321),(1816,1085479673335783580),(1817,8892344065607301841077),(1820,117110136316029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec1ac851d01b5 0x1dbc3a1820516f2 0x117c13c87630ed2 0x59e187870316da) (w 0x10c0b3816100cd 0x27dc02e800709c6 0xc3c14a870301ee 0x1cb4480400784f2)) (q (w 0x5a431b86988087 0x1765b682790dc2 0x1b5c5338ae50d69 0x1f1a033c4bd14ca) (w 0x19c6ee40f78a3a 0x8bc09a406782a6 0x834187870308be 0x3da09ac00716da))) (q (q (w 0x1ddc595805d09c6 0x5a416e89570522 0x1c0c22f800504f2 0x1c5b6820d061e) (w 0x138c09a87c680bb 0x1b8410685ad0522 0x1c0c5b6845f01ca 0x1ddc13c8007061e)) (q (w 0xb7c5238b2a81ef 0x1c106800504f2 0x2db4187870308be 0x10431782cb0fee) (w 0x2ba43e3400596da 0x1a644ab815f0a3a 0x1b844098929068e 0x1cb40a9805d01ca)))) (q (q (q (w 0x12400282790b5a 0x1c0c22f820d1342 0x3960038b6d061e 0xc3c381845f16c9) (w 0x5860038b6d041a 0xbd417d835901b5 0x4d40b0800102be 0x39400b81bd01b7)) (q (w 0x83413c87430eea 0xc3c381845f000e 0x10c45c40e596da 0xbdc409834704de) (w 0x3942a780ed00ba 0xc3c13c87030092 0x36a002c2cb000a 0x83413c87430eea))) (q (q (w 0xc3c381845f000e 0x237c17b400796da 0xbac0de800701da 0xc3c002870304f2) (w 0x5c02e80f6800f 0x1c0c1448c7f1542 0x1c165830f000a 0xb463c8938800b)) (q (w 0x5e5b3825a800f 0x25ea024c0ab0775 0xf14278405d8cfa 0x396030898481b7) (w 0x32a2076c33712d9 0x3de03b8c290306 0x11cc09ac9e50e21 0x197c334891682bf))))) (q (q (q (q (w 0x9a46f8416180de 0x27d4098812f016a 0x2d600c815319be 0x61a0b3c5650619) (w 0xe340ef81e1034a 0x5e664f88aa82d3 0x21444318b9710a9 0x148c1788712830f)) (q (w 0x16342c588e88377 0x3d439e83210376 0x134427384e908ba 0x134408c41bb841e) (w 0xf940dd41198ee2 0x14fc47481190636 0x16346368b97041e 0x166c56d41198b16))) (q (q (w 0x186c1fa8b9c8377 0x280c4818cac83c3 0x81658185ce8403 0x25b2106c0991025) (w 0x3b40e2422f82a6 0x3b60a980990e4a 0x131440782b10045 0x35bc09985aa838b)) (q (w 0x25b44078395038a 0x832134c1530e5a 0xcc4654420d9bae 0x1722148c077168a) (w 0x13a214ac4bf0ab2 0x1cf2161c4d10a6a 0x2dd464742cb8d66 0xac44b642d58866)))) (q (q (q (w 0x72216bc153098a 0x93c584860b055a 0x214c403885110be 0x7261a386f70722) (w 0x1c4c0e4832310b1 0x210410680990b4a 0x27d4008857b0c3e 0x166401d82d702a6)) (q (w 0x2bcc1c840118b2e 0x4520e4c3470e1a 0x45617a82fd01d6 0xb40b281fd1686) (w 0x1cc3ba878f0dc2 0x3243a8803309fa 0x23d404089351716 0x17745268355186e))) (q (q (w 0xb2a0b2c51704fa 0x23a43e284af05da 0x3324219860b0e8a 0x201c428885f17fa) (w 0x5960b2886310a6 0x5945088c5b1701 0x83404c84050dee 0x63c30f85ad1082)) (q (w 0x54c00882950dde 0x17745d688548023 0x1d5c3ea88b282cb 0x1694526858902f2) (w 0x218a0bcca1104fa 0x33240bc8855157e 0x29fc5c9888c82f3 0x204064805502f2)))))) (q (q (q (q (q (w 0x3220b2cd6902ca 0x2eb404088cd1c36 0x22840bcc891115e 0x241c5a2801102a6) (w 0x224c5188894831f 0x15437a8e15137e 0xec24d8e2f053a 0x14cc191839506ca)) (q (w 0x15ec6df84730aca 0x63c25f81530b9e 0xe6214ac2d701da 0xab634a86bd0266) (w 0xb2e45589bf1135 0xb5e2bd89bd18c1 0xa7c02a87030595 0xb5c156864b07c2))) (q (q (w 0xa5413483010df2 0x54c2e780110132 0x119423985650a66 0x3b40c784bf1b7e) (w 0x3004191816484d3 0x2646df856504d2 0x440a98841041a 0x3b40c784bf0056)) (q (w 0x3ac08c81c284d3 0x22744538c8f17fa 0x2232075c70305aa 0x1bfc07582650cee) (w 0x22aa075c94b0e06 0xbac1b980eb02f2 0xa24299856502ca 0x440a98841041a)))) (q (q (q (w 0x1cb4076818f0896 0x27041c840eb84d2 0x9cc14881650646 0x3ac623857b044a) (w 0xac25f82690e5a 0x54c00880ed031e 0x46420820d0132 0x1dc66e83c909e9)) (q (w 0xc04191818681d7 0x169438983470726 0xf208cc6e30e5e 0x19e43a284ab0f7e) (w 0x214c428835d0cfe 0x305c6c3885f10aa 0x2a642d287130e1e 0x2a6408c86f1007b))) (q (q (w 0x148c4e188b08233 0x34470286a30dea 0xd8c11c82ff0de2 0xf408c832304e6) (w 0x26405980eb1296 0x3460088a991082 0xf408c821712b5 0x21040688331168a)) (q (w 0x284c3aa403d8022 0xee445640d1982e 0x2da2075c0d1111e 0x24bc16180b101d2) (w 0x22ac44d88c30386 0x305c1ae80eb116e 0x252c54c8e050e26 0x21445a388568163))))) (q (q (q (q (w 0xd1c378892b10aa 0x2c439185a50e26 0x1aa454c80b306e6 0x44420803d074e) (w 0x342058c6ef007b 0x223c44d8a110b02 0x2dec1df40eb9116 0x32345de89c50746)) (q (w 0x2e0458887570f56 0x11741df4119949a 0xaa20b2c4e70566 0x59426a8b2d012a) (w 0x46440688ab1836 0x1d6c47487ab0ed6 0x29345c08b110eae 0x1bfc1768cea812b))) (q (q (w 0x230c66484330e06 0x2e045268095113e 0x246048828e812b 0x9fc4748c3f1b81) (w 0x9f46fb41198502 0x2561b980eb012a 0x2e143b180650231 0x2cc14487110d12)) (q (w 0x19461f40eb8502 0x1d5c47485070ec6 0x154c075835b0556 0x1b7c50880b30512) (w 0x1412032c28104fe 0x1b7c2c089490556 0x223c03288c281d7 0x36bc36f892f01d6)))) (q (q (q (w 0x24439f40659902 0x174c3a2875b0f72 0x323466484cf0bb6 0x20c2048ca4d1422) (w 0x15343438b8516d2 0x30c42c089b50a9e 0x1364048888f1136 0x32045088065149a)) (q (w 0x2c437980951b5e 0x2640598373080a 0xf40088841041a 0x310c1988b448023) (w 0x189a008c03d0022 0x15d201ec49b0bf6 0x2c8a032c0391ade 0x169c28683f5119e))) (q (q (w 0x32ac09983908123 0x19404880351896 0x210437886ed0536 0xd604c8011066a) (w 0x51c00885a70a1d 0x19601a897d017e 0x25c40da803d1529 0x2fc032803907e2)) (q (w 0x1b8c4be829b0186 0xd419a80110132 0x143c1f885a6806b 0x51c06180bf0842) (w 0x2efc0998c4a8073 0x11bc01c892b197a 0x337433484c10e16 0xd43918573053a))))))) (q (q (q (q (q (q (w 0x1bbc19a8011074e 0x144c05f829c806b 0xf605f85108073 0x288417e82031685) (w 0x11c022878f0dc2 0x2e042438b150066 0x16941aa85dd149a 0x2c52022c27d11ea)) (q (w 0x2e0424380018002 0x23d42d28355008a 0x2cc023c85904fa 0x4427c8841041a) (w 0x2bdc5f980c880cb 0x2cc37b80468123 0x4427c8841041a 0x1cbc70c8712812b))) (q (q (w 0x1b2c1c840b18dc6 0x2c605889c1072a 0xd4008850d0af6 0x88c361872e8187) (w 0x9840c083910736 0x284039803b005a 0x106404880cd019e 0x1b8c06183ed07e2)) (q (w 0x932061c0350022 0xec19581ed0372 0x184c27c83f1008e 0x4a428840eb8d76) (w 0xf4151411985fe 0x169408c8bec807b 0x124c01e82130c96 0x3ac01c857b0b4e)))) (q (q (q (w 0x2cc361838b0d76 0x51c0a688410132 0x83400885fd012a 0x35d2075c26d0c26) (w 0xfc401c803d043e 0xec1b180468233 0x9b407583930232 0x13e4420820d0166)) (q (w 0xe2075c1470022 0x85c1c9403993b2 0x1c4c1f88347007a 0x1cbc01c857b0b4e) (w 0x4404c86e301d6 0xb40a38095006a 0x61201cc0c3029a 0x38c4397403d983e))) (q (q (w 0x3241ca839100e6 0x169c28581470266 0xe44133872e8187 0x28401d8363072a) (w 0x13e405980470a1e 0x60415140eb8dc6 0xb428780bf17e6 0xfc406180eb029a)) (q (w 0x210410686e307da 0x30e0088095006a 0x3ae061850d0021 0x169c54a80c10539) (w 0x4404a80390142 0x30c008851101d6 0x30e6ef8a8a8073 0x11c01d836305fd))))) (q (q (q (q (w 0x312c286812907e2 0x210410680b30a1e 0xa404a801109f2 0x322075c16d0072) (w 0x311208cc1470142 0x144405f80c10162 0x4b417f40b18af6 0xfc402385a706ca)) (q (w 0x5b4075829d0162 0x210410680b3001a 0xe9c01a809509f2 0xac04c81850022) (w 0x254611829b0072 0x25b201ac3a7006a 0x25a01cc153038a 0x2562bd80478dea))) (q (q (w 0x50c64881c91191 0x254623849f008e 0x19419181530132 0x11e01a80110072) (w 0x14cc37a86e30185 0x3b404c8065008e 0xe600880350072 0x17ec5438cd10475)) (q (w 0xd40a9870f0cea 0xe400883f50132 0x23c42bd859b0076 0x4401a80391c56) (w 0xfd41578186808f 0x11c1808323131a 0x3b41d38841041a 0x4600880350072)))) (q (q (q (w 0xf3201ac621083d 0x31e4626403980e2 0xe601c84f0808f 0x2b5a032c4d71c19) (w 0x1bfa038c64b08ca 0x160443440218042 0xb3444f409590da 0x195c32a89a08163)) (q (w 0x30602086fe817f 0x256a061c0f90f8d 0x2d9c6d240eb82fe 0x114439e40ed8cf6) (w 0x1c0437f80f90406 0x23a433d8a7b1b6e 0x17fc076893d023e 0x11ec38740ed9386))) (q (q (w 0x3b62ff80ed0cf6 0x25bc4818c590075 0x4b618388068253 0x5962878cb10c89) (w 0x315a0b6cb2917d5 0xaf415d85110266 0x125c63e41798a1e 0x63e57385a4830f)) (q (w 0x6d62bd85311531 0x1ec2090ca610241 0x23c448786130d2e 0x245c62e41b9966e) (w 0x72633f88e8838b 0x10a2065c6210195 0x77a0f6c3c9096a 0x2e20eec1dd042e)))))) (q (q (q (q (q (w 0xf140ee81a30ee6 0x640f6802d1876 0x77e04f8a6c8173 0xf24214846b09e1) (w 0xec0d381dd005a 0x109a0d3c0190172 0x2cc20f6c3f30976 0x412101c01916d6)) (q (w 0x41647883f50b42 0x28a2106c07512e9 0x28bc45c421387ee 0x16e02d88f6843f) (w 0xb448381090539 0x5ae0b581b68213 0x25120b7c24102dd 0x88e24b82bd0266))) (q (q (w 0x89621f8cb31069 0x140a11cc2751745 0x85c1c8423b935e 0xf1c68c8907005a) (w 0x2f8401d8b291502 0x8ec2868a8f18a2 0x1a6c4ff42418156 0x9041b380bb163e)) (q (w 0x2ac081823b0a1a 0x6c11c813902f2 0x276c60b88e882f3 0x8ee37888cc8473) (w 0x90658d84690991 0x358a126c313156d 0x1bd4020426199fa 0x9a637a8d2284cb)))) (q (q (q (w 0x27cc457857f1805 0x9d637a80c084e7 0x1f3c45c8b8904e5 0x1f3c4f989cc84ff) (w 0x235a13fc27f1172 0xa0637b89f316ae 0x83c44084a11081 0x9fc2a487030dfe)) (q (w 0x9fe45c8281115e 0xfe01f80e901b1 0x15fc2a489d11191 0x36645c89f3115e) (w 0x36444189dd110d 0x10ec4f988af0afe 0x36613f88b9126e 0x22e42a482690181))) (q (q (w 0xa1c38840d981b2 0x1bcc586827f09c2 0x10ec45c857f115e 0x3a613f88ff01b2) (w 0x23fc07489c10c69 0x9fc06c84e10876 0x228206cc8b904e6 0x36411640e98342)) (q (w 0xd1c50282ba8343 0x1272116c71303e6 0x168c21f83f90382 0x6c43798773115e) (w 0x2c3415d82b9052e 0x1c4c38783470cea 0x9fc67e88b9045a 0x10ec06c84e10342))))) (q (q (q (q (w 0x2c7a0d0c27f0342 0xae430c81ab0932 0x1bec0d586e70e6a 0x8b65e288a08383) (w 0x6840e086f50f79 0x2c34116426984fe 0x1bdc4578269045b 0x3640d081c10f7a)) (q (w 0x1bd442c41a184fe 0x3640d080e88383 0x12043d240d99172 0x305c2908523022e) (w 0xa942a487130e1e 0x22e42bf84d104fe 0x314c2eb873a81d3 0x23a43708639075a))) (q (q (w 0x148c24080d705e6 0x1c3c60b8a490a42 0x13442bf80e90e26 0x36435488b90a92) (w 0x3a41cf88ae81d3 0xe7c06c40e981b2 0x21642a4827481b3 0x364457857f15c6)) (q (w 0x145206cc8b901d2 0x37e446440e98176 0x17141188258822f 0x24ec49b80d90dea) (w 0x16240bd41a181b2 0x1bdc457817b9142 0x68606c81a11276 0x20b40d089370451)))) (q (q (q (w 0x24ec37d84e10152 0x1bcc45740a981b2 0x12f42cd880e8343 0x277c06c42598076) (w 0x30437a8d3c84d3 0x183408b42738a7e 0x2e343798b0d0082 0x2a413988af13e6)) (q (w 0x8c406c40a984d2 0x38c42040a98152 0x2a444840d98fee 0x9a67078ae2822f) (w 0x9ce61b818d0089 0x59c5c38b5309e5 0x29da13fc1530ace 0x35142b5428184de))) (q (q (w 0xa3e262896d050f 0x130c25e8b1f1c65 0x10b429e85208523 0x1c145948510852b) (w 0xa7e1fa86131372 0x2392151c2e71601 0x24640928151128a 0x130c3968163120e)) (q (w 0x2edc17f42a9897a 0xde4088837e8557 0xd34087837a8223 0xab61078546821f) (w 0x37ca001c0031b61 0x1dc401f42b38fce 0x1c0c5b98cec807f 0xb0e50985b10dfe)))))))) (q (q (q (q (q (q (q (w 0x24645f781251205 0x342165c26f0726 0x2c443d240d19c3a 0x1a4436942cd9c3a) (w 0xb5e0148cc485ab 0x7e216ec367072d 0x23f2170c2ff048a 0x23ca178c92f0866)) (q (w 0x3d419042f38082 0xbde1378ddc81eb 0x77a17dc2330bd1 0x51e10681a7028e) (w 0x69e04c820317e9 0x77e5b787570fa9 0x2d12101c01f1589 0xc2e0a98167120e))) (q (q (w 0xe4c58f8bdd1ae9 0x13ca187c34104de 0x24946a943158532 0xc3c1c18c25062f) (w 0xa44396830d0b8e 0x200a187c3410aca 0x2c7c1c881030246 0x13cc2ce8c7a8247)) (q (w 0x1d2a18dc8f1121e 0x190c2ec845108fe 0x2b7c49f431f8c82 0xc9639682870e16) (w 0x2ebc518811f0f49 0x1a142e989511576 0x9dc52643278c0e 0x22404288ec84ef)))) (q (q (q (w 0x29740e2432b8bba 0x31ac2e643458e5a 0x245c2b68151072e 0x1ae43968669127e) (w 0xd1c4d243498d6e 0x36e06d8d52869b 0xf7c3ab87470819 0x257436485e886b7)) (q (w 0xd7633d892d07be 0x1c021b1c0811435 0xa721b2c6570622 0x29ac6d9436b8646) (w 0x4022437d8356 0x2bda000c93504fa 0x1160d887d31242 0x1dc439e81ff05f1))) (q (q (w 0x7fe1a58bcd06ee 0x202217cc5b91829 0x45c466412d825a 0x22821bfc6f106ef) (w 0x24dc09c8385947a 0xe2e4ef88c9118a 0xe2c40982651391 0x1bac67488c90bfa)) (q (w 0x22bc43788c513be 0x5ea132c37f0462 0x9944a187cf0272 0x5c20bdc8af06fe) (w 0x22bc37a88b90afe 0x33d20b8cb5702f6 0x22bc37a88b90afe 0x1bdc11d817b02e2))))) (q (q (q (q (w 0x126c24785c882e3 0x8ee5c988a082f7 0x1fda132c9e1113d 0x1c6c1bb437f93c2) (w 0x1b6036847886ef 0x23121c5c1710f79 0x21bc0b888591362 0x19b4027438d8f9e)) (q (w 0x9a470586fb0de6 0xe3409c817110b2 0x382a027c9df10de 0x348a027c04f022e) (w 0x1a4571411782e2 0x216469286f310de 0x9a646f804f02e2 0x7ea1c6c04f1171))) (q (q (w 0x34c20acc159171a 0x1c5a027cb57009e 0x2164437834b0afe 0x1bbc457838d02e2) (w 0x28bc45741fb809e 0x1c6c3768b0c871b 0x2872027c04f03f6 0x1446641fb8afe)) (q (w 0x9a402788c4872f 0x9a6699804f82e2 0x22040278b890515 0x2b6c24b88028517) (w 0x2fe21cfc0a311ce 0x27bc45782690afe 0x1441743a1809e 0x216448a88cd0742)))) (q (q (q (w 0x355a1d0c04f02e2 0x25c1d081710af6 0xe8c37983a08747 0x381a1d0c04f13de) (w 0x24221d1ccfd02e2 0x4e40b88859171a 0x101402783a113e2 0x105c1c541398516)) (q (w 0xe2e1d0817110b2 0x10ec48f83a31081 0xe84027838b0c32 0xdde1bb81398272) (w 0x233405481711049 0xe845c683770272 0xe846e181168717 0x209208bc04f0716))) (q (q (w 0x13c39583a10dce 0x382c09c80a906ee 0x233208bc171022e 0x13c44880a9122a) (w 0x4e64f7804e8153 0x5c43758a0700d1 0x2fe42bd804f0462 0x13a034c5df0272)) (q (w 0x1bcc69343778762 0x1fc5038b8d02f2 0xddc375857f115e 0x5c442c857b04d2) (w 0x4e4054804f022e 0xdde58e864a80ff 0x5645c681791ac5 0x1fc09c817110b2)))))) (q (q (q (q (q (w 0x231402781170152 0x1a4462417980d2 0x5c403f8d6480d3 0x1bcc5868d4680ff) (w 0x8c445c81790272 0x2c341c6838b809e 0xb02134c2690272 0x200a160c1790716)) (q (w 0x2eb41ea8081044a 0x168c45781391486 0x8c43e98d510716 0x7cc02782690876) (w 0xa2c20282c10cea 0x5c4034815902f2 0x5e445081170152 0x1cc4120404f80fe))) (q (q (w 0x2f940854069809e 0x11bc5a28c2919aa 0x13c465407f91c6 0x22e451c88cc8153) (w 0x1fe03f8bf4822f 0x4e66a881f11aa5 0x23820acc0ab12d5 0x13c3154171809e)) (q (w 0x7c6027862682f3 0x1892112c04f0c59 0x13c3994231809e 0xa2e027872e84d3) (w 0x29c2160c04f0e61 0x13c6ec438b809e 0x13e0278dec871b 0xe8646e89dd11a5)))) (q (q (q (w 0x288a1d1c5ff0bc9 0x6ac0e381dd1742 0x1a2c3468aac838f 0x18141ef8b5f0126) (w 0x77629888ae8127 0x71e00c861b038d 0x8421d5c0811549 0x356c0544211824a)) (q (w 0xec62028de0875b 0x5821dfc56f1271 0x1a5c71741618e4a 0xf4630d8cc0879f) (w 0xf720f6c61303d9 0x1c9419b43d98c06 0xf6e3078afc866f 0xa8a1eec2e71305))) (q (q (w 0x134414a42a38c1e 0x49e09380a8852b 0x1332204c2211a59 0xa412a440b8916) (w 0x806309820084ab 0x2b22033c72d00cd 0xc441264105820a 0x9061e58240849b)) (q (w 0x377a13bc2c904ed 0x11ac0af43cb8df6 0x4ee128813a82bf 0x22ba128c6a902e1) (w 0x167c457440d8872 0x105e2ab88ae8823 0x22ba20cc559115d 0x1574457441d8ab6))))) (q (q (q (q (w 0x10ae2ca88ae884f 0x22ba216c597115d 0x168445744398b32 0x10fe2b088ae8877) (w 0x22ba221c563115d 0x10f445744478abe 0x37606e88ae887b 0x1102224c5170891)) (q (w 0x145c22244418a2e 0x2e28b800a888b 0x22226c5171a95 0x145c2bb40098a2e) (w 0x114e28b85a688a3 0x16aa231c5170df1 0x166c6e444798a2e 0x3b632780ec88f7))) (q (q (w 0xb2a04dc5810135 0x5c12f42cb8c2a 0x97e0118ada802f 0x91e61782471585) (w 0x11f60118c670075 0x116635784590d61 0x2b6a23fc613144d 0x88e05188e70446)) (q (w 0xbf418280d511d1 0x282402240d585ea 0x2b0c1238c2f0146 0x10ec208803a808b) (w 0x10ee2bf82c2860b 0x2a12240c2551679 0x130c40743b38766 0x10b42e6448b920e)))) (q (q (q (w 0x2c028448f897a 0x99c12486d48017 0x9260a5890280a3 0x124620c84270059) (w 0x124e015802708a1 0x6cc66382470071 0x6e405e803b1206 0xec48184a48367)) (q (w 0x239c24086448933 0x2b1c08387210a22 0x131420a8db48903 0x41c2408953000e) (w 0x1c843858ac709e2 0x31444c582ba820f 0x14cc5be841c882b 0x11ac24684ca883b))) (q (q (w 0xfd4478801b0842 0xd12240c4f111c6 0x130c6b78cbd18d2 0xce4194893f15aa) (w 0x342194c72d122e 0x5a1a2c57f0a72 0x1ac41058b67144a 0x5e2c385850e1a)) (q (w 0x29a2105c6590e79 0x21841c9449d8672 0x24fc391849c893f 0x271c2d8449d84de) (w 0x284447444a18e1e 0x68402044ab9992 0x12c60118ab2895f 0xb405a8169171d))))))) (q (q (q (q (q (q (w 0x27d4098812f1466 0x4c634081c8816b 0x96c01780310b25 0x14ea017c7930f96) (w 0x28d42f285e30332 0x337a0b4ca35160a 0x186c00c8153016a 0x32f205ac20d03c2)) (q (w 0x35bc1b8870b1546 0xe3a0ccc7230706 0x167428741c98652 0x2d2c033890301de) (w 0x78630a826f071e 0x35420f2c1e505f9 0x188400e425b9932 0xe6a0ecc1d703b2))) (q (q (w 0x241c13686631562 0x366a194c4190922 0x25521c1c151070e 0x113619182ff089a) (w 0x206225ac3c51bc9 0xdc0c344c9923a 0x132e08f8c0a830f 0x75c097823d06dd)) (q (w 0x75e0d18c25057a 0xaca11ec1a3015d 0xa6c03c802d0306 0x2a459e8b45053a) (w 0x21bc17287f686df 0x201c2c08ae2899b 0x13561718811101a 0x13341b7856f17e9)))) (q (q (q (w 0x33041d8436f8152 0x5fc0eb43b18bfa 0x136e18b802c83af 0x1bc440c81fb1171) (w 0x19946ca8c7c83f7 0x15f41d783cd08d2 0x2b1c09084f10de2 0x227a26fcbf503f6)) (q (w 0x2692271c91d1726 0x20f4453834f869e 0x16246b044ed914a 0x2064437812109da) (w 0x217a26fc4df03f6 0x2e4c5718d99176a 0x2fdc42944ed8b12 0x13b627688a5114e))) (q (q (w 0x21cc4348bb510e9 0x1bc409084ed89da 0x4fc1ee44f79032 0xd2c42b88070fda) (w 0x13dc46f84e289fb 0x102a281c8190de2 0x2c2c387450588d2 0x15ec283c85915c6)) (q (w 0x13c40aa85050b92 0x4845638079017a 0x140c37884df168a 0x215c59789e682ab) (w 0x142446f84c88a13 0x2c2c517886c8a13 0x27b429445098a12 0x1a245d88811141a))))) (q (q (q (q (w 0x215c4f386751176 0x1f42c588bd0fea 0x276c354857b0afe 0x36a451184fc80fb) (w 0x1f46cf8713068e 0x220a03ecb45186a 0x2af46ed8cc10762 0x1f443743b18bfa)) (q (w 0x15fc6cf407d8762 0x2a403e85088763 0x55428188190de2 0xa6a03ec6ed09be) (w 0x237c48e41558302 0x159c37884df9172 0x132203ec07d087e 0x13dc37880b11b06))) (q (q (w 0x132627688188163 0x11162248e010889 0x6c40da89bd0be9 0x111425a8d510012) (w 0x184c0a48cc10036 0x362404a400980f2 0x240dacd9f09c6 0x2c403e84c91032)) (q (w 0x13b2004c4f70de2 0x15fc36d40b18de2 0x9745214445913e 0x1bc40da84450c26) (w 0x13bc64d801b0162 0x24299843f0ae2 0x64a004c07d09ee 0x48403e85670636)))) (q (q (q (w 0xec0d681ea8163 0x1bc405880bd018e 0xb42b380db0302 0x1e403e8009077e) (w 0xb40aa80da8163 0x55603c807d077e 0x64e1d88c9d1179 0xfd4240861b03a5)) (q (w 0x7ac0f88a9c83d7 0x6e4378819283d7 0x13bc64d801b03d6 0xb40588155087e) (w 0x1f403c8009077e 0x1c3c2bf889e8013 0x2414e407d978a 0x902004c6ed168a))) (q (q (w 0x15bc56384f10e0e 0x1a058c009167a 0x4d20aac33d0676 0x130c4378379049e) (w 0x55405887210cd2 0x360c59e830106de 0x4d60fd8009065e 0x1e2c5d680870749)) (q (w 0xd441a588e910a6 0x364c3f6415586a6 0x1c8412a41eb8fe6 0x1c0048b3d0162) (w 0x2c6004833d0676 0x1c3450d83ab10a5 0xd1c03e81b50696 0xd1c1b141f189c6)))))) (q (q (q (q (q (w 0x21a427181b5174a 0x214a0dac1f110da 0xd2c0aa84851486 0x55627181eb00fa) (w 0x2e9449780e70115 0x254271835709ae 0x1fbc436884d10d2 0x6d4317815510ca)) (q (w 0xcbc18b815b1032 0x2459e856f0896 0x1fb2045c0b1026a 0x13fc09f813d03fe) (w 0x1c4449a81130456 0x39e1bc837b0e26 0x13e4225830111be 0xcbc59e808b06de))) (q (q (w 0x4b2045c86f0012 0x215c3f689ad0276 0x36a46cc834b1446 0xc0439383470326) (w 0x1bb41b780b1065e 0x21bc00481350116 0x2fd40048b3d077e 0x260048b3d0ade)) (q (w 0x216443788211995 0x2441683ad0de2 0x13ca045cac700aa 0x131458385d10202) (w 0x1bb437884c88163 0x15ec37685068227 0x159c27885050b92 0x2b1c05e8c6f0de2)))) (q (q (q (w 0x2c3a096c08b0226 0x4d6487850f0af6 0xfd448681891375 0x4f66e3850c8277) (w 0x2ca4013813b161d 0x4f42bd81350c8a 0x4b406383c50076 0x242b384f10de2)) (q (w 0x2b1c04580bd18de 0x6b415e40098226 0x6ec01d8ac700d6 0x13c447383af017a) (w 0x44c00480a30ace 0x5d41e040098116 0x2c2013c8190de2 0x367a035c7210ace))) (q (q (w 0x172c25e857b0932 0xe463783af0ba2 0x2b1c37887210dda 0x13c4004808b017a) (w 0x100201cc567004e 0x239c0dd83af0366 0xe42b384f10e42 0xe6013808b0012)) (q (w 0x31c0838075127d 0x2b1c2b3829f00d6 0x22c00480270072 0x2ca400d8cbe8013) (w 0x2ac4dd89a308a6 0x243c47883f51626 0x1bc426f88188073 0x267444f40098012))))) (q (q (q (q (w 0x15c04280b680d7 0xebc35b85f280af 0x13c40808bc70ba2 0x1d649f8567158e) (w 0x231c464834f1081 0x237c4d2408b90de 0x2de37880b19192 0x231a080c5411c4d)) (q (w 0x16444cb40b7816e 0x44e3e686b0820f 0xea05bc6ed016d 0x8c478412d8872) (w 0x44e22c8112826b 0x4d61fa84a50269 0x12609a80491631 0x4d4024869d0045))) (q (q (w 0x4d6215850c8093 0x1f3209dcbc5114d 0x360c11d413d96f6 0x16a09fc8190de2) (w 0x147c0f2405b8a7a 0x9f43ad86e109ba 0x55644a88510d12 0x5542688cdb0dc1)) (q (w 0x220425480d482ab 0x324c31d889110b2 0x276c0aa86dd149a 0x177c3118a1d126a) (w 0x21bc42086a9059e 0x2dc40c80091052 0x3563788d83027e 0x188c2688c830fd1)))) (q (q (q (w 0x2440c8d831af2 0x210406a88db0de2 0x281206ac0a90dda 0x15ec1ea85151376) (w 0x19d434386890a52 0x202c3f087f115c6 0x16b444a885110f6 0x4c59a413f957a)) (q (w 0x205c3fd87dd110a 0x12a425983e882ab 0x1edc40988810fee 0x1a245c2875b0f82) (w 0x276c388893502aa 0x276c09f88df157a 0xacc27c85df0b5a 0x24661804510de))) (q (q (w 0xa7c40c86f10d52 0x9e06a80b7004e 0x9e4557863b05e9 0x20b446f89e70606) (w 0x224426888c710b2 0x1bc440c802710de 0x150403140278012 0x34145e2406389a2)) (q (w 0x88c56140b79142 0x1bc401389e881ab 0x1d5a013c0a90dda 0xfc11c408f811e) (w 0x2f0c40c403f8386 0xfc274413f804e 0x231c29a84d10d0e 0x276c57188b91122))))))))) (q (q (q (q (q (q (q (q (w 0x9c09f870f0012 0x21c2004c86f1032 0x9e43688691a6a 0x214a004c6ed0011) (w 0x2fc201fc85d176a 0x229209fc67915f2 0x2f2a0aac8451a72 0x4fc0aa415b8cf2)) (q (w 0x1bb437888c9007e 0xfec2be403f9032 0x3634278831b079a 0x4fe2b38009196e) (w 0x56c46788f51089 0x232409f815590b2 0xfc37886ed17ea 0x23c40b2413f8ace))) (q (q (w 0x106c0e9416588f6 0x1744673840b0826 0x36540b2417582a6 0x4fc464815502ea) (w 0x2439286f10dda 0x159c01f84f1158e 0x2064376822c807f 0x2c7c05e81ce827f)) (q (w 0x37f20aac00908f6 0x32dc20180791b1a 0x59656385670012 0x166c0a989530339) (w 0xb5c28285c70ba2 0x86c1c9417589e2 0x245c0e28671163e 0x5940ba83bf018e)))) (q (q (q (w 0x159c09f8ac702aa 0xfc00486ed0e4a 0x89451d81cc807f 0x1360048403009a) (w 0x1f720aaca230451 0x2c2411b84850236 0x225c09d8b9315de 0x13209dc8a70b12)) (q (w 0x270c65b857b11e2 0x244be8055083a 0x1cec5bb89a4809b 0xa0c1428483073a) (w 0x13ac37085e313ba 0x1340b888db118a 0x25f4268885900aa 0x4fc00488190de2))) (q (q (w 0x2c3401f889104c6 0x44a026c8c71192 0x2d9c11982570546 0x2e7c3d288130fee) (w 0xa941b982eb1776 0x5544e189a5023e 0x20641a3858b00c6 0x242d689a51386)) (q (w 0xfc4488263027e 0x20b446488c7161a 0x15e41c64155809a 0x98c09f8155009e) (w 0x13fc2688aae82ab 0x2694119811f0f4a 0x178c4ee848305b6 0x5540b888db118a))))) (q (q (q (q (w 0x2c34463804d105a 0x241b988911192 0x4fc27c803f0b5a 0xfe3768263054a) (w 0x10bc31e8b7705f9 0x176c1d4873d01a6 0x13640318af5052a 0x13613c8589155e)) (q (w 0x35c04280590095 0x204a025c27d09a2 0x113c011405988aa 0x2f0c70340d38012) (w 0x186c08240d79082 0x20fc13287f4827f 0x5e256801682ab 0x1bb4463882b1385))) (q (q (w 0x288a01fc03f1172 0x2c7c14b4165868e 0x91c0b58c2e82eb 0xfe01f88c882d7) (w 0x5cc6e741898152 0x160c00e89928327 0xb1c0c58192835b 0x2424e81e08327)) (q (w 0x240c98a968367 0x1bc442c83550312 0xeb442087f7105a 0x6cc1378615035a) (w 0x22440c4800902c2 0x2f4426181c48327 0x5840c9856700ea 0x62430a80090e46)))) (q (q (q (w 0x64e06b881880eb 0x185466081b38de2 0xe6203ac18900ea 0x1b820dac14b06d2) (w 0x70e26881bb91b6 0x22440e186f11a5d 0x70e40c80750dda 0x127419b830d0389)) (q (w 0x254a0e7c00902a6 0x4720c3c57d030e 0x13c40c380d3131e 0x70c2b38ac7170e) (w 0x6243918161039e 0x2062069c0750012 0x1d43768d05043e 0x3540cc407581a6))) (q (q (w 0x60c2b581030132 0x49449f870b0536 0x25dc48c86f11782 0x1d40048723066a) (w 0x72414040758312 0x1d405b40d382a6 0x6243768cc31032 0x2419a8120816f)) (q (w 0x1bc405b819281ab 0x48661b88408207 0x34e004872301a5 0x34c42089cb0fed) (w 0x135c0c48103016e 0x1d445088190b12 0x2de3788d2300eb 0x3062069c3471239)))))) (q (q (q (q (q (w 0x1d415c839304da 0x2420183350e46 0x206445c80d30207 0x16a05bc189016e) (w 0x2b6427584e715ea 0x6ca02dc4d10912 0x51407240b7816e 0x1de456980030106)) (q (w 0x2bd41498acd02ee 0x150429e8ad909d6 0x9e403084d10e72 0x20b444888590007) (w 0x1642d6800906e6 0x1fdc05b86f100ea 0x20e03a8813118e 0x2b14450804d1c25))) (q (q (w 0x134419b822f003e 0x20b446388411122 0x24041815300ea 0x13603a8813016e) (w 0xa3c2b5834916b9 0x1c9411784c50c26 0x1fda041c00902a6 0x2dc2d683730006)) (q (w 0x23c39f40038012 0x17743a789a10322 0x2bd41de8719186e 0x17641aa805b00c6) (w 0x20c4408bd90bb6 0x2dc07088c50006 0x231c67788911c26 0x13415283ad105a)))) (q (q (q (w 0xe40c80751026 0x2af448184c500b9 0x2a2026c5fd1922 0xe0c486ed0006) (w 0x8442cd87e512a5 0xefc0b3811d033a 0x1c9438581c50672 0x13c42798b8704fe)) (q (w 0xb7202dc5670012 0x263c2e880230d8e 0x16c49f870902a2 0x16e00485670e4a) (w 0xf6c1a48a831101 0x112c22b845b038a 0x10c439f85210e9e 0x290455283d5010e))) (q (q (w 0x2abc57a89a70bb6 0x1fdc463881315b2 0x228426b81bb0b12 0x216413c86ed1032) (w 0x16441685670de2 0x2405b803f04fe 0x13202cc0750006 0x1c9403a8abd1b16)) (q (w 0x357a026c0090ace 0x6e4440857d07aa 0x21041db80e1118a 0x13402c805b09e2) (w 0x9fc40988c70fee 0x159c3768075007e 0x2a400480b70006 0xa1c34b8bea8007))))) (q (q (q (q (w 0x2c7c5928be91a3e 0x1d4081897d0522 0x1362b680091246 0xa441b380230649) (w 0x16600483350206 0x1640e68c19015d 0x2e1c49180750806 0x1660048cb70692)) (q (w 0x30dc04481910eb5 0x12c56c873f0e32 0x134413e83550912 0x162025c81305ce) (w 0x1fdc0258841009a 0x354463889110b2 0x1d401f86f11246 0xc40c80090dda))) (q (q (w 0x264a001c0a9016e 0x2332004c26f0c2a 0x29415d403f8006 0x2c7c1f781b112e6) (w 0x5245418ad118b2 0x2332025c6910c26 0x136001886f05e6 0x1845b689870711)) (q (w 0xc46687f70082 0xc1cb885880b3 0x20b444880590dea 0x16e21588f080b3) (w 0x2db442c83b912a9 0x2cc354803f0082 0x68202ec82d00b2 0x16405986a90772)))) (q (q (q (w 0x70202cc03f00ba 0x3034178405d800a 0x16602c889080c3 0x18e00281c10099) (w 0x1644389811b1429 0x28c15f825e80eb 0x54c672825e8107 0x9d442c40878e5a)) (q (w 0x233467b88b91676 0x4f412980608113 0x31b2047c4cf1992 0x228402d80491a56) (w 0x2eec409804f011e 0x141f28b3910b2 0x232446684050b5a 0x162c02d40a58006))) (q (q (w 0x23f409888a10e1e 0x2ff4643873d0956 0xc4668b390f3a 0x2324052884107ca) (w 0xc4168059119a 0x4c45e28954814b 0x216445084cf181a 0x2ce43ce873d000a)) (q (w 0x233402c83e51192 0x3943fb40af8006 0x2de5dd8b9f1026 0x128c64b84af0d59) (w 0x2ff464388fd0262 0x216405780b71082 0x1cf43bc8da3000a 0xf944648b390f3a))))))) (q (q (q (q (q (q (w 0x2941c6882d1102 0x16b41b98059119a 0x2d9c08940a58006 0x65401740af8062) (w 0x12ac2f486b115c2 0xd7c47d868f11fa 0x1c3c08f87a1015e 0x1e74674893d0e7a)) (q (w 0x231400283e51672 0x16b420288cd1192 0x2940b8882d06e6 0x164a017c00300b2) (w 0x17a41ef84070a7e 0x2d9c11986b10746 0xc6388811f0062 0xf6400a82c900ad))) (q (q (w 0x1a3c47e8169081e 0x368c018835f11f6 0x1d243e887a70ef6 0x1d4c3a1873d023e) (w 0x1e74388874f004a 0x27741f280051672 0x220446488c519d2 0x2940b8802f119a)) (q (w 0xdcc2d68059105a 0x18c46640158006 0x224400a882d0006 0xbe0018088802b) (w 0x2eec018c00510b1 0xbc416405794b6 0x1fda00ac891002a 0x54054402f973e)))) (q (q (q (w 0x131430986ce802b 0x2e4411b87dc80b3 0x135c5c98bc5181a 0x7b468e866e80c7) (w 0x8bc6c5801b1206 0x2e145e240898c26 0x131421440a580c6 0x2d7463c40b78c26)) (q (w 0x1cb43098089098a 0x6fc5c28e1e81a7 0x17402040d593b6 0x2e4a070c003119a) (w 0x39626b80a50996 0x1cb40a982150961 0xf7414681ca8207 0x11ec08187f70026))) (q (q (w 0x1de46d180e51142 0x1d4c39e89a10f2a 0x224180831d1102 0x150c2a288b90e02) (w 0x1bfc42c85330a72 0x232446685df000a 0x39600183731026 0x2f144c0890f1141)) (q (w 0x9b433786751206 0x2240698c7915ca 0x28e445c41038e5a 0x3942fe8abd0206) (w 0x39600188c9119a 0x3840728d370e01 0xc4168015119a 0x1043488b4a81c3))))) (q (q (q (q (w 0x1f72072c6150c9a 0x2f144978c0d182e 0x1282081c4d70b12 0x44e51c85390c9a) (w 0x1a442308ab90be5 0x46e326804105aa 0x129c01180a70a1d 0x1a4457d8bd313d6)) (q (w 0xea053c6150e0a 0x2d40d4809f0172 0x541068cdf0032 0xc04140837e8033) (w 0x330c42085890e02 0xc39688cd01ca 0x162c343870e813f 0x9dc643854311fa))) (q (q (w 0x233407986ff16aa 0x29c46380b58006 0x2334072809f1142 0x27e0018cc31082) (w 0x27c45c857f0225 0x1854466882d04de 0x27e00180e11192 0x16240268ca71b09)) (q (w 0x1c02026c8c91142 0x13405380b98082 0xc4668d371192 0x13402f88b8809b) (w 0x384466809f10de 0x13c2026c003105a 0x7740d08dbd13f6 0x17e20b85c901f6)))) (q (q (q (w 0x20b404fc0050711 0x134070c003119a 0x2bc2c687a4809b 0x2c344e189a5016a) (w 0xc35488c71a56 0x10142d683730dea 0x216459c80f3192e 0x150c71088fc815f)) (q (w 0x90c4378d370222 0x3cc59c80af18e6 0xe2c1628c97007e 0x2be02686a9105a) (w 0x210453780651141 0x186c00c87f707a2 0x82c11c4019815e 0x3cc59c8701125a))) (q (q (w 0x13441688a10b12 0x645378d3710de 0x66057861b007e 0x36942c68b670d41) (w 0x2d44e189a50ca2 0x231c6958b0d1a82 0x1bfa057c0030d52 0x39632c80b58a86)) (q (w 0x220442c86f5015d 0x641c6803f000a 0x6602686a9105a 0x28e409886ab0b69) (w 0x1cf429c857f145e 0x3cc59c80e51172 0x1344168019007e 0x6404f803e8033)))))) (q (q (q (q (q (w 0x52c1024019905a 0x88410d86d71206 0x131404480d318f2 0x174416404d8c26) (w 0x18fa02ec003119a 0x10438786ff0a32 0x22668288db118e 0x384466801900ba)) (q (w 0xc08b40198006 0x2be001886280bb 0x19b2069c0031039 0xc33940e18006) (w 0x3ee00188aa81e7 0x234a088c0031111 0xc43c41138006 0x496001884a822f))) (q (q (w 0xa2a098c00304d1 0xc46c413d8006 0x58600182c0828b 0xd0a0b4c00307c5) (w 0xc69541778006 0x6260018c4e830f 0x20020c8c0031a05 0xc40f41938006)) (q (w 0x6660018988832b 0xcfa0cec0030d3d 0xc0f741a98006 0x42e001810a8367) (w 0x1a2007c003001d 0xc1d040698006 0x6fe00184508377 0x124a0e0c00308c5)))) (q (q (q (w 0x6405440038006 0x7162c687128387 0x1a5400d8a7501fd 0x362c1178a7902a2) (w 0x1cb45eb84c512da 0x11e424b8a5914e6 0x8bc5eb81510036 0x3fe262896d1b16)) (q (w 0x512013c02710e5 0x51608981911462 0x14e448e8c170599 0x2adc5d741c98afe) (w 0x2bc04d88528397 0x251c16140af90a2 0x305c70e8b110fba 0x73e29c857f0e1e))) (q (q (w 0x2d605f80b51341 0xd2c0878b9b1715 0x43e2ce85ce817f 0x2e4c59f824d0e05) (w 0x43a0e9c53f0866 0x43e0a5872d098a 0x59c2e5827b1a7d 0x7962ce814b0e5a)) (q (w 0x214a0f5c36d1771 0x7b65f88bc511ea 0xeb20f7c539111d 0x7c60e182d9073e) (w 0x7c40e182df0fed 0x2c7c43e41f1905a 0x2a20fdc3ed07e2 0x18840a341f183e2))))) (q (q (q (q (w 0x1d603a8092828f 0x24e4298d4f109e 0x25540e4806b10fd 0x1ae1b982a50126) (w 0x228c441806312a9 0x1aa4002806b10b6 0x1d408840058c5e 0x18e0c880fb0226)) (q (w 0xa9403180051a11 0x1fda002cde105be 0xeb400a8005028e 0x296c16f81f105b2) (w 0x16054882d0386 0x37fc2e88ae51a25 0xa040a98b1f097a 0x9bc0e183ad071e))) (q (q (w 0x296c16c87f70e5a 0x20b400281c305be 0x330c3b240058152 0x2a40e18005075a) (w 0xd741ef82fa800b 0x33fc0cd8017113e 0x34843878d01023e 0x16441ac8712802b)) (q (w 0x1600288c8802f 0x196c35782090e01 0x6401783ac80d7 0xb7c04f8031070a) (w 0x231441680050032 0x39447e4005807e 0x26c41d402f992e 0x14fc4474031907a)))) (q (q (q (w 0x18204fca390dfe 0x19442340e585da 0x45207dc8a70ffa 0xd640e2411183d2) (w 0xeb402b80048227 0x12e462340058032 0x144164057885a 0x62002c0a9007e)) (q (w 0x16054800505b2 0xc1428640198512 0x1c0a08ac44f03f6 0x107c09e81d5132a) (w 0x28dc29980350842 0x13c40558453091a 0x4541e485110a1a 0x69c1a08a8f03f6))) (q (q (w 0x68405c411f800a 0x1c0a0a3c3090173 0xc1c45c419189a6 0x21bc0cdc859028e) (w 0x25440e5411f823e 0x231446383130622 0x68402088db0e02 0x21bc00283410896)) (q (w 0x2c7c35341c390b2 0x141a083c70426 0x176020805c838b 0xa74437825b038a) (w 0x37840e181910602 0x47e0cd8005023e 0x201c19381a110b9 0x15340e5419b90b6)))))))) (q (q (q (q (q (q (w 0x231c189831112a2 0x30438088c51172 0x32440d0804111b6 0x140b58c28838b) (w 0x66e0e2819a82d7 0x10ea0e4c1c910ad 0x75645c81cb8a72 0x47c0cd81e98032)) (q (w 0x13e41a580e683e3 0x249c5fd845f0612 0x7c408f816b10b2 0x7c442c83090322) (w 0x111c66940e7807e 0x1403b8bf50886 0x1dc43c48110823f 0xd54474819716f2))) (q (q (w 0x292413e8c370bba 0x22e44208b9b1856 0x39c667862f118a 0x64622389388223) (w 0x39c42c80d70221 0x10341d940e7807e 0x3f40ee81a113f6 0x44621580bd026a)) (q (w 0x4440cbc1a1199d 0x105c27984f110b2 0xc3c46441f181ce 0x21ac608800510de) (w 0x39c42c81f103ff 0x4113832a840b 0x2f2c13e8355186e 0x60898ae11082)))) (q (q (q (w 0x21640f884f9118a 0x30f40ec41f1840a 0xc540a589791a26 0x24a426185651b1a) (w 0x9bc185816312ee 0x31e426d4205800a 0x60e002818302fe 0x13c20f8c1f1007d)) (q (w 0x44620b84f30222 0x81c00380131101 0xae4719818b0056 0x4e00288c906e6) (w 0x19d468283830b9d 0xd1c58f87110b36 0x1cb414887910026 0x204c46487f70eae))) (q (q (w 0x5ac2338b9b15c2 0x14648811310d6 0x4440f88859118a 0x3044437401381ce) (w 0x39c088801310b2 0x39e0cb88588027 0x2144748ad90e75 0x162c52687dd031a)) (q (w 0x9f447a8c370bba 0x2054421827104e6 0x216443581130002 0x4c0f884f901ce) (w 0x47402880228027 0xae4719802b1b1a 0x146002829108ce 0x4742b281811a31))))) (q (q (q (q (w 0xd9c2cd89791aaa 0x119c05e8051163e 0xfa028c72d000a 0x15fc0d040138026) (w 0x22e467b82c30182 0x21600c801306e6 0x47601f8013184e 0x4d605e88230269)) (q (w 0x193402086950da9 0xa4439681b502d7 0x43c23e418d800a 0x5c46488de1089e) (w 0x7c60d08d24832f 0x1c0423b8551049a 0x63401d86ff18da 0x113c396826f036a))) (q (q (w 0x13fc0c58434836b 0x27741a383590572 0x81e464886b127a 0x2e6c2d684f9036a) (w 0x139c22e88fc836b 0x44c29f83130622 0x12bc5cb8ae109a2 0x13945cc4209918a)) (q (w 0x220409b87c507ba 0x4d418885cd004a 0x14cc2a885530856 0x82437f8c6d0e02) (w 0x21c39682910fee 0x204c5cd85ad0d52 0x81c00288c5036a 0x231442c88911736)))) (q (q (q (w 0x16b400984f9032e 0x14fc2574025823a 0x224418487030e02 0x4c012886f10b2) (w 0x2e0427f4025807e 0x2e5c07a8abe823b 0x20140b540f58032 0x10413782a90652)) (q (w 0x4720b5c0050e5a 0x9f42d28a4d126a 0x2104000811d86aa 0x2142d688c510b2) (w 0x3612000c02509f2 0x2fa042c86f179e 0xc2413e8085172e 0x21bc42c88411122))) (q (q (w 0xfc0008d83118a 0x6012801309f2 0x2f5c03784090921 0x392009c0050856) (w 0x9644f888f1352 0x3412042c5531699 0x228445c89b50342 0xc4c2aa40bf8002)) (q (w 0x38cc37f87010896 0x142d684e1095e 0x65e1a381f081cb 0x3b40dac1a1118d) (w 0x3b407288c881db 0x5c3a287c9032e 0x231405f8b9b167e 0x2fe00088a110b2)))))) (q (q (q (q (q (w 0x162445c85390585 0x3fa072c0191142 0x1cb414883e718f2 0x19d46828ce914b2) (w 0x1624547870f03fe 0x2674440837301ca 0x2fc00288c51142 0x6d205fc00110b2)) (q (w 0x2145cd806106ca 0x2fc44881d3099e 0x446288591142 0x2fe680827080c3) (w 0x32ea072c0db0009 0x169420c84c30af6 0x29dc448890703a6 0x1cb407187f70616))) (q (q (w 0x24f440988c904de 0x98413e83550f52 0x231442c88a11082 0xfc002800100c2) (w 0x1861a584fa8003 0x2ebc52b845f1655 0x21bc0308d3d17f6 0x237c49e88df10b2)) (q (w 0x601f8001118a 0x80a030c0190395 0x211a041cca10106 0x123c58f40ed90d6) (w 0xa40a884271c66 0x772014c0050e5a 0xde01b842d181e 0x30a45a2821d1951)))) (q (q (q (w 0x67207fc00500ee 0x1fc20cbc6ff17f6 0x14e40c941b58772 0x134c69e41938fea) (w 0x74e1dc88968397 0x5240c282170245 0x184c51d8cc10536 0x3182091c0050402)) (q (w 0x130432680410d22 0x48c18089070e02 0x1f6a091c0050c26 0x23433a83d51bf6) (w 0x20dc429870f1396 0x1fca046c7ed1a9e 0x5263fa87eb12ce 0x38c00081231081))) (q (q (w 0x6e404681491142 0x430981230022 0xc441f408d800a 0x1dc51d87d28063) (w 0x13d2091c005034e 0xfbc65c8d510826 0x2b4457d8c590362 0x143098691194e)) (q (w 0x305c34387ba8293 0x21b404a8d4d0a9a 0x3e442c8bfb0622 0x34f402087011402) (w 0x6e409187f70292 0x430986a9080a 0x309a091c08d0262 0x2091c123011a))))) (q (q (q (w 0x51c04a41498372 0x22a46c18a1d09c6 0x23604681230292 0xa6c40181cd079d) (w 0x184c51d8201140a 0x1043808301000a 0x1cb41e8804d0096 0x1ba025c08d0002)) (q (w 0x136002804d1b5a 0x172c428814f1075 0x1bfc0a885330a7e 0x68402c864d14b2) (w 0x166396804d0d22 0x256599824915d9 0x1cb40a584390b95 0xec23884228247))) (q (q (w 0x5a4133826d005a 0x184c4818b7f0cde 0x26845c281ec828f 0x48c29f8543112a) (w 0x21641888147021a 0x3e418080950036 0x10406087010a66 0x1cb402680591052)) (q (w 0x4046804b0022 0x6ac23f404b800a 0x1a240f1831e80b3 0x5c26782f1182e) (w 0x2fec188886910ce 0x43638080f910b2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126456320434232),(1,121510263365723),(2,180),(3,1013427027637010588),(4,8892371081157080850568),(5,5977456734395329339483),(7,128654135631929),(8,7416460412427028340857),(9,633898146196749699759182520410),(10,39881505382418138581704548113592008744),(11,5838954527),(12,53),(16,128658363621468),(17,123710025162926),(18,67707742059714628393746476),(19,8634112177570030551104),(20,8892344059559316529242),(23,37783101236970677879423004),(24,67707742059745966421442614),(25,222656339492894),(26,8892267502764704694441),(27,557139516236361804215219355738),(28,589329282431033491740064931931),(30,7822338329890272903333),(31,124),(32,15704498285),(33,8892344059559786447001),(34,571993284997037467774156603545),(35,1013427027637084332),(36,8671010169866900021431),(37,72845197092196030069284920),(38,77380144826435018461618369),(39,16107503721),(40,8892344071655957995703),(41,873787398487720084),(43,68010194853070960017481818),(44,1085494517279678633),(45,1040455223410761818),(46,128657893859419),(47,4706091024355606051115466537238618),(48,68725987041344),(49,569520125813280597338384416792),(50,50033617985561),(51,72846340934455337573286041),(52,594279229051804075515115143317),(53,563012083211108397),(54,77380107941936476433195168),(55,8892393616748611903657),(56,8781713157805254959274),(58,36573806496007915330519064),(61,8634085149369223168093),(62,123159664509019),(63,959372285894271129),(65,1013428126611857561),(66,68725181472797),(67,8892344071654615736473),(68,128658296512603),(69,131957100380342),(70,72846045678452217727623224),(71,20771479603945068754026054014646689820),(72,7932973749539492331673),(73,4543789650007942032240903455162392),(74,72846304040963891619397801),(75,131957100691550),(76,905329640121639065),(77,563003285574426688),(78,8892375605650046771353),(79,1008922873153028187),(82,117572168487612393789661214),(83,8892389116449130209449),(84,120),(86,8523364146486831243416),(87,7896161328929782104122),(88,131954281758827),(90,14315236409982012719132),(91,8892371098750475075720),(92,8389345340),(93,8781690619464139595927),(94,123709488029855),(95,8486511197883152646246),(96,15704498268),(97,29017651170518961222033452),(99,123709488226505),(101,72846082571938719637774489),(104,4612122919274463887384),(105,11275305000),(106,213862192996417),(107,123157786050651),(108,819738700904095800),(109,990909029500231842),(110,873787398823305306),(111,8560257641233065255107),(112,16108069098),(113,391845606932799513),(114,120960574890146),(115,126456320933978),(116,71939609662749817773220023),(117,869297544567791779),(118,8855256879238350331958),(119,131405465510039),(120,120960574955725),(121,130307833036972),(122,37782289553226330911752236),(123,1013427026294808729),(125,8855401025766601654363),(126,102265185853589),(127,15101239449),(128,409874300838060057),(129,504461439227617367),(130,1044962122177110217),(131,102260420386847),(132,995407680788406444),(133,995401083450245285),(134,4340960599793416565268223573598298),(135,8892344071655152689311),(136,8302003224199654989914),(137,6107389983),(138,7933005281335363051610),(139,12885917760),(140,968380033428299924),(141,596757225156495619326829633645),(142,3542180233401657131063),(143,959372834844647514),(144,100059518009382),(145,8892344074403394609242),(146,12214829110),(147,1080969476168925309),(148,8892375605649576747166),(149,873803341943267476),(150,1013432525530710106),(152,17248813248),(154,8302003217603054985306),(156,959376684813295778),(157,72543445338165998938538075),(158,17248944352),(159,1040454673654948009),(161,16108011582),(162,1053968771676029052),(170,67707741924621482979999835),(171,563012082338619451),(172,1040449723704828063),(173,102266796122219),(174,8781713157803979694253),(175,9445818454759280345150),(176,17248944320),(177,72846082585455016682102953),(178,127005875314751),(179,8892344070555909496992),(181,4888617854600235186302475454750810),(182,8486470654491188592802),(183,100067035119783),(184,16108011625),(186,1040444776573755545),(187,112712828297402),(188,128108541313192),(189,1076484020765319328),(190,8560068465856640999560),(193,1013427025489469596),(195,16108044397),(196,1080987070099226717),(198,72846082535909922282905709),(199,118201459867703),(200,117111747321946),(201,67706930285896640215343128),(202,1008922876978110518),(203,7822284247108030259259),(204,864793395250831414),(205,569520124780118814572329779264),(206,954868680360681536),(207,55312820688220437656838164),(208,1925210),(212,117110472089753),(214,70126220901794429275603113),(215,1044962118888358051),(217,131956831387759),(218,7822104103123203874840),(221,131956831387742),(223,995412079572910171),(224,15704997979),(225,569516800234119377940585857088),(226,69521499525859664420618299),(227,72544072477968894795260057),(228,67706708650214639232565302),(229,1008911882130530395),(231,4612190477667256721472),(233,8855391987228580995096),(234,1008875042115158068),(235,58035302354555869292945544),(236,8892123369982295048344),(238,999920077112557658),(239,4612194971919759925278),(240,596758434082319745803110129817),(242,72846082635005607900831903),(243,1040444776573755550),(244,123153691664448),(245,118210050842783),(246,963872587053383771),(247,8265096176868600275028),(249,1040449173949014168),(250,1058459173606678686),(251,102266125508775),(253,7933005284634569138345),(256,8892371085555798565017),(258,633898146196749706356252459177),(266,77380144655277889911382176),(271,15033286747),(274,131957033337000),(279,8892344074403931758745),(280,131957033582792),(286,963870936913961112),(287,127558852419759),(290,127558852403371),(291,118209782341785),(294,4612037340983993016379),(296,15435964521),(300,72846082634994611509248153),(314,12550381660),(328,8892344068356080853173),(340,72846082607973014214877320),(341,64684541958910216168997015),(342,4132561623149070229532),(343,1040440369533616183),(344,72846082662024456885887129),(345,864783497633407033),(353,4612122919274463887412),(357,77380144848956313791070377),(362,72846488553457669969150128),(368,4746658321255195987923600290365594),(379,8892344059559652171929),(380,68725986926624),(386,122609976328282),(387,53332421386299),(389,8892344070555104092313),(390,8892344074404200194208),(391,72846082625987412858675369),(395,990909029768667298),(397,571996308344734793358038712472),(399,2231332483792440363723157412331548),(400,22971952030670855738851356),(406,869297544702107805),(409,7121298995898702102685),(416,959378883769442473),(418,563003285842690072),(422,12818718827),(429,152463782433851535498619017782310807519256),(437,106115422920852),(442,563003285574426689),(443,71939794188740099810328746),(446,8671010164367865340073),(449,596759038692803501859083378849),(454,16107765865),(455,8892344059559786389657),(467,117110941851801),(476,563011532180070424),(477,131407411994782),(485,131957099831388),(488,127007083389097),(491,50583642480708),(494,4464440851152645595156),(496,11476992165),(499,77380144857966262831554733),(501,131956831895734),(511,963883583378350277),(518,113813212455002),(520,122609976598618),(522,1040449725248553143),(523,123709890928730),(524,123709890863194),(533,123710025162842),(534,123710025097306),(540,123710024704090),(542,113813078171738),(544,927853687049044059),(547,121510330736730),(550,477902286040486009566215258268),(551,106115154436265),(553,1008928925903208539),(560,8892389116999288594608),(563,123709353795741),(566,9445818464106941358256),(573,127008694264015),(575,1085494517279678630),(581,72846082666519809907663001),(583,77380144799410671515336794),(584,123709890592858),(586,1040445327000658083),(588,8892371088304913178782),(591,9445660813378018828464),(597,1765458888389746734),(599,8389501018),(602,1040448625468580035),(614,105563317805113),(617,123153691680859),(618,67707741942644679259988025),(640,70126220861258183398899848),(642,1080982122096296133),(700,1040449724912951465),(705,1040449723704877209),(722,6308716599),(755,69521499237614443184046118),(764,8560329699925608095927),(768,12684599404),(772,1080990367828877417),(785,105565600006254),(804,8818602124757169373347),(809,105564391546937),(818,1013430876867526815),(821,1013428125940654233),(842,132507192090782),(898,1044962122244219075),(911,8302025743298779947167),(926,216059135492124),(937,222656205258780),(939,213860246470686),(953,873798943896707223),(958,3318049),(962,72846488539946319787458718),(974,68727060734029),(982,72846340961481333786484887),(985,1058472919313989790),(1001,99517077930132),(1004,1085494517615108254),(1006,33854018603831621241389086),(1007,1085491219281576092),(1008,954868686601961556),(1025,113262651170966),(1041,7933005284634569138334),(1049,71335294173754012357468323),(1072,113262651236539),(1077,68727060783163),(1086,968380585264734377),(1117,1053968771675185248),(1120,123159665131702),(1130,131957100691518),(1133,15705358435),(1137,117111143178393),(1143,8855491120851175522400),(1144,127008492937417),(1146,7382458423),(1150,2878034374362090684444),(1153,132507192058014),(1154,1044962120968954014),(1155,112163139592373),(1159,127008023060630),(1166,6510305342),(1168,1040453574143271062),(1171,68725651284027),(1174,7584014415),(1177,995398883889938589),(1178,647230),(1184,6510207008),(1186,113262516822174),(1190,106115422937238),(1194,1531994),(1196,8892199942722308874400),(1197,106115422920868),(1204,116556621914203),(1207,1085495069049020623),(1211,9445818439365111021737),(1212,9445818456959310553295),(1215,1013416029299327112),(1221,968387181864665239),(1224,1085495069048692899),(1228,954862637811957911),(1230,56630956449865),(1232,213310356422684),(1234,7584178238),(1237,102816619552937),(1239,8523364145388058042551),(1248,1564766),(1249,7584178270),(1258,117110606307485),(1261,6107439135),(1269,1071984270166532259),(1280,8633941019887496151101),(1281,106115154305177),(1282,7822234731155253559447),(1284,1004408282839204014),(1285,436899747497254937),(1290,463922444504735766),(1294,105565600006238),(1297,127006345191593),(1301,122060220784835),(1302,123156108107928),(1307,1008928922883293336),(1308,68726725288027),(1309,127558852468899),(1316,6510043167),(1317,6510010399),(1318,30790016974895),(1324,132507057873052),(1327,1013423178809458849),(1335,1044962122244219081),(1338,8301994212603360493704),(1342,1080992565643952187),(1343,954865387798429759),(1348,8560329698827103183043),(1350,819747501359702073),(1351,117110941851805),(1352,128106796474565),(1357,1008923970718392411),(1359,128658297061558),(1364,104465886994595),(1365,2535541383796032129875900111224856),(1371,2878034383708946268188),(1372,1008921229187940551),(1374,109962438058089),(1377,118210252169369),(1384,1085496718383702182),(1389,122060220588185),(1393,6308765755),(1397,13624737989),(1398,8892344059559652171936),(1403,873797844385079445),(1405,1085496718383702214),(1407,102816485318825),(1411,77379554481075716596400280),(1414,16108044399),(1423,113262651236535),(1427,8892344063958369992840),(1428,968380584794800279),(1433,8892402623947866644649),(1440,68727060521005),(1442,117110606307481),(1445,72846562344937564031951017),(1448,68725986779165),(1452,103366241116328),(1457,1085496718316462281),(1460,23576414872910430543773720),(1463,7583785007),(1468,562984042241605677),(1472,30790016974879),(1473,8265006138413305036892),(1483,68725584339004),(1485,6912696367),(1509,12483739758),(1513,1058473471284469929),(1514,72846303896837706816471203),(1515,9445818456959444811977),(1517,8892371098751414689994),(1519,113812339941562),(1521,130305819582628),(1522,112162871140533),(1523,112162736873636),(1530,120960574726297),(1539,1564782),(1540,1958079),(1548,94569275646117),(1555,1008922877649961085),(1556,117110136406169),(1557,6913007695),(1559,118209782268057),(1560,62129588412503),(1568,58830785093723),(1578,7896071256939113971798),(1583,873787398823288983),(1586,105565599539308),(1587,122060220784841),(1590,68726725238869),(1592,963877533245440151),(1596,123709890928812),(1608,126455112474729),(1609,4132548110150694977566),(1610,7896071247043240837177),(1617,127005875314838),(1619,1085496718316200105),(1626,69823657405488098287272086),(1629,8892344075504718577857),(1632,127558852468905),(1633,132506654793897),(1635,1071983719337189542),(1636,5839167567),(1641,7527140876318724554900),(1643,8892344068356080902325),(1644,9445818456959444656288),(1648,8560212598639050645640),(1649,8892371081156141301896),(1650,9445818439364641153184),(1652,16107036775),(1656,842268249215500451),(1659,123159530414173),(1660,72846488535439421625344175),(1662,15034138719),(1666,15705358447),(1669,1826878),(1670,15705358527),(1672,878301993499820183),(1674,7895963121615360155688),(1676,112163139526820),(1677,8265105231898758324310),(1680,1080990369440251966),(1684,131957100331190),(1694,105565599539292),(1696,131957099831356),(1697,9445818460807668277424),(1703,1008923976758190138),(1704,959373385405841557),(1715,100065759666233),(1717,14832083052),(1719,113812272791734),(1721,15034138686),(1725,127008492937411),(1727,123159530414140),(1729,105565600006207),(1734,15906545869),(1737,50033618067515),(1739,1826926),(1750,1067470222628659369),(1753,1040444776573755561),(1756,8892389100502520152220),(1758,127558852665547),(1765,127558852796623),(1770,7121298999746992791705),(1771,100063678767145),(1774,8892344059559652229273),(1776,126457259958377),(1780,105565331071033),(1781,7822257225510265978945),(1793,860289795624386711),(1796,8560113508450185797768),(1803,1071984270166909123),(1808,7583834159),(1809,6912745519),(1810,213862192758814),(1814,999917327796854946),(1817,8892344065607301841077),(1820,117110136316029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14fc4288d931115 0x119c52c4147833a 0x85c14d4149800a 0x52416a80470432) (w 0x11e00284c50c26 0x2f8c21c82190f09 0x60402f83c90536 0x3945fa84f1000e)) (q (w 0x1314309841708ce 0x12c02381c1000a 0x3152023c001011a 0x2d8c0d08103028e) (w 0x435485df0c5e 0x43202fc0470096 0x4023808d00b6 0x14fc6f5408d8096))) (q (q (w 0x280469e808d033a 0x12c02f80410e02 0x1ecc6a04047808e 0x30a418083311832) (w 0xfcc5018099168a 0x2162025c00502ea 0x6840e9805f90d6 0x2b6a046c0b3008e)) (q (w 0x30c4012410d8822 0x62468d807b16de 0x21641888057004b 0x1046a086ff0a66) (w 0x5d408680470096 0x15e00280110002 0x43642c886b112d 0x53e37f81498a7e)))) (q (q (q (w 0x12c046804100ae 0x1402380010022 0x2ac1dd803880af 0x22fa01cc90f0092) (w 0x2360e4886b00c2 0x354427783ef0849 0x1451d80e50fa6 0x17042e1806c8157)) (q (w 0xcc468c83ef0842 0x31e42b28d5109de 0x2ac0f980e50fa6 0xdcc0d08039011a) (w 0xf4400d82a5008e 0x4ea046c0050002 0x7a402480ab80be 0x11c31780010bbe))) (q (q (w 0x15c1b9808d0342 0x409f88c08277 0x69432489ea827f 0x12fc18b818308ea) (w 0xd0454785650792 0x409f80050c36 0x63c076413f8276 0x5a602388c110b2)) (q (w 0x3444220869d02b9 0x8c2ce8467000e 0x23c448780c714ea 0x214a063c00507ea) (w 0x21ac3f6883700ca 0x5a4063815d81f6 0x11c000813f0036 0x31e0d0813b00ae))))) (q (q (q (q (w 0x18442b886b117d 0x216415780ec827f 0x11c00083f50002 0x4ec0d080c70156) (w 0x11c00085df0c5e 0x241c0368d188157 0x644082813d146e 0x14547811111e2)) (q (w 0x1bfc29980e480db 0x15c023806d03e6 0x1b605580010082 0x140568d6b01b5) (w 0x22940718844815b 0x2164464815b0ff6 0x15c023806d015a 0x70405580010082))) (q (q (w 0x33dc06040578156 0x205a02dc05b00db 0x23e44a88a5011e 0x270c4d282ef063d) (w 0xc4407c808f0cf2 0xc4401285ad1192 0x35041e8804f10b2 0x16c20280410182)) (q (w 0x402380ab00ae 0x940238d28804b 0x14fc06040258156 0x2ac02b8025021a) (w 0x48442c4025808e 0x11c0d080e080af 0x12c046405b804a 0x193437f853f021a)))) (q (q (q (w 0x11c01280e100b6 0xc6c0ae404b8002 0x40b486ff0a66 0x16c012864d008e) (w 0x53c002804b0022 0x16c012864d008e 0x35040588a00804b 0x12e02380250342)) (q (w 0x17c02dc103114d 0x18bc023805f8bbe 0x704000804b0072 0x1240a340398096) (w 0x940008d3d0396 0x1bfa024c04b0072 0x124020808d92d2 0x49a01cc0390096))) (q (q (w 0x960128039008e 0xe669e81470341 0xd545268b811925 0x126420804784fa) (w 0x6c44a28af70255 0x12e0028ac3185e 0x131a047c047108d 0x29c4b782d508c2)) (q (w 0x7a2053c61504de 0x215a055c37300a2 0x42ef883f008e 0x11a438f81f4815b) (w 0x17ec6638a911aa2 0x2bac325816f15a2 0x1a4423d84f309e2 0x2b4058c005014e)))))) (q (q (q (q (q (w 0x68431785330a72 0x2b601280010d52 0x20cc2dd8d7b0271 0x2c463c826d07ce) (w 0x35c00286910e5a 0x2ac05687030602 0x2ae0d08001004a 0x198452c890713a9)) (q (w 0x7ba055c0050156 0x125401d40ad8a7e 0xf840c2864b02b2 0x26641c082ba8163) (w 0x1b5467c80b10536 0x1cb4148808707ce 0x1a441b981a103d2 0x9400080a70156))) (q (q (w 0x11c41d4087800a 0x29e00085df10a2 0x216435485df0091 0x12600080870c5e) (w 0xe6c1b486c50251 0x7a439681511c66 0x296400083730342 0x140248661120e)) (q (w 0x1bfc29f80a6810f 0x2ac024864d010e 0x12635481a10c5e 0x11843698ab915f5) (w 0x1a4430a826f1696 0x177c08188a0810f 0x1aa40d0862f014f 0x23a024c0490002)))) (q (q (q (w 0x42ef885910d6 0xdf4047c1a10c5e 0x385a055c0490002 0xaec20a8b290d36) (w 0x8940478a3b0bf2 0x402480250156 0x684317805e811f 0x126024808f0002)) (q (w 0x215c02fc5391415 0x249c0e7408f909a 0x64c04784d31706 0x1aa40d080010bbe) (w 0x1c41bb408f8092 0x12641fd813903ea 0x11ec23380bd14b2 0x11404780050d22))) (q (q (w 0x1240128001194e 0x6641bc4045800a 0x8d41158081056a 0x276c2bd87dd0a1e) (w 0x21bc3118a1d126a 0x18bc2ef80451b06 0x402486a90342 0x121c11587dc808b)) (q (w 0x1f841a58ae306f2 0x44c29f819d0dfa 0x18bc00085df1a7a 0x11442c81970d52) (w 0x2022c1a10092 0x114354862f014e 0x1a427840458342 0x1a60028bf509e6))))) (q (q (q (q (w 0x34f4299853f021a 0x940d080490396 0x62c02b4045808a 0x74000800919c6) (w 0x67c40b4049804a 0x1fda02bc8850ff6 0x1544408813033e 0x1414d829d02e6)) (q (w 0x11e023884480e3 0x1a1c344854d11f9 0x21045e5811d1496 0x3e400085df008e) (w 0x122023c311008a 0x1043808301168a 0x1c2024c005008a 0x12038c005168a))) (q (q (w 0x3640234081968a 0x23e02280410dfe 0x216418080710102 0x9402280410e02) (w 0x114a024c6a90092 0x1dc04e81191b96 0x1430a8dad03c2 0x29e02281c0813b)) (q (w 0x35bc28040498092 0x25dc00e814b0157 0x2aa058c2f715da 0xbdc0918977003a) (w 0x3042998cf70e5a 0x9438083011982 0x185402480450082 0x180405840ab8002)))) (q (q (q (w 0x1cb40008615004a 0x36cc033801c8163 0x2ac04f80b10012 0x94000861504de) (w 0x2602480450082 0x2f6a033c9af01d1 0x19c20a8e33081a 0xa442e6814b1206)) (q (w 0x19e002842b0e5a 0x11402080470e01 0x14cc3548cf700ce 0x12442c84f90042) (w 0x844b48001008a 0x11e02280010092 0x32ec21c842d03cd 0x1f7a033c0050522))) (q (q (w 0x10e40628cbb00e6 0x123c1ca803b025e 0x37740a9826704da 0x23c055c0050e5a) (w 0x7c3548cf700ce 0xc0400080210a66 0x2442c80410e02 0x260248025008a)) (q (w 0x21ec44580a51341 0x2429f85430226 0x1c041898311008e 0x42ef802110b2) (w 0x1aa40228041004a 0x10463240098092 0x2600480450043 0x11e06a83190169))))))) (q (q (q (q (q (q (w 0xa6c1a0817f062d 0x14cc6a08301000a 0x2402280410dfe 0x29f40ab88ee8093) (w 0xc040248071011e 0x14cc5fa88591a82 0x10400480250dfe 0x12024c005008a)) (q (w 0x1c469440678682 0x16b4061844b00ce 0x10418086ff0092 0x946a088590622) (w 0x29c2708009008a 0x1c440b28d288093 0x3f414e408f961a 0x280c6de842d03ba))) (q (q (w 0x15a052c00502ea 0x1540b982bb069a 0x1414e829b140a 0x23246948a3b014a) (w 0xc04000808f044a 0x350402086ff0a66 0x114024802500da 0x1bfc02481490012)) (q (w 0x8402280410012 0xf743fb4001808a 0x13cc02a88811026 0x964ed802e8013) (w 0x3892017c72d0099 0xfa022c9a1156e 0x75c59440018002 0x328c2c18cc7003a)))) (q (q (q (w 0xd02024c0050356 0x1365fa88e308de 0x15341888a490089 0x2d44060870100f6) (w 0xf2401a40458082 0xd600283410982 0x1b4a02ac64d1471 0x200a02bc4bb0d26)) (q (w 0x15402b407b9316 0xd405688b90182 0x9bc31081fb022a 0x179a01ac44f00f6) (w 0xf540d088db008a 0x30bc051818b0a2a 0x113c182807b08ee 0xadc0bf81d880ab))) (q (q (w 0x143c1fb887d1652 0xc140e180550a1a 0x113c03d826f06e6 0x1442c80351bc2) (w 0x1360268004806b 0xd61b981e90069 0x28aa022c1a10089 0x71442c40578822)) (q (w 0x24744474035806a 0xdcc0f48034814b 0x652053c0e7006b 0x112056c0d10b4a) (w 0xb4c42040458b0a 0x13453f80a48163 0x359c05980a70772 0x29601a86a90002))))) (q (q (q (q (w 0x2d640882d1107d 0x2cc05a8345014d 0x401a80a5151a 0xc0405c403586e6) (w 0x2312052c005168a 0x5044a087571736 0x2940578a4916a2 0xba43cc879b0efa)) (q (w 0xa941b980010166 0xc5a053c019037a 0x141a08447047a 0x2e60d0806c815f) (w 0x22e401a80a7015e 0x2bc1b9819a815f 0x1fdc1738812815f 0x2bc1b981d4817b))) (q (q (w 0xa9c50a40af8032 0x214c049884f0e26 0x2de2049c0011a9e 0xba4555827d06aa) (w 0x1d5c5b4879905f2 0x24c5a88b9b1492 0xdcc00080b30022 0x1400c80bf1856)) (q (w 0x2fe6b380008127 0x2fc049c0931171 0x2fe0578035037a 0x45468dd70125) (w 0xd601a80af017e 0xc040d08d0d12ed 0x9bc0c6872d0e02 0x144137818d011a)))) (q (q (q (w 0x122c17b4093806a 0x1cb400940af800a 0x92c1c18d048027 0x52c1a383710e22) (w 0x14cc18085cd12ee 0xaa439686ff0e02 0x5ac0028035003a 0x10ac0578013003a)) (q (w 0xc32009c093006a 0xdc448384c30562 0xe3c17b80af0266 0xd02057c00502a6) (w 0x35bc4a2814b02ce 0x119c0c1820503b2 0x14057826f0e5a 0x2fc05881b4817f))) (q (q (w 0x40498013015e 0xe4a009c0350d52 0x6da049c6d71812 0xb415c840d006e) (w 0x99c136838700f6 0x14cc18085cd0126 0xa4439686ff0e02 0x4d40bc842b0052)) (q (w 0x5b2014c005095e 0x2c7c5548e330786 0x1cb45eb89790046 0x208c041801b164e) (w 0x24ca01bc005021e 0x11bc48381bf007a 0x208c59380370006 0x20c00d8051021e)))))) (q (q (q (q (q (w 0x1a4c03d4037800a 0x3c0c686cf04ce 0xdc0bc808d0c9a 0x414880510052) (w 0x1400980350e5a 0xd1c0af830c8053 0xe6c01bc399120e 0x334050825904ce)) (q (w 0x440a9801f007b 0x40098029151a 0x4e00280350e5a 0x32ec4bb842d163d) (w 0x1bfc38085330602 0x9bc0c682910e5a 0x12014c035000a 0x9bc0c6808d061e))) (q (q (w 0x32ea014c0350052 0x241c20c84c31a16 0xd41c782f7068e 0x92c52f4051800a) (w 0x241c0b18aed1ade 0x1446b34093800a 0x222a028c0290002 0xd1c38983b90b12)) (q (w 0x1aa4059830b071e 0x140288013006a 0xa600080291ace 0x3772028c42d0259) (w 0x1064248890704da 0x54c67280510b9a 0x2c600282910e5a 0x40148035017a)))) (q (q (q (w 0x2ac66b8cba817f 0x99c13680510922 0xdc6ee4051800a 0x54c00f803780a2) (w 0x405f8a8d0022 0x1401480350e5a 0x10e4e0804280a3 0x1418580030211)) (q (w 0x192c0fb82b88157 0x2fe1c0870f0cea 0xda434a8b590c95 0x2ac23280bf072a) (w 0x1cb40a9864d001e 0x234002830b0006 0x33642bd80010086 0xc2c11781530e5a))) (q (q (w 0x14401a8029000a 0x21ec2c480748007 0x1aa41dc88931116 0x222c4ce887a8087) (w 0x10a03ac3b91126 0x4c059830b0006 0x1401a82a500a2 0xa405e80008007)) (q (w 0xc2c03a40038006 0xc54680b30022 0xd4009802900a2 0xfc00286a90002) (w 0x4e03f80048007 0xc00080a50999 0xd60d080208053 0x309a021c4cd0001))))) (q (q (q (q (w 0x1fd2014c0290006 0x21bc17287ed060e 0xa400180010026 0xa601f8003184e) (w 0x91c5618a0915b5 0x2fd2028c0010566 0xacc5a28c290216 0x219a03ac0050002)) (q (w 0x325426a886d0136 0xdd4405407f8002 0x1fa052c8091022 0xc014805100ea) (w 0x45c17180d280a3 0x4014805100eb 0x9ac0ec40298006 0x119c0d1817f000e))) (q (q (w 0x14600280f701b6 0xc00080f70999 0x133203fc0050052 0x400180290cd6) (w 0x16b4083835a8157 0x224445088811992 0x3784462886f1c46 0xc35480b30196)) (q (w 0x2ac03f81bd0052 0xa60018043000a 0xc01486530001 0xa46f480008053) (w 0x9bc0d640038006 0x32d2014c6150af2 0x28c1a387130af6 0x2f45618a03185e)))) (q (q (q (w 0xa600080030052 0x12546dc800f0e01 0x30a43e9830107c2 0x5d45018077168a) (w 0x2f40028cc3151e 0xc000803f1986 0x21641268d7e8087 0x10f41da83d30896)) (q (w 0x223a03fc3f908ee 0x1dca055c3b900c2 0xae415d81b100fe 0x2ac6b98175068e) (w 0xdcc35480b30402 0x2f402180030052 0xfc0018cc30002 0x1fe1dc88908053))) (q (q (w 0x2c401f80ab8d52 0x2f402180290166 0xa600180011986 0x328c0248bdf01dd) (w 0x12a021c0591446 0x2f7c50480a31242 0x10c1598ac3048e 0x10e01480030002)) (q (w 0x12605282e310dd 0x6c423f83cd09e1 0x1f4c0bb810b001a 0x12403b8b451852) (w 0x330c03a8c950566 0x10c00080290006 0x2ac01a400d800a 0xacc07f80750166)))))))) (q (q (q (q (q (q (q (w 0xa40018cc3001a 0x27408f400d8002 0xd630a896e8053 0x2bdc029809f01b9) (w 0x19d46cb4043800a 0x10c1fd8e170a2a 0x185408d80350fb2 0xd6002826f0132)) (q (w 0x10e00281a517a9 0xd60218035007d 0x2843d689030be5 0x2bc0148615006a) (w 0x1b4a014c003001a 0x359a01ac697096e 0xa6000800d0052 0x12606982d10249))) (q (q (w 0x1400081a91519 0x2b403080448097 0x2cc42c83730096 0xa405a8049151a) (w 0xf2022c001001a 0x7c022872d02a6 0x40148a8d0022 0x359a014c005001a)) (q (w 0x340088001001a 0x11ac078403d800a 0x5346b78332808b 0x1dc0228cd3098e) (w 0x301c6ea4045800a 0x372025c005120e 0x1dc62f805303da 0x7b42234053800a)))) (q (q (q (w 0x12c02983c709e2 0x11436986751206 0x10c13786151b5a 0x340148003007a) (w 0x2f4c7014043800a 0x1cc0a683330192 0x9bc30a808714b2 0x1b401f4045800a)) (q (w 0xf40068043008a 0x40068d670006 0x240c0998cba807b 0x241c261846d1a86) (w 0x9bc30a838f05ee 0x48a021c0050e5a 0x11cc33a890303da 0x2540378b33120e))) (q (q (w 0x52c1864045800a 0x1b64481809308e6 0x11400e82a90dae 0x9bc01e872d0086) (w 0xa400680030c2a 0xc040404003800a 0x1840d0800f0e02 0x3452007c3730002)) (q (w 0x2d4024803105a2 0xa41b980b5001e 0x4546804910b2 0xda007c003001a) (w 0x7c02480b30156 0x3c18581530e5a 0x40018a8d0022 0x346f48005001a))))) (q (q (q (q (w 0x15442c40038002 0x13438881b3027e 0x18241b98ac3068e 0x3600280030132) (w 0x22e40318345014d 0xa9404c80b306e6 0xfaa006c005001a 0x36006800f8006)) (q (w 0xa62bf80610375 0x452018c1df1191 0xc1b988b90052 0x16040d08096806f) (w 0x22e401480371142 0x38b201bc00306e6 0x113c03d830500ae 0x38241b988b90052))) (q (q (w 0xa6002801d0462 0x14cc44883170681 0x16040d982c30136 0x382401488a1002a) (w 0x6f41b988b90462 0xc304801d054a 0x64002800d006e 0x36000800d1ace)) (q (w 0x19d467e89af0175 0x328c1a387130e22 0x2e2006c00d1446 0xc6944015827e) (w 0xa409f81a08053 0xdcc006803f0006 0x77c5cd88d0801b 0xfc66480170066)))) (q (q (q (w 0xba445088910f36 0xdcc059808301ee 0x1400c82a5037a 0x7470483168053) (w 0x1c11888590052 0x15940008a8f0056 0x140018341001a 0xa643588c8801b)) (q (w 0x23546a085510499 0x11dc01481a10796 0x113c03d803f1122 0x332400b80308053) (w 0xc6450802b807e 0x216400688910052 0x33a447a400d8006 0x3a014c841118a))) (q (q (w 0x5c450400d801a 0x21ac0d0808e801f 0x3400188591192 0x12ac450400d807e) (w 0x1d4c39e879b05d2 0x2dbc448879d010a 0xce00c88c91682 0x405e83a70009)) (q (w 0xd1c0a14037801a 0x5201ec0031586 0xfc1b980370006 0xae0158890802b) (w 0xac45080830051 0x5401b800310b2 0xae00188c88053 0xac42c800f03bd)))))) (q (q (q (q (q (w 0xa40ba84771122 0xfc01b80150106 0x5ec29980c0801f 0x8941fe85f30776) (w 0x6bc14c83908057 0x1401d8905047e 0x33c04880a10056 0x540a9870512fe)) (q (w 0x7c00080490052 0x340078011044a 0x77a008c0050006 0x211c41e892d002e) (w 0x4401982d11076 0x2cc00788590092 0x3401b83730002 0x3400080bd0006))) (q (q (w 0x3482007c013001b 0x34437834b007a 0xc2008c00310b2 0x216444880110cd6) (w 0x13c2007c00f0006 0x146148b450216 0x3401c80208023 0x17ec1ff8011007e)) (q (w 0x288c6518bdf01de 0x3c2c181c70356 0x346f4800d0006 0x400684cd0002) (w 0x6000800d0ca6 0x1bd4000400392aa 0x3e2998274801b 0xc03f8e390009)))) (q (q (q (w 0x13ca008c6a90166 0x1403b8001001e 0x46008803e801f 0x12009c17f0009) (w 0xc8c00240158302 0x7e14e8004802f 0x12010c2a10009 0x2a3c002402980f2)) (q (w 0xc65f380048057 0x12019c32d0009 0x2bfc002403797ca 0x6600c83208073) (w 0x1201ecdad0009 0x3544002404388ce 0x12614d8004808b 0x12025c95b0009))) (q (q (w 0xdac002404d81d6 0x15618b800480a7 0x1202bc1390009 0x1bd40c34005889a) (w 0x3c04680010022 0x2562007c03f0006 0x31e40284011945a 0x2284032884080a3)) (q (w 0x117407a40598fee 0xbac38184e7041e 0x1bfc268853f0002 0x2a6c0aa40618a7e) (w 0x340444063801e 0x44170406d8006 0xd416588610e5a 0x19c01c826f007a))))) (q (q (q (q (w 0x5c0078615009a 0x7a44aa40118002 0x2201ac3730002 0x1bfc10a8533026e) (w 0x3c0f2847b0076 0x440208001002e 0x26036802f0e5a 0xc01ec00f00b1)) (q (w 0xd4017800900e2 0x5c036800d0022 0x18444840098002 0x261b980090006) (w 0x151445e804710d9 0x2438080c11472 0x46001800d0082 0x846788029000d))) (q (q (w 0x1c0400981a50602 0x437f853301ca 0x1afc36085c68027 0x5f40ed802318f2) (w 0x60c0d289eb1322 0x1854382804300ae 0x20e403288688043 0x2292011c00f0fde)) (q (w 0xc644d080d50206 0x33042a285430046 0x7401087010182 0x185400180110026) (w 0x1aa403685df001e 0x4600680410012 0xc644d080d5118d 0x150c38080f910de)))) (q (q (q (w 0x10400486ff0006 0x38840124009801a 0x2ec33a821e8027 0x7ac01d83fd08f6) (w 0x46518a231356 0x15200ec06d0006 0xf1c1fd83b508ca 0x134033801f008a)) (q (w 0x400e808b002e 0x76006800900da 0x31c40228601003d 0x328c511823d06da) (w 0x1aa010c00f0002 0x3ec2a28019161a 0x19c22587010182 0x3c00082eb06e6))) (q (q (w 0x7401080030012 0x22c036800d0082 0x24036801d0042 0x2a00ec00d0082) (w 0x7ac1f082ff000a 0xcc0248361129a 0x4c45f400b802e 0x2c1c20d8a6e8043)) (q (w 0x8403484f10086 0x151429c886f0632 0x58437f8d410a66 0x104004806d001e) (w 0x12010c003001a 0x199402a803b048a 0x21841128505005a 0x11ec18d84f10086))))))) (q (q (q (q (q (w 0x150c00c81fd1172 0x350429985450a72 0x841b9800b0dfe 0x1b4007800105d6) (w 0xc00680410012 0xf841554005803a 0x5c0248361129a 0x16a005c00f0002)) (q (w 0xc644d0801301aa 0x35042a2854310de 0x2403685df0dfe 0x14001800d0082) (w 0x24005803c8013 0x16001801d000a 0x3406089690005 0x1601f80050013))) (q (q (w 0x1fd2005c4d10201 0x4e3fc87fb1882 0x1f4009805f1175 0xbfa009c00f004e) (w 0x25642278a2d03f2 0xe400b800f06c2 0x18a00cc001009a 0x6402089551472)) (q (w 0x14c02280df001a 0x1c03384c10bfa 0x37840158039009a 0x40028c9102e2) (w 0x11400380df028a 0x34029802b0982 0x401c804d00ce 0x378464881710bfa)))) (q (q (q (w 0x36340794019800a 0x12ec633849b0d9e 0x1444d5803b0262 0x17f400081eb0072) (w 0x32440b88a9f000a 0x3400c80051bc2 0x1440098954803b 0x32440b880010072)) (q (w 0x3400c80051bc2 0x640068a9f003a 0x31b400582ac8027 0x14fc1dc83d7172e) (w 0x2e000862f12aa 0x2c0208c6d12a9 0x4c44882510002 0x3302005c005007e))) (q (q (w 0x4e00580050bfa 0x127a008c0110011 0x12d4670843703a2 0x1c022813d07de) (w 0x12c033802b00a6 0x400b8039009a 0x141c6800b0bfa 0x5c009808a802f)) (q (w 0x46004800d0022 0xe001800d00b9 0xa40228015000d 0xf2401b8031003e) (w 0xc26280b71512 0x6c00585fd0002 0x1455e804f001e 0x2a401f80090022))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R Z1795 u67 67),Z2653⟩,⟨⟨Z474,(R (R Z4106 u50 50) u114 114),Z474,Z474⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R u63 Z2815 63)⟩,⟨(R u70 Z670 70),Z1481,Z2188,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z876,Z1615,(R u63 Z2388 63),Z3495⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4049,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R Z1847 u108 108),Z2692⟩,⟨⟨Z507,(R (R Z4125 u50 50) u114 114),Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),Z2016,(R Z2854 u127 127)⟩,⟨(R u71 Z714 71),Z1502,(R (R Z2297 u61 61) u173 173),Z3304⟩,⟨Z925,(R u1 Z1649 1),Z2421,Z3608⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4070 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z555,Z4144,Z555,Z555⟩,(R (R Z1374 u89 89) u123 123),Z2049,Z2895⟩,⟨(R Z760 u8 8),Z1530,Z2336,Z3323⟩,⟨Z963,(R (R Z1718 u2 2) u50 50),Z2475,Z3689⟩⟩,⟨⟨⟨Z437,Z4087,Z437,Z437⟩,Z1191,(R u70 Z1935 70),Z2782⟩,⟨(R Z628 u69 69),Z1392,Z2117,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z802 1),Z1561,Z2361,Z3390⟩,⟨(R Z1003 u92 92),Z1760,Z2606,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),Z1805,Z2664⟩,⟨⟨Z480,Z4111,Z480,Z480⟩,Z1269,(R u71 Z1988 71),(R u63 Z2821 63)⟩,⟨(R u70 Z677 70),Z1485,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u125 Z3193 125)⟩,⟨(R (R Z897 u66 66) u114 114),Z1622,(R u63 Z2394 63),Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4054,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R Z1851 u108 108),(R Z2696 u114 114)⟩,⟨⟨Z516,Z4129,Z516,Z516⟩,Z1333,Z2023,Z2859⟩,⟨(R u71 Z723 71),Z1511,(R (R Z2302 u61 61) u173 173),Z3308⟩,⟨Z931,(R u1 Z1656 1),(R Z2433 u127 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4074,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R Z1904 u69 69),Z2742⟩,⟨⟨(R (R Z576 u92 92) u108 108),(R (R Z4149 u50 50) u114 114),(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,Z1379,(R Z2060 u72 72),Z2902⟩,⟨Z772,Z1535,Z2341,Z3353⟩,⟨(R Z976 u148 148),Z1730,(R Z2483 u108 108),Z3749⟩⟩,⟨⟨⟨Z450,Z4092,Z450,Z450⟩,Z1200,(R u70 Z1944 70),Z2793⟩,⟨(R u6 Z638 6),Z1396,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨(R Z814 u145 145),Z1566,Z2368,Z3417⟩,⟨(R Z1027 u5 5),(R Z1772 u3 3),(R (R Z2619 u59 59) u179 179),Z4016⟩⟩⟩,⟨⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u164 164),Z2678⟩,⟨⟨Z490,(R (R Z4116 u50 50) u114 114),Z490,Z490⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z2833⟩,⟨(R u7 Z694 7),Z1490,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z903,(R Z1634 u92 92),(R u63 Z2401 63),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4058,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1126 7),Z1869,Z2703⟩,⟨⟨(R Z526 u67 67),Z4135,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1345 u59 59) u155 155),(R Z2034 u8 8),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z730 71),Z1518,(R Z2324 u105 105),(R Z3312 u127 127)⟩,⟨Z939,(R u65 Z1673 65),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4079,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1168,(R u6 Z1914 6),Z2756⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,Z1384,(R u57 Z2070 57),Z2907⟩,⟨Z781,(R u63 Z1543 63),Z2346,Z3376⟩,⟨Z989,(R (R Z1744 u66 66) u114 114),(R Z2487 u108 108),Z3757⟩⟩,⟨⟨⟨Z457,Z4096,Z457,Z457⟩,(R Z1210 u72 72),(R u70 Z1950 70),(R Z2802 u114 114)⟩,⟨(R u6 Z647 6),Z1431,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1586 u127 127),Z2374,Z3443⟩,⟨Z1035,Z1777,Z2639,Z4021⟩⟩⟩,⟨⟨⟨⟨Z187,Z4044,Z187,Z187⟩,(R u70 Z1097 70),Z1835,Z2682⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,Z1312,(R u71 Z2003 71),Z2839⟩,⟨(R u7 Z701 7),Z1496,Z2278,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z916,(R Z1638 u92 92),Z2412,Z3581⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4064,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),Z1880,Z2712⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4140 u50 50) u114 114),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2042,Z2889⟩,⟨Z746,Z1523,Z2332,Z3318⟩,⟨(R Z948 u67 67),Z1695,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z425,(R (R Z4083 u50 50) u114 114),Z425,Z425⟩,Z1181,(R u6 Z1921 6),Z2767⟩,⟨⟨(R Z601 u5 5),Z4160,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,(R u57 Z2078 57),Z2911⟩,⟨(R Z789 u72 72),(R u63 Z1550 63),Z2357,Z3384⟩,⟨(R Z999 u92 92),Z1749,(R u57 Z2505 57),Z3817⟩⟩,⟨⟨⟨Z466,Z4100,Z466,Z466⟩,(R u57 Z1223 57),(R u7 Z1965 7),(R u63 Z2808 63)⟩,⟨(R u6 Z653 6),(R (R Z1452 u61 61) u157 157),Z2170,(R (R u125 Z3155 125) u127 127)⟩,⟨(R (R Z868 u2 2) u50 50),(R (R Z1609 u64 64) u160 160),Z2381,Z3470⟩,⟨(R Z1053 u69 69),Z1784,(R (R Z2644 u113 113) u123 123),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4032,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R Z1798 u67 67),Z2654⟩,⟨⟨Z475,Z4107,Z475,Z475⟩,(R u57 Z1234 57),(R u7 Z1976 7),(R u63 Z2817 63)⟩,⟨(R u70 Z673 70),Z1482,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z882,Z1616,Z2389,Z3498⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4050,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,Z1848,Z2693⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,(R (R Z1321 u92 92) u122 122),Z2017,(R Z2856 u127 127)⟩,⟨(R u71 Z717 71),Z1508,(R (R Z2299 u61 61) u173 173),Z3305⟩,⟨Z926,(R u1 Z1650 1),(R Z2429 u127 127),Z3609⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4071,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z564,Z4145,Z564,Z564⟩,Z1376,Z2051,Z2896⟩,⟨(R Z761 u8 8),Z1531,Z2337,Z3325⟩,⟨(R Z972 u148 148),Z1720,Z2476,Z3690⟩⟩,⟨⟨⟨Z440,Z4088,Z440,Z440⟩,Z1194,(R u70 Z1938 70),Z2783⟩,⟨(R Z631 u69 69),Z1393,Z2124,Z3052⟩,⟨(R u1 Z804 1),Z1562,Z2362,Z3412⟩,⟨Z1019,Z1763,(R (R Z2615 u59 59) u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),Z1806,Z2665⟩,⟨⟨Z481,Z4113,Z481,Z481⟩,Z1275,(R u71 Z1991 71),(R u63 Z2823 63)⟩,⟨(R u70 Z679 70),Z1486,Z2214,(R Z3210 u122 122)⟩,⟨Z898,Z1623,(R u63 Z2396 63),Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4055,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1852,(R Z2697 u114 114)⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,Z1334,Z2025,Z2862⟩,⟨(R u71 Z726 71),Z1512,(R u125 Z2305 125),Z3309⟩,⟨Z933,(R u1 Z1658 1),(R Z2434 u127 127),Z3632⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4075,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1156 71),Z1905,(R Z2749 u113 113)⟩,⟨⟨(R (R Z577 u92 92) u108 108),(R (R Z4150 u50 50) u114 114),(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,Z1380,(R Z2061 u72 72),Z2903⟩,⟨Z775,(R u63 Z1538 63),Z2342,Z3372⟩,⟨(R Z977 u148 148),(R Z1741 u66 66),(R Z2484 u108 108),Z3752⟩⟩,⟨⟨⟨Z451,Z4093,Z451,Z451⟩,Z1202,(R u70 Z1946 70),Z2794⟩,⟨(R u6 Z641 6),Z1428,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨(R u65 Z821 65),Z1571,Z2369,Z3425⟩,⟨Z1031,Z1773,(R (R Z2620 u59 59) u179 179),Z4017⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4041 u50 50) u114 114),Z161,Z161⟩,(R u70 Z1089 70),Z1826,Z2679⟩,⟨⟨(R Z495 u3 3),Z4117,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z2835⟩,⟨(R u7 Z695 7),Z1491,(R (R Z2221 u108 108) u123 123),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z905,(R Z1635 u92 92),Z2404,Z3546⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4059,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),(R Z1874 u5 5),Z2704⟩,⟨⟨Z527,Z4136,Z527,Z527⟩,(R (R Z1346 u59 59) u155 155),(R Z2035 u8 8),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z732 71),Z1519,Z2329,(R Z3313 u127 127)⟩,⟨Z942,(R u65 Z1679 65),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4080,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1170,(R u6 Z1915 6),Z2757⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1385,(R u57 Z2072 57),Z2908⟩,⟨Z784,(R u63 Z1544 63),Z2348,Z3378⟩,⟨Z990,(R (R Z1745 u66 66) u114 114),(R u57 Z2499 57),Z3769⟩⟩,⟨⟨⟨Z459,Z4097,Z459,Z459⟩,(R Z1212 u72 72),(R u70 Z1951 70),(R Z2804 u114 114)⟩,⟨(R u6 Z648 6),Z1440,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z845,Z1587,Z2377,Z3445⟩,⟨Z1037,Z1778,(R (R Z2641 u113 113) u123 123),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4045,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1837,Z2683⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u71 Z2004 71),Z2844⟩,⟨(R u7 Z703 7),Z1497,Z2280,Z3301⟩,⟨(R Z919 u3 3),(R Z1639 u92 92),Z2413,Z3586⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4066,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),Z1884,Z2713⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4141,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2043,Z2890⟩,⟨Z752,Z1525,Z2333,Z3319⟩,⟨(R Z950 u67 67),Z1698,Z2463,Z3661⟩⟩,⟨⟨⟨Z431,Z4084,Z431,Z431⟩,(R Z1184 u8 8),(R u6 Z1923 6),Z2768⟩,⟨⟨(R Z602 u5 5),Z4162,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨Z792,(R u63 Z1552 63),Z2358,Z3385⟩,⟨Z1000,Z1751,(R u57 Z2506 57),Z3823⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4102,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R u63 Z2811 63)⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),Z2181,Z3158⟩,⟨(R (R Z870 u2 2) u50 50),(R (R Z1610 u64 64) u160 160),Z2382,Z3472⟩,⟨(R Z1054 u69 69),Z1786,(R (R Z2646 u113 113) u123 123),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4033,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1067 6),Z1799,Z2655⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2819⟩,⟨(R u70 Z674 70),Z1483,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u125 Z3186 125)⟩,⟨(R (R Z894 u66 66) u114 114),Z1617,(R u63 Z2390 63),Z3501⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4052,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,(R Z1849 u108 108),(R Z2694 u114 114)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1322,Z2019,(R Z2857 u127 127)⟩,⟨(R u71 Z720 71),Z1509,(R (R Z2300 u61 61) u173 173),Z3306⟩,⟨Z928,(R u1 Z1653 1),(R Z2431 u127 127),Z3610⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4072,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R Z1902 u69 69),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z574 u92 92),(R (R Z4147 u50 50) u114 114),(R Z574 u92 92),(R Z574 u92 92)⟩,Z1377,Z2054,Z2898⟩,⟨(R Z763 u8 8),Z1532,Z2339,Z3328⟩,⟨(R Z973 u148 148),Z1721,Z2477,Z3696⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4090,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1196,(R u70 Z1940 70),Z2787⟩,⟨Z633,Z1394,Z2135,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z808 1),Z1563,Z2366,Z3413⟩,⟨Z1022,(R Z1768 u3 3),(R (R Z2616 u59 59) u179 179),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R (R Z1823 u44 44) u164 164),Z2666⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,Z1286,(R u71 Z1993 71),(R u63 Z2824 63)⟩,⟨Z686,Z1487,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u63 Z3231 63)⟩,⟨Z900,Z1628,(R u63 Z2398 63),Z3521⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4056 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1122 7),Z1860,(R Z2699 u114 114)⟩,⟨⟨(R Z521 u67 67),Z4132,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1339,Z2028,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z727 71),Z1513,(R u125 Z2316 125),Z3310⟩,⟨Z935,(R u1 Z1659 1),Z2435,Z3633⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4077,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u6 Z1909 6),Z2753⟩,⟨⟨(R (R Z578 u92 92) u108 108),(R (R Z4151 u50 50) u114 114),(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,Z1381,(R Z2063 u72 72),Z2904⟩,⟨Z777,Z1540,Z2343,Z3373⟩,⟨Z978,(R (R Z1742 u66 66) u114 114),Z2485,Z3754⟩⟩,⟨⟨⟨Z453,Z4094,Z453,Z453⟩,Z1204,(R u70 Z1947 70),(R Z2800 u114 114)⟩,⟨(R u6 Z642 6),Z1429,(R (R Z2142 u58 58) u170 170),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u65 Z824 65),Z1572,Z2371,Z3427⟩,⟨Z1032,Z1774,Z2627,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4042,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1828,Z2680⟩,⟨⟨(R Z496 u3 3),Z4118,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),Z2836⟩,⟨(R u7 Z697 7),Z1492,(R (R Z2222 u105 105) u123 123),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨Z907,(R Z1636 u92 92),Z2409,Z3550⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4060,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2706⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,(R (R Z1347 u59 59) u155 155),Z2038,Z2887⟩,⟨Z735,Z1520,Z2330,(R Z3314 u127 127)⟩,⟨(R Z945 u67 67),(R (R Z1687 u105 105) u113 113),(R (R Z2459 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,Z1174,(R u6 Z1918 6),Z2761⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,Z1386,(R u57 Z2074 57),Z2909⟩,⟨(R Z786 u72 72),(R u63 Z1547 63),Z2351,Z3380⟩,⟨Z996,Z1746,(R u57 Z2502 57),Z3773⟩⟩,⟨⟨⟨Z460,Z4098,Z460,Z460⟩,(R Z1213 u72 72),Z1952,Z2806⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨Z847,Z1590,Z2379,Z3446⟩,⟨Z1043,Z1780,(R (R Z2642 u113 113) u123 123),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4046,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1841,Z2690⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2005,Z2845⟩,⟨(R u7 Z704 7),Z1499,Z2283,Z3302⟩,⟨(R Z921 u3 3),(R u1 Z1644 1),Z2415,Z3602⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4067,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),Z1889,Z2719⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4142,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2045,Z2892⟩,⟨Z755,Z1526,Z2334,Z3320⟩,⟨Z951,Z1704,Z2464,Z3663⟩⟩,⟨⟨⟨Z433,Z4085,Z433,Z433⟩,(R Z1187 u8 8),(R u6 Z1924 6),(R Z2776 u50 50)⟩,⟨⟨Z619,Z4163,Z619,Z619⟩,Z1390,(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨(R u1 Z795 1),(R u63 Z1553 63),Z2359,Z3386⟩,⟨(R Z1001 u92 92),Z1752,(R Z2511 u50 50),Z3824⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4103,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1229 57),(R u7 Z1968 7),Z2812⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),Z2183,Z3178⟩,⟨Z872,(R (R Z1612 u64 64) u160 160),Z2383,Z3473⟩,⟨Z1057,Z1789,Z2647,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4034,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1069 6),Z1800,Z2656⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,Z1237,(R u7 Z1978 7),(R u63 Z2820 63)⟩,⟨(R u70 Z676 70),Z1484,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u125 Z3188 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1621,(R u63 Z2392 63),Z3505⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4053,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R Z1850 u108 108),(R Z2695 u114 114)⟩,⟨⟨Z513,Z4128,Z513,Z513⟩,Z1328,Z2022,(R Z2858 u127 127)⟩,⟨(R u71 Z721 71),Z1510,(R (R Z2301 u61 61) u173 173),Z3307⟩,⟨Z929,(R u1 Z1655 1),(R Z2432 u127 127),Z3611⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4073,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R Z1903 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z575 u108 108),(R (R Z4148 u50 50) u114 114),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1378,(R Z2059 u72 72),Z2901⟩,⟨Z771,Z1534,Z2340,Z3351⟩,⟨(R Z975 u148 148),Z1724,(R Z2482 u108 108),Z3746⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4091,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1198,(R u70 Z1941 70),Z2788⟩,⟨(R u6 Z635 6),Z1395,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z811 1),Z1565,Z2367,Z3415⟩,⟨(R Z1025 u5 5),(R Z1769 u3 3),(R (R Z2618 u59 59) u179 179),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4039,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),(R (R Z1824 u44 44) u164 164),Z2667⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),Z2829⟩,⟨(R u7 Z691 7),Z1488,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z902,Z1629,(R u63 Z2399 63),Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4057,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1866,Z2700⟩,⟨⟨(R Z522 u67 67),(R (R Z4133 u50 50) u114 114),(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1344 u59 59) u155 155),(R Z2033 u8 8),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z729 71),Z1514,(R u125 Z2318 125),(R Z3311 u127 127)⟩,⟨Z937,(R u65 Z1670 65),Z2439,Z3635⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4078,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u6 Z1912 6),Z2755⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z4153,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,Z1382,(R u57 Z2067 57),Z2906⟩,⟨Z778,(R u63 Z1541 63),Z2345,Z3375⟩,⟨Z981,(R (R Z1743 u66 66) u114 114),(R Z2486 u108 108),Z3756⟩⟩,⟨⟨⟨Z454,(R (R Z4095 u50 50) u114 114),Z454,Z454⟩,Z1207,(R u70 Z1949 70),(R Z2801 u114 114)⟩,⟨(R u6 Z644 6),Z1430,Z2161,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u65 Z830 65),(R Z1584 u127 127),Z2372,Z3441⟩,⟨Z1034,Z1775,Z2630,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4043,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1832,Z2681⟩,⟨⟨(R Z500 u3 3),Z4119,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),Z2838⟩,⟨(R u7 Z700 7),Z1494,Z2276,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z913,Z1637,Z2410,Z3555⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1879,Z2707⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4138,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1365,Z2040,Z2888⟩,⟨Z739,Z1522,Z2331,Z3317⟩,⟨(R Z947 u67 67),Z1693,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z424,Z4082,Z424,Z424⟩,Z1176,(R u6 Z1920 6),Z2762⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,Z1387,(R u57 Z2076 57),Z2910⟩,⟨(R Z787 u72 72),(R u63 Z1549 63),Z2356,Z3382⟩,⟨(R Z998 u92 92),Z1748,(R u57 Z2503 57),Z3816⟩⟩,⟨⟨⟨Z463,Z4099,Z463,Z463⟩,(R u57 Z1220 57),Z1958,Z2807⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨Z856,Z1601,Z2380,Z3469⟩,⟨(R Z1051 u69 69),Z1783,(R Z2643 u113 113),(R (R Z4025 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4048,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R Z1846 u108 108),Z2691⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2011,(R Z2853 u127 127)⟩,⟨(R u7 Z706 7),Z1500,Z2289,Z3303⟩,⟨(R Z924 u3 3),(R u1 Z1647 1),Z2419,Z3606⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4069,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),Z1890,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,(R (R Z1373 u92 92) u123 123),Z2048,Z2894⟩,⟨Z758,Z1529,Z2335,Z3321⟩,⟨Z957,(R (R Z1716 u2 2) u50 50),Z2470,Z3670⟩⟩,⟨⟨⟨Z434,Z4086,Z434,Z434⟩,(R Z1189 u8 8),(R u6 Z1925 6),Z2781⟩,⟨⟨(R Z627 u69 69),Z4165,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨(R u1 Z798 1),Z1555,Z2360,Z3388⟩,⟨(R Z1002 u92 92),Z1754,Z2594,Z3825⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4105,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1231 57),(R u7 Z1973 7),(R u63 Z2814 63)⟩,⟨(R u70 Z667 70),(R Z1475 u89 89),Z2185,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z873,(R (R Z1613 u64 64) u160 160),(R u63 Z2385 63),Z3491⟩,⟨(R u6 Z1060 6),(R Z1794 u67 67),Z2652,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
